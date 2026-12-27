import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12482723875) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 7315628109) (lf 112434528969722038816768052)) (node (node (lf 1543675923) (lf 15704342595) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 16443482325) (lf 3211535)) (node (lf 101715631349911) (lf 9002857885867424759956) (lf 53332555816989) (lf 3342667)) (node (lf 87971601793174) (lf 139100906021045) (lf 1117020815994978472) (lf 119856431841296))) (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 1974477) (lf 1990871)) (node (node (lf 14161436819) (lf 15369715802) (lf 14161436819) (lf 14161436819)) (lf 3288702993) (lf 1777753) (lf 3178789)) (node (lf 50029859659795) (lf 3825655861) (lf 139103053766861) (lf 3375457)) (node (lf 18143888220177) (lf 581699) (lf 1941613) (lf 10201096216))) (node (node (node (lf 1006739467) (lf 133052584837166) (lf 1006739467) (lf 1006739467)) (lf 102816082665643) (lf 1728595) (lf 1121530463204868280)) (node (node (lf 47832447000599) (lf 1876070) (lf 47832447000599) (lf 47832447000599)) (lf 32439284424723) (lf 123709622509721) (lf 3162419)) (node (lf 120407194820755) (lf 1116994424628740264) (lf 193520556769312) (lf 3285391)) (node (lf 123705863938201) (lf 14430052551) (lf 925743) (lf 10469531676))) (node (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 1089988771796639890) (lf 1139544861982818492)) (node (node (lf 100615985488019) (lf 131957099724906) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 12765561280206010400794) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 103366643761306) (lf 57731273482311) (lf 3219847)) (node (lf 1384611) (lf 1646729) (lf 64329148424243) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 1679563) (lf 139104664576181)) (node (node (lf 3422740499) (lf 119861129461846) (lf 3422740499) (lf 3422740499)) (lf 11142049619144025096206) (lf 1761367) (lf 3277077)) (node (lf 7969822186296669536392) (lf 31339772698647) (lf 68725987057749) (lf 3408215)) (node (lf 10671571094) (lf 139100905971869) (lf 59930565173323) (lf 128652524994576))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 1646737) (lf 2039929)) (node (node (lf 10182981059645553156114) (lf 133055537627226) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7583703057) (lf 66526963769431) (lf 3309861)) (node (lf 50031738707987) (lf 66524279136297) (lf 123709890928797) (lf 3514795)) (node (lf 53328528777233) (lf 630857) (lf 132507057873069) (lf 15369175064))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 102158438020455122562727954) (lf 1711436585663037500)) (node (node (lf 30238650327047) (lf 16108003440) (lf 30238650327047) (lf 30238650327047)) (lf 102816619602099) (lf 136904298930389) (lf 3359031)) (node (lf 120409073868947) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 1008894837821472912) (lf 1646665) (lf 1648379043383132206) (lf 15369207836))) (node (node (node (lf 25840603766799) (lf 12483076154) (lf 25840603766799) (lf 25840603766799)) (lf 7315234829) (lf 7852433491) (lf 3227907)) (node (node (lf 118209782210711) (lf 133057014022256) (lf 118209782210711) (lf 118209782210711)) (lf 3825639445) (lf 121510733439179) (lf 3440961)) (node (lf 121508719763613) (lf 4094124085) (lf 6913024071) (lf 3441021)) (node (lf 1482921) (lf 12175328511995280900106) (lf 1666395090623021106) (lf 10604027934)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 1810637) (lf 136905641074869)) (node (node (lf 10134659219) (lf 14362132566) (lf 10134659219) (lf 10134659219)) (lf 11812593834) (lf 1540278906820018198) (lf 3490077)) (node (lf 17044376608787) (lf 1396146674501730326) (lf 68725987057693) (lf 3293529)) (node (lf 2214846493) (lf 1135011022027194524) (lf 130307900334251) (lf 138548129792016))) (node (node (node (lf 9740205152083120300038) (lf 117659421818926) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637881001) (lf 16175079629) (lf 1693419988130136120)) (node (node (lf 99516339658901) (lf 15369764960) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 66526963769429) (lf 3424553)) (node (lf 102815008792731) (lf 8120639513) (lf 139103053717661) (lf 3309923)) (node (lf 6509830161) (lf 1876169) (lf 139104396091597) (lf 133051108442136))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 6862972516324592599178) (lf 133605361361107) (lf 139104664527037)) (node (node (lf 87421443301523) (lf 16644874360) (lf 87421443301523) (lf 87421443301523)) (lf 102816619585683) (lf 123709622395033) (lf 3522871)) (node (lf 8043618172539944263826) (lf 1414163272302936090) (lf 860261) (lf 3252619)) (node (lf 417827) (lf 5973286921) (lf 7584161841) (lf 133051376877596))) (node (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 7852433429) (lf 3326211)) (node (node (lf 7896026202252887867526) (lf 138554706460786) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685058227) (lf 120960977617098) (lf 3547567)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 66528037642343) (lf 83572547584016)) (node (lf 1876149) (lf 15772377291) (lf 134706483716307) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 15704809578) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 15906480269) (lf 9298276040562678857908)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 3288719405) (lf 118211661586583) (lf 3440927)) (node (lf 50029725442067) (lf 12282388647) (lf 139103322218715) (lf 3490139)) (node (lf 53328528793625) (lf 175925887434784) (lf 129758144512170) (lf 10939990040))) (node (node (node (lf 110511187435657) (lf 15369355310) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 15101141137) (lf 16712114361)) (node (node (lf 1237015) (lf 133055940280416) (lf 1237015) (lf 1237015)) (lf 1080961228892078224) (lf 123709622509781) (lf 3326251)) (node (lf 102814874558603) (lf 101717107875993) (lf 1843297) (lf 3244397)) (node (lf 88521357598865) (lf 125358554317000) (lf 9298226494919463764140) (lf 10940022812))) (node (node (node (lf 909820593553113227) (lf 131953610063926) (lf 909820593553113227) (lf 909820593553113227)) (lf 4094009387) (lf 120410953375891) (lf 139104597409980)) (node (node (lf 100615985504407) (lf 16107044966) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 9150562459341049888920) (lf 3391803)) (node (lf 1286173) (lf 102816351084699) (lf 1908965) (lf 3449251)) (node (lf 1466531) (lf 14564270279) (lf 16175145137) (lf 10940039198))) (node (node (node (lf 11879456909) (lf 14362001475) (lf 11879456909) (lf 11879456909)) (lf 15906218125) (lf 14295916693) (lf 3514795)) (node (lf 48932092846103) (lf 12416622741) (lf 1810525) (lf 3293509)) (node (lf 1288047087694594062) (lf 8389107757) (lf 108807456308923179341512744) (lf 95667175669776)) (node (lf 56628540153895) (lf 1053962173263995018) (lf 2007157) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 6241755149) (lf 112434676557187076642734132)) (node (node (lf 3422724115) (lf 16107044931) (lf 3422724115) (lf 3422724115)) (lf 3288719375) (lf 14832803989) (lf 3244303)) (node (lf 6789122479188201341064) (lf 1499191) (lf 68725718605909) (lf 3375437)) (node (lf 87971601793174) (lf 103916399599773) (lf 1925227) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 12416524455) (lf 1679505) (lf 1990839)) (node (node (lf 7748434236364146507923) (lf 14630568026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703085) (lf 53332287348821) (lf 3195173)) (node (lf 32437673615371) (lf 3825655849) (lf 121510733389981) (lf 3408225)) (node (lf 2214830105) (lf 614467) (lf 110016382146554406048989228) (lf 117657945423896))) (node (node (node (lf 2885787659) (lf 136351119769646) (lf 2885787659) (lf 2885787659)) (lf 96218878664843) (lf 63228026200147) (lf 2072701)) (node (node (lf 30238650327059) (lf 15704342629) (lf 30238650327059) (lf 30238650327059)) (lf 63225878470707) (lf 136903762043081) (lf 3277107)) (node (lf 102815008776331) (lf 1116994424628740248) (lf 15101304993) (lf 3482023)) (node (lf 123705863938193) (lf 13490512007) (lf 876647) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 117660227125306) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 1089990970819895442) (lf 3162371)) (node (node (lf 118208171532435) (lf 133056611369066) (lf 118208171532435) (lf 118208171532435)) (lf 3825639475) (lf 1558296054712647706) (lf 3350935)) (node (lf 103914654638235) (lf 846779546229620890) (lf 57731273482279) (lf 3375485)) (node (lf 1417379) (lf 14564270217) (lf 1666395641519816786) (lf 117658348077086)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 819750800968704162) (lf 14832738507) (lf 134706483601589)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 97318524510375) (lf 1540279456911474758) (lf 3277079)) (node (lf 7969822190145161576584) (lf 30239992635415) (lf 53332555767837) (lf 3424599)) (node (lf 1318945) (lf 139100905906333) (lf 7181459499) (lf 131951059927056))) (node (node (node (lf 891803995751907463) (lf 100067235512366) (lf 891803995751907463) (lf 891803995751907463)) (lf 11879653513) (lf 1974497) (lf 66528305946681)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 91882494582086001678942224) (lf 53332287348761) (lf 3326245)) (node (lf 50031738707979) (lf 66524279136281) (lf 139103322218701) (lf 3539297)) (node (lf 6509830173) (lf 11953940565911115726914) (lf 139104127639757) (lf 10201382936))) (node (node (node (lf 2885902347) (lf 117659958689846) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 120410953392339) (lf 1711436585662906428)) (node (node (lf 47830836371463) (lf 16241279077) (lf 47830836371463) (lf 47830836371463)) (lf 100617462112403) (lf 123709622493337) (lf 3408183)) (node (lf 120409073868939) (lf 33539064487963) (lf 128658163130530) (lf 3506547)) (node (lf 1008894837687255184) (lf 5973286983) (lf 1974385) (lf 10469818396))) (node (node (node (lf 25840603750411) (lf 15369453626) (lf 25840603750411) (lf 25840603750411)) (lf 11879686315) (lf 6241853525) (lf 3260675)) (node (node (lf 118209782145159) (lf 136355548954736) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 121510733439131) (lf 3473729)) (node (lf 6936696433977169445004) (lf 4094124077) (lf 6913024039) (lf 3506557)) (node (lf 1876137) (lf 14698520779) (lf 16443662563) (lf 15369224222)))) (node (node (node (node (lf 1105927) (lf 835619) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 1941709) (lf 139104664330421)) (node (node (lf 10403094675) (lf 128657222615126) (lf 10403094675) (lf 10403094675)) (lf 11812593830) (lf 119311441748119) (lf 3522845)) (node (lf 17044376608779) (lf 1396146124410372118) (lf 105180088500219139439820828) (lf 3359067)) (node (lf 53328528793629) (lf 4094107697) (lf 130307900137643) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 119858445107246) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 15101173905) (lf 1693419987324829752)) (node (node (lf 117108525703317) (lf 15033221216) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 66526963769417) (lf 3457321)) (node (lf 120407194837147) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3342691)) (node (lf 88521357631641) (lf 1745101) (lf 139104396091565) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 15369420854) (lf 11476885643) (lf 11476885643)) (lf 8633859947400709554314) (lf 120410819158163) (lf 139104664395965)) (node (node (lf 100615582834835) (lf 16912449637) (lf 100615582834835) (lf 100615582834835)) (lf 133603213631667) (lf 136904298930329) (lf 3211577)) (node (lf 8043618172539944263818) (lf 1414162721943142426) (lf 893029) (lf 3375481)) (node (lf 811043) (lf 7047028745) (lf 16175177961) (lf 136349911810076))) (node (node (node (lf 10035244966473436872716) (lf 133053390143546) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 15906250925) (lf 14564368595) (lf 3350935)) (node (node (lf 7896026205551489900678) (lf 138555109113976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170901) (lf 120960977617050) (lf 3178821)) (node (lf 8117414157133615890572) (lf 4094074909) (lf 66527500755017) (lf 85771570872336)) (node (lf 1026919682631073954) (lf 14698504331) (lf 16309313747) (lf 133051511095326)))) (node (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 1663175) (lf 2040051)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 3288719401) (lf 14430134423) (lf 3473695)) (node (lf 50029725442059) (lf 12282290327) (lf 123709890977949) (lf 3539291)) (node (lf 2214846481) (lf 175925887369248) (lf 1062978719843958954) (lf 95667712540696))) (node (node (node (lf 900812294115631238) (lf 11677777966) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831861259) (lf 16174882961) (lf 16712016089)) (node (node (lf 30238247673875) (lf 136354475212896) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 136903762043093) (lf 3359023)) (node (lf 120407060603019) (lf 136901614280857) (lf 193520556802136) (lf 3309933)) (node (lf 123705863954585) (lf 1630279) (lf 9298240007367613317292) (lf 95667980976156))) (node (node (node (lf 42333143965709) (lf 133053121708086) (lf 42333143965709) (lf 42333143965709)) (lf 3020251149) (lf 133605361344659) (lf 139104597278908)) (node (node (lf 118208171548823) (lf 16241279078) (lf 118208171548823) (lf 118208171548823)) (lf 8929061901273753084066) (lf 9150593986187843141784) (lf 3440955)) (node (lf 33537319477275) (lf 846779546229620890) (lf 1941733) (lf 3506553)) (node (lf 1859747) (lf 13490512009) (lf 132506990739632) (lf 95668115193886))) (node (node (node (lf 11879587985) (lf 14630469699) (lf 11879587985) (lf 11879587985)) (lf 1433647) (lf 14832836821) (lf 3547567)) (node (lf 48932092846101) (lf 16443187381) (lf 53332555817045) (lf 3342661)) (node (lf 1288047087694561294) (lf 8389107741) (lf 136905372803273) (lf 100065222246416)) (node (lf 30239724199943) (lf 6241755211) (lf 68727597867123) (lf 11678277678))))) (node (node (node (node (node (lf 1138823) (lf 1335363) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 7315496973) (lf 139104933028083)) (node (node (lf 5570207763) (lf 16241279043) (lf 5570207763) (lf 5570207763)) (lf 3154468879) (lf 16443416725) (lf 3457297)) (node (lf 7969714099905612644488) (lf 31339772796967) (lf 68725718605901) (lf 3162451)) (node (lf 10738720922) (lf 139100906021037) (lf 7315742819) (lf 15369109520))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 1843401) (lf 1761463)) (node (node (lf 1220629) (lf 128657491050586) (lf 1220629) (lf 1220629)) (lf 3288670225) (lf 48934106603545) (lf 3227941)) (node (lf 50029859659787) (lf 3825655833) (lf 139103053766813) (lf 3440993)) (node (lf 53328528777241) (lf 680003) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 138550143057966) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 63228026216531) (lf 68727329235005)) (node (node (lf 47830836371475) (lf 15705350250) (lf 47830836371475) (lf 47830836371475)) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3309875)) (node (lf 120407194820747) (lf 1116994424628641944) (lf 123709823844512) (lf 3359091)) (node (lf 123705863905425) (lf 14430036103) (lf 876591) (lf 119857237147676))) (node (node (node (lf 17043571204107) (lf 119859250413626) (lf 17043571204107) (lf 17043571204107)) (lf 4094009357) (lf 1089990970954113170) (lf 3187075)) (node (node (lf 100615985488007) (lf 136355146301546) (lf 100615985488007) (lf 100615985488007)) (lf 4094074931) (lf 1558296054712582170) (lf 3375425)) (node (lf 121506840682651) (lf 102816283967642) (lf 7047274567) (lf 3391869)) (node (lf 1482915) (lf 1663051) (lf 1666395641519816754) (lf 119857371365406)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 783718705347707014) (lf 15906480331) (lf 139104933028053)) (node (node (lf 3422773267) (lf 14362124374) (lf 3422773267) (lf 3422773267)) (lf 96768768688294) (lf 1540279456911474710) (lf 3522841)) (node (lf 7969822190145161560200) (lf 1396146674501828646) (lf 68725987057741) (lf 3490135)) (node (lf 18144022470681) (lf 851282596235411612) (lf 7181262891) (lf 133050571571216))) (node (node (node (lf 22541129293831) (lf 102266258800686) (lf 22541129293831) (lf 22541129293831)) (lf 15637815465) (lf 1843345) (lf 1693419988130267224)) (node (node (lf 117108257235091) (lf 138553095848026) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526737) (lf 48934106505241) (lf 3162407)) (node (lf 87421711769747) (lf 8120639541) (lf 123709890863261) (lf 3162467)) (node (lf 2214797329) (lf 1679561) (lf 139104127639725) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 133605092925651) (lf 1711436585126035516)) (node (node (lf 47832447049751) (lf 16242221170) (lf 47832447049751) (lf 47832447049751)) (lf 102816485367955) (lf 136903762026649) (lf 3424567)) (node (lf 6862900449933387776138) (lf 1414163272303001642) (lf 133056209641634) (lf 3539315)) (node (lf 319523) (lf 7047028807) (lf 7584194665) (lf 128653330300956))) (node (node (node (lf 25840603750407) (lf 12483084346) (lf 25840603750407) (lf 25840603750407)) (lf 12684992683) (lf 5973385237) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 138554572243056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852236853) (lf 121510733373595) (lf 3506497)) (node (lf 8117288054694580748428) (lf 4094124061) (lf 6912794663) (lf 3539325)) (node (lf 1482925) (lf 15772262603) (lf 16443662547) (lf 10604036126)))) (node (node (node (node (lf 2617319431) (lf 1335398) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 1679501) (lf 9298276040563618513076)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 11745444006) (lf 14564384967) (lf 3359007)) (node (lf 32437673631771) (lf 12416639143) (lf 105181121531399715324264476) (lf 3391835)) (node (lf 18144022437905) (lf 1441184869865881632) (lf 129207851638955) (lf 86871619387416))) (node (node (node (lf 92919001325703) (lf 123156980039726) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 16174915729) (lf 16712114409)) (node (node (lf 117110136316053) (lf 128657893703776) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849681) (lf 66526963769369) (lf 3244331)) (node (lf 102814874558611) (lf 101717107974297) (lf 8265136760400524181660) (lf 3211625)) (node (lf 88521357631633) (lf 1876173) (lf 9298240007368016167116) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 12214648886) (lf 13624369291) (lf 13624369291)) (lf 8633913990596238000266) (lf 133604958691475) (lf 139104127525053)) (node (node (lf 118207768879251) (lf 16913309820) (lf 118207768879251) (lf 118207768879251)) (lf 133602945163411) (lf 136903761928345) (lf 3277113)) (node (lf 8043618171440365453450) (lf 103916399648939) (lf 958565) (lf 3408249)) (node (lf 1368227) (lf 12101532535098123534344) (lf 132507057856689) (lf 138548935098396))) (node (node (node (lf 10035244966473436872712) (lf 136351925076026) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 12684992653) (lf 14832804051) (lf 3449251)) (node (lf 7896026205551422750854) (lf 16443154611) (lf 120960977551514) (lf 3227973)) (node (lf 1302559) (lf 8389107765) (lf 66527500754985) (lf 86871082516496)) (node (lf 1368103) (lf 15772246155) (lf 16309313715) (lf 136350046027806)))) (node (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 3825541129) (lf 1654982) (lf 2040023)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 3288719377) (lf 14430036119) (lf 3490079)) (node (lf 50031738724379) (lf 828762948696850582) (lf 139103053766869) (lf 3244381)) (node (lf 53328528793617) (lf 175925618933792) (lf 129758144315562) (lf 100065759117336))) (node (node (node (lf 900812294652559497) (lf 128654538260526) (lf 900812294652559497) (lf 900812294652559497)) (lf 90068884478223274941366282) (lf 16175079569) (lf 16712016057)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (lf 32439284441139) (lf 119311441764505) (lf 3457327)) (node (lf 120409073885339) (lf 136901614182553) (lf 1585320401323098144) (lf 3342701)) (node (lf 123705863954577) (lf 56630687883271) (lf 925803) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 136351656640566) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 1089990970954121427) (lf 139104060407996)) (node (node (lf 100615582834823) (lf 16643981414) (lf 100615582834823) (lf 100615582834823)) (lf 8929043885775664726162) (lf 1794139) (lf 3506491)) (node (lf 51131384569877) (lf 103366643826858) (lf 2007269) (lf 3539321)) (node (lf 368681) (lf 1777865) (lf 1990771) (lf 100066161770526))) (node (node (node (lf 792721505079361672) (lf 15033172035) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719403) (lf 16443449557) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 12685058197) (lf 53332555817037) (lf 3342663)) (node (lf 88521357615255) (lf 95509714816837451367415836) (lf 136905372803241) (lf 9664225296)) (node (lf 56628540203047) (lf 7315497035) (lf 68727597867093) (lf 12214255651))))) (node (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 12249124504285601153036) (lf 139104664576213)) (node (node (lf 1812127763) (lf 16643981379) (lf 1812127763) (lf 1812127763)) (lf 3154436111) (lf 9003002018649834406036) (lf 3178773)) (node (lf 7969822190145161576596) (lf 31339772796951) (lf 68725718605853) (lf 3359063)) (node (lf 10738720918) (lf 139100906021021) (lf 7315742763) (lf 9664512016))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 1974473) (lf 136355683942582)) (node (node (lf 10182981059645284720658) (lf 131956025983066) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7583703081) (lf 53332287348809) (lf 3260709)) (node (lf 50031738740763) (lf 8120639543) (lf 139103322218709) (lf 3490145)) (node (lf 2214830097) (lf 811075) (lf 132507057873101) (lf 123155503644696))) (node (node (node (lf 2885804043) (lf 102266795671606) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 102157552558725185994768402) (lf 1711436585663037532)) (node (node (lf 47832446984211) (lf 16107044965) (lf 47832446984211) (lf 47832446984211)) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3326259)) (node (lf 120409073901723) (lf 1531963) (lf 63229100089443) (lf 3391859)) (node (lf 1008894837821505680) (lf 117661167575174) (lf 843823) (lf 123155772080156))) (node (node (node (lf 17043571204103) (lf 123157785346106) (lf 17043571204103) (lf 17043571204103)) (lf 7315365933) (lf 1744981) (lf 3195139)) (node (node (lf 118208171532423) (lf 138554169589866) (lf 118208171532423) (lf 118208171532423)) (lf 7852171315) (lf 1558295504352788506) (lf 3408193)) (node (lf 121508719730843) (lf 1548349) (lf 7047274535) (lf 3416479)) (node (lf 1417385) (lf 58829979607051) (lf 1666395641519685682) (lf 123155906297886)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 819747502366670982) (lf 13758980237) (lf 139104933028021)) (node (node (lf 5570453523) (lf 15369683030) (lf 5570453523) (lf 5570453523)) (lf 96768768688294) (lf 1540279456911376406) (lf 3391773)) (node (lf 1269787) (lf 1396146674501828630) (lf 53332555702301) (lf 3539287)) (node (lf 18144022470673) (lf 1135011022429913260) (lf 130307900334283) (lf 136349106503696))) (node (node (node (lf 40134926016521) (lf 11677491246) (lf 40134926016521) (lf 40134926016521)) (lf 12416524425) (lf 1974417) (lf 1693419988130267192)) (node (node (lf 117108525670547) (lf 15033213024) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 66526426882073) (lf 3309863)) (node (lf 87421711769739) (lf 8120639529) (lf 139103322218653) (lf 3195235)) (node (lf 6509830169) (lf 1745097) (lf 130307900154029) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 123157516910646) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 118211795902611) (lf 139104664527069)) (node (node (lf 84022336846697872777953286) (lf 16643981413) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 133603213615283) (lf 136904298930377) (lf 3506487)) (node (lf 8043492070650799079562) (lf 1414163272303001626) (lf 827491) (lf 3342709)) (node (lf 352291) (lf 7047159881) (lf 7584194609) (lf 131951865233436))) (node (node (node (lf 9961448974183116652550) (lf 128655343566906) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 15906218155) (lf 7852499029) (lf 3293443)) (node (node (lf 7896026205551489900690) (lf 136355683172466) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12416622771) (lf 120410684874907) (lf 3522881)) (node (lf 8117414157133615939732) (lf 8389107771) (lf 1908841) (lf 3383707)) (node (lf 1876141) (lf 129207314784459) (lf 16443662515) (lf 128653464518686)))) (node (node (node (node (lf 1543626759) (lf 15704342563) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 15906611405) (lf 9150688575524852891828)) (node (node (lf 10403111059) (lf 133055269191766) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14430134471) (lf 3408159)) (node (lf 50029859676187) (lf 100617327796375) (lf 123709890978005) (lf 3440987)) (node (lf 2214846489) (lf 175925887434800) (lf 129758144512202) (lf 10200834072))) (node (node (node (lf 92919001391241) (lf 11677769774) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 16175079625) (lf 16712114393)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 797232803100295312) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 120407060603027) (lf 136901614297269) (lf 9298167940976408625308) (lf 3342697)) (node (lf 123705863954589) (lf 1876181) (lf 8855504637150434525356) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 128655075131446) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 87421443301511) (lf 15704342630) (lf 87421443301511) (lf 87421443301511)) (lf 133603213598867) (lf 9150593986187843240136) (lf 3359035)) (node (lf 8043618172539877081226) (lf 103916399583387) (lf 1876195) (lf 3424633)) (node (lf 1400995) (lf 1646791) (lf 16175177905) (lf 10603487262))) (node (node (node (lf 97316510998665) (lf 138550948364346) (lf 97316510998665) (lf 97316510998665)) (lf 15906349229) (lf 16443416787) (lf 3482023)) (node (lf 1253401) (lf 12685090997) (lf 120410617757850) (lf 3260741)) (node (lf 1288047087694594070) (lf 4094009373) (lf 66527500509225) (lf 10939924496)) (node (lf 30239724216359) (lf 129207314768011) (lf 1099011914909499570) (lf 138549069316126)))) (node (node (node (node (lf 10134560903) (lf 16241279011) (lf 10134560903) (lf 10134560903)) (lf 89464347826477860678582280) (lf 1843405) (lf 2039991)) (node (node (lf 14161240211) (lf 14630559834) (lf 14161240211) (lf 14161240211)) (lf 7583703087) (lf 972895731106496662) (lf 3522847)) (node (lf 32437673615379) (lf 1515577) (lf 121510733455517) (lf 3318163)) (node (lf 6509830175) (lf 1441184869865881632) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 1080987069563076752) (lf 136905641238745)) (node (node (lf 47830836387863) (lf 835685) (lf 47830836387863) (lf 47830836387863)) (lf 63225610018867) (lf 123709622509769) (lf 3211569)) (node (lf 102815008776339) (lf 833265998702641304) (lf 193520556802080) (lf 3211631)) (node (lf 88521223381137) (lf 12027736542807803314182) (lf 925799) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 981902380739747986) (lf 1139544861982818492)) (node (node (lf 118207768879239) (lf 16912449638) (lf 118207768879239) (lf 118207768879239)) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 103366643826842) (lf 7047274595) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1908937) (lf 64329148555315) (lf 102265185058846))) (node (node (node (lf 1204243) (lf 835651) (lf 1204243) (lf 1204243)) (lf 26941189316623) (lf 14564368533) (lf 3211529)) (node (lf 84628054252200188107210760) (lf 16443220149) (lf 68725987057755) (lf 3424585)) (node (lf 87971601793174) (lf 103916399665309) (lf 1080992018976014504) (lf 117657408552976)) (node (lf 56628540137479) (lf 5167996941) (lf 68727597867061) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23d6154829f0ef1 0x107247bc3dd0771 0x170441d48f987ae 0x171c41f48fb91b2) (w 0x1a5247dc8fb0b7e 0x23fe37288fd8ede 0x12d43d5490182ee 0x24163b786e49207)) (q (w 0x1eba483c8ff0735 0x242647588b7096a 0x67c485c12702ed 0x243645587f510ea) (w 0xe74377c67b0ddd 0x237448188b2921f 0xe7433c86ec9207 0x1d643ab49118d3a))) (q (q (w 0x219a48ac6e91227 0x16fc4594917824e 0x131626283b89233 0x1c9235dc76f0d75) (w 0x24763ab891b8eb2 0x150248fc6310a82 0x16fc3f64921833e 0x228c093886c9247)) (q (w 0x249e47e8720924b 0x18c2494c76f0ea5 0x1dbc390492b8662 0x24be2df88ea925b) (w 0x1c8436bc76f0dad 0x1aa2499c3511263 0xeac0ef86f90e3e 0x246648c88b6926b)))) (q (q (q (w 0x1b2249bc5bf1121 0xfc427849299252 0x24ee20488f69273 0x108e21184290771) (w 0x23ac49ec5bf11b9 0x250633d869e927f 0xd824a1c24b0529 0x16fc3c34945821e)) (q (w 0x229c28087ce928f 0x252e09681849293 0x253635e87430d35 0x242a4a7c3bb0839) (w 0x254e0cf8951819a 0x6124aac36d0f9d 0x22da4abc187012e 0x92c3ef49598b7e))) (q (q (w 0x16fc438495b8fb6 0x35c0c3495d90da 0x16f42e188d892bf 0x258e093817892c3) (w 0x1e0a49dc93b0839 0x1f0a4b2c19f0336 0x22243d185010366 0x150429f84a9096a)) (q (w 0xb5c00849678316 0x6f40c3496983b2 0x1b063af86c092d7 0x25b60ef82c50d42) (w 0xc324b7c0e90311 0xdbc1cb4971864e 0x66405e817a92e7 0x9b4137865892eb))))) (q (q (q (q (w 0x25e636b86e492ef 0xdbc1cc897b869a 0x1d4437a497d833e 0x165a4bfc3ab0e3a) (w 0x23fc0bd49818b4a 0x1d9c39149838736 0x36c0c349858eca 0x20c406d8182930f)) (q (w 0x36c42549898fb6 0x424c5c18301b2 0x19f43b1498d9012 0x264619c8102931f) (w 0x1bb44c9c7290e4d 0x1b324cbc53f132b 0x1b3618886758cea 0x14fa34ac98f0d29))) (q (q (w 0x1d9c3734999924e 0x26761cd899b8eca 0x267e09b813b0021 0x1c844d0c76f0e25) (w 0x269633c86dc9347 0x1a5c36cc7670db1 0x26964d28718934f 0x267e401899f10c9)) (q (w 0x4e4406c80d0021 0x267e4cf813d026a 0xe6a4d4c9a10ec5 0x20a400849ab932e) (w 0x20464088010935b 0x1a9a401c8030021 0x29c0ef86890e82 0x149c21283b8814f)))) (q (q (q (w 0xee24d7c5450a56 0x134426589b1883e 0xee24dac9af1367 0x13124dbc52b0a4e) (w 0x26541cd44c5897a 0x19de33b86bc9373 0x5460a9800b02a1 0x18c20a9c76f0d91)) (q (w 0x1bbc1cd46bd922a 0x26f60a986e49377 0x19e436749bf8622 0x270e34e83111383) (w 0x27162ad855d0cad 0x1a644e3c7590e15 0x272e3b787069393 0x19d434c49cd8ea6))) (q (q (w 0x1ffe3ff8010939f 0x274642583271131 0x21724e9c5210771 0x2756427884b0952) (w 0x1d924ebc9cb0e41 0x19e434e49d98ece 0x1a7619388ba8cf3 0x1d8435149db909e)) (q (w 0x612369c1df0da6 0x19b436149dd8286 0x7ca336c6a7058e 0xeaa404c88f1012) (w 0x157432c49df8de6 0x20a40f949e18ab6 0x19cc355482991aa 0x1c1c247467383be)))))) (q (q (q (q (q (w 0x278e1f984f48d57 0x4fc4f2c0d10305 0x27a6029835c93cf 0x16724f5c1430311) (w 0x1b6436549ed8496 0x26da4f8c34f13df 0x1d9c38a49f3886e 0x138c4fbc70913eb)) (q (w 0x27ee22284e293f3 0x1fba4fec42b11d9 0x228a4ffc7f10b7a 0x280e46d8a01888a) (w 0x28161b7836d0fa9 0x281e436836d0f95 0x28263e8836d10e5 0x282e3dd837b1089))) (q (q (w 0xcca506c91102f5 0x42369c8cf0da6 0x151c3f74a0f8ff6 0x45c44e4a118fe6) (w 0x9241484a138f8e 0x8360ea820c942b 0x285e2ed83df0b01 0x28662e185bf11c1)) (q (w 0x21b43f681150f95 0x2876164835c9437 0x238647085c5107d 0x23842e085bd1079) (w 0x20c4254884291c3 0x20d42e288b4943f 0x22f4283889c9443 0x104c2dd4a238f8e)))) (q (q (q (w 0xecc21f4a258ab6 0x7a41a14a27875e 0xa741ce4343868a 0x1d263ac8748868b) (w 0x1d12514c40907f1 0x104c2dc4a2b8ede 0x8c60f582310bb6 0x28b606d81b30305)) (q (w 0xe62105c2230415 0x28c63258a2f9336 0x10723a2c98f0e89 0x38c008498f878a) (w 0x18844744a3381ce 0x156c2dc4a35912a 0x28de31088da8b73 0xbdc1af4a399122))) (q (q (w 0x1b941cc4a3b85de 0x28fe4bc834e947b 0xc350875f0cc5 0x15bc3174a4183be) (w 0x291625a86309487 0x1d1a523c5fb0fe9 0xf8c01d47478ece 0x292630e889087c7)) (q (w 0x291c3fb4a4b91ba 0x186c30e8896948f 0x23bc3108898949b 0x188c44b4a4d949a) (w 0x188442d4a4f9096 0xa527ca4f0c4a 0xf1a331c6650cc6 0x17ec2f3466587ae))))) (q (q (q (q (w 0xc44494863294a3 0x1996332841c9253 0xa54149826b04a9 0x14de23a853694a7) (w 0xa5252ac3670731 0x294c52bc1d503ae 0xc9419387b294a7 0x296e4bc835094b3)) (q (w 0xc9c4154a5d8732 0x298621383b894bf 0x13d422584170b76 0x19ec36f4a6389ee) (w 0x1b7e2fd864a8cf7 0x1532522c32b1489 0x1d8a532c1db0aae 0x1542cf4a678dae))) (q (q (w 0xfc420e4a6980a6 0x165c1378a6294d7 0x188453283f10b3e 0x29b6193839c94c7) (w 0x1792537c5a50b31 0x8d414a4a718bf2 0xa41494a7383ea 0x29de125829094eb)) (q (w 0x29e62fc83670cb5 0x195a53dc9ef0619 0x18744254a7d8b4a 0xb0c2f44a7f8c3e) (w 0x2a0e30d854c9503 0x274a542c6230a99 0x2a1e27889d38a3a 0x26f61cc89bd061d)))) (q (q (q (w 0x131626280d5093d 0x274a544c14909e5 0x2a2e20e84f10782 0x2a3613782730521) (w 0x9b4547c2710521 0x2a4e11082909523 0xa541108025041d 0xb0c1a74a958522)) (q (w 0x147422884f0952f 0x17dc17882d89533 0x118254dc6230cb6 0x175c2db4a9d88ee) (w 0x2a86240865c953f 0x1bcc382c75f0e09 0x2a8e14b82928de7 0x23d441f829d0f15))) (q (q (w 0x23d60128188907f 0xae222bc45709ed 0x12fc1dc4aa583da 0x9c41c644b98972) (w 0x133e26783b8897f 0x18c2553c4750771 0x2aae2fd8aa9895e 0x26c2556c24d0529)) (q (w 0x1e6400849b1884a 0x19f43b1864c8f33 0x194c17f86188cfb 0x7860f080108c33) (w 0x1512557c4370771 0xeb41d984d90822 0x2ace16983649563 0x195a55ac3dd0a89))))))) (q (q (q (q (q (q (w 0x4743e14ab788fa 0x6f40c24ab99112 0x152e2ab854a9577 0x279a4dcc9b90a79) (w 0x146432d4abd8376 0x2b0632d8844957f 0x1232336c66d03bd 0x249c29e4ac39392)) (q (w 0x2b1e05f8176958b 0x1a5a564c37106a1 0x269c0bc4acb8ece 0x2b361b7819b069e) (w 0xd422a6c6210a99 0x9dc32b4acf934e 0xc3c4e7817a95a3 0x2b561bd839895a7))) (q (q (w 0x1c4a35ec6bd0731 0xd9233ec4df0cfa 0x2b5e0a384f70b2a 0x123c56cc9d70a81) (w 0x2b761b7885e95b7 0x242c38acacb0e29 0xee2565c12709ca 0x133a56fc4d10996)) (q (w 0x10c455744cf8992 0xbd417f835c8863 0x2b864938540955f 0x4540bb4ae382f2) (w 0x2b9e27f84e495cb 0x14f2549ca930529 0x2bae2718ae99346 0x1c642f187290e95)))) (q (q (q (w 0x19c4371870095db 0x165a577c00307d2 0x2bce1f68af18b56 0x61257ac1b9030d) (w 0xfd42cf4af78266 0x5fe0dc817e95f3 0xc3a4e0c9c10e19 0x273c1874afb8576)) (q (w 0x211257fc17715fb 0x3043cd4b018b4a 0x246c29e4b03899a 0x15b4189470b8e16) (w 0x33439387290d9e 0x2c1621788fa9237 0x832570cae102ed 0x2c0447d4b078442))) (q (q (w 0x21141c387ba9603 0x1aaa584c4ff0a02 0x1aae390891b0ede 0x13e427f8b091581) (w 0x334355853c9237 0x2b0605a81088d57 0x18c237dc6fb0755 0x10ac47d4b0b94be)) (q (w 0x2c3e2d288fa961b 0x1b22588ca5f0c5d 0xc3c29e86c9925a 0x2c4e4cd864c925b) (w 0x2c561b781af0732 0x20ac52f819f1259 0x14ec4c28646925b 0x17e4303884509fe))))) (q (q (q (q (w 0x1aae0ce86aa962f 0x2c661ae836f1059 0x2c6e31083c70839 0x14fa386c7290e19) (w 0x168458b4b1d9262 0x2c7e5868834962f 0x2c4a58bc833162e 0x1eec5058ad50a0e)) (q (w 0x15140e0818b14be 0x287c25788350f36 0x181c2408845162e 0x20c431185a108fa) (w 0x20cc30d88430c42 0x1cac3778ad4962f 0x14f452f87bb1643 0x2c8e0c1818b0366))) (q (q (w 0x2c8c3ed80cd1259 0x1fec008809d0132 0x24b627f82bb1056 0x20b43cd832b1629) (w 0x13fc1fa8969125a 0x20c4311882b0b42 0x1884419861b1086 0x20d42c78b170bee)) (q (w 0x1b42496cb1b1602 0x2c3449646d18de2 0x24b450f8b1e925b 0x2c6c1f8861b0c42) (w 0x1ca43b5864c925b 0xdc41a74b018e4e 0x2c6e2158834962b 0x2c5e2408939162d)))) (q (q (q (w 0x2c7e0c480270839 0x2c7a591c0d71645 0x167c3ed825106b2 0x1fec15d85f50d56) (w 0x20c4311882b000a 0x1aae310861b143e 0x1aac2fb85911631 0x1ca43b5864d06ce)) (q (w 0x10bc29d87790e4e 0x16942d4884509fe 0x2c5c41d85a111f6 0x20d450f8833125a) (w 0x2112355c6210c36 0x13e427f891b1536 0xd9c4a2491b8ff6 0x1dac389864d15ce))) (q (q (w 0x1c9c39087290ede 0x1f6c4af879a928b 0x14f40c5819f035e 0x186c50f8833128a) (w 0x159c4b849458c42 0x1d9c3aa86cb0c66 0x297c1b7864d0eca 0x16944228945105a)) (q (w 0x17dc15d891b11f6 0x1aac1f2858f0b26 0x20ec2d08835143e 0x210c311882b000e) (w 0x20cc4968b170c36 0x9422c7cb0d0c42 0x1aae2fa859f06b2 0xd9c1b8835d1059)))))) (q (q (q (q (q (w 0x13e4580853a8ecb 0x17dc2c8876509e2 0x287c47d85a90d56 0x145c42287bb106a) (w 0x13dc2788a990a3e 0x188400285a10ff6 0x163c4968b170c36 0x23ea28bc58f07e2)) (q (w 0x20e428b83b90b4e 0x163e4d1853e8a2f 0x43c0ad816f0f75 0x5da0adc18b06ce) (w 0x271c2464591819a 0x1bd41d546ab8e4a 0x441fa841c8deb 0x1c8429d4765878e))) (q (q (w 0x1c1e383876f1237 0x2c8c0c5810f15d5 0x3343cd87db12be 0x1d94383848d0182) (w 0x13fc418882b0ff6 0x20cc58d8843143e 0x21141dc845508a2 0x186c47d85a50b4e)) (q (w 0x145c22086230c42 0x181432b44559072 0x1d96564882c8a2f 0xeaa3b7c12709c9) (w 0x28cc0c346f98df2 0x26243ed87bb025e 0x1fec0c5819f0356 0x1bcc1d547fb8912)))) (q (q (q (w 0x1c6639487188de7 0x1c4a496c14b09ed 0x3341874713920a 0x25160308170920b) (w 0x14f24c4c51d0cad 0x56c3254a339642 0x1c5c3b4853d15ce 0x5520adc4ff0e4a)) (q (w 0x24541cc4a998366 0x195a564c6331537 0x2c663038b178a4e 0x176a58dc6571089) (w 0x18cc14b8b1f8ade 0x2c8652f81b1073a 0x1c9c39486ed0eb6 0x1de427f8b238a76))) (q (q (w 0x188450f88fb085e 0x186c4218b0d106a 0x2c8a592c4550c46 0x2c94422865709f2) (w 0x115447d842f0ef2 0x20d450f88430c46 0x2c8e310861b161a 0x16443ed8ad70ec9)) (q (w 0x1ca437886dd0d3e 0x43c0d487270e56 0x14ec3dd82350bea 0x16742cb84f70ef2) (w 0xfc421784f90a3e 0x23ec4c488451272 0x20d450f8b231066 0x20ac30d8455161a))))) (q (q (q (q (w 0x1a7e31088310c46 0x23ea393c9b70cad 0x20e434f83b90842 0x1d643ab8b0a8d3f) (w 0x21141f8883302b6 0xee430384850902 0x2c3441a8a1f0812 0x17e42f5859707ca)) (q (w 0x188c22a88390d3e 0x56e310861b1086 0x152a2f5ca670c95 0x76416f454b83b6) (w 0x185e2ae861685bf 0x94216ec1d905b9 0x75c12a425183ae 0x94e0eb825284ab))) (q (q (w 0x1852107c1d5041d 0x76416d46158aba 0xb660ec82d885b7 0x15fa2dbc55b0b6d) (w 0x156c2dd457f8ab2 0x16d62ad85b48b77 0x82a2c0c5590b01 0x76c541420b83aa)) (q (w 0x1d5e0ed8a848d3f 0x153230cc4810c31 0x73c11e454d83b6 0x15e62a88578847b) (w 0x8fa1f4c3a307d1 0x1554301423f839e 0x18062aa86008c07 0xb12163c1d1058d)))) (q (q (q (w 0x154c2d142c583a2 0x11261d284488b47 0x802223c3a5088d 0xe841df4201839a) (w 0x15260e98548877f 0x2a523b2c55b153d 0x7444b64a5794ae 0x1b4e41186d292db)) (q (w 0xa541c3a315dd 0x19c4001466f8cde 0x199e33380028ce3 0xa334c6690005) (w 0x1a840ef40038cd6 0x1a8635181de8cd7 0x77a351c6a503bd 0x1aa40ef46a58d4e))) (q (q (w 0x1a9e359821e83bf 0xeaa10fc6b1043d 0x1bfc1ea43ab8dee 0x101e381840687ab) (w 0x1a3a2e4c73f0b91 0x1d6410f468f8ece 0xf563ac83d4843f 0x1a9a342c7430d09)) (q (w 0x1ca434846a78e86 0x1a36378868c8d23 0x1cb2349c6f10d25 0x1d7c35646a98ebe) (w 0x1ac63b0872e8d5b 0x1a82333c7610ccd 0x1d4433446a18ec2 0x1a8e3a886a28cd3)))))))) (q (q (q (q (q (q (q (w 0xa359c7510de9 0x1d0435240038e82 0xeae3a083aa8d4b 0x19ba378c71f0e21) (w 0x1c7c37c466f8e3e 0x1ae637186b88deb 0x19c2363c6e30d8d 0x75400846718dc6)) (q (w 0x7960f2801083ab 0x420edc1db0021 0x76400841d783ae 0x78e0f1801083b3) (w 0x42371c8050021 0x205400846f78fb2 0x1bfe41080108df3 0x42381c81d0021))) (q (q (w 0x209400847118f72 0x1ca640c80108e3f 0x7ca008c7770021 0x340f940098012) (w 0x3e00781f2801b 0x7ce2a783a70a91 0x1d922a4c55d0c31 0xa40ea46198826)) (q (w 0x1cbe2e1883c8e5b 0x2c5239fc6d9069d 0x299c3244741823a 0x3400481d88e87) (w 0x1d661b683988ea3 0x1d7e2b985751269 0x94a3b0c26d0721 0x1d961b2835f04da)))) (q (q (q (w 0x1232362c66f0d89 0x20ea3b3c631139a 0x1cfc34b47778b86 0x1ee6368830e8e7f) (w 0x139a3ecc1170b21 0xde433948058e2a 0x19344d484e4902b 0x207604d845e9033)) (q (w 0x1a56326869502f1 0x18ca410c2970735 0x283a412c39d122a 0x2456006800f0012) (w 0x20b2542c00702a9 0xe643dd836f027a 0x26a4271482d95aa 0x1d9e0608766952b))) (q (q (w 0xdc408e8a950c95 0x178c2c48646952b 0xe622c4c9d909be 0xb0c57f4a9f91fe) (w 0x26764ce864a95af 0x2bbe2fd850706f6 0x16ea585c3870cb5 0x165c2cf8b1584de)) (q (w 0x2c96060848c9647 0x12323b3c32b0ecd 0x29e43184b27817e 0x272c37787530732) (w 0x1bd439d4b298e1e 0x1cd42bc4b2b8b46 0x15a42f147358d42 0x122a597c48b165b))))) (q (q (q (q (w 0x654563494f929e 0x2cc60dd8986832b 0x2cce26280df141d 0x2a5259ac3fd1505) (w 0x43c27a4a958a0e 0x2ce63068656966f 0x138a591c3f11645 0x2c6a59dc1170a0e)) (q (w 0x197258dc5f90bf6 0xbfc30b4b3d85fe 0x2bb657684de967f 0x2cfe32b8b3f0cb9) (w 0x26e248ac8391229 0x2c2432e4b418356 0x95c1a84b4389f2 0x14c429983b8968b))) (q (q (w 0x1fee3fd853e968f 0xe6255bc47b156d 0x99c2d14b49835e 0x168a5a5c6470c96) (w 0xf7c2ed47398e72 0x123c045844887bf 0x11440ad44498916 0x111a5a6c8390772)) (q (w 0x2d3e2f285e3011e 0x2d462d383ef0b2d 0x196a52fc62514bd 0x261429e4a5594aa) (w 0x14f25aac64b16a7 0x2d661cc8b57932a 0x2d2e37a873b1695 0x942379c6f3169d)))) (q (q (q (w 0x13cc32e835704da 0xf5c599849e969f 0x2cce41c8b4f13a6 0x2ccc22584e9167d) (w 0x165c2cc83ef07ee 0x283a599c5a514ca 0x1aac29e4b4f81a2 0x2d6e1b68b408d57)) (q (w 0x2d761b082f105b9 0x26640bb4b5f86ca 0x2d8e09c836096c3 0x283e06f80d5141d) (w 0x2d9627a809f08c1 0x272c5b3c4410915 0x2dae0f985e296d3 0x147e291851f0771))) (q (q (w 0x165c2cf84171629 0x1a8c35a823c882f 0x2c5614b89aa8a47 0x14fa5b6c1b50309) (w 0x169c2cb4b6f9602 0x130c25d83b896e3 0x16bc02982508977 0xee2261c5970b3e)) (q (w 0x23da26ac4d5099a 0x13c22d7c47b0822 0xcf448a48f796ca 0x2d961b78398922b) (w 0xe6a5b9c13709e5 0xfbc5784b7586de 0x16b41c2865c95e3 0xd8404e82dc96ef)))))) (q (q (q (q (q (w 0xe2c32e4b7986ba 0xdc0854b7b8b5a 0xade13582b696fb 0x26e25bfc3e509cd) (w 0x2dec3dd4b8186de 0x13925c1c4f90a02 0xdac3354b859346 0x2e26391853a970f)) (q (w 0x5da5c5c9950a81 0x264c2a04b8d817a 0x2e4620883b8971f 0x246a5c9c4f9166d) (w 0x17c03e4b9589fe 0x1f61c3853480bf 0x23da5cbc5b30cb1 0x2e6659184170766))) (q (q (w 0x12323bbc7771079 0x108438383b91606 0x20e422288fb07ba 0x24e2383c8310942) (w 0x16bc1dc8b0388e6 0x20f45a88b9b87ba 0x1c1c41985c311f6 0x187434f883b1056)) (q (w 0x210441a88390c3e 0x2e762d786568e0f 0x2a0c37e83a9077d 0x7402680870ce2) (w 0x123424584df09c6 0x21e1378250809b 0x1afa1d4c04f06a5 0xe32155c2ab0d42)))) (q (q (q (w 0x29942cb46bf85ee 0x120423b8938973f 0x2c962558b249743 0x2ce64e98b390771) (w 0x19025ccc3f11731 0x8c0844ba38bf2 0x24525d2c3c7004e 0x191c2fc86410676)) (q (w 0x16a42d285d3108a 0x1e6c1f285970b42 0x26844ec8b2509be 0x14fc39087231396) (w 0x23ec21787790362 0x187c41588390d3e 0x1cbc30e8831088a 0x147c27a49159076))) (q (q (w 0xe644168a0b174f 0x6c429f872b0dde 0x21145d08641063e 0x16942e987790772) (w 0x104c47d842f084e 0x20e434f83f10b2e 0x210438389151066 0x1c1e41d872f106a)) (q (w 0x17ec31685cd0c8d 0xee42d58b3e905b 0x136222804c922b 0x2e544e58a2b165d) (w 0x2daa505c4450bf6 0x2e542e48a2b0d62 0x11142e585fb1416 0x1ac61f28b9e8b93))))) (q (q (q (q (w 0x20b2505c47b1605 0x1c8c39289d91226 0x17441ce482d8a76 0xfb45b845d18c66) (w 0x26164c2864a9607 0xfc449c8441129d 0x2cbe05680a2929f 0x14d248ec91d0a79)) (q (w 0x16945904b6b875e 0x18c2590c5fb108a 0x1bbc4898b2114be 0x14ec3bc872b0e4a) (w 0x210c47d8625085e 0x1de641a88410e0e 0xa8e15182a70ce5 0x127a52fc7210ff5))) (q (q (w 0x2dc62208b218836 0xfd44198a0f09be 0x16841fe859707e2 0x20bc41b86471696) (w 0x210c2fd85cb0b06 0x1dac4c987fa906f 0x211452f89a1106e 0x2c423fdc8390a9a)) (q (w 0x20ec3128aed0abe 0x20cc26f87171226 0x11d403e8250906f 0x17e458d865912ee) (w 0x106c24f8441106e 0x165c1f283f5141e 0x1fec2d28b330b32 0x1e6c25884b30942)))) (q (q (q (w 0x1de447d8b03096a 0x20d442087071086 0x20ec39788390a9a 0x1de62f0830e80fb) (w 0x2d3a3fdc0cd02f5 0x61c0c2895f025e 0x6ac0cf87bb0fb6 0x20de0c581af0f36)) (q (w 0x20cc2d083f1173d 0x27642c185c90c8e 0x29f22e4c8410e46 0x178a507c9d31742) (w 0x20cc222804d0abe 0x108421383b9141e 0x244c31685c9108a 0x1fe441788390e4a))) (q (q (w 0x28ac4d089cb0b06 0x172629d88411236 0x268422286b109bd 0x20cc21389d28d63) (w 0x210441c87210d62 0x211453e853b0b4a 0x23ec2e485f90bf6 0x287c41888411086)) (q (w 0x1f641a870700fa 0x1dda2e4c9d314a9 0x137c419407d80fa 0x1c1e2108a608d63) (w 0x16941ee8ab70771 0x20e6487872a8ff3 0x243e20e80550309 0x165c5a683e50d61))))))) (q (q (q (q (q (q (w 0x115422085f31606 0x27d45c4445582b6 0x186c3108a1f08aa 0x109c47d883b0e5e) (w 0x1f641a807d11f6 0x132205c40b154d 0x14f439089cb1342 0x11562548540809b)) (q (w 0x4f453284c31645 0x13e447083f109ea 0x13fc41985110f76 0x130e41a807d108a) (w 0x150439089cb129d 0x1ac603e84f9106a 0x165c2cf85a904a1 0x13d409e813b14ca))) (q (q (w 0x14443dd84f907e2 0x20d403e84ff1066 0x246e39085408f77 0x130c42287bb0eed) (w 0xdbc16189bc8987 0x116e22d8b728f77 0x2d32358c6b10e5d 0x170c41e8421084e)) (q (w 0x20cc261883b11f6 0x1f441a884509fe 0x16641fa82508987 0x2e0c5a188458b2e) (w 0x23ec397894f8b4a 0x20d4419883b14ca 0x122a4dec07d0986 0x1c343a54a5595b2)))) (q (q (q (w 0xecc2d88b3e94bf 0xfc4587859694c3 0x26f653284c3137a 0x1cba553c4130771) (w 0x56a397c83b137a 0x253c53e85f1084e 0x130c39788fb09f2 0x1ddc41a807d1066)) (q (w 0x56e30d8a1e80fb 0x1f2261c6210e5d 0x130c418883b0d62 0x20d439784c302b6) (w 0x56e222848c80fb 0x122a261c12d0301 0x20dc03e448b888a 0x17ec35e407d906a))) (q (q (w 0x1ac64b4835e8be3 0x1242397c0e10305 0xd423bbc4df13ee 0x26dc48a4835934a) (w 0x1f6586807c906f 0x196a48ac0bd15a5 0x107c267494f8c12 0x27de2888b54937b)) (q (w 0x61a50fcb530c8d 0x103c0304ad381b2 0x2c3e08e84e295db 0x2c46012809b03a9) (w 0x21524cec5fb1339 0x13fc5c04b1b8b7e 0x2cfe126859c9667 0xcc441cc8390a81))))) (q (q (q (q (w 0x2d2e12483609687 0x11b41748085014d 0x138c10c826101f6 0xe641cd816102be) (w 0x1c8437786931342 0x1ffa042c36d0e56 0x144451940a7825a 0xdec28889b881f7)) (q (w 0x11b6198885c85d3 0x75a519c24b06c9 0x265c5ba4b4d80a6 0x8d41484b4f89fe) (w 0x29a5c0c35116e7 0x2c4c5ba40a7825e 0x2e0e12783649627 0x38c3ce84ab1095))) (q (q (w 0xcc45ac4b8981a2 0x171c42a4b95896a 0x47c0918670973f 0xcb41ba83989753) (w 0xe64175864a9757 0x296c5ba42eb86ea 0x4943374bad86de 0x268c2704baf8242)) (q (w 0x14a41dc44e18a7e 0x14045ad4bb18a5a 0x62c0c387dc9767 0xd925dac5411242) (w 0x21525dbc36105e2 0x16625dcc8570b86 0x216442b8bbb8bae 0x153442a85bf0b86)))) (q (q (q (w 0x1e725dec29110a6 0xcc41b38301016a 0x1bbc1ce839b063e 0x1664395860b0bea) (w 0x175c0d88bb50772 0xfb43bd8009084e 0x215c20e82b5055e 0x16fc2e1802910b2)) (q (w 0x215452b820f0c4e 0x88414b885d10a6 0x27544278291052a 0x343ff40b5977a) (w 0x24ea5dac853001e 0x24ee1ec83af10a6 0x2ed25dec50115d5 0x43c1a84bb58012))) (q (q (w 0x2f06113828c977f 0x1325e1c3870cb9 0xad41484bc589fe 0x2f261258360978f) (w 0x2d3c5738847021e 0xe6c1b3866110be 0x1cac39086ef1342 0xa5c2eb81b10a82)) (q (w 0x18ec11385809797 0xa4c14885930bb6 0x128420e83e51796 0x1dec215884f0b5e) (w 0x282c426847d085e 0x214c49d84210772 0x2f365cf882a9797 0x2c6c42c4bcb9796)))))) (q (q (q (q (q (w 0x2c6a5e5cbcb1637 0x175c1484bcf8856 0x27b612589ed17a3 0x2b0e2228ac31215) (w 0xa425e9c5d90525 0x2f2c5dc4bd5855e 0x39c07187fe9797 0x2f66068818897af)) (q (w 0xfcc20e4bdb8282 0x2f7e239845e97bb 0x2f86549820f0529 0x170c42b8be3849a) (w 0x196a5f2c00510aa 0x2f945e64be785e2 0x14ee27f853a979b 0x21743ce85fb1255))) (q (q (w 0x14ec42789bd0996 0x1d4c39084a110a6 0xeec250848b1396 0x108442c453b9796) (w 0x27e2495c8550b7e 0x24824fcc48b088a 0x12454149d793ae 0x2fa624a8bca97cb)) (q (w 0x21643fc853b10bd 0x282c42688550b7e 0x214c49d892b0772 0x14ee5f4884b10b6) (w 0x14f25f5c967109d 0x25b25f6c4ff033e 0xe6410c8263011e 0x2dd41a78aeb0c9a)))) (q (q (q (w 0x13fc175812706de 0x2fbe0148294811f 0x1dec423819d011d 0x276420d842f13da) (w 0x1cac39186ef0cf6 0x2f2c250885117da 0x21643fc885f0bba 0x21542e3882b0b7e)) (q (w 0xee4505884d0a76 0x23e49588531276 0x61c0c4824b1531 0x1c01380b509b6) (w 0x1f745f483c70c36 0x20ac5e7884f011e 0x282c29d88550b8e 0x24ec429892b0772))) (q (q (w 0x1922047cbcd1796 0x17ec4c240b58b0e 0x13d404f84f089b7 0x23e0478bb88a77) (w 0xa4a495c3890cb5 0xdbc2f8493b856a 0x27b60db8184930b 0x11cc2794a998262)) (q (w 0x11cc40e4bcb88f6 0x152c2fb8626903b 0x14f44d184de979b 0x50c09f87fe9347) (w 0x2ed64298bb4979f 0x1e745b6895f014d 0x67c0d787bd0fba 0xd7a5f4c18b0356))))) (q (q (q (q (w 0x10cc56f4bed85ae 0x2fa4216884e97e3 0x12ac53f885c97d3 0x15c44124bf3896a) (w 0x12740784571853e 0x89c1074825804e 0xd8404e835c97eb 0x5bc13a806097ef)) (q (w 0x45c0bc427582da 0x17b423b861697f3 0x6a60d487b697f7 0x17925fec9d309e5) (w 0xbd416e4bff8586 0x79c1578a169803 0x301652d839a9807 0xe42603c3250f4d))) (q (q (w 0x302e1388c0985e2 0x7624dfc9bf0739 0x11d45c84c0d8132 0x9525c8c4f709ea) (w 0x294c5f0820f03ce 0x1072607cbe100a6 0x14c5294a299452 0x75c0ea82949823)) (q (w 0x26fe19289be9827 0x30561b681a70735 0x165a60bc42f0f05 0x60a043c59f010e) (w 0xf5c5c84c1981c6 0xfc42cf43d7883a 0x307636b834e9837 0xc322f3c2c30bcd)))) (q (q (q (w 0xbd432c4c1f8586 0xe9c2a78a409843 0x308e13b85ba9483 0x309607280e11319) (w 0x24b4230847509e9 0x1400580f0925b 0x30a623a8460984f 0x1e0a615c1fd1165)) (q (w 0x109c1e34c2d8372 0x30c629489b0985f 0x30ce06880d71019 0x10362cc840d0b3d) (w 0x1232615cc2b109d 0x16fc4604c35819a 0x30e61dc88c9186f 0x166261dc5110a79))) (q (q (w 0x308c1b04c3d8b52 0x1ada611c40d0b32 0x2437f4c3f8cde 0x200a620c8cd001a) (w 0x310e435800d0012 0xa32622c14113c9 0x24623c1d703aa 0x12a45754c49801a)) (q (w 0x310e0078c429897 0xa42624c00f1891 0x3437b4c4d8482 0x1fac00787eb0012) (w 0x19642408616989f 0x104c2dc4c518cba 0x4fc0c44c538bb6 0x315e157829298ab))))))))) (q (q (q (q (q (q (q (q (w 0x13da62cc91d0c61 0xbdc1ae4c5b8142 0x8a4111828c98bb 0x3046608829498bf) (w 0x2de2625c4451895 0x11d422f4c61870a 0x185e550861698c7 0x2a8614a824514a5)) (q (w 0x1662632c5b31805 0x319e12285ad8b5a 0x31a61208a9106c1 0x185262ec2ef18b9) (w 0x14043ea46158c2e 0x4fc408461789fe 0x61a635c8670286 0x12d43d24c6d8376))) (q (q (w 0x14043df4c6f9156 0x16942ed4c7190ce 0x30660968c1898e7 0x2baa63ac0e70311) (w 0x14444564c7789fe 0x196230bc6170f8a 0x1c2c0ad4c798c0a 0x31ee11182928e17)) (q (w 0x250a63ec24b0b3d 0x32060c38c7f804a 0x152a511c6171445 0x27c5fb85f70496) (w 0x13ac6314c8397da 0x321e1028292990b 0x90412481d7189e 0x10e41dc4c898522)))) (q (q (q (w 0x9414944338866 0xacc1578c4e9917 0x26dc4e98534991b 0x323e2408b470822) (w 0x1fb23edc5c70fb5 0x91461e4c918b86 0xb2c0078a651927 0x8a42ed42d585aa)) (q (w 0x325e1148c7a992b 0x2cf62d28b3d14f9 0x323e32c8c8f0cb9 0x326630783810cb1) (w 0x1694648cc910fdd 0x1fba64ecc991937 0x32343ed4c9f8b86 0x1f6c6398c9e8fb7))) (q (q (w 0x1f6e627857d0fda 0x32341284c9d993a 0x16642cb8c7300ae 0x1a7c3f68c9f0b4a) (w 0x32742be81e90fd6 0xbdc64d865884a3 0x327a64dc60f0c82 0x169432c4c9f94fa)) (q (w 0x17a41b38a111943 0x1c5c33d8749069e 0x111408e8b0f0e36 0x274c5a387e50f6e) (w 0x327c3f987eb09f2 0x327e2e986569423 0x1f8c3f982c31421 0x187c30e861b0fba))))) (q (q (q (q (w 0x183c3f68c9b0af6 0x32743ef8251189e 0x9443f585ae84a3 0x183c53e8c9084a3) (w 0xee2128c2510fb6 0x13fc3f247db8876 0x326e1b381709423 0x19723b3c4af0ecd)) (q (w 0xe2c3304c9d89f2 0x12bc3cf4661968e 0x12bc3ce4ca390ea 0x8240154ca590ba) (w 0x12bc3d34ca781ca 0x12ac45d4ca98952 0x1e8a655cca90f66 0x2264656c88b096a))) (q (q (w 0x12ac45c4caf9956 0xf8401d4cb18f62 0x56c52f85e89967 0x89c1494a5f888a) (w 0x38c609422d845a 0xeb41fc88f8996b 0x32e62be8c52996f 0x6225c6c18d1719)) (q (w 0x9246064cbb81c2 0x1c0265ec35f06c2 0x6c43f347018d72 0x18a4b2c9650eea) (w 0x184c1dc406380a2 0xdb40d589aa997f 0x34406b87fe9983 0x1a7e2ab869e9987)))) (q (q (q (w 0x15323abc5570ead 0x9cc30c454d8aae 0x124e249881c8c33 0x309240ec05115d9) (w 0xa41074aed81d2 0x32a66548cac984b 0x2622656c0d91985 0x3845c449898c0e)) (q (w 0x1d4600787509713 0x3192661c0d715e9 0x74c5204c6583de 0xba60d582e89483) (w 0x32e2330c1ef0cc1 0x15443af4cb983ce 0x3bc00380f28ebf 0x3ce16b8c8281df))) (q (q (w 0x2e52601c1ef1805 0x4740424b95835e 0x320e13785b6810b 0x1a0e334868300dd) (w 0x310a662c5f514c9 0x1c0a64c4390d6 0xdec5184cc7800a 0x332e01281869993)) (q (w 0x2a12666c4f909e5 0xfc41eb4a85800a 0x15c1378254999f 0xeb42dc4cd18b26) (w 0x33560fa829299a7 0xb7a617cc2f0839 0x176a66bc623013a 0x300a2acc5590ab6)))))) (q (q (q (q (q (w 0x80c50b4cd984ee 0x1606669858099b7 0xf1a669c12d0e5d 0x199266eca29196e) (w 0x14c1484cdf80ae 0x338e05c831c99c3 0x304a672c12f0309 0x61c673c0e101ca)) (q (w 0x33ae1f88a5299d3 0x33a2676c3710dbd 0x10342dd4ce9849a 0x3c609440d8b32) (w 0x824072831c99df 0x34007871e99e3 0x1992679c8d10012 0x33de0028cf587ea))) (q (q (w 0x33e644e815b1115 0x33ee44b85fb1135 0x18ca67ec5d70b2d 0x25c0a7491d923a) (w 0x3406122828c99ff 0x26a659d89a90c95 0x178a681c09706bd 0x18545cb4d05888a)) (q (w 0x3c0ed46158b66 0x341e2ab8009001a 0x23a2684c2c90ea1 0x22aa685c8ed0bf6) (w 0x22a2686c7d30a0e 0x1b82687c7d10a0e 0x29d420e46e18d4a 0x34462fd885c94eb)))) (q (q (q (w 0x32944254d1390b6 0x52462d835e994b 0xd841c18d0898b7 0xb241ad4d1586ca) (w 0xb4c1ae4d1786fe 0x345e09c8d1685a7 0xe4268cc2d106b9 0x9cc2cc4d1b8592)) (q (w 0x16046294d1d881a 0x33362208ccc8b03 0x14f23a2c7450dbd 0x3044944d1f89b6) (w 0xc3a494c32b095e 0x3943cc4d218586 0x2b4432d4d2381c2 0x87610e893495a3))) (q (q (w 0x3c00680090e51 0x9045fb4935918a 0x3c00481d69a4b 0x171c2e288d69a4f) (w 0x49c08a87c49a53 0x7d411a828c9a57 0x33405e87a29a5b 0x2044280880c9a5f)) (q (w 0x3400780090e22 0x3c00488109a63 0x9541484d33801a 0x49c3db4d35800a) (w 0x45c3df4d37823a 0x82c69a820e9a73 0x2fc425420b8446 0x42697cd2f0f3a))))) (q (q (q (q (w 0x22c46994d3b801a 0x3c00486f89a67 0x310269ec8c1001a 0x7f446e4c41801e) (w 0x3344234d3f90ba 0x3506310862310c6 0x2e326a1c0cd0621 0x91c2d64d45822a)) (q (w 0x351e47f85908b5b 0x352619281970731 0x75a20cc4190b75 0x22ca6a5c0d501be) (w 0x1a45064d4d8b8e 0x11142f34d4f853a 0x1804363874e8bcf 0x196a300c2e7058a))) (q (q (w 0x226c44487c30a4a 0x1eac0cb87ec8d8f 0xdec28389a89aa3 0x11f623e84d89353) (w 0x225241ac83509c9 0x2d0a6a9c8930b7a 0x1e8c4458899195e 0x2d1c5ba889a9aab)) (q (w 0x330439587c30dde 0x355e44784f90a7e 0x224c6acc5c31121 0x13e427a83f11ab7) (w 0x264c29f85011112 0x6c41b3839b0dda 0x10ac445842f0efe 0xa4403e4d5d8f86)))) (q (q (q (w 0xd4411a82391abf 0x29f432b88930c32 0xa3a6b0c10f06ce 0x1f44258d6399b6) (w 0xd441a782390586 0x224c44b827104da 0x2e84303860d071a 0x43c6b0865105fe)) (q (w 0x223c38383471aba 0x222427c86e50dae 0x14fc288889b0a02 0xd9c1cd86ed1326) (w 0x222c217877f0362 0x1f211cc7c30856 0x5e403482ff9526 0x43c1ab81470fc6))) (q (q (w 0x321c2e288309abb 0x195c4c688930c32 0x11dc22983f307e2 0x20246ae8bfd09ea) (w 0x8e443183850702 0x140428888891136 0x23f44c9853f09f2 0xd9c1cd86e50dda)) (q (w 0x6c44478707084e 0x10bc3bf842b1116 0x1cec2d142398f86 0x1dac4c9853e8e77) (w 0x35860d8864b1abb 0x2d226b2c5090de9 0xdd440a4b498662 0x359e2e38830902b))))))) (q (q (q (q (q (q (w 0x257c6b4c12f1319 0x35b66b481849ad7 0x22526b7c1310309 0x142437d4d718b7e) (w 0xfdc2cf4d738a1a 0x35962868d649aeb 0xd7a6bbc5850c91 0x35ee09a8d79859a)) (q (w 0x2db26bec01b0401 0x13c44444d7f8262 0x360609a898c89e3 0x28ca4f2c12d13c9) (w 0x8d41a94d83812e 0x225c67d8bfe9b0b 0x19ac356820097ff 0xfc429d401b8036))) (q (q (w 0x362628887c29b0f 0x224a6c5c5c71121 0x8241494d8d8b86 0x143451586f29b1f) (w 0x1b9425884b309fe 0x1bce1cc85f11462 0x49c6c8cb1d06a1 0x364e0cf836f09fe)) (q (w 0x223c6c98ccf1111 0x198a6cac893046a 0x16fc51c4d978246 0x1b5c4e88a3c9b33) (w 0x365408783510c36 0x28f611a836f033e 0x10ac6cacd991129 0x17743f18a3d1116)))) (q (q (q (w 0x366e2e18a38947b 0x366c51e4d9d8bba 0x165a6cfc5dd10c6 0x13541f886410ba6) (w 0x22546c98b031112 0xc9c34f8a4b0b7e 0x1e8c447897d13a2 0xd3436b86e51a92)) (q (w 0x364e449884b06de 0x225239cc6a30e71 0x368644885bf0856 0xc7c6c94da39116) (w 0x176c44a4d9392fa 0x292c32485bf0b42 0xc9c2fc82970c6a 0x25f46c9839b13a2))) (q (q (w 0x1d8c6d0888b033e 0xb0c1a686d70dca 0xdbc4258a3d112e 0x202231ac2350fc6) (w 0x35da51ec2b3055e 0x190c44c8bff19f6 0x292a5ffc84b06de 0x1d8c5ff86290b86)) (q (w 0xd3436d86d70e92 0x18d46cf88970586 0x218c1b7884b046a 0x22240938ae68c6b) (w 0x16725ffc3e507e2 0x169e2d38d7787da 0x193427c84ff09e1 0x167c2ce85f30b42))))) (q (q (q (q (w 0x1b9c4d089d917fe 0xdbc0cf83990dca 0x364e215888a89e3 0x28e42df889509e2) (w 0x1f8c30d89d10bba 0x2ffc6d144f19126 0x49c1a786dd0e32 0x29942cf83f11112)) (q (w 0x2ffe44b82c306de 0x212a6cfc6d1183d 0x1f8c278889317fe 0x1514294843289e3) (w 0x3686216877e97ff 0x218c31a8d5909e1 0x66c6d0888a89e3 0x13fc29f4635833e))) (q (q (w 0x43c4f68ab89b43 0x22246d08d929b47 0x369644885bf112a 0x114414b8d571271) (w 0x10ac3838a751116 0x36941f88c2f11f2 0x223c1cc86ed1326 0x22442df889506de)) (q (w 0x1e8c0d7888a9aaf 0x25c4c6895f0856 0x355c0c58187030a 0x22442df889519ee) (w 0x369630d89d09aaf 0x43c0c44d579aae 0xd3c6d4c0b91b4f 0xb0c0a986d71a42)))) (q (q (q (w 0x322c04b81d49b57 0xa5c0c381850526 0x1b941cc89730316 0x6126d6c36f1b56) (w 0x36be0878ab90366 0x36bc6d8cb1d069d 0x29d26d9c88909fe 0xfc461785970bae)) (q (w 0xf944af8c2e9b6b 0x222c6d98ae70316 0xd3c36e87190856 0x1e8c6da88891b5e) (w 0x225467b8dad064a 0xdbc4488a650b7e 0x355c42588970586 0x26326abcd591126))) (q (q (w 0x27c46904d5980a6 0x13c46ab886293e3 0xa446458d5889e3 0x35ac3e14d57812e) (w 0x25c0d681a70f46 0x35660c58187030a 0x36ae1cc8dab0dc9 0x2e026d6c24d0b3d)) (q (w 0x164c69a4daf8cf6 0x36ce0fa89709a6b 0x36c26dac0c90cc5 0x36de1b881150a22) (w 0x36e62ee82b31b29 0x36ee1c4838b1011 0x2d1a5c0c6d71701 0x16cc6dec65d07be)))))) (q (q (q (q (q (w 0x370649b88949b7f 0x36f46e1c5a51ab5 0x366c4494dbd911e 0x182432c85a51b37) (w 0x36ec2ee82af1012 0x37162ee8d951b72 0x2d1c32b86070e0d 0x36544478dc307be)) (q (w 0x226c6e28dc78bba 0xa5c11c4dc589e2 0xae4038806e8473 0x1be13d82710472) (w 0x202430485430cb5 0x365415a82af038e 0x11c333868100de 0x5e41a880c30192))) (q (q (w 0x1b9447e86d715ca 0x201c43c8db90736 0x4541b685dd1096 0x226c14b87e30f86) (w 0x1be4318dc509e2 0x41c081802107c5 0x293211cc2f705fa 0x142c37d89210966)) (q (w 0x26d44458cc10a1e 0x30c06480470ce2 0x264c572817906a2 0x1b9437688fd0dae) (w 0x223c44688790736 0x4541b685dd100e 0x226c425806f052e 0x1f8c6e287c309e2)))) (q (q (q (w 0x2e04372406f90c6 0x142e1ef89d287c7 0x36941f1c3e30731 0x218c3e1811506da) (w 0x1be3f18dc500de 0x226c287cdb91b75 0x181452288988ccf 0x1a06333865b0bf2)) (q (w 0x244c48588890a4a 0xe7437286e911fa 0xa5c192889b1116 0x18246dc88089243) (w 0x365632e865b04e6 0x2484297850f8a1e 0x2e32490c84b1136 0x4541ca86e511fa))) (q (q (w 0xa5c49087c306da 0xe5642583250fc6 0x24862788dc71135 0x24826dcc12716c1) (w 0x1e8c3f18d2f072a 0xe5643184f100de 0x2e3447e86e51a91 0xe543e1836d022a)) (q (w 0x212c431806f0f46 0x31cc6c6406f8fc6 0x89c44885bf112a 0x36ec4a78808872b) (w 0x37162808b0e929f 0x224c6e4c58b0bc9 0x202432d8b3d0bf2 0x225415782b31b76))))) (q (q (q (q (w 0x1b5c515834d126e 0x225c161839b0dca 0x180a6e5c2971096 0x196c44d460388d2) (w 0x85c00d4dcd86ce 0x18bc4b88d210ace 0x201c446889913a2 0xdac42588970586)) (q (w 0x15ac525401b86d2 0x11c0bc42178c52 0x324520812306a6 0x307c18983230186) (w 0x17e42f2801b042e 0x1b5c51589131b9a 0x1b9437488fd02a6 0xdac42588970586))) (q (q (w 0x2dec6a9401b86d2 0x16fc5254217855e 0x202415988950ad7 0xc9c32d860f042e) (w 0x212c00d839d13a2 0xd9c14b889b04f6 0x6e44d8dcb0fc6 0x1b1c6df860f1011)) (q (w 0x307c6dd889513a2 0xa340fa8395126e 0x2e041a68127046a 0x226c44781530dae) (w 0x56442588970586 0x36ec1ca8292842f 0x15f42ed46c78cb6 0x29066de8dbb0ca2)))) (q (q (q (w 0x27443638937112a 0x218c10b86e50732 0x370210bc4f11136 0x1974278889b1b86) (w 0xd9c5bdc4f11136 0x13c4431801b042e 0x107200dc06f0fc6 0xa44612820f1a6a)) (q (w 0x13c444d8293072a 0x13c444d865712ee 0x9bc32e42178522 0x85c307880904da) (w 0x226c14983950522 0x1ccc0f9421789e2 0x22542de85bf0546 0xe6410b89d092ef))) (q (q (w 0xd3c36b86e51042 0x45442588970586 0x6c43187c306da 0x225a00dc06f0fc6) (w 0x212c43182c300de 0x45439f8d4480df 0x222c0938db0842f 0x1f8c292852f1112)) (q (w 0x45451f473f89f2 0x3240208662947f 0x45457281790186 0x19e40b082610cd6) (w 0xc841a786dd0d22 0x21e41cd83990646 0x13e44258807111a 0x1cfc3e18a3f022a)))))))) (q (q (q (q (q (q (q (w 0x26943b740418fc6 0x198c023804906a6 0x5dc0bc80c30192 0x110c25b4261824e) (w 0x27d439084e30a7a 0x225c130869711fa 0x19ac0ef86f10c36 0x21e44e883270646)) (q (w 0x3dc4258807111a 0x225207bc1270792 0xa94153877f0876 0x223443c82610cd6) (w 0x3dc1ce8999100e 0x14bc444888b132e 0xda43e18525168e 0x223c020836b06da))) (q (q (w 0x10627c87e31096 0x14bc4448db91115 0x85a07bc4f90a4a 0x34bc07b87c306da) (w 0x1bc00d80410f46 0x13c444d884b10c6 0xac44a7401b8fc6 0x18d400d4041855a)) (q (w 0x199c6ca401b8fc6 0x218c42582c3112e 0x225a037c4f11136 0x218c42582c31242) (w 0x1a04445406f80de 0x43c0c240f79136 0xe6c37286d7069e 0x371c10bc1b3052e)))) (q (q (q (w 0x226c00d886300de 0x2dcc1a6426189e2 0x29044bb85e4854f 0x1b941cd86c70bf2) (w 0xa9c36d86d70e92 0x22346d589d10642 0x1bc10b889b100e 0x225c43184f10036)) (q (w 0x225a037c84b04c2 0x226c28782179b56 0x1e8c192801b09e2 0x986431884b00de) (w 0xc941308921042d 0x212c431806f0f46 0x13242a2406f8036 0x35ac0b742178862))) (q (q (w 0x3072130c9e50162 0xe5c44586e51b46 0x9843d18325035e 0x225c6dd88090586) (w 0xa5c02082ad0562 0x62c6ac877f15ee 0x27944af8d6c8083 0x1bc0208dc684c3)) (q (w 0x226c00d88631096 0x355c0c2404189e2 0x368c05c89f0854f 0xc940d7888b12d6) (w 0x225c16182610f46 0x35643bf8af70082 0x212c431806f0316 0x6cc13040418036))))) (q (q (q (q (w 0xee2130c01b00df 0x2ad430286071562 0x223c07b865b036e 0xe7437489131136) (w 0x3de3d18325052e 0xa541e4c10f1b09 0x307c05c81f50312 0x3dc44b82c31a42)) (q (w 0xe7437281530dae 0x3de3d18325052e 0x1b3a221c5f914f9 0x23d410744b7971e) (w 0x1b2c36c8353021e 0x8d40fa8395183e 0x225c16182910526 0x3dc3d183251242))) (q (q (w 0x6c130804106ce 0x218c42584f11136 0x986153818681ef 0x10cc03c847f02e5) (w 0x6bc44582a78a8a 0x62c447806f0f46 0x62c1308d590efe 0x6c020836701ee)) (q (w 0x3de53e8d5a8083 0xe32130cbf10a89 0x2a4444a8893167a 0x226c44889370b86) (w 0x1065bd804109e2 0x26da1cac6050cb5 0x226c44784c98872 0x2932287c04109e2)))) (q (q (q (w 0x19ec1cc8a97064e 0x6ac29f872b0dde 0x26dc4e9888b1572 0x1f0c27c888f07be) (w 0x1a064cb83988ccf 0xe722b5c6290ad5 0x13e414b86c7932e 0x1e8c297888b035e)) (q (w 0x367c51c46cb80de 0x1bc629e85c30e56 0x32bc2bd820b0c81 0x224c14981f50de2) (w 0xf7c32785a50b66 0x223c5a384f907ba 0x1b2c297888b035e 0x212c03787a3064a))) (q (q (w 0x13c444d801b0082 0x222a00dcdc110c6 0x1f0c02084f91982 0x82e14b88630036) (w 0xb40fc8575043d 0x8f2016c6a30cd2 0x274401686b50b86 0x96c30d88911132)) (q (w 0x225c15e82c10086 0x2a5c1a8834f02c2 0x1b9c37486d70d1e 0x1dfc0d38c150dca) (w 0x82c28c850f1572 0x201c4468879052e 0x13c444d827b1096 0x1f0c1b6804109f2)))))) (q (q (q (q (q (w 0x1a02016c8630036 0x10427c888b0356 0x218c00d87c306da 0x69c1f1420b93a2) (w 0x14642878ab90efe 0x13c444d89d10416 0x6c3e1836d0082 0x3632105c02d10c6)) (q (w 0x225452586670b4a 0x13c444d884b0ad6 0xb4431836d0082 0x6c3e1820b0c52) (w 0x1b9436b8a968037 0x1066c58830805b 0x4b46b4401b8036 0x1e8c3bf8b6d1986))) (q (q (w 0x6ac0d781b10f86 0x87e4898a428417 0x36d215ec11f1b2d 0x183438342c18186) (w 0x179430185e887c7 0x19cc354874f03e6 0x14c438344f18cd6 0x15ae2e288928a1f)) (q (w 0x1f8a2bac6070cb5 0x26dc2a2457b9a5e 0x199e311801a8c07 0x1e8c340c18b15a5) (w 0x16142af81f28d47 0x3594324862f0e62 0x1ba425989d91226 0x28c42f886f30dce)))) (q (q (q (w 0x28c22afc19f0732 0xdbc4458b950d46 0x17c22c2c01b10c6 0x222c3d18caf035e) (w 0x1bc6c446a39132 0x157c3f1888b0b0a 0x218c445836f112e 0x33ec3518879111a)) (q (w 0x226c1b78667112e 0xf5a037c89910c6 0x21c2afc59f00a6 0x6cc4c5458587e2) (w 0x144444487c30266 0xa5c6d746a389fe 0x49c36f899d0eda 0x1aa60cf836f09fe))) (q (q (w 0xdbc4458d5d0dbd 0x29aa365c89910c6 0xebc50580b3174a 0x170c44983f111ee) (w 0x13e428887c31122 0x218c35488890d96 0x222c0cf88971132 0x35843bf46a98082)) (q (w 0xc0c0c386a30372 0x364431836f1116 0x33ec35487e30036 0xc7c19887a30cce) (w 0x1be44d889900de 0x199e13582730b39 0x1ba21ac4350fb5 0x1852037c01b0c3e))))) (q (q (q (q (w 0xcd419c880919b2 0x1a8c5518d548d47 0xc5600d8623062a 0x2e41b38c210639) (w 0x2cf427c8acb106a 0x6c159828b1012 0x218c09382350b4a 0x1aa666d82928d47)) (q (w 0xfc444483150d46 0x1694537859707ca 0x224463285c31126 0x1f8c00d888f0eae) (w 0x1a8e17b8658862b 0x1b2e15782451ac5 0x2024351c2fb0d45 0x1b2e44785a50d96))) (q (q (w 0x356a18ac3151129 0x1b2e00d8c970d96 0xb540b284ed02a9 0xa2c59e831d0312) (w 0x223c67482b3147a 0xb5600d824d15da 0xb54639822d142d 0x223c2d28a6f0b2e)) (q (w 0x22446c6801b0eae 0x225403783150d96 0x20c449b801b0c3e 0x82c3f1406f9b16) (w 0x10ac445806f033e 0x982037c8911ae2 0x17ec3ea41c5838a 0x286446b420b8fa2)))) (q (q (q (w 0xc9c1cc426192c2 0xc5636282c685ab 0x1b1647984ff1155 0x1d4c1cc86450c61) (w 0x1b2e01081088c8b 0x29b236fc24118a5 0x13fc5ab86f1853a 0x1be42e187288de7)) (q (w 0x1d3e1248b628e7f 0xd923edc9cf1a85 0x1f3a3b0c35f0ec2 0x30f461149218b7e) (w 0x25de2e388dc929f 0x12424c5c5c311c9 0x1f24cec3a1074a 0x7d413f89f18526))) (q (q (w 0x23418a427f852e 0xa3403e408d83a2 0x282e152839c862b 0x171c03e4a3f8646) (w 0x290e49187f09483 0x1642526c5c500f9 0xdf2536c0cd15fa 0x171c451437d8dc2)) (q (w 0x192e27f864a8dc3 0x260a558c5c711bd 0x31a403e498380d2 0x2b4e4e58c349573) (w 0x1c2a4c1c29d1305 0x11b43ce4af789fe 0x13fc48e446d94b2 0x34bc0608794923b))))))) (q (q (q (q (q (q (w 0x91c61e4afd8912 0x2d5e1018292848f 0x346934b638562 0x2e062d58d7696f7) (w 0x2b163ec85011589 0x2e96007800d029d 0x34ca4a6c94d0ff5 0x23925f8c3850702)) (q (w 0x310260ec8eb0b4a 0xc9c3bd4c21919a 0xe6c1cc829d0f1e 0x1e4427f87809883) (w 0x284650887f68f03 0x33663e7837b11d9 0x33a63e78117114d 0x2e965bd8ba506c9))) (q (q (w 0x1b941a8827d0735 0x9f634b88fd0db2 0x2d66254832716b1 0x258c14182851759) (w 0xa161b7812704fa 0x1b321dfc3cb077d 0x5ec50686990502 0x33ee09c8d808d9b)) (q (w 0x349e0028007029d 0x35ca5d2c7511749 0x3c69d4d35902a 0x1c0ab4d3b8012) (w 0x49c4234d45800a 0x355605881029aa7 0x2df26abc4f91679 0x169464c4b7d8672)))) (q (q (q (w 0x4e409a88109ab3 0x358e2e387ec9ac3 0x35960d581b10ee5 0x18ca6b4c0d30ded) (w 0x313a6b5c3270952 0x20226b6c38306fe 0xc9c6794d7186fe 0x3c3884d77976a)) (q (w 0x5fa6c0c00d0012 0x3c381417f825e 0x22926c2c00d0012 0x14f26c4c8e709fe) (w 0x4ac33749339266 0x9ac5bd41298252 0x15fe0f4857e9b1b 0x3656280899917f1))) (q (q (w 0x365e0c9819d0ee5 0x6a66cb81a90ee9 0x1f1a6cbc19315c9 0x64c5624d9f831e) (w 0x368e28087b6958b 0x1e526d5c1af0f5d 0x20326d8c19f035e 0x36d6007800d0012)) (q (w 0x36d26c2c8c91b09 0x12d443a4db59142 0x34ee3c28d3a9b73 0x36ee3da84b511e5) (w 0x1f4a6dccdb90f3d 0x1eaa6dec8f30a22 0x6943e74dbf8956 0x169442241a58f5e))))) (q (q (q (q (w 0x21fc5e288da908b 0x2f1645188df1026 0x370643b81271159 0x21926e1c2f505bd) (w 0x242c3e24c7198e2 0x75c2cf4dc795ca 0x36063e48d809b97 0x22526e6c5c71789)) (q (w 0x218a6e7c7af0956 0x6126e8c79f0956 0x3940c34dd3828a 0x9e613c84189bab) (w 0x35ea20cc0d91a45 0xc0c57e4d2386fe 0x35ee0d989e495fb 0x340a6ebc1b519c9))) (q (q (w 0x7a411c4d038132 0x285e2ac8a168473 0x32ea30ac1ed0c29 0x154c5954dd9827e) (w 0x1ce62a987389657 0x353a4c1c19b1305 0x64c6db4d4f8336 0x376e0f784349b6f)) (q (w 0x365207dc1ab01f5 0x122c43c41938326 0xd926cac3a1110a 0x9bc5bd4ddd83b2) (w 0x2ef608e8bbc84df 0x196424084110a69 0x32fa6efc65d0823 0x7c44e9865b14c2)))) (q (q (q (w 0x27d43a3858894c3 0x18b42b085e28b13 0x272c51589130916 0x158622287630ed2) (w 0xd6a6f0cdd71021 0x4743ea435b8576 0x1fc40c687ce9bc7 0x15142658430831b)) (q (w 0x379e4ce88789bcb 0x37a63e5811d1145 0x2f126f5c2d103b1 0x12a44334ded8b7e) (w 0x170c46f486390c6 0x170c46d4def91ce 0x160450b4df191c6 0x1924288820a8b03))) (q (q (w 0x164c3324df38c9a 0x14ec37f4df58522 0x193432484f90bf6 0x1e0c6cf87e69bef) (w 0x12a444d41a98352 0x170c4364d9f917a 0x170c3e6486f90de 0x170c4524df98f96)) (q (w 0x6343d748a59146 0x37ee08a834e831b 0xd32676c50719d9 0x12a46994dfd846a) (w 0x24e26ffc80919e6 0x380e2208e0189f2 0x23ac44a84a9116d 0x381e43188749c0b)))))) (q (q (q (q (q (w 0x1f92704c5011155 0x2dea705cd371a56 0x15843254e0d8482 0x383e0eb840c8ac3) (w 0x38461258d1d0521 0x38565328e1384c2 0x23ea70bc27717ed 0xdbc2b04e159c2a)) (q (w 0x236468588e9114e 0x25845cc8ded11da 0x14e4657895d04c2 0x158670a806f14ca) (w 0x6bc6f6c5bf0f55 0x1cba2b0c5611b56 0x188c2b0472f836a 0x9cc51245618c4a))) (q (q (w 0x9341fa82910b3a 0x38662df86f89c2b 0x6e44f34e1b8e06 0x308e5348c2293cf) (w 0x167c1f88bc51121 0x9844b085bf0496 0x387647d862514ca 0x38740cf86811245)) (q (w 0x92461145618ac2 0x103470b87029247 0x984491824b0b32 0x299447d85611247) (w 0x16fc31288908ac3 0x158447d89230952 0x228a2b0c62314ca 0x20b427c84ff1b0e)))) (q (q (q (w 0x385446f88db1c32 0x20b647d82610b7e 0x248e27f8b530c95 0x105e1f884170a75) (w 0x67c3e78cd30fe1 0x229c491818b0356 0x98470a8703082e 0x20b44768d0b06de)) (q (w 0x158447d8a6512ba 0x308e312806e905b 0x15844168e178952 0xb440eb45618c46) (w 0x35a2416c36106be 0x4c43884d6981b2 0x13e43554e19827e 0x1aae27b84f50882))) (q (q (w 0x387609780d90f25 0x387e04b8d690f31 0x38860a0812d1291 0x98267accf504c1) (w 0x1e421f4af995f2 0xa4447c80590b56 0x98412683f50b3a 0x388e1268d7480b3)) (q (w 0x33d202cc53900b1 0xb441b24cf58c4a 0x49c5704e258496 0x19941f888a31c4f) (w 0x98405c80e10fda 0x268448d4e298b7e 0x188c501491b89ce 0x19941f2891a9407))))) (q (q (q (q (w 0x228c0938a031c57 0x1fb46678e2d8b7e 0x23040378e290312 0x984712895d0b7e) (w 0x1bbc48985d09c53 0x17462a0872b0e4a 0x389470b86251c51 0x33d447d82611c36)) (q (w 0x12a45018aea9c53 0x1894501c8a31122 0x16fc45187cb0a02 0x386c0878149026a) (w 0x1fb2717ce2919ea 0x14043e5812d1c5a 0x385c08788a31406 0x22444368e291c36))) (q (q (w 0x280e67a8e2f0b7e 0x280c13083f10cc9 0x67c3db4a038c4a 0x14942794e298356) (w 0x38be0cf87ec9c5b 0x38ba718c3871059 0x334c3e54e338b7e 0x62c2df86f90356)) (q (w 0x1bda71aca0319ea 0x38de7148135033e 0x280e5018e351c65 0x158402c8cbb0e05) (w 0xae2719ca0311f6 0xa4471aca930cce 0x1ebc06c8af504c2 0x1f3c4a4836d172a)))) (q (q (q (w 0x50c097814510e2 0x1caa5cac05500a6 0xdb46d7c2971b5e 0x21c43e78b5b0a7a) (w 0x4fc0968e211c2e 0x38cc0878b950e06 0x9825caca0311f6 0x280c38188fb1c4a)) (q (w 0x111431188e89c43 0x49c44a8e2b1c67 0x2e543f888a70c4a 0x333c5caca0310e2) (w 0x16471082611192 0x385c2b088fb1406 0x23ec2b080591c42 0x38865328af880b3))) (q (q (w 0x225271cc6251c09 0x2bac7198e3b8c4a 0x4d40a488a71292 0x14e471c8b95021e) (w 0x280c02c8cf50e06 0xfc447c8a86972b 0x1c0c04f8b9504c2 0x280c464856119ea)) (q (w 0x1a043f8405980b2 0x280c02c8dab033e 0x50c38f4059927e 0x10bc0e54561827e) (w 0x6140c480d90d03 0x14046fc40d98a72 0x297c584835a9407 0x20f441885470e16)))))))))) (q (q (q (q (q (w 0x32bc694883b1082 0x62402b81b30172 0xd6e29c866519ca 0x15c14a831706c9) (w 0x364332835b0312 0x1f21adc0590c46 0x33dc1ad45479a52 0x345c1578db486b7)) (q (w 0x20ee1248a151526 0x20ec419c5c71065 0x16406c835b1146 0x170c67b87ee81b3) (w 0x189406c835b8fda 0xd8461e8d1a81b3 0x20ee1278a6f06ca 0x140408b8c4b1ab5))) (q (q (w 0x299441d8df11bf2 0x74c2f4483b8c46 0xf9420e41d183a2 0x137c41ec3bb03a7) (w 0x272c4d0848b1613 0x2e56222853d0e42 0x13fc6f783870e9d 0x37c46ad84a9172a)) (q (w 0x20ec67b86230a8e 0x229206cc0d900b2 0x36631280d919ee 0x1f2a41dc5c31269) (w 0x2f140268e310a02 0x21fc44888db0952 0x18942e385c51026 0x16025e2c0d900fa)))) (q (q (q (w 0x92c6ee4c3d8516 0x15a446b4c4b9c4a 0x28ac2c4848b0bc6 0x14f439087231396) (w 0x37c427f85fb088a 0x356a2c4cd5b1bde 0x16262c48cf58952 0x1a2c6ec87d70005)) (q (w 0x20b41b38b49019e 0x45c08c801d0e7e 0x2bac6ca848b0236 0x1c2c22286ef1396) (w 0x37c46fc872b0e42 0x280c181853d1ab6 0x38c45e280d91896 0x2f1406c8c4b0b12))) (q (q (w 0x3645e28c4b19ea 0x228a00ec6230c4a 0xc72067c01d1066 0x312c452411981a6) (w 0x7600e80d9019e 0x33e2a3862519ed 0x12a406ccad902b5 0x49c541891a8237)) (q (w 0x205c3f780cb018a 0x38aa345c03f0b86 0x246e3f68833824e 0x46c05c81890d16) (w 0x37c45ca844509fa 0x46e03784a910de 0x46a345c32f1415 0x166a08dc01d0c4a))))) (q (q (w 0x166e12683f517a2 0x16453280cf0236 0x171c43640cf8c46 0x280e1598b568237) (w 0x1852505c4a91b99 0x2d264228a6f04da 0x2d5e2fd836f1245 0x282c6114bc591be)) (w 0x7403e8a651692 0x188c02c85470b06 0x1a2f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,117660227911766),(14,5030577380086776959881683965583392),(22,11843327642267988451354),(32,14362722390),(38,156547503123621811077211596800598703620128),(44,1117024661265236065),(47,6494033124652764766344),(49,918845935957803149),(55,14362820694),(62,1425454),(66,7159938205905548295119050396401693),(67,8670987639222433071242),(70,282270278373146871828672757766),(71,14564114486),(83,6715331001493094449206),(90,14020088509751536091179),(103,41210489887758591275473184574063468576),(108,34760196392146838866886678),(119,963870386419859607),(121,9003105586046356021395),(123,9335151512112028368982),(125,563003285641297949),(140,6789226075724599992467),(141,12482723887),(148,122407096840672632358789126),(168,981886983952629915),(169,3383607),(173,12618090910408166268950),(191,5866771764703841624203),(198,8855148809893817745441),(201,436899193714614286),(202,10551929440373620023313),(210,8855139800492855271457),(212,1008893188419747873),(226,1026944424863801489),(232,203417369329699),(233,1622091),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,194620672491619),(256,10847144907794660253702),(261,9298248970029465772060),(262,95668787273862),(263,100066833784966),(267,9187564041576979857568),(270,16617053857906804222971016431100248073),(271,1896143544348737592),(278,15637799081),(280,76171219020309195453202601),(284,57128423450335020332531856),(286,10994736874783114616842),(287,10994736881380184383498),(291,1085496717980688557),(296,9335174030106943537182),(297,1053937981860438154),(298,1053944578930204810),(304,1966314),(311,1067478468093370536),(314,544755278406032920444406988938),(316,138554573168781),(318,10588701346725672255514),(319,3288653839),(322,4612095878432226017311),(337,15089945614031377539106),(339,564568668108900894724743995537),(341,2271877479334687806636249575604240),(347,797232803033186448),(350,117570471193471488694116358),(352,117570471175457090184601610),(354,11289920813158069854226),(355,11289920815357093109778),(361,1094478076094898346),(362,1441218405239021600),(364,837769598330101906),(365,1089973376620331187),(366,1089971177462849682),(367,1089973376486105234),(372,563003285641232413),(373,14020966716625668972576),(383,11409891374),(394,96768433111086),(417,136351858475160),(418,1441182670238515217),(429,117658348511262),(446,2515266397298923014271456770277404),(458,1139547611231649980),(468,11584893080700599877643),(469,14794739153262386675778),(479,1468229559589068806),(484,1414224301640867890),(490,15532626932808100134920),(491,125359024062618),(495,132506990485680),(497,1139547611366039780),(500,1486246156249423882),(515,15200603556079129411596),(517,1026942225236975816),(518,9298240006267967209642),(520,76473265962755913405661340),(523,9298240006267967594643),(524,824246153117777944),(529,15302557841),(536,132506453811412),(537,125359426797713),(538,132506453704849),(545,1139543212648267893),(547,12470404365078758055954),(548,846853145309220565352855535686),(554,1585333595798167584),(555,1094495120404332698),(557,1094495670428213395),(566,136351656902713),(574,9150688561780017922200),(581,12618090910408166268998),(585,119861331779735),(603,170980568399904),(604,1026944424662982860),(605,1121521666105204940),(607,851282596235452572),(609,720663362091008147),(610,68916704763853643288092819),(612,1139536065151606929),(615,1121521666642092236),(618,1121521666105114777),(621,13023964332520536506428),(624,29319845736436971077894170),(632,4125806661722910743014263376384913609589063714),(645,76473450484243694521901232),(647,1139543212178514077),(651,1139547611231781084),(655,1026942225773822109),(657,2150183021712667094620374800023562),(667,9298167940976341516444),(669,120960977551507),(675,1917102),(676,136355885326525),(677,1917155),(678,1859799),(684,16175112368),(687,8670996659618042167435),(688,9150427321111833264248),(693,128657222451247),(696,36574175471422334782791712),(698,1139544311153205436),(700,13282160193960348811304),(701,7896026205551489368087),(703,131957033337013),(704,76171477306278362813399208),(706,8670996659618042036398),(708,623994928445958406957519560736),(711,190771777732640),(712,10551929453568162258970),(717,1085496717980590219),(721,13429734148749316948012),(723,132506923409578),(726,1139539913509134509),(727,15302631641),(730,1135039063399416012),(731,1080994218401956012),(732,1135037413930401964),(733,1135039063399170220),(740,792358098703772050325986803744),(744,4464621025927824343072),(755,111829918476942290041921591),(757,1418702609883824188),(760,37783396492985339107278880),(768,36272091640008663909163026),(769,9335079445721628868768),(778,9335169527061702738093),(779,1135026963334570077),(780,15906717873),(794,117653515804703),(802,1020159311048953521966351319072),(805,14020088509750865256508),(816,9335151509361906786461),(817,14351864145614343323654),(818,14362951814),(819,129206173704365),(820,14647012050793696149510),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,3449143),(827,3481903),(828,3514655),(829,3547451),(830,37782916774058281973399612),(832,1085490666304405656),(833,163421989087055435124835434502),(834,3481873),(837,1441218403963764753),(838,3547417),(839,3416349),(840,3514653),(841,3547421),(842,309517654212945806846964482062),(846,1117015859333111863),(847,2040035),(848,14499591230488700059682),(849,139104060121269),(850,14794739135668052885538),(851,128452205509049651562856456),(852,74962293209725405503029423),(853,542278793642921171429886263318),(854,3186983),(856,8965964399367460831366),(857,14647165200672710262850),(860,3350827),(861,3383599),(862,4464634531777025081376),(863,851282596570955932),(864,3186995),(866,9298276025712023183453),(867,436899745148305440),(868,2892087),(869,65288783413194361027068039),(870,16926990828139693249576974),(872,3547447),(873,614054529363309102598229131288),(875,3383611),(876,3416379),(879,623994626214584604382704558251),(880,14630469679),(881,80273610948675),(887,3547457),(888,11806461172968749006865),(889,2535600811265774694443111556579345),(890,14942313105852063088706),(891,711649014735487006),(892,80273610948710),(893,15052993570294320398402),(895,1089951383434608754),(896,2711851),(897,1080944184179867760),(898,3187027),(899,16175104212),(901,284755528881373903497283764246),(902,3514711),(904,702641815480746012),(905,2842945),(906,2842911),(908,3514715),(911,1116972981198831736),(915,9335151509363786260680),(916,1053922586415644778),(918,109412615340170),(919,6752224489640446550161),(922,2271889873848535090615370251567138),(924,277331515939561726010775109666),(925,14905473674646081077292),(927,128652659474566),(928,11585118278274758623261),(929,1418702609883955260),(930,13688047119174080364604),(931,3416435),(932,3449203),(935,846779546028187787),(936,1026919683100868776),(939,1859767),(940,1441184320109936669),(943,2454431560583041301546289728946210),(944,9298001285247925452954),(946,8633918497494601515146),(947,4464634531228745654297),(951,12765561280205473407007),(955,27808651550416138681237526),(956,93696068076206599713513494),(960,9298140877039728304144),(972,684627416971264024),(988,1950089428668399638),(989,37783174879837282938126358),(1004,86441553801710807428620317),(1005,10588822942266880737311),(1020,9335137998015148269772),(1021,10551929453568162258958),(1023,819735405792378934),(1025,837749804301860922),(1026,1292583126337929242),(1028,963869287847886934),(1030,981864992377716826),(1032,1008886590141939808),(1034,15089999657227509891106),(1036,37782916774058281436413978),(1038,111611974123661),(1040,175933739204640),(1042,896316391606640786),(1044,1135006073687965820),(1046,6936818045460759527558),(1049,4340767452431794782076408510545951),(1050,27808651491857247890653210),(1051,626472622208501129055070486728),(1052,436897546125049888),(1053,1053941280395296871),(1054,614471),(1055,131953073455153),(1058,76473450479738993033724076),(1073,8265105217604838694970),(1079,15704997946),(1106,15705260122),(1136,16108044462),(1146,91819892490375),(1147,8929215044004330766538),(1148,1654985),(1149,1966254),(1150,3383583),(1151,2629919),(1152,1445673074652561430),(1153,1117015863091576921),(1154,11437373169657520209951),(1155,157783945510944),(1156,9150666047626010296409),(1157,10551947470165694996502),(1158,708176663915671796788658708502),(1159,108862389870731),(1160,157783677075488),(1161,3449209),(1162,16926990841650492131713038),(1163,8264979067335235330075),(1164,16107962464),(1165,35560053839762638280064135494881468448),(1166,309521583664748077786442694688),(1167,4464634536726706454560),(1168,131951865159708),(1169,37783211944481459865616416),(1170,981886980193509403),(1171,2892063),(1172,4464580488031405129753),(1173,1139544860908757149),(1174,599229175598864247485581377675),(1175,136355548954727),(1176,2892091),(1177,240188176162112115190383509530),(1178,1053941280395296874),(1179,14362222678),(1180,129207382008018),(1181,132502896558225),(1182,16643981425),(1183,16644964472),(1184,3547423),(1185,129205167055014),(1186,4462635249165255837419295248351370),(1187,9664602128),(1188,8855419025868775497821),(1189,87971601817747),(1190,11179118752074287013902),(1191,76170997623352613229904026),(1192,86441553801713007995387935),(1193,86441775180671684450902047),(1194,1080949679992578107),(1195,10738720915),(1196,131956428562528),(1197,8670739917045080899614),(1198,16107651130),(1199,87971601784967),(1200,1966187),(1201,10551947470165694996494),(1202,123155906691105),(1203,106393515870362346353270881),(1204,1094477525801844870),(1205,123705729663121),(1206,282280554095039643588122443794),(1207,118209782210714),(1208,1396182408629731366),(1209,1441220604195176496),(1210,10551974489564368805902),(1211,16643981359),(1212,2629947),(1213,1445688469694595114),(1214,37782510797050629058805791),(1215,12876277769596593307714),(1216,1139543212648317130),(1217,270241818246037521),(1218,37783396492985339040170016),(1219,118208238706841),(1220,1139544312226996437),(1221,136355146301543),(1222,963850593868234838),(1223,14430060679),(1224,55314591967526261657600136),(1225,3514721),(1226,2892097),(1227,176478126571552),(1228,157786428899360),(1229,3121473),(1230,188022327369750),(1231,707150362641645626),(1232,3383643),(1233,29319845736440270149992480),(1234,2842939),(1235,2580767),(1236,4612208486017445126173),(1237,436899745416740896),(1238,1134987379708313724),(1239,1139536065151565984),(1240,15302664404),(1241,125359426838681),(1242,1139536065151107225),(1243,1139536065151606984),(1244,3579082729847909646368),(1245,238048294338592),(1246,136904500322521),(1247,2029358041783033077782),(1248,2810167),(1249,1292563883072208918),(1250,16980418780),(1251,3449175),(1252,2810143),(1253,3383639),(1254,3088727),(1255,2547999),(1256,1117010367546572857),(1257,1139536064883155144),(1258,9150593984536427307062),(1259,188572754444319),(1260,3416445),(1261,1117015865104793657),(1262,102815075917963),(1263,14315123807345938333762),(1264,16980418748),(1265,120960977158283),(1266,720663362091032723),(1267,842260551761551505),(1268,846779546229497995),(1269,102815008735371),(1270,123705729720474),(1271,2580791),(1272,11812519982),(1273,1139543212178546909),(1274,3416411),(1275,37783211944479808718897181),(1276,34760011924706101771681818),(1277,12765664863547799822362),(1278,138553565610096),(1279,131957100101662),(1280,981847947531182163),(1281,132503433502889),(1282,138548934582331),(1283,102265051201597),(1284,1089973374874959933),(1285,5111766448990156829385778887254048),(1286,2066251526631850164238),(1287,76473450479740094760263880),(1288,9298140884736309698590),(1289,8265123215508995563547),(1290,102816149790859),(1291,1117025214578163880),(1292,16108044391),(1293,837756402579324955),(1294,846779546565255338),(1295,37783211994024354570240032),(1296,128657894260832),(1297,1135030266030686301),(1298,138554573168812),(1299,131956429463696),(1300,128657491804298),(1301,3383667),(1302,968361341596418201),(1303,209460992081952),(1304,4612208486565724749856),(1305,1058448728716075162),(1306,131949046661206),(1307,14429339750),(1308,7651246166),(1309,102816753819802),(1310,8892294512816187367510),(1311,1441182120080048145),(1312,1425511),(1313,16107421726),(1314,13872496542762679066649),(1315,9298275992726473170974),(1316,16710942806),(1317,8053899350),(1318,1425515),(1319,7651115062),(1320,13651153631026661179442),(1321,1053944579131490442),(1322,3579064714901120925728),(1323,100067303571607),(1324,136349642858551),(1325,1445688469694529562),(1326,2213875032012305465370),(1327,34760233285634986286137366),(1328,626472622208528145703354466485),(1329,9298217484421070250138),(1330,1982691),(1331,3121467),(1332,129207784136843),(1333,15772377286),(1334,26296202859679909463449626),(1335,1139543212648317098),(1336,1666466560019808306),(1337,11744403495),(1338,111062486999175),(1339,129205167063215),(1340,139102985822269),(1341,1418664672638681126),(1342,1139544862318485724),(1343,16710811702),(1344,13651108582383788974135),(1345,32039338462675541940060166),(1346,981886983818403975),(1347,9335079442422691348680),(1348,990912328639144083),(1349,9335079442423026958538),(1350,15906234541),(1351,103915594293418),(1352,12685009069),(1353,11745444009),(1354,4612208486017445355549),(1355,11585073225236054728730),(1356,123707608785053),(1357,207261968826400),(1358,1103514963975757970),(1359,157783945576480),(1360,837765749569536138),(1361,11745411121),(1362,1080963428250878096),(1363,130307430449352),(1364,13872496542762007986201),(1365,113643639274792352479641625),(1366,129204361674891),(1367,134702725243050),(1368,16912449583),(1369,1094477526070542490),(1370,123709823721632),(1371,139104060383445),(1372,102815948292142),(1373,123705729695889),(1374,1013412731167121555),(1375,1139544861244612796),(1376,65289853400927223210492040),(1377,284753715345052498618726211606),(1378,29319808829440772280672285),(1379,10551929440923711389721),(1380,4464580488581496635424),(1381,27808651491856696322809878),(1382,37781108803954884980383758),(1383,1292566082363932698),(1384,139104597278893),(1385,15237406969485557424159),(1386,1441220603993653277),(1387,284744042757759830836367278102),(1388,188572754444320),(1389,3579064714900315308054),(1390,1135007165749616694),(1391,1026944424662892697),(1392,3579064684661128249366),(1393,3579064684661128249358),(1394,10551803340134145040406),(1395,12765709902292852490266),(1396,1562802403186245664),(1397,29319845736440270149648410),(1398,824246153117778006),(1399,37783396492986987569217565),(1400,1139539913509396685),(1401,139103993348301),(1402,87421443293329),(1403,309519770017737215563647942678),(1404,131956563329163),(1405,1396214294534086678),(1406,711652309847171095),(1407,16926990841650492131721238),(1408,1589839395187032124),(1409,132506923581645),(1410,1425553),(1411,97318457368710),(1412,1558296054712647751),(1413,1139544860908806301),(1414,1843374),(1415,12765561280206010277917),(1416,116009685147786),(1417,37782916774041237999452192),(1418,797190466533031968),(1419,1139544861982859477),(1420,1139544312227045589),(1421,16107618358),(1422,173179591688224),(1423,132506990280809),(1424,972895731106537622),(1425,9298240006267967594700),(1426,12618009843415447429145),(1427,12617969311018800898073),(1428,103674724075314193145200672),(1429,277331515939597768003812868140),(1430,13651113095330674655303),(1431,64383048328715367900954771),(1432,123709487833241),(1433,37782510941183409924735008),(1434,32947139632030936394186758),(1435,120960977551387),(1436,76473745632148873740386504),(1437,12765709898993713274909),(1438,1139543212648267957),(1439,1062978718233125003),(1440,3579082729847909646365),(1441,4464548963383299538969),(1442,11584825526706122367002),(1443,1139536064882999453),(1444,626472622208528154501192302766),(1445,846779546028163211),(1446,94018647244934),(1447,4612122917622981722144),(1448,1085496717980950733),(1449,1715924790516842528),(1450,37783211944482009621430304),(1451,309521584070576447408052854816),(1452,36573585126071830688751648),(1453,3579082729847842537501),(1454,73146911988722182323912850),(1455,8929066404872709161106),(1456,3579082699059637731350),(1457,100617059377297),(1458,1441220604195176480),(1459,1540347076943732806),(1460,1860102650487038022),(1461,8265136760399987286172),(1462,87421711761553),(1463,4612172460519632371744),(1464,972895730636341331),(1465,11812593707),(1466,1441220604195110944),(1467,1139539913106481325),(1468,8929070911221921120426),(1469,1026919682631098536),(1470,65288746528717261354746001),(1471,1558357077607989274),(1472,139103993176234),(1473,1058448728715903115),(1474,1589821252104175642),(1475,117269494126185788209430562),(1476,5866744739803985289270),(1477,176478126538784),(1478,10551785325185745502233),(1479,235851754438688),(1480,1026941125121343642),(1481,120410079993883),(1482,34760196396652087829258272),(1483,1139544862318100653),(1484,76171255940846431783051478),(1485,1058471271456252108),(1486,1139544861982884057),(1487,12214255663),(1488,134705946779861),(1489,1121523865061097589),(1490,564566551271195428713596698780),(1491,8412701696994047139994),(1492,123615100291544634567647238),(1493,1441220608355901472),(1494,4611951757196500664346),(1495,122407096840658888262115334),(1496,1026944424931295389),(1497,3579078226248215167005),(1498,819754099772031030),(1499,102816485294234),(1500,15704965174),(1501,1085496717980606634),(1502,29319808829438023770046493),(1503,1414215499172503594),(1504,1049435481946013865),(1505,1139540462862295197),(1506,5111466836370108895472055973535776),(1507,132502896590993),(1508,1058449279075868826),(1509,120411087610010),(1510,74962403881174953736192178),(1511,6899902026121131114550),(1512,132507057381546),(1513,132506788946086),(1514,132502896615594),(1515,7932919694248597602358),(1516,87421510426771),(1517,120407194804371),(1518,14698463371),(1519,981904030141407378),(1520,100067303571590),(1521,1058445979735384198),(1522,32039338462675541940101126),(1523,1139544860908757171),(1524,100065289355297),(1525,7139962843517341034797078508675126),(1526,1094478076094660755),(1527,109413152407687),(1528,9335061411529963667552),(1529,819708464468508697),(1530,128105319817350),(1531,103366643761299),(1532,10551947455322220896270),(1533,136355885244596),(1534,9335079442422691332250),(1535,8412728726285708402833),(1536,1103514961828012178),(1537,1117025214578155693),(1538,2213875027614258954266),(1539,1008889885857620023),(1540,1135011021960085660),(1541,1135011021960126620),(1542,98416425255046),(1543,8633913996094064517254),(1544,1053944579131490459),(1545,96217066455174),(1546,1441184319573041169),(1547,132506184318992),(1548,968361891486474387),(1549,129207784661162),(1550,9335169524304802873450),(1551,11437499272096421175334),(1552,1089970077414260850),(1553,12483747926),(1554,109413622153383),(1555,963870386017198219),(1556,1089992620221554834),(1557,1008906378531954727),(1558,8264866511983328624656),(1559,132505514098822),(1560,125359426871453),(1561,8043496572600890507354),(1562,12617969311018801094687),(1563,1876081),(1564,131955624083656),(1565,12987070831177165439005),(1566,5111781311226120991683465402712231),(1567,11031450212346624032774),(1568,96723215973965194959642656),(1569,837768498281513018),(1570,986376289995923603),(1571,792729751483662470),(1572,8412526042313250930856),(1573,71031291808897980798419078),(1574,102816149790893),(1575,810742502202261534),(1576,9335169527061367193780),(1577,9298244509318241452204),(1578,102815008735379),(1579,132502896615590),(1580,36574286124867380446691360),(1581,986399381686542483),(1582,102816753819818),(1583,101716571013289),(1584,76473487157030168680571050),(1585,995415378779332754),(1586,1139547061341249709),(1587,1139539913509036205),(1588,102816082665626),(1589,8264857502583775559738),(1590,123705729687702),(1591,9150566928848098377817),(1592,8265123232005697019962),(1593,1139543212648366256),(1594,118208171556999),(1595,37782510941183411468107802),(1596,1139547611231781052),(1597,101716638163113),(1598,1058470170803527855),(1599,1058448728514551943),(1600,8670811983991813693575),(1601,1080994218401956011),(1602,995413179554291858),(1603,96768768680071),(1604,56523923687580201645129758),(1605,96768768532615),(1606,8892141388779454971934),(1607,1139540463399272636),(1608,15704768542),(1609,1085496717980590253),(1610,1085497268139139241),(1611,12416573609),(1612,1139547610761617589),(1613,8117274542246028476477),(1614,139104060145757),(1615,1139544862318469340),(1616,1139544862318485692),(1617,9150422813659485626426),(1618,9150548930945954291766),(1619,7305734908138730094727),(1620,1008923974476701785),(1621,1117015863091470423),(1622,716156463526002742),(1623,1117015867252736089),(1624,8929233021562488823895),(1625,92368641532038),(1626,7932888169051206008966),(1627,128657491828874),(1628,9298280541963685331113),(1629,100615985512595),(1630,6936818041062713122950),(1631,9335156008563756302517),(1632,436899745349632029),(1633,87421443252359),(1634,1859763),(1635,837756402579759239),(1636,4612208486565456117789),(1637,91819959640199),(1638,120406858768467),(1639,129207918878874),(1640,130305752514731),(1641,824246703410618515),(1642,11812593703),(1643,837770148085915803),(1644,1135039057962598461),(1645,614091105974070521880817033383),(1646,1053962173934551174),(1647,117659220926598),(1648,96768768565387),(1649,828762948696850455),(1650,87971601817739),(1651,824254949747777674),(1652,8855419025868774957083),(1653,8080588237275466612874),(1654,114852565094406981922807837),(1655,68915413334124902462079110),(1656,6789226075725204021383),(1657,1116991675178483832),(1658,1053959968669835353),(1659,15772336267),(1660,846818694760842776950768074774),(1661,7896048723000072126550),(1662,1085496717980811441),(1663,8043492070650799120522),(1664,1058442681200779430),(1665,103366643605651),(1666,13651113095330339184727),(1667,124806650757288),(1668,8412557571359201657000),(1669,9298249016208954138736),(1670,9150566931049000927325),(1671,8929206002164486258781),(1672,9150404784419448447030),(1673,9150675031733708955702),(1674,68915671624569631903293594),(1675,5030577378877519098873728018948128),(1676,846779546565165203),(1678,9298240006267967250602),(1679,309521584070576447957808676896),(1680,11437499272096421175318),(1681,102816485187731),(1682,846779546028318867),(1683,981871590655615111),(1684,1916975),(1685,981870484633411611),(1686,96768767647783),(1687,963870386016215063),(1688,564568365803622983227350941789),(1689,1008905284121591904),(1690,2535548817784198423396314847182882),(1691,711654509138894875),(1692,6862891406993494630427),(1693,810742502202146832),(1694,98967590600806),(1695,1116992771199459367),(1696,1094476967924981783),(1697,11437373169657520111647),(1698,981886983952621703),(1699,11843201538727830872090),(1700,1441184869798633497),(1701,968367938397724810),(1702,15033172015),(1703,252227419736555537),(1704,86871619977249),(1705,6863008500583537827867),(1706,55617266144289887205113992),(1707,1139543212647948381),(1708,9335174030111171633333),(1709,15705227350),(1710,209463475404832),(1711,11812552750),(1712,8264983604474263158880),(1713,10603585566),(1714,85771571437601),(1715,117659421958230),(1716,6752197464743073595422),(1717,13872496536165609562167),(1718,6973711525362110013470),(1719,102815075917981),(1720,64684505060910222651138134),(1721,123315045737123898500644930),(1722,1058470171944239243),(1723,9150404814659709632569),(1724,846779546430816403),(1725,87421711753363),(1726,10847144907794660253719),(1727,102815008792721),(1728,810742502202245148),(1729,8670811985642087702675),(1730,1080962878159519856),(1731,129207382007955),(1732,9298212975316300472413),(1733,14362001455),(1734,1026919682966642856),(1735,100617126535303),(1736,29319845596812736098205722),(1737,132505513230422),(1739,10551974491763392094230),(1740,7651336278),(1741,128657222680662),(1742,16308330582),(1743,9298167937122211668057),(1744,1585335794821455904),(1745,5829873742166643925022),(1746,1094492369409720377),(1747,10671538203),(1748,10670530583),(1749,1080947480969617441),(1750,1058470170803429515),(1751,13024189478963041935386),(1752,86871619936289),(1753,1396207701826396210),(1754,981883686357368922),(1755,4612122900030191558685),(1756,9150422813660022513722),(1757,9298275989428407902297),(1758,9298275991627162722397),(1759,684603224963620951),(1760,9298140900131283918875),(1761,1103514962096447634),(1762,12765583798204147130397),(1763,86446239585456102966550550),(1764,13651113095330942828587),(1765,8670987639219748421766),(1767,8855401009271242760281),(1768,7896044216647773003834),(1769,120407261962379),(1770,100616052662407),(1771,87421711687819),(1773,132505379643537),(1775,9335115473969026138268),(1776,67705712670180088998838368),(1777,9297861642867312123931),(1778,8892357587952867737753),(1779,188030850195478),(1780,981870487519322139),(1781,842273747645841542),(1782,10201473048),(1783,16913350780),(1784,16242262130),(1785,7707939644313202626611048220467260),(1786,8744815154510316298374),(1787,63143238685186380719965445198768341052),(1788,15704752156),(1789,11584825526706189361181),(1790,1414224295265525810),(1791,74961665921321318558793817),(1792,129207314825309),(1793,129207313866835),(1794,9150666047630171045977),(1795,9150593984536695742522),(1796,9150566911255912357917),(1797,981871590654828571),(1798,8412557569709665771688),(1799,623994324019996159026714984582),(1800,9298240006267967332527),(1801,1135039062660833455),(1802,1135039063264714891),(1803,837770144125821017),(1804,6899798441129537486876),(1805,131951194357894),(1806,55314223010125689078906904),(1807,55314075418151553731903512),(1808,133057014481035),(1809,1058470171944280203),(1810,8670811988390866796691),(1811,29319808829425377574379542),(1812,86871888371745),(1813,529878839408178073983936364570),(1814,1139531116342124698),(1815,86868264493089),(1818,72544220056416837224972432),(1819,56523111936245023673950241),(1821,131953677172822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c65d88330fdd 0x33c39f886f0952 0x346e00e806f088a 0x111468d8cbb1235) (w 0x33c4378df10e7e 0x246e00e806f0952 0x200c37f8b571359 0x122c2b2862c9a37)) (q (w 0x1c8439289cb1226 0x21dc2fd84ff0a7a 0x3656254886d10e6 0x49c5158a470bc5) (w 0x373629e8aeb0e42 0x3734419c8331421 0x14f26e6c4450ad2 0x122c4e587211066))) (q (q (w 0x12a468d8cbb1b9a 0x1bc22280cf1b2a 0x36542548bc5003a 0x2f92419c01d00de) (w 0x258c3b7864d07fa 0x26844ec890b0196 0x1c8439187f31282 0xdbc29e8cbb0e56)) (q (w 0x20cc40f88f109fe 0x12a468d807f1b2a 0x33c037891b0b06 0x280c6214833803a) (w 0x11144d184f9167a 0x16942cb83e510e6 0x280c0074bc594ca 0x1fca5f2cb3d138a)))) (q (q (q (w 0x111465d89a10ede 0x13e429e89a30e42 0xf940eb8bc517ca 0x31942d28a6f0b2e) (w 0x1bc254891b1066 0x16468b80cf003a 0x20ec69e40cf94ca 0x188c31280ce9067)) (q (w 0x20342cd88a4819f 0x164370807d14ca 0xacc101828c9077 0x16a62d48c029237) (w 0x2f161658a030ea1 0x41c08481bf0075 0x80c22e83af08e6 0x2ac5e2831d0146))) (q (q (w 0x1e940698b551446 0xdbc2f8831f0662 0x228429c88ad0bf6 0x1bc25488a910ca) (w 0xd341b38c5088bb 0x462165c2bb0596 0xe7419887a5066a 0x3c50b82970516)) (q (w 0x1bbc33d82cb1406 0x13e411a853d0e56 0x11745f285a514de 0x1f441d88a51926) (w 0x16403784a90dc2 0x7406788651142 0x76311862514ca 0x33e537826d1089))))) (q (q (q (q (w 0x46602b800b1259 0x24b222ecb4b1059 0x389462586e187ee 0x2c1f9892c9077) (w 0xc741018c3c9697 0x17c41b2831f0482 0x1cfc6f882d10136 0x11741b3805909e6)) (q (w 0x17ec6f84bc5803a 0xd9c5e284f916aa 0x151c5a58def08ba 0x4641b04bc5803a) (w 0x2c3704119905a 0x20b62e386f88dc3 0x8341138b070bb5 0x13d404d8593063a))) (q (q (w 0x2d5418f84f909e6 0xb441b285fb0be2 0xb462e388da841b 0x2ac403e882d041a) (w 0x1f408c83670dc2 0x7402c8bc51076 0x8362e18d3c8233 0x1b866f88d1f1bdd)) (q (w 0x356a08cc6250231 0x464583c4a90c4a 0x18942548d8a978b 0x35d208cc11900fa) (w 0x2f1408c8c4b0496 0x165a08cc01d14ca 0x151c5e2c5a507e2 0x30f6532801d00b2)))) (q (q (q (w 0x19542854d178232 0x13e44dc82970ab2 0x114c383450b86ce 0x27146bac73f08a7) (w 0x20ec5a5850b09e6 0x46468b845d0c4a 0x20ec67a8059003a 0x46600e8d170c4a)) (q (w 0x29941f88cf7010d 0x11641fb882c9077 0x347a1fbc4f309ea 0x21b446d88df06de) (w 0x20ec1fb84f90b8e 0x7408c807d0a8e 0x287a1fbc1191c2e 0x165c27a85a109f2))) (q (q (w 0x114c394483b87e2 0x114e2e188c507e6 0x230450fc3f31ae9 0x13e427984f508a6) (w 0x37bc437836f0dc2 0x1b862fd883a88a7 0x168427c8b531bed 0xfc42cd859709ea)) (q (w 0x2994370887306de 0x235466746e188a6 0x4641fb84530dc2 0x46470b8059003a) (w 0xbd617a8be687ef 0x2fea229cc3d07ed 0x13d2370ca7d167a 0x20ee27989c5143e)))))) (q (q (q (q (q (w 0xf661ec83db0211 0xfdc27986e11075 0x32421edc01d00b2 0x2940af81150312) (w 0xc6418d8c490602 0xf7c32782930406 0xa5c18f855913a6 0x142c1b68b5b0732)) (q (w 0x1bbc292886f1bf2 0x13e429e872b0d26 0x1bc25483db178a 0xfdc2298c650c4a) (w 0x7402c8a650232 0xdec6fc401d8c46 0x162445241199bde 0x346c40643198c4a))) (q (q (w 0x5240a5873e8637 0x37bc1748df887b7 0x34a403e8291052e 0x27da1fbc0530276) (w 0x21bc6fc85fb140a 0x1cfc09b8df11bde 0xf6c70b83db07ee 0x31da18cc01d0632)) (q (w 0x1bfc4d6898d088a 0x13444843db901a 0x204c43f88a311b6 0x37cc45643f78b8e) (w 0xf942d0836709ca 0x92c2cf859917ee 0x26844ec83f700fa 0x185c29e87210e46)))) (q (q (q (w 0x160c08783db026a 0x29da1edca6514d2 0x171c577807d052e 0x33ec44888970f86) (w 0xf6c6cf84a91112 0x7418c85390c4a 0x14442548d1e87b7 0x1bfc4d6898d06f6)) (q (w 0x4f40a487110c4a 0x299400e8a6907b6 0x33dc18c43db8632 0x282c03743f78c4a) (w 0xcbc12b896c88a7 0x19ec1cc834f06a2 0x15542ff872b0dde 0x13fc491853d1a3e))) (q (q (w 0x38aa285cb3306de 0x142c4788589888a 0x1bc03f810f1b2a 0xa2c6fa8cda8a17) (w 0x18b412b875e8c2f 0x19ec4898b7506a2 0x19243b687690dde 0xc7430b85990b42)) (q (w 0xc7c196850d0a12 0x17ec1b786bd16aa 0x228c45488ad10ca 0x142c43d880b1142) (w 0x43c181845300fa 0x16418c858314ca 0xfdc18d8097013a 0x385c312801d07b6))))) (q (q (q (q (w 0xfc46e5431b87b6 0xdc468f43f794ca 0x14261bd89f688a7 0x1efc5028e0116a9) (w 0x2d144b645098a12 0x1cac1978db70cf6 0xba407d87f310e6 0x17fc2fd837b1876)) (q (w 0x82e28485550416 0x167c27c82351265 0x21dc50283f11272 0x27c0a081370416) (w 0x29a408783f700fe 0xf6c18d8e1714ca 0x82e00e83030632 0x14043128b951ab5))) (q (q (w 0x4e44528df11bf2 0x75a18cc01d0e7e 0xc6418dca6f14d2 0x82c532801d00b2) (w 0x2bac2228d5a8633 0x37c46fc85010c4a 0xd5c6ef43db914a 0xfde53285a514de)) (q (w 0x14e418c813507b6 0x82c00e810f00b2 0x4d41fb4319960e 0x14e418c8a650636) (w 0xc66105801d00b2 0x1cfa1edc31f0639 0xc640a4814b0636 0x1641058a65003a)))) (q (q (q (w 0xc6e14b82908633 0xe721fbc6250cc9 0x16246f843db87b6 0x385c087806f114a) (w 0x1426312801d0632 0xa2c6da86a30639 0x280c4d08a1709ca 0x12a427c853d0e42)) (q (w 0x1bc04e809717ca 0x300c1f2862503ae 0x29bc5a48a690b2e 0x7408785090b4a) (w 0xc6402c820b14ca 0x142e02a86648a13 0xf1a2c4c31b16b5 0x186432b462d87b2))) (q (q (w 0x3c38382910c26 0x37e42c484f9138a 0x1cfc12a81371236 0x21bc03e8c650a16) (w 0xc6402c801d1a52 0x385c312820b0a12 0x4dc1c645898632 0x13b40eb8b3d0cba)) (q (w 0x2d2453485971806 0x14242c485a514de 0x164532820b0632 0x1dc200ec623003a) (w 0x612105c1b1035e 0x6ac70c43198316 0x6bc70e45098286 0x16260c581870356))))))) (q (q (q (q (q (q (w 0x62c0d78e1f030d 0x38da2c4c58902ea 0x1f2327ce290272 0x10bc4b246e1905a) (w 0x1643b4c5390e23 0x1da2406c01d0632 0x16400e880d0b12 0x16260cf87ea803b)) (q (w 0x7446e85c71085 0x170c67b88e48ed3 0x7446e871f12de 0x166c4c5480d9976) (w 0x19942228b7e905b 0x20b446e483b9132 0x1643b48a650e3e 0x262a416c623003a))) (q (q (w 0x1c6441d48439896 0x12ac369483b824e 0xe6457582630432 0x13fc5ba82eb0c9a) (w 0x1fd4093819f06de 0x2b2c3518ce28da7 0x185c1f28cf30596 0x165c50184f9046a)) (q (w 0x23cc60e8be514de 0x170c4728c930da6 0x20ec37686dd0ed6 0x2264222884310ea) (w 0x237446885cb0606 0x2c40687f5033e 0x299402c8769105a 0x189400e88ab11de)))) (q (q (q (w 0xfc45c842cb8c46 0x1b4e52d8c148c2f 0x294a3b4c163157d 0x8a4706476b8412) (w 0xd92406c293052a 0x52c496482d8492 0x5144f1483b8016 0x222651786489087)) (q (w 0x20ea46ac10f152d 0x2bf42bd483b87e6 0x24b60d387708af7 0x1dca499c0e7030d) (w 0x1e4a4f1c1a3035a 0x78c707492d925a 0xdec2fd8a3093ef 0x27de0ed89f69417))) (q (q (w 0x294c12a81e71849 0x28be0dd8544943f 0x2afe09f81430e05 0x2f82577c4b9135d) (w 0x186c5bc4afd8492 0x2d1646483b8960f 0x165a5a5c1431575 0xdbc41a4b538826)) (q (w 0x24b64f1892c96ab 0x29724f1cde31159 0x6443b94a5d864a 0x325c2a347738336) (w 0x138e09384e296b7 0x22d25bfc90b0e2a 0x6c43c44b95833e 0x2e565ca87ee978b))))) (q (q (q (q (w 0x20d25f2c1970f25 0x1eb25f3c11d06e2 0x2f44804bfb835e 0x2f1445a4c1d9a92) (w 0x1e9c0d68782978b 0x7e4188420b8416 0xaa43c343298652 0x67c2c7876e9877)) (q (w 0x2f960c88be4987b 0x2ba60cf8ae90edd 0x20d25fdcbfb1169 0x1f9a63bc11d06da) (w 0x325e71487c70322 0x4124e1c9c302ed 0xf7a66dc0ab01aa 0xeb45b54ce38b4a))) (q (q (w 0x33d6196866a96d7 0x33ee1b68a9f15c9 0x1eda68bc46d0739 0x2f965f287950346) (w 0x346e16782410ea1 0xd7a358c74f0d61 0x311a68dc3611a36 0x76a623c139026a)) (q (w 0x75c1ae4d75826a 0x1d3c3588969026a 0x4e609c8d748d63 0x1dd26bac24903ad) (w 0xe726c5c7b7034e 0x6ac45b4d958636 0x67c3ee4db78f9e 0x16946474dcd909e)))) (q (q (q (w 0x362a6eec9e11bb3 0x299c3a047738ee6 0x7d41474a6799da 0x1b441ce8311052e) (w 0x15ec3ee428f8dde 0x141c5f3457b9a5e 0x33b64e4849097cf 0x34e2587c9a5161d)) (q (w 0x5ca697c1771216 0x4f468a4d39968e 0x1400580ec9a2b 0x377e5c583449b17) (w 0x60e0c1812d0dfd 0x23a20bfc17f1986 0x5fc3c64de38b82 0x1ec40d587d10362))) (q (q (w 0x62c0cf87f3035e 0x35c6eb86fe82ff 0x1f443c6817f01a2 0x6ac0d887f30f62) (w 0x1bfa0bfc19f035e 0x4326f9c0d701a2 0x1e40b94df58b5e 0x2e0e0a18b8280f3)) (q (w 0x23340d38c310fa1 0x37de3c6817f1172 0x37dc0bf842d1171 0x9e413b81729bef) (w 0x23344d942798b76 0x22e46fb818b0a8a 0x322c37f45bb82fe 0x62c4b58185012e)))))) (q (q (q (q (q (w 0x65c3f9817f1172 0x16ec3d881ad0f1a 0x10f44744e01852e 0x22e47008841053e) (w 0x1ec40d6878d02fe 0x10f46f1429f8b76 0x6b43c6817f1172 0xa9a6f1c5bb0f62)) (q (w 0x25ca153c52f0712 0xa9c478836f14b6 0x2a8415882351842 0x946458325052a) (w 0x21cc08786ff10b6 0x2a640c2809719ce 0xa7c6f1807d12d6 0x68c3e8818b119a))) (q (q (w 0x65c3f981ad0f1a 0x5fc45c85bb0f62 0x174097816c853f 0x37dc219847f053e) (w 0x1fcc3c687d117fe 0x1ec40cb81ad0346 0x62c0bf88b90b76 0xcd4610405d919a)) (q (w 0xa7e2d28bc282ff 0xa52153c2091285 0x28a218bc249062e 0x1ec21f447f8052) (w 0x25ce22284e68b77 0x1fd25e1c2f70cb5 0xacc03e4de384a2 0x340048cee9bef)))) (q (q (q (w 0x33bc1228bd499df 0x383649d807c9c03 0x190411486a316f5 0x17642eb87070c1a) (w 0x1466f4e0f84d6 0x94a70bc25519bf 0x174c6474cdf99be 0xa4441f4e198c82)) (q (w 0x25fc28a483f852e 0xcec32044ad895a 0x21944a08d2e8a2b 0x17dc3ab8bcc92ff) (w 0x99c12e8350979b 0x3876161831284cf 0x10e60de84390c05 0x1512301c94300f9))) (q (q (w 0x2c5a70fc52f036e 0x31ec6244b178c1a 0x19843068dda98f7 0x2f0c32046618b66) (w 0x16942e989350c1e 0x327e64f86409bb7 0x245bd8a6f0e7d 0x36683800f001a)) (q (w 0x196a007c2910a8d 0x109c59c4e2593a6 0x38ae2e188b49c53 0x8346ed4e319166) (w 0x29ba106c5b30caa 0xa5c49a855916f6 0xe2c69e839b0b86 0x1cac3778a6506ce))))) (q (q (q (q (w 0x156459c8ba49bb7 0x109c1c6839b052e 0x10bc21589650842 0x29bc0074e3386ce) (w 0x38cc13682711c6f 0x14fc39586ef1bb6 0x10ac2178965041a 0x38aa106c61b14ca)) (q (w 0x34cc459826d14de 0x10ac30d8a65041a 0x219c3ac87c6841b 0x7bc2d98c8e9bb7) (w 0x8d45374e2b884e 0x4542e18351126a 0x38ce6838c4306da 0x27843a88b7b06b9))) (q (q (w 0x14fc395867b1c66 0x94469e8d331b02 0x10bc21589651c56 0x2d1c306865a9a67) (w 0x27846c0c4270e0e 0x2d6a106c20d1a66 0x15f4320822918e6 0x34ce0f587070c1a)) (q (w 0x832715cd2913e1 0x385c007420d9a66 0x2b2c44e400f8bb2 0x34bc4324acb90ce) (w 0x1cac695897e9a67 0x15ec565853f16c2 0xa4c5fa80250472 0x3c2cb80cf07ca)))) (q (q (q (w 0x18742ec85d31672 0x19040e38a650c3e 0xbdc1c483810c36 0x10ac4b28421084e) (w 0x94430781f1085e 0x371c699497f83da 0x2d840878a3b1597 0x2ce629f872b1282)) (q (w 0x219a699c61d0af5 0x170c1b688b51ab2 0x213c3d38a13183a 0x34cc59c88b30f8e) (w 0x389470c833b066e 0x183c128897f1b02 0x109c10681ed03e2 0x836217842b12ca))) (q (q (w 0x38aa307c55d07c5 0x2d6c19f497f8446 0xcfe17b84f914fa 0x2b2a509c38b1065) (w 0x284c6988385153e 0x13e453e833f067a 0xcfe17b831f06ce 0x13e469885b30cad)) (q (w 0x284e27c8a7d1426 0xcfc509833d1a65 0x368a19ec2f712ca 0x378c3f387e50716) (w 0x312219ec629067a 0x175c694807d12fe 0x108419e8e2915a2 0xbdc53e842f0856)))))))) (q (q (q (q (q (q (q (w 0x13e4307865b193e 0x83427c89c50c3e 0xd9c0d88b14841b 0x27843c2855909f2) (w 0x190219ec9c51162 0x23d219fc57d192a 0x33c1498bf5150a 0x274c2ec8a65001e)) (q (w 0x10bc215833d084e 0xe0430d86410c3a 0xcf400682f70712 0xcfc217842b0c3e) (w 0x38da006c6550ca6 0x9b4138861b14ca 0x404613400d801a 0x142858189030a))) (q (q (w 0xa442eb8c8e801f 0xcf45378547084e 0x186c532842f0856 0x30945144101801a) (w 0x3864149800f0446 0x187430789d31c1e 0x3e2138dd90c3e 0x183c5cb861d19bd)) (q (w 0x340808dd9001e 0x10bc215833d084e 0x3e307865a801b 0x195c2d985d718f5) (w 0x183c64f82f70c72 0x34a43078a7c8203 0x34007810100fa 0x36217842b067a)))) (q (q (q (w 0x832007c0051451 0xabc626400d801a 0xcf60cb8c1c8203 0x2c9a19fc24b1b29) (w 0x1c0411e460f895e 0x13c1fd83e987d2 0xd3c27184e704b2 0x1d2c33d871906a6)) (q (w 0x96609385e90e9a 0x2e3231cc197158d 0xb3c5324653822e 0x25fe3118da48e03) (w 0x364a509c33f00f9 0x2c566648a9f8a22 0x1a9a54fca9f1135 0x2cac3af81f9005e))) (q (q (w 0x58402d82690e72 0x2c542fe8a9f0c9a 0x69c34789d91122 0x1f0c44d86e70dd6) (w 0xd9c1bf8381072e 0x92c519835d021e 0x172c43c88070b06 0xb8415a877f052e)) (q (w 0x222a1cbc899147a 0xfc427b45fd8a7e 0x330c5a5898c8d4f 0x64444587e3157a) (w 0x68c3d1806f0356 0x1bac5b687c28dd7 0x18d631a87e28f47 0x4c431a47a38f46))))) (q (q (q (q (w 0x1bc37587c30f46 0x1dfc0d8888a8c6b 0x2ec46f246eb8c6a 0x2a643f147a3886e) (w 0x1bc0d3819b0f86 0x18d631a877f0dd6 0x2642375cc310a89 0x14f201ac03501ba)) (q (w 0x24440bc47c389fe 0x226e1c18d70900f 0x108a488c24b1ab5 0x120c05b49918166) (w 0x120e13f8310816f 0x71254cc1bb1369 0xb9433644c98992 0x196c30689b0953f))) (q (q (w 0x2c5628084e4957b 0x88614882211285 0x2c9e1c08aaf0cb1 0x1cd259cc24b14dd) (w 0x175414847358436 0x16642eb8a768bab 0x7043d14b4b8496 0x2d6e488801a8f47)) (q (w 0x22546ad824b1775 0x2e344888290971b 0x244653289370036 0x10210fc21f0dd1) (w 0x16942b540419222 0x346c6428bcc9223 0x2e3607981e9059e 0xa441248c871319)))) (q (q (q (w 0x16945c68809147a 0x223c32d865901e6 0x181c447870681e7 0x6c02080f31013) (w 0x10430d8937112a 0x24dc07b889481e7 0xf7c39385fc81ef 0x264c07b84f90caa)) (q (w 0x186c4e883990dda 0xd9c020888f0c6a 0x225400d8381147a 0x87c1cc40f7926e) (w 0x194444c89d10bb6 0x28f407b85f90c0a 0x6c07983670702 0x10449b88950c6a))) (q (q (w 0x222c4cb86f081e7 0x13e421a84310efe 0x3de44786350cba 0x10449b88091129) (w 0x20c44888658843f 0x17f421b872687bf 0x223c31a84f90caa 0x10dc53e856a886f)) (q (w 0xe6437689931062 0x24dc44a83df06ce 0x10410f8da50c6a 0x3dc44c40f381e6) (w 0x40463c86071062 0x3cc1c285b3172e 0x10449b88951096 0x27c22f40f38036)))))) (q (q (q (q (q (w 0x28e207bc47509d6 0x87e02085dd0b8e 0x1021efcd9d0081 0x186c1cb443792fe) (w 0xa446058397886e 0x225407980411096 0xf7c449824b126e 0x6c44d821f00fa)) (q (w 0x10dc1598bc0886f 0x1f41ef88930496 0x24dc44a801b043e 0x359c5ad829087bf) (w 0x92c6cd44379122 0x1f451e82cf06ba 0x17741ef8437043e 0x6c49b88950082))) (q (q (w 0x36741cb889287bf 0x6c51e82cf1096 0x10649b88950082 0x106020821f1061) (w 0xf7c53b86df0521 0x10449b889501e6 0x6e00d821f1062 0x1bea020c29500f9)) (q (w 0x3032079c4a3094e 0x87e4a18a33004a 0x1ef41f88427174d 0x214c0938115109a) (w 0x344c3a18350872f 0x16842d2885f06de 0x18842cf8597046a 0xf7e53f801b0a9a)))) (q (q (q (w 0x23c21bc0b916e1 0x19e438c817709ce 0xfc442683e50dba 0x2b742138ddc8947) (w 0x15ae11a835106ce 0x2684573842b109d 0x344c1b786490ec6 0x166453785a110be)) (q (w 0x29fc00d854d0c42 0x17f61f8884d07ca 0x10ac3bd819d109d 0x17f42b584a317d2) (w 0x171c415419d8036 0x6240738cb48947 0xfd4251819d0fba 0x24ca251c01b10aa))) (q (q (w 0x1ef432e80a702c6 0x213c573850110be 0x1c6427284f90856 0x164c2b587dd0dba) (w 0x128c2fe819d109a 0x6c1ef83e507e2 0x1f745eb8188833b 0x166c0ce810f072e)) (q (w 0x295a0cec01b0a9a 0x87c5dc43978492 0x2f3c0c4839707bf 0x15ae25585408947) (w 0x2faa1efc3df0311 0x1bb442c89930856 0x62c42e8d170b7e 0x36625580d88b37))))) (q (q (q (q (w 0x1ef458b8be710bd 0x36442781b71362 0x214c2cd861b10b6 0xa5c3ce801b0316) (w 0x29ac2c98855109a 0xf941ef884714a6 0x322c14a841d046a 0x2e407380d7004e)) (q (w 0x140c4818511ea 0x217c5a38b3c87bf 0x10ac1058e01175a 0x216470682b3084e) (w 0x211c0aa88550b7e 0x9ec4298a290496 0x35c0878007000a 0x8d4645829707be))) (q (q (w 0x166e0138025052a 0x10742cd814719d5 0xf7c0028025004e 0x169447c843e8b37) (w 0x217c32e85ab0b26 0x213c3ce8bf31666 0x5940da81630366 0x144268155036e)) (q (w 0x61c0c583df000e 0xa4c14b82950b36 0x1b4a2d5c943108e 0x1ec3bd85fd86da) (w 0x211c2d581330f7a 0xa4c4a18235052e 0x61c1ef810f052a 0x2e1429f45ab8b36)))) (q (q (q (w 0x43c42786058a02 0x107442683e50316 0xf7c09887bd14d6 0x166c0c385ab0052) (w 0x38442fa835c8ca3 0x7b45bb8a9116f2 0x19442a1842b0572 0x8141258a7700f6)) (q (w 0x19462cd81870b56 0x2b9c2138dd910bd 0x1c842df89a110b2 0x213c3ce8bf30a82) (w 0x5540db81630366 0x29ac1f2884d0ca2 0x16ac0148855083a 0x43c003800510a6))) (q (q (w 0x166c0c3818b07be 0x127470b43df9772 0x287c02981890486 0x12761ef84a317c2) (w 0x95452981e7041d 0x128c24e841d00ae 0x12761ef8be107be 0x163a2cdc3df17c1)) (q (w 0x16ae42685010316 0x1394328c3e50cc9 0x213428084890b56 0x16ac0ce8b1a8b57) (w 0x128c0a0810f108e 0x25c0c380a70f7a 0x12742cd824d0ffe 0xaa42fe419d87be))))))) (q (q (q (q (q (q (w 0x6f4215877b10b2 0x1ef40c3819d109e 0x211c08780a7012e 0x9343ff82350946) (w 0x6761ef849d0b36 0xdb460a811d14b5 0x24e442c884d0552 0x150c215877b0f7a)) (q (w 0x16ae42381bd036e 0x217423685650c65 0x1c9430d891310aa 0x3642a08adb10b6) (w 0x62c05c884d0f3a 0x16ac4278b89199e 0x32b4071809b0036 0x214c0ce8189030a))) (q (q (w 0x9343ff82350946 0x6761ef849d0b36 0x252a1efc11d1629 0xacc643449d836e) (w 0x166e2fd8a948947 0x215a20ac41502d9 0x1dc69c45ab8b86 0xa9467a40398072)) (q (w 0x1de1cd83990542 0x2fdc1698e210e05 0x92c13046d38412 0x3612369c6d30dbf) (w 0x80c3698381070a 0x1bc651982608da7 0x1bc41ab840d04c1 0x80c4648d090eae)))) (q (q (q (w 0x1664130440d8da6 0x103413682770eae 0x9b4104845c84db 0x27457c8702881b) (w 0xb4c5328209081a 0x9041ae824104da 0x1b7c68c42d384da 0xb4c68489e90e06)) (q (w 0x103413682031192 0x250c130426d8412 0xce46c2426d84da 0x24041cc42d3866a) (w 0x11762df88a2881b 0x23a2369c32710e9 0x1f4a36fc8db0b7e 0x49c43846f18322))) (q (q (w 0x93c5ae4757914e 0x1524279424f9706 0x186c2f785ed06be 0x276405a834c8a93) (w 0xdec3e340b58db2 0x79c2d98a168bdb 0x123c4e08d208eff 0x1fe400647ff8182)) (q (w 0x20ae67681769013 0x36b2418c36903bd 0xd241cc484b87ea 0xd261098219061a) (w 0x223e2138a0f0e0d 0x23a22afc3f10abd 0x29946f885bf14de 0xfc447c489391b6))))) (q (q (q (q (w 0x88612582209137 0x2452464c69f0b31 0x20da480c325032e 0x1e2265c4cb09a2) (w 0x92c03e407980f6 0x33467687fa89a3 0x13d429b84f6906f 0x244615787508a6f)) (q (w 0xa36164891b051a 0x1f9a48ac2b304c1 0x24de6d887a7032e 0x252e1cd899b0c95) (w 0x26ba031c40f00c5 0xdec4c1440f937a 0x25fe46f87cb0f0e 0xe6a4c6cdcf116d))) (q (q (w 0x28443f3499b99b2 0x16262c488b0937b 0x260e3f689830f0d 0x1fd24e0c24b0b31) (w 0x30424749d182ee 0x3a467b8ce6891f 0x142e002850a93d3 0x1072507c5d70571)) (q (w 0x11f432d44098812 0x1784325447d8c4a 0x27641a78a1f89c6 0x49c34b86d913ea) (w 0xf5a51ec4ff12c6 0x7b46304a7f80ae 0x30822dbcc830b6e 0x18347124a95870a)))) (q (q (q (w 0x12a429e4add875e 0xebc2258bfc95f3 0x2c5e0728188962b 0x156c1374b5b828e) (w 0x2b4e2208ad284df 0x1cba5aec0dd1ad1 0x90c5ea472f825a 0x2b761db8adc96e3)) (q (w 0x16ba583c61f160d 0xedc58a4b798ab2 0x27864f08c8e962b 0x148a5c1c1eb0861) (w 0x154439a41cf839e 0x132e26984ca8a47 0x2ffa2a8c5b70b69 0x2c12745b5836a))) (q (q (w 0x76314801c849f 0x5e22dbc24b129d 0x1cd6034829d120e 0x6222a4c5490bed) (w 0xa5c6af494f81ae 0x2ca6594848c970b 0x341a5c4c4a918b1 0x20b25c6c3850702)) (q (w 0xc9c3ee482d8296 0x2f0614c8522972f 0x2a9a5e7c27f1a85 0x4743e348f991f2) (w 0x13d44cf87be954f 0x267e26e84f90a22 0x21d25eace2f1165 0x2325ebc79f0662)))))) (q (q (q (q (q (w 0x2e5c3fa42e385c6 0x1b4e3698846972f 0x2f9e42c832711d5 0xe561ca82770a2d) (w 0xcf228bc32716c9 0xdec43b4be986de 0x24aa5f5ca050f7e 0xacc488492b8c12)) (q (w 0x13d461484f69223 0x2c4e1b78b1297e7 0x9be2cb826f0b3d 0xd4a5fac3f307ad) (w 0x111416184e7134a 0x15942b6892897fb 0x250c09f872c9253 0x8a466b831c8e5b))) (q (q (w 0x91414582b903d2 0x61c0c4807b1c6a 0xa4c01483f697ff 0x302e20d826117fe) (w 0xd4a60eca0706a1 0x29ee161832b14f6 0x309651a88eb0f5e 0x28dc5258a7b0f55)) (q (w 0x18740848c250b7e 0x43c0498495033a 0x38c11282230312 0x754332820f0912) (w 0x8d412681f50052 0x29dc148829312ba 0x1e1a049c41b04c2 0x24c14b807b182a)))) (q (q (q (w 0x27c0aa8a6b1816 0x984125895d049a 0x75a049c7cb02fa 0xa441498ce10052) (w 0x1b9436b8c1c892b 0x61c4ae810f0126 0x1cb40148295046a 0x98404f8e1b004e)) (q (w 0x6dc513845e8127 0x1e2a51bc09f0266 0x24c2df87cf0bfa 0xa5c087807b146e) (w 0x984396895d092a 0x8d40138187078a 0x27c70d8029052a 0x17f62df88de8127))) (q (q (w 0x3a45ff472d91da 0x14c1fa8cf717c2 0x125404980050286 0x118a049c09f04c2) (w 0x6dc51b8a270c42 0x118e04f8187036a 0x123224ac545144d 0x1b7430d870d195e)) (q (w 0x10b403c836706a2 0x6c23c8235092a 0x3dc232845f052a 0x27a42498c8b02fa) (w 0x2e406b80e71622 0xfd470d815508c6 0x27c0498a6b083a 0x257408782610882))))) (q (q (q (q (w 0xb0c478409391f6 0x3de1a8835306de 0x23c2231c41b19f9 0x3343f644939a1e) (w 0x7f4020449590aa 0x69c3c14a2783ea 0x19aa51bcd650f8e 0x86432682eb04c6)) (q (w 0x73a53dc39b0732 0xd3c1a6804b04ae 0x1e5419887f49623 0xee42d8865c97ff) (w 0xac46274c0b968e 0x317c08142b1855a 0x25604c809506aa 0x322409a8a331921))) (q (q (w 0xdc64480950562 0x2560c582b1192e 0x2ac1118df502dd 0x1fac6448293026a) (w 0x325c04a82b1006e 0x29dc4ff40378316 0xde2168036812b 0xda0b7c42d126d)) (q (w 0x325a01bc16f03d2 0x1c0468e4223885a 0x29dc15a82b106ba 0x32441a3827b12b6) (w 0x1c0601b82231ada 0x317437b8c7f0205 0xd1c13d895b17ee 0x1fac15a803913fe)))) (q (q (q (w 0xe60588d6d0e9e 0x256e3f585310869 0x256c58586130869 0xe63f58039012a) (w 0x349437b803300bd 0x1d3c01c82b1189e 0xdc1118d6d0e02 0x2a5a01bc18b02de)) (q (w 0xb0c5334039934a 0x16fc21587f0812b 0x6a21ac7ed0563 0x16fc61d47018c3a) (w 0xdb44908a0692b7 0x26dc61b8b449243 0x10ac212852b0a4e 0x26de38984e48a57))) (q (q (w 0xbe608582f90209 0x219408b8d370f7d 0x272430741179a56 0x2a5c53c85e69393) (w 0x2e0a4ffc7470db2 0x1e92533c5a51632 0x354c4264a79864a 0x2e0e110807c968b)) (q (w 0x30563f881910f9d 0x2ddc32e85b304c1 0x1e5260ec52b070a 0x2f0a612c7f5095e) (w 0x6c43c74bc385f6 0xecc3834c299176 0x15d62988574986f 0x1e4e3c981ab0f4d))))))))) (q (q (q (q (q (q (q (q (w 0x3a61dc1a30f8d 0x3e14a8be10052 0xd42624c54d0b3d 0x3445a645eb8bd6) (w 0x2bd40c28bc712be 0x2d364b48a3295eb 0x313e3c5819b0fe1 0x66c3b887850f45)) (q (w 0x17ec2f34785832e 0x62c6ea89368bcf 0x331c28f893898c3 0x31e61d78ccf08a2) (w 0x111463dc12709cd 0x1eaa642c3e51907 0x23f431c87ad0b86 0x1dcc1ce8c910dca))) (q (q (w 0x28ec19a810f027a 0xa4c14b831f101a 0x23745a188b2990f 0x2d0c45a4c898f56) (w 0x32242e188e50f5a 0x37421589651956 0x7a416482b9063a 0xa4c14b82950482)) (q (w 0xb26104861f054e 0x904164891519dd 0x8241538293052a 0xa9c1048b5b190e) (w 0x23042e188c4922b 0x356a643c2a71687 0x24561538c87122a 0xdec46f4c878a8e)))) (q (q (q (w 0x1e1c3e5888f0e6a 0x43c03e85c711f6 0x156c5f9813d0ee6 0x358c1f88a650b2e) (w 0x188c48a807d190e 0x2e8432d491596b6 0x156c47c835713a6 0x10bc2cb859f1732)) (q (w 0xfc444d8bf314ca 0x10bc1304b5b8c46 0x245648a8b5b1733 0x2d6e46f837b0f95) (w 0x1f248ac0071229 0x34144464c879b1e 0x15542a7889f1196 0x1f2c14f88de8a9f))) (q (q (w 0x13427c850109fe 0x236c46e88b30952 0x160c451887f1026 0x62c6ea8964853f) (w 0x322613d88fa911b 0x323e47d82a704c1 0x171c694829f1121 0x1154459429f8c46)) (q (w 0xa7a64ac89111ba 0x323c215888d122a 0x223214fc07d0c3e 0xb246ff4c9f8856) (w 0x272c1ce848b063e 0xeec39587210dde 0x327c21588a51be2 0xa4c14b82b31452))))) (q (q (q (q (w 0x82414a8241191e 0xa7c15380050c46 0x362457c42c9922a 0x32542e188e5116a) (w 0xa9c64f842b0592 0xb2648a829f191e 0x27e467883351bfd 0x43c1ac81cb1446)) (q (w 0xb246ea8b170262 0x10ac6f888a51ab6 0xacc14a82410c46 0x28a41dd82090526) (w 0xa7c1538915000a 0xe0441942c9991e 0x109c164861913c2 0xa4c15982950482))) (q (q (w 0x323c14f82a70412 0xa7e58282418c3e 0xa9e3d981970fe9 0x982164c5c70f55) (w 0xa7c10489431276 0x18e43d742418482 0x242a14fc7f10eae 0x2b1a31ccb6511fe)) (q (w 0x20ce3da87f71b82 0x2ac43f682851145 0x27e619a8d54922b 0x2cc082847b00f1) (w 0x17e02f82710846 0x135a16fc62305bd 0x2df401580b30786 0x17c0048207006a)))) (q (q (q (w 0x375464b858913f2 0x62c44680330c4a 0xc72015c0dd0c3e 0x143b5403585be) (w 0xae0158c6080bf 0x81e32d8ad10719 0x2bf216fc3f5167d 0x88c3b943c3800a)) (q (w 0x28cc6048bc88447 0x135e0f48aa488f7 0x84112801d041d 0xe745e787fa844b) (w 0x1d7437789410da2 0x272c37786448b13 0x62c0c346458e1e 0x22364d985448ed7))) (q (q (w 0x1c7a2e7c5cf16dd 0x6024d9c0e701c6 0x26545b24181825e 0x27e605e890a932b) (w 0x1c0a0c0c1b50301 0x36fc4594aa58b82 0x2c1630f871e95fb 0xaf248ec4b51239)) (q (w 0x2c5e0bd817700ce 0x2cfe27c8b3d0d89 0x377a5b7ccb10a81 0x2df60d78331096a) (w 0x22e2168c2d11081 0x10ac47448418856 0x31860878734979f 0x1bfa0c1cdf30305)))))) (q (q (q (q (q (w 0xb445e4813f1902 0x257c67281829903 0x24ec0e541838366 0x28cc18b8b5e991f) (w 0xc5e16882490016 0x37c418b8a6514d1 0x1bfc6068d82862f 0xb4418b8df118fe)) (q (w 0x29a61958310862f 0x1cf264fc5110a7d 0x168e11e85a30d72 0x96c021805b0b0e) (w 0x1a3c4ec81610c9a 0x1ae64dd871a8b0f 0xfa239ecccf1151 0x139412d804300b6))) (q (q (w 0x1b644fa816106a2 0x12bc247425b8d1e 0x123e4cb8b6487d3 0x99c11e8089187d) (w 0x216a4cbc351069e 0x1bfa61fc8ef0c3e 0x2aba65ac1370276 0x8841c64cd78496)) (q (w 0x58c16881e903ce 0x2a561c08a9499bf 0xfc445484931031 0xf944e085a111e2) (w 0x43c1688a6518fa 0x337c54a816306ce 0x58c0b2865c8927 0xaa4216878c9033)))) (q (q (q (w 0x37c2154cbad179e 0x32d266fc2d1048a 0x37c46678a6b0052 0x327c3e84cb5919a) (w 0xa4c6d088a9196a 0xa5c1a886dd1326 0xaa445c8bad06de 0x355c29f42a985a2)) (q (w 0x37c463982271842 0xb44149829119be 0x1b9441088411326 0x23c41a886dd0dae) (w 0x338c6ec42278552 0xd9c4668df11083 0x2d1c309865e993f 0x23342eb84270e0e))) (q (q (w 0xb4415982af1842 0xd9c64f8a09196b 0xaa44788347044e 0x5fa154c6df044f) (w 0xdbc478417f8672 0x107402b8a288673 0xc8c1978c3e993f 0x337e104801c987f)) (q (w 0x167a670c3f1131d 0x28241cd4ceb94ca 0x22a41ef871b0dde 0x17467583e507e2) (w 0x37c40ac8347052e 0x2dd43898ae687bf 0x33d444988f099eb 0xf941f888a900ba))))) (q (q (q (q (w 0x8d46f8829719d6 0x32d267ac05d0552 0xacc1578c210712 0x4c45e44cb585a2) (w 0x12843654cfd86fe 0x1bfc0e582e91286 0x2fdc64082f311e2 0x27ac29c835d1942)) (q (w 0x92c62e8cd7062e 0x1b2e1688cfd0fa2 0x2a5423d8493030d 0xad46108cfd0d96) (w 0xa5c16882b3055e 0x11ee6f886df062e 0xa5c02e83251071 0x216c3d888971962))) (q (q (w 0x14e407080d101c6 0x21cc67a810f0312 0xf7c3e8449388f6 0x37c46f98183049a) (w 0x21cc67a810f0312 0x225a1efc2d108f6 0x264c37f8c7516de 0xe740fa86ed155a)) (q (w 0x27a442d8325137e 0x62405c83df0f62 0x33d40878df10926 0xb4414b847b10e6) (w 0x12da1efc53900ba 0xc9444b83111962 0x27a437f885b01c6 0x14e402e80b91916)))) (q (q (q (w 0x93414981f50f62 0x11ee16883df0522 0x8d402e810f0551 0xb44148824b10e6) (w 0x124c23d81888927 0x62223dcdf107be 0x11fc1494317862e 0x4fc14886ff0496)) (q (w 0xb4450a8317028e 0x8d4113431787be 0x238c2de829111d2 0x21cc1ef805d05a2) (w 0x8d41544493862e 0xc5c439805d0522 0x1b2e08782d107be 0xa440c4824d1be5))) (q (q (w 0x1b2c23d83df05a2 0x37cc53f88a89073 0x124c1488189023a 0xc5c43986cb1072) (w 0xf7c23d81830fa2 0xaa20c1c2d1119a 0x333c11a88a9024e 0x17416888cd0522)) (q (w 0x21cc6f881830fe6 0xc5e6f882d114ee 0x29dc4398b73044d 0xc5c087805d05a2) (w 0x236c2df88e91be2 0x9941e8821c844f 0x1d429f846b0806 0x1a6c3428ae300e6))))))) (q (q (q (q (q (q (w 0x1d60bc88fd0e42 0x169432c8cd71411 0x1d41ce421d996a 0x5e447e86e51042) (w 0x1744658885103e 0x1e3414b81830fe6 0xacc61082e1056a 0x1d611382d1055e)) (q (w 0xabc159821d1841 0x8761b3822705a2 0x21cc1258a651775 0x208410e88f116ea) (w 0x89c168829700ba 0x424112833284cb 0x2c436a82c11286 0x1f44352866b10e6))) (q (q (w 0x207c1bd837906de 0x1fcc16888cb110a 0x2e418f82e10306 0x8437f42258f62) (w 0x2c43a78bf70212 0x41a18bc2d106fe 0x1444199c15f014a 0x14e402e87d1038e)) (q (w 0x89c16882b50306 0x92c18b894287a3 0x18ac300431785a2 0x1924183808908d6) (w 0x21cc4cb834f0c9a 0x207c11283d1062e 0x30842c1827b110a 0x19403382af0566)))) (q (q (q (w 0x1a3c36b831f0942 0x1ec405c86e713b2 0x1b9447e817701f2 0xb4415a878d04ca) (w 0x1fcc02e8075044e 0x13e419942258306 0x2cf410e87d1038e 0x1ec411288f1196a)) (q (w 0x1a3c0bb80b901f2 0x99437286e711fa 0xacc610853900ba 0xad40c187f3055e) (w 0xc7c250822705a2 0x224c19c40f9987e 0x1ad43348089069e 0x207c1548235047a))) (q (q (w 0x1b5c168827b110a 0x1fcc02e88fd02ee 0xbcc1ae421d8306 0xc5c0e381070472) (w 0x14e4168824b1286 0x2c408442258306 0x2f84478802107a2 0x1b0c16283031126)) (q (w 0xa541a780890006 0xaa410e823506d6 0x221440f822510e6 0xacc61082e10b06) (w 0x1d40328067055e 0x1b5c25082b50f1a 0x5dc05c86e70d1e 0x3e41ce86e511fa))))) (q (q (q (q (w 0x174113829705a2 0x293a044c1830fe6 0x2243d88cb1017a 0x1b9447e81770a72) (w 0x89c14b80f9073a 0x2260c187f300ba 0x12d442d833711dd 0x8760c187f3017a)) (q (w 0x12cc3388d730a7d 0xcec42d88ef0186 0x23c410e87b102fe 0x22417b82fb1942) (w 0x1bb447e899302ee 0x207c07c839d0dca 0xa5c02e88cb110a 0x19c15782b31842))) (q (q (w 0xad43c6807500ca 0x60c3f9822705a2 0x17602e854080eb 0x17439586ef04c9) (w 0x199a02ec6df00ea 0x21cc09388a907e2 0x1fcc16882711792 0x17408782270306)) (q (w 0x226093873c80eb 0xd9417882211841 0x43c168824b1792 0x21ca03ac07500ba) (w 0x1fcc46680750112 0x37c402e810f0306 0x13c1fe85a280bb 0x268458984e504ba)))) (q (q (q (w 0x2f3a027cb750dca 0x236c02e88b90b7e 0x1eba03ac62100bb 0x3e621580899bda) (w 0x2f940bfc52f0a89 0x2adc26c41838316 0x1eba10ec5a507ba 0x8963cd85c1085e)) (q (w 0x1e6464582b50111 0x33940c28187012e 0x13fc5aa4089844a 0x13ec27e89de844b) (w 0x36c40448792844f 0x2260c5820b0f4e 0x216211cc61b00b9 0x300211ec7af0182))) (q (q (w 0x3e204ec09d0bde 0x8c01d4265817a 0x8e24f810907b2 0xaa61d685b113c1) (w 0x2dfa168c9ff0d2d 0x262a17dc9ff09f2 0x24ba183c8dd0496 0x15344c589c10bae)) (q (w 0xc1e46e83070522 0x1ec2cc8273141d 0x26cc0c38a930a9a 0x1453581570522) (w 0x2372139c3c5000e 0x89447943179316 0x6dc0b2865d1176 0x33444d9818702c6)))))) (q (q (q (q (q (w 0x22ac5428157046a 0x21d418b8a6b04e6 0xf940038005021e 0x89618383c5083a) (w 0x23cc1f28d0d09c9 0x1c4c4558a6f18fa 0x188c14b8a650736 0xd9c4978be10522)) (q (w 0x43c4c5800717ee 0x1fd43788149026a 0x9ce46e8135027e 0x38042158b3f1175) (w 0x16fc4fa84e511d6 0x1074514869707ca 0x217454980290b22 0x142c38f8241052a))) (q (q (w 0x237408788d10912 0x31f447243079156 0xf0c3118a650b86 0xc1a199c8dd00aa) (w 0x89444c898b14d6 0x1c7c14a802911ba 0x288c29f43078666 0x1bb41c088bb1326)) (q (w 0x257c1cd8d770376 0x9c42b08131028e 0x5dc14887f5052e 0xd942368367021e) (w 0x1b9447e81530622 0x7d4679839b05e2 0xa4414a8a91052e 0x2742199c85d06ce)))) (q (q (q (w 0x23f4519810f0ac2 0xe6c2e186e511ca 0xa5c10488dd1a12 0xccc14882951522) (w 0x3802199c8d106ce 0x16fc47288eb143a 0xccc46e88d10b86 0xce61998360866f)) (q (w 0x16fc1678e0111d5 0x1c64468897300ba 0x22ac15d83130d9e 0x107453583e506ba) (w 0xcdc42e83331316 0x237401481f5021e 0x2f8419c82251132 0x33ca199c295066e))) (q (q (w 0x9cc5fb8bb7151e 0x2a4467942739526 0xcde5498bb706c2 0x33cc1bf86f1060d) (w 0x9cc1488a9304e2 0xc1e13983068673 0x940108103054d 0x62c378874f0e3e)) (q (w 0x33cc17782f3060e 0xd7414a81751526 0x40e13983370672 0xab43c7819b060d) (w 0x40e19b82910206 0x1ecc63686051175 0xf940c583330182 0x22ac44c818710ba))))) (q (q (q (q (w 0xa410487d3083a 0x51c14a8225004a 0x40c3fa85610262 0x40e5498337021e) (w 0x1e1a112ca3300f9 0x98c39c42738336 0x1dd40cb8770854f 0x6b40cd8794855b)) (q (w 0xdbc1a742ad855a 0xc8458842ef824e 0x3402183c2190586 0x27bc1a94333855e) (w 0xce6311805c866f 0x172167c2cf00b9 0x182402e433b8c16 0xeb62fb805c869f))) (q (q (w 0x1721e8c96900b9 0x17d402e43d98be6 0xb762ee82dc87bf 0x172201c60700b9) (w 0x114402e444d889a 0x11862ee846088a3 0x189a232c5dd08c9 0x177416d447b8bba)) (q (w 0xb5e16b805c85b7 0x2a7222bc45700b9 0x177453244938bba 0x136658c805c893f) (w 0x23da2b0c98900b9 0x116c02e45a38bba 0x17be5f6805c88b7 0x342a2f9c5dd0c29)))) (q (q (q (w 0x177462845f58bba 0x18066a0805c8bef 0x2d22302c5dd14c1 0x177441d46078bba) (w 0x182e358805c8c13 0x17230acd1b00b9 0x2f3402e461b9566 0x93e2ee824e8c43)) (q (w 0x2d7a2a8c5dd0aa1 0x177426546238bba 0x15262a4805c8997 0x172313c5dd17e5) (w 0x299c02e4395872a 0x199e495805c8c57 0x17207bc5dd01ed 0x17742a745758aea))) (q (q (w 0x19a65a6805c8a9f 0x172358c5dd1b85 0x1774675405d98f2 0x1ad64aa88708bbb) (w 0x98413783ed1871 0x1b5670488ba8d97 0x1b7e00283c51451 0x1bc663a81471286)) (q (w 0x2704546807b141d 0x1bc410286df14ee 0x61c63a81470a9a 0x79c11846df81ce) (w 0x17bc6ba836083cf 0x1b7c09f8c128463 0x1b7c60943618286 0x1b7e1938a0a8bdf)))))))) (q (q (q (q (q (q (q (w 0x17bc378c0e30311 0xe5c4f545ef86c2 0xd861b085ef12de 0x2f8a1cbcb0f0e81) (w 0x4bc0c445ef800a 0x26e46d7853c8dff 0x1b940a98d208e27 0x196c2d88cbe8e7b)) (q (w 0x22aa2d8c1f10cba 0xd323a0c89d0952 0x21429f47438e86 0xdb42808d90810b) (w 0x6bc044474f823a 0x1e364998de08ee3 0x1e4e56384451391 0xecc1f785210b45))) (q (q (w 0x14860dd846c87df 0x6122d1c13313d9 0x214c4c840a7814e 0x69c216877a8f33) (w 0x69e3de81ab109e 0x10b46e68dd71959 0x1e64082479b834e 0x69c047818b0f36)) (q (w 0xbde17b83408f33 0x69c0c580a71b99 0x29e21687990066 0x214c0d8888d109d) (w 0xd06053877b0316 0x214c0d88c31109d 0xd04053877b034e 0xd060d6877a814f)))) (q (q (q (w 0x1e6605381970f39 0x1e643ee85b50681 0x29c3ce81a710a6 0x6bc42741a7811e) (w 0x29e053879d034e 0x21d443386d31711 0x16cc2b08706834f 0x9c43bf434183de)) (q (w 0x1e660f787068b6b 0x7bc3cdc5af0019 0x176c31f800c8f63 0x197456882710c7f) (w 0x17ca3d8c5b30f62 0xd061a087b10b6a 0x17ca3d8c42f146d 0x10ac3d845f38716))) (q (q (w 0x100c3cc47d18be6 0x16d43e885b30cb2 0x1f461c587b08b6b 0x1fce0c589f3042d) (w 0x1f462da81ef0fa2 0x197a330c43b0cc1 0xf8e2d981ef07c6 0xf8c29984d50019)) (q (w 0x7bc3d886610416 0x16d43f985b50fa2 0xe2c1f1453383de 0xf8e2f981ef0a1e) (w 0x1e62287c2af00f9 0xe2e1c583e30aea 0x1f2121c2430521 0x16b469481018202))))) (q (q (q (q (w 0x313443743e390da 0x171c03e82af1926 0x321f1c49f07c6 0x300c2d6c63f173a) (w 0x7bc2e3807d055e 0x16b446e42af8b66 0x1d641cd8327052e 0xdb454b86d70dca)) (q (w 0x7bc1578de90f96 0xd041c585330b66 0x276c6ed42af87c6 0x14ce553889c87c7) (w 0x18ba2d6c11d1155 0x1f4a2dac3271536 0x1e6c1ca45ad8b5a 0xe5615781ef0efe))) (q (q (w 0x9c432e83410821 0x9c61c585b3072a 0x16cc26c81ef0861 0xc32138c2af04e2) (w 0x1be2157c30f1afa 0x38bc3e5895719ca 0x62c21588b30356 0x3426687068683)) (q (w 0xc9c19288dd0f56 0x257c3d5438b9182 0x10ac4598e2f035e 0x23721a0c18b0682) (w 0xe2c42a83310c3e 0x228c37785c88717 0x23042a080d90e56 0x8e430f88550182)))) (q (q (q (w 0x224430688b30716 0x12ec38384cf0f56 0x230421083dd09aa 0xd0600684a10682) (w 0x9821c5c42b1165 0x22c421143418682 0x14c4044820b035e 0x6bc61d43958a5e)) (q (w 0x68c3e443dd8112 0x24b41ee84330f52 0xe561ca83dd0a4e 0x179a116c22d19dd) (w 0x2ef43e744118e8a 0xe46e2443390e2 0x12ee2228b248073 0x200a266c6c51175))) (q (q (w 0x27ea293c141028a 0x10ac36545b38a0e 0x7ac1db83b10aae 0x6143f545c983e2) (w 0xf9411a8835024e 0x155c0f8826f0b32 0x157432c836703d6 0x21ac4e284f90ab6)) (q (w 0x170c46045e79142 0x14942f38b428be7 0x7c41c6816702d2 0x156c2ae865903de) (w 0xfc41374167938a 0xe1c29a85f3118a 0x7c432c89c502ce 0xed42ae81eb0aae)))))) (q (q (q (q (q (w 0x59e2e4855b076e 0x27044508b4f10d5 0x1f413783f1052e 0x1b2c2e388c50ab2) (w 0xedc1d885570b86 0x20a42e488b10ab6 0x7ac0f78d3d02ce 0x10bc69d416783e2)) (q (w 0x155c0f886cb0362 0xedc0f781eb0762 0x59e0b385c91162 0x307a0f5c9c100f9) (w 0x162431841ef82a6 0x9be02f801c83e3 0xec619384a90ba1 0x30921dac1670991))) (q (q (w 0x11921dbcb5d0c3e 0x2d72264c3390c12 0x26f43bb435b86b6 0xf9453e842b0fca) (w 0x17e42b28a6b0816 0x18cc6488427083a 0x16fc3a987f11552 0x12343fa8bff1396)) (q (w 0x1e541db861f004e 0x2e41ad8d8b01da 0x1f8c3f6809b0882 0x2734319435b82ce) (w 0x18941ad43b7891a 0x62c0b6877286b7 0x155e09388048a6b 0x171c69483f50df1)))) (q (q (q (w 0x155e2ab890a8ab3 0x151a2acc55900f9 0x904535855b80be 0x3b624d809b01da) (w 0x75c2aecc1b0e7d 0x26c07680dd03b6 0x1626232833881db 0x3b624d809b01da)) (q (w 0x5b6028805502d9 0x2f7404d849b0b11 0x13ac5fa40ed81da 0x88c41544eb82ce) (w 0x13ac27a810f0276 0x1bc1f983bb0882 0x26c1ad80b90992 0x26c2c480ed0932))) (q (q (w 0x162209dc0ed0932 0x157404d80ed0932 0x9c09d81d703b6 0x982076c09b01da) (w 0x9c535813b8856 0xd6e076809b01ea 0x190428a880d14a5 0x34a403e8bd302ce)) (q (w 0x29ac0128005087e 0x102407784d506b6 0x124c07680f5004e 0x59c04d8461075e) (w 0x3d40138a6b1732 0x9821adc0ed0136 0xd6c230c4510e0e 0x26c07a802714d6))))) (q (q (q (q (w 0x23ca1adc16701da 0x29ac23044939b3e 0x3b404d80f5004e 0xd6c076847b02ce) (w 0x118656c848c86b7 0x9d40d444eb8952 0x4340e08aca8353 0x55c03082290a6a)) (q (w 0xa5463f826b0572 0x9400280b91916 0x155c456401f803e 0x1b94393853516ea) (w 0x23f414b8cd100c2 0x7c64582951542 0xf9452184790882 0x31fc4ae8157075e))) (q (q (w 0x11dc20e83f911f6 0x2e40778bdf18c6 0x94002845f0766 0x26c07a802706b6) (w 0x229a00fc16701da 0x7c21f40ef88ba 0xd6c22f83b3075e 0x12a4362401f8136)) (q (w 0x271c390848d0a7e 0x2432086c69911fa 0x2eb2086c10d09d6 0x227445e8867024e) (w 0x8d44b28239021a 0x2e46458295052e 0x6a2086cc7f004a 0x171c4bf41a98316)))) (q (q (q (w 0x13ae232823888bb 0x268a29ac09b06b6 0x22cc46f84ff0952 0x14fa2aec8a311ba) (w 0x15722e4c7830f02 0xf9429a89650b8e 0x1104086807d083a 0x7c53e842b0036)) (q (w 0x1194631845f08ee 0x26c07a802706b6 0xfe420e410d81da 0x2d3a29ac027000a) (w 0x1f7c0d48c8b052e 0x1fdc5208c7f02ae 0x4343f687e70fca 0x7c215853514fa))) (q (q (w 0x318c07680f5000a 0x117c23b84790766 0x123200fc09b06b6 0x55e254810d93ae) (w 0x67c08685571c0d 0x290c05c88fb18fe 0x1422f83b307f2 0x10bc013841d07ca)) (q (w 0x3d400d801f085a 0x119411c844101da 0x227207ac09b06b6 0x2462086c8ab02ae) (w 0x2e411c810d01ea 0x7c216842f1486 0x26c00d835b08ca 0x7e24d844101da))))))) (q (w 0x1d82076c1670e0d 0x186426b865705ba 0x333c012829314a6 0x6dc0be80f1184e) (w 0x10ac2168545145e 0x26c423a847308ee 0x26c24d8465003e 0xf582ce)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,139104932995288),(7,1053962171787370666),(8,657604719695413264),(13,14362787926),(14,100614307520609),(15,14161264791),(17,4381532852081048213366829793575056),(21,123157584338977),(22,11843327642267988451354),(26,56221839838157080735432850),(27,6899870500373311791134),(28,2332717292293651395036583345496090),(32,11409866798),(38,156547503123621811077211596800598703620128),(39,170159794802573447013452860155303324549146),(44,1117024661265236065),(46,581900735316480036336145850482),(47,1053944579668435079),(49,111611974221965),(55,14362820694),(58,1761394),(59,960738189015586722443776229393),(60,8117414166479464726673),(62,1425454),(66,2028481148541439965578746426294301),(67,8670987639222433071242),(68,123155503128600),(70,282270278373146871828672757766),(71,14564114486),(73,1080979921529200795),(74,37783396492986988307603485),(78,134702389682331),(83,12214255649),(90,126035128903319903525101618),(91,995394484165582994),(103,76473450479738993235148974),(108,34760196392146285420027926),(118,1974484),(119,16107913306),(121,123314123386405015691821122),(122,8301985192757976817779),(123,94909974516707936260407322),(124,15100739608),(125,563003285641297949),(128,132503701921838),(129,1116995523670524024),(139,8043618172539943247899),(140,138554169851965),(141,12482723887),(148,122407096840672632358789126),(156,1022419930287661190),(157,1917153),(168,981886983952629915),(169,3383607),(173,12618090910408166268950),(179,229),(182,8117481711128026448011),(183,86871620329505),(191,1139534415279685789),(192,716158662482206859),(193,9335065929971051724833),(198,8855148809893817745441),(201,436899193714614286),(202,10551929440373620023313),(206,100067303481398),(210,8855139800492855271457),(211,5030592235064979864893300176011296),(226,1026944424863801489),(231,262473513392659557448776220682),(232,203417369329699),(233,1622091),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(243,9298244509315087335593),(245,1062978719843835950),(247,15237528551280588808230),(248,299616551602849651702133686303),(249,194620672491619),(256,10847144907794660253702),(259,9335151500564874297500),(261,123155504037921),(262,1139547611097399454),(263,100066833784966),(267,9187564041576979857568),(270,76473708761182572614697112),(271,8670811983991410974858),(272,129205167055017),(273,10604478497),(274,1058448728715903022),(275,117269494288334069109948482),(278,1049464069583921324),(280,6936818041062712983666),(284,2039922),(286,8855256894083166822423),(287,10994736881380184383498),(288,117660295028871),(289,96768768712843),(291,1085496717980688557),(295,71031291804385585078034547),(296,9335174030106943537182),(297,1053937981860438154),(298,1053944578930204810),(300,2332739577330310856679650824142879),(301,567608602161276513951392656056229189337105),(304,1966314),(306,1013393482733314071),(307,1414190210337841178),(310,1080966727188471920),(311,8633913996643820052577),(312,139104395567159),(313,79171682574367),(314,544755278406032920444406988938),(316,623994324093756131316914692244),(318,10588701346725672255514),(319,3288653839),(322,4612095878432226017311),(326,596756014607177867081553363110),(327,130872677099352133174820886),(335,708174246064032567532456902743),(337,15089945614031377539106),(339,277331515939561726011110653986),(340,139104395829436),(341,2271877479334687806636249575604240),(342,86871620321313),(343,767611684168065468537604784168),(344,123705662169118),(347,797232803033186448),(350,117570471193471488694116358),(352,117570471175457090184601610),(354,11289920813158069854226),(355,11289920815357093109778),(356,10200932376),(357,9150566945894354174049),(359,102816485367922),(360,5821678020403071053908916688052250),(361,8855270421928506237040),(362,1441218405239021600),(363,102816350888050),(364,837769598330101906),(365,837769598330101875),(366,819754100241612915),(367,129758144094347),(369,282270278373169389826809610246),(372,563003285641232413),(373,14020966716625668972576),(375,11585118278274758623263),(378,139102986346675),(379,1116996623853338792),(380,7969808679346279465096),(381,4650049758758457268843672161872494016852082710),(383,11409891374),(387,52174531574135881641439197620817240110),(394,96768433111086),(395,16644915320),(396,10671570977),(397,11745443889),(404,11437526317883373985814),(409,1085496714558021798),(411,1400651923061030938),(412,1499250),(413,134704470073458),(414,270246216292581401),(415,11806974655902626807840),(416,139104932937830),(417,136351858475160),(418,1441182670238515217),(420,792375319070627035314632597536),(423,139104664068210),(432,118210050777247),(446,2515266397298923014271456770277404),(453,16174071904),(458,139103053217825),(459,37782326473739374294351901),(468,11584893080700599877643),(469,14794739153262386675778),(470,1099002567986659442),(472,4464621025927757226016),(474,139103321661585),(475,36573843362474465589395478),(479,1468229559589068806),(481,102816552444043),(484,1414224301640867890),(488,842271545871089778),(490,15532626932808100134920),(491,125359024062618),(492,15235440754),(493,96720817879233314876162080),(494,123155772538913),(495,15235178610),(497,792356586808438597562869219360),(500,12618117929805699014681),(503,9335110967620351402099),(507,13557489798),(513,139104664330354),(515,15200603556079129411596),(516,1679558),(517,1026942225236975816),(518,2213861508018545573910),(519,1139547610225057952),(520,2535600816705977789725482202652727),(522,8117490718327281238164),(523,9298240006267967594643),(524,824246153117777944),(529,15302557841),(536,132506453811412),(537,4868238865723254535751849076211744),(538,15100788766),(539,972895730635792407),(540,9335079445721628532881),(545,1139543212648267893),(547,12470404365078758055954),(548,846853145309220565352855535686),(550,118211795902578),(552,120410819158130),(553,2535600816706162261670368614023197),(554,1585333595798167584),(555,986406529451376754),(557,990912325082046578),(558,9297861653859475382294),(560,3579064714901120614422),(561,1085496717980786865),(562,981902380672106611),(566,136351656902713),(573,136353804632179),(574,626472621396763309622911492248),(575,1053962170780434567),(577,11437233557518913028111),(581,12618090910408166268998),(583,4612122918172737601568),(585,9298276029016866521177),(586,819742000445841431),(590,123705729720467),(591,1859699),(593,132502896582791),(598,168796671290074395025922142542957067337753),(603,170980568399904),(604,1026944424662982860),(605,103367400765086945107173401),(607,851282596235452572),(609,720663362091008147),(610,68916704763853643288092819),(612,7896156825885682581643),(613,76473229087284363451900019),(614,9298276029017134923869),(615,1121521666642092236),(616,129205167022126),(618,1121521666105114777),(619,131953543487632),(620,1139540463198052466),(621,13023964332520536506428),(624,29319845736436971077894170),(625,12765561280206010277919),(629,1121516168345706642),(632,4125806661722910743014263376384913609589063714),(644,6899798441129268748321),(645,14362566795),(647,132503030833198),(650,9187577554574280925337),(651,11806479223651947700256),(655,1026942225773822109),(656,9150598470542459920441),(657,277330306866150144393750085666),(659,8080511661237051899962),(661,16980386013),(665,8265123215508995792923),(667,76170591763467142023053466),(669,120960977551507),(675,1917102),(676,68312389427989571186147442),(677,1917155),(678,1859799),(679,1666451723256750181),(680,72544293987523164351414387),(683,27506087995559712257204246),(684,111612108357766),(685,128655344197767),(687,1058471271926030475),(688,1139540462795399282),(693,1585320400987095065),(696,36574175471422334782791712),(698,1139527816330846322),(700,13282160193960348811304),(701,963870386419859479),(703,131957033337013),(704,76171477306278362813399208),(706,8670996659618042036398),(707,567611759483417171079223152980776848670737),(708,981902380672409746),(711,190771777732640),(712,10551929453568162258970),(717,37783396492986989851140125),(721,123709756268701),(723,132506923409578),(724,1117025214511046829),(725,128655075106870),(726,9150566931048664883227),(727,15302631641),(728,9335137989766931775669),(729,104576695600647841765367834),(730,4464634540573118095392),(731,76170997623352613364146330),(732,1135037413930401964),(733,8855446073860725022881),(740,106394770294026689950515216),(743,37783101264017565484982304),(744,4464621025927824343072),(746,1085497817961980074),(750,129206173646963),(757,37783211921946417352228890),(758,1008892086827352125),(759,129204831510667),(760,37783396492985339107278880),(762,9298239943588489093232),(763,9335169523759611019379),(766,16912449649),(768,837732206746263575),(769,129205166981166),(770,626472622171535567917967384691),(771,626472622171607639805522198643),(773,6936818041062914310258),(775,12618117929806504124441),(778,68915708536074926610923634),(779,1058471271456112794),(780,15906717873),(781,842273747041992818),(784,74962403881174953736159346),(785,6899902032168378056819),(787,8080637785666051260531),(789,9335137998014946549874),(790,64684873982270451391561862),(794,14362001441),(796,37782289436121743336136726),(802,103670001262959567227519008),(805,14020088509750865256508),(807,6899793937529641377825),(808,14362394699),(809,10551947467966604615705),(817,14351864145614343323654),(818,14362951814),(819,1139531664151781490),(820,71031291772857637833588850),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,3449143),(827,3481903),(828,3514655),(829,3547451),(830,37782916774058281973399612),(832,1085490666304405656),(833,163421989087055435124835434502),(834,3481873),(837,1441218403963764753),(838,3547417),(839,3416349),(840,3514653),(841,3547421),(842,309517654212945806846964482062),(846,1117015859333111863),(847,2040035),(848,14499591230488700059682),(849,139104060121269),(850,14794739135668052885538),(851,129207314825370),(852,74962293209725405503029423),(853,542278793642921171429886263318),(854,3186983),(856,1103484175300837491),(857,14647165200672710262850),(858,1080966175620202557),(860,190769294344224),(861,3383599),(862,4464634531777025081376),(863,851282596570955932),(864,3186995),(866,9298276025712023183453),(867,436899745148305440),(868,2892087),(870,16926990828139693249576974),(872,3547447),(873,1116994974383554617),(874,9150593986731289845789),(875,3383611),(876,3416379),(879,37783396492987537794793501),(880,95667310641286),(881,80273610948675),(885,1026944424595423389),(887,3547457),(888,118208171557011),(889,2535600811265774694443111556579345),(890,14942313105852063088706),(891,711649014735487006),(892,80273610948710),(893,15052993570294320398402),(895,87421711728779),(896,16711598166),(897,1080944184179867760),(898,3187027),(899,16175104212),(901,284755528881373903497283764246),(902,3514711),(904,132506184826913),(905,433308333595606010291254722586),(906,2842911),(908,3514715),(911,1116972981198831736),(916,1053922586415644778),(918,16913399932),(919,824246153520504977),(922,2213820975621899239441),(924,277331515939561726010775109666),(925,14905473674646081077292),(926,11843327641718031310870),(927,128652659474566),(928,9150593986729276547159),(929,37783211994004011390222378),(931,3416435),(932,3449203),(935,3579078210304155582493),(936,1026919683100868776),(939,8855419042361449373723),(940,1441184320109936669),(943,2454431560583041301546289728946210),(946,8633918497494601515146),(947,4464634531228745654297),(948,76473561115163589048770715),(949,10671538209),(951,12765561280205473407007),(952,123155503652897),(953,86871888756769),(956,93696068076206599713513494),(962,8892344039765488967711),(966,554662123266328911722218397792),(969,299616249482075199291347124249),(977,1085492869622636697),(988,1950089428668399638),(989,37783174879837282938126358),(993,12987070831177367224352),(1004,86441553801710807428620317),(1005,10588822942266880737311),(1020,9335137998015148269772),(1021,10551929453568162258958),(1023,284752808613717738307371589657),(1025,837749804301860922),(1027,2066251526631850197006),(1028,9335174030111171969228),(1032,1008886590141939808),(1034,15089999657227509891106),(1036,1139540458902626459),(1038,111611974123661),(1042,896316391606640786),(1046,986391134678147211),(1048,122105197404644304371384354),(1049,5801393134317497642352485331558432),(1051,26297162157928485549760526),(1054,614471),(1055,131952805019697),(1056,9335137998015148032176),(1057,120960977199243),(1058,76473450479738993033724076),(1061,129207784300683),(1073,8265105217604838694970),(1079,15704997946),(1092,4612208495361817772064),(1094,1026944424863858841),(1095,1139543212648333531),(1101,15772377289),(1106,15705260122),(1124,136905037275306),(1130,11585253399457786454071),(1136,16108044462),(1146,91819892490375),(1148,130307430449354),(1149,1966254),(1150,3383583),(1151,2629919),(1152,247725469376651278),(1153,1117015863091576921),(1154,11437373169657520209951),(1155,157783945510944),(1156,9150666047626010296409),(1157,10551947470165694996502),(1159,108862389870731),(1160,8892357563211104788655),(1161,3449209),(1162,76170370127762595548356640),(1163,8264979067335235330075),(1164,16107962464),(1165,1085468127255675049),(1166,309521583664748077784295014425),(1167,4464634536726706454560),(1168,1080966175619784763),(1169,37783211944481459865616416),(1170,981886980193509403),(1171,2892063),(1172,4464575984432851640345),(1174,85772108693537),(1176,2892091),(1178,1053941280395296874),(1179,123155906756641),(1180,129207382008018),(1181,132502896558225),(1182,16643981425),(1183,16644964472),(1184,3547423),(1185,129205167055014),(1186,4462635249165255837419295248351370),(1187,9664602128),(1188,8855419025868775497821),(1189,37783211944481457986469920),(1190,11179118752074287013902),(1191,87421510426759),(1192,86441553801713007995387935),(1193,86441775180671684450902047),(1194,1080949679992578107),(1195,10738720915),(1196,131956428562528),(1197,9664602161),(1198,16107651130),(1199,87971601784967),(1200,1966187),(1201,10551947470165694996494),(1202,123155906691105),(1203,106393515870362346353270881),(1205,123705729663121),(1206,282280554095039643588122443794),(1208,1396182408629731366),(1209,12765664862997775466522),(1210,10551974489564368805902),(1211,16643981359),(1212,2629947),(1213,1445688469694595114),(1214,37782510797050629058805791),(1215,76168082668447059975331862),(1216,1139543212648317130),(1217,5829819701717679595542),(1218,37783396492985339040170016),(1219,118208238706841),(1222,8855446079355061403737),(1223,14430060679),(1225,3514721),(1226,1589839391898402848),(1228,157786428899360),(1229,96723363809133163582980128),(1230,188022327369750),(1231,542278794823679445675146977338),(1232,3383643),(1233,29319845736440270149992480),(1234,2842939),(1235,2580767),(1236,4612208486017445126173),(1237,436899745416740896),(1238,1134987379708313724),(1239,1139536065151565984),(1240,15302664404),(1241,9150553421901131235448),(1242,1139536065151107225),(1243,1445706064028319770),(1245,238048294338592),(1246,9298167939323516395550),(1247,2029358041783033077782),(1249,16926990787607296603275286),(1251,3449175),(1253,3383639),(1255,2547999),(1257,1139536064883155144),(1258,9150593984536427307062),(1260,3416445),(1261,1117015865104793657),(1262,102815075917963),(1263,14315123807345938333762),(1264,139104060244156),(1265,9298140883638609731611),(1266,720663362091032723),(1267,842260551761551505),(1268,1058446529491361943),(1270,123705729720474),(1272,11812519982),(1274,3416411),(1275,9298240006262598221958),(1276,86441553675610017862246425),(1277,12765664863547799822362),(1278,138553565610096),(1280,981847947531182163),(1281,132503433502889),(1282,138548934582331),(1283,102265051201597),(1286,2066251526631850164238),(1287,1067450430009966736),(1288,9298140884736309698590),(1289,11806974655894640771104),(1291,1117025214578163880),(1292,16108044391),(1293,837756402579324955),(1295,517286689366230118061172669833153459150879),(1296,128657894260832),(1297,1135030266030686301),(1298,138554573168812),(1299,93465401024551),(1300,128657491804298),(1301,3383667),(1302,968361341596418201),(1303,1013430876934234265),(1304,4612208486565724749856),(1306,131949046661206),(1307,123155772473377),(1308,7651246166),(1309,102816753819802),(1310,2535585955985303143781221217329166),(1311,1441182120080048145),(1312,1425511),(1313,16107421726),(1314,13872496542762679066649),(1315,9298275992726473170974),(1316,16710942806),(1317,8053899350),(1318,1425515),(1320,13651153631026661179442),(1321,1053944579131490442),(1322,3579064714901120925728),(1323,100067303571607),(1324,136349642858551),(1325,1445688469694529562),(1326,18136064257741206744940569),(1327,34760233285634986286137366),(1329,9298217484421070250138),(1332,11437526291493953937430),(1333,15772377286),(1334,26296202859679909463449626),(1335,1139543212648317098),(1336,1666466560019808306),(1337,11744403495),(1338,111062486999175),(1339,129205167063215),(1340,981868287690743863),(1341,7870515857365382719099762496520224),(1342,1139544862318485724),(1344,13651108582383788974135),(1345,32039338462675541940060166),(1346,981886983818403975),(1347,9335079442422691348680),(1348,990912328639144083),(1349,9335079442423026958538),(1350,15906234541),(1352,12685009069),(1355,11585073225236054728730),(1356,1139536065151099033),(1359,2312442301262406305528384630046738),(1360,837765749569536138),(1361,11745411121),(1362,1080944184179867695),(1365,113643639274792352479641625),(1367,134702725243050),(1368,16912449583),(1370,123709823721632),(1371,139104060383445),(1372,102815948292142),(1373,123705729695889),(1374,9335174022963675234492),(1375,8855279415932480438384),(1376,65289853400927223210492040),(1377,284753715345052498618726211606),(1378,29319808829440772280672285),(1380,4464580488581496635424),(1382,37781108803954884980383758),(1383,1292566082363932698),(1385,15237960912789815353375),(1386,1441220603993653277),(1387,284744042757759830836367278102),(1389,3579064714900315308054),(1390,1139547609620979900),(1391,1026944424662892697),(1392,3579064684661128249366),(1393,3579064684661128249358),(1394,10551803340134145040406),(1395,12765709902292852490266),(1396,29319845736440269612998687),(1397,29319845736440270149648410),(1398,824246153117778006),(1399,9335079445721561792672),(1400,1139539913509396685),(1401,139103993348301),(1402,8892118861434395500689),(1403,309519770017737215563647942678),(1404,12987052816778924843040),(1405,1396214294534086678),(1406,1008889886260535383),(1407,16926990841650492131721238),(1408,1589839395187032124),(1409,132506923581645),(1410,824239005419749496),(1411,1121499673859096746),(1412,1558296054712647751),(1413,1139544860908806301),(1414,1843374),(1416,52174349017582079009859655311515041832),(1418,1139531116678127770),(1419,7890565457472423925014783756255249),(1421,16107618358),(1422,173179591688224),(1423,132506990280809),(1424,972895731106537622),(1425,9298240006267967594700),(1426,12618009843415447429145),(1427,1139540460647653546),(1428,5131994359914411246737366922297366),(1429,277331515939597768003812868140),(1430,13651113095330674655303),(1431,64383048328715367900954771),(1432,123709487833241),(1433,37782510941183409924735008),(1434,32947139632030936394186758),(1435,120960977551387),(1436,9335137998015013806255),(1437,12765709898993713274909),(1438,1139543212648267957),(1440,3579082729847909646365),(1442,8043618185727237677083),(1443,1139536064882999453),(1445,1085496717980688559),(1447,4612122917622981722144),(1448,1085496717980950733),(1449,129207784546506),(1451,309521584070576447408052854816),(1452,36573585126071830688751648),(1453,138548934918205),(1456,3579082699059637731350),(1457,100617059377297),(1458,1441220604195176480),(1459,1540347076943732806),(1460,1860102650487038022),(1461,1008927827197239452),(1462,87421711761553),(1464,132502896615563),(1466,1441220604195110944),(1467,1139539913106481325),(1468,132505983983792),(1469,1026919682631098536),(1470,544988884380098577),(1471,27808651527885493341773846),(1472,139103993176234),(1473,129205167005742),(1474,11408908334),(1475,117269494126185788209430562),(1476,36574286124867380379582496),(1477,176478126538784),(1478,1139535512979595432),(1479,235851754438688),(1480,1026941125121343642),(1481,120410079993883),(1482,1053965468711075873),(1483,1116992773749678110),(1485,1058471271456252108),(1487,12214255663),(1488,134705946779861),(1489,1121523865061097589),(1490,564566551271195428713596698780),(1491,8412701696994047139994),(1492,123615100291544634567647238),(1493,1441220608355901472),(1494,4611951757196500664346),(1495,122407096840658888262115334),(1496,1026944424931295389),(1497,3579078226248215167005),(1498,819754099772031030),(1499,102816485294234),(1500,15704965174),(1503,1414215499172503594),(1504,277330306866150144393750110242),(1505,139102986379445),(1506,1053965467771551777),(1507,132502896590993),(1508,1058449279075868826),(1509,120411087610010),(1512,132507057381546),(1514,123155906347041),(1515,1116994972370288697),(1516,87421510426771),(1517,120407194804371),(1520,100067303571590),(1522,86871888822305),(1523,1117024661197946937),(1524,4611951761044053114905),(1525,138550948626493),(1527,109413152407687),(1528,9335061411529963667552),(1530,125359023669387),(1531,103366643761299),(1532,10551947455322220896270),(1533,1053965468308422689),(1534,284753715308100463677694885914),(1535,1116979579207491614),(1538,2213875027614258954266),(1539,1008889885857620023),(1540,1135011021960085660),(1541,76473450448206100000374941),(1542,98416425255046),(1543,8633913996094064517254),(1544,1053944579131490459),(1545,96217066455174),(1546,1080950782457413665),(1547,132506184318992),(1548,968361891486474387),(1549,129207784661162),(1550,139103321940141),(1551,11437499272096421175334),(1553,12483747926),(1555,963870386017198219),(1556,1117015862554853409),(1557,1008906378531954727),(1558,8264866511983328624656),(1559,132505514098822),(1560,125359426871453),(1561,8043496572600890507354),(1562,12617969311018801094687),(1563,16175104205),(1566,3579082731498116702239),(1568,96723215973965194959642656),(1569,837768498281513018),(1570,986376289995923603),(1571,6899875013319594303622),(1572,129207046324394),(1573,71031291808897980798419078),(1575,1080950781652107297),(1577,9298244509318241452204),(1578,102815008735379),(1579,132502896615590),(1580,36574286124867380446691360),(1581,986399381686542483),(1582,102816753819818),(1583,101716571013289),(1584,5718760904668274221073),(1585,995415378779332754),(1586,1139547061341249709),(1587,1139539913509036205),(1588,102816082665626),(1589,8264857502583775559738),(1591,9150566928848098377817),(1592,8265123232005697019962),(1593,1139543212648366256),(1594,118208171556999),(1595,3394610777814538207261),(1597,12765556771658043711519),(1598,1058470170803527855),(1599,1058448728514551943),(1601,104576326557677776622018591),(1602,104579573292723340455665695),(1603,100617126207534),(1604,1966127),(1605,96768768532615),(1606,8892141388779454971934),(1607,72846045561347634715918488),(1608,15704768542),(1609,1085496717980590253),(1610,12987624843758776664096),(1611,123155906789409),(1612,1139547610761617589),(1613,8117274542246028476477),(1614,139104060145757),(1615,128657491804331),(1616,1139544862318485692),(1617,9150422813659485626426),(1618,9150548930945954291766),(1619,7305734908138730094727),(1620,1008923974476701785),(1621,1117015863091470423),(1623,1117015867252736089),(1625,92368641532038),(1627,128657491828874),(1628,9298280541963685331113),(1629,100615985512595),(1630,6936818041062713122950),(1632,436899745349632029),(1633,87421443252359),(1634,1859763),(1635,837756402579759239),(1636,4612208486565456117789),(1637,91819959640199),(1638,120406858768467),(1639,129207918878874),(1641,824246703410618515),(1642,11812593703),(1643,1103511113872875695),(1644,1135039057962598461),(1645,65289927079803932852248712),(1646,1053962173934551174),(1647,824254950284402785),(1648,129207314866311),(1649,1139543212648112304),(1650,87971601817739),(1651,824254949747777674),(1652,8855419025868774957083),(1654,1292580927314640918),(1655,1026919682832433320),(1656,6789226075725204021383),(1657,1116991675178483832),(1659,15772336267),(1660,846818694760842776950768074774),(1661,2176968019871126495254),(1663,8043492070650799120522),(1665,103366643605651),(1667,124806650757288),(1668,8412557571359201657000),(1672,9150404784419448447030),(1674,68916852234211894783967389),(1675,11807033199947459985440),(1679,309521584070576447957808676896),(1680,11437499272096421175318),(1681,102816485187731),(1683,981871590655615111),(1684,1916975),(1686,96768767647783),(1687,86445058993852977741291542),(1690,2535548817784198423396314847182882),(1694,98967590600806),(1695,1116992771199459367),(1697,11437373169657520111647),(1698,981886983952621703),(1699,11843201538727830872090),(1700,1441184869798633497),(1701,968367938397724810),(1702,15033172015),(1703,252227419736555537),(1704,86871619977249),(1709,15705227350),(1710,209463475404832),(1711,11812552750),(1712,8264983604474263158880),(1713,10603585566),(1714,85771571437601),(1717,13872496536165609562167),(1719,102815075917981),(1721,123315045737123898500644930),(1722,842269349062525062),(1723,9150404814659709632569),(1724,846779546430816403),(1725,87421711753363),(1727,102815008792721),(1730,1080962878159519856),(1731,129207382007955),(1732,9298212975316300472413),(1734,1026919682966642856),(1735,100617126535303),(1738,1441248099434954784),(1739,10551974491763392094230),(1740,7651336278),(1747,10671538203),(1748,10670530583),(1749,1080947480969617441),(1753,1396207701826396210),(1754,981883686357368922),(1755,1080987066341130273),(1756,9150422813660022513722),(1757,9298275989428407902297),(1758,9298275991627162722397),(1760,9298140900131283918875),(1764,13651113095330942828587),(1765,8670987639219748421766),(1767,8855401009271242760281),(1768,7896044216647773003834),(1769,120407261962379),(1770,100616052662407),(1771,87421711687819),(1774,1139543212648104124),(1779,188030850195478),(1780,981870487519322139),(1781,842273747645841542),(1783,16913350780),(1787,132503030800430),(1788,15704752156),(1789,11584825526706189361181),(1790,1414224295265525810),(1792,8892389114796842541224),(1793,129207313866835),(1794,9150666047630171045977),(1795,9150593984536695742522),(1797,981871590654828571),(1798,132502292406318),(1800,9298240006267967332527),(1801,1135039062660833455),(1802,1135039063264714891),(1803,1053959973032525995),(1805,131951194357894),(1806,11437499272096353927190),(1807,1139534415279677597),(1809,1058470171944280203),(1811,29319808829425377574379542),(1814,1139531116342124698),(1815,86868264493089),(1816,15705309280),(1821,131953677172822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272c188856d0921 0x30143728de902a6 0x674290895d0732 0x92c103823917d6) (w 0x28a414b84d7046a 0x940138293052a 0x62c0db80f1184e 0x114400d8545145e)) (q (w 0x110405c80f5089a 0x11dc215842d0136 0x26c423a801f08e6 0x119207acb0d02ce) (w 0x1324576410d9086 0x7c074809b00de 0xce4667846482af 0x90c70b41a982ce))) (q (q (w 0x5f40d48260840f 0x10ac23984750a8a 0x26c07a80e91362 0xa4207ac167003e) (w 0x2fd422f417d840e 0xecc2dd420782ce 0x6140be8207075e 0x304c4f484c90a16)) (q (w 0x3a407280f50136 0x6a4470817d803e 0x142c00f809b01d2 0x2a920d4c01f01d2) (w 0x1f400f80e50136 0x20720bec1a902fa 0x2c12031c06316da 0x1bbc1a241a98662)))) (q (q (q (w 0x10bc2a080110e56 0x1f425581af0352 0x39404d8c130832 0x55e0be8157003e) (w 0x1c1c23a810d0671 0x3a40ab817d02ce 0x1622086c09b003e 0x394332415787e6)) (q (w 0x82a0bec01f01d2 0x106c0be41a9885e 0x5f40ab841c82fb 0x394074810d1022) (w 0x3a607a801f0136 0xb1c45e85a10bed 0xdb456a815d080e 0x1bec054803100b6))) (q (q (w 0xc0434486c30cfe 0x20c35286a10ce6 0xf4c05284710576 0x86c1b3825f05da) (w 0xb5407f80fd061e 0x1bbc34686d11a2e 0xedc38789cb0bf2 0xd0c45d848d0ece)) (q (w 0x203c22080b91956 0x1e9c19288af10fa 0x12240788013109e 0x13a463140318136) (w 0x3d41f88e3080b7 0x26c244803109d6 0xc607a80e907ca 0x3a4018849b0035))))) (q (q (q (q (w 0x6c65784608063 0x3a407a84410172 0x55e0fa8040821b 0x18c647837f02e1) (w 0x315c0c284a316f6 0x34a403e8a53052a 0x102423c83f909de 0x16c012802701da)) (q (w 0x26c24d80f1184e 0x59c07480f5003e 0x119411c810c80b7 0xfc4018809b00c7) (w 0x304c370410d80b6 0xfd408680e702bb 0x16e00f809b00b6 0x982086c6c90a7d))) (q (q (w 0xfac22f405b80b6 0xfc4031417d8766 0x26c018849b00b6 0xfd460985588063) (w 0x7c01880d70136 0x35c52b855880b7 0x5f41fc805701d2 0xc402d809b01b6)) (q (w 0xfcc39f4063803e 0xc406b805b00c6 0xf5c018c01f0136 0x293449a405b82ce) (w 0x5f6018841c80c7 0x7840f2858500c5 0x9c60981db03c6 0x16c0a3814502fa)))) (q (q (q (w 0x16e0b3801f0136 0xf1a031c1b319c9 0x26c02d845f075e 0xc420e80270932) (w 0x26c6098a408063 0x61202dc09b0df2 0xf742178d7f0126 0x35c07a818b0416)) (q (w 0x16e02d801f0062 0x108c205847902d9 0x107410583dd0852 0x3a407a8c270932) (w 0x59c02d80310316 0xf1c0c5890e8127 0x1404d845f075e 0x7c04980db00b6))) (q (q (w 0x62c6e940938062 0x16c049801f0062 0xc60b383b8803f 0x26ba02dc1671369) (w 0x59c531409382ce 0x5160b389d281eb 0x13120b6c1671515 0x59c4d8417d82ce)) (q (w 0x90e0b384b8840f 0x133a176c1670861 0x59c56f430182ce 0x260b380088687) (w 0x16ba1a2c1670ff1 0x59c28f435b82ce 0xee60b384d4876f 0x2e421e3c167168d)))))) (q (q (q (q (q (w 0x59c1eb43f582ce 0x101e0b3875087af 0x3422204c167150d 0x59c618440b82ce) (w 0x7160b381c48833 0x2dea20dc1671749 0x59c5d3442982ce 0x11360b386168863)) (q (w 0x2bba22fc1670c29 0x59c5d8446182ce 0x11ce0b38e0088cb 0x10e223ac16719dd) (w 0x59c68a443982ce 0x12660b387a288ef 0x2af224dc1671531 0x59c6c644b982ce))) (q (q (w 0x108e0b38422898b 0x157a264c167111d 0x59c40444cf82ce 0xa360b3828c89ab) (w 0x132a207c167081d 0x59c47c44cb82ce 0x13ae0b38c0a89d3 0x30da277c1671221)) (q (w 0x59c667451f82ce 0x14d60b388408a43 0x22322acc1670d51 0x59c2c2455d82ce) (w 0x1760b3805c8abf 0x85a2c2c1671735 0x59c375421782ce 0x59e0b3822c8b13)))) (q (q (q (w 0x1602116c0c114d1 0x33467d41e783ce 0xdc4b241918322 0x16be215887c806f) (w 0x6cc54b836d0f81 0x1e840c48187021e 0x2e406680c10fc2 0x1d2c33d870d133a)) (q (w 0xe9c16185e90e9a 0xd2c48245bb874a 0xa5c1b385348697 0x179e193839d05aa) (w 0xd9c1e384430b69 0x176c29a8ce30ade 0xe9c54044438b4a 0xe8c63d456f874a))) (q (q (w 0x170c44045f3874a 0x10bc215820a8c13 0x62c4ab86e312be 0xe842548a548c2b) (w 0x18542d78617874a 0xc0c2f78239110e 0x199402e80ec8b5f 0x21842f9887b07e2)) (q (w 0x350c0fa87e11286 0x1c3c38486d113ea 0x16bc3f080cd1bce 0x1f8202ec07510f2) (w 0x16be2f984e71b4e 0x167a2f9c49f1695 0xf261f883f50792 0x16be1d283a30b5d))))) (q (q (q (q (w 0x109c2d783c910f5 0x19ec38c8d210172 0x15bc3a6874b0da2 0x127c2f988610586) (w 0x171c417405d80ba 0x21fa02ec87f00ba 0x175c464456f8b8e 0x92c53b8327110e)) (q (w 0x15be02e856f105e 0x21e22d7c327110d 0x16ee30e82390b76 0x21842dd85af00b9) (w 0x17643f86090ade 0x21fa2b7c89b0811 0x17602e88830b7e 0x16be02e83391091))) (q (q (w 0x21222ddc61f110d 0x1b8a2f9c05d0c4a 0xac669877d1bae 0x212443e818b0362) (w 0x3754371460980ba 0x1744248cd319ca 0x1e842558a548c2b 0xe8430486150366)) (q (w 0x21f42f98879074a 0xc7419a8c8e8743 0xcd466f85ba866b 0x16fc44183a110fa) (w 0x170c44089e9030e 0x17442485c7105e 0xcd45018472866b 0x171c4418881105e)))) (q (q (q (w 0x17442485bf0b86 0xf24430433590fe 0x139c43d81471136 0x20bc4f48189021e) (w 0x127c2e185c71102 0x1d2c33d871910fe 0xcd415d85e90e9a 0x21241d283a70746)) (q (w 0x37ea19ac5af00ba 0x185c44343a186da 0x67c312861f10f2 0x212443e83350fc2) (w 0x43c353405d80ba 0x3a605c80e902ee 0xe7219ac4270861 0x220a1d1c6ef1546))) (q (q (w 0x17443f85bf0856 0x312c0a481d480bb 0x35e21d2c2091c46 0xfc45a943a786fe) (w 0x38c4d644319646 0x125c0b6447381ce 0x5320b6c3f1083a 0x83a0a6c4f50a76)) (q (w 0xb7224bc9430442 0x2edc23a45af85ea 0x886125822118d2 0x5da125c44f165d) (w 0x11417145bb959e 0x16443fd83131a86 0x11602e89410da2 0x1d62171c1270b75))))))) (q (q (q (q (q (q (w 0x145c43841a38346 0x17ce476885911d6 0x8a261c1b50985 0x144422940238882) (w 0x1644087822088a7 0x336c11781068c13 0x8be05584c10382 0x1fc460a8cd90d29)) (q (w 0x101439c461591da 0x185e0b082eb080b 0x1a3c66c881b0c2a 0x2b5410c869713b2) (w 0x1b944cd87cf11da 0x98c3f8817911fa 0x23f4372899b0c2a 0x1cea30ac7f102f2))) (q (q (w 0xff402482690cde 0x584326808b002e 0x27640bb8b3b09ca 0x1b9c47e89a10d1e) (w 0x9a602e85070dca 0x2cec272808b1669 0x1d8c30b408b8a0e 0x22c38d89a10d26)) (q (w 0xffc541408b8a0e 0x5840af84e50102 0x1db43b186931342 0x206283808b0c9a) (w 0x58417584050c99 0x5dc34b868f13b2 0xa64036806b0102 0x86414b8a7700fa)))) (q (q (q (w 0x18541348ad51336 0x206c4768cd90a0e 0x229c3e787f10b06 0x20635a833c80d7) (w 0x24e428e84e90b2d 0x22e130841707e2 0x58604f8339093e 0x22e24f809f0115)) (q (w 0x16442dd85870d2d 0x1d41b88895019a 0x146421688ed0f16 0x52443887f1021e) (w 0x171c0b088590f9e 0x27c49c84f911b2 0x4dc045822304c2 0x266445b42998282))) (q (q (w 0xbac2c88a3485d7 0x98449c84f90532 0x58442c808b0446 0x5043f8809f021e) (w 0x242462c408b826e 0x1f204fc8eb116e 0x1cdc2bc41618c16 0xbae5f386308533)) (q (w 0x1fc20bec3c102f9 0x14841304371833e 0x65c3dd408b8116 0xe821e0c325017a) (w 0x1d621d0cd97134e 0x6ec4ab43ff8e7a 0x23b424d88b6880b 0x22c45385071292))))) (q (q (q (q (w 0x15e65ec812d0f9e 0x229c463881b0109 0x161e3e7808b10e2 0x1ad42c3871311f5) (w 0x1c55f8871021e 0x10146db88b70af2 0x20fa2bccbd9025a 0x296c3ac4587846a)) (q (w 0x8d443886b5023a 0xcc419c8be1092e 0x6dc11c87cf11d6 0x1ebc04588a7000e) (w 0x255c0c582610af2 0x21c435a8a5c8c17 0x125c11a8871023a 0x9843d7885917c2))) (q (q (w 0x47645387cf0316 0x27c35e84f91935 0xeb411c85f911d6 0x373c3328595103a) (w 0x24404c80e3064a 0x4b40da81890136 0x21645f08245023a 0x62c30588b70672)) (q (w 0x22c003826112ae 0x24647d85790f5e 0x229c0c480b901b1 0x4b42bc87af0116) (w 0x15e40488dab112a 0x26424e88b68133 0x2aec04b896a8133 0x10cc05c8c548137)))) (q (q (q (w 0x26344a481a50e16 0x11142bc809b116e 0x22c4538091112a 0x9b447d409b8132) (w 0x68419283fe813f 0x337208ec8590f16 0x21c447d8189043e 0x1c65d823d023a)) (q (w 0x22542bc87af0016 0x26404d87cf0116 0x161c1a8411d8122 0x696377867b0736) (w 0x69438d865109cd 0x43c55f88710d6a 0x26c3c581a1023a 0x225422280990f9e))) (q (q (w 0x1ebc04588a7000e 0x189404cc0910af2 0x47627f848e8137 0x68c3e7812d0311) (w 0x2164192809901c6 0x6862bc87af0136 0x43c09686b5152d 0x68437286d70312)) (q (w 0x2441a3809901c6 0x23ea048c09b10b2 0x21c204cc09906c2 0x8b2048c0990122) (w 0x9fc1ce409983fa 0x27e44e188fd0dca 0x99445388710eae 0x98204dc7af064a)))))) (q (q (q (q (q (w 0x26c071c8fb092e 0x1fc404580070606 0xa5c66a409b8122 0x26c1928a0d1386) (w 0x23ec3d78265032e 0x1c18180e30eae 0x26e04580910fe2 0x65e2ae835b0b11)) (q (w 0xce442c409b8136 0x1d5c5f4409b8136 0x286410041a190e2 0x19c5d786af0622) (w 0x84447e815302f6 0xcf46a48d850dca 0xe9c33483670706 0x2c00381350462))) (q (q (w 0x62c04588a71036 0x1ebc1928d4f00fa 0x216413281c30f16 0x1fc404d81c10672) (w 0x81a033c05d0122 0x23b41b381a38aea 0x19c3ab81a1067a 0x7043d7833910b2)) (q (w 0x2443f8808b0136 0x26e0e0819680cf 0x187c47587930f5e 0x1d5c312889500ce) (w 0x22c45380910fe2 0x12942564197813e 0x155c4e383fb091a 0xa7c05f869916fe)))) (q (q (q (w 0x1fc445388c7088a 0x68602e87af10e2 0x65c0d2c42d189d 0x17d417541978122) (w 0x30d44e5875300b6 0x134c44a88eb088a 0x22c45384a10982 0x65c42c80910fe2)) (q (w 0x105202dc1c100ce 0x88403e41fd8a5a 0x7f420c8274843f 0x4d4216800b0156) (w 0x313c5bf41fd8382 0x19c222842d09f2 0x65c42c80cd114e 0x2443f881fd10e2))) (q (q (w 0x16c0e085450116 0x336c1178cb283fb 0x7f444a80d581aa 0x1c0e0842d00b6) (w 0x162420f824280b7 0x43c057827483fb 0x25040ca841f040e 0x1514250815b0e1e)) (q (w 0x1e2c0fe88950832 0x19c04588a70016 0x1fc402d82650f5e 0x2be0cb88590122) (w 0x2ba0cac60900f9 0x384450c40af885a 0x15420fec8d9093e 0xe1c32e8bc90826))))) (q (q (q (q (w 0x2b5a110c52f026a 0x7f2117c8710eae 0x1e2c6a7807d0442 0x1ebc192822f0386) (w 0x16c13280af0316 0x1fc4033819710b2 0x124202dc08b0122 0x1114033c973107a)) (q (w 0x271c34b89f5114e 0x16c67481770d32 0x2be04887f10116 0x38e181800701c5) (w 0xc0c0718be7045d 0x18a404580910fe2 0x65e30e88ea81c7 0x3054057889501c6))) (q (q (w 0x92a057c09100b6 0x184c24b82db02a2 0x81c22780ad090e 0x23ec29580070982) (w 0x99405c83030116 0x1fc405780cd112a 0x65a071c05b0122 0x384c4384095812a)) (q (w 0x225445388ed012a 0x98204ac49f019a 0x1f3c47d809501c6 0x1fc4057808b00b6) (w 0x189442c40958122 0x187c47540af812a 0x225422289a90bea 0x1f3c45388ed015e)))) (q (q (q (w 0x25442c808b0fe2 0xa4a057c09100b6 0x42401d82030456 0x81c1698425015a) (w 0x127c13084cb18ce 0x1c35a873500fa 0x33a404a8859182a 0x1e2c05c808b00b6)) (q (w 0x1fc405f87af076a 0x216404f80af0122 0x271c033403b812a 0x5dc34b869913ea) (w 0x33a445384450076 0x16c60a808b0fe2 0x25442c8e3b0122 0x19b2033c3390077))) (q (q (w 0xb941bb86e5147e 0x64457f840d11fa 0x21645f380cd0fb2 0x1fc11c8067012b) (w 0x1f3c45388c71036 0x2443f8805b19d2 0x15140c5803b0116 0xec51a81c50f16)) (q (w 0x231c40d8094813f 0x7143c58339031e 0x27c26084d3112a 0x33a43e788a700fe) (w 0x22c04887f100b6 0x9a42f940958076 0x160c19c806b0c2a 0x206c4768cd904c2)))))))) (q (q (q (q (q (q (q (w 0x1fc467487cf114e 0x22c27c852b0446 0x16c048803b012a 0xcfa035c03b0472) (w 0xce442c8081064a 0x1b9467488fb04c2 0x19c42c865311fa 0x1ac0c687af114e)) (q (w 0xec04587f10f9e 0x2b8202dc09100b6 0x21640cf8067819a 0xe02e800280d7) (w 0x19c2040c05d0cdd 0x174359409580ba 0x2be02e83aa813f 0x277a05fc05d0de9))) (q (q (w 0x17437d40e380ba 0x63602e866282a3 0x1320c7c05d175d 0x1745d4404d80ba) (w 0x70e02e875e832f 0x35ca0e2c05d1655 0x17416041fd80ba 0x8ae02e82bc8443)) (q (w 0x4a2046c05d0119 0x174079412980ba 0x8c602e868281e7 0x34d2121c05d162d) (w 0x174113424580ba 0x45e0ba811680bb 0x193a113c5390ee1 0x319c2db424b8a12)))) (q (q (q (w 0x9a630f847c84cb 0x9b64b287850ee5 0xfcc00586250c4d 0x189428542758672) (w 0x14c5f0427584ea 0xfcc1eb8275000a 0x334676859084eb 0xaf61ec84ce853f)) (q (w 0x115c24f84cf1a51 0xb0613a807d07e6 0x13dc15e82750a8d 0xfcc160800b0c4e) (w 0xfcc6248cf6857b 0x1f469482bd00a6 0x157c694427584ea 0x361c6e542bd80fa))) (q (q (w 0x14ec13a81db04ea 0xb060c680e283b7 0xb4e19387790c61 0xa4c01a822908e9) (w 0x8a421684d68453 0x1c4a180051542 0xb6e21582090526 0x21d41d1875d1555)) (q (w 0x1e7c43b861f17ae 0x22aa172c06f0412 0x146c27942eb81d2 0x183c41987d50882) (w 0x3a43d2433d9556 0x43c175833d01d3 0x2e4485817715ca 0x2aac3fb433d80de))))) (q (q (q (q (w 0x1bc19e87950fea 0x23f44e589130c3e 0xb941ce86e50dd2 0x3ac06e8293052e) (w 0x8244a182db01ca 0xdde4bd8b74867b 0x23f4175833101d1 0xdbc5ba82e30dca)) (q (w 0x23ca074c0b9046a 0x2ffc07487b50662 0xa54172833d0c3e 0xb6c07280eb01ba) (w 0x8244a18293052e 0xb8e21682ac81d3 0xb6c06e80e501d2 0x11d41c4826881d3))) (q (q (w 0x2f940c18b63156a 0x60e0c582ad072a 0x164c26b84bf0cb9 0x9a620e842d0856) (w 0x301445181270fd9 0x19740d083670b7e 0x10ac2c9815912ba 0x14ac20e8a6b04d2)) (q (w 0x14e407486430306 0xa5411a80051542 0x9c0728293052e 0xb6c075806f01ba) (w 0x3a619c82091286 0x6cc097895f0e05 0x2ec03787af145a 0x6343f8807f018e)))) (q (q (q (w 0x1ad41b4866b0442 0x2ee40d88c710e2 0x42c05580330e05 0x73a063c1bf020e) (w 0x2a5c1a9836906d6 0xb0c0bc86970db2 0xb6016839a81d7 0x60e19280bd045d)) (q (w 0x31a0d0c047039d 0x8d45c083b914ae 0x31a0dfc49f1096 0x5dc03780b9098e) (w 0xd4c36e86790b22 0x1ad4476884b037e 0x1d5c43882c306de 0xc7c0c187af093e))) (q (q (w 0x1ba134c30317ce 0x1b7433c85910c3a 0x1d5c4388269152e 0x236450c830317ce) (w 0x1b941cc82a10f16 0x5e4141807d0dae 0xb454b86dd0cf2 0x882134c75710e2)) (q (w 0x9a433582ab00ca 0xe6414183230642 0x19e4372817902ee 0x2a5c01686dd0dae) (w 0x1d5c438881b118e 0x194063878a84d3 0x2e411084c7007e 0x5e42c8817700de)))))) (q (q (q (q (q (w 0x1cc3c5403f9036 0x73c0df80470086 0x160c3d785c711f6 0x1a141a984f1118e) (w 0x1a5c34d86d90e8e 0xc9c1c9866b007e 0x231c18f832317ce 0x1d5c16183031036)) (q (w 0xdac1b481830f5e 0x9a41b788ed0d6a 0x14f201fc8710b06 0x272c4c9848d199a) (w 0xc3a021c6e50dda 0x1ce05e8199096e 0x2baa063c199171d 0xb1c09284fd0bc2))) (q (q (w 0x1a24360818d015e 0x20c23880a90d0e 0x3fc07e83d3002a 0x150200ac2e70332) (w 0xc4400a868d0e56 0x1d6c3678a450c66 0x66405e8073018e 0x6343354015896a)) (q (w 0x20e6658c1280e7 0x33944af89571825 0x3443b540a980fa 0x62c672895f0022) (w 0x6bc0448a3712ca 0x27ea057c1b10a72 0x61a063c351134a 0x158c2f240fd836e)))) (q (q (q (w 0xcac05e8afe81ff 0x25c453983528333 0xa4e1b38c04837f 0xb520ccc2c30331) (w 0xd4a155ca9712f2 0x1b3c36e89711a5a 0x8d419b8c1e858f 0x13fc59e887685b7)) (q (w 0xf1c2d842e589f2 0x4dc35342e78712 0x30643c6413788b2 0x1e1c0d888b285d7) (w 0xc46073876a8363 0x151219bca5300f9 0x25943b984c108ca 0xf84188818b055a))) (q (q (w 0xcf4019816e867b 0xc4417140338622 0x414059820682df 0xcc0c584c101be) (w 0x2dc2a2433d82de 0x130417c8105067a 0x1c0c5816f01be 0x2cc21140b78066)) (q (w 0x325c019818b020a 0x2dc49b80df12ca 0x12f421140338622 0x2dc49b89650066) (w 0x36c3b540338622 0xbac06fc3dd016f 0x36c3b841058316 0x130c0ae4105820a))))) (q (q (q (q (w 0x37c01981050302 0x4162e381b081bf 0x2de06f80b70415 0x440d68b3101f1) (w 0x33940c58c190066 0x2cc449640df8316 0x1f206fc0b701be 0x10b405b40f9978e)) (q (w 0x62c06a40b781be 0x4206ac4c10066 0xdc2008c6f70336 0x256406fcbd50b7e) (w 0x2594217815d97aa 0x251a0c0c0b702df 0x2dc2158c4f0336 0x1fba0cdc181085a))) (q (q (w 0x17042de807d05be 0x119413c8c4f0336 0x81c0598461084a 0x4420f842b0316) (w 0xab43b9803301aa 0x460c080b7085a 0x2e52019c62513b5 0x4b439440b78b86)) (q (w 0x1f344af8b6d025e 0x2e545fd8bc50356 0x61a06ac18b0a72 0x3cc2a0412f803e) (w 0x2bec31040f38a1a 0x2e2439585f90da2 0xd9c16a41818a7a 0x1cac2fc86ef0cb6)))) (q (q (q (w 0x34820cdc541123e 0x66a0d6c0d5096e 0x17ec48f419b81aa 0x35427c819b11ce) (w 0xa7c2b482588337 0x9660ad88aa8363 0x2b6a13cc9950f85 0x365403e429f8182)) (q (w 0x1ae0358a42855b 0x1f419f88ff0c11 0xbe619f87de85d7 0x17ec0268b2d0915) (w 0x28ac4e584ff088a 0x1232188c7c30e42 0x244c33a89c705a6 0x219457b887685a7))) (q (q (w 0x111427f8b7e867b 0x112438280e2867f 0xcf619e886681c7 0x1aba1b8cc7d00f9) (w 0x22721c1c2010102 0xe4c1834395922e 0x9621c9cd21060f 0x2dd212cc9c705a6)) (q (w 0x1bbc368867b0726 0xe8e0668e1c8727 0x38121d3c4a916ad 0x1a5a1d5c4a9127a) (w 0x3342d542fb85f6 0xbe21e9cc91092a 0x11142cd42f98a2e 0x604569872087b3))))))) (q (q (q (q (q (q (w 0xf865c585168303 0x32821f9c40301d9 0x2be21a7c34f0712 0x12a41f043899602) (w 0xfee3ed87fa87c3 0x2174479836f152d 0x10561b782aa8827 0x1066066807500dd)) (q (w 0x1e9463783310be1 0xd2403944239156 0x19d437283530476 0x1a5c34c88fd0db2) (w 0x3240618963100e 0x1264697423b95fe 0x96447e8e071946 0x179c06686e50dd2))) (q (q (w 0x9660378875108e 0x1dc345836b1061 0x2b1203bc18d0102 0x381c3e143498952) (w 0x19c42f443390ce 0x18e2033c493117a 0x10bc1364449819a 0x19e4110824288af)) (q (w 0xc1c19086dd0cd6 0x1ada230c2a50542 0x2540fe40818102 0x7f61b98072812b) (w 0x1da2169c0cd05a5 0x81c27a814d1742 0x9d41f885190126 0x5d421e826c8127)))) (q (q (q (w 0x230c40b8094829b 0x3cc395853e812b 0x12a406681ac84db 0x11520d6c8b510ae) (w 0x11521b9c6ed1326 0x261442f82d30e4a 0x60457c42d38952 0x1f20c0c0cd0952)) (q (w 0x26c171443d8ab2 0x11965e1831c85c7 0x11d422282e51345 0x1894251806f1c0e) (w 0xf943038c93003a 0x127c4c083f110ca 0x1392238c86710ea 0x11f6432811718e2))) (q (q (w 0x1a8c058802309bd 0x1e7c23a8d4b05ca 0x110c00a82b3056a 0x1b944d0847d02b2) (w 0x211c36982590bce 0x200443a886708e2 0x324c537886510d2 0xd141f2860705be)) (q (w 0x26041f88b030b4a 0xa2c1ed4015893e 0xd4c2ac82bb052e 0x155c377867b0172) (w 0x49c64184450e36 0x45c3894023846a 0x2cf4173836709f2 0x128c21384751bba))))) (q (q (q (q (w 0x22ac44e8741003a 0x29bc312806f0046 0xf942d286071926 0x8e24f898107e2) (w 0x31ca12cc50118ed 0x2cf45da82b302ce 0xf1a0b3c49f1926 0x9643de8167084e)) (q (w 0x8d4303884f109a 0x26041f883e514de 0x1f4a0b3c023093e 0x179c1f188ab04b2) (w 0x45c1a986d70dca 0x5dc21b84e68517 0x1bc36e86790e32 0x8d40938bfd06a6))) (q (q (w 0x2c0c1a283e514de 0xad6161849f1302 0x7e40ff822b170d 0x25c41a9834d05c2) (w 0xacc0a986d708ea 0x228c2f384430dca 0xad4405889f1156 0x8c0b382c30516)) (q (w 0x8d41f283f1002a 0x181c5378c931302 0x8e4378015893e 0xc5c0b3c55b0039) (w 0x547188bb9002a 0x19e414b82c68517 0x201a15ac963100e 0x8843398065054a)))) (q (q (q (w 0x66c259805d02a2 0x10bc61e878909fa 0x109c210803108ce 0xda4161832715fe) (w 0x205c46182ab06d6 0x7e40d0419b824e 0x54c36b897106a6 0x1540598170858f)) (q (w 0xf1c1fc803100a2 0x1ba2028c4270842 0xbc345857707aa 0x88402e866b0966) (w 0xeec61e878700ca 0x8ec028841d085e 0x170c3d588bf1026 0xc9c57f81990336))) (q (q (w 0xdac1b483670586 0x49c155836d1bf2 0xea4075402f914a 0x201c34b82a50db2) (w 0x14609382c312c6 0x1b94110868b0cd5 0x1e2402882c70092 0x230c40b88d7085e)) (q (w 0xdac1b483270586 0x1a2a024c1270556 0x1b5c33582310dca 0x204c1a982210476) (w 0x170c2c683e7117e 0x324061802f0092 0xaac57f836906d6 0xc9c4528d29024e)))))) (q (q (q (q (q (w 0xa2c1618015062e 0xbe00a8e310046 0x1260878b1501d9 0x37e42928bd10cb9) (w 0x124155836706da 0x127c15e81ad00de 0xd4a028cbb9064e 0x2ce36c87471b92)) (q (w 0x18c431784b30a45 0x2cc3738755073a 0x281c292865b0bf2 0xaac1b3836906d6) (w 0x170c40983270586 0x3342548b288167 0x38b403785250882 0x2cc08780491436))) (q (q (w 0x2ee419380510b86 0xaf4632825504de 0x9d42e5849f02ea 0x54011802f062e) (w 0x257400ac0151c62 0x8a417a84648047 0x2b0c57580b909f2 0x1c03784a9088a)) (q (w 0x49c00e8cdf0c4a 0x49c19382b4805f 0xa42028c2c30093 0xe7414b827f05b6) (w 0x236402882c70dca 0x23ec13d8583118e 0xc9c155836b06d2 0x14616180ef024e)))) (q (q (q (w 0x2ce0a986d7037d 0xa8c29f84fd02a1 0x2cc3728721073a 0x22fc40984b10966) (w 0xda402885bf0ba2 0x2c6c16183270556 0x49c47d8c67005e 0x24fc48c849f01de)) (q (w 0x2d9a011c0150046 0x10241dd806f1c0a 0x1c0c44d8a6b131e 0xbe1f882750116) (w 0x1e2028c10f0a41 0x10fc23c8c0506ce 0x43c66381450812 0x189c44d84e9052e))) (q (q (w 0x7431280071b1e 0x167c11a859715e2 0xf2203cc49f07e2 0xbc44d870f0cf6) (w 0x11640be81448117 0x1bc6708e1b03b6 0x16fc2e883b11206 0x2c6c16183270116)) (q (w 0x24fc4ae88fb00f2 0xfc413a849f15e2 0x540ba80231232 0x1e62c8806e8047) (w 0x5600a802304c1 0x2c442ef82a70c91 0x8d40638c228047 0xdbc5ba82970522))))) (q (q (q (q (w 0x276450f82ee8117 0x1b9437386d71342 0x2c7420940eb86de 0x1b1409380eb0116) (w 0x22e43a88f31156 0x2dd414b8d8f07ed 0x2e4c326414587e2 0x1b9c36b89d906a2)) (q (w 0x43c03c41518dca 0x13e40ed84f519c2 0x1b5c33c87630c9a 0x51442e83070dba) (w 0x8d40a88b6516ea 0xfc42cb859f0b42 0x171c1b7807d0116 0x233c46e887511e6))) (q (q (w 0xc4203cc583093e 0x22e400806f1c0e 0x1c944898b1f0c5d 0x13fc32385a10a7e) (w 0x1b1c27f82971aba 0x13fc04586250da6 0x175c6c7417d8bf6 0x3384401419b803a)) (q (w 0x12320d6c275026e 0x3340d386451c06 0x1b4c423806f1c0e 0x267c36f87be834f) (w 0x211c0d38ce1035a 0x21941f885970336 0x17ec2e3807d02fa 0x160c24f887710da)))) (q (q (q (w 0x25120d3c01500f2 0x2c427c842106ce 0x2bac3da87d5180a 0x1e4c5d9823508ea) (w 0xccc14b82b3088a 0x1bc24982951276 0x337c0028d451b1e 0x22b40ba801d0c4a)) (q (w 0x9fc4b841ad9b82 0x3dc36d86750092 0x126161859f046a 0x25c407b82130341) (w 0x2504368867b12c6 0xaac1b583690586 0x1dbc1f280488343 0x1f42c181a10e36))) (q (q (w 0xe7416386e48093 0x1e420dfc327100e 0x2fc0ef82a5085e 0x13ec0e186330966) (w 0x684024875d09fa 0xaac1b4836b037e 0x6b442f82c3064e 0x234c41385c700fa)) (q (w 0x127c45688df1b82 0x69c00a80790b06 0x2c417889448093 0xccc01a831d1276) (w 0x37403e8cdf0842 0xc7c3e284f90b8e 0x114c68f88a30846 0x1bc25483a7130a))))))))) (q (q (q (q (q (q (q (q (w 0x140038d450c4a 0x73a01ac36f003a 0x11c12b8bab065e 0x17ac0758a3110a2) (w 0x13fc51e894b082a 0x11e1b785fb024e 0x16d4372856703dd 0x228c42683270a2e)) (q (w 0x11a058c36f0bf6 0xd40588047850a 0x1e42c181750092 0xaaa01ac1a7002a) (w 0x4dc3538beb021e 0x1bc67081d708b2 0x12613a832705a6 0xd4408783350a6d))) (q (q (w 0xdbc324876d0cf6 0x8d4024885f1a22 0x165c2cf85a10336 0xd45a882bd07e2) (w 0x5424f8079034e 0x8d418d804e806b 0x1f41b785fb0bd6 0x2684642859e8093)) (q (w 0x2eb4027c6e5046a 0x8c2f1407996ea 0x268433d87490ec6 0x320a011c71b0e2e) (w 0x2ac316802303a6 0xa5c6c7881101a6 0x1bc67b844500f2 0xcc419787a70066)))) (q (q (q (w 0x203c24f831f065a 0x14141b785fb115e 0x105442780491446 0x171c44e839500fa) (w 0x219c45d88bd1166 0x542c185cb006a 0x99c2b981c48047 0x276448986490c5e)) (q (w 0x1b9437386e90dae 0x1414281802316ca 0x160c44e83950092 0xdbc45d85fb0b96) (w 0x171c4338015117a 0x276a011c0351166 0x8d40a88b65028a 0xfc42cb859f0b42))) (q (q (w 0x171c1b7807d0046 0xd443388b3117a 0x3ba011c015093e 0x11c07740339246) (w 0xcc254806f0c4a 0x10c449f85fb06de 0x5424f895d0e5a 0x8c48c80230b06)) (q (w 0x5600a8def0047 0x1f2019c023062d 0x2d404a403584de 0x48c08f83cf0192) (w 0x26143dd8a310dce 0xc9c28b84150b6a 0x17ec0b38bb90586 0x21bc00a836f0066))))) (q (q (q (q (w 0x560118e310046 0xce49f80238856 0x5fa023c06502f1 0x1263e584cb0382) (w 0x2162049c5850125 0x26c07487af0306 0x257402d89551c36 0x2bcc04988fb1096)) (q (w 0x16e0ba8261093e 0x66403786251635 0x2564ae81270f26 0x16c2df80490f55) (w 0x126130895d06da 0x256c1cd804f1809 0xec2df87ab076a 0x3a43128e1b00de))) (q (q (w 0x25402482ab1636 0x212c04980ef024e 0x23ec24f817515e6 0x8c396826112ba) (w 0x308a019c033002a 0x256a024c12700f2 0x105c0778049085a 0x3a470a8e1b0076)) (q (w 0x190c24f83271636 0x12613088fb127e 0x1c7409381150a25 0xf3c0e2809f04ce) (w 0x1b5c489862f0b9a 0x1b9437485530802 0x2d94518888908d6 0xdbc4b08049130a)))) (q (q (q (w 0x8c49f85fb12ba 0x5600a85390066 0x5da011c1f912e1 0x179c37288fd0c02) (w 0x19403b4033908e 0x13e02f807c8093 0x5e202dc41f0125 0x2a7c187405f8cf2)) (q (w 0x8c33540778652 0x1dc0648221011a 0x1922011c1250242 0x310a03bc5550aa6) (w 0x211c1a784430566 0x132408b40798672 0x319419c803300f2 0x21bc4ae8875002a))) (q (q (w 0xce43685c700fa 0xe645d583790045 0x10ca011c6ed0d9e 0x8c4c980750856) (w 0x211c400886910ca 0x21d44ae886d0672 0x8e437810f0a42 0x1bc2c8892708a9)) (q (w 0x10ac433407980ea 0x211c369802300f2 0x257401988770672 0x29f2011c01510ea) (w 0x338c07683c70806 0xd3c67980338566 0x1bc4cc895280f3 0x217445d80750daa)))))) (q (q (q (q (q (w 0x1364176408d9156 0x24c264808c8127 0xce42d480790fa6 0xc5c2e385a500fa) (w 0x23646e88f3127e 0x1c841b38c9d15f1 0x14fa04ac8fd04fa 0xdb4280825b0e46)) (q (w 0x2c600a8074813f 0xd3c22182b31b69 0x2d60938117168a 0x27e3bd809f0f79) (w 0x27c1a780331aed 0x9ec19389db109a 0x1dea019c42f0b06 0x32c37787fd0092))) (q (q (w 0x1cac2aa80cd018a 0x115448f8ae115c6 0x351c2f340498952 0x10bc0198049109e) (w 0x540118339016a 0xce058806f18ca 0x22941e984a91c4d 0x2c403780331c62)) (q (w 0x54011833902ea 0x254c09380948067 0x215445188b31472 0x1f469485c70b4a) (w 0x5401183390066 0x1262d280928067 0x1aa019c42b0065 0x1d403783ab0762)))) (q (q (q (w 0x5404681751232 0x1ae01181271636 0x10341b381a31241 0x1ac03a806f019a) (w 0x3bc58d8127064e 0x8c04683390066 0x19c0374033802a 0x27f419c8dc100ea)) (q (w 0x5401988df0b7e 0x10e08780428067 0xb6422085f90c41 0x116c3338b290c62) (w 0xa3c27c8df90eba 0xf4c25481810322 0x2ee403a832700de 0x38c2035c17502ce))) (q (q (w 0x319412a806b0856 0x9d4264854b057a 0x540198023011a 0xec419c8b1a80d7) (w 0x115439089cb005e 0x1d4037805b1232 0x2340ba806b04c2 0xbe00a80330046)) (q (w 0xc9c16a834b0b21 0x2504368833910be 0xce22a872b0dde 0x1bc019842b1179) (w 0x237c2df88ed00ea 0x8c00a808d005e 0x21740668b60805f 0x49c058806f0672))))) (q (q (q (q (w 0x5445588bb099a 0xce011802f0c86 0xe2457483fd054d 0x21343fe84ff1666) (w 0xdbc1978327065a 0xf84426406b8952 0x1ae254806b04f2 0x227442789db0891)) (q (w 0x160c019833900d6 0x172c011802f002a 0x2ee2019c0b100de 0x38c427f816716b2) (w 0x1bc0198317114a 0x8c017836f0162 0x106431c40338856 0x24fc19c8b1b064e))) (q (q (w 0x8c00a803301de 0x19cc0794033805e 0x2dd42d082570c9a 0x276437287210b3a) (w 0x23f41918321046a 0x164420685bb0d2e 0x217403a806f019a 0xfc4290810f0672)) (q (w 0x233c41183171176 0x10c206406b86de 0x5dc08786aa8087 0xc0918350811b) (w 0xb144b686c304ae 0x2c4404680c50196 0x1bbc4a0867b16ea 0x1ff44ea84550e56)))) (q (q (q (w 0xc9c19689db10a2 0xfc42c1836f065e 0x25602885908007 0x23f44c98455109e) (w 0xc5b286e50dda 0x9ec19c807500de 0x8c017803300d6 0x31841fa4003802a)) (q (w 0xfc421784270f0e 0xdbc001807d0b8e 0xe011802f0066 0x1bc25483d30085) (w 0x2ee403a8517064e 0x1ac0018e3102ce 0x8c017836f02ea 0xe21580150066))) (q (q (w 0x23f403a809500dd 0xce458d85170dca 0xcc0018261127e 0xe00a8023005e) (w 0x5d44b2842f1231 0x9ca00ac003033e 0x5340d24023885a 0x5d400a80230b7e)) (q (w 0x9ac29a40038006 0x560678a6f108a 0xc4c10a81cd0705 0x8e1618d21023e) (w 0x232017c51116c1 0xfc422a84a9124e 0x213419f885e8067 0x141c1cb4043909e))))))) (q (q (q (q (q (q (w 0x293406a8a2080d7 0x27e06a88b4811b 0x2c620e8bef17c1 0x17a42f28469088d) (w 0x289428e81da816b 0x164403784e919c2 0x8d41a986dd0cf2 0x127c16185970b3e)) (q (w 0x44c02340bf87e2 0x8b42b683e8808f 0x15ba067c5bf0f5e 0x3042069c3f1025e) (w 0x20e0c289570106 0x14e0c2800f00a6 0x3564ab85ef1825 0x10fa06ec16d08f5))) (q (q (w 0x18741f781159136 0x33840a081d6822f 0x47e13a80f51836 0xcac3198567183d) (w 0x1b443da88df11e6 0x4de39289130e56 0x22b20a2cc8f00f9 0x18ba0a6c7b50976)) (q (w 0xb0c2fd8c1f01fe 0x354542818481ff 0x31144af89f682a3 0x9c0c341679ba6) (w 0x5d6101807c82db 0x1f20bfc24d00f9 0x81403e41818412 0x64613d82528307)))) (q (q (q (w 0x1f20ccc24900f9 0x2a3403e419b94ae 0x68e548807c8343 0x21a0d3cbe100f9) (w 0x304c03e408784f6 0x6fe607807c835b 0x1f20e0cc8d00f9 0x317c03e41c59542)) (q (w 0x73e653807c839b 0x1f20e9ccbd00f9 0x33c403e41db99ce 0x80e645807c83df) (w 0x181a102ca7500f9 0x246c03e420984f6 0x85670a807c8427 0x1f200ac27b0029))) (q (q (w 0x311c03e42319896 0x92622f807c8477 0xada126c27b0ec9 0x11d403e425384f6) (w 0x99e5e4807c84af 0x1f2132c26500f9 0x67403e426b96e2 0x9be633807c833b)) (q (w 0x1f2139cb3900f9 0x128c03e42799096 0xa16416807c84fb 0x1f2145ca7700f9) (w 0x27a403e428d851a 0xa46277807c851f 0x1f214accd700f9 0x2bd403e400f801e))))) (q (q (q (q (w 0xa9e1e1807c8547 0x1f2159ce1100f9 0x175403e42b598fe 0x40e081807c856f) (w 0x1f2162ccdf00f9 0x1c4c03e42c79aea 0xb6e2f7807c85a7 0x1f216fc36100f9)) (q (w 0xdc03e42ed9822 0xbc61d2807c806f 0xaf217ac49700f9 0xbe403e42bd84f6) (w 0x8a6114807c85f3 0x232074c0e900f9 0x20c03e408d84f6 0x35606a807c8107))) (q (q (w 0x1f2058c0b100f9 0x1e403e405380a6 0x2ce059807c80f3 0x18d203ec15100f9) (w 0x9d404141518022 0xc521405380a6 0xdac09481de84f7 0xd4c17081ff03f2)) (q (w 0x1b5c0e08c1f069a 0x1edc372844302a6 0x1f944b282590bce 0x1fa43eb84c9085e) (w 0xf9411a82c30fce 0x127c10489810b32 0x2e5c3f687f50fbe 0x9ec2d283030006)))) (q (q (q (w 0xd3c0e084428253 0x14041b6825a83bf 0x1dd40ef87b71c16 0x179c37385c7085e) (w 0x160c26487e50e22 0x9ec09487e70fbe 0x4a600187ed0fea 0x165c11a85a10e85)) (q (w 0x5420efc3f10b3e 0x1f944de8a310822 0x291c0ef87f706de 0x1fdc1b782c3093e) (w 0xc0c5cb81290fbe 0x6a0a8c0030fea 0x264c18dc07508aa 0x2e5c3fa8b650dda))) (q (q (w 0x1f9c38880030fbe 0xc3f887f70006 0x1fb409485bf02a2 0x27c2094c0030606) (w 0x33c00d40298052 0x31d44a781531396 0xaac1cc810f0dca 0x15020a8c3270606)) (q (w 0x80c0c381b31212 0x1b94390839d052e 0x4ac0fc80ba8653 0x54c05989711a42) (w 0x544490836b0652 0x16fc0488e1b0026 0x322448c82c3064e 0x43c49082aa8177)))))) (q (q (q (q (q (w 0x36c4c381890366 0xec42e8801b1206 0x3bc16d80bb11b2 0xc0c4ae8c891232) (w 0x89a05dc3270252 0x4ae48c80d512be 0x2ec0fcc18b1912 0x376181812901ba)) (q (w 0x24fa054c1b30151 0xb9429e40dd81ba 0x2a46fb8db9098a 0x179c37689930886) (w 0x369a113c4c910ca 0x1f40e584e501b6 0x219c432822718e2 0x1b944d084c9085e))) (q (q (w 0x26041f28a6f0bce 0x127c104847b0022 0x89e181812901ba 0xb966908da90165) (w 0x1b940a982270586 0x11ec00883270bce 0x37424f82090606 0x20643e942278252)) (q (w 0x22ac0c3818904b2 0x89c43a88bb1366 0xf9416d85a50992 0x11ec53782351302) (w 0x4a406e849f0412 0x1d400d40dd8606 0x89e18183b10413 0x1c8420483bb16d1)))) (q (q (q (w 0xfc422a889b14d6 0x2a406742598952 0x1d4c49086d11396 0xc9c6b58ac90eba) (w 0x2a4542894e8653 0xca42b2829f0f5e 0x1d400d8e0504b2 0x89c04888d91c36)) (q (w 0xb6c4ae80dd1232 0x4aa113c1290606 0x4a418182270316 0x96a095c93f1912) (w 0x22743c187c70a66 0x13e43738b5910ce 0xd9c53e853105aa 0x3b421389e10806))) (q (q (w 0x16942c184c9085e 0x37409580750036 0x257c10542278606 0x62c217820b81aa) (w 0x35944f281ac8653 0x6bc04482a312be 0xca411340898316 0x89e18181290256)) (q (w 0x1b5466082351709 0x1e445587d30e9e 0x22445d88750992 0xc0c16d82271176) (w 0x4ac13880dd0252 0x6c22a8d4c80f3 0x1e406e830300ea 0x4ac2f386ed1326))))) (q (q (q (q (w 0x41206ec07912ee 0x4ac06e8079085e 0x127c21880ba80f3 0xdcc2f940bb80f2) (w 0x2ec03a801b0762 0x7e448c830300f2 0x2ee49f83030252 0x1c840548dbb0a81)) (q (w 0x43c15580b317d6 0x21dc16184730312 0xffc6d482aa8167 0x37619387d5140a) (w 0x2a43da81370ad5 0x2cc00d849301ba 0x1d62059c8770606 0x37619387d506e6))) (q (q (w 0xa7a095c1330a41 0x37405487b51252 0x2cc03a801b0926 0xb6c03c887711be) (w 0xa2059c3030252 0x1484535852708c6 0x160c24f817d10ca 0x24742b2829e8053)) (q (w 0x2a4095879f10ca 0x6c43180fb0f7e 0x2ec436802900ea 0x2cc1818129064e) (w 0x77c32588a28053 0x127c16185fb01fe 0x244c4c9831b01bb 0x1bb40a98a2b13b2)))) (q (q (q (w 0xdbc37286e70dd2 0xc0c05980290a2e 0x115451c4029864e 0x244c4c985c701ba) (w 0x1bb40a98a2b13b2 0xdbc37286e70dd2 0xa4558811b0a2e 0x38a014c32700f2)) (q (w 0x1af4372846f1396 0x2ce19382d516b2 0x14840588235177d 0x96c61640dd87e2) (w 0x1f1c511853300fa 0x227443385830152 0x8b42b38ac881c7 0x37407187a71952))) (q (q (w 0x171c07f80750036 0x54c36b8a2b1226 0xdbc37286e70dd2 0x219c45988bd0a2e) (w 0x4a418183270052 0xb6c044402980f2 0x38e21780ae8113 0x28da08dc0bb0052)) (q (w 0x257c151881113ca 0xc0c16d81a90316 0xa408d88b30b8e 0x22aa014c0bb0252) (w 0x1b9436b80dd023a 0x23cc1b788bb0732 0x47658e80dc8237 0x36f408e80851155)))))))) (q (q (q (q (q (q (w 0x22ec18180a90fa6 0x23cc1b788cf1046 0xb4c08e85ac810b 0x296404280a91b7a) (w 0x4a418180890236 0x21d41b788bb0176 0x171c014807911e6 0xac4014c02911ba)) (q (w 0x257203cc0030fda 0x1072042c0290856 0x9c0cd8ab70b26 0x22670f80fd040e) (w 0x28d40a989cb019d 0x25543ac81510dca 0x24470d80890f9e 0xc9c18182db0b7e))) (q (q (w 0x22406a40bb8936 0x55c1164089836e 0xaac1a88a39046a 0x54c36b80dd1bd2) (w 0x22450382d50dca 0xc0c24d80bb0f56 0x1e401480850856 0x2ee2158c88810b)) (q (w 0xeb2042c029010a 0xb645fe8173090a 0xf9440e8595071e 0x10b429484d7046a) (w 0x6c02081c5083a 0x9401382070406 0x4bc077810f01ce 0x27b407e895701aa)))) (q (q (q (w 0xb6c4ae81b70256 0x96a073cc890606 0x1e1c3e58de90a0e 0x3fc03a411b91be) (w 0x16fc06788ed0036 0x1f40dd81bd0236 0x28ac48980dd01de 0x1ba40a986d71396)) (q (w 0x2fac16a86e50dce 0x32244ae832701ce 0x21421585830606 0x1f2042c02900f2) (w 0x22403e40cf81a6 0xa40c5830301a6 0x3224069c08500f2 0x5424f809281bb))) (q (q (w 0xa406980dd0b4a 0xc0c073807c802b 0x54042818b0052 0x10b4496409380f2) (w 0x62c01481670256 0x24c03c8015010a 0x10ac64480290856 0xa200ac93f0052)) (q (w 0x249200ac0150856 0xa6536810f0a42 0xfc405f8525166d 0x5da03cc49f04de) (w 0x24944518a0105f6 0x6c06687cb00f2 0x21618180150c3a 0x1f3c03c803f045d))))) (q (q (q (q (w 0x3341d080850b7e 0x187400d895d0586 0x5203cc303002a 0x246452180790472) (w 0x37a4016407982ba 0x6e44ad8117010b 0xc0c05480cf1242 0x257400a80790472)) (q (w 0x280459240938b7e 0xeec3678a6b0e1a 0xc9406087ff1a42 0x16fc04987ab15fa) (w 0x5430e801b0472 0x24e4ae89190606 0x253c66181171509 0x3ba05fc2390152))) (q (q (w 0xeec2b48a6b14be 0x263411e83250ffe 0x236470d80bf0f5e 0x257416180930122) (w 0x187400d823905b6 0x7e4181801500f2 0x1e6644830300f2 0x3bc4a8812705a1)) (q (w 0x1e4295805b1486 0x16e181801b12ba 0x1afc1c6857f0c81 0x1094306805b0112) (w 0x2bcc18084b9040e 0x54181852b0c3a 0x16e24f826f00f2 0x5402d818b081d)))) (q (q (q (w 0x322400a823900f2 0x18a40148a4a80b7 0xa652182c3002a 0x25f413482351835) (w 0xa42df88ed06de 0x2574161849f00b6 0xb2014ca431232 0x3bc49284ff0b9e)) (q (w 0xfc2fe836f0b7e 0x246452180290862 0xa64ae849f00b6 0xdbc27f85cf169d) (w 0x622016c5bf11be 0x1b9405c86d711aa 0x1e61b78b650f76 0x1ebc0548155129d))) (q (q (w 0x24470d8079064a 0x10c4077802d11da 0x257401482db1232 0x322424f805b0606) (w 0x7e2016c15d0053 0xa6014802d0606 0x1b642df82ef11bd 0x5dc57f8697007e)) (q (w 0x3bc09382c300b6 0xfe0668700805b 0xc0c2188a43005a 0x257400a849f00b6) (w 0x16fc4ad8084805b 0x23b403587ce810b 0x1f422281bd010a 0x6c07380ef17d6)))))) (q (q (q (w 0x127c02d84310c3a 0xb418180150052 0x88a016c95d0586 0xb4014808585c6) (w 0x1f418085888113 0x62c0448431083e 0x16c00a8303005a 0x8e46448029093e)) (q (w 0x2bcc26a4029802a 0x16e30e8014805b 0x175c29f8205133d 0x2542cb88fd0e42) (w 0xa4016887707e2 0x1f6181801b002a 0x272c4d08b090921 0x111429f80898e42))) (q (w 0x219c03e886509fe 0xa424f802d10ee 0x33443685c7002a 0x1f7c02d83030036) (w 0xfb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644522015),(4,98967590600839),(6,139104932995288),(7,1053962171787329582),(8,1761313),(10,136355213951031),(13,14362787926),(14,100614307520609),(15,1728663),(17,421969244703354975981790823339307602886662),(20,131957167439927),(21,123157584338977),(22,1139547611097555170),(23,37782510675439693815037974),(24,14228750536),(25,581898011617301592982373523478),(26,8633913996640195977262),(27,8264983605016703279134),(28,2332717292293651395036583345496090),(29,1080987615492989040),(31,1121496366464622615),(32,11409866798),(33,343041848662203887345714254860955479695382),(34,71946777681972486200700469567958466566),(35,10551681742394315907083),(36,1139543212648308850),(38,19109802627395240610011181250072821792),(39,1053944579668107310),(40,15772377115),(41,8633913996093057916974),(44,1117024661265236065),(45,129207046193207),(46,14315123814493904920648),(47,1932061834408574990),(49,87421711753355),(51,41875712459468377457108144147778494490),(53,4612095891077415190557),(55,14362820694),(57,247603725516224686323537100806),(58,1761394),(59,208915598712892),(60,48059413533646333581647904),(62,581899525172927575823261032480),(64,1346594981489491974),(65,8633913983998362730542),(66,15100788769),(67,8670987639222432776239),(68,13023815697238279733270),(69,2765597333179180155368055130949331845732843552),(70,128657893220385),(71,14564114486),(74,86446867058496780321947679),(76,93696215596118192817561625),(77,15100780697),(78,134702389682331),(79,128657893703713),(83,12214255649),(84,87421711753262),(87,9664471073),(88,111062889611310),(89,11053877410920335047893479646172604024750382440480),(90,916177787546131378791088799762),(91,1053965468711051297),(93,1843247),(99,284754017687187867269845041178),(106,8670789457747272319022),(108,34760196392146285420027926),(111,1080987066475225121),(113,16174030881),(116,1058469619772219438),(117,794795288396265130347641397279),(118,1974484),(119,16107913306),(121,1010265462141132823407740248096),(122,1135036313412231322),(123,94909974516707936260407322),(124,132502560841774),(125,563003285641297949),(126,123705729720470),(128,132503701921838),(129,1116995523334570030),(130,123154966372385),(134,170980568432672),(138,8855495624453017665680),(140,138554169851965),(143,9298217483321558622367),(156,1022419930287661190),(157,1917153),(162,72846045520812488954937390),(166,6937208072120736654353789046415415),(169,3383607),(173,12618090910408166268950),(174,131956429013025),(176,6936818031165765992494),(182,109412145684615),(183,15033679905),(186,100616656707630),(191,129204093018158),(192,100616522227758),(193,92919940833326),(198,1751918947952836614),(199,14942272545964605792262),(200,1053936882281431087),(201,436899193714614286),(202,708172733762614003680923615263),(203,15089702383366206349318),(204,102815813951534),(206,100066228879406),(208,15906218030),(209,12684992558),(210,1080987616231161889),(211,100066967732270),(214,80273610948654),(216,10505725098022843752266862011004689251791003705370),(223,8633913996092722167854),(224,8892141388778313203742),(225,299613227610234533879222730786),(226,837764649587916846),(230,101716235460654),(231,7305734899341093560366),(232,203417369329699),(233,6936818029517639565358),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,824246153117777966),(240,92918531571846),(241,95117554827398),(242,99515601338502),(243,76171477306278363417411756),(245,1062978719843835950),(247,6789226075724130082862),(248,299616551602849651702133686303),(249,194620672491619),(254,2028392002349619767213411964895238),(256,10847144907794660253702),(257,96767157788718),(258,111062486671406),(259,1843412),(260,12214747222),(261,581899525025362654627866460193),(262,1139547611097399454),(263,100066833784966),(265,1085468126920122414),(266,1135039063264419886),(267,1121528813467697312),(270,76473708761182572614697112),(271,129205166882862),(272,14351814606019314769930),(273,10604478497),(274,1058448728715903022),(276,460569009612011408488095957038),(277,14351832620417824284678),(280,71031291808886434852552750),(284,2039922),(285,6899875003423855263790),(287,10994736881380184383498),(288,117660295028871),(289,963203790936997240536834424849),(290,309515236545922659105659748386),(291,1085496717980688557),(292,6936818037214422122542),(293,842258351462817825),(294,8633918497493259206703),(295,71031291804385585078034547),(296,9335174030106943537182),(297,797231153564221487),(298,1053944578930204810),(299,98967590600750),(300,76473229046694784147316768),(301,567608602161276513951392656056229189337105),(304,1966314),(306,8670987630975223283758),(307,1058449279075696686),(309,132502762119214),(310,1069703517363240082515700670496),(311,1139539913509019694),(312,139104395567159),(313,9335137998015013806126),(314,1794187),(316,129207784005678),(317,136355549495454),(318,132502493650990),(319,3288653839),(322,986391134677852206),(325,129205167063086),(326,72844680538322124657705006),(327,1058446528417554478),(328,1085466478256726062),(329,6973134998631323271194),(330,1103511113872875566),(332,15053047625036465766440),(335,29319698144463384547164185),(337,8892051306889826410542),(339,102816552149038),(340,139104395829436),(342,1441245343005392928),(343,767611684168065468537604784168),(345,9298240006267967332398),(346,1058448726903808046),(347,1085497817961938990),(350,124259512303663),(352,247613398103517339262421909510),(354,824250549150687278),(355,842267148361449518),(356,10200932376),(357,9150566945894354174049),(359,102816485367922),(361,240188176162112115190651944986),(362,1441218405239021600),(363,102816350888050),(365,129204831215662),(366,819754100241612915),(367,118210050646062),(370,68627683223074920698301613206556524590),(371,1139543210299138205),(372,563003285641232413),(373,581888338956181413760757661727),(374,1053944578527420462),(375,11585118278274758623263),(376,71032730817071915744944174),(378,1058448728984174638),(379,1116996623853338792),(380,53173886588880328869109331701600092190),(383,11409891374),(387,6368961373795883984928796530057262),(392,20771641890459601515178760084308377632),(394,96768433111086),(395,16644915320),(396,10671570977),(411,1053944578527281198),(412,1499250),(413,134704470073458),(414,41875225666774144392830268248814780438),(416,139104932937830),(417,123709622419609),(420,36573585121568230725640221),(429,1810649),(440,1058470170803527726),(441,1445722007349682208),(443,37781145737985875882885152),(446,2515266397298923014271456770277404),(453,16174071904),(457,71947000857817277339193358803594903574),(465,93695994163116321102151711),(470,1099002567986659442),(475,121510733349021),(476,136903761952921),(479,1468229559589068806),(480,4612203964823819771929),(483,139103053611165),(484,94909347827396959434924082),(488,842271545871089778),(489,1053942378966736919),(491,14698496154),(492,37783396492986990186684445),(494,123155772538913),(495,15235178610),(505,139104664559730),(509,26296202859673312393682958),(514,123705729687699),(515,98968060395688),(517,842273747646120104),(525,65893357062023359596052636),(532,98967590625448),(536,1135039063265132763),(538,15100788766),(540,1139534415279677585),(542,9150670557824788332590),(550,129207314743450),(552,120410819158130),(554,1585333595798167584),(555,132501754617887),(558,9297861653859475382294),(560,10505725093934137828693320891634392985916177260554),(561,1085496717980786865),(566,136351656902713),(568,42041866001037801687282804330678665248),(571,8080516178031825715357),(573,136353804632179),(575,1053962170780434567),(577,11437233557518913028111),(586,819742000445841431),(588,132506251927705),(589,139103321710745),(591,1859699),(603,170980568399904),(610,98967926169768),(612,139104396075227),(616,129205167022126),(618,1139547611097555148),(619,131953543487632),(621,13023964332520536506428),(624,29319845736436971077894170),(625,12765561280206010277919),(629,9335137985368885264541),(645,14362566795),(647,132503030833198),(650,9187577554574280925337),(651,11806479223651947700256),(655,1974477),(656,15772377242),(661,16980386013),(666,1139543212648005808),(676,68312389427989571186147442),(677,1917155),(678,1859799),(679,1666451723256750181),(688,1139540462795399282),(696,36574175471422334782791712),(698,1139527816330846322),(701,963870386419859479),(704,76171477306278362813399208),(706,129207314882764),(711,190771777732640),(712,10551929453568162258970),(721,123709756268701),(723,132506923409578),(727,9335043393282626437235),(728,9335137989766931775669),(729,104576695600647841765367834),(732,1135037413930401964),(733,18136064199188913963876374),(740,106394770294026689950515216),(750,129206173646963),(755,96723400707168341942788128),(758,1008892086827352125),(763,9335169523759611019379),(769,129205166981166),(770,626472622171535567917967384691),(780,15906717873),(781,842273747041992818),(785,6899902032168378056819),(787,8080637785666051260531),(789,9335137998014946549874),(818,14362951814),(821,14315123789751604543522),(825,15089887040847405711394),(826,3449143),(827,3481903),(828,3514655),(829,3547451),(830,37782916774058281973399612),(832,1085490666304405656),(840,3514653),(846,1117015859333111863),(847,2040035),(851,129207314825370),(854,3186983),(856,1103484175300837491),(860,190769294344224),(861,3383599),(870,16926990828139693249576974),(872,3547447),(875,3383611),(876,3416379),(879,37783396492987537794793501),(887,3547457),(888,118208171557011),(889,2535600811265774694443111556579345),(892,80273610948710),(895,87421711728779),(896,16711598166),(898,3187027),(901,284755528881373903497283764246),(904,132506184826913),(906,2842911),(911,1116972981198831736),(919,824246153520504977),(922,2213820975621899239441),(927,128652659474566),(931,3416435),(940,1441184320109936669),(949,10671538209),(988,1950089428668399638),(989,37783174879837282938126358),(993,12987070831177367224352),(1004,86441553801710807428620317),(1021,10551929453568162258958),(1027,2066251526631850197006),(1032,1008886590141939808),(1034,15089999657227509891106),(1042,896316391606640786),(1051,26297162157928485549760526),(1079,15704997946),(1092,4612208495361817772064),(1101,15772377289),(1106,15705260122),(1124,136905037275306),(1146,91819892490375),(1150,3383583),(1152,247725469376651278),(1153,1117015863091576921),(1154,11437373169657520209951),(1155,157783945510944),(1161,3449209),(1162,76170370127762595548356640),(1164,16107962464),(1166,309521583664748077784295014425),(1168,1080966175619784763),(1176,2892091),(1184,3547423),(1190,11179118752074287013902),(1191,87421510426759),(1192,86441553801713007995387935),(1197,9664602161),(1198,16107651130),(1199,87971601784967),(1202,123155906691105),(1203,106393515870362346353270881),(1205,123705729663121),(1208,1396182408629731366),(1209,12765664862997775466522),(1210,10551974489564368805902),(1211,16643981359),(1215,76168082668447059975331862),(1217,5829819701717679595542),(1225,3514721),(1232,3383643),(1233,29319845736440270149992480),(1235,2580767),(1237,436899745416740896),(1243,1445706064028319770),(1245,238048294338592),(1247,2029358041783033077782),(1251,3449175),(1255,2547999),(1258,9150593984536427307062),(1260,3416445),(1261,1117015865104793657),(1262,102815075917963),(1264,139104060244156),(1265,9298140883638609731611),(1266,720663362091032723),(1267,842260551761551505),(1272,11812519982),(1274,3416411),(1277,12765664863547799822362),(1280,981847947531182163),(1283,102265051201597),(1286,2066251526631850164238),(1287,1067450430009966736),(1288,9298140884736309698590),(1289,11806974655894640771104),(1291,1117025214578163880),(1297,1135030266030686301),(1299,93465401024551),(1300,128657491804298),(1301,3383667),(1304,4612208486565724749856),(1307,123155772473377),(1309,102816753819802),(1310,2535585955985303143781221217329166),(1311,1441182120080048145),(1313,16107421726),(1316,16710942806),(1317,8053899350),(1320,13651153631026661179442),(1335,1139543212648317098),(1336,1666466560019808306),(1340,981868287690743863),(1341,7870515857365382719099762496520224),(1342,1139544862318485724),(1346,981886983818403975),(1348,990912328639144083),(1355,11585073225236054728730),(1367,134702725243050),(1372,102815948292142),(1376,65289853400927223210492040),(1382,37781108803954884980383758),(1390,1139547609620979900),(1395,12765709902292852490266),(1401,139103993348301),(1404,12987052816778924843040),(1406,1008889886260535383),(1409,132506923581645),(1411,1121499673859096746),(1413,1139544860908806301),(1418,1139531116678127770),(1421,16107618358),(1422,173179591688224),(1424,972895731106537622),(1427,1139540460647653546),(1438,1139543212648267957),(1440,3579082729847909646365),(1452,36573585126071830688751648),(1453,138548934918205),(1456,3579082699059637731350),(1458,1441220604195176480),(1461,1008927827197239452),(1466,1441220604195110944),(1467,1139539913106481325),(1468,132505983983792),(1470,544988884380098577),(1473,129205167005742),(1476,36574286124867380379582496),(1478,1139535512979595432),(1483,1116992773749678110),(1487,12214255663),(1488,134705946779861),(1489,1121523865061097589),(1494,4611951757196500664346),(1499,102816485294234),(1500,15704965174),(1504,277330306866150144393750110242),(1505,139102986379445),(1509,120411087610010),(1514,123155906347041),(1517,120407194804371),(1523,1117024661197946937),(1525,138550948626493),(1528,9335061411529963667552),(1531,103366643761299),(1532,10551947455322220896270),(1539,1008889885857620023),(1540,1135011021960085660),(1542,98416425255046),(1547,132506184318992),(1549,129207784661162),(1550,139103321940141),(1551,11437499272096421175334),(1556,1117015862554853409),(1557,1008906378531954727),(1559,132505514098822),(1561,8043496572600890507354),(1568,96723215973965194959642656),(1572,129207046324394),(1577,9298244509318241452204),(1580,36574286124867380446691360),(1581,986399381686542483),(1582,102816753819818),(1589,8264857502583775559738),(1594,118208171556999),(1603,100617126207534),(1604,1966127),(1608,15704768542),(1610,12987624843758776664096),(1612,1139547610761617589),(1615,128657491804331),(1618,9150548930945954291766),(1627,128657491828874),(1628,9298280541963685331113),(1632,436899745349632029),(1633,87421443252359),(1634,1859763),(1636,4612208486565456117789),(1646,1053962173934551174),(1659,15772336267),(1660,846818694760842776950768074774),(1663,8043492070650799120522),(1665,103366643605651),(1667,124806650757288),(1675,11807033199947459985440),(1680,11437499272096421175318),(1681,102816485187731),(1683,981871590655615111),(1684,1916975),(1694,98967590600806),(1695,1116992771199459367),(1697,11437373169657520111647),(1700,1441184869798633497),(1701,968367938397724810),(1702,15033172015),(1703,252227419736555537),(1704,86871619977249),(1709,15705227350),(1711,11812552750),(1712,8264983604474263158880),(1713,10603585566),(1717,13872496536165609562167),(1719,102815075917981),(1725,87421711753363),(1732,9298212975316300472413),(1740,7651336278),(1753,1396207701826396210),(1758,9298275991627162722397),(1760,9298140900131283918875),(1768,7896044216647773003834),(1770,100616052662407),(1774,1139543212648104124),(1781,842273747645841542),(1783,16913350780),(1787,132503030800430),(1788,15704752156),(1790,1414224295265525810),(1797,981871590654828571),(1798,132502292406318),(1803,1053959973032525995),(1815,86868264493089),(1816,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a5c08786d901ed 0x2463fb80950a42 0x1904372831f16c9 0x2e841e485d30dae) (w 0x542108585075e 0x24e01483f10b2e 0x244049889b0061 0x127c0168c1b046a)) (q (w 0x54210807d0586 0xa4181805b0036 0x370422281b08123 0xb0c3fb88df115a) (w 0x7fc33a83a28127 0x16ec1a681970db6 0x2e8a05fc0cd0586 0x9742cc8649056e))) (q (q (w 0x3cc33980bf046a 0xee4395876d0a7e 0x227445187a50726 0x127c2c1880b113e) (w 0xc7c1e0836f0842 0x3343dd83210646 0xbba05fc3030036 0xb0c05f8951134e)) (q (w 0xd3205fc3030036 0x19f2067c235163a 0x167c2cc83e50b42 0x111406ec0cf01a7) (w 0x1f9c50887e506de 0xb0c24f802d017e 0x24404983030036 0x1f424f802d0b06)))) (q (q (q (w 0x16c00d80150052 0x15ec385405b8606 0x24600d84a10772 0x2452049c23501a5) (w 0x1f402d85c7057a 0x54014849f005a 0x165c2eb820480b7 0xfc408f807d985e)) (q (w 0x30bc1f284e0817f 0x6b2073c10f150a 0x39c0c4894f01a2 0x30419e40e78152) (w 0xc0c00d879f1ba2 0x111427f80e710ce 0xb6c433887710ca 0x127c016805b017e))) (q (q (w 0x5430e801b0052 0x3043dc40e78606 0x5343da870f064a 0x1f544f1803881e7) (w 0x111407980a917d6 0xe616188bd115a 0x62454280cf034d 0x29e40548c331446)) (q (w 0xb6c44e836f00f2 0x6c07380390586 0x16c05f83030c3a 0x54014849f005a) (w 0x13fc1b780dc819f 0x2a460340dd888a 0x1ac06e87c700f2 0xb0c01c80cf088a))))) (q (q (q (q (w 0xc0c30e801b01ce 0x127c016805b017e 0x232201cc029002a 0x1c6c2d0867b1bfa) (w 0x21c1f284df0cfa 0x18745258cf71402 0xdbc451849f0c52 0x228c16184ff10da)) (q (w 0xaf443688b311be 0x127c01680390b8e 0x5411c80150052 0x62c1058964802b) (w 0x38c0144039885e 0x5401c8d4d002a 0xa421583030052 0xa60dc82a2802b))) (q (q (w 0x6cc4af89e50df1 0x1540bf85dc8073 0x16e1b985e680ab 0x330429f8931060d) (w 0x4cc1f8862680d7 0x33e0a08188810f 0x8a06ec01504c1 0x1fec2c881230032)) (q (w 0x622011c3a3019a 0x5443740e385da 0x3ce0018c9081cf 0x209464f40f7802a) (w 0x95400582750dfe 0x9c400a83031abe 0x54c172400b81ba 0x2a07fc3270586)))) (q (q (q (w 0x1d6414b8df90152 0xc9c07f86e5073a 0x3dc0738015062e 0x18c0148a368017) (w 0xbb401281d501e2 0x440c38185012e 0xc0c07b800b0316 0x372005c0dd002a)) (q (w 0x2e00580978856 0x3c07686190ac1 0x541818e171abe 0x2c06e807504e2) (w 0x2c00a8d288017 0xe603180388017 0x2f400d84c70f59 0xb0c1818d21120a))) (q (q (w 0x34250886f096e 0x541a085c30472 0x38a031c0dd0016 0x307c69081f50172) (w 0x18c12884b7002a 0x12844378d2904e2 0x2c00a8239001a 0x10841dc406381ba)) (q (w 0x3403183250f5a 0x541a08e310b86 0x18e04b800b01ba 0x5404f85c30681) (w 0x85a04bc0630016 0x2c06e80970a56 0x1e2005c0630316 0xc18b8c91064e)))))) (q (q (q (q (q (w 0x54437800b1bde 0x1e41e9870080c7 0x2c6f783030f76 0x1e6031801510de) (w 0x1b940a983a30e01 0x17a04bc30316ea 0x118436e812300ca 0x8d4513405f860e)) (q (w 0x25c37286d7069a 0x235c3c4805f16ea 0xdbc69488c3102e 0x8c380405f8586) (w 0x1b7436d86790cea 0xb0c181858b069a 0x9b405a40238b86 0x643a38721147a))) (q (q (w 0x1a5c47e89410002 0x1ab438282430402 0xdda000c66b0ce6 0x661b782370542) (w 0x616183090001 0x88411580651599 0x273c12140978192 0x19ac00080970626)) (q (w 0x22fc3c380230032 0x34a402f85c31026 0xc8c19082c306de 0x37e4288806a8003) (w 0xc9446187ad0152 0x10bc03c80011922 0x37bc437806301ba 0x6600a8d290016)))) (q (q (q (w 0x10406d826b1c2d 0x37400a80e3066e 0x1a44052815e8047 0x8425086dd0212) (w 0x43c0df82d3152e 0x8c00a83030312 0x69c02b86f88047 0x36c06b80d1185e)) (q (w 0xe46fc85110046 0x324400c85c30f56 0x1e418f83250002 0x21bc1b78063085e) (w 0xc0c6f78e311a52 0x600a800b01ba 0x2bc71780290f55 0x23471885c3035e))) (q (q (w 0x37400a8001013e 0x2ca000c0dd0856 0x12a428685650ae6 0x1d400d8b591ad6) (w 0x10ac718800109ba 0x1dc374891301ba 0x62c28b86e713b2 0x34a40018c9100a6)) (q (w 0x21bc1b783170606 0x6600a800b1bde 0x646c48af90411 0x10ac718800111ae) (w 0x145c376899301ba 0xc64880530316 0x2c6f783031a52 0x6600a831710de))))) (q (q (q (q (w 0x10ac00080751929 0x145c376899301ba 0xc64880530316 0x21bc18b83031a52) (w 0x170c00a800b1bde 0x600082390032 0x8a2005c8150531 0x1ac40c081ef1786)) (q (w 0x594096865b035a 0x560c4818702c6 0x454332807b190d 0x66147818707e2) (w 0x8e54280591231 0x9bc31280150032 0x62424f827915e6 0x9ec000819d051e))) (q (q (w 0x660008b1a802b 0x321c0e284d70451 0x6d409681ad0302 0x6240118189030e) (w 0x290c10a8019051e 0x127c00180150862 0x1fd401a87e6802b 0x8e00180010fba)) (q (w 0x67200ac01504c1 0x54000827b0672 0x6b200ac0190c3e 0xa613a81db019e) (w 0x61201ac28f030d 0x440c580830a16 0x6430f827a8073 0x25cc4ad86b880a7)))) (q (q (q (w 0x19940d683e50076 0x2484312806f19ee 0x3a4014895d01de 0x43c00a896b01fa) (w 0x14c00c828f0312 0x21200cc0190672 0x640c580a7006a 0x5613080150002)) (q (w 0x43ee861d0005 0x127c1f8807c8033 0x26843b18a7a8077 0x19427180eb031a) (w 0x111427f80c50196 0xec4268043147a 0x21443fe801900de 0x217c1b7842f0ef6))) (q (q (w 0x1f74001842109aa 0x44278847002a 0x43ee80030472 0x6421580148033) (w 0x2ee200cc001033a 0x96a00cc0190002 0x13e439187b71c16 0x115417387e506ce)) (q (w 0x160c12c8ddd167a 0x1dd464381c1084e 0x1fd4162801d1c1a 0x2eb402887e48077) (w 0x8d401d87f70622 0x321c02084a9052e 0x189400e82c500de 0x1fd42c18019002a))))))) (q (q (q (q (q (q (w 0xee00187d70fbe 0xc01d842b0fcd 0x187c00c403b802a 0x38c201dc0f30076) (w 0x10e47e87210a82 0xee00c861f0075 0x43c14b82931bb9 0x10f42388427046a)) (q (w 0x16942158a6f0312 0xec24f8019051e 0xb2c7184051802a 0x18940278cdd0a16) (w 0xa6215804f0052 0xec00c801500a2 0x14605f8014809f 0x219c432808b10ed))) (q (q (w 0xf643e3405390ea 0x15e45d88bd113a 0x22ac2228093018d 0x288c02b801d11e6) (w 0x43c0d6812d17d6 0x1bc147818900aa 0x127c01d805100a6 0x14e00c804f0b06)) (q (w 0x2a401e8463039d 0x109c706827d150a 0x540298181190e 0x62424f804f00a2) (w 0x189400c803b051e 0xa400a842b0032 0x187c01d8019002a 0x6600c83390032)))) (q (q (q (w 0x10ac015801d0fcd 0xa60c580350fea 0xa401c842b0045 0x400c80a7002a) (w 0x2dc5ea40158006 0x29c30f80148047 0x322400ac0010032 0xc6b180148033)) (q (w 0x540008b9e8007 0x237400e838a8053 0x6400a85c70057 0x6cc50340358052) (w 0x2df4377839b0f56 0x32543c3872b053a 0x23743128187085e 0x10ac00a85c71166))) (q (q (w 0xc01a802901ca 0x1cbc3e940358032 0x740d58c290e3e 0x3843b540398a72) (w 0x10ac0c58dd51022 0xc67b8dd50072 0x29c008818b0032 0x546948001006a)) (q (w 0x430f80288003 0xe28f84d48003 0x16ba008c3470001 0xfc4058401589da) (w 0x225200cc00109a2 0x1d43f88be705d6 0x62014c00110b2 0xfc41b8849f0672))))) (q (q (q (q (w 0x5431140198002 0x195454440158002 0x400a8bf70142 0xd61668000802b) (w 0x201cc2cf0001 0xdfc000403b8702 0x13e2688000807b 0x2028c3d10001)) (q (w 0x52400040538296 0x15e09e800080ab 0x202cc1470001 0xd64000405f8286) (w 0x1ae098800080c7 0x2037c13f0001 0xd740004079826a 0x20e1b1800080fb))) (q (q (w 0x2045c35f0001 0xd94000408d870e 0x25e008823e8127 0x204fc1990001) (w 0xd5400040a585ae 0x2a61c28000814f 0x2057c3570001 0x2ddc00040b3955e)) (q (w 0x2de5448000816b 0x31aa05fcbf70001 0x180c00040c58022 0x32e55c8000818f) (w 0x2067cc990001 0x317400040d19476 0x3760e9800081b7 0x2070c40b0001)))) (q (q (q (w 0x316c00040e39a06 0x39e691800081cb 0x2075c01106f9 0x358400040f197e2) (w 0x3de118800081e7 0x207ec9e70001 0x4e400040ff82c2 0x45e11d8000822b)) (q (w 0x208dc2490001 0x186c000411d849a 0x48e20d8000823f 0x2093c2670001) (w 0x9940004129844a 0x4b623b80008257 0x2097cb270001 0x9cc000413183d6))) (q (q (w 0x4d65c180008267 0x209bca130001 0x2c1c0004139849e 0x4fe1428000827b) (w 0x20a0cb8d0001 0xa3400041438516 0x5263118000828f 0x20a5c2470001)) (q (w 0x2c2c000414d8a92 0x55614a800082a3 0x20abc2a70001 0x904000415f8566) (w 0x58e15a800082c3 0x20b2cc1d0001 0x40c0004167976e 0x5ce6b780008207)))))) (q (q (q (q (q (w 0x20bec24b0001 0x404000417f858e 0x65e16f80008203 0x20ccc9dd0001) (w 0xbc40004037806e 0x6a66f580008337 0x20d5c2f50001 0x4402241af843e)) (q (w 0x1160ca80008023 0x95a000c2eb0001 0x59c065819585fe 0x6d61f280b08363) (w 0x5820dbc01904c1 0x2c5423d41b98c4a 0xc5c26d8dee837f 0x112c27984f90a7e))) (q (q (w 0xc40df847b0383 0x6dc21383d707d6 0x38c40458367009e 0xc9c66441bf809e) (w 0x37bc6fc85fb0a22 0x38c40e2cbb9062e 0x9f421380090c0a 0x75c0e7c1b70202)) (q (w 0x6fc057805700aa 0x3b20dfc04f013e 0x6fc0db814d08a2 0xeb20e9c04f0a96) (w 0x3b400484510676 0x1540eb800984fa 0x6dc08081bf03a6 0x6fe027854b013e)))) (q (q (q (w 0xa4423d8b791641 0x28401a80e5016e 0x27c0db817f181a 0x46201ac1bf014e) (w 0x112c0e084f3076e 0x2861eb83eb0062 0xc9c25485fb03e1 0x32445dc83171bde)) (q (w 0x109c30280a10036 0x13c00382dd014e 0x6dc0df8063006a 0x46a01ac04f1c62) (w 0x29c01a805104fa 0x6dc04f81bf00c6 0x18e0a08a6e806b 0x27e08081670329))) (q (q (w 0x4040ca803b0389 0x6dc01a809f00ae 0x762050c0191c62 0x154050807d039e) (w 0x6dc04f805700a6 0x1cfa050c019006a 0x24c09f80550012 0x782004c54b0202)) (q (w 0x101c18a818302ae 0x2401c80a50522 0x40401a80190142 0x640114009836e) (w 0x2f2c07640098012 0x1e5c0394023841a 0x1dc326821904c6 0x27641cd8d490732))))) (q (q (q (q (w 0x44c39587230dde 0x14445b0853f0222 0x2ee47188df91bde 0x71c083857b1922) (w 0xb841b3803d05fa 0xc4c288810c806b 0x5ac5dc8df91bde 0x38c4084857b0392)) (q (w 0xd404582bb05e6 0x83c01280130042 0x10a431e89f103ea 0x18740808cb90bb6) (w 0x1902009c09f085e 0x131406886110bb2 0x16e403080131bee 0x8c07683b31796))) (q (q (w 0x9d400c8101013e 0x4e0db8009085e 0x38c46fc802f1bdd 0x71c085857b1922) (w 0x27c431d863d0042 0x8e21785db0406 0x37bc2c8837b120d 0x966488bb91bf2)) (q (w 0x2b742dc8023052e 0x2bc0eb80ed0766 0x6430e801b0202 0x43c13a8009036e) (w 0x8e009805500ae 0x128404780430b21 0x940808251041a 0x15c0118d5f052e)))) (q (q (q (w 0x187400d8013021e 0x259400481b70032 0x66a004c1b7085e 0x4a408f8147093e) (w 0x60418e4013809e 0xe4406d81e502c6 0x143c070807d00c6 0x4c02980551abe)) (q (w 0x4e0278213025a 0x6e418b801d1c61 0x24009861f0047 0x6bc1304009836e) (w 0x9623f89f08027 0x542017c04f04c1 0x6ac0ca8d2702aa 0x1b944d084e509f2))) (q (q (w 0x2c6c0778327026e 0x57c137859f07ca 0x98424f8103021e 0xd601780130012) (w 0xc9c01480011b31 0xd40818a431636 0xa606f8261005e 0x246201ac54d02bd)) (q (w 0x1c544b940298052 0x6c58d80ef008a 0xf940d7810f1486 0x98424f804f0b3e) (w 0x2401482390c3a 0x33fc0b181148053 0x5dc08781ae807b 0xa40cf803680a7)))))))) (q (q (q (q (q (q (q (w 0x4bc0ca40299232 0x357a01bc04f0b4a 0x127c2cc804f0bae 0x41044055809e) (w 0x1ce426832700c7 0x23f439087c300cd 0x1d400d84a9008a 0x6c40878101006e)) (q (w 0x13c081805500e6 0x2b9a033c0090052 0x2be439089a1036a 0x217c27f80750036) (w 0x6c4087807300ce 0xa4080803700aa 0x15602781030012 0x2be41f28c490035))) (q (q (w 0x1bb44d0899315ce 0x43c5cb82f90dca 0x1f9450887f70362 0x13c08180550fba) (w 0x240148101006e 0x19241b3813c80ab 0xee432085f90166 0x22b4000831f14f2)) (q (w 0x276402788c90b42 0x632000c0450d2e 0x13fc02e88df077a 0x137c0908125094e) (w 0x25cc0ad81d10922 0x271c2a78001088a 0x1a5c34c89f50e8e 0xf9430e80cd008a)))) (q (q (q (w 0x6027869f0b3e 0x1e7402ec1550a29 0x268c1b384ab027a 0x217c22284ff01a6) (w 0x6c11c884d011e 0x1a7c2cf83e50c3a 0x1743ca4067809e 0x268c1b384ab027a)) (q (w 0x1fdc222809101a6 0x19c00087e51422 0x167c00d82b707ca 0x8e434f861d1192) (w 0xdc02785a700aa 0x600480290202 0x18bc28285030385 0xdd44ec89130c8e))) (q (q (w 0x222437386e906f2 0x17ec2d089db026e 0x203c459849f0b32 0x22740808037117a) (w 0x18a02ac04f0206 0x156427805513b6 0x140c1e583bd0581 0x124409081250a0a)) (q (w 0x271c4b984df19f2 0x111434b869913ea 0x6c1f280cd008a 0x8e434f861d0b3e) (w 0x203c44e88bd00aa 0x213c3f388b3115e 0x40401b804f0002 0x2592000c0090052))))) (q (q (q (q (w 0x13c014800101f2 0x1f341e381708003 0xaec4b8827f17f2 0xde36889410116) (w 0x37e400b806503f9 0x43c03c817902ee 0x1eb415280ad006e 0xd9c40b88c30f12)) (q (w 0x5e4a0807f04be 0x32413f818f02f1 0xabc18789710d5e 0xde3688941064e) (w 0x43c023822102ed 0xafc05180eb0cd6 0x2b415280370576 0x204c45f87ab0f0e))) (q (q (w 0x97c32180170b86 0x5e4a0836701c6 0x5c05e848312e9 0x5e19389410da2) (w 0xde3d685c31205 0x37e4242811702e1 0x14fc27c85010cb6 0x113c00b872b008b)) (q (w 0x1840bf84270062 0xd9c14b82a9004a 0x5e19382d5073a 0x2346fc85010a7d) (w 0x109c0228030808f 0xc601282a900c2 0x32dc2d884f90a7d 0x11c0188df70852)))) (q (q (q (w 0x55c00b86ed1326 0x229423d8101085e 0xec0ca4017862e 0xaec6d980408063) (w 0x1b940a9803100fa 0x5c0818327055a 0x246488bb90202 0x13aa00bc0290002)) (q (w 0xc60468575084e 0x229418b83491bf1 0x6c5dc8c910062 0x4004801700ea) (w 0x1f646fc40178052 0x6c0a88043114a 0x1284047863706b6 0x36128800d0c3a))) (q (q (w 0x2400680171c61 0x3601480010202 0x5fc11980ab0211 0x94629858103ce) (w 0x39c1e2873e802f 0x5c6fb84291452 0x54c6d940179a96 0x1f437282bb0082)) (q (w 0x5c020c327055a 0xd9c25084b5006e 0x28c462c8df91ab6 0x13fc19386df1712) (w 0xc5c4528def0bf6 0x3401481570202 0x45dc80090002 0x12a403a8d5a802f)))))) (q (q (q (q (q (w 0x3fa021c317006f 0xe741b38297004a 0x1cac6fc86ef05aa 0xc9c45287c301f6) (w 0x2418b8def006e 0x5c00681570002 0x22200bc0011772 0x187400d80cd088a)) (q (w 0x229427f8bb90472 0x22946f784ff0a7e 0x400680171922 0x25940008e310012) (w 0x40a000c029085e 0x3602781b9003a 0x189406984451115 0x246409988bd1446))) (q (q (w 0x6a4079807d06ce 0x40dc827901ee 0x2444e849f009e 0x419c8001001a) (w 0x6e400e83168013 0x40048022802f 0x3372000c0010c3e 0x65c0ab8a2902da)) (q (w 0x760cb847a8013 0x9f413040238002 0x53401c805104ae 0x9d40c480cb003e) (w 0xa602c81af0a96 0x4da01bc0010046 0x1cac3778039864e 0x67401b819712ce)))) (q (q (q (w 0x69c0b181870206 0x102022c001009e 0x26dc1cf404181e2 0x10445e8a230bda) (w 0xf94022889d0d3a 0xdc08180b105fe 0xa5c035810f033a 0x13c00081af1abe)) (q (w 0x32dc30c89e08083 0x1160cb8cdd004a 0x37e402182e91bdd 0x1140358025052e) (w 0x33740138189015e 0x55c0078a29032e 0x401180370082 0x312011c0411c62))) (q (q (w 0x58c06a404182fa 0x62c004c1870012 0x8e00080370046 0x38c2006c00d002d) (w 0x6e400680c5035e 0x982006c0230002 0x6b40b48bdb0d02 0x640c2827501ba)) (q (w 0x1640c4801f09e6 0xedc0a240178002 0x23d44a78261084e 0x62400f84f3002e) (w 0x402c8019030a 0x28a40138cdc802f 0x65c0ab8189035e 0x8e00b8001003f))))) (q (q (q (q (w 0x127c2cc81a1141d 0x8e40a18135009e 0x9e004814300f6 0xde000805f0089) (w 0x16cc38d837b1375 0x6c4528def1bf2 0xdc11c8297032e 0x9c0078025015e)) (q (w 0x1ac0878017001a 0x8c02f806f035a 0x5c004400f8002 0x187c000800f0316) (w 0x10ac0094001801a 0x10ac000400d8002 0x4215802e801f 0x8e09d8000802f))) (q (q (w 0xbfc0a1842d0571 0x10ac24f815f02ca 0x5c000813b0002 0x9601c8b1a802f) (w 0x9e01d80a90329 0x53c04e852f02a1 0x401380bf00fa 0x13c00c8157001a)) (q (w 0xfb41a18ac0804f 0x84103825705ee 0x2c406381a30af6 0x14c01a81ab05fe) (w 0x57c01e804f0002 0x640ab800d004e 0x23f43728024801b 0x360278103001a)))) (q (q (q (w 0x5c00683df00f9 0x290c013815f009e 0x10ac13080010856 0x3600080850002) (w 0x3600680170471 0xa40064017803a 0x331403e4017802e 0xae405a81a302be)) (q (w 0x4d40a185430856 0x4ec00ec1bd009e 0x5c00680010012 0x168c00a8c08802f) (w 0x7c0958129024e 0x1a7c2cf88c90472 0x13c00b800d0002 0x16400e8008802b))) (q (q (w 0x8c000800d002a 0x5d40e6831c8013 0x23401d8cff0246 0x57a006c04f00fa) (w 0x1f413b800d0856 0x4c413c81a901ee 0x3a400c8339093e 0x98402780090002)) (q (w 0x3a40d6400d801e 0x4c130806f00be 0x3c00680090002 0x2619383fa8003) (w 0x29bc2d2812f1a0d 0x3e6448000801b 0x4e15f83210619 0x22cc3c380690325))))))) (q (q (q (q (q (q (w 0x10bc3f687cb1146 0x2342e384c90856 0x400785a50bee 0x34a200ac0011a52) (w 0x127c0008015005a 0xf3c0054015801e 0x1cc40c788a28017 0x179422081f30d4e)) (q (w 0x1b941858a2b14a2 0xa041ce8a0d100e 0x171c409858303f6 0x18c200bc3270bf6) (w 0x1d4c16a862f0016 0x28c2005c3270dca 0x88427f866b06f2 0x5ec00981250716))) (q (q (w 0x6c07a88a302f2 0x23f419380170012 0x237c2fd800b02a6 0x42e38813117e) (w 0x10bc3c340098b96 0x2400cc0690027 0x171c46e8d3d0422 0x127c0a580150002)) (q (w 0x2e7c0008d63001e 0x760008d290002 0x172200fc5c70001 0x1902010c42b085e) (w 0x1ccc1dc81f314e2 0x260c48088150f56 0x22fc409830f063e 0x1a5c3a3857d0422)))) (q (q (q (w 0x640bd86990cea 0xc1450640238002 0x10bc140803f0046 0x20a011c0010032) (w 0xa741b38289046a 0x19dc18982bb1306 0x5ec34c869b0cea 0x10bc3c38023007e)) (q (w 0x7c46f8d3d0032 0x52c2c180150002 0x127c007801d1606 0x469480011ac6) (w 0xe2a00ac001173e 0x3c00ec01f1c5e 0x1bf41df4015802a 0x271c40a815b106e))) (q (q (w 0x1a644c188a31402 0x292c3fd80cd089a 0x22fc40980ed075e 0x10bc00086290fda) (w 0x237c0fd81f7050e 0x253414440238002 0x8c0008a490032 0x4a011c00f0fda)) (q (w 0x3c0118001053a 0x8c11a81668047 0x16940674023802a 0x8e00780150046) (w 0x1b9435d80170511 0x8200bc327073a 0x43f680690a42 0xc9c1ce86ed1326))))) (q (q (q (q (w 0x12c04080968043 0x5c0ee80c30192 0x84004817b100e 0x41ce86e511fa) (w 0x1fb44098583001e 0x237c01188dd064e 0xa6c1418008802f 0x1fb40078001002e)) (q (w 0x94a004c02311ba 0x29bc29a8ddd0876 0x127c00080090076 0x171c007801503d2) (w 0x34a40008b9f0002 0x4644801d0002 0x129c12289fa8013 0x15c1c588a30f86))) (q (q (w 0x1c451f873512fe 0x22fc409810f0002 0x1b9434b89f511be 0x125400988fd0e42) (w 0x2408781790036 0x2c10d839c8027 0x23742fd83270c5e 0x244c37280130c3a)) (q (w 0x172c0bc869911fa 0x43c46f88bf1026 0x171c00080190012 0x2e7c0008d630002) (w 0x2e0008c890002 0x197432c848101d9 0x127c53785a5015e 0x240008c890027)))) (q (q (q (w 0x260008d290016 0x2e0198dbd0a7d 0x2200ac61f0011 0x5401540178c4a) (w 0x58400780010b8e 0x574004c009002e 0x42e081a4802b 0x2200ac0150012)) (q (w 0x5200bc01508ae 0x5c21a80090e22 0x560eb81488013 0x52416e81ed0321) (w 0x4e400a4017823a 0x2437880158012 0x11ea00cc0011a52 0xa744d540038006))) (q (q (w 0x3f46bd878716b6 0x237c27f804d15fa 0x228c40988b30006 0x3c00480150a42) (w 0x6c00085c50b8e 0xe0008d290032 0x187c29082cb1165 0x34a400180010b8e)) (q (w 0x3643d540038002 0x5c04388a31166 0x35c00d842f0396 0x31d40b081850172) (w 0xc00280070312 0x42e3800f0012 0x292c36f88de8007 0x1224312801310aa)))))) (q (q (q (q (q (w 0x16004806b0f96 0x14448858f13f5 0x228c45987cb0a02 0xc0358059021e) (w 0x3c00480010b8e 0x102001c0011a52 0x1ac51b83dd1986 0xe00480030632)) (q (w 0xc002c0bb0001 0x1e69480008007 0x3542004c00300e9 0x10e412940138b8e) (w 0x874138800d142e 0xc00085a50c56 0x1f9c02d87f4801b 0xc11c40158fba))) (q (q (w 0xa0c14389be802f 0x21543d580bd0d9a 0x5c23680010b8e 0x200cc0030672) (w 0x6600c801d9ac6 0x4e00c80130001 0x34fc3c7829d137d 0x264c04c8c948033)) (q (w 0x179c37286ed02a6 0x6600d80c10032 0x643d9805b0f4d 0x1d4217800d0036) (w 0xce400b80130002 0x360008c890006 0x1dec2158b7d109d 0x32942b88859085e)))) (q (q (q (w 0x1e7442a885d00ea 0x5c2368001001a 0x469480030672 0x6602c8520801b) (w 0x345a010c9770001 0xf342ff86ef1782 0x1f0c14f8b890e56 0x237c45184ff123a)) (q (w 0xe2c25780011026 0x3c2e580010b8e 0x4c00480190036 0x5c236800d0042) (w 0x416480030672 0xc19c8001173e 0xf72006c0011a52 0x34002831900d6))) (q (q (w 0x1c8400540058026 0x148404a805711fa 0x353c60b400b819a 0x4066800b13b6) (w 0x74004801b0992 0x45cf8017001e 0x30aa005c0030672 0x54c4c98d4308aa)) (q (w 0xc9c2f386e50dda 0xc01887bc801b 0x37745b5865c8027 0x5642808b4106ce) (w 0x213442785a50026 0x4e00b800913aa 0x4c14e842f0ef5 0x2400d8977001a))))) (q (q (q (q (w 0x3c00b800b0002 0x54004801a801b 0x360078017001a 0x1cac03682870021) (w 0xc9c25487c30d9a 0x237445988a311be 0xc00080cd003e 0x4004801b173e)) (q (w 0x7400b800d0016 0x3222005c0030672 0x3600180010092 0x3c24c842d08b9) (w 0x34004801b019a 0x2e7c00580050002 0xce40008d630002 0x26c0b7800b8006))) (q (q (w 0x1c002800b0446 0x140d98172800f 0x36217800e8017 0x4600183f314f9) (w 0x1bb44c985c71929 0x2dac6ee83671882 0x3400084c90022 0xc03a82390016)) (q (w 0x46948007001e 0x228c25486f28017 0x237445988df0f0e 0x6c00c85c710aa) (w 0xc00082390012 0x34a4005800d000e 0x400681050002 0x424d80048003)))) (q (w 0x1ac1c84009800e 0x78c0f2809300fa 0x257c0cc805103ae 0x6ec20280030012) (w 0xce400280070002 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h95 h96 h97 h103 h104 h115 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3985,(R u1 Z9 1),(R u1 Z9 1)⟩,Z940,(R u34 Z1922 34),Z2989⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1136 55),(R u98 Z2160 98),Z3384⟩,⟨Z597,Z1337,Z2333,Z3670⟩,⟨(R (R Z772 u71 71) u111 111),Z1533,(R Z2697 u115 115),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z997 82),(R u104 (R u103 Z2040 103) 104),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z452 65),Z4126,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1196 32),Z2223,Z3488⟩,⟨Z631,(R u32 Z1395 32),Z2363,Z3758⟩,⟨Z788,(R u34 (R u1 Z1663 1) 34),Z2753,Z3926⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4031,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1051,Z2064,(R Z3123 u128 128)⟩,⟨⟨Z522,(R Z4142 u115 115),Z522,Z522⟩,Z1247,Z2256,Z3553⟩,⟨Z657,(R Z1442 u96 96),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3823⟩,⟨Z816,(R u103 Z1777 103),(R u63 (R u55 Z2815 55) 63),Z3947⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨⟨Z550,Z4158,Z550,Z550⟩,Z1288,(R Z2298 u47 47),Z3602⟩,⟨Z695,(R (R Z1497 u95 95) u125 125),Z2597,Z3868⟩,⟨(R u82 Z901 82),(R u104 (R u98 Z1838 98) 104),Z2922,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,(R u104 (R u98 Z1932 98) 104),Z2998⟩,⟨⟨(R u1 Z420 1),Z4114,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1150 u31 31),Z2170,Z3417⟩,⟨Z615,Z1349,Z2341,Z3718⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1545,Z2706,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R u104 (R u103 Z2044 103) 104),Z3071⟩,⟨⟨(R Z484 u2 2),Z4130,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u32 Z1202 32),Z2229,Z3495⟩,⟨Z637,Z1403,Z2368,Z3763⟩,⟨Z792,(R u34 Z1719 34),Z2783,Z3933⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,Z2089,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,Z1262,Z2261,Z3572⟩,⟨Z663,Z1452,Z2511,Z3837⟩,⟨(R Z828 u96 96),Z1799,(R u55 (R Z2829 u39 39) 55),Z3954⟩⟩,⟨⟨⟨Z308,Z4057,Z308,Z308⟩,(R u18 Z1095 18),(R u34 Z2125 34),Z3321⟩,⟨⟨Z557,Z4162,Z557,Z557⟩,(R u18 Z1302 18),Z2307,Z3616⟩,⟨Z713,(R u32 Z1501 32),(R u55 Z2606 55),Z3876⟩,⟨(R u82 Z907 82),(R Z1875 u39 39),(R (R Z2938 u59 59) u61 61),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,(R u104 (R u98 Z1942 98) 104),Z3007⟩,⟨⟨(R u65 Z434 65),(R Z4118 u115 115),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3456⟩,⟨Z619,(R (R Z1366 u31 31) u59 59),Z2345,Z3730⟩,⟨(R u32 Z780 32),(R Z1552 u96 96),Z2733,Z3917⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4023,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1011 82),(R u104 Z2051 104),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,Z1214,Z2235,Z3510⟩,⟨Z647,(R u32 Z1413 32),Z2374,Z3773⟩,⟨(R u32 Z797 32),(R u98 Z1737 98),Z2793,Z3937⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1070,Z2096,Z3221⟩,⟨⟨Z539,Z4150,Z539,Z539⟩,Z1273,Z2267,Z3579⟩,⟨Z667,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),(R u55 Z2866 55),Z3958⟩⟩,⟨⟨⟨Z353,Z4061,Z353,Z353⟩,(R u82 Z1113 82),(R u34 Z2137 34),Z3327⟩,⟨⟨Z562,Z4166,Z562,Z562⟩,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨Z722,Z1510,Z2652,Z3895⟩,⟨(R u82 Z914 82),(R u103 Z1892 103),Z2946,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),(R u98 Z1950 98),Z3017⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1184 32),Z2211,Z3463⟩,⟨Z625,(R u123 Z1382 123),Z2358,Z3739⟩,⟨Z784,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z3921⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,Z1038,(R u104 Z2055 104),(R u123 Z3101 123)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R Z1234 u96 96),Z2250,Z3525⟩,⟨Z652,Z1428,Z2435,Z3813⟩,⟨Z808,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2804,Z3942⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4046,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1081 18),Z2103,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z544,(R Z4154 u115 115),Z544,Z544⟩,Z1282,Z2273,Z3591⟩,⟨Z671,Z1490,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),(R u104 Z2904 104),Z3962⟩⟩,⟨⟨⟨(R u104 Z395 104),Z4081,(R u104 Z395 104),(R u104 Z395 104)⟩,(R u82 Z1121 82),(R u98 Z2152 98),Z3337⟩,⟨Z575,(R u82 Z1328 82),Z2329,Z3639⟩,⟨(R (R Z748 u31 31) u47 47),(R u32 Z1515 32),Z2670,Z3900⟩,⟨Z926,(R Z1903 u97 97),Z2965,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,(R u34 Z1923 34),Z2991⟩,⟨⟨(R u1 Z414 1),Z4095,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 Z1139 55),(R u98 Z2161 98),Z3385⟩,⟨Z612,Z1341,Z2335,Z3671⟩,⟨(R (R Z773 u95 95) u111 111),Z1534,Z2700,Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z998 82),(R u104 (R u103 Z2041 103) 104),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z455,(R Z4127 u115 115),Z455,Z455⟩,(R u32 Z1197 32),Z2224,Z3489⟩,⟨Z632,(R u32 Z1399 32),Z2364,Z3759⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1666 1) 34),Z2776,Z3929⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1052,Z2070,Z3177⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,Z1248,Z2257,Z3559⟩,⟨Z658,(R Z1443 u96 96),(R u104 Z2476 104),Z3830⟩,⟨Z818,(R u103 Z1779 103),(R u63 (R u55 Z2817 55) 63),Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4054,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R Z2115 u97 97),Z3317⟩,⟨⟨Z551,Z4159,Z551,Z551⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨Z700,(R Z1498 u125 125),Z2598,Z3873⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z965 u115 115),(R u98 Z1936 98),Z3001⟩,⟨⟨(R u1 Z421 1),Z4115,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1156,(R (R Z2191 u47 47) u59 59),Z3427⟩,⟨Z616,Z1355,Z2342,Z3719⟩,⟨Z777,Z1546,(R u55 Z2713 55),Z3914⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4017,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1008 82),(R u104 (R u103 Z2045 103) 104),Z3087⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,Z1205,Z2230,Z3496⟩,⟨Z638,Z1404,Z2369,Z3764⟩,⟨(R u32 Z793 32),(R u34 (R Z1729 u2 2) 34),Z2787,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4039,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,Z2091,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z530,Z4147,Z530,Z530⟩,Z1264,Z2262,Z3574⟩,⟨Z664,Z1453,(R (R Z2537 u97 97) u115 115),Z3840⟩,⟨(R Z829 u96 96),(R u34 Z1801 34),Z2859,(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z314,Z4058,Z314,Z314⟩,(R u82 Z1103 82),(R u34 Z2128 34),Z3323⟩,⟨⟨Z558,Z4163,Z558,Z558⟩,(R u18 Z1303 18),Z2309,Z3617⟩,⟨Z718,(R u32 Z1502 32),(R u55 Z2607 55),Z3878⟩,⟨(R u82 Z909 82),(R u103 Z1880 103),(R u123 Z2940 123),Z3974⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4005 u115 115),Z88,Z88⟩,(R u18 Z971 18),(R u104 (R u98 Z1943 98) 104),Z3010⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2200,Z3458⟩,⟨Z620,(R (R Z1367 u31 31) u59 59),Z2351,Z3733⟩,⟨Z781,(R u32 Z1617 32),Z2736,Z3918⟩⟩,⟨⟨⟨Z172,Z4024,Z172,Z172⟩,(R u82 Z1012 82),(R u104 Z2052 104),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z498,(R Z4135 u115 115),Z498,Z498⟩,Z1215,Z2240,Z3512⟩,⟨Z648,Z1418,Z2375,Z3774⟩,⟨Z804,(R u98 Z1739 98),Z2794,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4043,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,Z2097,Z3222⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,Z1274,Z2268,Z3582⟩,⟨Z668,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R u104 Z2897 104),Z3959⟩⟩,⟨⟨⟨(R Z377 u40 40),Z4062,(R Z377 u40 40),(R Z377 u40 40)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3328⟩,⟨⟨Z563,Z4167,Z563,Z563⟩,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨Z723,(R u32 Z1512 32),Z2655,Z3896⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1893 103),(R u123 Z2952 123),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),(R u104 (R u103 Z1985 103) 104),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4123,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1187 32),(R u123 Z2212 123),Z3464⟩,⟨Z627,(R u123 Z1387 123),Z2359,Z3741⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2749 u119 119),Z3922⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4028 u115 115),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1043,(R u104 Z2056 104),(R u123 Z3105 123)⟩,⟨⟨Z515,Z4139,Z515,Z515⟩,Z1235,Z2252,Z3536⟩,⟨Z653,Z1436,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3816⟩,⟨Z810,Z1746,Z2805,Z3943⟩⟩,⟨⟨⟨Z262,Z4047,Z262,Z262⟩,(R u18 Z1082 18),Z2109,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z545,(R Z4155 u115 115),Z545,Z545⟩,Z1283,Z2274,Z3593⟩,⟨Z674,(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3963⟩⟩,⟨⟨⟨(R u104 Z399 104),Z4083,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1129,(R u98 Z2154 98),Z3339⟩,⟨Z581,(R u82 Z1329 82),Z2330,Z3641⟩,⟨(R (R Z749 u31 31) u47 47),(R u32 Z1516 32),Z2690,Z3901⟩,⟨Z934,(R u34 Z1910 34),Z2966,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3991,(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,(R u34 Z1924 34),Z2992⟩,⟨⟨(R u1 Z415 1),Z4097,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u55 Z1145 55),(R u98 Z2163 98),Z3395⟩,⟨Z613,Z1343,Z2337,Z3697⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1535,(R u55 Z2701 55),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R u104 (R u103 Z2042 103) 104),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,(R u32 Z1199 32),Z2227,Z3491⟩,⟨Z633,(R u32 Z1400 32),Z2365,Z3760⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),Z2781,Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4033,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,Z2076,Z3196⟩,⟨⟨Z525,Z4144,Z525,Z525⟩,Z1259,Z2258,Z3560⟩,⟨Z659,(R Z1445 u96 96),(R (R Z2484 u111 111) u128 128),Z3833⟩,⟨Z821,(R u103 Z1790 103),(R u63 (R u55 Z2821 55) 63),Z3951⟩⟩,⟨⟨⟨Z302,Z4055,Z302,Z302⟩,(R u18 Z1093 18),(R Z2116 u97 97),Z3318⟩,⟨⟨Z555,Z4160,Z555,Z555⟩,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),(R u55 Z2600 55),Z3874⟩,⟨(R u82 Z903 82),Z1852,(R (R Z2934 u59 59) u61 61),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z966 u115 115),(R u98 Z1937 98),Z3003⟩,⟨⟨(R u1 Z423 1),Z4116,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨Z617,(R (R Z1363 u31 31) u59 59),Z2343,Z3722⟩,⟨Z778,(R Z1547 u96 96),(R u55 Z2716 55),Z3915⟩⟩,⟨⟨⟨Z147,Z4018,Z147,Z147⟩,(R u82 Z1009 82),(R u104 (R u103 Z2046 103) 104),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,Z1211,Z2232,Z3498⟩,⟨Z645,(R u32 Z1407 32),Z2370,Z3765⟩,⟨(R u32 Z794 32),(R u98 Z1735 98),Z2788,Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,Z2093,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,Z1267,Z2265,Z3575⟩,⟨Z665,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u97 97) u115 115),Z3841⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R u55 Z2860 55),Z3956⟩⟩,⟨⟨⟨Z317,(R Z4059 u115 115),Z317,Z317⟩,(R u82 Z1107 82),(R u34 Z2132 34),Z3324⟩,⟨⟨Z560,Z4164,Z560,Z560⟩,(R u18 Z1306 18),Z2311,Z3618⟩,⟨Z719,(R u32 Z1503 32),(R u55 Z2613 55),Z3879⟩,⟨(R u82 Z910 82),(R u103 Z1881 103),(R u123 Z2941 123),(R Z3975 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4006 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),(R u104 (R u98 Z1944 98) 104),Z3013⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u123 Z2204 123),Z3460⟩,⟨Z621,(R u123 Z1376 123),Z2355,Z3735⟩,⟨Z782,(R u32 (R Z1627 u31 31) 32),Z2745,Z3919⟩⟩,⟨⟨⟨Z175,Z4025,Z175,Z175⟩,Z1023,(R u104 Z2053 104),(R u123 Z3099 123)⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,Z1218,Z2242,Z3521⟩,⟨Z650,Z1423,Z2377,Z3794⟩,⟨Z805,(R u98 Z1740 98),Z2800,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4044 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1074,Z2100,Z3223⟩,⟨⟨Z542,Z4152,Z542,Z542⟩,Z1277,Z2269,Z3585⟩,⟨Z669,Z1478,(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1824 u40 40),Z2898,Z3960⟩⟩,⟨⟨⟨(R Z378 u40 40),Z4063,(R Z378 u40 40),(R Z378 u40 40)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3333⟩,⟨Z564,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3635⟩,⟨Z724,(R u32 Z1513 32),Z2656,Z3897⟩,⟨Z917,(R u103 Z1894 103),(R u123 Z2953 123),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z984 18),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1190 32),(R u123 Z2216 123),Z3465⟩,⟨Z628,(R Z1388 u95 95),Z2361,Z3745⟩,⟨Z786,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4029,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1046,(R u104 Z2057 104),(R u123 Z3106 123)⟩,⟨⟨Z518,Z4140,Z518,Z518⟩,Z1236,Z2253,Z3540⟩,⟨Z654,Z1440,(R (R Z2458 u47 47) u64 64),Z3817⟩,⟨Z812,Z1766,(R u63 (R u55 Z2808 55) 63),Z3944⟩⟩,⟨⟨⟨Z275,Z4048,Z275,Z275⟩,(R u18 Z1083 18),(R Z2111 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z546,(R Z4156 u115 115),Z546,Z546⟩,Z1285,Z2276,Z3595⟩,⟨Z690,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u18 Z890 18),(R u104 (R u98 Z1836 98) 104),Z2912,Z3964⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4085,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u55 Z1133 55),(R u98 Z2157 98),Z3341⟩,⟨Z588,(R u82 Z1331 82),Z2331,Z3651⟩,⟨Z751,Z1525,Z2691,Z3904⟩,⟨Z935,(R u34 Z1911 34),Z2977,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R Z1929 u40 40),Z2997⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1148 55),Z2166,Z3412⟩,⟨Z614,Z1344,Z2339,Z3716⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1536,(R u55 Z2704 55),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R u104 (R u103 Z2043 103) 104),(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨(R Z483 u2 2),Z4129,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1200 32),Z2228,Z3493⟩,⟨Z634,(R u32 Z1401 32),Z2367,Z3762⟩,⟨(R u32 Z791 32),(R u34 (R u1 Z1669 1) 34),Z2782,Z3931⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,Z2086,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z528,Z4145,Z528,Z528⟩,Z1260,Z2259,Z3561⟩,⟨Z660,Z1447,Z2499,Z3835⟩,⟨(R Z827 u96 96),(R (R Z1796 u97 97) u115 115),(R u63 (R u55 Z2824 55) 63),Z3952⟩⟩,⟨⟨⟨Z305,Z4056,Z305,Z305⟩,(R u18 Z1094 18),Z2117,Z3319⟩,⟨⟨Z556,Z4161,Z556,Z556⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨Z707,Z1500,(R u55 Z2601 55),Z3875⟩,⟨(R u82 Z906 82),Z1872,(R (R Z2935 u59 59) u61 61),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z967 u115 115),(R u98 Z1938 98),Z3004⟩,⟨⟨(R u1 Z426 1),Z4117,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1178 u71 71) u119 119),(R (R Z2195 u47 47) u59 59),Z3452⟩,⟨Z618,(R (R Z1364 u31 31) u59 59),Z2344,Z3724⟩,⟨Z779,(R Z1548 u96 96),Z2732,Z3916⟩⟩,⟨⟨⟨Z160,Z4020,Z160,Z160⟩,(R u82 Z1010 82),(R u104 (R u103 Z2047 103) 104),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z492,Z4133,Z492,Z492⟩,Z1212,Z2233,Z3505⟩,⟨Z646,(R u32 Z1412 32),Z2371,Z3767⟩,⟨(R u32 Z796 32),(R u98 Z1736 98),Z2789,Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4041,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,Z2094,Z3220⟩,⟨⟨Z533,Z4149,Z533,Z533⟩,Z1268,Z2266,Z3578⟩,⟨Z666,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R u55 Z2863 55),Z3957⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4060,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3325⟩,⟨⟨Z561,Z4165,Z561,Z561⟩,(R u82 Z1316 82),Z2320,Z3619⟩,⟨Z720,(R u32 Z1504 32),Z2647,Z3881⟩,⟨(R u82 Z912 82),Z1886,(R u123 Z2942 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4007,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),(R u98 Z1948 98),Z3015⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u123 Z2210 123),Z3462⟩,⟨Z622,Z1381,Z2356,Z3737⟩,⟨(R u32 Z783 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z3920⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,Z1032,(R u104 Z2054 104),(R u123 Z3100 123)⟩,⟨⟨(R Z510 u66 66),Z4137,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1229 u96 96),Z2247,Z3524⟩,⟨Z651,Z1424,Z2381,Z3800⟩,⟨Z807,(R u98 Z1742 98),Z2802,Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4045,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),Z2102,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z543,(R Z4153 u115 115),Z543,Z543⟩,Z1280,Z2270,Z3589⟩,⟨Z670,Z1481,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 (R u98 Z1826 98) 104),(R u104 Z2901 104),Z3961⟩⟩,⟨⟨⟨Z391,Z4064,Z391,Z391⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3335⟩,⟨Z565,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3637⟩,⟨(R (R Z747 u31 31) u47 47),(R u32 Z1514 32),Z2667,Z3899⟩,⟨Z922,Z1898,(R Z2963 u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4011,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,(R u104 (R u103 Z2039 103) 104),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1191 32),(R Z2218 u111 111),Z3467⟩,⟨Z630,Z1394,Z2362,Z3756⟩,⟨(R u32 Z787 32),(R (R u32 Z1632 32) u64 64),(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,Z1048,(R u104 Z2063 104),Z3111⟩,⟨⟨Z519,(R Z4141 u115 115),Z519,Z519⟩,Z1239,Z2254,Z3546⟩,⟨Z656,(R Z1441 u96 96),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3820⟩,⟨Z814,(R Z1769 u39 39),(R u63 (R u55 Z2811 55) 63),Z3945⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,(R u18 Z1087 18),(R Z2112 u97 97),(R Z3228 u125 125)⟩,⟨⟨Z547,(R Z4157 u115 115),Z547,Z547⟩,Z1286,(R (R Z2297 u47 47) u61 61),Z3596⟩,⟨Z694,(R (R Z1496 u95 95) u125 125),(R u55 Z2595 55),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 (R u98 Z1837 98) 104),Z2921,Z3965⟩⟩,⟨⟨⟨Z406,(R Z4091 u115 115),Z406,Z406⟩,Z1135,(R u98 Z2158 98),Z3352⟩,⟨Z590,(R u82 Z1332 82),Z2332,Z3654⟩,⟨(R (R Z771 u71 71) u95 95),Z1532,(R Z2696 u115 115),Z3907⟩,⟨Z937,(R u34 Z1912 34),Z2978,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
