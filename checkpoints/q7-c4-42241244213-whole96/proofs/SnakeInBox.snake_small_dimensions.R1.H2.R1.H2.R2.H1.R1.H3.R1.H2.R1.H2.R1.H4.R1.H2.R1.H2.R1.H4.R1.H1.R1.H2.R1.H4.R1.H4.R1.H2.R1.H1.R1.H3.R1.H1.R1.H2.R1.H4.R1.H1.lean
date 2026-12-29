import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318457376912) (lf 6241820701) (lf 1982578)) (node (lf 12013756563) (lf 33539064487963) (lf 1666395090623021106) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 3506491) (lf 8117414157133615939724)) (node (lf 11342766217) (lf 133605092925651) (lf 86871082516496) (lf 11342766217))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 1585318752055656480) (lf 110511187435657)) (node (lf 47830836371463) (lf 4094124061) (lf 206715971502168) (lf 47830836371463)) (node (lf 2214846481) (lf 120410416439435) (lf 3342667) (lf 2214846481)) (node (lf 102815948431499) (lf 14832804051) (lf 86871887822876) (lf 102815948431499))) (node (node (lf 2080514059) (lf 16443187381) (lf 127558852821158) (lf 2080514059)) (node (lf 32437673615371) (lf 1441185969646010400) (lf 3350935) (lf 32437673615371)) (node (lf 1417385) (lf 15906480331) (lf 3490145) (lf 1417385)) (node (lf 7315365933) (lf 14430126278) (lf 128653464518686) (lf 7315365933))) (node (node (lf 82209907429036952849055752) (lf 3825655849) (lf 130307900137643) (lf 82209907429036952849055752)) (node (lf 120409073901723) (lf 127008023060679) (lf 3178789) (lf 120409073901723)) (node (lf 100617059360903) (lf 5436465225) (lf 3252619) (lf 100617059360903)) (node (lf 96768768688294) (lf 1794139) (lf 128655075131446) (lf 96768768688294)))) (node (node (node (lf 9799024774) (lf 63225878454323) (lf 14832853149) (lf 9799024774)) (node (lf 86321931657363) (lf 11584834533905444192282) (lf 133605898215603) (lf 86321931657363)) (node (lf 2214846487) (lf 1663051) (lf 3440961) (lf 2214846487)) (node (lf 15637815465) (lf 133605361377491) (lf 126453501706256) (lf 15637815465))) (node (node (lf 352267) (lf 1089973376486105234) (lf 63229100089443) (lf 352267)) (node (lf 119309428072601) (lf 4094009373) (lf 2007261) (lf 119309428072601)) (node (lf 2214830097) (lf 1053955576194228362) (lf 3342675) (lf 2214830097)) (node (lf 129204361715851) (lf 16443449557) (lf 113260167282716) (lf 129204361715851))) (node (node (lf 3154370571) (lf 11437260579666835947558) (lf 1908841) (lf 3154370571)) (node (lf 87421711769739) (lf 178126521466952) (lf 3547567) (lf 87421711769739)) (node (lf 1368103) (lf 15906480269) (lf 3424615) (lf 1368103)) (node (lf 15906218155) (lf 729175) (lf 102266258800686) (lf 15906218155))) (node (node (lf 792721505079361672) (lf 3825655833) (lf 129758144315562) (lf 792721505079361672)) (node (lf 8043492070650799079562) (lf 118211393151111) (lf 3326245) (lf 8043492070650799079562)) (node (lf 819750800968704134) (lf 114912858316945) (lf 3473785) (lf 819750800968704134)) (node (lf 11745444006) (lf 12765570287955624935450) (lf 119859250413626) (lf 11745444006)))) (node (node (node (lf 581639) (lf 11289920815357093109778) (lf 778327) (lf 581639)) (node (lf 17044108140563) (lf 102816351084699) (lf 1099011914909499570) (lf 17044108140563)) (node (lf 10738720922) (lf 12175256455500821782538) (lf 3178821) (lf 10738720922)) (node (lf 58827026571307) (lf 981902380739747986) (lf 85772107743256) (lf 58827026571307))) (node (node (lf 13624254603) (lf 3825639445) (lf 16242229475) (lf 13624254603)) (node (lf 972878684850651272) (lf 12685058205) (lf 778303) (lf 972878684850651272)) (node (lf 88521357631641) (lf 6241755211) (lf 3359067) (lf 88521357631641)) (node (lf 1053944578930204810) (lf 48934106587159) (lf 1277980) (lf 1053944578930204810))) (node (node (lf 5301854215) (lf 101717107957927) (lf 15638003880) (lf 5301854215)) (node (lf 120407060603027) (lf 14228750536) (lf 3277079) (lf 120407060603027)) (node (lf 56628003266567) (lf 12322848423588720623686) (lf 3457387) (lf 56628003266567)) (node (lf 12684992653) (lf 5973385241) (lf 126455514972206) (lf 12684992653))) (node (node (lf 936845490254913672) (lf 466985) (lf 15906726093) (lf 936845490254913672)) (node (lf 8043618172539877081226) (lf 1035945575462789254) (lf 3309867) (lf 8043618172539877081226)) (node (lf 3288670247) (lf 1728595) (lf 3359103) (lf 3288670247)) (node (lf 3288719377) (lf 120960977617098) (lf 133053390143546) (lf 3288719377)))) (node (node (node (lf 108862792335495) (lf 133603213615283) (lf 6376087631) (lf 108862792335495)) (node (lf 47832447000599) (lf 102816283967642) (lf 1675403390463148084) (lf 47832447000599)) (node (lf 18144022470681) (lf 129207314784459) (lf 3162439) (lf 18144022470681)) (node (lf 10994520702001000833034) (lf 5973385299) (lf 102264782405656) (lf 10994520702001000833034))) (node (node (lf 86321394720907) (lf 12685058227) (lf 1612345848116297766) (lf 86321394720907)) (node (lf 50029859676187) (lf 516143) (lf 3227907) (lf 50029859676187)) (node (lf 88521290514584) (lf 7315529805) (lf 3244381) (lf 88521290514584)) (node (lf 7315234859) (lf 12617996332616565440534) (lf 113260301500446) (lf 7315234859))) (node (node (lf 9961593105863934033926) (lf 12349530278) (lf 1630362445917274154) (lf 9961593105863934033926)) (node (lf 102815008776339) (lf 12027736546106405347334) (lf 3359007) (lf 102815008776339)) (node (lf 96218610196615) (lf 13960339654) (lf 3482023) (lf 96218610196615)) (node (lf 3288719399) (lf 119311441764505) (lf 102266795671606) (lf 3288719399))) (node (node (lf 3422773267) (lf 101717040857256) (lf 64329148555347) (lf 3422773267)) (node (lf 85837127663781805736280076) (lf 7047094345) (lf 3424567) (lf 85837127663781805736280076)) (node (lf 3825541129) (lf 63227757748243) (lf 3473791) (lf 3825541129)) (node (lf 97318524526737) (lf 1810525) (lf 1753174) (lf 97318524526737))))) (node (node (node (node (lf 1138823) (lf 97318323159184) (lf 12839352759550854397980) (lf 1138823)) (node (lf 14161240211) (lf 11584834534455804051498) (lf 134706483716307) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 3522875) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 118211795902611) (lf 95667175669776) (lf 15637749927))) (node (node (lf 900812294115631238) (lf 133603213598867) (lf 1585318752055590944) (lf 900812294115631238)) (node (lf 47832447049751) (lf 33539064504349) (lf 206715971371064) (lf 47832447049751)) (node (lf 2214846481) (lf 129206509461643) (lf 3490127) (lf 2214846481)) (node (lf 129205167038635) (lf 16443416787) (lf 95667980976156) (lf 129205167038635))) (node (node (lf 3154370577) (lf 12685058197) (lf 1044962122311188646) (lf 3154370577)) (node (lf 50029859659787) (lf 1441185969645944864) (lf 3449251) (lf 50029859659787)) (node (lf 1482921) (lf 13758980237) (lf 3514795) (lf 1482921)) (node (lf 11879686315) (lf 1777753) (lf 1294366) (lf 11879686315))) (node (node (lf 114910844559501) (lf 3825655833) (lf 129207851638955) (lf 114910844559501)) (node (lf 120409073868947) (lf 118210990497927) (lf 3195173) (lf 120409073868947)) (node (lf 127005875364007) (lf 5436465169) (lf 3375481) (lf 127005875364007)) (node (lf 96768768688294) (lf 51133398212635) (lf 1490998) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 14832803997) (lf 1105927)) (node (lf 99516339658901) (lf 103916399648939) (lf 134156727894226) (lf 99516339658901)) (node (lf 2080595991) (lf 50033081294923) (lf 3506497) (lf 2080595991)) (node (lf 15637881001) (lf 120410953375891) (lf 128652524994576) (lf 15637881001))) (node (node (lf 614411) (lf 4094074931) (lf 194620672491619) (lf 614411)) (node (lf 119309428007049) (lf 12685107381) (lf 2007229) (lf 119309428007049)) (node (lf 270365) (lf 1053962173263995018) (lf 3359063) (lf 270365)) (node (lf 129205167022219) (lf 14564368533) (lf 117658213859356) (lf 129205167022219))) (node (node (lf 5301854219) (lf 11437260579666835947542) (lf 7047274569) (lf 5301854219)) (node (lf 102815008792731) (lf 1679561) (lf 3383707) (lf 102815008792731)) (node (lf 56628003282983) (lf 1695823) (lf 3457383) (lf 56628003282983)) (node (lf 12685025453) (lf 5973401625) (lf 113261375242286) (lf 12685025453))) (node (node (lf 936836693155217544) (lf 3825639449) (lf 129207784521898) (lf 936836693155217544)) (node (lf 8043618172539944263826) (lf 127007486173319) (lf 3162407) (lf 8043618172539944263826)) (node (lf 1035923583082487942) (lf 114912858284177) (lf 3187075) (lf 1035923583082487942)) (node (lf 1450033) (lf 12765570287405265141786) (lf 126456320278586) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 102816619602099) (lf 778319) (lf 2617434119)) (node (lf 17044108140551) (lf 103366643826858) (lf 133605831098546) (lf 17044108140551)) (node (lf 1310879) (lf 12175328513094859710474) (lf 3227973) (lf 1310879)) (node (lf 58827831894059) (lf 1089988771796639890) (lf 86871619387416) (lf 58827831894059))) (node (node (lf 11476885643) (lf 7852204085) (lf 16242262243) (lf 11476885643)) (node (lf 972878685320454280) (lf 12684992669) (lf 25636356158) (lf 972878685320454280)) (node (lf 88521357631633) (lf 7315497035) (lf 3391835) (lf 88521357631633)) (node (lf 1417261) (lf 12617996333166656897094) (lf 95668115193886) (lf 1417261))) (node (node (lf 5301985287) (lf 101167352135846) (lf 1925227) (lf 5301985287)) (node (lf 102814874558603) (lf 1630279) (lf 3424537) (lf 102814874558603)) (node (lf 10847144907794660253702) (lf 114363102478534) (lf 3309933) (lf 10847144907794660253702)) (node (lf 15906218125) (lf 729161) (lf 128654538260526) (lf 15906218125))) (node (node (lf 1204243) (lf 466969) (lf 15906726061) (lf 1204243)) (node (lf 1286173) (lf 5436416071) (lf 3522863) (lf 1286173)) (node (lf 3825541159) (lf 63227757764691) (lf 3383707) (lf 3825541159)) (node (lf 3288702993) (lf 120960977617050) (lf 119860592590926) (lf 3288702993)))) (node (node (node (lf 84122371432583) (lf 133602810945683) (lf 6376087583) (lf 84122371432583)) (node (lf 30238650327059) (lf 1548349) (lf 16443662549) (lf 30238650327059)) (node (lf 2214846493) (lf 120410282221707) (lf 3342663) (lf 2214846493)) (node (lf 10994736874783114616842) (lf 5973385237) (lf 117657945423896) (lf 10994736874783114616842))) (node (node (lf 95118293082253) (lf 12148170901) (lf 1612345298024710182) (lf 95118293082253)) (node (lf 50031738724379) (lf 516127) (lf 3260675) (lf 50031738724379)) (node (lf 88521290514576) (lf 5436448781) (lf 3318163) (lf 88521290514576)) (node (lf 4094042157) (lf 118761685926086) (lf 117658348077086) (lf 4094042157))) (node (node (lf 1187857) (lf 12282380454) (lf 1630361895557480490) (lf 1187857)) (node (lf 120407194820755) (lf 118211393167559) (lf 3440927) (lf 120407194820755)) (node (lf 127005338443943) (lf 13893189830) (lf 3391859) (lf 127005338443943)) (node (lf 11142112670088899674150) (lf 119311441666201) (lf 113261912113206) (lf 11142112670088899674150))) (node (node (lf 10403094675) (lf 101716906541208) (lf 64329148424243) (lf 10403094675)) (node (lf 121508719730837) (lf 14027399367) (lf 3522871) (lf 121508719730837)) (node (lf 7046897705) (lf 63228026183699) (lf 3506559) (lf 7046897705)) (node (lf 97318524493969) (lf 6241869909) (lf 1785946) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 14832853205) (lf 1204359)) (node (lf 14161436819) (lf 11584834534455804051482) (lf 134706483716275) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 3350935) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 133605361361107) (lf 117657408552976) (lf 12416589993))) (node (node (lf 1138699) (lf 837769598330101906) (lf 1585318751787155488) (lf 1138699)) (node (lf 84023517546404981246148614) (lf 33539064438813) (lf 206715166064696) (lf 84023517546404981246148614)) (node (lf 270367) (lf 129207314768011) (lf 3178833) (lf 270367)) (node (lf 102816082649227) (lf 14295916693) (lf 100066027552796) (lf 102816082649227))) (node (node (lf 5301854225) (lf 1499191) (lf 127558852591782) (lf 5301854225)) (node (lf 50031738740763) (lf 1441185969377509408) (lf 3482023) (lf 50031738740763)) (node (lf 1482925) (lf 14832771277) (lf 3539297) (lf 1482925)) (node (lf 12684992683) (lf 5973401685) (lf 133051511095326) (lf 12684992683))) (node (node (lf 114910844559497) (lf 466999) (lf 129758144512202) (lf 114910844559497)) (node (lf 120409073868939) (lf 127007083520135) (lf 3227941) (lf 120409073868939)) (node (lf 127005338427527) (lf 5436416017) (lf 3424633) (lf 127005338427527)) (node (lf 11812593834) (lf 12765570287955625001034) (lf 113262180548666) (lf 11812593834)))) (node (node (node (lf 188423) (lf 63225878470707) (lf 14832738461) (lf 188423)) (node (lf 117108525703317) (lf 103916399648923) (lf 134156727894194) (lf 117108525703317)) (node (lf 86441664369572614550798358) (lf 58829979639883) (lf 3522881) (lf 86441664369572614550798358)) (node (lf 15637749897) (lf 133605092909203) (lf 1179664) (lf 15637749897))) (node (node (lf 10403029131) (lf 7852171315) (lf 133606435250403) (lf 10403029131)) (node (lf 828750302635262088) (lf 12685107373) (lf 1941693) (lf 828750302635262088)) (node (lf 270361) (lf 1679437) (lf 3424599) (lf 270361)) (node (lf 837765199746654346) (lf 14832803989) (lf 126454307012636) (lf 837765199746654346))) (node (node (lf 5301985291) (lf 11437260579666835849238) (lf 7047274537) (lf 5301985291)) (node (lf 120407194837147) (lf 1745097) (lf 3244303) (lf 120407194837147)) (node (lf 56628540153895) (lf 5436465227) (lf 3211625) (lf 56628540153895)) (node (lf 11879686285) (lf 5973401625) (lf 117659421818926) (lf 11879686285))) (node (node (lf 936845489248239752) (lf 466997) (lf 1941613) (lf 936845489248239752)) (node (lf 8043618172539944263818) (lf 127008023044231) (lf 3309863) (lf 8043618172539944263818)) (node (lf 1035927981128999046) (lf 114912791199944) (lf 3219847) (lf 1035927981128999046)) (node (lf 3288719405) (lf 121510733439179) (lf 128655343566906) (lf 3288719405)))) (node (node (node (lf 4764917767) (lf 133602945179827) (lf 778271) (lf 4764917767)) (node (lf 30238650343447) (lf 103366643826842) (lf 2007157) (lf 30238650343447)) (node (lf 1302682) (lf 120410416455883) (lf 3293509) (lf 1302682)) (node (lf 58827026554891) (lf 1089990970819895442) (lf 95667712540696) (lf 58827026554891))) (node (node (lf 13624369291) (lf 7852236853) (lf 1892455) (lf 13624369291)) (node (lf 1269787) (lf 516155) (lf 3162371) (lf 1269787)) (node (lf 88521357598865) (lf 5167996941) (lf 3440987) (lf 88521357598865)) (node (lf 3288703019) (lf 12617996333166656897046) (lf 100066161770526) (lf 3288703019))) (node (node (lf 5301985311) (lf 101167352135846) (lf 58830516477995) (lf 5301985311)) (node (lf 120407060603019) (lf 56630687899719) (lf 3375389) (lf 120407060603019)) (node (lf 10847144912192706764806) (lf 114363102478534) (lf 3342701) (lf 10847144912192706764806)) (node (lf 1433647) (lf 5973286937) (lf 1425454) (lf 1433647))) (node (node (lf 3422740499) (lf 101717107974297) (lf 130307833036972) (lf 3422740499)) (node (lf 51131384569877) (lf 7047028807) (lf 3211569) (lf 51131384569877)) (node (lf 3825606697) (lf 63228026200147) (lf 3408255) (lf 3825606697)) (node (lf 3288670225) (lf 120960977551514) (lf 1687630) (lf 3288670225)))) (node (node (node (lf 92919001325703) (lf 102816619585683) (lf 6376054815) (lf 92919001325703)) (node (lf 47830836371475) (lf 4094124085) (lf 16443662517) (lf 47830836371475)) (node (lf 2214846489) (lf 129206375243915) (lf 3162443) (lf 2214846489)) (node (lf 102816082665643) (lf 7852499029) (lf 126454038577176) (lf 102816082665643))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 127008828350631) (lf 918828891648401546)) (node (lf 32437673615379) (lf 4228341791) (lf 3293443) (lf 32437673615379)) (node (lf 88521156264080) (lf 14027432139) (lf 3375457) (lf 88521156264080)) (node (lf 3288702989) (lf 14497276114) (lf 119857371365406) (lf 3288702989))) (node (node (lf 5436219409) (lf 1515577) (lf 130307900334283) (lf 5436219409)) (node (lf 102815008776331) (lf 127007486189767) (lf 3490079) (lf 102815008776331)) (node (lf 100616656707719) (lf 1712209) (lf 3424627) (lf 100616656707719)) (node (lf 97318524510375) (lf 119311374647496) (lf 117659958689846) (lf 97318524510375))) (node (node (lf 12013707411) (lf 1531963) (lf 1666395641519816786) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 3359035) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 12470512451469814947858) (lf 3539327) (lf 11879653543)) (node (lf 97318457409704) (lf 6241869901) (lf 1884262) (lf 97318457409704))))) (node (node (node (node (lf 1204363) (lf 32439284441139) (lf 14832853197) (lf 1204363)) (node (lf 945853788618653843) (lf 11584834534455803985946) (lf 134706483585203) (lf 945853788618653843)) (node (lf 1302559) (lf 15638012041) (lf 3375425) (lf 1302559)) (node (lf 11879653513) (lf 120410819158163) (lf 119856431841296) (lf 11879653513))) (node (node (lf 221195) (lf 1089971177462849682) (lf 1859683) (lf 221195)) (node (lf 84628054252200188107210772) (lf 4094074909) (lf 2007277) (lf 84628054252200188107210772)) (node (lf 2214830105) (lf 981897982156300426) (lf 3244369) (lf 2214830105)) (node (lf 129205167055019) (lf 14832836821) (lf 102265050841116) (lf 129205167055019))) (node (node (lf 5301985297) (lf 31339772796951) (lf 127008761233574) (lf 5301985297)) (node (lf 87421711769747) (lf 696393) (lf 3514795) (lf 87421711769747)) (node (lf 12081004712) (lf 15906513101) (lf 3342691) (lf 12081004712)) (node (lf 11611234445) (lf 5973401673) (lf 100067235512366) (lf 11611234445))) (node (node (lf 114910844690577) (lf 3825655849) (lf 129758144512170) (lf 114910844690577)) (node (lf 6862900449933387776138) (lf 127008023109831) (lf 3309861) (lf 6862900449933387776138)) (node (lf 127005875298439) (lf 12396576851988690042896) (lf 3449251) (lf 127005875298439)) (node (lf 11812593830) (lf 12765570287955625000986) (lf 117660227125306) (lf 11812593830)))) (node (node (node (lf 319495) (lf 11289920813158069854226) (lf 778331) (lf 319495)) (node (lf 954862087519248530) (lf 103916399583387) (lf 134156727763122) (lf 954862087519248530)) (node (lf 10738720922) (lf 50033081278475) (lf 3547567) (lf 10738720922)) (node (lf 1400875) (lf 133605361344659) (lf 133050571571216) (lf 1400875))) (node (node (lf 11476770955) (lf 4094107701) (lf 15705358563) (lf 11476770955)) (node (lf 972865490711117960) (lf 12685107357) (lf 134156258083004) (lf 972865490711117960)) (node (lf 270353) (lf 5436448843) (lf 3490135) (lf 270353)) (node (lf 1053937981860438154) (lf 1761367) (lf 128653330300956) (lf 1053937981860438154))) (node (node (lf 3154370567) (lf 11437260579116744491030) (lf 1621353597059530792) (lf 3154370567)) (node (lf 102814874558611) (lf 1745101) (lf 3490065) (lf 102814874558611)) (node (lf 56628540203047) (lf 5436465223) (lf 3391851) (lf 56628540203047)) (node (lf 15906250925) (lf 729173) (lf 119858445107246) (lf 15906250925))) (node (node (lf 936845490254913676) (lf 3825541145) (lf 200118431744044) (lf 936845490254913676)) (node (lf 8043618171440365453450) (lf 1035941177416278150) (lf 3162411) (lf 8043618171440365453450)) (node (lf 1384489) (lf 114912656949392) (lf 3416479) (lf 1384489)) (node (lf 3288719401) (lf 120410684874907) (lf 1523770) (lf 3288719401)))) (node (node (node (lf 13356032135) (lf 102816485367955) (lf 6376087639) (lf 13356032135)) (node (lf 47830836387863) (lf 103366643761306) (lf 7852679221) (lf 47830836387863)) (node (lf 1318945) (lf 129206509478091) (lf 3342661) (lf 1318945)) (node (lf 58827831861259) (lf 1744981) (lf 100065759117336) (lf 58827831861259))) (node (node (lf 13624500363) (lf 12416622771) (lf 1612345848116297798) (lf 13624500363)) (node (lf 32437673631771) (lf 516151) (lf 3187075) (lf 32437673631771)) (node (lf 88521223381137) (lf 6241787981) (lf 3490139) (lf 88521223381137)) (node (lf 4094009387) (lf 12617996333166656798742) (lf 102265185058846) (lf 4094009387))) (node (node (lf 9961448981879765155846) (lf 12349530290) (lf 1630362445917470762) (lf 9961448981879765155846)) (node (lf 120409073885339) (lf 56630687948871) (lf 3490077) (lf 120409073885339)) (node (lf 100617059377319) (lf 13960339658) (lf 3285391) (lf 100617059377319)) (node (lf 3288719403) (lf 729113) (lf 133052584837166) (lf 3288719403))) (node (node (lf 5570224147) (lf 101717107875993) (lf 1990771) (lf 5570224147)) (node (lf 85837127663781805736280084) (lf 5973352521) (lf 3309875) (lf 85837127663781805736280084)) (node (lf 7046832169) (lf 63228026216531) (lf 3441023) (lf 7046832169)) (node (lf 11215841098488869093392) (lf 120410617757850) (lf 119861129461846) (lf 11215841098488869093392)))) (node (node (node (lf 92919001391241) (lf 133603213631667) (lf 1585318752055656528) (lf 92919001391241)) (node (lf 30238650327047) (lf 4094124077) (lf 134706416484532) (lf 30238650327047)) (node (lf 2214846489) (lf 129207314800843) (lf 3244363) (lf 2214846489)) (node (lf 129204361732267) (lf 14564368595) (lf 1245208) (lf 129204361732267))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 127558852821190) (lf 918828892453707914)) (node (lf 50029859659795) (lf 4228309023) (lf 3326211) (lf 50029859659795)) (node (lf 160532187676712) (lf 14832738507) (lf 3440993) (lf 160532187676712)) (node (lf 7315267629) (lf 14497276102) (lf 126454441230366) (lf 7315267629))) (node (node (lf 44533509398541) (lf 3825655861) (lf 130307900334251) (lf 44533509398541)) (node (lf 120407194820747) (lf 113812943986823) (lf 3522847) (lf 120407194820747)) (node (lf 127005875314855) (lf 5436465229) (lf 3309941) (lf 127005875314855)) (node (lf 96768768688294) (lf 119311240331416) (lf 119858981978166) (lf 96768768688294))) (node (node (lf 14161191059) (lf 33539064487979) (lf 1666395641519685682) (lf 14161191059)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 3391803) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 120410953392339) (lf 85771570872336) (lf 12416524455)) (node (lf 97318457409680) (lf 6241869853) (lf 1917034) (lf 97318457409680))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb421ddc3890775 0xd6418b86038602 0xd741ab460586b6 0xd6c17d83568c0f) (w 0xb4416d83be8c13 0x18362b984d88c17 0x1672307c10d0a0e 0x15cc283459d87ae)) (q (w 0x184e1eb859e8c23 0xaec30ac0c50219 0x18661b483568c2f 0xef2286c4c90a19) (w 0xb4418b84650906 0xf0c24d84a705b6 0x18762b385648c37 0x186e1e1861b077d))) (q (q (w 0xd6230fc42d087d 0xf6c16846218606 0xae415b85c687b7 0x15942b3853e8c47) (w 0x494312c4a3084a 0x178c2e1840f04ca 0x105421246278bf6 0x18141df4629824a)) (q (w 0x183429e46058936 0x18b62b884b28c57 0xf7c1de462f8996 0x18ce31586288c63) (w 0x12cc29e85730ae1 0x13f231bc4250c6b 0xa1c29e84fd8ae6 0x103c15b82a1084a)))) (q (q (q (w 0x17ec2f185ef0b62 0x45408b8131016a 0xd5c1ae86270226 0x14ec2734627831e) (w 0xb2431cc13f0a2a 0x128c31785628c77 0x18c231fc2650c7b 0x129c23484950c4e)) (q (w 0xb4418b84a907e2 0x13142a5462785b6 0x15a42a5c43b098b 0x9942ea84a3029e) (w 0x189c0d385fd0bc6 0x11a417382d3092a 0xb4418b8465084e 0x5aa2b4c4a705b6))) (q (q (w 0x95c0bf8147033e 0x18cc086462784b6 0xb9c31385688c63 0xc5c253846905d2) (w 0x120c24282db05a2 0xb6c168831708ca 0x126c253861b0c0a 0x188421f42db893a)) (q (w 0x97412b456985ba 0x186e231835a8c0b 0x17e2310c31f07e1 0xb4c1ad42db85b6) (w 0x19060c184508c67 0xef2321c2e906b5 0xe241f846458786 0x192619e86028c8f))))) (q (q (q (q (w 0xcf41ac464b86b2 0xb6e16d85fe8c9b 0xda4327c36b05a1 0x194e11082568ca3) (w 0x45c09281130b81 0x132c15a862c8cab 0xd6c30482f08c5b 0xc8c232842d0caf)) (q (w 0x99431246598006 0x10442f1858d025e 0xd741b4825b0792 0xc5c2328357090a) (w 0x125416f801705a2 0xebc32c80090936 0x132426f4625894e 0xd6418b864e89bf))) (q (q (w 0x150c267464f86b6 0x196e0d381e8899f 0x87c12b465d82c2 0xd641ae86368cbf) (w 0x198609783c90822 0xc7c1f8848308c9 0x178a241c4a9094e 0xadc2ea85ef0cba)) (q (w 0x189433082b9056a 0x129c1d786590012 0x196610f82928953 0x189432784a90b19) (w 0x12a624d85ff05b6 0x18962fd83ff0b61 0x119418b856905a1 0x15a6253849b085a)))) (q (q (q (w 0x178c313c2210c4d 0x15a4002849d04ca 0x15ee2bd84b28c9f 0x185232ec4dd098e) (w 0x185620881250146 0x12ca330c2a10b61 0x158c26585710822 0x125432783c90946)) (q (w 0x88c06c82948c9f 0x16cc0d385b68cc7 0x198c31385d88ccb 0xaec15a82b70cca) (w 0x12ac2b4864f0572 0xb122b4c005093a 0x130c08b85098a12 0x7942b2811303d6))) (q (q (w 0x5fc12e816b0946 0x189e002825b04ae 0xf24313863f0bc5 0x17bc15a84950822) (w 0x1422313c4ab0526 0x15940f284c303d6 0x9740bf84a302d6 0x18542f1825b04ae)) (q (w 0x142609283c9056a 0x97413282570bc5 0x136426585630946 0x17ec2e183c90a12) (w 0xa4c31385ef000a 0x15a4233842d090a 0xb6c25584950952 0xb6e2ff8483094e)))))) (q (q (q (q (q (w 0x120e20784110bed 0x1722253c64b06b5 0x16aa254c2b9056a 0x17dc2cd83ff0262) (w 0x109421183c907ae 0x59422244cb822e 0x1426111800889b3 0x141a2b2c2650491)) (q (w 0x58c22044fd89fa 0x16ae15782948ad3 0x150230ac2770159 0x189e28585418a86) (w 0x13e2291c5430a45 0x15cc29844c38986 0xd4a298c53d09f3 0x15dc259463f85ce))) (q (q (w 0x101c18a83f48aef 0xf6e1ec83da8c97 0x3ae076800701d5 0x136c076c5670a59) (w 0x14aa327c3b70a5b 0x130c26d452b8ae6 0x13ce26484f28ae7 0xb42331c16304b5)) (q (w 0xf242ee4665880e 0x131e26384dc8ccf 0x13a226ec5110591 0x18e2260c13f0982) (w 0x7a2274c2c90462 0x18e60ce829304a2 0xa4a334c2b70b69 0xb0a335c2950066)))) (q (q (q (w 0x38408a466d8c4e 0x19c606c80088cdf 0x69c0f0467381ba 0x19de06e81148ceb) (w 0x43a33cc42d08cd 0x58c0f3467b81b6 0x14ce2b785328cfb 0x23a33fc2e706b1)) (q (w 0x3ee12183ad01f6 0x7a2121c32107e1 0x18442b843ad82c6 0x16ca2b8c4b30586) (w 0x23a2d9c2bb0572 0xe0c1de46118476 0x87412b438387b2 0x1a061e485cc87b3))) (q (q (w 0x1a0e16682cf06dd 0xb12342c2eb06b1 0x7ac0f3468783e2 0x15762b3855c8d13) (w 0x43a345c131021d 0x158c252468d818e 0x8dc11f82948d1f 0x1a4e0ce81e48d23)) (q (w 0x138434ac56b0969 0x65434bc13f0002 0x15bc2ad41918322 0x23e1d5808e8ab7) (w 0x12d625b84b50001 0x140a25bc1c30361 0xd423544c98992 0xc7c1ad45038066))))) (q (q (q (q (w 0x1a6e0d381e48d33 0xfc4332c4050cc9 0x1a7e1d4849e8d3b 0x1542350c0e307e5) (w 0x72c0f245518ab2 0x792351c1c50ab3 0x83414246a582fa 0x153e2b7854e8d4f)) (q (w 0x116a354c3a30725 0x132414146ab8852 0x1abe24a84a28d5b 0xfda28ec56b0a39) (w 0x7c42c646b1863e 0x1522359c5d503e3 0xb9c1ad45498ace 0x1ade00b83c08d6b))) (q (q (w 0xd5235cc3a705a1 0xcc0f246bb802e 0x1afe06d81148d7b 0xf02101c1450405) (w 0x81412d46c185d2 0x1b161e684a28d87 0x7fe100814103fd 0x5aa100c03506ad)) (q (w 0x1b2612b86c782fe 0x1a5428846cb84b6 0x1a5a288c2c90002 0x96a103c2070416) (w 0x87c14c420b843e 0x19b633684208d2b 0xefa366c3890779 0xc7c1a946cf87b6)))) (q (q (q (w 0xf0417e83bc86a7 0x43431584208da3 0xfdc19f83f28c57 0x107404b810c8da7) (w 0x1b5e10f84928dab 0x15d236cc6350841 0x12cc1f286db8a66 0xc2c187851087cb)) (q (w 0xfc401a83288617 0x121c24f451187e6 0x2dc0864487847a 0x4cc08942bd857a) (w 0x25c1e5864e8dbb 0xdfc19346df8daa 0xb9c1e046e185a2 0x1b9616d848e8dc7))) (q (q (w 0x12ca352c6a503d1 0x14c421045758aea 0x141429046e787ce 0x1ba60008313097e) (w 0x44a375c47108c9 0x32c08846ed826a 0x92a378c1330ddf 0x193c08646f38ae6)) (q (w 0x1bd615f80a30c9f 0x160a37bc3610849 0x197430b458386c6 0x57413b82588c2f) (w 0x145e28b82c88cbb 0x14ba2bcc5790965 0x13242be452f8a86 0x13ea37cc4b30512))))))) (q (q (q (q (q (q (w 0x92c2be84fb8a1e 0x4b436c450f8966 0x1bf600b82588df7 0x157a37fc0a30219) (w 0xb2424c85150a76 0x1c0e0c282588e03 0xb22382c15f0881 0xbac22345138a26)) (q (w 0x10fc32084468e0f 0x13fc2b785748c83 0xd5a2b7c28709ff 0xc5c1ab47098646) (w 0x1c3606282888e17 0x1c3e2d980e10951 0xb22388c0c507d1 0x150c29b42c98a2a))) (q (q (w 0x14de07283f68a2b 0xa12389c0a30495 0x1b6c1f344ff89fe 0x1f430846db8966) (w 0x159615b85648c23 0x132a37fc2bf0dfd 0x105436f44838906 0x18c620a86308997)) (q (w 0x236fc40f0dcd 0x12fc00044bd897a 0x12e625c8000897f 0x4fa000c4bb0001) (w 0x138c09f44bb89c2 0x138e272813e89c3 0x12ca09fc4e7027d 0x159c26944b38afa)))) (q (q (q (w 0x135e2a184d689a7 0x13aa272c56b0a31 0x15ac27744e78ad6 0x13862b684e089d7) (w 0x138a25cc5610971 0x158428944e38ac2 0x62ab800089df 0xb2225ec53b0979)) (q (w 0x141425f42c98a76 0x121e1d18486897f 0x1bfa282c34708e9 0x47c2654513883a) (w 0x132e15082c0823f 0x1466225844d0c75 0x6ba29dc0050d95 0x150e14c8295038a))) (q (q (w 0x141a2abc0070106 0x12f427b45618c5e 0x15ae0a482588acf 0x15b624683a30925) (w 0xb122bec0c90221 0x62c228463b8ac2 0x181610286048dcf 0x1bfe2bd84c70219)) (q (w 0xb0238ac37b0615 0x158416047178a1a 0x13842a6844e8ac3 0x37c06d8008889f) (w 0x12fc28d82d88a9b 0x14ee042853a8a37 0xf92336c12b0cd9 0x103416843e5861a))))) (q (q (q (q (w 0x13042aa440d8816 0x1c6609682c08aab 0xefa38dc27504ad 0x10b4232471d85da) (w 0x1c8617083be8e3f 0x8ce25282330931 0x126624d83810915 0x1232119c2330941)) (q (w 0x1c9610a8723893a 0xcc619b833106a1 0xfd2393c3410651 0x100a394c0d5064a) (w 0x1aa201c4ef0a72 0x189c21045398686 0x8f424f472b8582 0x96417286e68e5b))) (q (q (w 0xb960b384470882 0xbfe22382ff0881 0x19b2373c0d70529 0x8e4113466d8542) (w 0x1232397c299052e 0xa5a24ec49d0432 0x1cce0d5873181a6 0xe4a043c089010d)) (q (w 0x155a39ac3f50106 0x87c3354557810a 0x95610f82548cd7 0x108a39bc2ad028d) (w 0x4cc08846358c6a 0x10fc00b81688e73 0x8dc11441698882 0x59c39dc25b04b2)))) (q (q (q (w 0x19261cf86488e7b 0x180e1d383450c05 0xfca39ac73507e1 0xc64375473f81a2) (w 0xa5c04082268dd7 0x13ac0cc47418526 0x157423e41998976 0x87412d447d8aee)) (q (w 0x1d0e08b811289d7 0x1c523a2c01f0165 0x14c41f4437586ea 0x68c14945318842) (w 0xe3c2494715843e 0x1d2604a810c8e8f 0xa523a5c34505a1 0xec034474d843e))) (q (q (w 0x1d4611f87368e9f 0x10fa3a9c31f06ad 0xe7c310475585ce 0x1cd618a87348eaf) (w 0x13d23acc1c90359 0xc4a0fbc1f709c2 0x1cd2189c4dd0a3a 0x5416c44e1859e)) (q (w 0x1d5a00ac3b50766 0x121c25742d9874e 0x19fc181864089eb 0x10e228ec2e70eaa) (w 0x181a226c44d029a 0x11242224607863e 0x19fe1c683bc8893 0xf7218bc3170c31)))))) (q (q (q (q (q (w 0x120230cc2cb059e 0xbac1ad4735840a 0x1d5e0b387068eab 0x111239fc38f0e7d) (w 0xe523adc16705d6 0xb9c1df475d873e 0x10fc18286408ebf 0xd1e1a382d0887f)) (q (w 0xeca3b0c3770769 0x142414a476386ee 0xc140c484508ecb 0x1da605d83e68ecf) (w 0x19023b5c3cb0b99 0x5942174641885a 0x1d523b6c1a703ce 0xba41df476f863e))) (q (q (w 0xffc15785a48ee3 0x1dd606f81148ee7 0x6f419d839b09d1 0x5d607c80f702ea) (w 0x11aa0dec1a70531 0x63c0f2433b885a 0xe7c253439b850e 0x13a636082e9077e)) (q (w 0x1cae1eb82730e55 0x1dde05e80c1097d 0x1de60f681ef0975 0xb0219cc33908dd) (w 0x4fa135c29d04d6 0xa623bdc1ed03de 0xa5a11cc2970472 0xffc36f477d81ae)))) (q (q (q (w 0xea41cf848a8eff 0x5b40f44781885a 0x1e0e0d4816d8d4a 0x12de0f384b703d1) (w 0x1e161fa808307e1 0xc9a3c3c33d0655 0x1e2623584670682 0x15ea3c5c2230529)) (q (w 0x1ec082478d8576 0x204149407b8202 0x74401e478f852e 0xb4201ec0fd01fe) (w 0x4a42d0479185ba 0x78e0f581e28253 0xfca1aac2e906a9 0x138c28f47938cca))) (q (q (w 0x147e1d383f289c7 0xb423cac4150b85 0x1d741df451f8a3e 0xfd41d0874a8f2f) (w 0xd6c1ab82fb07ee 0xd6c3c383588e97 0x192632483be8f0f 0xf041de82fd05dd)) (q (w 0x124a3cdc38b0f33 0x8f4249479d8712 0x1a5a11ec3890916 0x89424941b7836e) (w 0x1cba112c389047a 0x1b4c28f472f834a 0xb140f581e48a3f 0x1e860b084b68f3f))))) (q (q (q (q (w 0x1e523d1c16304b1 0x103c2fd47a5822a 0x1b041cf83be8f4f 0x1d6423247a985d2) (w 0x8a412b475988d6 0x1cec0b5814302fe 0x1e542a687a68f57 0x5440a586968f2b)) (q (w 0x54627487948297 0x76a23fc55b08fd 0x834124479589e6 0x5460a887a48f4f) (w 0x1ad41ac86490dc5 0x104c2fa464985ce 0xb8428f415182a2 0xfd228fc3c1077a))) (q (q (w 0x14de29b83930742 0x17e21c9c3a10725 0x4520a8c1510822 0x1b0a208c2570102) (w 0xa4412d46c38292 0x11aa3d6c1e90f4b 0x16321a0c4670682 0xed2023c5f5008e)) (q (w 0x2dc2d847af8146 0x12ca3d8c5ef0b86 0xf2436f46ad8d5a 0x1ed634981468f67) (w 0x16ca334c2bb0cd1 0x16dc13b82750f6a 0x16da3dac669056a 0x16cc33482b50c72)))) (q (q (q (w 0x9d43da81470396 0x96a2d9c66904ee 0xaec2d945b782c2 0x18e606c81148b67) (w 0x44a334c08104b5 0x1ede1de87b58152 0x623dcc6a3052d 0x10b422047bb85d6)) (q (w 0x1efe08a85b28f7b 0x7823e0c23f0525 0x1aba0f0c18502fe 0xddc3d947c38c3a) (w 0x1f1615687408f67 0x12da1d0c3a10721 0x119a3e3c1e9033e 0x6743dc47c988e6))) (q (q (w 0x1f0611b87c08f73 0x17d23e5c2b70bc5 0xad42f747cd86c6 0x1a8c12882930f9f) (w 0x108a128c7cb03d2 0x13e429e86ed0b06 0x123a2c1c4b107ce 0x175c29f821f0f86)) (q (w 0x173434083770842 0x97425883710f6e 0x4ac38785cf07fe 0x12a406585a30f96) (w 0x1a8e15c87bf0b66 0xf0c34087710b95 0x4ac35186df0b06 0x32c00485a307fe)))))))) (q (q (q (q (q (q (q (w 0x12a42e780dd01b2 0x2d415c82510e1e 0x51a128c5b30f7e 0x51a2c1c27704ea) (w 0x1f2c13b827504a2 0x4ac34086de84a3 0x173c05a86a307fe 0xae406585a301c2)) (q (w 0x9dc1288147033a 0x16cc3df87cb04ea 0x1c3e0b081e68d47 0x51c0e186a30952) (w 0x9443e5827504ee 0x187435784908d47 0x1ecc217853f0be2 0xffc09581630842))) (q (q (w 0x97425887c70792 0x12a40cf85e7016a 0x1f2c13a8277028e 0x31c2d380830102) (w 0x1a8c00480db0bd2 0x1efc2d982510066 0x16cc3518671056a 0x12463df82510066)) (q (w 0x96c00b87b5077d 0xcc06c82910012 0x1edc1c480ee8be3 0x16dc08982290262) (w 0x1eda114c275000a 0x12a411480090106 0x94401984910be2 0x8a62d987bf0f96)))) (q (q (q (w 0x168c2ca83d70efd 0xc341a842518b9e 0x12461c6879886a3 0x12a635b80170f2d) (w 0x16ce00481610f59 0x1f3c08a80dd0f96 0xfdc36983288be3 0x1f3c31c85f08653)) (q (w 0x5fc3e0827a8be3 0x15a338c2290f9e 0xfa418784b9099a 0xdec210853d09f2) (w 0x172c2d1877f07fe 0xae425885cf0bae 0x2c1de86c10786 0x10a423585d280af))) (q (q (w 0xf9c29a855d0902 0x173c2eb85a307fe 0x1c7421882b90ba2 0xb3c1cf87a90dc2) (w 0x15c1b88395059a 0x32c004813d00b6 0x45c05a80dd01c2 0x41c2588113022a)) (q (w 0x8143e784eb0416 0x188c114867104b6 0x1adc12d40578be2 0x45406e82910012) (w 0xae4128405b8c72 0x32c08981170452 0xdc408a80b501c2 0x1f3c311805700b6))))) (q (q (q (q (w 0x23c05640578be2 0xaac149405b8166 0x2ce0ac81e6811f 0x1e22128c16503d1) (w 0x5940f342cf834e 0x13ae2ac8292861f 0x39a29ac2af0ef9 0xadc37d40e7806a)) (q (w 0x35c1f9455982a2 0x174e18284508ba3 0xc1618282fd0c3d 0x5040cf845102d1) (w 0x4b4131863a82d3 0x10a42a585788be3 0x187e18184508a97 0xf5e1e483d70b35))) (q (q (w 0x79a0efc18f03bd 0x4520c1c1890306 0xcac30446238ce6 0x4643a446398596) (w 0x19b615a866c8233 0x19c6092812f0b01 0x12fa351c031007d 0x1412357c5170092)) (q (w 0x106c3884505839e 0x1b8620e87ae8837 0x9aa388c4170ec1 0x10543c6426b856a) (w 0x1cf6002873c8e93 0x1d8a2f8c2b70be1 0x1c3974417882e 0xf9620c83e48e5f)))) (q (q (q (w 0x15c2395c12d0e55 0x72423a47618542 0x12e426680588ec7 0x1e260b0873a8efb) (w 0xfca3bfc3770efd 0xc7c3a5478d87f2 0x15fc1b185a88f2f 0x1ebe0a481e68b53)) (q (w 0xbc23d9c2ef077d 0x1ed63c382f18c72 0x11423dbc0370cad 0x10da17fc44105fe) (w 0xdc0d647bf88f2 0x220d6c46708ca 0x14c2232c25902c2 0x22c082446787fe))) (q (q (w 0x1f0e18f86088a63 0x195a3e7c16104a5 0x11923e8c0030646 0xc3422d44118822) (w 0x119e25884668fa7 0xef2258c05704ad 0x55c12947d58746 0x155c0d080e88faf)) (q (w 0x87c24782950526 0x1f6e10981468fb3 0x1e3c14b803501d1 0x1f7e04984be8fbb) (w 0x95a3f0c0d707e9 0x1ae23f1c15d0fb6 0x1ae61de83c105fa 0x79a3f2c18905fd)))))) (q (q (q (q (q (w 0xdc43c647e782ae 0x9640af87da8f1b 0xaac14a47e984ae 0x1fb60ce878e8fd7) (w 0x166e05180950b35 0x1fbe2ec81930bc1 0x17723d3c2b50f4d 0x166e2cd8597012e)) (q (w 0x162e2c580430b81 0x17122eec7950965 0xfca2c7c58f0086 0x1ae61c486d30d72) (w 0xbee17d83010775 0x6da1ddc0a30499 0x13fa0dbc1db0052 0x69c35244ff856a))) (q (q (w 0x68e0d187c88da7 0x1e56131811d0581 0x170a3e4c7e304b1 0x61c0fe47e38576) (w 0x18ea0c3c06f00d6 0x87c247463b84ca 0x1fce04283bc8fe3 0x16162c280430b75)) (q (w 0x1c623fac1510c5d 0x1fd4283471984e6 0xc96192846a8fef 0x1c1a37bc3d30ded) (w 0x58c3f2470782ca 0x5522b4c67d0ad2 0xb1233ec1db001e 0x4c0a947e58fee)))) (q (q (q (w 0x11040c182fe8fef 0xbfe0d284ea8307 0x110625d84e70cf9 0x18d2275c3210c11) (w 0x154422b467d87fe 0x1e1618f87848ff3 0x12d23fdc163096d 0x4942b047fd8182)) (q (w 0x5c3c34561882a 0x7a40b680030fff 0x124c2b683909003 0xe6e15a839a8723) (w 0xe6a2b6c15b03cd 0x27c25a439b8992 0x1da61ff87689007 0x19f2353c2b50d4d))) (q (q (w 0x2f43fe467d856a 0x1ff604d8802817b 0x1ab2401c3d3083d 0x12f2356c2b50326) (w 0x16ea402c04f0092 0xcc3a545bb8b36 0x73c234480788d6 0x64c14148098386)) (q (w 0x202e1fc86d88507 0x1c92382c18b0e09 0x1554237480d885a 0x15d42a7845a88df) (w 0x20143bd45558852 0x1d1e1108746901f 0x1cc2108c5670421 0x7e43494567834a))))) (q (q (q (q (w 0x1cc625e877a8d27 0x764408c1e70ba9 0x842409c1eb0292 0x7d4162407980f2) (w 0x28c37985128423 0x20560fc81e48de7 0x163212fc25f0975 0x1f342c648178086)) (q (w 0x18ae05c862a8f9b 0x17d21b1c3630be5 0x9cc2cb45f380aa 0x2642c9459784ca) (w 0x165240cc3af0b36 0x7ec3f3481b8572 0x14541d883e68fcf 0xcbc02786ae8763))) (q (q (w 0xf9c1f4837b0732 0x18d436c853305ee 0xdee05c83ff0aea 0x1b642bd83b10dfd) (w 0xec61ff862a8733 0x1c9a315c0550b85 0x1a02230c03708c2 0x17ea340c3af0572)) (q (w 0xe62357c5b10172 0xa7c09f4399818a 0x1c9e164826d04e2 0x20761b286870ae2) (w 0x17de2fb80a30bbd 0x18d4299832f07d1 0x1eea40fc3fd0aea 0x4023ddc01b02ce)))) (q (q (q (w 0x1407448218076 0x1f6c3f540e98006 0x3142ec4823828e 0x209e010806a904b) (w 0x3f2159c2b31041 0x22c0564821811a 0x20ae15687149053 0x5523a2c2770e89)) (q (w 0x13fa416c77909ce 0x4bc2bf482f841a 0x59c00448318256 0xd844014833885e) (w 0xfa41ba83e69007 0xf9e01484bc86eb 0x18da41ac2650bb5 0x1d8241bc3c706c2))) (q (q (w 0x207c28b48398256 0x13c084810b097e 0x64c38641098092 0x20ee0e181468e1b) (w 0x48e08d81230afd 0x17fa2bfc62b0be9 0x160241ec5ef0326 0xaf2091c1230252)) (q (w 0x205c2e141298236 0x1606096859e857b 0x164e092812d0b25 0x1c7a40bc2d70bf9) (w 0x16c20e4c33b0392 0xd62093c59f024e 0x18bc347483f8c3e 0xf0417e83de8d1f))))))) (q (q (q (q (q (q (w 0x1f5424f43df877a 0x5c0b5449f8d3e 0x1f5618f87588d3f 0x17ea0a5c14b0bb9) (w 0xdee30085b106f6 0x1f32420c3a50161 0x179a421c35d06b2 0x195a1e5c5990796)) (q (w 0x91440c4599806a 0xa1615a82848bcf 0xa22143c2b5050d 0x10641a84289856a) (w 0x1da6207876886a3 0x15f2094c4150251 0xafc08c44158266 0x15f615b87948233))) (q (q (w 0x1a1a37bc4130ded 0xafc37946878572 0x107620e86f48de7 0x18ea37ac2b50df1) (w 0x103c1d8463b856e 0x103e15a856e8763 0x1f622b7c2b50ec1 0x10b424546f98e2a)) (q (w 0xeee15f83ba8ec3 0x1c4a209c4131005 0xad414142bf857e 0x1c3615a870c8507) (w 0xec22b0c2bb0ac1 0x10641ba411b8236 0x384254862286eb 0x106602185be8763)))) (q (q (q (w 0x22254c1570ce9 0x1142fa4675843a 0x1e561e485f88e27 0x10ea24bc4970a31) (w 0xdc416984810d86 0x51a21dc3bd077e 0x10a421d46c3833a 0x5ae0c0816a8fb3)) (q (w 0x60610f86c90415 0x1b2a178c2f106b1 0xae42ea46c9843a 0x16c437785c29007) (w 0x170a40cc12b024a 0x211e09288458e86 0x212612d80850e75 0x208a425c4150011))) (q (q (w 0x952426c297055a 0xab40a3815703c2 0x7860d286590556 0x17bc15d86230b85) (w 0x202c1fa484f856a 0x3ec058480b806e 0xc8432583f507b6 0x21340d0882281f7)) (q (w 0x11b623684ae8343 0xa5c0c7856b0bb9 0x208e33a82948ad7 0x18042a783e30d55) (w 0x87c2ba86fb0dfe 0xa5c14a85ff031e 0x46c2d882af0e66 0x112c28b43e38bf6))))) (q (q (q (q (w 0x1a3c25f83fd07f6 0xf8c04880930df6 0x24e13980250bf6 0xdc1fa83f90df5) (w 0xa5c14d8560806f 0x4542e18093006e 0x213c309859f04e6 0xc842f940378bfa)) (q (w 0x1a21f1c5370127 0x7ac0f8801f026e 0xabc14b856b005e 0xbe0d0827706f6) (w 0x17ca1f1c00707c5 0x1c405829701f6 0x6041f1825902d6 0x3ee0d082770baa))) (q (q (w 0x152c15787330bfd 0x2c41bf82d30c22 0x1b2c1e183bd077e 0x9640a4816b01f6) (w 0x4542e1802f07c6 0xdc13b81810c02 0x17f442785d50342 0xbc3648008805f)) (q (w 0x170c0c0837a805f 0x37406980e5006f 0x36401b40b18baa 0x2c400480e3019e) (w 0xbe42785d5005e 0xbc01bc1171031 0x8420682b2805f 0xb42010c06b030e)))) (q (q (q (w 0xdac1b4840d1042 0x2b2010c0390042 0x17e2056c089026e 0x2c61e183c9077a) (w 0x10542c681f11039 0x1b6419b862507f6 0x17ec31785070c6e 0xa7c398814a81f7)) (q (w 0x1c34143822b00ea 0x12cc26485ff107a 0x820a5c5ef018a 0x18d43098625026e) (w 0x52c384835d0c52 0x10c2fa804f0b1a 0x17542fd80550c2e 0x18bc29e80250bde))) (q (q (w 0x20e40eb840e8043 0x1ec40b5c5b10542 0x8404983f50812 0x17bc2ea81150b86) (w 0x862fe802f109e 0xb2416082310ef5 0xf4c150883901ee 0x3ec2d88625079e)) (q (w 0x18bc26a85070192 0x24e05a85fb103e 0x18a416883810161 0x11ac1ae836b0862) (w 0x52c38487d1062e 0x10c02785f50b1a 0x24c2e186ff00aa 0x942f785d50bf6)))))) (q (q (q (q (q (w 0x14f40198035016a 0x5aa049c5fd0c5e 0x17bc2ea809301aa 0xbc4278021016a) (w 0x167c13986868043 0x43c39c81310b1a 0x1b641b880b08127 0x3de2d886250ed2)) (q (w 0x18bc28385ef0126 0x3ee2fd857b0a2a 0x128411982f30f7d 0x424058844b0c6e) (w 0x106c1f583fb06e2 0x52c2af84530dd2 0x13c0248805103e 0x170c02a8617018a))) (q (q (w 0x1cc2f785fb01f6 0x15ec28a862f0ac6 0x167a07dc5770a92 0x1c640f88109826a) (w 0x24c2d882a11072 0x24e3178507021e 0xd4c2ff883d0aa9 0xecc02a82d30bea)) (q (w 0xe2c1c785f90c02 0xfd41f9830906e2 0x18dc36c835d07f2 0x2c2087c57b0a5e) (w 0x170c08787950716 0x242f780fb0126 0x36c06386248127 0x11e41d980a481f7)))) (q (q (q (w 0x1284119843704e6 0xb1c22582f30d1e 0x157c29284d106ce 0x12440284b50002) (w 0x1bfc0218055009e 0x152419b80fb0b86 0x18dc36c85630a5e 0x1cc317857b0aee)) (q (w 0x24c04180b1016a 0x175412280210012 0x62fe802f109e 0x16342e1868d1095) (w 0x4ac09781250b62 0xc92000c001022e 0xe0424740218352 0x24e12e87d6805f))) (q (q (w 0x2960d3821d0531 0x1682087c4530dc9 0x16e209ac12b024a 0x10241f9414b824a) (w 0x61e09285be82d7 0x220d4c2af1045 0x8ce09a8231819e 0x1b62163c3590be9)) (q (w 0x17c07c43178f2a 0x18bc41c867d09aa 0x167c376858d0542 0x17ec31282a10e56) (w 0x32406f85ef0b62 0x151202fc0b501ba 0x108415081eb0736 0x2c42f785b10cda))))) (q (q (q (q (w 0x20c06c80c701f6 0x45405a805f0012 0x15c202fc001109e 0x68414d815703c6) (w 0x3da07cc1a5052e 0x17ec2f7857b0a2a 0x20dc1b2805881ef 0x12fc25c8517099a)) (q (w 0x146202cc00d013a 0x1c64135868f053e 0x686317850704e6 0xd942b887270589) (w 0x176317850700ba 0x1bc04581fb028d 0xe409b80fd0566 0x6842cf805d0b1a))) (q (q (w 0x18dc1fc83fb06ba 0x115421b40398db2 0xa7c14e819b0a32 0x1d416984ff0512) (w 0x13c425f83bf07d6 0x2c4164851706e2 0xf0c1e783d30f2a 0x3407b80390117)) (q (w 0x17ec30b80c5103e 0x15ec28a802503aa 0x15dc2a484b30992 0x12d201cc0f90bde) (w 0x13fc26e800d00ea 0x1ec415081290802 0x15ec26385c30b62 0x4dc41340f78bde)))) (q (q (q (w 0xb4431e82730b3e 0x3cc2018397073a 0x17d43e686f701ee 0xfd419080310636) (w 0x18dc1fc835d066e 0x18bc29e80250db2 0x842ff403187c2 0x10c4300843b0852)) (q (w 0xc41e187950d72 0x156c2a480f90072 0x170c2fe85750aee 0x158404981468063) (w 0x87414d82ab055a 0x242e180011046 0x97400f80ac8073 0xa6c1588561028e))) (q (q (w 0x22409b82b301fe 0x68402e859f0b1a 0xfe42fd862507f6 0x22636c8637066e) (w 0xecc16982d7058d 0xfcc1b8838b0bf2 0x18dc1fc835d0112 0x2262bd852f0db2)) (q (w 0x34185802b0625 0x185c062881f07d6 0xdc41c584290bf6 0x19fc30080b10876) (w 0xf0c1e783d30f2a 0x14542ad85490112 0x1cc2bd85750aee 0x182a044c5ef0012))))))))) (q (q (q (q (q (q (q (q (w 0x222049c38307b6 0x442780310072 0xc602f85c30bfa 0x156c2a483c30fb1) (w 0x15d42bb86d90bfe 0x10c4300831708d6 0x34c07281e10c4a 0xd42fe8001109e)) (q (w 0x14c201cc0310066 0x7e42b881470536 0x1ac037801f03d6 0x1742cf858d026e) (w 0xfe41fd835d0342 0x3404586d90c6e 0x207c28a84c90a92 0x15ec25985770dfe))) (q (q (w 0x3ac2f7802503aa 0xb405a85c30bf6 0x1d40da8696803f 0x13fc207826d04e2) (w 0x16c415088390ac2 0x1bfc006801f01aa 0x213c01280390bde 0x17c2e185fd0002)) (q (w 0x1b6200fc031016a 0xb606780e30c4a 0xddc178810f0c01 0x12c01585f507d6) (w 0x1bfc0ea85f900b2 0xd7428a85fb103e 0x2ac29c40398af6 0x1e641de83570126)))) (q (q (q (w 0x163409b803904ae 0xd740d0805d0b3e 0x207c36c863707f6 0x17c2e185fb01d6) (w 0xb42f78081016a 0x7c00480830162 0x213c00085fd0062 0x4fc00683e68003)) (q (w 0x9b401cc271036a 0x1bfc41c8561081e 0x406885b10542 0x20c058802d0bde) (w 0x213c00f800900e6 0xc405a805f0b86 0xa741074001908e 0xb341cf87b2803f))) (q (q (w 0x294004402d872a 0xb601687988063 0x1eaa02cc2710421 0xa84143405d8a76) (w 0x22612e856080bf 0x124a045c3630b0d 0x8ca049c0810106 0x1f4a052c13501a6)) (q (w 0x181414240ab8852 0x2b628585010582 0x1a643ac82eb0861 0x1b0a075c003063e) (w 0x3ce0f381e9030a 0x143d483950d81 0xbe24d802e81ef 0x3e6110838d0925))))) (q (q (q (q (w 0x3f600380e50a6d 0x43e288831b07e1 0x16ea07ec32101f9 0x53c2b241298bce) (w 0x66e2ea85e30bfa 0x16f20d0c1a502d9 0x25430741e1824a 0x1b3a0f1c1510afa)) (q (w 0x9b425d421185c6 0xa2609285c28467 0xb12158c12b0b61 0x86436142b38b2e) (w 0xb362b38764858f 0xb1e14b82c70529 0x19643a680330461 0xbc6065868a85c7))) (q (q (w 0x1362185c1fb0ad9 0x594223431385da 0x8c4166431785da 0x69400442318ace) (w 0x17f40a785e2859b 0xc6e0a886da829f 0xeca086c1510219 0x544212432582a2)) (q (w 0xd960a8842086c7 0x108a1b4c15107d1 0x54420f437b82a2 0xe060a883b686ff) (w 0xed21c1c1510771 0x5441f5439582a2 0xece0a886d88737 0x18f21dac1510a1d)))) (q (q (q (w 0x54425943b782a2 0xf8e0a885768773 0x15ea1f3c1510ae9 0x5442bc43e982a2) (w 0x10060a886f487d7 0xcc2201c1510dfd 0x544316433182a2 0x560a88014882b)) (q (w 0x152a20dc1510c6d 0x54423e441f82a2 0x108e0a885f08843 0x18d2212c1510add) (w 0x54408c443b82a2 0x111e0a884fe8233 0x1ab2225c1510c75 0x5442b8447982a2))) (q (q (w 0x12860a8855488fb 0xe62259c1510bb9 0x54440f439982a2 0x103e0a8840e8973) (w 0x20ba266c1511071 0x54434744d182a2 0x60a8800089ab 0x185a278c1510c9d)) (q (w 0x14bc1c0415182a2 0x166c09485b489ff 0x140602a85d48253 0x11aa285c52d0705) (w 0x145a287c1a70fba 0xd8a1e8c3d107aa 0xff41bd43d58c4e 0x5cc0ed437b86be)))))) (q (q (q (q (q (w 0x14461c586e283b7 0x11021eac3d50d0d 0x15041bf41db83b6 0x4121bfc3c907d2) (w 0x1cb4257406380c6 0x11060c98400820b 0xbf618082fd06a5 0x36432f83b104b1)) (q (w 0xc6e1bb831a8603 0xe6a1a9c52f082d 0xcfc19343b186ee 0x6c400187b6864f) (w 0xcfe10685ee8363 0x6e60e081b9050d 0xf8a28cc0050e75 0x4740f145258aba))) (q (q (w 0x14b60d3879e83c7 0x2052298c2af0525 0x47436a4537833e 0x14ee0518402823b) (w 0xee223fc47f07cd 0x14b42ea454b8e2e 0x7600e86148aab 0x1e422afc55107d5)) (q (w 0x19441ab8359062a 0x5de0bb844e8ad7 0xe6a227c52307d1 0x17842b6c377061a) (w 0x17122b7c5df0bb6 0x16e42de85c10ada 0xcbe19783108adb 0xf161e283c70a2d)))) (q (q (q (w 0x8ca27fc4ff07d1 0xb0c16081f303ea 0x7d621485fc83e7 0x39e1f880e707e5) (w 0x964119c1610001 0x58c11945718f46 0xaae15587368467 0x34e06780d30011)) (q (w 0x15c4109823301e5 0xf9a2bac23304b6 0x14bc1f445778fc6 0x116e2af845a8af3) (w 0x157e2fd80c50bdd 0x4fa200c20d0801 0xa7425d413f853a 0xa1608587fd050a))) (q (q (w 0x100c1da80bd04bd 0xee42648207050a 0xa7c130804b00a2 0x1fd428382c3058a) (w 0x97e18f8806840f 0x1f82130c33d0a71 0xe8c25742858812 0xabc20485d1020a)) (q (w 0x18e0338062820b 0xe8e13a821304ad 0x3b41d9878d0729 0xd0c351453987c6) (w 0x206c15c876a8af7 0x161e15c83e88afb 0x19c22d0c3ff0875 0x170a034c11700d2))))) (q (q (q (q (w 0x51a2dcc4df021a 0xe022ddc17f0d22 0x1dfc2d143818132 0xad42e480b50196) (w 0x45407085cf0b7b 0x16542be85cd025a 0xad42e4822900ae 0x173434085bc8afb)) (q (w 0x173c2d1812b0602 0xad42e480e10196 0xc062eb857d022a 0x10bc3a8861b0cb1) (w 0x95c0b3801702ba 0x3641c880090416 0x12c408a80e101ba 0xad42e48301043e))) (q (q (w 0xadc2e185c70b96 0x8dc0a343018572 0x79c3e3825b030a 0x31c208800902c2) (w 0x16622bec1150192 0x10443d185958006 0x4542be813d0452 0x15c2b844118226)) (q (w 0xa443e740578822 0x4f40b081e90452 0x19dc06c80cb0012 0x1f2c08a811300ae) (w 0x166202bc3010b86 0x80209ec033075a 0xf2a114c6bd00ce 0x17a404084670962)))) (q (q (q (w 0x188c004854d0b4e 0xf2e05a82b502c2 0x3ba208c6690011 0x7a43d281b1063e) (w 0xc241e58411000a 0xba408a8113022e 0x45c18483cb0822 0x220d8c1150226)) (q (w 0x6c434286630102 0x7e4033835706b2 0x44c11481330dda 0x12c432b4067822a) (w 0x241e580810612 0x19c0f3816302c2 0x44c08b81330452 0x170c02b81150dda))) (q (q (w 0x16ca02bc7cb0602 0x1f2c15a85e501b2 0x45402b85c30602 0x17942e186770b86) (w 0x1f8a02bc2b500ae 0xd6a02bc057020e 0x1a7c1ac40678c9a 0xc061b883248363)) (q (w 0xb9e173838d0781 0x87c32985bb04b5 0x20c3a68695038a 0x82a208c7f10797) (w 0x12ac3a64467802e 0x10bc36b848d07de 0x12c6001821f0656 0x118c3e0882b028d))))))) (q (q (q (q (q (q (w 0x87c12d815d0cbe 0x118c16d848c88c7 0x19c1ad84b108a6 0x119c10f825b02ce) (w 0x7142dd42db8bea 0x12ac24641c58d2a 0xbfc3634463843e 0xd6c231843d028e)) (q (w 0x5fc11f81c5006a 0x87c335825b04ae 0x242558410847f 0x10f43c342ff847e) (w 0x1fb438a80e30302 0x9040a382ff0e9a 0x5fc11f80090822 0x60610f825b04ae))) (q (q (w 0x118c3a680930011 0xb6c2fa823f0302 0x96c0e2874c8303 0x13820e2c21f04ae) (w 0x5143e2423f880e 0xb6e3b18475028b 0xd8a17fc3c906c9 0x6c09c44118792)) (q (w 0x4d2037c06f00da 0x5740d8413982d6 0x10f615786e68363 0x472231c0050f35) (w 0x14364411d8576 0x43e121810e8577 0x8420f1c2b703c5 0xad426542118596)))) (q (q (q (w 0x11d615a84cc8487 0xe620a8c2b502a1 0xae42dc4399856a 0x2b615a80ac8963) (w 0x17e209ec0030279 0xb7c16844cb8a26 0xc3c0c4883e899b 0xbfa0c4c2eb09b2)) (q (w 0x3c03c430f8c4e 0xeec15f82a7004e 0x137c27d82c10a26 0x204c1dd400f8a1a) (w 0x18241a3835680f3 0xede24a83b6868f 0x124a1ddc2af0461 0x1c0a26cc38d0446))) (q (q (w 0x9942f144e182fa 0x16662a083e88afb 0x55c254818504a9 0x16e09d805a82af) (w 0x4ee1fa839307ed 0x196c06c80170011 0xe4e40b85f484ab 0x103a0bac2f702e9)) (q (w 0x20942ef42f78326 0x73403581fe87ef 0x7fe0028490839b 0x106c2d483ff0115) (w 0x5cc21c408b8766 0x10b4049417b82f6 0xb8418283be8873 0x12a609585908923))))) (q (q (q (q (w 0xb422c8c3c90835 0x45216cc2d905fa 0xc1416842fd8402 0x5840d843058f02) (w 0x168e1a581808363 0x1a4406b81230fc9 0x79c0f5825d01e6 0x67433780570f92)) (q (w 0x169e1a5816103d2 0xccc0e084e30621 0x76c15485ac8383 0x5cc0e084570852) (w 0xee427984b30056 0x8bc02b83eb0aa2 0x162419a80608383 0x5ec0bc832f0622))) (q (q (w 0xde425f81910a42 0x65414982050902 0x13140e0818f08aa 0x8bc1f3855b07d6) (w 0x15c23e829b0fca 0x1cd2030c1230b1e 0x63c0c8829306f2 0x131421484a102f6)) (q (w 0x5e61f3855b07d6 0xa6c3f2822f0832 0x5e42c4417b88fa 0x8bc2c2858f02f6) (w 0x18423e829b0fca 0x35c07085850246 0x163a030c05707c2 0x6cc2c281db02f2)))) (q (q (q (w 0xa6c14b818f035e 0x9143f2847d045e 0x19c41dc84f30baa 0x18409d81150612) (w 0x161c267800b048a 0x169c2ea84330eae 0x7c41a5818100ae 0x19bc2c585a70baa)) (q (w 0xdba030c5a70baa 0x1dbc21886eb0f86 0x604030831f06ae 0x1e9423540618696) (w 0x1a6409d8431002e 0xd2c0c0831f0ede 0x17e43ca832482f3 0x5ee34e82d306e2))) (q (q (w 0xd2c02b85810b21 0x6563ca841a8323 0x12bc28281d300d2 0x19741d18147055a) (w 0xd742fc81910036 0x652034c34b00ae 0x1a435485d1026a 0x15c0c0835d0cde)) (q (w 0xdac0bc86650696 0x6461cf80ae80d3 0x1a41ac825d0df9 0x6be001800500c2) (w 0x16c404e82a7101d 0x2d425885c30bf2 0x71c0f482970baa 0x7ac14d806f007e)))))) (q (q (q (q (q (w 0x19bc09a87e50a96 0x8fc0018069035e 0x60400280570772 0x1d8c082403f8696) (w 0x5e401f843d0a6a 0xd2c0c0823f000a 0x10cc3ab80690362 0xd2c0c0800502f2)) (q (w 0xfe002800300c2 0x187c0a0818b0fd1 0x1f6a030c75b0d0a 0x18421882570346) (w 0x19c195834b0302 0xc37e835b007e 0x1840a087c880c3 0x3cc109825a80c3))) (q (q (w 0x44c338406782c2 0x7c43f28069822e 0x19c2ea834b00ae 0x1f92030c06104ba) (w 0xe7424b40678d66 0x1f9425186010376 0x143413984a50e32 0xcdc3fa85630772)) (q (w 0xd2c02b841b0766 0x17f41eb85810b3e 0xeac26640f38b46 0x743a280190c32) (w 0x1c40e681fd02fa 0x9743e440718036 0xee428681eb058a 0x1c408b834b00ae)))) (q (q (q (w 0x1f72082c0f300c2 0xa6c1ab81050386 0x15c01f81eb08fa 0x4dc08b86ed0696) (w 0x416079806100e2 0xa5a0a0c57b06ad 0x1b40a081d1038e 0x1c409b80e9020a)) (q (w 0x18400d86ed007e 0xa240ca403f81e6 0x3cc376803f06ba 0xfe1a5805700c2) (w 0xd742c083d70835 0xfc3dd834b00ae 0xfe01f868500c2 0x16043f2825d08c9))) (q (q (w 0x79c0f58003000a 0xd2c02b803f02c2 0x1f6c13a825280af 0x79c34980571076) (w 0xfc0b081e90fce 0x143c4403f80c2 0x1944130835480af 0x45c00d82e90d9e)) (q (w 0x9d441440618f52 0x2bc1d3806280db 0x72c0358651011a 0xf72035c74f0076) (w 0x1d1400c808d05be 0x1ac0a3815d003a 0x184089813500da 0x6e08b80690036))))) (q (q (q (q (w 0x1e8200ec3a50321 0x6c2c040618006 0x1b5c1e583908037 0xc0d04069843e) (w 0x4b437684a880d7 0x1c62bc838280db 0xa5a046c1430405 0x19e419d84ad006a)) (q (w 0x3a60b28182815f 0x3ce183818d08a1 0x143427d80790589 0x5843d6811480f3) (w 0x5063318000820b 0x20ea0a1c0c90229 0x119412d84e1046e 0xd3c20d417983ba))) (q (q (w 0x62e12f87d482fb 0x106c1fd83610a2d 0x15041bd83d10766 0x9bc3f2418d87d2) (w 0x1dc1cd419183de 0xfa428a80bf0806 0x656134824c80ef 0x198a0d0c3cd0701)) (q (w 0x4ac2d041a3846e 0x5de17c8176835f 0x100c2a582810769 0x6ce14d84ae8363) (w 0x13720ddc44f06a1 0x18020e0c3fb07fa 0x2642f141c38f3a 0x124c30041c78b3e)))) (q (q (q (w 0x7360ff86008397 0x24c24684ab0f15 0x4d423e41d18446 0x1d020e9c5ef0cc2) (w 0xe2430041db88ee 0x7fe10a860083fb 0x1802101c2190c01 0x122c30042138436)) (q (w 0x8662478600842b 0x180210dc42d0c01 0x11dc219422f8a12 0x94e2428600847f) (w 0x89a130c4890c01 0x126c300422788ee 0x9d61c2860084df 0x1802140c38f0c01))) (q (q (w 0x87c30042ad871a 0x88e1118600843f 0x10c2110c2210c01 0x82c300430788ee) (w 0xc4624c86008417 0x1802195c6530c01 0x11dc39e432f8e3e 0xcee33f8600866b)) (q (w 0x18021a7c6410c01 0x1cfc30043518f02 0x896112860086ab 0x18021b5c4770f55) (w 0x11dc39d423d847a 0xde623b872e86df 0x18021c0c6cd0c01 0x1be430043858cb2)))))))) (q (q (q (q (q (q (q (w 0xe3639186008713 0x18021c7c7150c01 0x1ae430042fb85f6 0xe7e24e86008737) (w 0x18021d1c80d0c01 0xe4430043a58e4a 0x7260e486008723 0x18021d3c477093d)) (q (w 0x3e430043ab8ec2 0xf2e3a3860081f3 0x172017c02f0c01 0x11dc424405d88ee) (w 0x3de23b80f6879b 0x3aa016c4770059 0x11dc07e40eb88ee 0x24e049860081fb))) (q (q (w 0x1802118c2310c01 0xb8c30043d18c8e 0xb1e163860085c7 0x14621eec82b0c01) (w 0x1ef430043e188ee 0x10b623b856c8833 0x180216dc47705b5 0x71430041818302)) (q (w 0x10c623b875c838b 0x1802173c2e70c01 0x11dc0a2443388ce 0x4ee23b813a828b) (w 0x18021ddc3bb0c01 0x55c300444f89b2 0x2be057860082af 0x1802228c4910c01)))) (q (q (q (w 0xc1430044398872 0x15e23b8056860b 0x1802034c0690c01 0x19842f741d183a2) (w 0x6741cf814688ab 0xe7e34d81e5085e 0xeca232c2ab0525 0x4142f18117056e)) (q (w 0x5c1df81130786 0x51c0e784ae88cf 0x11941468203090e 0x119c1fc839f03ba) (w 0x5641df86b70862 0x3840028165002e 0x7ac2254159822a 0x45c2f1815903ce))) (q (q (w 0x37400481050226 0x1e0a082c11501b2 0x10a43fc41598006 0x107c2f541cf87d6) (w 0x8d423f41dd8bda 0xee426482090506 0x1ec0788100846b 0x3c6106844080f7)) (q (w 0x14542a0841306e9 0x15e4388410187d2 0xa3601583b08507 0xbcc0e084b50186) (w 0x274050841b0766 0x30e1f485150506 0xf4417d833d06d9 0x92c3fb824885f7))))) (q (q (q (q (w 0x894049839a867b 0xdcc1ce84208127 0xbe416a8436844b 0x561bb801485ab) (w 0x3fc11d807d044d 0x99416040ff852a 0x2187c30f044f 0x15c000436d80c2)) (q (w 0xaf615e85d480af 0xf608b803d0245 0x17e204cc0990329 0xba425341958c92) (w 0x10e414086b086e7 0xe76292848086eb 0xefa1cfc21b0ad1 0xec635b80170862))) (q (q (w 0x104e3af86030c7d 0x8401880e30011 0x2443ef402182c2 0xea420584ae8063) (w 0xea62ba85ee8123 0x51a00cc0f30031 0x69c36987b90472 0x10862bf85d48817)) (q (w 0x178c2c6812f0895 0xff41fd8700825f 0x6fc0f7846e87fb 0x7b411584c0837f) (w 0x6341da854b0322 0x4b609682630846 0x63616883050e41 0x6461768451069d)))) (q (q (q (w 0x5a40d6815b028d 0xecc1ff85fa860b 0x5a61658168869f 0xc140b481830359) (w 0x113c07c81cb0426 0xcbc18e8009055a 0x634165834108e2 0x3e60c8821b0622)) (q (w 0xbb421f82610781 0x15f42a541698e3a 0x13425a418d8572 0x1d4115877900a6) (w 0x15f412682490896 0x130c2fa85e3029e 0xda2026c18d07c6 0x115433785fb0c4a))) (q (q (w 0x12d401580270dba 0xf9c2998067001a 0x53c2be824d00ea 0x130c0cd822b0ef2) (w 0x754225818d07c6 0x20142e140538bc6 0x1d4115877b00a6 0x112c261819b049a)) (q (w 0x7540a783e3031a 0x12ea029c57d0bc6 0x93412487fd0456 0x7b40f781d90092) (w 0xf8c0c6844b0986 0x146a0c6c57d0bc6 0xf1c01380bf0022 0xddc141840300e2)))))) (q (q (q (q (q (w 0xad41d48802804f 0x106c05fc2b70bc6 0x12c3fe81c08337 0x2fc20d83b306c2) (w 0x92c2b9810c835b 0x1f6c04741cb817e 0xfe417f408f828e 0x7be0de842083db)) (q (w 0x116c312818f0a61 0x2fc2fd830d07ca 0x17fc0b4843f084e 0xf041b8871d0322) (w 0x19242fa419185da 0x1bc431241918322 0x175431583c30ab2 0x1f341ea42138bc6))) (q (q (w 0x160413182130b1a 0x17542f183c30b3e 0xac41a742138696 0x18ac10982f10b62) (w 0x84e05f85d50786 0x92607180e50011 0x98605f84550a95 0x17bc0e981d7081d)) (q (w 0x2d40ebc0bf08aa 0x175406880db01c6 0x140ea86ca8507 0xc7c38942b58102) (w 0x79429b88090b1a 0x9040bf8147033e 0x17520cfc25704b6 0x10bc10c819f056a)))) (q (q (q (w 0x170c04180810796 0x82401c419f81b6 0x111c207826103a6 0x11542f785c30806) (w 0x67c01cc0bf026a 0x38c06d80b500e6 0x99c3d3419f81a2 0xa425a84bb029a)) (q (w 0xa8c09a8403013e 0x111c20084c3054a 0x2d4039820d07c6 0x38c2f780db0b86) (w 0x178c2fe80d10b62 0x1d4a014c0bf033e 0x10bc16c8621068a 0x2040e18381039a))) (q (q (w 0x14ec2fc409f8106 0x170c05a809f029b 0xa40cf85e301b6 0x34406d8135017e) (w 0x98412384468053 0x2fc22a85ef0806 0xa0c33185e3033f 0x170c0718081016a)) (q (w 0x36c06881350052 0x36e2ba85428053 0xfcc1fc87950765 0x2fc14080290736) (w 0x45c33d828881c7 0x5f427f40e381c6 0x1ec4223417d817e 0x5aa0e1c5ef08aa))))) (q (q (q (q (w 0x8140e180850052 0x118a0e1c029022a 0x1e42a241cd8a3e 0x1b442be85f903da) (w 0x170c2f187930272 0x45410e86a1017e 0x4e604281c30052 0x1fd402685070aa9)) (q (w 0x1e5437041c3817e 0x1d2a0e9c5f906e2 0x82601481ed87da 0x36e003821d01b5) (w 0xdfa01cc7b10071 0x1e4c16e835906ba 0x17e401483f307f2 0x116210ec0bf0a22))) (q (q (w 0xfd424a830908da 0x8741b8820908fe 0x11e41f5829b0aa2 0x83401485ff107a) (w 0x2fc2ea80e30bde 0x1e1410486b0843b 0x17f2104c029043a 0x10a40a483030886)) (q (w 0xb4c240824f06b2 0xf8c038855b0986 0x17e41b880a307ce 0x17fc08a85c30716) (w 0x38c0148797047e 0x10a41ce4071817e 0x1c42f185690bfa 0x1e5c11f85ff06e2)))) (q (q (q (w 0xc5416880e30052 0x11f2038c0bf070e 0x440f5877d0242 0x65c13f841f03ca) (w 0x12dc2508149031e 0x36c2b483a90bfa 0x7541a58073000e 0x8fc2ff81150b86)) (q (w 0xc2407180290f2e 0xd8a008c0bf00e2 0xd7429e803d0f2a 0xb740e983590a56) (w 0x63c25085fd0ad6 0x178c10685ef0532 0xc5416880710022 0xe1c1c580070612))) (q (q (w 0x4542e1808500fe 0xa43cb85ff03da 0x7b41fa80bf01c6 0x1afc15e80118052) (w 0xa43cb8556807b 0x15ac02e40718022 0x12ca02ec387000a 0xf203fc0bf101e)) (q (w 0x38c038801100ba 0x1760fa8480807b 0xf42f1820d0412 0xdc42ff83e70ab6) (w 0x38c03885ef0022 0x460148797017e 0x1afc01c802902d6 0x152a01ec0e300e6))))))) (q (q (q (q (q (q (w 0xa6c2be80bf108e 0x4435880db052a 0x4609c803d0052 0xf601481390529) (w 0x1c633780110afd 0x1c42ea81bd0651 0x1c60148011000e 0x486014801103dd)) (q (w 0x163201ec2ab0079 0x15fc02285d50616 0xe4c01e85c30bea 0x36c2f180a30706) (w 0x17e41b885c30242 0xfa429780710716 0x1afc05f80290022 0x10a42ff403d8272))) (q (q (w 0xb5c198843a80e3 0x13b41e2815306be 0x1440be84bd097e 0x148c02a84030182) (w 0x5cc09280bf07d2 0xf8c1da84c3049e 0x83400885f500e6 0x28c071803d0bde)) (q (w 0xf605f85c30bf2 0xf42f181410841 0xf609c8011000a 0xe2c00880290399) (w 0x2b201ec6bf007a 0x4ac05883650a82 0x11542d885ef0c4a 0x143398083016a)))) (q (q (q (w 0x14608a80c7007a 0xcea056c0fb0229 0x178c2f783c309a2 0xeca060c4550bf2) (w 0x2d406080db817e 0xac405680050ce6 0x3060288115018e 0x143398455061d)) (q (w 0x31c15880c10bc6 0x2fc08a8051015a 0x1894093836480a3 0x3061c6827a815b) (w 0x1c00280cf0351 0x157c10681ca818f 0x22412b40e38bde 0x22602885c30442))) (q (q (w 0x1442e182e70be5 0x1ec1fc839881f7 0x1c15e81370076 0x170c092803d0bf6) (w 0x1417185ef00a2 0xcac2c180890536 0x1411085f90282 0x407d85d48077)) (q (w 0x884002803b0282 0xe2405883b68077 0x15d412e85830106 0xec22a83d9038a) (w 0x14401e80890536 0x25c08d403b817e 0x2fc2cf85f907ae 0xdf41cb83de80f7))))) (q (q (q (q (w 0xda401580310a52 0x46c36f853d09f2 0xab419d83c3015a 0x16c4312807b075e) (w 0x49401e85fb00e6 0xec2cf80510b86 0xbc1ef402b817e 0xbe01d8221055a)) (q (w 0x47c25282f507f9 0x136c30e82730d8a 0x474306853d06ca 0x9ac05f81250bf2) (w 0x183428380c70bde 0xbc2fc83d7023a 0x49401d859f0056 0x1442e1803d0bf6))) (q (q (w 0x49405f814c8057 0x1442e1802b0bc6 0xd9411683fc805f 0xbcc30e853d0946) (w 0x18c437984db0c1a 0x2fc0518513083a 0x1e542f1857d024a 0x8b417c83fc8063)) (q (w 0x14f425184a506ca 0x72c26d860d0c3a 0xee05f810d0c62 0x149c025804106cd) (w 0xfec0e084ef0ffa 0x1cc17c84d480e7 0x2fc19685fb06c6 0xab41de83db0b32)))) (q (q (q (w 0x17ec01d80950b3e 0x178c02885c3007a 0x15f405f802f0056 0x170c092802b01b6) (w 0xbc156864500a2 0xbe05f82c48057 0x92a01dc0bf0585 0x2fc1264073817e)) (q (w 0x22605f82c080f7 0x47a04bc0bf049d 0x2fc3fa40ad817e 0x31e05f83b88163) (w 0xf9a07dc0bf07c5 0x2fc1f4410d817e 0x47605f83ea8237 0x100a08fc0bf07c9))) (q (q (w 0x2fc21d4121817e 0x4de05f81b68257 0x11f209cc0bf0e31 0x2fc25c4141817e) (w 0x54e05f84d4829b 0xaca0b9c0bf09e1 0x2fc3cf4197817e 0x6de05f831a8353)) (q (w 0x1620dec0bf0fc9 0x2fc0f94059817e 0x73605f82068397 0x14b20e9c0bf08b5) (w 0x2fc29c41ed817e 0x7ce05f84fe83df 0x22a007c0bf001d 0x2fc2a5408b817e)))))) (q (q (q (q (q (w 0x19e05f806683eb 0x1da03cc0bf00f1 0x2fc0d74077817e 0x6c605f81b0835f) (w 0x16420ddc0bf0375 0x2fc1134207817e 0x40605f81008413 0x7720e7c0bf039d)) (q (w 0x2fc11a41dd817e 0x89e05f833c843b 0x892061c0bf0185 0x2fc04c4225817e) (w 0x4b605f812c8133 0x132116c0bf069d 0x2fc029404d817e 0x63605f818c80a7))) (q (q (w 0x1ea013c0bf004d 0x17540a780c709f6 0x9241cd407b8bc6 0x29c07a8364817f) (w 0x136c30684d30a7a 0x98c04a81e30232 0x8f40a34095824a 0x10bc2ea81f903f6)) (q (w 0xd0c18c857f00de 0x101c17d869d0b1a 0xf042fa82ed008a 0x167c10883db0d82) (w 0x2d406b85b1012a 0xe041e181070736 0x7f435b820b0bc6 0x1bc33785c280df)))) (q (q (q (w 0x1a242ea406f817e 0x175204ac04d0896 0x604004806b00a6 0xdc1a5875f05d2) (w 0x1bc41dd8420814f 0x47c0dd86250f9a 0x17ec17780f90bfe 0x29c2fa82d300de)) (q (w 0xef415683bf06e2 0x159c312811e817f 0x70c2ea829b0bfe 0x15f4026850d0412) (w 0x17ec00080c70bc6 0x2405f82e10bea 0xdc415680a7006e 0x2fe03783bf077a))) (q (q (w 0x10cc00b80950bc5 0xab405380bf0322 0xdc03783bf077a 0x12d41a68076812b) (w 0x70437885c30096 0x36c3e683610b62 0xf0c005819b045a 0xdc03785fb012a)) (q (w 0x71410940778bea 0x8b42d880d30776 0x2541e1803700de 0x1aba03bc0770bea) (w 0x170c004802b0776 0x14c2ea810500d6 0x1dc1a581810c92 0xdca01bc03700de))))) (q (q (q (q (w 0x25403b80370f52 0x14e0d580ae806f 0x22037c2550815 0x1de008803f01fa) (w 0x27401c80d50275 0x7ca01cc5f90b86 0x4419080390c66 0x1d6a01cc0770bf2)) (q (w 0x240b382eb0032 0x1dd43ca80110072 0x163432882008033 0x4f42ea85c30086) (w 0xe60fe877504ea 0x12fa021c3210e95 0x1a7203bc00d013a 0xc84021803909d6))) (q (q (w 0xfd420980008073 0xc8400180fd01ca 0x1ad41b540958072 0xe419080070006) (w 0xc1b540a7812a 0x2540538019000e 0x10942d840198072 0xc1c0a4825f03ba)) (q (w 0x4d41d681e903d6 0xb4c01980d50d7a 0x25400c835b0e96 0x6619080390eea) (w 0x1ad4001803302d9 0xc843a580190642 0x166c1e481728073 0x23413c85c300b6)))) (q (q (q (w 0x182432881230046 0x2d42fc835705a6 0x6400380df01aa 0xd6c01986bd0d4a) (w 0x1e19080030072 0x7409483c903e5 0x8a403285f90d3a 0xb4c30480070d06)) (q (w 0x1af400c80df06ae 0x1e190803906b6 0x76051850b0a25 0x1e19080070e95) (w 0xf42011c6670649 0x1f441838347080a 0xcc190825f08d2 0x24c2ca40338086))) (q (q (w 0x10c0728033085e 0x28c2f140398032 0x169402f85d880b7 0x132406a80b50fde) (w 0x6402180e5018e 0x17e00385d50066 0x1342032c0f10bdd 0x1942f685af0542)) (q (w 0x35405a803900be 0x39401980070baa 0x35409a40078086 0x432019c04301be) (w 0x37c2e140398ab6 0x14bc011405f8086 0x1a741b8801d0236 0xd6c1698609016a)))))))))) (q (q (w 0x1ad42fc805f0066 0x10c00c8321000e 0x660518120800f 0x7600387850011) (w 0x7d2011c0b10a79 0x11ec03940338536 0x1752021c2650946 0x1ec40eb405f8e1e)) (q (w 0x167c1c981a080cb 0x25619f85e280e7 0x822053c1a30f45 0x1752057c6a709fa) (w 0x135c0ba40bf8d36 0x36c09585610282 0xd58e92 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15436537990),(3,14698537099),(7,8782565635006407011434389515264029),(8,14698537107),(10,6937391256114866212516770131591240),(12,391843406298734618),(13,113811735502881),(14,1058466873409659014),(15,92487031332919954129707026),(16,71032730817071915745009831),(17,353),(19,284757040001736913736574427158),(20,14698111123),(21,9865936922),(22,69521278376644494291419251),(23,175925618933792),(24,64684246477685882261594138),(25,12684034080),(27,14429937778),(28,371),(29,175925887369248),(30,1794195),(31,963884132261617799),(33,113650464543063183574097942),(35,13825605679),(38,1035941176207073312),(40,1302675),(41,1058472918575571058),(43,1035930181158953075),(44,175924612169745),(45,100061396852759),(46,13651626505688463327282),(47,100617126207534),(48,1053944579668435079),(49,66498631664601462463430801),(50,102265185861679),(51,95667175751712),(52,8338910223695779127410),(53,1035930730847658123),(54,87421644578849),(55,8670866033785418539146),(56,128650578813027),(57,12618608887591527440439),(59,1842020078430904330),(60,15975272211790069760031),(61,1035927981530742806),(63,1918673075940574355474),(67,7748434238013682426003),(68,175925887434784),(69,8043708243432174190624),(70,12148154512),(71,842273747176341672),(72,1062968823366779037),(73,8338914727845095194738),(74,102266796138547),(75,1396146124410372118),(76,1396163716931960857),(79,8486488680432690946162),(82,842260002139848737),(83,127005875413167),(85,109412029908202684592807978),(86,391851652568793113),(87,4243021385370123370522),(88,413),(89,96768768680071),(94,1751932692720738310),(95,129205167063086),(96,8338761585115591278706),(97,34759975017706604640600095),(99,432),(105,102814874558598),(106,3394471143134466383898),(109,6174736416),(113,539798076422041248883689119766),(115,66499000698567076326113426),(116,127008761045127),(117,71032472508611137922719859),(118,3449175),(121,1908873),(123,981902930159394931),(125,420),(127,544750443698991235197847158899),(128,4243165518151995834374),(130,118210050777247),(132,88521357533208),(135,1053963273782313099),(141,428),(142,424),(144,17594266632214),(147,10470228001),(150,3357663236025424748566),(151,12214992944),(154,10604478497),(155,6125438744705404038538038238920710),(156,21475328025),(159,1819487788522111016),(160,4026925088),(161,10671595659),(162,842273197487636595),(165,113260301500449),(166,50032946708506),(168,409860003831472150),(169,6980042808),(171,8670811988390866919538),(172,1058472368484507787),(180,1040449723436163186),(181,120410617389210),(186,47189460052425859396275059923991371802),(187,3874275667174708617260),(188,6752305564330484711562),(189,12618559352397029245127),(190,396364601266274326),(192,102816619053134),(193,127008761045158),(195,126454441230369),(196,127007485976711),(197,8670987648569691291822),(198,100058712506399),(202,15503843414),(203,1441251946517626912),(204,17531343052985563827470346),(205,5906235424),(207,6862891387200540499994),(208,1540278906014588953),(212,1441248099434954784),(214,27506309379004395885420567),(215,6107562013),(216,2176968032515577339926),(217,134156258082877),(219,517964540790104090),(220,1414190210337841178),(222,3758489632),(223,490934144315301935),(224,213311497658440),(226,102816619380850),(227,100065759387671),(228,1058472919582482546),(229,1747572581306990609),(230,2914851306263915266079),(231,517973337956999210),(232,124257364500594),(233,58830449360938),(237,6936818044912748806259),(239,96768768655403),(240,119857371365409),(246,11806974655902626807840),(247,8080367507011749019670),(248,9664077871),(251,1918682085339255078928),(254,120410953375858),(255,100617462112370),(257,102816485367922),(259,5839126560),(260,175925887426592),(261,102816619479154),(266,134155586912370),(268,134154512908402),(269,129208120270962),(270,4243233067197262110767),(271,102816619585650),(272,100617327632498),(273,102816350888050),(274,517967839459205205),(275,767611684168065468537604784168),(278,119852673269789),(279,842271545871089778),(280,6936818041062914310258),(281,12282355879),(284,102816485294234),(287,15705333875),(289,1441184320109936669),(296,127005338452103),(297,134705409581170),(304,102265050824736),(311,16443416690),(320,120410684416114),(322,120410080764061),(323,1414163272302936090),(326,12765664862997775073291),(341,12685107368),(349,1035930730914758803),(351,11437373169657520209951),(355,6936818041063652671602),(356,222656742391880),(358,842269349062525062),(359,71032730812578761746538634),(362,13208332681419567013961),(365,8744810645413869043827),(370,127008761110663),(379,481918149437284378),(382,114363102126219),(383,193520221216800),(384,1540347076943732806),(387,15436898419),(393,1044962121572802695),(395,1040455773166362759),(402,1540279456911474758),(403,995415378242396298),(404,8634062630277010899082),(407,1062978720179503218),(410,1040433780785995891),(412,200118431785004),(419,130306356666570),(424,1058472920589443186),(425,15827824379233628250182),(426,990912325082046578),(433,193519952724000),(434,193520221224992),(436,1558296054712582170),(438,1053968769125638319),(439,837770147146121331),(442,8671010166567827824754),(444,6899902034917157068915),(445,1585317101915709472),(448,120411020517490),(450,846779546565165170),(455,8670816494190054449266),(456,8338910223695174844530),(458,1540279456911474710),(461,120410952908914),(463,1058472918307430514),(464,995415378779332754),(465,1058472918307479666),(466,124257096343666),(467,134704604282995),(469,1099007517198532722),(472,8043748781876269080691),(477,842269348122902642),(482,224306345467980),(486,950361788238839923),(491,14362542169),(494,1058448729051603058),(496,837770147146031219),(507,8043618185727237677083),(512,517946396431958042),(517,129205167055002),(518,14832697501),(520,193519885615136),(521,1040453024387555530),(522,3383355),(523,12618090910408166268998),(524,1058473471284396146),(534,7018293144695921463842028973703194),(536,981904029939548275),(537,896319142465953906),(542,120409074057373),(544,481917599077490714),(547,32989308665882),(548,127006881923177),(549,3691380768),(550,1612345298024587305),(560,130305953980587),(567,490934144315260968),(570,3959816221),(577,12987489730268841107536),(579,16443400371),(602,213856219643910),(605,213308745809960),(606,222652312666118),(609,3449143),(610,3481959),(611,3514655),(612,3547451),(613,10552501410720838311962),(619,3514653),(622,213310893555784),(623,3547423),(626,3187015),(627,3186983),(628,14430101639),(633,3547439),(634,1062970472500002995),(637,3547447),(640,11677589535),(641,129207784136843),(646,3547457),(647,581900130816564151434351984796),(649,10551929453568162258970),(650,3514715),(654,127008761372879),(661,3383639),(663,3514711),(666,120409073991837),(667,129204361732241),(672,3514721),(673,8633918497494601515146),(676,3449191),(678,120407194820742),(679,3416427),(680,3481963),(686,3449203),(687,119859249930267),(688,4026990623),(690,170427993702438),(692,127008761110703),(695,7018293144695921571928420030791706),(696,12349530287),(698,12550856879),(699,3408030),(702,1491001),(703,13825720367),(713,10604445729),(715,12215058489),(718,126454038577241),(725,102816283861146),(731,100617260753031),(745,15638143144),(761,13824811039),(763,8043744286519219970071),(771,129207314800721),(777,1245273),(782,3449209),(786,14631010397),(796,1053962173465305226),(801,118211393175687),(804,15503909071),(805,120410416455834),(810,15704342561),(813,129205167055014),(816,10469482555),(817,127005875388591),(818,14832853192),(819,117659958714422),(823,14698373279),(824,10604380193),(826,842273747645841542),(827,12550660235),(834,127007553347719),(844,129207314800838),(846,120410617757896),(850,11745444009),(856,1058466323049865370),(858,127008023109834),(861,936862535503896711),(864,118211594543239),(872,14430126281),(873,129205167055017),(878,10671595665),(881,127008023134415),(886,10671562897),(887,102815075917981),(889,26296202859679909463449626),(898,1040455771153162409),(899,1040455772629491847),(901,129206576603341),(909,100617462104217),(910,127008090284167),(916,1058466873409249419),(929,1302561),(932,3506207),(938,127007486197895),(939,1040455772629557383),(943,127008090284239),(947,15638143153),(950,8375664079363223412871),(952,118761685901447),(953,6973711533054328791094),(955,1842004685268148230),(958,2877899250978227568646),(967,103366643761299),(970,1753177),(972,1035946125889749126),(977,127005942538415),(979,11437499272096421175334),(983,11812593703),(984,102265185861659),(986,70730646931632093517660294),(988,102816082665626),(993,129207314800841),(998,13825605713),(1013,102816485359770),(1017,118761685672083),(1021,8634116660276856479882),(1022,1751930493697449994),(1023,8634058125025498710151),(1024,70730646931628243549544618),(1026,222654258995218),(1028,129206173704365),(1032,11812519982),(1046,252556090431464459462022324230),(1048,10470162465),(1049,8634098644228005576842),(1050,113261912113209),(1053,98967926169768),(1054,128655343083563),(1056,7969952822573982228616),(1057,13288734801),(1058,270366),(1059,33)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x137206fc5370ba9 0x12c3fe81ad079e 0xa7c0b881f681cb 0x8242258565053a) (w 0x90411b821881e3 0x3e60c485d481eb 0xf0207ec1df0ba9 0x20ea086c3bf0862)) (q (w 0x4660f381e9030a 0x39208fc6d105a1 0x2c429e815106f6 0x48e05a81ee81cb) (w 0x1752094c6d30ba9 0x1ee42ea412b833a 0x3a607485d48277 0x175209ec1a90ba9))) (q (q (w 0x10c1ca414f8816 0x10e30e84c301da 0x30e3a480c306a5 0x702076c1ed0ba9) (w 0x105c179801509ca 0x46c06d819b0a5e 0x1e8c0538118802b 0xf400440a782c6)) (q (w 0x53403b83c482db 0x17ea03bc015004e 0xa3403b40c38186 0x53608d851507ee) (w 0x17e40a680a3004d 0x5ce289856e829b 0x21a0c2c1eb0075 0x21e140822101a2)))) (q (q (q (w 0x3c2068c1e50ba9 0x9c40de4045808a 0x16414f813e81e3 0x16625a84bd0396) (w 0x1d4107880509ed 0x110417b81510456 0x4fe05385d480eb 0x17d40c4c0a70a01)) (q (w 0x3941e981ac8323 0x178c2be80e301cb 0x17ec0c885ef0bea 0x10d4013819481c7) (w 0x17e20cac10b0696 0x1754024864900ee 0x10d40ca819d814e 0x65607185e90696))) (q (q (w 0x3141a584350339 0xf243af85f8833b 0x67407141a38786 0x5320cac5fb032a) (w 0x38c1a584350c92 0x38e09285fb032a 0x6242f180e502a1 0x5362fd85ef0bea)) (q (w 0x54602a839f0ba9 0xeac07988410b3d 0xd441378419015a 0x57c38285f905a6) (w 0x51c35a835b068e 0x2419181c9065e 0xac10d83a30eae 0x29c03a85d4815b))))) (q (q (q (q (w 0x17bc2af80ad0bfe 0x17ec0a680e3048a 0x192401885f880eb 0x31403a814d01c6) (w 0x19242fb40318bde 0x17a42ef82650362 0x4940a680750062 0x10ac01c84808063)) (q (w 0x2400587770a8e 0x5ac204872906e2 0x114c08380b50f62 0x2cc2e94039807a) (w 0x594176871d088a 0x17e420487290012 0x2bc37985d50cc2 0x7340f5803900aa))) (q (q (w 0xf404a85e30afa 0x17bc0c484350062 0x15a42ea40398bea 0x1d61e4817c807b) (w 0x1d2053c03902a1 0x29c04985f900b6 0x17d401c821b0062 0xdbc04086b08073)) (q (w 0x16e0b18663079a 0x16c00380eb02d9 0x10a02dc0310072 0x1f0c33240438146) (w 0x10c20a85d880eb 0xf2417f853d0a7e 0xc7c1fc84130bf2 0x2043aa801c8103)))) (q (q (q (w 0xc401c805b063e 0x1c1c1ba800880b7 0x1c02d821b0316 0x6c201cc0310072) (w 0x49401c405b84ca 0x2062f985d48073 0x29e01c823f0ad2 0x12ec2738055044d)) (q (w 0x1e9c14f829d02e2 0x15f404a844b0412 0x2c428385f50bc6 0x17bc21a80fb0986) (w 0x552053c125014e 0x13c402813709da 0x1c3fd404f8282 0x13c416807e815b))) (q (q (w 0x13e0c9827104da 0xc4003875702d9 0x1fe01c823f014e 0x3ec1e480430bc5) (w 0x8fc28e85f900fe 0x1b8a021c0a70072 0x43c004407f83fa 0x29e0fe840906aa)) (q (w 0x67a02dc0a300b5 0xf0405a82ed014e 0x29e2f181fd0736 0x29c2fc805b0bc5) (w 0x64402180310bde 0x48202dc1250072 0x5dc0a940a78246 0x31c279804f037a)))))) (q (q (q (q (q (w 0x13c2b0829d053e 0x17bc05685d50bfe 0x29c279809d0142 0x17e41e48207018e) (w 0xc401c843500fe 0xe6021805b048a 0x4d400d80870011 0x10c08380390b26)) (q (w 0x178c018805b000e 0x28c1e480a68073 0x1fc2fc8039009f 0x494018804300b6) (w 0xe60c185d48063 0x178a021c4e90001 0xc42f985d500ae 0x157c0ef840080b7))) (q (q (w 0x112c2b281eb0292 0x914106804d0baa 0xc407d84c300b6 0x17e41e480c280b7) (w 0x12ea03fc00101ee 0x76407e4087817a 0x4c0b880870802 0x6c414e829f0292)) (q (w 0x994104856503d6 0x1fc2f1820d0896 0x3ec26180b10a0e 0x4e2f7805b0062) (w 0x15e2fa80570a01 0x1342f180950089 0x105428385f500ae 0x17bc01880fb0986)))) (q (q (q (w 0x1363ca8300808b 0x1f0c34c864302f5 0xc7c00380110012 0x4c08d852f008a) (w 0x6fc078846e80af 0xdc405a821d0372 0xc2419983f107ea 0x10a420481d308ae)) (q (w 0x17f42ff8065107a 0x15dc2a780c70992 0x403085d50bde 0x17e202dc031020e) (w 0x178c00482bf09d2 0x130c008857d012a 0x11402d800701f6 0x167a008c01300ae))) (q (q (w 0xb242a9401384e6 0x15e08581ee808b 0x16e0fe816b0b61 0x16c2fc83c900ad) (w 0x157c05a85ef016e 0x7fc08c40578022 0x16e0b085b704b2 0x10402c40658baa)) (q (w 0x15c411981188083 0x1640ff825a80b3 0x17cc02cc5d50466 0x178a043c01100ff) (w 0x4842fa85fb01ca 0x17e428985e2812b 0x17bc04380948143 0x6cc223408780ae))))) (q (q (q (q (w 0x86410a820508ba 0xc94168837104de 0xd5c1ac82d305be 0x10441fc835d0e16) (w 0x10c2fc83c905fe 0x46c29780b10a7a 0x11042ff40958002 0x17540218391040a)) (q (w 0x1404a842f06da 0x442f780870002 0x1c6a021c0570062 0x1043be409583fe) (w 0x634004809b004a 0x341a585e30056 0x21c2f7801109d2 0x10c05885070242))) (q (q (w 0x131c02b80a100ae 0x22006c0430236 0x13dc00f40258d82 0x7e402844105ee) (w 0x7f43cc805b0101 0x27c34e8035004a 0x960fe839b0da2 0x1a6434e82d30099)) (q (w 0x46c297831f0f86 0x7c2ff402b8bf2 0xac00080610baa 0x942fc809d00fe) (w 0xc42f782450242 0x7e00680570022 0xc6422e8091023d 0x199434e829b01ce)))) (q (q (q (w 0x1b4404f8209085e 0x178c049839b0702 0x3408380a103fa 0x131c05885070022) (w 0x15c018801f0236 0x463038410801b 0x54a006c1250019 0x25a00fc1490892)) (q (w 0x9607d84c30f5e 0x167200ec0750039 0xae1eb83c30ebe 0x1752018c1a70ba9) (w 0x5942ea403582c2 0x10e0f485d48083 0x1752026c1a50ba9 0x56c2ea405782c6))) (q (q (w 0x1860fd85d480b7 0x175203ac6a50ba9 0xde42ea407f8eda 0x21e0ea85428103) (w 0x1752048c2cf0ba9 0x196c2ea40938b6e 0x26e05985d4812f 0x175204ec1d50575)) (q (w 0xb1c2ea409f8462 0x29e18b85d48143 0x1752056c3130ba9 0x15d42ea40af8a1e) (w 0x2de12885d48167 0x1752037c06f0ba9 0x75403340bd82ae 0x30e40085d480cf))))))) (q (q (q (q (q (q (w 0x1752062c1790ba9 0xeec2ea406b80d6 0x39616685d481c7 0x1752073c7070ba9) (w 0x4142ea40eb82b2 0x8601085d481e3 0x175203dc1d500f5 0xb4c00f4025804a)) (q (w 0x210c3098362803f 0x44c00b81310266 0x14f401781eb1022 0x14ac18040f38a0e) (w 0x1a6429e869d05a6 0xf2418f80110f86 0x19c36e82608023 0x2c4079826081fb))) (q (q (w 0x2b43b3881081e7 0x41638e80ad8082 0x22038c0710bf9 0x15f413080f30286) (w 0x342e18051048a 0x9142be85c301fa 0x3ce0068845001a 0x9a404c801f0341)) (q (w 0x46c29780c709f6 0x26600685c2803f 0xd402f80c50085 0x178c0008003000a) (w 0x3cc2f1405f81e6 0x17e02f813f018b 0x31200dc01b0001 0x442fc40f38002)))) (q (q (q (w 0x19a008c0f309d2 0x3bc36e81310026 0x44c00180050022 0x17c04c80f3022a) (w 0x66a001c0c50036 0xf0c1f786bb06ba 0x3dc3b886c107c2 0x11419c4011822a)) (q (w 0x1c40e7822505aa 0x64c143829f0bfa 0xbfc10383370bde 0xc2ff80110bf2) (w 0x31c264811b0a82 0x2d402f80fb0a92 0x26407980c5022a 0x4c41d2827a8023))) (q (q (w 0x96c12b85b102ba 0x110417b82050542 0x2d42ff842f0bde 0x4407981150226) (w 0x314001805f0132 0xd92001c0c50036 0xffc05d81af02ea 0x135c15084750486)) (q (w 0x2c4283811b0a82 0x14417e80088023 0x2640cd835d0d0a 0x2643a180030346) (w 0x1dc08580268007 0x1f3409c81088027 0xf0c066819b0cc2 0x45408983bf021a))))) (q (q (q (q (w 0x10542838001002e 0x1441b785ef0006 0x16c200dc099018a 0x153406485fb0022) (w 0x6c19a8009022a 0x26402885ef018a 0x198409c859e8023 0x1f3400dc6dd0dda)) (q (w 0x141c00885f9040e 0xc04c85ef082a 0x4402c80c48023 0x143400d80468023) (w 0x26406380030bde 0x3442240038022 0x3613e80038006 0x2c4283857d01d9))) (q (q (w 0xc429a81350006 0x8404b40118006 0x6e0018011060e 0x6c1c280bd0555) (w 0x4600180310022 0x11ba00dc14f0005 0xaa40e98333054e 0x1c422681cf0412)) (q (w 0x178c2fe85b10bfe 0x47426280b10a0e 0x121c16d84ae8043 0x10f4204816b0c96) (w 0x9e00180d7055e 0x1160c780110042 0x10240b5846109e9 0x35c1578285087a)))) (q (q (q (w 0x11401080478006 0x11a022c18f0022 0x440228135004e 0x1162be813c804f) (w 0x4d4023c0b10a0e 0x14d409a804480a3 0xc0588507004e 0x11610b8002804f)) (q (w 0xa02cc2030005 0x8bc00140318062 0x1c606b800280bf 0xa03bc0e10005) (w 0xa44001409981ba 0x2f606580028177 0xa062c0d90005 0xa4c00140c9819e))) (q (q (w 0x33614b80028197 0xa067c2950005 0xa6400140d7855e 0x37610f800281b3) (w 0xa070c12b0005 0x88c001404d809a 0x3be145800281db 0xa079c28f0005)) (q (w 0x1fc00140fd8416 0x41e3b9800280ff 0xa084c78f0005 0x21c00140818102) (w 0x2460488002810f 0xa04bc0970005 0x340cc410b8276 0x43e3f58002821b)))))) (q (q (q (q (q (w 0xa08cc38f0005 0x294001409d813a 0x27e04f8002814b 0xa050c0a10005) (w 0x76c001411f8dde 0x2be05780028243 0xa059c0b30005 0x2fc00140d381a6)) (q (w 0x48e0948002817f 0xa092c2db0005 0xaac00141298302 0x4c633780028257) (w 0xa006c00d001d 0x10cc001400f838a 0x4de0a280028267 0xa037c06f0005))) (q (q (w 0x1ac001405380a6 0x1a6034800280d7 0xa01fc03f0005 0x74400141398cee) (w 0x4f611c80028277 0xa0a0c3dd0005 0x39400140e381c6 0x3fe07f800281cb)) (q (w 0xa078c0f10005 0x23c00141438cea 0xde01b8002811f 0x51a001c5ab0005) (w 0x4f4085807580ea 0x178c02785c28217 0x18404d404f8bf2 0x9c01b804e80c3)))) (q (q (q (w 0x13a401f4027908e 0x17204dc001009f 0xca40498371040a 0x3ec2ae8001009a) (w 0x17405d825a80bb 0x19400080350bfe 0x9c008809b0002 0x401a80428023)) (q (w 0x92008c0270022 0xc01040258146 0x40c0104027831e 0xfe425781250692) (w 0x1fcc1d383c301b6 0x9c077804500fa 0x1ed4072801b031e 0x9e008801b0102))) (q (q (w 0x9a01ac7ff1021 0x6c0408035108e 0x15f401740278022 0x7ac063850d005f) (w 0x103407f4027804e 0x9c08b813501ae 0x4400d80810c72 0x33406b8050804f)) (q (w 0x35c0104027804e 0x178c01285c280a3 0x2143cc80258bf2 0x144067820501ca) (w 0x2041838091031e 0x204202ec011004e 0x17401280050762 0x63c02880cf040a))))) (q (q (q (q (w 0x9c04083070122 0x7ac01740258022 0x96063850d004a 0x52c0c380ab03c1) (w 0x15440c780250caa 0xc1c0138091023a 0x432012c0110102 0x6d441a826d0096)) (q (w 0x1442e1803b0112 0xa6c06b816f026a 0x4f40668137028e 0x244063850d004a) (w 0xc1c0088081004e 0x41c05c80d4804b 0x8242e185df0b4a 0x31c286829b01ae))) (q (q (w 0xdc03c85f8804f 0x31c2e185e30afa 0x35c03080a0805f 0xbc09a867101c6) (w 0x7ac01a4025804a 0x178c010844b01a6 0x44018818f00d6 0xdc2654021804a)) (q (w 0x2d4017c5c30bc6 0x8401280c709be 0xfe40314021908e 0x17ec00b836906b2) (w 0x10c004808d0476 0x2bc06581090242 0x46c0138515017e 0xc1c235830900d6)))) (q (q (q (w 0x1ffc0044017816a 0x1ac01381090086 0x840128011002e 0x1d406f812e802f) (w 0x2fc06581eb00b2 0x8400b8011004e 0x17c3ff8042806b 0x5c01a80270196)) (q (w 0x211c010806b0022 0x17ec05585f4802f 0x63c01885ff0bfa 0x5c008811d0aa2) (w 0xd628180908043 0x17e401683b10085 0x145406384df02e6 0x112c2da402d8236))) (q (q (w 0x42406881eb005a 0xd401080b5004e 0x440128017060e 0x31c26f802e8023) (w 0x211c01280b50022 0x5e09880118166 0x17e42fd83ff036d 0x45405e85b1016a)) (q (w 0x8600880f1002e 0x5c07880230905 0x1bc1ac835d0226 0x12ba011c01101d6) (w 0x51c2398809064e 0x4ac065805904a6 0x34401180350246 0x8401880eb0036)))))))) (q (q (q (q (q (q (w 0x2ec1c8401b802e 0x1ed408a8005085e 0x6c03580c301e2 0x6e0088021002e) (w 0x1ca010c1150021 0x14bc1e4808b0dda 0x178c01080bd0236 0x6c00b80f10bf2)) (q (w 0x2cc00887430022 0x39403081468023 0x614408401781c2 0x43c0a3401b80b6) (w 0x384063850d0036 0x6e067829b0022 0x860a3805b0071 0x44011c0e901c9))) (q (q (w 0xc09a4025847e 0x92001c0d90036 0x114010401b8062 0x8fc07080110036) (w 0x17e200dc0030062 0x5a433887cd040e 0x16407680f9002e 0x44026801b00be)) (q (w 0x52001c10b0006 0x17e400c85df0cce 0x8fc28e834b086a 0x39401480b50b86) (w 0xc018823f01ce 0xa401140158022 0xc4001823f0022 0xef41e1822c8037)))) (q (q (q (w 0x324010c0830b62 0xc00880a701ca 0x8e00d8031047e 0x8c2fc81730859) (w 0x46c26385150036 0xc400180b5002a 0x2b41c04015908e 0x170c132800c8037)) (q (w 0x6c2fc85e3018e 0x1c401485b101ca 0x3600a80110006 0x414072809f0041) (w 0x54008800301e6 0x642e1400d801a 0x2d400685f90bc6 0x11c006c8470006))) (q (q (w 0x4405b80a4802b 0xe00a800d0006 0xf402b8097047d 0x15c07e80110006) (w 0x10a001c0110006 0x440028041002e 0x3608a8002800b 0x44c08b87cd040d)) (q (w 0x2407c85f9000a 0x440068099018a 0x65a002c00301e2 0x2c428381eb0e86) (w 0x3a403f808d0dda 0x440048005016e 0xc0068099018a 0x170a001c011027e))))) (q (q (q (q (w 0x211c002c003031a 0x4602a8002801b 0x17ea00ac57f0005 0x17e400e80138026) (w 0xc0248649007e 0x5400684350696 0x1c0a18086802f 0xa400440198006)) (q (w 0x17e2003c0070032 0x1c024834b0026 0x8fc28e87570006 0x3400a8017086a) (w 0x54027800d0002 0x1e42385c3001a 0x3605e806d1061 0x184a009c115000d))) (q (q (w 0x189403380db0dda 0x4c03b80bd0afa 0x40200bc0070006 0x2d42fa85fb0c4a) (w 0x2400580bd00ee 0x1c0098099018a 0x2c07b803e8017 0x26403b80c50012)) (q (w 0x2e00380170026 0x45c003800d0221 0xb9400440078016 0x1c10d80530276) (w 0x1c00881288017 0x45c08f8126801b 0x1c03b800e8023 0x5e09685fa8027)))) (q (q (q (w 0x7ba00cc007006d 0x167c0e3801700ee 0x441eb85f50bc6 0x5400180190bf2) (w 0x5e0e3807a8023 0x4e00880130029 0x3d422f83a1095d 0x9ec047812b0482)) (q (w 0x3f412b809d02ba 0x2c00c80690002 0x4406e80030282 0x302000c013000e) (w 0x95c062883302fe 0xc09c808701fa 0x1c00880dd002a 0xac00f40018002))) (q (q (w 0x178c00c85f9086a 0x1c000834b0252 0xdc2fc400b8b3e 0x2c2cb8003002e) (w 0x1c000834b0252 0x2e01981188003 0x211c2e1800d0009 0x143768000800b)) (q (w 0x340f8812e801b 0x2c21740038006 0x20c405483bf00d2 0x4cc37681670226) (w 0x97413b8009028e 0x26403b80bd018a 0x3f40078257012a 0x1c002800301ba)))))) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h32 h48 h55 h56 h59 h61 h75 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1233 u96 96) u120 120),(R u48 Z2342 48),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u65 Z449 65),Z1453,(R (R Z2938 u59 59) u61 61),(R u65 Z449 65)⟩,⟨Z721,(R u98 Z1836 98),Z3595,Z721⟩,⟨(R u82 Z999 82),Z2093,Z3897,(R u82 Z999 82)⟩⟩,⟨⟨Z185,Z1277,(R (R u48 Z2458 48) u64 64),Z185⟩,⟨Z530,(R u32 Z1503 32),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z530⟩,⟨(R u32 Z785 32),Z1893,Z3670,(R u32 Z785 32)⟩,⟨Z1057,(R u98 Z2148 98),Z3940,Z1057⟩⟩,⟨⟨(R u7 Z302 7),(R u82 Z1329 82),(R (R Z2642 u119 119) u123 123),(R u7 Z302 7)⟩,⟨Z632,(R (R u32 Z1629 32) u64 64),Z3328,Z632⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3762,(R u82 Z906 82)⟩,⟨(R u18 Z1094 18),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3976,(R u18 Z1094 18)⟩⟩,⟨⟨Z379,(R u32 Z1399 32),Z2736,Z379⟩,⟨Z660,Z1780,Z3488,Z660⟩,⟨Z960,(R u48 Z2016 48),Z3854,Z960⟩,⟨(R (R Z1177 u95 95) u119 119),Z2276,Z4045,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1242,(R u126 Z2365 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z486,(R Z1473 u61 61),Z2958,Z486⟩,⟨(R u7 Z729 7),Z1852,Z3616,(R u7 Z729 7)⟩,⟨(R u82 Z1009 82),Z2102,Z3912,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1286 u81 81),Z2499,(R u7 (R u1 Z206 1) 7)⟩,⟨Z610,(R u32 Z1514 32),(R u128 (R u126 Z3215 126) 128),Z610⟩,⟨(R u48 Z792 48),(R Z1901 u97 97),Z3706,(R u48 Z792 48)⟩,⟨Z1065,(R u98 Z2157 98),Z3949,Z1065⟩⟩,⟨⟨(R u7 Z314 7),(R Z1363 u59 59),Z2647,(R u7 Z314 7)⟩,⟨Z646,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3339,Z646⟩,⟨Z917,(R u98 Z1950 98),Z3787,Z917⟩,⟨(R u82 Z1109 82),(R u60 (R u48 Z2229 48) 60),Z4018,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z400 u71 71),(R u60 Z1404 60),(R (R Z2750 u119 119) u125 125),(R Z400 u71 71)⟩,⟨Z666,Z1790,Z3496,Z666⟩,⟨(R Z964 u81 81),Z2041,Z3862,(R Z964 u81 81)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2300 u61 61),Z4055,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1260 u17 17),(R u63 (R u48 Z2388 48) 63),(R u7 (R u1 Z101 1) 7)⟩,⟨Z513,Z1490,(R Z2962 u123 123),Z513⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z1874 u33 33),Z3632,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨Z1027,(R Z2112 u97 97),Z3918,Z1027⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1302 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z227 65)⟩,⟨(R Z615 u75 75),(R u126 Z1545 126),(R u63 Z3246 63),(R Z615 u75 75)⟩,⟨Z804,(R u34 Z1910 34),Z3733,Z804⟩,⟨(R Z1074 u81 81),Z2174,(R (R Z3957 u56 56) u120 120),(R Z1074 u81 81)⟩⟩,⟨⟨(R u7 Z318 7),Z1369,(R (R (R Z2699 u114 114) u120 120) u124 124),(R u7 Z318 7)⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3427,Z651⟩,⟨Z936,(R Z1979 u55 55),Z3806,Z936⟩,⟨(R u82 Z1119 82),(R u48 Z2236 48),Z4028,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z404 u71 71),(R u60 (R u32 Z1412 32) 60),(R u126 Z2787 126),(R Z404 u71 71)⟩,⟨Z670,(R Z1796 u97 97),Z3524,Z670⟩,⟨(R u18 Z971 18),Z2064,Z3880,(R u18 Z971 18)⟩,⟨(R u32 Z1190 32),(R (R Z2323 u111 111) u125 125),Z4062,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z1268,(R u63 Z2396 63),(R (R Z139 u71 71) u75 75)⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R (R Z2990 u50 50) u62 62),Z522⟩,⟨Z778,Z1886,Z3642,Z778⟩,⟨(R Z1044 u17 17),(R u34 Z2119 34),Z3924,(R Z1044 u17 17)⟩⟩,⟨⟨Z275,(R u82 Z1319 82),(R (R Z2616 u55 55) u59 59),Z275⟩,⟨Z622,(R u63 (R u32 Z1562 32) 63),Z3321,Z622⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1917 34),Z3745,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1083 18),(R Z2196 u59 59),Z3969,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z323 7),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2724 u55 55) u61 61),(R u7 Z323 7)⟩,⟨Z656,(R Z1769 u33 33),Z3460,Z656⟩,⟨Z949,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3830,Z949⟩,⟨(R u7 Z1135 7),Z2253,Z4034,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1442 u96 96) u124 124),Z2920,(R u1 Z423 1)⟩,⟨Z695,(R u34 Z1811 34),Z3575,Z695⟩,⟨(R u18 Z984 18),Z2080,Z3884,(R u18 Z984 18)⟩,⟨Z1211,Z2329,(R (R Z4120 u56 56) u120 120),Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1234 u96 96) u120 120),(R Z2354 u62 62),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R Z1469 u61 61),Z2946,(R u65 Z450 65)⟩,⟨Z722,(R u98 Z1837 98),Z3596,Z722⟩,⟨(R u82 Z1000 82),Z2094,Z3900,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1280,(R (R u48 Z2459 48) u64 64),(R Z190 u66 66)⟩,⟨Z531,Z1506,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z531⟩,⟨(R u48 Z786 48),Z1894,Z3686,(R u48 Z786 48)⟩,⟨Z1058,(R u98 Z2151 98),Z3943,Z1058⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1331 82),(R Z2643 u119 119),(R u7 Z308 7)⟩,⟨Z633,(R (R u32 Z1630 32) u64 64),Z3333,Z633⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3763,(R u82 Z907 82)⟩,⟨(R u82 Z1103 82),Z2223,(R (R Z3977 u56 56) u120 120),(R u82 Z1103 82)⟩⟩,⟨⟨Z395,(R u32 Z1400 32),Z2745,Z395⟩,⟨Z663,Z1781,Z3489,Z663⟩,⟨Z961,(R u48 Z2020 48),Z3858,Z961⟩,⟨(R (R Z1178 u71 71) u119 119),Z2285,(R (R Z4046 u56 56) u120 120),(R (R Z1178 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1247,(R u126 Z2374 126),Z88⟩,⟨Z497,Z1478,(R (R Z2959 u123 123) u125 125),Z497⟩,⟨(R u7 Z735 7),Z1854,Z3618,(R u7 Z735 7)⟩,⟨(R u82 Z1011 82),Z2103,Z3913,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1293 18),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u7 (R u1 Z207 1) 7)⟩,⟨Z611,(R u126 Z1533 126),(R u128 (R u126 Z3216 126) 128),Z611⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1903 u97 97),Z3716,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1069,(R u98 Z2158 98),Z3950,Z1069⟩⟩,⟨⟨(R u7 Z315 7),(R Z1364 u59 59),(R u60 Z2655 60),(R u7 Z315 7)⟩,⟨Z647,(R u98 Z1735 98),Z3341,Z647⟩,⟨Z924,Z1958,Z3789,Z924⟩,⟨(R u82 Z1113 82),(R u48 Z2230 48),Z4022,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z401 u71 71),(R u32 Z1406 32),(R (R Z2752 u119 119) u125 125),(R Z401 u71 71)⟩,⟨Z667,Z1791,Z3498,Z667⟩,⟨(R Z966 u81 81),Z2044,Z3866,(R Z966 u81 81)⟩,⟨Z1182,(R Z2302 u61 61),Z4059,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1262,(R u63 (R u48 Z2390 48) 63),(R u1 Z102 1)⟩,⟨Z517,(R (R Z1495 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z517⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),(R Z1875 u33 33),Z3635,(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111)⟩,⟨Z1038,(R Z2114 u97 97),Z3919,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u65 Z237 65)⟩,⟨(R Z616 u75 75),(R u126 Z1546 126),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z616 u75 75)⟩,⟨Z805,(R u34 Z1911 34),Z3735,Z805⟩,⟨Z1076,(R Z2191 u59 59),Z3963,Z1076⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1388 u75 75) u95 95),Z2700,(R u7 Z319 7)⟩,⟨Z652,Z1746,Z3434,Z652⟩,⟨(R Z940 u17 17),(R (R Z2005 u111 111) u119 119),Z3816,(R Z940 u17 17)⟩,⟨(R u82 Z1121 82),(R u60 (R u48 Z2240 48) 60),Z4029,(R u82 Z1121 82)⟩⟩,⟨⟨Z406,(R u60 (R u32 Z1413 32) 60),(R u126 Z2788 126),Z406⟩,⟨Z671,(R u34 Z1800 34),Z3543,Z671⟩,⟨(R u18 Z972 18),Z2067,Z3881,(R u18 Z972 18)⟩,⟨(R u32 Z1196 32),(R (R Z2325 u111 111) u125 125),Z4104,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨Z172,Z1271,(R u63 Z2398 63),Z172⟩,⟨Z524,Z1500,(R u126 Z2997 126),Z524⟩,⟨(R u48 Z781 48),Z1887,Z3651,(R u48 Z781 48)⟩,⟨(R Z1046 u17 17),(R u34 Z2132 34),Z3929,(R Z1046 u17 17)⟩⟩,⟨⟨Z287,(R u82 Z1322 82),(R (R Z2620 u55 55) u59 59),Z287⟩,⟨Z628,(R u63 (R u32 Z1563 32) 63),Z3323,Z628⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1918 34),Z3756,(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1087 18),(R (R Z2217 u111 111) u123 123),Z3970,(R u18 Z1087 18)⟩⟩,⟨⟨Z353,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z353⟩,⟨Z657,Z1777,Z3463,Z657⟩,⟨Z950,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3835,Z950⟩,⟨(R Z1151 u55 55),Z2258,Z4038,(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1446 u96 96) u124 124),Z2922,(R u65 Z437 65)⟩,⟨Z716,(R u98 Z1826 98),Z3579,Z716⟩,⟨(R u18 Z985 18),Z2083,Z3885,(R u18 Z985 18)⟩,⟨Z1214,(R u48 Z2330 48),(R (R Z4129 u56 56) u120 120),Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,(R u126 Z2361 126),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R Z1470 u61 61),Z2947,(R u65 Z452 65)⟩,⟨Z723,(R u98 Z1839 98),Z3613,Z723⟩,⟨(R u82 Z1007 82),Z2096,Z3907,(R u82 Z1007 82)⟩⟩,⟨⟨Z194,(R Z1282 u81 81),(R (R u48 Z2460 48) u64 64),Z194⟩,⟨Z536,Z1508,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z536⟩,⟨(R u48 (R u32 Z787 32) 48),Z1898,Z3689,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1063,(R u98 Z2152 98),Z3944,Z1063⟩⟩,⟨⟨(R u7 Z309 7),Z1341,(R (R Z2645 u119 119) u123 123),(R u7 Z309 7)⟩,⟨Z634,(R (R u32 Z1631 32) u64 64),Z3335,Z634⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z3764,(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),(R u48 Z2224 48),Z3978,(R u82 Z1107 82)⟩⟩,⟨⟨Z398,(R u60 (R u32 Z1401 32) 60),(R (R Z2747 u119 119) u125 125),Z398⟩,⟨Z664,Z1782,Z3491,Z664⟩,⟨Z962,(R u48 Z2029 48),Z3860,Z962⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2297 u61 61),Z4053,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1248,(R u126 Z2375 126),(R u7 (R u1 Z99 1) 7)⟩,⟨Z498,Z1479,(R (R Z2960 u123 123) u125 125),Z498⟩,⟨Z747,Z1866,Z3619,Z747⟩,⟨(R u82 Z1012 82),Z2106,(R (R Z3914 u56 56) u120 120),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),Z2525,(R u65 Z225 65)⟩,⟨(R Z612 u75 75),(R u126 Z1535 126),(R u128 (R u126 Z3218 126) 128),(R Z612 u75 75)⟩,⟨(R u48 (R u32 Z796 32) 48),Z1905,Z3719,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1070 u81 81),(R u98 Z2161 98),Z3955,(R Z1070 u81 81)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1366 u59 59),(R u60 Z2656 60),(R u7 Z316 7)⟩,⟨Z648,(R u98 Z1736 98),Z3385,Z648⟩,⟨Z926,(R u7 Z1962 7),Z3794,Z926⟩,⟨(R u82 Z1114 82),(R u60 Z2233 60),Z4023,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z402 u71 71),(R u60 (R u32 Z1407 32) 60),Z2753,(R Z402 u71 71)⟩,⟨Z668,Z1792,Z3505,Z668⟩,⟨(R Z967 u81 81),(R (R Z2058 u112 112) u120 120),Z3868,(R Z967 u81 81)⟩,⟨(R u32 Z1184 32),Z2307,Z4060,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1265,(R u63 (R u48 Z2392 48) 63),(R u1 Z103 1)⟩,⟨Z518,(R (R Z1496 u95 95) u125 125),Z2965,Z518⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),Z1880,Z3639,(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111)⟩,⟨Z1039,(R Z2115 u97 97),Z3922,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),Z2594,(R u65 Z238 65)⟩,⟨Z618,(R u63 (R u32 Z1557 32) 63),Z3317,Z618⟩,⟨Z808,(R u34 Z1912 34),Z3737,Z808⟩,⟨(R u18 Z1077 18),(R Z2193 u59 59),Z3964,(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1389 u95 95) u123 123),Z2719,(R u7 Z320 7)⟩,⟨Z653,Z1754,Z3451,Z653⟩,⟨(R Z941 u17 17),(R (R Z2006 u71 71) u111 111),Z3817,(R Z941 u17 17)⟩,⟨Z1129,(R u48 Z2241 48),(R (R Z4030 u56 56) u120 120),Z1129⟩⟩,⟨⟨(R u1 Z420 1),Z1423,(R (R Z2802 u114 114) u120 120),(R u1 Z420 1)⟩,⟨Z690,(R u34 Z1802 34),Z3546,Z690⟩,⟨(R u18 Z981 18),Z2070,Z3882,(R u18 Z981 18)⟩,⟨(R u32 Z1199 32),(R (R Z2326 u111 111) u125 125),(R (R Z4110 u56 56) u120 120),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z175,Z1273,(R u63 Z2401 63),Z175⟩,⟨Z525,(R u32 Z1501 32),(R u126 Z2998 126),Z525⟩,⟨(R u32 Z783 32),Z1888,Z3661,(R u32 Z783 32)⟩,⟨Z1051,(R u34 Z2134 34),Z3934,Z1051⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),Z2636,(R Z296 u66 66)⟩,⟨Z630,(R u63 Z1569 63),Z3325,Z630⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1932 98),Z3758,(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1088 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3971,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z363 7),Z1394,Z2732,(R u7 Z363 7)⟩,⟨Z658,Z1778,Z3465,Z658⟩,⟨Z951,Z2011,Z3837,Z951⟩,⟨Z1156,(R (R Z2270 u112 112) u124 124),Z4039,Z1156⟩⟩,⟨⟨(R u65 Z440 65),Z1447,(R (R Z2933 u59 59) u61 61),(R u65 Z440 65)⟩,⟨Z719,(R u98 Z1827 98),Z3589,Z719⟩,⟨(R u82 Z997 82),(R Z2088 u33 33),Z3886,(R u82 Z997 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u48 Z2331 48),(R (R Z4154 u56 56) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1236,(R u126 Z2363 126),(R u65 Z28 65)⟩,⟨(R Z455 u75 75),(R Z1471 u61 61),Z2948,(R Z455 u75 75)⟩,⟨Z724,(R u98 Z1841 98),Z3614,Z724⟩,⟨(R u82 Z1008 82),Z2097,Z3908,(R u82 Z1008 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1285 u81 81),Z2488,(R u7 (R u1 Z205 1) 7)⟩,⟨Z588,(R u32 Z1512 32),(R u128 (R u126 Z3214 126) 128),Z588⟩,⟨(R u48 Z790 48),(R Z1900 u97 97),Z3691,(R u48 Z790 48)⟩,⟨Z1064,(R u98 Z2154 98),Z3945,Z1064⟩⟩,⟨⟨(R u7 Z310 7),Z1344,(R (R Z2646 u119 119) u123 123),(R u7 Z310 7)⟩,⟨Z645,(R u34 Z1720 34),Z3337,Z645⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1943 98),Z3774,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1108 82),(R u48 Z2228 48),Z4017,(R u82 Z1108 82)⟩⟩,⟨⟨Z399,(R u60 Z1403 60),(R (R Z2748 u119 119) u125 125),Z399⟩,⟨Z665,Z1789,Z3495,Z665⟩,⟨Z963,(R Z2034 u56 56),Z3861,Z963⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2299 u61 61),Z4054,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1259 u17 17),(R u63 (R u48 Z2385 48) 63),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z510 u66 66),Z1481,(R (R Z2961 u123 123) u125 125),(R Z510 u66 66)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1867,Z3620,(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨Z1023,Z2109,Z3915,Z1023⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z226 65)⟩,⟨(R Z613 u75 75),(R u126 Z1536 126),(R u126 (R Z3228 u125 125) 126),(R Z613 u75 75)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1906 34),Z3722,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1072 u81 81),Z2170,Z3956,(R Z1072 u81 81)⟩⟩,⟨⟨(R u7 Z317 7),(R Z1367 u59 59),(R (R Z2670 u50 50) u56 56),(R u7 Z317 7)⟩,⟨Z650,(R u98 Z1739 98),Z3397,Z650⟩,⟨Z935,(R u7 Z1965 7),Z3803,Z935⟩,⟨(R u82 Z1115 82),(R u60 (R u48 Z2235 48) 60),Z4024,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z403 u71 71),(R u32 Z1411 32),(R (R (R Z2779 u50 50) u56 56) u62 62),(R Z403 u71 71)⟩,⟨Z669,(R Z1795 u97 97),Z3517,Z669⟩,⟨Z970,(R (R Z2063 u112 112) u120 120),Z3875,Z970⟩,⟨(R u32 Z1187 32),Z2320,(R (R Z4061 u56 56) u120 120),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1267,(R u63 Z2394 63),(R u65 Z130 65)⟩,⟨Z519,(R (R Z1497 u95 95) u125 125),(R u60 Z2969 60),Z519⟩,⟨Z777,Z1881,Z3641,Z777⟩,⟨Z1043,Z2117,Z3923,Z1043⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),(R u65 Z239 65)⟩,⟨Z621,(R u63 (R u32 Z1560 32) 63),Z3318,Z621⟩,⟨Z814,(R u34 Z1916 34),Z3739,Z814⟩,⟨(R u18 Z1081 18),(R Z2195 u59 59),Z3965,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z321 7),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2722 u55 55) u61 61),(R u7 Z321 7)⟩,⟨Z654,Z1763,Z3456,Z654⟩,⟨Z948,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3823,Z948⟩,⟨(R u7 Z1132 7),(R u60 (R u48 Z2242 48) 60),Z4031,(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z421 1),Z1428,Z2912,(R u1 Z421 1)⟩,⟨Z694,(R u34 Z1810 34),Z3560,Z694⟩,⟨(R u18 Z983 18),Z2076,Z3883,(R u18 Z983 18)⟩,⟨(R Z1205 u56 56),(R (R Z2328 u111 111) u125 125),Z4114,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨Z184,Z1274,(R (R u48 Z2456 48) u64 64),Z184⟩,⟨Z529,(R u32 Z1502 32),(R (R Z3015 u114 114) u124 124),Z529⟩,⟨(R u48 Z784 48),Z1892,Z3665,(R u48 Z784 48)⟩,⟨Z1053,(R u98 Z2145 98),(R (R Z3936 u56 56) u120 120),Z1053⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),(R Z298 u66 66)⟩,⟨Z631,(R u63 Z1572 63),Z3327,Z631⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1936 98),Z3760,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1089 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3975,(R u18 Z1089 18)⟩⟩,⟨⟨Z369,(R u32 Z1395 32),Z2733,Z369⟩,⟨Z659,Z1779,Z3467,Z659⟩,⟨Z952,(R u48 Z2013 48),Z3848,Z952⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2275 u112 112) u124 124),Z4040,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z441 65),Z1452,(R (R Z2935 u59 59) u61 61),(R u65 Z441 65)⟩,⟨Z720,(R u98 Z1828 98),Z3591,Z720⟩,⟨(R u82 Z998 82),Z2091,Z3896,(R u82 Z998 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u48 Z2333 48),(R (R Z4158 u56 56) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
