import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 6863008549520194945170) (lf 129207851638955) (lf 126454038577176)) (node (lf 15944596496403) (lf 1441222253529661472) (lf 139104664576181) (lf 128654538260526)) (node (lf 2214846491) (lf 1974477) (lf 3309863) (lf 16107044965)) (node (lf 32438613270539) (lf 14698561738) (lf 3441003) (lf 32438613270539))) (node (node (lf 11208417415) (lf 170427993702422) (lf 132507057873101) (lf 138548935098396)) (node (lf 47830836371475) (lf 98530627489893313900199942) (lf 14020102025498824900668) (lf 138550679928886)) (node (lf 2214830097) (lf 133605092925651) (lf 3506487) (lf 136355683172466)) (node (lf 4094009387) (lf 106994141352965631956762658) (lf 3252619) (lf 4094009387))) (node (node (lf 13624500363) (lf 12550824091) (lf 16175177905) (lf 138549069316126)) (node (lf 1261025489527685128) (lf 99739700883462732043010058) (lf 3162371) (lf 15435874371)) (node (lf 1482921) (lf 2007253) (lf 3227973) (lf 1482921)) (node (lf 11879702699) (lf 1612345298024710182) (lf 3441023) (lf 11879702699))) (node (node (lf 9961593105863934033926) (lf 139100906021021) (lf 134156727763122) (lf 15704809578)) (node (lf 120407194837147) (lf 15906480331) (lf 3375385) (lf 14362124374)) (node (lf 127005875298439) (lf 1761433) (lf 3391835) (lf 127005875298439)) (node (lf 132503030849705) (lf 108807751456828358694338600) (lf 126453501706256) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 4094074931) (lf 129758144315562) (lf 136349643374616)) (node (lf 954862087250813074) (lf 811075) (lf 139104664330421) (lf 138550143057966)) (node (lf 52228882915351) (lf 131955221430416) (lf 3359023) (lf 128658296356966)) (node (lf 58827026554891) (lf 120410617757850) (lf 3342701) (lf 58827026554891))) (node (node (lf 22541666230281) (lf 828762948696850582) (lf 139104396091565) (lf 100066161770526)) (node (lf 47832447049751) (lf 127008023044231) (lf 16980541628) (lf 119859250413626)) (node (lf 417827) (lf 133605361377491) (lf 3440955) (lf 417827)) (node (lf 15906218155) (lf 133056343859362) (lf 3449251) (lf 15906218155))) (node (node (lf 5301739531) (lf 4094124085) (lf 64329148555315) (lf 12482723875)) (node (lf 50031738724379) (lf 120410282221707) (lf 3260675) (lf 16643981379)) (node (lf 30239724216359) (lf 47834326425623) (lf 3211591) (lf 30239724216359)) (node (lf 3288719405) (lf 127558852591782) (lf 83572547584016) (lf 3288719405))) (node (node (lf 3422740499) (lf 1532087) (lf 66528306159669) (lf 16643981347)) (node (lf 120407194820755) (lf 5302214727) (lf 3277083) (lf 133055269191766)) (node (lf 7046766631) (lf 2039961) (lf 3162467) (lf 7046766631)) (node (lf 63225610018867) (lf 136904835915945) (lf 136349106503696) (lf 63225610018867)))) (node (node (node (lf 1335443) (lf 12685058227) (lf 62129722712109) (lf 100066027552796)) (node (lf 47830433718291) (lf 1745101) (lf 1693423836756607080) (lf 117659958689846)) (node (lf 18144022470681) (lf 63227623530515) (lf 3211569) (lf 138553901154406)) (node (lf 90068884532266470469812234) (lf 6376087631) (lf 3457393) (lf 90068884532266470469812234))) (node (node (lf 352267) (lf 33539064487963) (lf 1135039063399170220) (lf 117658348077086)) (node (lf 118208171532435) (lf 7047028807) (lf 1056863) (lf 131953878499386)) (node (lf 1466531) (lf 981902380739747986) (lf 3350935) (lf 1466531)) (node (lf 15906349229) (lf 893029) (lf 3375485) (lf 15906349229))) (node (node (lf 5301985297) (lf 68723570860085) (lf 1666395641519816754) (lf 13825761358)) (node (lf 50029859659787) (lf 129207314768011) (lf 3350935) (lf 13825253454)) (node (lf 56628540137479) (lf 12617996332616565440534) (lf 3457359) (lf 56628540137479)) (node (lf 62125695688721) (lf 62129454243913) (lf 95667175669776) (lf 62125695688721))) (node (node (lf 10403094675) (lf 1499295) (lf 68727597867093) (lf 100067235512366)) (node (lf 6862900449933387776138) (lf 13893198023) (lf 3522847) (lf 126458467762266)) (node (lf 12416524455) (lf 51133398278171) (lf 3424615) (lf 12416524455)) (node (lf 63225610002451) (lf 59930565173291) (lf 10939990040) (lf 63225610002451)))) (node (node (node (lf 319495) (lf 16443220149) (lf 68727060930605) (lf 119857237147676)) (node (lf 30238247673863) (lf 56630687948871) (lf 16712114409) (lf 128655075131446)) (node (lf 2214846489) (lf 63228026183699) (lf 3359031) (lf 138554169589866)) (node (lf 129205167022219) (lf 6375989279) (lf 3391859) (lf 129205167022219))) (node (node (lf 5033517067) (lf 1414162721943142426) (lf 13577380161132188991536) (lf 128653464518686)) (node (lf 7896026202252887867526) (lf 58829979639883) (lf 1056893) (lf 13825065027)) (node (lf 1384611) (lf 7852433491) (lf 3506497) (lf 1384611)) (node (lf 3288719403) (lf 57731273252903) (lf 3539325) (lf 3288719403))) (node (node (lf 3154370567) (lf 8389107757) (lf 134706483716275) (lf 14631067738)) (node (lf 85232590831888008332066826) (lf 6241755211) (lf 3547567) (lf 133054732320846)) (node (lf 127005875314855) (lf 1761493) (lf 3424599) (lf 127005875314855)) (node (lf 7583703081) (lf 57731273269289) (lf 113259361976336) (lf 7583703081))) (node (node (lf 14161207443) (lf 175930450870320) (lf 139104933028083) (lf 117659421818926)) (node (lf 103364630364300) (lf 13893214353) (lf 3309861) (lf 136354072559706)) (node (lf 15637815465) (lf 12765570287955625001034) (lf 3211625) (lf 15637815465)) (node (lf 133603213615283) (lf 1630362445917274154) (lf 10201096216) (lf 133603213615283))))) (node (node (node (node (lf 548875) (lf 8929061900174174208146) (lf 129758144512202) (lf 128653061865496)) (node (lf 29139004497941) (lf 581699) (lf 134706483601589) (lf 131953073193006)) (node (lf 2214846487) (lf 1679505) (lf 3162411) (lf 16241279077)) (node (lf 58827831877675) (lf 120410617757850) (lf 3457387) (lf 58827831877675))) (node (node (lf 13356032135) (lf 170427993604118) (lf 139104127639757) (lf 10603487262)) (node (lf 47832446984211) (lf 127008023109831) (lf 14020102025498287898684) (lf 12482797626)) (node (lf 2214797329) (lf 133605361361107) (lf 3522871) (lf 138554706460786)) (node (lf 4094042157) (lf 106994141370980030466244642) (lf 3375481) (lf 4094042157))) (node (node (lf 95118293082253) (lf 12550758555) (lf 132506990739632) (lf 11677319203)) (node (lf 1269787) (lf 120410416455883) (lf 3187075) (lf 15704342595)) (node (lf 1482925) (lf 1745045) (lf 3260741) (lf 1482925)) (node (lf 11879702695) (lf 127008828350631) (lf 3473791) (lf 11879702695))) (node (node (lf 3288604689) (lf 139100905971869) (lf 133605831098546) (lf 16107044899)) (node (lf 120407060603027) (lf 1941709) (lf 3424537) (lf 126458199326806)) (node (lf 6715398561535624495238) (lf 16711868569) (lf 3490139) (lf 6715398561535624495238)) (node (lf 132503030800529) (lf 108807751488355205353373736) (lf 128652524994576) (lf 132503030800529)))) (node (node (node (lf 1335431) (lf 7852171315) (lf 129207784521898) (lf 138548666662936)) (node (lf 1237015) (lf 598083) (lf 1117027414004367540) (lf 102266795671606)) (node (lf 10551960966121102983190) (lf 1728595) (lf 3440943) (lf 131956831289446)) (node (lf 58827831861259) (lf 68725718605909) (lf 3285391) (lf 58827831861259))) (node (node (lf 40133852274697) (lf 1116994424494424216) (lf 139104127393965) (lf 102265185058846)) (node (lf 47832446984199) (lf 117661570228358) (lf 16980476092) (lf 12483076154)) (node (lf 811043) (lf 120410953375891) (lf 3473723) (lf 811043)) (node (lf 12685025453) (lf 133056612294818) (lf 3473785) (lf 12685025453))) (node (node (lf 2080514055) (lf 4094124077) (lf 64329148424243) (lf 12483584058)) (node (lf 32437673615379) (lf 129207314800843) (lf 3285391) (lf 16912449603)) (node (lf 56628540153895) (lf 1540282755446358086) (lf 3342663) (lf 56628540153895)) (node (lf 3288719401) (lf 127008761233574) (lf 85771570872336) (lf 3288719401))) (node (node (lf 5570224147) (lf 1532079) (lf 68727329415253) (lf 16644333688)) (node (lf 120407194820747) (lf 6375989323) (lf 3359007) (lf 136353804124246)) (node (lf 3288670217) (lf 136353804877976) (lf 3309923) (lf 3288670217)) (node (lf 63225475784723) (lf 136905372803241) (lf 138548129792016) (lf 63225475784723)))) (node (node (node (lf 89070240874630) (lf 16443154611) (lf 68726792478765) (lf 102265050841116)) (node (lf 17044108140551) (lf 1736908) (lf 1693423836756607080) (lf 119858981978166)) (node (lf 18144022470673) (lf 63228026216531) (lf 3162419) (lf 131957099724906)) (node (lf 129205167038635) (lf 6376087583) (lf 3482023) (lf 129205167038635))) (node (node (lf 614411) (lf 1414163272303001642) (lf 1974385) (lf 119857371365406)) (node (lf 118209782145171) (lf 1663051) (lf 25636634718) (lf 133053390143546)) (node (lf 1859747) (lf 1089988771796639890) (lf 3375425) (lf 1859747)) (node (lf 15906218125) (lf 958565) (lf 3391869) (lf 15906218125))) (node (node (lf 3154370571) (lf 68723570860061) (lf 1666395641519685682) (lf 14362001443)) (node (lf 50031738740763) (lf 981897982156300426) (lf 3449251) (lf 126457662455886)) (node (lf 88858040197222780681601030) (lf 14430134471) (lf 3490127) (lf 88858040197222780681601030)) (node (lf 3288702993) (lf 62129454243881) (lf 100065222246416) (lf 3288702993))) (node (node (lf 12013707411) (lf 1433759) (lf 68727597867061) (lf 102266258800686)) (node (lf 1286173) (lf 13893189830) (lf 3178789) (lf 128657491050586)) (node (lf 15637749927) (lf 52232909905947) (lf 3457383) (lf 15637749927)) (node (lf 63225878437907) (lf 58830516477995) (lf 95667712540696) (lf 63225878437907)))) (node (node (node (lf 581639) (lf 1499191) (lf 62129722466349) (lf 128653330300956)) (node (lf 47830433718279) (lf 47834057990151) (lf 136905574121656) (lf 131953610063926)) (node (lf 2214846481) (lf 102157552558725185994768402) (lf 3408183) (lf 133057014022256)) (node (lf 6862972516324592599178) (lf 1859683) (lf 3424627) (lf 6862972516324592599178))) (node (node (lf 10403029131) (lf 12685107379) (lf 1657395039200706608) (lf 131951999451166)) (node (lf 7896026205551489900678) (lf 50033081278475) (lf 8658034801) (lf 14362001475)) (node (lf 1417379) (lf 7852499029) (lf 3522881) (lf 1417379)) (node (lf 3288719399) (lf 1612345848116297798) (lf 3359103) (lf 3288719399))) (node (node (lf 5301854215) (lf 8389107741) (lf 134706483585203) (lf 15435874339)) (node (lf 85232590957988797898440714) (lf 7315497035) (lf 3383707) (lf 136353267253326)) (node (lf 127004935774343) (lf 16711868629) (lf 3473751) (lf 127004935774343)) (node (lf 7583703057) (lf 66528037642313) (lf 117657408552976) (lf 7583703057))) (node (node (lf 12013756563) (lf 175930450870304) (lf 136905641320661) (lf 119858445107246)) (node (lf 103364630315148) (lf 1974479) (lf 3326245) (lf 138553095848026)) (node (lf 1400875) (lf 12765570287955624935450) (lf 3342697) (lf 1400875)) (node (lf 133603213631667) (lf 1630361895557480490) (lf 113259898847256) (lf 133603213631667))))) (node (node (node (node (lf 9518817198302440800262) (lf 8929061901273685835922) (lf 129758144512170) (lf 131951596797976)) (node (lf 46731190542357) (lf 614467) (lf 139104933028053) (lf 133052584837166)) (node (lf 52229017165847) (lf 16174915729) (lf 3244331) (lf 16643981413)) (node (lf 32438747488267) (lf 14698561690) (lf 3178861) (lf 32438747488267))) (node (node (lf 891803995751907463) (lf 1396146124410372118) (lf 139104127639725) (lf 10940039198)) (node (lf 30238650327047) (lf 118211393151111) (lf 16980541676) (lf 113262180548666)) (node (lf 319523) (lf 120410819158163) (lf 3359035) (lf 138555109113976)) (node (lf 7315267629) (lf 133606435250403) (lf 3408249) (lf 7315267629))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 1990771) (lf 11678277678)) (node (lf 32437673631771) (lf 129206509478091) (lf 3195139) (lf 16107044931)) (node (lf 98967590600866) (lf 1761367) (lf 3293509) (lf 98967590600866)) (node (lf 96768768688294) (lf 127558852821190) (lf 3506559) (lf 96768768688294))) (node (node (lf 1812111379) (lf 139100905906333) (lf 2007157) (lf 16107462768)) (node (lf 120407060603019) (lf 1679501) (lf 3490073) (lf 128657222615126)) (node (lf 1384489) (lf 2040021) (lf 3318163) (lf 1384489)) (node (lf 1466419) (lf 136905372803303) (lf 131951059927056) (lf 1466419)))) (node (node (node (lf 1204363) (lf 4094074901) (lf 1941613) (lf 86871887822876)) (node (lf 17044108140563) (lf 630857) (lf 1135043461982617780) (lf 12214362166)) (node (lf 10671579287) (lf 50033618231379) (lf 3457327) (lf 133056342933606)) (node (lf 90067113590792198824411146) (lf 68725718605901) (lf 3375473) (lf 90067113590792198824411146))) (node (node (lf 1138699) (lf 1531963) (lf 1080994218401956012) (lf 10603749406)) (node (lf 84022336846697872777953286) (lf 126457663250566) (lf 139104597409980) (lf 126456320278586)) (node (lf 1368227) (lf 133605092909203) (lf 3522875) (lf 1368227)) (node (lf 15906250925) (lf 827491) (lf 3187075) (lf 15906250925))) (node (node (lf 3154370577) (lf 4094124061) (lf 63228563054643) (lf 548899)) (node (lf 50029859659795) (lf 120410416439435) (lf 3293443) (lf 117661569302606)) (node (lf 30239724199943) (lf 1540282755446358038) (lf 3244363) (lf 30239724199943)) (node (lf 3288719377) (lf 1908841) (lf 86871082516496) (lf 3288719377))) (node (node (lf 3422773267) (lf 1532063) (lf 68727329415221) (lf 16912449571)) (node (lf 120409073901723) (lf 6375989319) (lf 3440927) (lf 138552827412566)) (node (lf 7046832169) (lf 1794139) (lf 3342691) (lf 7046832169)) (node (lf 32439284424723) (lf 136355549880488) (lf 85772107743256) (lf 32439284424723)))) (node (node (node (lf 73735) (lf 12685090997) (lf 59930564993069) (lf 113260167282716)) (node (lf 30238650343447) (lf 1630279) (lf 206716776947828) (lf 12214640694)) (node (lf 2214846493) (lf 50033618214931) (lf 3277107) (lf 133056611369066)) (node (lf 129205167055019) (lf 6376054863) (lf 3539313) (lf 129205167055019))) (node (node (lf 2885902347) (lf 1414163272303001626) (lf 62129722695729) (lf 10604027934)) (node (lf 118209782145159) (lf 50033081294923) (lf 8658067577) (lf 136351925076026)) (node (lf 368681) (lf 1744981) (lf 3440961) (lf 368681)) (node (lf 1433647) (lf 1892455) (lf 3416479) (lf 1433647))) (node (node (lf 5301854219) (lf 4094074909) (lf 1666395090623021106) (lf 14362632278)) (node (lf 50031738707987) (lf 1053955576194228362) (lf 3482023) (lf 128656685744206)) (node (lf 88859811084653856798556166) (lf 14430134423) (lf 3342675) (lf 88859811084653856798556166)) (node (lf 7583703085) (lf 66527500755017) (lf 102264245534736) (lf 7583703085))) (node (node (lf 14161191059) (lf 102266796621982) (lf 112434528969722038816768052) (lf 11677491246)) (node (lf 86321998758028) (lf 1695949) (lf 3195173) (lf 131956025983066)) (node (lf 12416589993) (lf 52232909840411) (lf 3539303) (lf 12416589993)) (node (lf 92487031301390908245950482) (lf 1630362445917470794) (lf 100065759117336) (lf 92487031301390908245950482)))) (node (node (node (lf 2617434119) (lf 30239992635415) (lf 110016824881924623227781164) (lf 131951865233436)) (node (lf 47832447000599) (lf 56630151012359) (lf 2072701) (lf 133053121708086)) (node (lf 18143888220177) (lf 102158438002440724053245970) (lf 3424567) (lf 136355548954736)) (node (lf 8633913990596238000266) (lf 63229100089443) (lf 3277173) (lf 8633913990596238000266))) (node (node (lf 11476885643) (lf 103916399648939) (lf 1657395039200673840) (lf 133051511095326)) (node (lf 1253401) (lf 58829174300683) (lf 1056889) (lf 14630469699)) (node (lf 1482915) (lf 1745107) (lf 3547567) (lf 1482915)) (node (lf 3154468903) (lf 1612345848116297766) (lf 3383707) (lf 3154468903))) (node (node (lf 5301985287) (lf 95509714816837451367415836) (lf 134156727894226) (lf 15436374118)) (node (lf 87421711769747) (lf 7315628109) (lf 3244303) (lf 138552290541646)) (node (lf 127005875364007) (lf 14430150809) (lf 3490135) (lf 127005875364007)) (node (lf 91882494582086001678942224) (lf 66528037642281) (lf 119856431841296) (lf 91882494582086001678942224))) (node (node (lf 14161240211) (lf 1441222253529661472) (lf 136905641320629) (lf 11677769774)) (node (lf 1302559) (lf 1695889) (lf 3162407) (lf 15435874405)) (node (lf 32438747504683) (lf 12765570287405265141786) (lf 3359083) (lf 32438747504683)) (node (lf 133602945163411) (lf 130307900334283) (lf 117657945423896) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 1482805) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 117108525670547) (lf 680003) (lf 139104933028021) (lf 136351119769646)) (node (lf 2080595991) (lf 1974417) (lf 3309867) (lf 16912449637)) (node (lf 58827831894059) (lf 14698496154) (lf 3244397) (lf 58827831894059))) (node (node (lf 13745036271623) (lf 12282388631) (lf 139104396091597) (lf 95668115193886)) (node (lf 47830836371463) (lf 127007486173319) (lf 139104597409980) (lf 117660227125306)) (node (lf 352291) (lf 133604958691475) (lf 3391803) (lf 352291)) (node (lf 12684992683) (lf 128658297348258) (lf 3424633) (lf 12684992683))) (node (node (lf 2080514059) (lf 1548349) (lf 64329148555347) (lf 12214255651)) (node (lf 50029859676187) (lf 129207314784459) (lf 3227907) (lf 16241279043)) (node (lf 1368103) (lf 52232641470487) (lf 3342661) (lf 1368103)) (node (lf 1450033) (lf 127558852821158) (lf 3539327) (lf 1450033))) (node (node (lf 1812127763) (lf 851282596235411612) (lf 68727597867123) (lf 16241279011)) (node (lf 120409073885339) (lf 1695823) (lf 3244315) (lf 131955757547606)) (node (lf 3288670247) (lf 1745049) (lf 3514795) (lf 3288670247)) (node (lf 32439284441139) (lf 132506789404841) (lf 133050571571216) (lf 32439284441139)))) (node (node (node (lf 1335435) (lf 7852236853) (lf 68727060930667) (lf 95667980976156)) (node (lf 30238247673875) (lf 11953940565911115726914) (lf 2039929) (lf 113261912113206)) (node (lf 10671571094) (lf 63227757764691) (lf 3522863) (lf 136354877866086)) (node (lf 90068884478223274941366282) (lf 6376087639) (lf 3441009) (lf 90068884478223274941366282))) (node (node (lf 221195) (lf 33539064487979) (lf 1135037413930401964) (lf 113260301500446)) (node (lf 118209782161559) (lf 126458200121478) (lf 139104597409980) (lf 128655343566906)) (node (lf 1400995) (lf 133605361344659) (lf 3277117) (lf 1400995)) (node (lf 12684992653) (lf 860261) (lf 3219847) (lf 12684992653))) (node (node (lf 5301854225) (lf 8389107771) (lf 1666395641519816786) (lf 13825064995)) (node (lf 32437673615371) (lf 129206509461643) (lf 3326211) (lf 119860592590926)) (node (lf 56628540203047) (lf 1540282755446259734) (lf 3342667) (lf 56628540203047)) (node (lf 7583703087) (lf 66528037642343) (lf 9663963152) (lf 7583703087))) (node (node (lf 5570256915) (lf 1499311) (lf 64329148440629) (lf 16912769148)) (node (lf 120409073868947) (lf 1504253957890457670) (lf 3490079) (lf 14630559834)) (node (lf 11879653543) (lf 51133398278219) (lf 3359079) (lf 11879653543)) (node (lf 63225878470707) (lf 1925227) (lf 86871619387416) (lf 63225878470707)))) (node (node (node (lf 188423) (lf 16443187381) (lf 68727060930637) (lf 117658213859356)) (node (lf 47830836387863) (lf 47834058006599) (lf 206716776947816) (lf 126456051843126)) (node (lf 18144022437905) (lf 63227757748243) (lf 3309875) (lf 136355146301546)) (node (lf 129204361715851) (lf 6376054815) (lf 3359091) (lf 129204361715851))) (node (node (lf 5033385995) (lf 1414163272302936090) (lf 1657395039200706664) (lf 126454441230366)) (node (lf 7896026205551489900690) (lf 58829174317131) (lf 8658067569) (lf 138550948364346)) (node (lf 10773348927599370633250) (lf 6241820755) (lf 3473729) (lf 10773348927599370633250)) (node (lf 26941189349415) (lf 57731273482279) (lf 3441021) (lf 26941189349415))) (node (node (lf 5301985291) (lf 8389107765) (lf 134706483716307) (lf 14630469667)) (node (lf 50031738707979) (lf 1679437) (lf 3514795) (lf 131955220676686)) (node (lf 127005338443943) (lf 118211594469526) (lf 3359063) (lf 127005338443943)) (node (lf 3288670225) (lf 66527500754985) (lf 9664225296) (lf 3288670225))) (node (node (lf 10403111059) (lf 4094042145) (lf 112434676557187076642734132) (lf 113261375242286)) (node (lf 103364630364308) (lf 16174932173) (lf 3260709) (lf 133055537627226)) (node (lf 11879653513) (lf 50033349713947) (lf 3178857) (lf 11879653513)) (node (lf 92487031319405306755432466) (lf 1630362445917470762) (lf 102264782405656) (lf 92487031319405306755432466)))) (node (node (node (lf 4764917767) (lf 170427993702438) (lf 139104396091627) (lf 136349911810076)) (node (lf 30238650327059) (lf 56630687883271) (lf 68727329366077) (lf 136351656640566)) (node (lf 2214830105) (lf 120410953392339) (lf 3473719) (lf 138554572243056)) (node (lf 3288703019) (lf 106993846205060452603936802) (lf 3342709) (lf 3288703019))) (node (node (lf 13624369291) (lf 103916399583387) (lf 16175177961) (lf 136350046027806)) (node (lf 1261025489527685140) (lf 58829979607051) (lf 1056881) (lf 827459)) (node (lf 1417385) (lf 16443416787) (lf 3178821) (lf 1417385)) (node (lf 1360113478899417126) (lf 1612345848116068390) (lf 3408255) (lf 1360113478899417126))) (node (node (lf 5301985311) (lf 139100906021045) (lf 134156727894194) (lf 15704342563)) (node (lf 87421711769739) (lf 1679563) (lf 3277079) (lf 119861129461846)) (node (lf 127005338427527) (lf 2040023) (lf 3539287) (lf 127005338427527)) (node (lf 97318524493969) (lf 108807456308923179341512744) (lf 9664503824) (lf 97318524493969))) (node (node (lf 14161436819) (lf 175930450772000) (lf 139104664576213) (lf 126455514972206)) (node (lf 18144022454295) (lf 16174932113) (lf 3211559) (lf 15704342629)) (node (lf 58827026571307) (lf 120410684874907) (lf 3391851) (lf 58827026571307)) (node (lf 133603213598867) (lf 130307900334251) (lf 119856968712216) (lf 133603213598867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9e0ed81cf0ba1 0x13aa2b7c5bd0add 0x16a428544eb8b7a 0x1cae2de85328e53) (w 0x14ea396c0d30215 0x16a42d3453b89b2 0x163a398c5350e5f 0x9fa2d3c5a70b52)) (q (w 0xe941e2473383b6 0x1cde2de85088e6b 0x12ca39cc3cf0921 0x168a39dc4db0b76) (w 0x16f42dd473d8b7a 0x1d062b785a28e7f 0x13e2292c5bd0a49 0xa3c09b85450aca))) (q (q (w 0x1d0e26a85728a8b 0x1cfc2d147458782 0x1d1e39c84b30e7f 0x1462284c72b0a11) (w 0xb2c1c0473d8e7a 0x1d2e0b983ec8e93 0xa4a3a6c2a505e5 0x16f42c6474f85be)) (q (w 0x1d4e17c82928ea3 0x6fa3aac4d909e1 0x73c13f4757829e 0x1d6e2e284b28eb3) (w 0x13c425984d90b8d 0x1d76126861c89e3 0x4a3afc74f05e5 0x144a0ffc13103fe)))) (q (q (q (w 0x93c13c45138b5a 0x1d8e10b848c8ec3 0x1d9624b85a70871 0x1d3a3b3c5250a65) (w 0xe1c1c28769867a 0x1db623c84608ed7 0x16c23b7c6550025 0x164c2a8477189b6)) (q (w 0x154e2b385528ee7 0x18ca269c4d30a39 0x16d42934775871e 0x196632c80128a4f) (w 0x1dde37d838f0dd9 0x4a337c66f0025 0x1704259464b8c96 0x1dee17a82928ef3))) (q (q (w 0xb0c1c3477d86ce 0x1e061ae82928eff 0x1e0e1c883950dbd 0x1bb2286c4d50a19) (w 0x1b323c2c641072e 0x18c23c3c62f072e 0x1e1e3c38399072a 0x1e26348838f0d25)) (q (w 0x125228cc5bd0a31 0x1464299478b8e62 0x8d23c7c2230f1b 0x1d3c1c0479183ca) (w 0x1e562d485588f27 0x16f42ab479789da 0x13b23ccc5a30aaf 0xb8c252479b89a6))))) (q (q (q (q (w 0x143e26c850e8f3b 0x13ba2d9c5b50b65 0x1df434744d789ae 0x7dc265851489df) (w 0x19540a244cb89ee 0x4dc26884fa8a2b 0x13ee166838689a3 0x101232ac47908bd)) (q (w 0x16d42b0479f874a 0x1e8625e86ea8ac3 0x1b743d1c2fb0e3d 0x1476394851c8f4b) (w 0x1ca631383970cf1 0x1e9e33b83990c4d 0x1b7a3bac7750c61 0x1dd63ba83970726))) (q (q (w 0xf223d4c2cd0701 0x934310415d82ba 0x1cac2dd47ab849e 0x1a22395c4b304fa) (w 0xefa3d6c60f04b6 0xe6436d47af879e 0xe5c37547b18c7e 0x191400947b38c7e)) (q (w 0x194632880128f6b 0x18f43dbc39d0c71 0x17162b385c48f73 0xeaa3ddc4d50b21) (w 0x10223dec03f0812 0x15f23dfc1a70362 0x73413f47c18b7a 0x166e2d4859a8f87)))) (q (q (q (w 0x1d442be47c58a52 0x165a3a8c4390afb 0x1f2629987c78b7a 0x165a3e5c7c10b61) (w 0x168c24b47718ee2 0x16cc2d247cd89b6 0x9ec3b382348f9f 0x1f4e2d684c08fa3)) (q (w 0x1f5609b800509e6 0x124a3ebc17f0312 0x119c31f47d9879a 0x16662da85988fb7) (w 0x12523eec7c70b45 0x165e2cb84db0b46 0x1cf424a47df8962 0x1f7c22983470442))) (q (q (w 0x1f6c32043478962 0x130c26080048e7b 0x130e23384528983 0xb34157c2af05e5) (w 0x9ec3b382368fb7 0x1a1a3efc4b1049e 0x14b23f0c6b5030e 0xb2c3a644d989b2)) (q (w 0x1f8e0a783c08e9b 0xd1a1d4c1330751 0xf3c24b47e588ce 0x1fa620f84048fcf) (w 0x129226ac4d50a6d 0x9343e847eb88ca 0x13542c847ed8962 0x119412384a889ab)))))) (q (q (q (q (q (w 0x1fc620f84a48fdf 0x11523f9c1ef0fd9 0xd0424547f583de 0x9ec3c682208fef) (w 0x1fee23284a88ff3 0x12922c1c5930b05 0x8d23fec4ab0432 0x16d42bf47ff83de)) (q (w 0x16d619f83328aff 0x8ca400c40d0955 0x53c10f480389b2 0x201e23386dc900b) (w 0x20263bb80e90cdd 0x1cca1c4c2cb0711 0x7342f247338962 0x6d40e7880b8d06))) (q (q (w 0x202e393880a901b 0xa4a407c40f0945 0xcf4149481186b2 0x2056207843a9027) (w 0xa4a40bc5a90ae1 0xa941ab48198682 0x147628e81be9037 0x119c24a87dd08a5)) (q (w 0x207e19e8380903b 0x20861c2803f0701 0x1dba411c58307f1 0x4a32cc659071e) (w 0x16c425145f18be2 0x163421d482589b6 0x1f4c29f44db89b6 0x9c29fc28f000a)))) (q (q (q (w 0x30404280810056 0x1f523e9c11d017e 0x1be2413c1e703da 0x4a414c6db0722) (w 0xe442ff41398272 0xa441b5482b8bf6 0x1b3c1c786cc905b 0xd0425247838f06)) (q (w 0x1b541ca86e4905f 0x176c1ca85d89063 0x19dc1ca86789067 0x1b9c1ca86d6906b) (w 0x20e626c8234906f 0x20ee353838f0d51 0x20f6371838f0de1 0x20fe33c838f0cf5))) (q (q (w 0x21062fe838f0bfd 0x210e373838f0de9 0x9fa422c3230709 0x174a423c2210f1a) (w 0x4da424c671009a 0xff421644cb8996 0x129422e82e10362 0x25c085484b8952)) (q (w 0x7ec231484d872e 0x12cc39f8494909f 0x16fa428c4670e7f 0x214e25983790ac2) (w 0x215615a82bb0a7d 0xb5242bc3a508b9 0x21661c28381007e 0x216e25c825b04f5))))) (q (q (q (q (w 0x1e2e25e878b04f5 0x14fa42ec40f07e9 0x54a186c315061a 0x54e1e083bb07a6) (w 0x164c18ac5c30965 0x54c2b9c57310bf 0x1426685650a02 0xaec14c8399014e)) (q (w 0xf4418683510142 0x15c41e083bb0032 0xe642e085a90ab2 0x54e15a82bb0532) (w 0xa4a15ac3670525 0xc04149486186ca 0xa4c171840690c7 0xa8c1ab44078e9e))) (q (q (w 0x219e211840290cb 0x7ec22f4869858a 0x21b63cd822090d7 0x107c344486f8216) (w 0x21c625d84b50d06 0x5660ac83e7078d 0x171625985c50ab9 0x13c43964873869e)) (q (w 0x16fe2df84b290eb 0x3ea2a3c547051d 0x16c425041b38366 0x42a2dec5bd10ef) (w 0x15cc1dd44f189e2 0x125a2b9c683079e 0x1a0c1e783bb0e82 0xa4440847418cfe)))) (q (q (q (w 0x21ee127867290f3 0x157243ec879055d 0x2a4439487f8ace 0x16ec127882490e7) (w 0x189c13684b30ce6 0x93c41c85c6904b 0x19cc259882506e2 0x1a242ae826d0696)) (q (w 0x1d043ad841f0ace 0xe6c0f288730c4e 0x19c41a0845d08c2 0x19dc14c8391081a) (w 0x93c2de43718cfe 0x9a433984b30b76 0x1034232847f0d12 0x157633d86770722))) (q (q (w 0x20e22b9c5730cfd 0x189c2e380d3049e 0x1a242dec2710966 0x19cc2b9841f0e83) (w 0x11841cd81e503f6 0xe441b8855d08ba 0x19e41b286870532 0x19ec43e867706b2)) (q (w 0x13642e3455d8cfe 0x209625982390ae7 0x11722aec3810ab9 0x22061fe887d8682) (w 0x14f4291455d8aba 0x12cc11085c70a47 0x19ca442c09d1107 0x7940fd88878b7a))))))) (q (q (q (q (q (q (w 0x21e441f834108c2 0x136c2dd48898cf6 0xbf434184b31016 0x1a1a26dc40d05f6) (w 0x136c1b8888b86ca 0x21e433c883f1112 0x9b443d43718cf6 0x34c41c44db8c4e)) (q (w 0x9c425986270b8e 0x8ec10886730402 0x79432284a9048e 0x157423f84610012) (w 0xdc43448879107e 0x8ee44083810cf6 0x8ee11d83a510f9 0x8ee11d88711115))) (q (q (w 0xdc625987cd0b75 0xb8c149455d879e 0x164211dc23b0b77 0x1f3621b859190be) (w 0xd2a41cc0a90215 0xe441b845c58b8a 0x8ec171881290bf 0x21c61e783ba8477)) (q (w 0xaaa2a0c541051d 0xf1443cc3c70046 0x220615383ca90f7 0x1d2e1e2874b0795) (w 0x8cc11c80d309b5 0x222e23c84a49113 0x223e25b888d8d12 0x189c444826d0ce5)))) (q (q (q (w 0xc341a880a9043a 0xeec1e083d102a2 0x100c204839b02f6 0x154417782b30576) (w 0x164c29685590ae2 0x17042e1853d0b52 0x190c33a84b30b8e 0x19c414982d70cfa)) (q (w 0x1dec33b8299106a 0x1a0c447835f0cf2 0xe02296c67f0476 0x156633d853d858e) (w 0x8ec44682930a5a 0xbbc1cd81528a5b 0x164c0f2855108c6 0x189c33985c30b7a))) (q (q (w 0x19d413882690966 0x14b410d867d0c86 0x1dec33b8299106a 0x1a0c447835f0cf2) (w 0xa4c2ac867f0476 0x12320a9c23b111a 0x14b622e84630426 0x1a1c1e784bb10bd)) (q (w 0x19dc2ac867f0d06 0x54e0a9829305ea 0xf8a2acc4d504f9 0x5a61dd83c102d2) (w 0xa4a0a9c86302a5 0x159c2b1457185ee 0x54c14888608ac7 0x15ce2b984b28b7b))))) (q (q (q (q (w 0x54a2e0c0a90441 0xd640a9485f8682 0x19c413488869113 0xd9c2f98887910a) (w 0x7943a4867b111b 0x1a24444867908c2 0x54c42f823b094a 0x164c2a882ee9123)) (q (w 0xe0415984b30b86 0x19dc14c888d0cf6 0x1a2444486791122 0x19fc0a9823b094a) (w 0x154642f846103ca 0x20d22c9c5730469 0x47c3f645c386b2 0x1d241ac883e8fdb))) (q (q (w 0x15460a985510b86 0x1014201804105a5 0x170e23f84a485a7 0x1a1c2a884b50d12) (w 0x54e11d81530b7a 0x8f611e81a70335 0x14b41af849910f5 0x21f414982c50956)) (q (w 0x100c020823d08ba 0x54c3cf83a508c6 0x1a1a0a9c6450476 0xe9a11ec88f0976) (w 0x4c410143a78266 0x58e09681628407 0x66a1d5c1330755 0x4bc0ce419b825e)))) (q (q (q (w 0x8160988204833b 0x63a100c1310401 0x12ec39c418f824e 0xf7e1d783de8aa3) (w 0x642160c2850581 0xebc1f04191824e 0xf8e1d783e287c3 0x11d223bc3b308ed)) (q (w 0x4a40fb44758766 0x7d609481f483ef 0xc6a20ec3b10839 0xa1c18e431b850e) (w 0x636093818c863b 0xa820aac12502a9 0x4ac1d042a18506 0xe7e095839e8743))) (q (q (w 0x1cb21d1c12b0745 0x20243c245bd8726 0x1cb609987bc8c8b 0x21523dec1270fad) (w 0xa1c18647d7850a 0x13362668004861b 0x12267c4cf0009 0x131c00244c5898a)) (q (w 0x162648004898f 0x4da264c4f3026d 0x13dc09b44f389ea 0x4de27c813689eb) (w 0x12ca147c543051d 0x16a427144b38b8e 0x13962b384e489c7 0x13f227bc5ad0ad1)))))) (q (q (q (q (q (w 0x16b428144f98b5a 0x13162d784c489fb 0x131a279c5af09e5 0x16842a044c78b42) (w 0x162c580048a07 0xa3a27ac58b09e9 0x1594266428f8b16 0x133e29884ce899b)) (q (w 0x4a096c12d0025 0x4cc009413d827a 0x4be09780128267 0x4a098c1310025) (w 0x1894009413b8276 0x150632e80128a63 0x4a2a1c6650025 0x198400945658cd6))) (q (q (w 0x2e00581448027 0x512007c00f0289 0xa241d040118022 0xe7e144839e828b) (w 0x5121d0c2890745 0xeb41cf4145875a 0xe861d683a0873f 0x20e21d1c4b90ec1)) (q (w 0xf43964567872e 0x162e1cb88728ad3 0x17122d0c81302a5 0x1a0a2d4c1530616) (w 0x8f611e85ad8602 0x1dec33b82990b52 0x19fc11d883f0cf2 0x16b22d4c5a10522)))) (q (q (q (w 0x1de43978497079e 0x168433f835f0d0e 0x16be17a86768b5b 0x16842d685c58722) (w 0x168411d85a9047a 0x41c1a845a98cf6 0x1de42b0879506fa 0x13c26d45ad8b7e)) (q (w 0x149c18182370ba2 0x30c12186730b7e 0xb1c204838702f6 0x115c25286890972) (w 0x1dec20188350cee 0x8ec2d48329058e 0x16862d0829102a6 0xe94201876902a5))) (q (q (w 0x1a1a0a9c5a10476 0x2c098423b897a 0x171433d45a1801e 0x1716126827a8b53) (w 0x15122e3c4270949 0x14ca1eac3d507ae 0x164421d46258e76 0x9f426a843a8b23)) (q (w 0x198613886708cbb 0xd3404b809d0c4e 0x19962f9875b10fe 0x1e2a335c4cd0a2d) (w 0xb7c1c0467f848e 0x12543cc834c8e5b 0x8f6171823c8ec3 0x1e6622f833f08c5))))) (q (q (q (q (w 0x19cc20684a50e81 0x19c42c181fb07ea 0x19e42f98885062a 0x11840f2835906ce) (w 0x19ec1a082b90736 0xa4c34082e710b2 0xbec21641fb82a6 0x1a2425284a90362)) (q (w 0xd9c33c85f3110e 0x19dc0a9829306b2 0x1d0623081e503f6 0x1a0c42e85830629) (w 0x212a404c2fb0d02 0xacc404868905f6 0x54c3a0867b0702 0xd040fd86770736))) (q (q (w 0x7ee149887d0526 0x12a43a0c1b10859 0xcf40fd4809894a 0xc8441f41fb8526) (w 0x1fb433943218646 0x9b40f280c30c1e 0x17cc230838501c2 0xd9c1a0883f0e52)) (q (w 0xa4c0fd832106b2 0xbf4393843a83f7 0xa6c14b853e8643 0x156612785588fdb) (w 0x204e14a839b0e95 0x15b241cc62504fd 0x14ec13c484b899e 0x136c393843b0b2a)))) (q (q (q (w 0x7ec18185d1009e 0x54c3408683081e 0x125a26dc1fb0b5e 0x215613f85af8e62) (w 0x136e0fd830109b5 0x217e1e681470791 0x22c0874873852a 0xdf41a680c310fb)) (q (w 0x12414b8627061a 0x21fc177804f0036 0x1d6c15c85610aa6 0xbd42e886770b7e) (w 0xb5c321867d0606 0x14cc13f40498d02 0x7ec0a98048861b 0xb8c44540498cf2))) (q (q (w 0x1294232873e910f 0x136c344868705c6 0x1241af84db83f6 0x164620785908093) (w 0x1ed605980b50f69 0x19ca33fc4650cfd 0x9ec307824f01ce 0x384313488990b6)) (q (w 0x47c08c860f0c4f 0x1eb2444c889111b 0x48c13e884d0c4e 0xda42f946278186) (w 0x165429d87550c4e 0x1a0c405840f0876 0xb7c18085d1070e 0x189e34486810606)))))))) (q (q (q (q (q (q (q (w 0x189a340c2690ce5 0x136c1af8679110e 0x7ec0a980490cf6 0xe0419488348093) (w 0xd5a0a9c2df05ea 0x54c2d444db8552 0x8ea024c1fb0092 0x1240a9c29306ca)) (q (w 0x1d82024c049047a 0x189413d41fb813a 0x8f60f7886e8477 0x100c20581a90861) (w 0x1304017837c8b53 0x24404d84c90fae 0x7540ec83db0cee 0x9e421b8321069a))) (q (q (w 0x16342b0887f08d2 0x16fc3ad873f0a66 0x190c33a867d0e76 0x1294123840d0626) (w 0xcd442886890952 0xd9c2f983410d06 0x1a1414983590cf2 0x1f5a04dc6870092)) (q (w 0x93c3404321852e 0x119c0fd878b0ce2 0x12a4123823a8c4f 0x174409186270d12) (w 0x19e42f98313060e 0xa4c1ac83670682 0x26c02486850d0e 0x9ec3f784948137)))) (q (q (q (w 0x157c2ab853b0b46 0x13cc2bc83de8aaf 0x15e6425839e87bf 0xd2c1fa85830ab5) (w 0xc4c15c8299073a 0x189e16583868ab7 0x8ea321c6251111 0x1a242548247111a)) (q (w 0x2132321c3850c86 0x190c2f94677822e 0x19ec19e83670682 0x198204dc2930136) (w 0xbf42e8811d0fe6 0x20d439480490d0a 0x3b407086730c1e 0x1ca41c285f30186))) (q (q (w 0xd6419e8367107e 0x9ea04dc2930136 0x183e29985d1849e 0x105e20c84170a89) (w 0x202220cc24f0f15 0x30c1c24643890a 0x121624284a48cc3 0x16a204dc8610135)) (q (w 0x135421e46738596 0x9f2340c27f0cfb 0x864255467d8cfa 0x86610c848a8ec3) (w 0x1a1c02488510d09 0x129410c84aa8f5b 0x864171809a8433 0x1a2404d80490522))))) (q (q (q (q (w 0xae4429409b8f5a 0xf340a383c68d13 0x202e061810e8f5b 0x862425c4d10b11) (w 0xe942964853905e 0x22261d2840290df 0x100a446c56b073d 0x136a447c421058e)) (q (w 0xb641fa44db816a 0x13442bd42d985ba 0xe1c01e840a85bb 0x117a449c2d11123) (w 0xcca44ac48103f2 0x14f444bc38700fa 0x218a44cc291058e 0x30c3c8489b8522))) (q (q (w 0xe8a3c8c38508c2 0x93c395489d83b2 0x22861ac8862913f 0xe1a451c30b08a5) (w 0xa4410c48a58566 0x109c10c48a785c6 0x1cfc3f7827a9153 0x58a3f7c4b30a76)) (q (w 0x8e1e383c50046 0x22ae18b80a106a1 0xa4a210c4210805 0x19842b348ad86b6) (w 0x225c1c048af8616 0x10943df84aa912f 0x22c621182928f7f 0x9f2459c0e30709)))) (q (q (q (w 0xcfc42c48b5849e 0x132427e818c916f 0x1de42cd844e9173 0x22f63a788969177) (w 0x26c1af867b06ca 0x230613284aa917f 0x19922acc5590879 0xd7c33c831306d2)) (q (w 0x26e45f86850136 0x12a2332c32f08c5 0x25408548bf8362 0x231617083809187) (w 0x1d7a04dc0490135 0xcf444b48c78546 0xcf43a448c98e92 0x233616188969197))) (q (q (w 0x66a467c2c50525 0x13cc28841a98352 0xcfc3a441dd83ba 0x190e32182928a23) (w 0xa4a466c2911199 0x108c10c4485890a 0xb1421048d18526 0x7540ec84d0858b)) (q (w 0xf5c0a583bc8843 0x2356225822091a7 0xa4a46bc3cd0791 0x16f246cc41f105e) (w 0x119423048db8152 0x237e15382f291bb 0xfea470c3250709 0x58444048e38316)))))) (q (q (q (q (q (w 0xcbe19788b291cb 0x22a2459c2a70791 0xb8c3a048a98522 0xd32473c4a9094a) (w 0x37408748e98626 0x23b6189834a91d7 0x225a3c5c4670f15 0xd9443148ef86be)) (q (w 0x26c25f868291e3 0x120624084a88d07 0x1a0c18081530135 0x54e26c82368137) (w 0x105a341c2f510c1 0x1d2a20bc47308e2 0xb2c46f48f3874a 0x23de028867091eb))) (q (q (w 0x1d7a47cc6250745 0x206c152875f867a 0x135626a8814854b 0x9ea47dc05f0d1d) (w 0x72c26448fd84ae 0x34426648ff8392 0x72c09b4901819a 0xcf422e49038392)) (q (w 0x13c34749058682 0x13c1398628920f 0xe9448249098ce2 0x243617184089217) (w 0xe02464c2cb1191 0x1e2a487c38700fa 0xc0c15a4911849e 0x73c1e788549227)))) (q (q (q (w 0x3e403880fa90ab 0x6ac0d684aa80e3 0x6b648582928357 0x7e60fc847d08bd) (w 0x3d407b81af0089 0x11f60f78450835f 0x1fe248ac1b707ed 0x245e12687f98962)) (q (w 0x80248cc78f04fd 0x246e231845d0426 0x12c4126878f04f5 0xab615683568f1f) (w 0x118a48ec32908c5 0x1176194845d0426 0x118a48fc1a10fa9 0x1176194845d0402))) (q (q (w 0x22d2423c4b1108d 0x58a26ac1db09aa 0x58e1e283cb02e6 0x17720b9c75f10c9) (w 0x73c0e686f505fe 0x1d7e08f878e878b 0x100a3c7c1230e65 0xf2a0d4c40b0352)) (q (w 0xa8c0b149218546 0x248e165840a82c7 0x114a227c39d089d 0x13f426447c58f8a) (w 0x249e28781be924b 0x5ca494c1ef043d 0x14240df41738546 0xa241d687d48a13))))) (q (q (q (q (w 0x14cc28c821e9257 0x6de0db8232925b 0x2e2497c59908a9 0x1f92003c007001a) (w 0x1f3c25040b983de 0x79c12882328f9f 0x12c404e891884a3 0x1df42ff47e58246)) (q (w 0x24c61c787830fca 0x24c4499c2fd0bb9 0x1e0c1e2838f0f06 0x48c3ac43c5871e) (w 0x1e0c258877d1082 0x205423f87769083 0xe9419386f308c2 0x12c40f281ef0dee))) (q (q (w 0x2741b385fe8eef 0x19643bb8221071e 0xf341e483c7054e 0x14dc28c87bb087a) (w 0x9b441d88410a66 0x1dec42185dd03a2 0x1dd425882fb05fa 0x53c41e8147071e)) (q (w 0x1a4a1e2c783078a 0x1dd41e2865984e2 0x1df43c143c5871e 0x20ee0f789168eef) (w 0x132232cc09d0cb1 0x20421d84c10836 0x30405f80270106 0x1cca013c4b10fa6)))) (q (q (q (w 0x1bbc01384e50a72 0x196401686bd0cae 0x4743ba838f078a 0x14ec399402783a2) (w 0x47401380818b2a 0x43c1388006804f 0x1e240a487e4800f 0xbec42181d104e2)) (q (w 0x210c01387830eea 0xe3c499878305f6 0x1ddc2ff40278f06 0x1a013c38f004e) (w 0x9c30c80df0eee 0x1e1c78775078a 0x1dd40038273107d 0x9e21184a4800f))) (q (q (w 0x9c06fc9050525 0xb84205411d88f2 0xb7c20143c5880a 0x179206fc0df05c6) (w 0x14e636b841b80a2 0x1866028805f0b99 0x1864317804d0bb1 0x1dde3d3809a8cb3)) (q (w 0xd323c4c35f0f0d 0xb1c1c3483d8152 0x2016402809a907f 0x1a9431780c50c29) (w 0x210625f871e818b 0x12ca3bbc6590eed 0x210e12788039006 0x6360c684cd0a0d))))))) (q (q (q (q (q (q (w 0x44005800f0a61 0x1f3e3e78492922f 0x10be22182e3085d 0xf1a498c3a50795) (w 0x22fc2524935874a 0x24de02886a4917f 0x51249cc41f0885 0xbba49dc4d10ada)) (q (w 0xb9407d493d8572 0x250619682ac927f 0x114a4a1c2e11021 0x201c36c49458f8e) (w 0x251e23c84a6900f 0x9e24a4c39d0d2d 0xc0c149492d925a 0x25361e784389297))) (q (q (w 0x1d843f8494f839e 0xf942214761883e 0x254e417886292a3 0xfc07849558852) (w 0x256620f84a692af 0x126624c85c710c1 0x254a2e3c42710c1 0x171c22144418882)) (q (w 0xdea220c4990882 0x103c3e6437b8572 0xbc11b4443896e 0xfda24cc1870a4a) (w 0xfa41e347cd830e 0x37e1d280de92b7 0x87a08ec3a50239 0x15122cac5950a46)))) (q (q (q (w 0xc52014c02b0052 0x80a015c39d0e8a 0x1fe109845b00fe 0x1282101c2910611) (w 0x10b4257445b8ee2 0xc1c32c45458522 0xfac217474585f6 0x10be08888c287d7)) (q (w 0x1dc613482710c55 0x2432461c4230955 0x1dea486c2b505be 0x241c2e9495d86b2) (w 0x12262448292920f 0x12ac25482e31031 0x20bc465874092bf 0x1a0c41682fb0ef6))) (q (q (w 0xd1400349618efa 0x22d625c88b4800f 0x168240ac4b71029 0x12dc40745a18022) (w 0x20f61cb883c901f 0x22aa474c38f11d1 0x12d447e48ab872e 0x24ae095892a91fb)) (q (w 0x13524a7c4bb129d 0x49c0c644d5897e 0x20ee08f883a831b 0x1d1a1f5c13f07d5) (w 0x12d442847478976 0x156625b855890a3 0xf5220bc3b1082d 0xd9447743d5875e))))) (q (q (q (q (w 0x16b61cc85ac91df 0x2ea2abc4bd0aad 0x23b205bc0b70012 0x12fc3ac40bb871e) (w 0x1a261c88688871f 0x210a3acc4b9113d 0xe542ad48438972 0x215625f88548ab7)) (q (w 0x18626384dd00c1 0x13763cc848d08bd 0x1cd639a83a510f1 0xefa43cc39d0779) (w 0x15b41d043bf8532 0x1c441e78724913f 0x100c020819a91db 0xb741f0419b880a))) (q (q (w 0x10141e2843085bb 0x1c341e7872087c3 0x1c3613384a88863 0x1bb2155c2ab0795) (w 0xfea4b1c6e908ce 0x4409949658572 0x4b24b3c00b001e 0x68445c49698022)) (q (w 0x14be27a852e92d7 0x20524b6c4670d3d 0x1664228496f8f76 0x25ce0e885cc92e3) (w 0x18e24bac2990c5d 0x8824bbc63d01be 0x116c228497983de 0x116e25c824f03de)))) (q (q (q (w 0x48412d81db0cf9 0x1f1411c467d8962 0xe1c1c080c30616 0x44005812e8f8b) (w 0x3c005865092f7 0x53c34740118022 0x109c255497d8da6 0x26061f2802292ff)) (q (w 0x17524c1c4790935 0x14436c4937926e 0x2542fe49858bce 0xec02249878152) (w 0x18ba01dc0fb01ee 0x1a42022c3910726 0x26264c385f5012e 0x1c3a493c9270965))) (q (q (w 0x18f24c5c69f029e 0xe124c6c5e7009a 0x12dc18a498f8652 0x264e05482229323) (w 0x247e0df8031123d 0x9f24cac50904f1 0x46413d427d839e 0x26660f68224932f)) (q (w 0x8cc11a8035031d 0x26761d187189337 0x1c7247cc4b911f1 0x1f324cfc4bf097a) (w 0x46431b49a1881e 0xd041b549a38c02 0x1a444c4823c934b 0x269e3988278847b)))))) (q (q (q (q (q (w 0x26a60df80310321 0x24ea4d5c17b07c1 0x220249dc46708e6 0x4d40aa488182be) (w 0x7bc494801d1336 0x4d6292851912f2 0x10e24cdc01d02a9 0xfda4d6c493093e)) (q (w 0xb2c48749af8b06 0x26ce0a184dc9363 0x15ca4dac0cf0981 0x30c3b545738972) (w 0x34c4dcc6df136f 0x93c2b982371377 0x12e42ae457382f6 0x126e1f2849a8abb))) (q (q (w 0x1dd44dec3230ef5 0x258c24a49bf8f0e 0x270625c849d0dd6 0x1b7a4adc15712b5) (w 0x270e06180d3070e 0x26fc25984d9046e 0x12e422f84610802 0x1b940bd8631049e)) (q (w 0x27163bd87868803 0x120e31884830ae6 0x1274246c3410919 0x271e31289968ae7) (w 0x27264cb83690bf9 0x15cc4e5c73b0a66 0x1dea2b9c24f0972 0x27363c387750a22)))) (q (q (q (w 0x10044e684830ae5 0x2702200c6e50c62 0x14a4397848386d2 0x149429989970bfa) (w 0x12e437481ef0466 0x18c42008691049e 0x26bc4c8440182f6 0xc1c2ed4573881e)) (q (w 0x14cc13d811b1383 0x54c25949cd8e76 0x15cc4e686e682a7 0xe6c0bd824f0972) (w 0x118431889bf139b 0x273e353840108be 0x10401e83870661 0x13740a1819d001a))) (q (q (w 0xf624e879908c6 0x103c1fb87cb0941 0x27343c382fb0dce 0x93c25c803d0736) (w 0x273c23283ef02f6 0xf635386310802 0x12842d889c50e75 0x12e443186e7081e)) (q (w 0x100401e847b049e 0xf64e784650d4e 0x25e413d81050965 0x1a44374824f0972) (w 0x149426c84d30a66 0x1ba40f782330a52 0x93c348817b007a 0x17f201ec6310d4e))))) (q (q (q (q (w 0x1cec2998997121a 0x93c31882fb0f0e 0x26cc1f040418972 0x1f3c4df88dc820b) (w 0x1dd41658409081a 0x1b8c1e7855d0f0e 0x1043738105074a 0x93c25c849d0dd6)) (q (w 0x11844df89ca8083 0x41625c824f0c62 0x11ec3bd87871395 0x18c412784b9020a) (w 0x24a2020c6e50082 0x141c09a41058a46 0x27c01a84cd0a02 0x25e41198235003a))) (q (q (w 0x7bc28c8525043e 0xedc08285b8803b 0x258c3e784a108b6 0x93c25c849d0dd6) (w 0x8d2082c6910dd2 0x149439d89790212 0x7bc12784b90a32 0xb2c3ba41098dd2)) (q (w 0x218408241358f0e 0xea41e28405081a 0x120c2fe41058dc6 0x7429985a3132e) (w 0x93c25c86530d76 0xed434886e90c62 0x6d402086e5020a 0x46c48985da803b)))) (q (q (q (w 0x265c13d80418bfa 0x12e439d81058a66 0x26f4230419d849e 0xede39784948663) (w 0xcc423284a10b6e 0xbec373840f0972 0x14ec4e44401849e 0xcc423284a10b72)) (q (w 0x1b9c20784010dd6 0x6743c3877505f6 0x74318824f0972 0x12e40848104803b) (w 0x4163488631049e 0x220c29980ff04f5 0x412084c73b0b26 0x76353803d003a))) (q (q (w 0x7201ec1190081 0x38c1c4401d84e6 0x93c25c87d08083 0x29426041059376) (w 0xcc60bd81c4833b 0x740f281050c61 0x9cc318803d0d4e 0x98c1328514803b)) (q (w 0x9961f38938820b 0x220a1c4c4650fb1 0x1b921f3c4f10462 0xe6c15983fd07ea) (w 0xb8c15a4401881a 0x1dd223dc4a508b7 0x14cc39d878712c2 0x11e437584bd04f6))))))))) (q (q (q (q (q (q (q (q (w 0x1cfa23dc24708f6 0x1bac25e877d0f0e 0x11ec254846508f2 0x145223dc01d0dda) (w 0xa4a082c1050902 0x12061c2877f0646 0x8dc21c83f10741 0x1b8c12583cf10e2)) (q (w 0xa5415384c90ad6 0x12c01284c1099a 0x30c072876f008e 0x1cec19787870902) (w 0x88436f81e703da 0x14942b787bb0b7a 0x14cc29b84eb0a32 0x176c25f86eb04fe))) (q (q (w 0x77c0bb86e71306 0x5940f0817902ea 0x71c0e181ab020a 0x1bb432986e10d76) (w 0x9634884450c62 0x41622f84010949 0x270c08589610f0d 0x59631885bd0dbe)) (q (w 0x119423c84950dd5 0x1f043978165020a 0x265c299853509d6 0x91c31885fd1312) (w 0x1b9c2e3888a820b 0x41425e84bf0dd6 0x26241f389c6820b 0x12f44e286910bfa)))) (q (q (q (w 0x12a423c847f0dd6 0x7431886ed020a 0x11da082c47b0d4e 0x13e426441658672) (w 0x12f41b486ea82eb 0x1df43c3883902ef 0x1df43c34179838e 0x1ba40f781088357)) (q (w 0x1a9c31881770d22 0x51c10f41c38356 0x34c412817b038a 0x24a20efc4b30a46) (w 0x20940bd81c5028e 0x77c36f83850186 0x166429184530616 0x1ba40f785bf0966))) (q (q (w 0x91c254846502ee 0x1a9c0d581790386 0x18c400e86ed0d22 0x84c2544179820a) (w 0x42435341c38422 0x18c40d581e50d22 0x3da084c17702f2 0x814039c07b00e6)) (q (w 0x1fc039891a82ef 0x5dc039c4a908b2 0x424123824d0c2e 0x7437686a702f2) (w 0x7bc08286e880ff 0x42634886a703ca 0x135c08585bd1371 0x26243fc82210a42))))) (q (q (q (q (w 0x228a0bbc6910c62 0x1b7c254838508ca 0x146c06180d30b32 0x211c3748979047a) (w 0x2dc37681c7004a 0x91c34886311312 0x960bb824d0c2e 0x91c37680730209)) (q (w 0x1fc0bb824d0c2e 0x1ce353801d0212 0x71205bc6610479 0xe740bd86e302be) (w 0x38c37282390ede 0xe0416682cb0186 0x16f436f8787070a 0x114c18580b70c62))) (q (q (w 0x1b7c254846508a2 0x135c29385990b7a 0x1ba44bc85210a36 0x93430b802500e6) (w 0x1fc4c48177048e 0x7437686910d4e 0x18c401e81090c62 0x961a180fa803b)) (q (w 0xf3c20687eb0925 0x11e42544073929a 0x76139801c80ff 0x2de29985250ffd) (w 0xef41e082b107c5 0x4160e783a281f7 0x73c0e689c10dcd 0x57e28483a28213)))) (q (q (q (w 0x15ac20981450f99 0x7b426084cd0992 0x1264119825103de 0x5340a485250f82) (w 0x93c1d1815f0a66 0xbb41504177830e 0xef41e083d902f3 0x13242b5854b0742)) (q (w 0x5c26084cd099e 0x7b428c856f0446 0x6140be81ef03ce 0xe8c0af892d0a66) (w 0x53c12784b911f2 0x1bb432986e10d76 0x1ba20d5c10907de 0x1a4411981ef01be))) (q (q (w 0xe8c2998525049e 0xe7c2368450838b 0x133c266856d026e 0x25e40a6814900ce) (w 0x1ba43ff81ef1252 0x7140c2817d01be 0x14cc28c85250f8e 0x194c37086bb0746)) (q (w 0x1b8c1f7824f0d22 0x1bb434881090356 0x57c0a781768357 0x6ac37281870212) (w 0x1a4432986e10d76 0x1a9c376801d0cf2 0x5de0a4821e82bf 0x672065c0cb1369)))))) (q (q (q (q (q (w 0x524413419d813e 0x6ae0be8185029a 0x234a0e2c1871005 0x7b441384cf113e) (w 0x73c4a886e683bf 0xfdc0df840d038e 0xe6c1d286e5030e 0x11440b28454840b)) (q (w 0x13dc2cf839f02cb 0xf1a109c4c909a2 0x8e61d2845f0712 0x8f60a78595129d) (w 0xfe2176c51d043d 0x1b9a19cc0371002 0x1fa420683cd0872 0xe261d2879f078e))) (q (q (w 0x4dc1cf846908a1 0x5c41343e38ad6 0x16402984cc87cf 0x100623f84a887e3) (w 0x15bc0ef80170445 0x14cc0c2817d0a32 0x1aec0848279132a 0x53c25e86530dc2)) (q (w 0x61c084899483bf 0x53c25e81df0827 0x114e084892c83bf 0x12f422981ef03bd) (w 0x218c37341df829e 0x1162236c1cf08b3 0x1cdc397858d00e6 0x11fc23681bf0a16)))) (q (q (q (w 0x7bc11786e90952 0x77c123814f097a 0x107c11e86e680e7 0x6fa11ec4ab081a) (w 0x8f437281870212 0x1cc10f851f0a1a 0x1ce0a781df048e 0x88c37383dd07cd)) (q (w 0x146439787e90926 0x5ec0c2817d08ca 0x265422f85330a6a 0x1aec08483a504f2) (w 0x79425e86530dc2 0x1b920efc1ef0dd2 0x1b8c25e81df0826 0x19e40af86eb00e6))) (q (q (w 0x77e3538691003a 0x12f408489a70471 0xdd417582c08473 0x5143e683fb082a) (w 0x1334267856b0a9e 0x126439d8237104e 0x9e429985250f82 0x42411ec1ed03de)) (q (w 0x5240d582390dca 0x1ba40ef8147029a 0x1b8435d81e503de 0x1cc37184bd0ca6) (w 0x7433c815f0dd6 0x1ba20efc6a70d22 0x5f426683e30712 0x8cc033817b030a))))) (q (q (q (q (w 0x1f1c3dd8221046a 0x14cc29b85190a4a 0x1aec372810904f2 0x1cc37186530dc2) (w 0x114c0a4814d028e 0x42413c4239897a 0x61c11985250a66 0x1bac25e81df0472)) (q (w 0x1a4400e867902be 0x22c425541df8d4e 0x77c12384a908fe 0x1a9c34881ef0dd2) (w 0xedc285423982be 0xbae25e846d037e 0x1f341bac3b70b01 0x132427b81450713))) (q (q (w 0x8e437282eb0292 0x12a4206846508fe 0x7bc11786e90956 0x1cc25e86530dc2) (w 0x1a4400e86790dd6 0x77c124824b048e 0xa4a11cc15f0d4e 0x165c22842eb88fe)) (q (w 0x13dc1cf82eb0dd2 0x1b8417681490992 0xbae23284bd0ca6 0xede28f87bb0875) (w 0x133404782b50bf9 0x5dc110814d026e 0xbac0c283b7043e 0x103420f84230dce)))) (q (q (q (w 0x1b9408484ab0952 0x12f432986e10d76 0x424176408f80e6 0x19c19c84cc85d7) (w 0x16fc44188250afe 0xe22176c6530d76 0x12ac254840d08ca 0xce625e8445028a)) (q (w 0xfe21c4c2fb0f05 0x10343e282b306ea 0xe2425484ab08ca 0x262431843758dce) (w 0xd0c0d9842c8713 0x12ac17182b506d6 0xce437483750866 0x61c1f78073097a))) (q (q (w 0x13dc17686910dd6 0x5340a481370992 0x8e4047818705d6 0x92c12682490c2e) (w 0x1b8425e81df048e 0x19e434886a70ca6 0x1ce375815f003a 0x1fa047c45b10a5)) (q (w 0x47437241b3848e 0x524371823d03bf 0x1aec4ca814f029a 0x8e634886530dc2) (w 0xf041ec854b02f1 0x1b8c41384cf077a 0x6ac11182050132 0xe6c11c818502fa))))))) (q (q (q (q (q (q (w 0x1aec0f281ed0caa 0x1cdc34886530dc2 0x1cec3e0856f0a32 0x1b8a04cc2790a66) (w 0x8cc0a7818703be 0x14943488099125a 0x1b9a04cc2790a66 0x2640bcc4bf11e2)) (q (w 0x1a9c0d983690bfa 0x19e4039810902be 0xdcc18d4099803a 0xe7c228845508de) (w 0x133c109856b0aaa 0x61c0c2817d099a 0x25e43ff823300ce 0x146429287c70e76))) (q (q (w 0x14cc0a7814d0292 0x6ae0f78279125a 0x1c425784870111 0xd9449f82e505c6) (w 0x93430b886106d2 0x5e40d54071848e 0x127432986e10d76 0x1a4433c8109091e)) (q (w 0x1a9c04c86e900e2 0x76039815f003a 0x73c3ac407184de 0x2261ce845480e7) (w 0x107204cc88f0909 0xb6c20e41099096 0x5e60e7872a82bf 0x134416d85890839)))) (q (q (q (w 0x3ea0d5c7cd07f6 0x8ea07dc4d10af6 0x1dd20d9c24f0972 0xbf436641df84e2) (w 0x816026805f0bb6 0x8e613886830f0d 0x18c211ec1fd0cc9 0x1c433c8271040a)) (q (w 0x108c4304071803a 0xbae1388786840b 0x14da176c0e10ed5 0x19ac0fb433992de) (w 0x131c27380da86e7 0xa0c143835081b7 0x4a4036837286eb 0x75e0eb827e86e7))) (q (q (w 0xede054886d0acd 0x1f8a12ec52f04b9 0x16c06d43d98532 0x1342f240db80aa) (w 0x104e02685ea87cf 0x1b6a20ac3e90791 0x23ec314445380be 0x262404e85ee88b3)) (q (w 0x17c3204345868a 0x3c4bd445b8dba 0x11be467840288db 0x11de38e841f0e2d) (w 0x102223dc05f0c75 0x78c132448185a2 0x187412d871e83c7 0x187406386f48907))))) (q (q (q (q (w 0x121602685dc818f 0x1752243c05f0c55 0x17c3524499809a 0x121e243809a895f) (w 0x93c3ac81b902a5 0x2a434944dd81a6 0x33429f44eb8dbe 0x1456069868a8a13)) (q (w 0x20e228dc7e10e2d 0x137228ec4bd039e 0x12fc0bc44dd8972 0x14860f7859282f3) (w 0xf021dfc14f077d 0xc4c22a45298532 0x35c266452f83de 0x108c23740d581aa))) (q (q (w 0xafc1be40d78526 0x53c43c42bf81a2 0x1ac439c86b48a9f 0x11ec36b455d8d5a) (w 0x15be4b9863a88f7 0x1c4a243c4870d49 0x17622bdc6b1030e 0x18ea2c0c6d703a2)) (q (w 0x1342e443e787ce 0x17c06284f08b2b 0x16de02f86d28b2f 0xd5a2dcc41f0335) (w 0x34c37d43578786 0x2d409943c38d6e 0x214438d45c78166 0xa8c3a546538e3e)))) (q (q (q (w 0x1adc0c387188cab 0x194e329871c8cc3 0x25a20ccc1990815 0x22da007c00f0016) (w 0x12a4255848b0856 0x122e1e786d28857 0x199636d804f0bd1 0x1b6a335c12f0815)) (q (w 0xd1236fc5e900a2 0xe4449e43458436 0xafe1c982be8dc3 0x22e216ec3af05b9) (w 0x49c4b54393824e 0x1dfe095893a8e73 0x209a084c3b10211 0xe441bd47c58252))) (q (q (w 0x1f1e23f880886f7 0x1f0a3bfc3b30efd 0x12f441c47cb897a 0x164625b85908f9f) (w 0x23b23e8c9750c6d 0x18723ecc37110a2 0x218a088c63b0222 0xdd435d47e186ce)) (q (w 0xdc43ec843086eb 0x9bc04d44318ca6 0x44608886048ca7 0x17923ecc04f0dad) (w 0x14f440847f9809e 0xe02401c3291003 0xc0c40848278652 0x4be09783e09073)))))) (q (q (q (q (q (w 0xf862a088550a85 0x18ea2a0c1cf037d 0xb2c157484784e2 0x212e20684ac855f) (w 0x7d2343c26f0d0d 0x17c34341f58492 0x18943e146878db6 0x4a409584548c4b)) (q (w 0x22618980888f87 0x16e63f481a70b71 0x215603d807d08c5 0x1c32436c2c30705) (w 0xe5c372470d917e 0x103c3a846e58c72 0x1b3a3a8c4b11342 0x11602286330732))) (q (q (w 0xd7c11c488b84e2 0x223e482877a8473 0x1d96429840d0ec9 0x1904429874112bd) (w 0xf3c44787b90ea2 0x1e1c1d382f50c6e 0x18ec0e786e50f66 0x1f1c3204741872e)) (q (w 0xf3417a877b0ea2 0xf2c1e4839b0756 0x73c3a08161054e 0x1ca43c382390c76) (w 0x1c41cb877104de 0x1e1c17d82710dca 0x232c3bd423984e2 0x9c43c382390797)))) (q (q (q (w 0x1d0615a85ee8473 0x1e4a11cc2690471 0xa92447c32906b2 0x1e9a44fc239016a) (w 0xb8c10c48a38cb2 0x229e45388109163 0x22de31b83990da5 0x196245cc8390cb1)) (q (w 0x22e43d348bf9296 0x22e608c85fa8f4f 0x8e444f826f0f4d 0x18ec1cc86d68473) (w 0x8e613882388f4f 0x227e2f783990bf5 0x12c41e785af0e65 0x1cce11c81de8b5f))) (q (q (w 0x2d411c82a50089 0xe4436942398e66 0x9c411c47338de2 0x1bd41c886d68473) (w 0x233e1c885dc9197 0x14c23e4c7c90985 0x9a403883970fb6 0x9c41d3823d0472)) (q (w 0x8e415748dd85d6 0x4c2157c2eb11ba 0x118c11e82390f52 0xe6432848dd8652) (w 0x89c15646518a62 0xca411c846311ba 0x19041cc86dc844f 0x89c40083a691bb))))) (q (q (q (q (w 0x19ea113c2af0652 0x257402242af890a 0x89c4ae81de890b 0x14c20efc2271116) (w 0x18da113c76f072e 0x18ea33dc6e3072e 0x1e12371c6e7072e 0x1ecc1e787510eca)) (q (w 0x218439481cf0962 0x1c41cb87710f72 0x1e1c466826904de 0x1b8c33d877503be) (w 0x8e411389b10dca 0x20223a8c7870eea 0x1e1c46687a90b6a 0x1dd22dac00d0eea))) (q (q (w 0x1e1c11c87510fb6 0x9bc1f087b48ea3 0x159405785f10232 0x1df411540af8472) (w 0x14c43a880af0452 0x4e4098813d025a 0x1d441af82390ca2 0x4e61618810815f)) (q (w 0x2cc195890f055a 0x2be3a88239015e 0x2bc09ec4850ea1 0x1ea418f877a815f) (w 0x204446288528457 0x6c421542c386aa 0xc7c10c842d0286 0x1e24161421990b2)))) (q (q (q (w 0x77c3a880af0456 0xc7c45882188587 0x8ac11c82c3055a 0x1e243a881df015e) (w 0x86605787510456 0x8ae057822b0ea1 0x2082161c2c90701 0xe6436c42c986aa)) (q (w 0x18e41cc86d486ab 0xd561aa863c87c3 0xb2605782c90ea1 0x119c22787dd0aa1) (w 0xc2c215c35f0f62 0x1d4411c82c9055a 0xd5410c88dd0f4e 0x8ac45b83e103be))) (q (q (w 0x77c1d488908433 0x4f4057821905a2 0x16ac3dd8436815f 0xf3c20784b10aa2) (w 0xfd42be8436827b 0x1fdc25441df8962 0x6c642981430362 0x214c0d888c90859)) (q (w 0x3a44704219919a 0x3ae07584fa8457 0xab614882e1112d 0xb2637583950db5) (w 0xbec057c271015d 0xe4435442d185d6 0xe4436e42e18d4a 0x204416842eb8df6)))))))) (q (q (q (q (q (q (q (w 0x18aa057c0af0602 0x2162168c6a50732 0x233c2ec42c38586 0x17641cc85cc886f) (w 0xc044088786889f 0xd7c453448585f6 0x1064091844e89f7 0x1ec444f894b08ce)) (q (w 0x1e1c1af836106b2 0x106613482d106aa 0x1064227c4fb11b9 0xb7c40844198f0e) (w 0x1e1c44784188a63 0xe5c2ed4419808a 0x154637181d10ade 0x22d42b7c3970c55))) (q (q (w 0x15bc353457d80e2 0x17c64ae84188adf 0x15a2328c1230e81 0x243c1c38133081a) (w 0x1eec09a86730876 0x15f426a85370dca 0x1c41cb85cd0ca2 0x9bc13487270ade)) (q (w 0x17c43ba86e30f0a 0xbf424282390962 0x243a09ac41905ea 0x16d43a5822705e2) (w 0x121411c83ab0c86 0x1dd420c82f5015e 0x197229bc1350be2 0x12a42528247081a)))) (q (q (q (w 0x173432885370a22 0x9bc3938071072e 0x1dd437182690ef6 0x121425881350be2) (w 0x4d620c82f505fa 0x163439485511029 0xfd41e687c102ba 0x103c11e839b03be)) (q (w 0x89c32282b305e2 0xe141c086e50f8e 0x1dec19187490f52 0x4d42f887750dc6) (w 0x121420c82fd05ea 0x2be13880af0472 0x2bc31483990d1d 0x168c1858944826b))) (q (q (w 0x12c440884950a7a 0xc2c40e88dc82bb 0x1d3c171838110a6 0xd7c1ac88110f62) (w 0x77e1aa87870962 0x22da113c72d10b1 0xd7c21583530e96 0xd543d3830b0f0e)) (q (w 0xc7c43183ab07c2 0x1e1c2278787044e 0xb440ca88a28473 0x252c17181ef0812) (w 0xd6440881df0e9e 0x8e409a83550f0e 0x7bc3e483a2826b 0xe5c31e419583b6))))) (q (q (q (q (w 0x8e64ae813483bf 0x1e144b1846703bd 0x1d2c09e867a83bf 0x1b8c19e838105e2) (w 0x1e1409a877b05f6 0x1b941d587b303be 0xf2c09a413d8472 0x4f609a8683027a)) (q (w 0x4d411c82fb0431 0x4d609a8683027a 0x11417a88110ee9 0x89a09ac135008b) (w 0x4d419483810272 0x50c108803a827b 0x1ec12080f10402 0x1ea409a80af08c2))) (q (q (w 0xc8c1a183410ed6 0x4d417e82f50ef6 0xe2201dc13d0f0e 0x1f1c3bd413d868a) (w 0x4d20a1c2fb05ea 0x1d220efc03b1006 0x77c3c38211937a 0x231a01dc1350076)) (q (w 0xec022413586b2 0x11613980488077 0x1eac12d826d0d6d 0x200c46840498076) (w 0xe4437941df86b2 0xc8c42c42198daa 0xe5436e42398522 0x47c09185ca8483)))) (q (q (q (w 0x1794091860485a3 0x4be09d812e85e3 0x2bc09dc26d0039 0x246a1aac0070076) (w 0x2bc191884501da 0xe4437b43898076 0x4cc09743918db2 0x90612086ec825f)) (q (w 0xe5e30b83950c29 0xe6637483950db1 0xa21f0c26d0075 0xa605f80c10106) (w 0x2bc34883950d1d 0x17ec1ca85fc8107 0x10ae1f2887a8833 0xe5404e883b0d49))) (q (q (w 0x113e04180af003a 0xf941e3816f07d5 0x22843c1416f9302 0x76c19c878e87d7) (w 0xce441c84368673 0x8641f588cb0f06 0xfae1b0882a8433 0x86617587830432)) (q (w 0x12ac25281230cfd 0x20444a582e3086e 0x1216414878306b2 0x1cbc49487ad092d) (w 0x12c429985350a32 0xfac24282188a33 0x8663c1835f0f06 0xce438b85af0e11)))))) (q (q (q (q (q (w 0x12c40ed868111da 0x257410c43eb8246 0x20440a421986aa 0xca4113408183b6) (w 0x38407c43558432 0xbc43c582470906 0xd64408894b05ca 0x228438e871b06c2)) (q (w 0x3e610c83550076 0x3e4241c8a10e3d 0x1c5419c860681f3 0x76c2ea44858bce) (w 0x1eec2508815049e 0x12542d285ab0b66 0x14de20784b108ce 0x17a42a8c3390c11))) (q (q (w 0xd8424245698a6e 0x178c0ca86ae8adf 0x65629b80af0d32 0x86216ac2df05a9) (w 0x48426a45378ed6 0x17a435a861f09ab 0x3b407081950e2e 0xc7c4a5856f0a6e)) (q (w 0x86401d82270616 0xfaa0cac0f906aa 0x252c2f5878f0a32 0x1c941b0860b06b2) (w 0x1c8c35b80af0d42 0x3e41aa81950756 0x3e4076853681f3 0x13ea07cc2190076)))) (q (q (q (w 0x86407c82270652 0x1a9207cc35f12ba 0xcf411341958172 0x20ca1aac21910c6) (w 0xe6411c894b09aa 0x20c404182190172 0xe5c1ca86a501f2 0x14dc07680e1003a)) (q (w 0xb2410c803b015e 0x135607c8355106e 0x149409085330501 0x91c0e88187046e) (w 0x9cc25586a5106a 0xe5c41982e3072a 0x3844a58293003a 0x1dac19e80c301da))) (q (q (w 0x20dc26a8241044e 0x2bc258883106aa 0x74607c82190076 0x11601d81870089) (w 0x160c1fd839b0711 0x94c02282370a56 0x3b407086b10c3a 0xe041c282b30186)) (q (w 0x1e9411587130646 0x86417a829305ce 0x94e0e882fb0076 0x2e4140c26d0d61) (w 0xec3d282530e36 0x1c7407c86e705ce 0x74417d80af0d36 0x7bc07686b084a7))))) (q (q (q (q (w 0x119419f8347070a 0x94c0a188090e36 0x1b9c38e869b0526 0x3e410c803b015e) (w 0x3b60e882fb05ea 0x12142b480b90d5d 0x7407681d105fa 0x20205cc0af01f2)) (q (w 0x2062e485ed0242 0xb442ea80450fbd 0x30c07080810672 0xec17e8323070a) (w 0x22ca022c2f50526 0x1f9400983cd028e 0xfac091822b0ab2 0x1abc301877b03b6))) (q (q (w 0x3b417e80450bc6 0x86401d81d101d6 0x4e05780f9003a 0x1a642e983390be9) (w 0x74417e80af0026 0x4e0e8877d01da 0x2e424285690d31 0x3b40e882fd015e)) (q (w 0x74417a82b50026 0x1c5c2a880ec8027 0x74417e80130bd2 0x4e0e882f5056a) (w 0x1f94153885f0d01 0x12c40ed83eb0246 0x19bc17e85eb01da 0x864075877b0456)))) (q (q (q (w 0x3e400e803b03a2 0x182c05780130d42 0x74417a82b50026 0x1dea009c03b04da) (w 0xbec00988090682 0x218a009c1d105ea 0x252a022c2190472 0x20dc19c88330472)) (q (w 0x3e44188219008a 0x18540708536808b 0x9040228399089e 0xe5410c803b0832) (w 0x11605780f9003a 0x9b402286830025 0x221c47740458076 0x89c3b5837f10c2))) (q (q (w 0x20610c80450026 0x4c17a82fb0c85 0x4a022c0450102 0x1cca009c04506d2) (w 0xe62022c1230b5e 0x652040c397089e 0x741648399072a 0x2e605780830482)) (q (w 0xb8c21b88890089 0xd64408874f1296 0x232c022c7830026 0x3b641487831142) (w 0x1e2c4a58123086d 0xbac127878306b2 0x20ac07683911052 0x3b63c1835f05c2))))))) (q (q (q (q (q (q (w 0x20d207cc8030025 0x20b40d6897d04e6 0xe54009803b015e 0x656041809d0ebe) (w 0xe5a0e8c2ed0075 0xe5435281d1032a 0x2bc07680f9003a 0x3e607680f90832)) (q (w 0x184c35980490f15 0x1c8a024c7df0d6a 0x1a8431086b70fe6 0x1024168817b0092) (w 0x20443a7894b05c6 0x1dac06180e106b2 0x2e407680130076 0x4a024c0af01f2))) (q (q (w 0x7bc304846702ba 0x17dc30380af0bea 0x3e402484190c16 0x604014404981da) (w 0x1f7c04288330fa6 0x30c05f894b05ae 0x138c3b5836510c2 0x27408f885b0a6a)) (q (w 0x193c35c86d10106 0xd7c0e88397072a 0x741ca86a50832 0x3b4057835f0482) (w 0x226443040298092 0xec13680288093 0x1a042c95d0053 0x2bc042801d0422)))) (q (q (q (w 0x7205cc0290026 0x2160578007010a 0x3ac48788f5025d 0x21416586730752) (w 0xbd4009803b0172 0xa61f0802905f6 0x21601483610f05 0x1daa05cc3610051)) (q (w 0x3ae01d8085021a 0xb8c444848b0cf9 0xd9c3a788330592 0xe5c4898369056a) (w 0xe54120801301c2 0x20dc01d80af003a 0x21405c80290fc2 0x3ae075803b021e))) (q (q (w 0x4c07588990569 0xf8404280b90052 0x15e2014c0290efa 0x13ec01440858512) (w 0xd7c02288288173 0x20ac3c188a11196 0x1e0c1b087830172 0x3ae0098803008b)) (q (w 0x4c3f8847f10c5 0x1cd44be40ed8052 0x47c3408919079a 0xe5c0e78395013a) (w 0x74441b801d106a 0x9cc07580830832 0x2bc25880ed04da 0x20e02280130076))))) (q (q (q (q (w 0x1d3c013845710cd 0x244c10183090f26 0x4c02280ed0106 0x20420c40838052) (w 0x74401d826d0172 0x23a040c083008a 0x20c04083610092 0xa60098029008a)) (q (w 0xec057813b12ba 0x4c01483cb000e 0x12ec25a871e800f 0xa6003823a8027) (w 0xee25a84b70e39 0x11608d81150b95 0x6ca024c1190bd9 0x1c3ac4081800e))) (q (q (w 0x1c02f86528107 0x2e60a58222815f 0x122075c05f0135 0xae442e4049822a) (w 0x18bc08d85d881db 0x43625e86da81f3 0x3aa097c4bd0df1 0x1c39d40eb800e)) (q (w 0x5760e782788277 0x1c920c0c0070e55 0x3b20cac4b9097a 0x47c30641b38736) (w 0x17da024c0490bde 0x53c2e941d186c2 0x55c20a42118bc2 0x86625c884082af)))) (q (q (q (w 0x1a6a113c26f090d 0x1b7a115c70b029e 0x1c3e7423b897a 0x183409085cc8483) (w 0xb2620f84aa84a7 0x94a113c007044d 0x201c36d4045808a 0x42e003810a84a7)) (q (w 0xde2168c0070695 0x1c1a742e1800e 0xce6003835085d7 0xdf21a3c0070699) (w 0x1c177434b800e 0xd36003885085df 0x22121a7c0071105 0x1c39f4351800e))) (q (q (w 0xde600384b286ab 0x16fa1bec0070ef1 0x1c3ad437f800e 0xc5600383148713) (w 0x20920fdc00703f5 0x1c2784391800e 0x26e003809a872b 0x210a1cbc0071009)) (q (w 0x1c2214399800e 0xae003802a8797 0x1d1a1f0c0071175 0x1c21743eb800e) (w 0x10660038592882b 0x15ca217c0071321 0x1c0e24437800e 0x110e0038590838b)))))) (q (q (q (q (q (w 0x249a039c00700e5 0x1c0a9444f800e 0x115e00384dc82a7 0x5e2242c0070a39) (w 0x1c2904179800e 0x10c60038430890f 0x165a1b8c00706e1 0x1c1ba448b800e)) (q (w 0x12c6003862486eb 0x1fba259c00710e9 0x9bc04d4007800e 0x137643f82ea89ab) (w 0x4f64c4813d0c51 0x26a271c2730135 0x9cc31e44f1809a 0x147613686b28a33))) (q (q (w 0x138a290c26b0135 0x9f426a452b80a2 0x154602684d48a6f 0x15660e783070e35) (w 0x14fe19b806f0a7d 0x42a2b4c32b10c9 0x19604680bf00ca 0xe8a2b7c2f51309)) (q (w 0xdfa2b9c3790a76 0x15bc15a45798b66 0x46c31e82730d0a 0x14622b7c9130bce) (w 0x14662b786070232 0x179c28c85590d09 0x14662b786070246 0x4ec29983a30a39)))) (q (q (q (w 0x15bc30381190c7a 0x91c425451d8972 0x14cc2c682790876 0x252c1a084bf0276) (w 0x147439183070e36 0x15bc30381230bce 0x61c1c845198a32 0x1e25e80068a3b)) (q (w 0x12a22b7c3130695 0xeac43d4215842a 0x86447881948afb 0x86625e8720832b) (w 0x267a2c8c4bd0e2d 0x18ea2c9c2fb0d06 0x21842c84597897e 0x164c430810c8b23))) (q (q (w 0x16964788218821b 0x16ae25e88610e1d 0x15f22d7c9530329 0x6ba2bec593088a) (w 0x80403d8267001a 0x12a4137826b0386 0xc1c2be821908c2 0xd04408843f0852)) (q (w 0x23c4431833d0686 0xc042d78195083e 0xe9c48288628403 0x6542d7841f0402) (w 0x16942ad87a08433 0x4bc10085ab0432 0x218c408833d10b2 0x107c086859111e2))))) (q (q (q (q (w 0x164c0ca85af081a 0xd9411d410d8602 0x43404d83070b26 0x12fc36b410d90c6) (w 0xc0c2f2412f8b26 0x106c04d4195809e 0x6542cb82731296 0x267c1b28293097e)) (q (w 0x262086c10d025e 0x10a44604099883e 0x65609d830c825f 0x12c2100c3130671) (w 0xb7c16942198246 0x1eec18a423b8806 0xc3604b834685a7 0x213220dc1db0875))) (q (q (w 0x21fc19c44298232 0xd2c15f8508887f 0xa5c2b0838d0716 0x16b41bf86890536) (w 0xeb41f042978572 0x4ac1fd42bf8766 0xa0c14b438d824e 0xe3418985ad057e)) (q (w 0xa5e15c837f0afe 0xf4038826d0c61 0xafe4118314807b 0x14821c6c10d0711) (w 0x9ac00e450980be 0x15f62c183148ab7 0x103c25b813b10ed 0x164e0dd82228b23)))) (q (q (q (w 0x73c086803d0329 0x73c0ca45978cf2 0x132a2d5c4bf0b4b 0x88c10485ad80d2) (w 0x14ec291827b043e 0x6541bc81d903aa 0x16d610484ca8b5f 0x7600e826b0b2d)) (q (w 0xe221efc16d07bd 0x12c42ed45978aa6 0x74373803d060e 0x76086855b0cf2) (w 0xafa2adc26d0279 0x43401442bf8572 0x172e15c834a8b7f 0x1a5a251c5790945))) (q (q (w 0x15e634f84bb0fce 0xe222edc10d0301 0x1f522f6c29909ba 0x5ac00a81a3041a) (w 0x30413f8065017e 0x19612784a2802b 0x2fe1c089570709 0x9ea060c1150b89)) (q (w 0x4341bf4015802a 0x8362be83fa82d7 0x1ac2251c10d0329 0xe422bec6f501a6) (w 0x12dc1c445f183de 0x25e43c685d0896f 0xa241fa86c28bfb 0x4341b84615850a)))))))))) (q (q (w 0x1c6a312c3cf0c2f 0x434227464585fe 0x7342ac85e68ca3 0x9cc04d85190482) (w 0x156447887208ab3 0x128419d84748ab3 0x4ec2d8824f00ca 0x43428c819488eb)) (q (w 0x156438d81cf0ca7 0x10122acc2730136 0x17020d3c4ab034e 0x1b1c02a805b0f8a) (w 0x1a742ac863d0e06 0x80b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(3,16979533856),(5,98967590600839),(7,98967590600871),(8,927840490828922958),(9,138554572284025),(10,3568508561318233504757196377244577747408437258),(14,14362787926),(17,8560329705972183711912),(18,117110606110860),(19,139104597401805),(20,8590426144),(21,4722884455657577693222),(29,136355549028477),(30,14362001441),(32,8670956118424497135763),(34,86871888756769),(36,86871888822305),(48,193138595101796551330933850118),(50,576529479028670523),(56,14362820694),(57,563012079788089376),(63,139104933011644),(64,8389091360),(65,68723436552224),(66,32040297801453765893636102),(68,111829881547431942942285874),(71,139104865894553),(76,9335174030111171952859),(77,1425454),(87,12281569311),(91,11843327642267988451354),(92,1396172513025007638),(93,1540294300586926150),(95,8080619762471717273746),(96,1441222253462413341),(98,7600896314770914394139),(99,8855419025868774957083),(101,117570471193471488694116358),(106,122407096840672632358789126),(107,1139539913509339343),(109,1825612478804273427332050008104978),(111,16309379303),(117,11677589535),(118,109412398870107956041179215),(124,927828394321231905),(125,487304290122605574901487157182466651111458),(130,1441220607819079727),(132,307042983687456028022492430370),(133,1288047087694594070),(134,129),(136,8855148809893817745441),(142,1139547611231772903),(150,91819019944070),(151,139104395567261),(152,98416089710726),(153,124804368777350),(154,15503909071),(155,14905419600110310195234),(156,120410953343179),(157,3383424),(158,963870386419859479),(161,139104530284751),(162,194621209362531),(169,576493741612023834),(170,10847144907794660253702),(171,1121523314097250473),(172,1085494518957400233),(174,1441222257086529583),(175,13429788193594314154028),(177,69823804979453883109982342),(178,921139219441970303187357696050),(180,7302553858654636807934968194465862),(181,416),(183,623997044324487282064853745838),(185,127008023109782),(186,10884029392041627942946),(187,1396146124410445865),(188,62126433886240),(192,70372771102752),(198,163425616307353245215308726278),(199,10994736874783114616842),(200,10994736881380184383498),(202,8590327840),(204,1058470170803527819),(205,8707921672960638042284),(206,117570471175457090184601610),(211,1139540463869247661),(212,8670987639222433071242),(213,33067857343278268256500813882572209388418291269666),(214,133606435250380),(215,7526978731887322857610),(216,139104865894573),(217,109416162059945487457017935),(219,94902890714777104454901799),(225,16980025523),(226,4722848401019082522671),(232,118209982709784),(235,1441222252254461969),(238,2271877479334687806636249575604240),(239,1139547060938957015),(241,9335137998015349203089),(250,92487031332919954129707026),(251,11289920815357093109778),(252,1121529913046163637),(253,38690090862199362336251929),(255,1094477525801844870),(256,12618090910408099020822),(257,131955691208848),(258,139104932962539),(262,576519582752784426),(264,8486322008206566809616),(265,4125806661722910743014263376384913609589063714),(266,139104596992181),(268,70371898499089),(275,927843790101921850),(277,8855473083357954695207),(284,1094503367010066638),(285,1062978719844090062),(286,1094498968963309715),(288,8120565792),(296,11585118260682304167978),(297,9298276038911934242894),(302,2515266397298923014271456770277404),(306,9335137998015349260457),(318,11806492730052850343968),(320,131952066560058),(327,14794739153262386675778),(331,316950433232153379682829066271),(336,12027664488512367419398),(338,118211392749703),(341,8523413693231168536710),(342,1090001416650145997),(343,981880385942798367),(346,1671321),(351,4722852930459380867114),(352,12175256455500821782538),(353,1053962723422486667),(354,1085496717980852429),(356,139104396075196),(360,188022327492678),(361,3022976),(362,128656686538890),(364,1630361895557636173),(366,297137347494716228791800496162),(368,1558296054712647754),(373,188022327394326),(374,14698143901),(375,183623744045126),(376,1080947483117223969),(390,1540278906819698713),(394,3473536),(397,12470404365078758055954),(398,12470512451469814947858),(400,16617195862012337906097615151594356742),(407,133605360902291),(408,96768768655403),(412,1540278906820018198),(418,711652309847171095),(419,188022327492630),(421,1558295504352788506),(422,8389599347),(423,70372435574806),(424,576508584750628889),(426,8590925940),(427,8523418197380820164758),(440,8590925928),(441,282270278373146871828672757766),(442,188030850195478),(444,3539072),(445,12765628834750780792858),(446,3440768),(447,3408000),(452,3506304),(454,428),(455,175929444130848),(456,576493191252230170),(457,247605539200129040543652315146),(458,576478346570055702),(459,1396211548909133874),(460,68723436568618),(463,194620672491619),(464,194621209395299),(465,175930249535536),(467,15705358563),(468,16242229475),(469,16242262243),(475,3209981194294905790490),(479,108202698242195238399959087),(481,9298140900131283918875),(482,129207784546474),(485,68727060914280),(490,2454431560583041301546289728946210),(492,108202661326189092844003375),(495,2271889873848535090615370587144226),(496,576524531696156754),(497,549957784193497929607120731413282958934050),(499,1080950781652107311),(501,66528239034471),(504,14942159963120948469778),(512,139104530112700),(514,6288146195121362997447734552002600),(515,129207784603818),(521,1134986279256449055),(522,10551785325185745502233),(523,2535600817311215543840439949131810),(524,576493741612089370),(525,1657395039200706577),(526,13429788193594314162220),(528,15089945614031377539106),(532,1288077324264357913),(533,9187564043226314358990),(535,28455182449),(536,76171477310785264599171193),(539,563012083009732650),(543,1932092074401251350),(544,16980582641),(545,68727060914224),(551,576487143736950822),(553,1117005965338992671),(555,4612095878432226017311),(556,927841589400092719),(557,1135020366399242287),(558,73450582456316567458594962),(566,98967590625448),(567,1062978719844040911),(570,921066079466777105720622407732),(571,9335169524304802873450),(573,1080977170870698031),(574,13651113095330338922551),(576,1062978719373934731),(577,138552894521456),(578,66528037167136),(579,4722884429816101527578),(580,139104664256693),(581,4178636939805184104210838994542614),(582,138555110105268),(588,837748699420811295),(589,1121530463808970936),(593,393248),(599,927843781712404511),(600,70371898556433),(601,4722776342873476685846),(603,28723617905),(608,14351864145614343323654),(609,13651153631026661179442),(610,14499438098204019736582),(611,14647012050793696149510),(612,14315123789751604543522),(613,2312442300355490579888528234397714),(614,14942159955973048975366),(615,15089733908562725388294),(616,15089887040847405711394),(617,3449143),(618,1499182),(619,3514655),(620,3547451),(621,1040449725516931207),(622,235851083202582),(625,1302574),(626,3514649),(629,8043744286519219970071),(631,100065826422838),(632,11677196305),(633,14499591230488700059682),(634,14794739135668052885538),(635,3187043),(636,3186983),(637,16980525271),(638,3186987),(641,14647165200672710262850),(644,12550004767),(646,3481903),(647,3547439),(648,1103511116020621519),(649,3186995),(650,6863008500583537827867),(652,16241279009),(653,9150639005139001606187),(654,4722848400468722704410),(656,1531950),(657,3547447),(658,3383611),(659,3416379),(660,13208332681419566997542),(661,10670956561),(662,9298276039463033012434),(663,111829881506892948957519927),(664,1761483),(667,11806740436282249805856),(668,1080977169931173935),(669,3547457),(670,129207314825421),(671,16617236416925606785221221818539524102),(672,1360149213027319846),(673,1080944184179867760),(674,76473561182725833286451372),(675,15052993570294320398402),(679,108203104088588605979025455),(680,12281176081),(681,3514703),(683,188583223697440),(684,16241647730),(685,963873136809541655),(686,931005871798895159291025457210),(688,3416411),(689,3514715),(690,1116972981198831736),(691,10551929453568162258970),(692,8523382168583599734931),(695,12765664862997775466522),(696,16174973135),(697,70377133269040),(700,13873068562593222631478),(701,8855491099955487432747),(702,8855419042361449373723),(703,3416427),(704,8855364976073895190575),(705,3481963),(709,576508585757302815),(712,563013732679901244),(713,1396146124343336982),(714,684626311351885848),(715,2744448),(716,3416435),(717,3449203),(720,98968060395688),(722,70376327864352),(723,3088753),(724,9298240006267967471818),(725,7583686688),(726,2312442300355490579888528234397719),(727,2596430713752214895134958768373792),(729,3416445),(730,2312442301262406305528384630046738),(731,1035941170838364191),(732,76473450479738993235148974),(733,1941716),(734,10551947470165694996502),(735,491552),(736,1396163716932059167),(737,139104530301141),(738,1441222253462421533),(739,1022435325195247754),(741,12765628834200420999194),(744,1441222257891827744),(749,4026925088),(758,576517382991372310),(760,4722884429266077171738),(766,38690238431632957410377750),(775,1855553423609913376),(778,199027308986435),(779,991336),(780,86871082917935),(786,8121098343),(787,129207314800794),(801,1139547611030438092),(802,1089984919008854128),(805,837749804301860922),(808,26391433527334),(809,16241279024),(810,9150666051479267893455),(812,113260302041135),(816,9298212957725321977899),(818,1117005966950203423),(821,8670987639219748421766),(823,1134987379708313724),(825,76171182131347190535807180),(827,10551929440373620023313),(833,2040015),(835,1117005969567449119),(879,1117005966950203439),(880,1504261105521385542),(902,1139544858627047580),(919,3449209),(920,3088705),(923,3383599),(924,247606446115881703097323814922),(926,9298275992726473170974),(929,3481959),(930,16174530607),(932,129207314825423),(933,1117024664487215302),(934,1058466323385409671),(935,1736907),(937,14228775057),(938,3547423),(939,11142297321521979711530),(942,1080949679992578107),(944,139104396075189),(945,1135043461982617785),(947,2629947),(948,1728715),(949,1794202),(950,1139547611231568050),(953,3481935),(955,113261375897744),(957,1736911),(958,1695897),(959,37783396502000237560561704),(960,14430077081),(968,94909679945351480543248443),(969,14698578130),(970,3449175),(971,2810143),(972,133605831123122),(973,2547999),(974,16980541645),(975,1094504467595583658),(977,138552357650544),(980,120410617798795),(981,138548934582331),(983,13208413754460270542886),(987,8633787858466026315806),(988,8929278060856559296542),(989,3481969),(990,2170465435547780508135207559380998),(991,139103993151661),(993,203417369329699),(994,2028404386284037923462673126735878),(995,9335147007963584700620),(997,1441218404366417937),(998,13355929156955920621615),(1000,8486430102296889712670),(1003,2028466290842674116885172300431366),(1004,1080977167783026705),(1008,1974425),(1009,13208332681418425950255),(1012,1139543212648317098),(1013,16980476021),(1014,16617114724944771795730637837180223498),(1016,139104597450987),(1018,13651108582383788974135),(1020,1080943082922958879),(1021,16980082805),(1022,16980476085),(1023,11585073225236054728730),(1028,1139544862251368652),(1029,10671538203),(1030,131951059410991),(1031,14020088508102268911676),(1032,1761484),(1033,1117024664486174791),(1034,1657393389933256752),(1035,3449191),(1036,2007244),(1037,968389382498336903),(1039,14698586314),(1043,133605361377482),(1047,16980476117),(1052,1761425),(1054,1540278906819895327),(1055,129207314784410),(1059,131953677172766),(1060,819750799357165599),(1063,1094498968359362743),(1065,139104865894636),(1066,133605830647955),(1067,1099011915513651410),(1068,1053962723422486732),(1069,175930249314333),(1070,13356005721448725102666),(1072,2040012),(1073,1974484),(1076,1139539913509298381),(1077,1099011914909311159),(1078,986403781008269466),(1079,76171477315286115515269330),(1080,13208413754460270772294),(1081,127000640020519),(1084,13208386729564038815782),(1085,1044962122311319758),(1086,10671570967),(1087,3514711),(1088,1040455772629491847),(1092,1094504467595583690),(1094,222108463186019),(1097,129207784661131),(1098,1139544311555645621),(1099,1089991520709935306),(1100,1090000317138518221),(1101,1974477),(1102,1441220607819079721),(1104,1974487),(1106,14698102859),(1108,1139547061408899277),(1109,12618090908207934595091),(1110,16711868620),(1111,86446276168209071780134943),(1116,927825091356794911),(1118,133055605555412),(1119,116562058264623),(1121,139103993176252),(1122,130306826453197),(1126,1089991520709894349),(1128,1139547061408850132),(1129,13208413748962376736809),(1130,11437508310083813433366),(1131,127006881923177),(1132,139104396075212),(1133,86441553801713007995387935),(1135,127007486197895),(1137,13355924648406880313355),(1138,1040455772629557383),(1139,139104597442794),(1140,1540294300586926102),(1141,87421711728787),(1143,136905439797450),(1144,2040049),(1145,9150679567226556440774),(1147,819750794995089425),(1150,1441220608355901472),(1151,14315123789751940145186),(1152,122407096840658888262115334),(1153,14905419600110645796898),(1155,927841588460568607),(1156,819698566514982929),(1157,133606435250389),(1159,14698496147),(1160,563016481592795168),(1161,1253521),(1162,109411771653782901061181479),(1163,810742502202261534),(1166,1094498968963571890),(1167,3367548648892260790728930442054176270729756678),(1168,1040455773166624934),(1169,1058470171944542378),(1170,11031603344631304355874),(1172,1396179110363324454),(1173,29922832695026112912244742),(1175,1878064273109434418),(1176,1094503917571063974),(1177,119860659699728),(1178,1094503917638443174),(1179,927843787483856943),(1180,1139543212648366256),(1184,73450730012249808406995078),(1185,15906562251),(1187,1139547611231781052),(1188,8486321992267675230262),(1189,1736849),(1192,1121528814205984944),(1194,16980517037),(1196,1139544862318485692),(1197,1121523315976298665),(1198,1761487),(1199,2072764),(1202,13355924648408021327914),(1203,124806650757288),(1206,9150404784419448447030),(1208,1878064824006230066),(1211,1040418382992457758),(1212,1396179110363324438),(1214,8486430115490425069607),(1215,139104395829436),(1216,75264524642109965081100456),(1219,963853886832238615),(1220,963870386016215063),(1221,9150620988537844391975),(1222,1089957980906864687),(1223,133605361377434),(1225,1396163716931960863),(1227,1441222253529522201),(1228,11437247068317056942099),(1229,10847144907794660253719),(1230,11807051242930184871984),(1233,1035914785915191329),(1234,136355885269144),(1236,747805852612901954708832616486),(1237,9298240006267967209515),(1238,7627097173532180577970737516093488),(1239,1914089222441812010),(1240,129207314800787),(1243,1794075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c4264819d069d 0x1b1c067827b0492 0x18f428c86670e06 0x43409d85330ab2) (w 0x19761248136819f 0x1543e284cd046a 0x13641ca809f014a 0x33c33cc10d06f2)) (q (w 0x1c0c36382fd0db2 0x156431e85190cce 0x1a142f3826f0d3a 0x7640e781db03aa) (w 0x1914067c6b30ca6 0x8d412484c88c8b 0x1f141a78107033a 0x194e086837909b2))) (q (q (w 0x194c0e9824b0301 0x43409d853303ae 0x1c0c36380470096 0x156431e85190cce) (w 0x18f4278826f0d3a 0x19142f386b30ab2 0x1d3c20f882e8303 0x8ea0e9c41f0812)) (q (w 0x107c4a883a90132 0x124c23287f08133 0x1c8413d85350e5e 0xf3416482470132) (w 0x14640e981c11272 0x14643074099821a 0x264391813b021a 0x18f4075871b021a)))) (q (q (q (w 0x216204cc6d90ab2 0x1ba406986f7063e 0x1c0c36384050cf2 0x156431e85190cce) (w 0x4341bc85230db2 0x1bda0e0c2910d3a 0xafc1fc80c3114a 0x68c0cf81a5046e)) (q (w 0xdfc2bf837909b2 0x13c18285e6833f 0x181a0e9c5590c7a 0x254374872106c6) (w 0x5b42de88db092e 0x67c42c81c10dee 0x4ec2d18715067a 0x128c08683790eaa))) (q (q (w 0x156431e86d90d3a 0x8bc13d419f8a32 0x7060868167043e 0x9bc0e9819f0525) (w 0x1b6404c805f0d0a 0x18f4067871b0302 0x1fc204cc6b30ab2 0x12ca067c5710a22)) (q (w 0xd9c4684181812a 0x1b4c04486cc833f 0x74e36786d90daa 0x218215fc1cf1029) (w 0xa6410043058606 0x101626e838c8403 0x18dc3dc897102d5 0x9ac42444098c7a))))) (q (q (q (q (w 0x13763bd868e8927 0x218a288c5510ba9 0xbaa24dc49b0682 0x22e431745bd813a) (w 0xd0427d88bc8bcf 0xca41ab83a68c0f 0xa443e34357923a 0x174625c85d08c1f)) (q (w 0xb0a13ec4bf04f9 0x12f40eb42c38f52 0xf7e1d783de83af 0x67a25ec4b90bf9) (w 0x12fc29b419f86d2 0x14de143853e897f 0x10c229fc4bb1359 0x12e403240138026))) (q (q (w 0x77e1af81de80cb 0xf7a009c48f0025 0x250c1c343df8392 0xc1c2f5443190a6) (w 0xcf446c88588973 0x1a4a180c8630602 0x1a922fec5ff012a 0x18f631786cf01a6)) (q (w 0x17ea2e5c0d30b95 0x1b3c34786a50302 0x76c2e646458c5e 0x96c35b46678c76) (w 0x18da12dc7ab0c26 0xd1a33cc6970152 0x126404d467b8616 0x19f64bf82928933)))) (q (q (q (w 0x1daa33fc2610091 0xd7c00e468181ce 0x1a46139863a8d13 0x54a34ec7970619) (w 0x46c2e946a7830e 0x1b1e08d85dc8d67 0x99228ac5150d25 0xa6c17541e183c2)) (q (w 0x18ec08a861c84cb 0x1b660e7843a8537 0x17a210ac2170429 0x48430482179226) (w 0x244a046e3823e 0x1b9605189988013 0x1ab20d3c425034d 0x1a62212c6af073a))) (q (q (w 0x61c3ab46e99292 0x1bb645488d88dd7 0x18ea37bc3cf0a9d 0x18a2381c5e50236) (w 0x1f842e446b38d66 0x1c8608c811b0e2b 0x10f2391c0d30695 0x1b1c31942d385a6)) (q (w 0x18cc04486388e4f 0x46431f47298c6e 0x10a4302472b8c12 0xd1a396c63b0afa) (w 0x2d440d473390fe 0x9e421a84a0816b 0x1cee1a6861e8e6b 0xa9239fc1db0bc5)))))) (q (q (q (q (q (w 0x8649081630042 0x15ac235839f07c1 0xaec15c84cd0fae 0x4ac4b2865e82c7) (w 0x167c23a42a5824e 0xe6421084490577 0x160c207825107ee 0x16441bc84d9085e)) (q (w 0x108415d439f849e 0x106407f82208577 0x148c29d81e70ba2 0x1c207fc24f06f2) (w 0xbbc16886db0caa 0x21fc2a983f3088e 0x133400b82ea888f 0x21741b7806f0636))) (q (q (w 0xf44387844708aa 0x1b2433485470562 0x160c1c4887f0e0a 0xec1bf8599085e) (w 0x93c2c8833b0866 0x1ad40c5840f00ca 0xe7416e42eb8aaa 0x160c175828d05b2)) (q (w 0xaec2108065085e 0x1ad4219803b081e 0x76433481d5026e 0x9cc31f40658e0a) (w 0xeac03283ca851b 0xaec22281ef0ffe 0x1c143348573073e 0x10cc01d837909b2)))) (q (q (q (w 0x1ad438b840f049e 0x3fc146851a80cb 0xde426c806504a2 0xee35a84330076) (w 0x196085804b0195 0x206401280430a89 0x262012c3031296 0x72c0ca404384d6)) (q (w 0x1a142ac898c8133 0x656086813a81ff 0xc1c07f428d8a66 0x3fc2d2871a81ff) (w 0x3fe28c810d0d0a 0x3341ca806b0695 0x882066c3890ac6 0x148c04a83950462))) (q (q (w 0x10c07f42dd86f2 0xa4118834e8087 0x1152014c10d072a 0x130428181eb0622) (w 0x107408485850b0e 0x6c0d2816d086a 0x21e422782b10066 0xdfc2cc83150e86)) (q (w 0x6e1ce820d05b6 0x3fe1af86250c11 0x4261ac877b0bf5 0x181207fc0ff0c01) (w 0xd6407f81eb90c6 0x18241a6804281ff 0xd4c43742eb86be 0xd7c24e82eb11e6))))) (q (q (q (q (w 0xbae45080ff06b2 0x108c0ef83a50475 0xd64175860b11a2 0xd7c08482e701fe) (w 0x19fc00340ff9022 0x4341aa84650952 0x17cc41c85948477 0xbae13685ef04d6)) (q (w 0x1194188c3290f21 0x7ae2c881ea8637 0x119423383110085 0xd7c304835903d6) (w 0xbac1bc84d90bee 0x17dc12780ff0c06 0x263c21841eb85d6 0xc6c021431186be))) (q (q (w 0x9bc2fa81ef06aa 0x182420c86a70136 0x172218dc37909b2 0x109c41c86050836) (w 0xc6c12384ab081a 0x20441af813b0b1a 0x3fc17585f70c06 0x7ac30583110186)) (q (w 0x1dcc370413b821a 0x12ec3a58315052a 0x1c30441eb8866 0x91c031827885d7) (w 0xbac4a5895f0b92 0xd641af83790a76 0x160c0d94063821a 0x181425a831503d6)))) (q (q (q (w 0x17fc031860b1142 0x180c1af86090276 0x1812031c10901fe 0xd7c30480ff8c4a) (w 0xd6443180630c02 0x4262cb86e080c7 0x4ee0ed811b0105 0x113a0d9c9310085)) (q (w 0x10a0f5c15304ee 0x6dc494407f80fe 0x247402141b783de 0x181404e869a85d7) (w 0xc0617d83008623 0x10a18dc09500c5 0x8e4021434b88c6 0xe6c226834a8473))) (q (q (w 0x1db402143538616 0xc6e18d898686df 0xdfe1af88e90039 0x8340c6829d0211) (w 0xc6a0c6c10d0572 0x24021429d8fc2 0xe2633384a28013 0x11602489130089)) (q (w 0xdc608683db06e1 0x178213cc10d04f1 0xe8c315439f8236 0x4340ae43cb8c82) (w 0xb4e08682d282bb 0x10762e681190b91 0x1074091811b0bdd 0x844028897c883b))))))) (q (q (q (q (q (q (w 0x10c63cf80428423 0x10a194c3290085 0x1184021443588be 0xe961d28042888f) (w 0xeaa0ffc1ff0085 0x43413f43ab888a 0x112623c804284ff 0x1252226c47f0085)) (q (w 0x43424b444f821a 0x1186086849088bf 0x10a191c3230085 0x11141994327864e) (w 0xcb619680428667 0x10e221dc10d0875 0x4342504439821a 0x7f60fe804288c7))) (q (q (w 0x10f213dc10d04f5 0x11141d4443d821a 0x11ae42780428753 0xd3a23ac52d0085) (w 0x4341a8434f821a 0x11e62e1804286a3 0x10a23fc10d0b15 0x4341aa44918c1e)) (q (w 0xde6086837886ab 0xc521bec10d06f9 0x4340fd4315821a 0xe46086839083f7) (w 0xe5224ac7990085 0x22240214395821a 0x12862228896892f 0x214a25ac4451131)))) (q (q (q (w 0x111447744bb888a 0x146648580428a07 0x10a197c32f0085 0x7e4021445d88ba) (w 0x6b60d6804283f3 0xf82015c10d0055 0x21ac02143e1821a 0x14b64a380428a37)) (q (w 0x265a20cc10d0831 0x263c0214545821a 0x15ae44a80428ab3 0x712047c445011d) (w 0x47402141c5821a 0x161622288cc823b 0x15720a9c10d02a5 0x434243455d821a))) (q (q (w 0x4e2228012890f 0x122a2c3c8570085 0x434258448b821a 0x8f611e80428963) (w 0xab2259c10d0965 0x111445442ad888a 0x13ee22284fa8b17 0x10a0d8c4450361)) (q (w 0x209c021459590aa 0x94e22282528b2f 0x30210cc10d0431 0x4342f840c1821a) (w 0x16be08685ae8b4b 0x17120c0c10d0301 0x43400a45c3821a 0x171649a8042802b))))) (q (q (q (q (w 0xa5a2e4c10d0bd9 0x4341064297821a 0x74e22281d2841b 0x10a2f6c4450c0d) (w 0x11140cf435786ae 0x10262228408833f 0x147220dc10d0835 0x434322451d821a)) (q (w 0x100620080428be3 0x1a9a04cc10d0131 0x4342b945f3821a 0x181e08687348ae7) (w 0x58a307c10d0db1 0x50c0214163821a 0xaee08682ba8287 0xb72222c4450dd9))) (q (q (w 0x43406642dd821a 0x6e086801a819b 0x7aa084c10d0211 0x37c021410d821a) (w 0x37e3ae86b08087 0x12220f5c39d12c9 0x109e25584a9084e 0x122618a839d135d)) (q (w 0x1916357802b0d59 0x1abc356854f0d15 0x1a160f7834e8ccf 0x7bc28e46a78d36) (w 0x1b8623283548db3 0xd3434f46ed888e 0x1c6c00386a08e37 0x18441b08063023e)))) (q (q (q (w 0x128239ac35f0d3e 0x91c2ed44a1903e 0x1d1e48985d28e83 0x48608f81210bea) (w 0x156c3a5c369011d 0x1a4c1c6887f11d2 0x1a2a2adc735003a 0x654299855b0b86)) (q (w 0x1a7a090c6110242 0x1da4250455b800e 0x1e4a3a8c7350242 0x1d46090875106ca) (w 0x17d4308811f0ab5 0x1cd425d82ad056a 0x216a090c7510242 0x6542998611023e))) (q (q (w 0x48435083690bea 0x48609086a10e36 0x13c061886d0d1d 0xc2c18285d30cee) (w 0x21fc47483470d26 0x26242fa838d09ae 0xd7c4308369003a 0xab6314834d0d3e)) (q (w 0xc143148683120d 0xe1406184288c23 0xc34474830b0d26 0x26241c684d710fe) (w 0x1c6e2fa8629003a 0x174c08b86110ab5 0xab4350871b1072 0x241a156c5f50c52)))))) (q (q (q (q (q (w 0x18a415689130efa 0xb841c5828e855b 0x1a4056816309be 0x23a405d84c3003e) (w 0x1a3432386950626 0xd8400e80bd01fa 0x158c43f82b505ae 0x1a3c1be859b071a)) (q (w 0x11841ed83eb0efa 0x168c3a586a112da 0xab43f0869b032a 0xcca056c3690d3e) (w 0x3841c180f500ea 0xb7c17280ad0d26 0xab41b082b506ce 0xbcc34740758242))) (q (q (w 0x30c2b782b30642 0x7c0458091021e 0x158c1688347052a 0x741c6831310fe) (w 0x191c34a833506b2 0x1d417686930bea 0xdf200fc2ad0242 0x24647480758f2a)) (q (w 0x1a3c4a5852b0ba5 0x7e156801f0ef6 0x1a5a056c5310b2d 0x124434d85870c4a) (w 0x206400f869f067a 0xc0c182894b060e 0x23da05ec6b30177 0x17d427780f584e6)))) (q (q (q (w 0x2ec2e980bd0246 0x2f624b86968177 0x111a090c28d04f1 0xf3c05e416380f6) (w 0x1a7c22182d30d32 0x1d3c1b481db05c6 0x1a6c00f82b506ce 0x174c05d86a10fc2)) (q (w 0x79422340bd9226 0x105c30784e2851f 0x185c1aa858d07ba 0x4643148371032a) (w 0x2ec350868d0c8e 0xc1c34d80bd0bea 0x174a05dc3050d3e 0x2ec05e85f50246))) (q (q (w 0x6542d185788177 0x42440980ec817b 0x3b411c869281db 0x160c05e81ad0d32) (w 0x1a6c00f86a1085e 0x1cc42bc40bd8d1e 0x1244123851904f6 0xbf434d80bd0802)) (q (w 0xc0c05d83071296 0x1a8205ec01f060a 0x3b634580bb0102 0x1a7c07680bb000d) (w 0x9ac258867081db 0x2f407685d30176 0x174c028890881db 0x1372084c68f017a))))) (q (q (q (q (w 0x2f42e9836501ea 0x4ec31440f581da 0x1a6c05e85d301ea 0x1a843a0807e835b) (w 0x1a2c05d81db035a 0x1a6c05e85d3003e 0x6b417d8108835b 0xb8c25540ed81da)) (q (w 0x3b20d6c2610213 0x3d431480bd0926 0x3d623c8862817b 0xc52156c6e30c3d) (w 0xb4e1de82b58e86 0xb7e4c989290c55 0x3242e1824d016d 0x2de379861b0d5e))) (q (q (w 0x3ea064c2470955 0x266c10f40fb8396 0x148c1bc42e18442 0xc8613880ba85cb) (w 0x892199c277036d 0x16542ac4335829a 0x1194147433d88ba 0x7ee23381fa851f)) (q (w 0x5aa1acc59b06f9 0x10fc1c643658ac2 0xe2e207848886cf 0x4821edc18709a9) (w 0x1e541a343eb848e 0x16ac26a441786fa 0x10fe2d586b0885f 0x88a22ec5ab0c75)))) (q (q (q (w 0x844328447985ca 0x124e04e82228423 0x7941a3830b06dd 0x2741c6834f10fe) (w 0xf341e4863686df 0x185c0a382950772 0x148c2f784930b7a 0x18c41c6887f06f2)) (q (w 0x1aec05483748773 0x26c0c3820c86eb 0x1a8c24bc289050a 0xe342a982ee8987) (w 0x18b226ec2850506 0x17c31644df84da 0x146626e86b889df 0x1462295c2730c59))) (q (q (w 0x91c164451985f6 0xa243fa453184f6 0x17c35c455b850e 0xa1c14287228ac3) (w 0xd661ac855a8af3 0x14aa17bc2f711b1 0xd64351455b8af2 0x53c15a83c086b3)) (q (w 0x1121e0c2830512 0x91c130817904da 0x137a130c6c50a5a 0x17e226fc2230206) (w 0x46c08c85d71226 0x12140de84de8a5b 0x103436582610d92 0x134c2c183f510ba)))))))) (q (q (q (q (q (q (q (w 0xa141be8315041a 0x98628c86c50512 0x18b408d83050bad 0x1b2c1f584a68b2b) (w 0x160c1fa885d081a 0x9841f0831508ca 0x73c1438289050a 0xf82130c5190d8a)) (q (w 0x129e14382890ff6 0xa1c144846707c1 0x1b2c1f584a68baf 0x1b140e786c90bae) (w 0xd7c1ba43eb8a32 0x9b4316837d0f2a 0xe3a1f5c67507d6 0x15d429d852309be))) (q (q (w 0xa24141814f10e2 0x1182253c5190d8a 0xf3410784390b4e 0x51c0a485c50992) (w 0x1464362864d0d7e 0x147c3dd843a841f 0x146436281cf09be 0x129c3608431081a)) (q (w 0x103427e820f0cea 0x5ec0d084310322 0x1b140e7822d0006 0x1b0c25386c10a32) (w 0x119422740038cea 0xe9410f81e5086a 0x1b2a107c4d30e5e 0x14fc230840d0fd6)))) (q (q (q (w 0x51c2e283cd0872 0x1cdc397858d041e 0x137e28c86c50a16 0x10f227ec72f08bd) (w 0x17141e684fd0b1e 0xc26f81bf028e 0x1b0428c86c5039e 0x1b0c33a86c9094e)) (q (w 0x17141e684fc8007 0x9e429a820f028e 0x146436281cf0006 0x19d436484a70d82) (w 0x1b1424784850d86 0x11b2001c6750a32 0x10e420684310326 0xe940fc83cd07d2))) (q (q (w 0x4fc4d586508327 0x64c2e28023028e 0x163400186c9023a 0x19d40e7821b032a) (w 0x1b0c1d285190d8a 0x8e0ad81b28007 0xc08ec3c10d81 0xe33a826107d6)) (q (w 0xb2c33982e30805 0x56e0018358827f 0xa0c1be879505a1 0x6ce35d8193850e) (w 0x86c08e83a50041 0x56c26e86b90cea 0xe00184c30d86 0x1d400182d10d75))))) (q (q (q (q (w 0x15e2001c2870506 0x9ac001411d86ca 0x6fe1af86c882b7 0x14aa0adc15b06b1) (w 0xd7c00181f986ea 0x1e5440b88710d92 0x1b04144828306fa 0x9ea107c5190d8a)) (q (w 0x9cc316852d0192 0x160c30a840d0006 0x3261bc83150a76 0x156c35e833d03f1) (w 0xe941c6856310fe 0x83c0ad826b0d46 0x1b2a001c21b0006 0xc542c1885d0192))) (q (q (w 0xa2414280030d86 0x1a32001c5190d8a 0x1062064c00304de 0xa4c22686cb049e) (w 0xe1435181e50186 0x161c29e846b0696 0x56e001868d074a 0x9a414982c70351)) (q (w 0x224c001868d074a 0x56e1d2815b0646 0x1a3424b82690d45 0x56e0ad86c30006) (w 0x6a600182690d19 0xc346826f02b5 0x7e6138862c82b7 0xa2414182b510e1)))) (q (q (q (w 0x91c03f420f8d82 0x165404181790d96 0x73c13482710d46 0x32410786c90cea) (w 0x1fe001868d02b6 0x32433a82fb0ac1 0x1fc36282710c5a 0x19d203fc0030d1a)) (q (w 0x18b2064c27109de 0xc3468271023a 0x1fc35e81a90d46 0xa24497816a80ff) (w 0xf7a08ec07f050e 0x128c2d586170416 0xd7c364811d07c2 0x193414481930d76))) (q (q (w 0xed403f828b050e 0x1a3429681f880ff 0x1fe33a807f0006 0xbec3628871037d) (w 0xa24141837d102e 0x1a3203fc07f0d82 0x1fc35c80030192 0xc346826f0366)) (q (w 0x6b43f083088007 0x12b203fc9130efa 0x10a436640c98682 0x46c251411d8bf6) (w 0x243c078415b83b6 0x148c4c940f1870e 0xa8c23f801c8327 0x2cc2b441a9852a)))))) (q (q (q (q (q (w 0x47e08f85c28167 0x6b638f85d10d61 0xc02e80570981 0x13220dfc8ff0367) (w 0x88c10f819d0412 0x7240e581bb00a6 0xdf42df824109a6 0x1c7434d86630e02)) (q (w 0x22c0b941db8006 0x6ec0c941f9803a 0x196a0c9c3790946 0x83e092812b0a52) (w 0x42a130c0030fd9 0x185a085c2210f36 0xd7c38e828391ae 0x9b431d42858552))) (q (q (w 0x148c1118095050f 0x1a6c1b0860506f2 0xa161348285028e 0x16fa144c9130bc9) (w 0x6e40a940df81be 0xa8e14d80de8517 0xbac0048749074d 0x2603e807b00ee)) (q (w 0xa2203bc0a90729 0x37a03dc1110226 0x3a4071829b01de 0x3a629d827a80fb) (w 0x12f2077c0950c75 0x1c4a088c0950232 0x1f43b54113873a 0xa2640684a280fb)))) (q (q (q (w 0x1df4489853909c5 0x181408f861c85a3 0x47e0ca853305a2 0xc1403c86ed0e39) (w 0x8640f285e511d6 0x1b9c18886a7069e 0x9c434d82730136 0x43a03cc2d10c0a)) (q (w 0x47c06e80790162 0x53c24940798502 0x37641c86e68163 0x9ac04d81930512) (w 0x47e03c863b0232 0xd541a8830b051d 0xc14373871d061a 0x45c43f85e51072))) (q (q (w 0x47c3588181071a 0x1e431d807d0dea 0x47e1b086e6822f 0x9ae2f2877d0fb1) (w 0x1e431d81170c0a 0x45e08b86051226 0x111a140c2fd0e05 0x7f43bd83270682)) (q (w 0x12ca144c1170d36 0x1fe441c86e7012e 0xa2436b82690d62 0x18ec08c807d0dea) (w 0x181408b869b00f2 0x9ae489826a822f 0x45c144c0790c76 0x1e42a8863a822f))))) (q (q (q (q (w 0x115c26a428f8bca 0xb4631d86f50d62 0x1bd4189869d0e59 0xa3a171c6050c76) (w 0x1f417186e71072 0x9ac134811700f2 0x1c0a135c0790c76 0xa3e08c86051226)) (q (w 0x179440882f50fb1 0x6ba171c0790c76 0xbd43bd80c3010e 0x157c36b87550cee) (w 0xb8c37388e9009e 0x1f437a800d0bca 0xa2418d8605022e 0x9ac34d80790c76))) (q (q (w 0x18ec18d8090801b 0xa24135869b00f2 0x21e03e86f5022e 0x42a006c00d01ba) (w 0x376358857d03de 0x18ec00680c70729 0x187403d807d00f2 0x1ee03c863b001a)) (q (w 0x1ec054811f0635 0xb4203dc0790c76 0x1f403c871f0536 0x3403d869b04d2) (w 0x1c7411d82a280f7 0x1ec03c800d06be 0x1b9c1b080870dce 0xc3de400d810e)))) (q (q (q (w 0x1ee00184c680f3 0x1332002c0030009 0xc26740878006 0x45e0018546818f) (w 0x131208fc0030981 0xc48041af8006 0xa2600183d484d7 0xfc214dc003123d)) (q (w 0xc0ce42a38006 0xb4600187c4833b 0xdca065c0030195 0xc06d42e38006) (w 0x35600180d481b7 0x5217ac0030ca5 0xc03040158006 0x196001806480c3))) (q (q (w 0x63200dc0030035 0x8ac23c40038006 0x3ba0c6c69b0136 0x7941cb822104e6) (w 0x119428d84350d36 0xe9c1be835509a6 0x46414340ef8e16 0x96414442218c0a)) (q (w 0xd542df847308e2 0x9b411d871f0c2e 0xb5c33180430e16 0x8841af871d1022) (w 0x3bc38e423b86c2 0x9a404a869a81df 0x139426b853b002a 0x198c380838d06f2))))))) (q (q (q (q (q (q (w 0xa142a18287005a 0x18141af800d01de 0x3611d83610442 0x1dea077c0fd0915) (w 0x1aba110c2cd103e 0x19aa11dc7190ba2 0x88409982211362 0xad443c4285921e)) (q (w 0xe342258732850f 0xa2604e8355069e 0x98215ac8d5089d 0x1c1c16b840500aa) (w 0x1b7418b830f0cda 0x16fa130c861082e 0x10cc3d142cd84b6 0xb5e26a827108b6))) (q (q (w 0x36a186c05f0bcd 0xc3e10082991156 0x1a4215ec2bd11c5 0x1ac412484c9033a) (w 0x8d2193c6630e02 0x18ea1a0c233006a 0x25406e428f851e 0x22c0b980708697)) (q (w 0x1ac40f780dd076e 0x70417a43598afa 0x169429985230316 0x1c04251819506f2) (w 0x16fa0c5c7130cc6 0x374052818b0496 0x132206ec6b10afa 0x6c244418b823e)))) (q (q (q (w 0x7061bb83668037 0x42a0cbc1970901 0x9ea085c1ef012a 0x109a1b2c7ff0ece) (w 0xcac020426384c6 0xdce1d984c88083 0x54c0be818505a1 0x8d61bc84d9046a)) (q (w 0x18821bac1af0a91 0x23143c043778e76 0xcb40b143878652 0x87c11785d482c7) (w 0x8440de812304f2 0x148c0ca85330176 0x20e420e432d86f2 0x38c1c1439786c2))) (q (q (w 0x96c24340e38656 0x93c4af85ea8657 0x48c13c85d5048e 0x226c40681950a66) (w 0x9cc04d836100c6 0x48c2ea40639022 0x18e41c806284e7 0xe5a01dc03b0e49)) (q (w 0x46c2f1406380c6 0x9bc05d427992ee 0x181c23043838136 0x18c13683968783) (w 0xd401b820c80c7 0xde0ab809a806b 0xf6411281e506a5 0x23a437c4157829e))))) (q (q (q (q (w 0x1e5415a834686a7 0x140215ac72f09a6 0xc4c3544397810e 0xad41a943d583de) (w 0x1d8448b43538f2a 0x1f603e854287bf 0x1bec2ee813b0d51 0x236c35b413b8c66)) (q (w 0x15ca1f4c6fb0d42 0x5d417042bb8576 0xfae040864082eb 0xe861d080c70ad9) (w 0x19f21f8c8fd11fd 0x20e403844058802 0x13c47485d5082f 0x9bc34587e10636))) (q (q (w 0x109e075838d10fe 0x10a635b834d0d69 0x1994218c9130635 0xa7400f44398d3e) (w 0x12cc02f809b04de 0xc1c3904427884e 0x1012213c427087b 0x112e13d8405848e)) (q (w 0xe541a7805b05c5 0x1f84137868b0636 0x14ec22586b711fa 0x3ac35a805506f2) (w 0xd8403840eb884e 0x236c225c31b084f 0x17c04d826f017a 0xe3426b80eb0966)))) (q (q (q (w 0x1f842fe40eb887a 0x4643f085fe889b 0x1a4c226802888af 0x115c02f809b04de) (w 0xd92075c0eb0d52 0x240c2514365849e 0xbf42ea444d8546 0x1a942e886dc88af)) (q (w 0x75c125865c88b7 0x257a0ebc08704f6 0x11c62df846b848e 0x11c025820905c5) (w 0x12e2df8395069e 0x3ac35280810db9 0x179a23fc2fb08e2 0xbfc240c0fd0fc2))) (q (q (w 0x3ae075847f0e42 0x76423fc19d0991 0x12cc12582490062 0x7bc20c83910946) (w 0x1c14334869f0e3a 0x76417a448981a6 0x125e05786a48917 0x196448988390239)) (q (w 0xe3426b826f0136 0x125c05780d301fa 0xc6c4748416894f 0x56c43f85d51226) (w 0x105e34586b1071a 0x374302819f0e3d 0x34c34d834b06ca 0x37607584a7082e)))))) (q (q (q (q (q (w 0x177c120824b0915 0xd2e48385bf0b9e 0xd2c489831b003d 0x13c259805500b6) (w 0x129c20b848901ba 0x109c2fd40dd81d6 0x1a3c0f7810b076e 0x129c20b80d301ba)) (q (w 0x244c2ee40dd81d6 0x1a4c4bc815b0bfa 0x1bd41bc8523015e 0x3ac06e86cf0d52) (w 0x42e17e83e681bb 0x10bc07e826f0136 0xede07580dd06cb 0x37407583590d35))) (q (q (w 0x56c22b4359876e 0xd6606e835907cf 0x4d403888db003d 0x3741ac83790eaa) (w 0x56c37a4359876e 0x3ac06e83591266 0xd6607e828e81bb 0x3e21dbc0a90d09)) (q (w 0x24220bc0fd015e 0x374031803d0206 0x1c9c48985fe8207 0x46407e8103084f) (w 0x1df420e40dd81ba 0x2a409a80708207 0x2a422541358966 0x2bc259869b08af)))) (q (q (q (w 0x3ac36b86b10dea 0x122e4af86dc8913 0x8da253c247049e 0x12fc299852507b6) (w 0x1a9431e86d5094e 0x10c24480fd015e 0x2941cb423781ba 0x3342da834f05c2)) (q (w 0x121415c81d503b2 0x1a2c357824104f6 0x148c29d86ab0d6a 0x15fc152837900aa) (w 0x10c434c439782d6 0xc7405480ec87b7 0x33419b80c70aaa 0xf6c15c85cb06f6))) (q (q (w 0x13c02d84390696 0xa941cb80d30966 0x15fc1c6856300aa 0x11ac37d40ed82d6) (w 0x14ec35485d104f6 0x244c2ec42a586f2 0xa9407685f102b6 0x3f42448043046e)) (q (w 0xd94076c0dd076a 0x374021423781d6 0xc761f386b0854b 0x2f219bc0ed01d6) (w 0x8dc0768337026a 0x22c0b984ea826b 0x4d435486930052 0x17da076c0ed046e))))) (q (q (q (q (w 0x8de2ea81359226 0xcde07681190236 0x3e210bc2170e55 0x26c02f85e71226) (w 0xd2e07680fd04de 0x3f413c89130c05 0x79437642798232 0x19942e5834f0616)) (q (w 0xe342b180fd01f2 0x18c01e80bb0152 0xdee248894a86cb 0x1b742e5830b0dd9) (w 0xcc21cbc38d0ac6 0x93c1d18153038e 0x34c1bc853b072e 0x17c2b986dc8663))) (q (q (w 0x51c198809b039e 0xec1a7899303ca 0xd6413c836506f6 0x2ec05480dd066e) (w 0x18c1bc8523007a 0x3ac076834b054a 0x3b408c80fd084e 0xbf407e81028077)) (q (w 0x1dda01dc03b01da 0xa2a06ec0fd04de 0x91c1c285db0186 0xa4c3f884ab067e) (w 0x3ae04d858b083e 0x1b7406583f10105 0x17c02c86d10c9e 0x20a076c3790a76)))) (q (q (q (w 0x2bc36e824f0516 0x9bc04d80eb01da 0x3ae01d84970d0e 0x63c076c0870a0d) (w 0x84c12485be8207 0x5ac0ea81d90b32 0x1a7c38e81ef0946 0x1c920c7c7050cd2)) (q (w 0x7640ba42798102 0xbd2145c24b0492 0x7540ec805500b6 0x30c31342a58946) (w 0xad605482b48663 0x122a142c8df0509 0x26c0bc8073048e 0x125c05786d704de))) (q (q (w 0x1f8430440eb81d6 0x1a7c18087250222 0x13b445741118d6a 0x1f842fb82b503f6) (w 0x1c434583010d6e 0xec07588a10222 0x7c4c380288223 0x3ac45081110fc2)) (q (w 0x63c24e82788223 0x77c214418f8d6a 0xd8418d41df8076 0x3ac0ef801f0d0a) (w 0x36e0f880da83bf 0xb341ca834f01e6 0x1a9434580a9000e 0xa20fdc36d0c92))))))))) (q (q (q (q (q (q (q (q (w 0xad600f82798152 0x63c0ef807103f6 0xfbc0758111076a 0xa12075c0430076) (w 0xec07581118596 0x63e05785e681d7 0x63a0efc41701d5 0x3ac07e81df1226)) (q (w 0x2ec34285d4831f 0x77c08c813483bf 0x18c01e80bb0152 0x1a14075811b031e) (w 0xf40c780bb0152 0xec08880eb00c6 0xc8c3bd40eb8086 0x1d441e41118e92))) (q (q (w 0xdcc1f0418f8616 0x724016892b023e 0x1f0c0b0812d0396 0x28405382290bb6) (w 0x70c123859b0116 0xdf40778207042a 0xcfc038870d0952 0xc2c01d831f064a)) (q (w 0x9bc42c809b0526 0xb6075803b0b16 0x3c005831f0555 0x4bc42c82630526) (w 0x9ea005c3ab0b16 0xbfc2f4400f8516 0x29e137809b009a 0x220404585690ac9)))) (q (q (q (w 0x24840a38021044a 0x1c2010c69f0442 0x7bc26980210b82 0x1ad4053869f06fa) (w 0x8607583ab0076 0x88449080b30259 0x14cc06040a791ca 0x4cc23a40b3832a)) (q (w 0x30611c832f0586 0x552077c39b0869 0x132427c826502ba 0x14cc09081d503b2) (w 0x4b61c6887f032a 0x4be09285410cc5 0x56401d800b0059 0x94a005c0eb0756))) (q (q (w 0x6542d18461015e 0x2c450887b079a 0x2e07583ab0d0e 0x9bc04d800708a5) (w 0x17c03986dc805b 0xb40acc0fd08f6 0x2c137809b095e 0xd5c3b182288017)) (q (w 0x2fc2e381fd02c6 0x156416180c108ea 0x2fe19484db0472 0x8e41b5891301b9) (w 0x3ac01680fd017e 0x239a005c03b0016 0xb52016c3010bda 0xddc3b584a101ca))))) (q (q (q (q (w 0xec0168063022a 0x26a005c00b01d6 0x2c11c826f117e 0x2e07580fd0076) (w 0x8600580070041 0x91c25581b10859 0x26c010807d02f2 0x884053826f0b0a)) (q (w 0x3ac1d588e50076 0xbec00540218016 0x14440398412814f 0x239403e802105fa) (w 0x9bc04d803b0442 0x29c075800b0756 0x178c20785ea8043 0x46c039c2fd0c1e))) (q (q (w 0x2394016843d00fa 0x6542c682210756 0x3ac010826f0136 0x50a010c00b0076) (w 0x1f6010800b01d6 0x1ac438f824f01d1 0x14cc04d838f06f2 0x1f4053819504de)) (q (w 0x1634039809a80fb 0xa040a1819504de 0x8403e843d0236 0x2e07580fd0016) (w 0xe5432480db0d49 0x860798685069e 0x1ce075802d0075 0x8203ec25b04f5)))) (q (q (q (w 0x1cc03e801f08ae 0xec1b681950a66 0x8e443140218016 0x1ce01d802101d6) (w 0x1c203ec0070d69 0x2a418d84ab070e 0x2f42df8029048e 0xec010800b00fa)) (q (w 0x55400081f6814f 0x132427c851305c2 0x16bc47e825903b2 0x12bc35b824104f6) (w 0x1aac32486b50d16 0xdf42698021076a 0x1cc0ca8533035a 0xa2000c0a70016))) (q (q (w 0x405e82790896 0x8617d80018016 0x195403882b500f9 0x2c00083ab0042) (w 0x4e42cb407381d6 0x3ac0398142814f 0x2c05e40738002 0xa40398428817f)) (q (w 0x195403880bf0152 0x3ac00083ab0042 0xbc03680608043 0xe54025834f0032) (w 0x192435885af0326 0xa405482e70d56 0x2fc05380710152 0x401d802105f6)))))) (q (q (q (q (q (w 0x77c34281348003 0x2a408d81190176 0x2c05d8063007a 0x63c3c940218002) (w 0x93c096404b8922 0x3e438185eb0bbe 0x79c4a58063007a 0x134c0948993046e)) (q (w 0xed411c837d069e 0x12c08c811b0152 0x2ec01080fd087a 0xec0008063007a) (w 0x1232005c0eb0016 0xc2c1f684470282 0x51c0d4883d0792 0x21fc26981e51326))) (q (q (w 0x2a41c6837d069e 0x1df417e841c8043 0x407e800b0077 0x2e14685308003) (w 0x34c06586ef0991 0x904242800e8097 0x1bf432d869703de 0x134c0ca85330e16)) (q (w 0x57c106400f86fa 0x167c0b2822f07ee 0x92412584d10b12 0xfda030c37d0b36) (w 0xa1a039c183034a 0x128c030816d02ce 0x21a030c39d0b7e 0x83400b80a78066)))) (q (q (q (w 0x7cc118822f072a 0x134409b859f02ca 0xdf42cd82490496 0x3062388724817f) (w 0x24c0468047010d 0x4dc26481dd00ca 0x2361eb861680cb 0x194049c04d0971)) (q (w 0x1f8430584a3011a 0x1adc21982490496 0xe3426b866d0e0e 0xc6c4bc40658b7e) (w 0x2c0328710811b 0x1a92032c0c10002 0x244c2ea804f05f6 0x13c17d80c48197))) (q (q (w 0x1a2c469841503ba 0x3f4309825504de 0x205c1c684d70866 0x17dc32486ab06fa) (w 0x3160da84a30346 0xc6c12e8209069d 0x3cc137868b11a6 0x1aac1be8817018a)) (q (w 0x68c21286ad0c92 0x12ba062c0cb0946 0x31404d80cb85f6 0x403280c10b7e) (w 0x23413780bc818b 0x2363f0837d09a6 0x177c1ce81870355 0xc1c2f185e10b9e))))) (q (q (q (q (w 0x23404d81cd0396 0x10cc124824b0946 0x40b5857f00ca 0xe12032c5bf018a) (w 0x1894358408d8616 0x36e00380c0818b 0x36c00080130181 0x174435a401380ca)) (q (w 0x4a032c1950a66 0x4e0098065069a 0xf0a060c1b909a9 0x52c10f40db80fa) (w 0x92411880a50096 0x90413d80290346 0x65429980d30cae 0xaba014c37d09a6))) (q (q (w 0x1bd2025c26f060e 0xa428a804b085e 0x36c06986f90de2 0x1f435b40298002) (w 0xcf429883a68097 0xa64db802880fb 0x1e02069c1070b91 0x1c412385f712fe)) (q (w 0x1a2c2b3827b012a 0x1adc065809b04de 0xe3426b81950a66 0x1ad401480c5072a) (w 0x17a2065c0010d5a 0x1a1c13784f105fa 0xe5414e869e81b7 0x75417a40dd81b6)))) (q (q (q (w 0x396251805503b2 0x1b6c074c35d0ea5 0x1c74072815b0bd2 0x294304807101ba) (w 0x1a7c1ca81810152 0x1c1433486f901b6 0x47206dc0cb0052 0x244c2f040dd9226)) (q (w 0xbfc38a40f98c02 0x1c41ca8097009a 0x11e02381d6823b 0x14cc07e838f08f5) (w 0x4d626a812d832a 0x1c7a09cc00701b5 0x50609c82d7085e 0x1c1c36e80e50905))) (q (q (w 0x17ac1ae87530cda 0x25403880470c16 0x50435083e9013e 0xe5400b853309ae) (w 0x1c1c3368195071a 0x32c01480db0272 0x2405a864a8197 0x37206dc2210652)) (q (w 0x17c26b8659015a 0x9bc04d80fd071a 0x2d409882ea815b 0x37611e82210652) (w 0x14742f9851703e9 0x37408e40e58546 0x26c05680cf074e 0x4cc06e40ad84de))))))) (q (q (q (q (q (q (w 0xe0401f8135016a 0xfe19485590012 0x1c4a067c0ad0269 0x26c2d5866301ca) (w 0x284067811104de 0x2b41ca803f00e2 0x24c04d403f8436 0x56426a409384de)) (q (w 0x2d4004866e815b 0x2611083290ab2 0x182c02389130bd5 0x2403880970142) (w 0x14cc00b8093015a 0x1c1c3368195072a 0x4025803f0e4a 0x2606580290026))) (q (q (w 0x2a4038807d0189 0x435a86ad0d16 0xb1c1d3403f8026 0xd7419e85970526) (w 0x25403886090097 0x1d1a03ec69f0152 0x28434a8647008e 0x11e038813d0ace)) (q (w 0xb1c1fe80c90525 0x9ec1d38381048e 0x1f40238329067a 0x4c06580fd007e) (w 0x135c00b81950a66 0x40048395071a 0x12c305403f8052 0x1a84054809500e2)))) (q (q (q (w 0x40048395007e 0x2606580290026 0x10bc2be402980ca 0x1a9201fc63d05f6) (w 0x24057808112ba 0x4dc0a8826a808f 0x22842be81d90b5e 0x192435686a904b2)) (q (w 0x9042e8827b0d56 0x65429988fd0a2a 0x1f840ec86b08097 0x67418d82590992) (w 0x1924345824104f6 0x65429988fd0d56 0x14cc02a85d10012 0xa40258395032a))) (q (q (w 0x2400080470026 0x11c4ae845a808f 0x2424e81950a66 0x3f4057803e808f) (w 0x9bc17e8498807f 0x156057804b8d4a 0x93c04180c102a5 0xfe004803f00aa)) (q (w 0x1704068815105c5 0x1aa434585671326 0x174400980010d5a 0x135c26988fd007e) (w 0x6541c6837d0a66 0x24014804700e2 0xfe04a81d08053 0x156403880d30095))))) (q (q (q (q (w 0x1ab400980290186 0x36c11340478002 0x23f4226404b8ab2 0x135402ac1950a66) (w 0xe5402580710142 0xa40098009008e 0x1ad432486ab01fa 0xec423140478002)) (q (w 0x204023404b8766 0x156401440478012 0x16d2014c0c30026 0x134c12c806d0172) (w 0x2a41be85bf069e 0x4c004802900e2 0x435686490d56 0xe54009c0470d16))) (q (q (w 0xa6023868b007e 0x4c014807700e1 0x2404080470d16 0x4e19885668013) (w 0xa61cf89131345 0xfe000800901fa 0x85a023c4730781 0x19600480fd0236)) (q (w 0x10f407e8625051d 0x26004803f00ca 0xb2201fc1d904fd 0x20438c40658b72) (w 0x1f61cc871080ef 0xc2c40488c50949 0x20e228845508ca 0x4ac32f84370cd9)))) (q (q (q (w 0x174438f4093824e 0x2860ca8533012f 0x1962056c2890bed 0xda409e40af860a) (w 0x2e60a38282816b 0x40a060c3070ba9 0x27c09380310342 0x31600b84870b4a)) (q (w 0xa82064c12b0741 0x2a4052809f06ea 0x33e1c5801a8197 0x1640f881e900f1) (w 0x3461be84d3044a 0x7a4067829f00f1 0x89432283d303e2 0x1924355814f0cce))) (q (q (w 0x134c357868b0d5a 0x1a92067c37d102e 0x1d435686a90402 0x2ac042852e80eb) (w 0x14bc06a888c810b 0x2ac0ab836681a7 0xf6402b86e50192 0x148c1f7814f0532)) (q (w 0x3561be881706f2 0x18da06dc45f0d69 0xf3c1df40dd8c4a 0x1ac435686b50d4a) (w 0x3240c2821081cb 0xefc169829f0b02 0xdf440b83cf0f5e 0xde4291814f0dca)))))) (q (q (q (q (q (w 0x11f2081c5390dbe 0x18ac31b87b70e7a 0x2b605686b48223 0x6d413a407180e2) (w 0x4c60da8980823b 0x19209ac1b50335 0x6d40b74065836a 0x5064ad809a8273)) (q (w 0x26a0a3c1b50319 0x65c04d414b864e 0x26e0f0809a82a7 0xe9201ec0630079) (w 0x124a0acc39b0a5e 0x17dc06d85bd10e6 0x2e614a80b881b7 0x11941a3830b088d))) (q (q (w 0xd44227809d03ca 0x21fc0ca85a3003a 0xf620afc603071a 0x148c40b86e50192) (w 0x482064c37906fa 0x1a426582590392 0xf5c239821f0446 0x185c1a683550a46)) (q (w 0x1aac356814f06f2 0x202c11a41618c92 0x88c04580ab02c7 0x72c1bc8523029e) (w 0x72c0b1416d8242 0x88c090808b0156 0x18ea0b1c3790a46 0xfac31b800b0c4a)))) (q (q (q (w 0x10720b7c0090c56 0x18ec0bcc3070fc2 0x5be004816f01ba 0x636242818389c6) (w 0x12c406085d10971 0x14cc0c1818d035a 0x3920c6c007032a 0x205c0f780710efa)) (q (w 0x1df407f418f86fa 0x40c48980fe832f 0x205c10d819701ca 0xde429180b106fa) (w 0xfbc0a7821f031e 0x148c0c6803d00c6 0x12a2072c18306f2 0x1c2c0ae82470dc2))) (q (q (w 0x60c0ca853301ca 0x1941d480f481ff 0x60c07f841f01eb 0x1adc233855c81ff) (w 0x1c2c0828710831f 0x65429980e50d5a 0x17da072c18301fe 0x53c07289290fc2)) (q (w 0x60c1bc85230162 0x392082c18d007a 0x58435b419785f6 0x324368816c8337) (w 0x202c0868185045e 0x2ac08281970336 0x148c10f82230116 0x5bc1f7814f06f2))))) (q (q (q (q (w 0x60c07f818d007a 0x73418385e08193 0x416388824f0242 0x60c07f80c90d5a) (w 0x138c31f40c981ca 0x40a072c0c90012 0x20bc25d877b1296 0x9fc01e860f081a)) (q (w 0xfbc10d80e5039e 0x14cc38e870f0d6a 0x3fe06481950b1a 0x1c94127815d09c5) (w 0x1ad40ca853301fe 0x32438e80090c7e 0xfbc23b80f481ff 0x58c01e40f58866))) (q (q (w 0x3d4392824f0ba2 0x3944c581950a66 0x2431f86b50436 0x32607f80c90e0a) (w 0x3961d488691159 0x3d61d983ad08a1 0x6840c8806901d9 0x88c0188017024e)) (q (w 0x53c3ab8929043e 0x9240a4821281db 0x196c0f7824b1252 0x73c0ae80ed0d5a) (w 0x73c076815c81ff 0x40e115892881db 0xea4064886910c1 0x5be1af80c8821b)))) (q (q (q (w 0x1d41b380c30119 0xde43aa80a90ace 0x23635686a50532 0x2340c1c4e30c55) (w 0x86c0b7801d021a 0x4364898344811b 0x148c13c89790712 0x234271818586f2)) (q (w 0x23610d816f003a 0xbbc15982050805 0xf435686a50532 0xc0c20e416f8d06) (w 0x65e1b4818d90c2 0x324046819b89c6 0x11240138860811b 0x236064808d004f))) (q (q (w 0x86c21f85ab0205 0x2340d2c3790a46 0xe342a9816e8353 0x5be0d483a90192) (w 0x3fe0f780f501fd 0xfbc10d816f0206 0x654299849d091e 0x166c1bc85230a1e)) (q (w 0x9c064808d06fa 0x3fc38f40278192 0x148c28781950a66 0x2361be859b06f2) (w 0x2a42b3885b061d 0xc74352835f003a 0x65426b887f0a66 0x1adc358862b096e)))))))) (q (q (q (q (q (q (q (w 0x9c10d86490d5a 0x3141ca41038192 0x31604086410786 0xea401383ef027e) (w 0xa9436e416f8206 0x190433681a98e3e 0xdf42cd80f50102 0x9c08181ef02de)) (q (w 0xc142ea410389c6 0x6ae315811b02df 0x6c601e83b70c81 0x21820dac03b0205) (w 0x101a0e1c063096a 0x5ec0e8c3050406 0x7bc0da81b10732 0x3241d480270356))) (q (q (w 0x25a081c4e30206 0x25e0ca85330b56 0x6d60818027087e 0x6ac07f81cf0ae5) (w 0x14cc24783ef051e 0xde4291850f032a 0x324081837d0b36 0xda42fb40ff836a)) (q (w 0x1ab407686b0836b 0x148c28781950a66 0x21f41a741d786f2 0x23412784870186) (w 0x40c07f81d703de 0x9c064848f07de 0x4e009801c811b 0x884020874d0cdd)))) (q (q (q (w 0x190405986210026 0x4e1bc87550436 0x742f580e90c15 0x1bec1f4815b0302) (w 0x86c01386410e3e 0x5ba020c3790eaa 0xc74352804f809e 0x4a059c0c90c56)) (q (w 0x65429980270ba2 0x1c1c0d440138166 0x4c074c0810cda 0x9c1f580b3004e) (w 0x174402040138166 0x9c07481950a66 0x2cc1f580130166 0x3543444013804e))) (q (q (w 0x138c10d87110dba 0x138c21f86830102 0x23406480270026 0x9e34180c88027) (w 0x24da020c3690839 0x9c0cb84e3060a 0x1802059c0c90026 0xcb41b485fb01aa)) (q (w 0x138c0598305101a 0xf410d8027032e 0x4e064808d0026 0x1512013c14f1251) (w 0x14cc320860b05ba 0x14274408d832a 0xd0405180ab01b2 0xde426c834f0832))))) (q (q (q (q (w 0x1ab41ec86a4800b 0x32447880128167 0x91c4af86408027 0x32631585bf0102) (w 0x356271801301d6 0x9240b3812502e9 0x16fc25189290496 0x166c07a83790a46)) (q (w 0xd02074c1ef06fa 0x13fc0d784f30496 0xf7423482df02aa 0x149c29180ab0146) (w 0xde41a7861706aa 0x188c01e81ef02d6 0x18ec07fc62b0c6a 0x4c07583b50c7e))) (q (q (w 0xf7a06ac4e301aa 0x190204dc9550136 0x5e431f809b1222 0x35400980eb0c56) (w 0xbc2d2409b89c6 0x5dc09b81bd010e 0x28c12582491252 0xf409085230156)) (q (w 0x73c0f78379069e 0x18ac31186350b56 0x121435840d58c76 0x1c72081c09b0d6a) (w 0x13ec0d641378b56 0x1bd20aac1950a66 0xbb4188855711d2 0x121410d80df033e)))) (q (q (q (w 0x37c488871e81bf 0x86c2428155003a 0x4c075809b01aa 0x37e04d81370206) (w 0x43c06181bd0b49 0xd3c291808b1252 0x10a2081c1ef06f2 0x43e0318071033e)) (q (w 0x6dc1d140df81be 0x93c29d852309b2 0x35408180de826f 0x35600980eb0136) (w 0x35404d84b10181 0x5563e584b881bf 0x1c920adc5310ba2 0x14cc0ad85d1088a))) (q (q (w 0x35404d80df032a 0x56e055833481bf 0x3cc156817707c5 0x1ec04384e701b2) (w 0xd04093817d02b6 0x256412384190466 0x564228831708ca 0x13642cd80f508aa)) (q (w 0xfbc1bc837d0a46 0xe6c0f7803d076a 0x43c06f406580ca 0x4c075806481b3) (w 0x36406f80d50136 0x40c09b864080cb 0x3ac03280d586f2 0x19606c809b0026)))))) (q (q (q (q (q (w 0x194021c0430025 0xda04dc8ad00cb 0x1efc09989670552 0x54c3fe80f101c6) (w 0x47404d8423058e 0xde10d80650026 0x166c22883d507c1 0x504236409b86fa)) (q (w 0x108c1e281350ffa 0x1ff206cc1a710c2 0x38413340df840a 0x12d441f88c3006e) (w 0x4c06f80d910c2 0xb1c430403780ca 0xde03280370f7e 0x19206fc86100c9))) (q (q (w 0x26c00e40e386be 0x129423280370736 0x19406c80df0846 0xde071821b0026) (w 0x140a04dc68300c9 0x36618282030e9e 0x19206fc3b501d1 0x18aa071c09b01b2)) (q (w 0x26c03286a5009e 0x38c01b83ef018a 0x138c027c21b023a 0x25c27140c5887e) (w 0x23c401b804f018a 0xc14393404f80ca 0x166c0bd81d102b2 0x4c1be81b10732)))) (q (q (q (w 0x1940d581c303de 0xdc04d804f007a 0xc1413981b48027 0x3542718012812f) (w 0xdc00980fd012e 0x194478804f00ca 0x148c2e040138086 0x2fc2df403786f2)) (q (w 0x7bc07a848f073a 0xfc24e837d0b36 0xf2021c1950a66 0x1201bc1ef006e) (w 0x14bc01b8623049e 0x7bc1be859b073a 0x3c3874005807a 0x754124818a801f))) (q (q (w 0x16fc092815100d6 0x148c49489790946 0x166c0f780f506f2 0x654299803f06fa) (w 0x198c030870a806f 0x7bc07a816b0afe 0xcaa027c37d0b36 0xb2030c0c301c2)) (q (w 0x95c39c40658026 0xe2c42e80390b7e 0x1ac401f80650d6e 0x1aac35684250d5e) (w 0x5ac2bf81950a66 0x61434440658026 0x4c10d86390012 0xe74074409789c6))))) (q (q (q (q (w 0x44c385409b812e 0x166c04d8082817f 0x1940f7801306fa 0x26e040808c8107) (w 0x26a062c0090e79 0x138c03280830efa 0x18dc15286d281c3 0x3d409580bf073a)) (q (w 0x38e1be859b03de 0x114406283690135 0xdf42cd807701c6 0x20c03281ef0026) (w 0x1a22032c4e301c2 0xc740c140838112 0xc64018800281c3 0x7ac1be859b08aa))) (q (q (w 0x15fc15c83f50822 0xc41c9400382d6 0xfd4208800303d2 0x38435281eb0572) (w 0x1ab4355816b0afe 0x19435486af084a 0x65429986b1007e 0xc604b80038026)) (q (w 0x25e00482fd0711 0x195c3198043009d 0xc404b848f0106 0x86c24e84e301d2) (w 0x7bc032837d0b36 0xbf409d40318006 0x114406280830dea 0xdf42cd80e9073a)))) (q (q (q (w 0x86c03281ef00ee 0x138c00180130062 0x1ca410782a48063 0x205c10d801d03a6) (w 0xdf42cd81ef01ea 0x1cfc12380248087 0x14cc13f85bf016e 0x592041c013032a)) (q (w 0x3d427a859d0c4a 0xe740ca8533007e 0x9240f7837d0b36 0x7ac32740978496) (w 0x16fa05bc1270cae 0x86c00780b7012e 0xda007c16b0afe 0x11541af81d3057a))) (q (q (w 0x15fc1be859b073a 0x3c07481ef02d6 0xc018849d0106 0x25e2007c01300ca) (w 0x234c13d82bd0296 0x1b5c02780bf00e6 0x3c38587130946 0x148c0ca8533093a)) (q (w 0x15fc1be881706f2 0xc4001801302d6 0x11441af80c4801f 0xdf42cd80e30086) (w 0x194018807703de 0x138c0018013001e 0x654299800f035a 0x1a0c3be80ac8007))))))) (q (q (q (w 0x65c004400f807a 0x3c0f784e30e52 0xdf42cd802d007a 0x87432240318026) (w 0x1d435282990112 0x4c35686af0d52 0x242718728806f 0x4c1be859b007a)) (q (w 0xdc0cd804383de 0xdf42cd802d0062 0xc6001803d0026 0x5ba01bc18f0d69) (w 0x103c01b804f8836 0x163435786b10d6e 0xc400981950b46 0x1960048110806f))) (w 0x21f2039c4e30075 0x24088897900c2 0xdf42cd83790a46 0x1860098031006e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,72544035516884413176987680),(2,3204930237147350653107954004533276),(3,16979533856),(4,16644522015),(5,139104396075040),(6,1080982120619196528),(7,7637789779272256643105),(8,927840490828922958),(9,15772106807),(10,53174921293819925693719580242392301578),(13,20605366676720917908702815054700265506),(14,14362787926),(15,12214755382),(16,41875712499087597571572102429506199583),(17,8671010155020405497970),(18,9335133493863080239249),(19,11437499296285878313007),(20,1035914782559182879),(21,517972787932479526),(22,139103926182003),(24,76473413563710852479508526),(26,58830448975883),(27,72544035516884413378388014),(29,13892829217),(30,704545),(31,175929444081696),(32,136899802038305),(33,5030607100017005415804478322753569),(34,10604478497),(35,940948080690412007721328410677),(36,86871888822305),(37,208915598712892),(39,13577925136819610812474),(42,309521583516948913875558064146),(48,614090803521214158587535220782),(49,1761313),(50,7505115550092952816782716517113911),(56,74961296860323657812492343),(57,13891911713),(59,1135035756071837728),(60,264949393471234821048244518918),(61,1787947744971800582),(62,9298194897142962077738),(63,139100771557529),(64,8389091360),(66,4125794409231288888138392282597397246993645578),(67,1823976541990764550),(70,76168156491464247265910816),(71,139104865165427),(72,63228026216470),(73,138554169499683),(76,3154452512),(77,9297870665457582137376),(80,1135039055009374240),(83,1823999083052941318),(87,136903023378479),(88,11437445244293988343833),(89,7261672152791911627048988138987567),(90,1121513967174533143),(92,127001713762343),(93,12214255649),(94,1490998),(95,8855491124144945102947),(96,132503633870864),(99,1841990940500246534),(100,102265184845854),(101,193140409412957761349448032266),(102,409868250168680467),(103,38884584291486334148847883814657450006),(104,19109822904840388723010964683852341270),(105,503637012845616319352831089184252593659910),(106,9297676959546046013470),(107,1139539913509339343),(108,1121528263309115507),(109,62480653153573281178749314392631230519),(110,1035914783834906654),(111,8522913708450244837408),(114,76473745627646373356232819),(116,4243210536554473046048),(118,6491138687271034112440052677533743),(119,134152364900451),(122,203417369485362),(124,126450682494992),(125,3991996744684384869592982791661288652735299618),(127,30907755822332921302740002991589564446),(129,716135566630379567),(130,9298244507110493085743),(132,16980222140),(133,1080977720626511919),(134,711648461556473879),(139,1837523629186318408),(143,1751918947952836614),(144,491568),(150,1080977163420958751),(151,1360219032015683619),(152,75264524642109965081051183),(155,15975443381011771482159),(156,623997044324487282064853745711),(158,963870386419859479),(159,9298240006267967594703),(161,139103926083698),(162,194621209362531),(163,8855473083357954695190),(170,96723363813619171628277792),(171,7261870192064704909931283600498710),(173,11437373169107428827143),(174,175929444237359),(175,579420622632206807815378780215),(176,69520097379653075266363439),(177,393695158848245010389677760550),(180,7302553858654636807934968194465862),(181,416),(182,393696066022346665017970450479),(185,127008023109782),(188,16174530593),(193,102258474074142),(197,247603725516224686323537100806),(198,136899802103841),(200,10994736881380184383498),(201,391843407305375775),(202,413),(203,16711401505),(204,1058470170803527819),(205,16710484001),(206,14351814606019314769930),(210,72544035516884413176995872),(211,139103993348269),(216,76168156365358509897211937),(217,1751943688910815250),(223,30226060310143497289351186),(224,3357699275819103510550),(226,481918149437308975),(233,7505070978810781986970028349177906),(237,74962256072979097403523103),(241,9335137998015349203089),(252,1040445325590577175),(255,842271545871089778),(262,58830449360938),(268,3154321425),(277,8855473083357954695207),(283,102258473893904),(285,11807051242935553966112),(288,8120565792),(296,11585118260682304167978),(302,2515266397298923014271456770277404),(304,623997043032719737165170597910),(313,837748699420696601),(317,21475328032),(318,1441214007192444960),(319,21475229728),(323,517972787999858726),(324,544998782669348889),(327,131951999451169),(331,37783175096029308653264927),(333,411077715827796721407849408258558233034758),(336,12027664488512367419398),(337,1823983689890258962),(349,2535598340524442603880711335608354),(350,13355924648407215857675),(351,1657393389933256751),(352,12175256455500821782538),(354,1085496717980852429),(356,139104396075196),(360,247605841542286926641138581510),(364,1630361895557636173),(370,311),(376,1080947483117223969),(379,139104396075215),(386,2039953),(390,7600770210675497902111),(392,8855256894083166822423),(394,424),(400,10670751777),(409,777520040665255825968759955489),(412,1540278906820018198),(419,188022327492630),(422,8389599347),(423,3691397142),(424,47832447205401),(425,127248593081348227099713558),(426,991348),(439,9335173960282250076185),(440,8121098313),(443,1135043456009134108),(444,432),(445,1139542662824730738),(446,420),(447,12618694442787824951318),(449,3624255521),(452,1080950781651451934),(454,428),(455,175929444130848),(456,32438948806682),(458,17594266632214),(460,68723436568618),(465,175930249535536),(466,129208120270962),(468,15436898419),(469,15705333875),(476,7895918115859816964126),(482,129207784546474),(485,11807051216545395376158),(496,63779392733266),(501,1134993971475644446),(512,139102516641906),(514,139104395083837),(516,70730646661362233630933022),(526,86871620321313),(528,15089945614031377539106),(530,8634112156672665083962),(533,9187564043226314358990),(541,202317723697200),(543,1080966169043001376),(544,16980582641),(545,68727060914224),(548,139104933027954),(551,25233924212),(556,927841589400092719),(558,1080950775141892126),(560,206716307144808),(565,2072637),(567,1062978719844040911),(572,3691298838),(573,1080977170870698031),(575,2028377149487147582856308617043978),(576,1085480765128712223),(578,66528037167136),(579,517946946456313882),(584,1139542662825287794),(585,1396163716931960857),(586,124259109585010),(589,136905372786872),(593,393248),(612,14315123789751604543522),(616,15089887040847405711394),(617,3449143),(618,1499182),(619,3514655),(620,3547451),(625,1302574),(635,3187043),(644,12550004767),(646,3481903),(647,3547439),(656,1531950),(657,3547447),(663,111829881506892948957519927),(664,1441290985154633760),(667,2028471242300489109506482273075206),(668,1080977169931173935),(669,3547457),(672,1360149213027319846),(679,108203104088588605979025455),(689,3514715),(691,10551929453568162258970),(693,1139534963089514610),(695,12765664862997775466522),(696,16174973135),(697,8389091376),(701,8855491099955487432747),(703,3416427),(705,3481963),(706,986405980031524979),(712,563013732679901244),(713,1396146124343336982),(716,3416435),(717,3449203),(720,98968060395688),(722,517946396431958042),(724,9298240006267967471818),(725,7583686688),(726,2312442300355490579888528234397719),(729,3416445),(731,1035941170838364191),(733,1941716),(734,1540278906014588953),(735,491552),(736,1396163716932059167),(744,175930249535520),(749,4026925088),(761,481918149437284378),(780,86871082917935),(801,1139547611030438092),(808,26391433527334),(810,9150666051479267893455),(812,113260302041135),(816,9298212957725321977899),(819,7261682063565781206096727329161263),(828,8486322015906839584791),(829,188030649032726),(831,9334903784441547784225),(832,14698373277),(833,2040015),(834,63225878470678),(867,981863889644036127),(876,4243233054552609906714),(884,8634112154473641828406),(885,91277847448039477437923375),(886,115460667285618),(891,886401642377635721902182293551),(916,7505070978810781734718419558088734),(917,1116979579208007713),(929,3481959),(930,16174530607),(938,3547423),(939,11142297321521979711530),(949,1794202),(958,1695897),(959,37783396502000237560561704),(974,16980541645),(987,8633787858466026315806),(993,203417369329699),(997,1441218404366417937),(998,13355929156955920621615),(1000,8486430102296889712670),(1008,1974425),(1009,13208332681418425950255),(1012,1139543212648317098),(1021,16980082805),(1030,131951059410991),(1031,14020088508102268911676),(1032,1761484),(1035,3449191),(1052,1761425),(1059,131953677172766),(1069,175930249314333),(1070,13356005721448725102666),(1072,2040012),(1073,1974484),(1076,1139539913509298381),(1086,10671570967),(1087,3514711),(1102,1441220607819079721),(1110,16711868620),(1129,13208413748962376736809),(1140,1540294300586926102),(1144,2040049),(1151,14315123789751940145186),(1153,14905419600110645796898),(1161,1253521),(1162,109411771653782901061181479),(1169,1058470171944542378),(1170,11031603344631304355874),(1173,29922832695026112912244742),(1189,1736849),(1192,1121528814205984944),(1194,16980517037),(1198,1761487),(1211,1040418382992457758),(1214,8486430115490425069607),(1225,1396163716931960863),(1230,11807051242930184871984),(1233,1035914785915191329),(1234,136355885269144),(1236,747805852612901954708832616486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x18e408d83050bc5 0x2a4002826080eb 0x14da041c03d022a 0x203c15b815107a2) (w 0x217401583bb090e 0x19043e882bd049e 0xe7422a80830c5e 0x15fc40b81950b62)) (q (w 0x7bc07a803d02d6 0x20e147837d0b36 0x1d404180290c6d 0x184271828f0126) (w 0xc018803700e6 0x1437840298026 0x1ca403a8115052e 0x74c021803d0362))) (q (q (w 0x166c018807303de 0xa4031803706fa 0xe27180130006 0x1c2a002c5ab0e25) (w 0x69400140298b56 0x115410583e08063 0x28c2a0834900f2 0x53c3f183d30156)) (q (w 0x199c35786b1019e 0x86c35586ad084a 0x166c40b83790a1e 0xde001801306fa) (w 0x14cc38980ed0e11 0xde4291850f032a 0x19e2021c0030026 0x9c34280c310fa)))) (q (q (q (w 0xf401b80430db2 0xde4291821b0062 0x9c03e40038006 0x60a013c1ef030e) (w 0x190a018c0030002 0xd7c01840378b0a 0x24401b86a88087 0x7a40ea818a806f)) (q (w 0x16c2e084a303e2 0x159c01780370d4a 0xde429187550152 0x1ac401f86ab0c92) (w 0x7400981950a66 0xc402181830436 0xc600183b501d2 0xa3c00080ff0c7d))) (q (q (w 0x600183b5032e 0xfcc04240318062 0x1a142b780390146 0x14bc1c685630b4a) (w 0x166c01e83130f86 0x138c018403786fa 0x103c02780088063 0x1abc35886b70c56)) (q (w 0x4c0ca858d0062 0x138c00183b501d2 0x46c18285ea8063 0x401840398c82) (w 0x49c097400189c6 0x10e21f80008063 0x90202dc38f0e25 0x187438e8025101a))))) (q (q (q (q (w 0x16fc123824d0b56 0x1a0c012853880c3 0x16ac123824d0c3a 0x40308005038a) (w 0x1602181ef0026 0x61c1cc838f0e3d 0x10c0f7800500ee 0x4c00081950a66)) (q (w 0x2741bf8070800b 0x1442ea82371226 0xb400786a90d4a 0x18c1c6887f0436) (w 0x40098005007a 0x28c0a4818a801f 0x1a142a082490496 0x61c36c81c5005e))) (q (q (w 0x1bcc0698036804b 0x9401e837d0b36 0x166c07a850f005a 0x148c0f7815b06fa) (w 0x9601e801306f2 0x30c080887d0c75 0x9438986d90d0a 0xc1da8031001e)) (q (w 0x4c00083790a1e 0xafc35b4003800a 0x6542c686af0d62 0x3e00080130006) (w 0x4c0ca85331339 0x1902012c00f0006 0x1a14061810110fa 0x1401286d90ae6)))) (q (q (q (w 0xccc000800f0006 0x148c26c8005001e 0x60a000c00106f2 0xdbc2fb40038012) (w 0xc1af8369003a 0xa002c0010436 0x103c0ca858d009e 0x1abc35880050d6e)) (q (w 0x110c35b40058026 0x962358120801f 0x3c3588005039e 0x1abc3588005039e) (w 0x53411140058026 0xb605c85bc801f 0x24271894b0711 0xbe00980010922))) (q (q (w 0xbc224879d10c1 0x138c1f5402f8002 0xda401780050012 0x138c002802f0136) (w 0x9fc4a5880c805f 0x424881950a66 0xba01bc013005e 0xdc00280a10b56)) (q (w 0x1e7201bc19b005f 0xd5401d830908ca 0x1244017863f1296 0xdc00480130002) (w 0xdc408b403789c6 0x108419d877f05b2 0x203c1da81d50b22 0xf2c44e824f008e)))))) (q (q (q (q (q (w 0x188c31a864101ba 0x2431f863b0c72 0x5ac2d9857f000a 0x4c0ca85a30a66) (w 0x79c05a834e8087 0x93c207804b0576 0xa3c049803900ea 0x5ac2d98043091e)) (q (w 0x18c00280010436 0xde0098037005e 0xe62f581230c15 0x196201bc4e3006d) (w 0x42418440478efa 0xdec0a1815d048e 0x4c0ca85330002 0x1df429c404f806e))) (q (q (w 0x1244027894b05e2 0xdc01780010026 0xd3c0338390809f 0x83401982d1023e) (w 0x1344264856d028a 0x1bac2a080190292 0x92412587070cc2 0x73c0ae83a3133a)) (q (w 0x65429980050002 0x13c1bc850f0062 0x3a00cc0370026 0x51401a82d10156) (w 0x7240e588ff09ee 0x9441cc816d0be6 0x1c4c2bd824f0ae6 0x10c00c87010e3e)))) (q (q (q (w 0x136429180050002 0x13c1bc850f0062 0xdc009802f007a 0x15cc182880c8003) (w 0x13c00080190e3e 0x1022000c005006e 0x16fc06f82470ff6 0xc0f780090026)) (q (w 0x163f083b88007 0x2431f800300c6 0x16fa001c4e30002 0x4001800f880a) (w 0x18c002863e8007 0xc000800909c6 0x14418385cc8007 0x400482fb0c5e))) (q (q (w 0x79407740058006 0x91c20681c50f9a 0x17a200cc4a9094a 0x3da017c1cd060e) (w 0x30c30f88630686 0x16fc36c8247049a 0x1c38b86b50002 0x400780030026)) (q (w 0xc1c13985f6800f 0x640af400f8fc2 0x5ac2bf821b0fc2 0xc081835508ca) (w 0x1c00780630026 0x62019c001000a 0x1c5c08187e1134a 0x3c0b580330afe))))) (q (q (q (q (w 0xc002800700c6 0x972001c0010026 0x87c0d181cb03d2 0xde429185bf0946) (w 0x5fc0e48756800b 0x4c40b8849a800f 0x2007c3e5078e 0x3ea001c0030882)) (q (w 0x14cc13d84a304ae 0x1c1be8817032a 0x1ab435b814f0033 0x192435586af084a) (w 0xde428780010866 0x2019c0130006 0x18ac004803591e2 0xc032403789c6))) (q (q (w 0x166c00088f10026 0xca021c4e306fa 0x10c00186b7069a 0xcc013823a8067) (w 0xde429181950a66 0xce02180130006 0x421282fb0165 0x10c009837d102e)) (q (w 0x1c62019c033007a 0x10c0198027026e 0x4c00183790a46 0x95c0e585ac804f) (w 0x9ec251821f0446 0xde429181950a66 0xdc0a780070067 0x1aac35786ad0d6e)))) (q (q (q (w 0xde428780270c92 0xfaa003c0130006 0x232013c0030012 0x14cc00085d10fc2) (w 0x138c0038003032a 0x23fc0d986dc806f 0x87c12481ed05f6 0x1c44375814f04f6)) (q (w 0x8ec040866d0e0e 0x143c0ca85330002 0x4c00183790a46 0x58a003c037000e) (w 0x1c44375814f04ee 0x201bc03d0e0e 0x13e003804382f2 0x58435a405189c6))) (q (q (w 0x18602880030d6e 0x1bfc38c824f02d9 0x93c025816280cb 0xf40a78065006e) (w 0x143c0ca85b1020a 0xc000806106f2 0x13c02880070026 0x9c3154007806a)) (q (w 0x302013c4e30012 0x65429986b50f96 0x1c9201ac0270002 0x9c01a85d102aa) (w 0xc00081950a66 0x57a01ac043004f 0xde031821b0fc2 0x124a01ac4e30069))))))) (q (q (q (q (q (q (w 0x21fc1bc8523005a 0x1f8406d402d871a 0x148c0ca85a3000e 0x41c6887f06f2) (w 0xe2003c027007a 0x9c00187e1060e 0x1b40df40398002 0x61c2f981c504a2)) (q (w 0xc1c01b85d90b9e 0xe8c02581cd05f6 0x1c06a8039049e 0x6542d885330012) (w 0xd4013837909b2 0x1e00080130006 0x1ad4392802f0ae5 0x40018035000e))) (q (q (w 0x18a2000c00111e2 0xe004800109aa 0x2f2003c0010705 0x9e26a80138002) (w 0xbe013800908b9 0xc8201ac2710025 0x16ac01340378002 0x13417e85e48073)) (q (w 0xec0648039004e 0x10e18285cc8073 0xe601a82fb0071 0xc14013804b8cb2) (w 0x4e0098271005e 0x941e54007800e 0x6542998007039e 0x4c05d82710012)))) (q (q (q (w 0x2442340078002 0x1c00080130176 0xc1400980410003 0xc1c00980370002) (w 0x402580028003 0x401c80ae8003 0x17c2404001804e 0x601a80008007)) (q (w 0x97c0004007845a 0x4e0ff80008013 0x2012c0e70001 0x1c0c84027848a) (w 0xd61348000805f 0x201bc5210001 0x90c000403984da 0x12e11f80008083))) (q (q (w 0x2027c0071351 0x66400040518ad6 0x196340800080c3 0x2033c67f0001) (w 0x34000406d80fe 0x62848000801b 0xca002c0070009 0x1ba422a4007800e)) (q (w 0xce04f806900d6 0x674065857702d1 0x1ae120863e80d3 0xda038c0170729) (w 0x11740ed80738b56 0x8ac4c94075806e 0x3b407c40778c76 0x2ec01b811b0232))))) (q (q (q (q (w 0x1f4076863680fb 0xdf4299850d09a6 0x2ec01b8195062a 0xf4054835280fb) (w 0x18dc37b863e80ff 0x134c03b807d00fe 0x1dac18a837d0e86 0xdc03a803d0176)) (q (w 0x1de492804e80eb 0x21a445689930039 0xea41be84d308f6 0x8ac34d863b00ea) (w 0x1e203ec073006e 0x72c01980a504aa 0x1425181470b7e 0x5ac01585990036))) (q (q (w 0x1c2c115807d0e26 0x198c380863b0d36 0x1601b849d00e6 0x13a03cc1e9043d) (w 0x141448185db04b2 0xacc066807b0546 0x4fc17c86f50b52 0xfbc23d805900a6)) (q (w 0x198c02685e50e3e 0xc5428687010c76 0x2fc00c871280fb 0x1434269807900fa) (w 0x1c7c115831506fa 0x198c380869b0e16 0xdc1d480050b56 0x1d40cb8075091e)))) (q (q (q (w 0x660dd8240800b 0x240c10f81f10545 0x193a03ac65f0dfe 0xebc159801b05e6) (w 0xac143820d052a 0x1d5c02f8075073a 0x134c03c83150a1a 0x6e4251407586fa)) (q (w 0x16da03ac07500fb 0x1fe02685e105fe 0x88c029819d11fd 0x19b4383824100f2) (w 0x53c1be84d30e4a 0x23fc0ce82228103 0x1b4432780790482 0x14c02f837d09a6))) (q (q (w 0x2162d1844e8107 0x1342e982ff08b1 0x11fc06840898c52 0x234c00d818902fe) (w 0x1c1c38c839d0056 0x1e418a87430cda 0x2361be84d3029e 0xcc02a83af08c1)) (q (w 0xdf42cd81950b46 0x88c10f812908ce 0x53c1be84d3011a 0x17c17f86da8067) (w 0xce019804d0bd2 0x23605488ad0039 0xdf4269814f044a 0x264c1504091806e)))))) (q (q (q (q (q (w 0x53c3f183bd0562 0x25e3a280368127 0x1601b87450009 0x24c1ce82ff0bc5) (w 0x4a40f880c70a96 0x1d0c2b882910122 0x1641be84d3062a 0xdc026805300be)) (q (w 0xac403482228123 0x193c1ce854f0056 0x14c04886d50da2 0x123c219814f00be) (w 0xdf426983150e86 0x2a423c4069806e 0x24e1a686408123 0x26e01887050535))) (q (q (w 0x32a04ec38f0e15 0x53c32840a18562 0x13e283804e8147 0xda048c14f0121) (w 0x1542f4407f80fe 0xbfc02685cf0bbe 0x27c162808d0102 0x1b6a046c037072a)) (q (w 0x17ec327805506c6 0x7404686dd0da2 0xe540548095013e 0x30c01b805f00fe) (w 0x7202ac3a9000a 0xacc319856f1022 0x14061840b1246 0x173203fc3a9058a)))) (q (q (q (w 0x5ec05181cd05fe 0x1fe31b803700fe 0x1f4408681570671 0x22b2046c62f0c6e) (w 0x1061d48041078a 0x240c10f81f1010d 0x23400e804100d6 0x18bc30c805700ba)) (q (w 0x1d0c269807900fe 0xc541be887f0ac6 0x18d431b814f071a 0x1401b80550c46) (w 0x11ba020c0370112 0x13a02ac35b0b76 0x76c1518259039e 0x15404080310b7e))) (q (q (w 0x27c18a850d07de 0x135c2b3801d072a 0xdc0a780c3071a 0x73c01f829a809f) (w 0x1b44327807904fa 0xa40a7804f08f6 0x17c1ca8071013e 0x14cc00280c30752)) (q (w 0x134c18a850d032a 0xa601b804106fa 0x73c01f825900ed 0x18ec0a7807904fa) (w 0x188c31a86370c82 0x65429983ef0052 0xdf426983150a1a 0xa605e80370082))))) (q (q (q (q (w 0x1fa420f804b0955 0xfc04d40418752 0x16fc03c8485039e 0x2740a780e503b6) (w 0x14340ca853300e2 0x27c1be84d3062a 0x1041ca80a9003a 0x1406180370052)) (q (w 0x9f40d0802e807f 0x193c15185070a82 0x14c01f897d08f6 0xe54299850d013e) (w 0x17c0208195062a 0xfbc00280c3006e 0x14c431d402f8052 0xbc0ca8533071e))) (q (q (w 0xa600f8029006e 0x2fc3f180a10779 0x53c18a87430cc6 0x1b4c17e85e0805f) (w 0xfe01b804d00be 0xa401f80690065 0x16ac0174033806e 0xe54029803f0066)) (q (w 0xa400280c300be 0x1f41fd402f806e 0x160c17d862f05d2 0x18e401583150f6e) (w 0x18ea019c637029e 0x18e43208033057e 0xa40ca858d005e 0x6c015402f806e)))) (q (q (q (w 0x53c24e80748037 0xe54026809501f2 0x6a015c0370186 0x18d431c814f00fa) (w 0x127401586370c46 0xa401b8005005e 0xe3c36b4005803e 0x159c045801d02e6)) (q (w 0x654299805f072a 0x195200dc3790eaa 0xa540e0402986be 0xacc16d82f30582) (w 0x5ac2bf820d07ee 0x6542c6843a8057 0x24ac0f4834e805f 0x14c03d854d0056))) (q (q (w 0x6f4083805f00b2 0xd1a015c0370292 0xbc208802b00de 0xe3443f84790376) (w 0xdc1bc850f0062 0xa400e810b020e 0xdc002801b0756 0x14cc01b812d00b6)) (q (w 0x159c0fc401b832a 0xa61bc8755072a 0x17c36d80190105 0x41c2c9827e8033) (w 0x6c00780190052 0x6541bc85330a46 0x6e1d58005006e 0x240c0f880a707f1)))))))) (q (q (q (q (q (w 0x1e410f840d002e 0x6ec0dc84ab0446 0x3c2df806b048e 0x18d431183ab000a) (w 0x5ac2bf83790a46 0x3e01b801b0c72 0x3c00bc45d006d 0x2c007c01f0036)) (q (w 0x78c008400b802e 0x17c32c82c90012 0x25540058005006e 0x1cc23d4009801e) (w 0x2601b80090017 0xbdc008c5ab0215 0x26004800f006e 0xde425185230b25))) (q (q (w 0xdc10c8042801f 0x9a00dc3630bde 0x7944a8802507fe 0xd3c12381c70c1a) (w 0x14ec2df84a310b6 0x23a4319402586f2 0x18c41c6887f004a 0x9e1a6863e804b)) (q (w 0x6401b88f10015 0x4340124029806e 0x196400d86310856 0x140048641006e) (w 0x19040138029002e 0xda00bc0090052 0x4e400c400b8016 0xeac00480050016)))) (q (q (q (w 0x1174005c017006e 0x4e40134019806e 0xeac00586410032 0x240028037002e) (w 0x140088036800b 0x3c01b4005812e 0x1400f40098152 0xb3c0304005806a)) (q (w 0xdfc18286c68017 0x2a406c838d10fe 0x3e002803d0176 0x1404780650091) (w 0x4403283768023 0x460028115001e 0x3c008835306f9 0x1401e80bb0152))) (q (q (w 0xd400280370006 0x3e02280048007 0xe002803b0005 0x24a008c0af006d) (w 0x2ec14485ef00da 0xf4001863f001e 0xec0088035000a 0x252a001c039000a)) (q (w 0xc20e80670802 0x3e0e48006800b 0xdc00081930d1d 0x13441c85d88003) (w 0x72008c03700be 0xdc18680110002 0x1734183863a8003 0x17bc01b82190b56))))) (q (q (q (q (w 0x21fc33d86ec8023 0x1cac1a8838d03ca 0xf420e813d060a 0x17bc314801100c6) (w 0xe401a80030002 0x16ac18881468003 0x5e4ae80008023 0xc1d2849501ad)) (q (w 0x168415380228033 0x14400581a70026 0x2e00183a50032 0xdc00b80110039) (w 0xbdc000800b006a 0xc00081430002 0x1cc34d4005800a 0xd7c00e845d0012))) (q (q (w 0x2004c035006e 0x32004c00905f6 0xc01b85ab0e8a 0x1d5402980148017) (w 0x1a542fa853309c2 0x64c0ca83790c8e 0xdc005801d027a 0x1dfc48a400b806a)) (q (w 0x2142bf8007093e 0x2640ca816b0392 0x18fc320806b0b7e 0x188c31a862912ee) (w 0x1401b83b50016 0x1e00180350012 0x18d4311800f0481 0x53c3148003006e)))) (q (q (w 0x18a431b863f0c82 0xdc00480070016 0x82003c005006a 0x2ec01e800505fe) (w 0x401a818d083a 0x268a000c0070006 0xf401b80010122 0x601a80070176)) (q (w 0xb44d182e50161 0x63439580010bde 0xdc003803d0176 0x11a000c039006a) (w 0xe400080371226 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h28 h32 h55 h59 h61 h95 h97 h104 h108 h112 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1282,Z2745,Z3934⟩,⟨Z460,(R u32 (R Z1632 u28 28) 32),Z2998,Z4029⟩,⟨(R u7 Z726 7),(R u112 (R u104 Z2051 104) 112),Z3505,Z4145⟩,⟨Z1031,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3805,Z1031⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2782,Z3960⟩,⟨Z525,Z1768,(R Z3199 u61 61),Z4049⟩,⟨(R u32 Z791 32),Z2093,Z3578,Z4165⟩,⟨(R u18 Z1081 18),Z2512,Z3854,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1485 95),(R u104 Z2901 104),Z3980⟩,⟨(R (R Z590 u28 28) u44 44),Z1874,Z3317,Z4091⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z2157 98) 108),Z3635,(R u82 Z907 82)⟩,⟨(R u95 Z1157 95),(R (R Z2620 u55 55) u59 59),Z3883,(R u95 Z1157 95)⟩⟩,⟨⟨(R u7 Z323 7),Z1536,(R (R Z2961 u123 123) u125 125),Z4008⟩,⟨Z648,(R u98 Z1937 98),Z3432,Z4116⟩,⟨Z963,(R u112 (R u108 Z2256 108) 112),Z3735,Z963⟩,⟨Z1215,Z2671,Z3912,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1669 1) 34),Z3010,Z4033⟩,⟨Z737,(R u104 (R Z2060 u100 100) 104),Z3536,Z4153⟩,⟨Z1039,(R (R Z2328 u111 111) u125 125),Z3817,Z1039⟩⟩,⟨⟨Z158,(R Z1391 u123 123),Z2794,Z3964⟩,⟨Z531,Z1792,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4055⟩,⟨(R u18 (R u1 Z838 1) 18),Z2102,Z3593,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R (R Z2538 u97 97) u114 114),Z3861,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z304 7),(R u32 Z1501 32),Z2921,Z3985⟩,⟨Z628,Z1887,Z3323,Z4099⟩,⟨Z922,Z2185,Z3644,Z922⟩,⟨(R u32 Z1184 32),(R (R Z2645 u119 119) u123 123),Z3895,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u95 Z1592 95) 127),Z2969,Z4013⟩,⟨Z657,(R u7 Z1971 7),Z3446,Z4121⟩,⟨(R u18 Z974 18),(R u112 (R u108 Z2268 108) 112),Z3765,(R u18 Z974 18)⟩,⟨Z1239,Z2682,Z3916,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1319 82),Z2757,Z3944⟩,⟨Z516,(R u98 Z1739 98),(R (R Z3092 u44 44) u59 59),Z4039⟩,⟨Z778,Z2074,Z3546,Z4157⟩,⟨Z1048,(R u63 Z2396 63),Z3829,Z1048⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1453,(R Z2805 u114 114),Z3970⟩,⟨Z551,(R u34 Z1802 34),(R u63 Z3235 63),Z4061⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2112 u97 97),Z3613,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2560 18) 34),Z3873,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1507,(R (R Z2934 u59 59) u61 61),Z3994⟩,⟨Z633,Z1898,Z3328,Z4106⟩,⟨Z937,(R Z2196 u59 59),Z3684,Z937⟩,⟨Z1192,Z2653,Z3900,Z1192⟩⟩,⟨⟨(R u65 Z437 65),(R u127 (R u95 Z1598 95) 127),Z2977,Z4017⟩,⟨Z665,(R u104 Z1985 104),Z3467,Z4127⟩,⟨(R u82 Z998 82),Z2283,Z3787,(R u82 Z998 82)⟩,⟨Z1251,Z2707,Z3921,Z1251⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u82 Z1332 82),Z2768,Z3951⟩,⟨Z520,Z1763,(R u108 Z3111 108),Z4045⟩,⟨(R u32 Z783 32),Z2083,Z3572,Z4161⟩,⟨Z1069,(R u63 Z2402 63),Z3835,Z1069⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1473 u31 31) u61 61),(R Z2881 u55 55),Z3976⟩,⟨Z562,Z1866,(R u63 (R u32 Z3268 32) 63),Z4079⟩,⟨(R u82 Z901 82),(R u34 Z2125 34),Z3618,(R u82 Z901 82)⟩,⟨(R u7 Z1132 7),Z2604,Z3879,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z317 7),(R u32 Z1515 32),Z2947,Z3998⟩,⟨Z640,(R u34 Z1910 34),Z3339,Z4111⟩,⟨Z952,(R u112 (R u108 Z2250 108) 112),Z3719,Z952⟩,⟨(R u32 Z1200 32),Z2657,Z3906,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2992,Z4023⟩,⟨(R (R Z721 u80 80) u110 110),(R u104 Z2041 104),Z3495,Z4131⟩,⟨(R u82 Z1009 82),(R Z2297 u61 61),Z3794,(R u82 Z1009 82)⟩,⟨Z1268,(R (R Z2724 u55 55) u61 61),Z3926,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1286,(R (R Z2747 u119 119) u125 125),Z3935⟩,⟨Z471,(R u34 (R u1 Z1663 1) 34),Z3001,Z4030⟩,⟨(R u7 Z729 7),(R u112 (R u104 Z2052 104) 112),Z3517,Z4147⟩,⟨Z1032,(R (R Z2324 u110 110) u111 111),Z3806,Z1032⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2787,Z3961⟩,⟨Z528,Z1789,(R Z3201 u61 61),Z4051⟩,⟨(R u32 Z794 32),Z2096,Z3579,Z4166⟩,⟨(R u18 Z1087 18),Z2513,Z3858,(R u18 Z1087 18)⟩⟩,⟨⟨Z287,(R u95 Z1487 95),(R (R Z2907 u119 119) u128 128),Z3981⟩,⟨Z618,Z1880,Z3318,Z4093⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z2158 98) 108),Z3637,(R u82 Z910 82)⟩,⟨(R u95 Z1160 95),Z2636,Z3884,(R u95 Z1160 95)⟩⟩,⟨⟨(R u7 Z361 7),Z1545,(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨Z651,(R u104 (R u98 Z1943 98) 104),Z3434,Z4118⟩,⟨Z964,(R u108 Z2259 108),Z3739,Z964⟩,⟨Z1227,Z2673,Z3913,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1297 18),(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨Z512,(R u34 Z1714 34),(R Z3015 u114 114),Z4034⟩,⟨(R Z747 u31 31),Z2064,Z3539,Z4154⟩,⟨Z1043,Z2335,Z3823,Z1043⟩⟩,⟨⟨Z159,(R Z1446 u96 96),Z2799,Z3965⟩,⟨Z532,(R (R Z1794 u97 97) u100 100),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4057⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,Z3594,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2539 u97 97) u114 114),Z3862,(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z305 7),(R u32 Z1502 32),Z2922,Z3986⟩,⟨Z630,Z1892,Z3324,Z4101⟩,⟨Z926,(R (R Z2191 u44 44) u59 59),Z3651,Z926⟩,⟨(R u32 Z1187 32),(R (R Z2646 u119 119) u123 123),Z3896,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z421 1),(R u127 (R u95 Z1594 95) 127),Z2971,Z4014⟩,⟨Z659,(R u7 Z1973 7),Z3460,Z4122⟩,⟨(R u18 Z982 18),(R u108 (R Z2273 u100 100) 108),Z3773,(R u18 Z982 18)⟩,⟨Z1245,Z2691,Z3917,Z1245⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1323 82),Z2762,Z3945⟩,⟨Z517,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R (R Z3093 u28 28) u59 59),Z4040⟩,⟨Z779,Z2076,Z3553,Z4158⟩,⟨Z1058,(R u63 Z2398 63),Z3830,Z1058⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1469 u31 31) u61 61),Z2859,Z3971⟩,⟨Z554,Z1852,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4062⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2114 u97 97),Z3614,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),(R u34 (R u18 Z2561 18) 34),Z3874,(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z314 7),Z1510,(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨Z634,(R Z1900 u97 97),Z3333,Z4108⟩,⟨Z938,(R u108 Z2198 108),Z3686,Z938⟩,⟨(R u32 Z1196 32),Z2654,Z3901,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z440 65),(R u127 (R u95 Z1599 95) 127),Z2978,Z4018⟩,⟨Z671,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3488,Z4128⟩,⟨(R u82 Z1000 82),Z2289,Z3789,(R u82 Z1000 82)⟩,⟨Z1254,Z2719,Z3922,Z1254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1341,Z2769,Z3956⟩,⟨Z521,Z1764,(R (R Z3119 u123 123) u128 128),Z4046⟩,⟨(R u32 Z785 32),Z2086,Z3574,Z4162⟩,⟨Z1070,Z2488,Z3837,Z1070⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z1474 95),(R (R Z2883 u40 40) u55 55),Z3977⟩,⟨Z563,Z1867,(R u63 Z3269 63),Z4081⟩,⟨(R u82 Z902 82),(R u34 Z2134 34),Z3619,(R u82 Z902 82)⟩,⟨(R u7 Z1135 7),(R (R Z2615 u55 55) u59 59),Z3880,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z318 7),(R u32 Z1516 32),Z2948,Z4005⟩,⟨Z643,(R u34 Z1911 34),Z3341,Z4112⟩,⟨Z953,(R u108 Z2252 108),Z3721,Z953⟩,⟨(R u32 Z1202 32),Z2664,Z3907,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2994,Z4024⟩,⟨(R (R Z723 u80 80) u110 110),(R u112 (R u104 Z2045 104) 112),Z3496,Z4132⟩,⟨Z1023,(R Z2300 u61 61),Z3800,Z1023⟩,⟨Z1274,(R (R Z2726 u55 55) u61 61),Z3928,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1287,(R (R Z2748 u119 119) u125 125),Z3936⟩,⟨Z472,(R u34 (R u1 Z1666 1) 34),Z3003,Z4031⟩,⟨Z731,(R u104 Z2053 104),Z3521,Z4149⟩,⟨Z1037,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3810,Z1037⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1367 u31 31) u59 59),Z2788,Z3962⟩,⟨Z529,Z1790,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4053⟩,⟨(R u18 (R u1 Z833 1) 18),Z2097,Z3589,Z4167⟩,⟨(R u18 Z1089 18),Z2525,Z3859,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1498 u125 125),Z2912,Z3982⟩,⟨Z621,Z1881,Z3319,Z4095⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2170,Z3639,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1178 u71 71) u119 119),(R (R Z2641 u119 119) u123 123),Z3885,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1546,Z2965,Z4010⟩,⟨Z653,(R u104 (R u98 Z1944 98) 104),Z3437,Z4119⟩,⟨Z970,(R u112 (R u108 Z2261 108) 112),Z3756,Z970⟩,⟨Z1235,Z2678,Z3914,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1305 18),Z2753,Z3940⟩,⟨Z513,(R u34 Z1719 34),(R Z3017 u114 114),Z4036⟩,⟨(R u95 Z762 95),Z2065,Z3540,Z4155⟩,⟨Z1044,Z2337,Z3826,Z1044⟩⟩,⟨⟨Z194,Z1447,(R Z2802 u114 114),Z3967⟩,⟨Z533,(R (R Z1795 u97 97) u100 100),(R (R Z3228 u110 110) u125 125),Z4059⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3596,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2551 18) 34),Z3866,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z308 7),(R u32 Z1503 32),Z2932,Z3989⟩,⟨Z631,Z1893,Z3325,Z4103⟩,⟨Z934,(R (R Z2193 u44 44) u59 59),Z3665,Z934⟩,⟨(R u32 Z1190 32),Z2647,Z3897,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z423 1),(R u127 (R u95 Z1595 95) 127),Z2972,Z4015⟩,⟨Z660,(R u7 Z1976 7),Z3463,Z4123⟩,⟨(R u18 Z983 18),Z2276,Z3774,(R u18 Z983 18)⟩,⟨Z1247,(R (R Z2699 u100 100) u114 114),Z3918,Z1247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u82 Z1325 82),Z2763,Z3949⟩,⟨Z518,Z1746,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4042⟩,⟨(R u32 Z780 32),Z2077,Z3559,Z4159⟩,⟨Z1064,(R u63 Z2399 63),Z3832,Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1470 u31 31) u61 61),Z2872,Z3973⟩,⟨Z558,Z1854,(R u63 Z3265 63),Z4063⟩,⟨(R u18 Z890 18),Z2117,Z3616,(R u18 Z890 18)⟩,⟨Z1129,Z2594,Z3875,Z1129⟩⟩,⟨⟨(R u7 Z315 7),(R u32 Z1512 32),(R (R Z2938 u59 59) u61 61),Z3996⟩,⟨Z637,(R Z1901 u97 97),Z3335,Z4109⟩,⟨Z940,(R u108 Z2200 108),Z3706,Z940⟩,⟨(R u32 Z1197 32),Z2655,Z3902,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z441 65),(R (R u95 Z1600 95) u96 96),Z2989,Z4020⟩,⟨(R (R Z719 u80 80) u110 110),(R u112 (R u104 Z2039 104) 112),Z3489,Z4129⟩,⟨(R u82 Z1007 82),Z2291,Z3792,(R u82 Z1007 82)⟩,⟨Z1259,(R (R Z2721 u55 55) u61 61),Z3923,Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1355,Z2779,Z3957⟩,⟨Z522,Z1765,Z3177,Z4047⟩,⟨Z788,Z2088,Z3575,Z4163⟩,⟨Z1074,Z2499,Z3847,Z1074⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R (R Z2884 u40 40) u55 55),Z3978⟩,⟨Z565,Z1868,(R u63 (R u32 Z3271 32) 63),Z4083⟩,⟨(R u82 Z903 82),(R u108 (R u98 Z2145 98) 108),Z3620,(R u82 Z903 82)⟩,⟨(R u7 Z1141 7),(R (R Z2616 u55 55) u59 59),Z3881,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z319 7),Z1525,(R (R Z2959 u123 123) u125 125),Z4006⟩,⟨Z645,(R u34 Z1922 34),Z3385,Z4113⟩,⟨Z961,(R u108 Z2253 108),Z3722,Z961⟩,⟨Z1205,Z2665,Z3908,Z1205⟩⟩,⟨⟨(R u65 Z450 65),(R u32 (R Z1630 u31 31) 32),Z2995,Z4026⟩,⟨Z724,(R u112 (R u104 Z2046 104) 112),Z3498,Z4141⟩,⟨Z1025,(R Z2302 u61 61),Z3801,Z1025⟩,⟨Z1277,Z2732,Z3929,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1288,(R Z2749 u119 119),Z3937⟩,⟨Z492,(R u34 (R u1 Z1668 1) 34),Z3004,Z4032⟩,⟨(R u7 Z735 7),(R u112 (R u104 Z2057 104) 112),Z3524,Z4151⟩,⟨Z1038,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3813,Z1038⟩⟩,⟨⟨Z146,(R u95 Z1379 95),Z2793,Z3963⟩,⟨Z530,Z1791,(R (R Z3225 u125 125) u128 128),Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),Z2100,Z3591,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),(R (R Z2537 u97 97) u114 114),Z3860,(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 Z302 7),Z1500,Z2920,Z3983⟩,⟨Z622,Z1886,Z3321,Z4097⟩,⟨Z917,Z2183,Z3641,Z917⟩,⟨Z1182,(R (R Z2642 u119 119) u123 123),Z3886,Z1182⟩⟩,⟨⟨(R u1 Z417 1),(R Z1547 u96 96),Z2966,Z4011⟩,⟨Z654,Z1958,Z3445,Z4120⟩,⟨(R u18 Z971 18),(R u112 (R u108 Z2262 108) 112),Z3763,(R u18 Z971 18)⟩,⟨Z1236,Z2680,Z3915,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1306 18),Z2755,Z3943⟩,⟨Z515,(R u34 (R Z1729 u2 2) 34),Z3071,Z4038⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z2067,Z3543,Z4156⟩,⟨Z1046,(R u63 Z2394 63),Z3828,Z1046⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1452,(R Z2804 u114 114),Z3969⟩,⟨Z548,(R (R Z1796 u97 97) u100 100),(R (R Z3229 u110 110) u128 128),Z4060⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,Z3602,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2557 18) 34),Z3868,(R u82 Z1119 82)⟩⟩,⟨⟨(R u7 Z309 7),(R u32 Z1504 32),(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨Z632,Z1894,Z3327,Z4104⟩,⟨Z935,(R (R Z2195 u44 44) u59 59),Z3670,Z935⟩,⟨(R u32 Z1191 32),Z2652,Z3898,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z424 1),(R u127 (R u95 Z1597 95) 127),Z2975,Z4016⟩,⟨Z663,(R (R Z1979 u40 40) u55 55),Z3465,Z4125⟩,⟨(R u82 Z997 82),Z2281,Z3784,(R u82 Z997 82)⟩,⟨Z1248,Z2700,Z3919,Z1248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1329 82),Z2767,Z3950⟩,⟨Z519,Z1751,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4044⟩,⟨Z782,Z2080,Z3560,Z4160⟩,⟨Z1065,(R u63 Z2401 63),Z3833,Z1065⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1471 u31 31) u61 61),(R (R Z2880 u40 40) u55 55),Z3975⟩,⟨Z561,Z1855,(R u63 Z3266 63),Z4064⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2122 34),Z3617,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1130,Z2598,Z3876,Z1130⟩⟩,⟨⟨(R u7 Z316 7),(R u32 Z1513 32),Z2946,Z3997⟩,⟨Z638,Z1905,Z3337,Z4110⟩,⟨Z950,(R (R Z2222 u111 111) u123 123),Z3716,Z950⟩,⟨(R u32 Z1199 32),Z2656,Z3904,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u32 Z1620 32),Z2991,Z4022⟩,⟨(R (R Z720 u80 80) u110 110),(R u104 Z2040 104),Z3493,Z4130⟩,⟨(R u82 Z1008 82),Z2294,Z3793,(R u82 Z1008 82)⟩,⟨Z1260,(R (R Z2722 u55 55) u61 61),Z3924,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2781,Z3959⟩,⟨Z524,Z1766,Z3195,Z4048⟩,⟨(R u32 Z789 32),Z2091,Z3577,Z4164⟩,⟨(R u18 Z1077 18),Z2511,Z3849,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1481,(R u104 Z2897 104),Z3979⟩,⟨(R (R Z588 u28 28) u44 44),Z1872,(R u63 (R u32 Z3273 32) 63),Z4087⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3632,(R u82 Z906 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2619 u55 55) u59 59),Z3882,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z320 7),Z1533,(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨Z646,(R u104 (R u98 Z1932 98) 104),Z3427,Z4114⟩,⟨Z962,(R u112 (R u108 Z2255 108) 112),Z3724,Z962⟩,⟨Z1214,Z2670,Z3910,Z1214⟩⟩,⟨⟨(R u65 Z452 65),(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2997,Z4028⟩,⟨Z725,(R u104 Z2047 104),Z3500,Z4143⟩,⟨Z1027,Z2320,Z3803,Z1027⟩,⟨Z1280,Z2733,Z3930,Z1280⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
