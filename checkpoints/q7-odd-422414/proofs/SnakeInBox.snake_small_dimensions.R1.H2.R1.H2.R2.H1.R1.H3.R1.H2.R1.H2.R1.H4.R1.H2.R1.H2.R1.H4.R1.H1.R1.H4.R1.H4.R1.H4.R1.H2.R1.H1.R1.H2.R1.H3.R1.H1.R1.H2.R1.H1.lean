import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2563691 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1958063) (lf 141838208024582) (lf 141838208024582)) (node (lf 106113677893777) (lf 3408241) (lf 106113677893777) (lf 106113677893777)) (lf 16980123837) (lf 1558296054712582170)) (node (node (lf 11476885643) (lf 16980549845) (lf 11476885643) (lf 11476885643)) (node (lf 1450155) (lf 1245208) (lf 1450155) (lf 1450155)) (lf 13490512007) (lf 121510733389981)) (node (node (lf 12013723795) (lf 1949918) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 1425454) (lf 12953460911) (lf 12953460911)) (lf 15906480331) (lf 123709958095064)) (node (node (lf 981870491076804746) (lf 3522881) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (lf 14832804051) (lf 1908937))) (node (node (node (lf 9799024774) (lf 132507124990128) (lf 9799024774) (lf 9799024774)) (node (lf 123708011454617) (lf 3375485) (lf 123708011454617) (lf 123708011454617)) (lf 1441187618913452064) (lf 1810525)) (node (node (lf 43433863536651) (lf 16376463576) (lf 43433863536651) (lf 43433863536651)) (node (lf 1450125) (lf 123155503644696) (lf 1450125) (lf 1450125)) (lf 15638012103) (lf 123709890863261)) (node (node (lf 14161436819) (lf 3178789) (lf 14161436819) (lf 14161436819)) (node (lf 16174817457) (lf 1785946) (lf 16174817457) (lf 16174817457)) (lf 7584096335) (lf 1859683)) (node (node (lf 8117414157133615890572) (lf 3359067) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103366643826858) (lf 131956025983066) (lf 103366643826858) (lf 103366643826858)) (lf 16443482325) (lf 1630361895557480490))) (node (node (node (lf 13355835527) (lf 16376414418) (lf 13355835527) (lf 13355835527)) (node (lf 19596214312) (lf 3383707) (lf 19596214312) (lf 19596214312)) (lf 106115489988768) (lf 68725987057749)) (node (node (lf 113811198697611) (lf 1711436585663037500) (lf 113811198697611) (lf 113811198697611)) (node (lf 1360113478899417126) (lf 1277980) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 12175256455500821782538) (lf 15101321423)) (node (node (lf 10268893319) (lf 3162419) (lf 10268893319) (lf 10268893319)) (node (lf 12550824083) (lf 2064508) (lf 12550824083) (lf 12550824083)) (lf 7584096273) (lf 16040927399)) (node (node (lf 53328528777233) (lf 3490145) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738222026781) (lf 138553498501216) (lf 35738222026781) (lf 35738222026781)) (lf 15101272277) (lf 1071985919098699946))) (node (node (node (lf 109961364447366) (lf 2007157) (lf 109961364447366) (lf 109961364447366)) (node (lf 3825606697) (lf 113259361976336) (lf 3825606697) (lf 3825606697)) (lf 1745097) (lf 123709890977997)) (node (node (lf 3422773267) (lf 139104597409980) (lf 3422773267) (lf 3422773267)) (node (lf 1071952929991475342) (lf 119857237147676) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 129206509461643) (lf 6510321697)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 7852171315) (lf 138550948364346) (lf 7852171315) (lf 7852171315)) (lf 14698569875) (lf 127558517047462)) (node (node (lf 53330676293657) (lf 3359083) (lf 53330676293657) (lf 53330676293657)) (lf 12953559227) (lf 14564270233) (lf 16980484301)))) (node (node (node (node (lf 1138823) (lf 1657386792527921200) (lf 1138823) (lf 1138823)) (node (lf 123705863938193) (lf 3539313) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472861) (lf 121510733439179)) (node (node (lf 13624369291) (lf 16376463576) (lf 13624369291) (lf 13624369291)) (node (lf 1548459) (lf 102264782405656) (lf 1548459) (lf 1548459)) (lf 13893165191) (lf 139103322218709)) (node (node (lf 14161207443) (lf 3326211) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 1523770) (lf 11879702673) (lf 11879702673)) (lf 13758980237) (lf 123709958095008)) (node (node (lf 85837127663781805736280084) (lf 3547567) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1414163272303001642) (lf 131955220676686) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 14295916693) (lf 1630362445917470794))) (node (node (node (lf 9597689991) (lf 132507124957360) (lf 9597689991) (lf 9597689991)) (node (lf 123708011454609) (lf 3391869) (lf 123708011454609) (lf 123708011454609)) (lf 1441187618913386528) (lf 68725987057755)) (node (node (lf 43433863536647) (lf 1900760) (lf 43433863536647) (lf 43433863536647)) (node (lf 1941681) (lf 128653061865496) (lf 1941681) (lf 1941681)) (lf 15638143177) (lf 139103053652125)) (node (node (lf 15944596496403) (lf 3359023) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607889) (lf 1835104) (lf 132504104607889) (lf 132504104607889)) (lf 6510206993) (lf 2900067)) (node (node (lf 1318945) (lf 3391835) (lf 1318945) (lf 1318945)) (node (lf 103366643826842) (lf 138553095848026) (lf 103366643826842) (lf 103366643826842)) (lf 16443416725) (lf 130307900137643))) (node (node (node (lf 11208417415) (lf 16376414386) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 83572547584016) (lf 1368103) (lf 1368103)) (lf 12953452704) (lf 68725987057741)) (node (node (lf 113811198697607) (lf 1711436585662906428) (lf 113811198697607) (lf 113811198697607)) (node (lf 1360113478899417102) (lf 102265050841116) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 129206509478091) (lf 14967070927)) (node (node (lf 1269787) (lf 3326259) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 105564793733166) (lf 1532083) (lf 1532083)) (lf 1728595) (lf 15637995687)) (node (node (lf 53330676293661) (lf 3514795) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311931) (lf 131957099724906) (lf 68723839311931) (lf 68723839311931)) (lf 14564368537) (lf 1941613))) (node (node (node (lf 1812062219) (lf 204517015191604) (lf 1812062219) (lf 1812062219)) (node (lf 58827831894059) (lf 119856431841296) (lf 58827831894059) (lf 58827831894059)) (lf 1745101) (lf 139103053766869)) (node (node (lf 10403094675) (lf 139104597278908) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 123155772080156) (lf 1450033) (lf 1450033)) (lf 129207314768011) (lf 1585320401323098144)) (node (node (lf 102814874558603) (lf 3375425) (lf 102814874558603) (lf 102814874558603)) (node (lf 1458342) (lf 113262583201856) (lf 1458342) (lf 1458342)) (lf 119860996235410) (lf 130857051930790)) (node (node (lf 53330676293649) (lf 3391851) (lf 53330676293649) (lf 53330676293649)) (lf 12685107357) (lf 1008925627771322520) (lf 1974511)))) (node (node (node (node (lf 1204359) (lf 132507124990184) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 3342709) (lf 123708011454621) (lf 123708011454621)) (lf 16980091037) (lf 122610245066955)) (node (node (lf 13624500363) (lf 1999080) (lf 13624500363) (lf 13624500363)) (node (lf 1941675) (lf 105563317338136) (lf 1941675) (lf 1941675)) (lf 113263121064070) (lf 123709890928797)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 1572928) (lf 16174686383) (lf 16174686383)) (lf 15906611405) (lf 123709958062240)) (node (node (lf 8117414157133615939724) (lf 3178821) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414163272303001626) (lf 138552290541646) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 14832836821) (lf 1630362445917470762))) (node (node (node (lf 10134610055) (lf 16443531443) (lf 10134610055) (lf 10134610055)) (node (lf 1008894837687255184) (lf 3416479) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 12953551024) (lf 53332555816989)) (node (node (lf 113809185431691) (lf 2072701) (lf 113809185431691) (lf 113809185431691)) (node (lf 1941693) (lf 131951596797976) (lf 1941693) (lf 1941693)) (lf 1663051) (lf 8265136760400524181660)) (node (node (lf 116558434312338) (lf 3408175) (lf 116558434312338) (lf 116558434312338)) (node (lf 1466419) (lf 1917034) (lf 1466419) (lf 1466419)) (lf 7583948817) (lf 1925347)) (node (node (lf 35736342732825) (lf 3375457) (lf 35736342732825) (lf 35736342732825)) (node (lf 102816283967642) (lf 128657893703776) (lf 102816283967642) (lf 102816283967642)) (lf 1777753) (lf 1071986469458690250))) (node (node (node (lf 13355901063) (lf 16376283314) (lf 13355901063) (lf 13355901063)) (node (lf 1433767) (lf 1179664) (lf 1433767) (lf 1433767)) (lf 178126521466952) (lf 68725987057693)) (node (node (lf 792721505079378060) (lf 1711436585126035516) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1071953480082866342) (lf 105563585773596) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 129207314784459) (lf 123160269373646)) (node (node (lf 50029725442067) (lf 3359035) (lf 50029725442067) (lf 50029725442067)) (node (lf 1466515) (lf 105565599039546) (lf 1466515) (lf 1466515)) (lf 14698586323) (lf 130857454813382)) (node (node (lf 35736342700049) (lf 3539297) (lf 35736342700049) (lf 35736342700049)) (node (lf 68723570860061) (lf 138554572243056) (lf 68723570860061) (lf 68723570860061)) (lf 15101272265) (lf 68727060930667))) (node (node (node (lf 13624254603) (lf 2072821) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 131951059927056) (lf 12550758539) (lf 12550758539)) (lf 14228750536) (lf 121510733455517)) (node (node (lf 14161191059) (lf 139104060407996) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (lf 981897982156300426) (lf 123710025212121)) (node (node (lf 120407060603019) (lf 3408193) (lf 120407060603019) (lf 120407060603019)) (node (lf 1458326) (lf 123158187999296) (lf 1458326) (lf 1458326)) (lf 7852433491) (lf 1908841)) (node (node (lf 106113677893785) (lf 3539307) (lf 106113677893785) (lf 106113677893785)) (lf 16980091067) (lf 1794139) (lf 1958123)))) (node (node (node (node (lf 1204363) (lf 1085498367919587504) (lf 1204363) (lf 1204363)) (node (lf 106113677861009) (lf 3187075) (lf 106113677861009) (lf 106113677861009)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 10537279629) (lf 1999064) (lf 10537279629) (lf 10537279629)) (node (lf 1548465) (lf 113259898847256) (lf 1548465) (lf 1548465)) (lf 14564270279) (lf 139103322218701)) (node (node (lf 14161240211) (lf 3522845) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1687630) (lf 12953460881) (lf 12953460881)) (lf 15906480269) (lf 123709823844512)) (node (node (lf 8117414155484147122316) (lf 3162443) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414163272302936090) (lf 123159932829786) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 16443449557) (lf 1630362445917274154))) (node (node (node (lf 11208351879) (lf 16443400371) (lf 11208351879) (lf 11208351879)) (node (lf 1008911880453062800) (lf 3539325) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12953551008) (lf 68725718605853)) (node (node (lf 113809185431687) (lf 1711436585663037532) (lf 113809185431687) (lf 113809185431687)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 15101321435)) (node (node (lf 10268893331) (lf 3522863) (lf 10268893331) (lf 10268893331)) (node (lf 168228769128466) (lf 1966192) (lf 168228769128466) (lf 168228769128466)) (lf 7584096329) (lf 15638225095)) (node (node (lf 53328528777241) (lf 3408225) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (lf 6510288921) (lf 1071986469458690218))) (node (node (node (lf 13356032135) (lf 15168323762) (lf 13356032135) (lf 13356032135)) (node (lf 1368199) (lf 105562780467216) (lf 1368199) (lf 1368199)) (lf 1679561) (lf 123709890978005)) (node (node (lf 792721505079361672) (lf 139104597410012) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1071953480082833550) (lf 113260167282716) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 120410282221707) (lf 1843297)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639475) (lf 131953878499386) (lf 3825639475) (lf 3825639475)) (lf 14295916691) (lf 130857454813350)) (node (node (lf 53328528744465) (lf 3342691) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311901) (lf 15101272217) (lf 15906726093))) (node (node (node (lf 11476787339) (lf 2007253) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 138548129792016) (lf 15771984011) (lf 15771984011)) (lf 13893181639) (lf 139103053766861)) (node (node (lf 10403111059) (lf 1958111) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688721) (lf 138548935098396) (lf 62125695688721) (lf 62125695688721)) (lf 14832738507) (lf 123709890961569)) (node (node (lf 120409073868939) (lf 3506497) (lf 120409073868939) (lf 120409073868939)) (node (lf 1360022) (lf 131954281152576) (lf 1360022) (lf 1360022)) (lf 14564368595) (lf 1974505)) (node (node (lf 123705863938201) (lf 3375473) (lf 123705863938201) (lf 123705863938201)) (lf 12953559197) (lf 1558296054712647706) (lf 1958095)))))
set_option maxRecDepth 65536 in
private def p2563691 : Prog := (q (q (q (q (q (q (q (q (w 0x752130c24504c1 0xa4412541d5839a 0x95614882548497 0x54414a42f784da) (w 0x26c05942f9859e 0x94217dc2c10586 0x2440678249050e 0x92612a825a8123)) (q (w 0x946145828d04dd 0x97e12f827304e1 0x9c6145828d04b9 0xa24134c29104d1) (w 0x43c053811284e7 0x69c0d1811c85fb 0x69e04a80b48347 0x442127c245049d))) (q (q (w 0x67c08e41118182 0xa2e146828a833f 0x3a217fc21d044d 0xc0607c810d0142) (w 0xc0e075802101d1 0x7ba12fc25f0215 0xa341354305839a 0x22604482fc84d7)) (q (w 0xafa183c0950171 0x372184c0f301e2 0xb9a185c04f01a2 0xaee15d82f1031e) (w 0x39a13cc29104f1 0xa02148c0f50136 0x92407342818516 0x91612282568493)))) (q (q (q (w 0x7c212bc2550511 0xb8a011c0210046 0x544156428982a2 0xb9e0a882ce85c7) (w 0x79a0cdc19b033d 0xa3413d419f8136 0x994143826684f7 0x8d208ac1150262)) (q (w 0x53416f413183ea 0x6660cc811c84cb 0x472133c0f50569 0x65c0cc428782ea) (w 0x66612f81ba832f 0x84212fc0d301b9 0x7f4182416982d2 0x78e0fa81e2851b))) (q (q (w 0x8fc15ac1df0415 0x1f603e810e85bf 0x812143c171050d 0x62055c20b0156) (w 0x2e01b80350016 0x1f200cc0a503e1 0x9c411a40358206 0x39607a80e4806f)) (q (w 0x8da138c1fd0481 0x5cc1134305843a 0x7b4012813c861b 0x6c40e0430f83de) (w 0xc4e0ef82048623 0xc5606e801301b5 0x91a000c2430001 0x964129424384c6))))) (q (q (q (q (w 0x612c8000848f 0x392129c04902b5 0x97408540e580ae 0x3b405180ea84b3) (w 0x5a60b0816884c7 0x8ea18bc1ff0481 0x9cc0c04319815a 0x3d40c78057046a)) (q (w 0xde01b810a8637 0x8c218ec1df0455 0x54c10a42818502 0x2ae0ef80aa82a7) (w 0x82c0f980bb006d 0x98a01bc1df040a 0xc6411b420581a6 0x4b40298186842b))) (q (q (w 0x19401d804c846f 0x1cc0cc403b80d2 0x8be0fa822e80d3 0x7b20eac1fd03a9) (w 0xc7e0fe8319839a 0x6ea065c0cb0225 0xc62128c23304a2 0xc860e680198032)) (q (w 0x4a40eb432383fa 0x3c4034432583b6 0x4f4003815a80d3 0xc9e06980da81e3) (w 0x6760d0819d0239 0x472055c1fb0155 0x1f20d0c17902e6 0x3cc084407d81fe)))) (q (q (q (w 0xca6079810a8213 0xc12195c159042d 0x4ac0ea43058336 0x3cc01b432d824e) (w 0xcc606980ea865f 0x94e10882530425 0x472199c2190449 0x6740c343358266)) (q (w 0x24606b8090833b 0x36a06bc1570239 0x1c41284337819a 0x15c0bf4071832a) (w 0x4c021800884a3 0xce60e681f08087 0x6960d481a50239 0x842034c18d00d1))) (q (q (w 0x7340b3c16702be 0x57e0af815a8677 0x28605b80a10171 0x7c40f781410279) (w 0xa4412b81308173 0x924085425781ea 0xa4602080088493 0x6b219ec09501bd)) (q (w 0xa041014145828a 0x8ac11381dd0432 0x3c00881da835b 0x38c0498336801f) (w 0x4612782450162 0x18a0fcc1f90479 0x7c2025c0550096 0xb2a02ac1ef0282)))))) (q (q (q (q (q (w 0x50616380638292 0x7f412981850641 0x8f60b3821104e2 0x89a0a0c141059d) (w 0x524163423d847a 0xac2140c2cf04a7 0x534163432180e6 0xcfe1928124866f)) (q (w 0x56a1a0c1cd03b5 0x52c144416182c2 0x62c0c682be8297 0x72e13b81ca831b) (w 0xbaa13bc1490539 0x6360c682b9032a 0x54a11cc21d0471 0x9dc14c41538432))) (q (q (w 0x63415d414b8296 0x9de0fa82cc831b 0x2da144c1af02b5 0x22006c00d0026) (w 0x81a016c02d005e 0x602017c1df03f6 0x6c0734181825e 0x26c12582550166)) (q (w 0x2ce04d81e48037 0x35a0f2c18b0591 0x27c18c80090266 0x47c09181fd014a) (w 0x4740ab800881af 0x35c0f880550272 0x47c09181cd03fa 0x4cc0fb831e81af)))) (q (q (q (w 0x35c108821f023a 0x56a06bc11f039a 0x47409a8125000a 0x56409d8008800b) (w 0xc09240f181e2 0x3c400c4123827a 0x7340fe81170242 0xc7a078c21f01ae)) (q (w 0x4740028055014a 0x35c0e681fd01e2 0x35400440a5843e 0x4ce0eb801701e3) (w 0x49400ac01501bd 0x35c0fe813303a6 0x3c2099c1cd042e 0x29410b81330242))) (q (q (w 0x46c09e40a5839a 0x9c400c8005030a 0x4840e6821103fa 0x84410980490012) (w 0x1606b81cd014a 0x57c11181e10249 0x4ec00380030422 0x1404f81fd03e2)) (q (w 0x8aa001c0d7039a 0x47409380a583c2 0x27c02a8003043e 0xe0e681fd000a) (w 0x76c021820f01b9 0x27c0e681fd0006 0x10e04b8008800b 0x1410940498092))))) (q (q (q (q (w 0x7f40ed809f0092 0x10a002c003039a 0x85a021c1db01aa 0x7f404f8043000a) (w 0x8f2002c003039a 0x7540f0811d043e 0x7f400280550006 0x2b41044003839a)) (q (w 0x10e0b782a6800b 0xaaa024c201060d 0xab204fc2ed02de 0x7c05a40d78292) (w 0xb8c149401f816e 0x2de1008240816b 0x1ee14a807b0595 0xb12078c1fb0625))) (q (q (w 0x7ec01b407b80f6 0xb2c0458294806f 0x1360b5804c8243 0x76a093c09501b5) (w 0xfc0754133867e 0x55e19b82948273 0x372074c0d301d1 0x4e06983270026)) (q (w 0x8ca05fc0bf0529 0xb320a9c17f02a6 0x77c11241598006 0x57e0ee833282b7) (w 0x42a02bc0570561 0x91c142416b817a 0x33e06c80cf0436 0x3a206cc1f50165)))) (q (q (q (w 0x14406f409d813a 0x52408a40e9812e 0x53c0c581930322 0x42c12e828b0262) (w 0x39c11b81e8822b 0x71a0a7c25504f2 0x7cc078417f82ee 0xa2c135815281e3)) (q (w 0x61610e821482a7 0x8c20c8c21d0475 0x3c60ad821901e2 0x7120c9c21902b5) (w 0x6a60e181a9050e 0x79a0afc15f0461 0x26c0fa801b022a 0x2f4085825b04f2))) (q (q (w 0x26c071401b81e6 0x38c01c8090822b 0x34148409181ce 0x25419e80db003e) (w 0x7840bc822a801b 0x38e097819e803f 0x22073c0fb01d5 0x16c06980dd00a2)) (q (w 0x34c07340518616 0x4c004405180a2 0x8640b6807080b7 0xac2038c2250456) (w 0x29c01740dd832a 0x2f412c402f815a 0x34c16082cf02a6 0x1840108049006e))))))) (q (q (q (q (q (q (w 0x14c0d9802d0592 0x16a010c2b101ee 0x37401081b500be 0x814185806b011e) (w 0xb2c162805105a2 0x56c10681d68043 0x1260698300805b 0x77c01640218042)) (q (w 0x594095817a805b 0x8e2028c227044a 0x642030c191028a 0x9840cd810b01de) (w 0x7740bc82030506 0x8740f9822505fe 0x2f4162408f817a 0xa7c0c5829a81cf))) (q (q (w 0x4ae0f282d081d7 0x18617f817300c1 0x89c110801f0239 0x6ac0fc41458342) (w 0x22082c145020a 0xb220a2c303062a 0x8fc05c41538366 0xc2c06981448173)) (q (w 0x5b40d641458586 0xb3c05e81f50332 0xac406e8073006e 0xb4400182cd01f6) (w 0x51407e82c101de 0x28c0f740378586 0xb7c1674073847e 0x51616080bb017a)))) (q (q (q (w 0xb2403481050561 0x23a034c2ff02da 0x1a408283050642 0x7c10e815b059e) (w 0x4c40dc801a80d3 0x4414780f1059e 0x26c03482d101e6 0xb040a28003059a)) (q (w 0xde16282cb006e 0x432034c0bf059d 0xdc11f80c9000a 0xb5c04d82f2800b) (w 0x2fe04380ca811f 0x52c01b808705f9 0x840894005800a 0x1416540878192))) (q (q (w 0xac402b8256800b 0xb440a982cd0586 0x8601082fc8197 0x6cc01a810100c1) (w 0x1c201ac037000a 0xb0c15880f503be 0xb4405f8295010e 0x18601b807d006a)) (q (w 0x6cc09580030195 0x18401082cf00fa 0xb2c01a8037000a 0x1e415040058582) (w 0x87402881908043 0x40c0db80af000a 0xde063808c806b 0x14080810d021e))))) (q (q (q (q (w 0xd601a81b7015e 0x186150806f0561 0xb9201ac0350589 0xb9a037c2b7032a) (w 0x2c404980db005a 0xa5400182cd0136 0x8fc13a824f0586 0x32417a402d8176)) (q (w 0x6ec0c580eb02a2 0xc7405a407182fa 0xb4038816d02de 0xb60db80af000a) (w 0x43c04080c90295 0x3241744071821a 0x1c40d9829b02a2 0x43c0358081005a))) (q (q (w 0x65415e402d821a 0x6ec037814905ea 0x434016803680e3 0x6dc0578005021e) (w 0xde0b782ae805b 0x6ea016c0490059 0x1c2021c04300de 0x35a037c23f0412)) (q (w 0x8fc021820902de 0x1bc0db80af000a 0xb3c09882cc8087 0x374017828d00df) (w 0x10c137828b05a2 0x2b405380ff01de 0xa82017c02d0146 0x2bc00281bb02de)))) (q (q (q (w 0x5740674043836e 0x8cc12880e50096 0xb4415082c30562 0x90c12282690516) (w 0x10c13a826d04de 0x1407f818d02a6 0xb407781b7015e 0xb407c802f0366)) (q (w 0xbc07f8060805f 0xb40db80af000a 0xa5403b82a0805b 0x10e0c98232805f) (w 0xb601a802d0589 0x94a01ac08105f9 0x9040fd82cf03fe 0xab2025c107005a))) (q (q (w 0x5bc151407182de 0x1f60fe833880ef 0x32020c0410271 0x7ec197400d8402) (w 0x21e0fa82ec8103 0x80a025c04b0595 0x44141828f02be 0x26c167806903ea)) (q (w 0x7ec064820a8023 0xb34008806983be 0xac416180f504e2 0x22c042804905a2) (w 0x40411d40118096 0x4417f821d037e 0xb02008c2fd0096 0x8041604049801a)))))) (q (q (q (q (q (w 0x6ea008c0110482 0x3fc08840858316 0x23617d82cc8117 0xb1202bc0570591) (w 0x39c05840b58042 0x2fe02e819c8163 0xcaa063c3210589 0x11c10b40c981aa)) (q (w 0x2f41014045808a 0xbe01782ca808f 0x32e09882730301 0x33e11181cf0421) (w 0xbba06bc277059d 0x7d40714087810e 0x38e09781e281bb 0xac2063c0c70595))) (q (q (w 0x1b616282a100da 0xb4416680e3059d 0x21e04382f081c7 0x42c0b580bb0091) (w 0x39e0fd82b481cb 0xfe068803f01d9 0x4f2016c02d05b9 0x6c416340d1827e)) (q (w 0x3b60ba80a481d7 0xb2a078c16300cd 0x21c02340b5816a 0xbba023c2dd05de) (w 0x524023407180e2 0x21e07681a2808f 0x8fc08680a3034d 0x12c16040f58182)))) (q (q (q (w 0x35a07cc0f50097 0x97414582350006 0xb1407b8043031e 0x10e0c7825d0516) (w 0x2ec07280e7059d 0x10c16280f70216 0x27402c805a8087 0x10c15880fb0662)) (q (w 0x4cc00780a080b3 0xb0a007c0950402 0xa1c115405980b2 0x4407580f881af) (w 0xfc05180408023 0x7fc163403f84be 0x53416740418482 0xbf40db81210022))) (q (q (w 0x28e0e8822a8023 0x2da008c0110095 0x46034801101ea 0x7b2025c21f019d) (w 0x1a611f81470286 0xd40458005005d 0x3dc16c402f80d6 0x81201ac3090566)) (q (w 0xc6c06582c300a6 0xac409781f501ee 0x68c0d282c905a2 0x441628189032e) (w 0x102029c15901da 0x14e167805301d6 0x16a043c0870309 0x16e07e809d007e))))) (q (q (q (q (w 0x472045c1fd0681 0x7ba04ec33b065a 0x35409340ad815a 0xb4c01980310012) (w 0x31400640318022 0xb6c132801105a6 0x28400882970062 0x441698201012a)) (q (w 0x4406182d28063 0x44169800d0062 0x8601082a88063 0x1b4035805302fd) (w 0xc2019c0ab018e 0x10c168402d805a 0x6bc01982b10592 0x841524031810e))) (q (q (w 0xcc03c802c8067 0x182019c1b7000a 0x6dc0028033005e 0x34061807a805f) (w 0xbe01781b70022 0xea019c0c30019 0xa8201dc0a9014e 0x82021c29500ea)) (q (w 0xf410b402180f2 0xd413382e0807b 0x18401a82d480c3 0xdc00d82a4806b) (w 0x1c40b7809f00ee 0xde0c181608037 0x19a030c0970115 0x1cc06a8045007a)))) (q (q (q (w 0x3440f5800900d2 0xf600c80b9027a 0xde144803701e1 0x194033807f0099) (w 0x1140f081a4808b 0x9405680370422 0x1c0118019003a 0x7f40d88031007a)) (q (w 0x4403081d5039a 0x15406b400784e2 0x47409481cd03fa 0x1c0e681fd00aa) (w 0x1f41888122803b 0x1c0fe8055013a 0x73400e81690232 0x8e08f8334803b))) (q (q (w 0x1c09280170029 0x7f4011830f022e 0x1e18f8007039a 0x59c0b48311061d) (w 0x7340fe80070236 0x1c0f58322800f 0x6940184007803a 0x560de8011014a)) (q (w 0x21200bc0430589 0x23c00d809105ee 0x26400682c102d6 0x4408483290176) (w 0x3607980e1036e 0x3412e828b00dd 0xbc0c580f30102 0x16400881b7005a)))))))) (q (q (q (q (q (w 0x440168021045a 0x2ac140400d836e 0x30c060807a8037 0x8609b819c803b) (w 0x8e10e80510309 0x3740e4800f0581 0x39412d827901c6 0xb1c162805901e6)) (q (w 0x21c05582cf05a2 0xc0ac82c9036a 0x6bc00d82ca801f 0x8c168400f801e) (w 0x6c400182cb001a 0x2a006c00f02a6 0x71c0ba81710076 0x2940d2400b804e))) (q (q (w 0x1b400b800b037a 0x44006806b016a 0x2ac01982f88017 0x16165800b000a) (w 0x1fc0bb8015038d 0x36002800b0062 0x3400280890015 0x71c0558052800b)) (q (w 0x1418b400b82ee 0x3e00280b6801b 0xb0200ac0050481 0x140e0400f801e) (w 0x4740aa804a8037 0x2404b808b064a 0x6409a813b013a 0x660fe81cd0192)))) (q (q (q (w 0x86002805d0041 0x72a011c21f0619 0x140c340018002 0x9e002814e804b) (w 0x102016c0050351 0x1405f402f800a 0xc6057808c800b 0xb200ec01d0581)) (q (w 0x340a040338106 0x92404d82cc806f 0x64003403b817a 0x6600882c4800f) (w 0x6e01b80530035 0x4407781910069 0x9c01c8000807b 0xac04d81150492))) (q (q (w 0xb0c01882cd0052 0x96c1258255058e 0xf400c80bd02d6 0xcc00d8175032e) (w 0xdc0078007001a 0xf2000c00d02ae 0x9e00880350346 0x9c16180570075)) (q (w 0x64019801b02ea 0x3c01b80070002 0x400681568003 0x2c0364001859e) (w 0x740244007805a 0x3cc162400b8002 0x2cc13e8245022a 0x31c08282d10392))))) (q (q (q (q (w 0x4416182cd016a 0x9fc023400f819a 0x77416480dd04f2 0x49408e81d90042) (w 0x24007801f0046 0xb0c06f80db009e 0x3a4005800d058e 0xb4400182cd03ea)) (q (w 0x2d416780c7020a 0x8ba007c0010022 0x5e40c482290432 0x174002802503c2) (w 0xb2409680c90012 0x36406e81e70392 0x2c4126827b0516 0x26c0fa800f0126))) (q (q (w 0xb0c0748003059a 0xb44005800d058e 0x2d416780c7020a 0x4400380010022) (w 0x6055800100d6 0x17c000400381c2 0x1e0698000800b 0x162005c2630001)) (q (w 0xc9c00040038006 0x3e01f8000801b 0x200cc05b0001 0xcc00b40018026) (w 0x2ac167401380da 0x2a00bc02f00c6 0x40044007800e 0xb4400182c9000a)))) (w 0x5c009800f0032 0x52000c011000e 0x40bb800d0146 0x2e))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2563691 : (runProg 5 (evenMask 217) (s2563691,get4 s2563691 0) p2563691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h40 h59 h79 h86 h90 h92 h95 h107 h115 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u60 := (R u63 (R u59 (R u43 Z3024 43) 59) 63)
  have u57 := (R u63 (R u59 (R u43 Z3030 43) 59) 63)
  have u27 := (R u63 (R u59 (R u43 Z3037 43) 59) 63)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u124 := (R (R (R Z3979 u15 15) u60 60) u79 79)
  have good : Claims4 f s2563691 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u127 (R u115 Z2850 115) 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z817,Z3827,Z817,Z817⟩,(R u86 Z1541 86),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R u65 Z237 65),(R u124 Z3003 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z3919 u15 15) u79 79),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,(R u115 Z1782 115),Z2364⟩,⟨⟨(R u65 Z446 65),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1210 86),(R (R Z3963 u15 15) u79 79),(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R u98 Z1937 98),(R (R Z2482 u104 104) u128 128)⟩,⟨⟨(R Z666 u79 79),Z3619,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1447,Z4078,Z1447,Z1447⟩,(R u98 Z2148 98),(R u124 (R u115 Z2681 115) 124)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z2909 u104 104) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z822,Z3873,Z822,Z822⟩,(R (R Z1629 u31 31) u64 64),Z2329⟩,⟨⟨Z316,(R u124 (R (R Z3121 u92 92) u123 123) 124),Z316,Z316⟩,⟨(R u86 (R u82 Z1114 82) 86),Z3931,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,(R u98 Z1828 98),Z2370⟩,⟨⟨(R u65 Z452 65),Z3488,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1223 86),(R (R Z3971 u15 15) u79 79),(R u86 Z1223 86),(R u86 Z1223 86)⟩,(R u40 Z2019 40),Z2488⟩,⟨⟨Z723,Z3733,Z723,Z723⟩,⟨(R (R Z1495 u95 95) u125 125),Z4129,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2160 98),(R (R Z2726 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R u121 Z2959 121) u123 123) u125 125),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z3881,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,(R (R Z1656 u95 95) u128 128),Z2341⟩,⟨⟨Z342,(R (R Z3199 u61 61) u64 64),Z342,Z342⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z3940 u15 15) u79 79),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,(R Z1874 u33 33),(R u127 Z2416 127)⟩,⟨⟨(R u91 Z546 91),Z3553,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1273 91),(R (R Z3980 u15 15) u79 79),(R u91 Z1273 91),(R u91 Z1273 91)⟩,(R u40 Z2031 40),(R u115 Z2627 115)⟩,⟨⟨Z792,Z3762,Z792,Z792⟩,⟨Z1503,Z4140,Z1503,Z1503⟩,(R u124 Z2261 124),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z2965,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u18 Z981 18),Z3906,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u98 Z1736 98),Z2357⟩,⟨⟨(R u1 Z423 1),(R (R Z3225 u125 125) u128 128),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1181 u95 95),Z3951,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z1894,(R u40 Z2450 40)⟩,⟨⟨Z650,Z3613,Z650,Z650⟩,⟨(R u18 Z1297 18),Z4064,(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u121 Z2109 121),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z796,Z3801,Z796,Z796⟩,(R u86 Z1528 86),(R u124 Z2269 124),(R u86 Z2799 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2881 u55 55) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z818,Z3832,Z818,Z818⟩,Z1542,Z2307⟩,⟨⟨(R u65 Z238 65),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z3924,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,(R u115 Z1791 115),Z2367⟩,⟨⟨(R u65 Z447 65),Z3327,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1211 86),(R (R Z3965 u15 15) u79 79),(R u86 Z1211 86),(R u86 Z1211 86)⟩,(R u98 Z1938 98),(R (R Z2485 u104 104) u128 128)⟩,⟨⟨Z694,Z3620,Z694,Z694⟩,⟨(R (R Z1469 u31 31) u61 61),Z4110,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u98 Z2152 98),(R (R Z2721 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2910 u104 104) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z823,Z3874,Z823,Z823⟩,(R (R Z1630 u31 31) u64 64),Z2332⟩,⟨⟨Z319,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z319,Z319⟩,⟨(R u86 (R u82 Z1115 82) 86),Z3935,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,(R u98 Z1839 98),Z2375⟩,⟨⟨Z460,Z3536,Z460,Z460⟩,⟨Z1228,(R (R Z3972 u15 15) u79 79),Z1228,Z1228⟩,(R u40 Z2020 40),(R (R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51) u57 57)⟩,⟨⟨Z777,Z3735,Z777,Z777⟩,⟨(R (R Z1496 u95 95) u125 125),Z4132,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u98 Z2163 98),Z2736⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R u121 Z2960 121) u123 123) u125 125),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z917,Z3895,Z917,Z917⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2343⟩,⟨⟨Z345,(R (R Z3200 u61 61) u64 64),Z345,Z345⟩,⟨(R (R Z1153 u31 31) u55 55),Z3945,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,Z1881,(R u127 Z2422 127)⟩,⟨⟨Z618,Z3561,Z618,Z618⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4019,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2064,(R u115 Z2630 115)⟩,⟨⟨Z793,Z3763,Z793,Z793⟩,⟨Z1504,Z4158,Z1504,Z1504⟩,(R u124 Z2265 124),Z2753⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z2989 u50 50) u57 57) u60 60),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1038,Z3908,Z1038,Z1038⟩,(R u98 Z1739 98),Z2361⟩,⟨⟨(R u65 Z437 65),(R (R Z3226 u125 125) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1182,Z3952,Z1182,Z1182⟩,Z1898,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z652,Z3614,Z652,Z652⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z4067,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,(R (R Z2112 u97 97) u107 107),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z797,Z3803,Z797,Z797⟩,(R u86 Z1534 86),(R Z2271 u107 107),(R u127 (R u115 Z2837 115) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2906 u104 104) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z819,Z3849,Z819,Z819⟩,(R u86 Z1546 86),Z2313⟩,⟨⟨(R u65 Z239 65),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z3925,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,(R (R Z1794 u97 97) u107 107),Z2368⟩,⟨⟨(R u65 Z449 65),Z3339,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1212 86),(R (R Z3966 u15 15) u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u98 Z1948 98),(R (R Z2486 u104 104) u128 128)⟩,⟨⟨Z721,Z3632,Z721,Z721⟩,⟨(R (R Z1470 u31 31) u61 61),Z4113,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u98 Z2154 98),(R (R Z2722 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u121 Z2947 121),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z825 u79 79),Z3875,(R Z825 u79 79),(R Z825 u79 79)⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2333⟩,⟨⟨Z330,Z3177,Z330,Z330⟩,⟨(R u86 (R u82 Z1120 82) 86),Z3936,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,Z1852,Z2377⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3538,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1235,(R (R Z3976 u15 15) u79 79),Z1235,Z1235⟩,(R u40 Z2021 40),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z789,Z3758,Z789,Z789⟩,⟨(R (R Z1499 u95 95) u125 125),Z4136,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2223,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u121 Z2961 121) u123 123) u125 125),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u115 (R u91 Z961 91) 115),(R (R Z3897 u15 15) u79 79),(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2345⟩,⟨⟨(R Z403 u104 104),(R (R Z3201 u61 61) u64 64),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1177 u95 95),Z3946,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z1886,(R (R Z2430 u79 79) u107 107)⟩,⟨⟨Z625,Z3589,Z625,Z625⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4050,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 Z2096 121),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z794,Z3764,Z794,Z794⟩,⟨Z1510,Z4164,Z1510,Z1510⟩,(R u124 Z2266 124),Z2755⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u124 (R u121 Z2992 121) 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),Z3914,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2362⟩,⟨⟨(R u65 Z441 65),(R (R Z3227 u125 125) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1191,Z3957,Z1191,Z1191⟩,(R Z1900 u97 97),Z2462⟩,⟨⟨Z653,Z3615,Z653,Z653⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z4070,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,(R u34 Z2125 34),Z2647⟩,⟨⟨Z815,Z3809,Z815,Z815⟩,(R u86 Z1535 86),Z2276,(R u127 (R u115 Z2843 115) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2907 u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z820,Z3866,Z820,Z820⟩,Z1606,(R Z2326 u125 125)⟩,⟨⟨(R u86 Z287 86),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z3928,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,(R u98 Z1827 98),Z2369⟩,⟨⟨(R u65 Z450 65),Z3458,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1222 86),(R (R Z3969 u15 15) u79 79),(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R u98 Z1950 98),(R (R Z2487 u104 104) u128 128)⟩,⟨⟨Z722,Z3661,Z722,Z722⟩,⟨(R (R Z1471 u31 31) u61 61),Z4124,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u98 Z2157 98),(R (R Z2724 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u121 Z2948 121),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z827 u79 79),Z3879,(R Z827 u79 79),(R Z827 u79 79)⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2339⟩,⟨⟨Z333,(R (R Z3198 u61 61) u64 64),Z333,Z333⟩,⟨Z1129,Z3939,Z1129,Z1129⟩,Z1866,(R u127 Z2411 127)⟩,⟨⟨(R u91 Z541 91),Z3543,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R Z3977 u15 15) u79 79),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩,(R u40 Z2028 40),(R u115 Z2623 115)⟩,⟨⟨Z790,Z3759,Z790,Z790⟩,⟨Z1500,Z4137,Z1500,Z1500⟩,(R u43 Z2230 43),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R u121 Z2964 121) u123 123) u125 125),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u115 (R u91 Z963 91) 115),Z3903,(R u115 (R u91 Z963 91) 115),(R u115 (R u91 Z963 91) 115)⟩,(R u98 Z1735 98),Z2356⟩,⟨⟨(R Z405 u104 104),(R (R Z3224 u125 125) u128 128),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1180 u95 95),Z3949,(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z1887,Z2435⟩,⟨⟨Z628,Z3596,Z628,Z628⟩,⟨(R u18 Z1290 18),Z4061,(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u121 Z2100 121),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z795,Z3774,Z795,Z795⟩,Z1516,(R u124 Z2268 124),(R u86 Z2789 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u124 (R u121 Z2994 121) 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1059 86),Z3917,(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u115 Z1778 115),Z2363⟩,⟨⟨(R u65 Z443 65),(R u127 Z3260 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1192,Z3960,Z1192,Z1192⟩,(R u98 Z1936 98),Z2474⟩,⟨⟨Z664,Z3618,Z664,Z664⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z4075,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,(R u98 Z2145 98),(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨Z816,Z3826,Z816,Z816⟩,(R u86 Z1540 86),(R (R Z2299 u47 47) u61 61),(R u127 (R u115 Z2849 115) 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2563691 ok2563691)
