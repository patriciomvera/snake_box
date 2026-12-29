import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138549069316126) (lf 155655) (lf 155655)) (lf 129205167022219) (lf 53331750363153) (lf 14020102025498824900700)) (node (node (lf 1812127763) (lf 15369453626) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 53332287348761) (lf 3440943)) (node (node (lf 50029725442059) (lf 16108003440) (lf 50029725442059) (lf 50029725442059)) (lf 68723570860077) (lf 6376087583) (lf 3309923)) (node (lf 1335331) (lf 15638012103) (lf 110016382146554406048989228) (lf 113259361976336))) (node (node (node (lf 581639) (lf 15033720928) (lf 581639) (lf 581639)) (lf 11611234445) (lf 8855446076609772716176) (lf 8658067553)) (node (node (lf 14161436819) (lf 835651) (lf 14161436819) (lf 14161436819)) (lf 7852171285) (lf 12765570287405265141786) (lf 3359035)) (node (lf 120407194820755) (lf 16980091037) (lf 1859683) (lf 3539307)) (node (lf 1876137) (lf 120410416455883) (lf 70926084186217) (lf 102264782405656))) (node (node (node (lf 614411) (lf 113261375242286) (lf 614411) (lf 614411)) (lf 11745444006) (lf 119860928987282) (lf 3457297)) (node (node (lf 30238247673863) (lf 131955220676686) (lf 30238247673863) (lf 30238247673863)) (lf 1396146124410372118) (lf 68725987057749) (lf 3162439)) (node (lf 10478164998020038606868) (lf 11953940565911115726914) (lf 56631493189671) (lf 3506547)) (node (lf 95668720124038) (lf 5436448781) (lf 132506722107568) (lf 95667980976156))) (node (node (node (lf 3154255879) (lf 14630469686) (lf 3154255879) (lf 3154255879)) (lf 132503030849681) (lf 16443482325) (lf 3473695)) (node (node (lf 1253401) (lf 128657491050586) (lf 1253401) (lf 1253401)) (lf 1414163272303001626) (lf 139103322218709) (lf 3178841)) (node (lf 15100797085) (lf 56630687883271) (lf 1630362445917470794) (lf 3359103)) (node (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 2007273) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 1335350) (lf 1204359) (lf 1204359)) (lf 8633913990596238000266) (lf 114912858316945) (lf 14020088509751603462204)) (node (node (lf 5570256915) (lf 12483182650) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 15101272277) (lf 3309875)) (node (node (lf 32437673615371) (lf 16913309820) (lf 32437673615371) (lf 32437673615371)) (lf 11658900734476825231388) (lf 1843297) (lf 3457383)) (node (lf 811043) (lf 15638143177) (lf 132507057873101) (lf 15369109520))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 63228026200147) (lf 3195139)) (node (node (lf 29139004497941) (lf 16107724912) (lf 29139004497941) (lf 29139004497941)) (lf 16443154611) (lf 120960977617098) (lf 3506491)) (node (lf 120409073868947) (lf 1548473) (lf 125359560868002) (lf 3342701)) (node (lf 1026919682631073954) (lf 120410416439435) (lf 13577380161132188991568) (lf 119856968712216))) (node (node (node (lf 13624254603) (lf 11677769774) (lf 13624254603) (lf 13624254603)) (lf 26941189333009) (lf 7852433491) (lf 3178773)) (node (node (lf 47832446984211) (lf 15033172054) (lf 47832446984211) (lf 47832446984211)) (lf 1405154423310975000) (lf 68725987057693) (lf 3342667)) (node (lf 14832345243) (lf 1679561) (lf 1612345298024710182) (lf 3309941)) (node (lf 7046766631) (lf 14832738507) (lf 1666395641519816786) (lf 113260167282716))) (node (node (node (lf 5301985297) (lf 835638) (lf 5301985297) (lf 5301985297)) (lf 11879653521) (lf 48934106488855) (lf 3195173)) (node (node (lf 48932092846089) (lf 15033213024) (lf 48932092846089) (lf 48932092846089)) (lf 103916399648923) (lf 139103322218653) (lf 3473755)) (node (lf 1302673) (lf 113812943986823) (lf 130307900137643) (lf 3473791)) (node (lf 58827831877675) (lf 13960339654) (lf 1908921) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 1597603) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 123709085573265) (lf 139104127525053)) (node (node (lf 10403094675) (lf 704579) (lf 10403094675) (lf 10403094675)) (lf 102266595197074) (lf 14564270233) (lf 3473719)) (node (node (lf 85232590957988797898440714) (lf 16912449638) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16980091067) (lf 12987084341976450695256) (lf 3211625)) (node (lf 1859747) (lf 50033081294923) (lf 139104396091597) (lf 9664610320))) (node (node (node (lf 110512261243017) (lf 933923) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 63227757748243) (lf 3350935)) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (lf 12685058197) (lf 120410617757850) (lf 3350935)) (node (lf 8043618172539944263826) (lf 581699) (lf 893029) (lf 3457393)) (node (lf 30239724199943) (lf 8634004080183119200394) (lf 13577380161131920359472) (lf 10201382936))) (node (node (node (lf 15944059559947) (lf 131953073193006) (lf 15944059559947) (lf 15944059559947)) (lf 62125695639569) (lf 7852499029) (lf 3490073)) (node (node (lf 47832446984199) (lf 15704342614) (lf 47832446984199) (lf 47832446984199)) (lf 12416524441) (lf 123709890977997) (lf 3162451)) (node (lf 8117414155484147122316) (lf 1876173) (lf 13282160193960214593576) (lf 3187075)) (node (lf 11879653543) (lf 15906513101) (lf 2007157) (lf 10469810204))) (node (node (node (lf 5301854215) (lf 16912449590) (lf 5301854215) (lf 5301854215)) (lf 8855234388183685070992) (lf 52232641372183) (lf 3326245)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 103366643826858) (lf 9298154428528259072156) (lf 3342685)) (node (lf 1286297) (lf 5436416071) (lf 129207784521898) (lf 85771570872336)) (node (lf 90067113590792198824411146) (lf 53331750412361) (lf 70926889558125) (lf 119857371365406)))) (node (node (node (node (lf 873787397950750854) (lf 1335382) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315365933) (lf 123709085524113) (lf 139104060407996)) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 51133398212635) (lf 3211577)) (node (node (lf 120407194837147) (lf 16107061360) (lf 120407194837147) (lf 120407194837147)) (lf 12685058205) (lf 15101305049) (lf 3359083)) (node (lf 1417379) (lf 58829174300683) (lf 8855504637150434525356) (lf 10200834072))) (node (node (node (lf 106507) (lf 11677384750) (lf 106507) (lf 106507)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 3514795)) (node (node (lf 17044108140563) (lf 13825253454) (lf 17044108140563) (lf 17044108140563)) (lf 30239992635415) (lf 68725987057755) (lf 3227973)) (node (lf 33537051025429) (lf 1630403) (lf 1941733) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 132506789224625) (lf 138548666662936))) (node (node (node (lf 2080514059) (lf 548918) (lf 2080514059) (lf 2080514059)) (lf 11879702697) (lf 14295916693) (lf 3522845)) (node (node (lf 86871620378770) (lf 123159932829786) (lf 86871620378770) (lf 86871620378770)) (lf 1531963) (lf 121510733455517) (lf 3424599)) (node (lf 10671579287) (lf 56630687899719) (lf 1080992018976014504) (lf 3416479)) (node (lf 12416589993) (lf 44535523139655) (lf 16980549845) (lf 131951865233436))) (node (node (node (lf 10035389090457605734408) (lf 12482953274) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 63225878454323) (lf 12617996332616565440534) (lf 3309867)) (node (node (lf 50029859676187) (lf 1876070) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 6510338127) (lf 3440993)) (node (lf 15100747921) (lf 7047094345) (lf 62129722712109) (lf 95667175669776)) (node (lf 129205167038635) (lf 62128917192781) (lf 70926889492541) (lf 10604036126))))) (node (node (node (node (node (lf 155659) (lf 11677319203) (lf 155659) (lf 155659)) (lf 6862972516324592599178) (lf 62128917192721) (lf 14020102025498824900668)) (node (node (lf 3422740499) (lf 12483084346) (lf 3422740499) (lf 3422740499)) (lf 63225878437907) (lf 53332287332377) (lf 3457327)) (node (node (lf 50031738724379) (lf 933989) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 6376054863) (lf 3359079)) (node (lf 319523) (lf 14564335817) (lf 110016824868412175078228012) (lf 9664380944))) (node (node (node (lf 2617434119) (lf 1335397) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 1728595) (lf 8657969249)) (node (node (lf 7748434236364146507923) (lf 1597542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622771) (lf 121510733439179) (lf 3391803)) (node (lf 102815008776331) (lf 139100905906333) (lf 63229100089443) (lf 3178861)) (node (lf 1482925) (lf 129206509478091) (lf 62129722695761) (lf 13087473688))) (node (node (node (lf 2885902347) (lf 11677646894) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 1744981) (lf 3522833)) (node (node (lf 47832447000599) (lf 13825359950) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 53332555767837) (lf 3211591)) (node (lf 10478164998020038606860) (lf 1646787) (lf 1612345848116297798) (lf 3539315)) (node (lf 1384489) (lf 7315628109) (lf 64329148555315) (lf 10469425180))) (node (node (node (lf 5301739527) (lf 15033172022) (lf 5301739527) (lf 5301739527)) (lf 11879686289) (lf 14832803989) (lf 3490079)) (node (node (lf 48929945346057) (lf 131956025983066) (lf 48929945346057) (lf 48929945346057)) (lf 1414163272302936090) (lf 123709890928797) (lf 3359067)) (node (lf 10671562897) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 3383707)) (node (lf 1400875) (lf 114363102478534) (lf 2007257) (lf 95668115193886)))) (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 8633913991695749628042) (lf 123709085573321) (lf 139104664527069)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 837768498751226002) (lf 14564368537) (lf 3359031)) (node (node (lf 50029859659787) (lf 15704342630) (lf 50029859659787) (lf 50029859659787)) (lf 12685107381) (lf 53332555800657) (lf 3506535)) (node (lf 1368227) (lf 15638012041) (lf 132507057873069) (lf 9664512016))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 63227623530515) (lf 3227907)) (node (node (lf 46731190542357) (lf 933955) (lf 46731190542357) (lf 46731190542357)) (lf 12685090997) (lf 120960977617050) (lf 3522875)) (node (lf 120409073868939) (lf 1548465) (lf 1876069) (lf 3285391)) (node (lf 1368103) (lf 129206509461643) (lf 13577380161132188991536) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 62125695688745) (lf 6241853525) (lf 3277077)) (node (node (lf 30238650327047) (lf 827478) (lf 30238650327047) (lf 30238650327047)) (lf 12416622745) (lf 68725718491165) (lf 3408207)) (node (lf 121508719730843) (lf 1745097) (lf 1908841) (lf 3342709)) (node (lf 3825606697) (lf 15906480331) (lf 1666395641519816754) (lf 10469687324))) (node (node (node (lf 3154370571) (lf 15704342582) (lf 3154370571) (lf 3154370571)) (lf 16174686377) (lf 52232641470535) (lf 3227941)) (node (node (lf 10330573028832560988180) (lf 15369764960) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103916399583387) (lf 139103053717661) (lf 3490139)) (node (lf 15100797073) (lf 113263121064130) (lf 129758144512202) (lf 3506559)) (node (lf 58827831894059) (lf 13893189830) (lf 16443580633) (lf 13087522846)))) (node (node (node (node (lf 1597579) (lf 13825064995) (lf 1597579) (lf 1597579)) (lf 7315234859) (lf 132505178595473) (lf 139104597410012)) (node (node (lf 12013707411) (lf 1597526) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 1008925627771322520) (lf 3506487)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 12987084341976450695248) (lf 3228009)) (node (lf 434221) (lf 58829979623499) (lf 139104396091565) (lf 138548129792016))) (node (node (node (lf 900803498022609030) (lf 1335410) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288719399) (lf 63228026183699) (lf 3416479)) (node (node (lf 810733705035423890) (lf 13825130574) (lf 810733705035423890) (lf 810733705035423890)) (lf 16443220149) (lf 1810525) (lf 3547567)) (node (lf 8043618172539944263818) (lf 614467) (lf 958565) (lf 3482023)) (node (lf 56628540203047) (lf 8634058123378647646346) (lf 132507057856721) (lf 128653061865496))) (node (node (node (lf 24740957921293) (lf 11677876270) (lf 24740957921293) (lf 24740957921293)) (lf 11879702701) (lf 14564368595) (lf 3244315)) (node (node (lf 84023517546404981246148614) (lf 16107044950) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1515689) (lf 139103322218715) (lf 3342675)) (node (lf 1302559) (lf 1876181) (lf 16175145161) (lf 3219847)) (node (lf 12416524455) (lf 15906611405) (lf 68727329415221) (lf 15369207836))) (node (node (node (lf 5301985311) (lf 12482797626) (lf 5301985311) (lf 5301985311)) (lf 1466419) (lf 12617996333166656897094) (lf 3309863)) (node (node (lf 17044376608787) (lf 15033319520) (lf 17044376608787) (lf 17044376608787)) (lf 103366643826842) (lf 9298167940976408625308) (lf 3318163)) (node (lf 1286289) (lf 5973286983) (lf 1941613) (lf 86871082516496)) (node (lf 90068884478223274941366282) (lf 62128917192783) (lf 70926889558109) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 14630469667) (lf 1105927) (lf 1105927)) (lf 90673421238059478307651596) (lf 132505178546321) (lf 1056863)) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 12765570287955625001034) (lf 3277113)) (node (node (lf 120407060603019) (lf 138554572243056) (lf 120407060603019) (lf 120407060603019)) (lf 16980091061) (lf 15101305041) (lf 3391851)) (node (lf 1482915) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 10939990040))) (node (node (node (lf 2885787659) (lf 102266258800686) (lf 2885787659) (lf 2885787659)) (lf 96768768688294) (lf 120410819158163) (lf 3547567)) (node (node (lf 30238247673875) (lf 15369617486) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501828646) (lf 53332555816989) (lf 3260741)) (node (lf 51131384569883) (lf 1663171) (lf 2007269) (lf 3391859)) (node (lf 96218610196615) (lf 7315497035) (lf 132506990739664) (lf 86871887822876))) (node (node (node (lf 3154255883) (lf 1597494) (lf 3154255883) (lf 3154255883)) (lf 132503030849705) (lf 14832836821) (lf 3359007)) (node (node (lf 83573018345606) (lf 14630559834) (lf 83573018345606) (lf 83573018345606)) (lf 33539064487963) (lf 139103053766861) (lf 3473751)) (node (lf 10671571094) (lf 56630687948871) (lf 1925227) (lf 3441021)) (node (lf 11879653513) (lf 5436465227) (lf 16980549813) (lf 10469916700))) (node (node (node (lf 11879456905) (lf 119859250413626) (lf 11879456905) (lf 11879456905)) (lf 63225475784723) (lf 1777753) (lf 3326251)) (node (node (lf 32437539397651) (lf 15704342629) (lf 32437539397651) (lf 32437539397651)) (lf 33539064504349) (lf 6510338079) (lf 3490145)) (node (lf 1843353) (lf 7047159881) (lf 68726792478797) (lf 9664118800)) (node (lf 102816082649227) (lf 53331750395921) (lf 68727329366109) (lf 128653464518686))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678277678) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695816810658) (lf 123709085573325) (lf 14020102025498824769596)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3522863)) (node (node (lf 32437673615379) (lf 1876082) (lf 32437673615379) (lf 32437673615379)) (lf 68723570745373) (lf 6376054815) (lf 3408231)) (node (lf 352291) (lf 15638077641) (lf 110016824881924623227781164) (lf 119856431841296))) (node (node (node (lf 4765048839) (lf 835619) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 50033618231379) (lf 3162371)) (node (node (lf 1220629) (lf 15705071722) (lf 1220629) (lf 1220629)) (lf 12685058227) (lf 121510733373595) (lf 3440955)) (node (lf 120407194820747) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 1876141) (lf 129207314784459) (lf 62129722695729) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 26941189365777) (lf 5973385299) (lf 3424531)) (node (node (lf 30238650327059) (lf 138552290541646) (lf 30238650327059) (lf 30238650327059)) (lf 31339772813337) (lf 68725987057741) (lf 3342663)) (node (lf 10478164998020038557708) (lf 1679555) (lf 1612345848116297766) (lf 3178869)) (node (lf 3288670247) (lf 7315496973) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 3154370577) (lf 827446) (lf 3154370577) (lf 3154370577)) (lf 16174686381) (lf 9003002018649834406036) (lf 3522847)) (node (node (lf 48932092846103) (lf 14630666330) (lf 48932092846103) (lf 48932092846103)) (lf 1414162721943142426) (lf 139103322218701) (lf 3391835)) (node (lf 1302681) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 3408255)) (node (lf 32438747504683) (lf 114363102478534) (lf 2007225) (lf 10603642910)))) (node (node (node (node (lf 1597575) (lf 12483584058) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 132505178595529) (lf 139104664527037)) (node (node (lf 82814444134824463330082835) (lf 13825065027) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102266662445218) (lf 15101272265) (lf 3408183)) (node (node (lf 50031738740763) (lf 16107044966) (lf 50031738740763) (lf 50031738740763)) (lf 12685107373) (lf 106390194929471084095537232) (lf 3539303)) (node (lf 1400995) (lf 8560262142083443769480) (lf 139104127639757) (lf 128652524994576))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 63228026216531) (lf 3293443)) (node (node (lf 10182981059645284720658) (lf 1597554) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622741) (lf 120960977551514) (lf 3244349)) (node (lf 6862900449933387776138) (lf 1515697) (lf 827491) (lf 3375473)) (node (lf 30239724216359) (lf 129207314768011) (lf 13577312604388730732592) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 11677777966) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 7852466261) (lf 3326229)) (node (node (lf 47830836371463) (lf 1876054) (lf 47830836371463) (lf 47830836371463)) (lf 1515701) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 12684861589) (lf 1876169) (lf 62129454243913) (lf 3252619)) (node (lf 7046832169) (lf 13758980237) (lf 1666395641519685682) (lf 119857237147676))) (node (node (node (lf 5301854219) (lf 16107044918) (lf 5301854219) (lf 5301854219)) (lf 132503030800529) (lf 52232641470487) (lf 3260709)) (node (node (lf 12416393365) (lf 15033221216) (lf 12416393365) (lf 12416393365)) (lf 102816351084699) (lf 139103053652125) (lf 3539291)) (node (lf 1843359) (lf 109964519030918) (lf 129758144512170) (lf 3539327)) (node (lf 58827026554891) (lf 1712209) (lf 134155989614776) (lf 113260301500446)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 132506252353741) (lf 139104597409980)) (node (node (lf 14161191059) (lf 14630469699) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 1794139) (lf 3522871)) (node (node (lf 87421711769739) (lf 15704408170) (lf 87421711769739) (lf 87421711769739)) (lf 139100906021037) (lf 12987084341976450662480) (lf 3309929)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 139104127393965) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 16912449571) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154468903) (lf 102157552558725185994768402) (lf 3449251)) (node (node (lf 954848893111279762) (lf 119860592590926) (lf 954848893111279762) (lf 954848893111279762)) (lf 9002857885867424759956) (lf 53332555817045) (lf 3178821)) (node (lf 8043618171440365453450) (lf 680003) (lf 1876195) (lf 3506545)) (node (lf 56628003266567) (lf 1679437) (lf 132507057856689) (lf 131951596797976))) (node (node (node (lf 918828891648401546) (lf 138550143057966) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524526737) (lf 14832804051) (lf 3391773)) (node (node (lf 87421443301523) (lf 933974) (lf 87421443301523) (lf 87421443301523)) (lf 1515673) (lf 123709890977949) (lf 3359063)) (node (lf 2080595991) (lf 1026937276964864194) (lf 16175145129) (lf 3375485)) (node (lf 11342766217) (lf 15906480269) (lf 13724904574675183108148) (lf 10469818396))) (node (node (node (lf 9961593105863934033926) (lf 13087752250) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 32439284441139) (lf 12617996333166656897046) (lf 3162411)) (node (node (lf 17044376608779) (lf 138553498501216) (lf 17044376608779) (lf 17044376608779)) (lf 103366643761306) (lf 6510338139) (lf 3375457)) (node (lf 1843357) (lf 7047028807) (lf 68727060930667) (lf 9663963152)) (node (lf 102816082665643) (lf 53331750412305) (lf 70926889558077) (lf 10604027934)))) (node (node (node (node (lf 188423) (lf 14631067738) (lf 188423) (lf 188423)) (lf 11879686315) (lf 132506252353681) (lf 25636634718)) (node (node (lf 12013756563) (lf 1597541) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 12765570287955625000986) (lf 3309881)) (node (node (lf 120409073885339) (lf 16912449650) (lf 120409073885339) (lf 120409073885339)) (lf 12684992669) (lf 15101272273) (lf 3441003)) (node (lf 1417385) (lf 99740291179273090748661770) (lf 9298240007367613317292) (lf 95667712540696))) (node (node (node (lf 221195) (lf 11677491246) (lf 221195) (lf 221195)) (lf 11812593834) (lf 981901281160872082) (lf 3383707)) (node (node (lf 30238650343447) (lf 13825261646) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828630) (lf 51133398229021) (lf 3293509)) (node (lf 51131384569869) (lf 1728707) (lf 57731273482311) (lf 3424627)) (node (lf 95668787273890) (lf 6241787981) (lf 132506990739632) (lf 10469269532))) (node (node (node (lf 5301739531) (lf 13825065014) (lf 5301739531) (lf 5301739531)) (lf 11879702673) (lf 16443449557) (lf 3408159)) (node (node (lf 86871620378758) (lf 15369715802) (lf 86871620378758) (lf 86871620378758)) (lf 32439015923739) (lf 121510733389981) (lf 3490135)) (node (lf 10671595673) (lf 47834057990151) (lf 59930564976683) (lf 3506557)) (node (lf 15637815465) (lf 5436465223) (lf 16443416757) (lf 138548935098396))) (node (node (node (lf 14027202705) (lf 123157785346106) (lf 14027202705) (lf 14027202705)) (lf 32439284424723) (lf 53332287348821) (lf 3522861)) (node (node (lf 50029725442067) (lf 15705350250) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860085) (lf 6376087639) (lf 3514795)) (node (lf 1843345) (lf 14027399367) (lf 68726792478765) (lf 102264245534736)) (node (lf 129205167055019) (lf 62127843418129) (lf 68727329366077) (lf 131951999451166))))) (node (node (node (node (node (lf 1138823) (lf 442403) (lf 1138823) (lf 1138823)) (lf 8633859947400709554314) (lf 132505178595533) (lf 14020102025498287898684)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 12691792317210304249880) (lf 3162419)) (node (node (lf 50029859659795) (lf 16912449637) (lf 50029859659795) (lf 50029859659795)) (lf 11658617006051033448476) (lf 6375989279) (lf 3424615)) (node (lf 417827) (lf 14027399305) (lf 139104396091627) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 1335398) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 63227757764691) (lf 3187075)) (node (node (lf 15944596496403) (lf 16107044931) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 120410684874907) (lf 3473723)) (node (lf 120409073901723) (lf 12685090993) (lf 106994141370980030466244642) (lf 3309933)) (node (lf 1876149) (lf 129207314800843) (lf 70926084153393) (lf 10201251864))) (node (node (node (lf 5033517067) (lf 123156980039726) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 6241820755) (lf 3522835)) (node (node (lf 47830836371475) (lf 14630469718) (lf 47830836371475) (lf 47830836371475)) (lf 31339772715033) (lf 53332555702301) (lf 3162443)) (node (lf 12684861595) (lf 1745091) (lf 1612345848116068390) (lf 3277173)) (node (lf 3825541159) (lf 14027432139) (lf 63228563054643) (lf 13087506460))) (node (node (node (lf 5301854225) (lf 1876022) (lf 5301854225) (lf 5301854225)) (lf 132503030833297) (lf 48934106587207) (lf 3178789)) (node (node (lf 48932092846101) (lf 138553095848026) (lf 48932092846101) (lf 48932092846101)) (lf 103916399648939) (lf 123709890863261) (lf 3440987)) (node (lf 15100797081) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 3441023)) (node (lf 58827026571307) (lf 13960339658) (lf 1908953) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 1597475) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 132506252353743) (lf 139104664395965)) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (lf 98968060313746) (lf 15101272217) (lf 3424567)) (node (node (lf 50031738707987) (lf 933990) (lf 50031738707987) (lf 50031738707987)) (lf 12685107357) (lf 12986944728738600517712) (lf 3178857)) (node (lf 1466531) (lf 1663051) (lf 139104127639725) (lf 131951059927056))) (node (node (node (lf 891803995751907463) (lf 16107462768) (lf 891803995751907463) (lf 891803995751907463)) (lf 1433647) (lf 50033618214931) (lf 3326211)) (node (node (lf 86321931657363) (lf 16912449603) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 990912328639266970) (lf 3309885)) (node (lf 8043492070650799079562) (lf 12617973936) (lf 860261) (lf 3408241)) (node (lf 56628540153895) (lf 8043708269824413548682) (lf 13577380161132188794928) (lf 15369175064))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 62125695672337) (lf 5973385237) (lf 3211543)) (node (node (lf 47832447049751) (lf 835670) (lf 47832447049751) (lf 47832447049751)) (lf 12416622745) (lf 123709890978005) (lf 3490127)) (node (lf 14832607389) (lf 1745101) (lf 62129454243881) (lf 3449251)) (node (lf 7046897705) (lf 14832771277) (lf 1666395090623021106) (lf 123155772080156))) (node (node (node (lf 3154370567) (lf 933942) (lf 3154370567) (lf 3154370567)) (lf 16174686353) (lf 47834326425623) (lf 3309861)) (node (node (lf 7969822186296669536392) (lf 128657893703776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3244381)) (node (lf 10537345169) (lf 1646665) (lf 129758144315562) (lf 83572547584016)) (node (lf 58827831861259) (lf 53331750412365) (lf 2072701) (lf 10603905054)))) (node (node (node (node (lf 1597587) (lf 704547) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 132506252353737) (lf 139104597278908)) (node (node (lf 10403111059) (lf 14631329882) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 51133398278171) (lf 3178809)) (node (node (lf 102815008792731) (lf 138554169589866) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 123709890961617) (lf 3342697)) (node (lf 1384611) (lf 50033081278475) (lf 9298240007368016167116) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 1360113478899417126) (lf 102158438002440724053245970) (lf 3482023)) (node (node (lf 1237015) (lf 123159127523406) (lf 1237015) (lf 1237015)) (lf 31339772796967) (lf 53332555817037) (lf 3195205)) (node (lf 1286173) (lf 811075) (lf 1908965) (lf 3539313)) (node (lf 56628540137479) (lf 5436448843) (lf 132507057660081) (lf 10201481240))) (node (node (node (lf 918828892453707914) (lf 12482723894) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849709) (lf 16443416787) (lf 3490077)) (node (node (lf 87421443301511) (lf 16912449622) (lf 87421443301511) (lf 87421443301511)) (lf 12416524441) (lf 139103053766869) (lf 3408215)) (node (lf 1288081172555055126) (lf 1630279) (lf 15638012073) (lf 3391869)) (node (lf 15637749927) (lf 1695823) (lf 13724936101521842143284) (lf 128653330300956))) (node (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 12617996333166656798742) (lf 3244331)) (node (node (lf 32437673631771) (lf 835685) (lf 32437673631771) (lf 32437673631771)) (lf 102816283967642) (lf 6510338135) (lf 3408225)) (node (lf 1253521) (lf 5973352521) (lf 62129722712141) (lf 10939924496)) (node (lf 129204361732267) (lf 62127843434513) (lf 70926889492573) (lf 15369224222)))) (node (node (node (node (lf 319495) (lf 15033172003) (lf 319495) (lf 319495)) (lf 12684992683) (lf 8265082710607389065360) (lf 8658067569)) (node (node (lf 14161240211) (lf 1876163) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 12765570287955624935450) (lf 3326265)) (node (lf 102815008776339) (lf 16980091053) (lf 123709823844560) (lf 3457387)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 1974385) (lf 10200989720))) (node (node (node (lf 352267) (lf 13087653934) (lf 352267) (lf 352267)) (lf 11812593830) (lf 116562394103954) (lf 3244303)) (node (node (lf 47830836387863) (lf 128656685744206) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501730326) (lf 68725718605853) (lf 3342661)) (node (lf 10478164980977407000588) (lf 1859779) (lf 57731273482279) (lf 3473779)) (node (lf 92370185240710) (lf 7315529805) (lf 132506990543024) (lf 10940022812))) (node (node (node (lf 2080514055) (lf 704566) (lf 2080514055) (lf 2080514055)) (lf 16174686383) (lf 14564368533) (lf 3440927)) (node (node (lf 86871553228934) (lf 14630568026) (lf 86871553228934) (lf 86871553228934)) (lf 1414163272303001642) (lf 139103053766813) (lf 3539287)) (node (lf 1302685) (lf 56630151012359) (lf 58830516477995) (lf 3539325)) (node (lf 15637749897) (lf 5302214727) (lf 1135041811574325428) (lf 10603487262))) (node (node (node (lf 936845489248239752) (lf 12483076154) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225878470707) (lf 53332287348809) (lf 3408175)) (node (node (lf 32437539397643) (lf 16107044965) (lf 32437539397643) (lf 32437539397643)) (lf 33539064438813) (lf 6376087631) (lf 3539297)) (node (lf 1008893188419813520) (lf 14564270279) (lf 68727060930605) (lf 13087408144)) (node (lf 129204361715851) (lf 62128917192777) (lf 68726792364093) (lf 10604134430))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247e3c3824d108d 0xf82490c5310b05 0xd52491c3f309f2 0xfb41f349258706) (w 0xfac1be83e6924f 0x24ae032878a9253 0x196a381c7630e05 0x1d3c340465b8ec6)) (q (w 0x102620483e6925b 0x1be2497c10d10f9 0x43444149318e9e 0x196c37a493391be) (w 0x18f43b0861c926b 0x1bd43b18760926f 0x24ee28a89398c3a 0x24f648684030f15))) (q (q (w 0x24fe3fe84030ee5 0x65435e86f30cdd 0x18dc38449418682 0x1fe24a2c5491287) (w 0xe9c254492b9256 0xcec19f856a928f 0x252e1ab83ea9293 0xfa24a6c3c71249)) (q (w 0x1d8c396494f878e 0xba3b0c76112a3 0x18ec3324953870e 0x1ae43a6872492ab) (w 0x9022c1c3410b06 0x6cc11b495783fa 0x256e1f683e892b3 0x257647184bb0fb1)))) (q (q (q (w 0x1db24afc76b0c39 0x19944b0c61d0c76 0x258e1ab83e88ccb 0x231a4b2c4030a29) (w 0x23624b3c4f509ee 0x259e4b388c909fa 0x8f2343c7510d0d 0x88c30a496984ae)) (q (w 0x161c2dd496b843e 0x25be187888a92db 0x25ba4b8c2cb0351 0xc5c179496f8642) (w 0x224c40c801892e7 0x25de190880092eb 0x1b324bcc6fd0df5 0x1bf436746cd8e66))) (q (q (w 0x25ee31a868e8d9f 0x1fc24bec9350a25 0x1d8c371497f89fa 0x1aa24c0c6f50dc7) (w 0x1d6435149838c72 0x1baa4c3c65d130b 0x207400c49839306 0x22c400c481d912e)) (q (w 0x226c00c4989906e 0x203400c498b9042 0x102c1aa480d90ea 0x1d9c30e498d89a2) (w 0x25864b086948ecf 0x139627284e106a9 0x12b24b8c2d112e1 0x1f924c7c4db0742))))) (q (q (q (q (w 0x18dc341499184fe 0x13e428188c88d07 0x4cc00781309327 0x4ce20283548263) (w 0x2656400850511ad 0x265e3f685051165 0x266600980170259 0x265c28385030fdd)) (q (w 0xcec19e84a8932f 0x26763b1868a9337 0xafc4cfc6390d25 0x14ec30949a18cc6) (w 0x1d3c36c49a38a72 0x269e23b865f134b 0x197a36ac7630da9 0x267c16049a992f6))) (q (q (w 0x624cfc27f0cc6 0x1a12404c85b1012 0x136c1aa46858c76 0x26b636a86f49357) (w 0x1d643ab49af88ee 0x18e631c86629363 0x65434c87530cd1 0xc2c12c81a88cc7)) (q (w 0x21e446688191086 0x94c0d44699844a 0x233440c81a89367 0x26de35a8340936b) (w 0x26e60c6818f05e1 0x26ee29c853b0c29 0x6a24b8c9b912e2 0x19c241bc909106e)))) (q (q (q (w 0x12aa318c1950c62 0x13dc3f946718136 0x9644d949b98a0a 0xcbc10e82f09367) (w 0xc4417949bd861a 0x2706093815a937f 0x270e43e84f710f1 0xcba4e2c1fd0add)) (q (w 0x261434649c784be 0x272e16082e11393 0x1b924e6c4f70a25 0x274636b89cf8eb2) (w 0x274e42a825f1235 0x1a3a4eac42d0fe1 0x187c3da492d925a 0x141442149d78f72))) (q (q (w 0xce41b649d98fc6 0x1fdc28288cc86db 0x25fe4bf87ee93b7 0x25fc2828501118d) (w 0x27761d484a892ff 0x277e3f585051125 0x624f0c42d11bd 0x62402c805107e)) (q (w 0x1fba40ac88f102a 0x26e64dc88c909f6 0x1ffc4f1c5230ff5 0x279e29188ee93cb) (w 0x27a63e780f911b1 0x1f524f5c1fb0479 0x27b644187f901ee 0x17023b5c6fd0ed5)))))) (q (q (q (q (q (w 0x1cc24f7c3830712 0x12fc46c47318c6e 0x15ba4f8c7cf11ea 0x16722b7c21f0452) (w 0x10824f9c53907a2 0x1c624fac34b069e 0xbcc43e49f78ec6 0x12c24fcc27304fe)) (q (w 0xa3a4fdc38f0846 0x27f617882f5013a 0x1a944ffc74f0e79 0x25464a887189403) (w 0x15cc2ba85bd11e1 0x1ce63b187389407 0x237a3b1c5730b79 0x1d52502c8610366))) (q (q (w 0x1a32503c56113ee 0x282e39d8a098eb2 0x13ca506c27305e1 0xd1c4cd84b10232) (w 0x283e19d833d068a 0xbca508c5390b35 0x16f2509c2a30556 0x6cc469884304be)) (q (w 0x181c15d85730aea 0x18f431987550d1a 0x132417086a10d46 0x270c3e5830304fe) (w 0x186c07881270232 0x285646489b912ce 0x181c15e899d0ea9 0x27f44e1830304fe)))) (q (q (q (w 0x267630d85730446 0x21e44fec1f50479 0x181c12683031086 0x186c39687550b5e) (w 0x9fc1798878942f 0x18f434582bd04e6 0x234c2018575142e 0x1f2c264899d0b7a)) (q (w 0xcb4194815f0f06 0x28540ad80b702d2 0x235c468885f136a 0x233c46a88c91032) (w 0xb344dc85e90586 0x8fc423499d85a6 0x252a50ac1ab0366 0x15842a48a17871e))) (q (q (w 0x18cc31b871b0e12 0x285415f868d0d22 0x148c061832d1406 0x23b447988b70f56) (w 0x13dc47a88ef10c6 0x17a416182d5133a 0x11ac2a4499d9326 0x18dc39d87090b9e)) (q (w 0x11ae34686910c66 0xbcc17b821f040d 0x28663a886248e13 0x286e0ca80050cce) (w 0x1cea0f6c1e703da 0x282c1604a1d8eb2 0x1d643824a0b8b96 0x11c42e785490e76))))) (q (q (q (q (w 0x11ac160446d88da 0x11c61c7856088d7 0x189631386250009 0x36a313c37d06d9) (w 0x81a50fc007001e 0xcbc43c82f5043a 0x288640c82f90606 0x81c186821d065d)) (q (w 0x2641474a238416 0xbd417b82a5144b 0x26143824a279032 0x148c13f854505be) (w 0x234c2de854b11aa 0x1d5430385730aea 0x9fc46a4a298c36 0x90c11b4a2b8582))) (q (q (w 0x18d45148681145b 0x28ac345868f0c7a 0x288c51389c303d6 0x8bc51088cf0366) (w 0x235c26488d1133a 0x2dc464815f0f96 0x56c0b28a1f10be 0x6fa31ac9b91032)) (q (w 0x16f411f802903ae 0x15cc2ba88d304be 0x94c104468f9032 0x6ac510c23f0482) (w 0x1d5431e868b1456 0x270c181868f0c0e 0x1f2c26488d10c36 0x2dc46488d702be)))) (q (q (q (w 0x56c0b28a1f10be 0x18d442189b91032 0x18f438c85628d17 0x16bc46a872d0a46) (w 0xbd446981e30806 0x186c121832b04be 0xe3c38c8564944f 0x26c3aa84b10c7a)) (q (w 0xbe400c8a2f8c0e 0x8f4197802903c6 0x186c3478a27047e 0x210c34588cf1032) (w 0x287c0b487830c6a 0x594468899d02b6 0x57c3e584c9141e 0x232446b89671372))) (q (q (w 0x28a433f8a2c8c6b 0x1a84351863d0c66 0x1a2e0f581b305c6 0x181c347c9b10e5d) (w 0x234c2ba84030b5e 0x289e30d824304be 0x8f4197821f0411 0x1a2c4218a271453)) (q (w 0x234446781690f06 0x49407888190992 0x1f2c46b8303024e 0x49c4e1885f02be) (w 0x26e44ce88c90c6a 0x287c0ad463592ce 0x28ba513c04b0d17 0xa40eb898b1406))))))) (q (q (q (q (q (q (w 0x49c185815b0352 0x78c10f8a270412 0x186c11f823d065e 0x23ac41089b912ce) (w 0xb40df4a0391de 0xe3c2b281e30482 0x16bc1f683e707d2 0x18f431987190e5e)) (q (w 0x15d430387550eae 0x90c12c825f11e2 0x23bc410861b1406 0x12aa38cc993116e) (w 0xe844fa84f3087e 0x262c01583eb07d2 0xbcc0ad8a270512 0x97c4d9812705ea))) (q (q (w 0xc0c197887d02d2 0x1f3c47a88eb05f2 0x283c410816502be 0x28b601583e89407) (w 0xa2421f898b13ea 0xc2c179815b0956 0x5945138209024e 0x17443014a279042)) (q (w 0x9cc31982b50eae 0x16bc05a89cb0e5e 0xcac1f689f510fa 0xfa406180f1024e) (w 0xa4016886302b6 0x26e40af861b0012 0x1eac4c988b712ce 0x23ac41089b30486)))) (q (q (q (w 0x13dc12f88f104ba 0x19c40ad472f8356 0x49434546718242 0x26cc1298a26945f) (w 0x5a411f824104be 0x262c475815b0052 0x19c44108165145e 0x15d439782409463)) (q (w 0x26cc12988f1144e 0x5a447788eb04be 0x1c6425986711316 0x264c45b8165145e) (w 0x26e427b882112ce 0x12cc51881271452 0x23d44ce8a030e32 0x283c4108165145e))) (q (q (w 0x264c31a84f7116e 0x23b238cc9671372 0xb02397c8630366 0x26ce13f82df1392) (w 0x30c4768a1511e6 0x8da501c1eb09ee 0xb7c0d986a70d06 0xc0c0f5827f11da)) (q (w 0xcac17a4a1589ee 0x28544794a27824e 0x90c4318a2710fa 0x26e427b815f0f9e) (w 0x28940ad4a1592ce 0x21f409382f70616 0xcbc17c88631406 0x1c644238a23142a))))) (q (q (q (q (w 0x23bc0b287ab145e 0x18d427b882111ea 0x18d64dc8967133a 0x189e1f5862707cd) (w 0x19fa38cc21d0411 0x9c11f499d8eb2 0x280e22a84f2804f 0x285646781b31085)) (q (w 0x28840c5818d0481 0x6f60c581bc9443 0x67c1358325065d 0x49c2554a25833a) (w 0x6cc12087e2944f 0x10341aa4a298356 0x28ce13f82e49463 0x15aa31dc63b0d55))) (q (q (w 0xe9c46686ab8a52 0xc0c30385731166 0x13dc27c861b0992 0x283c0af87cb11ae) (w 0x259c4dc84f70c6a 0x1a8431e8755031a 0x1a860af87ca8c7b 0xb7c46b8a358606)) (q (w 0x26e427b827f0c7a 0xf4c355463d83c6 0x284179814f09e6 0x12c42568455087e) (w 0x22cc43c83a7024e 0x18d44b388cd1126 0x53e4dc84f709f2 0x53a355c0b702b5)))) (q (q (q (w 0x27ca0a7c18d0c7a 0x217a31ec23f04be 0x13dc46a84f7029e 0xe9c2948570829f) (w 0x28de0d9854893e7 0x233440c89f31165 0x53c27b84f90c6a 0x14a20a7c9b9141e)) (q (w 0x259a4f9c1910a6a 0xbdc43e414f829e 0x15c2507c27304fe 0x22da51cc04b009a) (w 0x80a51dc3a71326 0xfaa31ec2230c7a 0x18f42b54a3d874e 0xf9c01685290ae2))) (q (q (w 0x264c45b83a707d6 0x23ac410889b0c6a 0x4944c5814f12ce 0x259c0a781270242) (w 0x26c21f463d9372 0x226c25884ad08aa 0x26e40ad8967029e 0x53c4b38a3b0c7a)) (q (w 0x13dc459414f8c6a 0x259c1d38635916e 0x161c2b6463d9326 0x9fc4df887a9477) (w 0x17443094a3f84e6 0x290e016823e9483 0x291630c846109dd 0xbc2523c1fd0479)))))) (q (q (q (q (q (w 0x291430a4a498622 0x174417c8616948b 0x29362c386129497 0x217a527c09b02b5) (w 0x80a528c86309ee 0x28bc09380191486 0x58c03e84ad0ce2 0x16341aa842109ae)) (q (w 0x63429c858f0b0e 0xdf419c85710ad6 0x26aa517c3eb07ce 0x27cc51749ab89ae) (w 0x18f40a783eb0672 0x264c31a463d92ce 0x18f64dc863d0c6b 0xac4ba84f71315))) (q (q (w 0x28be15486169327 0x290239dc99d0e75 0x1e1a520c5c90ae6 0x12aa529c7f300ca) (w 0x1ccc38f4a558252 0x159c52cc6a714af 0x21f40f58a3314b7 0xacc3094a5d91e6)) (q (w 0x89c11e4a5f8c32 0x89411e4a618446 0x298430c8a63843e 0x29960e8823c94c3) (w 0x9040e88029037d 0x12c1204a67847a 0x6cc4238a699442 0xc6c30b4a6b8356)))) (q (q (q (w 0x29be13f82e094db 0x7ac2b28a5905c5 0x29ce3ac871a94e3 0x148c46a4a758d1a) (w 0x18cc382854914ef 0x6cc0f582e50d46 0x9fc53488cf1086 0x49c4ba89c3005a)) (q (w 0x19c425680f1024a 0x18f446883571372 0x259c31a83eb11aa 0xb8c52c856294f3) (w 0x29e442f4a7b83d6 0x259c0a788cd1356 0xfac1f3837d0672 0x148c53d4a798c6a))) (q (q (w 0x15cc53488ed108e 0x185c309802d05f2 0x49c22b80191386 0x12b421f80f1024a) (w 0x26ac47984a90ce2 0x13dc41088eb11de 0xf9c19c837d14f2 0x26e431e814f07d6)) (q (w 0x294253cc63512ce 0x29e41c7852314ba 0x29a442380f111da 0x56c093863d11de) (w 0xb447989671372 0x26e433880191326 0x259c31a83a91042 0x185a52eca790676))))) (q (q (q (q (w 0x10fc22b8a7b8622 0x29f633881270956 0x1a9c16f827f10c5 0x7ac2b2871f0c6e) (w 0x16642db823d108e 0xbe42b982290412 0xe3c0a786170c26 0x259c53c83a90742)) (q (w 0x18f447788eb1042 0x270c31a8a5d07d2 0x29fe22b843e94bb 0x29ac291846d1415) (w 0x12ac43188ed04fe 0x270c52e85d114fe 0x53c33888f314fa 0x259c53c833b1372))) (q (q (w 0x11b631e84f711de 0x6ac0d98a21108d 0x23cc13f852308d6 0x18f447783a911da) (w 0x12940ad8863016e 0x259c4dc8a7908da 0x11ae4e184f70c6a 0x264c2cc840d07d1)) (q (w 0xbcc17a80990446 0xea41d0863d0c22 0x13dc47589ab0c6a 0x12940ad814f0676) (w 0x26e44b38a7908da 0xc4430a467188d6 0x19c4235814f1417 0x264154828e8ce3)))) (q (q (q (w 0x11ac338860f05e6 0x208423684a502b6 0x259c4dc814f09ee 0x16dc2cc446b94f2) (w 0x81c30a823f08db 0xfa414781a30552 0x26400c89930052 0x18f40a782f305ea)) (q (w 0x56c46683a90742 0x29e419d8819024e 0x11ac31a89671372 0x2852338c14f0622) (w 0x208651581ab1442 0x23544c9c5230acd 0x29dc4674a15919e 0x18cc38d8a1494bb))) (q (q (w 0x299c42146338d1a 0xe3c31981e303d6 0x19c44e1863d11a2 0x20842358a791032) (w 0x2dc33889c30c7a 0x259c31a83a910be 0x297a319c46b14f2 0x6ec1f481a908da)) (q (w 0x29a4530823d005a 0x23440f181eb1086 0x2852410c819119a 0xb8c35386370e3e) (w 0x48400c882105f2 0xe8419d83a91032 0x3c44b384a50c6a 0x270c4dc863302b6)))))))) (q (q (q (q (q (q (q (w 0x18f423588d10ce2 0x28560a78a79071e 0x1a9c5288a3311a9 0x15cc2b2871f0c6e) (w 0x644108a150c32 0x56c0788121094a 0x206433889c30c66 0xe841d4846b11a2)) (q (w 0x18d453c833b071e 0x26e431e814f12ce 0x1cf43a7871c829f 0x18ec16f446b8ace) (w 0x18d64ce871a8c67 0x18de19d833d0961 0x1ad431ec7510da1 0x1b1e3a886c68ce3))) (q (q (w 0x1b461a0839b0d6a 0x147a38dc4cf1319 0xe9c258471f881e 0xf9c28d84ac8e7b) (w 0xbdc0c687089033 0x208612185ae8e13 0x181a4b3c1ab057d 0xa40ad498d8aea)) (q (w 0x26e62ba85ae933b 0xd52383c74f0e0d 0x12c11e49c389a2 0x24b64968236942b) (w 0xd52519c48d06a9 0x28243724a5186fe 0x270e26789c29413 0x1b2a533c27305ed)))) (q (q (q (w 0x1582351c6a30eb2 0x281c30346cb9482 0x295c2b24a078c36 0x29ae1bf83e89483) (w 0xfaa099c40b0265 0x1e6c00c4a778672 0xcec53b479b8f46 0x29de39685ae8f47)) (q (w 0xd040028a190d69 0x9d413e8a1a8d6b 0x65e0cb80189433 0xbd220bc41706a9) (w 0x11743094a79861a 0x231c08187ca94fb 0x24b649682c09503 0x2a0e42184fd1089))) (q (q (w 0xf8a39ac6fd0e69 0x134c30b4a85874e 0x2a26032877a950f 0xf242554a8b9072) (w 0x2fc0ab4a8d8962 0x1d6432e4a8f8a0a 0x2a4e49c85109523 0x126c54ac9cf0ec9)) (q (w 0x188425c8a978c3a 0x282415e4a9989ea 0x2a6e216827f093a 0xe5e1c883970d69) (w 0x2a3c54ec98705c5 0x1341d84a9f81ee 0x166a550c4ab0952 0x49c179459b87a6))))) (q (q (q (q (w 0x2a9613585bc9547 0x55a553c5750ac1 0x2a443724aa9821a 0x43424f8aa90dcb) (w 0x10bc21286b49523 0x28ce2448a32884b 0x127a20ac415082d 0x166a20bc39501f2)) (q (w 0x166e2e085bb044e 0x2aae15482b305e1 0x269a556c0f702ad 0x2abe54780bf0902) (w 0x2ac621382771281 0x902559c4b9093d 0xe3c1f34a6594ca 0x18bc35886c8956b))) (q (q (w 0x15aa55bc005073a 0x1cd437d4ab98b1a 0x15341ff85a88e6b 0x25864b082bc9577) (w 0xaf255ec66502ad 0x2afe0ab89a99352 0x1b6636c89310a21 0x55a498c3f30b51)) (q (w 0x1b724d3c0cf134e 0x2aa23b5c61d0ed6 0x1d9430e4ac18cca 0x2b162648a929587) (w 0x12ec42a83170f81 0x12e45494ac78972 0x1d5c3ac87649593 0x1afe35f83408eaf)))) (q (q (q (w 0x1b723b2c40f07cd 0x1d5c30346dd8dfa 0x5b43f147578c3a 0x2b360b3879c9597) (w 0x2b3e3bc80670fc5 0x59e420817902ce 0xb940bcc63b0ed9 0x1acc34a4ad18c3a)) (q (w 0xd5c1f683e28d2b 0x2b5618182e095a7 0xcba56bc3e71081 0x1d743034ad98586) (w 0x1de237dc6fb0dfa 0xcba56dc3f502c6 0x33c0ab4add84d6 0xf4c1e8851e95bf))) (q (q (w 0x1d863b0861c95c3 0x1be637c89a508e9 0xf9a35cc6b90681 0xfb455a4ae38756) (w 0x4cc1d183e695cb 0x2ba608682e495cf 0x127a573cae706a9 0x1af41a04aeb821a)) (q (w 0x160e10b85828d7b 0xf9a3b4c7690c39 0x1542576c3a3080e 0x2bbe2a185490392) (w 0xd02578caed06a9 0x1bf437546718ce2 0x2bce09584b08dd7 0xaf20bcc1790c39)))))) (q (q (q (q (q (w 0x13c1d74af5819e 0xb8257bc56d0ad6 0x13843094af982f2 0x24e649c851289c3) (w 0x127257dc2f9065d 0x251a54ac61d152a 0x10841f44afd899e 0xbca580c02b15ff)) (q (w 0x2c1608b8b03861e 0xf82583c54b0b79 0xd6c4914b0986b6 0x19c0be87789617) (w 0x27ce19f89f2961b 0x10f20e0c18b0381 0x14ec2ef443d867a 0xdae19c836a8bbf))) (q (q (w 0x80a147c18f051d 0x6341024203831a 0x8260c68208840b 0xeba103c18d040d) (w 0xcf421f43af8676 0x110619e8440887f 0xa420dfc18b037d 0x63c1464291831e)) (q (w 0xa2e0c7828a851b 0xeca105c18d0415 0x14e42cc43b38676 0xec619d83b08b33) (w 0x15624a6c33b1299 0x14e42ce45598a6e 0x165e29c85968b3b 0x14a253fc33d14fd)))) (q (q (q (w 0x63438c45298322 0x7ce0c281f28e33 0xe7a1b3c33106cd 0xccc1ce439f8666) (w 0xe6e199839a873b 0x175a2a8c52f0aa1 0x14cc2ea45d78a66 0xa1e0c382868bab)) (q (w 0x1612142c1870509 0x14c42c045858a62 0x10e619a84388b03 0x10da21ac3350869) (w 0x6140f84437866a 0x6e60c181b883e3 0xd8a1b2c33106c9 0x62429243638662))) (q (q (w 0x149e0c485268a4b 0x2aa2236c53908d9 0x13d45594aa98a02 0x254e1b489529567) (w 0x288a4b2c62312c9 0xccc55b4a23831a 0x7b60c281ec956f 0x2b221cbc333072d)) (q (w 0x13ec5574ac989ea 0x109619a8424955f 0x12558c3351561 0x18bc002462d8c5a) (w 0x18a631480048c5f 0x232002c62b0009 0x191c046462b8c8a 0x19163338194811b))))) (q (q (q (q (w 0x652323c6690329 0x19b40ca46678cd6 0x65633781948cd3 0xd0210dc67d0435) (w 0x1aec1a0466b8d6e 0x18763b6861c8683 0x18aa32ac7590ca9 0x1ccc320462b8e9e)) (q (w 0x194637e86508c83 0x190a32bc6fd0cad 0x1acc32c46438d66 0x236359808c8cb3) (w 0x1b0210dc6b30435 0x1d4433a466d8ea2 0x18a63a986288cdf 0x19aa323c7530c8d))) (q (q (w 0x1d34389466b8ea6 0x163a680048ceb 0x1ae2333c74d0ccd 0x1cac334467d8e9a) (w 0xd0639583408cd3 0x1af2316c6f30c59 0x1ac432646b38de6 0x19ee358867a8c9b)) (q (w 0x18ba34fc6b10d3d 0x62c00c462f8d62 0x66e0cd80188317 0x620c8c1910031) (w 0x63400c41818302 0x63e0c78018831b 0x620ccc1990031 0x1f8400c46b19046)))) (q (q (q (w 0x1ae641380188d6f 0x6235dc8330031 0x1efc00c46bd905e 0x1bce41580188d83) (w 0x6a200cc7770031 0x440d4400b8016 0x5600a81a88023 0x14920d4c8110351)) (q (w 0xcdc2934525866e 0x149629685248a4f 0x14a2293c52d0a4d 0xcfc0c84529867e) (w 0x60640781808323 0x6a2358c89d0d61 0xf4423641a9913e 0x1ade3f586b688db))) (q (q (w 0x1aea35cc8a30d71 0x22a435e46bb915a 0x1b063e386c08d7b 0x62379c8a50de5) (w 0xc444b840198efe 0x1c4e2828ade8dfb 0x2b22395c5011521 0x13f454d47338c42)) (q (w 0x1d3e0c38ab08e9b 0x2694250815508f1 0x1d465618767139e 0x2b523a9c3951611) (w 0x2c0c747598206 0x273c561476d8022 0x1dfe1ca8a968eef 0x1c223dfc04b040d))))))) (q (q (q (q (q (q (w 0x16ba3e3c00f013e 0x5b456747e18ec2 0x208e0be8ace9023 0xf9a344c62d0d11) (w 0x1a5415e48278742 0x20be07c87129057 0x2842419c9d10941 0x227e2dd85c1044e)) (q (w 0x21445538a570ed1 0x8a42cc4971909e 0x1d842d44a918c2e 0x2a5e1e483e68ec3) (w 0x201254dc62f0da5 0x2ac600880150016 0x1f04564c0f9151d 0x2b3e0bd81750f3a))) (q (q (w 0x18623bbc777093d 0xb0c57d4ad58622 0x1f862ba87e095bf 0x2a3a57dc0470735) (w 0x10cc1cb46658cca 0x2c2627f849d093e 0x273c24e80f91595 0x12cc421842d1586)) (q (w 0x133c42284e30f82 0x214c41f884b06aa 0x212c1aa84cf1506 0x1bac3854a83907e) (w 0xe541ad85430936 0xb341698ab0961f 0x2c4e2f68b119096 0x3e454786e50939)))) (q (q (q (w 0x5b40bd87e30f3a 0x1c1b683e8962b 0x171424e4b178766 0x208258cc6050eb2) (w 0x15cc2b548218ae6 0x2c7622b86169637 0x167255fc27f157d 0x15ac2b88b1f8446)) (q (w 0x5b456787e29643 0x2c8e0618474959f 0x1722592c6b30e29 0x5b44114b27943a) (w 0x160435987269047 0x1c9e20e88108b03 0x11cc2b08a570db5 0x10b41ca835b0a46))) (q (q (w 0x2ca609384ac9023 0xf9a4a5c94b08e5 0x208c4204b2b894e 0x2cbe0b689d8965b) (w 0x2012598c3bb156d 0xd92092c1250242 0x184a1b2c62f0d8a 0x2a462ec88059522)) (q (w 0x210c30e8955159d 0x3c42554b33908a 0x2cde2ec8612966b 0xf84211838f0951) (w 0x257c4d286cf08f2 0x59c3ce80c30ece 0x147c1f6884106b6 0x210c41c884d0912))))) (q (q (q (q (w 0x2ce61d38b2082cf 0x12b43f180f10e25 0x148c4b8838f02da 0x18744aa8b39109e) (w 0xbac1014b3b8bde 0xe9c25685711472 0x185c30982290b32 0x1c7c59d88550bb2)) (q (w 0x213441c884302ce 0x2a0c4298b330a52 0x20fc42583550912 0x2a0e2c585bc82cf) (w 0x2c6625f81031631 0x59a599c27f12c1 0x12fc24e4167965e 0x9cc1794b2f81f2))) (q (q (w 0x27fc3734b3b81e2 0x2cfe2a585ba967b 0x10da558c84b1561 0x2b1c30c44378ce2) (w 0xf6428646718966 0x273c4bc84730936 0x1d9c561895f134a 0xd9e010836687b3)) (q (w 0x1ad2286c3210c31 0x10b41ec4ac780e2 0x13ac276835487b3 0x13b6318872889d7) (w 0x2c22394c45b14f9 0x1f8c07c8abd003a 0x1de40b781630f82 0x200c424851307ea)))) (q (q (q (w 0x16fc1c285bc82df 0xd9e1b383e094fb 0x11da584c26f0b81 0x18921aec35d003a) (w 0x1b43174b41807a 0x2d0e1f883ef0d7e 0x2d161de83b907c1 0xf84020801d0c5d)) (q (w 0x2d2608c84aa968f 0x1bbe33e86ef0999 0x10d25a5c3f31275 0x2d362e585c90116) (w 0x2d3e2c483a50ad5 0xe7e1f08041073d 0x16a42d883c30b05 0xf0c1dc85608b07))) (q (q (w 0x19d633a872496a3 0x14425a9c31105e9 0x2cfc2a146f98df2 0x2d562648510967f) (w 0xbd45abc2a5051d 0x55a5adc2f716b3 0xe244b6497d92fa 0x27c21f4b5d8706)) (q (w 0x208c4234b5f895a 0x2d861ad84729047 0x1efa3e3c0a10f8d 0xbd25b1c2f3043a) (w 0x17325b2c30d03f2 0xe3c2564b678846 0x2dae1d884ac96d3 0x2a8421f800f013e)))))) (q (q (q (q (q (w 0x161c4f98af696db 0x2dbe264851295ef 0x11cc3e084231691 0x1d9c54989a50992) (w 0x5943ce4b4986b6 0x1f8c4268b490902 0x1e725a4c84710aa 0x25e4240851315b6)) (q (w 0x2b6e3f1895f1526 0x137626e84d906a9 0x15ac2b883d3163d 0x2d242598ada963f) (w 0x19dc0f94adb908e 0x2b6c42146778cce 0x2ac42a98aa495b7 0x176c1d2821f06aa))) (q (q (w 0x18642b5856d0bb2 0x212c41f8587149a 0xe7c36389b69693 0x11fc1ad83b916e3) (w 0x210c22583f31616 0x21441f985130a2a 0x257c36689791692 0x212442689f30ed2)) (q (w 0x2d262ad8845107a 0xfcc428855312d9 0x257c4bc851307da 0x2b6c5a484b31356) (w 0x2114423884b107e 0x2d262fd856095b7 0x2dce1fa81690ef1 0x108c1c78b490b91)))) (q (q (q (w 0x1f0408c84ab095a 0x2dcc2894b498992 0x29cc4bc8b4916e7 0x1d9c561895f13fe) (w 0x1f8c422884d0a46 0x144a5bac855109e 0x1bee26483030df6 0x2b6c4238b7510a5)) (q (w 0x108c1c786ca96eb 0x20e2365c4ab095a 0x292c2e54b7784fe 0x49c41d8b7705c2) (w 0x261453986cb01e2 0x148c3b38ac313fe 0x21144278853109a 0x2b6e56d87e316ea))) (q (q (w 0x1f8c4af897916e5 0x2b6e4238adb0966 0x2dce21880c708f1 0x11cc1f084271685) (w 0xd761ad835d16e6 0x2d0e248848b06a9 0x11e42118b350e25 0x21141ad8839019e)) (q (w 0x257c31c8767134a 0x2dd64268adb1086 0xd7423e806d158d 0xfbc1f8835b16e6) (w 0xf3c492435d87b6 0xd74421492588b6 0x214c401883d1092 0x1da43668767134a))))) (q (q (q (q (w 0x25e42598513109a 0x16242dd435d92be 0x2dd41ae8846958f 0x2d7c254435d95b6) (w 0x163c2b7861895b7 0x2ae61d28ab88adf 0x2d7e2ed83130c2d 0xbc417a809d051d)) (q (w 0x2b2e565835c96eb 0x1b4038862f0d91 0xe7e1ad8b73073e 0xd761ae8b0d1595) (w 0x2b2e322866f03e1 0x2c363b389ff0b91 0x257c37a86eb02dd 0x1e7423e847f126e))) (q (q (w 0xd7425c83d90902 0x210c423885510a6 0x2dce2a5854682df 0x18625bbc2b30bbd) (w 0x20e2191c58f0646 0x11fc35f8b470192 0xd6c23984790a16 0x200c41e8849085a)) (q (w 0x211c42184b5096e 0xd744af86dd0d9e 0x25b25bcc84d10a6 0xfcc2a388510a96) (w 0xe5c5a3802307da 0x11f404083910d7e 0x127424d847908fe 0x2124216835b07b2)))) (q (q (q (w 0x1b743678803107a 0x1d9c383895f0dd6 0x2ac2011c85306ba 0x8c42140818bb6) (w 0x211c0b7884d16f2 0xd2c1a781668047 0x30c56687e282df 0x257c36e8479019e)) (q (w 0x10b4426883906b6 0x210c011885306ba 0x1dfc21688428047 0xf661ad88428723) (w 0x213c4298b790721 0x2cfa1c8c35d0046 0x10542b0857307b2 0x2b0c4b8870714e6))) (q (q (w 0x215442685230ece 0xe54429884b107e 0x5bc1ae8023109e 0x19d42c243918722) (w 0xefc2d1821315de 0x150c2b0856706f2 0x1b3c3838a7307c2 0xf644af87671586)) (q (w 0xe442f7884d0a46 0x2124011884f072a 0x1f02011c85306ba 0xc8e25984bb0646) (w 0x2b1a1aec42d16c1 0x1dac1ae4391882a 0x19d61f685be87b3 0x12a2563c0bd02ad))))))))) (q (q (q (q (q (q (q (q (w 0xd52566c3d30796 0xc341974b3f879e 0x2c661818b1896c3 0x2ce458f834f15b5) (w 0x2dee1d383e696f3 0x1b4256bc02315ad 0x114c4a346d1808e 0x2dfe1d08ada96fb)) (q (w 0x80a5c0c3a306a9 0xe3c1f54b838446 0xe725c3ca99170b 0x15aa5c4c9b70d8e) (w 0xa5c2eb4b8b93e6 0xd525c6c5c90b9e 0x2ad424d4b8f8bb2 0x2e4e2c786149723))) (q (q (w 0x2e562308457128d 0xd52591c4811645 0xd3c5bf4a919522 0x26ac59b8354972f) (w 0x2de61d38b78966f 0x210456189cf1721 0x17b25c8c42d0046 0x2e444214b998ba2)) (q (w 0x2e6e1f689389723 0x1cd42d74b919722 0x137626e84ac973b 0x8c4208b9b16f5) (w 0x211c4298b91108a 0x119c3a38b8c973f 0x168c23e85430682 0x2cdc1b785130a22)))) (q (q (q (w 0x158442a85730aee 0x2b5c1c783a112e2 0x20f4424884b107e 0x148c42180231082) (w 0x29cc3b389ff0e0e 0x213449b86f51586 0x1d1e4288853109e 0x6542e982770b95)) (q (w 0x110c42a857b0d66 0xd5459b81af06b2 0x152c2a985450a86 0x159c2b982130b76) (w 0xf9c1c783a10ac2 0x2124425883f0e8e 0x8c4208803107a 0x27fc38385231086))) (q (q (w 0x21345618a730ece 0x144a2bdc853109e 0x24dc37a857b07da 0x20e45c88845173e) (w 0x2df22bdc853108e 0x108c4a5474788b6 0x2cac256494b928e 0x252a56bc3a7128e)) (q (w 0x2ad42b0494b874e 0x2e4633586c296fb 0x2e7e18f831b1561 0x249a5d0c34b09dd) (w 0x2e7c30b4927874e 0x2e961ab85429747 0x175635987490ba9 0x10225d3c38107c5))))) (q (q (q (q (w 0xf2c2dd44098746 0x28c62038a309753 0xd542068553113d 0x2eb604386249757) (w 0x161c5ae872906a9 0x2ebe0678aa88e53 0x227a145c2a50515 0x2aec3684bb19752)) (q (w 0x25c453987310ac6 0x21242918ac30ed2 0x21442ba8023107a 0x152c44f46d1909e) (w 0xf9c1ab83a10a86 0xd5c4ad489f87d2 0x2ece4f98b7892b7 0x21045d986d11099))) (q (q (w 0x211426284c10046 0x214c423857b0972 0x1b544a546d190aa 0xfb442385150dea) (w 0x21042bd84b315ae 0x162c101494b8046 0x46c4f9856b0ae2 0x12cc1d384ad023a)) (q (w 0x12e442284c90f82 0x8c42088470af6 0x18941bc89b68237 0x334237803f0a86) (w 0x108c25580f1157a 0x17ec2e585c90116 0xf9c1c785670ac2 0x2874383851507da)))) (q (q (q (w 0x2b0c3b386f514e6 0x21244268523126e 0x13042598803107a 0x15ec25c8845098a) (w 0x213c0118841108e 0x1b4442a811b1086 0xf45d6408b90a6 0x11a41b085cf157a)) (q (w 0x28743838aef08ce 0x21342918ac30ece 0x11fc4db86b30e2a 0x46c42788430116) (w 0x20f442486d10b3e 0x15ec26284c11006 0x22e42a8853108e 0x2d2208dc1ef0acd))) (q (q (w 0x148c5618a73143a 0x46425683a7109e 0x211425984c90f82 0x2104423857b0972) (w 0x22c3f1884d0046 0x25c2045c85510a6 0x80a368c3e7071e 0x19c42b5856d0756)) (q (w 0x1d02191c5870646 0x256c23946718dba 0x257c37a86dd0a2a 0x211c0118841126e) (w 0x21144298843085a 0x33c0ae87e29007 0x2e3429e883908f2 0x1cb436e8a1d0b06)))))) (q (q (q (q (q (w 0x214449b895f1586 0x8c420855b0646 0x10b425d87c10bde 0x212435987490116) (w 0x211c25b84b5107a 0x2e32191c84d0af6 0x213c2918ac3143a 0x1d2442689f30646)) (q (w 0x11fc24086b30f3a 0x210c21688030a16 0x212442284b7096a 0x17bc2bd8847107a) (w 0x2142191c8530116 0x150c2a585a30b76 0xfb41f4857306ae 0x29cc38385150ac2))) (q (q (w 0x24dc56187670dea 0x251c1c7884f0a46 0x15ec25988470952 0x213419180231082) (w 0xfb4595458390a6 0x29cc50e85150d96 0x148c49b8ac30dea 0x252c4214803909e)) (q (w 0x211c2c188030646 0xc8c045857b0966 0x214c42680231082 0xbac53f86168b07) (w 0x15c451c809f0406 0x251c1d3856f095a 0xc8c01188410966 0x15be2bd89f30116)))) (q (q (q (w 0x20e2401c3d106a9 0x17242e58b4d0e9e 0x184c4db85d10c7a 0x84c2b9837b0392) (w 0x159c2b085430a92 0xf9c1f4838f06ae 0x8c420883d1092 0x2b0c50e8a730a46)) (q (w 0x18f642687670e0e 0x167c06b89531521 0x2bbc09283a10356 0x119c3f184a90a92) (w 0x20e45c687130846 0x1acc3ce87150e92 0x18f4421847f0902 0x1c1c5a886cb01e2))) (q (q (w 0x1d9c31c8a73143a 0x213c291895f1586 0x2124425883f0ade 0x17bc2598847107a) (w 0xc8c0118841092a 0x112c429884d0116 0x12a2045c57b0b06 0x35e1d0898f1656)) (q (w 0x16c2092c36907d1 0xc8e20189650e6a 0x11ca2b7c42d08e9 0x29ac0b3457b885a) (w 0x126c4e8847882cf 0x18f60ba808a8b07 0xfa41ab876b0af5 0x13c654b84f08e6b))))) (q (q (q (q (w 0x4cc23d87351085 0x8c420808b02de 0x1cd6422883f1096 0x147a3a7c98305c5) (w 0x5bc099873509e2 0x8c420883f1096 0x28ca278c63d0116 0x5bc099863d904e)) (q (w 0x212c01188410116 0x1b423b5c4f1107e 0x27cc5bc884f0a46 0x212c0b78133109a) (w 0x22c0118841107e 0x2eaa368c85509e2 0x212c41f883d96f6 0x1dac28f84d10da2))) (q (q (w 0x22c0b7813309e2 0x20fc42580231082 0x134456d44f190a6 0x1cd442946d19466) (w 0x22c2168b148e6b 0x214c25988451086 0x1cd428f84e90f82 0x20fc425816f0266)) (q (w 0x13c404580231082 0x147c06b81668e6b 0x4cc278873509a6 0x22c41f884b02de) (w 0x1852011c0231082 0x161c2aa85eb173e 0x17ac5d1408b92da 0x176c30b40d78aaa)))) (q (q (q (w 0x164c1358ab1173e 0x35e06b85bb0b82 0xd545cf83d30c29 0x20fc1c485550bd6) (w 0x21320b3c45b1096 0x16ec2b988431022 0x22c42780d702ce 0x2154311885108f6)) (q (w 0x16445c7408b8c42 0x15545cf86190c2e 0x5be425883f0aa6 0x2c4455885db0bd9) (w 0x16ec2e0859304d6 0x1854132808089e3 0xcba040cb9f0b7e 0x2042c985b51622))) (q (q (w 0x2062788555173e 0x2144040808b10a5 0x22e31088550c46 0x2e7a278c0bd0e55) (w 0x214a2f5c619154a 0x213c421884d1022 0x5bc2f585730b0e 0x212c41f847b124a)) (q (w 0x188442a862310a2 0x11841aa47358116 0x5bc5cf83cf0c2a 0x20fc1c285b30aaa) (w 0x176c30a416f9096 0x2a941328b9f1562 0x1834197476b8b7a 0x164c58885ed1093))))))) (q (q (q (q (q (q (w 0x1cd40b7876b0b6e 0x188c42888410116 0x2114423862110aa 0x184a045c023165a) (w 0x182c58947358bc6 0x254e2d986129297 0x16ea4b8c63b05c5 0x29ac0b3835507a6)) (q (w 0x35c22d884b107e 0x188c428862110aa 0x10b436a8b22931f 0x143c42988390dea) (w 0x185c19087c10976 0xd54421879d0bb2 0x101c20689251686 0x20fc23d898f07da))) (q (q (w 0x188442a88451096 0x2e7a4c7c62310a2 0x5bc30b85ed05a6 0x17b42c98b10952f) (w 0xd542ec816f0ed6 0x263c0408407081a 0x188c310885110aa 0x22c011884b107e)) (q (w 0x128450b8478931f 0x197432f89cf134a 0x210c56780bf085a 0x3e40bd879d10a6) (w 0x1f04422816d0fc6 0x263c423808b02ea 0xd6c06189ae8117 0xfd442688390a1e)))) (q (q (q (w 0x210c23d8b090ef2 0x188c42884910f3a 0x35c25989ab02ce 0x188c428884b107e) (w 0x2a820b3c62110aa 0x16442c3835508a6 0xe0c492816f0ed6 0x1884428885502ce)) (q (w 0x8c425883f0c46 0x211a0b3c8410116 0x211a0b3c167165a 0x212c41f86210c7a) (w 0x35c53589aa8c7b 0x212c41f862310a2 0x134c5bf40d790aa 0x35c4238a330912))) (q (q (w 0x212c41f863d10aa 0x35e0b3808b0046 0xb8231ec4051465 0x148c13f856114b2) (w 0x213441d88531072 0xbe4188838f01e2 0x114c30b84a90956 0xd542b9884f08ba)) (q (w 0x21542038b370e52 0x211c311862110a2 0x35c1c189250c7a 0x22c011884b107e) (w 0x20442a40d782ce 0x206311862110a2 0x210406b80231046 0x211c393885082cf))))) (q (q (q (q (w 0x8c42a86210c3e 0x2db222ec1671082 0x17642f585910b0e 0x17ae0b7883f152e) (w 0x17ac3b585931295 0x211c311885102de 0x11740b380d70046 0x1d220b3cb2d0116)) (q (w 0x176454b416f8c5a 0x101c20689ab06aa 0x1884040885110aa 0x206425883f0c46) (w 0x215430f883d10a1 0x147c26984cf09a2 0x204423884b107e 0x14a451c812c88bb))) (q (q (w 0xe9c188843b095a 0x5d45488a8715fa 0x187c42a85d902da 0x102c20784cf10a2) (w 0x211c22e84050266 0x59c425883f0102 0x8e011808b01ae 0xcba040c2270c29)) (q (w 0x2e744b2408b8486 0xf3402a40d78806 0x1176081849c82cf 0x14a6014809b0315) (w 0xbda2f5c1131011 0xc0c303472783fa 0x1de60f1823c8ed7 0x4542f5479d85c6)))) (q (q (q (w 0x17ae10082f6822b 0x18ba3e0c07310b9 0x18b2411c1050212 0xd5241dc1070216) (w 0x147c271c4e709c6 0x210609384b089cf 0x211617a82a505ed 0x2022425c0670ef5)) (q (w 0x213643380150022 0x8ea427c11d05e9 0x2c426485184be 0x2156033885c909b) (w 0xbd24a5c2610479 0x2a7c3e1498f83fa 0x35606a815a935f 0x114c21e4a598242))) (q (q (w 0x29940df8240952f 0x2ade0208ab6959f 0x8fa56bc02d0481 0x27c2544afd84be) (w 0xecc1f34b13895a 0x12241c88a32962b 0x2cae130823e8723 0x12aa33ac5730ce9)) (q (w 0xeca596c45b08a6 0x2cde1f483eb078e 0x20ce216883306b9 0x2d26091811f1011) (w 0x15c42b683cb075d 0x2136433884c969b 0xf9c1f483c914a1 0x2dfe240885e94a3)))))) (q (q (q (q (q (w 0x2e3e11282270c31 0x6fa5cec02b01b5 0x1a442e4b9f83ae 0xc34185884c9747) (w 0xbd404e82f0975b 0xb2c168884c976b 0x2ede4d584aa8597 0xa3a5dcca75057d)) (q (w 0x15cc2d74bbb8552 0x2efe111823c977b 0x12aa5e0caa711e9 0x63a5e1c35508b6) (w 0x115459f4bc58132 0x82259fc4b1095a 0x288456781bf033a 0x2f261088a1a978f))) (q (q (w 0x2f0a5e5c1fb16b5 0x97c11e4bc3951a 0x6340c58240979b 0x21f40f588ee979f) (w 0x15c45c1856a97a3 0x2f4e20187829707 0x2cfa5eac3570a91 0xdf61f583e706fa)) (q (w 0x13ba5ebc3a70ae1 0x2f6630b861507a6 0x17325edc5230b91 0x78c5334bdd84fe) (w 0xd8a533c2370582 0x10825c8c3311722 0x28742e64bdf879e 0x2f8634282368b9b)))) (q (q (q (w 0x286a5f1c27f0575 0x2d825f2c3370a5a 0x1a43c34be784ca 0x2dde3078b7697d3) (w 0x28742b389fb0b9d 0x8a42ce49fb94e6 0x2fb6201891897d7 0x293a5f7c43f0961)) (q (w 0x11542564a4f8242 0x1662579caf3087e 0x2fc61978615044e 0x2eda5f9c455087d) (w 0x18dc1a584d7163a 0x9d417e82de89af 0x249422d8a50963b 0x2fd61bf836c94a3))) (q (q (w 0x14e02880531435 0x16ea50dc5230b95 0xf2c2b84bf78aa6 0x19c3fe4bf98ada) (w 0x1e3a5fec78f17f7 0x1dca5ffc8c100d2 0x1e02600c06900e6 0x300e60087ed00ca)) (q (w 0x1fca602c36b005d 0x33c23a4c0780e6 0x1fb407b87c89813 0x3dc3ec4c0b90ee) (w 0x15b2606c8870ffa 0x188c4984c0f8b16 0x15b45f582f49263 0x18cc30e4beb97f2))))) (q (q (q (q (w 0x7c431686789823 0x305612e87909827 0x2414008800b0d75 0x15cc2598ad4982f) (w 0x964129800a9833 0x2c0c6823a9837 0x2c0c581a90022 0x2c4064c1d8022)) (q (w 0x307260fc8810022 0x49c17b4c1d8352 0x308e175823c9843 0x307a612c21f0479) (w 0x18644384c1f802a 0x3072613c4b3097e 0x4435b4c1d802a 0x1fdc00a87f70016))) (q (q (w 0x17041e88a109853 0x298c17a43d18b7a 0x30ae05084b09423 0x652616c2ab05e1) (w 0x2dd2617c6b304a2 0x115421e4315862a 0x7dc2c7856c9863 0x28460fa8a109867)) (q (w 0x2302616c2a31859 0x1f7261ac3f50806 0x262a61bc4b90976 0x30e643e8123023e) (w 0x1f0a61dc4150b81 0x161c2de4c3d8976 0x74e0e981be987f 0xec2620c39507c1)))) (q (q (q (w 0x2a621c4b1151a 0xbd2622c2cd05a6 0x1a43bd4c47824e 0x312e14782f29893) (w 0x312a626cbc502b5 0x13244734c4b9426 0x22d261bcc370f9a 0x15ba627c78500d2)) (q (w 0x148c43446d98db2 0x314e1e9859898a3 0x2d3262ac1bb047d 0x7f42b84b4d83fa) (w 0x31661f388ba98af 0x1fea4f8cc3713e1 0x314c30b4c5b8aea 0x29cc5534c538c2a))) (q (q (w 0x317e014823e98bb 0x95e12d82571851 0xf3c27289ab09dd 0x144a1e7c46109d6) (w 0x9b46144c6187e6 0xc441974c6384ce 0x319e5188c0298cb 0xf3e30a83cf0c31)) (q (w 0x1852634c04d0259 0x173a635c5db0626 0x17a41974c6d93fe 0xc4e18985c118df) (w 0x2494638c2cd0bd9 0x31ce3fb87eb0b66 0x1fc453588110fd9 0xd54584817f09be)))))))) (q (q (q (q (q (q (q (w 0x17b423d845b1686 0x1fbc3ff87f9059a 0x53c2ed87f70fd6 0x12346384a6b8a12) (w 0x16d453587f309ca 0x161c3fd8c730626 0x2d7c63583d30ae6 0xc4e3fb87eb0bb6)) (q (w 0x170430581d90bd9 0x1702635c5550b76 0x1fac4928c7184d6 0x319a63ac5550fee) (w 0x7643f185ed0bb2 0x1fdc3f58c6304ae 0xb4c2f642578aaa 0x95c2de860b0fc7))) (q (q (w 0x95e2aa8c7518d6 0x147a633c2d318c9 0x9ac6334415882a 0x31d640887f098d7) (w 0xc4e1898c6b1851 0x2a9413582d31091 0x1f8e2aa87e30aaa 0x1fcc2e78a8713a9)) (q (w 0x1a346398a6b143a 0x164415e87fb13ca 0x30c13f85730b0e 0x1ffc30a86170f2e) (w 0xaac16787e50fde 0x1fe43f385ed0586 0x161c30a42cf8bb6 0x173c17c89e51093)))) (q (q (q (w 0x1b9c31d89ff05c2 0x10b4081845d0dda 0x26ac27587f10f76 0x1ffc3fb87eb0966) (w 0x147a275c4f714da 0x13ac3f984e512a6 0x1f943f787ff04fe 0x176c3fc82cf0aa6)) (q (w 0x1fdc3f587e31852 0x2502167c3130fce 0x179c167431386b2 0x1f8e30885ba89d7) (w 0x16445358a330fe5 0x25b43fd86150ae6 0x1fdc49287e30bb6 0x95c61447e38fd6))) (q (q (w 0x95e27582cf0fc6 0x104c3f68aa118e9 0x25dc3fc87ff02fe 0x53c2ec84530c2e) (w 0x2d0c51983550fde 0x30fc2b985910ff6 0x1fdc3f5826b0b7a 0x31c41c1847b0bde)) (q (w 0x95c27582cf1852 0x13ae2ed8a6c859f 0x127a12bc257059e 0x47425542cf872a) (w 0x187c2ba87608fc7 0x254e0f585628ec3 0x18624bbc4b90fe1 0x24d428749d58966))))) (q (q (q (q (w 0x186c49ac4bb1592 0x25143b44a6b8902 0x10b42c149458a46 0x29b6129823c8b07) (w 0x23223bbc1030eed 0x5b44314c6b82da 0x31ce1ca891698e3 0x31d63d284811165)) (q (w 0x31de47784810f65 0x31e63db848111e5 0x31ee129831f065d 0x8f263ec1e30471) (w 0x100c5b74c7f83ee 0x5dc0b887730f76 0x32060ff823c96df 0x320e13582651851))) (q (q (w 0x3216207841d1805 0x321e16982cd1851 0x10b42b786710b9d 0x75e0eb823e8ce3) (w 0xecc4944c8983ba 0x15541e84c8b8692 0x323e0b687fa991b 0x32460c587a31029)) (q (w 0x324e25984ab13e1 0x325613582651099 0x325e43683f310b9 0x1f9264cc04900ad) (w 0x174415a4c9b9516 0xb8430280a504e6 0x19544c289b10282 0x21543bd40a58606)))) (q (q (q (w 0xd241a7849290ab 0x11b264eca1f0766 0xcf4294446d844e 0x2dde2308b768a53) (w 0x6fa0b3c04902cd 0x14045754c9f805a 0x26e630f89b895d7 0x2fda3b6c0150ed9)) (q (w 0x187c4c64bf7881a 0x30262828c08931b 0x105a2b7c4fd0add 0x13fc3a9441789fe) (w 0x14062808b2e8ea7 0x2f921aec4ff06b9 0x188c6304b2f8312 0x2a864cd8aa097cb))) (q (q (w 0x175221bc335086d 0xccc5c445d58a66 0xf6627f83d89713 0x304a59fc637167d) (w 0xd4c26b4c13830a 0x31860ce8c8c89af 0x20ca57bc34315ed 0x188c06b483389fe)) (q (w 0x2db64cd8b6c81af 0x2f0a368c4890da1 0x188c5b74bc38c6e 0x2c3e2818b0e96df) (w 0x1d42332c5050cc9 0x141c1cf47518a0e 0x36400480dc873f 0x15b402783ae81b3)))))) (q (q (q (q (q (w 0x6a43b640dd8ad6 0x1db63118aba8a0f 0x15ea55dc4f71645 0x13e45f2457b89fa) (w 0x2c8e0078bca89f3 0x1bea3bfc4ff0efd 0xd2457b46fb8c42 0x13f627e858295ef)) (q (w 0x2dba2c1c5031021 0x88c2cc481182ca 0x5a40bb80d896df 0x1431f80749797) (w 0x13425283b297cb 0x307e4408c1e9943 0x12aa651c42d10dd 0xd6c4344ca58966))) (q (q (w 0x32a62918544994f 0x1dea655c3a706f9 0xb45cf4cad82d2 0x32c618d832e995f) (w 0x32ce46283f50f25 0x32d63b883f50f91 0x15a402782230411 0x8f265bc3e7047a)) (q (w 0xd6c2a34cb98412 0x32f60d5823e9977 0x32fe29b85390b79 0x3306462835b1221) (w 0xdb659b8c8b06d9 0x1dca661c04f0c4d 0xfdc662c7f302fa 0x14c03c4cc787e6)))) (q (q (q (w 0x17602e862c9993 0x15b42b5804f0405 0xc9e19386148407 0x332e3c383f7116d) (w 0x1672666c3a71251 0x2f3a667c56d17f2 0x306c668c011002a 0x334e12982590352)) (q (w 0xeae00383ab0c4d 0x23cc46c856f1191 0x335e1ca856699ab 0xe9c1f385b70ad5) (w 0x336e12f8a4699b3 0x31824b4c1f512d1 0x103c0bf4cdd83fa 0xf5402b4cdf8826))) (q (q (w 0xc341858c1c80af 0x25e04b82f287ab 0x1722670ccdf0b81 0xc140ca4ce3885a) (w 0x339e12989fc99cb 0x642674c1fd0ad9 0x14d40058011002a 0x33b61298b6099d7)) (q (w 0x230a677c4570bbd 0x17b2678c79107ee 0x290c1f54cf38a96 0x33d64f9856c9487) (w 0x33de1698259065d 0x2ed417a804d025d 0x33ee4f9857099f3 0x2e9e2ac8385174d))))) (q (q (q (q (w 0x30ae0948c2b05e5 0x14a67ec9f3199d 0x50c0a080a70152 0x3d4079862e8153) (w 0x34061d08a3299ff 0x340e02280510285 0x26e2682cc890bd9 0x33e2347c98d0d1e)) (q (w 0x89c2b64d07894a 0x9343b94d09999e 0x2c3e2168b0e9a17 0x3292686c38f0961) (w 0x13c1f34ca58846 0x344620785c09a1f 0x344e3fc8a1b0ff5 0x2e6a68ac35b0fd9))) (q (q (w 0x20042648621029e 0x1fcc18787bb0622 0x16fc2b987569737 0x18840a782f91736) (w 0x1eec18888010992 0xc2c614826b061e 0x2a4a3abc7f3061a 0x1bd44084b9b8c42)) (q (w 0x1fbc24089370f2e 0x13240a786211736 0x1eec18888010fe6 0x1d5e3ab87fd061e) (w 0x2e6e5bb85190bd9 0x1e6a68bc27f0579 0x2c3d78011002a 0x2c3794d198f5e)))) (q (q (q (w 0x346e47e80150022 0x347600a800b0319 0x16f42e08591083d 0x22f40d9885c883f) (w 0x348603488149a3f 0x342c3846d07c6 0xcec00b80130672 0x5c00c8615107e)) (q (w 0x1f3241fc00d0026 0x148c5874d2381ee 0x8dc31a8952961f 0x1ae40f581b30a46) (w 0x307c68d884d182e 0x2d415a80110016 0x23c0ad42918522 0x4846268121056a))) (q (q (w 0xa44004800f002a 0x2fba047c45b0046 0x49c103800f009e 0x13bc0bf808f188e) (w 0x8a047c45b029e 0x23c0af83e91806 0x53c22d835506fe 0x17b45a18a330c2e)) (q (w 0x161c2c8846d0b6a 0x20fc30a85390ae6 0x9bc1218add138e 0x8da047c32f04ca) (w 0x148c0d985cb0e76 0x7ac42686b904fe 0x28ec68d82f1101a 0x2c5588c17031a))))))) (q (q (q (q (q (q (w 0x141c0d480150022 0x174429d85db19d6 0x90c56e89c7011e 0x173a047c32f04ca) (w 0xa462a482c108de 0x1a944a1897b13fe 0x7ac0d982df0d4e 0x346c29188511562)) (q (w 0x62c0c686b91476 0x9fc0d48ceb05f2 0xc6c188831f183e 0x20fe1958cbe8e77) (w 0x23c18f831b0016 0x1cec41f80109563 0xc6c42689b5182e 0x2ac6558808f063e))) (q (q (w 0xc7c558883f0029 0x70241fc08f0636 0x30fc01981e1178e 0x28a019c00f0012) (w 0x5a45e58aa10262 0x117c22980330826 0x17b44f78b4306aa 0xa3430685910c22)) (q (w 0xc8418885bd0b82 0x155461f81a10636 0x5c41f826b011e 0x7064ff865e8067) (w 0x124420f41e18b96 0x18345524ab18bda 0xc840bf8ab115bb 0x20fc2aa826b011e)))) (q (q (q (w 0x33c13f86709563 0x1aec35c881d0a46 0x229440689751012 0x2d0c56d800d0026) (w 0x17b423d848b129a 0x101c2de860d0c22 0x95c0bf8ab10b82 0x684190831f0622)) (q (w 0xcc135808f187e 0x122e0a7883f0aaa 0x4d40ad8b9d07d5 0x1aee00386268ce3) (w 0x32740ad46718ce2 0x19c633883b3009a 0x9fc0d980c31395 0x242c468886b0f66))) (q (q (w 0x15424a6ca71122a 0x15142638359164a 0x269438380a908ee 0x1584390871d0cb2) (w 0x1e8429181b30186 0x21f4441877d10f2 0x21fc43987c510ae 0x253444288891016)) (q (w 0x3c411e801b0046 0x12ac1c78209032e 0x114c33884a913ba 0x11ec24983470886) (w 0x15cc30686110bda 0x1704203840d0b7a 0xc7c18882f90b3e 0xcc61f81c30642))))) (q (q (q (q (w 0x15542458165029e 0xce41f826b011e 0x101e2f689ef083d 0x103645b839511b1) (w 0x23c0198add080d 0xce41f855504d6 0x20fc2aa8add011d 0x22fc1ad8aae880f)) (q (w 0x3dc4858ce111a2 0x23bc44287d70f66 0x5dc61f83210622 0x1554019816904ae) (w 0x23c18f883f04d6 0xe5425d84f0883f 0x2abc245c8c710be 0x1e9c1ca883289e3))) (q (q (w 0x1f2a338c7a90f6e 0x2362278caaf09e2 0x20ce47988c90b06 0x13c41ad848b0f95) (w 0x1e92245c6711066 0x22d43e488b3126a 0x122e0a7848b116e 0x1ec446f8a6b0cc9)) (q (w 0x122c3ea88cf11da 0x13c60868d228917 0x160c43b448b8916 0x2224441887b10f2) (w 0x124c2298aa10916 0x15cc2c8861107da 0x16f42e089ef19c2 0xc8418885ed08f6)))) (q (q (q (w 0x5a412b8177187e 0x20fc13585550066 0x101c20f808f063e 0x183428e85ec8067) (w 0x155401985bd0b82 0xce047883f04d6 0x307c4a981b31771 0x214429182f11622)) (q (w 0x1ae40c6873b0186 0x6a460b89b50316 0x2c68d884d1a32 0x164c0088507002a) (w 0xb0c29c85730b0e 0xcc16982d5059a 0x23c19385bc811f 0xce01985e90bca))) (q (q (w 0x6cc4a98a750575 0x2c92047c27f0a46 0x7342a883bb0892 0x159c2e785cb06ea) (w 0x23c11b85450a92 0x250c341852303d6 0x1a3450e869114ae 0x62e0d9827f0576)) (q (w 0x31f212bc1bf047d 0x26b428743278356 0x101e06184810ade 0x107e3c880691185) (w 0x122e06780bd0f4d 0x160e42b81eb10d5 0x1b044c584bb1039 0x54005898a8b27)))))) (q (q (q (q (q (w 0x1c65c460d8022 0x40c08687ba8ccb 0x1cee07c87c48ce3 0x122c3cf80bf10bd) (w 0x20fe00880189067 0x1ae2306c8eb0c19 0x23e400880150016 0x21ce00a8c1690a3)) (q (w 0x1df447cc0650fcd 0x253603287fa926b 0x27762b9838f0ac9 0x1fc24a6c94d0f19) (w 0x2f8430e49ef80ca 0x27be4f7878494d7 0x1e44538c0650ffd 0x2a8620985c094eb))) (q (q (w 0x218a557c61f0ed1 0x33c15f4ab18c42 0x8dc01f8bc895bb 0x2c9607b8ac69623) (w 0x29925dcc3eb116d 0x2fa445b4bc783fa 0x2f860f182369793 0x8f25f4cc07116d)) (q (w 0x10c0f94bef9a12 0x652603c2df05c2 0x305e29981c7053a 0x335263ec6e50a01) (w 0x10b45ee4c9d8dba 0x187c1fb87e097bb 0x1d3e3a7849e87ef 0x2afe42f8833157d)))) (q (q (q (w 0x33863c180650fdd 0x265a675c4c10d65 0x1afa691c97f16f2 0x1de416f4d2587f2) (w 0x349e4b185468ef3 0x34a626284c10d7d 0x33aa1d6c3ad0ae1 0x84c4904ceb898a)) (q (w 0x24862d885ab07f2 0x1722695c38f15d5 0x17fc2894d2d8846 0x295c2b14d2f8b5e) (w 0x34ce25c85129a63 0x1f2a69ac1690f05 0xbe4187898d0992 0x34e608486249a6f))) (q (q (w 0xf9a3b2c3a70ec9 0x34c45574d3b8ad2 0x25c430e4d3d8aea 0x231c0868ab292e3) (w 0x1d8a69fc38f074e 0xe9c4bf47638a96 0x2ad45534d41932e 0x43457c4d4393ee)) (q (w 0x35163f788c712fe 0x1c6a3c02d166d 0xb026a4c241159e 0x157424f4d4b8356) (w 0x5d43e5455d8c0e 0x5ec4194d4d81ee 0x5e60bc879c9a9f 0x28aa3cec405104d))))) (q (q (q (w 0x78c0d582e31392 0x8ea413c23d047e 0x353c5544d518356 0x188435488c90c72) (w 0x231c0868d4505c2 0x271c4694d458fde 0x2afc55e82c30c3e 0xc0c3e581711066)) (q (w 0x25fc0868d4505f2 0x217c13f87ef118e 0x1afc33d81f29a8b 0x112c262837b0afe) (w 0x26e42d885af05be 0x1cc431d893b1272 0x2abc30e84030212 0x22440a788c915f2))) (q (q (w 0x206233dc61f1196 0x348c1048a690752 0x28ac0d5824113e6 0x265c4bd817b1066) (w 0x35341708af90d4a 0x234c3c1861f0cf6 0x90c12f825d04a6 0x351413f85ef045e)) (w 0x21e446a885f0fde 0xcf7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(17,11677712430),(19,96768768417927),(25,2072817),(41,16616688715103144019930474951534026758),(43,1067447680156934282),(46,122406654118801118360379398),(64,1139544858761240749),(69,12617973809),(70,130869245464505973024653331),(71,284758853980834193189330411567),(75,846779546229465235),(82,69289822828910869462437631637948964890),(84,3166841946425577600608726120151796729356886022),(106,87421510426771),(107,34156139337734042256015377),(108,10604445847),(110,8707921672962785788108),(138,716158662817660982),(141,13355924648406880313355),(146,114363102470279),(152,981886983952629915),(153,8412728724089973891266),(167,1835103),(179,111611974123661),(183,13761568335255637671942),(188,53199192999981915407081498),(192,80273610948643),(197,19109924334234076596652248870003597359),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(220,10847144907794660253702),(222,11678318759),(223,11275657350),(224,3039519),(233,12416508038),(235,128104917229737),(240,1292596872448065586),(246,2170465435547780508135207559380998),(248,10994520702001000833034),(249,10994736874783114616842),(257,8707921672960638042284),(258,1053944579064430763),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(269,130870204740245898366631948),(299,96768768671878),(322,11289668611578937106450),(323,11289920815357093109778),(325,103916332540050),(326,12483723443),(327,12081062034),(328,61484056675248051194533220460253298726),(357,101716369547318),(359,104576031423286146071388186),(393,140212952286151590811827214222322659819554),(394,1139513522142945450),(401,316946806048821131826755403793),(403,96768767647783),(416,14794739153262386675778),(430,103367400792108542938767439),(433,12027664488512367419398),(434,2068998919981883390543564107759622),(435,6775131975356348764950071230414920),(437,13826064583),(438,1053962173464789126),(446,8412701699742960730266),(456,72846451646456524242100418),(459,2028466290842674116885172300431366),(461,12175256455500821782538),(462,12175328513094859710474),(463,31243321878943707634555287773012210295862385197087),(469,15772278923),(470,1058470171944239243),(471,981897982156300426),(472,1053955576194228362),(473,1053962173263995018),(487,76473265980763713637466300),(488,9298244509318241452204),(490,8412566580757278351528),(492,38689869442725882091987023),(507,37783101309054662545375249),(515,2332717293200714834256012706766873),(516,129206509478033),(518,8265123242997524987979),(522,72846193360509896266252482),(523,104576031414278396255133725),(527,113259362271279),(530,2028466291749516060052333485178886),(538,12470404365078758055954),(539,282280555275775397087943393298),(540,12470512453668838203410),(542,119860996235410),(543,14228807826),(544,14631461010),(558,104575551798932480008347677),(565,1670894292203814954),(566,130307833077937),(568,1630414672786972770),(581,83566574952471),(619,1139531116543705242),(622,68916852301775236653883546),(624,1139544861982859477),(625,8412728729037172129949),(626,9335079445721964413122),(627,68917073725758914401157277),(629,16980345013),(630,13466573562360965169186),(632,981870484633411611),(636,1585329197751697487),(638,34760011924705551143452694),(640,12765709898993713274909),(643,1026919683100868776),(646,139104060407965),(658,194620672491619),(659,194621209395299),(660,116009685147786),(680,1621357445551554600),(684,131957033337000),(686,517286689427102108695301729244003095109658),(695,12618090910408166268950),(701,12618090910408166268998),(704,2271899778577775247328590166507564),(705,1053944571010342955),(706,13429788193594314162220),(713,67707889381477186628796509),(715,1135039063399416012),(716,1080994218401956012),(717,76171219020335037466517712),(718,1135039063399170220),(742,1878064824006098994),(746,35365286459720864111280180),(747,1675407238955171892),(751,138554908508340),(757,1058448728715903115),(774,1008905284121591904),(782,28992077918),(786,14351864145614343323654),(787,13893189766),(788,14499438098204019736582),(789,127242468005662085500534803),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,1950091627960090666),(794,2973999),(795,14698438810),(796,3514655),(797,3547451),(798,8412728726838752960706),(800,3481873),(801,3547409),(802,14315123789751604543522),(803,14499591230488700059682),(806,3350805),(808,3514649),(810,3416349),(811,3514653),(812,3547421),(813,3383583),(817,11548112178695171801122),(818,8633913992795529773191),(819,14647165183078376472610),(820,14794739135668052885538),(821,14499591248083033849922),(822,3187015),(823,3186987),(824,711654509138894875),(826,132502963200081),(827,2150183021712667094620374800023562),(829,56221581547699154402852924),(830,14647165200672710262850),(833,3481903),(834,3547439),(835,3186995),(836,11326598117525976858630),(837,87421510418571),(839,37783101309053563100954672),(842,3547447),(844,851277642123919406),(847,3350841),(848,10671013916),(849,2744635),(853,10671570967),(856,80273610948709),(857,14942313105852063088706),(858,2028448957264014187361744988487686),(859,711649014735487006),(860,80273610948710),(861,13893189771),(862,1080944184179867760),(863,15052993570294320398402),(864,702641815480746012),(867,3187019),(869,7505387898412236316570225952514146),(870,3481935),(871,3514703),(872,8412728727938801418434),(874,3383639),(876,2596433184796368979650289248952342),(878,3514711),(881,3383643),(882,2842911),(885,3514715),(887,2515266406971510306941989988876316),(889,1053922586415644778),(892,316941969976585270539126980630),(893,37782916796577929243353117),(894,1139513522478481561),(897,3383655),(899,3449191),(900,8633918497494601515146),(905,1288077325875011610),(908,1053944579265749130),(909,68917073748282960456048834),(911,1085491220020134095),(915,1058448728716075162),(916,76473450479740094625972418),(917,3394610777814538117142),(919,123151745146919),(920,3481969),(921,68725987041368),(922,139104060408025),(924,3383667),(925,6862891406993494630427),(926,1058466323049865370),(931,1058466323519676623),(934,2332704912893443004169322554933270),(935,232760536037143348928926007322),(936,316940156329556390618482655263),(937,100949254004974105169363023),(939,1008910232930467870),(940,11585118278274758623261),(944,4612194984016132948048),(945,132502963200105),(946,1085496717913841871),(947,28186771550),(948,28455207006),(949,114852675792881974466011165),(950,13577312604388663763017),(955,38689094629935189449990173),(956,11585348008035310067762),(959,4722848418613416312911),(973,684627416971264024),(974,123709756661965),(977,1695939),(991,1053937981860438171),(992,113253321924639),(995,1053958323832209555),(1008,38690238422652149052342320),(1009,990912328639144093),(1025,8744783628215627874498),(1026,9335151511563212128460),(1028,80273610948662),(1030,837749804301860922),(1032,106391117392786004835549214),(1034,927821796849270862),(1036,1013430326574792858),(1038,981864992377716826),(1040,13577871088677286715472),(1041,123615100291544634567647238),(1043,435807787506172225885854449686),(1045,1950089428668399638),(1047,10551947485560401289245),(1049,10200801303),(1051,1135006073687965820),(1053,122407096840658888262115334),(1054,5111763976136008846942840548851906),(1055,564555065922452710034360025104),(1056,986403780672577695),(1058,102816485294234),(1060,1139544862318485692),(1061,79170139242527),(1062,98967590600758),(1063,986391685037899933),(1064,98967590600806),(1066,113259361779743),(1081,1026919682631073906),(1103,7261726632733512537842250461012066),(1148,837756396002205713),(1167,8264925050529462878257),(1168,61151870920151990288516444850930188331),(1169,12322934001327489499206),(1170,1026942225639678146),(1171,129207314800721),(1172,13893189833),(1173,86871083106351),(1174,16624574910307145563291670),(1175,8264979067335235330075),(1176,13577312604388730871887),(1177,981886980193509403),(1178,837756401773658159),(1179,27717009502),(1180,576514084926357584),(1181,576514084926324816),(1182,1080943082252017745),(1183,8855148803293056737310),(1184,2028448957264014187371642338213922),(1185,3481959),(1186,38689869460746878073749542),(1187,1058466873409683663),(1188,15839617219),(1189,132502896590993),(1190,1053929183887835183),(1191,113813212455110),(1192,3023211),(1193,13355929156955920621615),(1194,3547423),(1195,129205167055014),(1196,11142297321521979711530),(1197,13892198471),(1198,8855419025868775497821),(1199,28723642462),(1200,4722789852024635015190),(1201,13960339527),(1202,12987016787982040104977),(1203,1396207697464320022),(1204,132503701938349),(1205,139104596893867),(1206,1139543212648366288),(1207,103914385932346),(1208,4722789854223926640666),(1209,1139513522008596634),(1210,80273610948694),(1211,8043492053604476100638),(1212,3514721),(1213,3449143),(1214,316941969976585266137321914390),(1215,14631026783),(1216,2892123),(1217,2842939),(1218,3416379),(1219,2580767),(1220,1134987379708313724),(1221,1008886590141939808),(1222,14020088508102268911676),(1223,1058449279075868826),(1224,711631967002976286),(1225,13355960682153647882282),(1226,138549069316191),(1227,13825720415),(1228,878304192523108507),(1229,14765744323),(1230,91819892490375),(1231,10588949044705714552854),(1232,1292563883072208918),(1233,16980418780),(1234,3449175),(1235,28413003779752412666126362),(1236,1292563883072307222),(1237,9335079443522806939842),(1238,2892119),(1239,386263588607490294865870446617),(1240,3416445),(1241,34758831188952051322503190),(1242,98967590600790),(1243,14315123807345938333762),(1244,13577366650333239574576),(1245,16980418748),(1246,102816686686381),(1247,139100771729562),(1248,120409073901718),(1249,8412728729038447247554),(1250,1062978718233223343),(1251,132503769120943),(1252,2580791),(1253,18136064257745605194104854),(1254,12987084341976316436560),(1255,3416411),(1256,2842967),(1257,1135004421198839854),(1258,139104060145757),(1259,1135039057694302232),(1260,95668115595310),(1261,15369224287),(1262,1630433370859986986),(1263,13087522911),(1264,981847947531182163),(1265,8633787858466026315806),(1266,1053929181136314398),(1267,8634085096041432768608),(1268,8265123215508995563547),(1269,102816149790859),(1270,837756402579324955),(1271,981871589849776175),(1272,1135030266030686301),(1273,227),(1274,1080987070167130256),(1275,3383659),(1276,67706782567808519551508531),(1277,1032508187134746197703323435050),(1278,102816149790893),(1279,3449203),(1280,3039547),(1281,9298167940976341516444),(1282,119852807610407),(1283,309517654766519300482801418300),(1284,2842935),(1285,139104597409979),(1286,103366643761203),(1287,67706118485021866007650355),(1288,102816082665626),(1289,102816753819802),(1290,96768768565387),(1291,13892149319),(1292,16616688732438838669006218255830958086),(1293,13651113095330943262770),(1294,3416435),(1295,10201784459),(1296,1053944579131490442),(1297,1053943479552794762),(1298,9298244482926741102748),(1299,990912328639144095),(1300,6272604610430912225310),(1301,11437368667707160182806),(1302,114363102060679),(1303,1139531664621740211),(1304,8892357580805304344770),(1305,1026944424662892738),(1306,716141066000506939),(1307,13208332681418425950255),(1308,129207784136843),(1309,1139543212648317098),(1310,129207314800838),(1311,76472601564659003238572083),(1312,1914089222441615402),(1313,932356185352691847),(1314,76473265962754263198695580),(1315,129205167063215),(1316,139100771729578),(1317,139102985822269),(1318,1139544862318485724),(1319,120410684514451),(1320,1026942225639661762),(1321,1008893187614048303),(1322,990912328639144083),(1323,3481963),(1324,120407194804371),(1325,1418692713071067178),(1326,7181459542),(1327,139104060407989),(1328,139102986297517),(1329,12685009069),(1330,11745444009),(1331,6288294749438710112992674367979542),(1333,4722789847626051567654),(1334,11745468586),(1335,11585073225236054728730),(1336,86869069389841),(1337,3416427),(1338,86871083204655),(1339,15200693639618629337136),(1340,102815948423322),(1341,139104597278907),(1342,132506990485680),(1343,16443400338),(1344,981870486445580315),(1345,1085496718383251629),(1346,1058466322915647686),(1347,1139544861244612796),(1348,79168461463583),(1349,95667175735327),(1350,120410617782426),(1351,1288077324264357913),(1352,626470204061682465020520759490),(1353,576514084926357592),(1354,4722789871818260496410),(1355,119861331779730),(1356,563003285842837578),(1357,12507189738243388162054),(1358,1292566082363932698),(1359,26296350451642499535708185),(1360,1085495067438088337),(1361,986391685037965471),(1362,132506990739625),(1363,13356005721448725102666),(1364,1288079525166702614),(1365,134702725243050),(1366,10551960980964509982742),(1367,233104854622302),(1368,123153960378422),(1369,12765709902292852490266),(1370,13960339531),(1371,32039412254177977467813894),(1372,1139539913509396685),(1373,12618009843415447429145),(1374,576512431430516758),(1375,376368532028444752022807502874),(1376,4722789871266356781078),(1377,27918336094),(1378,4722929486155689426973),(1379,10551960978765486702617),(1380,10551947485558790660121),(1381,2028384577127457100133599765872650),(1382,130306826453197),(1383,11745443974),(1384,4722789853673566847002),(1385,113813010128967),(1386,139104060407995),(1387,109413152407687),(1388,12617908281),(1389,120960977633482),(1390,11437373169657520111647),(1391,11811659833),(1392,130307229155533),(1393,129206576603275),(1394,13892198475),(1395,71032804631083553853604034),(1396,11584965138294637936671),(1397,12765561280205473407007),(1398,132506923425997),(1399,891425031278863905493223014470),(1400,72846451628433328431497410),(1401,8080583734224185606283),(1402,11437373169657520209951),(1403,9335137998014477091017),(1404,4722789854223926706202),(1405,12175256455500821782571),(1406,16174669990),(1407,72543814250580058836615312),(1408,594278926340751841986398519431),(1409,102816283861146),(1410,102816283877533),(1411,132506990280809),(1412,132506722107537),(1413,100949475365906288218857546),(1414,4722888963654916227154),(1415,284758551638698843234070356047),(1416,3367548648892260790728930442054176270729756678),(1417,120960977551507),(1418,8634058125577939419274),(1419,70730204164734479723225288),(1420,63145348290971402350547985950191345693),(1421,129207784521837),(1422,11585118260682304167978),(1423,9298240006267967611082),(1424,9298240006267967471818),(1425,102816082509963),(1426,86441664356074460052430873),(1427,1878064824006230098),(1428,990912328102273183),(1429,132502896558225),(1430,120411087610010),(1431,29922832695026112912244742),(1432,269902967976462551764787347462),(1433,38689869402175891111862294),(1434,120960977616923),(1435,1053962173465280650),(1436,76171182131347190535807180),(1437,103366642786331),(1438,3039579),(1439,8412701700842472407194),(1440,14351864145614947368966),(1441,1026940025743884441),(1442,12322848430735546228806),(1443,67963555842068352477073370509482319890),(1444,842260551895662646),(1445,4722875442960160981071),(1446,71032730812578761746538634),(1447,1085496717980950733),(1448,1630361895557636173),(1449,139100771664026),(1450,106390195055573523063570461),(1451,12685041810),(1452,842271548018737298),(1453,102815746965650),(1454,1139543212648243401),(1455,139102986395829),(1456,102816686669997),(1457,70729097265498520244568235),(1458,129205167038618),(1459,1666447868389384242),(1460,120960977158219),(1461,70730278001249820706291850),(1462,8634067138824843673804),(1463,1080994218401956011),(1464,3724368744495445259213762556098501381221564482),(1465,1612416766616059942),(1466,103366643843242),(1467,16443482301),(1468,9298240006267967594703),(1469,129207314809039),(1470,13356379571894910541922),(1471,53332287078425),(1472,71032804572534009650282690),(1473,8670987639222433071242),(1474,13893156939),(1475,7637843827967960768594),(1476,262473514573395310948597170186),(1477,15839617226),(1478,112443752373284640605765714),(1479,139102986313901),(1480,247614002861602096447494873094),(1481,1139544861915447469),(1482,1103511116020621519),(1483,120960977592525),(1484,127557845844085),(1485,1044958823440687288),(1486,109411608748178),(1487,15637733510),(1488,8265136760399987286172),(1489,113253321924625),(1490,1612398074985767010),(1491,1080992017566744744),(1492,1085495067505434827),(1493,623994626214566603730171035842),(1494,103916399558710),(1495,10551947485560669921311),(1496,9298244509318241714379),(1497,1135039063265075407),(1498,103366643761299),(1499,76472970792326687394119834),(1500,1008917380493738062),(1501,16443138194),(1502,13577871061738244931632),(1503,130303940485293),(1504,896344759033901351275193958474),(1505,8412701705241055789210),(1506,873796744135131270),(1507,129205167055017),(1508,1008919575893114927),(1509,1237137),(1510,16174669994),(1511,873794544776331398),(1512,8634085135073625366571),(1513,648580475258585169),(1514,1612398074918617126),(1515,1058470171944542378),(1516,76473561110659443088392348),(1517,13651113095330943262802),(1518,111829918476942290041921591),(1519,8855446083207178027152),(1520,1360181098931675174),(1521,11437499272096421175334),(1522,193138595101796551330933850118),(1523,132503702012077),(1524,1008919576832639023),(1525,76171182131347188388020378),(1526,1080926589241925649),(1527,9298240006267967234218),(1528,76473561182725832682471608),(1529,14832787602),(1530,14564253830),(1531,132506990534857),(1532,129207784546474),(1533,1080950779504353297),(1534,1080950781652107343),(1535,1080977169931173935),(1536,86871082917935),(1537,113260302041135),(1538,7600959369563341914247),(1539,777516413555760094553181634604),(1540,12617969311018801094687),(1541,7600896314770914394139),(1542,8855274911783164182555),(1543,1085496717980573866),(1544,4722789854223926706218),(1545,163425616307353245215308726278),(1546,97318524043280),(1547,14905496164052754554914),(1548,139100771164253),(1549,1026919682966675591),(1550,8412526042313250930856),(1551,837768498281513018),(1552,986391134678106271),(1553,851283145722814619),(1554,103915661418669),(1555,8707709930654252056605),(1556,810742502202261534),(1557,986399381686542483),(1558,102816753819818),(1559,153824246902122092289668271055942927532049),(1560,121510666330258),(1561,1139539913509036205),(1562,1080977166776803345),(1563,1135026963334570077),(1564,8264857502583775559738),(1565,72846340947976033335263408),(1566,702614874425614390),(1567,1139543212648366256),(1568,100949253964441708053258310),(1569,8634062630277010899082),(1570,125356742115463),(1571,986391685037899935),(1572,79170139242543),(1573,846779546699251858),(1574,7158142932354115649670),(1575,981897978128842799),(1576,63229100056630),(1577,9335151511563211866284),(1578,96768768680071),(1579,1058470170803527855),(1580,125908041678926),(1581,8633787863964255625246),(1582,15385147569556775780426),(1583,96768768532615),(1584,1135039612953428137),(1585,8892141388778314014750),(1586,139100771778736),(1587,139100771713193),(1588,7490215850328657715346),(1589,10671095894),(1590,1896078671618916402),(1591,15637905584),(1592,10671095862),(1593,9298212923638247186507),(1594,927825092632322126),(1595,8634085116382599127127),(1596,1008889887065841751),(1597,139100570378413),(1598,10588994098295986184221),(1599,129204428857517),(1600,129204428857483),(1601,1085466478122352670),(1602,1085491219281461295),(1603,101716369588254),(1604,15637799081),(1605,1053962173465305226),(1606,9298244509314483323049),(1607,128657960812574),(1608,752181411381821518),(1609,9298167934925336166493),(1610,132503232192566),(1611,1080977166776803382),(1612,918845935957803149),(1613,95668115996726),(1614,15828315341412536877078),(1615,13356040359),(1616,1053963822531436699),(1617,50033618214966),(1618,120406858768467),(1619,47834057990198),(1620,13208386729564038815782),(1621,8670996655768946098330),(1622,10670751760),(1623,15637995687),(1624,139100570427568),(1625,9298086833846011830353),(1626,7600761199081552486428),(1627,8744693553472757694639),(1628,8633913992795529773194),(1629,13208337187767973437478),(1630,11812593703),(1631,16175112368),(1632,1135020364117237831),(1633,113810930229382),(1634,86867861291024),(1635,711630868967972894),(1636,24846642980786600741089406530492738447876611440646),(1637,8265069165717538734161),(1638,129207314800841),(1639,9298240006267967209642),(1640,68915929865478614002499718),(1641,125356406612143),(1642,12618581872587074895894),(1643,13355924648408021327914),(1644,8892389113699948421297),(1645,132506923262127),(1646,76171218808635065097347241),(1647,8892272009660182266008),(1648,86871082975279),(1649,13651113095330339184727),(1650,1000293334364073782189368819741),(1651,12550791341),(1652,1062978719843836079),(1653,122408351372412926619615298),(1654,102816686661805),(1655,138554908500148),(1656,927820695726858321),(1657,134154915610729),(1658,15839617194),(1659,12617900201),(1660,65893947393870761792094364),(1661,15772237994),(1662,1135039063264690346),(1663,123615100178952994481725446),(1664,68917073739274661555429570),(1665,85837127731351193309552651),(1666,1098997068683665577),(1667,547230857286301562250231775387),(1668,9298240006267967250602),(1669,5829819707764255350814),(1670,120410617364555),(1671,114363102224523),(1672,1085495068646301872),(1673,111834272102212215247355934),(1674,7600770183740147687454),(1675,11437499272096421175318),(1676,810742502202212376),(1677,1053941280395296874),(1678,68915929865476964667949194),(1679,113254932537383),(1680,7600716159789226647569),(1682,1010193227901060127682560852034),(1683,13208805619304965660710),(1684,123315045737123898500644930),(1685,12766061180315008196639),(1686,1666447868389384290),(1687,61151627531237048699885723245863215152),(1688,1914089222441812010),(1689,106390195055573523063595088),(1690,10671013904),(1691,940891558501511095802221305942),(1692,963137300016918435382201303046),(1693,1067482318263410859),(1694,4612194984015730294826),(1695,7018295617251343201569222909452319),(1696,129206240657503),(1697,124829265653058975388491874),(1699,8634058125025498710151),(1700,1053962173465092266),(1701,1396207697397170198),(1702,1013357199118032923),(1704,96768768688167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c4198d510581 0x18ec3e582df02e2 0x2be430e80f70d2a 0x9fc0a788c90c42) (w 0x209a534c85f11aa 0x29a46a6817b1066 0x21e442f87ef0cf6 0x1cc44bc8d2e8cf7)) (q (w 0x2324557895f0806 0x1e0c0ba861f029e 0x90c12f825d11a6 0x2582534c3030f96) (w 0xb0c0a788c90c42 0x20cc534832f02ea 0xbe418187cb02e2 0x235413f87ef0cf6))) (q (q (w 0x24e233dc87910be 0x53c46484030992 0x187c2018d3294d3 0x29a630f8a68955f) (w 0x1e0c33d816d0d42 0x348e12f88d304ba 0x22cc65bccb70b7d 0x29a41f683f511a6)) (q (w 0x1f2c31084c91272 0x57c0a788c90f06 0x19ec691816d02d2 0x348e06586248cf7) (w 0x34be15282a3138d 0x17024eac57313a9 0x5e21c3c38b070e 0x32f415f4179829e)))) (q (q (q (w 0x3516099851e9a67 0x175a6a6c4bb08b9 0x17445b34d4f8892 0xe43124d518956) (w 0xe655680c50196 0x354e0a784d312fd 0x185a61dc5531875 0x3c454089ff1aa2)) (q (w 0x2be26a8caf90ece 0x29bc46a4d5584fe 0x356617f86449aaf 0x2f7e4948bdf07cd) (w 0x96412984eb1369 0x357620189389ab7 0x234c464862302f1 0x1f2c07b82f90066))) (q (q (w 0x235c6ad88790642 0x2cca0bcc7ef0cf6 0xb0c16a88d51066 0x217c3f78179065e) (w 0x188c0a788791ab6 0x235c01988d31192 0x12ec49c41798cf6 0x233c0db82c09667)) (q (w 0x3fc07d862f0182 0x1afc46a827f14de 0x25ec2428483098e 0x1d9c49d8939130a) (w 0x205c46588911586 0x5a43d387830806 0xbe419087cb02ca 0x30601988d30c46))))) (q (q (q (q (w 0x4f417d8c2f00f1 0x19042428483098e 0x24ec49c8d5101c6 0x232c44889610ed2) (w 0x100c3e58623102e 0x235413f803311a6 0x1e0c4da87a7041a 0x57c0b282c3059a)) (q (w 0x304197816919ee 0x217c0a788c902f2 0x21e433d88d71ab6 0x217c6ab887880f3) (w 0x209c42f40c185f2 0xbe40ba87cb01ee 0x1fbc03c817b1066 0x21e433d88d71ab6))) (q (q (w 0x4f64c28a6e81c7 0x2afc4bf85e5150d 0xcbc0bd82c311aa 0x1f2c3f780f701c6) (w 0x235c6ad807902ea 0x1e40b688790cf6 0x231c1d38bf080f3 0x12cc1c783c915d6)) (q (w 0x1b8c03388b317be 0x176c16685130dea 0x1e0c4da84030636 0x12cc12c825d04a6) (w 0xcc46986231aa6 0x26da071c7ef1192 0x113c01c83c106ee 0x5040a185110a26)))) (q (q (q (w 0x3dc32b863912f2 0xe435480c08073 0xbe419087cb01ee 0x217c40b88cb1122) (w 0x234c3118d530966 0x1e43f788c90066 0xe643c867b11ae 0x1e0c086840312f9)) (q (w 0x12cc26f8173118e 0x3063118d530fde 0x3dc0a1cabf11a9 0xb5441980c10f96) (w 0x38c01c832f0586 0xcc46988791192 0x235c03c8d530fde 0x155c2f640398cf6))) (q (q (w 0x183c4da82d30183 0x1394246831b063e 0x22ca071c8cd1126 0x10cc5d381b7072e) (w 0x23544678a2b0852 0x232c2ed82cd0bda 0x12341b78033102e 0x231c466889309ca)) (q (w 0x50a0bcc38f09a6 0x5e44da8c7b0586 0x197c4e7897b08ba 0x20cc592872b0cba) (w 0x38c67b817b0f4e 0x134c3e588c71502 0x1fbc6a9803909d2 0x19ec46b885f10f2)))))) (q (q (q (q (q (w 0x1e0a01cc0790966 0x232431181691aba 0x5b401988d3029e 0x235c03c84b30072) (w 0xdd42a840398cf6 0x2a8203cc5450a92 0x1943c140e38a96 0x38e13780e28287)) (q (w 0x2a820bcc26f0f05 0x5cc3c143c184de 0x10a618187cb00ca 0xdf2227c1550581) (w 0x233403988b31a7e 0x43446380f11126 0x155e0828d388aa3 0xc040d881ad0c8a))) (q (q (w 0x2b4416f8b1d089e 0xc0630e863b0d2a 0x257c375855114dd 0x7ac468861d0c76) (w 0x1fbc310827f0602 0x10a444888cb102e 0x217c0a788c911aa 0x21e446b80391086)) (q (w 0x5f43c144298fde 0xe4421855180ca 0x348a214c7ef0852 0x15443f7460f818a) (w 0xb7c0f285808aa3 0x121424183fb0c0e 0x2a4c49c8755130a 0x156c49b8ac314d2)))) (q (q (q (w 0x18840a788cb1122 0x3042320c8c90992 0x19043d3465783d6 0x57c0b287830f96) (w 0x188432b88d102d2 0x235413f814f1192 0x210c42f8879146a 0x5b421488d70072)) (q (w 0x353c2e744298852 0x56c3f746418b96 0x19ee07880b702aa 0x235413f8a6f0582) (w 0x2b0c30e89850d2a 0x234c311885f0366 0x53c43c88cf0066 0x232421480391086))) (q (q (w 0x1bc035862c904f 0x8540f282369457 0x19ee33d8ad083cb 0xffc391866d06c5) (w 0x151c2d8892107e6 0x2ec164466d8c46 0x153c3348b110d36 0xa640d9801d0cda)) (q (w 0xb0433d81eb0462 0x1c1c39681e517c6 0x1d9c49b86850d2a 0xcc46986230c3a) (w 0x22440d988d504fe 0x217c43c88171196 0x10a42f780391086 0x233c41388c9029e))))) (q (q (q (q (w 0x10a62c385be83cb 0x1542334c8330fdd 0x1a43c1455182da 0x15462a888428cdb) (w 0xdf201cc1e50072 0x16fa0f2c5710096 0x7ac16f426184c2 0x1a6e29185ce8cf7)) (q (w 0x159a276c4ed0b09 0x209e2918ac314e6 0xa1a490cab50ac9 0x19440042878d12) (w 0x1432981108d13 0x194e03388b68223 0x28d6198833508f1 0x6ac119823f0045))) (q (q (w 0x21c14342338486 0x26a43894287830e 0xd6c51b49a9819e 0x2a86032878e9503) (w 0x271a55fc2e70479 0x1943b84b1187aa 0x1dc403387c8963b 0x30465238c6097e3)) (q (w 0x1e3a1c5c38b0069 0x1e0661a878107e6 0x1e42617c30b0351 0x34e64618d2380ce) (w 0x23c269fc42d0a01 0x9b42e04d4f8c3e 0x1f92136c4130aaa 0x30c3cb47c18f82)))) (q (q (q (w 0x1cc3ff4d519066 0x6a40088d1c9aa7 0x355e03287909a3b 0x4ba6adccff0d7d) (w 0x2e026aec0150022 0x1e325c0c56b0676 0x11d26afc78f0b0e 0x2a4c55e86dd092e)) (q (w 0xd6c4a24d6192be 0x24144394d638366 0x359603987fc90e7 0x359e35b80731029) (w 0x35a63c984b90f09 0x238a4bbc9771001 0xbda6b5c7d901f2 0x1bba6b6c5071a3a))) (q (q (w 0x130c35f4d6f91b6 0x1cc3f344c3898e 0x302c55e4d7190ee 0x1943be4d7380e6) (w 0x35de31884c29aeb 0x1e1a4eac2f913a9 0x33c4304d7980ce 0xedc24f4d7b918e)) (q (w 0x12dc5618939139e 0x1c004812e9afb 0x2c00a883e9aff 0x36061548506907f) (w 0x215a6c1c73310e1 0x1141ce4d85821a 0x34e32780d2873b 0x2a62327c1b31975))))))) (q (q (q (q (q (q (w 0x15d44604cbb885a 0x543604d87917e 0x1af26c4c0110016 0x362e008800b002a) (w 0x236c40d88951281 0x16f411483d09283 0x245c25c88e087a3 0xd542c68b809b1b)) (q (w 0x198e33182c89703 0x1ad2257c423095d 0x28041724d8f884e 0x7ac5744d918b9e) (w 0x364e0d98ca895d3 0x2f8a6cac0730ff1 0xcc4894d978356 0x1943c64d99922e))) (q (q (w 0x68c18d8c529b37 0x35966b288c09b3b 0x246a685cd0b0ff9 0x244a6cfc6230c42) (w 0x9c26d0c88703d6 0x19726d1c19f0346 0x14e4101413d827a 0x1e4c03388009b4b)) (q (w 0x1df407b87709b4f 0x36ae2918d909b53 0x1ff2344c6890f25 0x36b63118aa19542) (w 0x358624080bf1ac1 0x54008800b1039 0x362e4808d8a9b5f 0x36ba6d8c35b1219)))) (q (q (q (w 0x34745244daf91ba 0x20fe3c4883e9b67 0x36d63d28c0b151d 0x36de3dc848111ad) (w 0x1ec266fccdf0b7d 0x361c4624db98902 0x36ee08b82f49b0f 0x80a6dec0731179)) (q (w 0x1cc6054dbf8b0e 0x9ac6304dc182ae 0x222c08688e69b87 0x371e1f48c029b8b) (w 0x372646183f50f21 0x372e44581eb122d 0xfe41ff84830d7d 0x28be18d8a2e9b9b))) (q (q (w 0x2e4a040c08118a5 0x5dc3c64b93863e 0x374611382709b9f 0x2e0a6e9c0f910f5) (w 0x2aa43e64dd5874e 0x249c4f84dd7955a 0x36263e98d889bb3 0x2b6a6edc30b065d)) (q (w 0x37761a783a5163e 0x32ce65984c91969 0x32d63da848111a5 0x377e3b884030fb1) (w 0x21e263bcc7711a1 0x1f2a6f0c7a10902 0x32826f1c7950902 0x8ac02b4ca18792))))) (q (q (q (q (w 0x8ae0c18c1680af 0x353260bc4ff1881 0x26404b4c4189ea 0x2abe27a8aae812f) (w 0x1602565c1851595 0xd2c61d45818a62 0x269e28289a69877 0x13b244ac8951add)) (q (w 0x18dc26e44ed8a62 0x13ee27d897c89bb 0x101a191c6230645 0x61c50c440789ee) (w 0x13d627a86d889ef 0xbd2281c5031ac5 0x2dec44f46d99a0e 0xb3e27f82ce913f))) (q (q (w 0x1f8227fc3431875 0x2d3c6ee47e18c3e 0x11541a78b6a92fb 0x1dc222acc43087e) (w 0x347250cc7850976 0x141c6d94b6b8446 0x341e10e82069877 0x1fe26a6c57511dd)) (q (w 0x3dc6ba4d159a2a 0x2fe05f8aac9ac7 0xbba6b7c303153d 0x21ca6d9c0f104e6) (w 0x213a6eec30d0616 0xd6c46f484f861e 0x22426f2c4770ade 0x8a46674a35946a)))) (q (q (q (w 0x1e2c03388bc9bcf 0xe1e1c380349bd3 0x1ec43ea80bf0ff1 0x23c26f5c8cf1106) (w 0x945c84ded923e 0x5f460140258a8a 0x2b2e0238aca9bdf 0x31fa6f8c4031ad1)) (q (w 0x5b46f74df384a6 0x5b40be8bfc9bdf 0xc74129832e97fb 0x37d603387fe863b) (w 0x37de18180f705c1 0xbe46fcc1e305bd 0x37f602c862e9bf7 0x1e1a6ffc9270f01))) (q (q (w 0x260416746538ca6 0xb3e08184bb09f2 0x260633884f10fe1 0x1f526f4cde90ff1) (w 0x333a700c7f9155a 0x7f45f74e03831a 0x381e3d18bce9c0b 0x382643b8ac11169)) (q (w 0x12b421184b30df1 0xfa445e46f98962 0xeb60ff83ac9c17 0x15ea706c4df0955) (w 0xd6c4614e0f92c6 0x61c0c485ce9c23 0x1a6e216869a9c27 0x15bc23b8e11121d)))))) (q (q (q (q (q (w 0x38561c786269c23 0x385e51d821f1b7d 0xfa270cc3e91185 0x148c66b4e1b9462) (w 0x387e20989629c3b 0x23426c7c4311b1d 0x2a12710c7fb0a0a 0x2a1a59fc3a7167e)) (q (w 0x2a1a5cacb95028e 0xe9c2b88b3905d6 0x389603488ba9c47 0x369629a81a51b49) (w 0x389e4ba85050d6d 0x38a646785050ff1 0x38ae46985050ff9 0x2bce007812b15e5))) (q (q (w 0x38b619c833b07c5 0x186c2b089510b51 0xd3c1e58ada92a3 0x14dc29c85ba9c5f) (w 0x340619d8d009c63 0x14143c14e3387ce 0x38d6715824d1a16 0x21e643c85050fcd)) (q (w 0x217a71bca0114dd 0x1ffa71cc7e50a0a 0x266c5194e3b8a0a 0x53c4cb879d13b6) (w 0x254271ec14f0a3e 0x2bca4a8c5750a46 0x14143b94e3f8752 0xc0c5374e418f06)))) (q (q (q (w 0x5d439087bb0c76 0x14143ff89e5154e 0x38e40a7803910f2 0x132c1834e439c42) (w 0x65433386b30d5a 0xcd40c38277049e 0x286c4dc86030c02 0x27fc396875517b6)) (q (w 0x153c2a6871d13ee 0x148c4a88aa70a5e 0x2352183c5750c36 0x3b405944cb9c76) (w 0x17442f68465055a 0x132c4a883070a96 0x390c16c811d14aa 0x12ac25480f1071e))) (q (q (w 0x103c7158e3907da 0x104472081330886 0x266c71e863d132a 0x38840a789db132e) (w 0xb0c67940b39c52 0x1a5439882bd0b52 0x5ec3a1873f1aa2 0xe443c827f0b9e)) (q (w 0x15d40a78e390c36 0x38d452189d881db 0x2d441cd42ad8486 0x18bc17c86c90d1e) (w 0x11c139828105e2 0x173c199818503c6 0x27dc39c8aa70ac6 0x11e2ba89b90e5a))))) (q (q (q (q (w 0x3114183c5590bd9 0x27642538a1118aa 0x11c1218e35055a 0x3b471f8e270036) (w 0x10ec53f84cb0a46 0x388471480b30846 0x102c1f683d7092a 0x4cc2078e2b1c72)) (q (w 0x38f431e89950822 0x53c4ed89971336 0x53c71e840f1766 0x28042e74047932e) (w 0x1ffc290827f14de 0x21e409685051472 0x2ce0788e390072 0x51c05989f31c45))) (q (q (w 0x2c4c256842305f2 0x17646a089470c2e 0x276c09980471522 0x38f4207840b080a) (w 0x25fc0a789971336 0x2ce6a88668808f 0x13543e585050f75 0x20f2076c047029e)) (q (w 0x1344267871b09a6 0x276c4cb89df008e 0x2f541f14147829e 0x2a9c2e5838f056e) (w 0x1d5438189f70e72 0x15d4291861b0c02 0x1cb404585aa855b 0x2a9c50389f705f2)))) (q (q (q (w 0x152c1c083e3071e 0xb0c15685d10bda 0xab62ba85230c36 0x186c3008d430ea9) (w 0x277c4ed871b0966 0x15d471484cb0a46 0x27cc4cb8b791c42 0x134c4ca81471c56)) (q (w 0x389a15bc047029e 0x21e417c8e3f1856 0x12cc30d876b131a 0x2de4710857501da) (w 0x51c71589f3132e 0x11c0a784d3132a 0xcb411d89d88823 0x158c0d581b303c6))) (q (q (w 0x1d5438189f70a92 0x2de471085750a46 0x38a40a38e2b13e6 0x38e426989950996) (w 0xe042f68357132e 0x277c51984cf06aa 0x276c0a7804709a2 0x20aa15bc2b70ba2)) (q (w 0x5ec39082730166 0xe3c2528aa705e6 0x2634208887905f2 0x186c1b482b70ed6) (w 0x388415685750a46 0x51c71589f316f2 0x3b42658a331c52 0x1c6c26784d106aa)))))))) (q (q (q (q (q (q (q (w 0x134c4ca89df13b6 0x12cc4cb8e39029e 0x2cc15e42b7808e 0x21e4179817b04e6) (w 0x1c8417c83030d2a 0xe3c2528aa7140e 0x15d415682b707c6 0x38ac5bc8e210a46)) (q (w 0x28cc4f98e29028e 0x265471c84b30996 0xd544cb871b09a6 0x11c26784d113b6) (w 0x11e07689df029e 0x15c2076c2651a39 0x11c4bf414799f2 0xab66908018808f))) (q (q (w 0x11e0a7816d008d 0xeca0a7c1991c05 0x56a0ccc3e7000e 0x6440a742b78132) (w 0x646527843e829f 0x327a1b4ce311755 0x10465108209033a 0xfaa265c1fb159d)) (q (w 0x11c49b44cf8766 0x2b0403387848a0b 0x14860238e09008e 0x16ae023810d0939) (w 0x1d3a300caa90dca 0x186e02381030606 0x16fc2aa858b1851 0x316c3fe458b8b82)))) (q (q (q (w 0x199e02389388c7b 0x55a334cd4d11e1 0x29f2347c0471342 0xd245d046ad8b0e) (w 0x1fb41f987fc8e07 0x1ce64c382e48e37 0x1dea39fc67105c1 0x3342415c78b0366)) (q (w 0x1884462483d8016 0x19a447a4879916e 0x24de0fd818c8cd3 0x24e61e983c91389) (w 0x21b24a8c24317c1 0x23d24bfc90d0366 0x1d9a4cacd9f1a9e 0x141437a4767808e))) (q (q (w 0x26860238a94932f 0x3b2425c84b0fc9 0x5b460140ed84d6 0x55e0238156938b) (w 0x1452239c04708e5 0x11c2884515808e 0x259602389648a23 0x127224fc047093d)) (q (w 0x11c24d449d808e 0x144e02385128937 0x11da287c0470a1d 0x11c23c4477808e) (w 0x11d6023847488f3 0xf82250c0470941 0x11c54943e1808e 0x276e0238aac93b3))))) (q (q (q (q (w 0x18724b0c04712c1 0x11c561461d808e 0x257e023895e93bf 0xd9a3b4c0470ed1) (w 0x11c5a34367808e 0x28060238ad093ef 0x2c62503c0471579 0x11c5a24a1b808e)) (q (w 0x1bee02386fa94fb 0x8a549c04716e1 0x11c06b4023808e 0x24ee023893a81af) (w 0x11723bbc0470eed 0x11c3b0445d808e 0x251602389448ec3 0x2b1a54ac0471619))) (q (q (w 0x11c4084aad808e 0xc8e02383229023 0x1d3a55ec04715f1 0x11c592474f808e) (w 0xfde02383f69587 0x1572563c0471a79 0x11c32b455d808e 0x1f8602387e08caf)) (q (w 0x2cca180c0470601 0x11c4134ad1808e 0x29ae0238a6a904f 0x35f2119c0470465) (w 0x11c4b84af9808e 0x2c360238d6092e3 0x379258cc0471aa9 0x11c6eb4b25808e)))) (q (q (q (w 0x2d160238dea9667 0x2d5205fc047017d 0x11c6b94b47808e 0x2dc60238dc096ab) (w 0x28d2562c0471589 0x11c7084a35808e 0x2d2e0238b4a9743 0x1be2560c0471581)) (q (w 0x11c70046f9808e 0x2eae019891c808f 0x1ffc5d9c06510a5 0x5b412f8bd58f22) (w 0x2f6e48284ff04de 0x3e441786e5093d 0x1f6c0b688e50ffe 0x241425984e31386))) (q (q (w 0x2ea2372c38f115a 0x2ea62078a330bce 0xf9c5d486e50e3d 0x241446a886f17b6) (w 0x1ffa372c40f115a 0x5f46914bdb82da 0x5b43ff86e51186 0x2f8665e80228dcb)) (q (w 0x1a462dc23d0045 0x33ce36e847699a3 0x2ce41980b30fc9 0x103c1f38e311a01) (w 0x186e25f861a99f3 0x3212690cbb107cd 0x32145f04d3d82da 0x2f861ad89430a8e)))))) (q (q (q (q (q (w 0x1d3a6a0c0730045 0xc0c441474f8206 0x1cc3f54d438faa 0x353e4cc86369a9b) (w 0x300a6a8c71f1805 0x354428d859b16f6 0x271c011817d0066 0x38b46014d5182da)) (q (w 0x154c2dc851f1386 0x5b40be80231aa2 0x30ba6a8c32f138e 0x15542df8d4f0452) (w 0x5b45cd851b1386 0x30be19584ff02ea 0x2f841ad86db08f1 0x17b4232854b0846))) (q (q (w 0x298c68e85dd0562 0xcc01c8a25047a 0x37a44cd841502ea 0x30bc28f8def0046) (w 0x5f4195817b0166 0xf52232cd5102da 0x36d2531c0331822 0x1fb46058877027a)) (q (w 0x298c01c846510ba 0x5b417c8def0046 0x3544195817b02ea 0x3544617871f0dca) (w 0x266c7178a32827b 0x179c28e85190b76 0x34f42e0413d827a 0x8f401185e9065a)))) (q (q (q (w 0xb4c19685bd16d6 0x4f609e85e9059a 0x103c3c48e250045 0x32fc718826f04be) (w 0x3534447413d827a 0x14764e1851e88cb 0x1fb43d28d6f10ed 0x1f522f3c8c50f92)) (q (w 0x1e2644187f9153e 0xcbc531c5e90b79 0x304610f822317c3 0x30443328c451621) (w 0x318465f81bf047a 0x1ec2588c23f0066 0x260c22e47898f12 0x19744e7849c9307))) (q (q (w 0x103c69d8cde9823 0xe461c885ec985f 0x1ea43f880bf10f5 0x1b7423c842d0f9a) (w 0x151c386870b12aa 0xd6c2a5823f0356 0x95c2f3800d0722 0xe40598789185e)) (q (w 0x5ec51283250566 0x271c17c816d02ea 0x7f40f18cbf0066 0x95e372813d1622) (w 0xe4616982cd1839 0x32fc1c882570479 0x1cea12bcb1118fe 0x8a2f3c1571552))))) (q (q (q (q (w 0x10b463e473b80ca 0x35746b64789905e 0x2c463138c02905f 0x1c7c25984fd13dd) (w 0xf9c1ab838f1752 0x321471683e91c62 0x2cc09e817d1806 0x33840bd816d0dca)) (q (w 0x8c09ec16d02fa 0x32fc5b585bc9753 0x95a617c5e916ea 0x20da12bcba904be) (w 0xb345d4cd8b0c3e 0xb345ba4c4585a6 0x337e632831118ff 0x1ff4436878911a5))) (q (q (w 0x1e2630f88e30fb2 0x11442bc82970625 0x17242e78479097a 0x2694291849d0ac6) (w 0x24444e78a73143a 0x2b240e1865d0cbe 0x245c41b842d01f2 0x1ee440088d71236)) (q (w 0x22bc48388e70fba 0x3114197830b106a 0xc444dd83908627 0x1e2418944bd98ca) (w 0x34046a243138166 0x65c31384ab0876 0x322462a88c51736 0x20dc484863700ce)))) (q (q (q (w 0x12c20cbc7931002 0x158c1c785f11a5a 0x10ee5398a1d0ace 0x8fc38b81ab00f1) (w 0x1c14547805f19fe 0x70c291843b0cba 0x1ed43c788d3121a 0x1ff44538d8b1226)) (q (w 0x65c30f882d0fb2 0xcbc18582eb0626 0x7ec0fa84bd188a 0x5d411e81e303fa) (w 0x5ec0b6825702fa 0x337c0fa84bc832f 0x246430f891d0627 0x1ffa0cbc257032e))) (q (q (w 0x7d44da443b9a72 0x31946338cdf059a 0x1e2448c44bd91ae 0x2c9c32e45f18c3e) (w 0x245c547842d0a46 0x200446b88e71222 0x17442ed891d0f72 0x7ec0978091056a)) (q (w 0xbcc17880f103fa 0xb042a084788e0b 0x28744bd89a50b9e 0x10b4564865d0cbe) (w 0x235c43888e71222 0x24743ee87b91002 0x7f40a345418166 0x314c2ed882e8e2f))))))) (q (q (q (q (q (q (w 0x9cc38247899376 0x1c5c3c488370a82 0x37f43a5454193e6 0x28742e786410862) (w 0x2a3c4c4865d0036 0x22bc41a80f10256 0xe3c23586408e0b 0x231467f88190e96)) (q (w 0x27ec32e8067151e 0xbd44c481e30036 0x9cc14487051646 0xa4c4578835123a) (w 0xd5c1f58cc088d7 0x158c1c785a10a86 0x197c53987070ace 0x3c40f18a8f0cba))) (q (q (w 0x148c23582f305e2 0x3422235c911123a 0x235c235891703fa 0x1f743dc87931002) (w 0x5f40ba883713a6 0xcac0bd816d045e 0x2dd2235c25904a6 0x26ec54385db1a3a)) (q (w 0x5d40b6854108d6 0xcac196825702f6 0x27cc0cb825904a6 0x17d42f980a888d7) (w 0x6c32a8a1d0b96 0x63c29182c70cba 0x4ac48989a9151e 0xbd4684827301e2)))) (q (q (q (w 0x20b42f782f1176a 0x187c45488ff114e 0x15f410d87208257 0xe3c0ca8567060a) (w 0xb1c40c862d00a6 0xaf4460803d01e6 0x19743468067151e 0xbb40c789fb0036)) (q (w 0x229c41682730512 0xa4c30f88a911fe 0xb1c347421b83c6 0x17dc2fc80a9035e) (w 0x6c32a8a730ac6 0x4a45478bcf0cba 0x148c10d82f301e2 0x78c0fe81fb1226))) (q (q (w 0x234c6c5890d0256 0x21b445487b50f1e 0x1f643fe88a711fe 0x187c2f88919105a) (w 0x5f40ba89f308d6 0x5ec0b680b304ae 0x964129832b0486 0x7d411640a9832e)) (q (w 0x120c24286be8257 0x144c1e185ae832f 0x86e1fc86f50e5a 0x8b61f784b70a25) (w 0x1ad21e1c0b90c5d 0x23921fcc4470112 0x255430e4447874e 0x150609185ea88d7))))) (q (q (q (q (w 0x25c22d0c5050ea9 0x141453b45eb83c6 0x17ce0f58a008be3 0x17de1c1837f1509) (w 0x24622fcc6231619 0x1c1631186211756 0x2b3a10ac2150c61 0x273c24d478983fa)) (q (w 0x10b44d048198dae 0x9fc07b89a8905f 0x268621684a09213 0x2f72155c2ab0c2d) (w 0x7bc21249d39c6e 0xe3c2b549fb8942 0x2a3e1e483ae94ef 0xf9c03f804900ad))) (q (q (w 0x15e6878b148093 0x824564c0071985 0x2b265648206962b 0x2bc2593cba70bd9) (w 0x2cf422e4af197ee 0xe3c4d04b3d97ba 0x2f3e04c8b56974f 0x2fd25fbc2410045)) (q (w 0x2bca0ccc3e90332 0xb8a579c207009e 0xb0210cc2190426 0x17642f64bf584fe) (w 0x13862ec84e09983 0x2bde2698af709c9 0x6600980170031 0x1272102caf30409)))) (q (q (q (w 0x26ac30b4af3885a 0x340621684789987 0x21ea696c0f1140d 0xf3a2f3cb330bce) (w 0x133a599c5871292 0xf1c06e44cf800e 0x14143964d398ad6 0xd642a14d3b8b62)) (q (w 0x353636e84789a7b 0x277a6a8c6950c39 0xf7c23c45cd8b9a 0x3e455643df8942) (w 0x357620985be9aab 0x1da22d0c5a11319 0xc3c17a4a419482 0x1a2e34582069ac3))) (q (q (w 0x35b6185830d1369 0x1da26b7c2cd065d 0x100c3334d7394ae 0x367e07c8a069afb) (w 0x299e342869514cd 0x13242b98ad511ad 0x1cdc28985af0966 0x9342018a670dfe)) (q (w 0x1f2c05b81690f06 0x188c093815f02b6 0x144c25d86a09b6b 0x265c350c4030c46) (w 0x36d44638d350c46 0x210c42f81b30072 0x1f2c0598d9e932f 0x188c3f7817302ee)))))) (q (q (q (q (q (w 0x36d6421899719c2 0x370606280f3140d 0x7b45248b7911a1 0x29ac44888cb03c6) (w 0x27cc6a882c104e6 0x37045158195048e 0x205c46582c5058e 0x1bc0d9859f1122)) (q (w 0x5cc3e580731166 0x2d4a6e0c1770f4e 0x144a4a8cc6512a2 0x235c2648b471b9a) (w 0x1a4c341897912a2 0xafc0788cff0d22 0x1e9c0598dc10d1e 0x231c0b981770f96))) (q (q (w 0x1fbc670806f1b6a 0x232c01c8623132e 0x217c0d98891102e 0x154446449519086) (w 0x13e22a8c8cf12a2 0x33fc69249518972 0x265e1bb848300de 0x144a692c0a1051d)) (q (w 0x50c4214db58806 0x199c4cb89d88287 0x1f2c4648623140e 0x2b540b9817d0966) (w 0x50c16982cd16d6 0x205c46587a70166 0x54c42188cd1122 0xe4188855118fe)))) (q (q (q (w 0x34d20a1c55105aa 0x12cc3334817849a 0x2dd2448c03915aa 0x100c44889978446) (w 0x1e0c0b688c90c46 0xb4c16689b502d2 0xe418881430fde 0x354415d41438aa2)) (q (w 0x1e0c0bb80b29123 0x1a541268817057e 0x210c42f861d14d6 0x235c30f85510586) (w 0x6cc46748178286 0x205c6a8c84310be 0xbc41398890902f 0x187c2a882c310be))) (q (q (w 0x354401c814311ae 0x1544194881703c6 0x185c2ec81328287 0x12ec24f45518a3e) (w 0x5c458280b2902f 0xc4455148918072 0x12ec46b88c7160b 0x36d469a4d518992)) (q (w 0x1e0a635cc6b1aa2 0x16ba534ca6902ee 0x30662018db51832 0x3194121825d0f06) (w 0x235c52481f50dfa 0x2cc0bd88c914d2 0x9cc44887cb18d6 0x217c01c82bb057e))))) (q (q (q (q (w 0x1cc43b3897b0286 0x22464af89790ed2 0x314c12c85db1369 0x33b42cf831118ca) (w 0x2f4c4dc4c6b8586 0x34dc197824304ba 0xb0c4688c6b11ae 0x31ae59d82c097a7)) (q (w 0x1e9c3f780b3155a 0x217c34c817b02da 0x33b601c822f05b2 0x12cc2e18b69154d) (w 0x12f42ba898d0c06 0x2ab416088c701e2 0x1fbc05987cb1aaa 0x5b40ba82f90f4e))) (q (q (w 0x2324676832f02f6 0x1d5444882c317a6 0x25ec3988a570c72 0x1d9c3b4895f0a0a) (w 0x234401c814310be 0x188c05488c8897b 0x314a3d3c0390286 0x1e9c25e48918bb6)) (q (w 0xc4467e44bd91aa 0x33f25b4cce703fa 0x12f45e9c1fd19ce 0x33b601c859f0286) (w 0x904381802d15fd 0x129436c8a8f02da 0x27cc51c857112ea 0x33b451781491272)))) (q (q (q (w 0x2ed411e8b7504ba 0x7f45b4898f05e2 0xe40a1859f097a 0xe44ab8142897b) (w 0x2dba49cc4bd0356 0x2b544638241172e 0x36d445984b30976 0x235c0bb878300ce)) (q (w 0x1f2c0bd88c914d2 0x281c37a80b302e2 0x167c3f787a70a0a 0x12f40d580390286) (w 0x1e0a534c0f11272 0x5b40b488c90d42 0x231c3d3895f12f2 0x1a865348039024e))) (q (q (w 0x314c1548cf71a39 0x148c467478383ea 0x1e0c46b85750ac6 0x23543d3876914ae) (w 0x1a8417982f503c6 0xe40a1859f119a 0x35ca350c93911a2 0x1a8418888d70c3e)) (q (w 0x29742b147838072 0x235c2ba823b03c6 0x6ac49c88d10622 0x1a8434c8783097a) (w 0xe416c8143045e 0x12f60d188908287 0x1a660a1803311a5 0xcba350c6cf12bd))))))))) (q (q (q (q (q (q (q (q (w 0x7d463083911ada 0x8f412f88cd03fa 0x50c469803904be 0x2dd401c47838d32) (w 0x13240b987ca8f4f 0x2324333803311ae 0xfb40a188d3083a 0x1e0c42188b30cda)) (q (w 0x19b65948ce0883b 0x12e4448c03311ad 0x338249cc40f1192 0xc4426b4a5d824e) (w 0x8843d344d78072 0xc3c0a881670346 0x235c22c84c90f96 0x19b452e84d70956))) (q (q (w 0x199c2598939118e 0xfb43c188430072 0x104c44988cd1462 0x234c20e840f1192) (w 0x1a40bc41678286 0x26d46b68d6e82f3 0x234a20ec5b50aaa 0x1e0c421814302f2)) (q (w 0x68c114899682f3 0x5e42e085bf083a 0x22cc0b3814311a6 0x59c1f381798072) (w 0x59c0a188d31762 0x127a20ec6990ab6 0xe3c46389f101e2 0x2dec0af816d05ea)))) (q (q (q (w 0x8dc67081e307ce 0x9ac6b688cf0366 0x5e4421885f0782 0x25b401c85c10486) (w 0x1874342814311a6 0x1074468895f0dd6 0x349a01cc78302ce 0x152c0bc87691286)) (q (w 0x233c42f81b30072 0xe63c1884302ce 0x224431082571191 0xe601c814311a6) (w 0xbc20a1c3951481 0x199a0b3c2f30f7e 0x5b405941798972 0x128222cc17b083b))) (q (q (w 0x2174435842d072a 0x5b442544d790c2 0x2c5a336c85d02fa 0x1ad234cc3e70792) (w 0x2bac04284450082 0x743758af908ba 0xddc07b8a0712be 0x1afa35ac66713b2)) (q (w 0x1d4a3c1c47d08fe 0x34145d647a78d42 0x12942e882f30652 0x1f2e0ce81be8f7f) (w 0x1c641048a2118be 0x2ac441388688e33 0x317c236861510e2 0x1efc1738bc5145a))))) (q (q (q (q (w 0x219c0ad8a510e32 0xe3c2e8886f10b6 0xec40f1886b094a 0xa3a1d8c3c9009e) (w 0x81c38481a3056e 0x13c25283b10416 0x56c0b28a1e8763 0x1c9c0148bc48e33)) (q (w 0x34bc04047bf92ae 0x368a421c1a30d16 0x185442187bf0b0e 0x312c1478bbb18ca) (w 0xbcc04c8b5310b6 0x2e8c41c45878622 0x13c0fd83eb1073 0xbcc04c8b9d0b0e))) (q (q (w 0x5a43bd831116a6 0x34bc57f458782ca 0x2a340d1868b1886 0x1efc1d388388d17) (w 0x289c279834b0d16 0x218421184b1151a 0x2e7401c84f508ea 0x2dc42d8099051e)) (q (w 0x287c36a81690ef6 0x1e7c5bf8b470dea 0x5b443184c90c42 0x161c438815f0f86) (w 0xec2345c86f02ca 0x12c4513885d147a 0x2184211835706b6 0x13d423a847710d2)))) (q (q (q (w 0xbcc17c860510be 0x1b5426480b70d16 0x2d1c37b89b10dea 0x18840b2879f16fe) (w 0x57c3e1816d10c6 0xec62c3887110de 0xec417b8bcf05e9 0x2184081849e8763)) (q (w 0xd5c1f58a3d071e 0x215c36a86e308ee 0x161e019887089eb 0x1efe310868b90da) (w 0x20e65bf851112ca 0x11da27ac4f50071 0x1e7c5bf885f194e 0x210c27a885c9087))) (q (q (w 0x2dfc0af87c3016e 0x20e437a86d50762 0x5b443181650f3e 0x56a27ac1690ef6) (w 0x20e65a483b18762 0x120428a89ad0add 0x13d461387c29087 0x15a4430815f0656)) (q (w 0xfac1d88a21147a 0x26740158c5f0482 0x4d21d8c00702b6 0xec4004800702be) (w 0x644254484b92ae 0x97c0b68bdf13ea 0x212c1d38b7b00fa 0x29ec6844191847e)))))) (q (q (q (q (q (w 0x27d455589f309de 0x7f4523825f1836 0x57c0b68169026a 0xe8c004800710ce) (w 0xb41f583e9147a 0x199a09ac3b10322 0x297a0c8c6210992 0x2984426866508da)) (q (w 0x6ee0038a210376 0x6ec438819118e1 0x12941f681190f86 0xb41f583e9166e) (w 0x4d41d880071442 0x1996651849c8377 0x2ac428986f50dc6 0x309c438816d10c6))) (q (q (w 0x219c1f6846d079e 0x1f0c64580f110b6 0x8fc01c8861022e 0x2cdc016824105d6) (w 0x6ec09a8007024e 0x148c437484b8762 0x127c3748a570ace 0xf9c1e5838f184e)) (q (w 0x78c175884b00ae 0x1f0c01688690482 0x49c08b8861166e 0x3c409a886b0376) (w 0x2e7202bc0070762 0x3c025815b02ca 0x15c41c8acf0822 0x8243e58a20826b)))) (q (q (q (w 0x4d41f5804f0377 0x15c56780571072 0x4d602b8ace809f 0x273418186230d15) (w 0x1b8c31d86f505c6 0x199443084bb0dda 0x215c42f88610976 0x20e409080f103c6)) (q (w 0x7fc40481150f86 0x31c402b804f026a 0x30f427a411587da 0x32ac1d8c86102be) (w 0x4540ad816d10c6 0x456027885b10ce 0xec2208c103102d 0xbe452243b182b2))) (q (q (w 0x12ec30d874f10e2 0x13d643188610f86 0x13d408983b102b5 0x78c41c885710c6) (w 0x2dec02b81ff1012 0xf9c2b483a3071e 0x5b40278135022a 0x15e0f18ace809f)) (q (w 0x146c27285190719 0x456679895e8227 0xf1c5b6413586b6 0xe8e31187be871b) (w 0x218c5bf81650f3d 0x293c62143b182da 0xfd41d8893a878f 0x21740b688630746))))) (q (q (q (q (w 0x26da027ccad009e 0x12aa1d1c3fb0802 0x26821d8c4a918d2 0xeec27644f58dd6) (w 0x15ec21688188c37 0x1a2e6b985668ccb 0x1efe3ff89a710dd 0x1f2e471810d110d)) (q (w 0x205e2a0820116b1 0x19ea41cc02b06d9 0x9fc42381eb14b6 0x23b42918863047a) (w 0x89410f830d10fa 0x23cc1c788ef05f2 0x152c2de89949097 0x1c1c4238d930d16))) (q (q (w 0x224629185670e3a 0x1a2c16f85f50b95 0x2244095887d04fe 0x27fc390863b11ea) (w 0x4ae29185670e3a 0x174465089f90b95 0x218c095896b0c32 0x8842b3871d13fe)) (q (w 0x212c1c781e30446 0x23bc47988ed0a46 0x1a541618be28257 0x6cc2b38721065e) (w 0x2dd4423887d03d6 0x148c0d18863047a 0x23cc1c7812b11da 0x94c095c84b11de)))) (q (q (q (w 0x159c31a89588443 0x148c110884703d6 0x218c5ba88ed10fa 0x212c0958243043a) (w 0x23bc0d1838f11e6 0x8860d18b748257 0x28744bd87070521 0x25640d9867f0d02)) (q (w 0x218c47688c904fe 0x23bc110887d03d6 0x88610e82250486 0x23ca148c3571771) (w 0x148c47642218442 0x23bc423822111e6 0x2b640c5422184a6 0x148c4748899158e))) (q (q (w 0x179419745f583d6 0x2b1c5f088f08c6b 0x17d4011823d03c6 0x148c431861511ea) (w 0x2b6404745f591da 0x15cc111823d108e 0x218c47686350bea 0x364a047c8ef0442)) (q (w 0xc7c4a18995160e 0x211c32b867b0d4e 0x218c11e88ed04fe 0x23c17c8229043e) (w 0x2652047c22111de 0x30bc2f282230c2a 0x68c1868b6116ea 0xa444a245f5833a))))))) (q (q (q (q (q (q (w 0xa4642381b30a06 0x8f4148450383ea 0x23b446485f50a06 0x23bc047887d10c6) (w 0x23e47982210256 0x3552095c27f1401 0x261c6fb422198fa 0x257a148c27f1586)) (q (w 0x111421c45038c3e 0x24622fac47708f2 0x79231ac61f0dca 0x5ec3db41e5874e) (w 0x5a420f467b91e6 0x1c8605e8ac08e3b 0xe961a783a515b5 0x10fc04d809501dd))) (q (q (w 0xd240188b4305ae 0x5f43c840318696 0xb5e0b68a74812b 0xc5c6dd484b82fa) (w 0x224622d8bd8862f 0x224e2568a030961 0x1fca459c3f30fc1 0x23b2463c7fd0c46)) (q (w 0x12043b748c993ce 0x27646528474919b 0x340246bc767134a 0xf3464c493986b6) (w 0x261e65a88f0879b 0x22d24cbc34f1521 0x25dc3f9499d964a 0x1e0466588f092ef)))) (q (q (q (w 0x269e12f8cbe8f03 0x21e24e6c1770f61 0x188440049e78066 0x1204061847693f3) (w 0x290664485589407 0x7d4522c391065d 0x13f252dc23d07aa 0x318452d4a5d86ae)) (q (w 0x29a62aa85c094c3 0x2ac60a2836100a5 0x2d4c51781490db1 0xfaa36cc3111492) (w 0x27c44c6494f929e 0x2bae58e87ba95b3 0x1cfa4e2c9c5116d 0x28744c2864105f6))) (q (q (w 0x2bfe21686008e7f 0x38c231ac6351239 0x136c5cb4b07881e 0xc560d1831489b7) (w 0x330a2cccb6f0b32 0x56a58bc34b0bb2 0x14e45b54b25812e 0x2d260fc8c0e9653)) (q (w 0x2d1a1a6c34d09fd 0x188c6da44ff8c42 0x2c5e1a98b16968f 0x86a1e9c3d31c5d) (w 0x38c42cd421b8c46 0xf3e4dd83ce8b37 0x25f25acc15316e1 0x6a441e497d9572))))) (q (q (q (q (w 0x19de0c286768353 0x165a018c1a10061 0x188456245978b32 0xfe619a83f88b33) (w 0x205a41ec3351b1d 0xd1c58b4817801e 0x79600981e4868f 0x2d2a018c3430061)) (q (w 0x200c1f34ac58c46 0x40c3e748039252 0xc444dd8c3a962f 0x2da62788dd29697) (w 0x2dae3ee861f0fb1 0x1bee1f985750df5 0x24ec6db81911bc5 0x20040b4879296db))) (q (q (w 0x27625b8c07300d2 0x266a5cec93b1966 0x52e6a786370296 0x12046db84b90f51) (w 0x141a5d1c5150a26 0x2f44304bad945e 0x5dc01a4bb98f52 0x43443b403581de)) (q (w 0x199a5e7c7ed116a 0x31cc4734be192ee 0x27e64fc87f29837 0x50a613c0bd140d) (w 0x236445b88ef0cd2 0xa541434c2f932a 0xcba61dc2c1057e 0x1ad2410c6191042)))) (q (q (q (w 0x2f843f946b58976 0x11ce1ad847297c3 0x2fce2568bf30961 0x15c261ec29919c9) (w 0x343a634c56b1652 0xd5c3324c71881e 0x19961f383e9071e 0x255c08f802d1921)) (q (w 0x251c4e18bde92af 0x31ce6d888c0928f 0x31f643480cf0ff1 0x2fde0d581b317ed) (w 0x324612e82cd1961 0x11d443480c30f61 0xfcc4434c9988e6 0x96e12d8a689947))) (q (q (w 0xcce1dc83331525 0x33c4ed4ca587c2 0x14541f88d28994f 0x33e428e4cad8a22) (w 0x32be65783e88a3b 0x126a3a6c6710e99 0x15cc3f7842d14ee 0x1bac4c686070ff6)) (q (w 0x187c28287550a06 0x31ac4174a778ffa 0x6cc3f287ef0166 0x5ec34a87170046) (w 0x1f944f98a7705f2 0x1bac50d87e70966 0x14143aa87ff0a06 0x187431d89c30fe2)))))) (q (q (q (q (q (w 0x139440087fd0c3e 0x1fac27187bb0ff2 0x36cc34d47178fee 0x158c0f187ef105e) (w 0x1c5c3fd863d13ca 0x286c3f38a7705f2 0x1d5431d8a73143a 0x141430e89df0dd6)) (q (w 0x12cc3fe861f0a06 0x139440089c30fe2 0x1fdc3f584e30f76 0x95c3fc89f30ffe) (w 0x15ec072847889c7 0x16e42ac40e5885a 0xcc2ac457b870a 0x26446c843438686))) (q (q (w 0x24d433881eb0c02 0x94c01180b3062a 0x8740b6817b02fa 0x148c7054717885a) (w 0x2e3c27484b30e2e 0x94c6ca80228e2f 0x152c38b8b0f02da 0xd0c27283810af6)) (q (w 0x6945c7819d0966 0x94c4a680228e2f 0x1c5e38b816d02fa 0x98c129873b0f09) (w 0x1c5c0b6873b8fe2 0x222238bcb8f09a6 0x1ba424f8103062a 0x9546a087fe8dd3)))) (q (q (q (w 0x1b343a98cf102d6 0x8741eb83950dd2 0x134c47289190966 0x5ae5c784e90fb6) (w 0x386212ac26305ad 0x1c5c487891502d6 0x13941c085530af6 0x6945c7819d0686)) (q (w 0x10b459e416b8072 0x22d443b87c910ba 0x87467a816a85af 0x954429416b844e) (w 0x2f74624425584a6 0x10b422e86e713fe 0x18521a1c3d7189e 0x89611282270bca))) (q (q (w 0x10b422e89d108f1 0xfa41ab873b044f 0x2bac16c834305ae 0x5ec28d816d0166) (w 0x8c11285ed0ba2 0x13a4259826304a6 0x2e3c269825502d6 0x89610e831482d7)) (q (w 0x1df4011816d11f1 0x5ac112826304a6 0x19c43e2416b8072 0x13c443d822581f2) (w 0xb5e608815684ab 0x29ba1a1c1eb12e1 0x19744c28d1715be 0x2f722bdc65f12f6))))) (q (q (q (q (w 0x28744c28a6f1496 0x1b9e4cf89da8ce3 0x1732374cd8510c1 0x1c5e216882f1676) (w 0x150a39dc25716d5 0xabc1554025804a 0xd840db85488557 0x15bc4e8845c855f)) (q (w 0x2cec4b04543885a 0x12345734753940e 0xefc2b044898912 0x71c2a243b7876e) (w 0x148c44148f9839e 0x31444354991910a 0x27460f58958933f 0x17de3a385f706a9))) (q (q (w 0x24ea1c5c1df0715 0x152c5d2474787ea 0x10b408684a093cb 0x23bc4648bc09437) (w 0x338c4654a4b91e2 0x14cc29688db1206 0x1fc434d87fa9197 0x24ec64e4a778ff2)) (q (w 0x18846cc4ae792be 0x132e00384ca961f 0x180c2d782990429 0x2cee6f3856c842b) (w 0x2cf640087610ff9 0x23b2554c0bd1551 0xcac1ea4b8f9b72 0xe2e1c585ec974b)))) (q (q (q (w 0x291c12f89f317dd 0x120401c4a4783fa 0x62466b88289783 0x32fc5304bef830a) (w 0x6ac3474a618bde 0x5e631081788d1f 0x3046147811f056d 0x2764624cc7911a9)) (q (w 0x12ec627c8f30e0a 0x23940b6816511e6 0xc2c0af8c470fb6 0xadc6254c119822) (w 0x312e60882e705da 0x29ac628c1b3121d 0xcbc1218c6b90de 0x5b447987051896))) (q (q (w 0x214c60881e305ce 0x313a5eacbd505cf 0x355447284ab0966 0x1c14235886f0f6e) (w 0x5f40b987db11e6 0x2740508bd502ee 0x299a5eac2e70ffe 0x90c05e861d18a2)) (q (w 0x214c17387ff065e 0xa3c1518b5710de 0x2544794a6797aa 0x299c382809580ca) (w 0x299e17387ff10a6 0x299c3db817714e9 0x1eda533c2e710a6 0x281c05e8a7582ee)))))))) (q (q (q (q (q (q (q (w 0x1c146ab80f110de 0x299c17387ff10a6 0xb9c3ff8853012a 0x1940bb8790812b) (w 0x5943ff42e790a6 0x5a43c842e785ce 0x257c4bc8b4714cf 0x2394582891c97ab)) (q (w 0x1f6a582c4bb0992 0x2f545828c1182be 0x5b44794bd58e0a 0x246404a8bd51897) (w 0x16862d0891497ab 0x13241798cab05f2 0x22b4482891d1a5a 0x26fa628c7051232))) (q (q (w 0x31463828c511a5a 0x1c146288d9f11c9 0x5f40b988f30fb6 0x2f403987911186) (w 0x214c5ea87ff00ca 0xb9c3db809510de 0x31460b987da97ab 0x2554472886f1aaa)) (q (w 0x1edc0b487ff0c3a 0x214c1738d57193b 0x23cc5828c4e9963 0xb9c65887ff02da) (w 0x29a2582c7db012a 0x29a6479866707da 0x1e44582815f14e1 0x2c1642982e7193a)))) (q (q (q (w 0x31244ec84c91755 0x5f41738bd511e6 0x214c20f81730fb6 0x327608e8b02883f) (w 0x1f6c47984c914d1 0x9ac4df891d193a 0x2c1404a82f31bba 0x2dec3844a6997aa)) (q (w 0x29a420f8c71081e 0x2c145ea809505ee 0x1ffc613886e812b 0x2c1417387b7024e) (w 0x2bda04ac09501e2 0xcc31a42e787d2 0x2f5404a870511e6 0x1c1442588f2812b))) (q (q (w 0x212c429441f90a6 0x29a66aa8bda9097 0x107c437872114e9 0x239404a88890ffe) (w 0x1c8642987ff1aae 0x23cc2018ad11821 0x2394019891914ce 0x2bde390884b083e)) (q (w 0x23cc399816518f1 0x212c4728af7123a 0xc5c44af78e42 0x10044ec8445086e) (w 0x1ddc5688c4107f6 0x5a43ed87910976 0x257c375890302be 0x111413e84368007))))) (q (q (q (q (w 0xfec20085f313b2 0x40c25d8ad11882 0x57c0b487db0f22 0x257c375886f1206) (w 0x1c8457b88e50006 0x107c04a888910a6 0x2b42001c84b11e6 0x1f6c25d877707b6)) (q (w 0x1cc001427d82be 0x9f43ff440190a6 0x212c47980030802 0x25444488e5083e) (w 0x214c1eb871c8007 0x375213ec8531aa6 0x24144f981e583ca 0xc13e88c3012a))) (q (q (w 0x22240f58c6a8007 0x9f648a88f30e0a 0x1f6c172813b05bd 0x18402d815f09ee) (w 0x261413e8249048a 0x23cc627870513be 0x38443789031156 0x5b4444891503d6)) (q (w 0x214c5d987ff0006 0x295c4904003812a 0x5f4479405b8ed2 0x2b0c62840618e0a) (w 0xc533413b90de 0x1ffc235813a8493 0xc3c880610492 0x29d4001c0951112)))) (q (q (q (w 0x214c0b28a7080c3 0x1843c880030f6e 0x12d41f886be8007 0x8b40cb89d91276) (w 0x1282030c95f12f2 0x1bac0838a07010a 0xe3c559408592be 0x1cb44ea85ae812b)) (q (w 0x23cc3828505189e 0x59411e82430277 0x1e4448c84030006 0x9260b688f302d2) (w 0x313c12884851aed 0x22ac418813b0e8e 0xbfc17d87b71206 0x23cc38284031112))) (q (q (w 0x2f7c1d284208277 0x9461d38b7b199a 0x2b44472813b1186 0x9240fe84030e0a) (w 0x57c3ed816d11e6 0x24640b281690f22 0x1b645ba413b8006 0x4b2124c1fd18ae)) (q (w 0xdf44948947013e 0xc0ff88ad120a 0xcbc52181d2813f 0x92404f825d047e) (w 0x27e00189f30ae2 0xc482825d1489 0x1ffc04f88c31a46 0x27e00189f31866)))))) (q (q (q (q (q (w 0x281c0ba870511e5 0x1edc25680bd01e2 0x1ffc04f817109be 0x2c9c21d409f90de) (w 0x21cc0be85db059a 0x1c144798cf71466 0x74e00188ad120a 0x74c50380cf11a9)) (q (w 0x21bc04f88e5021a 0x15ac2c68c330ffe 0x10ea04fc9f30006 0x27c6488baf088e) (w 0x4ec43988d50ffe 0xbe467b886f1866 0xaf209dc9f30006 0x1a5405e8a0705b6))) (q (q (w 0x31244b241d38c3a 0x5b40b488f30f22 0xb543db81d30ffe 0x12f44398c7b0586) (w 0xc17c8cf710de 0x4ec48c85050dea 0xc0c608413b8b3e 0x7fc09d891c83ff)) (q (w 0x298209dc61d12aa 0x35543db41ff84be 0x1c1431a88f284fb 0xc2f5823c85b7) (w 0x1f6c3ff80f70606 0xe96444891d05b6 0x29456184c90cf5 0x334c196832b10de)))) (q (q (q (w 0x241430e89df12aa 0x24741d280f70006 0x22243ed87ff05b6 0x103c0c888f2814b) (w 0x32dc00143a587da 0xc48c83a504be 0x2d1a1d2c91d0fb6 0x30540b688f30992)) (q (w 0x100600185050dea 0x3c40818cab11c9 0x100220fc8ad120a 0x100648e87db05b6) (w 0x13244b8841f0b41 0x8f40f1816d11e6 0xb6c00183a50802 0x247444487db0606))) (q (q (w 0x132462543a5814a 0x982200c91d131a 0x181c1f68dc90ae6 0x5b447984c90322) (w 0x14143aa84011232 0xb6c48e8003122a 0x16040c985d484c3 0x181c1f883ef089a)) (q (w 0x1d5428984ff0c0a 0x22ac28284c90dea 0x64e3ed88f31186 0x64c200c3f30321) (w 0x230c3ed830311e6 0x64c0b680a48327 0x2941d282610ab6 0x247444487db0606))))) (q (q (q (q (w 0x2e9463d819385b6 0xca4001890510e6 0x7f466f8bd284c3 0x5d40c943a58006) (w 0x1edc61387fe883f 0x64c437817102be 0x10de2f782db05b2 0x2eaa223c6ad1665)) (q (w 0x1a3c11f444d886e 0x10dc2ed891c88d7 0xc12c825310e6 0x96412988731b3a) (w 0x113421b891d0006 0x1c1412185f08b03 0x305422689190806 0x94c4398a5f0ae6))) (q (q (w 0x10dc48e800304b2 0x16842598d7c8b43 0x113448c88f30e0a 0x10ea2d0c003182a) (w 0x12cc39545d582da 0x2a1c30b838f11ca 0x176c06187ff013e 0xc6c43788d502da)) (q (w 0x16042d0817b0f6e 0xc129825910e6 0x27e2268437123a 0x25c417c82d5065d) (w 0x4ec3ff4437813e 0xbe419782c303a6 0x21bc21b87b712e2 0x4ee2268919013e)))) (q (q (q (w 0xbe419782c31a65 0x197c4c2897b05c6 0x1edc05e8ac30cba 0x5b40bd87db0ffe) (w 0x1c14479886f02ea 0x27e04f80030276 0x4ee21780c707bd 0x30ea0e9c23d0005)) (q (w 0xf402f823f0356 0x1d9c4bd80031156 0x305412f8bec87bf 0x1424624442f8006) (w 0x4340f1809e886f 0xc4c444444d83a6 0x12e448e8003089a 0x3122226c7050cce))) (q (q (w 0x1f6c22687ff02ba 0x24ec33385090976 0xf0c0cb444d8e0a 0x16065b7823c8787) (w 0x21cc61180310955 0x18640e9821f162a 0x201454885db0b02 0x241446a8c79172e)) (q (w 0x24ec2848003115a 0x167c38286670966 0x265a018c44d11ca 0x2c2c1c78adb0696) (w 0x243c01888d51186 0x1da436688ad120a 0x167c38286670966 0x852018c44d11ca))))))) (q (q (q (q (w 0x8cc15f82c31732 0x21bc0ae87ff019e 0x240c41888d518f2 0x1cb43b3897b0a12) (w 0x24ec23d85050eaa 0x15d40c887db0e0a 0x24ec1bd8d290a96 0x1d840e688ab0cce)) (q (w 0x2474282872d1372 0x240c38289150062 0x18c42a7890e8063 0x21bc4448c0704ea) (w 0x16bc2ff857f17a6 0xc11789031062 0x277c4c285050e5a 0x74e48e855b0b3e))) (q (q (w 0x5943ed8ca70ffd 0x21bc1d2888902e2 0x167c018843711aa 0x1c1449d895f0c72) (w 0x30fc2f08a4c8063 0xd6c51e88c2842b 0x149c4878aef06ae 0x33ac47287010e2a)) (q (w 0x11fc10a891d0972 0x1d9c38389031156 0x1c1433384b31276 0x23542ad80311232) (w 0xc40198918842b 0xa542ab8286874b 0x6fc56e82c10036 0x1c4c01e823f0356)))) (q (w 0x5744db87ff019e 0x235463c847f10de 0xc48188ab1062 0x1f6c10a8c610a12) (w 0x24ec22584c50322 0x1d9c4bd895f0c72 0xe9448e80311232 0x18c7050cce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425522),(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,107212048482320),(17,1425454),(18,59485062437019639940397353020015870024),(19,96768768417927),(24,96764674449488),(25,2072817),(26,534850550051423518200377278598),(28,86),(35,10552249264671740616726),(36,71636529590043332133920904),(39,11745353782),(41,16616688715103144019930474951534026758),(43,11745148971),(45,7674777850162031976490),(46,122406654118801118360379398),(48,1010197761372883686390122430489),(60,108816532138533191453835302),(64,9335151511563211866289),(66,576510785048797203),(69,12617973809),(70,130869245464505973024653331),(71,128657894252640),(74,12766061198457352970266),(75,103366643605651),(79,62676122550298),(82,1135009371283226738),(84,123707608916097),(89,10604445719),(95,10551929455767118389273),(96,1098997069824589993),(105,118477903405421912725274630),(106,87421510426771),(107,4169450602750334599185),(108,10604445847),(110,8707921672962785788108),(113,132505043869801),(114,103367400738063147178860569),(118,1085492866602901675),(136,1825580289944514897476308764278790),(137,626467785988668796628127727752),(138,576509136654090262),(141,13355924648406880313355),(146,114363102470279),(149,4722884429266077171738),(152,981886983952629915),(153,8412728724089973891266),(154,4722830402015615115286),(157,856757873700759479040140853267),(158,16175079471),(161,4722852930459380867114),(163,581900130816564151434016440476),(165,986395533462945950),(167,76171182131329593450250374),(171,157232243359766),(179,8633923006042299809964),(181,1139534415279825069),(183,13761568335255637671942),(188,68725987041360),(192,80273610948643),(197,19109924334234076596652248870003597359),(198,873792345753075846),(199,873796743799586950),(200,68725986951197),(201,138550948626546),(202,14905419600110310195234),(203,123314123386405014953541657),(204,8634058130525808877772),(205,873797843311214726),(212,1026919682832433320),(220,10847144907794660253702),(221,8633913992245505245318),(222,11678318759),(223,11275657350),(224,3039519),(233,556751471137247404970864194416706012708912),(235,128104917229737),(240,1292596872448065586),(242,71032804635591001771557038),(246,2170465435547780508135207559380998),(248,10994520702001000833034),(249,10994736874783114616842),(255,1085496165607530621),(257,8707921672960638042284),(258,1053962721006289067),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(268,1414190210337841178),(269,1855545175393804336),(272,37782289539703984942719001),(274,6862900449929091866651),(275,284754017687187872767403073558),(277,1819518574713471015),(278,12987084341976249262157),(281,401447),(292,76473229078256821218959518),(296,8855495624453017690256),(298,8043618172539943247899),(299,1974497),(301,132505111224489),(304,851279296895090802),(310,132505044066449),(318,86443804426104782685724701),(322,11289668611578937106450),(323,282270278373146871828672757766),(325,103916332540050),(326,12483723443),(327,12081062034),(328,37783174879836731571675161),(341,139102986379445),(342,7600716163088030679087),(343,13208332681419566800903),(347,98416962257043),(357,101716369547318),(359,34156102444244244965580829),(363,3394610782210705539094),(365,16912490610),(371,5132046387855612801639657676259522),(384,174245343079359018887799839951105105870879),(387,9003092090641509187752),(393,139100771713199),(394,139100771688618),(395,1139513521471742109),(398,101166815223965),(401,4169432588351825117201),(403,96768767647783),(409,454634856505789181738788928763192979030086),(416,14794739153262386675778),(417,4722848401019082498074),(419,139102919499964),(422,132506252288176),(430,103367400792108542938767439),(433,12027664488512367419398),(434,2068998919981883390543564107759622),(435,827042477460455760500823244872),(436,623994626214494543937109852354),(437,13826064583),(438,1053962173464789126),(446,8412701699742960730266),(451,8892123369431062618246),(453,9002983986654507769990),(454,70730278001253119577145547),(456,1026922431678636204),(459,2028466290842674116885172300431366),(461,12175256455500821782538),(462,12175328513094859710491),(463,31243321878943707634555287773012210295862385197087),(465,117269494288329120636485649),(469,15772278923),(470,1058470171944280203),(471,981897982156300426),(472,66499000698567076326113426),(473,1053962173263995018),(475,1630361895557537869),(480,132506722099345),(481,136129065463146919049809389030130734678022),(483,70730241049189036252618890),(486,111611974221965),(487,9335115465721481019580),(488,9298244509318241558704),(489,15906595021),(490,8412566580757278351528),(492,38689869442725882091987023),(495,3570021037349276981009595936981009),(496,1504246261309063238),(507,4612194984014454849553),(508,2028471242300489109506482273075206),(512,563012082338488349),(515,284755528881373902947058376729),(516,129206509478033),(518,8265123242997524987979),(520,12765583798203610259485),(522,72846193360509896266252482),(523,104576031414278396255133725),(526,15100739607),(527,138553566118002),(530,2028466291749516060052333485178886),(532,1139543212648169648),(535,97314430263377),(538,12470404365078758055954),(540,12470512453668838203410),(541,113260302041202),(542,119860996235410),(543,14228807826),(544,14631461010),(547,76473450479740094088970416),(551,11437229051169768464411),(554,8634062628074497917066),(556,1843223),(558,12765561280206010277917),(562,113262785183791),(565,53199192675701299813236758),(566,130307833077937),(568,1630414672786972770),(569,12618036865563303231567),(570,1540279456911474710),(571,1540279456911376406),(572,1540278906820018198),(580,8670996659068152176834),(581,83566574952471),(589,1558296054712647754),(590,1558296054712647706),(591,1558296054712582170),(592,1558295504352788506),(599,990912328102002771),(606,1139542662825083061),(609,123314123386407213708361757),(613,12550791307),(615,8634058125027982229639),(619,856725237389638826925274611738),(621,139102919450829),(622,8412701696994047139994),(624,139104060448981),(625,1013431425616298014),(626,9335079445721964413122),(627,68917073725758914401157277),(629,16980345013),(630,307042983687456028022492430370),(632,981870484633411611),(634,15827824379233561034778),(635,2028404386284037923462673126735878),(636,1585329197751697487),(637,38689205310393581507395606),(638,34760011924705551143452694),(639,1585335794821431325),(640,12765709898993713274909),(641,28723617905),(642,3383424),(643,1026919683100868776),(646,139104060407965),(647,1585320401323098192),(648,1585337444088905816),(649,1585337444088905808),(650,1585337444088873040),(654,596756016009292562215130955970),(656,539804123670973337397513936918),(658,194620672491619),(660,116009685147786),(672,1058448728715944075),(673,284754017687192385712879280150),(680,626466576952146196810383769788),(683,117570471193471488694116358),(684,131957033337000),(686,63145347830456800377835441619514777626),(695,12618090910408166268950),(701,86746921329209985479163926),(704,8855504637148823683247),(705,1053944571010342955),(706,13429788193594314162220),(707,16174252086),(709,72846451538343741617324062),(713,67707889381477186628796509),(715,1080994218401956027),(716,68725987016733),(717,9298244509318241820880),(718,1135039063399170220),(725,12765561280206010277919),(742,576524531696025650),(746,123708883730546),(747,1675407238955171892),(751,138554908508340),(755,10552519497145680912406),(761,4722848400468722704410),(762,846853145309220564801958363154),(763,71032804604064704868483266),(764,4169401059855831392281),(768,3394610782212584628246),(774,1008905284121591904),(775,117570471175457090184601610),(781,307042983687451524422865059874),(782,3539072),(786,14351864145614343323654),(787,13893189766),(788,14499438098204019736582),(789,127242468005662085500534803),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,1950091627960090666),(794,138553565651058),(795,14698438810),(796,3514655),(797,3547451),(798,8855491084563197567006),(800,112443752373284640605503538),(801,3547409),(802,14315123789751604543522),(803,14499591230488700059682),(806,3350805),(807,108202698242195238399959087),(808,3514649),(809,1008919575893114911),(810,3416349),(811,4722848401019082522671),(812,3547421),(813,3383583),(817,30225248653401504820248600),(818,62871780089971773629202519),(819,70375254491216),(820,9298240005718076661856),(821,14499591248083033849922),(822,15101182006),(823,3186987),(824,8458391268877788209022059355234330),(826,132502963200081),(827,262473513392659557448776220682),(830,14647165200672710262850),(833,3481903),(834,3547439),(835,3186995),(836,1134993977180651567),(837,576519582752784426),(842,3547447),(844,8634071641874446803144),(845,111829881547431942942285874),(847,3350841),(848,2744448),(849,2744635),(853,10671570967),(856,80273610948709),(857,14942313105852063088706),(858,2596396046595079620666413895901213),(859,711649014735487006),(860,80273610948710),(861,13893189771),(862,1080944184179867760),(863,15052993570294320398402),(864,702641815480746012),(867,3187019),(869,7505387898412236316570225952514146),(870,3481935),(871,3514703),(872,8412728727938801418434),(874,3383639),(876,9334966834837874622622),(878,3514711),(881,3383643),(882,16175079538),(883,34758794277440158806810646),(884,981886976972283931),(885,3514715),(887,2515266406971510306941989988876316),(889,1053922586415644778),(892,542278793643060787966204633110),(893,37783101309056311812907037),(894,1139513522478481561),(897,1008927827197239452),(898,8657977441),(899,3449191),(900,8633918497494601515146),(905,1288077325875011610),(907,465521976776258930930501771351),(908,10671571083),(909,8855364983771751915550),(911,1085491220020134095),(915,1058448728716075162),(916,76473450479740094625972418),(919,123151745146919),(920,3481969),(921,68725987041368),(922,139104060408025),(924,1292565532004139034),(925,1135030811625529372),(926,1058466323049865370),(927,567652800330936347795163438447179476647965),(931,576514084523597841),(934,26255417257404275837624191931625431062),(935,27808651491857247890653213),(936,316940156329556390618482655263),(937,56826413180662680903737366),(939,1008910232930467870),(940,11585118278274758623261),(945,132502963200105),(946,1085496717913841871),(947,3440768),(948,3473536),(949,114852675792881974466011165),(950,13577312604388663763017),(956,11585348008035310067762),(959,4722848418613416312911),(960,1080987069696835665),(961,123314123386405015691821122),(964,129205167054982),(973,684627416971264024),(974,123709756661965),(977,1695939),(979,38689574294820702671994959),(991,5829684586034089213978),(992,113260301303855),(995,1053958323832209555),(997,8855419042361449373723),(1008,563012083009585200),(1009,990912328639144093),(1025,8744783628215493673154),(1026,9335151511563212128460),(1028,80273610948662),(1030,837749804301860922),(1032,12987196947361572855838),(1034,927821796849270862),(1035,1058448727440834699),(1036,1544785255830536266),(1038,981864992377716826),(1040,911200341589544677946864574544),(1041,123615100291544634567647238),(1043,4722884455657577725994),(1045,79167991635984),(1047,4722884447410435317786),(1049,10200801303),(1051,1135006073687965820),(1052,8634058125027646300298),(1053,122407096840658888262115334),(1054,2332724718724998253256490438705158),(1055,810742502202146832),(1056,986403780672577695),(1057,316947410253449496662817054742),(1058,102816485294234),(1060,1139544862318485692),(1062,98967590600758),(1063,120409073991837),(1064,98967590600806),(1066,113259361779743),(1081,98967590600818),(1084,1135030265225158734),(1096,626471412618535671879473528988),(1097,76170591763467142023053466),(1098,539779337260333621221463228444),(1103,886441239347285044675279118434),(1113,4612194984015663063088),(1123,1080987066475487262),(1124,1053965465825337440),(1125,24832065637),(1126,5608458770086332391440),(1131,66194370797589734380724246),(1148,1612345298024603689),(1156,34759827313132582266462237),(1167,8264925050529462878257),(1169,12322934001327489499206),(1170,1026942225639678146),(1171,129207314800721),(1172,13893189833),(1173,86871083106351),(1174,16624574910307145563291670),(1175,8264979067335235330075),(1176,13577312604388730871887),(1177,981886980193509403),(1178,837756401773658159),(1179,7158178969948368552070),(1180,103367400792108542871592982),(1181,70375254458448),(1182,1080943082252017745),(1183,8855148803293056737310),(1184,539769061058762446553242501160),(1185,3481959),(1186,4722884455657577693222),(1188,15839617219),(1189,132502896590993),(1190,1053929183887835183),(1191,13893214406),(1192,12987070839973862924367),(1193,13355929156955920621615),(1194,3547423),(1195,581891969423525057927769571406),(1196,11142297321521979711530),(1197,13892198471),(1198,8855419025868775497821),(1199,3506304),(1200,576491542320398358),(1201,13960339527),(1202,1585329197751664657),(1203,1396207697464320022),(1204,132503701938349),(1205,139104596893867),(1206,1139543212648366288),(1207,103914385932346),(1208,576493741612023834),(1209,1139513522008596634),(1210,80273610948694),(1211,9298167939323516395550),(1212,3514721),(1213,3449143),(1214,129207784661197),(1215,131948911910951),(1216,981871590654828571),(1217,11621863147636018077725),(1218,3416379),(1219,1080987066072694873),(1220,1134987379708313724),(1221,1008886590141939808),(1222,14020088508102268911676),(1223,1058449279075868826),(1224,1053944575104409658),(1225,13355960682153647882282),(1226,138554573062273),(1228,878304192523108507),(1229,14765744323),(1230,846816880928945627130434871318),(1231,128650578780214),(1232,12765664862997775466522),(1233,16980418780),(1234,3449175),(1235,16175112367),(1236,3209985700644520189978),(1237,9335079443522806939842),(1238,2892119),(1239,386263588607490294865870446617),(1240,3416445),(1241,34758831188952051322503190),(1242,98967590600790),(1243,14315123807345938333762),(1244,13577366650333239574576),(1245,16980418748),(1246,102816686686381),(1247,139100771729562),(1248,120409073901718),(1249,8412728729038447247554),(1250,927820694518612015),(1251,132503769120943),(1252,2580791),(1253,18136064257745605194104854),(1254,9731620888),(1255,3416411),(1256,91277847448039477437923375),(1257,287236849089221411937397956634),(1259,1135039057694302232),(1260,70375254491224),(1261,1288061931101593622),(1262,1630433370859986986),(1263,3408000),(1264,981847947531182163),(1265,8633787858466026315806),(1266,1612416773058781282),(1267,1085490669324083278),(1268,8265123215508995563547),(1269,102816149790859),(1270,837756402579324955),(1271,981871589849776175),(1272,1135030266030686301),(1273,227),(1274,1080987070167130256),(1275,8296332496021207130562548075782162),(1276,1135030262003933214),(1277,31606166133276965496078020243272295203887317729286),(1278,102816149790893),(1279,3449203),(1280,576493191252230170),(1281,12618009843414642122777),(1282,119852807610407),(1283,70370824765462),(1284,2842935),(1285,139104597409979),(1286,103366643761203),(1287,67706118485021866007650355),(1288,102816082665626),(1289,102816753819802),(1290,96768768565387),(1291,13892149319),(1292,8043483056850581823504),(1293,104576326557677776622018591),(1294,3416435),(1295,10201784459),(1296,1053944579131490442),(1297,1053943479552794762),(1298,9298244482926741102748),(1299,990912328639144095),(1300,6272604610430912225310),(1301,14942159963120948469778),(1302,114363102060679),(1303,139102986346675),(1304,8892357580805304344770),(1305,1026944424662892738),(1306,22951780374),(1307,13208332681418425950255),(1308,129207784136843),(1309,1139543212648317098),(1310,129207314800838),(1311,76472601564659003238572083),(1312,131957033337007),(1315,138554237214895),(1316,139100771729578),(1317,896344759624742161511382515786),(1318,1139544862318485724),(1319,120410684514451),(1320,1026942225639661762),(1321,1008893187614048303),(1322,990912328639144083),(1323,3481963),(1324,120407194804371),(1325,1026923531190263976),(1326,60148302691345953974730774),(1327,139104060407989),(1329,132506990354608),(1330,11745444009),(1332,86446497650739544280244249),(1333,576487143736950822),(1334,11745468586),(1335,11585073225236054728730),(1337,3416427),(1339,916146359275120907338318757918),(1340,102815948423322),(1341,139104597278907),(1342,1504253408134668358),(1343,16443400338),(1344,108202661326189092844003375),(1345,1085496718383251629),(1346,1058466322915647686),(1347,1139544861244612796),(1348,79168461463583),(1349,95667175735327),(1350,120410617782426),(1351,995415378242396298),(1353,454634856505781752285016908601761049657410),(1354,576524531696156754),(1355,119861331779730),(1356,563003285842837578),(1357,12507189738243388162054),(1358,1292566082363932698),(1359,26296350451642499535708185),(1360,1080950781652107311),(1361,986391685037965471),(1362,132506990739625),(1363,13356005721448725102666),(1364,10551947470167238500377),(1365,134702725243050),(1366,1288059732078313497),(1367,12987070839973862924305),(1368,1740992017309407211618714185540408982871948857367444209681),(1370,13960339531),(1371,32039412254177977467813894),(1372,1139539913509396685),(1373,12618009843415447429145),(1374,576493741612089370),(1375,851283145924149423),(1376,576510784042164246),(1377,10551803352778528759833),(1378,62128917250127),(1379,563012083009732650),(1380,1053956123936522411),(1381,247610677356250354299502420008),(1382,130306826453197),(1383,11745443974),(1384,576514084724932637),(1385,113813010128967),(1386,139104060407995),(1387,109413152407687),(1388,7707939638875323974224144726057020),(1389,120960977633482),(1390,11437373169657520111647),(1391,11811659833),(1392,130307229155533),(1393,129206576603275),(1394,13892198475),(1395,8265123200115296305174),(1396,94904624852840169098043423),(1397,711654512695566364),(1398,132506923425997),(1399,891425031278863905493223014470),(1400,72846488553455469670817986),(1401,12765664863547799822362),(1402,11437373169657520209951),(1404,576514084724908058),(1405,12175256455500821782571),(1406,16174669990),(1407,34760011924705550136500246),(1408,594278926340751841986398519431),(1409,102816283861146),(1411,132506520920271),(1412,132506722107537),(1413,100949475365906288218857546),(1414,4722803382067117940761),(1415,1053913238821748833),(1416,909813995812208687),(1417,120960977551507),(1418,1053956124741828779),(1419,8264843959346414444571),(1420,4722884429816101527578),(1421,129207784521837),(1422,702640709861367836),(1423,9298240006267967611082),(1424,9298240006267967471818),(1425,102816082509963),(1426,846779544954421395),(1428,130304208887976),(1429,132502896558225),(1430,120411087610010),(1431,29922832695026112912244742),(1432,269902967976462551764787347462),(1434,120960977616923),(1435,1053962173465280650),(1436,76171182131347190535807180),(1437,9298240006267967348906),(1438,76171181784504590567866398),(1439,71032804604059206840533146),(1440,14351864145614947368966),(1441,1026940025743884441),(1442,10552375366564443258982),(1443,1585329197751697425),(1444,1085496717980688557),(1445,1139513522142937256),(1446,71032730812578761746538634),(1447,1085496717980950733),(1448,1630361895557636173),(1449,139100771664026),(1450,510087517066062512721049673750),(1451,12685041810),(1452,86445796998759650079006742),(1453,102815746965650),(1454,1139543212648243401),(1455,139102986395829),(1456,102816686669997),(1457,70729097265498520244568235),(1458,129205167038618),(1459,1666447868389384242),(1460,8043618171432042995739),(1461,1135039057962737692),(1462,9297861658262958252112),(1464,138546787246127),(1465,1612416766616059942),(1466,103366643843242),(1467,16443482301),(1468,9298240006267967594703),(1469,129207314809039),(1470,13356379571894910541922),(1471,53332287078425),(1472,626468692683038006252437831874),(1473,8670987639222433071242),(1474,13893156939),(1475,7637843827967960768594),(1477,15839617226),(1478,112443752373284640605765714),(1479,1008889886260535383),(1480,247614002861602096447494873094),(1481,139104597401773),(1482,626468692572326017162544390299),(1483,120960977592525),(1485,1044958823440687288),(1486,76169927396920721639481432),(1487,15637733510),(1488,12618500737974256984086),(1489,871585958027008468822969213008),(1490,1026924631440089256),(1491,12766061192959392145434),(1492,9298239976027773534337),(1494,9335079442970366541992),(1495,10551947485560669921311),(1496,9298244509318241714379),(1498,103366643761299),(1499,76472970792326687394119834),(1500,981868287690530839),(1501,16443138194),(1502,13577871061738244931632),(1503,130303940485293),(1504,6510288921),(1505,8412701705241055789210),(1506,873796744135131270),(1507,129205167055017),(1508,1008919575893114927),(1509,1237137),(1510,16174669994),(1511,8043708259925788049435),(1512,8634085135073625366571),(1515,1058470171944542378),(1516,76473561110659443088392348),(1518,111829918476942290041921591),(1520,76170591758938248661565470),(1521,11437499272096421175334),(1522,193138595101796551330933850118),(1523,132503702012077),(1524,1008919576832639023),(1525,76171182131347188388020378),(1527,1630431714076123171),(1528,927827294809219100),(1529,120410080493714),(1530,11437499272096353927190),(1531,93465401024551),(1532,129207784546474),(1533,1080950779504353297),(1534,131956495745103),(1535,1080977169931173935),(1536,86871082917935),(1537,113260302041135),(1538,7600959369563341914247),(1540,12617969311018801094687),(1541,7600896314770914394139),(1542,8855274911783164182555),(1543,1085496717980573866),(1545,163425616307353245215308726278),(1547,12322906976431257542726),(1548,7464798320402929373157861349523473),(1549,9298212975317508284491),(1550,8412526042313250930856),(1551,837768498281513018),(1552,986391134678106271),(1554,103915661418669),(1556,810742502202261534),(1557,986399381686542483),(1558,102816753819818),(1559,623994323983093688972834766890),(1560,121510666330258),(1561,1139539913509036205),(1562,1080977166776803345),(1563,1135026963334570077),(1564,8264857502583775559738),(1566,1000293334364073784938147889181),(1568,12765583798204147130397),(1569,8634062630277010899082),(1570,1135039059909247105),(1571,986391685037899935),(1574,7158142932354115649670),(1577,9335151511563211866284),(1578,96768768680071),(1579,1058470170803527855),(1580,125908041678926),(1581,11812552750),(1582,15385147569556775780426),(1583,96768768532615),(1584,1135039612953428137),(1585,8892141388778314014750),(1586,139100771778736),(1587,139100771713193),(1588,1058470170803470504),(1590,1896078671618916402),(1591,15637905584),(1593,1080977167783485511),(1594,927825092632322126),(1595,1053965468308422745),(1597,139100570378413),(1598,86868264411159),(1599,103366643884202),(1600,129204428857483),(1601,1085466478122352670),(1602,1085491219281461295),(1603,101716369588254),(1604,15637799081),(1605,1053962173465305226),(1606,9298244509314483323049),(1607,128657960812574),(1609,9298167934925336166493),(1610,132503232192566),(1611,1080977166776803382),(1612,12618257541945044385871),(1613,95668115996726),(1614,120409074057373),(1615,13356040359),(1616,128657693171867),(1617,8855274878243026100282),(1618,55497419007054343473973257905663180870),(1620,13208386729564038815782),(1621,8670996655768946098330),(1622,8276094666767776804783863443873858),(1623,128107064975527),(1626,1080947480969617497),(1628,8633913992795529773194),(1629,4612203985716957077578),(1630,11812593703),(1632,1139538263570817208),(1634,86867861291024),(1635,711630868967972894),(1636,24846642980786600741089406530492738447876611440646),(1637,8265069165717538734161),(1638,129207314800841),(1639,9298240006267967209642),(1640,96768432398353),(1641,125356406612143),(1642,12618581872587074895894),(1643,13355924648408021327914),(1644,8892389113699948421297),(1645,132506923262127),(1646,76171218808635065097347241),(1651,12550791341),(1652,1062978719843836079),(1655,138554908500148),(1658,15839617194),(1659,12617900201),(1660,1085491219953033423),(1661,15772237994),(1663,123615100178952994481725446),(1665,85837127731351193309552651),(1667,1053939631262097546),(1669,8855148803289835233310),(1670,120410617364555),(1672,1085495068646301872),(1673,111834272102212215247355934),(1674,927828390495969310),(1675,11437499272096421175318),(1676,810742502202212376),(1677,1053941280395296874),(1678,1026919682631098536),(1679,113254932537383),(1680,9298244509318241714383),(1682,14161445043),(1683,13208805619304965660710),(1684,123315045737123898500644930),(1685,12766061180315008196639),(1688,1914089222441812010),(1692,8707921672962785812686),(1693,576522881690370096),(1694,13208337187768711700553),(1695,104576695600647841765384221),(1697,837755300987322429),(1698,68917073743777711762563266),(1699,8634058125025498710151),(1700,1053962173465092266),(1701,1396207697397170198),(1702,1932092074401251350),(1703,986395533261389980),(1706,10551947467966604615705),(1707,79172487995423),(1708,960671695881713977011655163933),(1709,16617053857906804222867422093791944710),(1710,1085497266461343889),(1711,9335119933581074186256),(1712,102815746990234),(1713,6862837339606898417691),(1714,1080977170870698031),(1715,7600770207383070752815),(1716,9298140877039728304144),(1717,8855419025868774957083),(1719,12617949360),(1720,927843788423381039),(1722,837748699420811295),(1724,1008885487811289119),(1725,119852807479319),(1727,981871590655615111),(1728,1103507265045233832),(1729,1134960438518939702),(1731,9298240005716868702286),(1732,810742502202245148),(1733,1080962878159519856),(1734,9298212975316300472413),(1737,108203104088588605979025455),(1739,11437733490063571353655),(1741,1053921484755820575),(1742,1139544862251368629),(1744,8855491099955487432747),(1745,1080963428250927248),(1746,129207985717422),(1747,1134993977180651599),(1748,6862891436128740794384),(1749,284758551601710761349782781978),(1750,8855148803295204352047),(1751,981883686357368922),(1755,1134990677303369817),(1758,113256543150111),(1759,76473450479738993033724076),(1761,138554640253097),(1762,9298140900131283918875),(1763,936857584748593199),(1765,9298212957725321977899),(1767,128653128974352),(1768,8855504605810728960144),(1772,76170997614356407949959249),(1773,102816686710960),(1775,8855139796093801996316),(1776,837753100084912186),(1777,702645111263797276),(1782,8855446057364291846193),(1783,15101181999),(1784,76170370064718250629636177),(1785,15772016813),(1786,86869069651985),(1788,1414224295265525810),(1789,1414234198319259698),(1791,8855495621699204554833),(1794,9298240006267967332527),(1795,932341339932147846),(1798,1139531116342124698),(1799,103370832354893808502767703),(1801,203417369329699),(1802,13892632651),(1803,76473450479738993235148974),(1804,114362497777742),(1805,8892357580805170053314),(1806,109412029908202684592807978),(1807,132505043869767),(1816,16175112400),(1817,8412728727938801467599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24740e989b91229 0x26dc35f8a5f0cde 0x16bc10d837b0ae6 0x96448c88730b62) (w 0x240c455825f04a6 0x12cc282872d0006 0x1c1449d86670896 0x3862018c0310486)) (q (w 0x2920e9c3ed07e6 0x271c0b98169174a 0x16fc11e82230722 0x296001890504b6) (w 0x7540b983cd00fd 0xf9c11f8c9f033a 0xfcc0e988c300ff 0xc3c880a51232))) (q (q (w 0x17bc018842f07da 0x2e9418c8192814b 0x88c5948391138e 0x246412d85bf047a) (w 0x24142f780a50806 0xc421783ed0006 0x230c03f8790814b 0x24641f9840303a6)) (q (w 0xc052891d0066 0xc6018842f07da 0x170403fccaf047d 0x6762238428814b) (w 0x74e018841f11e5 0x5d4130831b0325 0xc482832f174a 0xa0c9c03111e6)))) (q (q (q (w 0x75601888f30152 0x1f8448e831b079d 0x964129891910e6 0x22b4121846d04be) (w 0x8561f689150006 0x96e50380f707bd 0x103c202858109c1 0x18d46fa88c30266)) (q (w 0x1edc3c880bd04b6 0x5ec0be87db0ffe 0x22b4482817502da 0x85401888f30006) (w 0x9862a583d0842b 0xe9601886e511e5 0x5b40bd827d0ffd 0x247447285030c72))) (q (q (w 0x139c27289c30fb6 0x23cc45689050a3e 0xe9448c82150062 0xc428c88f284fb) (w 0x38cc47243a584fa 0x19c50388c301f2 0xc4479890505b6 0x2d7c44442db842a)) (q (w 0x96412980f710e6 0x96e001825b140e 0x273c1ac836113f5 0x19743df809f071e) (w 0x23942f38b6907ce 0x10ec1da84db1112 0x96c51988d503aa 0x1e443ed80bd05b6))))) (q (q (q (q (w 0x5f40ba87ff0f6e 0x240c418816d02f6 0x245448788ad120a 0x8541d2827d08f6) (w 0xd320eac03111e6 0x304c02d421584be 0xf4079805f1186 0x2634556830500ce)) (q (w 0x1e443ff87db05b2 0x5b40ba841f0966 0x8bc455851f02fa 0x18744aa85050eaa) (w 0xc10a89190aea 0x5ec3db891d122a 0x28cc01888f303aa 0xc447981d50692))) (q (q (w 0x175210ac905115a 0x85413ec40b0832 0x8560ea803111e6 0x134c3ed8a6911c9) (w 0x23cc0bd87b709d2 0x96c3ed42db8062 0x5d405987ff0f22 0x5ec10a816d02fa)) (q (w 0x85416d803111e6 0x24a210ac61d12aa 0x105c24f88c3071e 0x355407c865d139e) (w 0xc4479816d0ffe 0x23541f48ba084b7 0x147c4d2847b06fe 0x96c6aa84b30cbe)))) (q (q (q (w 0x2f40ba87db122a 0x5ec3db816d0ffe 0x147a12dc03111e6 0x96c47284d3091a) (w 0x9f401888f30c6a 0xc4479821503aa 0xc702841e83ab 0x8564f9803111e6)) (q (w 0x96e0b683110491 0x9f6018827d11e5 0x8544f9825b0005 0xb6e01888f303aa) (w 0x134c2b88d2b11c9 0x27c28f81e30966 0x3dc32e89cf1466 0x1ffc3db87db1586))) (q (q (w 0x22240b6817b02ea 0x22b4482821505b6 0x7544f9803111e6 0x105216dc27d0692) (w 0x25b45ae838105ce 0x336c0e942e78696 0x22b448282db05ce 0xc0ea803111e6)) (q (w 0xf7c556427d84fa 0x1edc3c882d9017a 0x5ec0be81d30ffe 0x97c01888f302da) (w 0x74e30e89550006 0x1f6c0b680bf0ffd 0xc18981751112 0xc4479817b0f6e)))))) (q (q (q (q (q (w 0x964275887285b7 0x139446a82db05cf 0xc45689051866 0xb6e01888f313e6) (w 0x64c11e81f70721 0x8520c9c003120a 0x18744aa82db03a6 0x2a7a0e9c27d03aa)) (q (w 0x33dc0f187ff05f2 0x8ec44487db02da 0xc18981750326 0x23cc0bd87b711aa) (w 0xafc0d582e70062 0x1edc32f80c312f6 0x139446a817b05b6 0x24140e986351866))) (q (q (w 0x7544f98003115a 0x64e01888f304fa 0x28cc2ec8a410bd9 0x1ffa0fbcbf906aa) (w 0x5d43ed816d01ee 0x222404f803111e6 0xb0c0fb81e303fa 0x74c0c986350dca)) (q (w 0x22b448281d504fa 0x27cc01888f30006 0xc612f80a48007 0x172a001c00310dd) (w 0x10ac2e7409f8bfa 0x1c94312867d04f6 0x16942c284ed0e46 0x1040108217039a)))) (q (q (q (w 0x250c6548a6b06ea 0xeec4ef8a1d0ed2 0x305a0c9c5230d16 0x1d245c641d38d42) (w 0x7de07c87a883ab 0xb7a10acbcd0045 0x8ee5f18217864e 0x9ee25a84b7136d)) (q (w 0x1ed213ec1eb0601 0x18843dc86230066 0x1cb437a8c1885b7 0x2bcc3d442e78a0a) (w 0x5fc37a81270dc6 0x1dbc0018509168e 0xcec62b430181e2 0x255c1f44327867e))) (q (q (w 0x2a3c5ec83d713ea 0x96c62b8249094a 0xc444c781491472 0xc4462989f314f6) (w 0x2d2c2ed825f04ba 0xc52124c31304b2 0x294a124c24903ea 0x8c55080230c46)) (q (w 0x21b4311886284b7 0xb6e16d87aa867f 0xcbc1acc5e512d5 0xdfe1888315043a) (w 0x137c4f7825b0e2d 0x12cc001831102fe 0x29744f743a58046 0xe3c1d284d30226))))) (q (q (q (q (w 0xcc01c856b1292 0x2cc4f984b30006 0x182c2e882490046 0x319c13481db03ba) (w 0xc444dd837f1696 0x3c14741138bb6 0x2dd40898167040e 0xdfc12483110bb6)) (q (w 0x96c3c08ae68227 0x11ec28c8a511856 0x15a400b82690bda 0xa3c63381d903ba) (w 0x9244dd8b4b16ea 0x44c6298a0b0166 0x96e019831106fe 0x1c0c1b5802f1acd))) (q (q (w 0x8041768bf307ce 0x15c2017c0d90ad2 0x1ec0de802f0db2 0x37440be817300fa) (w 0x67c151828918ca 0x92401189f304b6 0xdfc0898c531416 0x2d2017c0330622)) (q (w 0xad203dc4630122 0x14640bf4091859a 0x7640ee82690bda 0x1ec0488b4b18ce) (w 0x44c01782f30292 0x17b2017c37f0622 0x319c0ec81dd08b6 0x2440b68b4b17b2)))) (q (q (q (w 0x57c1798aa300f6 0x2104448407b8622 0x7742b4816d0bda 0x2dd46928c6703b2) (w 0x314c505815f1696 0x374205ac0330622 0x67c1518c6502d2 0xcc505807b016a)) (q (w 0x2eec17682b680f7 0x2e04602818c816b 0x5642778703068a 0x59c5518541023e) (w 0x76c0b680b505e6 0x2d2c5ba8c6703a2 0x57c03d85db08c2 0xc444dd89f3005e))) (q (q (w 0x2362017c37f0492 0xc0203dc8e30c46 0x12046f187a90976 0x35c3da40b5930e) (w 0x20ac53541138ede 0x101a08fc62301ae 0x238c4ae88030f02 0x44c08f88a910da)) (q (w 0x15cc01c8003016a 0x200c03489c4816b 0x8c05a87871136 0xcc0af816d1546) (w 0x26ec0f18a7b0bb2 0x2d2c63382690486 0xdfc0b3856905e6 0x2d7c5ba8ad50492))))))) (q (q (q (q (q (q (w 0x35a05ac311005e 0x1943cb87fd0902 0x1e3c2fc877281af 0x35e4f780d70ede) (w 0x178c00b85511805 0x35c5298175025e 0x26ec56a857314f6 0xc445af8b750096)) (q (w 0x2d456d80330046 0xe417981670ad2 0x29ec2ec8ad50492 0x9a4121831116ea) (w 0xbc5af8b4b18ce 0x2f2442340b586fe 0x44e0ad817e81af 0x8c5198d451805))) (q (q (w 0x1540a8811302da 0x25c04982070b1a 0x2eec1768017001e 0x2dd46338269016a) (w 0x2b545af85d91696 0xc444dd802f14f6 0x21b2017c37f0492 0xb5a02ac7b50186)) (q (w 0x286428840978966 0x30c66a40b592ca 0x15a458841138f56 0x8c5ba804b1a0e) (w 0x182c2f6404b9b46 0x2d0c2b484a9023f 0xd1c1e98d07087e 0x7746d189bb16ea)))) (q (q (q (w 0x924188817704e2 0xdfc01786fd18ca 0x1c004800d1afe 0x5dc63281710096) (w 0xc441bf86fd02ca 0x12e019802f0492 0xd520a4c09d1775 0x252425283c90e06)) (q (w 0x11840a481670ad6 0x26ec0258ad50c2a 0xc441bf817b02e2 0x12e4f9802f0492) (w 0xb9a0a4c82b1259 0x1dcc3fe87f30c46 0x1dec067814882a3 0x2d4c0f1802300ca))) (q (q (w 0x90c0a889bf04e6 0x37c22d80348293 0x81400384ef0e06 0x282c42485911a0e) (w 0x2eb41548289054e 0x26fc0a4826b01da 0x5dc0b2804b16a6 0x5c437e8c6502f6)) (q (w 0x26ec124837f005e 0x281a017c0390622 0x2f4201acb1d1ac6 0x8c0198da10c46) (w 0x1940be878c8097 0x5263118b0e81db 0x323c0a480ed11dd 0x372a076c14911de))))) (q (q (q (q (w 0x8bc025887d0c42 0x1e3a025c0ed03d6 0x7b20a8c7930c3e 0x6b40d8828104ee) (w 0x21b20acc2bf057a 0x20da0dec8710c3e 0x26520e8c60d0c42 0x187c48341d9805e)) (q (w 0x187c3fe41db91fe 0x54403282059002 0x5b40be802f02a3 0x5b449a424983b2) (w 0x7ac124804b02fa 0x5f46ba424981da 0x96e07681eb0096 0x2442153c52300f1))) (q (q (w 0x226215ac8ed0c42 0xcc12b88af0c42 0x241c31088e885cf 0x1c4414a864685db) (w 0x148c16081cf00f2 0x56448881b31b26 0x3b40f381850006 0xcc12b82ed0b3e)) (q (w 0x6cc15a41598492 0xc06310878683cf 0xc2c197815904de 0x1c1c4bd824905ce) (w 0x7441358c8c868b 0x1940198be7068a 0xaf21a2c24904b6 0xd141618329141a)))) (q (q (q (w 0xaf60f1825b12f6 0xd160f1832905e9 0x742180c3010f25 0x9b4197836b8616) (w 0xd145f3830104de 0x1cc0ab887901e2 0x19401982bd0cbe 0x92412b824904b6)) (q (w 0x218c310858684b7 0x33c01c42bd84ae 0x92415e825b068b 0xdfe12b824884b7) (w 0xcba1d2c06910f1 0x2d6a174c2e918fe 0x12c0f182e9056e 0xcc1bf825b13f2))) (q (q (w 0xc341b542e98492 0x5a41d2830086d7 0x96c124803313f2 0xfb433243a586fe) (w 0xc4f888e7080e 0x78c15e82e91842 0x36dc16d815f0096 0xcc4fc862102ca)) (q (w 0xed61bf825b0492 0x1b6c34a894302b1 0x239c001856f0dbe 0xb9c025832b188e) (w 0x78c15e82db0186 0xcc4fc81651b6e 0x18841bf825b0492 0x5641da83a482b3)))))) (q (q (q (q (q (w 0xafc504849c82b3 0xbbc39782c301e2 0x27c446c842d065e 0x3184610800306d6) (w 0x30c0af804b05d2 0xcc4fc816505b6 0x92415e837f04b6 0x126a174c15903c6)) (q (w 0x250c3758549142e 0x30e21dac6910d26 0xa0417781ed0036 0xafc16082c704e6) (w 0xc21688c9076a 0xad44f888d90526 0x9940f38c4703a2 0x12c174832b04d6))) (q (q (w 0x30c0af82ed05ce 0xcc4fc816505b6 0x92415e837f04b6 0x5640f180ed03d6) (w 0x1aac160404b874a 0x12e025803882b3 0x21c20a4c14911dd 0xe20f3c8630c42)) (q (w 0x148c2e7854908de 0xb04383867f143a 0x6cc4ac868112f6 0x96e0b282da8493) (w 0xaf606780c313f2 0x92400142e983ce 0x90c13982b503ce 0xbbe02581490066)))) (q (q (q (w 0xbba1bfc53b1b01 0x5f40a842ef84ae 0xed64ca83a582da 0x3c68343cd85de) (w 0x20425e8b751776 0xf4425e828c87a3 0xbbe1e682ef045e 0xcbc151802f0519)) (q (w 0x95c0a843cd85de 0xa1e8c16d02fa 0x15cc2b183df8a46 0x1a4452b85e90b7a) (w 0x79c15a81b30576 0xb0c1e88149132a 0x12c13982ef065e 0xc4414642ef879a))) (q (q (w 0xe961d282a5079b 0xf46488861f1219 0x8121d2c3a505dd 0x134c255440582da) (w 0x4f609e83a48817 0x9b46ae822903a1 0x19443c830104de 0xcc1d2c9f900e6)) (q (w 0x105609e82ef054a 0x105e43e86211115 0xf3615283cd1329 0x27416f89c902b1) (w 0xbe4139828b082e 0x370c1b5409d83ce 0x79c15a81b3013a 0x4f41e684150066))))) (q (q (q (q (w 0x364a04ec04b05de 0xb7c353894304c2 0x12c195800304fe 0x105c0f382f90292) (w 0x4f615a8dc306d6 0xe420b80c317e9 0x68c04e800302ce 0x25ec0d9816505b6)) (q (w 0x8bc15a89590d02 0x4f4166832f0486 0x31ba130c1e70096 0x4f42aa81d104ca) (w 0x31fc20b428b84c2 0xb9c1618b290316 0x744132832f0b7a 0xa2c15a80031b86))) (q (q (w 0x5242cf813d04c2 0x2dd209ec1e705da 0x62c2de84171652 0xb9c16182cd0bd2) (w 0x167c630832f0006 0x9860f382ed0292 0x1f3a145c0650601 0xa2a177c7dd0c42)) (q (w 0x27e4130828b84de 0x2a745614261827a 0xc6420b82ef01ee 0xe9417c81e70616) (w 0x27e415a826105b6 0xc02130c04b027a 0x27e4130806502ee 0x4f60198257027a)))) (q (q (q (w 0x59a130c57b02ad 0x10b424d43cd8622 0x10665b18a48882b 0x107e443862310f9) (w 0x10a63ec86230f9d 0x10ae48b861f1225 0x1832217c5c70005 0x12f221bcd8b0c46)) (q (w 0x36b43c3443b8636 0x922223c8c700ca 0x188c486424984fe 0x188c460444d91da) (w 0x9242264461916e 0x90c025841f08c7 0x27420c813d0006 0x924495446f845e))) (q (q (w 0x12c246c16d126a 0x27420c80030486 0x11bc0be822f08de 0x1fe46858248813b) (w 0xe220cc13d0096 0x922237c0f71352 0x1f643ea8771049a 0x12c13f841908de)) (q (w 0x5b419782c3027a 0x24d404e817502fa 0xbc001817d02da 0x4342bd8aa8849b) (w 0x1204047446f817a 0xb7c172813901d6 0x1a4c3468651130a 0x4e6061827f1a2e)))))))) (q (q (q (q (q (q (q (w 0x12de0af84290006 0x13862148173088d 0xe425b80030272 0x10dc16d802f083e) (w 0xb4c16682d5049a 0x12c04e832f0586 0x3dc39c409d827a 0x27604e80ec8273)) (q (w 0x4f419f817d1511 0x5b43f240ed813a 0x27419f80ed049b 0x2a24126409d827a) (w 0x3b609e833f02fa 0x1fec3f384190005 0x3b404e831102da 0x169c6c9878a8833))) (q (q (w 0x250c5508065091a 0x12c13f82df0d4e 0x3b418882f9027a 0x12360a9809d0006) (w 0x139604e83111ae9 0x1064272848d1b35 0x22a4311889a8833 0x914162861a891b)) (q (w 0x9240c585670ac6 0x229c3c7844d0a46 0x4f4025882d11fe 0x118a0c5c1c30292) (w 0x8bc0c58623123e 0x62e0a4813d0096 0xb6c09e8165088d 0xb7c3538a570316)))) (q (q (q (w 0x106420f843704fe 0x17bc09e804b0006 0xc4418d831f05f2 0xb6a0c5c0ed013a) (w 0x1aa431c8ac302ee 0xc463827f05be 0x12c20f842902d2 0xc8418882f9027a)) (q (w 0x12e0c580ed013a 0xed4025817d0315 0x6945d4404b827a 0x222a04ec1a70342) (w 0x184a076c8870c3e 0x14ec29c809d09a6 0x172c0e08ac2813b 0x9fc299852d0fea))) (q (q (w 0x80c0ee811e827b 0xcb40b582710aa2 0x369412b817d0656 0x1a4a08fc04b045e) (w 0x179c16087f109ea 0x26042bd8b450366 0x7945c1838f023e 0x37bc3d183ab0912)) (q (w 0x2cc4f9800304fe 0x5d41178da50072 0x54401789350096 0x47e0be816d04ae) (w 0xa0c05384330c55 0xb82053c0f70172 0x326a05cc2fb04f2 0x5b40be822f023e))))) (q (q (q (q (w 0x5462598670823f 0x279a08fc17b023d 0x19403983010826 0xb3421b416b823e) (w 0x7061378d5c8317 0x916473862111b1 0xe3c1ab803909fa 0x2dec1f383e913e2)) (q (w 0x27e40af806913ce 0x12c019811f00ca 0x188445842498006 0x99454142839136) (w 0xc940af83a48757 0x101c47343b5823e 0x39c558440791ea 0xa0413b811301ca))) (q (q (w 0x269416082bf030e 0xe40f382ed12f6 0x1d6c46c82db0006 0x1884304875f0cb2) (w 0xc0416d89f1080e 0x27e40b48165144e 0xc01c85d102d6 0xbbc0f381b307da)) (q (w 0x5944fc40e5823e 0xc3c15e80e482d7 0x70c17382b5076a 0xacc5bb81d119de) (w 0x47c01981e705f2 0xb340e840e58072 0x16dc12442bd85a6 0x47c019826f0602)))) (q (q (q (w 0x80c55180dc8493 0x17744fc824915e2 0xc040e8837f00ca 0xcbc174826f04d6) (w 0xe429d8283045e 0x17841d582bd13e6 0x37608f80330096 0x2a942e0857301c9)) (q (w 0x37415981d104d6 0x12c08f85e10756 0x34e42dd40dd8066 0x2d3c2f08aed01cb) (w 0x12c06e858913e6 0x92603289f881bb 0x1624576897d01c9 0x24b4139809081cb))) (q (q (w 0x69c1aa82e908be 0x90c1c181e306d6 0x16ec67a820303a2 0x6cc1178aa50b7a) (w 0xe42f681e7056a 0x37415e89f301ca 0x12c08f80330506 0x324c28788d88123)) (q (w 0x3c40818979165a 0x9fc16089cb0d26 0xdac18c841705de 0xbe423d81e703a2) (w 0x143c089426b88a6 0xd6c4f385f713e2 0x12c36e897908ee 0xb6c061847b0506)))))) (q (q (q (q (q (w 0xace08f81e70072 0x126c3128d030601 0x19644e7870f02d2 0x1b5c03c82af13f2) (w 0x170c2e282210dbe 0x188430488d919aa 0xe406189f1080e 0x79c140818705de)) (q (w 0x289c1d242218006 0x1c2c3ae82c10442 0xed418782b30d26 0x114c135819f0386) (w 0xcbc1aa82f905ce 0xfb42db8383124a 0x11ec15a81b30b3e 0xb6c06185730006))) (q (q (w 0x39404885391686 0xa0c2f6804b13e6 0x79c06e82bd0072 0x15ba0cfc11f0066) (w 0xe3c122842d1032 0x17dc1f3815f13e2 0x1a403289e713f2 0x30c0cf8b090602)) (q (w 0x24429c8b4305b6 0x27cc01c800301ca 0xa0c02585ed08f6 0xcc0f380dd057a) (w 0x3dc2bd4091823e 0xc040b2824881bb 0x39608f803302ee 0x91431c8b7b16b1)))) (q (q (q (w 0xcbc23786930632 0x9fc2d985b50582 0x12c11784170406 0x47c0f382b50366) (w 0x67c1458dda833f 0xb6c4fc811f03a2 0x2cfc122419f823e 0x3c408189e706ae)) (q (w 0x250c4e5864f0a8e 0xb04197869105f2 0x105c101827f0b6a 0x79c0d9804b045e) (w 0x88629b854b023e 0x3c412289f1093d 0x19fc1798aa3139e 0xe3c496823704e6))) (q (q (w 0x16d467a856b03c6 0x8841b58ddb0486 0x3940cf815f05de 0x27cc001803905d2) (w 0x2442a9855503a2 0x12c15e82b50366 0x24608f803303ce 0x12c197821f181d)) (q (w 0x17a44f9809104ca 0x24602580910756 0x2ffa072c2d30315 0x8bc13180d70c46) (w 0x143a0c5c091023e 0x1e0406b8623196a 0x1a4c463897902d2 0xb0c16a8be31212))))) (q (q (q (q (w 0x6cc0f2818b065e 0xcfc117844d13e6 0x694017841f0072 0x137c21484b30006) (w 0xc7c025858f0c32 0x62e048811f132a 0x1174463815f0851 0x2f743a086eb0b56)) (q (w 0x12cc0c5807b085a 0x163c2e886190006 0x12c19f831f1726 0x2654017841f0072) (w 0x80a0c5c091023e 0x11ec2f689f30c16 0x67e00184b30a86 0x1b5c1608abb0e5d))) (q (q (w 0x10b40cf86710d1a 0x774061800304fe 0x10a413882db0206 0x8bc0af816902ca) (w 0x107c01c804b067e 0x62c0728995005e 0x19c20cfc11f0122 0x434067842d012e)) (q (w 0x231a04bcbaf0cba 0xc01c8097033e 0xcfc4ca802f083e 0x272a0cfc11f0122) (w 0x310416d80c30e5e 0x1aa446386eb02ca 0x9fc2168a6f012e 0x40c17c8039067e)))) (q (q (q (w 0x67c19783210852 0xbc20f818b01ca 0x24408f807b132a 0x276c270418b8006) (w 0x33c4ca802f083e 0x47c048833f118e 0xb0434986390072 0x9fc01c88c7019e)) (q (w 0x2654017841f0006 0x67e08f8091067e 0x280c48081e518e5 0x62c025822f0c46) (w 0xb0434986dd13e6 0x67c0b282db0186 0x107c001827f0072 0x11340d98995005e))) (q (q (w 0x74608f8091067e 0x74447581e501ad 0x27cc0d9819f02d2 0xcfc025822f089a) (w 0x47c0488995005e 0x7c597404b8316 0x29c318874b0e7e 0xbfc05c8153027a)) (q (w 0xb940f7818514de 0x71c07c865d130a 0x197c4bd82c11a2e 0x4dc24a82d90bce) (w 0x1eb4331409184fe 0xbfc0c281c70122 0xb9405c8d170582 0x197c4c2897b14de))))))) (q (q (q (q (q (q (w 0x3e424a85e70cba 0x24613f82d9026e 0x307a053c0330979 0x17bc04880a71696) (w 0x122c001825319ee 0x246025802302f6 0x33dc05381751b11 0x94c048804b0046)) (q (w 0x2132048c04b0046 0xcc1298cf7097a 0x346a053c04b0046 0x33dc0538091097a) (w 0xcc025802304a6 0x29e25e84368123 0x12c011825319ee 0x107a048c0330122))) (q (q (w 0x12c011846f0626 0xb6c0018033067e 0x2e6048832f05aa 0xb54161848b08d5) (w 0x5d41978313044a 0x12c01180910172 0xd6411e40b982a6 0xcbc16680b9109a)) (q (w 0x12c0118cf70122 0x2042ca85808123 0x8c2f2861518a6 0x2b0a040c0330096) (w 0x21ec3d482550af6 0x54c43087cd1772 0x9fc50e8b668173 0x4b4001865d0816)))) (q (q (q (w 0x546d78ac30ba2 0x362460f8c530022 0x31ec5a58d19109a 0x26ec21d81750102) (w 0x2440a9803319ee 0x47e025802302f6 0x94c20f80f708d5 0xb5416d80bd0586)) (q (w 0x33dc21d843718f6 0x47c19f804b0046 0x2efc30c413d8066 0x76409e842909be) (w 0x1ec21d843704a6 0x8c67b8091023e 0x8a048c0330096 0xe208fc04b14da))) (q (q (w 0xb6c63d82c3096e 0x231c025802302ca 0x78c019833f0122 0x29c019841f023e) (w 0xcc025802319ee 0x31ea053c03303b2 0x20602580230102 0xcc67b84bd1851)) (q (w 0x20402580230122 0xe42040c0a702da 0x12c01182cd19a6 0x25c01c40919376) (w 0x36bc0b68c1f0d6e 0x213400880150016 0x26ec67b84371696 0xcc02580230006))))) (q (q (q (q (w 0x4fc04680528017 0x89c32c80e706c2 0x1fe416386ed0a86 0x1f7c3cb8cc50f76) (w 0x1d3424e87f50fd2 0x10b413f8981012e 0x1f9c12a82d68023 0x4fa008c42d0022)) (q (w 0x19dc4a0803b0156 0x29bc2d6821107fa 0x19544c2873105ca 0x242432e8661058e) (w 0x1f3451f84f1017e 0x236c47187850f52 0x156c00887f110f6 0xcbc001825d0486))) (q (q (w 0x204019804b0046 0x2bfc42b40118262 0xdbc00887e510c2 0x2cc2f6854b0ab2) (w 0x5d428c8039005e 0x33dc284817b02da 0xcc02580230006 0x185c25986150ae6)) (q (w 0x1c0c22d83068023 0x25c463815f09de 0x8c0018cf70072 0x18542c686170096) (w 0xcc03d833f0102 0x176c008802f083e 0x244019800b0526 0x10c40748cc88017)))) (q (q (q (w 0x345c23c8477058e 0x190c34a86d500c6 0x1e1c2d687370e5a 0x23a440f889911e2) (w 0x280a008c33f0186 0xee65a850f135a 0xcfc16d80110c46 0x188c3c340118072)) (q (w 0xec16d40539abe 0xee3118039067e 0xe040338a851181 0x5942f688c7070a) (w 0xee311803b0922 0x2361ab8a3d18e5 0x188c0468dff0075 0xe4025802304ba))) (q (q (w 0xfb45bd8cca8077 0x1904218816e811b 0xf8429f80410b9e 0x1b3450e80630582) (w 0x1b7c36d86d70d2a 0x152c2f6847b08ee 0x59416d80110186 0x11841ad8067118e)) (q (w 0x2264478808d199a 0x1134029803b103e 0xe4017841f04fe 0x12cc26f89ab0852) (w 0x185c19f848d0ae6 0xa4c2ed8a870c2a 0x90c4dd855b0bde 0x8c197800304ba)))))) (q (q (q (q (q (w 0x20401980910096 0x10fc1d840118016 0x540b6817509a6 0xd1c00884371696) (w 0x8c0198cf70016 0x2046f989bb0096 0x2e2a005c04b0046 0x4600586110792)) (q (w 0x8c28d807f1735 0x5600583290096 0x1ec20f874f0851 0xbe41c783af002a) (w 0x320425983110642 0x4402580230016 0x2e2a008c03303c6 0xf8200ac00b0c22))) (q (q (w 0x9fc1ad82df0d46 0x1e04230844d0072 0xe9c001833f083e 0x541c7801109a6) (w 0x2c18882f90066 0x12c62d401183c6 0x231c54f8038802b 0xb6c019841f0852)) (q (w 0x440be816902ee 0xc8417c801503c6 0x2b0a008c00b0622 0x231c16d80b301ba) (w 0x5dc19f841f0852 0xc44190817d02d2 0x96c463403b8016 0x33c061845900a7)))) (q (q (q (w 0x33046a2407f8072 0x1f9c03388770912 0x1df443a8c8902da 0x8f40f1807f1366) (w 0xc4417c823f0356 0x30741c880030076 0x8c18f80111346 0xcc005831b0096)) (q (w 0xbe403f89b3083e 0x78c11f81ab0622 0xcc0058003047a 0x1e7a008c04b0046) (w 0x1f9442b817b135e 0x78c008804f067e 0xc8417c8039047a 0x8c00580330622))) (q (q (w 0x46005832b0096 0x36aa01dc32b0015 0x21440f1842d0206 0x27411e80391b5e) (w 0x346c1908d890066 0xc6c18f8c1d0022 0x12c01180030016 0x13e01d800304fe)) (q (w 0xf4c0d589811395 0x8c4028613047e 0x2c19082f90096 0xc13f803b0022) (w 0x274c05c87f08103 0xc4419082f91302 0xe32046c03b0016 0x2340a58adb1a8a))))) (q (q (q (q (w 0x17442ec85e30a3e 0x2e6c03f80390102 0x2c18881d70006 0x5ec0d080330022) (w 0xec027816d05a6 0x2992027c04b0046 0x12c011807f962a 0x440058311063e)) (q (w 0x23638980388103 0x1d1431280371971 0x345c0c182c50c82 0xabc21880c31396) (w 0xcd404680530072 0x18e44bd89ff0b9e 0x1a9c35486a51286 0xc4417c85ef14de))) (q (q (w 0x1134291827f0076 0xc0a4804b0046 0x2c0278033063e 0x18cc3a140378022) (w 0x1d14322864103d2 0x17bc0c181b70c4a 0x148c13f81c305f2 0x10dc0018149089a)) (q (w 0x3fc008831b063e 0xcc214803701f6 0x246027800b0642 0x1c3432282af0c49) (w 0x26cc34a818503d2 0x70c17c80910582 0x524226852304fe 0x3ec07f80110006)))) (q (q (q (w 0xdc07b80530186 0xcc21b83210852 0x2c18d831f009e 0x229c31188988123) (w 0x26ac23d80c0812f 0x194450e86cb01d6 0x1a44349868d14ae 0x24414e82a11a2e)) (q (w 0x148c24680e50a66 0x6840018149089a 0x40c03d80f10022 0x3dc02980c3012e) (w 0x10dc1908429006e 0xc6c18f804f0066 0x85c160407b8016 0xbe43a186950c76))) (q (q (w 0x12c011800304fe 0xdc07b80530186 0x13c01983210852 0x1ea01bc03b0016) (w 0x9fc01b85cb0ba2 0xc0a4844d0a46 0xe4008804f0066 0xee019833e806f)) (q (w 0x1f94033808110b9 0xec0be816d0ef6 0xc6c18f8037109a 0x1fc43b40378016) (w 0x5f43be801100ce 0x12c011816d0fce 0x107c18d831f183e 0x2c18880370066))))))))) (q (q (q (q (q (q (q (q (w 0x2c0bd816a8017 0x97c20289948023 0x54005804b0046 0xee0258214806f) (w 0x2a439d86e701d9 0x6f4025802302ea 0x265424780371066 0xda027c00b0076)) (q (w 0x2c01d81bd0dce 0x2c0ba899480a7 0x2fdc0de407b8076 0x2c001804f07a2) (w 0x7844ed404f8076 0x3b4067852304fe 0x333c55580390856 0x6f401b85ed0ba2))) (q (q (w 0x9641298ba9188a 0x2dac0258023002a 0x2c01d83d100f6 0x13e02789f30006) (w 0x1904291856d122d 0x29bc17f86310e96 0x60c0d78985143a 0x3dc02982910cba)) (q (w 0xa4c0ed827f13b6 0xf4403d8b6b1752 0xd242ce89f30006 0x94c12c804f0ab2) (w 0x275c0258023002a 0xec0de80370916 0x2a407640158016 0x26540bd8015006f)))) (q (q (q (w 0xec02580230016 0x9fc09c89da802b 0xc01b801503c6 0x81424581750e76) (w 0x8c4ca817b02da 0xde00581bd0096 0xee0d781b709ed 0x271c12f822314c5)) (q (w 0x12c0118015043e 0x32f44d9404f806e 0x97c00a81e300a7 0x79c067804b0046) (w 0xdaa03dc00b04ae 0x1ec20b807f99ba 0xcbc17c80030072 0x54005804f057a))) (q (q (w 0x95c025802304be 0x2c03f404f806e 0x12c011825f002a 0x14c20b407b84ae) (w 0xc01c80c300f6 0x97c00a81e305f2 0x2c0f3804b0046 0x95c027801105b6)) (q (w 0x2ca4531400b806e 0x2c4e38cf7059a 0x12c011803704be 0x352c120400b802a) (w 0x56005861c8023 0x12e16080378d2a 0x4ea027c00b1a75 0x1c6c5de4053820e))))) (q (q (q (q (w 0xc6c2ed8be90c2a 0x2dc400587fd02fa 0x2fa4282872d0802 0x1eec3f687fd02fa) (w 0x356a03dc00b02e6 0x281c24184850436 0x1fe00585990a0a 0x1fc462802f16a9)) (q (w 0x23043e487a5017a 0x1bc44688b91026 0x5dc5f4807b00e6 0x5a43e0817302fa) (w 0x1ee005824304de 0x1f244628c750b31 0x300c0b2803302be 0x1dbc5e0859880ff))) (q (q (w 0x1fc0348b710ee2 0x300c0b2803302be 0x368c601816d1792 0x1452034c07b045e) (w 0x2c288407b8016 0x20600585ae80ff 0x181a048c00b0b51 0x2c30140978016)) (q (w 0x29e0058512813b 0x2762054c00b0c09 0x2c4b040ab8016 0x30600587508173) (w 0x1d9a06ec00b0a09 0x2c4ef40e58016 0x3a6005895e81cf 0x1dfa075c00b0ed1)))) (q (q (q (w 0x2c50040ed8016 0x4c60058a06823f 0x24ea09cc00b07b1 0x2c4a2413b8016) (w 0x5260058a94827b 0x13ea0a5c00b0ccd 0x2c55e416b8016 0x62e005855c82df)) (q (w 0x2b420cfc00b0cad 0x2c41341bd8016 0x75e0058a6a83a3 0x25c20ecc00b15f1) (w 0x2c58641db8016 0x7860058b1883bb 0x2d520f3c00b0ed5 0x2c56042038016))) (q (q (w 0x85e00586f8840b 0x8b2110c00b0a41 0x2c41742258016 0x4ae005812a844f) (w 0x4d2116c00b1085 0x2c34541358016 0x50e0058142848b 0x1e9a124c00b0d69)) (q (w 0x2c46b42578016 0x456005811484b7 0x2db2131c00b1745 0x2c5ce42658016) (w 0x9c600585cc84d7 0x17ca141c00b0ea5 0x2c656428b8016 0xa860058be08523)))))) (q (q (q (q (q (w 0xd0a157c00b1041 0x2c03042b38016 0xad6005874680c3 0x16a15ec00b15cd) (w 0x2c042405b8016 0x64e0058192810b 0x9f20e9c00b03a5 0x2c05a427d8016)) (q (w 0x2e0058034816b 0xb8a01ac0dd0ea9 0x40c25f83030316 0xb364c187588317) (w 0x34c216dc27f0171 0x22fc171c0eb0a46 0x170c04e42e5917a 0x8fc1618d96813b))) (q (q (w 0x221409e888285cf 0x1fcc49f808085d3 0x278c4a942ed8ffa 0x122a177c7f90ff6) (w 0x364c42b42ff82f6 0x21da180c8851106 0xc1e443887d158a 0x89a145c27f0515)) (q (w 0x78c122430f8206 0xc6e562886c8627 0x2d0c07b88330261 0x1dec5cb81690fca) (w 0x219c562896510ba 0x12ec43084b310b6 0xbc42b847b0f86 0xcfe019886c863f)))) (q (q (q (w 0x37437a431f863e 0x11ec055431f863e 0x11642b7431f863e 0x11ec43080e90dba) (w 0xd0e18f88630072 0x219c51983d30e69 0x218c1a184d310b6 0x4c4126431f863e)) (q (w 0x11d421184ab01e2 0x219c42d8a3309a2 0x3a436e856f10c2 0x218a1a1c03908f6) (w 0x11ec1a183478b32 0xd0e18f88710f86 0x21c43e1847b068d 0xd1c247841c868f))) (q (q (w 0x20f218fc31f0686 0x5d418f434380da 0x15bc4d280e4868f 0xdae2fd814a86b3) (w 0x7821c0c94301d5 0x33c098438381ee 0xe3658b88d8870b 0x52c39884b3055d)) (q (w 0xfb409d42af81d6 0xd1c431847b074b 0x15840f7839a8757 0x215c434899f05c6) (w 0xc7c1aa84530fc6 0x17dc4358575092a 0x29cc259886710b6 0xffc4db86c701ce))))) (q (q (q (q (w 0x4ec05583bd0982 0xd1c43183d708f6 0x15821d7c85910ca 0x21a44cf82e315f6) (w 0x21b4363857510d6 0xd2c1b78369136e 0x17bc42d885910ca 0x227a1b4c86b10ba)) (q (w 0xebc4368869133e 0xeac42e85f706d2 0x394383813b077a 0x216c43380e714e6) (w 0x218405584c10bde 0x11ec1a388630e66 0x2cc08c8bc286d3 0xc7c4338869026a))) (q (q (w 0xd54229847b0072 0x218442d88671686 0x218c23d83690e66 0xe245844119868e) (w 0xfd4436877b0232 0x4ec1d5836907e6 0x4661a3886308f6 0x32641ae84270ddd)) (q (w 0xfc442c886510d2 0x218c18f813708f6 0xe45a183bd068e 0x21821aec86710b6) (w 0xe41d585f71c1e 0xd7442e885b10ce 0x4ec07289a50232 0x11ec1a388630156)))) (q (q (q (w 0x66624a819886d3 0xe2621384510291 0x1bbc359842d03a9 0xffc1b4899f0712) (w 0xc7c09b885910ca 0x11ec09d80ab077a 0x3944ff834710c6 0x34f20eac1190072)) (q (w 0x267c1c486ef06f2 0x75443687290332 0x21c41ae885d10d2 0x216443280390232) (w 0xc7c09b886710b6 0x4ec05583bd0756 0x26941a3886308f6 0x124a08cc0e50e0e))) (q (q (w 0x4641a78349068e 0xa3208cc31f02e2 0xc6c4314199854a 0x360c43141d590ba) (w 0x1e8425d830e854b 0xc6e3ca87ab0f52 0x2c8a11dc27f0475 0x3784183431f8246)) (q (w 0x31d445b434790fa 0xd7646687868693 0x1b744bc807f0225 0xda61ee813a8227) (w 0x2bca1bccd4d01d1 0xd44c643ab897e 0x120409a8850806b 0x6940d081a711d6))))))) (q (q (q (q (q (q (w 0x2b2c17143af8f5e 0xd42ba8aa7060a 0xd629180e714e6 0x23f401a89a71201) (w 0x6cc0d7802319d2 0x2e434a8277057e 0x1f4c16d8881002a 0x14e4295853509aa)) (q (w 0x6840d3883710a2 0x16ea0d7c4b3034a 0x23ac29c8537074a 0x9fc64e8880860b) (w 0x6bc27980b904e6 0xc161835306a2 0x17b416a87af0186 0x31720d7c53b0a6e))) (q (q (w 0x240447e80e70a46 0x120445d8305074e 0x20dc42888eb075e 0x6940d081a70006) (w 0x2202182c38f0f5e 0xca461482db0506 0x6bc56d830502da 0xd4c16a87af0186)) (q (w 0x14ec29b85ed0586 0x6940d081a70006 0xca41418c28835f 0x30c68b888102da) (w 0x5434a82d50f5e 0x17b416188670072 0x69c001853b0a6e 0x2372141c1a50342)))) (q (q (q (w 0x134c4d1430586b2 0x12a428b83e686a7 0x15d42918561071e 0x2ce4211890111fa) (w 0x29cc45d8475160e 0x3940738135134a 0x30c1828353106e 0xa0c23d848f0f5e)) (q (w 0xc428803910ce 0x6940d08535034e 0xe3c1f0428386a2 0x2d1c0b4883e860b) (w 0xfb43fb8e311202 0x7840a586f501ee 0x6940d081a701ba 0x12cc17c828311d6))) (q (q (w 0x185419087d31346 0xc43385390a76 0x69c0d08b4b1102 0x15d41714353834a) (w 0x2ce465d88dc874b 0x31a41c78b0b1176 0xa0c47583510a6a 0xd4c07586cd106e)) (q (w 0x24040d281a1034e 0x11ec0d788dc86a3 0xa0c475813b02f2 0x6944da8353106e) (w 0x6be43381a1034e 0x2a9c1c783f318b1 0x24041a888fd0a46 0x214441b828311d6))))) (q (q (q (q (w 0xd4c0738a73136a 0xfb40d281a1034e 0xc0d783ed1c62 0x266426a899a8343) (w 0xd5c2118378834b 0x3620d3c0b70072 0x28a465441af82f6 0x2c02387e50ff6)) (q (w 0x288c5ab82f70602 0x16e411f832f0046 0xb542f681710a96 0x3a407286390e0e) (w 0x129c0148007016e 0xcf406c8b4307d6 0xd2c2108a3d14fe 0x253c0d78a2d087e))) (q (q (w 0x68404d80df0056 0x81c0d1828e8507 0xa0a1a8cb5b0e12 0xa0e00180d902ee) (w 0x1fca1a9c5fd05bd 0x1dcc3fe8b3d0806 0x6bc58043af8ff6 0x10f41a7834b01be)) (q (w 0x317a0d7c09b0506 0x35a405343b184be 0x37403286f50f0e 0xec40118a2d07da) (w 0x6bc5268a970e3e 0xa0c618843d08ae 0x133a1d8c09b01be 0x2e1c40043b58056)))) (q (q (q (w 0x29341d887f30fe2 0x108c0d7871f076a 0x30c454b80df0056 0xa0c21e8457069e) (w 0x5b406fcbcb0136 0xd3c1d0843c835f 0x26c1d384408507 0x23245078c6c869f)) (q (w 0xcc13280e510c6 0x2bf41f683510416 0x287c0d7842307d2 0x26c06d802b0052) (w 0xa44fa83e88053 0x36c01581af0006 0x57c0b4843f0136 0xa0c1a783b3094e))) (q (q (w 0x59406f809b143e 0x69c1f5402981be 0x6841aa40298052 0x36e0d089aa8137) (w 0x28ca06fc1a10265 0x6845a141338342 0x6be0d086d0834f 0x141a105c1a106f9)) (q (w 0x6845db42838342 0xd460d08a30869f 0xf521aac1a119a5 0x68468e437d8342) (w 0xed60d084dc8763 0xe420d4c1a10351 0x68452d43918342 0xf460d0851c8793)))))) (q (q (q (q (q (w 0x386a1e9c1a11955 0x6846a243d58342 0xff60d08ba487b3 0x6720f2c1a103c9) (w 0x1cbc0eb419d8342 0x90c12f802303d6 0x35620d0c87d11de 0x3ec0cf862505f6)) (q (w 0x6c4145827f01fe 0x1cbc01140fb835a 0x2f8c56f819e81ff 0x23bc07f800304fe) (w 0x218c072897b0046 0x8fc355896681ff 0x25ec11e8209142a 0xb0c047c08f01ca))) (q (q (w 0x68443e80ff10c6 0x68411e80fe835b 0x31840df41b190fa 0x1c11f81bf8066) (w 0x21f407f81b10412 0x6b41978c250342 0x3fe43e81a101fe 0x218a01dc03b057d)) (q (w 0x2b942b2408f811e 0x90412181e30fc2 0x30c15f81ab047e 0x39c4bd8a730072) (w 0x218c47a866901ca 0x23bc47881650f56 0x6b616d80028343 0xe401780c310fa)))) (q (q (q (w 0x6c60b287ab10c6 0x6840ffc1ff01fd 0x56a0d0c1b111ea 0x78c6178c430a52) (w 0x1f820d8c23d13d6 0x30ba16dc8f50486 0x8f40d881e3024e 0x1e0447888ef05b6)) (q (w 0x6840b488f503fe 0x49c59284548363 0xcac0f181fb185e 0x6840d8823f0482) (w 0xfda0d8c8f503fe 0x23c40d8808f0486 0x5a43c388ef03fe 0x6c647a81a1116e))) (q (q (w 0x15e40e4805d0329 0x345c0408be30176 0x1cb4149800300c6 0x374027860d12f6) (w 0x90c12c825301ca 0x3fc04788f10f02 0x22dc0d8802f10fa 0x5a43d587870342)) (q (w 0x23a444c881f02ca 0x1832027c86311de 0x37ec532405d8876 0xc13f805d19ee) (w 0x21f407f80150c76 0xb0c431802f18f6 0x78c008405d809e 0x18ec07882df0d56))))) (q (q (q (q (w 0x39400a81e112f6 0x218c43e830304fe 0x57c3e7805d11ea 0x78c62389f08023) (w 0x23b447883a5006a 0xb641e483fd04be 0x23d447788e90022 0xb1c0af87cf00ba)) (q (w 0x218c0b287ab058a 0x46001822f009e 0x78c01ac66905c5 0x23bc476823d18c2) (w 0xc008805d04b2 0x25ec084803a8023 0x21f407280b90262 0x23a444c88ed13fa))) (q (q (w 0x1eac05e820d10c6 0x218c161839105aa 0xee12f80110fe6 0xc6400183830f9d) (w 0xff4612887d0c1a 0x318401d89c705f2 0x443f988630066 0xcb41c8403b84be)) (q (w 0xa027c32d13fa 0x23d411e81e3074a 0x23bc01d88f118ca 0x292a027c04f11da) (w 0xfb43c08003156a 0x39c53988f50fc2 0x97401788ef11e2 0xee01d804f0486)))) (q (q (q (w 0x6ac18e8b150481 0x9fc68b82c10586 0x35e445b80e512f6 0x4c407b87cf02e6) (w 0x21f44318039019e 0xc00887f30076 0x22454d84388023 0xd6c09a8379088a)) (q (w 0xee098803d00e2 0x1e5c3f780b30459 0x6ac01b82ba809f 0x7d417882730472) (w 0x97419782c3190e 0x263a01bc7570fca 0x1f8415087fb023a 0x90c3fe893f1002))) (q (q (w 0x321c19789c7005e 0x1d5c3f98ce702fe 0x6444004037806e 0x97449f802f00bb) (w 0x1eec3ab832f138e 0x1f9c01b82d502e2 0xae451a40378fe6 0x1c1c4ff85490b9e)) (q (w 0xcdc19880e5134a 0x21644508003066a 0x1fcc05e813080c7 0x2c4c09640898f56) (w 0x28bc147408f895a 0x284442281a88177 0x11d207fc1fd178e 0x37c448d412d87f2)))))))) (q (q (q (q (q (w 0x1bd403d87330156 0x100c1ae417f81ba 0x1bd40bf8263130e 0x841b2417f81ba) (w 0xde423f803d020e 0x18c21683590262 0x6a60178a468343 0x121c2508b410dc1)) (q (w 0x233a0d8c063072e 0xfd41ae41c9971e 0x1ea0fdc26504d6 0xdcc0e9407b8902) (w 0x7fe031850b04f6 0xc5da85230625 0x1c4c07880fe841b 0x9065ff8022845b))) (q (q (w 0x3a431c871311a5 0x21b409087fd01e2 0x94e706891a8243 0x2fea131c3690229) (w 0x4843c788c102b6 0x3c00b8bc502ee 0x25fc16042bb8012 0x9cc01180e512f6)) (q (w 0x234c15d805510da 0x261c15a878e80ab 0xcbc5fe825d11e2 0xa3415180551182) (w 0x8a0ccc2bb0332 0x24340e88da100ae 0x1cf448984b1071e 0x8ac0db862c851b)))) (q (q (q (w 0x18c0678af50582 0xc004828c8577 0x6660cc81210142 0x24344bf8711054d) (w 0x2a42be85d30c8e 0x70c5ba82f9012e 0x23fc4168d8b040e 0x246c01180dd0eaa)) (q (w 0x70e07589431226 0xc34106c20d1219 0x244c001800f0386 0x8320e1c1210e7a) (w 0x2afc106c913071e 0x70c6738d8b04b2 0x12cc54685971416 0xa24258838f14aa))) (q (q (w 0x284090873d0332 0x8c15b8d648387 0x2840078c4303fa 0x2d942ce8cf50242) (w 0x2840078c43151a 0xbc0cc81c30242 0x5a45ff42598332 0x1c9c01183d31aca)) (q (w 0xa360908259002e 0xa9e09e82b908f1 0x173c153820b18e5 0xe3c25888d30846) (w 0x39c12286dd143a 0x21b4486852301d2 0xc00b828d1226 0x48412c82f703c6))))) (w 0x51b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,114),(2,14647012050793696149510),(5,6862891436129814568982),(8,128657894269024),(10,432),(12,107212048482320),(17,1425454),(18,59485062437019639940397353020015870024),(19,96768768417927),(20,14161666199),(23,2072763),(24,132505111486639),(25,2072817),(26,5111761502069503036140275435831338),(27,1008902534402097182),(28,86),(29,2312449737668424247285254487007254),(35,10552249264671740616726),(36,71636529590043332133920904),(37,30239925518358),(39,47758178202943549673701406),(41,104584701379487241093767187),(42,72543629778621976473133168),(43,11745148971),(45,936862529195171882),(46,9297870635222421454877),(48,123314123386406114666496025),(49,67),(52,113261845815343),(60,108816532138533191453835302),(61,1585320400987488281),(63,193520556802136),(64,1657386792527724592),(66,50032745373715),(68,8264852997332330274842),(69,12617973809),(70,157233854013466),(71,66499000662538279307149450),(72,1657386792527921232),(74,12766061198457352970266),(75,1711436585126035516),(77,116561924391106),(78,114852565067381536404766771),(79,111830250518345513156714546),(82,1085481873298555055),(83,193520556802128),(84,1711436585662906428),(85,6510313560),(89,10604445719),(90,106393515609144219029741656),(92,30790016974870),(93,139102986330258),(95,10551929455767118389273),(96,27506272499040244306853919),(105,118477903405421912725274630),(106,87421510426771),(107,1008919577906774112),(108,10604445847),(109,1139532216458084546),(110,413),(111,1013426478418354370),(113,132505043869801),(114,420),(115,416),(116,428),(117,424),(118,481935743771099215),(125,19109822904843713711790809726998298653),(127,129205167055002),(136,1825580289944514897476308764278790),(137,1062220261596219708961398120503),(138,48384350666774),(140,14563565622),(141,13355924648406880313355),(143,32438948806682),(144,1080984317495238768),(146,114363102470279),(149,517946396431958042),(150,3813563557349565451057300626683036591835922438),(152,2080587798),(153,123709622419650),(154,463919145969901590),(156,4243215057748501389391),(157,6510280784),(158,517972787932479526),(161,486447589735653418),(163,581900130816564151434016440476),(164,63779392733266),(165,6510313552),(167,76171182131329593450250374),(168,8458391237142673787398800298926106),(171,157232243359766),(172,11437697482706760646694),(179,8633923006042299809964),(181,3579082725447916797974),(183,32989308665882),(188,68725987041360),(191,5111761499046967292828344759574615),(192,80273610948643),(197,940939013525403961419945697309),(198,873792345753075846),(199,873796743799586950),(200,68725986951197),(201,1382802750310584181911351040286974821047517218),(202,14905419600110310195234),(203,123314123386405014953541657),(204,8855423545965573988464),(205,873797843311214726),(206,1139543212648005808),(207,481918149437308975),(208,2332729673507765141262236760924182),(210,8302021228702559617179),(211,119310703411353),(212,15772115119),(214,32439351566358),(215,1013430327245881538),(216,31606088075224252808746638118886206336143609446406),(220,10847144907794660253702),(221,8633913992245505245318),(222,53332421509149),(223,1085496164869267590),(224,132506990534801),(225,73753330420049890103156848),(228,123155503693913),(232,517972787932512298),(233,481935193277063238),(234,1080987069696376886),(235,26391433527334),(236,53332421484570),(237,32989308600346),(238,436899197472727065),(240,517946946456313882),(242,8670987648569691291822),(243,14020088505352482938909),(246,2170465435547780508135207559380998),(248,10994520702001000833034),(249,10994736874783114616842),(251,8043464980325101428760),(253,5111721879523256576128576716988495),(255,960673812940915499691307376719),(257,62266542610603328636444694),(258,50031738740758),(259,1053937981860438154),(260,1053944578930204810),(261,986402131405193370),(262,72544183167438337552310384),(266,16174628910),(267,66196141802114400809312278),(268,1414190210337841178),(269,1855545175393804336),(272,65894058065304357844541462),(274,1585320401255915597),(275,517964540790104090),(277,1819518574713471015),(278,86446866914429972905386015),(281,401447),(285,6369444191570174390306302847287351),(288,1080977171944702064),(290,58830449360938),(292,247617327665806401165731291165),(294,15099936798),(296,8855495624453017690256),(297,72543629796624279012343920),(298,8043618172539943247899),(299,3948067152569081397327),(300,9003092092289367040112),(301,8080367511959618904086),(304,53196979079923253549154326),(305,436897548205678614),(306,1134992878205673552),(309,9298086840444423774296),(310,132505044066449),(312,63779392602162),(317,117269494288334069109948482),(318,20771357899574858552920570202153041951),(321,98968060395688),(322,11289668611578937106450),(323,282270278373146871828672757766),(325,4243233054552609906714),(326,9003092092289903911024),(327,12081062034),(328,1010265462141132823407404638274),(336,9298167939323516289054),(338,1135030257507303478),(339,6936868843000473018281953585455155),(341,139102986379445),(342,7600716163088030679087),(343,9334899279189632622672),(345,481918149437284378),(346,53332220174353),(349,421969577030705656456758333513648002187274),(350,1008926169204654102),(357,101716369547318),(358,37782326473739374294351901),(359,34156102444244244965580829),(363,3394610782210705539094),(369,517973337956999210),(370,8634004031248475471914),(371,93698577108170782976466999),(372,8633913959253377761318),(374,911196412728069753011326812190),(375,896339316432751875460639875102),(383,123698749366295),(384,108207494769468566795665455),(386,1504313881341321286),(387,8855446074959296397370),(391,4243165518152532975645),(394,139100771688618),(395,1139513521471742109),(397,554663030919910800977254080536),(398,101166815223965),(399,102816082550923),(401,4169432588351825117201),(403,129205704024239),(409,454634856505789181738788928763192979030086),(415,16979460150),(416,14794739153262386675778),(417,19109680895795185801375669406971191302),(418,3691241495),(419,8855446074959296921658),(420,1008919576429928526),(422,132506252288176),(423,9335038905077571535002),(424,1085484072456282306),(425,94905289052747901348233258),(426,12081045679),(428,517963990832963606),(430,8264825971336050040848),(433,12027664488512367419398),(435,827042477460455760500823244872),(437,563014282167197776),(438,1053962173464789126),(444,47834259308566),(446,851283145722814632),(447,134702188298408),(448,359),(450,47832447049754),(451,8892123369431062618246),(452,517967839459205205),(453,9002983986654507769990),(454,8265123215508995792923),(456,101716638163116),(459,2028466290842674116885172300431366),(461,12175256455500821782538),(462,12175328513094859710491),(463,31243321878943707634555287773012210295862385197087),(465,117269494288329120636485649),(466,4612203994514123972650),(469,104576695600647841765367834),(470,1058470171944280203),(471,623994323983093655983325249566),(472,98967590625448),(473,1053962173263995018),(474,986399382491603098),(475,1630361895557537869),(480,132506722099345),(481,136129065463146919049809389030130734678022),(483,70730241049189036252618890),(484,102816149790888),(486,9335106446426121814188),(487,9335115465721481019580),(488,72846082653017258570875074),(489,1058466322848432282),(490,1085484072321990850),(492,8302025743848804311234),(495,7181492323),(496,1504246261309063238),(508,2028471242300489109506482273075206),(510,103916399616168),(512,563012082338488349),(516,129206509478033),(517,1139534415481421978),(518,8265123242997524987979),(520,12765583798203610259485),(522,12765664863547799822410),(530,2028466291749516060052333485178886),(535,6644457523),(538,12470404365078758055954),(551,11437229051169768464411),(556,1843223),(562,113262785183791),(566,130307833077937),(568,1630414672786972770),(569,12618036865563303231567),(570,1540279456911474710),(571,1540279456911376406),(572,1540278906820018198),(581,83566574952471),(589,1558296054712647754),(599,990912328102002771),(609,123314123386407213708361757),(613,12550791307),(619,856725237389638826925274611738),(621,139102919450829),(625,1013431425616298014),(635,2028404386284037923462673126735878),(636,1585329197751697487),(639,1585335794821431325),(640,12765709898993713274909),(646,139104060407965),(658,194620672491619),(683,117570471193471488694116358),(684,131957033337000),(705,1053944571010342955),(709,72846451538343741617324062),(713,67707889381477186628796509),(716,68725987016733),(717,9298244509318241820880),(747,1675407238955171892),(751,138554908508340),(755,10552519497145680912406),(762,846853145309220564801958363154),(768,3394610782212584628246),(775,117570471175457090184601610),(786,14351864145614343323654),(787,13893189766),(788,14499438098204019736582),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(795,14698438810),(796,3514655),(797,3547451),(798,8855491084563197567006),(802,14315123789751604543522),(806,3350805),(809,1008919575893114911),(810,3416349),(812,3547421),(813,3383583),(821,14499591248083033849922),(822,15101182006),(823,3186987),(826,132502963200081),(833,3481903),(834,3547439),(835,3186995),(836,1134993977180651567),(842,3547447),(844,8634071641874446803144),(845,111829881547431942942285874),(847,3350841),(853,10671570967),(856,80273610948709),(857,14942313105852063088706),(859,711649014735487006),(860,80273610948710),(861,13893189771),(862,1080944184179867760),(864,702641815480746012),(867,3187019),(870,3481935),(871,3514703),(878,3514711),(884,981886976972283931),(885,3514715),(889,1053922586415644778),(893,37783101309056311812907037),(899,3449191),(900,8633918497494601515146),(905,1288077325875011610),(908,10671571083),(909,8855364983771751915550),(915,1058448728716075162),(921,68725987041368),(926,1058466323049865370),(939,1008910232930467870),(945,132502963200105),(946,1085496717913841871),(950,13577312604388663763017),(956,11585348008035310067762),(960,1080987069696835665),(961,123314123386405015691821122),(964,129205167054982),(973,684627416971264024),(974,123709756661965),(977,1695939),(992,113260301303855),(995,1053958323832209555),(997,8855419042361449373723),(1008,563012083009585200),(1009,990912328639144093),(1026,9335151511563212128460),(1028,80273610948662),(1030,837749804301860922),(1032,12987196947361572855838),(1034,927821796849270862),(1035,1058448727440834699),(1038,981864992377716826),(1041,123615100291544634567647238),(1051,1135006073687965820),(1052,8634058125027646300298),(1053,122407096840658888262115334),(1054,2332724718724998253256490438705158),(1056,986403780672577695),(1058,102816485294234),(1062,98967590600758),(1063,120409073991837),(1064,98967590600806),(1066,113259361779743),(1097,76170591763467142023053466),(1098,539779337260333621221463228444),(1113,4612194984015663063088),(1124,1053965465825337440),(1125,24832065637),(1148,1612345298024603689),(1169,12322934001327489499206),(1171,129207314800721),(1173,86871083106351),(1175,8264979067335235330075),(1176,13577312604388730871887),(1177,981886980193509403),(1179,7158178969948368552070),(1180,103367400792108542871592982),(1182,1080943082252017745),(1183,8855148803293056737310),(1185,3481959),(1189,132502896590993),(1190,1053929183887835183),(1191,13893214406),(1192,12987070839973862924367),(1193,13355929156955920621615),(1194,3547423),(1196,11142297321521979711530),(1197,13892198471),(1198,8855419025868775497821),(1201,13960339527),(1202,1585329197751664657),(1204,132503701938349),(1205,139104596893867),(1207,103914385932346),(1209,1139513522008596634),(1210,80273610948694),(1211,9298167939323516395550),(1212,3514721),(1213,3449143),(1214,129207784661197),(1216,981871590654828571),(1220,1134987379708313724),(1221,1008886590141939808),(1222,14020088508102268911676),(1223,1058449279075868826),(1224,1053944575104409658),(1225,13355960682153647882282),(1229,14765744323),(1230,846816880928945627130434871318),(1231,128650578780214),(1232,12765664862997775466522),(1234,3449175),(1236,3209985700644520189978),(1240,3416445),(1243,14315123807345938333762),(1246,102816686686381),(1248,120409073901718),(1251,132503769120943),(1254,9731620888),(1255,3416411),(1256,91277847448039477437923375),(1261,1288061931101593622),(1262,1630433370859986986),(1264,981847947531182163),(1265,8633787858466026315806),(1266,1612416773058781282),(1268,8265123215508995563547),(1270,837756402579324955),(1271,981871589849776175),(1272,1135030266030686301),(1273,227),(1275,8296332496021207130562548075782162),(1279,3449203),(1281,12618009843414642122777),(1282,119852807610407),(1289,102816753819802),(1293,104576326557677776622018591),(1294,3416435),(1296,1053944579131490442),(1298,9298244482926741102748),(1301,14942159963120948469778),(1302,114363102060679),(1307,13208332681418425950255),(1308,129207784136843),(1309,1139543212648317098),(1316,139100771729578),(1317,896344759624742161511382515786),(1319,120410684514451),(1321,1008893187614048303),(1322,990912328639144083),(1323,3481963),(1324,120407194804371),(1329,132506990354608),(1337,3416427),(1339,916146359275120907338318757918),(1340,102815948423322),(1342,1504253408134668358),(1344,108202661326189092844003375),(1348,79168461463583),(1349,95667175735327),(1350,120410617782426),(1353,454634856505781752285016908601761049657410),(1356,563003285842837578),(1360,1080950781652107311),(1362,132506990739625),(1363,13356005721448725102666),(1366,1288059732078313497),(1367,12987070839973862924305),(1371,32039412254177977467813894),(1372,1139539913509396685),(1377,10551803352778528759833),(1378,62128917250127),(1379,563012083009732650),(1380,1053956123936522411),(1382,130306826453197),(1383,11745443974),(1385,113813010128967),(1387,109413152407687),(1388,7707939638875323974224144726057020),(1390,11437373169657520111647),(1392,130307229155533),(1393,129206576603275),(1394,13892198475),(1396,94904624852840169098043423),(1397,711654512695566364),(1399,891425031278863905493223014470),(1401,12765664863547799822362),(1402,11437373169657520209951),(1406,16174669990),(1409,102816283861146),(1413,100949475365906288218857546),(1421,129207784521837),(1423,9298240006267967611082),(1424,9298240006267967471818),(1425,102816082509963),(1428,130304208887976),(1429,132502896558225),(1432,269902967976462551764787347462),(1434,120960977616923),(1435,1053962173465280650),(1436,76171182131347190535807180),(1437,9298240006267967348906),(1442,10552375366564443258982),(1443,1585329197751697425),(1444,1085496717980688557),(1446,71032730812578761746538634),(1448,1630361895557636173),(1449,139100771664026),(1451,12685041810),(1453,102815746965650),(1456,102816686669997),(1465,1612416766616059942),(1466,103366643843242),(1467,16443482301),(1468,9298240006267967594703),(1469,129207314809039),(1470,13356379571894910541922),(1471,53332287078425),(1474,13893156939),(1478,112443752373284640605765714),(1479,1008889886260535383),(1480,247614002861602096447494873094),(1482,626468692572326017162544390299),(1485,1044958823440687288),(1487,15637733510),(1491,12766061192959392145434),(1496,9298244509318241714379),(1498,103366643761299),(1500,981868287690530839),(1501,16443138194),(1504,6510288921),(1508,1008919575893114927),(1509,1237137),(1510,16174669994),(1511,8043708259925788049435),(1515,1058470171944542378),(1522,193138595101796551330933850118),(1524,1008919576832639023),(1525,76171182131347188388020378),(1527,1630431714076123171),(1528,927827294809219100),(1529,120410080493714),(1530,11437499272096353927190),(1531,93465401024551),(1536,86871082917935),(1537,113260302041135),(1540,12617969311018801094687),(1541,7600896314770914394139),(1542,8855274911783164182555),(1545,163425616307353245215308726278),(1549,9298212975317508284491),(1556,810742502202261534),(1558,102816753819818),(1562,1080977166776803345),(1563,1135026963334570077),(1566,1000293334364073784938147889181),(1569,8634062630277010899082),(1574,7158142932354115649670),(1577,9335151511563211866284),(1578,96768768680071),(1581,11812552750),(1584,1135039612953428137),(1585,8892141388778314014750),(1593,1080977167783485511),(1594,927825092632322126),(1595,1053965468308422745),(1598,86868264411159),(1601,1085466478122352670),(1602,1085491219281461295),(1604,15637799081),(1605,1053962173465305226),(1609,9298167934925336166493),(1610,132503232192566),(1611,1080977166776803382),(1614,120409074057373),(1616,128657693171867),(1617,8855274878243026100282),(1618,55497419007054343473973257905663180870),(1620,13208386729564038815782),(1626,1080947480969617497),(1630,11812593703),(1634,86867861291024),(1635,711630868967972894),(1638,129207314800841),(1639,9298240006267967209642),(1640,96768432398353),(1643,13355924648408021327914),(1644,8892389113699948421297),(1645,132506923262127),(1659,12617900201),(1660,1085491219953033423),(1661,15772237994),(1663,123615100178952994481725446),(1669,8855148803289835233310),(1670,120410617364555),(1672,1085495068646301872),(1673,111834272102212215247355934),(1674,927828390495969310),(1675,11437499272096421175318),(1679,113254932537383),(1680,9298244509318241714383),(1682,14161445043),(1683,13208805619304965660710),(1684,123315045737123898500644930),(1695,104576695600647841765384221),(1697,837755300987322429),(1699,8634058125025498710151),(1700,1053962173465092266),(1703,986395533261389980),(1707,79172487995423),(1710,1085497266461343889),(1712,102815746990234),(1714,1080977170870698031),(1717,8855419025868774957083),(1719,12617949360),(1720,927843788423381039),(1725,119852807479319),(1731,9298240005716868702286),(1733,1080962878159519856),(1734,9298212975316300472413),(1737,108203104088588605979025455),(1742,1139544862251368629),(1745,1080963428250927248),(1747,1134993977180651599),(1748,6862891436128740794384),(1751,981883686357368922),(1755,1134990677303369817),(1758,113256543150111),(1759,76473450479738993033724076),(1762,9298140900131283918875),(1763,936857584748593199),(1767,128653128974352),(1772,76170997614356407949959249),(1775,8855139796093801996316),(1776,837753100084912186),(1777,702645111263797276),(1782,8855446057364291846193),(1785,15772016813),(1788,1414224295265525810),(1794,9298240006267967332527),(1795,932341339932147846),(1798,1139531116342124698),(1801,203417369329699),(1802,13892632651),(1803,76473450479738993235148974),(1806,109412029908202684592807978),(1807,132505043869767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243215bc4a30415 0x39c50e85cf0a46 0x5c1e989130846 0x243215cc0030242) (w 0x221c17b81e303a2 0xe3c15c886d04fe 0x5c1e989130142 0xadc25680030242)) (q (w 0x94a15bc121002e 0x20b43fe8c0d04fa 0x94e031888711fe 0x57c3ec80fb02b1) (w 0x21b413f828b04a6 0x20b401180e512f6 0x1cf4489800311fe 0x18c4438121056e))) (q (q (w 0x28840d5804a82b3 0x3c0ad80b70097 0x56409082b70e7a 0x94e001888704fe) (w 0x1ed405e81ad110d 0xadc0cc80a3015e 0x2be12987fd0242 0xc746c5814d19ed)) (q (w 0x28c05880af0586 0x5640cc82b70242 0x28c12980d88147 0x15c08f40a382e2) (w 0x28c606888704fe 0x564001800904a6 0x2ddc106405790da 0x12c452a873d0386)))) (q (q (q (w 0x28e02b8121056e 0xadc52a8b770519 0x15c09080a305e6 0x310a02ac05500af) (w 0x15c0508055131e 0x4841798121001e 0x28e02b8d6480ab 0x27041178bcb0481)) (q (w 0x310a051c0570146 0x3c05180230e4e 0x11e2007c12100ae 0x1ff443680cf18e6) (w 0x1b7400788d30846 0x3c527805701d2 0x9645bb84aa801f 0x48402a800f0142))) (q (q (w 0x1562918912801f 0x19c3ec81730f1d 0x18e43fe87b51586 0x1e3a050c86d01d2) (w 0x28403380a382ee 0x3c44380571182 0x10b4166400f8ffa 0x2864ae807e80af)) (q (w 0x7b2057c48b0261 0x18c00240b180c6 0x366031862c800b 0xd02090c0630c5d) (w 0x18c359414d80c6 0x66603189b682b3 0x18920d6c0630cd5 0x18c31441c380c6))))) (q (q (q (q (w 0x83603189f683db 0x2a4a120c063073d 0x18c41d425380c6 0xa36031882284b3) (w 0x33fa15bc0631825 0x18c69442b980c6 0xb6e0318a2a859b 0x13da17dc0630c1d)) (q (w 0x18c2ab430d80c6 0xc6603184c28627 0xa1a088c0630221 0x18c0cb428780c6) (w 0xc760318782832f 0x922196c0630745 0x18c5f2424980c6 0xa4603182908663))) (q (q (w 0x64a030c06300c1 0x18c13d419380c6 0xcd603183c284f7 0x3ea13ec06304f9) (w 0x18c01d40fb80c6 0x18e13980b88077 0x80a05cc15304a9 0xb64110420382a6)) (q (w 0x95603781208443 0x1aea19bc3ed0fc1 0x2d1c3bd43418752 0x52a1b2c86d10c6) (w 0x1743dd436987da 0xa2c3be405d8fe6 0x8c0328a8b0f1a 0x84e10982b68707)))) (q (q (q (w 0xade1ca8cd70ac2 0xc721c0c3811951 0x324234820d14fa 0xdc41de83f8873f) (w 0x46e1cc811a8747 0x4aa1ccc1c30c89 0x64c17143a981e2 0xab60b482ac8787)) (q (w 0x63401187a308ca 0x6343d1888e87ef 0x11fc23e839687f3 0x4e421680530182) (w 0x3a437586dd06b6 0x306067897480a7 0xefc1bb842506f1 0x50c12b835b026a))) (q (q (w 0x21d419386f312ea 0x6040f18155021a 0x1ae41fb818d0d62 0x50e1fc806d00e2) (w 0x50c09880c110b5 0x1e6a060c81d031a 0x6dc0ae812100c2 0x5844c586ab0582)) (q (w 0xf408781030d82 0x2024095827f01e2 0x387445281fd101a 0x3ac0728a5712f6) (w 0x78c06087eb0006 0x1ae41fc86b10302 0x1860c683f7103a 0x18dc078871310b5)))))) (q (q (q (q (q (w 0x18e40c680610d6e 0x18da060c97501d2 0x4ac0014103834a 0x78c31b80f11012) (w 0xcf40608841101a 0x1860c680610676 0x3064cd84df1a9d 0x841b981c304f5)) (q (w 0x1b4083849907c2 0x34e0f680d2821f 0x8a0a1c1ed0d85 0x26040f0415d9296) (w 0x60611c802282c3 0x69602684a70765 0x7b6264867503cd 0x3e411cc1710fad))) (q (q (w 0x33c0178d8d05ae 0x10b40b287fb10d6 0x9ee46888e10006 0x221430084bb0471) (w 0x2384001842d04f6 0x1fec43588d1019e 0xe14468427b82ca 0xb5e43581650ff6)) (q (w 0x1fec16b80f70471 0x2a216bc88502ca 0xa640a040a9853a 0xb040e382c90536) (w 0x197432a80cf1352 0xa66389865f12f6 0x2b409f80511b9d 0xa6414082770242)))) (q (q (q (w 0x384414864d0d3e 0x21ac389865d0caa 0x4fe1fd8dce80a3 0xbc40b38129126d) (w 0x2b40a082f905e6 0x41398277137a 0x192c02882990036 0x5640a6831d0d3a)) (q (w 0x5ac23e82d5027e 0x1f5c27f84c908fe 0x196c32a86f502e2 0x229447d87130cba) (w 0x21ac46880cf01c2 0x245c13d81650ff6 0x2a2000c2d7005e 0xb040e382c9187a))) (q (q (w 0x373a028c0cf15ea 0x1f5c15c80a980be 0x5943fd882902e2 0xf1404b41298002) (w 0xbcc05682f9028a 0x1a5c028827304ee 0x2a40e180d90c92 0x1bdc32c86951362)) (q (w 0xc7409f80a70dfe 0x3d407980ab08fa 0x20a409481710fae 0x1fec070886b11f6) (w 0xbc48b88d102ca 0x600080f105ae 0x245c00084c90471 0x96a000c2d7005e))))) (q (q (q (q (w 0x4001405181e2 0x88c53189c68003 0x280a054c209043e 0x4ec36e83ed12c6) (w 0x23443d9886b01d2 0x2b6284800118ee 0x31dc06181351215 0x1ecc435850911a2)) (q (w 0x605688bf0002 0x4c2056c23f0045 0x8409e40e1820e 0x1141224129803e) (w 0x71c11b40438086 0x11a410640458396 0x7d4011413f818e 0x5161ad81c88283))) (q (q (w 0x6cc540842f0581 0x218409c8868829b 0x137c3e7416790ba 0x7d6116802282d7) (w 0x8a106ccdb0045 0xef409640ff81fe 0x1b741b88021007a 0x3a408a81310156)) (q (w 0x206c46d82bd11b2 0x204c1d1412d86b2 0x98c055813b1172 0x11d4098803d0042) (w 0x454111c0e90dba 0x22dc1118476845b 0x88e07481350dba 0x88c45e826311d9)))) (q (q (q (w 0x8601083308447 0x4561118d150229 0x30c4d283591339 0x23ba0b3c16701ca) (w 0xd0c23940018002 0x26943668a7d07e2 0x3ac055813b019a 0x4d61ad813501ca)) (q (w 0x6e60dc80d90ce5 0x2682111c92f11b1 0x3a437581d9156e 0x8e60678bf4846f) (w 0xfcc1ad8a7d0481 0x11fc199424189f2 0xd6c27c83f308fa 0x21dc43f83071616))) (q (q (w 0x217213dc8871106 0x21940678807026a 0x31f40d04299819e 0x6863fc882511be) (w 0x20f208ac2990229 0x1d8c1c042998436 0xa6e0f181ab05c6 0x5d44308d3f0f85)) (q (w 0xaf638984d6853b 0x1f0c43586fb10d9 0xc7216ac85d10ae 0x924430413f827e) (w 0x219440388570f86 0x5d43e1424990c6 0xcce1f6805a85af 0x29e1f784c5014d))))))) (q (q (q (q (q (q (w 0x7ce0f980d90cf1 0x1494380807101b1 0x12cc25584230b9e 0x29c18e43438ab6) (w 0x4c403886f5051a 0x36a131c26301ba 0x2e5404740db999a 0x40c26983d9095a)) (q (w 0xa421acc341074e 0x14c44984291863a 0x14409843718a5e 0x31c1dc8ab680a3) (w 0xe1600e82271436 0xe5e0f4857d0ac5 0xe8e1db85770121 0xede1f9810f09f1))) (q (q (w 0xee62058e0d0f9d 0x2420b5c4d302d5 0x21da048c577077a 0x1b40e143bd9946) (w 0xe540ff835f010a 0x221409d81d30296 0x202c4418877077a 0x2c7c256435f90fe)) (q (w 0x3341468290877b 0x23fc48d8263014e 0x8740ce4291905a 0x67670b8a3b1b7e) (w 0x184a1e2c31d0269 0x17442118805159a 0x20d21ecc5cb0b9e 0x6140c48829158e)))) (q (q (q (w 0x98c053813e8313 0x201c43881d5192e 0x1bd442e886510ae 0x4fe07486cf01ba) (w 0x6e2110c17d0441 0x80a0dcc1c70306 0x44011420382ea 0xfbe0bb879e84c7)) (q (w 0xfc63de81710f31 0x345c08281b90581 0x5d405c41b984fe 0xfe60b887ce87ef) (w 0x21c2202c5d104e1 0x21ac4368583158e 0x9f44884407933e 0x113c0c181b311ee))) (q (q (w 0x25ec203827f0516 0x137c286440781ca 0x1e7c05f885e8817 0x1dec20581770f86) (w 0x21a417180650ae6 0x101c074863903d6 0x5cc3c540bf8002 0x3dc0d987d500ca)) (q (w 0x2fc13f828b089e 0x2fe072897b0002 0x9e418480d90d5d 0x864037806b0106) (w 0x4dc1028ae90566 0x92443086e905c6 0x18ec0f58869100e 0x28142274083802a))))) (q (q (q (q (w 0x20c13f828b15d2 0x18ec20385ef017e 0x4072801512f6 0xb22041c0230006) (w 0x277425640bf8902 0xc3209bc4df0816 0x2b3a10cc24b048e 0xb52123c3eb15ae)) (q (w 0xe3c123885502e6 0x267c1d28aa703c6 0x21a404180110002 0xc0738a7310da) (w 0x9c4001424b90e2 0x185c21182dd0ba2 0x137c1908e0d026e 0x3c407b87c304e3))) (q (q (w 0x2aa159c0e714e6 0x186409084b3063a 0x15cc1dd82f90082 0x76e17181db03a2) (w 0x172c213829f0bad 0xcc214fc2e10b9e 0x7141e2831d0646 0x19142a783810746)) (q (w 0x4843a2829f04f2 0x76c0f781e90386 0x27fc06e872d018e 0x29cc00a863b01ca) (w 0x4c400e85ef01ce 0x21a4117899f0072 0xacc001880710ca 0x20c00880010496)))) (q (q (q (w 0x5c43cf41c390da 0x1dec4b28059066a 0x76437a801d02e6 0x4406e8249040a) (w 0x21b440388650106 0x1660e186e910c2 0x173c2e584490869 0x1b4c46785230387)) (q (w 0x27fc06780cb051a 0x9fc082810d01ca 0x7a417141c58312 0x148c2e5822b0af2) (w 0xb0400f80d90372 0x8bc0c481c51a2e 0x42407289ff12f6 0xe20c4c27f020a))) (q (q (w 0x148c1cb85cb0576 0x624486882d1236 0x3944ff897b04fe 0x41408480e714e6) (w 0x16404180010006 0x13e45a380748313 0x14090863f059a 0x18e40c4808c800b)) (q (w 0x27b203ac05901d2 0x39c539815304e2 0xaec012418981e2 0x13e40f483bf0b46) (w 0x12cc2b385610296 0x12ac3de836f071e 0x1124706834f0962 0x173c2e584230a66)))))) (q (q (q (q (q (w 0x37437a827f0a46 0x3944ff870712f6 0x242012c0e714e6 0x17d42668b510a7a) (w 0xcc436986f1168e 0x37439686f5051a 0x39c53980e90dba 0xec082810901ee)) (q (w 0x10bc1bc4091821a 0x6dc1b082c10a92 0x6de072870712f6 0x6e60c281370f79) (w 0x96c0db847d0121 0x17bc0128039019e 0x54c06081050212 0x29cc07880f70372))) (q (q (w 0x9c4606402581ce 0x8bc0a98189004a 0x9607880e714e6 0x1db444a83df16a1) (w 0x12cc22586190ae6 0x5cc3c28b4712ca 0x24cc3e580b90642 0x1bd407b810d004a)) (q (w 0x39c53980dd0e5a 0x18e403a808d0bde 0x44000805901d2 0xe3c0e840258106) (w 0x22f41a184f880b3 0x27cc13f83bd074e 0x2094082810901e2 0x27fc06e86f5121a)))) (q (q (q (w 0x108c202407581ca 0x137c70680838c2e 0xc13f80750642 0x21a40a989ed01e2) (w 0x1d601288ed1266 0x231445c847f0009 0x2c2c08a8183003e 0x8bc0a980390472)) (q (w 0x1bd403a81050212 0x25ec07486cf01ba 0xef41d3838f01ca 0x24601289f301e2) (w 0x24446082910071 0x3c401283bd074e 0x24606e86f513e6 0x8e423f801f0009))) (q (q (w 0x236c01c8d7b025a 0x2443e58dc51036 0x414084810d045e 0x3944bd80dd0dea) (w 0x248c1b980048123 0xe9c42e81d500e2 0x1ba443883bd071e 0x244432880710da)) (q (w 0x37407486f50d9e 0x3c4012822f13e6 0x24600181050212 0xd5434b82930591) (w 0x71c240823f0626 0x1440d58183003e 0xe4067823915ea 0x7e072897b04fe))))) (q (q (q (q (w 0x5cc25683a710a9 0x3c400f87c309be 0x7e012809101ee 0x345c6d782d11771) (w 0xabc25982c30556 0x5cc3c28403168e 0x21843e580b90642 0x1bd40868df3003e)) (q (w 0x244072897b01ba 0x194a00fc003004a 0x3c41de83a702e6 0x20a048c0f70f9e) (w 0x2440b583b90642 0x218c07889f304fe 0x22da041c0f70f9e 0xe4067803b07a6))) (q (q (w 0x218c40f82230106 0x3c4012801f1136 0x7ca00fc075021a 0x3140c2803f0422) (w 0x1d600e81e10256 0x27cc01c8b79027d 0x8bc00f813100ea 0x2dea041c0250ab6)) (q (w 0x21740bb8ccd0842 0x2ae401c82410166 0x21a4403886d0106 0x1bd436786dd00ea) (w 0x27cc06e80e90262 0x94117855b02a6 0x20e0018495003e 0x218c048c3450261)))) (q (q (q (w 0x8da041c01f0106 0x218401c80c700a6 0x21a4432880710c6 0x156c098801d00ea) (w 0x20c00f822f004a 0x347c160401f8006 0x8644ac405380e6 0x22e4460808385ba)) (q (w 0x1bc1e98053117a 0x42431b834500e6 0x1a14072897b01e2 0x3a431c808d002a) (w 0xb0403780828183 0x1f2c50288db02aa 0x25ec08681091266 0x23400a868501ca))) (q (q (w 0x18e401180250182 0x1f02041c01f01d2 0x3060a986e903ca 0xe1401c41158046) (w 0x21740f28861027f 0x1bac08a80730262 0x8c2ad89f301d2 0x7c0418003100e)) (q (w 0x5c43d8401f804a 0x1b4c0e1852313da 0x32c05e83f1051a 0x3dc13f8153019e) (w 0xb02012c105021a 0x27fc0128083997a 0x9fc12f80e512f6 0x41600f8001004b)))))))) (q (q (q (q (q (q (q (w 0x8f408ac1e3023d 0x7c12f827f020a 0xb45c28244820b 0x8f411f81bb03c6) (w 0x97c37488550682 0x11a45c8402d933e 0x4ec22183bb06ea 0xb8c122813d1952)) (q (w 0x78c0d583ed06a2 0x215411e823f014a 0xb40988067003a 0x267c3bd80e50e0e) (w 0x414434885b10ca 0xc00f825f0002 0x9408a894a805b 0x1d8c171402584fe))) (q (q (w 0x2cac14d894a820b 0xc12f802510d2 0x96000801f005a 0x27b413e81371221) (w 0x60c50281b311ee 0x9fc078810d089e 0x25ec0f581530516 0xb60738a7301ca)) (q (w 0x2fa08ac0231aae 0x72c01c80510d2e 0x274413a82bf0626 0x2f3c0298d1f1026) (w 0x3944bd8153117a 0x1bc03980150d0a 0x15cc02d405182aa 0x7ac02884131aba)))) (q (q (q (w 0x18e408a808d04de 0x2a2a028c02301d2 0x54c65487c101c6 0xcd4069405b8046) (w 0x1b24039839a817f 0x201c0868109051a 0x7ac43482e30776 0xe0c0e0885c81a7)) (q (w 0x16c0da80d300e6 0x39412285730e0e 0x8c0f5899f05c6 0x94001805110d2) (w 0x1de2012c01f0002 0x97c17389c705f2 0x3944bd801f04fe 0x20a028c0150c76))) (q (q (w 0xa02dc0e512f6 0x1d4130405180a2 0x85c1d3885c80eb 0x54c01c80b3026a) (w 0x3c4403886510d2 0x1f0c0b8879f16fe 0x9400186e901ee 0x9c1c3408380a2)) (q (w 0x289419282b101de 0x5dc4e3817104be 0x54c05b80b30596 0x7c08c80330262) (w 0x20c02880251be6 0x79450240278006 0x55401180530582 0x27cc08680e512f6))))) (q (q (q (q (w 0x9c012809104fe 0x27cc06040518006 0x2541f340538046 0x1dec0f2841310c2) (w 0x14c039806510ba 0x67407488710dd6 0x9c028802313e6 0x8a012c025003e)) (q (w 0x218c0008011005a 0x1eac05e805a804f 0xb6431825f02e2 0xb401181e517d1) (w 0x54c07b82230f9e 0x9c431827f13e6 0x1d2016c01f004a 0x156c431822f04be))) (q (q (w 0xb400f8025004e 0x22418183f880a3 0x1440ce88f502de 0x27cc13f8027005a) (w 0x94431801f02a6 0xa04109401f8006 0xe3c2e782450ac2 0x12cc25584ad0846)) (q (w 0x21dc1af84f910f6 0x37437a887d10ae 0x39c53980e513fe 0x22140948991110e) (w 0xc62012c01f1106 0xba46548b4706ea 0x6ac19881210222 0xd040258a210502)))) (q (q (q (w 0x1bd4405887f092a 0x8bc072870701ba 0x221409489910086 0x2e32013c3d71106) (w 0x2d1c5578497096a 0x96407087490662 0x941eb802710f6 0x264402181550252)) (q (w 0x21f442b88831016 0x27fc06e86f5110a 0x8bc00f888701ca 0x215a012c00301e2) (w 0x3a431c8025011a 0x50c1b14025803e 0x9e06780cb018a 0x2c2016c3a50785))) (q (q (w 0xb04037828104ee 0xb41a280e512f6 0x21fc18082e90a9e 0x39438388851016) (w 0xc44188570366 0x7c44380250046 0x152c1e0877c804b 0x54c1808d7100ca)) (q (w 0x78c0828ca8805b 0x97c11f823d0356 0x220c001802d0046 0x7c0728707110a) (w 0xd1442b4025804a 0x179a021c01f005b 0xf4c074863902e2 0x4c401280f110ea)))))) (q (q (q (q (q (w 0xe2028c043003e 0x21f402887a103ba 0x21d401283d310f6 0x10c00f813101e2) (w 0xedc13d803880a3 0x4c40288877060e 0x21f4405887f0086 0x1bd444380250ab6)) (q (w 0x7c07486cf01ba 0xfb40bc896e80a3 0xf4c052887b0bce 0x3a431c887d10ea) (w 0xb0c4e3813101e2 0x97c11f81ab057e 0x215c072897b004a 0x960288043003e))) (q (q (w 0x10bc01c8de11811 0x1c543d082c700f2 0x1c43be80d902ee 0xafc012887700ce) (w 0x16c11f82810356 0x215c441880b04be 0x1442cf800310fa 0x1c1c4bd80e90dba)) (q (w 0x10c098803d01ca 0x152c6934025803e 0x1943be83c10826 0x9401181b31ae2) (w 0x220c0a980e50e0e 0x7e028801f10ae 0x5d42f3402585fe 0xb409880f107a6)))) (q (q (q (w 0x3a431c8875003e 0x19c0be877c805b 0x7c016804390ee 0xd645708b38805b) (w 0x40c0d783a70ad6 0x27cc00f8153074e 0x3a4375813e80a3 0x9440388610dd2)) (q (w 0x1441eb802d0ab6 0x1d61fb801e80a7 0x14602880530262 0x7a029cd431221) (w 0x144001408382f6 0x7c012866c80a3 0x5d45f8408980a2 0x3dc13f805b04ba))) (q (q (w 0x3dc16b805b8262 0x7c10181310046 0x1f243de803a811b 0xe40418175168a) (w 0x3a4098863901ee 0x2340a9801f092a 0x20c110801e8107 0xb601680510112)) (q (w 0xb400f87650085 0x5ec245866c80a3 0x1d9402880830113 0xe2016c01f005a) (w 0x271c011403b8076 0x7c207803080a3 0x5ec03a80ae8107 0x7a03ac02d003e))))) (q (q (q (q (w 0x215c430820508b2 0x7a016c02d00ea 0x15e4238407582ea 0x23e41ab819507d6) (w 0x364143899105d2 0xa540be877d00be 0x3d451081ab057e 0x940258131010e)) (q (w 0x1c1c00a86950682 0x7c0738a7301ca 0x215c441880b10fe 0x1f14021802d110a) (w 0x10e00f888700ea 0x94025827f0005 0x276a016c341005a 0x5ec01687c30166))) (q (q (w 0x7c074863902a6 0xea016c0750086 0x16c0238c0b0f7a 0x54c012813113b6) (w 0x7c0748639092a 0xee01680750086 0xb401d817d10a9 0x94544402d803e)) (q (w 0x7c03a817d0016 0x2a016c02d0046 0x2e03a801f02fa 0x5f400580251515) (w 0x7c01680830046 0x302c0338da88017 0x5f404481530262 0x2e03a801f0016)))) (q (q (q (w 0x7c05c84590261 0x33ea005c00b00ea 0xe9c3f3812b03c6 0xbbc291809e803f) (w 0x64c51b40258ff2 0x1fe417785230366 0x39c53980e50e0e 0xb60f587df0fea)) (q (w 0x152c1ab8bb107c5 0x26441808883146e 0x10e5e087968077 0x13e41ad83711949) (w 0x11e23f847d07e6 0x12e38d89770295 0xe423f81291079 0x278c08d8b510b9e))) (q (q (w 0x1ff413f8ac509f2 0x1f7c3f387ed0ff2 0x27fc07489790fea 0x16e0738a7301ca) (w 0x9fc0cf80250059 0x39c53980e513fe 0xb60bc8860804b 0x2c25680f1003d)) (q (w 0x17e06d801f874e 0xe9c00f89f3163d 0x24fc027405f80be 0xe203ac17102e6) (w 0x1d43dd84bb061e 0x1fc43f9800b0fce 0x94202fc05f0016 0x20e02f807582d2))))))) (q (q (q (q (q (q (w 0xc6a044c0b50141 0x22604480390902 0x5a40b280e912f2 0x15c3d4408d82be) (w 0x30dc6f184811b6e 0x17c041808c80af 0xe45d385708107 0x4ac37581e313e6)) (q (w 0xe3446c887d01d2 0x20c43e815f00ea 0x344a02fc7a300be 0x23c1d088050ba2) (w 0x5c43b98b470966 0x3a44bc87fd02ee 0xd0400580e513fe 0x280c4ad807a80eb))) (q (q (w 0x9fc03a87970072 0x3a44bc86dd0fce 0x1d602f800b0fe6 0x1eec0de8ae50821) (w 0x3a437587e702e6 0x13a041c00b0fe2 0x24fc0de87bb02e2 0x1fcc03a87f10106)) (q (w 0x13240f3404f8016 0xbf4162823a80eb 0x93c16680230c62 0xdec1218d0b039a) (w 0xebc1768b4712ca 0x1d43dd81730ee6 0x200431e88110f2e 0x18ec3968755009e)))) (q (q (q (w 0x5406e89790d2a 0x1f9c3f987fd01d2 0x17c00587f50fbe 0x20e4b58208809f) (w 0x2742046c3550479 0x8c4a98d930b4a 0x17446ce8083011a 0x5434285230b96)) (q (w 0x29cc07289ff0e0e 0x20e13f834101ce 0x2592046c93d0275 0x25e4443877d1bc2) (w 0x724046409581d2 0x2ac2598804811b 0x20c2e58cb50ba2 0x9fc26d808d0a46))) (q (q (w 0x5a40b28001012a 0x17c07289ff009e 0x59407489790112 0x20e027815f02d2) (w 0x64203ac57500e9 0x222c3be87c50806 0x1d43c94089910e 0x32d42cc40758806)) (q (w 0x9946ef80751236 0x37404187550112 0x5a40b2805f0002 0x75a03ac04f02be) (w 0x8c6f681eb01f6 0x21f440f87cf0022 0x5a40af807511d2 0x13e02f8001009e))))) (q (q (q (q (w 0x1c0423385250b9d 0x11c23f815904a6 0x1eec0de84c70072 0x25e436787f502e2) (w 0x27fc06e872d01d2 0x1c6c0a5844b01ca 0x2c3f687fd158a 0x1f9c13f80430ab6)) (q (w 0x2c3f687fd158a 0x10e027800b0fe6 0x1fcc021805b0001 0x232021c00b009e) (w 0xe463a8cb5008e 0x1cb44bc855b092a 0x4ec07486cf01ba 0x10c0b281690f02))) (q (q (w 0x1ec18d4047809e 0x3a44bc80470072 0x5a43c0815f02ca 0x202023c04f0086) (w 0xf84119838f1636 0xe4061835b0582 0x5943d589f311da 0x3a4367887d04fe)) (q (w 0x37439680150d2a 0x1e0402388f1116e 0x11e027804302d2 0x1e0409d81650691) (w 0x16e027804302d2 0xe3c2af83a90959 0x12140d686c306ce 0x2e3c3ea87b1098e)))) (q (q (q (w 0x3a436783d90a46 0x112c25980e513fe 0x1ec01c405f84fe 0x17c6f182cf0f52) (w 0x52c0748979068e 0x37439683710276 0x11c000815f02ca 0x13c02181690f02)) (q (w 0x17c4ae407580b6 0x16c03a888711fe 0x4ec000815f02ca 0x5a43c080470296) (w 0x594132804f0086 0x10c0b4878102be 0x4406b405b809e 0x10c0b4804700b6))) (q (q (w 0xcc008c003009e 0x1eec0f6805c8087 0x1d54400826f02e6 0x7c3f6404781ba) (w 0x2ac15a87f10966 0x1e5c5e0800b0e66 0x10c02387731002 0x7e00580110fce)) (q (w 0xfd40b08b7b0fd9 0x1eec02e830307da 0x1dcc400801f02e2 0x443f38043008e) (w 0x4ea00fc0030016 0x3a44bc807f1bb2 0x9944938056808f 0x11c6f0827f0072)))))) (q (q (q (q (q (w 0x10c00f815f02ca 0x9ac0fd8348809f 0x13c02dc03900af 0x7c0af816902ca) (w 0xb8a00fc0030086 0x97c11e81e306a6 0x278c13f80230b96 0x5431d87f9004a)) (q (w 0xc40080e513fe 0x10c00880010fce 0x912012c00b003e 0x27fc2e784231a1a) (w 0xc4011404f81ca 0x1f140c883ed0076 0xc607287071116 0x2f340df80070151))) (q (q (w 0x1d8a01dc25f15fa 0x27446c982e30486 0x8c0cf805303d6 0x4018827f0076) (w 0x1a14012815f0022 0x10c0728707002a 0x85200fc003003e 0x16a018c1e303d6)) (q (w 0x5940b4815f0086 0xb0200fc01f004a 0xe4061802597ee 0xc13f82df03c6) (w 0xc0c00a86950c76 0x21f4476803311ea 0x57c3e781650f56 0x4400f800b0fe6)))) (q (q (q (w 0xe9c1a0808e8023 0x3454182808e803f 0x8c4f98039075a 0x7c3f68cc71806) (w 0x1b3c0be84d302ea 0xee00587fd01d2 0xe40018151044d 0x1fc4021c1751302)) (q (w 0x2c3f380e70076 0x9fc1ec403b82da 0x1f9c269800313c6 0x10c07340538016) (w 0x1fe402987f10fce 0x2c01d80e513fe 0x8a01dc01102da 0x584001404384ba))) (q (q (w 0x7c66684e280a7 0x14a00fc1750016 0x333a029c7bb0606 0xc4f9827f1bf2) (w 0x7c60180231be6 0x5f43dd830300a6 0x200400a863b02ea 0x7e0b6800b0fce)) (q (w 0x173c078838f095d 0x278c13f81e1154e 0x39c53980e513fe 0x1fc425980030ff6) (w 0x1eec0c5830303ce 0x20043fd863d02ea 0x2c3f387fd0ff2 0x5431d80e90dd6))))) (q (q (q (q (w 0x5b400f80dd0eaa 0x14a00fc0110076 0x5d440087e70eca 0x2cd201dc00b0066) (w 0xc1a681e109c6 0x108c0a6802304be 0xe40598d1506f2 0x39402986950e0e)) (q (w 0xc0c01d87ed002a 0x20040bd81750f76 0xcc00587e70ff2 0x154c2cd403b82da) (w 0x103c67c83d10a3e 0x9fc01882de80a7 0xc0c00a863b0ff6 0x2c40087e70f76))) (q (q (w 0xec01981750006 0x7e008801f02da 0x8a018c1fd0045 0x8bc103403b84be) (w 0x17e11787c680b7 0x8a03acacf0045 0x2d34011407b9646 0x20e67b802280ff)) (q (w 0x8a044c3550045 0xdf4011408f9912 0x27e62a8022812b 0x1c22050c22f1b45) (w 0x8bc56440a5845e 0x2d61c880228153 0x8a05cc3c90045 0x352401140c187fa)))) (q (q (q (w 0x34e26580228197 0x8a06bce050045 0x8bc1e640d9864e 0x38649b802281b7) (w 0x8a071c9690045 0xc7c01140f59c0e 0xde01b802281ef 0x8a07dc7890045)) (q (w 0x91c01141038352 0x2ae5bf80aa8047 0x218c5bf8965067d 0x5943cf81690ef6) (w 0x37437a800b0fca 0x132405541058022 0x1f0c08288710157 0x1f940b2879f02be))) (q (q (w 0x4600888630016 0x44005801f0499 0x461cf80388017 0x7e299852d0b95) (w 0x2fca082c1b30581 0x1544864109874e 0xd5c5b98bb080ab 0x4361a883d507ce)) (q (w 0x1ec2016c02d10e1 0x4463d287a91272 0x2a08ac2d90015 0x2ec52440fb81f6) (w 0x3ec0048b5b094a 0x27cc018857101ae 0xbc00540bb8016 0xc41d3802281f7))))))))) (q (q (q (q (q (q (q (q (w 0x3fc00541198016 0x46e5dd8c5281ff 0x47e0c883db0489 0x2a01ac03511d9) (w 0x148c027412b909e 0x32740b98273011a 0x236005811d02e2 0x21c438980f10415)) (q (w 0xe40e883a5071e 0x15d41998190823b 0x23408e89110faa 0x401b801512aa) (w 0x2c01780bb04c6 0x2b940e8411d822a 0x1f64486891b0322 0x98c000808d023a))) (q (q (w 0x476005802f0176 0x3c4422808918b5 0xd92044c00b0e26 0x13fc264848107de) (w 0x4ac04488710f86 0xe4017811d03c6 0x544aa80dd0dea 0x2c01b80bb04c6)) (q (w 0x234000402f822a 0x1ee2044c1e304c6 0x2ab4046cda702ee 0x9141c784ad01e2) (w 0x244427c85230966 0x37437a8871118a 0x4760f1801512aa 0xe9445e84010fa9)))) (q (q (q (w 0x4760f1811d026b 0x246c02a811f0fb1 0x3ec044811d1182 0x2ec131800103c6) (w 0x22608a802f006e 0x4c45c682fb0e89 0x12b425480f10846 0x12cc2258245071e)) (q (w 0x2b1427c806d0a46 0x21c441a88c51222 0x3944ff80dd0dea 0x3494621411d826a) (w 0x2c42282f700f6 0x231405e808c823f 0x314002408d90e2 0x743e187d1000b))) (q (q (w 0x217445c8004818b 0x1600e80c50802 0x1db41ff81910fa9 0x61401f8575000a) (w 0x37439686f5023a 0x19c05187b4800b 0x1443688c1017a 0x47c0788131011a)) (q (w 0xbc044812b01f6 0x2ec01b800104c6 0xe944004005822a 0xbe01a88ee803b) (w 0x2a01ac2890015 0x7e400540378616 0x226100800a807f 0x2a018c0310015))))) (q (q (q (q (w 0x48c005408d824e 0x2ee08b800a8147 0x2a062c2f10015 0xbcc005411785ea) (w 0x48e17b800a823b 0x7c2093c1150509 0x504005412b822a 0x4de188800a826b)) (q (w 0x2a09fc2eb0015 0x17c00541419426 0x50e5b0800a80bf 0x2a0a6c9c10015) (w 0x2ed4005415194aa 0x5565f5800a82a7 0x2a03dc07b0015 0x29e4005415996a6))) (q (q (w 0x1fe03f800a82c3 0x2a0b5c7e30015 0x254005416f985a 0x60e3ab800a812b) (w 0x2a052c0a50015 0xc5c005418996ea 0x64e6b0800a8317 0x2a0cacb030015)) (q (w 0x205c005419d841a 0x6a6420800a833f 0x2a05cc0b90015 0x2d6c0054147828e) (w 0x6b65a4800a8357 0x2a0d7c3150015 0x34c00540c18182 0x35e06b800a81a7)))) (q (q (q (w 0x2a0dac8450015 0x36c00540d981b2 0x386070800a81b7 0x2a071c0e30015) (w 0x40c00540f781ee 0x6de0fa800a8207 0x2a08ac115056d 0xe3c011400b92e6)) (q (w 0x1600280028047 0x318405c41b9833a 0x140dc80330076 0x2b66a380ac800b) (w 0x2e643483a510e1 0xb20dcc3711171 0x3874460402d992e 0x1fa0ddc90d11c6))) (q (q (w 0x46c06241bd9472 0x26846bd411b82a6 0xe407481310dd6 0x206c14c88e2837f) (w 0xd5c1218379085a 0xdb459b801b015a 0x33c096803d08fe 0x3944ff88cb01ba)) (q (w 0x76418e89648383 0x201c43683310242 0x1046bd80c7019a 0xe40df81570e26) (w 0x37437a801512aa 0x31e07289ff1196 0x1fe0de807b00fd 0x2b1427c8bef021d)))))) (q (q (q (q (q (w 0x1b3c06e86f507e6 0x6e40758a5701d2 0x8a066c0dd0e5a 0xe94553802383c6) (w 0x237c47088e70a46 0x35c0758a5711c6 0x1c3c577410f93e6 0x6620dcc2fb004e)) (q (w 0xa5c09383930d0e 0x2a9c2e4847f08fa 0x267c43882a50d36 0x704083886d10d6) (w 0x232c06381a1085a 0x34c1eb810f0072 0x3944ff80eb14ae 0x2df2063c9f301ae))) (q (q (w 0x1fec31e89e307da 0x295c3fc88010542 0x31c4f980d701d6 0x31e00180fb000a) (w 0x1b403880850229 0x245c4628c1b0a46 0x27cc06b88e71222 0x4aa087c0eb14ae)) (q (w 0x1db410781990cde 0xe942ba88b30982 0x238405384f900da 0x22d446d88e311be) (w 0x29e06e872d0dea 0x244a093cd8705c9 0x4ae09383f30376 0x126c23c83db0041)))) (q (q (q (w 0x10b406781070216 0x4ac0c28039057a 0x29c0bc84b9186a 0x1b743758a57021e) (w 0x3a4075802d12aa 0x27cc02580d7002a 0x1407d80c70006 0x544aa81b68043)) (q (w 0x843f988630072 0x27a4139800a805b 0xe4389869b01e2 0x2e46c88630006) (w 0xc01780231495 0x23bc47687f30016 0x27fc0758a5712aa 0x14016801501ca))) (q (q (w 0x2324001400b8042 0x1b40388085022a 0x295c00588b7081a 0x1fcc01688ef01d6) (w 0x16002802111b2 0x27cc03f400b833a 0x8e01980048043 0x318405a809500a1)) (q (w 0x2c011802d8076 0xfa2002c00501c6 0x148c005cd2113ca 0xbe25d82268047) (w 0x1a641d983cb0c31 0xf3a025cc8b07ce 0x2b4645804b08da 0xbc3e4404b86da))))) (q (q (q (q (w 0x264c0e4402f916a 0x3ac12d8a5718ee 0x78c52c80030072 0x4641a0807501ea) (w 0x56c105838f016e 0x28b2028c005011a 0x12ac259805106d2 0x14046815b0052)) (q (w 0x1404680fe8053 0x3dc1e380e080a3 0x144002808d023e 0x51463a407f8052) (w 0x2dc01c837904b6 0x594621814d0846 0xa4028807f000e 0x98a003c005011a))) (q (q (w 0x108c15340298232 0x3dc0f1804f1886 0x218c046811f1192 0xe445b835b11de) (w 0xc07486dd11da 0x1c002802900a2 0x3fc41c8b36800f 0x3ba014c0d302b6)) (q (w 0x12040b3404f8716 0x2dc001811100a3 0x3a436e816502b6 0x1c00280390052) (w 0x14051804a80ff 0x238402c83e68097 0x52c11383ed11be 0xc06581e30072)))) (q (q (q (w 0x32c09f804b13e2 0x2ec07880070206 0x1e12025c00500fe 0x89c1fa87a902c6) (w 0x14407d89f10296 0x3c40038039005e 0x14025807f0176 0x27c4113402f8006)) (q (w 0xbc46c803901f6 0x1c01480bb01e2 0x6c2002c003000a 0x30c06483770712) (w 0x74c07686eb01a2 0x23bc07488c906f2 0x218c010842d0272 0xd6c46c881f11d2))) (q (q (w 0x1400188ed116e 0x1601c8007005e 0x1e06f81250135 0x763fc801d0ff5) (w 0x237c47383a511c1 0xa8c197402191c6 0x6aa014cb57051e 0x21b2017c0750012)) (q (w 0x1ff2025c86b0172 0xe943c5401d803a 0x369c3c7878d00a3 0x177c22b815080b3) (w 0x23c2f680e11736 0xcac01b8329013e 0x156203ac0fb0182 0x66c2f680070696))))))) (q (q (q (q (q (q (w 0xec41bf82a3006a 0x4cc03a8083023a 0x1407d879d00a6 0x19c02c4007826a) (w 0xb400e812702fa 0x78c09a800701f6 0x1e03d80ff000a 0x12ac0c08b9f1735)) (q (w 0x24692832b0652 0x6ac0da8123022e 0x1f5a003c005000e 0x3e43ee87d5074a) (w 0x12c17f81311ad6 0x5d40168021003a 0x140f1813501f6 0xc07f8007005e))) (q (q (w 0x74057804a800f 0x4d407d817b005a 0x3c400281e30062 0x9cc0124021800e) (w 0x4c406287f90fca 0x316c0bd80b30656 0x1a5401080f1000a 0x1e0018007002a)) (q (w 0x16003816d0009 0x7da003c073024d 0x4c44f48de30902 0xcbc0be8183025a) (w 0x5cc0bb82690166 0x2cc200ac03905a6 0x384c04b810101fa 0x10b425f83ab0936)))) (q (q (q (w 0xbe43448aeb13de 0x53c08e81950036 0xf5c044855b051e 0x1d5407486eb0072) (w 0x5407289ff01ba 0xec44f980fb16f2 0x294a010c005007e 0x5c40ba89ef02fe)) (q (w 0x126a012c039000a 0x2bac4f7842d097e 0x189c1c780250d12 0x1bac00a80210012) (w 0x27cc5bc803901d2 0xfc1d880fb000a 0x1cc1a4822c8043 0x5dc01c80b317d2))) (q (q (w 0xb4c134832f0306 0xec40108c0302fa 0x18a010c005007e 0x87c0a1811d0586) (w 0xe405480cf043a 0x2a840328050804b 0x94025402d929a 0x8407d81e3003a)) (q (w 0x8400e8007000a 0x1e00281e301f6 0x860ac89f302a9 0x412012cad90001) (w 0x263443889110166 0x324c00a800f801e 0x1d540bb817d0002 0xbe4072897b01ba))))) (q (q (q (q (w 0x69c027400180be 0x54007894c802b 0x54454684b316ee 0x3944bd80dd0eaa) (w 0x3e00482f9000a 0xa7416082350059 0x5ec059803914ee 0x27fc4bd80e90dd6)) (q (w 0x94550401581ca 0x40078689002a 0x9cc049809905a6 0x48c14182f900be) (w 0x64c0b081890356 0x8406e875502b2 0xcba000c005000e 0x45a003c2d304d2))) (q (q (w 0x9b46de400f83c6 0x214400ac0650f16 0x9601980008043 0xe62016c1df0091) (w 0x914094857d0082 0x9b43c9402f85c6 0x272018c837118a 0x155455280790ae6)) (q (w 0xbe40f183b1008a 0xb6c08e81230e2a 0x2b74160808704e6 0x167c01c80cf0e26) (w 0x1d5407486390366 0x3ac4a1868301ba 0xb02020c0e512f6 0x3944bd81b3068a)))) (q (q (q (w 0x73c56e4045800a 0x151403c837506c6 0xe2024c1b3146e 0x104018404f86f2) (w 0x61c002807300ca 0x940028021008a 0x864f98001035a 0x320c1978d110305)) (q (w 0x4ea018c55505a6 0x32145f4814b0022 0x1fb4631858b07da 0x1fd43ef80311806) (w 0x3a436781ad1852 0x144f980010042 0x48c2b483b48023 0x321420d805d0542))) (q (q (w 0x318c2c585bd07da 0xb0413980311806 0x1554072897b0022 0x843fc8c290366) (w 0x944f98005035a 0x387c02740118002 0x12429185c70f1a 0xb6c09087150d8a)) (q (w 0xd1402281870502 0x25ec07589430b3e 0x1ac039806f01ca 0xba010c00500ca) (w 0x21c14a88f90162 0x6e409882bf0582 0x148c6c9813d06ea 0x22fc46288b91026)))))) (q (q (q (q (q (w 0x1bc039806b0042 0x3ac4a1859f0366 0x8600280e512f6 0x16fc1148b290311) (w 0x1e2c428841304ce 0x1cc0328015117a 0x52200ac0050042 0x13641b584ab0846)) (q (w 0xa843f9805d0ac2 0xfac1f68c85071e 0x295c4a1810d0046 0x20043fd800501d6) (w 0xe2010c7f913c6 0x28dc1ab80211a2a 0x543fc89e30366 0x1400880eb1286))) (q (q (w 0x1f02008c001004a 0x2134032877b04da 0x8a00ac7e5035a 0x21ac3e08a890826) (w 0x1f940758943002a 0x14012801110d2 0x2562000c00113e6 0x3ac34180118116)) (q (w 0x86c15c8196802b 0x23b43ea8aad0b32 0x5f40b982430f62 0x1943c58d6f02ee) (w 0x54412890d1222 0xdc074863901ba 0x6c07289ff003e 0x5400887f8802b)))) (q (q (q (w 0x9cc01a818f01f6 0x50408e81e30112 0x1a0c0008037036a 0x6d2008c00501d6) (w 0x2ac3e1401583c6 0x5f40b9879f10c6 0x1dec07d887102ee 0x1400887e500ca)) (q (w 0x36c1548d9c8023 0x544ac401b8346 0x5601b8d6f0486 0xf40798255032d) (w 0x1f5455685990436 0x243448887b111da 0x5cc00a882511ee 0x90c050817702fa))) (q (q (w 0x37401b801b1ade 0x3ac34180e90c72 0x861ba8026803f 0x1a0c00f80150ff1) (w 0x3c025401581d6 0x4400a80370036 0x75a007c001000a 0x9bc49580118366)) (q (w 0x78c01a80290486 0x1401b8117023a 0x2a2200ac00f0002 0xdc6b7401f84de) (w 0x50400f832e8047 0x400287e5006e 0x8a000c015001e 0x5d4476400f84de))))) (q (q (q (q (w 0x140457987d50972 0x273c66c88df13c2 0x27cc389865d0046 0x3c40028073117a) (w 0x7e4e6878a802b 0x1fe448880150071 0x5c405940158002 0xb040348bd7028e)) (q (w 0x3140b78273065e 0xdc4f9801103c6 0x14072897b0366 0x8c1218d6e8047) (w 0x1dea00ac037002a 0x543f28065001e 0x3c4048400f800a 0xb46ae40158002))) (q (q (w 0x1dec1e081730826 0x544268c9510ba 0x27cc0d6807300ca 0x60a011c005001e) (w 0xb4c2c5832f190a 0x8c64181ad1852 0x3e4f9800f000a 0x1024590838f037d)) (q (w 0x5442e877b16f2 0x3c44f9807300ca 0x8e002800f0002 0x2dec5718153025d) (w 0x1f40b981e300d2 0x35bc12180a10022 0x8c3fc87e5006e 0x96002800f0002)))) (q (q (q (w 0x342a014cb3b0311 0xfc00883b1000e 0xa43fc81e3027e 0x3c01280230fca) (w 0x1e00089f3000a 0x1a007c0771989 0x1534013400781f6 0x1e343ba8d93027a)) (q (w 0x842a240118366 0x250c4168055146e 0x172010c1b301d6 0x32840d283b302d6) (w 0x253c1f6840f009a 0x152c1e08dc707d6 0xd5c07589431b26 0x8e0d987fb027a))) (q (q (w 0xe3c118833707c9 0x8c3fe801d154e 0x278c0758a570002 0x1fec09e83571002) (w 0x543fc81b3000e 0x6443dd401d800a 0x30041ee800f02e6 0x1fb400281b3027a)) (q (w 0x1c3fd8801003a 0x4f2007c0150ff2 0x1eb43cc80158786 0x6240bb81e30f66) (w 0xcc010801b0022 0x17bc0758943026e 0x7c0d9806b017a 0x4c40328073017a)))))))) (q (q (q (q (q (w 0x46a008c00501e2 0x78c0198137035e 0x1fd43fd81b3002a 0x17bc00887f90fbe) (w 0x1c0028001001e 0xe3c56985488003 0x2a9c11a82310102 0x1cb4436804b0aea)) (q (w 0x29cc072870701ba 0x21ac434899f01ce 0x104c005400f90e2 0x1dec42e80fb001e) (w 0x1f94434806500e6 0x3943838001133e 0x6aa000c005000e 0x68c02d4007831a))) (q (q (w 0x2e05281ab051e 0x262a007cc4d0149 0x262440a86bd12a2 0x67c0034011903a) (w 0x2400540078002 0x57c02b8bc88017 0x5a40b2803901f6 0x25f200ac001000a)) (q (w 0x3ec1d3889313e6 0x11c08988628037 0x2a6200ec9f101d2 0x10b457986c7073a) (w 0x11f41fd87a9065a 0x1bac0a58db70902 0x3944ff88cb01d2 0x10b470a849a803f)))) (q (q (q (w 0x1bac1ae801f11b2 0xe41eb80e9003a 0x6c06a89f10ab6 0x540b480fb000e) (w 0x2362003c00102be 0x3a40a586eb082a 0x27c41f583ed071e 0x56c084802b145a)) (q (w 0x40af80070012 0x1e01c80fb002a 0x140008719001d 0x1c38c800b000e) (w 0x13fa002c001000a 0x239c3e687a90902 0x37411386f511b2 0x23405d89f102ca))) (q (q (w 0x3ec01c800501e2 0x5b400040058002 0x34000c003000a 0x1619e80008007) (w 0x2003c3390001 0x5c00040098026 0x3619d80008017 0x2007c80f0001)) (q (w 0x2c0304013913a 0x200ac0090006 0x10c00c401788ca 0x1fac00b806718b6) (w 0x540018001111e 0x440c585928037 0x1af444d83f30296 0x6a40748979111e))))) (q (q (q (w 0xc00480150036 0x400680050016 0x266c259814a800b 0x2fa008c0011136) (w 0x55c04281ff05f6 0x2b140a58225019a 0x4444b839504ae 0x18e44bc806d00e2)) (q (w 0x223c44d83f301d2 0x22943f588a30d7a 0x4c007801701b2 0x2c00180090002) (w 0x19c0be8018801f 0x43f580030002 0x5b4000888f001e 0xab400d4005800a))) (q (w 0x2600580030012 0x57400c803b19a1 0x444780050012 0x1c1f58003002a) (w 0x1a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h31 h55 h59 h61 h80 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3980,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1069,Z2029,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4058,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,Z2230,Z3539⟩,⟨⟨Z627,Z4146,Z627,Z627⟩,Z1509,(R u63 Z2398 63),Z3773⟩,⟨Z830,(R u98 Z1828 98),Z2776,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1108 82),Z2063,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),(R Z4091 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1308 18),(R Z2302 u61 61),Z3589⟩,⟨Z657,(R u96 Z1542 96),Z2488,Z3809⟩,⟨(R u82 Z909 82),Z1880,Z2870,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4022,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2116 u107 107) u121 121),Z3395⟩,⟨⟨Z520,Z4110,Z520,Z520⟩,(R (R Z1367 u31 31) u59 59),Z2341,Z3642⟩,⟨(R Z694 u16 16),(R u34 (R Z1729 u2 2) 34),Z2610,Z3840⟩,⟨(R (R Z969 u91 91) u115 115),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4040 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1218,(R u98 Z2160 98),Z3464⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,(R (R Z1470 u31 31) u61 61),Z2367,Z3725⟩,⟨(R u80 Z807 80),Z1766,(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z1021,(R Z1979 u55 55),(R u124 (R u123 Z3099 123) 124),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3984 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1074,Z2041,(R Z3202 u61 61)⟩,⟨⟨(R u1 Z424 1),(R Z4062 u121 121),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,(R u124 Z2261 124),Z3560⟩,⟨⟨Z632,Z4152,Z632,Z632⟩,(R Z1526 u32 32),Z2435,Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2782,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2070,Z3319⟩,⟨⟨Z471,Z4096,Z471,Z471⟩,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z663,(R u96 (R u80 Z1644 80) 96),(R (R Z2538 u115 115) u121 121),Z3817⟩,⟨(R u82 (R Z916 u66 66) 82),Z1893,(R Z2880 u55 55),Z3930⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4026,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1188,(R u34 Z2125 34),Z3412⟩,⟨⟨Z528,(R Z4115 u107 107),Z528,Z528⟩,(R (R Z1420 u32 32) u60 60),Z2345,Z3670⟩,⟨(R u80 Z701 80),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4044 u91 91) u115 115),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u96 Z1225 96),Z2179,Z3489⟩,⟨⟨Z585,Z4133,Z585,Z585⟩,Z1479,Z2371,Z3738⟩,⟨(R u96 (R u80 Z811 80) 96),Z1779,Z2736,Z3884⟩,⟨Z1032,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u124 (R u123 Z3106 123) 124),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3992,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),Z2046,Z3223⟩,⟨⟨(R u65 Z437 65),(R Z4081 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1287 u91 91) u121 121),(R u124 Z2269 124),Z3577⟩,⟨⟨Z643,(R Z4157 u115 115),Z643,Z643⟩,(R u96 Z1530 96),(R Z2458 u16 16),Z3794⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,Z2793,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z187,(R Z4011 u121 121),Z187,Z187⟩,(R u7 Z1132 7),Z2080,Z3328⟩,⟨⟨Z491,Z4102,Z491,Z491⟩,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z667,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z934,Z1901,(R Z2884 u55 55),(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z249,Z4030,Z249,Z249⟩,Z1201,(R u34 Z2134 34),Z3437⟩,⟨⟨Z532,(R Z4119 u107 107),Z532,Z532⟩,(R u96 Z1437 96),Z2357,Z3697⟩,⟨Z722,(R u98 Z1740 98),(R Z2673 u60 60),Z3866⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2965,Z3953⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4049 u91 91),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1231,Z2188,Z3496⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,(R (R Z1495 u95 95) u125 125),Z2380,Z3749⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨Z1044,Z2016,Z3188,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3996 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1094 18),Z2055,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4085,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2285,Z3582⟩,⟨⟨Z648,(R Z4162 u121 121),Z648,Z648⟩,(R u96 Z1538 96),(R u80 Z2474 80),Z3801⟩,⟨(R u82 Z902 82),Z1868,Z2802,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4017 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1176 u71 71) u95 95),Z2089,Z3337⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,Z1355,Z2332,Z3635⟩,⟨Z677,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨Z940,(R u34 Z1910 34),Z2904,Z3939⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4036 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u96 Z1213 96),(R u98 Z2152 98),Z3458⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z4124,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,Z1447,Z2362,Z3719⟩,⟨(R u80 Z751 80),Z1754,(R Z2696 u115 115),Z3875⟩,⟨(R u82 Z1007 82),Z1959,(R u124 Z3003 124),Z3957⟩⟩,⟨⟨⟨(R Z379 u16 16),(R Z4054 u107 107),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1242,(R Z2196 u59 59),Z3524⟩,⟨⟨Z622,(R Z4142 u115 115),Z622,Z622⟩,Z1500,(R u63 Z2390 63),Z3760⟩,⟨(R u80 Z821 80),(R u34 Z1811 34),Z2757,Z3900⟩,⟨Z1058,Z2025,Z3192,(R Z3975 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3981,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1070,Z2031,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4059 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1254,Z2236,Z3540⟩,⟨⟨Z628,(R Z4147 u121 121),Z628,Z628⟩,Z1510,(R u63 Z2399 63),Z3784⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z2778,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),Z2064,(R u63 Z3272 63)⟩,⟨⟨Z455,(R Z4092 u115 115),Z455,Z455⟩,(R u82 Z1316 82),Z2307,Z3591⟩,⟨Z658,Z1546,Z2499,Z3810⟩,⟨(R u82 Z910 82),Z1881,Z2871,Z3927⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4023 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2117,Z3399⟩,⟨⟨Z522,(R Z4111 u121 121),Z522,Z522⟩,Z1394,Z2342,Z3644⟩,⟨(R Z695 u16 16),(R u98 Z1730 98),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨Z970,(R u34 Z1922 34),Z2921,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4041 u91 91),(R u7 Z307 7),(R u7 Z307 7)⟩,(R u96 Z1222 96),(R u98 Z2161 98),Z3465⟩,⟨⟨Z574,Z4129,Z574,Z574⟩,(R (R Z1471 u31 31) u61 61),Z2368,Z3733⟩,⟨(R u80 Z808 80),Z1768,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),(R u124 (R u123 Z3100 123) 124),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1075,Z2042,Z3220⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1282 u91 91),(R u124 Z2265 124),Z3572⟩,⟨⟨Z633,(R Z4153 u115 115),Z633,Z633⟩,(R u96 Z1527 96),Z2446,Z3791⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z2783,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2074,Z3321⟩,⟨⟨Z472,(R Z4097 u121 121),Z472,Z472⟩,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3596⟩,⟨Z664,(R u96 (R u80 Z1646 80) 96),Z2541,Z3823⟩,⟨Z917,Z1894,(R Z2881 u55 55),Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1189,(R u34 Z2128 34),Z3417⟩,⟨⟨Z529,(R Z4116 u107 107),Z529,Z529⟩,(R u96 Z1432 96),Z2349,Z3682⟩,⟨Z707,(R u98 Z1736 98),Z2647,Z3849⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4045 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u96 Z1226 96),Z2181,Z3491⟩,⟨⟨(R Z588 u16 16),Z4134,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1481,Z2374,Z3739⟩,⟨(R u80 Z812 80),(R (R Z1793 u107 107) u115 115),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨Z1038,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u124 Z3111 124),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3993,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1083 18),Z2047,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4082 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R Z2271 u107 107),Z3578⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,Z1533,(R Z2459 u16 16),Z3795⟩,⟨(R u18 Z894 18),Z1860,Z2794,Z3917⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4012 u121 121),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1135 7),Z2083,Z3331⟩,⟨⟨(R Z506 u66 66),(R Z4103 u107 107),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u82 Z1332 82),Z2329,Z3620⟩,⟨Z668,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z935,Z1903,Z2897,Z3935⟩⟩,⟨⟨⟨Z261,(R Z4031 u121 121),Z261,Z261⟩,(R u96 Z1210 96),(R u98 Z2145 98),Z3445⟩,⟨⟨Z536,(R Z4120 u107 107),Z536,Z536⟩,(R u124 (R u96 Z1438 96) 124),Z2358,Z3706⟩,⟨Z724,(R u98 Z1742 98),(R u124 Z2690 124),Z3868⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2972,Z3954⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4051,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1235,(R Z2191 u59 59),Z3505⟩,⟨⟨Z619,(R Z4138 u121 121),Z619,Z619⟩,(R (R Z1496 u95 95) u125 125),Z2381,Z3756⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1801 34),Z2753,Z3897⟩,⟨Z1046,Z2019,Z3189,Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z1100,Z2056,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z447 65),Z4086,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),(R Z2297 u61 61),Z3585⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,(R u96 Z1539 96),(R u80 Z2476 80),Z3803⟩,⟨(R u82 Z903 82),Z1874,Z2804,Z3921⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4018,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1177 u95 95) u119 119),Z2097,Z3339⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R (R Z1363 u31 31) u59 59),Z2333,Z3637⟩,⟨Z681,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨Z949,(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4037 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1215,(R u98 Z2154 98),Z3460⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4125,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1453,Z2363,Z3721⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1763,Z2700,Z3876⟩,⟨(R u82 Z1008 82),(R u7 Z1962 7),(R u124 Z3004 124),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u80 Z396 80),Z4055,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1245,Z2223,Z3525⟩,⟨⟨Z624,Z4143,Z624,Z624⟩,Z1506,(R u63 Z2392 63),Z3762⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1813 34),Z2761,(R Z3901 u91 91)⟩,⟨Z1063,Z2026,Z3194,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3982,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1071,Z2039,(R Z3200 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,Z2241,Z3543⟩,⟨⟨Z630,(R Z4148 u121 121),Z630,Z630⟩,Z1520,(R u63 Z2401 63),Z3786⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z2779,Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4005 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),Z2065,Z3317⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,(R u82 Z1319 82),Z2311,Z3593⟩,⟨Z659,Z1551,Z2511,Z3813⟩,⟨(R u82 Z912 82),Z1886,Z2872,Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1185,(R u34 Z2119 34),Z3405⟩,⟨⟨Z524,Z4113,Z524,Z524⟩,Z1397,Z2343,Z3651⟩,⟨(R Z697 u16 16),(R u98 Z1731 98),(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R u18 Z971 18),(R u34 Z1924 34),Z2922,Z3945⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4042 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u96 Z1223 96),Z2166,Z3467⟩,⟨⟨Z575,(R Z4130 u121 121),Z575,Z575⟩,(R (R Z1473 u31 31) u61 61),Z2369,Z3735⟩,⟨(R u96 (R u80 Z809 80) 96),Z1769,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z1025,(R (R Z2006 u71 71) u111 111),(R u124 (R u123 Z3101 123) 124),(R Z3964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,Z2043,Z3221⟩,⟨⟨Z429,Z4079,Z429,Z429⟩,(R (R Z1283 u91 91) u121 121),(R u124 Z2266 124),Z3574⟩,⟨⟨Z634,(R Z4154 u115 115),Z634,Z634⟩,(R u96 Z1528 96),Z2456,Z3792⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z2787,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,Z2076,Z3325⟩,⟨⟨(R Z483 u2 2),(R Z4098 u121 121),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3601⟩,⟨Z665,(R u96 (R u80 Z1649 80) 96),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z922,Z1898,(R Z2882 u55 55),Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4028 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,(R u34 Z2131 34),Z3420⟩,⟨⟨Z530,(R Z4117 u107 107),Z530,Z530⟩,(R u124 (R u96 Z1433 96) 124),Z2354,Z3684⟩,⟨(R u80 Z709 80),(R u98 Z1737 98),Z2653,Z3854⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4046 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1227,Z2183,Z3493⟩,⟨⟨(R u80 Z603 80),(R Z4135 u115 115),(R u80 Z603 80),(R u80 Z603 80)⟩,Z1490,Z2375,Z3741⟩,⟨(R u96 (R u80 Z813 80) 96),(R (R Z1796 u107 107) u115 115),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨Z1039,Z2011,(R (R u124 Z3123 124) u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1087 18),Z2051,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),Z2276,Z3579⟩,⟨⟨Z646,(R Z4159 u121 121),Z646,Z646⟩,Z1535,(R Z2460 u16 16),Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2799,Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4015,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1141 7),Z2086,Z3333⟩,⟨⟨(R Z507 u66 66),Z4104,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1337,Z2330,Z3632⟩,⟨Z669,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨Z936,Z1905,Z2898,Z3936⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4033,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1211,(R u98 Z2148 98),Z3452⟩,⟨⟨Z539,(R (R Z4121 u107 107) u121 121),Z539,Z539⟩,(R u124 (R u96 Z1439 96) 124),Z2359,Z3716⟩,⟨(R u7 Z735 7),(R u98 (R Z1745 u66 66) 98),(R u124 Z2691 124),Z3873⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R Z2989 u60 60),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4052,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1236,(R Z2193 u59 59),Z3517⟩,⟨⟨Z620,Z4140,Z620,Z620⟩,(R (R Z1497 u95 95) u125 125),(R u63 Z2385 63),Z3758⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1802 34),Z2755,Z3898⟩,⟨Z1051,Z2020,Z3190,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3998,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1103 82),Z2057,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R Z2299 u61 61),Z3586⟩,⟨⟨Z654,(R Z4166 u121 121),Z654,Z654⟩,(R u96 Z1540 96),(R u80 Z2479 80),Z3805⟩,⟨(R u82 Z906 82),Z1875,Z2805,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4020,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2112 u107 107),Z3341⟩,⟨⟨Z518,(R Z4108 u115 115),Z518,Z518⟩,(R (R Z1364 u31 31) u59 59),Z2338,Z3639⟩,⟨Z691,(R u98 (R u65 Z1694 65) 98),Z2597,Z3837⟩,⟨(R (R Z965 u91 91) u115 115),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4038 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u96 Z1216 96),(R u98 Z2157 98),Z3462⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4126,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,Z1464,Z2364,Z3722⟩,⟨(R u80 Z804 80),Z1764,Z2710,Z3878⟩,⟨(R u82 Z1009 82),(R u7 Z1965 7),(R u124 Z3007 124),Z3960⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4056,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1247,Z2224,Z3534⟩,⟨⟨Z625,Z4144,Z625,Z625⟩,Z1507,(R u63 Z2394 63),Z3763⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z1826 98),Z2762,Z3902⟩,⟨Z1064,Z2027,Z3195,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3983 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1072,Z2040,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,(R Z2249 u60 60),Z3553⟩,⟨⟨Z631,Z4151,Z631,Z631⟩,(R Z1521 u32 32),(R u63 Z2402 63),Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2781,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z2067,Z3318⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,(R u82 Z1322 82),Z2320,Z3594⟩,⟨Z660,(R u96 Z1643 96),Z2513,Z3816⟩,⟨(R u82 Z914 82),Z1892,Z2877,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4025,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,(R u34 Z2122 34),Z3410⟩,⟨⟨Z525,(R Z4114 u107 107),Z525,Z525⟩,Z1402,Z2344,Z3661⟩,⟨(R u80 Z700 80),(R u98 Z1732 98),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z2932,Z3948⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4043 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1224,Z2172,Z3488⟩,⟨⟨Z581,Z4132,Z581,Z581⟩,Z1478,Z2370,Z3737⟩,⟨(R u80 Z810 80),Z1770,(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z1027,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u124 (R u123 Z3105 123) 124),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),Z2045,Z3222⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1285 u91 91) u121 121),(R u124 Z2268 124),Z3575⟩,⟨⟨Z637,(R (R Z4155 u115 115) u121 121),Z637,Z637⟩,(R u96 Z1529 96),(R Z2457 u16 16),Z3793⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2788,Z3914⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4010,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1129,Z2077,Z3327⟩,⟨⟨Z486,Z4101,Z486,Z486⟩,(R u82 Z1329 82),(R Z2327 u125 125),Z3603⟩,⟨Z666,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨Z926,Z1900,(R Z2883 u55 55),Z3933⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1198,(R u34 Z2132 34),Z3424⟩,⟨⟨Z531,(R (R Z4118 u107 107) u115 115),Z531,Z531⟩,(R u124 Z1436 124),Z2356,Z3686⟩,⟨(R u80 Z713 80),(R u98 Z1739 98),Z2654,Z3861⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4047 u91 91) u121 121),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u96 Z1228 96),Z2185,Z3495⟩,⟨⟨Z615,Z4136,Z615,Z615⟩,(R Z1494 u95 95),Z2377,Z3745⟩,⟨(R u80 Z814 80),Z1799,(R (R Z2750 u119 119) u125 125),Z3895⟩,⟨Z1043,Z2013,Z3177,(R Z3970 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3995 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),Z2054,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),Z2283,Z3581⟩,⟨⟨Z647,Z4161,Z647,Z647⟩,Z1536,Z2472,Z3800⟩,⟨(R u82 Z901 82),Z1867,Z2800,Z3919⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,(R (R Z1151 u31 31) u55 55),Z2088,Z3335⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1343,Z2331,Z3633⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨Z937,(R u34 Z1906 34),Z2901,(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4034 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1212,(R u98 Z2151 98),Z3456⟩,⟨⟨Z543,(R Z4123 u107 107),Z543,Z543⟩,(R u124 Z1440 124),Z2361,Z3718⟩,⟨(R (R Z747 u16 16) u31 31),Z1746,(R u124 Z2693 124),Z3874⟩,⟨(R u82 Z1000 82),Z1958,(R Z2991 u60 60),Z3956⟩⟩,⟨⟨⟨Z353,Z4053,Z353,Z353⟩,Z1239,(R Z2195 u59 59),Z3521⟩,⟨⟨Z621,(R Z4141 u115 115),Z621,Z621⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2388 63),Z3759⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1810 34),Z2756,Z3899⟩,⟨Z1053,Z2021,Z3191,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3999,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1107 82),Z2059,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),(R Z2300 u61 61),Z3587⟩,⟨Z656,(R u96 Z1541 96),(R (R Z2482 u111 111) u128 128),Z3806⟩,⟨(R u82 Z907 82),Z1877,Z2859,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4021,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2114 u107 107) u121 121),Z3385⟩,⟨⟨Z519,Z4109,Z519,Z519⟩,(R (R Z1366 u31 31) u59 59),Z2339,Z3641⟩,⟨(R Z693 u16 16),(R u98 (R u65 Z1695 65) 98),Z2598,Z3839⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4039 u91 91) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 Z1217 96),(R u98 Z2158 98),Z3463⟩,⟨⟨(R (R Z564 u91 91) u107 107),(R Z4127 u115 115),(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R (R Z1469 u31 31) u61 61),Z2365,Z3724⟩,⟨(R u96 (R u80 Z806 80) 96),Z1765,Z2719,Z3879⟩,⟨(R u82 Z1012 82),(R u7 Z1971 7),(R Z3016 u121 121),Z3961⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4057,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1248,Z2228,Z3538⟩,⟨⟨Z626,Z4145,Z626,Z626⟩,Z1508,(R u63 Z2396 63),Z3764⟩,⟨(R u80 Z825 80),(R u98 Z1827 98),Z2768,Z3905⟩,⟨Z1065,Z2028,Z3197,(R Z3978 u121 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
