import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2527822 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614297269) (lf 1062978719843958954) (lf 131956025983066)) (node (lf 12013756563) (lf 15638077641) (lf 136905641074869) (lf 12013756563)) (node (lf 100617059377319) (lf 1089990970954121427) (lf 3309867) (lf 100617059377319)) (node (lf 11879702695) (lf 16980353243) (lf 3441009) (lf 11879702695))) (node (node (lf 13355901063) (lf 846779546229620890) (lf 1135037413930401964) (lf 13355901063)) (node (lf 14429642899) (lf 119860459298954) (lf 136905574121688) (lf 14429642899)) (node (lf 11342766217) (lf 12617996333166656897094) (lf 3473723) (lf 11342766217)) (node (lf 131953275011240) (lf 133606435250403) (lf 3473785) (lf 131953275011240))) (node (node (lf 13624270987) (lf 138551150149804) (lf 13577380161132188794928) (lf 13624270987)) (node (lf 3959644171) (lf 8707854109071898132620) (lf 139104597410012) (lf 3959644171)) (node (lf 102816082665643) (lf 8120901719) (lf 3342675) (lf 102816082665643)) (node (lf 133603213598867) (lf 15504007335) (lf 3539327) (lf 133603213598867))) (node (node (lf 3154239495) (lf 118210990497927) (lf 134156727894226) (lf 3154239495)) (node (lf 1269903) (lf 63228026200147) (lf 3326211) (lf 1269903)) (node (lf 15906218155) (lf 121510733439179) (lf 3359079) (lf 15906218155)) (node (lf 11437260579666835947542) (lf 1080992019110232232) (lf 119859250413626) (lf 11437260579666835947542)))) (node (node (node (lf 9799024774) (lf 136351858475176) (lf 62129722712109) (lf 131957099724906)) (node (lf 172051) (lf 15638012041) (lf 1135043461982617780) (lf 172051)) (node (lf 100617059360903) (lf 6241820755) (lf 3457327) (lf 100617059360903)) (node (lf 11745452175) (lf 16980353229) (lf 3539313) (lf 11745452175))) (node (node (lf 73735) (lf 102816283967642) (lf 1974447) (lf 73735)) (node (lf 14429905047) (lf 5436448843) (lf 136904768684216) (lf 14429905047)) (node (lf 15637815465) (lf 119311441748167) (lf 3350935) (lf 15637815465)) (node (lf 32439150206995) (lf 1892455) (lf 3219847) (lf 32439150206995))) (node (node (lf 7453250302387237781643) (lf 1432179320012849198) (lf 132507057856721) (lf 7453250302387237781643)) (node (lf 14698111123) (lf 1504253957957533710) (lf 1139544861982818492) (lf 14698111123)) (node (lf 102816082649227) (lf 136903762043093) (lf 3473751) (lf 102816082649227)) (node (lf 7852171315) (lf 66528037642343) (lf 126455514972206) (lf 7852171315))) (node (node (lf 5435940877) (lf 117661167575174) (lf 2007157) (lf 5435940877)) (node (lf 1417385) (lf 63227757748243) (lf 3482023) (lf 1417385)) (node (lf 12684992653) (lf 990912328639266970) (lf 3506535) (lf 12684992653)) (node (lf 101717107957927) (lf 59930564976683) (lf 133053390143546) (lf 101717107957927)))) (node (node (node (lf 4764852231) (lf 11584834534455804051498) (lf 139104127639757) (lf 4764852231)) (node (lf 14228553877) (lf 7181279307) (lf 13872528070710125199416) (lf 14228553877)) (node (lf 819750800968704134) (lf 14832804051) (lf 3359031) (lf 819750800968704134)) (node (lf 3288719405) (lf 778327) (lf 3473779) (lf 3288719405))) (node (node (lf 1138699) (lf 4094124077) (lf 131957100691630) (lf 1138699)) (node (lf 5972877321) (lf 7315529805) (lf 14020102025498824900700) (lf 5972877321)) (node (lf 1400875) (lf 118761685926086) (lf 3293509) (lf 1400875)) (node (lf 63225610002451) (lf 1612345848116297798) (lf 3441021) (lf 63225610002451))) (node (node (lf 11543879818) (lf 1745101) (lf 64329148424243) (lf 11543879818)) (node (lf 120409073868947) (lf 663625) (lf 210015311609918) (lf 120409073868947)) (node (lf 1053937981860438154) (lf 16711885013) (lf 3391835) (lf 1053937981860438154)) (node (lf 16443154611) (lf 13282196222757367775272) (lf 1490998) (lf 16443154611))) (node (node (lf 1225023082331226120) (lf 5436416071) (lf 68727329415221) (lf 1225023082331226120)) (node (lf 1368103) (lf 133605092925651) (lf 3522833) (lf 1368103)) (node (lf 34637770743847) (lf 1810525) (lf 3441003) (lf 34637770743847)) (node (lf 101167352135846) (lf 1630361895557480490) (lf 1917034) (lf 101167352135846)))) (node (node (node (lf 10134610055) (lf 11584834533905444192282) (lf 132507057627309) (lf 10134610055)) (node (lf 5838921751) (lf 129207314784459) (lf 136905641238745) (lf 5838921751)) (node (lf 1384489) (lf 14564368533) (lf 3506487) (lf 1384489)) (node (lf 7583703081) (lf 14765719760) (lf 3375481) (lf 7583703081))) (node (node (lf 10403029131) (lf 139100906021037) (lf 70926084186193) (lf 10403029131)) (node (lf 1261056277933637640) (lf 14832771277) (lf 139104664527069) (lf 1261056277933637640)) (node (lf 58827831894059) (lf 118211594469526) (lf 3440975) (lf 58827831894059)) (node (lf 133603213615283) (lf 15638257891) (lf 3408255) (lf 133603213615283))) (node (node (lf 122891) (lf 6912811079) (lf 1666395641519685682) (lf 122891)) (node (lf 1279072873453092876) (lf 131955422757064) (lf 3162371) (lf 1279072873453092876)) (node (lf 7315267629) (lf 12765570287955625001034) (lf 3539291) (lf 7315267629)) (node (lf 16443220149) (lf 136905372803273) (lf 131953610063926) (lf 16443220149))) (node (node (lf 12013707411) (lf 14027399367) (lf 139104664576213) (lf 12013707411)) (node (lf 30239724199943) (lf 133605361377491) (lf 3178789) (lf 30239724199943)) (node (lf 11142112670088899641358) (lf 8389369941) (lf 3244397) (lf 11142112670088899641358)) (node (lf 1515577) (lf 130307900334251) (lf 2064508) (lf 1515577))))) (node (node (node (node (lf 1138823) (lf 136901614297257) (lf 1941613) (lf 133055537627226)) (node (lf 14161240211) (lf 14027399305) (lf 1135043461982863540) (lf 14161240211)) (node (lf 96218610196615) (lf 981902380739747986) (lf 3359023) (lf 96218610196615)) (node (lf 11879702671) (lf 139103053766869) (lf 3457393) (lf 11879702671))) (node (node (lf 13356032135) (lf 103366643826858) (lf 1135039063399170220) (lf 13356032135)) (node (lf 118209782145171) (lf 128656552321162) (lf 136905574121656) (lf 118209782145171)) (node (lf 15637749927) (lf 12617996333166656897046) (lf 3506491) (lf 15637749927)) (node (lf 1466419) (lf 15705358563) (lf 3506553) (lf 1466419))) (node (node (lf 11476885643) (lf 4228341815) (lf 13577380161131920359472) (lf 11476885643)) (node (lf 6107127819) (lf 6375956551) (lf 139104597409980) (lf 6107127819)) (node (lf 96218878664843) (lf 8120901717) (lf 3359063) (lf 96218878664843)) (node (lf 837769598330101906) (lf 15503777959) (lf 1425454) (lf 837769598330101906))) (node (node (lf 11745222795) (lf 127007083520135) (lf 134156727894194) (lf 11745222795)) (node (lf 1237135) (lf 63227623530515) (lf 3350935) (lf 1237135)) (node (lf 12685025453) (lf 121510733439131) (lf 3408231) (lf 12685025453)) (node (lf 11437233557518980268054) (lf 1117020816129196200) (lf 126456320278586) (lf 11437233557518980268054)))) (node (node (node (lf 1105927) (lf 136351858458792) (lf 68726792478765) (lf 133056611369066)) (node (lf 3556941843) (lf 8560262142083443769480) (lf 2039929) (lf 3556941843)) (node (lf 127005875364007) (lf 7852433491) (lf 3506479) (lf 127005875364007)) (node (lf 11745419407) (lf 1135028616763703500) (lf 3359091) (lf 11745419407))) (node (node (lf 11275411590) (lf 1548349) (lf 1925351) (lf 11275411590)) (node (lf 118209782145159) (lf 6241755211) (lf 2072701) (lf 118209782145159)) (node (lf 12416524425) (lf 119311441748119) (lf 3547567) (lf 12416524425)) (node (lf 63225475784723) (lf 57731273482279) (lf 3375485) (lf 63225475784723))) (node (node (lf 106507) (lf 178126521466952) (lf 1085497268139327664) (lf 106507)) (node (lf 12550627467) (lf 1504253957554880526) (lf 1056863) (lf 12550627467)) (node (lf 129205167055019) (lf 14564384969) (lf 3490135) (lf 129205167055019)) (node (lf 93091568025198314593337364) (lf 62129454243913) (lf 128654538260526) (lf 93091568025198314593337364))) (node (node (lf 3288457225) (lf 126457260597382) (lf 68727597867123) (lf 3288457225)) (node (lf 1482921) (lf 63228026183699) (lf 3514795) (lf 1482921)) (node (lf 15906349229) (lf 120960977617050) (lf 3309929) (lf 15906349229)) (node (lf 101717107957911) (lf 1630362445917470794) (lf 1753174) (lf 101717107957911)))) (node (node (node (lf 4765048839) (lf 11584834534455804051482) (lf 139104127639725) (lf 4765048839)) (node (lf 1237015) (lf 7181393995) (lf 13872528070710125068344) (lf 1237015)) (node (lf 1035923583082487942) (lf 16443416787) (lf 3408183) (lf 1035923583082487942)) (node (lf 3288719401) (lf 1810649) (lf 3506547) (lf 3288719401))) (node (node (lf 1812062219) (lf 68723570860077) (lf 1974385) (lf 1812062219)) (node (lf 5973155849) (lf 14027432139) (lf 14020102025498824900668) (lf 5973155849)) (node (lf 58827026571307) (lf 972895731106496662) (lf 3342661) (lf 58827026571307)) (node (lf 102816619602099) (lf 1612345848116297766) (lf 3473789) (lf 102816619602099))) (node (node (lf 13691363466) (lf 14228750536) (lf 63228563054643) (lf 13691363466)) (node (lf 120409073868939) (lf 925777) (lf 8658067577) (lf 120409073868939)) (node (lf 1053944578930204810) (lf 16711885001) (lf 3440987) (lf 1053944578930204810)) (node (lf 12685090997) (lf 136905372803303) (lf 117659958689846) (lf 12685090997))) (node (node (lf 5570224147) (lf 7047028807) (lf 139104933028083) (lf 5570224147)) (node (lf 30239724216359) (lf 118211795902611) (lf 3522841) (lf 30239724216359)) (node (lf 34637770711055) (lf 6241869909) (lf 3457387) (lf 34637770711055)) (node (lf 101167352135830) (lf 15906726115) (lf 1966192) (lf 101167352135830)))) (node (node (node (lf 11208351879) (lf 103916399648939) (lf 139104127393965) (lf 11208351879)) (node (lf 47832446984211) (lf 120410282221707) (lf 136905641238713) (lf 47832446984211)) (node (lf 7046832169) (lf 16443482325) (lf 3522871) (lf 7046832169)) (node (lf 97318457409704) (lf 1859683) (lf 3408249) (lf 97318457409704))) (node (node (lf 11476770955) (lf 103916332548268) (lf 70926084153393) (lf 11476770955)) (node (lf 1269787) (lf 15906513101) (lf 139104664527037) (lf 1269787)) (node (lf 58827026554891) (lf 1777753) (lf 3457359) (lf 58827026554891)) (node (lf 102816619585683) (lf 128108608643271) (lf 3441023) (lf 102816619585683))) (node (node (lf 122887) (lf 6912925767) (lf 1666395090623021106) (lf 122887)) (node (lf 1279072875734843412) (lf 1728595) (lf 3187075) (lf 1279072875734843412)) (node (lf 7315365933) (lf 12765570287955625000986) (lf 3318163) (lf 7315365933)) (node (lf 1499191) (lf 136905372803241) (lf 133053121708086) (lf 1499191))) (node (node (lf 10403111059) (lf 14564270279) (lf 139104664576181) (lf 10403111059)) (node (lf 56628540203047) (lf 120410953375891) (lf 3309861) (lf 56628540203047)) (node (lf 11142112669538808283150) (lf 8389369933) (lf 3342701) (lf 11142112669538808283150)) (node (lf 8120639543) (lf 130307900137643) (lf 119861129461846) (lf 8120639543))))) (node (node (node (node (lf 1204359) (lf 101717040857256) (lf 68727060930667) (lf 131956831289446)) (node (lf 14161436819) (lf 15638143177) (lf 1117027414004367540) (lf 14161436819)) (node (lf 100616656707719) (lf 1089988771796639890) (lf 3408175) (lf 100616656707719)) (node (lf 96218744414351) (lf 139103053766861) (lf 3482023) (lf 96218744414351))) (node (node (lf 7305658333200028598407) (lf 103366643826842) (lf 1974507) (lf 7305658333200028598407)) (node (lf 12282159239) (lf 128657491845258) (lf 136905573990584) (lf 12282159239)) (node (lf 12416589993) (lf 12617996333166656798742) (lf 3522875) (lf 12416589993)) (node (lf 32439284441139) (lf 16242229475) (lf 3539321) (lf 32439284441139))) (node (node (lf 13624369291) (lf 4228341807) (lf 16175177937) (lf 13624369291)) (node (lf 6107389979) (lf 1504253957957566534) (lf 139104597278908) (lf 6107389979)) (node (lf 102815948431499) (lf 8120901705) (lf 3408215) (lf 102815948431499)) (node (lf 1089971177462849682) (lf 1044962122311188646) (lf 117659421818926) (lf 1089971177462849682))) (node (node (lf 11745222791) (lf 127008023044231) (lf 134156727763122) (lf 11745222791)) (node (lf 10335993998) (lf 63228026216531) (lf 3416479) (lf 10335993998)) (node (lf 11879686285) (lf 120410684874907) (lf 3424615) (lf 11879686285)) (node (lf 11437260579666835849238) (lf 1925227) (lf 128655343566906) (lf 11437260579666835849238)))) (node (node (node (lf 1543626759) (lf 1531963) (lf 13429788193594314162220) (lf 138554169589866)) (node (lf 434197) (lf 1663051) (lf 70926621024313) (lf 434197)) (node (lf 127005338427527) (lf 7852499029) (lf 3522863) (lf 127005338427527)) (node (lf 792729753094504590) (lf 6376087639) (lf 3391859) (lf 792729753094504590))) (node (node (lf 13422895238) (lf 4094124085) (lf 1925295) (lf 13422895238)) (node (lf 963870385950048390) (lf 7315497035) (lf 70926889492573) (lf 963870385950048390)) (node (lf 15637881001) (lf 119311441649815) (lf 3178821) (lf 15637881001)) (node (lf 32439284424723) (lf 57731273252903) (lf 3391869) (lf 32439284424723))) (node (node (lf 368653) (lf 1679561) (lf 1990771) (lf 368653)) (node (lf 14698111115) (lf 1712209) (lf 1056831) (lf 14698111115)) (node (lf 129205167022219) (lf 16711885015) (lf 3539287) (lf 129205167022219)) (node (lf 12416622771) (lf 66527500755017) (lf 133052584837166) (lf 12416622771))) (node (node (lf 5436219401) (lf 126458200121478) (lf 66528306159669) (lf 5436219401)) (node (lf 1482925) (lf 12470512453668838203410) (lf 3547567) (lf 1482925)) (node (lf 8707709976289488486540) (lf 120960977551514) (lf 3359083) (lf 8707709976289488486540)) (node (lf 101717107859607) (lf 1630362445917470762) (lf 1785946) (lf 101717107859607)))) (node (node (node (lf 9597689991) (lf 11584834534455803985946) (lf 139104396091597) (lf 9597689991)) (node (lf 5838659603) (lf 6107521035) (lf 13872496542763149099064) (lf 5838659603)) (node (lf 1035927981128999046) (lf 14832836821) (lf 3424567) (lf 1035927981128999046)) (node (lf 7583703087) (lf 1810641) (lf 3539315) (lf 7583703087))) (node (node (lf 5033287691) (lf 8389107771) (lf 70926084186217) (lf 5033287691)) (node (lf 1261038683465875464) (lf 14832738507) (lf 14020102025498824769596) (lf 1261038683465875464)) (node (lf 58827831877675) (lf 118761685926038) (lf 3359055) (lf 58827831877675)) (node (lf 100617462112403) (lf 1612345848116068390) (lf 3359103) (lf 100617462112403))) (node (node (lf 13691617421) (lf 1630279) (lf 1666395641519816786) (lf 13691617421)) (node (lf 981886983751221386) (lf 16174948557) (lf 8658067569) (lf 981886983751221386)) (node (lf 1417261) (lf 1117012018962530504) (lf 3473755) (lf 1417261)) (node (lf 12416622741) (lf 136904835915977) (lf 119858981978166) (lf 12416622741))) (node (node (lf 3422773267) (lf 4899528713) (lf 136905641320661) (lf 3422773267)) (node (lf 56628003282983) (lf 133605361361107) (lf 3490077) (lf 56628003282983)) (node (lf 11142112670088899674150) (lf 6241869901) (lf 3506539) (lf 11142112670088899674150)) (node (lf 101167352037526) (lf 15906726091) (lf 1982578) (lf 101167352037526)))) (node (node (node (lf 13355835527) (lf 103916399648923) (lf 1135039063399415980) (lf 13355835527)) (node (lf 47832446984199) (lf 129207314768011) (lf 136905641107641) (lf 47832446984199)) (node (lf 11879653543) (lf 9003002018649834406036) (lf 3359035) (lf 11879653543)) (node (lf 131953275027628) (lf 63229100089443) (lf 3424633) (lf 131953275027628))) (node (node (lf 10403045515) (lf 138551150198964) (lf 13577380161132188991568) (lf 10403045515)) (node (lf 3959644179) (lf 15906611405) (lf 139104664395965) (lf 3959644179)) (node (lf 58827831861259) (lf 5973401685) (lf 3490127) (lf 58827831861259)) (node (lf 133603213631667) (lf 15638257863) (lf 3473791) (lf 133603213631667))) (node (node (lf 385039) (lf 6912794631) (lf 134706483585203) (lf 385039)) (node (lf 1279072875734843404) (lf 50033618231379) (lf 3195139) (lf 1279072875734843404)) (node (lf 11879686315) (lf 12765570287955624935450) (lf 3514795) (lf 11879686315)) (node (lf 34638307680295) (lf 132506789159081) (lf 136351656640566) (lf 34638307680295))) (node (node (lf 12013723795) (lf 15638012103) (lf 139104933028053) (lf 12013723795)) (node (lf 56628003266567) (lf 133605092909203) (lf 3326245) (lf 56628003266567)) (node (lf 11879702699) (lf 14832853205) (lf 3375473) (lf 11879702699)) (node (lf 8120639541) (lf 15772442795) (lf 126458467762266) (lf 8120639541))))) (node (node (node (node (lf 1204363) (lf 136351858475188) (lf 62129722712141) (lf 133056342933606)) (node (lf 7748434236364146507923) (lf 14564270217) (lf 1135041812513849524) (lf 7748434236364146507923)) (node (lf 127005875314855) (lf 1089990970819895442) (lf 3440943) (lf 127005875314855)) (node (lf 11745452199) (lf 16980353237) (lf 3506545) (lf 11745452199))) (node (node (lf 1122313) (lf 103366643761306) (lf 1974503) (lf 1122313)) (node (lf 14429642887) (lf 1679437) (lf 1121530463204868280) (lf 14429642887)) (node (lf 11879653513) (lf 12617996332616565440534) (lf 3162431) (lf 11879653513)) (node (lf 63225610018867) (lf 16242262243) (lf 3187075) (lf 63225610018867))) (node (node (lf 13624500363) (lf 4228309039) (lf 16175145169) (lf 13624500363)) (node (lf 12550627475) (lf 1504253957957566478) (lf 139104060407996) (lf 12550627475)) (node (lf 129205167038635) (lf 14564384981) (lf 3424599) (lf 129205167038635)) (node (lf 1089973376486105234) (lf 1908841) (lf 119858445107246) (lf 1089973376486105234))) (node (node (lf 95667109314694) (lf 126458200129735) (lf 133605831098546) (lf 95667109314694)) (node (lf 160532187676712) (lf 50033618214931) (lf 3449251) (lf 160532187676712)) (node (lf 15906250925) (lf 120960977617098) (lf 3457383) (lf 15906250925)) (node (lf 11437260579116744491030) (lf 59930565173323) (lf 131953878499386) (lf 11437260579116744491030)))) (node (node (node (lf 2617368583) (lf 32439015923739) (lf 139104396091627) (lf 133057014022256)) (node (lf 12080816274) (lf 6107537483) (lf 13872528070710125199448) (lf 12080816274)) (node (lf 127005875298439) (lf 14564368595) (lf 3424565) (lf 127005875298439)) (node (lf 1450033) (lf 778331) (lf 3424627) (lf 1450033))) (node (node (lf 13423149193) (lf 68723570860085) (lf 1892527) (lf 13423149193)) (node (lf 5972877333) (lf 6241787981) (lf 68727329366077) (lf 5972877333)) (node (lf 8560118009301034123400) (lf 118211661586583) (lf 3227973) (lf 8560118009301034123400)) (node (lf 63225878470707) (lf 56631493189671) (lf 3416479) (lf 63225878470707))) (node (node (lf 112711552835723) (lf 1745097) (lf 64329148555315) (lf 112711552835723)) (node (lf 14698373275) (lf 663629) (lf 778303) (lf 14698373275)) (node (lf 837765199746654346) (lf 136903762043081) (lf 3359067) (lf 837765199746654346)) (node (lf 12685058227) (lf 66527500754985) (lf 102266795671606) (lf 12685058227))) (node (node (lf 1225023080049508360) (lf 1646665) (lf 68727329415253) (lf 1225023080049508360)) (node (lf 12081004712) (lf 120410953392339) (lf 3383707) (lf 12081004712)) (node (lf 1433647) (lf 120410617757850) (lf 3391851) (lf 1433647)) (node (lf 100617327796375) (lf 1630362445917274154) (lf 1884262) (lf 100617327796375)))) (node (node (node (lf 10134560903) (lf 11584825526706189451290) (lf 139104396091565) (lf 10134560903)) (node (lf 5838659591) (lf 7181262859) (lf 13872528070709319761976) (lf 5838659591)) (node (lf 1035927981531652230) (lf 16443449557) (lf 3473719) (lf 1035927981531652230)) (node (lf 7583703085) (lf 1777873) (lf 3252619) (lf 7583703085))) (node (node (lf 2885902347) (lf 139100906021045) (lf 62129722695729) (lf 2885902347)) (node (lf 1261056275651919880) (lf 15906480331) (lf 14020102025498287898684) (lf 1261056275651919880)) (node (lf 32438747488267) (lf 118761685827734) (lf 3408207) (lf 32438747488267)) (node (lf 133602945179827) (lf 1612345298024710182) (lf 3383707) (lf 133602945179827))) (node (node (lf 1171471) (lf 5839069255) (lf 1666395641519816754) (lf 1171471)) (node (lf 6241345549) (lf 16174948553) (lf 8658034801) (lf 6241345549)) (node (lf 7315234859) (lf 1794139) (lf 3490139) (lf 7315234859)) (node (lf 16443187381) (lf 136904835915945) (lf 126456051843126) (lf 16443187381))) (node (node (lf 5570256915) (lf 7047028745) (lf 136905641320629) (lf 5570256915)) (node (lf 56628540153895) (lf 120410819158163) (lf 3522845) (lf 56628540153895)) (node (lf 11142112670088899674126) (lf 8389369947) (lf 3178861) (lf 11142112670088899674126)) (node (lf 100617260679318) (lf 15906726059) (lf 2031736) (lf 100617260679318)))) (node (node (node (lf 11208417415) (lf 102816351084699) (lf 1080994218401956012) (lf 11208417415)) (node (lf 12282159251) (lf 128657491853515) (lf 136904835801273) (lf 12282159251)) (node (lf 12416524455) (lf 1761367) (lf 3391803) (lf 12416524455)) (node (lf 131953275027624) (lf 194621209395299) (lf 3449251) (lf 131953275027624))) (node (node (lf 11476787339) (lf 138551150198956) (lf 13577312604388730732592) (lf 11476787339)) (node (lf 6107127827) (lf 14832738445) (lf 139104127525053) (lf 6107127827)) (node (lf 10994520702001000833034) (lf 5973401673) (lf 3539279) (lf 10994520702001000833034)) (node (lf 133602945163411) (lf 15504007367) (lf 3506559) (lf 133602945163411))) (node (node (lf 3154239499) (lf 127008023060679) (lf 133605898215603) (lf 3154239499)) (node (lf 1269911) (lf 63227757764691) (lf 3293443) (lf 1269911)) (node (lf 12684992683) (lf 12765570287405265141786) (lf 3342691) (lf 12684992683)) (node (lf 11437260579666835947558) (lf 136904835670185) (lf 1523770) (lf 11437260579666835947558))) (node (node (lf 14161207443) (lf 14564335817) (lf 139104933028021) (lf 14161207443)) (node (lf 10847144912192706764806) (lf 133605361344659) (lf 3211559) (lf 10847144912192706764806)) (node (lf 97318524477583) (lf 14832853197) (lf 3408241) (lf 97318524477583)) (node (lf 8120639529) (lf 15772246187) (lf 128657491050586) (lf 8120639529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170a308c2f90661 0x9541984613832a 0x185e30984428c2b 0x141a30cc5b70ac1) (w 0x167c2ce461b8b3e 0x16742cf85808c3b 0x187e2db85028b3b 0x1342310c3c9091d)) (q (w 0x16d2311c4ef0b6a 0x16dc28e46258b6e 0x159e27485668c4f 0x18942cc4629876e) (w 0x15f2315c4d10c4b 0x16d62da862d8b6e 0x89a317c0fb02e9 0x187c2be46318262))) (q (q (w 0x16fe2df84d08c3f 0x18ce26884ed0b81 0x185a31ac2450b85 0x4e40bb46178792) (w 0x18e60e080088c6f 0x122231dc0a901c9 0x9fc19b463d83ae 0x97c089463f84f2)) (q (w 0x18b42b046418046 0xf241da843d0c87 0xcda322c4d3080a 0x7340e146478786) (w 0x57c0b084c28c93 0x17b41c085f88c97 0x193e27785aa8c9b 0x14f2328c5850a75)))) (q (q (q (w 0x142e285853d8aba 0x153a329c4e70a29 0x13ac29146558b6e 0x195e2d7851e89d7) (w 0x16aa275c4eb0aad 0x138c29946558caa 0x134232cc4fd0496 0x18cc28d45bb8b76)) (q (w 0xe241c382528c67 0x197627485088cb7 0x32432fc0cd0011 0x198e2db85108cc3) (w 0x150a2a3c59f0a8d 0x13b42c445438b6e 0x16142de46658886 0x5e4284c4d10a12))) (q (q (w 0x19a6276850c8ccf 0x14e2335c54d02f2 0xb24192866d8a8e 0x19c61c282528cdf) (w 0x92a339c5af0b59 0x138c27e46758a5a 0x11cc25244e381ce 0x19de01f822889fb)) (q (w 0xcd233cc0cf01c9 0x31c004467b85f6 0x39233fc0cb0cfb 0x1a0e065868180c6) (w 0x144a342c2470b85 0x79c10986578cae 0x1a2623984628d0f 0x1542345c5b70a69))))) (q (q (q (q (w 0x1a362a285518b5e 0x134c2fb468f86b6 0x94c16a83988d23 0x1a4e23e83d90cb6) (w 0x128234ac4a50952 0x135c2fb469788e6 0xed42b385488d33 0x145630d85148d37)) (q (w 0x14e230dc1e502f2 0xb942fe469d8b3e 0xb942fa469f8c0e 0xed2351c5ed0d43) (w 0x19bc2f546a58792 0xbce17983348d4f 0x125a2c1c4e90b05 0x1aa621e859d8b3a))) (q (q (w 0x1aae11a81390429 0x81e10480eb040d 0x162a104c59f0b1d 0x1ab62be85b78b6e) (w 0x1abe2c685af0a25 0x193e25a864f0b15 0x132c0d7823508ae 0x1ace2cc84968d63)) (q (w 0x1ad605380a10011 0x132c20283c90d51 0x7340e982248d53 0x12c4339859a8d6f) (w 0x5ec28a81de8b37 0x145626781af0272 0x13e435cc5a709b1 0x4ec35dc0e70002)))) (q (q (q (w 0x16bc2c6413b8266 0x16de2db85988d7b 0x133c22b86af03c1 0x1b0609c817a8d7f) (w 0x133c22b86af03cd 0x16342d785628d5f 0x136c26c80008b1b 0x136e339857e89b3)) (q (w 0x147c361c5af0a09 0x1b1e067836a8d8b 0x1492318c22b0c61 0x3ec1db44ed89da) (w 0x189e31385aa8a4b 0x125a30fc61f02f1 0x18b429a46c98792 0x18b623484c08a6b))) (q (q (w 0x19c22cec59d0885 0xc5c24243838706 0x1154201862c8ce3 0x1b2e1b182268c5b) (w 0x15ca366c0d106d5 0x1b4629086cf8b0a 0x1b4e26381d90981 0x131c26081d90909)) (q (w 0x1b5e0d782128dab 0x85236cc13907dd 0x15ba36dc3ef0da2 0x1b441f646dd8b5e) (w 0xc4c18246d1842a 0x163c2cf85708dbf 0x8422c7c45507e2 0x1b0c2b746e189da)))))) (q (q (q (q (q (w 0x1b8e07d81de8d87 0x124a372c31b098d 0x101425b46e788d2 0xdb4041865e8dd3) (w 0xf1c250465f86ce 0x1bae30b84430bee 0x17da376c4050bf1 0x131c2fc46ef83f6)) (q (w 0xfbc11582350806 0xc6404846f1842a 0x17aa043c08703aa 0x9ec13540918722) (w 0xc6619c833503ab 0x2403382fb0216 0x2a433080e50082 0x1bce048838f0bda))) (q (q (w 0x17b437ac36501c9 0x7c0118339071e 0x1bce04886f30036 0x15941f882c3076d) (w 0x141c27284e70ade 0xe7409c817b0a0a 0x187c30b42c3899e 0x10942f982d30c26)) (q (w 0x177c02e82c30be2 0xbe406785f70bea 0xe3c2f680e5069a 0xcdc19c85ef0b86) (w 0x7c011810f0212 0x3c426784cb0036 0x108c20044e78122 0x1094320803f01d2)))) (q (q (q (w 0x191c00483a50316 0xbec17c8253066e 0xe04188837f0726 0x1984072865f06de) (w 0x187e17c836e8adf 0x190632f83930c8d 0x17ba37bc4050881 0x3c42e182c30c82)) (q (w 0x15bc2f880e500ae 0x198430f85f50152 0x1bcc1c785ed09ce 0xe4c19a42c38122) (w 0x90237cc3690adf 0x6cc1c0811301d2 0x8a4113865f0c82 0xfc03182c30bbe))) (q (q (w 0x39437c82fb0012 0xe3c2f680a90cc2 0xb0e27386f30122 0x94a273c59f0ac9) (w 0x8c19c464186fe 0xc5412946f3803e 0x1bee1ce83b68df3 0x17b4379866106dd)) (q (w 0x17b237ec091071e 0x24417786ff871e 0x3a402a47018dfa 0x61c2178049022a) (w 0x61e1bf866100c6 0x7ec309805d0c35 0x129c16b85f70be6 0xcdc243828b0126))))) (q (q (q (q (w 0x3ac08f81230242 0x170c08b811104be 0xe04129834b030e 0x133c32f800906fe) (w 0x1c0416185d101e2 0xe3c2f682f905f6 0x17e2090c0910dfa 0x11a4235822b098a)) (q (w 0x166428f84930426 0x144428984ef09ca 0x33c2ef81af03be 0x7ec1bf836d0176) (w 0xd341a585f704a6 0x3c426784cb0676 0x17d438082c30ba2 0x1bf41c785ed05f2))) (q (q (w 0x7c01183370122 0xdaa090c0910242 0x12842fb41878ade 0x1912253c46908d6) (w 0x17dc1cc864d05a6 0xe3c2f885f30952 0x9f42168429023e 0x45c08a827b04f2)) (q (w 0x3c41e185ef04d6 0x45e01182550586 0xdaa289c27b0669 0x28419c456f856a) (w 0x1bfc08b809105f6 0x484020861b8012 0x177c0fd85148c8b 0x71425482290bee)))) (q (q (q (w 0x44402e80eb023e 0xb0c2e880f10b86 0x17c40228047000e 0x17d4090861b053a) (w 0x17b408b833105f2 0x1aba088c091071e 0x13240d785f908d6 0x17dc24285df0476)) (q (w 0x107c0e284a90452 0xe7407480eb023e 0x44421785ef022a 0x17d41cc828105ae) (w 0x24c198836105f2 0xd2c14e85f101ca 0x1744078838f0bda 0x9340228007022e))) (q (q (w 0x48430d8047049e 0x44604882c30c8a 0xcc20d0c0ed0341 0xa6c12982ef068e) (w 0x45c048838f0bda 0x446090861b0222 0x48404886f50de5 0x17b4088801f0036)) (q (w 0x15b43784111871e 0xa8a08bc4cf0a3a 0xb0e0228121856e 0xe3404183390bd5) (w 0x242264c5ed01aa 0x11426483650672 0x145602282a28993 0xf1c0b1844b0be5))))))) (q (q (q (q (q (q (w 0x123c11d85ef0c42 0x99419d85f70b32 0xd34277846903b2 0x130426386610732) (w 0xa941c885eb022e 0x132428a82b50566 0xa3426585f10586 0xb0e2ef80450176)) (q (w 0x94a264c2990dfd 0xcd428ec3470696 0xa841c883650bd6 0x1916264861b808a) (w 0x7640c681630475 0xad415b84c1098e 0x4c409c85c30c36 0x19142f881110586))) (q (q (w 0x7d42e842c38bbe 0x1aa230dc1f903f6 0xeac1f846a985a6 0x14142b9849702f6) (w 0x13bc27284e90b32 0x85408b851f0a42 0x10a42e1805d0272 0x17bc30d86a90be6)) (q (w 0xd34132833b0bee 0x17ac33083990672 0x132c152839106ca 0x2ec1468111099e) (w 0x8d432285f1008a 0x17e42ef82b3056a 0x191402282a30586 0x11406782a4822f)))) (q (q (q (w 0x94a08bc645022e 0xe6419b82b304f2 0x45e08b80e48587 0x1672272c35304a5) (w 0x17cc1e382d30c26 0x4442658427078a 0x1676074820a89d3 0x71426081f50482)) (q (w 0x8a411381cf0ce2 0x191609881390bbe 0x11a423584c10bf1 0x17bc1ce86450b1e) (w 0xe9c2e1861b09d2 0x13242fb80650be2 0xd342fa8009056e 0xbec1b0833b0a3a))) (q (q (w 0xcdc16d82f906ca 0x10414681110672 0x17ac1c785ed022e 0x15bc28e44c98722) (w 0x198400482fb066a 0x45c02084c9003a 0xe442f5838f0bda 0x132628e8336822f)) (q (w 0x11ac24985b708b1 0x13142e885f9035e 0x4ac11d867103ea 0x177c01780e901d6) (w 0x197c06780250c36 0x45c08884cb06da 0xb6c2fb833b0bea 0x3841b644e9849a))))) (q (q (q (q (w 0x4e42ef458f822e 0xd342c784e88b6f 0xce417c84c9066e 0x1322274c6ff0122) (w 0x13a41c785ed06fe 0x75c24344c98122 0x22274c4a10952 0x89c00e8085007e)) (q (w 0x33c1b780e5044a 0x163e11582350bbe 0x242322c2f90121 0x197e264827b066a) (w 0xbec2ef86770011 0x7dc2e885eb035e 0x13bc2c584590346 0x129c25a83910b56))) (q (q (w 0x191407285f5003a 0x163c32f82db06c6 0xdfc129827b04fa 0x132c1b8864d06fa) (w 0x17b426481170222 0xd9c19480908b1f 0x132408b858f0732 0x45c1b3458f8bda)) (q (w 0x19061be86408c8b 0x124a2c7c38f0b1d 0x3a40ce465f8682 0x132c375419d833e) (w 0xf1c097419f8c26 0x1abe26786d08d53 0xec422a83c7094d 0x15f427785610b16)))) (q (q (q (w 0x4c40c6818f0882 0x132c11a84050d5e 0x6322b0c39d0222 0x76411d816302be) (w 0x15842fc84c1098e 0x177c08885f10862 0x67a2b0c5f30bde 0x121c0cfc4ef0afa)) (q (w 0x57c0bb84c70a06 0x4c40a7805d01da 0x10b420085c30c26 0xaec16a85f30ac2) (w 0xbbc2fa83a504a6 0x191416d82f90652 0x33c00e82650bde 0x133c05d80cd0cc2))) (q (q (w 0x9e41668255022e 0xe3c2f684c90b1e 0x17b41b683910bd6 0x1bfa08bc117071e) (w 0x45c15c825306fa 0x45e264858f04f2 0x1afc2ef81a30451 0x53e08b80930d62)) (q (w 0x17bc15cc39d0be1 0x158607181168993 0x6bc11a864f08b1 0x109c2f9458f8996) (w 0xe7420285ef0c8b 0x8ac113814d0be2 0x193e26584b50962 0x5dc2f781950c89)))))) (q (q (q (q (q (w 0x17c42e1839d00ba 0x8a4098814d0292 0x140c2c584590346 0x177c32785ab09de) (w 0x67a281c4cf0b1e 0x7842f88511085a 0x17cc0fc839d05a6 0xf541ec84a50bde)) (q (w 0x11ac253844f0bee 0x24c267850308d2 0x195c0f0419f822e 0x4c40d782350422) (w 0x15411280490bbe 0x81407681d3039a 0x17dc25283df03f2 0x133c234846b094e))) (q (q (w 0x113e2e881170126 0x7340fd84a50bed 0x68c0e286bf03a2 0x16ac25a822b044a) (w 0x11542ef858b09de 0x132c0cf844f0b1e 0x17d42e881170126 0xb6c1b082f90ac2)) (q (w 0x94c1ab864d06e2 0x2841bf851d06fa 0x45c35a80cd0152 0xa7415c814e833f) (w 0x17dc0fd836f008e 0xdc42fa84a709d2 0xe041be83570c9a 0x3a4102414f819a)))) (q (q (q (w 0x122411384a90482 0x119c23081d10386 0x187c023829d0746 0x9f412f85ef029e) (w 0x1744066819f0662 0x147405486b50142 0xdf41c0837f04a6 0x11435a414f822e)) (q (w 0x45c17c836706d6 0x1ad408b419f829e 0x3340a7836a8573 0x1ab422042b98572) (w 0x132c253840508aa 0x113e092820486fb 0x17dc26084a908fe 0x110c22083c90806))) (q (q (w 0xfaa265c18f0996 0x13bc2b6858b0c5a 0xdf42fc84cb0afa 0x444218818d031e) (w 0x17bc1ce85f3059a 0xa0416b83c50be2 0xe9c05483990222 0x11c020829d04a6)) (q (w 0x3341b6828d0536 0xb6c0cf85f5029e 0xbbc08b832b065e 0x44608b86b50572) (w 0x45e1e384690941 0xf820a7c1cd0409 0x67e25084a5025a 0xfba088c1110dfd))))) (q (q (q (q (w 0x44404842b98d9e 0x148432e81768123 0xcbe332850c8223 0xdf60f9811f0225) (w 0x16ac25b44cb83ee 0x1ae429644ef89de 0xe8a281c24b0002 0x1446217850d885a)) (q (w 0x14b625e81d90911 0x7da2b0c2d704a5 0x6f4114456d837a 0x163e32c80e68b17) (w 0x1302316c22b098d 0x11cc2604645862e 0x12f40ec82408c9f 0x187c03f80ac8caf))) (q (q (w 0x9ec134465986de 0x1abe08f80ee8ccb 0x1ac61c2829906d9 0x131235cc31b08c1) (w 0xd3c25046bf8702 0x4b425246d187be 0x144c19c46eb8942 0x15be2b7836e8a27)) (q (w 0x124a378c1bd08cd 0x11ac312c4d10c4a 0x1bf62a885b88deb 0x140a37fc4d106b2) (w 0xcd2380c28f052a 0x14541b34703869a 0x1174242451586d6 0xaf4210470583a2)))) (q (q (q (w 0x1c2606782248e0f 0x83e1f8820f08b5 0x13be1ac84ef0a9d 0x140a2a7c40507d5) (w 0x139216ec2e705ba 0xb542b042e786a2 0x15cc2c2855485ab 0xa4c1f8835909cb)) (q (w 0x7440ec82228ac3 0x11542ae85928ae7 0x6f4231470b8aae 0x18ce31981e08e1b) (w 0x16142dec5bd09a1 0x1616165853b8a76 0x44a387c14d0b15 0x16e42684711823a))) (q (q (w 0x16b42d785b88e27 0x14cc12545ad89a2 0x16e62d584b28a67 0x152a321c6430761) (w 0xb641cc454b8aba 0x86427685c08e2b 0x9ac198471789a2 0x146e295851a8e33)) (q (w 0x1c6e19880210669 0x80c25447198e32 0x1c7e1a6819e8e3b 0x1882390c34d0731) (w 0x7c089462b8c56 0x1c960f881f30e47 0x7c40f980eb0e45 0x1c9e12d83208e47)))))))) (q (q (q (q (q (q (q (w 0x1ca615e82bb0731 0x1342395c2d30879 0xf241d845b58b6a 0x1cbe03f81f28e5b) (w 0x10f2297c52f0495 0x16bc3894731878e 0x16be10a851f8a3e 0x1282399c1d90449)) (q (w 0xc4c250473587a6 0x1ce61a687188e6f 0xd9a39dc49d03e5 0xf8239ec29906fe) (w 0x11a4258473f8246 0x92e298824a8e83 0x118423381d10911 0x155e2ae85568a63))) (q (q (w 0xb623a1c0d306dd 0xe1c260474584a2 0x1d261a387188e8f 0x159228fc51f0425) (w 0x11e43a345658d3a 0x134437e835a8d3b 0x13023a5c0c50dfb 0x96c162474d8cb6)) (q (w 0x1d4603380e48e9f 0x1882296c31b0a59 0x90c343462189ae 0x1a9e04886a68d0f) (w 0x226fc4df0001 0x137400044e189c2 0x137627c80e68003 0x72a073c4fb01cd)))) (q (q (q (w 0x149c12441cb8a1e 0x13462e084d08493 0x13d20e5c59f0395 0x14ac27844f58aba) (w 0x13ce29584f289e3 0x92227bc52b09ed 0x16a400042498b4e 0x13e62cb852e8003)) (q (w 0x92a26fc55b09bd 0x14a4270424b8ab6 0x13ee189870489c3 0x185a287c2450d55) (w 0xa4c3a7452789ae 0x14ae22384a08a53 0x1182297c5510a6d 0x189c259455b8746))) (q (q (w 0x165e00e826a8abb 0x7da2cfc08508c5 0x167c18145a78036 0xa4c1af459f88c2) (w 0x1706062835a8b53 0x1bfa30bc5510e25 0xf3c2c746278526 0x29438846ab879a)) (q (w 0x54237fc1f303e2 0x1fc26547058086 0x57c1204711800a 0x8940af81508e9f) (w 0x20c3aac2290ea7 0x16d42204757800e 0x1d6e14d836c8eb3 0x187424b475d819e))))) (q (q (q (q (w 0x1d8633682ca8ebf 0x119a35cc3110d71 0xd7a3b1c4630626 0x109c16c47658d1a) (w 0x1da60b5841e8ecf 0x1d1e3a3876b898a 0x12dc32ac65506b9 0x1db611a8377018a)) (q (w 0x223b7c4750e69 0x10f23b8c0a5013e 0x1fc18147738b6a 0x14ee29d82c68eeb) (w 0x12ca3bbc03f02a1 0x11923bcc44109b6 0x185c1ae477b85b6 0x1db6149876c8efb))) (q (q (w 0xdaa3acc4050eb1 0x162a3bfc0bb05b6 0xd9a3a9c1bd0ea6 0xdfc39082f90566) (w 0x1e0e13283388f03 0x14e23b7c3510edd 0xb223c2c4550412 0xd623c3c05b04ba)) (q (w 0x1a3419147898a5e 0x155c1ad478b86b6 0x155c2c3478d8b26 0x13ba2c3c43d06b2) (w 0x15a2277c4050526 0x96c1d883590aae 0x1944165478f8526 0x10f429a82c48f23)))) (q (q (q (w 0x15ae125856a8f27 0x15223cac4270e31 0xe7419083eb0d9e 0x1e5e172829304b6) (w 0x1cda3ccc0cf06d9 0x1e7628a879b888e 0x11f43b5c76b0981 0x1c4604287108f3f)) (q (w 0x1e8605d81a30449 0xd623d1c2090aa5 0x7419c470b8e16 0x15ee271857a8f4b) (w 0x191636a83150c89 0x12c23d3c6730961 0xb6c19847a9880a 0xc1a3d5c35904aa))) (q (q (w 0x1eb619b833100fe 0x1ebe23c82f108c1 0xb1223dc47b08c5 0x1382155c2af0556) (w 0xb241628035001a 0xc9403982ed0a82 0x104090400d8642 0x486055878280e7)) (q (w 0xcc2157c255066d 0x11ac3d442ed84be 0x1e0e14e836c8a83 0x1c8e244863d0e45) (w 0x7123d8c265066d 0x1ed611387b3839e 0x87426347b78452 0x1eee0d181e08f73)))))) (q (q (q (q (q (w 0x1ef61b680830609 0x9441bf82990e7a 0x1d5e04287568f7f 0x9e43d647c1860a) (w 0x97c3d647c3849e 0x93c1c547c5849e 0xb6c22c47c7849a 0x1f2e151836c8f93)) (q (w 0x145418280070106 0x1f3e0de81f08f9b 0x1ec2293c2d30a4d 0x98419b47d1814e) (w 0xf462b583d08fa7 0x13022b5c5350881 0x7340e347d5882a 0x43c3ebc1f703ea))) (q (q (w 0xcec25247d9814a 0xd3c1a482528fb7 0x1f7605587b08693 0x13a23efc31b09d1) (w 0xd9a3f0c24f07b2 0x8dc26247bd8f7a 0x2040e247e388fe 0xe923f2c223044e)) (q (w 0x6ec0fb47e78856 0x12923f5c0a30fd3 0x76424347ed8402 0x1fc61eb871c8fdf) (w 0x1fce1f080eb090d 0x1c9a3fac2cd0731 0xdcc281472785ca 0x1cee39d84628fef)))) (q (q (q (w 0x88a3f6c4770fd9 0x13123fcc1bd028e 0xadc1b347fb82d6 0xe1432747fd857a) (w 0xbe43fe83488fff 0x200e0de82249003 0x1ffe1a488010ffd 0x1c92400c4170985)) (q (w 0x11f40cf4805837a 0x1e7c1294807849e 0x94c20886d48f3f 0x202e23584b49013) (w 0x3de1e780f70765 0x1d021e7c2b50df1 0x28c19a4741880a 0xbf419a480d85fa))) (q (q (w 0x20460e08228901f 0xdaa409c3d50941 0xc3c18342f785ee 0x164e2a58592902b) (w 0x205e12884150da9 0x131426082bb0ed1 0x1da6128841e8577 0xc8240cc2e50645)) (q (w 0xf24221481b85ca 0xd643468326903b 0x13ae2758214903f 0xb9c1a6837f0f79) (w 0x202632d88089043 0x208e14987890a51 0x15d2412c4b90941 0x146c0f248278a7a))))) (q (q (q (q (w 0x20ae18b84869053 0x71a416c1d90945 0x20be0f881f5013e 0x223bcc4cd0ef1) (w 0x19a418c01f00fe 0xa4c1ae483382de 0x20de0a68228906b 0x8a241cc0cf06dd)) (q (w 0x118241dc227039e 0x131218bc317061e 0xb94347483d839e 0x20c1b3468f9036) (w 0x52c151481b86da 0x1fc114856f06de 0x1dd61878774907f 0x1c9a420c29307e1))) (q (q (w 0x1c9a3b0c25b0ec2 0xc823b2c2e50eca 0x1d7a346c35f0d1a 0x14a4006475f8792) (w 0x210e2a1868b0722 0x118a422c167098d 0x88a423c1b908ee 0xba424c2270102)) (q (w 0xe0c1b5484b8256 0x1f7e3ef84a08707 0x1fce27487f3033d 0x20c61988831066d) (w 0x902197c32f02f1 0x213e0b1884d839e 0xcda428c1ef0451 0x1f40044853902a)))) (q (q (q (w 0x11840e881c290ab 0x102c259485788ce 0x216e17d831890b3 0x3c4221818f0319) (w 0xbe4233485d85a6 0x11840e8846690bf 0x70c233486185f2 0x1eda431c2f910c2)) (q (w 0xaf421148658292 0x219e36282108847 0xeda361c6c307dd 0x97c129486984aa) (w 0x47c0e381f290d7 0x21b63eb811301d6 0x3d607e80f50d75 0x128207ec1af08b1))) (q (q (w 0x1af422c486f8676 0x5d2439c1af10e3 0x6bc0ef41758cd2 0xa1413e833690eb) (w 0x1bac0e9820490ef 0x12f43f74879894a 0xcd400e81d48fdf 0xaf420041d58672)) (q (w 0x5ea43dc29906da 0xcec157486790ce 0x32403f80e4855f 0xc14188836c90fb) (w 0x2b2440c74310ff 0x392441c003000e 0x29442a48858ee2 0x842443c1f503e2))))))) (q (q (q (q (q (q (w 0x69612181a5045e 0x3fa117c41b098d 0x1aea000c00109fe 0x115a025c04b009a) (w 0x11cc386404d873a 0x100410d81c281ff 0x130426182b5039e 0x86c200441b8822)) (q (w 0xd8626084c306c2 0xdb227fc4bf0d95 0xfdc27f84c5043a 0x128c324836107ea) (w 0x94c1a482850b3e 0x118c23080850836 0x130a1b0c31708e6 0x73407784130472))) (q (q (w 0xd8425286eb0c92 0x11cc2318461010a 0xfd612d82c886c3 0x5ea1fbc2d30885) (w 0xdfc1b6441b8a12 0x142634285d089ff 0x13fa333c0fb0ccd 0x1b8c2e142998532)) (q (w 0x1a1626a843c89ff 0x118c375814f0949 0x181412d82ca829f 0x1b8e06782268d97) (w 0x1402370c6e109a1 0x8a209fc13f09be 0x10bc08a4501819e 0x14bc1634115831a)))) (q (q (q (w 0x222e06582269113 0x22361b18311060d 0xa4c37b8535058d 0x1954374488f85a6) (w 0x195626784cd0526 0x223e26784cd111d 0x18f623187630c79 0x7da448c0650011)) (q (w 0x18c44848938102 0x11641bb878c9123 0x15b406785f50bda 0x177a3c6c0bb099e) (w 0x43c2e1867f048a 0x19fc2ef48958216 0x14242e8810d0486 0x18d42ef410d912a))) (q (q (w 0x17bc12d85ea912b 0x22660e98222912f 0xb6c44dc4670be9 0x227e3148554913b) (w 0xa8a450c3110605 0x1212451c36f0ade 0xfc07246e58dca 0x1fee3fd84c0914b)) (q (w 0x229e11481470ead 0x63244cc1cd1131 0x120a454c125023e 0xd3410544838dca) (w 0x7dc085826a8dcb 0xce419a827b0102 0x22ae05480090106 0x7dc45583c30995))))) (q (q (q (q (w 0x2404183390102 0x42c03343c38152 0x132a456c1d51157 0x118a457c0a9021a) (w 0x22ce0eb88b18a22 0x1a5c1c548b58dca 0x22cc10548b78e42 0x9e443b8307116e)) (q (w 0xcdc135824d049e 0x42c18c811f000e 0x33405481e9115e 0x22d418348b38786) (w 0x1c18c88b3061e 0x47c05483c3019a 0x22be0f488af0216 0x1b9438f88770941))) (q (q (w 0xc6422e88b38416 0x2254454842f0852 0x22bc0fb87d7039a 0xf0c003803d0086) (w 0x62c0fb403d8152 0x18c00481d5010a 0x10bc01e863b0152 0x15542b383b4807b)) (q (w 0xf601e88948787 0x82c08481cd03ed 0x10b40a948af912a 0x47c44a8065031a) (w 0x22d600180e9024a 0xf445a80a9115d 0xcd424e8460916f 0x22e417c80d49173)))) (q (q (q (w 0x1943eb80e50a22 0x1445b88950212 0xf6054803d0006 0x177c121c2430ba1) (w 0x22ee2178318916f 0x22da45ec2930589 0x74c11048b7807a 0x8864548205039a)) (q (w 0x22fe379802310a5 0x392043c0870669 0x228a460c0a700ca 0x33c460800905f6) (w 0x392461c14b0292 0x230400480a10312 0x1e4a462c8b70292 0x17cc14982d3080a))) (q (q (w 0x133c26685ed0bf2 0x1e463c885548f27 0xb12463c35904aa 0xd7c16985550ca2) (w 0x232e08481f69193 0x23262f982931191 0x17b421482db04aa 0x17c41a68335066e)) (q (w 0x133c33e88cb040e 0x2ec461814b0292 0x22dc462821f01be 0x19f6143884a8297) (w 0x882425c337004a 0x88606580630c76 0x224445488990409 0xc1a462c8b70296)))))) (q (q (q (q (q (w 0x98419a83e10e6e 0x1b94105842f0852 0x22a406781bd1096 0x230446581091132) (w 0x2314054800900ca 0x1cde45b814b0442 0x1fa2462c0e1044d 0x81a456c005115a)) (q (w 0x88419a88ad069a 0x22dc06380e50296 0x8a2103c7370142 0x1cdc0638207010a) (w 0xcda0a5c8b70296 0x31c0048023069a 0x2264114820b0196 0x2a445b811f03d2))) (q (q (w 0xe62103c14b0a12 0xcdc00e826b0ece 0x93c128830f0622 0x3943f4856d060e) (w 0x2a40fb88b7043a 0x1b52110c14b0a12 0xe04215836d00e6 0x1ce10580e90482)) (q (w 0xcdc11c83bd09d1 0x1cc101834d01de 0x7dc10e81cd0ada 0x9f42cb40738a12) (w 0x3bc19b823909d2 0x7342b68203069a 0x14722cbc50903ee 0x1b541618737856e)))) (q (q (q (w 0x3a4120838106da 0x15b403985970416 0x14240fb821d039a 0x874072822105de) (w 0x142445b80a903ee 0x15ac16540738296 0x17cc149819505a6 0x100c2f685f10b86)) (q (w 0x3a421582410daa 0xd341c986e5084e 0x1043a1826b068e 0x95413d801d0012) (w 0x15c03983350672 0x133c266821d01ca 0x73445b87e90ada 0x52c28480a903ee))) (q (q (w 0x22dc10388c500e7 0x1e3422384a68443 0x13141cc85f905b2 0xca412883130bea) (w 0x68c16d888d060e 0x2413081f7019e 0x2a42b687e90196 0x166c24942c38a12)) (q (w 0x17dc2fc846b06ee 0x129e26685ed0bea 0x16842f985830a4d 0x11ac20184930896) (w 0x17bc2fb85f9094e 0x1314092812d0bea 0xe5c1c986e50ce2 0xb0c19a87390676))))) (q (q (q (q (w 0x24425826104ca 0x88431d80cb019e 0x1fa42b681f9099a 0x2a40fb81cd116e) (w 0x81c039814b0a12 0xfc00e800880e7 0x2437981f6840f 0x81c31d80cb043e)) (q (w 0x21a110c0a90672 0x2a411080c70376 0x88635b80ee810f 0x47c28481bb114e) (w 0x21c05480c70fd2 0x22dc0a5850900e6 0x54414c851c8587 0xc1c0e686e501d2))) (q (q (w 0x6c187856d03ee 0xfc1038009066e 0x1cc04380a901ca 0xb0c45b814b0a12) (w 0x5441fe8462840f 0x129e10580ed03ae 0x1cec07781470745 0xc3c18384a70402)) (q (w 0x43c08f8023066e 0x33c10f800903ee 0x21c16182070196 0x22dc28480a900e6) (w 0x21543a840738296 0x133c3c482ca810f 0x81e21383a28297 0x133c3c542c3884a)))) (q (q (q (w 0x149e23984c2894f 0x96c169805d0cdd 0x1e441ae456b899e 0xa3c16e4597899e) (w 0xaf420f428f852a 0xaf611b8222852b 0x208a2cdc4690ef5 0x17ac2f685f505ca)) (q (w 0xa54262466f899e 0xa1439f42958986 0xb1239dc4a3094a 0x112a3a1c3210cda) (w 0xa4c29d476787b2 0x109c1f1453b871e 0x82422d47898896 0x1e3616a83988f17))) (q (q (w 0x9aa3c8c5650761 0x212e18387ad000a 0x1dce26a84050ee5 0x5e2453c13907d9) (w 0x15f41fb48ad8a16 0x8f4076823e916f 0xe7431485bc847b 0x914062877c847f)) (q (w 0x18a61a085dc848b 0x19405281090049 0x117404281c68efb 0x19542f848c583a2) (w 0x10b42f98377046a 0x2ec21485ed0bf2 0x71c07280cd08e6 0x74410688910012))))))))) (q (q (q (q (q (q (q (q (w 0x2040c580e48cab 0x7cc0fa81090caa 0x101411a8778919b 0x17c40c785f905a6) (w 0x10b40c684730be6 0x8340f781c70852 0x27c004814308d2 0xa0439f48cf814a)) (q (w 0xed239fc3990f1a 0x16ac30c88d184b6 0x186639f8371096a 0x11cc23a85f9046a) (w 0x3c41e38469099a 0x19bc2f8473f8bde 0xe042f9842d05a6 0x129418d84870d2a))) (q (q (w 0xa0421483e091a7 0xe641b888d291ab 0x42c2f7873f11aa 0x38c07788cf03e2) (w 0x17ac25284a9119a 0x42c30c85ee8e7f 0x17e40f8823501e2 0x1cfc23f81d10902)) (q (w 0x129423485eb099a 0x1e4a240c4a9078e 0x11cc12d804706de 0x23140e385f1031a) (w 0x17bc04f80e301be 0x7d40f88887085a 0x4043f883db0252 0x12a41e3848101d6)))) (q (q (q (w 0x4a62f5820d094a 0x17d4221839d0c85 0x22c40c7825b05a6 0x10b42f9818d0be2) (w 0x7ac00484290286 0x804077809f014a 0x50e24d83c70406 0x33421683030ab5)) (q (w 0x9f4144877d0012 0x10a43eb83e1049e 0x50c0fb80e50102 0x17bc24d82030bd6) (w 0xec42c6845a8287 0x17c42f6839d05ca 0x17d412d842d1146 0x7dc0d181bf010a))) (q (q (w 0x18c44880e301c2 0x133410685ef0286 0x10bc1e381290bd6 0x120612787448287) (w 0x156e3ef84e90732 0x133c17287850a51 0xacc3e6458d873a 0xe6230cc3950f7a)) (q (w 0x16342f686190c9a 0xb4c2ad84ab08fa 0x10b42f884290be6 0x10bc2f784690bea) (w 0x72a2c6c5eb0942 0x136427181a90116 0x16414886750a66 0x1a2c16482c50f0e))))) (q (q (q (q (w 0x12cc0cc85ab0b62 0x96c16984050ef2 0x10b421485f10be6 0x17e411a84cf099a) (w 0x10bc2f7858d08e6 0x17ac0a184a108d2 0x804077815503f2 0x119a045c1290406)) (q (w 0x133c337882305b6 0x17d20a1c5ed0bd6 0x17e417281a98d12 0x50c2a8837706be) (w 0x17b414985290a6e 0x39416980bb0cc2 0x10a40c585f10be6 0x4242f78511085a))) (q (q (w 0x22c08581ed03d2 0xcf419f85f70252 0x133c19d85eb0682 0x23242f8408b8486) (w 0x17b4094c42d0852 0x2431d80cd0176 0xb6c04281091122 0xcd40f981f504aa)) (q (w 0x22c054803d066e 0x90c267820d0676 0x22e0e881f0807b 0x50e1bf829b06d1) (w 0x72e198827d0e31 0x22520f6c26b066d 0x116a01ec20d007a 0xda617288190b26)))) (q (q (q (w 0x12a2271c67f0c75 0xd7a299c33104fa 0x133c149839d113e 0x89c0a488548b1b) (w 0x95c1e84593844a 0x16c6195877487a3 0x223230cc31b0fdd 0x135437b46438106)) (q (w 0x1bde269880a8cdf 0x2062374c4d50dd1 0x2244284473f871a 0x1dd605588ca8e8b) (w 0x1f0a294c38f0a51 0xe3c393477984fe 0x14ce1a785328e4f 0xf423c9c0050fb1))) (q (q (w 0x135c31543d184b6 0x1bd626986f48c57 0x1d922b0c38f0ac1 0xe343464765871e) (w 0x1f0e1c6881e8d1b 0x20823a1c3910e85 0xe443c747d986a2 0x150626b85408f1f)) (q (w 0x189a3f7c00710c9 0xe343474627871e 0x1d861c887608d1f 0x1e5a405c3911045) (w 0x24409447978722 0x1d8c24484628253 0x1e9600c87a49033 0xeca40fc1090fad)))))) (q (q (q (q (q (w 0x10a444a4821873a 0xa4c3b04823841a 0x39402b88a30bda 0x73c0f948658be2) (w 0x227e0428318911b 0x44a458c081038d 0x7d2464c1c7000a 0x42c39d48cb8032)) (q (w 0x233604184668e77 0x3940f981d11161 0xa4c3b285f49163 0x198411e85ed08e6) (w 0x62c08480e50176 0x10b42f8842f0bde 0x20443285f4847b 0x224403181bf10cb))) (q (q (w 0x2314077815f031a 0x8f40fa81f70406 0x76421785ef085a 0x231408488ba847b) (w 0x17ac03981f303ea 0x2254121803d047a 0x1cec0fa423d841a 0x17b4172858c919f)) (q (w 0x118c05d86610bea 0x62c08481e901ca 0x17c4288824301e2 0x1cc2f5825b085a) (w 0x83444a842f0bde 0x6fc042886491a7 0x634432c89100c6 0x3bc0af88d303ee)))) (q (q (q (w 0x1cc10082030bd6 0x208c01e823d119e 0x10bc2f7842d0486 0x85a11ec20d112a) (w 0xc842a684ed046a 0x71c2fc846105b6 0x2ec04081310c96 0x68c43280e5031a)) (q (w 0x17ac07781f704b6 0x1cc100820311a6 0x90c01e84cf119e 0x10bc2f785111046) (w 0x234e1068895085a 0x8d4266855d042d 0x71c29385f9080a 0x2ec040813102c2))) (q (q (w 0x3bc43280e5031a 0x80410181a30bd6 0xf40fa81f700e6 0x17bc41185f30486) (w 0x225421685f1085e 0x234c234823d041a 0x4240408654838f 0x85e10688950486)) (q (w 0x96c3b2889d0d19 0x85c0f980730bd6 0x2ec33085ed0526 0x71c0c5810901ca) (w 0x1444121803d11a6 0x10b42f8842f0bde 0xb120e3c20d112a 0x85e12d84cf05a6))))) (q (q (q (q (w 0xc14326874108c5 0xdbc1b683710622 0x129211ec4cd0bda 0xdb40f588c50726) (w 0xa4c2f6823d06de 0x19cc06f8217051a 0xc942a485450ca2 0x2a404f85eb04b6)) (q (w 0x17bc2f881c70126 0x2254217842d0a22 0xf410684cf0be6 0x1caa0e3c8230486) (w 0x160c2b383b107ce 0xdbc16d83210a92 0xf2401e84cf099a 0xa3421785ef04b6))) (q (q (w 0x10b42f882930bda 0x22ba11ec20d112a 0x4240528887116a 0x157606680c90012) (w 0x90c14985ed047a 0x225421685f10bee 0x1574121423d841a 0x85a2aec20d112a)) (q (w 0x11a431085990d16 0x1a342fa82db08c2 0x2ec2ae85ed0eca 0x96c28885f7007a) (w 0x83444a842f0bde 0x194410b4621847a 0x133c04983250a92 0x10bc2f7825b007a)))) (q (q (q (w 0x7da32ac20d112a 0x1954072818b10ca 0x90c01e823d0c42 0x225421785ef085a) (w 0xe4c260423d841a 0x100c20283370bf2 0xb4c094843d04aa 0xa4c1af85550b06)) (q (w 0x157416d88c50bda 0x42407288bb0176 0x2a40f981f50316 0xf2411e85eb00e6) (w 0x10bc21685ef0be2 0x225412184cf099a 0x17cc11ec5f7041a 0x1cb20e3c1c71046))) (q (q (w 0xc4438a43e787ce 0x130a2aec24f04a2 0xf042314621890a 0x1cae1e984a28e2b) (w 0x1d0644381090011 0x12c2411c23b0989 0x19cc190830b0612 0x15f42bf85431086)) (q (w 0x17c42fc866f080a 0x10b4226852704b6 0x2408480a50fae 0xf410684cf099a) (w 0x58c169818f0486 0xc2631a81c702ce 0x1ba4258c42d0be1 0x3342f6823506ee))))))) (q (q (q (q (q (q (w 0x19522bfc57f0ce6 0x17ac0728049051a 0x1c9c2fa484380e6 0x15fc2f685f90a4e) (w 0x15f42a18843019a 0x59c0b28163007a 0x224421785ef0612 0x804077863502ba)) (q (w 0x17ac0e381250486 0x149c376457f80e6 0x60421687d70be2 0x59c0b18635041a) (w 0x494121820101de 0x63c169857f0882 0x210a2bfc4cd038e 0x17bc184857f01be))) (q (q (w 0x17ac31a8891085e 0x3bc0b2815d00e6 0x71c09282430402 0x60444980e48613) (w 0xc240c1c09f0306 0x18d40e382430bee 0x17e423988ce8613 0x17d4192866f0126)) (q (w 0x1a2c17285470afa 0x96c29487430a72 0x63c121803d099e 0xb4c2198635038e) (w 0x231439d403d8526 0x7cc0fa81090632 0x18d4121820d0152 0xf425844cf8866)))) (q (q (q (w 0x18d41d484cf0bd6 0x10bc2f7403d8bda 0xf631a803d099f 0x5fc330809f01c9) (w 0x1d020bfc8870012 0x1520bfc17f000a 0x1241b68165057e 0x71c0be8655051a)) (q (w 0x33431d85eb01ca 0x5fc31a80630486 0x71c12185f7007a 0x8f201ec3090c6a) (w 0x181a01ec03d0916 0x1cc0f9405584b6 0x5f621485f282cb 0x89201ec03d0c6a))) (q (q (w 0x1c14112417f80f6 0x7fe0ff858e838f 0x8f620b84831001 0x19ba121c3c907ed) (w 0xf1c1e2430985a6 0x201408e87ce8917 0x6340f482228aff 0x19560d980ee8c6b)) (q (w 0xe8a376c313090d 0x18a42e94705885e 0x18a618d87f28ba7 0x12a39dc3c90921) (w 0x37406d8089011a 0x36e17c84608097 0x37637484db0cdd 0x88a200c7e70801))))) (q (q (q (q (w 0x7c0f944db837a 0x7ca3f3c1bd0f9e 0x7e00f81050caa 0x1be2241c4830985) (w 0x9ee19a833904f6 0x15042d985830611 0x16ce1a0873e8a83 0xa5424187690909)) (q (w 0x1da600d88ca8df3 0x9fe140827f0951 0x1fce0de81b3090d 0x115a06ec2d301b9) (w 0xb943c748018d7a 0x9e01386a88f1f 0x1952354c0a303e5 0x20160f981f5020e))) (q (q (w 0x16b626985ad0ded 0x16ac1ad859b0969 0x166e2df86230aae 0x2ac0fa4843871e) (w 0x3612d800c90cb 0x224e251882b0951 0x2276100820301dd 0x20ac24383130e35)) (q (w 0x22be11b8224890f 0x1e3a399c7330e19 0x1b0c31b48b5873a 0x128a361c03d0272) (w 0x4e436d48bb88e6 0x91c2e746db807a 0xf443a48c5807a 0x22f61c788bc90eb)))) (q (q (q (w 0xb1a088c1110429 0x1342465c1770a16 0xbe40c3417582ea 0x9f4142861091a7) (w 0x18441dd81ca91ab 0x235412983cf0d72 0xbe41b5856f0c3e 0xf426a85bc879f)) (q (w 0x147e01e851e8c3f 0x79a46ac1b908f5 0xb9407e41ad835a 0x1f6e23487da81fb) (w 0x119246bc6130be5 0xff40a848d9837a 0x3b42ce43fd8a22 0x135416987588b3b))) (q (q (w 0x13ae275835c8eb3 0xfb246dc0fb0765 0xf431148dd8d9e 0x101446e861e91bf) (w 0x238605d80e48c3f 0x238e23387630605 0x12de25b83e906b9 0x1f22472c41505cd)) (q (w 0xf436b47c988d2 0x239e23984c48daf 0x1cea26ec23109b9 0x4e437048e989ae) (w 0x2140e146e1807a 0x10ac1d383c491d7 0x21be1e3886e91db 0x130a108c1390421)))))) (q (q (q (q (q (w 0x116a477c1d703a6 0x6dc23d48f1873a 0x15ee2bd840c836f 0x23ce0e781d303e1) (w 0x20ba36cc2930db1 0x4e408848f58202 0x23de02e81768223 0x8a247cc1630481)) (q (w 0x23623a7c2250e9e 0x96c29248fb85b6 0x1f6e3ed845891fb 0x23fe113816b1099) (w 0x12923f9c31b0fe5 0x11cc2cf49018c32 0x71e0e382229207 0x5e2316c3710c59))) (q (q (w 0x7e4254490580ba 0x3ec45683f4920f 0x24260d1851e915b 0x22ba1e9c3d30951) (w 0x1292457c0ef0caa 0x8e43fc490b88fa 0x243e12d872c921b 0x24461d1810f0011)) (q (w 0x1922468c0fb11a1 0x244e2308463010a 0x208248ac2df0a05 0x764231491781f6) (w 0x219e09c886683b3 0x20ba1e8c3d10885 0x8c18c491991e6 0x14c248dc1f50672)))) (q (q (q (w 0x8c436491d862e 0x1aca48fc7110fae 0x16c423046b38c46 0x1aca2d8c47309fa) (w 0xcb433246b38792 0x16d41fb432d8042 0x8c08945b5832a 0x1c94464882e9243)) (q (w 0x35600180d48e4b 0x20be004810f110d 0x19a464c0cd11a5 0x2a40b249238082) (w 0x235e0b788d682cb 0x852109c03d0425 0xf410c4215807a 0x92601e82488433))) (q (q (w 0xfd231bc03d0c6d 0x1f40bf43f58722 0x1cce0d9873282ff 0x1d1a088c03d0221) (w 0x74c4464747870e 0x8f6076823c911b 0x13aa2aec30f0ab9 0x91c33344eb807a)) (q (w 0x1c5e01e87168ccf 0x16122d7c03d0b5d 0xe3c41a4585871e 0x84601e8210871f) (w 0xda23a3c4790e8d 0x91c4564369871a 0x361c8800c871b 0x1f2a1c8c0411101))))) (q (q (q (q (w 0x228c182831104a2 0x33c45f84e28f97 0x214a41ac0a901c2 0x10c23d2c7a5003a) (w 0x204043485382de 0x13b410948ad800e 0x22b600288ac917f 0x18da492c0070721)) (q (w 0xf1c225492780ba 0xda2494c18f059a 0xa84200492b873a 0x1cfc12d85fc925b) (w 0xb4c1fa492f864a 0x24ce0dd80089263 0x1ab61fb86ad08b1 0x1c424880b3091d))) (q (q (w 0x16242c084f10c3a 0x138a059c2d307ee 0x7d43a0810900c6 0x2a40b280730376) (w 0x1cf428e87188b03 0x3ac47a458985f2 0x24d617c836691eb 0x94a361c2930d85)) (q (w 0x155c1c742ed85da 0x13e02782c0926f 0x7d2487c39d121d 0x6ec35449398152) (w 0x1b6e11586da9277 0x15b233dc0a30cf5 0x10c249ec1bd06fa 0x2143eb493f853a)))) (q (q (q (w 0xdf43f4494183ee 0x12f41b6437d8376 0xe8c023870d11c6 0x250e38782250452) (w 0x25161138239115d 0x17c24a1c1bd1285 0x51445749478802 0x1c4a148af928a)) (q (w 0x251649982249287 0x17b24a4c1bb0451 0x18ea2d4c5f10b52 0xbfc233494b80c6) (w 0xc3c0f642ff837e 0x23c20f6c307049e 0x8fc2f848f185ca 0xc924a6c5ef0bea))) (q (q (w 0xc6202ac73f00aa 0x1c4418c41ed83da 0x6fc3888466929f 0x254e15a82a092a3) (w 0x22024aac4250be1 0x1b8c4a28047000e 0x1c14e888092af 0x89c01f863a92b3)) (q (w 0x1cbe042872e92b7 0xa8a0e8c1d11079 0x204466483d8d02 0x25761ce8840919b) (w 0x24524adc95b12ad 0x1fec41142e985d2 0xc12411c4730702 0x33c31d49158aba)))))))) (q (q (q (q (q (q (q (w 0x1408480650fae 0x8c19b495f8156 0x1e9600287a492c3 0x258e12684110e99) (w 0x119a4b2c1490451 0xcda0dfc1bf05fa 0x1b7c3b54967872e 0x1c069888092d3)) (q (w 0xdbe43f836e9103 0xa2a42dc0a310b5 0xa6c1b3402b8056 0xbde06482f690ff) (w 0x25ae12882b70f79 0x25024b6c0410011 0x3941b5818b0fd2 0x1d6a0c5c0c9013e))) (q (q (w 0x1c54479475b819a 0x8940a282410cae 0x10bc0de87530b16 0x1b3238ac0cf0856) (w 0x21fc28a46cd85f6 0x10bc491836c8ea7 0x18ec45581f690ff 0x6f406586769157)) (q (w 0x18a40cf44e389c6 0x147417c873c8c53 0x145233bc3471012 0x203a17ac25105ea) (w 0x3343c1473d8142 0x202643586108f07 0x239a407c1890451 0xcc2435c47310f2)))) (q (q (q (w 0x24431148f384f2 0x25be37785d09247 0xcda15ac2b5053d 0x1db24b8c01d0032) (w 0x17c42fc840509aa 0x1db604885f30bda 0x9aa4b9c8bd0be1 0x2a431d833712e2)) (q (w 0x185e048861692eb 0x244062823509d5 0x232a4bbc29309d7 0x29c42a497980ba) (w 0xf4484859a92f7 0x4e44bb459b8122 0x170c1b885ed0be2 0x242621285f90852))) (q (q (w 0x106a4bec97100cd 0x1c7220dc09101f6 0x244277497f87b6 0x25d406a826a89df) (w 0x35605483370f8e 0x166e11a80c50b35 0x13542f9497586e2 0x242648489751303)) (q (w 0x118246fc09111bd 0xcc41ddc4a10776 0x17b218dc3110636 0x199a484c5f91212) (w 0x2a442b497580ba 0x1d2a42bc73d066a 0xb6c2f68091007a 0x260e1d188570e97))))) (q (q (q (q (w 0x8344c1874b05d9 0x24241c3838906e2 0xfc41d7817a8e97 0x1b3c09c82930596) (w 0x15542f886690ca2 0x17bc2e0805d0ab2 0xebe04885c3007a 0xe8c1d782db10ad)) (q (w 0x8341b88429084e 0x1a6634c85f2841b 0x8363a585ed041a 0x2444b786330ba1) (w 0xb6c30a86a48e97 0x17cc2e885c101f6 0x154404885ef0bee 0xf42dd84e70e26))) (q (q (w 0xb6c2e046158122 0x109430a80a9066a 0x10b42e187130aa2 0x834215803d06e2) (w 0x109434c45c18122 0x8362f6820d0b82 0x53a2e0c0ab0fa5 0x21dc1d1846303d6)) (q (w 0x128427e865b07aa 0x2424106861588e6 0x8141f988ee8fa7 0xfce43b80a906c2) (w 0x11cc37584a10cb6 0x242410687d309fa 0x1f4e1a5865a841b 0x17c2106c909041a)))) (q (q (q (w 0x17e242bc5090c4e 0x225431346918d22 0x109c38c82db0852 0x225634883710bca) (w 0x215c38681bd0e45 0x1c641d182db0852 0x22543488371084e 0x1e52391c20d0f8e)) (q (w 0xe4c3e387230622 0x17c446b87588e47 0x24428485f90be6 0x215e27180088f2b) (w 0x170c3ca880d0fba 0xe4c10685df085e 0xb4c2c347958e46 0x17bc14984050792))) (q (q (w 0x17e42fb85f30be2 0xb6c048869106e2 0x1c8c3ca83a30a62 0xcc41df87188a63) (w 0x14c418886b9068e 0x8342ef45318f8e 0xc4618887488b0f 0x17dc2f982430bdd)) (q (w 0x24428486230afa 0x15b44b0893c8487 0x235c12186238152 0xe4c21685c30d22) (w 0x14c42158587084a 0x17416542438bda 0x14c604885f10526 0x155412a87238ca2)))))) (q (q (q (q (q (w 0x2ec06f835b066e 0xd340a7845d0e9e 0x188c048884705b6 0x177c21485c30bda) (w 0x1ce41d1820d06e2 0x90c3e3834d084e 0xa4c1698978829f 0x24446b85f10be6)) (q (w 0x21c02481310e93 0xefc07180df08ce 0x21e3e88331066a 0x17cc3a4863109dd) (w 0xb6c4c085f10cfe 0x14242fc87d1010e 0x1cf43e885df10ae 0x10bc2e1842f069a))) (q (q (w 0x53c15a820d06e2 0xd3418d838b057e 0x4a2043c5ed0486 0x2ec06f833704aa) (w 0xb6c1a685df0e9e 0x117423b84310e72 0x17b439c834d033e 0x90c3e3820d010e)) (q (w 0x4a62128087829e 0x2442f789750ba1 0x3520a7c98111ae 0x53c2fc40d58c46) (w 0x4a421685c301aa 0x21c215873905fa 0x21e3e38243069a 0x8940dc814101dd)))) (q (q (q (w 0xb6c46340d5844e 0x4a60488335066e 0x53e233871b0c71 0x6f444e810703e1) (w 0x90e4c085f8841b 0x128215fc1490011 0xc6e27e86d107e6 0x14c21c5c0910b75)) (q (w 0x146432885570f56 0x4a404981e50a2e 0x17bc14980fb00ba 0x17b437780910be2) (w 0x142421387d30b86 0x174404383710852 0x17c431385ec877f 0xb6c21785090d32))) (q (q (w 0xe241b887d305da 0xbb604383bf070e 0x119c28d80930f75 0x189c16d84d104f6) (w 0x164a1f9c09106e2 0x1c6c0a7852d0196 0x17c228cc27b08c2 0xe2437785ed07e6)) (q (w 0xefc04383a30d32 0x2d21f9c5d105da 0xcdc0738093011a 0x1ac12a83430496) (w 0x125c0cc8197080e 0xfdc21e82c7058a 0x13cc2c186510c3a 0xd642ac85550aa6))))) (q (q (q (q (w 0xf24169826f05b6 0x17dc2f9865b0a32 0x1a641c483710dde 0xe4c2e880910526) (w 0x17c42f685090bde 0xefc17683a307e6 0xcba035c587010e 0x17cc46b82d300ba)) (q (w 0x17cc07d83c9011b 0x170c34c85ef0bee 0x1ac2158425085a 0x1ac21685090ba2) (w 0x2d604886fc80d7 0x21c035834d0c29 0xd3418d865a832f 0x21c035819708e6))) (q (q (w 0xa4c4448358832f 0x10c26d424b8122 0x170442b40439006 0x21c32d87d3101a) (w 0x212a0cbc1970b0e 0x9be0cb87190622 0xd72176c0910641 0x2441ad43118122)) (q (w 0xc8604883588637 0xc9a192c0910649 0x24419143278122 0xcbe048835e8647) (w 0xb22163c091058d 0x24416242c98122 0xb2e04882ca858b 0x18ca1acc0910de9)))) (q (q (q (w 0x244312435b8122 0xd7e04884d086bb 0x16fa1dfc0910e25 0x2442de43f38122) (w 0x1466048870a89a3 0x1e1a2c3c0910e2d 0x24415545bb8122 0x16f604886ca8557)) (q (w 0x1dca122c0910489 0x24411f45bf8122 0x1856048862a847f 0x16b2311c0911195) (w 0x24428f45ad8122 0x189604887588a3f 0x12da30fc0910c3d 0x24437044b78122))) (q (q (w 0x5d604881748c57 0xe32318c0910ccd 0x2442d7438d8122 0x18ce04886b28b5f) (w 0x24ba2dac0910b69 0x2444a646678122 0x16a604885a88d67 0xb7202ac09100a9)) (q (w 0xb2c167805900b6 0x16612d82930a52 0x112a048c64104dd 0xb543c6826f91ca) (w 0x193c20a825285bb 0x1b462a583248d97 0x1e62370c2c308c1 0x814092844b056e))))))) (q (q (q (q (q (q (w 0x73432482d505ce 0x1a6c176449f893e 0x17442f780fb112e 0x127c25183c70bd6) (w 0x84224fc34d0676 0x15342768649846a 0x225c2f885df05da 0xb2a34dc5eb0bf2)) (q (w 0x1c3434d46ef8ca2 0x109421485c3093e 0x167c0d18085084e 0x1b8416d82c308c6) (w 0xd4c365834d0676 0x13ae1bb84ea893f 0xc9234dc53d0a61 0x133404c80fb0cd6))) (q (q (w 0x33c28785de8cd7 0x14c42f6836d0176 0x15342a484ed0ca2 0x4e427546e18be2) (w 0x1bc42f685df0526 0x26416d85d10ffa 0xadc370832505da 0x1b1410844eb8be2)) (q (w 0x177c0d182350c6e 0x19ac2e8857f0dfe 0x225c275844b031e 0x17bc2f583a30be2) (w 0xb5402e833b0bf2 0x109c21485c305ce 0x12641a986cb069a 0x1e34212849f093a)))) (q (q (q (w 0x8441a883988423 0x8441a884750a56 0x1a6c2b442118bea 0x112a24fc25b11a2) (w 0x127c1e384a9089e 0x1a6c2f6444f8ba2 0x17c432485de893f 0x127c29184eb8bf2)) (q (w 0xc0c47186f10346 0x170c2f6844f12a2 0x11dc2f585ef04b6 0x17d410886b90b3e) (w 0x10a435c82530e52 0x17d421282c3084e 0xe4c10887c70422 0x8442fa80870422))) (q (q (w 0x10941d186b8810f 0x17d404382d50ede 0x1c1c22540878422 0xaa227c0e9024a) (w 0x2a4052802b84da 0x64c27a804a893f 0x8d428781110a46 0x7400a828a8097)) (q (w 0x17c402585de8223 0x2ec067864d0097 0xdc4005811101ca 0x232401544f586ae) (w 0x127c02e84f50012 0x170c227820505fe 0x109416184270852 0xf6425084a908ee))))) (q (q (q (q (w 0x21c320835305ae 0x167a015c2110bea 0x11cc1c383810586 0x12841ec865a810f) (w 0x21e2398087069a 0x8462fa82110056 0x1e341cc82510f39 0x24041cc42ff884a)) (q (w 0x11de00c87a4889f 0x170a27ac1d70409 0x4e4311450f885e 0x22c25245238526) (w 0x19941e2408b8402 0x1aa2295c3d70fe2 0x28c17941b5836a 0x13e20c804e85e7))) (q (q (w 0x52406988510319 0xf8643b83e08833 0x20da324c005129d 0x4e42c346658196) (w 0x16c05f87f68d37 0xaac2d4803305a2 0x19442a888bd0596 0xc9c3e185490a8a)) (q (w 0x96c1ab83e50526 0x1944298824880b7 0x26419f85550cea 0x39405d85a90d1a) (w 0x1ba124c09306ae 0xcec1cc82cd0162 0x151c2d482ed01ae 0x14dc29c84f10aa2)))) (q (q (q (w 0x92402b82cb0a7e 0xd5c1b8837506e6 0x16c12d83e50526 0xb3c19e82488557) (w 0x154c02b854705da 0xaac190814b1016 0x96c1f2829300b6 0x52c03482c480b7)) (q (w 0x254057870101b2 0x13dc3288547064e 0xc6c2ac85550aa6 0x1c2034c33f067a) (w 0xb1402e853f09e2 0x109416685c311ae 0x2c43808399085a 0xcf419d8095012e))) (q (q (w 0x1fd416240af867e 0x36621685c28163 0x1fd4164814b80ba 0x2bc19385490ca2) (w 0x1a2124c33b06e2 0xcf4380828f017e 0x235c35642ab867e 0x10941e384690be6)) (q (w 0xd042fb84a9094a 0x7ac0d184cd0676 0xb94332842d0b86 0x2a42f589590bda) (w 0x2433f870f0bea 0x17ba167c09f014a 0x109421585f30ad6 0x170c05485eb0126)))))) (q (q (q (q (w 0x132a167c2cf085a 0x1f9c41a433d8b4e 0x151c0348726867f 0x13de172831b0aa6) (w 0xfd417682d1051d 0xedc2b4853d0a96 0xaac0de88e30736 0x225c27b85970bea)) (q (w 0xa3e2f785ed0bd6 0x1741478073067d 0x3c4084810d0b86 0x2c06780c70176) (w 0x225c27b42ab8cfe 0x1a3a19fc5eb0bde 0xf12034c2e500d2 0x1fc41d3802f0512))) (q (q (w 0x10bc28442898856 0xcec1a085f70512 0x6cc144820a89ef 0x20bc0fb867d0256) (w 0x13dc25380990ba2 0x4340348255004a 0xf42ef800b067e 0xc07080df0176)) (q (w 0x17ac2fa82e5000a 0x24c42f940698bda 0x1cfc2f642898bde 0x6ec03d8228894f) (w 0x13de172805a80f7 0x16c2584559899e 0x150c19244b185ca 0x12c42f745698b32)))) (q (q (q (w 0x15ae2f685090963 0x20fa2cbc51108cd 0x142403e80c7000e 0x169e01e85df013e) (w 0x15142a882930641 0x17d4217856a8ceb 0x169c28485970a12 0x15ae04f807d00fe)) (q (w 0x133a2cbc5590be1 0x1e9c29b45a780b6 0x10a42f98217080a 0xa4c266846108d2) (w 0x17bc1bb85a705b6 0x17d43828509085e 0x14242f685f10b2e 0xd042b484928b2f))) (q (w 0x11a423985f712de 0x1334217889708c2 0x17e42848093063e 0x169c16d87050b2e) (w 0x124e28485ed0be2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30829600828698431366184966),(6,6937411062853300212682059015684176),(15,6899911046515666509959),(19,6789194545579405680649),(21,1135044011469316210),(30,516155),(33,1094478076094898315),(37,579412158048270424342788161542),(38,13651113095330943262770),(39,72845898136035275971076235),(42,103372086837060417840930838),(44,100949254004974105169387592),(45,3948067152569081413695),(52,73148055830956743903117375),(53,9150679556780054995126),(57,14429921343),(61,842273747041968275),(67,1139547611231822045),(69,1121515066753458342),(70,8855013673311653978150),(72,1035949424827359432),(87,71032508879628396413894679),(88,1504323236316921926),(89,38690090862213657463750670),(90,4722780864068645797914),(106,8965964399368870363290),(108,1925166),(109,1099011914909573335),(110,4612194984015327363120),(115,222104838832168),(122,31131758528153741401669642),(123,13208413748962376736809),(126,111829918476942290041921591),(127,9335174031210079281335),(134,127004801458239),(136,8560262142083443318919),(138,55012618834602977764950150),(139,136903694131305),(144,1040449725516931207),(148,65289927034732198289293326),(157,32340684347767820887670790),(159,17531121683048928624328710),(161,986403780873633931),(165,1925135),(167,73450582442805770187137162),(178,118209782366271),(186,4722645732437975711782),(190,1433712),(191,103366643605651),(193,100617193644179),(195,986406529988247702),(197,8929215044002250088595),(203,133605495619799),(206,16107577518),(207,9187577558973267247304),(208,131953543487656),(210,11585118260682304167978),(212,1139547610090455154),(214,93694038682141518159069203),(218,968375087236817043),(219,1139544311555612853),(223,1094498968694874259),(227,8633923006042299809964),(229,1049465171511795922),(232,139102986346675),(234,1035946125889290383),(236,1094498966950027442),(246,73148498570861897797746822),(255,36573105438660073663922220),(259,16175153379),(260,3449203),(262,75264598429064819509657769),(263,7505387856700126030729720984199195),(264,136905371951218),(265,1414163272303001626),(266,1414163272302936090),(267,12322934004626561253439),(268,1414162721943142426),(272,842274846687953050),(279,1139531665762648237),(286,9335169527061702738093),(287,38689869460746876463071270),(289,16913399937),(290,4722780864068108902447),(292,71027823406633674187882566),(293,3948017612972844777486),(311,76473745654669070766309552),(317,995413729243398294),(319,136903225057464),(324,1504334232372830222),(327,2564882459615618870589313691908130883061792774),(330,9335151511563211866284),(332,129207314784410),(341,6899906534118804652095),(343,118207567044679),(346,128657693294795),(348,1914089222441615402),(349,9335151511563212128465),(350,1139513522210095274),(351,842269349062525062),(353,1974499),(354,183623811153990),(355,183623811153934),(356,183623811121166),(357,183623408467982),(359,1058448729051422783),(362,16174973137),(366,76473745654669070967668912),(371,16711885004),(372,34759827421229969580310534),(374,1540279456911474758),(377,972895731307700371),(378,1094503367077224661),(379,120960977641619),(383,1121528813132144856),(388,1657393389933256752),(392,1558296054712582170),(395,133605831155925),(396,1035946125889290374),(397,1558296054712647706),(400,1558296054712647754),(401,1540279456911474710),(402,1540279456911376406),(403,1540278906820018198),(406,14564253847),(407,1558295504352788506),(414,8486326530506415587471),(415,569517099845789827265366016006),(420,136903762043084),(428,4612231017210124419128),(429,4722645736836559159318),(430,4722911482202137542712),(431,28992077886),(432,9335174031210683580598),(436,34760233285634986286137366),(439,8929210537655118545042),(446,69520134534379144305860742),(449,1139531116342476954),(453,28186771518),(454,31133049948863736691679246),(455,1558304301117038618),(456,599229175598796675348692066443),(471,70730646733406631918977083),(477,75264635376620353927921863),(479,27918336062),(481,1562806252214992934),(487,1094502817254269082),(488,500916914189722930056368819820648800321576),(489,1121528813870317752),(496,8855486620552029077654),(499,886401642303830731208834768966),(505,28723642430),(506,1504258906229702670),(507,1657395039200673840),(510,124806113878154),(512,1090000867967975594),(524,542274261241364605049249054859),(525,38689426536200734379425806),(529,1135039063399309484),(551,9187568538578396356792),(571,1089990971020664967),(573,1139544311555596466),(576,16107872465),(577,9335169527061367193780),(579,9298262528113656627335),(581,1040455772025438313),(585,73450877599700002892603455),(591,574473699432974587808959496343),(595,12618554794363924963350),(600,8486290467069209796671),(603,63145347830456800377835441619514777626),(612,128658296430691),(613,8486326530506415587462),(615,1433702),(616,28455206974),(620,213856219643910),(621,1094478076094898346),(622,1747430194484248616),(623,222652312666118),(624,224851335921670),(625,8966085996559346000006),(626,2974043),(627,3449191),(628,9298280542513307254996),(629,11585690314051038887983),(630,3547451),(631,316950433158366403938015133756),(632,3547409),(633,3547417),(634,134702591033512),(635,4243233078744281964607),(636,218258695880776),(637,136355885244595),(638,1139547611231617208),(639,93698170950976262201860146),(640,120409074057386),(641,3099395317538511470598),(644,12215238719),(645,2744623),(646,15436898479),(647,1892398),(648,1859759),(649,118211594494102),(650,1053963273782313164),(652,35063091961364546388115530),(653,3547447),(654,14564384972),(655,576493741612089370),(657,264946674421225919051377008654),(658,13208332681418425950255),(659,1139547611231781052),(660,12322906983029065572432),(661,616563963369094313988234461318),(662,136355885326525),(663,2842959),(664,1504330924509675567),(665,1121514518809747640),(666,3023183),(669,4722848418062922137614),(670,3514703),(672,37783396492999086157037616),(673,3383639),(675,3449175),(677,3514711),(679,13356005721448725102666),(680,3416411),(683,3514715),(684,6456878398585470378047),(685,9298280542513844256984),(686,16107872467),(688,3948044635120968810538),(690,2941263),(691,3481959),(693,83022993612863),(694,1094477526070509718),(695,120410617782426),(697,134702725243050),(701,37480832969660159670714408),(703,73450729886136926427553966),(704,968376736504209471),(705,3481969),(706,4722776351122364284942),(707,576493191252230170),(708,8966176092193809948872),(709,1094477526070542490),(710,2332742054721546701964535277076506),(711,3099395317540793450536),(713,6936818041062713122950),(717,8965694149300797005883),(718,16644513965),(719,9003105606939157643476),(724,1558374128561045530),(726,4612231017210392854588),(727,576493741612023834),(728,76473745663672971553079447),(729,12618117945200271351830),(730,576522881690222639),(731,102261762416683),(732,15200693646216236204092),(733,183625354706951),(734,100954161410866409458188302),(735,4612194984016132833342),(736,972895730502393991),(745,1117010367546597430),(776,1094495120471548102),(777,11677868081),(778,4464634545523806371902),(779,23287824446),(780,134706416558269),(781,91269532426297),(782,3449209),(783,4612194984015730008106),(784,76473708765686721662124212),(785,24181246789665060838260750),(786,563012083009437744),(787,4722848418613416312894),(788,623997044361407791259945992392),(789,4722848401019082522671),(790,139104059367485),(791,91277699689437103546294314),(792,4722830383871055749134),(793,38690090848697359949873208),(794,465521978879489530049099808910),(795,11142315338119512449038),(796,1094477525801844870),(797,118209782169742),(798,9298276039463032791218),(799,118211527385238),(800,14832853192),(801,133055739748507),(802,9335169527061367455961),(803,1040450275608158358),(804,8486470648443270512787),(805,139104596893867),(806,14832074842),(807,1139547611231781084),(808,3481935),(809,3449143),(810,842273747646120104),(811,134705007009964),(812,73450324125320197769977990),(813,16980353224),(814,3481903),(815,13872528070710125060152),(816,14698111110),(817,3383607),(818,129205167079563),(819,103371644061172647422779414),(820,3547439),(821,2616685881118736353298705648312334),(822,2810191),(823,13577366650333239574576),(824,1117027414004408500),(825,3416445),(826,1544793502234927186),(827,76473708734152178757460168),(828,120409073827982),(829,986407080079843475),(831,12550627462),(832,96217603424395),(833,102816082477195),(834,13577366650333306880080),(835,18136064257745605194104854),(836,1139547611231699122),(837,3383631),(840,16913465473),(841,9335174032310597918936),(842,1139547611097399480),(843,1139547611231748312),(844,16644964481),(845,4722848400468722704410),(846,139104530301141),(847,8929260079443331440723),(848,133047014580307),(849,133055537406035),(850,13208413754460270542886),(851,7895602824300059607054),(853,36573880323514957748928556),(855,101716906573991),(856,1139539913039519898),(857,73148646198809848877400102),(858,14429642890),(859,102816753819802),(860,133605831188693),(861,1918659564040838266886),(862,3416435),(863,139104597270716),(864,91277847263391892178780174),(865,32644945142686766466457614),(867,120960977617083),(868,113643749955255696299327544),(870,990912328974688403),(871,3481963),(872,1932092624492609558),(873,139104060407989),(874,9335169527061367455956),(875,11585073225236054728730),(876,13355929156955450859567),(877,57125729955436995786694682),(878,3416427),(879,1103514963975757970),(881,120409141239978),(882,977399329055998120),(883,13873054995715153657912),(884,14020088508102268911676),(885,136905573990569),(886,1135041812513841332),(887,233651187531790),(888,1094498968359362743),(889,118211594215559),(891,14020088512500852293692),(892,626472622208523650349258932396),(893,13208386729563971436582),(895,8486331036855090684078),(897,136903627784342),(898,15705333935),(900,120409141239986),(902,1099011914909311159),(904,1035943925054292115),(906,76171292793794485504401591),(908,1035946675981140168),(909,118761685926023),(910,1121523865061089449),(911,9187577558973267239112),(912,136903963369680),(913,1914158490600390703),(914,599232499111769452597506064552),(915,12618090917005437370455),(916,15906570445),(917,1121530463808970936),(918,13208413754460270772294),(919,116010826260627),(920,13577853047339735679056),(921,8966135536155247419546),(922,1121530463808970968),(923,130306692276427),(924,1121522765482574024),(925,113643749955257346237980728),(926,133605160050835),(927,12618090910408166268950),(928,828762948495360138),(929,3247018815225808371782),(930,100065357193279),(931,9335147007963584700620),(932,8855491047725329670186),(933,9150404786065024368662),(934,139104597409992),(935,1135009922515615898),(936,783711007625265286),(937,1053963273782313099),(938,8633918497494601515146),(939,1053958323832209555),(941,120960977576075),(942,990912328303599755),(943,127244165425920274514772024),(944,34760417753075723381850126),(945,133605831123122),(946,34760417753075723381850138),(947,9187564045973885362352),(948,101167351849095),(949,9335151511563212128460),(950,1135039063197958203),(952,12282159242),(954,968374537145409671),(955,1053937981860438159),(956,1089990971021205705),(957,134156727500883),(958,891813343278465159),(959,120960976576539),(960,1121529912576630989),(961,129207382007947),(962,1508769654561849426),(964,74962293209714411527602344),(965,1896078671618916402),(966,132505916866772),(967,284758551638698846532672381015),(968,1508763056686776390),(969,1089998115900416135),(971,34760602292582301121052759),(972,120960977551547),(973,9187564034979104710865),(975,76473745650166570851860680),(976,103366642786331),(977,3039579),(980,114852675792886373922201692),(982,8929206035155875692742),(983,1139544311555875029),(984,1040450275608019079),(985,1089975025887764626),(986,73146911988722182323912850),(987,8929066404872709161106),(988,9335115471767922434203),(990,8929215044004330766538),(991,1090000317138518221),(992,73148646126798443791212718),(993,27808651550416138681237526),(994,8929264583050610270409),(995,138553297944777),(996,1666466566462398514),(997,73148646149317537614151818),(998,73148646153823890047664332),(999,1094477526137757862),(1001,139103053750487),(1002,1139544862318362829),(1003,8929061901822569136274),(1004,1121529362820833482),(1005,111834825621627465345155122),(1007,9298280542513307295960),(1008,9298280542513911234761),(1009,1139547609687875765),(1010,8929070911221921120426),(1011,1094477526137757831),(1012,842273746773524627),(1013,968376736504135827),(1014,1121529912375042229),(1015,8929066404873044705419),(1016,1121523315305275561),(1017,9298262516566905512115),(1020,8966176069101918019757),(1021,139104597278893),(1022,130306826453197),(1023,9335174031209609765079),(1024,1878064824006230066),(1025,1094478076094898330),(1026,8523238036351483216022),(1027,9335174029561080512725),(1028,73450766923757856256327884),(1029,32342566118351713927315536),(1031,842270998598467727),(1032,1094477525197996179),(1033,1121530463137759433),(1034,1089990971155439762),(1035,9335169527061703000269),(1036,9298276039463032750258),(1037,120960977551507),(1038,111225898316026437949849648),(1039,73146875099735434166681735),(1040,13208386729564038815782),(1041,9335174031209609511092),(1042,9335174027911947329752),(1043,2974031),(1044,15975159621799385546774),(1045,1135041812513890484),(1046,1121523863249158325),(1047,1040432681274458250),(1048,972895730300936330),(1049,78624343506991),(1050,73147945028910507017592978),(1052,120410617757883),(1053,102816485294234),(1054,8633995072432229269654),(1056,1630361895557619754),(1057,4929066279031579836464804787617818),(1058,1139531664621707437),(1059,1121529913046163637),(1060,103366643761299),(1061,599232500292505206097327055048),(1062,138551150141612),(1063,138551150141617),(1065,131957100691503),(1066,98416425255046),(1068,114852675792886373519163437),(1069,8486488680434569994374),(1070,911176765691180588936811315239),(1071,1094498968963571890),(1072,1094498968963571893),(1073,73450582456316567458594962),(1074,968375087236694151),(1075,264937908971150434294726705166),(1076,1612398074918617126),(1077,9335174031209676865718),(1078,599232499111764944048062873734),(1079,136905573081177),(1080,1878064824006098994),(1081,15385107038257963032631),(1082,11437499272096421175334),(1083,128107534688406),(1084,1121530462130905270),(1085,8670987648569556943002),(1086,120410684416142),(1087,8523386674378693533830),(1088,8929210537655118815371),(1089,117659959222411),(1090,100615649869962),(1091,101167352037514),(1093,103366643761291),(1094,103916131229846),(1095,37783101309053012204191758),(1096,11745247375),(1097,9298280542513306992820),(1099,15436791879),(1100,102816753819818),(1101,124258908258418),(1102,136901614297260),(1103,8486470646242636619910),(1104,995415378779332754),(1105,1053962723422060682),(1106,94018580168843),(1107,13355929156955920621615),(1108,833262149740863630),(1109,571993284664960029705366487174),(1110,12013912211),(1111,9334894775043940892811),(1112,74055635513298410416554126),(1113,604187283206913101444439933078),(1114,34760565385583354886971479),(1115,1855553422804975664),(1116,75264598406562216347639958),(1117,1139547611231748280),(1118,1504261105521393734),(1119,1950091627960090650),(1120,118209245298823),(1121,986406528444915883),(1122,102266795712559),(1124,1094495120403906699),(1126,133605830647955),(1127,75264635363083714307678358),(1128,13208337187767973240879),(1129,1094495120403939478),(1130,1139544311555645621),(1131,16106528815),(1132,1099011913835569335),(1133,13208337187768711438383),(1134,1914089222441812010),(1135,27717009467),(1136,10067492891),(1137,8966135553199758000274),(1139,1139547611231649980),(1140,13872496542763753201720),(1141,950361788171845811),(1142,1089998668676251814),(1144,111829881547431942942285874),(1145,972895731106586825),(1146,8929061902373466005673),(1147,1360121175547961386),(1148,138551150149809),(1149,1099011912292032595),(1150,13208332681419566800943),(1151,9298226469077651898522),(1153,76473745663672971553325268),(1154,1360121175547961382),(1155,136904768684089),(1157,1139547609419653304),(1158,9335147005211651268781),(1159,108203325485551235583762519),(1160,8634098644228005576842),(1161,9003105606937009922230),(1162,1090003065582018706),(1163,108203104088588605979025455),(1164,8929075414271926919334),(1165,8486470663287348846742),(1166,9298276039463033053394),(1167,599232500034174211926862971030),(1168,1035937327380496551),(1169,27717009470),(1170,73148092724462484783751307),(1171,1360145915297792047),(1172,1085497259615461425),(1173,284758551601751309691830812694),(1174,73148720008353628869181578),(1176,1504264404861640718),(1177,842273747645841542),(1178,1094495670428688586),(1179,1932103070188789786),(1180,118209849516198),(1181,968376736571383955),(1182,73450729886136376067539078),(1183,8855473103705027756171),(1184,8929174493463661822102),(1185,626471110608410154864590667915),(1186,6936818045460759527558),(1187,1090000865753120874),(1188,842273747041992851),(1189,968374536943911051),(1192,8966153571994233585811),(1193,121510666264714),(1194,1974378),(1195,599229175598801197092744413318),(1196,73148683042805687247913099),(1197,599229174639565999459250823302),(1198,13355960682153648021546),(1199,8929210538203599462535),(1201,139104597401805),(1202,842270998598467723),(1203,118211527360662),(1204,5132048865247069985325532231336082),(1205,8929291605748087439565),(1206,111610229284998),(1207,16644489273),(1208,118761685377159),(1209,1504330924509757510),(1211,4612167954171158814762),(1213,118209513709706),(1214,972895728690126986),(1215,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2527822,get4 s2527822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2527822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142424985590be9 0x1cc2249c5f10bda 0x1904326828b080a 0xa341b68393072a) (w 0x15242c18651042e 0x225c2f9832705a6 0xb6c21784290bde 0x2401080171146)) (q (w 0x15ac049831f099a 0xd5c2f880df0a12 0x10b418f88830926 0x250c12040178a12) (w 0x22042f640219006 0x294004831f09ee 0x5c16785f10ad6 0x124e2fa803d0bbe))) (q (q (w 0xdd42d983d1064d 0x151c2be811906e6 0x17e429c868b115e 0xb4c447824b058e) (w 0xb9421385f311ae 0x124c2f685ef0526 0x18c02083910b86 0x24c18f84cd00ae)) (q (w 0xb3c2f8856b0012 0x29433f858b0bea 0xf4601e85df002e 0x1742acc2d3058d) (w 0x16cc2a486510ad3 0xa4c2cbc52b0bee 0x10bc21385c30be6 0xe9c2fa85f10126)))) (q (q (q (w 0x17b411481ef059e 0x2418f858b1102 0x5c052867f0ad6 0x17ba2d3c03d0bbe) (w 0x17b42d3867d89ee 0x15ac004831f1102 0x162c2fa82cf0be2 0x177c00b80a50cfe)) (q (w 0x186428a45a7807a 0xc7c19d86eb0dbe 0x1a3621485c28c33 0xb2c1db85f302e6) (w 0x15243288567042e 0x17b414d8619064a 0x24c18f889709ee 0xa34113856b0012))) (q (q (w 0x17d42f7839d0b4e 0x17c4052867f0b16 0xf42ef8017059e 0x85e222839882e7) (w 0x157418786198982 0xe043a987cd0dbe 0xda42f682410536 0xe740b985f70682)) (q (w 0x24049831f0bde 0x89c16785f10ad6 0x6cc0d1858b0bea 0x5c052867f0452) (w 0x169c074803d0bbe 0xe044b4875282e7 0x9c221468f8482 0x1a2c278857d00e2))))) (q (q (q (q (w 0x17416982c70a7e 0x170c2f9819d11ae 0xa340b9842f084e 0x7bc0f584cd0b4e) (w 0x5c052867f0452 0xb1a013c03d0bbe 0xb4c33781738a6a 0x6762f988d700ba)) (q (w 0xb3c2f88535884e 0x213c0c685c30bf2 0x12414681ef115e 0x8a4013865502d2) (w 0x177c33f83d1044e 0x5c0528009007a 0x5c41db45a78ad6 0x14e436e84e707e2))) (q (q (w 0xe7402e82cb0a6e 0xc7c2d385ef112e 0x162c2fa82cf0be2 0x22bc427818d0b86) (w 0x5a4024828d03de 0x89c11480270caa 0xf42ef867f07a2 0x15ac00b80a50012)) (q (w 0xe8c3998020804f 0x24c08385968043 0xa4c1d381490b86 0x17c418f88810bda) (w 0x17cc01e85df059e 0x113424985ef084e 0x2940048027008e 0x13ba0b8c56b002e)))) (q (q (q (w 0x17e411283770456 0x17cc0b888af0caa 0x17b42f782e5084e 0x133422688810926) (w 0x11c16785f1063e 0x15ac0048027028a 0x177c00b80a50cfe 0x11a447d4171807a)) (q (w 0x17dc1a0865f0646 0x7e444e861d0a8e 0xf0442087cf0ae2 0x13341ab88e30736) (w 0x6f409885f10126 0x5140b885f50042 0x29433f8009004e 0xc7c2b58017059e))) (q (q (w 0x1c521e8c03d0bbe 0xf442f6836d0702 0x5140b885f50042 0x19fc0048027008e) (w 0x15ac00b80a5059e 0x5e18f803d0bbe 0x41c446815f01dd 0x862b6858b1006)) (q (w 0xe44013c42b0f95 0x1adc07781070fd2 0x394010831f100a 0xf42ef8017019e) (w 0xc002802682e3 0xe440044027819e 0x57c11481bb059f 0x5c401383d192ae)))))) (q (q (q (q (q (w 0x33c072831f0042 0x9e00b803d0bbe 0x156a0b8c0cf07a1 0x167422182e7078e) (w 0x24c434581f50afa 0x17cc46b823905a6 0x51c212887b044e 0x6c03287cb0b86)) (q (w 0x13340b88003000a 0x5c0728057063e 0x17bc01e85df019e 0x1b1a0b8c027074a) (w 0x9042128381122a 0x1f2c0b882290366 0xf42ef80cf0006 0x7da1e8c31f000a))) (q (q (w 0x39400d83d10436 0xf42ef80cf002e 0x1afc36f86c687a3 0xffc3cc44938702) (w 0x2ca277c03d0bbe 0x17cc46b85f708d6 0xa2c1e383dd07be 0x13bc1c983950c82)) (q (w 0x89432a84930bf2 0x1f2c2e183d10dc6 0x14032801d002a 0x15c18f84cd0006) (w 0x177c067801701ca 0x560b885f5007a 0xdf2059c20303e5 0x1b541fd82b7107a)))) (q (q (q (w 0x9041c0879905ee 0x8a444680ef0166 0x544ab82cf0376 0x5c072831f02e2) (w 0x9c01e85df019e 0x162c0c2833c802b 0x9c00a81bd0ada 0xf42ef80cf01ca)) (q (w 0x203c2844015802e 0x177c06780e5002a 0x228a013c017007a 0x1d140138085085a) (w 0x5428480e500c6 0xf42ef80cf002e 0x9d428140158bda 0x16cc0378743012e))) (q (q (w 0x2fc1ba83730682 0xc8419780c301ae 0x14e427885510a8e 0xb94163853f0a6e) (w 0x25c2814027802a 0x1cfc1b980c3017e 0x15442a38321065e 0x1be17285370a72)) (q (w 0x1d8405fc4270bdd 0xb4c2f983990676 0x9e00a8027059a 0xb4c061c4250be5) (w 0x35e00a82930be2 0x5c61fa866d0e4d 0x5c413ac42b0bdd 0x17c400a8341059f))))) (q (q (q (q (w 0x9c06b80150526 0x10bc2588014804f 0x9c02e85c301af 0xd5c18f8068804f) (w 0xddc2fc4069802a 0xdce169817085ef 0x17c44aa82490be6 0x17444b833f00b6)) (q (w 0x39405d867f0016 0x5c18f803d0bbe 0x35c2e1801505ca 0x23fc20042498bde) (w 0x19fc0048041007e 0xc9a19fc03d0bbe 0x14e40b88547015e 0x10942f9893105a6))) (q (q (w 0x15c44b805b0be2 0xb9418f85ef0492 0x5cc22140af802a 0xa4c1e385f305a6) (w 0x741e2842711ae 0x5c602b84cd0036 0x17e2124c1070a55 0x19c12488af0a6a)) (q (w 0x5c433f831f0526 0x170c284842b0be2 0x5c601e85df002a 0x17dc057842b074e) (w 0x9e22680d7004e 0x109c32885590be5 0x1742d482930aaa 0x17c401380e50176)))) (q (q (q (w 0x35c2e180af0856 0x541ab801705ca 0xa3c48682f6804f 0x238c005805d0746) (w 0x2ec063867f021a 0x541ab831f01ca 0x177c0de856d01e2 0x82005c017007a)) (q (w 0x15b40de833d021a 0x2c01e85df0a12 0x7cc059820101de 0x5c2e18509037a) (w 0x1ea2005c03d0bbe 0x11cc33985f906ee 0x14a4230853708d2 0x17cc02d82d305b6))) (q (q (w 0x10a42f783a30be2 0x1334005842f085a 0x2e01385f5002a 0x2e402c8277092d) (w 0x150c27986510b32 0x16c192854d0a92 0xd0400a84cd04b6 0x14244b78099099e)) (q (w 0x542010c5f70ba2 0x2264065867f0212 0x167408f820b0d6e 0x177c0de856d03e6) (w 0xf9400b8021007a 0xfe434e85f88043 0x236423183770606 0x75c44c80c70556))))))) (q (q (q (q (q (q (w 0x7cc08f820b0d6e 0xd5c18f81bd0ada 0x5c01e85df002a 0x2bc2168508815f) (w 0x17d400580210be2 0x74c357400b804e 0x200c010c1f302be 0x9e0de856d0b16)) (q (w 0x892057c03d0bbe 0xf42ef82290042 0x17c4417867c8043 0xf42ef8147028a) (w 0x5c05785f5002a 0x7c45289448167 0x177c0dd821b0166 0x5c01081e9007a))) (q (q (w 0x16c25f89468167 0x2407280410482 0x3a408381050bde 0x2bc2fa82e50016) (w 0x177c1138015002e 0x15042f84249807a 0xcfc2fb85f311ae 0x6c22787890b86)) (q (w 0x3941c983951122 0x8e40b185f90f8e 0x89c124865502d6 0x6cc0dd81e90166) (w 0xd5c01e85df0042 0x17d40058371002a 0x17ba010c017015e 0x17c41d384f702e2)))) (q (q (q (w 0x18a2059c5f5002a 0xe4c059842b084a 0x195410582390f8e 0x541ab803d0bbe) (w 0x17c20b8c00b039a 0x9b4169842b0496 0x444225828b0be6 0xe4c25f865b072a)) (q (w 0x494096812b0482 0xdc418f817101d2 0x542fa82e50016 0x17ba088c057039a) (w 0xf141a085f306e6 0x1ddc1fe85f7084a 0x15c0748203025a 0x51c059412b807e))) (q (q (w 0x7409580ef0416 0x444113803f0012 0x17d400a80e51122 0xf42ef87e9015e) (w 0x840fa81f7039a 0x11ac32f4021802e 0x142406b85f48167 0x62440840d78042)) (q (w 0x35c01085090e8a 0x5c072803d0bbe 0x1424155856c8043 0x5c01e85df085a) (w 0x35e010800b06e2 0x15b4471810d0745 0xd5c00b831f037a 0x177c01080c7002a))))) (q (q (q (q (w 0x16200bc0d7007a 0x1554328852905a2 0xdc400a838f00b6 0x17c401080bb0016) (w 0x5c28484cf01ae 0x2c1b88068802b 0xf42ef80210cfe 0x29c4b3400b802a)) (q (w 0x17ac01e85df0cfe 0x1d7c2a940158016 0x10bc21685a90bde 0x10a419d82db0be6) (w 0x17dc4b783370672 0x33c05d84cd0e42 0x2c2f5867f014e 0x142400a803d0bbe))) (q (q (w 0xe4c3218332802b 0x20d40fa4017832e 0x8605380c70fce 0x29c06780170029) (w 0x17ac039867f0042 0x5601e85df0016 0x16342a981dd0f15 0x33c2f680bb0b52)) (q (w 0x17c41ce803d0bbe 0x1cb42b288bc802f 0x1ce42fb817d05a6 0x17d41ce801705b6) (w 0x17bc13082550ba2 0x5421685f104ca 0x1cc33f80210a12 0x33c2f6800b0bd6)))) (q (q (q (w 0x1b9a00bc03d0bbe 0x118419d85f712de 0x16a416d814f0e72 0x14dc29c85510c3a) (w 0x10a42f982d3117a 0x17b406580bb099a 0x17c41308255019e 0x84284842d0746)) (q (w 0x19fc00a826500e6 0x2c2f5803d0bbe 0xe5c0274015802e 0x67409483930a3a) (w 0x10402b85c30526 0x22bc2fc8377100a 0x7d405781ed020e 0x16043b480670152))) (q (q (w 0x5431d80731276 0x177c00585eb0bda 0xcfc2f84017807a 0x7b408388af002e) (w 0x2a405781f502ca 0x24ec2c0876900ce 0x17ac00a863b00e6 0x5e01e85df0016)) (q (w 0x191c42680e91241 0xdb41c98381066e 0x19c020801712b6 0x18ec0fa80af0ed2) (w 0x1cc2c080a902ca 0x177c00585eb002a 0x12a42964017807a 0xa6c1b584610a3a)))))) (q (q (q (q (q (w 0x19641e782f90a22 0x1b8c00186810fde 0x2143a240219186 0x844bd80e5030e) (w 0x1424461822900e6 0x2c2f58015002e 0x17aa010c03d0bbe 0x203a027c00b0d6a)) (q (w 0xf42ef8509002a 0x16600a80e5002e 0x5402c8965009d 0xf42ef80170a12) (w 0x39421781d4809f 0x142400585eb002a 0x3a408a4059802e 0x78a02dc84d109e))) (q (q (w 0x168428d858310ba 0x25bc1e484910b4a 0x11a402d84730bee 0x10bc28885ef08c2) (w 0x10a42c987ef0be6 0x29c071897b0292 0x5426680590126 0xf42ef800b0bd6)) (q (w 0x68c00b85090ba2 0xaec1cc4059809e 0x117421684fd00d6 0x10a42c987ef00b6) (w 0x29c4bd832b0292 0x164042874501ca 0x5c2848021009e 0x2c2f58073002a)))) (q (q (q (w 0x13f2005c03d0bbe 0x2d200ac5b10ffe 0x1f04363401785ca 0x13e21282428043) (w 0xcec1768427112d 0xac1a685eb05ca 0xddc33a86910486 0xb9402785f90be2)) (q (w 0x90c015834d0bd6 0x21f418240598d22 0x90c02e868c80d3 0x170c05d804a80d7) (w 0xb6c04b836b0d8e 0xbb41928429095a 0x14e436e854707d6 0x17c414682cb0a6e))) (q (q (w 0x225c1ce806b0fb2 0xcec015844d0bde 0x13c2f8834d0bd6 0x1642f686410bf2) (w 0x109c121869106a6 0x5e42e1404b8486 0xb943c288bc809f 0xe6423485ed059a)) (q (w 0x11343ef84a105fe 0xe742f5825b0096 0x10942f884270bde 0x16634882430056) (w 0xdc4320878f0bd9 0x1641e384470732 0x1f842f785f1073a 0x11342f58427084a))))) (q (q (q (q (w 0x12c34882430056 0x1e343cd839880b3 0x1ae21387190122 0x72412e80f5027d) (w 0x83c01b815700ea 0x115422d83b10766 0x139c197884107d6 0x14e42a886dd0d7a)) (q (w 0x1ce149839d0a6e 0xac22687e100d5 0x90c348804b00b2 0x12e1a986988057) (w 0x1661d8843507d5 0xac2f689030d41 0xb0c18b40af8bd6 0x35e04c85d0816b))) (q (q (w 0x19142018797017d 0x2d42fa85f10676 0x14542f683470bd6 0xc54128830f084a) (w 0x85205ac3510056 0x1f32086c15b02ae 0xdc419041118702 0x151420185510c8a)) (q (w 0xa4c393879705ca 0x17bc2f581110bda 0x17c419d802b0a3a 0x4ae1c48816822b) (w 0x4ac21284270229 0x4562fa80b50056 0xe744aa414f85ce 0x151435e84550bde)))) (q (q (q (w 0x2640fa85d682b7 0x24c39380ef023a 0x17ac172815b00aa 0xe74400854480ab) (w 0x15bc2fd85ff0cce 0x7d43e0821d0126 0x68c077811d1232 0x1eca0adc1630dfe)) (q (w 0x19ac2ea4165915a 0x8411d417180ba 0x63c2e181710043 0xb740b1805502b6) (w 0x1f54234849d0932 0xe2436984c70852 0x53c0158427082a 0x2d42fa8115069a))) (q (q (w 0xd342f5825b0676 0x842fe415b822a 0xb740b1805502b6 0x10a42348499093a) (w 0x10543ea86d3098e 0xac0a784270712 0xd342fa80b50676 0x17da010c425022a)) (q (w 0x198c2cc8055892a 0x1304234833b09fe 0x17444b784cd0056 0x456010844d0422) (w 0x8a401d80470581 0xb6c19780bb0eaa 0x155c08a81a308ce 0xa4c1d18253078e)))))))) (q (q (q (q (q (q (q (w 0x8ec091812d0f9e 0xf8c07480b50852 0x17c436982850752 0x131c1cb844d0422) (w 0x15201dc02b0042 0x1f3c4b7803b0b46 0x11a4369833b0476 0x3a41e384c70982)) (q (w 0xea41f18123025a 0x842268211050a 0x87411d403b8056 0xec2f6885f079e) (w 0x131c36980b506aa 0xf8c07483a30056 0x8422682110752 0x8a201dc0bf050a))) (q (q (w 0x8ec05d8755114a 0x119c42f82db0b52 0x13fc0f281a30126 0x141428385510ca6) (w 0x25bc2e880fb02f2 0x58c02e85ef0586 0x170c01586d3098e 0x112c0c784cd0852)) (q (w 0x8441cb803b084e 0x47449c8021089a 0x131c0b180ef024a 0xec225802b0da6) (w 0x15fc11d4055872e 0x17ac44b866b0ba2 0x63c19d805d00aa 0x10a42e184270bde)))) (q (q (q (w 0x131c0b180ef024a 0x112c01580210da6 0x19aa01dc3970076 0x174419d80bf04b6) (w 0x17da02ac51d0bd6 0x2d6010844d0422 0xa3414987990bd9 0x194431b82cb0bbe)) (q (w 0x4562a685490cd2 0x14542ef86c30bd9 0x45417682db0de2 0xcec21382c3112e) (w 0x14742f584030be2 0xec20a85c300aa 0xed202ac0210056 0x7f4044829701ea))) (q (q (w 0x2e405b82cb091a 0x1b427986510ace 0xc94353854d0a92 0x1b62036c191112e) (w 0x14542f68531104e 0x177c11d84c509f6 0x17c401581f70ada 0x219c11680e68113)) (q (w 0xc40d185df09be 0x41400481f3127a 0x3bc04480f1023e 0x17c401581b712a2) (w 0x25406b84cd0b86 0x6440368093012e 0xb0c2f788970326 0x2d402e8055084e))))) (q (q (q (q (w 0x100c2f8833b0b86 0x105428e85eb082e 0x1134108802b0076 0xe4c21284290042) (w 0xd3438289028043 0xac010869906a2 0x1d0a01dc35707ca 0xd342f5833b112e)) (q (w 0x15614980210d32 0x55c0078075027d 0xcc1b483f1041e 0xe7412d8797076e) (w 0x159c32886050b7a 0xcbc35e85490d9e 0xb9419185450aa2 0x1e5c2f7400f8526))) (q (q (w 0x10bc02a800f0872 0x17d4172816f0676 0x1a641a685eb0076 0x15c470400f8042) (w 0x24c26787610eca 0xcec01d85f5001e 0x8434c834d0bd6 0x95c037400f8526)) (q (w 0x17416982c70e86 0xa4c153833b0be6 0x17ac172800f0b86 0xd440258253069a) (w 0x17ca019c0210d32 0x15d429e85690042 0x240c201839b07d6 0xd3401985f50c9e)))) (q (q (q (w 0x1a641a882530712 0xd5c01580210096 0x3e00785c30526 0x194401282550589) (w 0xbc343852101e2 0x174407481af0dae 0x8ec00482d301ae 0x1b1c06488b10bbe)) (q (w 0x17cc2f580df01c2 0x1ef414d828d0bea 0x8ac260849d0da6 0x25ac263856f0176) (w 0xd441298389069a 0xac010804b0d32 0x1a2019c00f0bda 0xb4c3a1889710fe))) (q (q (w 0xb6c1b28305000a 0xcec3de828d0066 0x94c1c4834d0bd6 0x17b4025869906a2) (w 0x842f9802b001e 0x128c1dc83a28067 0x208c0e881d30d12 0xadc1b68473019e)) (q (w 0x94c1c488e70c9e 0x84025869906a2 0x3c2f680330056 0xb4c167400f87ca) (w 0xcec21685c300ba 0x17b42fa85f30bd6 0xe24208864f0f7e 0xd44129834d0056)))))) (q (q (q (q (q (w 0x3c2f8804b0d32 0x19b4193400f8042 0xce0d785de8043 0x79a01dc4cd1209) (w 0x1df42e880d7035e 0xed421d803b0b86 0x14e4334851b09ce 0x17bc44b80b10a7e)) (q (w 0x9421585eb01e2 0x242ef82a30666 0x33c06680df06ca 0x17cc26680e10192) (w 0x17d413c8283051a 0xacc16c82810d2e 0x1a6400783810732 0x11c454404b8056))) (q (q (w 0x11fc05482a3040a 0x128419b842d1122 0xac00782fb04fe 0x15613c82810566) (w 0x225c06b8021058d 0x1a4215818b00ae 0x1542f587cd060a 0x1a5c1468481059a)) (q (w 0xe6415982d90502 0xdac16d8699001e 0x15601583810096 0xa74002806700d1) (w 0x1a5c24087cd060a 0xe6415982d90502 0x3c01583810d32 0x8a401985d080d3)))) (q (q (q (w 0x11fc0548459038a 0xbec250833708d2 0x4c429b86bd00d2 0x184c02e8623058e) (w 0xdac16d80550b86 0x9e434b85f50096 0xa3415982d90502 0xb342f98699099a)) (q (w 0x3c01583810732 0x11a443985368067 0x247c0cf82c90ba2 0xcdc31f85f504aa) (w 0xb3434c89350f62 0x37c1b382db0732 0x33400487990bbe 0x174019881b06da))) (q (q (w 0x3c01583810b86 0x21ac3f688228097 0x3c01583810d32 0x8ac45f859480ab) (w 0xe740d784c708aa 0x17c42e8872908d2 0x17bc4af8253033e 0x1ec4025863f085a)) (q (w 0x2402a85f50f7a 0x2ec06680df0bbe 0xdb440d879905b6 0xe64240803306ce) (w 0x1a64007802b0702 0x100432889728067 0x8ec109815f0a42 0xac36984c70456))))) (q (q (q (q (w 0x17b42ef80c5035e 0x1eb412a85f5059a 0xcc3bc82530e52 0x12e00783990902) (w 0x24c1de890703c1 0x116416d83350e32 0x14fc29b851b0d7a 0xb240a585f080ab)) (q (w 0x4c447b4069917a 0x10b420085c30c26 0xa4038406d899a 0x184c02e87490276) (w 0x17b42f984cd0b86 0xc1a014c5f10066 0x10bc39c826b000a 0x6c40d3806d0052))) (q (q (w 0x14fc02a866909e2 0x8e4077811900d2 0x1f8c26084c708d2 0x94c12a87290096) (w 0x12042fa87790f5a 0x13341cc82cd10d6 0x17b42f9800f0056 0xa62e886990066)) (q (w 0x17c4149839d00b1 0x19a436e84e700da 0x1a429f85370a72 0x9f416984a10972) (w 0x17d43d685ef04aa 0x196c1c381970f8a 0x17b42f9800f0056 0x9aa025c6990066)))) (q (q (q (w 0x1c04280831156 0x1ca43278307000a 0xcdc31f833504a6 0xe6401480a90902) (w 0x1a64007802b0096 0x1ee40fb40298066 0x74011879301ca 0x9e41348267014a)) (q (w 0x126c11c89188097 0x22c07784c1098e 0xe9c00787f1078a 0xb1a02ac02b0856) (w 0x184c02e803b0a16 0x154078810b0b86 0xb4c21585f10526 0x14a41ce878480ab))) (q (q (w 0x142c034405985ca 0x1ca036c2d300da 0x17c42948059022e 0x3c2f7889700da) (w 0xb942f982d30d32 0x17b401485eb0bea 0x12c02a406d8066 0x1a64007802b0732)) (q (w 0x12e01985ed0be6 0x156125805d0a1d 0x10ac2f8804b06e2 0x17d417285f305a6) (w 0x12e01985ed0bd6 0x15621580550be1 0x152037c7a301f9 0xb942f982d306e2))))))) (q (q (q (q (q (q (w 0x16a202ac0330bda 0x177c2a882290176 0xb1c29181310a6e 0x184c0b2805d0e92) (w 0x1334263842f0b86 0x17c414985f305a6 0xcc2f6802b0856 0x17b42fa805505ca)) (q (w 0x17ac036804b0066 0x10ac20f404b8052 0x19fc112405581d2 0x148c08781e90bbe) (w 0x17c41d3805d078a 0x10bc20985c30c26 0x12ec02a820501de 0x9e413f84a108fe))) (q (q (w 0x13341cc82d907aa 0xcc2f686990056 0x3c39485f305a6 0x196c25c881280ab) (w 0x1a64007802b00aa 0x11541d5843e80ab 0x15f42e186130076 0x1a2c21686690d7a)) (q (w 0x1a42f8853f0a6e 0xb94169846900b2 0x184c21f403b8806 0x17c4345842d0afa) (w 0xe641b8880b00d2 0xec25083c70502 0x201c2f7889704a6 0x12c201872900aa)))) (q (q (q (w 0x3c01585f505ca 0x17ac01985ed0d32 0xee2f982d30052 0x240c034839b0f21) (w 0x17b440385ef112e 0xf1c2f982d30066 0xac34c800f0d2e 0x1e7c394874c8097)) (q (w 0x12c21583d50cb6 0xac01d869708e6 0xa60148699001e 0xb94162852f0641) (w 0x20a429f403b84b6 0x7e42e182c501f6 0x10b412a80930ba2 0x1eb418c863b0a66))) (q (q (w 0x1134183803b0bd6 0xb4c2f68699099a 0xdc414685f3001e 0xac15a83870cb6) (w 0x11402080070006 0xea4014803312a6 0x17d40cb804a80ab 0x9d401983a900aa)) (q (w 0x12e0148033056a 0x151c0728093064d 0x225c05780b10a72 0x10414687790bd6) (w 0xa8421583a5008a 0xa0434b8033053e 0x120401482b304a6 0x1a64007804b0732))))) (q (q (q (q (w 0x3ec37d40298056 0x109c29c85ef09ce 0x170c21289550a62 0x95405485d10852) (w 0x3c2f58331066a 0xce17282db0052 0x1cd4022c1cb0941 0xc4429785308097)) (q (w 0x17c414985c3018a 0x784391851680ab 0x1bc42e8896f01ae 0x119c0d180550bbe) (w 0x10a42e184250746 0x17bc12d8371099a 0x1e340cb85eb084e 0xa4007802b0d3a))) (q (q (w 0xcc10885f506ae 0x23a02ac02905b6 0xc74232807903a2 0x167a02cc38708f2) (w 0xc7c1ab83a90746 0x1643c684b9017e 0x15400785f5081e 0xa416d80330056)) (q (w 0x17ac0cb821680b3 0xcc2fa805500b2 0xce014800f06ae 0xe6415984250a29) (w 0xac2f6838106ce 0xb6c0198055801e 0x11f425040338052 0x1a6425830080b3)))) (q (q (q (w 0xe62036c4270051 0x1c61ec84490cb6 0xa40388825042d 0x1e32038c02b001e) (w 0xa4c28c405980b2 0x844019839d0bda 0x11a41c083710052 0x10942f885ef0056)) (q (w 0xac007802900b2 0xa4213800f0942 0xf64349874c80b3 0x3c015807100b2) (w 0xac401d40598052 0x9ec08c85eb0af6 0x8dc32180df01de 0x72426182290472))) (q (q (w 0x4c409984030346 0x11542b083eb08b6 0xebc2e1839d0bbe 0x12ac21384290bde) (w 0xa4226812b0866 0x8242aa86cf0056 0x17c414983210aa6 0x10941b8803300b2)) (q (w 0x130201dc5ed0052 0xec30c4059888a 0xee015800f0052 0xc4c29487190bd5) (w 0x1e3432882cd05ae 0x11541b885910732 0x17c4149839d0a32 0x11a421384250bde)))))) (q (q (q (q (q (w 0xa400785ed0076 0xc4c02c403b8066 0xe0402a83990f1a 0x3c014803b06ae) (w 0xa4c36d403b8056 0x17b420184c5018a 0xe1c17a869d08f2 0x17c401d85f50056)) (q (w 0xe041d785ec80ab 0x170c02a878d06e2 0xac00780330052 0xa42ef842900da) (w 0x35c12d802080ab 0x17b438685eb0a52 0xb3417a84790f5e 0xa401983990f1a))) (q (q (w 0xec2fa802b001e 0x1b41d185f10bde 0x1d5c181400f80aa 0x1f0c06b86f10852) (w 0x65c14985eb04b6 0xdc41c083870bda 0x17c41d18055001e 0x17d401580290066)) (q (w 0x109403685ef0076 0xb34163400f8052 0x132c04080e48043 0x27c003800500ce) (w 0xae06588ae8053 0xce00280a50fad 0xee22b82090715 0x166a02ac58309a1)))) (q (q (q (w 0x152c193405986ee 0x1b643883be80cf 0x1342038c65109a1 0x74c41640738572) (w 0x128427a84a880eb 0x20636784d080f3 0x101426a89230b71 0x21604281c48113)) (q (w 0xa4c4208453065d 0x3b423f82948117 0x2560fd835c811f 0x2be395882b07a5) (w 0x71a039c29300e5 0x3b421282c303b2 0x1a8c2d440b18372 0x2de39685ee816b))) (q (q (w 0x1b5205cc7d30c89 0xdb417782a3056e 0x175a064c3811146 0x39e2ee84d70d92) (w 0xfca07ac0710a51 0x19da07ec25b0da2 0x234c274410f8696 0xd34048411590ee)) (q (w 0xddc30640918e42 0x20604083f0822f 0x48e332814d0f69 0x161a092c00f077d) (w 0x5cc220412d835e 0x3443ab88a28267 0x53444540d1800e 0x25c417d80088277))))) (q (q (q (q (w 0xe7401d413f866a 0xc1418784a48077 0x129c2f5414b8dda 0x8e4117414f8bea) (w 0x3bc32d879f02af 0x56e47683d707aa 0x110a0abc38902ad 0xa1c016405580aa)) (q (w 0x1342ff402d825e 0xa7c024404d8c06 0x94418a836b01c6 0x2a40dd814b0196) (w 0x3bc3b88145084a 0x7ac0d9889307b6 0x24ac2e34049837a 0x17342e285cb0b92))) (q (q (w 0x3f434f832281c7 0x2c1c585470bd6 0x3c129814301fb 0x5a4113412f8676) (w 0x32c049812f0092 0x2a41ec81bb0296 0xf6c0778771028a 0x7ac0d980af1126)) (q (w 0x111c1cc4049837a 0x224c02484a50fe6 0x1260f581b3037a 0x23b4363800f01f9) (w 0x24c1138657065a 0x23da057c33b0152 0x2c1af80fd8cd2 0x534213895701c6)))) (q (q (q (w 0x63c05781310436 0x128c19d802d0dbe 0x3a41ed897f001e 0x2a406580490056) (w 0x6ec0de81a30852 0xc0f781eb0126 0x2c1f9402d8ee2 0x2be3688049801e)) (q (w 0x53a071c923116d 0xe2c2a582090fb6 0x17ac2f682e50092 0x68c00785f50016) (w 0x2a40f58093037a 0xf5432086c6825f 0x14ac01588930296 0x7ac0d981bb127e))) (q (q (w 0xe9c016800303de 0x2a444080cb12b2 0x50e3b8812f037a 0x50c20c81630d1d) (w 0x255c1c888810536 0x2a4065812f12b2 0xc0d981bb037a 0x5b2016c02d0ee2)) (q (w 0xd44485412f828a 0x52e16982c88287 0xc9208fc11f0441 0xb40fa414f8132) (w 0x1ec0af817e82cb 0x57c1fe86f082bf 0x1ee003807b00fe 0x233428883c11279))))))))) (q (q (q (q (q (q (q (q (w 0x1403d81f7004e 0x23c42f6407b837a 0x17c42f785eb0bea 0x17bc01d85f482bf) (w 0x1e3201dc00f0be2 0x8a20b4c3810a3a 0x1d74023876b09f6 0x34c1c0836b06da)) (q (w 0x5960b281f082e3 0x5ce12782ef0705 0x33c03280a501c9 0x5f6101816482f3) (w 0x11cc230417f820a 0x2c621480b0830f 0x205a0c5c2510e8d 0xdfc3ad4191870a))) (q (q (w 0x676002885a8327 0x138a0cfc2470c5d 0xddc4bb41a78006 0x2ce26980b28363) (w 0x256a0dcc00b0d65 0x1c09141c78196 0xee005803a8247 0x2320e4c00f0e95)) (q (w 0xd3c08a408d8016 0xf14196871c822b 0xf5c083820303ea 0x77626b863283b3) (w 0x106a0dcc00f0371 0x34c49241e1848e 0x43e1a6810e83c7 0x722051c0a30c91)))) (q (q (q (w 0x25c400441c98016 0x8cc42c41ef807e 0x2e439b836c840b 0xbbc0b440b98702) (w 0x1c6038893082d3 0x119a107c4750775 0x193a0e0c2fd0382 0xbb2108c8e702d6)) (q (w 0x7f40ff421384b6 0x12a20ffc343068a 0x54426d421785ce 0x1f9c49e421b8086) (w 0x39e2e980e68443 0x89602e81950719 0x17cc2f7873b0bed 0x8be00789230b32))) (q (q (w 0x17cc2f7881d0bed 0x58c4224241801e 0x91e1ea865b0487 0x1814007818f07ed) (w 0x22d419085550b06 0x196c1ec83c70526 0xb941218371048e 0x31411385e48493)) (q (w 0x9242f8424b8176 0x63c00780e28493 0x196c1ec8601078e 0x38e12183810492) (w 0x68c2b186bd0099 0x130c11183b108d2 0x38c01e85e104b6 0x9242ff85fd073a))))) (q (q (q (q (w 0x91c1e3838102ba 0x58c0b385270486 0xe3c07883c2809b 0x1f9424d80bb02ca) (w 0x17a412d84c3044e 0xf629383c7007a 0x14a2071c00f09a1 0x183c071865105a6)) (q (w 0x182c12183810c06 0x58c0b385270c0e 0x180c3058607007a 0xf640ae80ed009a) (w 0x59c29382470cb6 0x90c1b8838102c6 0xf43d685ea807b 0x149c1c3865b04fa))) (q (q (w 0x90c1c0816302ce 0x1360078244807b 0x38a122c5d50b9e 0xc82123c8d10ace) (w 0x17f434f85e300de 0x1be4628245048e 0x1bc30382470bb5 0x1c942f585c3118a)) (q (w 0x10b449687ad0276 0x126c32d83d504fa 0x1004261828d08d2 0x3a407683c7007a) (w 0xe241c3837102ba 0xe040b181670a4e 0x149c2fa403d8486 0x17b2037c16302ce)))) (q (q (q (w 0x91e12182458702 0xa3414984010495 0xefc2a8831b0642 0xb9400785270016) (w 0x90c1b8815d048e 0x17ac037816302ce 0x7b40c1871080df 0x98403c849f04f6)) (q (w 0x1eb432d827904be 0x3a4293803d00de 0xe241c3816302ce 0x90201ec2430702) (w 0x1882037c5f305a6 0x58c1218387007a 0xe040cb80ed02ce 0x1bbc26840798486))) (q (q (w 0x58e14982c682bb 0x196a0c1c4050d09 0x11cc375424187aa 0x3c30b80b48487) (w 0x91e09c85ae816b 0x9262f981dd0bdd 0xa4c26886cf07d5 0x92e00785ed0be2)) (q (w 0xa0c00481e90049 0x38416c827f04f2 0x3a401582e70732 0x89c424841702ae) (w 0x131c0b08223005a 0x105c24040e18472 0xe642428239098e 0x3b43fd80e10ce2)))))) (q (q (q (q (q (w 0x51c09d892c81c3 0xe0411c81570826 0xf4097425181c2 0x8e40ab803905ce) (w 0x60424e81648073 0xe4029816d007a 0x130c2188141044e 0x8e40ab80ed0906)) (q (w 0x224431a403984a2 0x88c0168431119e 0x16743a0412f9092 0xac424812f0862) (w 0xe425c816702c2 0x3a411c80e104a2 0x4be28e87c48073 0xb9400b87a100d9))) (q (q (w 0x3c1b882390016 0x5e2f580e108d2 0x7a4131815b0b39 0x2124015882f0012) (w 0x3b400b864b0446 0x94401c823901d2 0x19342fa80e10cb6 0x196a00bc0e10956)) (q (w 0x55c01c8017025e 0x1d9a00bc0e10702 0xf41c3865b05aa 0x5c11e841705ce) (w 0x5e11c815701c2 0x24293859d0fcd 0x136c021807b02c2 0xc2200bc239002e)))) (q (q (q (w 0x78201cc5f311ae 0x6b201ec13700be 0xac41f540438136 0x74c077405f8552) (w 0x26e47384fd0486 0x8ea070c9130949 0x6dc10888e701fe 0x4be09c819e81ff)) (q (w 0x17e4326810f0731 0x14f4165410f86ae 0x1d4400387b6826f 0x3941ab844d08ee) (w 0x8a4217889e82b7 0x11dc0ad889102c3 0x56e0728357089a 0x56c01f81890ea1))) (q (q (w 0x3941ab844d08ee 0x47e0a3811e82b7 0x243f581850ea1 0x11340ad8477007e) (w 0x16120adc0e506ae 0x4a440a833904aa 0x3c2f6829306ee 0x372094c5f10016)) (q (w 0x8ac21385f311ae 0x4a43cc81c706e2 0x3a445781130bf2 0x17c4054802700ae) (w 0x170c00d80090082 0x37631d89491122 0x71c11482451099 0x2a401383570f32))))) (q (q (q (q (w 0x44e31d80410036 0x4a408388af0bf1 0x2406e811303da 0x2a4013801b1292) (w 0x14ea06ec63b00ae 0x7b421385f305a6 0x2a400785ed08ee 0x4a600585f100ae)) (q (w 0x32405c878d02e1 0x8e432a82030702 0x2132064c5f902e6 0x19020b3c4ab01d2) (w 0xdc42d685f7022a 0xbbc00480410f32 0x59c372833512e2 0x1b8c11580c90956))) (q (q (w 0x7dc0fa81b30252 0x18ec00580dd0fd2 0x32605480270bea 0x1b94200897112d9) (w 0x19540a3822702d6 0xcec09f40dd8366 0x7dc0b3813b06b2 0x80c2fb800b03f2)) (q (w 0x43a08ac0a903ea 0x1ac40b982530c7e 0x17d406e81150bf2 0x1fa40fa81f7004e) (w 0x7b206ec63b0152 0x1fa406e84770856 0x37605480270c76 0x7b4200816b1009)))) (q (q (q (w 0x6ec0f480090082 0x17b40ad8229044e 0x6c05480270bea 0x1002087c63b01ba) (w 0x104089813b02d6 0x2a4013863b007e 0x8a2087c10f01ba 0x2449d81bb023e)) (q (w 0x18ec06e801b021e 0x7bc372876881bb 0x6ec0d980e90012 0x17b446187550eee) (w 0x374064803f02b6 0x2a431d80270bea 0x3c44b815c8193 0x1c406140dd8016))) (q (q (w 0x30e00585eb001e 0x18c4087c42511ad 0x10ac2f7800f00ae 0x17da089c0650b86) (w 0x2c2128249069a 0x174444381f90676 0x6400183370226 0x30c00d801d0856)) (q (w 0x30e21585ef00ae 0x37204dc2110135 0x44e2f685f10526 0x210401b825d0a05) (w 0x17c13882eb05c2 0x189c1ce838f0596 0x1b3c328829302c6 0xde1f9855709a2))))))) (q (q (q (q (q (q (w 0xc8a02fc2490bed 0x1440f41158a96 0x20c03f8026823f 0x1fe0de86f111c6) (w 0x1c6a075c0eb0341 0x1740b14129923a 0x23cc38c413b85a6 0x94c1078330827f)) (q (w 0x7ec0f241478692 0x53e1a0814e82b7 0x195437c810102f9 0x57614a82230ae6) (w 0xdb2064c67f0191 0x1dec19141638702 0x1241ae854b08d2 0x17aa0b3c00f0682))) (q (q (w 0x7e40f581670152 0x59e2fb80930016 0x5ec00980770001 0x152c33483250646) (w 0x4e434d804906be 0x76c215805d0be2 0x143c1d4800b001e 0x24c2f585df0232)) (q (w 0x2a42f583410062 0x1f3c44381f10346 0x608385f702ce 0xe6c213861f0be5) (w 0x80c1eb88bb0bf2 0x7641d085f10272 0x3a4000820d0bbe 0xd0405740018a1e)))) (q (q (q (w 0xc609d85ec8027 0x7642f985f102e2 0x109c01c85f90056 0x248c2be80490a7a) (w 0xe9c007800b0a1e 0x235c31b40778be2 0x1dc2ef842700ba 0x2c007835f0cd2)) (q (w 0x116a03bc5f10a1e 0x136427c81ab05c6 0x10342bd85770af2 0x440ac811b086e) (w 0x5ec0ba8273006a 0x159c1af86691042 0xab41df86bd09a2 0x16b2008c39d0102))) (q (q (w 0xbc409f4035846a 0x1a5a040c3990f1a 0x17d2074c09b0482 0x217c2fa411986c2) (w 0x4b43bf806c82b3 0xe041b5406d835e 0x59e31e85f4825b 0xb6c1cd84531135)) (q (w 0x5ce16d811482e3 0x4f609e829707e1 0x17d20bac8190be9 0x3842fa417d88c6) (w 0x606169822481c3 0xfca0cfc76d0bbd 0x3c02a41a1801e 0x2de05b85f280ab))))) (q (q (q (q (w 0x17d20d5c2f90be9 0x11942fa41ad88c2 0x6ee31c85f4836f 0x7120e3c45f0be9) (w 0x113418341c5889a 0x76623985f483a7 0xc120f2c00f091d 0x11742fa41e9889a)) (q (w 0x836007844083df 0x12ca107c00f0879 0x3c25a4211801e 0x6f60de85f48447) (w 0x17d2112c44d09d1 0x3c1ad423b8de2 0x9062b685f4847b 0x17d20c5c18b0be9))) (q (q (w 0x11343d642438f02 0x9263d785f4848b 0xd72128c00f1245 0x3c1af4257801e) (w 0x97e007838a84bb 0x17d2131c6b90be9 0x18442fa42678ec6 0x9ae3ff85f484d3)) (q (w 0x237a136c44d0ef1 0x218c2fa4271801e 0x9d6226886c84e7 0x1f5a13bc8610be9) (w 0x211c2fa427b889a 0xa0622687ee84ff 0x17d2141c44d0fbd 0x3c29d42859172)))) (q (q (q (w 0x8fe007823e850f 0x17d206dc0db0be9 0x11ec2fa428b8f9e 0xa562268486851f) (w 0x147a14bc44d0df1 0x210c2fa429b801e 0x1ccc2fa429f801e 0xa8e3fc85f48543)) (q (w 0x17d2153c8d30be9 0x113420042a991aa 0xab600784b68557 0x17d2158c00f0c55) (w 0x3c31842b391ce 0xae600785ae856b 0x16d215dc44d0fc9 0x16242fa42c9801e))) (q (q (w 0xb3e46485f48597 0x78a168c44d11e9 0x11340dc41e3889a 0xb7649e85f48373) (w 0x6420dfc1bf0be9 0x11344a04191889a 0x7b622681ec85c3 0x17d20d3c1a70be9)) (q (w 0x65c2fa42e3919a 0x78600781e0832f 0x232172c2f50be9 0x3542fa408d801e) (w 0xbae48685f481ab 0x17d2176c8090be9 0x1cf42fa42f190d6 0x17d4007805885eb)))))) (q (q (q (q (q (w 0xce226803280b3 0x23b2095c44d0255 0x162c2fa42f7889a 0xbee22687ca85f3) (w 0x1a2088c44d0221 0x240c2fa4069889a 0x61e0c385f485fb 0x17d217fc6970be9)) (q (w 0x21c2fa4015802a 0x4ce0078132810f 0x17d2039c00f00e5 0x113409140b18162) (w 0x3d600780f48247 0xea0afc44d02bd 0x113405c403b889a 0x9e01385f48173))) (q (q (w 0x2052180c44d0f6d 0x1ec2fa4303889a 0x1c6007807080f7 0xdba102c00f0409) (w 0x113405a4305889a 0x86e10d85f4816b 0x252183c00f0d35 0x7042fa4095801e)) (q (w 0x88611085f48383 0x91a01ec00f0079 0x3c01b4247801e 0x51e0a385f4806f) (w 0x17d208fc44d023d 0x1134042409b8136 0x4a609485f4810b 0x17d207fc0ff0be9)))) (q (q (q (w 0x11340ae407f80fe 0x600085f482bb 0x4203bc44d00ed 0x2042fa4011801e) (w 0x3a607485f48103 0x13a007c00f00d9 0x194c12f404f8c26 0xcbc149811680db)) (q (w 0x6842ab85ed0636 0x55c28e41178016 0xc0c08b82a901de 0x40c41886f305b6) (w 0x2ec00280030046 0x2304067842d0a22 0xcbc27283ee8207 0x4c42f885ed0526))) (q (q (w 0x49c160818d0806 0x940ab802f00a2 0xe5c1a583290a3a 0x10b400182a50176) (w 0x8ba012c19705b6 0x1ca426084690016 0xe64130896f05b2 0x65c012833705e2)) (q (w 0x10a4002855d03a6 0x40c46080cf085e 0x17a012c065014e 0x1c0c19d896f0016) (w 0x10bc21480250e36 0x87c0ae4025814e 0x9043ba8017043a 0x10a405388c1004a))))) (q (q (q (q (w 0x22ca012c103085a 0x73410f82951152 0x23040fa82410eea 0x29c081842f0852) (w 0xaea017c02500ca 0x17e0c680eb11f2 0x1472075c55d03a5 0x1c6c1c983970582)) (q (w 0x504028841d01d6 0xa94214800500be 0xbc081842d0006 0x2304067802500ca) (w 0xb6c2ab85a8805f 0x2c09480518342 0x17c028870280bf 0x2ec012800b005e))) (q (q (w 0x33c2168511014e 0x25742f640259182 0x9442d5402f8bde 0xddc49b81a080a3) (w 0x94004405f8016 0x45e06380cb0207 0x284072818902c1 0x40e01281170206)) (q (w 0x89c114806300b5 0x45c081894b0292 0x540e44025804a 0x24c28880ef1152) (w 0x8a40d1883b0502 0x8e44a5868300c6 0x40c0a48227004a 0xab410a4015822e)))) (q (q (q (w 0x960628377046a 0x2202dc4690445 0x2372031c8c10d02 0x972081c0e3073a) (w 0x6c42f841178cd2 0x17440d7803a824f 0x17c448b85d082bb 0x6bc18341618bde)) (q (w 0x6c61e382f6831b 0x6da0e4c2930265 0x236c2f741f58346 0x31606285ec842b) (w 0x44a070c33b01c1 0xbdc2f7411380ba 0xf1c027814b075a 0x68402a86690a7a))) (q (q (w 0x10cc46b800b04ba 0x15c12082d30b86 0x224400d801d0032 0x71c24580548033) (w 0x2c06788a30eaa 0xb4c00d801d0006 0x174415a85ef0186 0x170c21988d700ae)) (q (w 0xa1c2f6421f9122 0x2c06185f1043e 0x152061c2d300ae 0xad42f780c30362) (w 0x7402b800b0ba2 0x170c21988d70036 0x6600c82d31122 0x1dc10684030555)))))))) (q (q (q (q (q (q (w 0x1c412885ef0afa 0x2c06482f90bd6 0x17c202ac2d30cfe 0xb1c1f480778856) (w 0x15f429e8177041a 0x97412881a10cd2 0x170c21988d70016 0x30e02b889105a6)) (q (w 0x174406182b50bdd 0x10401f88d700aa 0x22442e180190012 0xa9a00cc0570866) (w 0x9cc0ac82e300fa 0x15623481f48083 0x17e203ec0cb0501 0x14437440c3846a))) (q (q (w 0x6c619d81e480a3 0x682055c0ab023d 0x30c2ef406780ce 0x4e00985f68187) (w 0x65a08fc1d10385 0x3f412e41a183a6 0x136411684dc81fb 0x6bc06080bd0562)) (q (w 0x2f607980f9031a 0x592079c09902b5 0x7e0768201003e 0x76404d87d50691) (w 0x12e41cc40f9832e 0x134316824682b7 0x1cc2018357018a 0x13614981390016)))) (q (q (q (w 0xf9402681270bf1 0x46c35d404d8272 0x46e0bf80ee80e7 0x94a05ac0b50bd5) (w 0x7c08d412785de 0x2be12d80ae8237 0x5f20bfc18b05f9 0x1b20e1c1a308d2)) (q (w 0x2c12e406d8016 0x7d6005825083a7 0x83607786550579 0x18da10fc00b0479) (w 0x2c2e18609022e 0x6a4147820a822f 0x2c07d80f2845b 0x5de005817681e7))) (q (q (w 0x77a0bdc00b02f5 0x2c0f341df8016 0x8be005835883cf 0x97a11ac00b04ad) (w 0x2c09242398016 0x38e00580e2824b 0x8fa11ec00b0b7d 0x2c30a423f8016)) (q (w 0x946005829e848f 0x772129c00b0c49 0x2c16441dd8016 0x226005808884af) (w 0x1c207ac00b01e9 0x2c12540718016 0x25600580948497 0xda021c00b0085))))) (q (q (q (q (w 0x2c00840378016 0x3e005800e8023 0x3f2027c00b009d 0x2c01a40fd8016) (w 0x19e0058066806b 0x40a028c00b00a1 0x2c36041038016 0x2e00580b484bb)) (q (w 0x15611a8055043d 0x10205ac1a11141 0xabc35241a18382 0x71c09041c183ba) (w 0x114408a41218746 0x26404a821f0092 0x15740f4409583f6 0x4560b381f08133))) (q (q (w 0x79a0e3c5b70be1 0x4dc02441e98126 0x22c10c413784b6 0x5d616181748117) (w 0x6de0eb81cd036d 0x73619b83030671 0x17e20ebc04d0be1 0x7c62ef85f7006a)) (q (w 0x18320ebc1d70bd9 0xdc423484bd0446 0x93c17641fb8456 0x170a0a3c349028e) (w 0x68c0b841418282 0x5c607d88fd03ce 0x156024817300a9 0x5ce1cf84e10abd)))) (q (q (q (w 0xe0432680c30ded 0x5f210cc35706e2 0x11a41f6821f8736 0x81609a82050816) (w 0x1cbc07881f90381 0x2ac18c81ed05c2 0x4d420583ec8383 0xe641e381b0826b)) (q (w 0xadc3b541b18896 0x16e1b8805a8447 0x97e0d585130595 0x6d205bc4c9016d) (w 0x80c16841b58402 0x9ce286818684c3 0x6ac0ec826b0095 0x1dac3fe84c08097))) (q (q (w 0x115c22d846905b6 0x6ac121814684d7 0xa1e07d8868828f 0xc12008c0110a49) (w 0x33600380cd053a 0x3ca008c011114d 0x19a147c54d0a36 0x10c0b9809d02e2)) (q (w 0x3ec12d88fd007a 0x139c0e9851b07ca 0x81c020409d8472 0x6a4475818682e7) (w 0x2561a08094840f 0x170a12dc2d301e9 0x4242e141018202 0x19603285c28213)))))) (q (w 0x66a0a8c16f02a1 0x5242e1419b82de 0x42e08585c28293 0x170a0c4c1890b85) (w 0x14442e14185830a 0x53f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040432130579161202),(5,1053962173934362650),(6,6937411062853300212682059015684176),(7,66499000275189672045895722),(8,4036922185888840249218562394648995687376961574),(9,136345280888854),(10,14429937839),(11,139100771770541),(12,102814136262769),(15,1121499123834855559),(16,183632468197390),(18,114860719424487788259270715),(19,842273745968218226),(20,126456119541907),(21,1139513522344231051),(22,1121499123834839191),(23,13356478657134496407594),(24,1504322129893351471),(25,837770147146031219),(26,563016481593065531),(27,4243233078744349106190),(28,1657456612657160239),(29,1053968764427460658),(30,463903200903553035),(32,8338914727845095194738),(33,11437373171306787553299),(34,9187577553474769576146),(36,428),(37,9335174030110098120818),(38,58829979476015),(39,1360182752561119246),(40,563012083009683516),(42,36574212297355938035589142),(44,68727127892027),(45,1711502563407274044),(47,68726658129946),(49,968370137488081042),(50,9597673518),(51,47834259308566),(52,69521278381151396816289907),(53,1121528812863676616),(54,311),(55,1657461018422198320),(56,62129319895054),(57,31736221446968253834412038),(58,136904768463029),(59,1892458),(60,1139529467410391213),(61,102816619323506),(62,842273197621600371),(63,8338910223695779127410),(64,8892366592403075424370),(66,950359589014364275),(67,1139547611097440370),(68,563013732679901244),(69,7343089025934010249439670438281242),(70,131948375040038),(71,9335174029561348718773),(72,1121522765482557640),(74,66528171712567),(76,1080981572474257523),(77,1139547609688113266),(78,71028598223926864126599215),(81,1035946124077547667),(85,7932937721842857205875),(87,56630755123222),(88,132503701987442),(89,13872514559911175839800),(90,995415378645115026),(91,108207716346633456483983430),(92,76473708662093485073186931),(94,4243233054552609906727),(95,1974374),(97,16912957501),(98,14630215707),(100,118210050842758),(102,1058466323317743731),(104,1053962721878720659),(106,6936818041063652671602),(107,12214525975),(108,1925166),(109,1099002568590942322),(110,126458199097358),(112,75264635300034418968510553),(113,424),(115,931005871429888218022766116918),(116,1139547610426310770),(117,1080983771497513075),(121,11437526317885521584175),(122,481941791085092944),(123,13208413748962376736809),(124,9335174030110031011954),(126,3221610538),(127,9335174021863827759218),(128,100616656707630),(129,517973337956999210),(132,100616522227758),(133,127005875298350),(134,1414190210337841178),(135,15770984495),(136,76473192153257771737383027),(137,1053968771273375791),(138,76171477238696330990502002),(139,72544183036792158325964814),(140,9335174026812032729202),(141,1121499123834781831),(143,9335043395481851289746),(144,70730536237639808068935794),(145,8670811987839701573747),(146,416),(147,986406530055766216),(148,76171477238713925323776114),(149,1139547061341495411),(150,139102919475354),(151,91277847448039477437923375),(153,4169450593403546238990),(154,13356005718149585920045),(155,56630687907854),(157,1504264405130108975),(158,1630361895557357579),(159,1035946675981140177),(160,102815948431406),(161,139104932765880),(163,1121523315506864242),(164,102815813951534),(165,183626025713678),(167,1540297598853234743),(168,1053936882281431087),(171,139101979762861),(172,1017933926738837618),(173,1139545411805708496),(174,8634112154473709068347),(175,111834272426527470155358258),(176,108207494967663784778072111),(177,139102919409818),(178,1121499123901980838),(179,9298276030114432434290),(180,9335137989218182783180),(184,886458763679773548573985464342),(185,72846414694414432224067698),(186,9298276038360434098290),(187,1360113478899417102),(188,986391135013691527),(189,1360112928808026126),(190,134155586650226),(191,626472924366164551717917212786),(192,508963388580618287),(193,13577366650333239771216),(194,94019452526638),(195,1139547610090717298),(196,11476787246),(197,1139542662825287794),(198,4243233054552609906714),(200,9335169526510470668403),(201,14698520715),(203,121510666362994),(205,97318323159087),(206,1035948325248360595),(207,1135039063197958330),(208,8338914727844826472562),(210,11585118260682304167978),(211,968376736503914610),(212,1139547610090455154),(213,120410953375858),(214,134155586912370),(216,931003756031091857201868775540),(218,1121514516997644435),(219,115461137539186),(220,1053968764359983142),(221,842271545871089778),(222,102816619585650),(223,1017931725567844466),(224,3992146486540372869494031948657648805828501607),(225,124252666609715),(226,819754100241612915),(227,128655343083563),(228,34156139382768388725407758),(229,1049465171511795922),(230,8043748798918967836787),(232,139102986346675),(233,432),(234,1035946125889290383),(235,128657490665519),(236,139104933027954),(238,544997684231733304),(239,1396146674501828646),(240,463901001343385614),(241,8080637777418975797363),(242,1693419988130267224),(243,1396146124410372118),(244,1396198901304148006),(246,69521278376613707965841523),(247,134704335839346),(248,1135043458022400092),(250,413),(253,14020629006585658056810),(255,544984488280006700),(258,940943844211168035737010921517),(259,76473745587089785239273586),(260,3449203),(262,9334894775044209459368),(263,1657386792527921232),(264,1711436585663037500),(265,1540287703315832914),(266,13208904641871515934767),(267,136904768585912),(268,14020520911945914589299),(269,70729097265501268822294642),(271,134152364900451),(272,69520134538887693346193522),(273,76473561182727483963441355),(274,9298280537014675341427),(278,9335070416529591173234),(279,563016481593032760),(282,66528238829624),(284,420),(285,1017928977057505394),(286,563012083009781840),(287,517972787932479526),(288,842273746773524594),(289,1121516718168580210),(290,8043753311868605218931),(291,544999334170386520),(292,1139534964968824946),(293,128657491066978),(296,53801811172330366824841242),(297,68727060914224),(299,7584153647),(301,508965588677910615),(302,11142315338119445266446),(303,8671005662968737349746),(304,9187316318855106994291),(305,124259646742642),(307,124259109585010),(308,986407080079966322),(309,7505118023555179703296150748282930),(310,981902930294153331),(311,76473745654669070766309552),(312,3383355),(313,9335174024062179860594),(314,569508639874179046496250413171),(315,1017933926738862194),(317,6863013045421294633075),(319,1121520564580032626),(320,6899902034917157068915),(321,9298280537015010918515),(322,75263971167721363864731762),(323,13208765029733311635503),(324,1504334232372830222),(325,842274297670320242),(327,12655011426750351990831),(330,9298262513267900473459),(331,626472622134709627167352127603),(332,129207314784410),(333,32989308665882),(335,1859630),(336,8338770595064497520754),(337,8670816494190054449266),(339,986406526230118514),(341,1062978718233084019),(344,481918149437308975),(345,1139547609687883890),(346,463901001410535438),(348,32989308600346),(351,842269349062525062),(353,1974499),(354,183623811153990),(359,986406525961592946),(362,16174973137),(366,69520134534379144305754226),(368,7785363769252576936051),(370,1053963273782337650),(371,16711885004),(372,34759827421229969580310534),(373,9335110950026084720754),(377,972895731307700371),(378,118761685409906),(380,842273747041992818),(381,70730241085215083955568755),(383,1139547610493419634),(384,6899902032168378056819),(386,8080637785666051260531),(396,1035946125889290374),(401,1540279456911474710),(402,1540279456911376406),(455,1558304301117038618),(496,8855486620552029077654),(499,886401642303830731208834768966),(506,1504258906229702670),(529,1135039063399309484),(612,128658296430691),(627,3449191),(629,11585690314051038887983),(630,3547451),(640,120409074057386),(647,1892398),(650,1053963273782313164),(653,3547447),(654,14564384972),(670,3514703),(677,3514711),(679,13356005721448725102666),(683,3514715),(691,3481959),(705,3481969),(711,3099395317540793450536),(718,16644513965),(724,1558374128561045530),(733,183625354706951),(736,972895730502393991),(781,91269532426297),(797,118209782169742),(800,14832853192),(808,3481935),(813,16980353224),(814,3481903),(816,14698111110),(818,129205167079563),(820,3547439),(828,120409073827982),(829,986407080079843475),(831,12550627462),(833,102816082477195),(838,1974318),(842,1139547611097399480),(853,36573880323514957748928556),(858,14429642890),(863,139104597270716),(870,990912328974688403),(871,3481963),(878,3416427),(885,136905573990569),(897,136903627784342),(900,120409141239986),(909,118761685926023),(911,9187577558973267239112),(912,136903963369680),(918,13208413754460270772294),(934,139104597409992),(935,1135009922515615898),(937,1053963273782313099),(938,8633918497494601515146),(941,120960977576075),(950,1135039063197958203),(952,12282159242),(954,968374537145409671),(961,129207382007947),(966,132505916866772),(972,120960977551547),(995,138553297944777),(996,1666466566462398514),(1002,1139544862318362829),(1012,842273746773524627),(1049,78624343506991),(1052,120410617757883),(1053,102816485294234),(1062,138551150141612),(1065,131957100691503),(1066,98416425255046),(1074,968375087236694151),(1079,136905573081177),(1082,11437499272096421175334),(1084,1121530462130905270),(1086,120410684416142),(1089,117659959222411),(1090,100615649869962),(1099,15436791879),(1101,124258908258418),(1102,136901614297260),(1105,1053962723422060682),(1107,13355929156955920621615),(1108,833262149740863630),(1128,13208337187767973240879),(1131,16106528815),(1140,13872496542763753201720),(1159,108203325485551235583762519),(1160,8634098644228005576842),(1165,8486470663287348846742),(1171,1360145915297792047),(1172,1085497259615461425),(1177,842273747645841542),(1194,1974378),(1201,139104597401805),(1207,16644489273),(1208,118761685377159),(1214,972895728690126986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2527822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x170a13ac16f04e9 0x22a42e142818502 0xaa63ba85c2854b 0x170a156c16f05b9) (w 0x3542e142af8d06 0xaee0b7875481ab 0xa2051c16f0145 0x5bc068402982de)) (q (w 0x5e60bc85c281a3 0x88210dc16f0435 0x5bc4be422182de 0x13e0b7804e857b) (w 0x170a15fc2bf0b85 0x542e1406380c6 0x1f603e85c2802b 0x170a08bc16f022d))) (q (q (w 0x7042e1416f84c2 0x98613985c28383 0xac2055c0ab0b85 0x81611982050346) (w 0x21d40e1c1c303bd 0x146c0fa859911d2 0x3ec1d9839b03a6 0x25bc11c84e70792)) (q (w 0x10940ed85ef0be6 0x53a0efc0d90bbe 0x77c2fb414f912e 0x12943e481ca83bf) (w 0x2742f742338952 0xd34119409d8bbe 0x8cc06b85ea8467 0x3ec43a81e703f2)))) (q (q (q (w 0x74c28d81db0bde 0x177c0d782390412 0x8520f3c1df01b2 0xe6c17382ff078e) (w 0x79c0ec811912c6 0x76c06c823909ce 0xf2c2c7411983be 0x9a41cd828683f3)) (q (w 0x2742f5834d0082 0x8e427381db0bde 0x2760f380d903be 0x2742fc80590bd9) (w 0x16608c81e70bbe 0x74c11a851b0385 0x1662158058813b 0x8241c084c904d5))) (q (q (w 0x177c0d780590472 0x8f40cc81f88233 0x11bc16982530522 0x57409a854f08e2) (w 0x17e42f985f10992 0x46409286dd0bde 0x46602c81db0bbe 0x163a022c34d0089)) (q (w 0x1cb407b846d04b2 0xb6c18580450bee 0x116c2348409080e 0x13240ae824b02be) (w 0x76c2f785f30be2 0x8e410481af09ce 0x143c2ef811900b2 0x1afc234800e808b))))) (q (q (q (q (w 0xac411580c50702 0x1142f88139031a 0x3e2ef81af00b2 0x1140e984ed09d5) (w 0x3c2ef81af00b2 0x81c0e7808e801f 0x3c02c81db0352 0x11428783a2808b)) (q (w 0x23e0ca8926808b 0xbd40be8197023d 0xcec1a085eb0082 0x25bc47481dd08d2) (w 0x17dc28783a30bde 0x166400785f303b6 0x164022805903ea 0x10401285ec808b))) (q (q (w 0x25bc0ee83410bd6 0x177c00783a30bde 0x17dc2fc85f10be6 0x74c27681f50b56) (w 0x1640ed80490aae 0x382012c0450a1e 0x22406b832508d2 0x10406185eb112e)) (q (w 0x76c1d1876d0bf2 0x1142f885f30bbe 0x1242a58025001e 0x17c2007c50f00b2) (w 0x3c2ef85f3011e 0x3e0e9866900b2 0x17c4012c0390bf1 0x3860fa857d008b)))) (q (q (q (w 0xe040c881690a29 0x466346800e81ef 0xe8c2f780fb0139 0x146c05e8874813b) (w 0x5cc0eb40bd83a6 0x17dc2f780f30bd6 0x25bc05e81d30a36 0x1642f8811903b6)) (q (w 0x3a05ec00f0bbe 0x2f605e80f3884e 0xac445381a3043d 0x1314260822b0806) (w 0x12e02580f8823f 0x132409c80fb0021 0x1b7427385f10bde 0x464008c239024a))) (q (q (w 0x3e62ef84ab00b2 0x21c0d481d1040d 0x1640ed83a301f2 0x3c21380bd001e) (w 0xac425788a6801f 0x17c401d84c90022 0x177c0d781250dba 0x1ca008c11900b2)) (q (w 0x10c01e88d100c2 0x76c02082050bd6 0x146c0fa85ab0746 0x49436e823909ce) (w 0x69407d8669025e 0x7842fc81d309da 0x17bc2ef85f10272 0x4408c8059001e)))))) (q (q (q (q (q (w 0x3c02685ec801f 0x16408c85df0be2 0x1984031400f81e6 0x42c0f680a9033a) (w 0x4605580a904f6 0x167410581530549 0x36409082a88077 0x6ac48d8319050a)) (q (w 0x10600785d0807b 0x17c2021c19d0021 0x159c487805981b2 0x17ac2f785f701c6) (w 0x18e020804300c3 0x2a42f781c10bed 0x18c07185670082 0x1742030c5f300c2))) (q (q (w 0x19a031c00f0086 0xa4407282e90126 0x1c42dd82c500ae 0xcc1e5866105a6) (w 0x1324078813d0762 0x17ac44b85f10372 0x38c36785670ca2 0x18c2ef804101b2)) (q (w 0x7ec0b640338bde 0x56c11f818500a6 0x3c431d824d0e42 0x95413c80d900f2) (w 0xb8404180690942 0x1c0c1f08337044a 0x1c0da80ef05e6 0x16ac1a680110152)))) (q (q (q (w 0x162008c16f03ea 0x17ac2f682d301ea 0xcc03080410022 0x85a008c5f30bde) (w 0x90c0ac81cb03d6 0xa7c1a6803d0356 0xf61c080fe8067 0x97c16781b70075)) (q (w 0x6ac054891b03aa 0xb12007c00f0ba2 0x19442b3820f07ce 0x3642f880e30b06) (w 0x17dc44b83c905a6 0x17cc008800f0bde 0x60c437800c801f 0x1441698469061a))) (q (q (w 0x17bc2f885f90112 0xcc2f580d906ae 0x160c14f803d0186 0x1242a580e30ca2) (w 0x4400780410be6 0x23a411881fe801b 0x68c234829b048e 0xb6c1ba889b035a)) (q (w 0x17c406285a9071e 0x17cc2f785f70bda 0x7d42cc83a30bbe 0x3406c80490aae) (w 0x6fc05a400f8022 0x9840c580ff02fe 0x3640cf80d90746 0x3c020800d0022))))) (q (q (q (q (w 0x13c1d6814a801b 0x9ea007c05d04ae 0x28c0e681ed0046 0x3c2f740118152) (w 0x38c32e86510be6 0x3e287800d801a 0x38c32e808f00ed 0x8e2ef800d001e)) (q (w 0x235c02e842b022d 0x3c01185e7001a 0xe041ec8282801b 0xbbc16a878d0122) (w 0x32007c34d001a 0x64428a40238d1a 0x432019c00d084a 0xf3435582e90182))) (q (q (w 0x794108837b03fa 0x30c2358035045e 0xb6c16f80330bf2 0xd040578213012e) (w 0x143c02185ef0bd6 0x152c0e984ed0b32 0x9c42d582190092 0x84a01ac5f70bbe)) (q (w 0x3dc16d85eb0682 0x109c2f784250066 0x2552019c00d0bee 0x2a413d80f104ba) (w 0x66a01dc5df001a 0x1aac225810502aa 0x7f430d8275078e 0x2cc04981e5059a)))) (q (q (q (w 0x225c009834107ea 0x17bc014803b0bd6 0x177c1388599001a 0x38c32881d30cd2) (w 0x109c2fb846b00ba 0xdec1bc82110806 0x17e40f880c308d6 0x152c10c80350066)) (q (w 0x17dc13880490b56 0x4e00680410bbe 0x4400684250225 0x4c02080230023) (w 0x71c04585f08053 0x177c2f680c50856 0x13b436785570052 0x8c0e980e30092))) (q (q (w 0x3c38140138026 0x3e02080130152 0xfd40bb84031251 0x17444b81030762) (w 0x17bc0e384c90be2 0x19440e98669001a 0x3c2f580e30ace 0x44011800d084a)) (q (w 0x3421380410046 0x100c1d588a6801f 0x11a40d8833b03ca 0xb9408f82d50f1a) (w 0x46006800f0702 0x4427581a30229 0x5ec0bb80f1031e 0x17bc02e81c70be2))))))) (q (q (q (q (q (q (w 0x7d42cc82c30bbe 0x17dc07186cf09da 0x1a3421281d30cd2 0x46020800f001a) (w 0x17b42f8804d0d19 0x34009c4250bbe 0x4600684270022 0x2a40d582851235)) (q (w 0xdb402d817c8053 0x2ec14681a30b56 0xae409b82b103ea 0x17e42f781c700ba) (w 0x30c01184250be2 0xb0c01485eb007a 0x44020800d084e 0x3400985df001e))) (q (q (w 0xa0404288a2801b 0x3e006883b0452 0x32008c1b30019 0x5340064013846e) (w 0xa60dd800c8047 0x32019c0d30019 0x32c0064035819e 0xf610e800c8077)) (q (w 0x32020c0c70019 0x8a40064043844e 0x13e0de800c809b 0x32028c1410019) (w 0x51400640538292 0x16633f800c80af 0x3202dc23b0019 0x9fc00640618482)))) (q (q (q (w 0x1c63f4800c80c7 0x32039c28b0019 0xa8c00640778542 0x20e0f1800c80f3) (w 0x32042c2ad0019 0x3540064089855e 0x23e3a7800c8117 0x3204bc2bb0019)) (q (w 0x199400640a385f2 0x2be3cc800c8157 0x32015c02b0019 0x2c400640b381a2) (w 0x2f6091800c8163 0x32060c1570019 0x20e400640c38d9a 0x31e0bc800c818b))) (q (q (w 0x32065c1650019 0x9c006402d805a 0x33e180800c804f 0x32068c7090019) (w 0x5c006407b80f6 0x34e10d800c802f 0x3206ac2210019 0x69c006407f80fe)) (q (w 0x326064800c81e7 0x3207ac2eb0019 0xafc00640f98a02 0x5600a800c81ff) (w 0x3203ec07d0019 0x7c00640198032 0x40e499800c803f 0x32085c11b0019))))) (q (q (q (q (w 0x834006410d8cf2 0x6840948008801b 0xd8c15941158356 0x98c3a94117807a) (w 0x36c0d581150912 0x40406540db84ee 0x80406541018406 0x404028818501de)) (q (w 0xbec0c4887c80a3 0x392007c8a3001e 0x432080c0a500ca 0x45602980510ee2) (w 0xb601680890205 0x31e063811501f2 0x14602980511109 0x1a34260822306d9))) (q (q (w 0xbc2f840f98702 0x2de44b80b6805f 0x40e0d48117030d 0x1a61368069027d) (w 0x4fc03483130e3d 0x912034c34d04da 0x1c84127828304fa 0x1a61a680690122)) (q (w 0x3640ec810301f1 0x540074091853e 0x1762007c07d006a 0x53c2fb407d81ce) (w 0x16644b7807d01cf 0x17ac02481f50a96 0x22a03ec68d002a 0xc8c19d86eb10f2)))) (q (q (q (w 0x7bc032810d0126 0x17ac451802905b6 0x220c0444029802a 0xa40474065802a) (w 0x1f400780630122 0x1242a580650746 0x96c2f6400f81b2 0x3c2f785f10be6)) (q (w 0x1a3400a85eb01b2 0xa605d800a801f 0x5406c800f006a 0x17b402f85f880c7) (w 0x1a340bf805f8be2 0xd403e83a300c6 0x5406c800f0176 0x18e0848008801f))) (q (q (w 0xa5a032c0b70bed 0x1c2008c011007a 0x1dc407f80e5030a 0xf6007810100a6) (w 0x159c01e80650145 0x5400780d901c6 0x14e05281f6807b 0x2ec00a80d90015)) (q (w 0x14c0044065806a 0x1040318065009e 0x1a34007803d0076 0xf4016800e807b) (w 0xf40808051009a 0xe8c03f8029001e 0x5401e80c701b2 0xaaa007c50f001e)))))) (q (q (q (q (q (w 0x108a00ac29d0046 0x8c00a804302d6 0x32a00ac7830066 0x1c7a011c203020e) (w 0xd3400f85c1052a 0x1d4c3ad8126803f 0x841cc40298c82 0x444182830f051a)) (q (w 0x4ac07b812d0702 0xb613281cc8043 0x3c419885501c9 0x71407681508067) (w 0x39201ec097019e 0x3c41980090142 0xcc04b4051817a 0x642f94053801e))) (q (q (w 0x18e05e80088033 0x10a032c0a903d9 0xd4016404382a2 0xbea016c0a70082) (w 0x33a038c0b30106 0x2201fc03d007e 0x2203ec0c30f06 0x14433d8425002a)) (q (w 0xa6428e807d0702 0x1f6419887c802b 0x31401983ff0099 0x334007806300fa) (w 0x20cc0724033802a 0x3340198771009b 0x19200ac00f002a 0x18ec41980070856)))) (q (q (q (w 0x3f2019c00f00a2 0x146098800f021e 0x14f42f5805d0511 0x109421580638092) (w 0x132019c033001e 0xca026c007013e 0x2542fb4015802a 0x235c213802e8067)) (q (w 0x58c09286dd01fa 0x240678131008e 0x582017c00f002a 0x10840c7844b078e) (w 0x4c402b82d701fa 0x33c21381930052 0x3c11c84e7007a 0xddc01b80be8053))) (q (q (w 0x17e402e85f10bda 0x7d42be80450052 0xa6017800f002a 0xa4056803f01c9) (w 0x14a014c00f002a 0x1e00a8029000e 0xf6c08e82d504dd 0x214c06581430d2a)) (q (w 0x8e00780230406 0x4b42f880310be5 0xa6024853d0132 0x14f402e80210225) (w 0x8c01484270092 0xc12010c00f0056 0x17406e8113051a 0x840708023884e))))) (q (q (q (q (w 0x5400380c90012 0x3c003804d001e 0x5601985d0800f 0x33a010c34d12e1) (w 0xf4003800500a2 0x1c0028003001e 0x39421280188053 0x38421381128057)) (q (w 0x8400b802b00e2 0x29407280050216 0x294002802a8043 0x10a015c0070052) (w 0x7dc05c859d109a 0xc15e81cd10ca 0x39400d801d000a 0x8c00c4003814a))) (q (q (w 0x394010802b0006 0x1c0028029014a 0x1e02c8003801e 0x17442f781810be5) (w 0x6e21580198bd6 0x1c0c00d80170215 0x6200dc42501d6 0x66215842500d2)) (q (w 0x64212801f00c5 0x3c21580df0036 0xc00380350082 0x17ac01685ee8033) (w 0x174400a805d056a 0x15f4037401591ae 0x10ac21288d703ea 0x1c6a00cc019001e)))) (q (q (q (w 0x16a416d800b069a 0x2ec02485570012 0x6401a80410076 0xb6c19a401b8006) (w 0x2c2d486b50a3a 0xc01a803b0176 0x16400a812b0017 0x3c00c80490aae)) (q (w 0x7da00ac0030036 0x2a008c0170022 0x4409580490aae 0x1c052800d020a) (w 0xec00a801702a2 0xc00d800f0032 0xd405d801900be 0xa3c07340038006))) (q (q (w 0x403040078bde 0x600980ef020e 0x184042810501dd 0x147419581750182) (w 0x2d416a80810e42 0x2c402d815904ce 0x3c03d84270586 0x7a2005c003009e)) (q (w 0xd40ac82a70346 0x235c02e82b4801b 0x10ac2f78425001e 0x17409940118ba2) (w 0xa4c20282cd11ae 0x65c2f685f90e42 0x17cc429814701d2 0xc1a685f1001e)))))))) (q (q (q (q (q (w 0x3ec036800c8027 0x1ac04085ef0f8e 0x4c02584270586 0x36001800f069a) (w 0x2bc16981c90bd9 0x100c15b88d700ba 0xd4c173865b0e9a 0x17cc2f881d901d2)) (q (w 0x56007800310a6 0x17e40fa857d0071 0x17c400780150033 0x1f54173809a8037) (w 0x7600181d9010e 0x19c28d84e702e1 0x17bc44b81d30472 0x17ac06b801b084e))) (q (q (w 0x17440078011001a 0x1e00385ea801b 0x6e01a81ab0259 0x17b4024853d0275) (w 0x17c4001800f0036 0x17cc2f8800f0032 0x35c1a080548033 0x174400180190bd6)) (q (w 0x4400685f712de 0xe6419d809c8033 0x92400d82d5032e 0xc21383a3001e) (w 0x27419d80808037 0x3c00d80db032e 0x109c1d185f70ba2 0x6421380070006)))) (q (q (q (w 0x344b785f70022 0x352003c00f0ba2 0x3d4215889d0ee2 0xc02780ab001e) (w 0xd43b88026801b 0x8b40b340118006 0x7cc00281051222 0x3cc05480c900c2)) (q (w 0x8ac1284005809e 0x9c03c83770176 0x17e42f680a50216 0x2ac00680110012) (w 0x26001807b009e 0x2e004800b0025 0x23c03a83b900ed 0x36027803501a2))) (q (q (w 0x2941008059011d 0x1fc1e0806100e6 0x3c00a8853001a 0x2c0048003009e) (w 0x1fc01a808e8013 0x2400e82c30162 0x26001804f0016 0x1dc403080f10119)) (q (w 0x17cc21585ef0792 0x13c00784250156 0x2e00485f70006 0x5c429800101a5) (w 0x1c0058003001e 0x7d42be85f1004a 0x600780070016 0xe8c10982db00b5))))) (q (w 0x152c00084270bde 0x142f583410092 0x1c00485f70016 0x6) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h32 h39 h55 h59 h61 h79 h80 h95 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2527822 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1424,(R Z2751 u125 125),Z4129⟩,⟨(R u65 Z449 65),(R u98 Z1837 98),Z3007,(R u65 Z449 65)⟩,⟨Z948,(R Z2111 u97 97),Z3524,Z948⟩,⟨(R u119 Z1162 119),(R u112 Z2358 112),Z3828,(R u119 Z1162 119)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1494 u95 95),(R Z2804 u114 114),(R u65 Z129 65)⟩,⟨(R u79 Z551 79),(R (R Z1900 u97 97) u103 103),(R (R Z3118 u123 123) u128 128),(R u79 Z551 79)⟩,⟨(R u82 Z999 82),(R Z2191 u59 59),Z3594,(R u82 Z999 82)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2525,Z3862,(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1552 u78 78) u96 96),(R Z2883 u55 55),(R u65 Z233 65)⟩,⟨(R u14 Z626 14),Z1955,(R (R Z3224 u125 125) u128 128),(R u14 Z626 14)⟩,⟨Z1051,(R u12 Z2233 12),Z3706,Z1051⟩,⟨Z1280,(R u119 Z2633 119),Z3886,Z1280⟩⟩,⟨⟨(R u39 Z319 39),Z1781,(R (R Z2959 u123 123) u125 125),(R u39 Z319 39)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2070,Z3327,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1109 82),Z2307,Z3784,(R u82 Z1109 82)⟩,⟨(R Z1364 u59 59),(R Z2696 u114 114),Z4055,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1445 u76 76) u96 96),Z2757,Z4158⟩,⟨(R u14 (R u12 Z460 12) 14),(R u98 Z1841 98),(R Z3017 u114 114),(R u14 (R u12 Z460 12) 14)⟩,⟨Z960,(R u34 Z2122 34),Z3540,Z960⟩,⟨(R u119 Z1171 119),(R u112 Z2369 112),Z3832,(R u119 Z1171 119)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2841 119) 127),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u79 Z557 79),(R u34 Z1906 34),(R (R Z3122 u123 123) u128 128),(R u79 Z557 79)⟩,⟨(R u82 Z1009 82),Z2198,Z3613,(R u82 Z1009 82)⟩,⟨Z1241,Z2594,Z3868,Z1241⟩⟩,⟨⟨Z244,(R (R Z1574 u15 15) u32 32),Z2897,Z244⟩,⟨(R u79 Z657 79),(R (R u39 Z1983 39) u55 55),(R Z3229 u128 128),(R u79 Z657 79)⟩,⟨Z1063,Z2252,Z3721,Z1063⟩,⟨(R u18 Z1297 18),Z2652,Z4028,(R u18 Z1297 18)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z1794 u97 97) u103 103),Z2965,(R u8 Z357 8)⟩,⟨(R u82 Z906 82),Z2080,Z3335,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R Z2324 u111 111),Z3791,(R u82 Z1119 82)⟩,⟨Z1369,Z2710,Z4062,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1469 u61 61),Z2787,(R u1 Z101 1)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u39 Z1855 39),(R Z3093 u59 59),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R Z964 u81 81),(R u98 Z2148 98),Z3572,(R Z964 u81 81)⟩,⟨(R u8 Z1185 8),(R u63 (R u39 Z2399 39) 63),Z3839,(R u8 Z1185 8)⟩⟩,⟨⟨Z194,(R u14 Z1508 14),(R u119 (R Z2855 u103 103) 119),Z194⟩,⟨(R u12 Z574 12),(R u34 Z1917 34),(R Z3198 u61 61),(R u12 Z574 12)⟩,⟨Z1023,(R (R Z2217 u111 111) u123 123),Z3639,Z1023⟩,⟨Z1251,(R (R Z2615 u55 55) u59 59),Z3876,Z1251⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u98 Z1739 98),Z2922,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z663,(R u39 (R u8 Z2018 8) 39),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z663⟩,⟨(R Z1072 u81 81),(R u112 Z2261 112),Z3735,(R Z1072 u81 81)⟩,⟨(R u82 Z1323 82),(R Z2671 u50 50),(R (R Z4035 u32 32) u96 96),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R u34 Z1800 34),Z2972,(R (R u8 Z378 8) u16 16)⟩,⟨Z917,Z2093,Z3399,Z917⟩,⟨Z1140,Z2329,Z3805,Z1140⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),(R (R Z4074 u32 32) u96 96),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1473 u61 61),Z2795,(R u65 Z125 65)⟩,⟨(R u12 Z522 12),Z1886,Z3111,(R u12 Z522 12)⟩,⟨Z970,(R u98 Z2158 98),Z3578,Z970⟩,⟨(R u8 Z1201 8),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3858,(R u8 Z1201 8)⟩⟩,⟨⟨(R u65 Z225 65),Z1535,Z2873,(R u65 Z225 65)⟩,⟨(R (R u12 Z590 12) u16 16),(R u98 Z1942 98),Z3220,(R (R u12 Z590 12) u16 16)⟩,⟨Z1038,(R (R Z2222 u111 111) u123 123),Z3683,Z1038⟩,⟨Z1268,(R u119 Z2621 119),Z3882,Z1268⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R u39 Z1752 39),(R (R Z2935 u59 59) u61 61),(R u39 (R u8 Z304 8) 39)⟩,⟨(R (R u14 Z693 14) u16 16),(R (R Z2060 u72 72) u103 103),Z3317,(R (R u14 Z693 14) u16 16)⟩,⟨(R u18 Z1089 18),(R Z2297 u61 61),Z3741,(R u18 Z1089 18)⟩,⟨(R u82 Z1332 82),Z2690,Z4046,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1826 98),Z2997,(R u65 Z440 65)⟩,⟨Z934,Z2102,Z3488,Z934⟩,⟨(R Z1154 u55 55),(R u14 Z2348 14),Z3813,(R Z1154 u55 55)⟩,⟨Z1394,Z2733,(R (R Z4078 u32 32) u96 96),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1429,Z2753,Z4130⟩,⟨(R u65 Z450 65),(R u98 Z1838 98),(R Z3013 u114 114),(R u65 Z450 65)⟩,⟨Z949,(R Z2112 u97 97),Z3536,Z949⟩,⟨(R u119 Z1165 119),Z2361,Z3829,(R u119 Z1165 119)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),(R Z2805 u114 114),(R u65 Z130 65)⟩,⟨Z554,(R (R Z1901 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),Z554⟩,⟨(R u82 Z1000 82),(R Z2193 u59 59),Z3595,(R u82 Z1000 82)⟩,⟨Z1235,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3863,Z1235⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1566 63),(R Z2884 u55 55),(R u65 Z237 65)⟩,⟨(R u14 Z627 14),(R u39 Z1969 39),(R (R Z3225 u125 125) u128 128),(R u14 Z627 14)⟩,⟨Z1052,(R u12 Z2239 12),Z3716,Z1052⟩,⟨(R Z1282 u81 81),(R u119 Z2639 119),(R (R Z4019 u32 32) u96 96),(R Z1282 u81 81)⟩⟩,⟨⟨(R u79 Z340 79),Z1782,(R (R Z2960 u123 123) u125 125),(R u79 Z340 79)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2074,Z3328,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1113 82),Z2309,Z3786,(R u82 Z1113 82)⟩,⟨(R Z1365 u59 59),(R Z2697 u114 114),Z4059,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1446 u76 76) u96 96),Z2762,Z4159⟩,⟨(R u12 Z462 12),Z1850,Z3071,(R u12 Z462 12)⟩,⟨Z961,(R u34 Z2125 34),Z3542,Z961⟩,⟨(R u119 Z1174 119),(R Z2380 u78 78),Z3833,(R u119 Z1174 119)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1500,(R u127 (R u119 Z2843 119) 127),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z558,(R u34 Z1910 34),Z3177,Z558⟩,⟨(R u82 Z1010 82),Z2200,Z3620,(R u82 Z1010 82)⟩,⟨Z1245,Z2598,Z3873,Z1245⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2911 u128 128),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u79 Z658 79),(R (R u39 Z1984 39) u55 55),(R u63 Z3235 63),(R u79 Z658 79)⟩,⟨Z1064,(R u112 Z2254 112),Z3722,Z1064⟩,⟨Z1311,Z2653,Z4029,Z1311⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z1795 u97 97) u103 103),Z2966,(R u8 Z359 8)⟩,⟨(R u82 Z907 82),Z2083,Z3337,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3799,(R u82 Z1120 82)⟩,⟨Z1370,(R (R Z2721 u55 55) u61 61),(R (R Z4068 u32 32) u96 96),Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1470 u61 61),Z2788,(R u1 Z104 1)⟩,⟨Z512,(R u39 Z1866 39),(R Z3094 u59 59),Z512⟩,⟨(R Z966 u81 81),(R u98 Z2151 98),Z3574,(R Z966 u81 81)⟩,⟨(R u8 Z1188 8),(R u112 (R u80 Z2474 80) 112),Z3840,(R u8 Z1188 8)⟩⟩,⟨⟨(R u1 Z205 1),Z1509,Z2859,(R u1 Z205 1)⟩,⟨(R u12 Z585 12),(R u98 Z1932 98),(R Z3199 u61 61),(R u12 Z585 12)⟩,⟨Z1027,(R Z2218 u111 111),Z3641,Z1027⟩,⟨Z1262,(R (R Z2616 u55 55) u59 59),Z3877,Z1262⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2932,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z664,(R u39 (R u8 Z2021 8) 39),(R u63 Z3265 63),Z664⟩,⟨(R Z1074 u81 81),(R u112 Z2266 112),Z3737,(R Z1074 u81 81)⟩,⟨(R u82 Z1325 82),Z2678,Z4039,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1802 34),Z2992,(R u1 Z421 1)⟩,⟨Z922,Z2094,Z3439,Z922⟩,⟨Z1146,(R u14 Z2336 14),Z3806,Z1146⟩,⟨(R (R Z1390 u95 95) u123 123),(R u119 Z2727 119),(R (R Z4075 u32 32) u96 96),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1478,Z2799,(R u65 Z126 65)⟩,⟨Z528,Z1887,Z3112,Z528⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3579,(R u18 Z983 18)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2488,Z3859,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1547 u78 78) u96 96),Z2877,(R u65 Z226 65)⟩,⟨Z618,(R u98 Z1943 98),Z3221,Z618⟩,⟨Z1039,Z2223,Z3684,Z1039⟩,⟨Z1273,Z2623,Z3883,Z1273⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R u39 Z1763 39),(R (R Z2938 u59 59) u61 61),(R u39 (R u8 Z307 8) 39)⟩,⟨(R (R u14 Z694 14) u16 16),Z2064,Z3318,(R (R u14 Z694 14) u16 16)⟩,⟨(R u18 Z1094 18),(R Z2299 u61 61),Z3756,(R u18 Z1094 18)⟩,⟨Z1341,Z2691,Z4047,Z1341⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1827 98),Z2998,(R u65 Z443 65)⟩,⟨Z935,Z2103,Z3495,Z935⟩,⟨(R Z1155 u55 55),(R u14 Z2349 14),Z3817,(R Z1155 u55 55)⟩,⟨(R u12 Z1404 12),Z2736,Z4114,(R u12 Z1404 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1441 u76 76) u96 96),Z2755,Z4154⟩,⟨(R u65 Z452 65),(R u98 Z1839 98),(R Z3015 u114 114),(R u65 Z452 65)⟩,⟨Z951,(R Z2114 u97 97),Z3538,Z951⟩,⟨Z1167,Z2363,Z3830,Z1167⟩⟩,⟨⟨Z139,(R (R Z1496 u95 95) u125 125),(R u127 (R u119 Z2834 119) 127),Z139⟩,⟨(R u79 Z555 79),(R (R Z1904 u97 97) u103 103),(R (R Z3120 u123 123) u128 128),(R u79 Z555 79)⟩,⟨(R u82 Z1007 82),(R Z2195 u59 59),Z3596,(R u82 Z1007 82)⟩,⟨Z1236,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864,Z1236⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1568 63),(R u119 Z2888 119),(R u65 Z238 65)⟩,⟨(R u14 Z628 14),(R (R u39 Z1979 39) u55 55),(R (R Z3226 u125 125) u128 128),(R u14 Z628 14)⟩,⟨Z1057,(R u12 Z2243 12),Z3718,Z1057⟩,⟨(R Z1285 u81 81),(R Z2644 u123 123),Z4023,(R Z1285 u81 81)⟩⟩,⟨⟨(R u79 Z343 79),Z1792,(R (R Z2961 u123 123) u125 125),(R u79 Z343 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2076,Z3331,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2320,Z3787,(R u82 Z1114 82)⟩,⟨(R Z1366 u59 59),Z2700,Z4060,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1447,(R Z2779 u50 50),Z4161⟩,⟨(R u14 (R u12 Z471 12) 14),Z1852,Z3089,(R u14 (R u12 Z471 12) 14)⟩,⟨Z962,(R u34 Z2134 34),Z3543,Z962⟩,⟨(R Z1176 u95 95),(R u63 Z2394 63),Z3835,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u14 Z1506 14),(R u127 (R u119 Z2847 119) 127),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R Z562 u76 76),(R u34 Z1911 34),Z3191,(R Z562 u76 76)⟩,⟨(R u82 Z1011 82),Z2205,Z3632,(R u82 Z1011 82)⟩,⟨Z1247,Z2604,Z3874,Z1247⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u98 Z1735 98),Z2912,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u79 Z659 79),Z2011,(R u63 Z3236 63),(R u79 Z659 79)⟩,⟨Z1069,(R u112 Z2255 112),Z3724,Z1069⟩,⟨(R u82 Z1316 82),Z2655,Z4031,(R u82 Z1316 82)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z1798 u97 97) u103 103),Z2969,(R u8 Z372 8)⟩,⟨(R u82 Z910 82),(R Z2089 u33 33),Z3339,(R u82 Z910 82)⟩,⟨Z1126,(R (R Z2326 u111 111) u125 125),Z3801,Z1126⟩,⟨Z1375,(R (R Z2722 u55 55) u61 61),(R (R Z4069 u32 32) u96 96),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1471 u61 61),Z2793,(R u65 Z115 65)⟩,⟨(R u12 Z516 12),(R u39 Z1867 39),(R Z3095 u59 59),(R u12 Z516 12)⟩,⟨(R Z967 u81 81),(R u98 Z2154 98),Z3575,(R Z967 u81 81)⟩,⟨(R u8 Z1192 8),(R u112 (R u80 Z2476 80) 112),Z3841,(R u8 Z1192 8)⟩⟩,⟨⟨(R u1 Z207 1),(R u14 Z1510 14),Z2870,(R u1 Z207 1)⟩,⟨(R (R u12 Z586 12) u16 16),(R u98 Z1936 98),(R Z3200 u61 61),(R (R u12 Z586 12) u16 16)⟩,⟨Z1032,(R (R Z2219 u111 111) u123 123),Z3680,Z1032⟩,⟨Z1264,(R (R Z2619 u55 55) u59 59),Z3880,Z1264⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1746,(R (R Z2933 u59 59) u61 61),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R Z669 u78 78),(R u112 Z2051 112),(R u63 Z3266 63),(R Z669 u78 78)⟩,⟨Z1076,(R Z2273 u76 76),Z3738,Z1076⟩,⟨(R u82 Z1328 82),Z2681,Z4040,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1803 34),Z2994,(R u1 Z423 1)⟩,⟨Z924,Z2096,Z3456,Z924⟩,⟨(R Z1151 u55 55),(R u14 Z2338 14),Z3808,(R Z1151 u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u119 Z2729 119),(R (R Z4076 u32 32) u96 96),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1479,(R Z2801 u114 114),(R u65 Z127 65)⟩,⟨Z532,Z1898,Z3113,Z532⟩,⟨(R u82 Z997 82),Z2166,Z3589,(R u82 Z997 82)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2499,Z3860,(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1549 u78 78) u96 96),(R Z2880 u55 55),(R u65 Z231 65)⟩,⟨(R u14 Z624 14),(R u98 Z1948 98),Z3222,(R u14 Z624 14)⟩,⟨Z1043,(R u12 Z2227 12),Z3686,Z1043⟩,⟨Z1274,(R u119 Z2626 119),Z3884,Z1274⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R u39 Z1765 39),Z2948,(R u39 (R u8 Z310 8) 39)⟩,⟨(R (R u14 Z695 14) u16 16),Z2065,Z3319,(R (R u14 Z695 14) u16 16)⟩,⟨(R u82 Z1103 82),(R Z2300 u61 61),Z3763,(R u82 Z1103 82)⟩,⟨Z1352,Z2692,Z4048,Z1352⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1828 98),Z3003,(R u65 Z446 65)⟩,⟨Z936,Z2106,Z3496,Z936⟩,⟨(R u119 Z1159 119),(R u112 Z2356 112),Z3826,(R u119 Z1159 119)⟩,⟨(R u12 Z1410 12),(R u119 Z2739 119),Z4127,(R u12 Z1410 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1443 u76 76) u96 96),Z2756,Z4155⟩,⟨Z455,(R u98 Z1840 98),(R Z3016 u114 114),Z455⟩,⟨Z952,(R Z2115 u97 97),Z3539,Z952⟩,⟨(R u119 Z1168 119),(R u112 Z2367 112),Z3831,(R u119 Z1168 119)⟩⟩,⟨⟨Z141,(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2837 119) 127),Z141⟩,⟨(R u79 Z556 79),Z1905,(R Z3121 u123 123),(R u79 Z556 79)⟩,⟨(R u82 Z1008 82),(R Z2196 u59 59),Z3606,(R u82 Z1008 82)⟩,⟨Z1239,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866,Z1239⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1571 63),(R u119 Z2891 119),(R u65 Z239 65)⟩,⟨(R u79 Z656 79),(R (R u39 Z1982 39) u55 55),(R (R Z3227 u125 125) u128 128),(R u79 Z656 79)⟩,⟨Z1058,(R u112 Z2250 112),Z3719,Z1058⟩,⟨(R Z1286 u81 81),Z2647,Z4024,(R Z1286 u81 81)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z1793 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2077,Z3333,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3789,(R u82 Z1115 82)⟩,⟨(R Z1367 u59 59),Z2706,Z4061,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1464,Z2781,Z4162⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u39 Z1854 39),(R Z3092 u59 59),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z963,(R u98 Z2145 98),Z3566,Z963⟩,⟨Z1182,(R u63 (R u39 Z2396 39) 63),Z3837,Z1182⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1507,(R u127 (R u119 Z2850 119) 127),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u12 Z569 12),(R u34 Z1916 34),Z3195,(R u12 Z569 12)⟩,⟨Z1021,Z2211,Z3635,Z1021⟩,⟨Z1248,Z2610,Z3875,Z1248⟩⟩,⟨⟨Z283,(R u98 Z1736 98),Z2921,Z283⟩,⟨(R u79 Z660 79),(R u39 (R u8 Z2015 8) 39),(R u63 Z3246 63),(R u79 Z660 79)⟩,⟨(R Z1070 u81 81),Z2257,Z3733,(R Z1070 u81 81)⟩,⟨(R u82 Z1319 82),Z2656,Z4034,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z1799,Z2971,(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2091,Z3341,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,(R (R Z2328 u111 111) u125 125),Z3803,Z1129⟩,⟨Z1381,(R (R Z2724 u55 55) u61 61),(R (R Z4073 u32 32) u96 96),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1472 u61 61),Z2794,(R u65 Z116 65)⟩,⟨(R u12 Z521 12),(R u39 Z1868 39),(R Z3096 u59 59),(R u12 Z521 12)⟩,⟨(R Z969 u81 81),(R u98 Z2157 98),Z3577,(R Z969 u81 81)⟩,⟨(R u8 Z1198 8),(R u112 (R u80 Z2479 80) 112),Z3854,(R u8 Z1198 8)⟩⟩,⟨⟨(R u1 Z211 1),Z1533,Z2872,(R u1 Z211 1)⟩,⟨(R (R u12 Z587 12) u16 16),(R u98 Z1937 98),(R Z3201 u61 61),(R (R u12 Z587 12) u16 16)⟩,⟨Z1037,(R (R Z2221 u111 111) u123 123),Z3682,Z1037⟩,⟨Z1265,(R (R Z2620 u55 55) u59 59),Z3881,Z1265⟩⟩,⟨⟨Z300,(R u39 Z1751 39),(R (R Z2934 u59 59) u61 61),Z300⟩,⟨(R u14 Z680 14),(R u112 Z2054 112),(R u63 Z3269 63),(R u14 Z680 14)⟩,⟨(R u18 Z1083 18),Z2276,Z3739,(R u18 Z1083 18)⟩,⟨(R u82 Z1329 82),Z2682,Z4044,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1815 34),Z2995,(R u1 Z424 1)⟩,⟨Z926,Z2097,Z3458,Z926⟩,⟨(R Z1153 u55 55),(R u14 Z2339 14),Z3810,(R Z1153 u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u119 Z2730 119),(R (R Z4077 u32 32) u96 96),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1490,(R Z2802 u114 114),(R u65 Z128 65)⟩,⟨(R u79 Z550 79),(R (R Z1899 u97 97) u103 103),Z3117,(R u79 Z550 79)⟩,⟨(R u82 Z998 82),Z2170,Z3591,(R u82 Z998 82)⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3861,(R (R Z1233 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1550 u78 78) u96 96),(R Z2882 u55 55),(R u65 Z232 65)⟩,⟨(R u14 Z625 14),(R u98 Z1949 98),Z3223,(R u14 Z625 14)⟩,⟨(R Z1044 u17 17),(R u12 Z2232 12),Z3688,(R Z1044 u17 17)⟩,⟨Z1277,(R u119 Z2632 119),Z3885,Z1277⟩⟩,⟨⟨(R u39 Z316 39),Z1780,Z2958,(R u39 Z316 39)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2067,Z3325,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1107 82),(R Z2302 u61 61),Z3774,(R u82 Z1107 82)⟩,⟨(R Z1363 u59 59),Z2693,(R (R Z4050 u32 32) u96 96),(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1836 98),Z3004,(R u65 Z447 65)⟩,⟨(R Z941 u17 17),Z2109,Z3500,(R Z941 u17 17)⟩,⟨Z1161,(R u112 Z2357 112),Z3827,Z1161⟩,⟨(R u12 Z1414 12),(R u119 Z2742 119),Z4128,(R u12 Z1414 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
