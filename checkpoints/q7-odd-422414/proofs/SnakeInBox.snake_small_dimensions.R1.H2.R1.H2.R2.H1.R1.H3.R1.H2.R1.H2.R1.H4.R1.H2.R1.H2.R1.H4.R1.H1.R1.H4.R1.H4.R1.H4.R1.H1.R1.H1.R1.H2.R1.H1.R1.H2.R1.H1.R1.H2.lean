import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 837765199746654346) (lf 1080987069898653840) (lf 3547567)) (node (lf 6493974569610265067656) (lf 11289668611578937106450) (lf 123709622509781) (lf 3539291)) (node (lf 120409073885339) (lf 32439015923739) (lf 15101305041) (lf 100065759117336)) (node (lf 123705863938193) (lf 13490512009) (lf 130307833036972) (lf 131955757547606))) (node (node (lf 92919001391241) (lf 15906349229) (lf 133605361377491) (lf 3162407)) (node (lf 14161436819) (lf 1482805) (lf 12765570287955625001034) (lf 3211625)) (node (lf 85837127663781805736280076) (lf 4094124077) (lf 1612345848116068390) (lf 128653330300956)) (node (lf 10847144912192706764806) (lf 128657491853515) (lf 1666395090623021106) (lf 133056342933606))) (node (node (lf 13624270987) (lf 96768768655502) (lf 16443416787) (lf 3473719)) (node (lf 14429708435) (lf 1499191) (lf 53332555702301) (lf 3277173)) (node (lf 18144022454287) (lf 4094107681) (lf 13282160193960348811304) (lf 100067235512366)) (node (lf 3825606697) (lf 14832771277) (lf 136905641320629) (lf 3825606697))) (node (node (lf 2080497671) (lf 97318524493969) (lf 118761685926086) (lf 3342661)) (node (lf 50031738724379) (lf 8120639541) (lf 6510338135) (lf 83572547584016)) (node (lf 53328528777241) (lf 5839052807) (lf 1630361895557480490) (lf 128655075131446)) (node (lf 58827026571307) (lf 6510223433) (lf 1121530463204868280) (lf 58827026571307)))) (node (node (node (lf 9799024774) (lf 4094009387) (lf 63227757764691) (lf 3359007)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 136903762043081) (lf 3318163)) (node (lf 120407194820747) (lf 11584834533905444192282) (lf 1859683) (lf 123155503644696)) (node (lf 1417385) (lf 15638143177) (lf 1657386792527921232) (lf 126458467762266))) (node (node (lf 900812294652502150) (lf 26941189316623) (lf 981902380739747986) (lf 3309867)) (node (lf 954862087250813074) (lf 3825639445) (lf 121510733439179) (lf 3457387)) (node (lf 103914386186381) (lf 103916399599773) (lf 127558852821190) (lf 95668115193886)) (node (lf 100616656707719) (lf 1679437) (lf 133605898215603) (lf 136355146301546))) (node (node (lf 7453250302387237781643) (lf 3288719401) (lf 16443482325) (lf 3391803)) (node (lf 14429905055) (lf 1396149973036711974) (lf 123709890977997) (lf 3424633)) (node (lf 10551960982613777399822) (lf 1441185969645944864) (lf 132506789404873) (lf 123156980039726)) (node (lf 12416524455) (lf 15906480269) (lf 2039929) (lf 12416524455))) (node (node (lf 87420906365063) (lf 1080961229026328744) (lf 53332287348809) (lf 3457359)) (node (lf 50029859659787) (lf 101717107974297) (lf 778331) (lf 100065222246416)) (node (lf 2214797329) (lf 127008023044231) (lf 129758144512170) (lf 117660227125306)) (node (lf 10994520702001000833034) (lf 7583965201) (lf 2040033) (lf 10994520702001000833034)))) (node (node (node (lf 4765048839) (lf 7315267629) (lf 50033618214931) (lf 3490079)) (node (lf 5570453523) (lf 133602810945683) (lf 123709622395033) (lf 3514795)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 194621209395299) (lf 136349643374616)) (node (lf 1368103) (lf 7181279307) (lf 16175177905) (lf 1785946))) (node (node (lf 5033287691) (lf 11142112670088899641358) (lf 6241820755) (lf 3506479)) (node (lf 14429659283) (lf 12685058227) (lf 120960977617050) (lf 3285391)) (node (lf 121508719730837) (lf 516151) (lf 127008761233574) (lf 119857371365406)) (node (lf 127005875364007) (lf 6241787981) (lf 1099011914909499570) (lf 1966192))) (node (node (lf 1171471) (lf 3288702993) (lf 48934106587207) (lf 3440961)) (node (lf 963870386017157254) (lf 1515577) (lf 123709890928797) (lf 3416479)) (node (lf 1318945) (lf 1679561) (lf 132506789159081) (lf 133052584837166)) (node (lf 11879653513) (lf 5033746447) (lf 1693419988130267224) (lf 11879653513))) (node (node (lf 96217938911367) (lf 1466419) (lf 66526426882073) (lf 3342675)) (node (lf 87421711769747) (lf 136901614297241) (lf 778271) (lf 126453501706256)) (node (lf 88521357631641) (lf 5973286983) (lf 62129722712141) (lf 128655343566906)) (node (lf 96218878664843) (lf 62128917192721) (lf 3187075) (lf 96218878664843)))) (node (node (node (lf 13355835527) (lf 15906218155) (lf 120410953392339) (lf 3227941)) (node (lf 1466515) (lf 133603213598867) (lf 51133398278219) (lf 3309923)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 16242262243) (lf 102265050841116)) (node (lf 56628540203047) (lf 12175328519691929477130) (lf 64329148555347) (lf 136354475212896))) (node (node (lf 11476770955) (lf 792729753094504590) (lf 5973385237) (lf 3309875)) (node (lf 12282175623) (lf 16443187381) (lf 53332555817045) (lf 3539313)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 66527500755017) (lf 131951999451166)) (node (lf 1035923583082487942) (lf 14027432139) (lf 66528306159669) (lf 1035923583082487942))) (node (node (lf 25840603750411) (lf 7583703057) (lf 1540282755446358086) (lf 3547567)) (node (lf 7969822190145161560200) (lf 8120639543) (lf 1008927827197264028) (lf 3441023)) (node (lf 53328528793625) (lf 1630279) (lf 59930564976683) (lf 117659958689846)) (node (lf 15637749897) (lf 1504253957554880526) (lf 16712114393) (lf 15637749897))) (node (node (lf 783713206245908614) (lf 32439284424723) (lf 66526963769417) (lf 3539287)) (node (lf 102814874558611) (lf 1531963) (lf 12986944728738600517664) (lf 1179664)) (node (lf 123705863954585) (lf 7047159881) (lf 132507057873101) (lf 119861129461846)) (node (lf 102816082649227) (lf 132505178546321) (lf 3350935) (lf 102816082649227))))) (node (node (node (node (lf 1138823) (lf 1053937981860438154) (lf 1080987069898621072) (lf 3383707)) (node (lf 7674566190327676371080) (lf 11289920813158069854226) (lf 136903762043093) (lf 3178845)) (node (lf 102815008776339) (lf 11584834534455804051498) (lf 15101304993) (lf 102264782405656)) (node (lf 1008894837821505688) (lf 14564335817) (lf 131957301805228) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 15906218125) (lf 120410953375891) (lf 3211559)) (node (lf 117108525670547) (lf 3825639475) (lf 12765570287955625000986) (lf 3342697)) (node (lf 103914654638235) (lf 4094124061) (lf 1612345298024710182) (lf 131951865233436)) (node (lf 100617059377319) (lf 119860459298954) (lf 134706483716307) (lf 136354877866086))) (node (node (lf 11476885643) (lf 96218677297294) (lf 14295916693) (lf 3506487)) (node (lf 14429905043) (lf 11437260579666835947558) (lf 12839352759550854397980) (lf 3342709)) (node (lf 10551960982613844549658) (lf 3825606689) (lf 13282196222757367775272) (lf 102266258800686)) (node (lf 7046832169) (lf 15906513101) (lf 134706483601589) (lf 7046832169))) (node (node (lf 3154370575) (lf 132503030849705) (lf 1777753) (lf 3162443)) (node (lf 32437673615379) (lf 3825541145) (lf 794719) (lf 85771570872336)) (node (lf 2214830097) (lf 6912794631) (lf 130307900137643) (lf 131953610063926)) (node (lf 58827831877675) (lf 7583965257) (lf 778303) (lf 58827831877675)))) (node (node (node (lf 1105927) (lf 7315234859) (lf 63228026200147) (lf 3408159)) (node (lf 1204243) (lf 133602945179827) (lf 136903762043033) (lf 3375457)) (node (lf 120409073901723) (lf 103916399648939) (lf 63229100089443) (lf 126454038577176)) (node (lf 1482921) (lf 15638012041) (lf 1657386792527921200) (lf 128657491050586))) (node (node (lf 1138699) (lf 25841409253391) (lf 1089988771796639890) (lf 3359023)) (node (lf 954862087519248530) (lf 7852204085) (lf 120410684874907) (lf 3178861)) (node (lf 121508719730843) (lf 103916332548268) (lf 127558852821158) (lf 100066161770526)) (node (lf 127005875314855) (lf 5436448843) (lf 134156727894226) (lf 1917034))) (node (node (lf 86321394720907) (lf 3288719377) (lf 14832803989) (lf 3522875)) (node (lf 14429905031) (lf 12416639155) (lf 123709890977949) (lf 3449251)) (node (lf 10805829787) (lf 1441185969377509408) (lf 132506789404841) (lf 126455514972206)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 66528306077785) (lf 11342766217))) (node (node (lf 96216999387271) (lf 1080961229026328720) (lf 66526963769431) (lf 3490127)) (node (lf 50031738740763) (lf 136901614297269) (lf 6376087583) (lf 102264245534736)) (node (lf 53328528744465) (lf 117661167575174) (lf 129758144315562) (lf 119859250413626)) (node (lf 10994736874783114616842) (lf 62128917192781) (lf 1974497) (lf 10994736874783114616842)))) (node (node (node (lf 1122439) (lf 7315365933) (lf 63227757748243) (lf 3522847)) (node (lf 1220755) (lf 102816619585683) (lf 136903761928345) (lf 3539297)) (node (lf 8043492070650799079562) (lf 103366643826858) (lf 133606435250403) (lf 1245208)) (node (lf 30239724216359) (lf 7181393995) (lf 16175145137) (lf 126458870415456))) (node (node (lf 2885902347) (lf 11142112669538808283150) (lf 7852433491) (lf 3522863)) (node (lf 10671562887) (lf 12148170901) (lf 120960977551514) (lf 3375473)) (node (lf 121508719730829) (lf 516143) (lf 1908841) (lf 123155906297886)) (node (lf 127005338427527) (lf 7315529805) (lf 133605831098546) (lf 1982578))) (node (node (lf 1140973575) (lf 7583703085) (lf 12617996333166656897094) (lf 3473729)) (node (lf 963870386419810438) (lf 3825655861) (lf 123709890863261) (lf 3359103)) (node (lf 2214846493) (lf 1745097) (lf 136904835670185) (lf 136351119769646)) (node (lf 15637815465) (lf 1504253957957566534) (lf 1693419988130267192) (lf 15637815465))) (node (node (lf 711647915559436422) (lf 32439284441139) (lf 66526963769429) (lf 3359063)) (node (lf 87421711769739) (lf 136901614280857) (lf 1843297) (lf 128652524994576)) (node (lf 88521357631633) (lf 7047028807) (lf 62129722712109) (lf 131953878499386)) (node (lf 129204361732267) (lf 123709085556881) (lf 3227907) (lf 129204361732267)))) (node (node (node (lf 1368199) (lf 12685025453) (lf 133605092925651) (lf 3260709)) (node (lf 1728659) (lf 837769598330101906) (lf 51133398278171) (lf 3342691)) (node (lf 1286173) (lf 102816283967642) (lf 1892455) (lf 119857237147676)) (node (lf 56628540137479) (lf 129207314784459) (lf 63228563054643) (lf 1835104))) (node (node (lf 13624254603) (lf 96768768688294) (lf 7852499029) (lf 3326259)) (node (lf 14429659271) (lf 12685058197) (lf 53332555817037) (lf 3391859)) (node (lf 8117414157133615939724) (lf 4228309023) (lf 66527500754985) (lf 133051511095326)) (node (lf 1035927981128999046) (lf 14832738507) (lf 1675403390463148084) (lf 1035927981128999046))) (node (node (lf 2080497675) (lf 91882494582086001678942224) (lf 14564384979) (lf 3178821)) (node (lf 1269787) (lf 66524279136297) (lf 995415378645057692) (lf 3473791)) (node (lf 2214846481) (lf 5839069255) (lf 1630362445917470794) (lf 119858981978166)) (node (lf 8560118009301034123400) (lf 1712209) (lf 16712114361) (lf 8560118009301034123400))) (node (node (lf 1187857) (lf 63225878470707) (lf 53332287234073) (lf 3359067)) (node (lf 120407060603027) (lf 33539064487979) (lf 12986944728738600452128) (lf 85772107743256)) (node (lf 123705863954577) (lf 14027399367) (lf 132507057873069) (lf 123159664394326)) (node (lf 129205167055019) (lf 132506252353681) (lf 3449251) (lf 129205167055019))))) (node (node (node (node (lf 1204359) (lf 1053944578930204810) (lf 1728595) (lf 3244315)) (node (lf 7674638247921714299016) (lf 11289920815357093109778) (lf 123709622509769) (lf 3244381)) (node (lf 120407194820755) (lf 11584834534455804051482) (lf 15101206689) (lf 117657945423896)) (node (lf 1008894837687255184) (lf 15638077641) (lf 1974385) (lf 1753174))) (node (node (lf 110512261243017) (lf 1433647) (lf 133605092909203) (lf 3162411)) (node (lf 99516339658901) (lf 4094074931) (lf 12765570287955624935450) (lf 3359083)) (node (lf 121506840682651) (lf 4094074909) (lf 128108608643271) (lf 136349911810076)) (node (lf 96218610196615) (lf 128656552321162) (lf 134706483716275) (lf 1884262))) (node (node (lf 13624369291) (lf 1450033) (lf 14832836821) (lf 3522871)) (node (lf 12282224775) (lf 1396149973103861810) (lf 12839366271999003951132) (lf 3252619)) (node (lf 86441664369572614550798350) (lf 1441185969646010416) (lf 13282196226605859799080) (lf 117659421818926)) (node (lf 7046897705) (lf 15906611405) (lf 134706416484532) (lf 7046897705))) (node (node (lf 87420906365067) (lf 132503030849681) (lf 53332287348821) (lf 3342667)) (node (lf 50029859659795) (lf 8120639529) (lf 6510338079) (lf 86871082516496)) (node (lf 53328528777233) (lf 127008023060679) (lf 129207851638955) (lf 136351656640566)) (node (lf 58827831894059) (lf 7584096337) (lf 25636356158) (lf 58827831894059)))) (node (node (node (lf 2617368583) (lf 4094042157) (lf 63227623530515) (lf 3440927)) (node (lf 3422773267) (lf 102816485367955) (lf 123709622493337) (lf 3440993)) (node (lf 120409073868947) (lf 103916399583387) (lf 194620672491619) (lf 128653061865496)) (node (lf 1482925) (lf 1663051) (lf 1657386792527724592) (lf 131956025983066))) (node (node (lf 1812062219) (lf 11142112670088899674150) (lf 1089990970819895442) (lf 3440943)) (node (lf 10671562899) (lf 7852236853) (lf 120960977617098) (lf 3244397)) (node (lf 121506840682637) (lf 103915929829532) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 127004935774343) (lf 6241755211) (lf 134156727894194) (lf 133057014022256))) (node (node (lf 112710479126669) (lf 7583703087) (lf 16443416725) (lf 3350935)) (node (lf 819742003801768070) (lf 12282388647) (lf 121510733455517) (lf 3187075)) (node (lf 10805829775) (lf 696393) (lf 136904835915977) (lf 128654538260526)) (node (lf 15637749927) (lf 5436432399) (lf 66528306077753) (lf 15637749927))) (node (node (lf 96217938927759) (lf 1080961229026295952) (lf 53332287348761) (lf 3539279)) (node (lf 85231410240267290920763402) (lf 101717107875993) (lf 778327) (lf 119856431841296)) (node (lf 6509830169) (lf 126457260597382) (lf 129207784521898) (lf 123157785346106)) (node (lf 10994736881380184383498) (lf 62128917192777) (lf 16644964576) (lf 10994736881380184383498)))) (node (node (node (lf 1171591) (lf 11879686315) (lf 12470512451469814947858) (lf 3178789)) (node (lf 12013707411) (lf 133603213631667) (lf 9150593986187708924056) (lf 3162467)) (node (lf 8043618172539944263826) (lf 103366643826842) (lf 15705358563) (lf 86871887822876)) (node (lf 56628540153895) (lf 6107521035) (lf 1085497268139327664) (lf 128657893703776))) (node (node (lf 9597722763) (lf 97318524510375) (lf 6241853525) (lf 3211569)) (node (lf 12282224793) (lf 16443154611) (lf 120410617757850) (lf 3457393)) (node (lf 6936696433977169445004) (lf 516127) (lf 66528037642343) (lf 126454441230366)) (node (lf 127005875298439) (lf 5436448781) (lf 2007157) (lf 2031736))) (node (node (lf 2080514063) (lf 3288670225) (lf 1540282755513507922) (lf 3506497)) (node (lf 14563877013) (lf 3825655849) (lf 1008927827197329612) (lf 3383707)) (node (lf 53328528793629) (lf 1745101) (lf 1117024664621220008) (lf 1425454)) (node (lf 12416524425) (lf 1504253957957566478) (lf 1693419988130136120) (lf 12416524425))) (node (node (lf 783705509597364358) (lf 63225610018867) (lf 53332287332377) (lf 3424599)) (node (lf 102815008792731) (lf 136901614182553) (lf 53332287299617) (lf 131951059927056)) (node (lf 123705863954589) (lf 5973352521) (lf 1639370194860736556) (lf 136351925076026)) (node (lf 102815948431499) (lf 132505178579089) (lf 3293443) (lf 102815948431499)))) (node (node (node (lf 1630343) (lf 15906250925) (lf 133605361361107) (lf 3309861)) (node (lf 12013756563) (lf 1089971177462849682) (lf 51133398212635) (lf 3424615)) (node (lf 51131384602653) (lf 1548349) (lf 1612345848116297798) (lf 123155772080156)) (node (lf 10846928735012546469894) (lf 120410282221707) (lf 1666395641519816786) (lf 128658296356966))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 14564368595) (lf 3359031)) (node (lf 14429905049) (lf 16443220149) (lf 53332555816989) (lf 3424627)) (node (lf 8117414157133615890572) (lf 4228243487) (lf 66528037642313) (lf 136350046027806)) (node (lf 3288670247) (lf 15906480331) (lf 1675405039931916340) (lf 3288670247))) (node (node (lf 3154239499) (lf 97318524526737) (lf 14564384967) (lf 3227973)) (node (lf 32437673631771) (lf 66524279136281) (lf 1008927826794610844) (lf 3506559)) (node (lf 6509830175) (lf 56630687899719) (lf 1630362445917470762) (lf 123157516910646)) (node (lf 1400875) (lf 6510223437) (lf 16712016089) (lf 1400875))) (node (node (lf 44533509398543) (lf 63225610002451) (lf 66526963769369) (lf 3391835)) (node (lf 102814874558603) (lf 33539064487963) (lf 12986944728738332016672) (lf 86871619387416)) (node (lf 88521223381137) (lf 14564270279) (lf 130307900154029) (lf 126458199326806)) (node (lf 129204361715851) (lf 1080987069898653896) (lf 3482023) (lf 129204361715851))))) (node (node (node (node (lf 1204363) (lf 3288703019) (lf 50033618231379) (lf 3490077)) (node (lf 7674638256168252850316) (lf 102816619602099) (lf 123709622509721) (lf 3342685)) (node (lf 102815008776331) (lf 11584834534455803985946) (lf 1013430876934635680) (lf 119856968712216)) (node (lf 160532187676712) (lf 14027399305) (lf 62129722695729) (lf 123159932829786))) (node (node (lf 900803498022609030) (lf 26941189349391) (lf 133605361344659) (lf 3244331)) (node (lf 117108525703317) (lf 4094107701) (lf 12765570287405265141786) (lf 3391851)) (node (lf 121506572230805) (lf 103916399665309) (lf 127008828350631) (lf 1277980)) (node (lf 127005338443943) (lf 128657491845258) (lf 134706483585203) (lf 131957099724906))) (node (node (lf 13624500363) (lf 3288719405) (lf 16443449557) (lf 3359035)) (node (lf 14429708423) (lf 1396149973103861798) (lf 123709890978005) (lf 3375481)) (node (lf 10551960982613844549646) (lf 1441185969646010400) (lf 136905372803303) (lf 119858445107246)) (node (lf 11879653543) (lf 14832738445) (lf 136355885252788) (lf 11879653543))) (node (node (lf 96216999387275) (lf 132503030800529) (lf 66526426882133) (lf 3359055)) (node (lf 32437673615371) (lf 8120639513) (lf 6376087639) (lf 95667175669776)) (node (lf 6509830173) (lf 127007083520135) (lf 129758144512202) (lf 1490998)) (node (lf 58827026554891) (lf 6510223377) (lf 2040049) (lf 58827026554891)))) (node (node (node (lf 4764852231) (lf 3288702989) (lf 63228026216531) (lf 3473695)) (node (lf 5570256915) (lf 133603213615283) (lf 136903762026649) (lf 3490145)) (node (lf 120409073868939) (lf 102816351084699) (lf 194621209362531) (lf 131951596797976)) (node (lf 12081004712) (lf 6107537483) (lf 1657386792259289136) (lf 136354072559706))) (node (node (lf 2885804043) (lf 11142112670088899674126) (lf 5973385299) (lf 3457327)) (node (lf 12282175635) (lf 12416622771) (lf 990912328639266970) (lf 3342701)) (node (lf 121508719763613) (lf 516155) (lf 127558852591782) (lf 117658348077086)) (node (lf 100617059360903) (lf 7315497035) (lf 134156727763122) (lf 136355548954736))) (node (node (lf 918828892453707914) (lf 62125695688721) (lf 1761367) (lf 3375425)) (node (lf 963857191877623942) (lf 101167352135846) (lf 121510733389981) (lf 3219847)) (node (lf 87971601793166) (lf 178126521466952) (lf 136904835915945) (lf 131953073193006)) (node (lf 12416589993) (lf 5436399631) (lf 66527500640313) (lf 12416589993))) (node (node (lf 96217938911371) (lf 1080961228892078224) (lf 66526426882121) (lf 3162451)) (node (lf 85232590957988797898440714) (lf 136901614297257) (lf 6376054815) (lf 123154966773776)) (node (lf 6509830161) (lf 5436416071) (lf 1941613) (lf 126456320278586)) (node (lf 102816082665643) (lf 53331750363153) (lf 3162371) (lf 102816082665643)))) (node (node (node (lf 11208351879) (lf 12684992683) (lf 12470512453668838203410) (lf 3195173)) (node (lf 1269907) (lf 133602945163411) (lf 1794139) (lf 3260771)) (node (lf 8043618172539944263818) (lf 103366643761306) (lf 16242229475) (lf 100066027552796)) (node (lf 30239724199943) (lf 7181262859) (lf 1990771) (lf 131956428636256))) (node (node (lf 10403029131) (lf 96218744414351) (lf 7852466261) (lf 3162419)) (node (lf 14429708441) (lf 12685090997) (lf 1810525) (lf 3482023)) (node (lf 8117288054694580748428) (lf 4228341791) (lf 62129454243913) (lf 128653464518686)) (node (lf 819750800968704134) (lf 7315628109) (lf 66528306159701) (lf 819750800968704134))) (node (node (lf 3154255887) (lf 7583703081) (lf 1540282755513507910) (lf 3522881)) (node (lf 12416393353) (lf 3825655833) (lf 1008927827197329564) (lf 3408255)) (node (lf 2214846489) (lf 14228750536) (lf 1925227) (lf 102266795671606)) (node (lf 15637881001) (lf 1504253957957533710) (lf 1693419987324829752) (lf 15637881001))) (node (node (lf 783713206245908618) (lf 63225475784723) (lf 66526426865689) (lf 3490135)) (node (lf 120407194837147) (lf 1116994424494424216) (lf 12986944728738600517712) (lf 136349106503696)) (node (lf 88521357598865) (lf 7047094345) (lf 1639371844329504812) (lf 1523770)) (node (lf 129205167038635) (lf 123709085524113) (lf 3326211) (lf 129205167038635)))) (node (node (node (lf 13356032135) (lf 12684992653) (lf 120410819158163) (lf 3326245)) (node (lf 14161240211) (lf 1089973376486105234) (lf 50033349713947) (lf 3457383)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 1612345848116297766) (lf 126454307012636)) (node (lf 10847144907794660253702) (lf 129207314768011) (lf 1666395641519816754) (lf 131956831289446))) (node (node (lf 11476787339) (lf 96768768688270) (lf 14832804051) (lf 3424567)) (node (lf 12282224787) (lf 9002857885867424759956) (lf 53332555767837) (lf 3506547)) (node (lf 1302559) (lf 4094107697) (lf 66528037642281) (lf 1294366)) (node (lf 3825541159) (lf 13758980237) (lf 136905641320661) (lf 3825541159))) (node (node (lf 25840603750407) (lf 132503030849709) (lf 14430134471) (lf 3293509)) (node (lf 50029859676187) (lf 3825639449) (lf 6510338139) (lf 3539327)) (node (lf 2214830105) (lf 6912925767) (lf 1630362445917274154) (lf 126456051843126)) (node (lf 32438747504683) (lf 7583965261) (lf 16712016057) (lf 32438747504683))) (node (node (lf 114910844559497) (lf 63225878437907) (lf 66526426767385) (lf 3490139)) (node (lf 120407060603019) (lf 33539064422427) (lf 15101305049) (lf 95667712540696)) (node (lf 123705863938201) (lf 15638012103) (lf 131957302050988) (lf 128657222615126)) (node (lf 129205167022219) (lf 1080978823225868432) (lf 3514795) (lf 129205167022219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b9a3dbc42108c1 0xf4a373c259049a 0xd5a3dcc3e509c6 0x1b5430443838706) (w 0x18b23ddc64f0c13 0x14d43cc462d8d96 0x11f438547bd8f26 0x1f0636a864e8f7f)) (q (w 0x1f0e19a80eb0285 0x1e4a32bc6010cad 0x19523dfc7a30f7e 0x1f16308834b0bfe) (w 0x19443e3c6cb0d91 0x1f2e12c834a8f93 0x18aa3e6c5130a51 0xcc43a047cf8daa))) (q (q (w 0x1b2c34647418666 0x13f2364c6c90fa3 0x1742272c15d09ca 0x182434547d38a6a) (w 0x180c36985e48fab 0x1f5e36a868a8c07 0x1a2c3ecc6d50da5 0x1f7627e87db8bca)) (q (w 0x1a7a323c6d50c8d 0x1f8629187df8bfa 0x18aa3ecc7d90d8d 0x7342aa462b8f82) (w 0x1f9630086128fc7 0x18643f3c6c50d59 0x1f9c32e47e98aea 0x90a3f3c34f0aea)))) (q (q (q (w 0x66411647eb83f6 0x1fbe14a83128fdb 0x1c8a3f8c24d0695 0x17923f9c78d097a) (w 0x180436f47f58dba 0x183a309c6130bca 0x1c8a3fbc62f0d6e 0x40c18a47f98646)) (q (w 0xcc43ab47fb8532 0x3ac0a247fd865e 0x20060f2822e8fff 0x200e0ae815b0ddd) (w 0x1d0e199832f0e85 0x13f42e7c5cf0b1d 0x193c34586b30696 0x201e0d9852e900b))) (q (q (w 0x18da404c2990011 0x61c14186150d9a 0x18de16c82c28507 0x193a405c2b90b8d) (w 0x6c429546478c8e 0xd243dd8146901b 0x1bc004480f866a 0xcbc1a448118eaa)) (q (w 0x1a3e348868e9027 0x205e27d88158caa 0x19aa334c6b70cd1 0x2066318866b8d22) (w 0x222fdc5fb0c7d 0x19ea40dc0fb01fe 0x2076345867b8daa 0x2240dc81b0ed5))))) (q (q (q (q (w 0x208607c881f81fa 0x205c1a4481b9036 0x3c40798008902f 0xd3c2fc866081e3) (w 0x1b642f248238c3e 0x20962fe862e8db3 0x45608b80070229 0x193c08bc6d50c79)) (q (w 0x190a413c2c70c7b 0x184416386438bfe 0x20ae36586749053 0x1b54339482d8c1a) (w 0x18362fd860c8ce7 0x179431786b70db5 0x18ca417c2310c5f 0x7c411f46338c02))) (q (q (w 0x1d6423587649063 0x19cc34548338eba 0x17fe2ff8610906b 0x18463ae82d90f31) (w 0xd3a41bc1070011 0x17e430f48398cb6 0xaa433085f9830e 0xcc439542a9869e)) (q (w 0x20ee037814e8c3f 0x20f618a80430625 0x41c0a7803f0635 0x21063e7868a907f) (w 0x22421c1f90011 0x211e08388458206 0x61a424c1fb0ad5 0x144c2b447e98fd2)))) (q (q (q (w 0x199e36a86669097 0x1b4433e484d8d16 0x151e2a387b0909f 0x21460d3854b0a5d) (w 0x2aa316c62d0c7d 0x2ae15d844b0262 0x90a31fc1b10a5d 0x103c3c448538362)) (q (w 0xc8c39347a18f42 0xd243e086d290ab 0xc8c38f47c18bca 0xccc39448578ede) (w 0x14d42904729866a 0xcd43e2814690b3 0x216e28587948f8b 0x51a42ec1f9047d))) (q (q (w 0x217e19e82310fee 0x51a36ec6910db9 0x17f435a48618c26 0x1d14235875290c7) (w 0x85c110856a90cb 0xf0e1e1858290cf 0xd2a352c6d50d49 0x1b2c35e46d58496)) (q (w 0xe401f80808d7b 0x21ae36385d690d3 0x31c436c0c10011 0xabc15b831490df) (w 0xd1c323830490e3 0x21ce36685ee8c8f 0x21d60c380010c2a 0x17520f3c1e103ce)))))) (q (q (q (q (q (w 0x11f42ea48778b6e 0x1aee36886ba90f3 0x1ea243dc1e50465 0x18ac1a4487d85b2) (w 0x17bc000487f845e 0x41400445ef8be2 0x220610a82048be3 0x1c42441c43f09b9)) (q (w 0x1d4a442c2d705b2 0x1e6a443c77503ca 0x42c258488989c6 0x1806300864a9117) (w 0x148a325c2dd10f1 0x17f432045238332 0x10c022856c8c83 0xfc020856c90f3))) (q (q (w 0x223e16c834a911b 0x194a448c5350bad 0xc8c32345fd8bfa 0x17f435a46478bc6) (w 0x191e13d86468bfb 0x12c235ac63d0589 0x1adc3544893821a 0x85c10d823e8d53)) (q (w 0x22560e3823e8d6f 0xc12320c6410d3d 0x1b44353469f84f6 0x225e30083028d4f) (w 0x19ba44cc1990585 0x198a337c65b0d9a 0x178c3e546638d9a 0x1d3c12586f48f97)))) (q (q (q (w 0x2276112824d1137 0xc6a44dc6e71135 0x108425a489f83ba 0x1a76365869c9143) (w 0xd5a365c4c906ad 0xeec25848a3888a 0x229e0c6826e914b 0x22a6240848506ad)) (q (w 0xd5a455c18905ed 0x131c36548ad887e 0x9b40c4826a915f 0x9b6138831a84d7) (w 0xb1a458c503029d 0x90a320c5210c82 0x21cc32d48b383fa 0x21d232dc34f0002))) (q (q (w 0x171a439c27304f2 0x27c0044875857a 0x22de032814e916b 0xc6a45cc2d1059d) (w 0x208c0c348bb852a 0x1940bd814e9047 0x22fe1be836a917b 0x135e26b835509b1)) (q (w 0x12c426cc4490b55 0xf1c04248c1883a 0x8fc44d48c38782 0x229425a48c5848a) (w 0x231e14a85b2914b 0x1752464c6d10c15 0x13e23ecc5e50fb2 0x213c36b48cb8fb6))))) (q (q (q (q (w 0x233e2f284a1119b 0x23461c783950cb5 0x234e1c2837b0a5d 0x12c425680450749) (w 0xb14306814691ab 0x235e08583148c1b 0x236622b883509f9 0x196a33ec8c90cf9)) (q (w 0xd5a464c411080e 0x1292246c491091a 0x63a248c39301be 0x6cc0d3800903e2) (w 0xad415e831291b7 0xcdc06e814291bb 0x225644a824291bf 0x16b2470c2e70bad))) (q (q (w 0xf942c648e3852a 0x239e07b814e91cb 0x19da474c3e509f5 0x1f4427c46438c86) (w 0xf942c446758cea 0x23ae0ff88ba8fa3 0x13e2476c3e109f9 0x1b7433b48ef88fa)) (q (w 0x23c622b86dd8bca 0x1792479c6130f85 0x19841a746d78dae 0x1b4c3eb84f68cc3) (w 0x19de34886768da7 0x1b7a3ebc33b11e1 0xc262f283090c02 0x1912478c36d08c1)))) (q (q (q (w 0xb1436f86458cb2 0x1040a746598bca 0x23de16e865891eb 0x232a47cc01d08c1) (w 0x191416448fb82da 0x23c647c88f091fb 0xb3c47fc01b0371 0xb3c0c588fe9203)) (q (w 0x207640e84fa91ff 0x240e075815d0946 0x1472482c35f08a5 0x20ac22a49078a6a) (w 0x6ac29549098d1a 0x16b2486c54f1217 0xd3a487c5c10516 0x7c1b5465d8cba))) (q (q (w 0x244e29489118a56 0x1f8e29487e30a61 0x192632486d10dad 0xaf418a4307860e) (w 0xe6c26484ac8da3 0x245e07584a4922b 0x171a32fc65f069d 0x24662d585b3056a)) (q (w 0x179248dc2110fcd 0x213427d46d38da6 0xd3a48ec05507aa 0x1a4433f434f8cde) (w 0x19fe08784b48cdf 0x179248fc15109f5 0x120447846db8db6 0x159c02383a28903))))))) (q (q (q (q (q (q (w 0x192418249218ad2 0x179446684a28c93 0xf4a491c0e1119b 0xd7c3dc492586be) (w 0x24a604c8008924f 0xd2a495c0550289 0x112443a492d85ae 0x1f0e27587c2925f)) (q (w 0x18da459c06f1165 0xcec0a146378662 0x183619d860c9263 0x246cc4e111b1) (w 0x17dc00045f58bea 0x62f980008bef 0x61a2f9c615030d 0x18640c346158c2e))) (q (q (w 0x186630d81868c2f 0x17920c3c61d030d 0x1a4430345e58dbe 0x186e36686948c0f) (w 0x189230ec6cd0c41 0x1b3c30a46218d9a 0x636280008c2b 0x197230bc6c50c2d)) (q (w 0x1ac434b46258d8a 0x186635886188cbb 0x197a2fac6890be9 0x193431d465f8d12) (w 0x17de32685f68c77 0x1f5a326c4ef1261 0x119c32f468989de 0x20ac22c469188de)))) (q (q (q (w 0xe4c49246958db2 0x1ac61c984a68d2f 0x1b5a362c323068d 0xe4c46746cd909e) (w 0x14e429d88228d9f 0x1b7e00a80d08a73 0xc6c18a82170405 0x233e003809f0faf)) (q (w 0x18e2492c6030c9d 0xe7425946398bea 0x136621f84d89263 0x24ce2d684410b65) (w 0x24d61b0835b0cb5 0x31449bc0bf0011 0x24ee36684909273 0x2a249ec09b0851))) (q (q (w 0x4dc09d80930576 0x24fe01f82028127 0x175a4a0c9250695 0x19c23e4c34b0f92) (w 0x184c0a146718bee 0x25161f4858c9287 0xd1a4a3c657068d 0x8642c14949924a)) (q (w 0x224a6c56d1297 0xd6c468494f802e 0x1a842a0435b86c2 0x42c25943618c2a) (w 0x234608485f08d43 0x17f61a585fd0b1d 0x1b4a1a7c34f0829 0x1014250441587ca))))) (q (q (q (q (w 0x254e2fc86ae92a3 0x11824aac16d068d 0x1ee42508359080a 0x118404d842c8f73) (w 0xd942a4852892af 0x256e1b2852892b3 0x24624aec51312b1 0x144c2b3495f8a26)) (q (w 0x175c15585ba92c3 0xeb41e942ab8ba2 0xe7c25945d18762 0x224b2c0ff12c7) (w 0x1a1426149678136 0xe6c2b346858c4a 0xc41cc49698af2 0x246a4b5c3d707a6))) (q (q (w 0x14d42c4858f076e 0xedc1d6855a9237 0x25be2fc86a292db 0x13e24b8c36508c1) (w 0x19624b9c347102a 0x3fc450497584e2 0x25e601081da92ef 0x15b24bdc0ad0011)) (q (w 0x25f61cf84b30086 0x25fe298837f0a55 0x23fa484c90909f1 0x248247fc5c71016) (w 0x260628989610776 0x260e18b82b10539 0x202418d49858636 0x262607e8316930f)))) (q (q (q (w 0x193c1a5498b83fe 0x12cc04f842a931b 0x13241cd8915131f 0xd64294491586aa) (w 0x25461c689509323 0x233a4c9c40508a5 0xd944ab48cf8142 0xe34259499586a6)) (q (w 0x26661d284b2932f 0x23542158007013e 0x267614a82ce9337 0x267e26784cd06ad) (w 0x159c2b683c51295 0x185c31381ea9297 0x185e3ed84fa83d7 0x25ac313c6631071))) (q (q (w 0x14a400f81b68cc7 0x104c22c401f8a56 0x122424183568fb7 0x15f402182009343) (w 0x256a4d1c5670ada 0xdf4489495b8a9a 0x123c1ab49138a52 0xf041c149a58926)) (q (w 0x263c2564383888a 0x269e07d84b0931f 0xc4c18b809d0539 0x1842fb86649353) (w 0x1f6c1eb896b00b6 0x1af42ce466586be 0x1543e2459d8db2 0x26ae299852892d7)))))) (q (q (q (q (q (w 0x24124d6c2bd0b89 0x1b7636e8905881e 0x1ee24d7c4270b65 0xd5a3dcc6670cf6) (w 0xa5418a49b18782 0x170414785ae9367 0x240614a8900936b 0x18d24dbc2190401)) (q (w 0x11524dcc25b0c2a 0xb442f049bb88da 0x26fe4cf84b2937b 0x13e24e0c67308a5) (w 0x95c2fc46c98d92 0xeec45149c384a6 0x2716299852e9147 0x106c4e3c5bf0b55))) (q (q (w 0x272e14c831a9393 0x13f2456c3bb1159 0x109c4d349cd88d6 0x14a41c487e2939f) (w 0x1afe33b86be93a3 0x114a4e9c40f08a9 0x202418a49d5881e 0xa0431d866093af)) (q (w 0x18ee07084a28503 0x160a3f1c5130fc5 0x259a4ecc5c7031a 0x6cc28a49db8036) (w 0x7b24eec1fb0482 0x63a310c5f30c42 0x164411f49df838e 0x7e418b49e18ad6)))) (q (q (q (w 0xed421c82a893c7 0x48408f81c1041e 0x4861738764823f 0x1c0203ac22500e9) (w 0x7ec18d420f816e 0xed602180088553 0x1d94419847d041d 0x144c2b6420f89e6)) (q (w 0x20ce1c984a48873 0x232a4f2c1ff0635 0xb9c4b949e788fa 0x39c2fb497388fa) (w 0x13441ab49e981c6 0xb7c1a349eb89a6 0x9240c342df863e 0x42c25a49ed848e))) (q (q (w 0x27c6158831a93df 0x10f42d549f3862e 0x1ac1204447888e 0x27de132823e93eb) (w 0x111a4fcc1fb062d 0x97c11f49fb8a26 0x246048828293fb 0x90a141c4450d95)) (q (w 0x12b2365c2411102 0x902440c4b3013e 0x69c29549ff84ca 0x280e0ba814e9403) (w 0x10f449e4a0581ea 0x281e1c98560927b 0xe8a504c67310d5 0x15b4505c569077a))))) (q (q (q (q (w 0x283e14c8314941b 0x1f2612685350f91 0x25364b085131299 0x27ec489838906ad) (w 0x17042d64a118a26 0x69c11d4a13851e 0xc5c04e8312942b 0x37c2758144942f)) (q (w 0x184424587089433 0x6442984a1b85ae 0x287e4ed8460943b 0x288604c80150011) (w 0xcb2511c633045d 0x289e10d8a258562 0xd2a514c2cd0635 0x31c0044827904e))) (q (q (w 0x12cc21f89b09457 0xad414d49b1896a 0x1b2a516c5b30b56 0x22517c2430086) (w 0x10842d94a318212 0x16ac15a85b29467 0xa6c2d94a358842 0x261251bc421146a)) (q (w 0x7340db4a3983f2 0x1d7251dc5290a62 0x5a43e54a1b9436 0x28f61e285828f97) (w 0x26de2b689b70acd 0xd5a51fc3890a5d 0x18cc1164a4186ca 0x291613d82c29487)))) (q (q (q (w 0x8b2496c24d1259 0x88c024462b8c56 0x252c2594a478432 0x292e11085829493) (w 0x293600b80190a61 0x12ca527c01d0a61 0x294633f842b087e 0x294e001800701a1)) (q (w 0x295616780c51251 0x1e4a52bc43f0855 0x26c2d74a598332 0x2976059800894b7) (w 0xef42b64a5f815a 0x18c37243bd8ad2 0xd7c1eb4a6180ae 0x29961f4858e94c7))) (q (q (w 0x1d72533c06310c1 0xfa43774a5994b2 0xe6c26484b294d3 0x226644c87548993) (w 0x1dcc39c80dd0e45 0x29b62bd856894d7 0xef42b48a4b062d 0x225e44b85e49497)) (q (w 0x178c25e881d0949 0x7a42fa862894df 0x29c6085831a83d3 0x8fc11d803d129d) (w 0x29ce0838316929f 0x285e18b8a17129d 0x1b9230fc3350c3d 0x24cc4054a7587d2)))))))) (q (q (q (q (q (q (q (w 0xcd439f480b8b5a 0xe4c1f38a6e94ef 0x7c4038800894df 0x29e612f823b0482) (w 0xdaa364c6c90ba9 0x144c2984a7b92fe 0x29fe289852a94fb 0x8ea540c2b70625)) (q (w 0x14c2541c1cf0392 0x10fc2144a8586b2 0x12d445283a4950f 0x90c0f986ca9513) (w 0x27061af89c09517 0xc5a546c32f0eed 0x1d9a547c1ef0d6e 0xabc5404a918662))) (q (q (w 0x2a4e25e87269503 0x1daa54ac1af0485 0x1dc4375871914de 0x36c083810914df) (w 0x40c0828a6e952f 0x29be54b800901b6 0x1d5254bc8470ed9 0xba40c74a998666)) (q (w 0x2a760f787549537 0x2a7e392847d0df5 0x2a863c7847d0e0d 0x1c62551c5e704dd) (w 0xf52552c76d097a 0xe4c1e94aa78cce 0x2aae06388469553 0x63a556c4231511)))) (q (q (q (w 0x42c18b4aaf85de 0x2ace54987909563 0x16e455ac5390f49 0x1b262f186c8956f) (w 0x41c0a7803f062d 0x53c51083149573 0x23661af88d89443 0x242233ac67513a5)) (q (w 0x2ae451049098bc6 0x2aee02088a09443 0x283255ec5330a55 0x26c5444a0d83f6) (w 0x136a560c007157f 0x1e6a561c35106a6 0x23e40664ac59566 0x2b260d289f4958f))) (q (q (w 0x2b2e03580670011 0x694566c06b0471 0xfdc1ab4acf84c2 0x6c1204ad187e6) (w 0x97c0c74ad3802a 0x29b256bc26315ab 0xd442014ad983e6 0xfc10244018802)) (q (w 0x7240c48a830482 0x14d42c54205839e 0x44602281108807 0x12c256dc3f906ad) (w 0x141b64add8202 0x157256fc42d12ae 0xdf43e64ae183ca 0x153c2954ae38712))))) (q (q (q (q (w 0xdac002842895cb 0x2ba61cf800895cf 0x2222575c8190461 0x15241ab4aed8bd2) (w 0x1b0c2dd4aef8af2 0x5b416b894095e3 0x142c3f086da95e7 0x219643287488fc3)) (q (w 0x2bd63ba84710e05 0x2bde3b284710e01 0x2be623584710e11 0x2be4388846d0f31) (w 0x1dec23e870495f3 0x14861af85208e0b 0x2bee1a9835507fd 0x1c1657c87050f05))) (q (q (w 0x23c23c1c3930f55 0x8ea57ec46106fe 0x26414f4aff807e 0x11ac397429f859e) (w 0x2c0e05e872e9603 0x168257fcaff0481 0x1afe20789d30d7e 0x2c160e981cd0481)) (q (w 0x1e82583c06f10b9 0x24a2584c45706be 0x2c2e18a831703f2 0x2c3625b84b11589) (w 0x200c372816f0e65 0x2c3e1df813a9007 0x362027c03b009d 0x18c0a34b11814a)))) (q (q (q (w 0xa0e24282829627 0x26b249ec45b1279 0x13ac48b49ad8892 0x2c562778454922f) (w 0x12424e9c4e713a5 0x13a434b449189d2 0x24ae278892a8d2f 0x2412275c4eb0ffd)) (q (w 0x13bc3ed47ff89d2 0xb7e19782de8fb7 0x1b72277c4ef028d 0xcc449646dd89d2) (w 0x24b60828ac0920b 0x2bca43fc33310fd 0x16dc55b4ac18662 0x1f2619987c88b6f))) (q (q (w 0x199234ac4f10d29 0xc03c466589e2 0x13844dd407780ee 0xcde19b84ea80f3) (w 0x13ba275c4e713a9 0x138c47444ef8676 0x26ee0038a3891d3 0x1b3a20ac4e30829)) (q (w 0x5b44b946cf89d2 0x275619187c092e7 0xd7c1f3805707ad 0x171c2d64a3989c2) (w 0x742974ab79266 0x2c5e25b84b095e7 0x24463e685131221 0x208a58cc50b0a3d)))))) (q (q (q (q (q (w 0x1be2411c5730ae2 0xf9c3714b1b87ce 0x2c7e1af87a4963b 0x1552590c043129d) (w 0x2362591c52b12fe 0x14d43da4b2587ca 0x3cc0a74b278f4a 0x1bb2595c06f1653)) (q (w 0xd7c42c4b2d897a 0x2cc62d48516965f 0x15a42b380470401 0x2cce311819c8403) (w 0x23222a1c96f0a85 0x6bc004435d86ba 0xef42c14b3594aa 0x29ec2984b378ad2))) (q (q (w 0x14642d484b494f7 0x1e1c4e9877a9673 0x2c2658484549677 0x1b2246cc3e711b1) (w 0x25c08946c988fa 0x2cfe04b8314967b 0x202a581cb030df9 0x6ac28a480b852a)) (q (w 0x2d0614a899d156e 0x22a244fc0db113d 0x71c4ce4b4389a6 0xa1c0c74b459202) (w 0x110c22082be968f 0x1d6657b87588883 0x285a57bc5350ba5 0x10842d54b4983f6)))) (q (q (q (w 0x2d3621088f89697 0x12ca5a7c68f11d1 0xe7c33f4b518202 0xc5c1948b4696a7) (w 0xa1c1884b558636 0x25c18d4b57864e 0x2d6e00d899c96b3 0x225aec9c30cc1)) (q (w 0xf44294b5f807a 0x2d8e1b4852e96c3 0xa1c2e24b658a2a 0xf435b45c5852a) (w 0x3f45ab4b678636 0x2d9e5b3831296af 0x15a25afc01516bd 0x1b9210ecb37043a))) (q (q (w 0x29d42c74b69849e 0x2cce30a8b3294eb 0xc525b5c0970011 0x12d25b6c0090526) (w 0x6c41674b6f871a 0x2dce2028b1696e3 0xb125bac10d129d 0x2a0c0c74b7784f6)) (q (w 0xbac5574b799502 0x1b4636888e2955f 0x2dee3fa866b07b1 0x2df602180471141) (w 0x2222413c5e3104d 0xa241674b7f8a02 0x2e061c987868513 0x2bfa5c1c3f506ad))))) (q (q (q (q (w 0x19025c2c0090376 0x279c38146418332 0x1b824f3c8890eda 0x29120b2c16502c2) (w 0x13a45544a45865e 0x1ac627486b09553 0xf52420c841045d 0x179240cc22f1032)) (q (w 0x6643d14a439486 0xe243db4b878eca 0x149457e437f86fe 0xd5c45184d90f6e) (w 0x12c445288a106fe 0xcbc36d437f8842 0x192619786488713 0x7fc2b68b310635))) (q (q (w 0x238a57ec67f021e 0x1cca598c80b0bb6 0x6c3f54b8980c6 0x540a74b8b802a) (w 0x2e3e1268348971b 0x2e462b485910439 0x160a52dc92914b5 0x18c42f43c98792)) (q (w 0x4d402684d490bf 0xcf439f4b938272 0xd7c1c9879c972b 0x1e725cbc3d707aa) (w 0x8c440087610332 0x2e6e0e782689733 0x21c04181d104d1 0x1c2c0ab873483a3)))) (q (q (q (w 0x250616c894084d3 0x24125cec2950b5d 0x27da35ac2d70d6a 0x6344554b9f80da) (w 0x2e860d282409157 0x26ba5d1c2e712a9 0xe7c2b64ba58532 0x276c0ff88dc974f)) (q (w 0xa54463899d156e 0x23b25d4c80b11c6 0x165c14f447988f2 0x8bc00681a091db) (w 0x152c50041a1845a 0x3e414683149403 0x14ac5828b229757 0x2d9e0fc8b66975b))) (q (q (w 0x2bfc16780191251 0x2c8c0e981d7160a 0x2c1640681b10a62 0x28825d7c0f90011) (w 0xc525d8c0f502ea 0x18740d04bb381f2 0x66428f41a18be6 0x1b40a7451f8a6a)) (q (w 0x2ede1d88588976b 0x8fa3f3c3b70fcd 0x12f430b4bb983fa 0x2176033885c9777) (w 0x1572418c0671061 0xe7c57e455d8d52 0x2ef607988b695fb 0x2efe45581f916f1))))))) (q (q (q (q (q (q (w 0x17ba5e0c4270b5d 0xf943ee4bc381ce 0x2b960d38ae4978b 0x10a2532c25914c9) (w 0x9025e3c5b31266 0x64411c4bc980a2 0x8f60ee823c8473 0x8ea5e5c67d0921)) (q (w 0x12f431d4bcd8322 0x10ce21985bc8c77 0x24aa2dec32f0d3d 0x1f9449546138c26) (w 0x2eea34fc4fb0d26 0x38c5e14bbb865e 0x225a5e1c5f301c7 0xd1244bc32f03ca))) (q (q (w 0x10cc2d04bcf8c9e 0x1b0c28684338b3e 0x2f462f985f90c36 0x2f4e02f80590be9) (w 0x29ea3fbc7f7045d 0xfd456d4bd58a26 0x2bfc569892887eb 0x168256dc1b1059e)) (q (w 0x2bc0044bd78a16 0x242e0eb890a97b3 0x174c2eb84370b75 0x254e4a9857697b7) (w 0xac615882b7059d 0x180a5eec063066d 0xa5c4d74bdf865e 0x1c5e16c8716935f)))) (q (q (q (w 0x63a142c6390509 0x223a31cc3270652 0x7e44c44be18496 0xc6c10b832c9313) (w 0x18140774be3862a 0x9043aa40ef8002 0x1440c8822917cb 0x2341424be7848a)) (q (w 0x2fa651185e4850b 0x148a2bec57d0ad5 0xb4c2f9452386be 0x15f60fb857c97d7) (w 0x27325f6c46b0ded 0x1bd24e6c7b51636 0x14ba5f7c3e707ca 0x11242e24bf18a9e))) (q (q (w 0x2fd602a886097e7 0x2fde0f7825d047d 0x1c025fcc0630e55 0x1f02090c8850242) (w 0x6644174bfb849a 0x2ff60d6897e905f 0x250c33b849b08a9 0x21fa24dc7f51196)) (q (w 0x1ba25ffc24b00ae 0x2392600c6f705b2 0xe7c2b548e5849a 0x1d443ff874a9807) (w 0x20543f847ff8e8e 0x197c4f64c0591d2 0x130425f866093db 0x130617089ec897f))))) (q (q (q (q (w 0x185a4f6c7e51431 0x2bac5314c079636 0x6ac14f4aeb8332 0xb941908186853f) (w 0x2862604c65f05c2 0xeac2524c0b8bfe 0x1b5c30b884f181b 0x1fc43d84c0f8976)) (q (w 0xad615a818e9823 0x1334609c0a7026d 0x221e44387a8982b 0x250260bc62f0465) (w 0x14245424c19849a 0x7260e4852a9837 0x3b260ec27b0c91 0x29ea000c0010c0a))) (q (q (w 0x23c00040ed8322 0x59c0b786e28003 0x307e1af89068c0b 0x175a290c1990a41) (w 0x63a610c2d908d6 0x1c5c3924c23864e 0x309616c87b48e2f 0x2752613c2d30bf1)) (q (w 0x87c09b4c2982ce 0x26ac3e8421f8656 0x6b429847d186b2 0x30ae204865a9357) (w 0x16422a835d08ad 0x1b64415846b00be 0x13dc0a08c0c80b3 0x213c02c84bb1196)))) (q (q (q (w 0x11ac30186d70d16 0xd7625e849080b3 0x2c62248c215031d 0x3740a244f78332) (w 0x5544f68680981b 0x2da439c435d86ba 0x2da620286ce93db 0x30b63b981e50f4d)) (q (w 0xcde3bb83370e7d 0x237a617c0630e59 0x6440ed415582aa 0x5740b686fc91bf) (w 0x1c0c5ee86fc9863 0x11b424d4c338e0e 0x30d61af879e8937 0x2c7261bc47d0ee9))) (q (q (w 0x1b8a58ec3e7165a 0x5960b286fb02d6 0x5ae389847d0f69 0x13f2596cc370e05) (w 0x11b43c24c379636 0x5ac61b4c398e26 0x1c9c0318a18986f 0x30ee236870a9433)) (q (w 0x58638781610e45 0x112c0544c3d882a 0x2ea2225c1350276 0x111c48c4ba98a26) (w 0xcde19b8790888f 0x30fe3bb80eb0f21 0x5565968155153d 0x310606180cb0011)))))) (q (q (q (q (q (w 0x1eaa621cb951625 0xa7a622c77703ca 0xf9c553429f8316 0x7fc2b64aa78d16) (w 0x21ae301886a988f 0x1ce2552caa50ed5 0x117445f4c4987ca 0x74c2954c4b803a)) (q (w 0x2c6c3ee4c4d8356 0x1c3c2368780989f 0xd541e2809298a3 0x4240a740938b06) (w 0x6d452a4c5380ca 0x30f44654a558012 0x21c1c38028987b 0x1a2c61b40298102))) (q (q (w 0x315602b86f6870f 0x2eaa111c2230791 0x97441843c9864e 0xc1619783049063) (w 0x2002181c32f0605 0x13b45314801865e 0x18ee26f863a94c7 0x2cfa5d5c1731779)) (q (w 0x13c442f4b3f8132 0x1b4614386d090bf 0x296a23cc4e308f1 0xccc36a44e3800a) (w 0x296e1998be08dab 0x3062417c339105d 0xcbc1844bbd8672 0x2e661978b988613)))) (q (q (q (w 0x1ad2320c3390c81 0x139c5cb46b58672 0x25061988940972f 0xc1a533c4f114cd) (w 0x137c33a4307865e 0x19d61978a6e89bf 0x2d024eac32f13a9 0x6245c24a6f8316)) (q (w 0x2dee2748b7a9683 0x2732309c4f10c25 0x144c2d544e189c2 0x2d7e04b8b5e939b) (w 0x2dda5c2c33b058d 0xccc3f84b77865e 0x2f8619d82c48fe3 0x1afa419c4e91065))) (q (q (w 0xccc60244e789ce 0x299e19e8a668d7f 0x2942575c33915d5 0xd544cc4c058082) (w 0x2666544842b087e 0x1b4a10cc219031d 0x1c60246d397de 0x12b414b81109833)) (q (w 0x298a088c5b30962 0x2eac0044c578cd2 0x139e28584e698b3 0x1c9a57acaf50ed1) (w 0x2c9c4354c5b81c2 0x317e1af878898bb 0x298a630c45713a6 0x1e8c62acc5507d2))))) (q (q (q (q (w 0x88459b4c638dee 0x319e06d883298cb 0x2262acc550ded 0x6c45914c698526) (w 0x1da4235876c98d7 0x1df4238870a8ed3 0x1e9458f87e098db 0x31be3d987850f56)) (q (w 0x1e1262ecc5d0f61 0x31ce3cd8c7188d6 0x1c7263ac50b0f55 0x15437c4a9f953e) (w 0x10842564c778e7e 0x31ee319880098f3 0x1cfa4b8c97106ad 0x30363bb8727181a))) (q (q (w 0x108408884d91231 0x307e2858c1e8223 0x1ebc3c0846b0f2d 0x31fe3b4877498fb) (w 0x63a640c4bd0f1d 0xe7c28a4c8383de 0x8fc4a78aba990b 0x19c5dc4c8796fa)) (q (w 0x6e60e581b89773 0x1c0a644c24d0459 0x1b4455b4c8b82da 0xa544758c8d8a2a) (w 0x323e27985ec91d7 0x21fa648c0b50e09 0xc54649c1dd063a 0x3f438a4c958636)))) (q (q (q (w 0x18ac1a44c97820e 0x1cd447987888c57 0x2d437d4c998ede 0x27043454c9b81e6) (w 0x90a4e0c4b709f2 0x1bf264ec31b059a 0x2a820aac0bd02aa 0x2f437e8b2d0f86)) (q (w 0x2e9e0fe8ba68f87 0xc6a581c9431605 0x1c5264fc1fb0526 0x1cd2650c16702ba) (w 0xc8429c4ca382ba 0xb9c5d182df10d6 0xd2a5d1c6030c9e 0x1f41f787c11812))) (q (q (w 0x2d7203ec6030c9e 0x19241f6842f0546 0x18ec1a388cb181e 0x12f461480e11776) (w 0x19bc301864f0646 0x250a1f6c32f0fea 0x20d43ff43ef865e 0x13cc432874509f2)) (q (w 0xccc64888ca8c77 0x61231dc4f30c76 0x7e441d8b9f016a 0x23ac559863a830b) (w 0x2c220c2c4f3030a 0x30dc34587850ce6 0x61405a87051756 0x6162798c8f11d6))))))))) (q (q (q (q (q (q (q (q (w 0x18ee19989250da9 0x1cfa0c2c1850e7d 0x1e120c2c1850192 0x1fd433b87b313a6) (w 0x6144758c71066a 0x2f437d46d58f22 0x250c23e80df0fff 0x61419a8ab31196)) (q (w 0x299c3aa46d58daa 0x27da584c185124b 0x2eee6278b5d80ce 0x90c11f81a315a9) (w 0x323c19a886100a2 0x2c240fc8b57030a 0x8fa0c2c7910daa 0x1ca236ac88d1722))) (q (q (w 0x31c44654b09926e 0x225abc4f3158a 0x16e41404b918186 0x22c2ce85a106de) (w 0x24285840f08a6 0x1eac3c287b30f4a 0x232c3ee84b90976 0x1b6435e87f50cee)) (q (w 0x13041a3428198e6 0x114c18e836f0f82 0x1e143d98b6d081e 0x232c3ee84b90976) (w 0x180c32787f50cee 0x2c243aa84f318e6 0x1cfa1b7c1851722 0x13060c28335126e)))) (q (q (q (w 0x22604c0c914ed 0x13cc1404c71993e 0xbe40c28c710982 0xd1a140c36f0582) (w 0x1ecc2db834b041a 0x21ac3ec864f0976 0xa021b7c6031196 0x3232140c1851722)) (q (w 0x130614a831b03f6 0x2fc389849b0e7d 0x2c240048785015e 0x61414084c11722) (w 0x2c7c27541858f22 0xc1a140c6770f66 0x15844a98213093a 0xb84172850b15c2))) (q (q (w 0x1ecc1b787ab0f4a 0x1b5c3538777188a 0x1cb21b7c8cb0976 0x1d546218c331746) (w 0x32405e87f50bfe 0x126e46584bb0972 0x1f0a275c0c91931 0x1f0e23e85b78192)) (q (w 0x17fc3e1849b09d5 0x12ec03e449b8fea 0x1ddc37c83370972 0x1fd446587dd0bfe) (w 0x1cfc02c833680fb 0x13ae05e871280b3 0x90453c8263031d 0x16d42d8828b059a))))) (q (q (q (q (w 0x242417386c9080a 0x2d43c28c7f0e06 0xcd439f80c900de 0x1cfa2d8c00709e6) (w 0x2e8c38980b511e6 0x1e9446584b90976 0xfba364c32f08d6 0x1e14064873f01d6)) (q (w 0x6160c287770d92 0x1fd42ff8bdd0e7d 0x1b260fe86d487df 0x1e1436ac0bd02d5) (w 0x26c2d947c388d6 0x1fd2479c009052e 0x8ea140c46b0502 0x1e42484c2630346))) (q (q (w 0x1c5284185830a 0x2ac45b68ae1808e 0x278e4f18b6c9613 0x2e425eec39f14a1) (w 0x11c64e4c3395fa 0x24e40038a510082 0x61419a873f1532 0x1e1458f845294a3)) (q (w 0x10143fa86771887 0x294446584b70962 0x2b8418b4a51830a 0x1c5ee4ae196da) (w 0x2f766048a5096db 0x1e943d98bd70f55 0x1014023831b04e2 0x12dc35e84b10966)))) (q (q (q (w 0x6145c888cb0db2 0x29446198bdd14a2 0x12d2528c7c3030a 0x11ac3c280c315d2) (w 0xd1c172895297af 0x156c2dc82fb03c6 0xe342ce85a10ac2 0xec425884b3080a)) (q (w 0x193c35e86a7096e 0x1b5c46587dd0a16 0x1ddc3d586030db2 0x161454687a50f66) (w 0x242118c4297bb 0x12c42598405073e 0x1fd44658677096e 0x6145288bdd151a))) (q (q (w 0x1dba528c7c3191e 0x224e0c4051382 0x2c7c3c248eb91d6 0x1fd433b845317bb) (w 0x1d0c3c2846b1867 0x2d7446c86ea9887 0xcbc3b78009008e 0x323c47587851866)) (q (w 0x23ac3c2846b1886 0x12cc20284270842 0x30ce0c28a510962 0xc54213892f1739) (w 0x2462621c29511d6 0x3240aa8515099a 0x17fc3c2842117ae 0x232c3fa846b08fa)))))) (q (q (q (q (q (w 0x12dc0c28a511886 0x310c3a181559866 0x2f5e0c28a511866 0x2fc0048c850b61) (w 0xcbc53b84b7096a 0x27043c245b19886 0xcbc2d8842118fe 0x6146218c8f09e6)) (q (w 0x29446198bd702aa 0x11ac23e8b0282ab 0x3f43948ab31196 0x232a0c2c0db020e) (w 0x3e439485b19566 0x2d5a4e0c0090206 0x270443288210666 0x6140aa84f31722))) (q (q (w 0x16dc3c2418582aa 0x1e42432c46b08fa 0x1fd42ff886506de 0x16140c287430eaa) (w 0x29dc6274185991e 0x554021810716ba 0x29da1b7cc8f030a 0x232a432c0090206)) (q (w 0x40c07c8ab314ee 0x1f0c0aa836f0012 0xdbc5468c6e86df 0x61401e82430322) (w 0x1cc23e1c1550086 0x1f94546814300fa 0x32405e8c370d26 0x2d741b780db0f86)))) (q (q (q (w 0x323c0aa8043030a 0x2f430483868f87 0x11f43c283878b6e 0x10c5ae87c308d6) (w 0xdbc647818502aa 0x220c2c15516d6 0x1f0e086836f821e 0x1ddc42a8c45060d)) (q (w 0x27045dd87549383 0x10c08480ff14ee 0x17c453b4a5181b6 0x8fc0288c0c96af) (w 0x1f04183824503ba 0x1fd43bb85ff10aa 0x2407d89c10eaa 0x36c5288b570be2))) (q (q (w 0x36c58145f18f86 0x42453b846b08fa 0x11ac3c280c30012 0x55464781850be2) (w 0x17c643c8b90830b 0x21e400480f90b61 0x17c44328c730a2e 0x145c0c2887909e6)) (q (w 0x43400445b182aa 0x55443c85b10be3 0x1e422d8c1850a2e 0x16c454687850502) (w 0x2a3424d87908503 0x1e4224dc2810b62 0x126c5ae80c900fa 0x10c2d88a8d0502))))) (q (q (q (q (w 0xe1a03ec155191e 0x11f43c2849b16ba 0x554021807d08d6 0x5545b585b1191e) (w 0x1cfc5e98c0c80fb 0x18540c3863504b6 0x1ec10382a305ca 0xc1c3e08649068e)) (q (w 0x193c2ff88551636 0x180c3fa87dd0eee 0x24045810501f6 0x145c43c8b5701b6) (w 0x11ac5c8878481f7 0x16c403e887901f6 0x5546478585030a 0x2d7433a407d8a2e))) (q (q (w 0x10c46e8ab681f7 0x238c04f81058012 0x1f40aa8295118e 0x3cc02c41858a2a) (w 0x1f940048ab30f4a 0x1d543c888cb0bca 0x1663c2846b0e86 0x10c07d425b812e)) (q (w 0x3ee53b800901e6 0x3ec00480431775 0x1e14235825b012e 0x3ee0c28155191e) (w 0x12e40798ba31605 0x232c4e087770f4a 0x1d0c06d8c0f0012 0x61422787910eaa)))) (q (q (q (w 0x16da12dc0fb02aa 0x1d0c07d85e50fca 0x61612d847d030a 0x1f40c2800711e5) (w 0x1b5462741858a2a 0x240218b5d1812 0x323c0c280fb02aa 0x27404f85b281f7)) (q (w 0x1f40aa80fb013b 0xdbc0aa40fb8a2a 0x2944004418581f6 0x3ec0c2878508d6) (w 0x4420c2cc8f02aa 0x2344463800901fe 0x3ec04e81850842 0x3ee0aa807d0a2a))) (q (q (w 0xcb40c58a811201 0x10c07e883d10ce 0x44614a8009008a 0x1f407d815500b2) (w 0x44202cc155012e 0x3241f741858186 0x1d0c3aa87910eee 0x1f407d8059030a)) (q (w 0x10c4f0405982aa 0x2dac0c2c045007a 0x323c0aa805904b7 0x2f744c9405981f6) (w 0x232c41584b7095a 0xa063c2846b0db2 0xd4c1b7c44511e1 0xa0421084ad09ba))))))) (q (q (q (q (q (q (w 0x10c07f856b0af2 0x4443a18009008a 0x3ec647815509e6 0x55404b805900fa) (w 0x323c0aa80fb04b6 0x5bc0b686e080b3 0x54405a88b700fb 0x1cfa07dc0bf0012)) (q (w 0x16407d811182ba 0x59c0b68c9a81f7 0x44402c41559272 0x16602c80fb02aa) (w 0x135207dc50b140d 0x8c5c1415589b2 0x19c4348c15010e 0x96e1328b5d0096))) (q (q (w 0x1e12140c4131855 0x202c5ad438789da 0x11f6278873e87df 0x126e264839b1345) (w 0x2992274c4e90f21 0x13c637c84ed8a6a 0x1d522bcc1f90635 0x10942d945b18486)) (q (w 0xe742564297852e 0x16de0b486f8873b 0x24c231ac2590df1 0x93411846758212) (w 0x1f0e47a84b28dab 0xe7446a48658212 0x2376126858a873b 0x23ce1c380c908f9)))) (q (q (q (w 0x23d63658043095d 0x209a14fc90b053d 0x252a485c2d90332 0x22b626c8919115a) (w 0x2882498c1990c6d 0x58c37049938216 0x24063847c9347 0x19d44e0c47d0182)) (q (w 0x13a444488a908fa 0x1d9a33ac88909fe 0x208a4f0c8f305b2 0x175443b858d0b72) (w 0x1f1c431853f0a7a 0xfa432886530bfa 0x1eac37c82590f96 0x5442f187b10f66))) (q (q (w 0x16e6444847d02f6 0x197c0c382750c6d 0x14ac2b885730322 0x14cc593853f0b1a) (w 0x194c2fe811710c6 0x9643e583e90c9e 0x1ecc3d587b10df2 0x178c2dc847708fe)) (q (w 0x222423e817b02a2 0x11f40bc87130a32 0x52c25844779112 0x1d9c23b842108ff) (w 0x23cc44485070bd6 0x22bc33a89e108fa 0x11f223bc7b51112 0x191c3bb447f88fe))))) (q (q (q (q (w 0xd5c26480db0216 0x1d9c4f087b30e4e 0x11f40ba815111e6 0x2224283847f0832) (w 0x11fc210867508ee 0x22bc33a88890a0e 0x11de27487b51112 0x14fe1aa841d11a9)) (q (w 0x1b8a23bc477070d 0x1e7a2dcc15f02d2 0x1bea323c7631262 0x5a438746519346) (w 0x2e1c413465f8dea 0x19d647987650ea6 0x194c43184ed0f61 0x13b637c85e30696))) (q (q (w 0x19d43aa890b0f49 0x209c0c8897f0486 0x12cc1d28047118a 0x5441a8814b029a) (w 0x17ac0bc812102f6 0x140c479847d0ece 0x11fc21085191112 0x12ca0a6c8890a06)) (q (w 0x11f4063814b15d2 0x19d608489628297 0x11fc211814b0299 0x222423b84e90a06) (w 0x536518847c8297 0x1e9223fcabb1381 0x117c51d87b509da 0x1c9c44d84b502be)))) (q (q (q (w 0x24629806f0082 0x534458847f0a32 0x31c05b81210e26 0x222426588f30bd6) (w 0x1ec20a6c47d0182 0xd2c32988630b16 0x6dc29785330b72 0x15ac2b785830312)) (q (w 0x226c01f845f0a2e 0x22c445084b51296 0x424629839f1076 0x53400481210e26) (w 0x132c06080c7016e 0x12140a585070bd6 0x11f447988890bc6 0xe1c274847706a2))) (q (q (w 0x53612c89448297 0x52a0dbca410f6d 0x11de5bf814b95da 0x1414437886508f9) (w 0xe1c0a5847d1112 0x22f20a5c47709d2 0x22340a74387820e 0x11f62dc865088ef)) (q (w 0x1e4223fc14b0c05 0x1e42242c7ab1066 0xeec1d044e998b6 0x1cc436787368743) (w 0x52c07584a289db 0x96416b896a8a0b 0x5fc0c087030dd6 0x247a0c0c14b02a2)))))) (q (q (q (q (q (w 0x5bc27d45e38296 0x20ba328c14b0f36 0x1d843ce86e380c6 0x1e523a9c14b0e6e) (w 0x5bc37647c782ba 0x208e0b786f28f97 0x1cda413c15d0e61 0x3941a748658f8e)) (q (w 0x20cc0a586cc90ef 0x1c1c0af871a9113 0x22be0ab86fa8e37 0x2062458c16d0e19) (w 0x2dc645481980ae 0x242e0ae88ca91e7 0x144c1e284d909b5 0xd4c26a491f9302))) (q (q (w 0x208c3ca493186a2 0x15c55384fa9047 0x1bba4a2c14b07ce 0x1f603e870902d2) (w 0x185a4b1cb6911e1 0x1e6c58d86f902de 0x2eac515496b8296 0x1be24b5c96b1347)) (q (w 0x19463cd8b1b0ca2 0x135c19784b712d5 0x20ca4b5c0c10bd6 0x66460b467d8cfa) (w 0x209c3c349c18296 0x144c1e2815493c3 0xf9c34f41559302 0xf3448b469f8296)))) (q (q (q (w 0x1b363668484879b 0x1f9442783cd066d 0xcbc2f286d70c2e 0x52c39f879105f2) (w 0x17ac3cd84b702ba 0x171a19bc96b0e7e 0x25444a643cd8542 0x241a4a8c14b12be)) (q (w 0x224b5c3590a12 0x26065c6814f007e 0x10bc1ee83e1069d 0x247c27486cc869f) (w 0x13a60a5832f096e 0x1b3c42789510f55 0x17a44a8c14b0dae 0x13442698971080a))) (q (q (w 0x1e4419784b709d2 0x207448b44e9866e 0x1d9a40ec14b02ba 0x52c3dc4a5185ae) (w 0x2a0605b87128f73 0x1a2c4748aa782da 0xe4c40e873f0f72 0x1e6c0aa83e50f56)) (q (w 0x1ec43c884b709d2 0x101449144e9866e 0x12dc561872711e2 0x52c2748791065e) (w 0x248e06089a2903b 0xe344a5896b08c1 0x141448b8485080a 0x1be4491873f01d6))))) (q (q (q (q (w 0x213c359869d14ca 0x2c9c36b86030db2 0x1e4419784b70f6a 0x17a40a587a50f62) (w 0x14162748337103a 0x52c25b8aa70c2d 0x2074481873e903b 0x1e6c47883e5080a)) (q (w 0xcbc25b85051262 0x13a419b87b10f22 0x52c30b43378296 0x14160a988ae89d3) (w 0x1e3240ec4ff066d 0x56439c48af87ca 0x52c46584150e1e 0x14545b4891882b3))) (q (q (w 0x2dc39f49038f56 0x12dc24a88cb02ba 0x24c43cd8463065e 0x52c40e8337088a) (w 0x122c47d8712922f 0x118c19784b7122e 0x52c19b881d0f36 0x1ea4477870c866f)) (q (w 0x1fd4367868f0f2a 0x2a84465481d8296 0x2072477c14b0f0e 0x2a8447d4917896e) (w 0x23ee0a587870e0e 0x1b3c458c8b10f29 0x23ee25b88fb122e 0x1ee647487b90d15)))) (q (q (q (w 0x328438e81530e65 0x25ae1268344922f 0x268e0a58c490c2d 0xd944bf801b1475) (w 0x4841a54aa78a26 0x2bb60a587c09577 0x23fa3a1c7430d9d 0x252247fc8e3052a)) (q (w 0x1ed24a4c14b0242 0x52c3d88767177a 0x1cfc5e58a189607 0x1b8250cc7270f56) (w 0x57c0b18009070e 0x325c45e85b8870f 0x4fc1c386fb0012 0x1bf40af8714870f))) (q (q (w 0x30406383868b73 0x141628285b8870f 0xc745108ab91089 0x3240638a911292) (w 0x1eac49d873e8b73 0x12dc54887270296 0x2d9c158832c8e2b 0x2862422c83d0362)) (q (w 0x2442287550e52 0x1c5406180cb052a 0x12dc19b87770b72 0x28822dcc4d70a06) (w 0x213c18e84a301b6 0x52c54886d71292 0x41447148458192 0x1c5414a83ef11d6)))))))) (q (q (q (q (q (q (q (w 0x23c42028425108a 0x1ddc56185b90a2a 0x13fc28184b7066e 0xe1c282410589ae) (w 0xcdc3bb84d7020a 0xe1e28184d6820b 0x1c9a2dcc14b0d99 0x2a4439f85b901be)) (q (w 0x41405b80bd096e 0x1c9c0a9873e820b 0x1b3619b87768b73 0x28aa240c43f0901) (w 0x1c56060856b03fe 0x21243aa80c91605 0x211626d83c50776 0x744530889d17d1))) (q (q (w 0x7740ff8009002a 0x23c4212856b0afa 0x1d541e383c10bd6 0x1b344248729070e) (w 0x120426d83c50776 0x41456184d7123e 0x211427f83878296 0x247c24086cd0bd6)) (q (w 0x211656184d7020a 0xe1a49dc1530e4d 0x211438a8505090e 0x136c1e283bb0d9a) (w 0x2b0c082891f0902 0xccc5c7410589ae 0x4160828790870f 0x1eaa136c26d0589)))) (q (q (q (w 0xb5c3b1448192c6 0x18c4e044db8e1e 0x1bc40cc86e88e2b 0x135c2f481048dd3) (w 0x135e0378048820b 0x1ff44f348458012 0x240fc80c90eea 0x2512422c5e7108a)) (q (w 0x1d54375876d0726 0x221432c491f8ee2 0xc543b3874104e2 0x211448f80c90bce) (w 0x25160a580c1018e 0x1d1c2f3833311dd 0x3040638945108a 0xcdc25b817102e6))) (q (q (w 0x49409781510742 0x4b608285eb025a 0x2472422c28f1905 0x26456348ef87ce) (w 0x25164c489d6923b 0x63a317c14b0c5d 0xda40f7828f10a2 0x24944a28317062a)) (q (w 0x49409687770e7e 0x41419b8151025e 0xb40298000825b 0x19ec1ea84a11066) (w 0xf9c27d868b0cce 0x23ba000c14b0726 0x20ec00440538296 0x3d40608b8d11df))))) (q (q (q (q (w 0x1cdc00086e492c7 0xc5c42283148003 0x2f45df8008908b 0x6c4065899d0186) (w 0x187c603879a93af 0x258c2f584b713ae 0x52c082812d0d9a 0x2b2442249e78bce)) (q (w 0xd1c06d831d128a 0x180c427864f1066 0x52c3ca86110dae 0x27d60d989f49433) (w 0x1214367847310ed 0x213c3d5873f0f6a 0x185c36b83dd07c2 0x187c50c85971196))) (q (q (w 0x16ba43bc14b096e 0x2bfc1858009084a 0x24bc0c781a7142a 0x20844a28329064e) (w 0x286613289f50bce 0x279e08286cd13ce 0x258c4f38a191005 0x4142f5812d0d9a)) (q (w 0x12dc2f5891e93cf 0x24fc4ba831a923f 0xca43b38741110a 0x53c51080c9016e) (w 0x301a4bac14b01ea 0x19f43794a198296 0x19f60a5869f028a 0x25d43948a190f35)))) (q (q (q (w 0x12dc48f85eb0bce 0x279c0968105066e 0x247e40487d68d3f 0x25d607a8b8d1756) (w 0x12841ea834f09f1 0x182442786690d16 0xd3e0a5860b0c1e 0x1d54250ca670e7d)) (q (w 0x1a7c36689751457 0x1a7e4f38105025a 0x1fbc4d98043175d 0x1a7e34f87909573) (w 0x1db40ae88f30e59 0x25d405b807c91e7 0xa1422283cc9587 0x9c40cb84610b5e))) (q (q (w 0xf6432c82c706b2 0x2b0c399806301d2 0x17ec33484051066 0x1b6436d86cf109e) (w 0x1d7430883930dae 0x23cc2cb84b70f2a 0x52c3a087550bd6 0x1a7c2f58ac2879b)) (q (w 0x444082812d13ce 0xcdc2f588f3079a 0x41409689e70d3e 0x200c0ea8868879b) (w 0x63c0648a6f039e 0xc9c19487d70636 0xa540658ab90256 0x1a7c09688f3079a)))))) (q (q (q (q (q (w 0xcdc08289e70bd6 0x209c4ba87ca879b 0x179c1e6876b0f0e 0x4b44f3869f0bd6) (w 0x1ff2096c105066e 0x12dc3b886cf1812 0x1c41318ba0879b 0x258c0978945108a)) (q (w 0x29dc367444581ea 0x99443b469f8f2a 0x111434f844f1432 0xcdc2f58105079a) (w 0x145426c8919080a 0x207a34fc4b7025a 0x1a7a260c4c107de 0xf3422284c10c3e))) (q (q (w 0x24642028425020a 0x4b428a84d9066e 0x13b436787c6879b 0x1114260861f09db) (w 0x12dc2f583cd11e6 0x10942028105066e 0x4b428a84d91232 0x11163a18770879b)) (q (w 0x23fc3a080b71039 0x1ca448144c18a2a 0x145448c84050982 0x101405b88fa8983) (w 0x23fc3a084c109da 0x10141e684450bd6 0x136419b84b71232 0x1e52096c12d0a2a)))) (q (q (q (w 0x9c444c43cd8d9e 0x23c42d985fb1436 0x1d741e684050db2 0xf360a585150f26) (w 0x1e4c3ae86e30e65 0x179c09644458296 0x2d0c4b8412d8f22 0x23ba260c4d109a6)) (q (w 0x2542276c0f5018e 0x101426984d1096e 0x25c420289508d3f 0x12dc4eb84ff1522) (w 0x1a7a27fc4d309a2 0x1f3c5e7469f8e82 0x21a444e8a61045e 0x29bc1688b9b03aa))) (q (q (w 0x1d5418d818f03ba 0xc741938329025e 0x310455c872901fa 0x16a434f80cb0192) (w 0x2542260c4ff0982 0x13fc26984b70e82 0x13442608919080a 0x238c4978ab889ff)) (q (w 0x130626084ff0196 0x13fe4c48baf1289 0x4b43bb84c10bd9 0x1e9a260c337020a) (w 0x4bc27f469f87ca 0x13b606080c709da 0x144045834f028d 0x98442e82410012))))) (q (q (q (q (w 0x52c39c80530dea 0x1e0c2cb844f0f72 0xbd401080d880a7 0x14c4018c31069f) (w 0xca4097818f0f36 0x118427f85270262 0x17a425b89b511f2 0xafc0c7405389da)) (q (w 0x49c0f785df0a9e 0xc541898369100e 0x49e2d185a909fe 0x236c2a78b650011) (w 0xca418d818f03f2 0x16a4093812b064e 0x187c0294127884a 0x14e3bb812709da))) (q (q (w 0x135a276c369100d 0xc2c06684d781ea 0xa6427684ff0012 0x17642ee83c70b5e) (w 0x49c029848b1342 0x176c4ce40538eee 0x49c0298b9d0362 0x19f400040538eee)) (q (w 0x168e0d38bf0824f 0x176e1b481b30a61 0x13fc1948ae5031d 0x1ddc0298a130bb6) (w 0x130409683a1066e 0x3f44044053820a 0x1bba33ec313062e 0x8bc02b86f50d7e)))) (q (q (q (w 0x22741a5864f0f9e 0x2b1c2258bab02a2 0x16942f082d105ea 0x80c07e883d0072) (w 0x1d544da818f167e 0x22371c1dd0e82 0x1b8c0fa88091766 0x149447c8ab90cfa)) (q (w 0x17a4029877708c2 0x12dc19b812d020a 0x241438645258982 0x1a9450387610f4e) (w 0x13e4349868b0cae 0x112c0ee81510f36 0x142400480fd062e 0x283a33ec14b08c6))) (q (q (w 0x1a7a33ec67d01f2 0x52c1ec83d70726 0x2ae433e87548d3f 0x122c4da85e9096e) (w 0x1e6a33ec9a1078e 0x20c4018a61024e 0x46c25b80db024a 0x1f94589873e824f)) (q (w 0x5443cd84f90d26 0x4c3aa81270896 0x32c00a8741018e 0xe0c1e3867d000a) (w 0x1494231848b1342 0x17a40298777136a 0xcdc09681050982 0xc52093c14b096e))))))) (q (q (q (q (q (q (w 0x439943839042 0x200c53087e5028a 0x49425180830d02 0x52c08d84b701b6) (w 0x31c00a8013062a 0xe0c06587410eaa 0x16a426a83c1078e 0x1ddc0938405087e)) (q (w 0x41426085e900a6 0x195c1a24013866e 0xd64168869f0cda 0x16a42d284610bc2) (w 0x24fc5d5831b113a 0x3040a7800900a2 0x1f5a092c7550f36 0x49e563891d000e))) (q (q (w 0x74444e8a6110fd 0xc6c1e081dd007e 0x10fc2d4800909aa 0xcdc3bb8127084a) (w 0x49e3cd8c310eaa 0x22744018a611929 0x178406c85a50042 0x1d54092812705ea)) (q (w 0xcdc3bb854f0e82 0x2abc0d582ce8043 0x1ddc0108125852a 0x2eac3694021866e) (w 0x49e0a580c10012 0x7741c1ca070f55 0x13e434586a50636 0xa6406645258296)))) (q (q (q (w 0x14240938c310a4a 0x84231848b0f36 0x4c4099812b063a 0x63c0928741025e) (w 0x1ddc0098329064e 0xcdc09681050bd2 0x8602984c1096e 0x841b481ad0a5d)) (q (w 0xc9c194818f0a9e 0x130419b87770026 0x32c55c4013820a 0xe4c53488188043) (w 0x52c3ca87970dde 0x8b416888de824b 0x1a4c32b86330696 0x153c0928bef0bc6))) (q (q (w 0x20240ee81f5031e 0x544135889d004e 0x28840b98315062e 0x49e3aa80f5016e) (w 0x7d4092817d03a1 0x2406681dd007e 0x9344108a0f062e 0x4963a087550f2e)) (q (w 0x2b1c2d381c90bc1 0x217c00041c98a9e 0x72c461889d1006 0x153c2958191038e) (w 0x202401f81f5031e 0x12dc4108315062e 0x49450985e90236 0x284c1e383c1024e))))) (q (q (q (q (w 0x1d5425b85e90eee 0x287c29840018e82 0x84000800306d2 0x52c40b40018eee) (w 0x22743cd8bef00fa 0x24fc18d88091756 0x863aa80b7029e 0xfc5ff81d10df1)) (q (w 0xd3c03b412583ba 0x1c18d80490392 0x49640181248393 0x63c0e4803f03a2) (w 0x843aa8a13123e 0x86194831d0e82 0x284c010890d031d 0x153c29640218652))) (q (q (w 0xc1b4818f143e 0x4c4194812f0042 0xf1c1e080010256 0x12dc2f487771426) (w 0x86410891e8003 0x1ccc12680630f89 0x7260a587971436 0xd3e0a58b130e71)) (q (w 0x112c0a881590391 0x284c0108821000e 0x2ae423187410eaa 0x2ae43a081270916) (w 0x55c0e440219426 0x564093c7330e12 0x32c3a08755018e 0xf1c2f484b70042)))) (q (q (q (w 0x1942010c48b08c6 0x64411886310d1e 0x63c44e854f0a5a 0x247c028845d1756) (w 0x7263aa8a13029e 0x195c3f28387069d 0x49c61884f90d26 0x118c3a087550392)) (q (w 0x231a0e4c14b0916 0x6b4296434f927a 0x7241b4818f0a9e 0x4ac194812f069e) (w 0x284c0008021063a 0x4c26c84d50eee 0x13042f4893100a6 0xe840828337096e))) (q (q (w 0x240a000c791025a 0x13fc1f78bb10c3e 0x145426c8777096e 0x4e19b81050002) (w 0x24bc4718a911205 0x8628a84d9096e 0x14e3a9824d0f4d 0x1ca447f87550d9e)) (q (w 0x845d884b70026 0x136448c84050eee 0xcdc09680010a2a 0x4b42f64013820a) (w 0x17a4009c7910026 0x21b40fc84d68043 0x10543cd41c9818e 0xd3e30f84630f62)))))) (q (q (q (q (q (w 0x120220ac61f0d9d 0xe840e4861f069e 0x136426a83c71262 0xcdc3bb80210a2a) (w 0x12dc082812d0002 0x1e9c4588b4e8393 0x10140a586cf0fea 0x16aa1d0c8f1069f)) (q (w 0x2dc1d085d9069e 0x122c0ac434f8a2a 0x105420288f108c6 0x1d541e6834f00a6) (w 0x4c25b81c90e82 0x4b400080211262 0x4ac421831a8027 0x14e14a80cb1572))) (q (q (w 0x4bc04481250635 0x6e40c480fd063a 0x2d1448080091572 0xa5459880cb133a) (w 0x145414b80530eaa 0x4b43bb80130192 0xf1c1e08337020a 0x145426c802109aa)) (q (w 0xdba000c7910002 0x20ec4c34013887e 0x285a010c0f5018e 0x4961a38245063a) (w 0xc4c47c85a91419 0x4b60fd84ff1312 0x16a448e802501b1 0xc6c0c78b7900a6)))) (q (q (q (w 0x4c41948a4b1396 0x84096812b064e 0x17ac45483570a06 0x7ec08284d109a6) (w 0xeec42440218002 0x4c26a4025878a 0x844988155004a 0x22b2010c6cd0002)) (q (w 0x1b52029c513154e 0x1cf43d78b8700c6 0x22144c0826c825b 0x3d405b80c10ece) (w 0xc6c09583128263 0x18c138823303ba 0x1d8c39c86470332 0x2c4004412b8f3e))) (q (q (w 0x147c13480bb02b3 0x262c1d1894b0a12 0xb645de8345063a 0x180c3278001020a) (w 0x52c12686d90d3a 0x134c366812b0ece 0x209436c85fb0eaa 0x842f580530db6)) (q (w 0x4b40a581050002 0x14c36d88250eaa 0x52c00080210bd6 0x1b642fd85030262) (w 0x843a081050d9a 0x208447540538296 0x14c5d480c30196 0x14e3668001020a))))) (q (q (q (q (w 0xd1c12280871005 0x2ec0904087868a 0x31c18e812f010e 0x2406d8015062a) (w 0x101421285a90946 0x1b5c42784b711e2 0x21e0a586030c9e 0x25040cc8ca30889)) (q (w 0x14cc2ca82451486 0x4ae0a582d910d6 0x4ac3cc890b0e79 0x118c24a80b70ece) (w 0x52c00984b7010e 0x15ac2b381dd03fe 0xf041e283c70776 0x1b34082801309aa))) (q (q (w 0x843a087551262 0x17b4000805302aa 0x7fc620402180a6 0xf141dd856b010f) (w 0x554498801309aa 0x1b3402980210002 0x8bc44f84a28043 0x179436b8633109e)) (q (w 0x17a401040538296 0x1dcc47988e88257 0x1ff4301868b0bce 0x8419b84b70eda) (w 0x1f02096c14b0256 0x245d5889b00fa 0xc5c4e5831d018e 0x2cfa098c14b01ea)))) (q (q (q (w 0x31c0a78009025e 0x6643b141b981ea 0x8bc12681c98f3e 0x7fc0dc80510466) (w 0x18cc3aa813103ba 0x4c63a0814b0bca 0x1ce20dcc0631081 0x9b63cf87630e2a)) (q (w 0x185c530815103a1 0xf940a5875500a6 0x31c136824d088a 0x10942d48009002a) (w 0x1d043aa88f1080a 0x23a2029c1ff03ba 0x93461889a30372 0x122c098826d024e))) (q (q (w 0x1d043aa84b700a6 0x15f42b3856b03ba 0x41409680250bce 0xf1c1e283c10042) (w 0x55400984d50776 0x8609589310002 0xeec2b580870d99 0x24c400984d5078a)) (q (w 0x84000812b02aa 0x860fe8c408003 0x2c4a000c0010f21 0x1f12012c14b1052) (w 0x14e0a5805504b2 0x1cf2043c1250695 0x2332082c79902ba 0x10c3f741258296)))))))))) (q (q (q (q (q (w 0x4c56f41279366 0x2652095c00111e2 0x50a096c9eb1686 0x52c0a341318296) (w 0x51e0a584528287 0x13e20aac14b09f9 0x52c0a241b98296 0x5260a58148828b)) (q (w 0x13ea0e8c14b0949 0x52c22b42978296 0xd3e0a58458866f 0x129a1b7c14b08a9) (w 0x52c40243a18296 0xf060a583d48777 0xf4a1e2c14b07ad 0x52c1ec43cd8296))) (q (q (w 0xf560a5880e87a7 0x1f121ebc14b10c1 0x52c30643d98296 0x10fe0a588ca882b) (w 0x23da222c14b0cb1 0x52c3ec444b8296 0x11560a585e488a7 0x1b5a22bc14b0db1)) (q (w 0x52c3fa44598296 0x12060a586da88bb 0x250a184c14b0611 0x52c2e8448b8296) (w 0x128e0a58662892b 0x25ca252c14b17bd 0x52c3ee44a78296 0x134e0a587e08983)))) (q (q (q (w 0x2b0226ac14b0b39 0x52c4ea44d78296 0x13ee0a5864889f3 0xe2227ec14b1281) (w 0x52c44b43898296 0x140e0a58a4289ff 0x2baa28fc14b105d 0x52c18345258296)) (q (w 0x14b60a58bf4860f 0x2ef22bec14b1851 0x52c5fd459d8296 0x17460a58c1c8b4f) (w 0x31822ecc14b18b9 0x52c61b45e38296 0x180e0a5886a8bcb 0x162306c14b1879))) (q (q (w 0x52c31d40598296 0x187e0a58bc48c2f 0xfb2318c14b1625 0x54121414b8296) (w 0xfb614982cd0012 0x117231dc0151529 0x8fc3aa46479816 0x194633b83368c93)) (q (w 0xd3a32cc82d069d 0x5c0dd466386be 0xe4c5cb877e8cfb 0x1a7e02a81428d03) (w 0x4b2352c04b026d 0x11ec330412d8996 0x20540aa447588ea 0x1b4e56d87548d9b))))) (q (q (q (q (w 0xe1c1a382d1048a 0x7cc28c46d58692 0x9744fa823b14f6 0xa5c1db858c83e7) (w 0xfae1f5868b0d66 0xa5a36bc0630789 0x51236cc3dd0976 0x4045aa46db81ba)) (q (w 0x1c563fb81428dc7 0x1ca60018007019d 0x196a3a0c3e502a9 0x8b23a1c431011e) (w 0x1f940a141bf837e 0x152c1768978845b 0x213414b47538356 0x15d60f285748f73))) (q (q (w 0x6823e0c1c50a85 0x18c0a441bf837e 0x1f1e2ff845c8f8b 0x1bc4fe47cb8292) (w 0x1f7608389e48fb3 0x160c11182210279 0x1f860038b208447 0x22523fac47f179d)) (q (w 0xf9436647f783f6 0xccc2d346cd8fe2 0x1ff60f283088b4f 0x2cda402c84d0789) (w 0xa4c5ac480f8bce 0xa4c1878998902f 0x20760868abe9033 0x18ee3f588190c75)))) (q (q (w 0x7e45478895031d 0x207e0d885309033 0x15ee2b4857b1495 0x492413ca27047d) (w 0x103c1d04829881e 0x21061188754905f 0x213633687e50289 0xdba42fc2d70eb9)) (q (w 0x1c1d1482d905a 0x213642683c090c3 0x1d5a435c47f1319 0x21de5cc876f0a3e) (w 0xa5a43fc40f069d 0x897896e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619799),(9,1035949424760234184),(15,8560329705972183711912),(16,1058464122214408363),(18,18740416487086828256755743),(20,435805674616520401644369838214),(39,918845935957803149),(41,508937546366181393),(44,9150620989088540336225),(58,648596970684858415),(59,95668115996815),(60,1540284404713799705),(62,123155504037921),(67,96720965439677298788204576),(72,34457448261756137867935784),(73,594282854058195322348644794508),(78,133605830647955),(85,121508719665298),(113,1751932692720738310),(118,1040455773098917927),(119,27202970889757340920266758),(120,87421711769734),(125,13355960682153648021546),(130,1117015863494377505),(136,10603995169),(138,981886983952629915),(139,3383607),(143,386576056749472643801173466243810168381466),(144,136351656902713),(146,414381199000584218),(147,1094478076094898315),(149,8486497689285307326664),(150,8929264586899236511901),(152,1288063580436160538),(161,1288063580436160526),(162,10551816850933027127310),(163,1540279456911474758),(164,1288063580369010702),(165,4169401059853952352285),(166,202317723697169),(170,1585320401054597152),(172,118207768772742),(176,8855139800492855271457),(178,702645114417979425),(181,136349643186265),(192,557129238669591922963502260255),(194,1085496714557874315),(195,222104838832168),(208,50180425800181033961131493015947657256),(219,73450766923757856256327884),(220,1585320401323098144),(223,50180425800181940729301195231133532202),(228,8855473083357954695207),(232,1558296054712582170),(243,32340684347767820887670790),(244,17531121683048928624328710),(245,32038452888361113923944458),(249,73148535446313658018480273),(256,8707921672960638042284),(258,1053944579802652841),(263,9150404803109803728950),(268,130304208887976),(270,1080993118353236138),(271,544750745893543643508466991252),(273,72544293924472767756083348),(278,1950092725659623438),(284,792729753094307879),(286,792729752825872427),(301,4888602985113667842125120987603083),(308,1035914785915191329),(309,131953275027600),(310,594280738806936846277338849322),(320,34759827421229969580310534),(321,1013431426891849943),(322,34456525915544701768908806),(324,828762948898177171),(331,1585320401323032608),(335,8929264587446643253417),(340,1058448728716075162),(341,113652751966364216383438932),(344,103916131229862),(346,134702188298408),(367,1441184319908610073),(385,1414163272303001642),(386,1414163272303001626),(387,32989308600346),(388,32438948806682),(411,188022394642502),(423,188022327492678),(429,3357699280767241740306),(430,32342344752903283108192270),(432,33853797224871843798024232),(439,188022394642514),(447,1094502817254269082),(449,1630431714545983530),(451,1441214007192444960),(452,3473467),(462,1053963273782313099),(464,1558295504352788506),(474,94018647244934),(477,1020099166546597742856253079584),(478,129207784546474),(480,183623811153934),(481,131957301846188),(482,183623811121166),(484,102816485187731),(486,183623811153990),(489,183623408467982),(490,270242368069033998),(491,34087008198670),(492,252227969559552014),(501,15200626076826045120544),(502,6899906540717217235082),(503,9150679559526753427591),(506,132505379938449),(512,131956429430928),(513,13577348635934797389872),(522,2066283061724913590286),(537,112443752355270242096021554),(540,1094503917571096746),(543,436899747295903776),(544,7859263338288086687922),(546,34088619008050),(547,1117026313419038930),(549,544969643463688217),(553,544999332492329016),(554,3539006),(555,3440702),(556,3407934),(558,3506238),(570,1837521980254421017),(571,8670987616130876784779),(572,1585333595798052896),(574,85772108693537),(575,3383358),(576,3473470),(578,1558374128561127450),(581,34087008198682),(582,123709622419609),(584,98967926169768),(586,183624683593798),(589,71032730844111107171762350),(592,10603585568),(593,826975986097646090927729082438),(594,3383355),(595,4464548965583262547993),(607,1837521980522823709),(608,436897547735777312),(612,1058469622188712090),(617,4243233078742872473638),(618,522480785270915134),(619,53330005327897),(620,133605831188693),(621,1080963976328511545),(623,34760196396652087829258272),(624,12987624799770459693088),(625,134156727246986),(626,1585320401054597151),(627,34760565381073157921366066),(628,436899746759032864),(629,14429904920),(630,1044962121572802695),(631,10551929453568162258958),(632,1657403835830640743),(635,108203104088588605979025455),(636,32438814507037),(637,32989308665882),(638,66524144861216),(639,481918149437308975),(641,279249568330498086),(642,86871888822305),(655,463901001410535438),(656,13208337187767973240879),(657,13208332681419566800943),(658,31133049948863736691679246),(662,34087008198673),(668,36573880323514957748928556),(671,1094503367077224661),(673,36271648864101102147436584),(675,136904835915888),(686,1914089222441812010),(698,110016271317445334008168491),(700,842270998598467723),(701,8670987630975223414938),(702,436883252675215389),(718,544997681010171936),(721,1121523314097250473),(723,62126433886240),(728,93469629595694),(731,9663946777),(732,10604478497),(734,11585073225236054728730),(738,1103498469489172659),(743,111225640025567413313937456),(744,517946946456313882),(748,74962256289156830071341112),(749,1040455773166362759),(753,12618608894186114187351),(754,12987624804171660402720),(759,213856219643910),(760,986391133134340230),(761,213308745809960),(762,222652312666118),(763,224851335921670),(764,224853617901608),(765,3449143),(766,34155991687202664580775968),(767,3514655),(768,3547451),(769,544992735422562360),(770,85771571437601),(771,3514653),(772,3383583),(774,72541305245629223711473726),(776,1117015865104793657),(777,279240771163602961),(778,216057524879400),(779,30789479956497),(780,220455571390504),(781,3187043),(782,3186983),(783,508960090112901152),(784,32038674276311596202786826),(786,218258695880776),(787,181974812164168),(789,18740564029514220810059808),(790,2548015),(791,2482238),(792,1288063581442801695),(793,3547439),(794,9664602161),(795,1396182408629731366),(796,103916399558813),(797,329429723136751744775678534628627398606983),(798,2629943),(799,1044962120432017583),(800,3837386676579871416367),(801,2810167),(802,3547447),(803,3357586662186302021646),(804,96768432914478),(805,13872496542762679066649),(806,10551929453568162258970),(808,235851150450758),(811,3547457),(812,157785757728838),(813,3099395317538511470598),(814,3285347),(815,1080947483117223969),(816,224306009833544),(817,188023401275474),(818,56831271429371022594851252093598662687),(819,3383631),(820,3481935),(821,3514703),(823,3514715),(824,186368428949510),(825,3383639),(826,1058466873409265803),(827,3514711),(829,3383643),(830,1035927981128999055),(831,986403780672577675),(832,827014676889547573699134709774),(834,3431499767861029175324),(836,396364600662482975),(839,3514721),(840,1824024375511933004),(842,391858252256100383),(843,12322906983029065572432),(846,3449191),(847,1288063580436160529),(848,990912328102273183),(850,66496823744058005491163275),(851,3416427),(852,3481963),(856,1558304301049856026),(858,4169211886128809115673),(859,103915594293390),(861,3416435),(862,3449203),(863,4169401060403506962464),(866,11806195462790361382941),(868,129207784300683),(869,8633913992245169733770),(870,4169401058204483706912),(871,481935743771099198),(872,8966135536155247419546),(873,1040432681274703918),(874,96722588789153246166351904),(875,1504246260704862239),(876,1585320401255899168),(877,86440483764441098257408014),(878,4243215057748501389374),(879,963870386017157263),(881,8080516178031825715357),(883,95667176218673),(884,8486322008206566809616),(898,1117015867252736089),(906,18740121303150102703235086),(907,1116992773615460380),(909,981870490875019297),(916,117658348617867),(928,1585329197751664672),(929,28110587807869520008265734),(937,72846303851798961763590289),(940,9150548930945954291766),(948,8265105217604838694970),(961,15704219723),(976,8929260079443331440723),(987,1094495120471548102),(988,1508759207657734176),(989,2629919),(990,9150621011627119288416),(991,9150621011629736509529),(992,36271648864101102483046444),(993,8117553768722198642827),(994,1288063581442793498),(995,2351166),(996,36574175471422334782791712),(997,34086941048846),(998,1094503917638443206),(999,3383599),(1000,111229698818183583327068231),(1001,13872496542763753201752),(1002,2892063),(1003,8633918497494601515146),(1004,8892118868581959327883),(1005,12618090908207934595091),(1006,1058448728715944075),(1007,3481959),(1008,96768768565387),(1009,74962367014719950362837190),(1010,3547423),(1011,4021867640762111950892),(1012,4021867631414115401768),(1013,1058448728514674830),(1014,91277699689437103546294314),(1015,1094478076094898346),(1016,1441214006924009504),(1017,8855419025868775497821),(1018,34088887451696),(1019,1058448728514699406),(1020,1080949679992578107),(1021,1094478076094701715),(1022,481917599077490714),(1023,968374535667810328),(1024,11142315338119512449038),(1025,123155906691105),(1026,194069171585038),(1027,1044962120431952007),(1028,1094477525801844870),(1029,9150679559526753444023),(1030,1044962122311065775),(1031,1121525514999529642),(1032,716152614698401838),(1033,1441184870067208224),(1034,2892097),(1035,102816619511955),(1036,6899893027717902352523),(1037,707150362641645626),(1038,1053962721878499466),(1039,1040455772025577647),(1040,102814874558598),(1041,1053965467771551777),(1042,3481903),(1043,6973675500414187045006),(1044,4243165518152533000218),(1045,3449175),(1046,157785824878674),(1047,12765664862997775466522),(1048,96218878451851),(1049,1558304301117038618),(1050,2892119),(1051,842260551895761030),(1052,213310893555784),(1053,788217906391629963),(1054,103366643826827),(1055,842270997591875723),(1056,11142617080943813640206),(1057,842269349062525062),(1058,8965964399368870363290),(1059,102815008776326),(1060,1062978718233223343),(1061,1094504467595583658),(1062,24181246789656263671365646),(1063,3416411),(1064,1085494517078286505),(1065,1040432130981970062),(1066,10469482555),(1067,1035930179346415677),(1068,13208413754460270542886),(1069,8634085096041432768608),(1070,842269899086766219),(1071,1008906378532036633),(1072,119860459298963),(1073,3481969),(1074,1053965468711075873),(1075,129206173802669),(1076,6494024117452704669832),(1077,34088618950688),(1078,118208171425926),(1079,14429708426),(1080,102816753819802),(1081,17833685210871661313736710),(1082,136355885252797),(1083,747786514375157185341655736334),(1084,129207784136843),(1085,91277847263391892178780174),(1086,1117021357562339383),(1087,1540294300586926150),(1088,120960977551507),(1089,1008927826727501980),(1090,136349642858551),(1091,9150639005139001606187),(1092,481935743770935322),(1093,990912328639144095),(1094,129207784038539),(1095,11806461176817576706080),(1096,13872496541113814548536),(1097,990912328639144083),(1098,96218677321870),(1099,1585388571379499040),(1101,131953073455153),(1102,131951059410991),(1104,1094495120404332698),(1105,121510599155912),(1106,120410617782426),(1107,1080963428250878096),(1108,123709622509772),(1109,136351858401432),(1111,1080983763846643793),(1112,1053965468308422689),(1113,1058442130840871051),(1114,116008879734918),(1115,720663361889640587),(1116,100617260679225),(1117,1094477526070542490),(1118,1013397337668722827),(1119,119311374540934),(1120,1094498968963555482),(1122,1080957378722119729),(1123,1094498968359362743),(1124,27506272503542194532073478),(1127,1053958323832209555),(1128,120407194820742),(1129,127007620407462),(1130,1053963273782313164),(1131,986391685037965471),(1132,3800466176732372926481),(1134,1657386792527921199),(1136,1693419987324829721),(1137,1099011914909311159),(1138,1657386792527863855),(1139,986376289995956366),(1140,1585329197751697440),(1142,6863017558368784269427),(1144,1035946675981140168),(1146,38884381549102805915778324874065657998),(1148,118761685926023),(1150,1950092727203282982),(1154,11806425144171730042905),(1155,13208413754460270772294),(1156,1085468127255675049),(1158,1121523315976364201),(1159,1121529913046130869),(1160,8966176093294126874824),(1161,1044962122311344342),(1162,8929282601297611768013),(1163,123155906789409),(1164,1117026313418997970),(1165,7464226349789387355817909219360840),(1167,73450877460084016599351430),(1168,1062978719844090060),(1169,118208171581585),(1170,11677204511),(1171,12322934004627232448586),(1172,12013617286),(1173,10551816850933027127313),(1174,128657558593683),(1177,133605831123122),(1178,3210111812980367835146),(1179,100615985381510),(1180,12282224778),(1181,10469253151),(1187,1950092727538876448),(1188,9150404799259163983904),(1189,1080993118353596618),(1190,8966198612941531087050),(1191,792729753094414482),(1193,4132561606655254822952),(1194,11806353090426855424025),(1195,8929206035155875692742),(1196,1085494518957662409),(1197,1121523315976626377),(1198,8966203116541158547657),(1199,9150679564477508780242),(1200,1094504467595583690),(1202,1058466873409249419),(1203,14161100934),(1204,1085496717980950733),(1205,11806425148020893351983),(1206,1630361895557636173),(1207,198465338834984),(1211,8966104026352293486731),(1213,87421443195014),(1214,1058470172011749515),(1215,127008761258150),(1217,73146911988722182323912850),(1218,8929066404872709161106),(1223,8929215044004330766538),(1224,127558852821063),(1225,986391685037818015),(1227,120960977158219),(1228,73148646149317537614151818),(1229,73148646153823890047664332),(1230,1094477526137757862),(1231,121510733349021),(1232,136903762043084),(1234,136903761952921),(1235,990912328638898323),(1236,8929070911221921120426),(1237,1040455772025462919),(1238,134706416558269),(1239,1094498968963309715),(1240,986403230916870298),(1241,1094478076094898330),(1242,1121529911972421813),(1243,8670987639222433071242),(1244,33851841631294956146851856),(1245,8929066404873044705419),(1246,1121530463204868153),(1247,986399382491603098),(1248,3800308532600788828174),(1249,224857711607857),(1250,127006881923177),(1251,1121529913046376658),(1252,1121529913046393045),(1253,1094477525197996179),(1254,1099011915513651410),(1255,1094495670428213395),(1256,9150666051479267909830),(1257,1540294300586934359),(1260,9150688574425945243852),(1261,14161338506),(1262,68613440138143526198296711),(1263,98967926177959),(1264,1008926173902356513),(1265,6936818045462168944774),(1268,1842004685268148230),(1269,123709890822301),(1270,8855148803289835233310),(1271,986403780672577695),(1272,851283146058317978),(1273,102816485294234),(1274,1040428282691068039),(1275,1085463728873414798),(1276,1058449279075868826),(1277,1094503917571219669),(1279,1085463728604979342),(1280,1085494518957334697),(1281,1013397337870123150),(1282,1013412731167154318),(1283,1630361895557619754),(1284,1544801199621603384),(1285,8670987648019666911370),(1286,8670987648018593210506),(1287,1094478076094660755),(1288,8966176092743431536844),(1289,1121529913046163637),(1290,1040428282691272873),(1294,127008761233447),(1295,972895730300936330),(1296,846779545021571226),(1297,15975159617400802197518),(1298,103915862720668),(1299,103915862761628),(1300,842273747042099354),(1301,11678236704),(1302,8966135548799832473746),(1303,8633913992245169840270),(1304,986375739971616902),(1305,1094498968963571890),(1306,1094498968963571893),(1307,73450582456316567458594962),(1308,12322888965331752443921),(1309,8523413684433464967302),(1310,131957301944492),(1311,1040450824424702118),(1312,1040449725651321031),(1314,11437499272096421175334),(1315,8744666513181148037259),(1316,8855495625552529277082),(1317,8855495625550381531290),(1318,127008760782983),(1319,127008760971399),(1320,12214280217),(1321,117659959230603),(1322,8523224525001234464906),(1323,1089992620221554834),(1324,8486511180284925698087),(1325,11806461172968749006865),(1326,87421443260554),(1327,10671562890),(1328,86871082655759),(1329,1504258906229702670),(1330,202317723664401),(1331,3154378783),(1332,1008885488952279121),(1333,8855274911783164182555),(1334,1085496717980573866),(1335,74962366987671961165291689),(1336,986391134678106271),(1337,846779545692659851),(1338,111227005224253652019314718),(1339,1294399),(1340,8892118868581690892434),(1341,1040455773099180166),(1342,1094503917571063974),(1343,1094503917638443174),(1344,14429708312),(1345,101716571013289),(1346,127008760971335),(1347,995415378779332754),(1348,1053962723422060682),(1349,6862977020473640075402),(1350,1523775),(1351,842269349196808334),(1352,1491007),(1353,85768417288283),(1355,8264857502583775559738),(1356,1425471),(1357,833266547921584281),(1358,102815948431406),(1359,9150593952648576835612),(1360,9150566928848098377817),(1361,1121493625538412688),(1362,8265123232005697019962),(1364,1504261105521393734),(1365,118210050646171),(1366,8634062633022300250250),(1367,136901614297260),(1368,986391685037899935),(1369,119857237205085),(1370,69517699212831160720064556),(1371,1117026313418735794),(1372,8965964399369407144070),(1373,96723215973969593140379680),(1374,127008760971369),(1378,123159933321309),(1380,792729753027223687),(1381,96217066512527),(1382,6494042137350181625991),(1383,788223404620783751),(1384,123709286916241),(1385,11812593799),(1386,1085466478122492072),(1387,132503232192687),(1388,1085496717980590253),(1389,1040432681274704047),(1390,990912328639144093),(1392,599229175598801197092744413318),(1393,1094503917571219657),(1394,1121523315976298665),(1395,8043744303020015943879),(1396,1058466322579603590),(1398,34088887386144),(1399,8892398125847945208020),(1400,1837532977048485940),(1401,127558852329607),(1402,9150548933144977547322),(1403,13872496542763753201720),(1404,1117015863091470423),(1405,131955691233424),(1406,1058472370967634059),(1407,96768768655499),(1408,7895918098815776399390),(1410,9150666051479267631279),(1411,842269899086880907),(1412,4908885406505379406583762569609350),(1413,846779546028163206),(1414,1008921775722152029),(1415,66498484158208914712928410),(1416,65288783476248604570755208),(1418,1540279456911474719),(1419,120410617364573),(1420,13208386729564038815782),(1422,8043483056850581823569),(1423,15435751495),(1425,9150666051479267508390),(1426,4169428084752198066208),(1427,136354877808745),(1428,720663362090942603),(1429,788217906391654539),(1430,9150422813660022513722),(1431,13208413754460270682150),(1433,16322417233370934451429382),(1434,6789226074074862731402),(1436,8634098664021563957402),(1437,103371422700298190545748056),(1438,981871590655615114),(1439,12617998483),(1440,69519950035413761118060678),(1443,842273747646120104),(1444,1058449279075877039),(1445,1099011914909573335),(1446,1094495120471548039),(1448,990912328102273181),(1449,1058466323049701515),(1450,6899906535768945041562),(1453,1094477526137757831),(1454,1085463728873414795),(1455,1269903),(1456,8523220017004298854539),(1457,1044962121572728967),(1461,10403004550),(1462,73148683042805687247913099),(1463,120410617364555),(1464,1040432681274720431),(1465,120406858768467),(1466,8080516174183870578843),(1467,1396179110363332663),(1468,842274846889312426),(1469,409868252719071246),(1470,1094495120404078731),(1472,1008926170479853643),(1474,1396146674501730335),(1475,9150620988537844391975),(1476,1008893184392421391),(1477,129205167054983),(1478,87971601793159),(1480,118209782038662),(1481,4543799557155107736773363735101585),(1482,10603716655),(1487,1085463728873529489),(1490,1094498968963342483),(1491,1058470171944280203),(1493,87421711687819),(1494,74962256293718159898493070),(1496,1013413282802032797),(1498,788217906391629969),(1499,13577312604388730839117),(1500,1058442681200550027),(1504,1099011914439475347),(1505,17833574498879822037737478),(1507,8966135553199758000274),(1508,96768768655375),(1510,96768768688167),(1512,7504788693721075031186426613301288),(1514,8966176092743229816966),(1516,100615582728326),(1517,113652751966364216383176756),(1520,1396146674501828639),(1521,842272098311438490),(1522,96768164479022),(1523,3288653839),(1525,1747427995192492072),(1526,9150233632238566301712),(1527,131951059804241),(1529,1103503417291497651),(1531,842269349196734606),(1532,819741997224288271),(1534,1040455772226789511),(1535,270241818984316945),(1536,1116992772810154000),(1537,1062978719373934731),(1538,599229175598796675348692066443),(1544,11806997105173300895776),(1545,66498779112442267255906444),(1548,73148092724462484783751307),(1549,127004733890631),(1551,108203325485551235583762519),(1552,13872496536165609562167),(1553,851283145454321821),(1554,16643465271),(1555,1842003587367272488),(1558,8855491099955487432747),(1559,837756396002205711),(1560,86871619936289),(1562,1080990361923018823),(1564,117657945514073),(1565,8486186877131357364311),(1567,119859249930267),(1568,14429905034),(1570,128655343083563),(1571,1058470170803527819),(1573,1777863),(1574,1040455771018895529),(1576,8855401009271242760281),(1577,986376289995858059),(1578,827018904956652917954401984559),(1579,1914086472320417806),(1580,716158662213771398),(1583,1035947767103152199),(1585,827018908129600988872463540271),(1586,8855504637700055998634),(1587,1558330690402746459),(1588,842273747645841542),(1589,74962256293718160435437736),(1590,8486466127797655748697),(1592,71031291808897980798419078),(1593,123159664599129),(1594,128650578813027),(1595,10604380175),(1596,1094495670428688586),(1597,15975362285431414972430),(1598,9150666047630171045977),(1599,9150593984536695742522),(1600,9150566911255912357917),(1603,73450324183863695800156299),(1604,11142342361366476963878),(1605,837753100084658209),(1607,16644964449),(1609,6973639401789924311054),(1617,1035914782559707169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a44cc27117c1 0x218c240489f83f6 0x21ac43185ce915b 0x93443545cf8902) (w 0x1a0634083c09187 0xe840a483d1069d 0x23364a384549197 0x26d23ddc7bb0261)) (q (w 0x18c0a248b5916a 0x237e354848091b7 0x19f611f867d0475 0x20de0598837029d) (w 0xa72475c0ad02ee 0x70c1b048ef8142 0x23ce335845c86c3 0x1d8447bc40f0d61))) (q (q (w 0x23dc39d48fb8eb6 0x2bb239dc7310e6e 0x11a433048ff82a2 0x22443af490188ca) (w 0x23cc34b475f8eca 0xf8c1ef86608d2f 0x55441a89d29123 0x22540dd483588da)) (q (w 0xc8c57648958486 0x194422e490382c6 0x1302485c35f0ca3 0x86c0c7491d865e) (w 0x90c033826e925f 0x1eec1a3493195fe 0x90c01e83ec8f77 0x145446343ed859a)))) (q (q (q (w 0x7ec4ce81b113b6 0x29dc22c493d83f2 0x237e46f8560927f 0x260a4a0c2d90ee9) (w 0x11524a1c7dd03fe 0x9ec18448fd91fa 0x8bc0a189ec8613 0x28524a2c6330fca)) (q (w 0x10141d0494784c6 0x11140718bea92a3 0x1844b1c8730916 0xf5c19082d500b6) (w 0x11fc32783490696 0x25ce19d873e92e3 0x1c08688cf1511 0x25e6596874092eb))) (q (q (w 0x19024c0c1ff14e5 0x18c1e949838a6a 0x9141268be4930f 0x196632c84ee9313) (w 0x220e25988830969 0x9144f1831d15d9 0x29dc01e801515fe 0xb3403780671006)) (q (w 0x242456a823a9317 0x17a44c54909850e 0x263653a87389317 0x30c438481570e65) (w 0x216e42d8792932b 0x1b824d1ca670e65 0x11b430f49d588da 0x275e5ca86fd0e72))))) (q (q (q (q (w 0x20ac21f8b7306dd 0x299c4eb49e588ae 0x2e42f387851862 0x275e63480c50196) (w 0x31439981571345 0x275c63480b90e12 0x275c31d875493af 0x32c00a82cd052a)) (q (w 0x30e4260463b98d2 0x1e4461c89d293af 0x29dc22b882b0f66 0x32c05c87850f36) (w 0x31a406282950c76 0xd7c43f463b8bd2 0x13e1df804e90ff 0x1d343a584e70e8d))) (q (q (w 0xdba1dfc7510e8a 0x1172273c90b0f42 0x30e43cd47458666 0x1d3662887968e8f) (w 0x1d1433b84e70f09 0x1d1c1dfc3bf0666 0x324001851914f6 0xa54166863b016a)) (q (w 0x1bc12144e784e2 0xb34273874783f2 0xccc57644e78c76 0x197e3a7865f1136) (w 0x1f2273c5e909cd 0x260418e85a70bd2 0x169c0a888b68ea3 0xc7408387550ea2)))) (q (q (q (w 0x1d344e947519302 0x1d1432f8677117a 0x1eb43c6874f0f02 0x260418e81070ea2) (w 0xb3414a84e71166 0x18ec05a80c90bce 0x1e7c3a6890a89cf 0x17a43c28a7b0b4e)) (q (w 0x146405a82cd0666 0x5440018b09063a 0x179c1498c05029e 0x32414a84e716da) (w 0x2c9232fc63b020e 0x1d3c37f874b08da 0x1e141218a7b0e92 0x53c0a8865f0bd2))) (q (q (w 0x2c2428c830b180a 0x2d408384e716da 0xb3414982950192 0x139e2f3863b0006) (w 0x19fa32fc4bd09d1 0xc0878ae108b6 0x1bfe12687b088b7 0x1a923a4c4e70941)) (q (w 0x54448b880301fa 0x7e44c582428e97 0x63a3a7c63b059a 0x1d3c51541db83b6) (w 0x17142f0475189ce 0x35616580a701aa 0x2a422684830bc1 0xa1c14980d5019e)))))) (q (q (q (q (q (w 0x139c31d80030596 0x1e06651879a81ab 0x1e143a2866b14c6 0xf6c1fe835512ae) (w 0x7640e9836d0112 0x17745aa85530a9e 0xa54259874b01aa 0x1442f387550006)) (q (w 0x18ec01a803d0082 0x245c0a8874f00ee 0x1de27385e90ea2 0x26fc06c812b019d) (w 0x2d542a9854f03b2 0x35618b80ab0bba 0x4ae01e8c05077d 0x292c09580bd1329))) (q (q (w 0x118c625852f0a2e 0x1dc4d680d50bc2 0xc5c3a88151122e 0xa541388041007a) (w 0xc16682cb0526 0x17a427385e70c76 0x228c02440778e9e 0x128448b874b0266)) (q (w 0x18c39a40d5862e 0x2b14306879a8257 0x2a406a810f01fa 0x17a405e84890906) (w 0xefa06ac46314ee 0x183628b810f10f2 0xefc25888a30cfd 0x124c215860d1496)))) (q (q (q (w 0x145c06a80cf091e 0xc2318c4b0a5e 0x11343a540d58eaa 0x18ec5f985c50e92) (w 0x139c3a787550bd2 0x7640e98080889b 0x200c07e8b550096 0x17a45158151122e)) (q (w 0x2fbc5348796891f 0x1dc3a7848e8927 0x1782247c63b09ce 0x9c403b848f01aa) (w 0xb2c1438293052a 0x139c2f3863b059a 0x76a03bc44d0e9e 0x245a013c26b004e))) (q (q (w 0x9c25081511726 0x2f424484830152 0x14ac231845b077e 0x14643aa80030bc2) (w 0x5440408802804f 0x5f455984e881ab 0xd544ab80cf1346 0x2141ed89b107fa)) (q (w 0x11c01c803f10d2 0x2632042c00306da 0x29844a287150d72 0x74c06a8085113a) (w 0x63c2a9854f03b2 0x11c01385330bba 0xc3c0fa81ff0072 0x1dc0ee803f0616))))) (q (q (q (q (w 0x29dc3a78755089a 0xa4c14a82710bd2 0x18ec16682cb050e 0x2b12013c4e70bce) (w 0x292a01cc10f01fa 0x7ec2b4407790f2 0x33e26f878c810b 0x1cfa06ac3e50e99)) (q (w 0x76e3bb87270db6 0x9ae2c583770f81 0x29ec0018a4d1515 0x25cc3e542878362) (w 0x20ac22b42cb827e 0xefe202814686db 0x193c30481450e7d 0x2cfc00443fd868e))) (q (q (w 0x116e1868b74889b 0x6e2247c22512e9 0x11ac0aa44a188d6 0xb3e01382ce89bf) (w 0xb3a1dfc35f077d 0x11320d4c1a905de 0x15437b44e7824e 0x17161268c2c8aa7)) (q (w 0x138a306c04b0749 0x2e45ec44e3800e 0x1b6e0fb8a6c8c77 0x1d4a318c33d0c61) (w 0x7c43ec474984ce 0x1d2e19c87ec83e3 0x1b123a7c0071039 0xccc64446c5865e)))) (q (q (q (w 0x15f6197857c8ea3 0x1c52009c3530025 0xcbc481433d867a 0xfb618783ec8e2b) (w 0x92315c3330c55 0x41c40c40258676 0x1d4e00389428677 0x96a3d0c3331821)) (q (w 0x82c2ba425b82fa 0x8b619a822c8aeb 0x8fa0a5c1670295 0x172402c433583f6) (w 0x1eb619c89c080b3 0x3062029c15b00a5 0x1c64347cb821e 0xcee037833a8fb3))) (q (q (w 0x15ea12dc0ff04b5 0x2e54136457b83f6 0x17662e485d884db 0x16023f6c5e90f35) (w 0x15432c45818442 0x75c297465986be 0x207607b8b8c9033 0x1caa459c10f0af1)) (q (w 0x91c1b0490385b2 0x251631e86369287 0x2f224b9cbe71709 0x16d42294975848a) (w 0xf1462f87789317 0x15c37a46818d02 0x268e4798680931b 0x5524d6c66b0781))))))) (q (q (q (q (q (q (w 0x1db24d8c44f1872 0xb5c46649bf9916 0x279e2c189209383 0x1ed4389864b0ecd) (w 0x30fc242464b8f36 0xdc09e49ed8e7e 0x4e201bc119022a 0xb9c3ba4115843e)) (q (w 0x2fdc3aa41198e06 0x87e07586b0827b 0x1ac621282990b65 0x1ce002800700e5) (w 0xa123c1c7830f21 0x240c39e42858546 0x240e4a087568547 0x25063b182d90f5d))) (q (q (w 0x236e22e85ff11b5 0x27f639c82590dc9 0x4e250ac8550eed 0xa645e04037806e) (w 0x51e1af8146942f 0x28662598a570969 0x8662b382190ad9 0x1bba2b3c40506dd)) (q (w 0x15b6302871d02c6 0xf4a302c39f12ed 0xf943b9497780a2 0xe7c5b584b09437) (w 0x28ae63c842111f2 0x290e1e683ad0945 0x2bb2498c1fd1261 0x81c0f5489b9136)))) (q (q (q (w 0x7ae18283030066 0x32437e82e70e79 0xdd408f4207817a 0x49c10187ee823f) (w 0x11ac5a6878486eb 0x9840c74a5788c6 0x6cc1214a6984ba 0x1d7e3ac875e94e7)) (q (w 0x93e02b824f0a49 0x223e3b0888f0f51 0xc1a53ac5ff0291 0x741b54a8b83ca) (w 0x6ac40c899c952b 0x1ce40a987229033 0x29dc53a8744954f 0x307c3c44a7580c6))) (q (q (w 0x1e263c7878b0ef2 0x1e2e39e84710df9 0x12fa08fc11f0371 0x2afe14b84e508d2) (w 0xc1a560c8a10001 0x1bda183c0e10646 0x1302561c79902de 0x1bea563c43f163a)) (q (w 0xecc2ad46fb85ce 0x123437043ab8756 0x2b56372880302ae 0x255256fc5130139) (w 0x1c724aac711110a 0x142c3b74ae182be 0x11ac2604aeb8ee2 0x15462b860e95ff))))) (q (q (q (q (w 0x1d2a581c69f07ce 0x2b41da4b0983ca 0xed65da8b9f0166 0xd3a589c66b07a5) (w 0x20241544b1b86da 0x1bd40ad8738963b 0x14a42ee89d09643 0x27ec57183568bbb)) (q (w 0x107c4cf89a693f7 0x2a415d813a95c7 0x163a054c0070096 0x177c16742bb915a) (w 0x2c962078790915b 0x2cb638881570e79 0xa54463809b178d 0x2cde3f087549663))) (q (q (w 0x28961548a2513f1 0x2d0e25b84b31565 0x2d16122824d0c91 0x1302453c18b114d) (w 0x173e12683330b9e 0x293412085930a55 0x230448c4b4f8366 0x23e25abc09d084e)) (q (w 0x6c5274447888e 0x29340d98bac96b3 0x14ac0eb8b22949b 0xe2c0ec85548a57) (w 0xd2c4b984ee83b3 0xe2e32b87e50c8a 0x15a233cc6791629 0x117c516456998ca)))) (q (q (q (w 0x7e44f849739476 0x23c24f8cb0b0676 0x120e1a984830836 0x1e4a478c0510789) (w 0x7453d4b0b9876 0x2ed25b2c1b1103e 0xa2c5e34b6782f6 0x2dae2f4811896d3)) (q (w 0x8fa444c8890f29 0x1bc49b4b6d80da 0x91411d823f035e 0x2dfe443873d03ba) (w 0x91411d81910591 0xcbc22a86450eca 0x7745b64b838eea 0xcbc47f4b6d8e7a))) (q (q (w 0x1bdc5b68245176a 0x1cf43ba82ff01b6 0x280c3cc48ff910e 0x1c54576872502de) (w 0x2b43884a03865e 0x1bc0048aed02d2 0xcbe1978a0300e2 0x23fc1978b7f1705)) (q (w 0x36c44381dd0e7a 0xc063ba82ff0602 0x67a197c2df1785 0x8745a4419f8022) (w 0x184a10ec1fb0ad2 0xf84330456982b6 0x11d421f84c10972 0xf8622e868f0db2)))))) (q (q (q (q (q (w 0x184e12482e310d5 0xf0239ec0e50915 0x12c41c684b70f72 0x225c25647b9896a) (w 0x2134304838d0d16 0x12b63dc80db028a 0xb1a3dcc3b30fd1 0x11c419b484d85ba)) (q (w 0x29417982be910f 0xbce20888ca857f 0x2332208c1670cbd 0xddc1b0465f85b2) (w 0x6bc0d88058912f 0x74c0e3852e9197 0x74e10d8b78838f 0x122c46682fd0889))) (q (q (w 0x2dc40e9831291ff 0x2b5a0e9c1b10476 0x280e5b88adb0516 0x189413b840d0b41) (w 0x254c35586ad0bde 0x8440e185870aee 0x140c1b98031001e 0x11543198b190466)) (q (w 0x116435d84810fbe 0x84628588df075e 0x13e213bc8f31551 0xd0c2c743af84b2) (w 0x964370440d8ba6 0x15de53e87b288b3 0x20e2046c08d0b41 0x1eca25cc4b90976)))) (q (q (q (w 0x27ec51544bb9466 0x1c1c238878e8b0f 0xcde19b834f081e 0x33e3cb87f3019d) (w 0x16522d9c5b30f65 0x21cc18145518aa2 0x14242cd85b28ba7 0x42441d459b880a)) (q (w 0x93e1f4824e8c4b 0x27cc3fb8a8f031d 0x272c3d946ab83f6 0x24cc43a8a0e8d5b) (w 0x20e614c809d0b5a 0x3624a9c5e9122d 0x75e0ec855503ae 0xf8c2c783430c05))) (q (q (w 0x76623f86b30a7a 0xec56880451825 0x1bc21f1c3f30746 0x29841e0453d82b6) (w 0x1b940ab86e09397 0x5a40ad86fc8dcb 0x30fc2b441698dca 0xe541d045698df2)) (q (w 0x394179439581d2 0xd6e1ad83c085e7 0x1b964af85c31399 0x70413d82d303d5) (w 0x9ec11588fc83d7 0x1ba2115c3390612 0x212c3d9430980ae 0x108621087b29097))))) (q (q (q (q (w 0x1eca145c28b0f65 0xa443d9428f851e 0x17062e087b28523 0x1eca2e1c5c30f65) (w 0x16ac3d945ad8b5a 0x16be2d787b28b57 0x1eca289c5130f65 0x165c28c48099012)) (q (w 0x16962d287b28a33 0xa722d4c5a90f65 0x165c216429d8b2e 0x106e20d87b2885b) (w 0x10aa20ec41d0f65 0x109c3d9442b8b2e 0x109621287b2884f 0x1eca14ac2950f65))) (q (q (w 0xa643d945bf8b7e 0x1fee3fd87b28533 0x145a450c8a10f65 0x231c3d945178b2e) (w 0x230646087b2918f 0x1eca48cc9190f65 0x165c4ab495f92be 0x25764ae87b292af)) (q (w 0x1eca3e6c7cd0f65 0x24cc3d944d989b2 0x27264e487b29267 0x1eca4b0c9610f65) (w 0x165c4cd47b78f6e 0x263e2cb898e9337 0x1eca48ac5971229 0x273c3d947e38fc6)))) (q (q (q (w 0x273e51b87b2939b 0x1eca519ca350f65 0x284c3d9494d929a 0x26ee2cb89ba9427) (w 0x1eca508ca110f65 0x202c3d94a0f941e 0x28d655b87b29017 0x1eca488c9110f65)) (q (w 0x2d2c3d94a37969a 0x2aa65ad87b294fb 0x1eca471c8e30f65 0x26743d947ef8fde) (w 0x29be53787b2933b 0x1eca4dac9b50f65 0x2df43d94a2d945a 0x1b4636887b2956f))) (q (q (w 0x1eca1bfc37f0f65 0x138c3d94b49974a 0x243e48787b289c7 0x1eca5a5cbc70f65) (w 0x165c3e544398872 0x26be4d787b28f97 0x1eca1f7c3ef0f65 0x165c14f47d98fb2)) (q (w 0x27604e87b2853f 0x1eca000c0010f65 0x31e43d9453f8a7e 0x49e09387b2969b) (w 0x1eca55ccab90f65 0x6dc3d94845908a 0x247e48f87b2836f 0x266245dc8bb0f65)))))))) (q (q (q (q (q (q (q (w 0x165c4d449998b2e 0x7ce2cb81f29353 0x1eca45ac8b50f65 0x29fc3d9493d927a) (w 0x26ce4d987b294ff 0x1d4a39dc5970e75 0x139c3d947538b2e 0x26162cb898489cf)) (q (w 0x28624e3c9c70f65 0x20643d94a198b2e 0x28ae51587b29033 0x1eca560cac10f65) (w 0x295c3d9437586ea 0x181630287b294af 0x1eca358c6b10f65 0x2da43d94a17942e))) (q (q (w 0x2b7e56f87b296b7 0x1eca4fdc9fb0f65 0x2c743d9497392e6 0x23be2cb88ee963b) (w 0x1eca223c4470f65 0x2cc43d944838906 0x2d5e5ab87b29663 0x1eca096c5970259)) (q (w 0x2f543d945979406 0x161e2c387b29407 0x1eca41cc8390f65 0x1b9c42046e58dca) (w 0x1ece3fc87728dcf 0x1e6a3fccc810f31 0x210c18b484182d6 0x13a43cd4a0f941e)))) (q (q (q (w 0x2db62108a8896d3 0x27c232fc3310cbd 0x2aae555886f018e 0xc03781fd1129) (w 0x2df60af8726912b 0x11125bfc2d70e25 0x142c2ae4b8384f6 0x14d458c455d8902)) (q (w 0x9ae135858c9633 0x1db25c7c16d0e25 0x10fa5c9c7730c3e 0x10ca552c76d154a) (w 0x9ec3fe44338d82 0x262e4c585ae8ffb 0x274a5cac0610291 0x1b4120436d86da))) (q (q (w 0x141a4e9c1a704c2 0x86c1954b9795a2 0x2e6e20285aa9733 0x7a4cbc4cb132d) (w 0xe6c5a84b9d843a 0x2e86289821c973f 0x1492180c3010605 0x59c3b64ba38496)) (q (w 0x1da45524ba58e32 0x1fe439247698eea 0x19f23fcc4e915fe 0x28ea552c18903de) (w 0x28fa520c0031482 0x8ac165437d86fa 0x1c4c0b68ae08457 0x1bdc0b18724947f))))) (q (q (q (q (w 0x20b6416814295c3 0x273e4e780990975 0x1026204843b09a9 0xa721dfc3bf0961) (w 0xc5409c82b3012a 0x2a442b68b68812b 0x33a09ccac50926 0xce43b340cf98a2)) (q (w 0x13a406a843e8567 0x2ea61b687908673 0x29e25d7c1071375 0x29e6002818f0366) (w 0x2f425d9c7eb0a31 0x306c2d04bbb8642 0x29ce0388a72977b 0x185a4eac9d50ddd))) (q (q (w 0x1c243ae86ef05ae 0xce43cd4bbf80fa 0x103c03c4339958a 0x2f06539800880f3) (w 0xaa25e1c2d9068d 0x146400481031252 0x2f16037807114f6 0x8dc0c7884713e5)) (q (w 0x2f160388bc5034e 0x2a44466897b0241 0x6cc186814f02a2 0xc741208b07047e) (w 0x5440568836847f 0x20de3fa8aed0242 0x40c083830d1781 0x8fc1228836861b)))) (q (q (q (w 0x2f0211fca91063a 0x20de0fd8981167e 0x1d725e0c1b30899 0x17ec34582c909c2) (w 0x5dc138845708fe 0x294c188815102f2 0x2f040fc81071076 0xc4654887850322)) (q (w 0x1c145e0ca850ca1 0x1464548878514be 0x2f1e12181f9106e 0x9c446b8a85066d) (w 0x4845e08759088a 0x1d663c284571056 0x2cc0bc8847029d 0x14645488bc70eb2))) (q (q (w 0x2f1411f8311106e 0x14645278a7a847f 0x294c0bb8aa28623 0x1d6658381071076) (w 0xc9c09c81770671 0x544548844d0bd2 0x276c0a78a890bce 0xc440d98759108e)) (q (w 0x4e628c8ae5031e 0x20dc0c7830d13e5 0x8fc09c81fb0fee 0x2ecc5b24139978a) (w 0x1d545e281390362 0x7b610581ec8273 0x22186c4cb15b9 0x230c3b94311818a)))))) (q (q (q (q (q (w 0xec02281368673 0x5f4352417f82fe 0x1a9663987b4889b 0x2caa254c4a9150d) (w 0x10b4000475982e2 0x29043178876885b 0x175a317c7550a32 0xc2451148378d4a)) (q (w 0x2ea2184c50308aa 0xe6c4c742b38566 0x29409a487786aa 0x288e2138a88826b) (w 0x10bc0478671082d 0x1841af890b1636 0x23e1eb848b005a 0xc741a088990629))) (q (q (w 0xd6e1ad83c4882f 0x10be175801b059d 0x161a338c31d0b4d 0x25a453e83570892) (w 0x1882224c51312ba 0x2e844e745878412 0x98c12046218a26 0x25760b98bb49133)) (q (w 0x1f941a589750285 0x17c463849758cae 0x63a2f8c1af174e 0x257a0d4c42f0352) (w 0x287c217c3530852 0x17ac2f485dd0fc6 0x1400185770a26 0xd441d1894c8bbb)))) (q (q (q (w 0x17ac2f486c90aaa 0x28ec2bb87cd039a 0x257a2eec5dd0a26 0x29b42f487e306a6) (w 0x144c2d585b3056a 0xad62bb87cd039a 0x63c2f48a6d0fc5 0x144c1a9841b16b6)) (q (w 0xad42bb87cd039a 0x27642d642b58bba 0xd5c577854d059a 0x144c42583bd056a) (w 0x1c2ee87cd0aee 0x15541a8894c856b 0xa2c487893315de 0xad402389610432))) (q (q (w 0x15dc3e681cd0a26 0xe8c4db42b58bba 0x155450f83511662 0x1f340e6851313a2) (w 0xad42bb85dd0362 0x10e20e6c5e90bd6 0x17a44af42b59416 0xd941d180070852)) (q (w 0x144c1de843906ae 0x155448845ab839a 0xdaa2eec5830312 0x10e420d83a30006) (w 0x16ac1a981cd077a 0x2e7451647e38a26 0x6245918555059a 0xef442585eb0b06))))) (q (q (q (q (w 0x144c2d5893306a6 0x10e443087e30bd2 0x222d5c513077a 0x257c5738369084a) (w 0x144c49083510bd2 0x16ac4b08047039a 0x1f8c1aa89208fc7 0x17ac4a647e38a26)) (q (w 0x1f8c2b1835510c3 0x117c57349218b56 0x24840e685e912be 0x158c1a88860839b) (w 0x171a2d5c5ab0fc6 0x7323f1c18b0a9e 0x137446a41cd8b56 0x16c07481448b57))) (q (q (w 0x22660d3889890c3 0x1cca490cc231089 0x5a4466494d8916 0xbb40e781d50102) (w 0x54554818f05a2 0x4a419383291042 0x29dc3f7831d0246 0x974566408181ea)) (q (w 0x4a626585068247 0x7fc0eac01b0011 0x1fac3fb81ba8fdf 0x2e1401682848377) (w 0x191432684ef0592 0x2fbc0aa42858fca 0x27523fbc47f0d16 0x1fdc4d8874d07e2)))) (q (q (q (w 0x17e23fbc47f0d16 0x23343098247054a 0xb5c26b83e1088a 0x144c51a42a582da) (w 0x27460ab873e92c3 0x31624ecc15f0d89 0x287e05f8a0b818a 0x193c1c389411199)) (q (w 0x1d9a199c33308fe 0x16743da4a4189fa 0xb1a536c767149f 0x29b43b181c91282) (w 0x1d52536c4570bf6 0x2aac3aa4a8596e2 0x2a8e49c8a769523 0xb3454c8a8d0af2))) (q (q (w 0x29dc0628a8d108e 0x2b3606288468af3 0x2a342bc87471545 0xcc43b38a771532) (w 0x16b22bcc8f30663 0x1df23a3c2710b6a 0xcc422e477d9616 0x1156198845491e7)) (q (w 0x1f1a0aac46d02a9 0xcc426047c78662 0x2a3614488ec94ef 0xda600d83690aed) (w 0x2a6636b866b0e89 0x2a8e19481f71351 0x10e428980451495 0x7fc03b404583fe))))))) (q (q (q (q (q (q (w 0xcc43d988cc80ef 0x2a9c245873895bb 0xf3c2604aa78662 0x2a9a260c3310ca2) (w 0xcc44e0465194d6 0x21dc20f83569383 0x11fa43bc99f0962 0x12640a3447f8662)) (q (w 0x1174335835a8933 0xcc4414435b8662 0x1fcc0b081b888bb 0x21320b0c7970e9a) (w 0x114a3a6c3310332 0xcc411844538662 0x8be198822e8463 0xd2a119c3310465))) (q (q (w 0xcc41a4434b8662 0xd1619883448693 0x50a098c3310261 0xcc40a241438662) (w 0x5261988148828b 0xb1a162c3310589 0xcc41a342c78662 0xeee19883ba868f)) (q (w 0xb22161c3310585 0xcc41eb42c98662 0x10fe198843e87af 0x112a222c3310889) (w 0xcc434a444b8662 0x115e19884568d2b 0x1b3a240c3310901 0xcc424546cf8662)))) (q (q (q (w 0x1fce198892a8917 0x129a36ec3310db9 0xcc426944a78662 0x135619884d489a7) (w 0x2dea274c33109d1 0xcc457648298662 0x140e19885029257 0xd72296c3310a59)) (q (w 0xcc42ec435d8662 0x68619881a08bb3 0x17f2301c3310c05 0xcc430f45fd8662) (w 0x2a9e1988aba8c3f 0x492043c331010d 0xcc40df41258662 0x1a7e198869e837f))) (q (q (w 0x21aa36ac3310da9 0xcc44b1486b8662 0x242e198890a92c7 0x191a4b8c33112e1) (w 0xcc446f46478662 0x227e198889e91bf 0x279234bc3310d2d 0xcc40ed49e58662)) (q (w 0x275e19889d683b7 0x268a1fec33107f9 0xcc456349a38662 0x226e198889a9577) (w 0x223a466c3311199 0xcc4309488f8662 0x222619888888c27 0xf82461c3311185))))) (q (q (q (q (w 0xcc44aa43e18662 0xaee19882ba92ab 0x2c0a1c5c3310715 0xcc42564ac78662) (w 0x1cf6198873c895b 0x104246dc33111b5 0xcc410844118662 0x15a619885688423)) (q (w 0x23fa4a4c3311291 0xcc413b48ff8662 0x1b9e19886e684ef 0xbca573c33115fd) (w 0xcc44b542f38662 0x76619881d892d7 0xc223fcc3310ff1 0xcc45e143098662))) (q (q (w 0x18be198862e95db 0x2e0a577c3311635 0xcc45c94aff8662 0x1f1619887c49607) (w 0x1572583c3311729 0xcc44c5455d8662 0x21ee198887a9317 0x1fd247ec33111f9)) (q (w 0xcc43b447f58662 0xdb6198836c8ed3 0x20b258dc33116d1 0xcc4204482d8662) (w 0xce619883388813 0x23a426c3311099 0xcc44ba408f8662 0x2186198886092eb)))) (q (q (q (w 0x1eea4a6c3311299 0xcc414247bb8662 0x1fde19887f6850b 0x29b2152c3310549) (w 0x41c4f843318662 0x115432282c693e3 0x1d8c3aa81c914db 0x20604088ba96b7)) (q (w 0x193a5b2c2710889 0x9141204b6988fe 0x10b45434b7b8eaa 0x2a1e0c68aa2885b) (w 0x8fa4f8c00313e1 0xbfc117423f9556 0x195c31981450692 0x2a8e3a284550bfe))) (q (q (w 0x2bba37dc6fb0e49 0x9646004aab880a 0x1a125c1c92b068e 0x139424a846908ca) (w 0x1a2c240866909d2 0x10842584b9388fe 0x2e7635889ce972b 0x1be25d4c15d0f35)) (q (w 0x55c3894bb382b6 0x156c10581e89783 0x8ba0f4c393140e 0x1202105c24b00ae) (w 0x17a4537424b8fbe 0x1fbc1948327031e 0x267455480af1572 0x2e455c455b8102)))))) (q (q (q (q (q (w 0xba4176818f042e 0x1c4c3cd80810ab6 0x4fc0ab815d0b72 0xba618e88cc842f) (w 0xdd616882ed86ea 0x156e0e981f91271 0x156c1ba80b51155 0xdd64058515052a)) (q (w 0xa5449281ef03a5 0xdd439f880b0a2a 0x25d422a455b8eee 0x156c17685150362) (w 0x202c16883750e7e 0x1441fe42ed8eee 0x2de418e80db0d6e 0x1d540fd83130552))) (q (q (w 0x1ddc14a813f14ce 0x24e21bac2ed05a2 0xbb41ba873f0fba 0x139a176c777052a) (w 0x25442d943759552 0x91419a85150f06 0x1e44427864f0692 0x22cc01e860b0c12)) (q (w 0x205c06d80090262 0x2dc449e831d1176 0x249414a8aa906ea 0xc7406d87ba807b) (w 0x63c0f783131176 0xb4417682eb05de 0x249414a82f9007a 0xca40838be2807b)))) (q (q (q (w 0x2fc06284e70012 0xbac177818f052a 0xf439f82f905da 0x1ed45a184a683df) (w 0x287c45e879b0bce 0x18ac5ff86ff0df2 0x7740fc80470eaa 0xc7408387130636)) (q (w 0xdd40c88009016a 0x7bc05f899d1552 0xf614a803d0e7e 0x2fc554883f0011) (w 0x85c39f8151052a 0x5b43cd41ef807a 0x2f8c3898a0505db 0x21c449c803f016a))) (q (q (w 0x85c39f82950636 0x1cfc56681ef007a 0x236201ec03d042e 0x2e8a0f7c7851872) (w 0x4243c1421780ae 0x53c0568009112a 0x14451c87550166 0xf9c2bc8a63079a)) (q (w 0xb043c2835f0a36 0x10443c8433583de 0xdd61f381710e4e 0xf1c00488430091) (w 0x42c35080b31106 0x309c4804049815a 0x233453b825104aa 0xf9c3d584f90722))))) (q (q (q (q (w 0xeb458d42518eee 0x13cc23484650946 0x24743c2835f079a 0x1ddc50a82510aae) (w 0xe341ba84970092 0x1c9c1af84f3079a 0xcd410b875502e2 0x15e43c283e703de)) (q (w 0x85e2bc8a628093 0x1e141f3804900a2 0x124563873e8093 0x31dc10b40498f0a) (w 0x85e3c283e700f6 0x1d9c10b80b503dd 0x1c440840498092 0x3cc50a41ef8eaa))) (q (q (w 0x54441d8217820e 0x946004886b0fea 0x24aa12ac1511255 0x1c9c05a871302be) (w 0x1f84122821701e6 0xb642f487b4842f 0x15f4128879b066b 0x41c3bb80070006)) (q (w 0x85c3b380f30e4e 0x237a079c7e1048a 0x1f1c3e242178726 0xdd603589fe84a3) (w 0xcba1e3c24510d5 0x1cfc389813105c6 0x24ac4358b6b0642 0x11fc22a864f0fca)))) (q (q (q (w 0xb9c3da42e38016 0x914171432f8e26 0x1fac05c80c50482 0x1cfa171c1af002a) (w 0x31417183fd9782 0x19dc47942e38172 0x2e6a253c36f0947 0x139e3e981470b6a)) (q (w 0xc1618180330609 0x1a3c1b78b730371 0x13e632786550ce6 0x1ce22adc5131459) (w 0x574396457982ba 0xbd44d280d88b6b 0x2ddc1a0830281b3 0x115c22a85fb0c02))) (q (q (w 0x191422a42f584f6 0x182e1f284ac8c13 0x34a108c2110ab9 0x23ca2aecb11090e) (w 0x221a315c35f1626 0x300a32ac70f186a 0x291c51e467383fa 0x19cc1cf810900de)) (q (w 0xde43e046738cea 0xd241a58741054e 0x13a21bcc64f0d16 0x19ac1ee83c1075a) (w 0x84c1bc46b791e6 0xf4a3ddc58f0b1a 0x12e23e0c06106c6 0xf0400783710bde))))))))) (q (q (q (q (q (q (q (q (w 0x2184072849d079a 0xc840de89b8879b 0x2bb427e8637063e 0x1f1e46d8754893b) (w 0x16ba3e9c199058d 0x16ba148c2910b82 0xb1a157c2b9055e 0x18b416342b994b2)) (q (w 0x1fbe289801e8c5b 0x8ae1158c2f0595 0x1e543b68c7b08a9 0x1be40b7879a9017) (w 0x1bc40b787929023 0x20fe2db8712902f 0xff22dac5b50ed9 0x73c248484f818e))) (q (q (w 0x213a0e7c2410486 0x4443cd40bb8176 0x90e05d80088223 0x23143aa8a610c5d) (w 0xcac29480bd1682 0x4ec1c2837b1732 0x10456880a507fe 0x5fc1dc80470076)) (q (w 0x141c1ce84b30832 0x2e5428c80bb090e 0x25940a885eb01fe 0xee08882430996) (w 0x4dc05484430739 0x259401d81690096 0x544265824301fe 0x141201dc5b90222)))) (q (q (q (w 0x132c4d340a58162 0x44401d8423014a 0x29605d88d08077 0x11f2054c0c10485) (w 0x54405480b718a6 0x2426587c282ff 0x30405d80a502fe 0x2a401d40a582a2)) (q (w 0x544629807c82ff 0xec052817f016e 0x29650a85d08077 0x1c4a0bfc5b71501) (w 0x5fc0548bab16fa 0x5fe1fe80a9816e 0x8ae2e8822b0e59 0x2a643968a8b0e6d))) (q (q (w 0x8ac20d846106b2 0x1fc15b855c8457 0x1c41887e10656 0x2b4426880a7089a) (w 0x1fc115875480ff 0x10c2b580bd0ece 0x1134111831d01b6 0x134405383e3006e)) (q (w 0x2a401d80bb02a2 0x2b4400383fb07b6 0x16e40bf83f31152 0x2a42dc40378152) (w 0x88e1a08afe80ff 0x1cb40ab80b10e25 0x88c0abc0bb0012 0x29145e687548457))))) (q (q (q (q (w 0x90e1228343049a 0x77412183350689 0x1914300822b0606 0x9ec23f84550c9e) (w 0x2e420abc0a902ae 0x170c08a422b8176 0x242d780a3012e 0x4568841b1252)) (q (w 0x1fc01d80bb02a2 0x55c3d8407f806e 0x1fc1fd822b0ece 0x88c2e84037806e) (w 0x1cfc01b8bb280ff 0xde05481110152 0x1182051c0a90221 0x21d427141158836))) (q (q (w 0xe344c3875482af 0x244f6894b0d92 0x19ac33780b10e7e 0x4c4ab88f306b2) (w 0x121c28385eb096e 0x2a401d80bb02a2 0x44428b817f006e 0x121c28340138152)) (q (w 0x5fc00980010146 0x4e01b803b02a2 0x16e2051c4870221 0x5442838001025a) (w 0x4c01b80a90076 0xde5ae87548027 0x4e05480130221 0x4a01dc2650ea9)))) (q (q (q (w 0x2a41fe80a90146 0xff405d81588027 0x4dc2218ad08147 0x134421640bb8a0e) (w 0x2b4205dc0bb0996 0x4b62268507014e 0x20c000803f1309 0x4b428089eb0046)) (q (w 0x12c05d830d017a 0x1c009815101fa 0x1be408884870146 0x1cfc4e8815b0e26) (w 0x56c15140138b72 0x2a400940239802 0x2cc0568c588027 0x22c441181670e42))) (q (q (w 0x13a2041c4f310ca 0x1844f440a387ca 0x3400784d28153 0x3f612f87548177) (w 0x1d52096c35f0ef9 0x168c3aa4137951e 0xb24138859a82b3 0xf5a0b3c1990a46)) (q (w 0xc840df417f8982 0x88e1908812837f 0x1b52115ca4d0ea9 0x21c3aa4243902a) (w 0xade3558754810f 0xcae49083291089 0x1d520dcc7d50371 0x48422243e39742)))))) (q (q (q (q (q (w 0xfee20e89c687e7 0xb1a1fec89f0ea9 0x1b7439844198322 0x178a216c72f0e6a) (w 0xf1a221c4571056 0xcfc0f543c785a2 0x113614f8c6a83d7 0xf941af84950cc9)) (q (w 0x97c552448791d2 0x130630f879e84bf 0xe5c53180610cb5 0xf9424384950fb6) (w 0xe5e474835f124e 0x23ea243c40f15dd 0xd441b544d18c9a 0x1416122892a8a03))) (q (q (w 0x8c20bfc46b02fd 0x2e12291c2330b8a 0xb9c4ec45298686 0x122c07587768abb) (w 0x9ec24e459b8f22 0x4fc088859a893b 0x7cc54d45a38bd6 0x9940d8874915b6)) (q (w 0x4fc2f589e083e7 0x8601088528b6f 0xeee12c83f10775 0x17ba2e1c56510a5) (w 0x524341800f0062 0x1684262827f15de 0x1f9422685090812 0x19bc1d083ad08aa)))) (q (q (q (w 0x3ac22e840f11e6 0x9fc128875484ff 0x168c09f893f0d76 0x1ddc075815302ba) (w 0x1e442cd80130f0a 0x1ddc075807e84ff 0x131616c8afe8813 0x1d9c204876b0f1e)) (q (w 0x163a13fc59b04fe 0x2c121bcc3e506f2 0xc1d144098a26 0x7745018439077a) (w 0x18cc118822f0322 0x1d54126806308aa 0x73428984090f2e 0x4d21dec15d0026))) (q (q (w 0x10c02587290562 0x904365885314d2 0x1440a4404b8362 0x4c0a885690096) (w 0x3ac1de84550fca 0x9fc09f85b90eee 0x1d5209ac5a30b36 0x1ddc075813514ea)) (q (w 0x280a09ac791027e 0x2e145a58191000a 0x1154222864504e2 0x9fc0e685130c22) (w 0xef62cd80130ece 0x22444c5845104ed 0x87c2fb84050862 0x19bc09f89ed00b6))))) (q (q (q (q (w 0x91411e421f91e6 0x9e4006821e847b 0xb642228b8504e2 0xb2c3d887ab0f6a) (w 0x1d9c13f877701d6 0x4c22a86450f0a 0x166c0ae8135077a 0x201a075c7910b46)) (q (w 0x7f40048593003a 0xb444298241151a 0x6c41eb897500a2 0x29841eb413588aa) (w 0x4d609f81350eaa 0x6c456d82d112e9 0x4d422a892504ca 0x87e52087b4826b))) (q (q (w 0x1d9c13d82d90829 0x31dc09a87770f6a 0x45c5bb4265827e 0xb641a581178c9e) (w 0x6f43048a4484f3 0x1614190831f1372 0x2bb203dc2d900f6 0x9e416c807b022e)) (q (w 0x1ddc3da8a670ece 0x113203dc13504ca 0x14403187550b86 0x4d63598378822f) (w 0x173a132c18d1261 0x1ec2f6427987ca 0x1e140bf87b480f7 0x17b403d80eb0892)))) (q (q (q (w 0x16c030896280f7 0x25c41eb825304ae 0x193c111813484ff 0x1d9413f87ae8447) (w 0x105630888cc877b 0xdfa03dc07b0f35 0xb344948a7f10f2 0x10c628983690976)) (q (w 0x122a224c5eb00f5 0x132c393845181ba 0x10c5b0456981d6 0x36c3e382e30012) (w 0x1ddc2b484b31102 0x2a322b4c0eb00f6 0x1594004823b078e 0xf1e22681b105c6))) (q (q (w 0x1d542d1c6ff1545 0x112403d8117078e 0x1ddc0758569073e 0x1ddc2628766878f) (w 0xf1e1e385698f6a 0x131c4a584a912bd 0x62410044a98a26 0x6d44bf8b230bba)) (q (w 0x10c44db80090736 0x10262048513135e 0x26bc22484a912fa 0x144c075807b0862) (w 0x2b7c2ad4449878e 0x170e28988c1083a 0x141c1c584630cf1 0x2b444668a150302))))))) (q (q (q (q (q (q (w 0x1d5c48180530dd6 0xb6447f40538ee6 0x14c1de81818ece 0x257c20284270952) (w 0x273c3c285c30bd6 0x3ac1e384490a26 0x1ee5d4805380f6 0xf1e3b3861115fd)) (q (w 0x6444c781170dcd 0xdec4698afb0c7e 0x141c41283ff070a 0x2c843758ad50712) (w 0x132c2f5815b02a2 0x245409f81530e4e 0x1ec07580530026 0x2b8c05c8008822f))) (q (q (w 0x123428383f715a2 0xffe5e080528713 0xffc26589650711 0x54c3938151022e) (w 0x3ac0298013122a 0x2bfc375411780f6 0x2bfa1c4c7670046 0x6c57943ff8242)) (q (w 0x29c57181d70012 0x123428383f715a2 0x1ddc1ff84cb12ca 0x54408b87670712) (w 0x54c39385eb02b6 0x14c0098915027e 0x2e12053c07b01d6 0x2bbc2fd8359143a)))) (q (q (q (w 0x1d9c289802308ae 0x156c20280130f0a 0x27344b285eb0812 0x54c03d87270996) (w 0x29c075813f00a6 0x2844526849a8047 0x240118ad10a0e 0x4c0a884090b86)) (q (w 0x132c4e685eb12ca 0x14c0a9807b0e4e 0x8e053851301d6 0x2b6c3aa806303b5) (w 0x23342ff824505a2 0x285409f88f31256 0x1db4051877280a7 0x3742de876680f7))) (q (q (w 0x115446686010e2e 0x14c053c777142a 0x1ed4250879a80a7 0x25643c2847f0d16) (w 0x1d5208bc0230a32 0x23a43cd41d7903e 0x76e23f868b0f62 0x3ac029899f022e)) (q (w 0x266a029cba9096e 0x1b2a08bc35312b2 0x25dc1c4c853008e 0xd6422f84af071a) (w 0x122c40f81b101b6 0x14c28c8a670eaa 0x8c479866b01d6 0x1d5454a881e87ef))))) (q (q (q (q (w 0x8c28c83f714ce 0xfdc1a8811687ef 0x14c011851901d6 0xfde5768766822f) (w 0x14b4533849d0ecd 0x115c2fd847f0c9e 0x45c2c287b50eee 0x1db413c8772822f)) (q (w 0xffe5c483d684f3 0x8c28c844d1249 0xef43ba4409822e 0x12fc19289c2877b) (w 0x4ec30684b2864b 0x1a140be881b0752 0xc742ed83250e32 0x31fc21a87550dd6))) (q (q (w 0x25e41dd84fd15da 0x2c0c03d827908f2 0x125c3b687730eae 0x11fc345864f0a32) (w 0x1d8c4a088fe80f7 0x10e0218b448277 0x5f61db87d10929 0x5f4053811b0d09)) (q (w 0x11e4474861f086a 0x1a2c28c80eb092e 0x23cc335847f0d66 0x2dda053c0230276) (w 0x1ec053875d0c22 0x102422b85fb077a 0x14c01180eb022e 0x64455e883680a7)))) (q (q (q (w 0x18c405887b0686 0x57428c81f30eaa 0x1154319847f0d8e 0xf1c2da407b8026) (w 0x93440540a7827e 0x1e5c226875500c6 0x21940ae80a700f6 0x26542da81051006)) (q (w 0x8c28c813f00a6 0x6c4546800880a7 0xabc05e82f680f7 0x29e2108597040a) (w 0x2734082c39d0011 0x118c0dc8630822f 0x12dc26684cf036e 0x1d5421080cb022e))) (q (q (w 0xb9c3ff40a7814e 0x285424588cd01ba 0x8c05387770f6a 0x14e3cd805301d6) (w 0x1ed4029817f0f09 0xf943d840538f36 0x14e02985ec814f 0x12a08bc13f07fd)) (q (w 0x444029404b9596 0xd843014053827e 0x1ed40c087768277 0x1e5a029c05302fb) (w 0x2ea4029417f84fe 0xf5c054848a80a7 0x4fc61783d68153 0x1b54535848a8303)))))) (q (q (q (q (q (w 0x193c09f84cb142a 0x1441eb41b988fe 0x122c06d84b30712 0x18c2d141f38362) (w 0x6e40f987550302 0x3ac02980230bd6 0x18cc03185228373 0xa7c59141f388aa)) (q (w 0x11343aa81f30322 0x14c01185eb0a32 0x54402586f883e7 0x1eaa025c5b90026) (w 0x93422a86331002 0x1d543bb87b100c6 0x17ac0ad89cd0096 0x7cc09f85b90996))) (q (q (w 0x8c0dc805301d6 0x1dda0bec17d0097 0x15a20dccc2515fe 0x1f8c2aa41f38096) (w 0xd64202852f0b5e 0x118c1be8689162a 0x64437c8ad10252 0x19dc2fd8271170a)) (q (w 0x14fc4798457088a 0x132c2f58c2502b6 0x1d9c0f9813f0b72 0x5f40a880130f0a) (w 0x8c02580eb00a6 0x14e44487868097 0x162075c2390ea9 0x11cc48d415b8196)))) (q (q (q (w 0xf9430f88e908f2 0x163c11e856082fb 0x45c1e783d10eaa 0x45e028847f0d66) (w 0xdd40f9c0490df1 0x249402c88cb02b6 0x1fca0adc7b50f4a 0x6644dc85f301c6)) (q (w 0xc7c190819b037a 0x1d9c13d8aed0c6e 0x56c3da8a410f4a 0x11fc32785850eee) (w 0x115c2fd88f30bfe 0x1e6c647879b0096 0x6f616c844482b7 0x1ee2102c5eb02b5))) (q (q (w 0xcfc201858f0426 0x84e29a82e105ca 0x1d9c3c282e31721 0x17ec3898b7708e2) (w 0x1d54364877708ae 0x145c23f864f0fe2 0x8f61718bd88473 0x66c5f380e30289)) (q (w 0x8e411e8767148a 0x95c3aa85f30d92 0x84c43585d90fe2 0x193c28b831f0642) (w 0x23cc2ff847f0d66 0x1e943bb84570bf6 0x2f620cdc5570f62 0x1c4c37c82e31772))))) (q (q (q (q (w 0x91412c87670eaa 0x24ac57685a705ce 0x1ed40ad819b119a 0x1ec4025847f0c9e) (w 0x236c0ce415b840a 0x18542f9862301c6 0xc7c00882d905ca 0x1622071c7770642)) (q (w 0x19820cdc3ab0ae2 0x2bdc4e1843706e2 0xc7c071886b0bb2 0x2c643bb847f0d8e) (w 0x1e943d5850b120e 0x38e3d884570d3a 0xb8417282531665 0x23344958aed0b4e))) (q (q (w 0x241c008819b01c6 0x56c3d5850b1632 0x1a9c3d287b1164e 0x24fc32786b30d3a) (w 0x12c09f847f08ae 0x23a2008c2050f6a 0xefa071c3e5079a 0x1e4a0adc4a1096e)) (q (w 0x1814004419b8bd6 0x210452b85150162 0x12dc266843f1232 0x2c62798421172a) (w 0x2c43c286a502b5 0x11fc34580db09e6 0x2c63d288f30cee 0x1c9c05885eb0f35)))) (q (q (q (w 0x30fc3bb87b501ba 0x1e12058c04b0022 0x1e6c2658b95011e 0x2c43d28727191e) (w 0x30fc24b877701ba 0x4606d80110096 0x2c62fc86c317b5 0x16c12b825312c5)) (q (w 0xb9c56e415b92e2 0x44245419d8e1e 0x118c25b8a2a8023 0x1d52102c74111d2) (w 0x19dc43f406b80d6 0x21fc3c7423991e6 0x12c3d2423d8f46 0x9e411c879084f3))) (q (q (w 0x9fe00880130f0a 0x16c485846f1191 0x1e141d0862b00c2 0x1a44155429f8026) (w 0x4940e88407071e 0x23cc337847f0d8e 0x74632e86c10d32 0x125414f86910931)) (q (w 0x19dc335869903a2 0x1e141af88f30cde 0x125414f41d18026 0x1e141af88330726) (w 0x15c45db429f8026 0xbde5d480108557 0x4c3c2846f03b1 0x18ac24f834e83b3)))))))) (q (q (q (q (q (q (q (w 0x9e43c2814106be 0x4400988f30cee 0xa7c0e88510864b 0x241c479866f0cd6) (w 0x1e143d88535163e 0x17ac22b869d0026 0xbdc13c87b5064a 0x1e44025801104fe)) (q (w 0x9e6155866083a3 0xa042cc83df0819 0x524583834f00b6 0x1b1c35980130f0a) (w 0x23cc33b85ff08fe 0x265c315414983b2 0x36c0a087a51276 0x4400987850096))) (q (q (w 0x52448341d983a2 0x2c7c2f587b10a6a 0x1a743c287b50f4a 0x12c008801308ae) (w 0xaea0a4c2f703b2 0x4a41ed8a6317ce 0x216428484e708c6 0x1e9458f8b27120e)) (q (w 0x16e42f587b10f6a 0x1e140a8813f0292 0x19ac23f86c703a2 0x115c34e88f30cee) (w 0xbdc02580110026 0x130a0a4c5e70023 0xd2a0e8c6870d6e 0x2da436a41d984ae)))) (q (q (q (w 0x76616a81d884ff 0xe5a140c0610285 0x2d8a155c78508d2 0x285412142f7836a) (w 0x90e25b899f11d2 0x177c03d826511d9 0x1ae203dc54f0196 0x18c126858f045a)) (q (w 0x1d540d8807a84cb 0x14cc2a383e504ca 0x144256407b8022 0x18fc010845f064b) (w 0xe6421a86268043 0x139414b8371075a 0x1a4c01586d70782 0x108c11680090cda))) (q (q (w 0x843aa80630c16 0x1ec17b80a70f62 0x166c2ab8149092e 0xf14116866c8043) (w 0xe2447a407b87ca 0x90c03d805110a6 0x207c1ac845f0a8e 0x442a685190362)) (q (w 0x29e0a487b080f7 0x1d5405383e504c9 0x842cd853300f6 0x19b44c886d680f7) (w 0x18c3d883e5045a 0x1ec28c880d0eaa 0x2f42010c1490042 0xc8417e813504ae))))) (q (q (q (q (w 0x155c3d886d5063e 0x5243bb851b0b92 0x115c35e847f0c9e 0x157a03dc0110916) (w 0x1a143d58391076e 0x23a4232846905fe 0x125c3d8861f0daa 0x37423f868b0c9e)) (q (w 0x1a9c03d87850916 0x166c09f8021127e 0x1ec2010c1490eee 0x12240db407b8486) (w 0xe22053c35106a6 0x14403187550362 0x1ec5a687b10c16 0x29c21884210bce))) (q (q (w 0x742bb407b8022 0x8641cf8009036a 0x144c48689af121e 0x16a4249832481bb) (w 0x1244143825d10a6 0x2b6c5b8828b031e 0x1b2a09ac54f0bbe 0x18fc1b580030032)) (q (w 0x179c06e81b1026a 0x8403d8011124a 0x201447441358b36 0x2dc20dac7b107ca) (w 0x85407f8aaf1672 0xe2442982410d96 0x12dc26e81b500a2 0xbc439440ff8362)))) (q (q (q (w 0x109c2d4800916e2 0xd641b380ff11aa 0xd4409f880d0c7e 0x1ec207fc54d06a6) (w 0x3fc49240a38146 0x4406e85e7026a 0x862cd802100f6 0x17da03dc9011215)) (q (w 0x122c0308743011a 0x2bac4b684750286 0xac5d3847b0ee2 0x32c05e80090e06) (w 0x29dc27485170186 0x1af447985ff1436 0x19dc35382ab08ae 0x1d5421a868b0cd6))) (q (q (w 0x29dc23f88f3127e 0x1dcc50d818109d2 0xae24b813f0ede 0x1e744e1854304f1) (w 0x1c2c5d382df08f6 0x1d5406580bd0012 0x23a421a825704a6 0x1e7c260822314ce)) (q (w 0x193c06185170b92 0x23623f86b30d16 0x11d206ec8e90f61 0x142c4b687130152) (w 0x1ec430f80bd0f56 0x2e9c00440a38146 0x30c28b80cb0146 0x23409f893f0d4e)))))) (q (q (q (q (q (w 0x166c01081490056 0x2e4a015c9250022 0x194403d811b07ba 0x2e4a03dc35f027e) (w 0x1a2c03d83e5157e 0x16c2fb835f08fe 0xd7c3ed83d700c2 0x1e143d288f30cee)) (q (w 0x166c24b81490056 0x28dc082402b8042 0x23a41028463096e 0x30c3d884210c3e) (w 0x1a2c2cd802b0bce 0x1e9202dc01108fe 0x16c3c2807b811e 0x166c0158021092e))) (q (q (w 0x1eec49540218f36 0x512015c47f0d66 0x17fc140815b13d2 0xc844b1405b91e6) (w 0xf5c2d380e700be 0x11fc32781d90ffa 0x16c21a81d080bf 0x1a2c30f88e902b6)) (q (w 0x17fc140845108fe 0x843b3405b91e6 0x1ddc02d87b08043 0x166c0a48021092e) (w 0x6444e286028043 0x2004041880a80b7 0x20e0418794811b 0x144c2e1896906ad)))) (q (q (q (w 0x23a41af8a42811f 0x28e234846507ca 0x2862054c87908ed 0x2f60038109073e) (w 0x39e10280a30f09 0x19141af816715dd 0x3fe22b869d08aa 0x23cc3478ab301b9)) (q (w 0x1c4c03c8790826b 0x10145b788de80f3 0x50e22b86bd0b42 0x29720a4c5350a41) (w 0x56e05687550c4a 0x52622b869d0291 0x6063a685350e1d 0x9da0dac5350ca9))) (q (q (w 0x1be458f879107d2 0x68c3aa41b78f62 0x7460fe87548347 0x1d520fdc1fb0ea9) (w 0x6cc3aa41af835e 0x6960d287548367 0x1d520fec8070ea9 0x8ec3aa407180e2)) (q (w 0x8561318754840b 0x1d52101c2250405 0x6c43aa41f983f2 0x1be03787548363) (w 0x1d52036c06d0ea9 0x19c3aa4219846e 0x69e0d3875480cf 0x1d52116c2610ea9))))) (q (q (q (q (w 0x8d43aa423784ba 0x8ee11288ce846b 0x1d5200fc225003d 0x21243aa424190a2) (w 0x9764ee87548487 0x1d52130c225136d 0x89451d42639376 0x9e656b875484cb)) (q (w 0x1d52143cacf0ea9 0x2a0c3aa428b929e 0xaae5068754852f 0x1d5217bcad90ea9) (w 0x2cd43aa42fd8fd6 0xc964fb875485ff 0x1d521a1cad30ea9 0x2e2c3aa4361901a))) (q (q (w 0xdc65bc875486cf 0x1d521beca010ea9 0x894100438996ea 0xe3e42e87548403) (w 0x1d521c8cc6b0ea9 0x1f643aa43979076 0xeae4f187548733 0x1d520c2c1850ea9)) (q (w 0x96c3aa43ad8d92 0xede5dc875484b7 0x1d521ddc8450ea9 0x8943eb43bd95ca) (w 0xf16112891e877f 0x1d521e3c5db0ea9 0x13b43aa43cd93ea 0xf465da8754879f)))) (q (q (q (w 0x1d521eec9f90ea9 0xaa43aa43ff904e 0x100e2bd87548553 0x1d5219dc33b0ea9) (w 0x2143aa41f183e2 0x101e33e8754810b 0x1d521f6c3ed0ea9 0x22cc3aa4409928e)) (q (w 0x108e22d8754881b 0x226a218c9090ea9 0x2b243aa4437844a 0x113611289728893) (w 0x1d521dac3b50ea9 0x27c43aa4451963a 0x1196595875488b7 0x1d5210ec21d0ea9))) (q (q (w 0x2d3c3aa446f944a 0x11d65b3875488e7 0x1d520e9c1d30ea9 0x210c3aa44779196) (w 0x12263ac875488f7 0x1d52248cbad0ea9 0x97c3aa449593a6 0x1266507875484bf)) (q (w 0x1d5224dc8950ea9 0x29cc3aa449d94f2 0x8fe11f8754893f 0x1d52256cbaf0ea9) (w 0x18843aa44af945e 0x130e2f887548983 0x1d5226ec8990ea9 0x48c3aa432b8656))))))) (q (q (q (q (q (q (w 0x6ee0dd87548247 0x1d52272c95d0ea9 0x8945ad40f381e6 0x13ce339875489db) (w 0x1d520e7c1cf0ea9 0x8943f7437586ea 0xb8e1718754844b 0x1e12288c6250ea9)) (q (w 0x29740b245218026 0x148e06d88f682cb 0x4c0a886df029d 0x2b46298a5c8a5b) (w 0x99428083a28a7f 0xd6402d43a384c2 0x1406008873e80b7 0x2914435819116f5))) (q (q (w 0x1f9a2a1c4550c8a 0xaec2c683210a6e 0x2c229bc1eb1256 0x1b1c12b8253063e) (w 0xb6423f84fd119a 0x60432186548163 0x297c38941818f3e 0xc74495425782da)) (q (w 0x1e6c0be87a48a8f 0x11fc34586b30f62 0x11ac2ec417d8aae 0x1e6c0be82d90a42) (w 0x14fe0bb853e82fb 0x26e20bec17d0f69 0x1e140248c210a76 0x834363831f10de)))) (q (q (q (w 0x1e9427e847f119a 0x1ddc16c817d0b0a 0x12616085010936 0x19140bec7d30f49) (w 0xb64024820d88aa 0x126c12b40498f36 0x157e0cc8a6c8a77 0x12429d82d90419)) (q (w 0x1ed43cd82c10a02 0x8361f485fc8093 0xb0a29dc1910b61 0x5e40ad45618e8e) (w 0x11d41a180f082b7 0x1b42a145698dd6 0x15a459386f90162 0x23341228259142a))) (q (q (w 0x1243d882d909fa 0x167402485eb0a02 0x1ec42f580488ad3 0x11c450445698ad2) (w 0x9641064571910e 0x1dbc3b986eb0a6a 0x1c4c1af8570841b 0x23cc33b82d9036a)) (q (w 0x126c2b4852114be 0x17ac3d282c10a02 0x6643d240498092 0x12416c855e836b) (w 0xd0c00440498f4a 0x96437b8475012e 0x1243da455f848a 0x15a60cc82c88093))))) (q (q (q (q (w 0x147c3a5802f0b0d 0x15a45e8402f8ede 0xc7c0c98bd08ad3 0x1dbc13d8321148a) (w 0xba2b8c96b0fa6 0x9342d381d905a6 0x11fc32787730672 0x15a2017c4550c66)) (q (w 0xb54169830303be 0xce613d85710682 0x15a63b680210e59 0x15c639f80210f35) (w 0x150c12c806d0df1 0x23a421a853710d6 0x1e943d883e50c3e 0x1a2c35986010f36))) (q (q (w 0x1ddc2ab847f08aa 0x66447e44358ae2 0x10d4017827b0f4a 0x14de08884358aae) (w 0x2cc37580f109c9 0x1db44df8ba502de 0x1f405681ee81e3 0x15de1e8814f0a87)) (q (w 0x126c12bc2570f35 0x10d416085370af7 0x193c19c87b08a6f 0x1154300864508fe) (w 0x14dc3bb84570d7a 0x1242e48557086a 0x187a19cc0490bd2 0x1e6c3d287b101ce)))) (q (q (q (w 0x19ac23f868b0aae 0x1cfa073c49711e6 0x17a419c80e70b36 0xce407344358092) (w 0x248c31a84d68673 0x297c61c84d78e26 0x1ec4474861f158a 0x14de23f868b0f36)) (q (w 0xb0421a849b0672 0x1e1449186f88b0f 0x147c07f872700ae 0x1ec437f87910296) (w 0x1e6c01783390f4a 0x17a421a85570b0e 0x15ec088802f8092 0x1e920a5c02f0582))) (q (q (w 0xbc290814b01fe 0xed2017c0490bd2 0x6542fc40ff82ee 0x270416f8a450642) (w 0x11fc32783e105ae 0xba0a5c4550c8a 0x1cfa017c0490bce 0x28544e0404980f6)) (q (w 0x65630b86f880f7 0x5d4063846510d9 0x20744b384b085bf 0xce60ba84cb01ee) (w 0x297a1dac4c50f69 0x58c37c43e18912 0x104c2d044358e4e 0x186c0cb850d0bea)))))) (q (q (q (q (q (w 0x77c0c385f30592 0x180435e8303060a 0xd0416a82d30c8a 0x77e57f845508ae) (w 0x1132181c17714a5 0xc1628983690182 0x31f4123831f0275 0xb6446184fd119a)) (q (w 0x2b9c1bb86028277 0x230c09d879718fa 0x9aa09dc2d90f0a 0x29ea1bbc3210fd2) (w 0x3040c786e513b6 0xbdc239837d0012 0x2d5c0e642f78a26 0xbdc11585ed0012))) (q (q (w 0x1dca17bc513075a 0x1e14235813b0d9a 0xc1428d82d90f36 0x6e439f82c105ee) (w 0x11363da802f0046 0x7c0c5829b12c1 0x23c4af8549084e 0x1cfc17b85130b86)) (q (w 0x225c610401f8046 0x1ddc18f879b15ce 0x13f436388cd048e 0x1e1428d847f05b2) (w 0x8c39f82f7060a 0xbc0dc844d0b0a 0x25fa047c7b50582 0x9841cd835713b6)))) (q (q (q (w 0x257c21384a90cea 0x23c0e685c3003e 0x8c39f82f7060a 0x6e4160802f0a26) (w 0x114c3228560811f 0x14cc53f430588aa 0x144c18286030322 0xb643cd852108d6)) (q (w 0x1ed401781b9011e 0x242558b8c860b 0x109c254867504c2 0x7342e1801f12be) (w 0x54400982f7060a 0x6e439f8513011e 0x7e01782c10046 0x1dcc50d824d0055))) (q (q (w 0x23e29d82c88047 0x16d2182c5b50ad1 0x88c3d8444d81e2 0x2bfc30081eb0f36) (w 0x155c3bb847f08aa 0x7c2e4802f0a36 0x95c07983d083d7 0x3ce08881511022)) (q (w 0xb4c5dd41eb83d6 0x1ec446185a703b2 0x77c290425784f6 0x95c3bb41df84f6) (w 0x1724017851b0aae 0x115c35e847f0c9e 0x77c3bb4257803e 0x146c2ab81eb04ae))))) (q (q (q (w 0x77e00f85e7005e 0x77a0f5c56f04d5 0x1db20efc01f0bd2 0x840bf42578042) (w 0xdda0bfc73f04ae 0x230c0ec83eb063e 0x193c3d886ff0b4e 0x1be212bc47f0d66)) (q (w 0x1d0412c8c390a7e 0x1a2c3cd87b10446 0xb042e4851b0982 0x144c1d6853708fe) (w 0x77c017801f0eee 0x95c011426b82fe 0x146c2ab826b0f36 0x17a4017801f0b92))) (w 0x23803e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666362994),(8,16644522015),(9,1761313),(15,136355213951031),(16,1008908577622196255),(17,1080993115667882016),(18,2066283060076048810015),(19,136901748514995),(20,435805674616520401644369838214),(21,36271944012020027274690592),(23,129208052826167),(27,1085460978416574510),(28,1008909131271200861),(29,132503030603822),(30,12550856818),(33,698136016897056817),(34,8855495628299160346738),(36,8486213905325721575456),(37,136354945515551),(39,111611974221965),(41,8634085152665811779610),(44,1035928528602734689),(45,8522940745992001486887),(47,284760365137910550892567068703),(51,79724190720046),(53,79724190687278),(54,87420906364974),(55,87420772114478),(56,87420772081710),(57,86871284777103),(58,648596970684858415),(59,1080993118353318027),(60,12618554814706702098519),(61,837755296289128473),(62,123155504037921),(63,517946396431884314),(64,842273747042017394),(65,128657893703713),(66,1062978719843835950),(67,11806758473766678151200),(70,6125867123947898378954145863573518),(71,11437747015705591955502),(72,34457448261756137867935784),(73,594282854058195322348644794508),(74,544750443698991235197847158899),(78,124255217016946),(81,58492806419150407278871016666615701536),(82,6862891420187701469210),(83,9187519000632232583282),(84,1058470167984726155),(85,121508719665298),(88,36574212409955274770014240),(93,517972787932028935),(94,8670956120620299018355),(103,326708295050078081655874518054824764432416),(106,72543814282076662012780625),(108,75263159303789047847223432),(110,1585399016740061216),(113,58492806847479776270408966346908098587),(115,72544220182543468266930208),(117,792727002435403815),(118,1040455773098917927),(119,27202970889757340920266758),(120,8264979101967637135393),(121,15032762401),(125,13355960682153648021546),(126,132503030833198),(127,1085454931639541806),(130,8634067138824708964486),(136,15033679905),(138,972895731307823218),(139,4036739801518577039254049286885097070177542159),(140,1116994972370288697),(143,479164762186153258074321786725239284277274),(144,136351656902713),(145,6383339152709354840110),(146,50583642456090),(147,846779546564911218),(148,8302021240248908120221),(149,1035914782559297551),(150,69521499733040088539127879),(152,157232310509594),(154,1080983767806124064),(155,842268248410013742),(156,69823362131476081516896302),(157,41210936202299088056690977463641432096),(158,842268247806033966),(161,66194370739048437453832234),(162,1288047087694594062),(163,1540287703315832914),(164,4464621029226292109359),(165,284757342454570750233075253273),(166,202317723697169),(170,12986944724889504055321),(171,1117009268505206898),(172,1121523314097201198),(173,1013430323353165870),(176,871582331471207838678326116464),(178,48060557371437226769784865),(179,108210298300753607003660335),(180,86871620321313),(181,136349643186265),(190,1396242332080594991),(191,8855446063962300801056),(192,4868347803238117938556428720988207),(194,1085496713215565870),(195,222104838832168),(202,79168595681312),(205,132506587021408),(206,72542412068318283310170144),(207,10847144921538958262311),(208,6125540256393235927987932551790632),(209,100616656707630),(210,92919940833326),(211,127004935774254),(212,1121499123834781831),(215,100616522227758),(216,127005875298350),(217,127004801294382),(218,126447528566823),(219,8855473103151311970391),(220,136351925035063),(221,71032878246906565814698030),(222,8120623154),(223,50180425797706665224329715836525076522),(227,127006882013353),(228,8855473083357954695207),(230,1058472921126355058),(231,833264898251276334),(232,129204093018158),(233,8523238035801391841326),(234,11208376458),(235,1040455772025577518),(236,1441214006856851488),(237,131956428472352),(239,129205099454519),(243,32340684347767820887670790),(244,7342497225312351914061631659786246),(245,7464513553994379998260925821222956),(246,10994750418568285085706),(247,87420973473838),(248,1085462628623540270),(249,963849492007493664),(252,102815813951534),(253,129205167022126),(254,1044962120431624238),(256,8707921672960638025775),(257,1053936882281431087),(258,96768433111086),(259,1117010917369258014),(261,166029410254865),(262,594280738954447753419766038560),(263,9150404803109803728950),(264,34760565381062160053256230),(265,111225640025576760706310201),(266,132503030800430),(267,58830449500202),(268,94019452526638),(270,1080993118353317934),(271,136351656050720),(273,1020098864315165366542743765024),(274,71032952232041246001872943),(277,9150666051479267237934),(278,97318121644078),(279,1360113478899417102),(280,1360113478899384334),(281,1360112928808026126),(282,97318256042030),(283,97318390079534),(284,63228831555671),(285,1053958323831988271),(286,103372308198059123491627095),(287,614088081851533394453029871662),(288,1085494517078237230),(289,1062978718233223214),(293,359),(295,4169428079252425007121),(296,3154370586),(298,10805018672),(301,72845861012834956428271662),(302,68613440138141325228826670),(303,8892366574258851520558),(304,8670987639222432776239),(305,6899902023371278147630),(306,8523413684433464639535),(308,1035914785915191329),(310,72544035498893657992716330),(315,58829979648070),(316,132503232192558),(319,1040432126820319264),(320,157232310509575),(321,1013431426891849943),(322,8782565635006407006921444039057414),(323,765704855117422638),(324,828762948898177171),(325,792727003308638254),(327,102816485367922),(328,1121511768084078706),(330,102816619585650),(331,101716235460654),(332,102816350888050),(334,819754100241612915),(335,7018540703383674711204479551922202),(337,1116992773749678110),(338,436899195325374489),(340,1058448728715903022),(341,8670987648018592907310),(343,115461137539186),(344,103916131229862),(345,8043600134497370824751),(346,71032915316054891789631602),(347,1058448727105191982),(348,767592345856524664549379858479),(349,62129386946608),(351,75264635128894884081279129),(353,1396146674501828646),(354,170428060852274),(355,170428060852262),(356,170427993702438),(357,30238650351630),(359,1121499123901980838),(367,1013428124329943086),(369,1058469619772219438),(372,12684034080),(374,15032655897),(377,104584702257691367991140371),(378,517946396431958049),(379,9150643533476633919534),(382,1058448727910498350),(383,6789226065277897228334),(384,52177229451551811489398441050619756571),(385,7896026207201227055243),(386,123157785854010),(387,50031738830877),(388,8486322008206633984042),(390,1013430326775996573),(392,100615985447050),(402,1085460978416599086),(405,6899838974626769027118),(407,16644243513),(408,9150666050926557913120),(409,9150666024530091565088),(410,15099961399),(411,103372308143979643743690822),(412,1013430323353198730),(413,842272097036230702),(414,1771099123350495289358),(417,11812266030),(418,175925887434800),(419,175925887434784),(420,175925887369248),(421,175925618933792),(423,188022327492678),(429,3357699280767576850446),(430,3948040130967558660110),(432,1044962122311065646),(435,129205166727214),(436,1058472920454586482),(438,63228026224727),(439,188022394642514),(440,842274846687969326),(442,1085458779393286190),(444,8357263916845346266568618412441632),(446,1085494518957285422),(447,1049459124130234482),(449,1630431714545983530),(451,1441214007192444960),(452,8080516174183534911534),(453,15975272211790069760031),(455,842269897073451054),(456,74962256293718160435380270),(458,1558295504352436235),(459,720663361889591342),(460,8080642274971020574766),(462,1053963273782313099),(464,1558295504352788506),(465,39050758172415139412622378898407079983),(469,6936818045460759494702),(470,129207784005678),(471,508939195633606673),(474,136347159846967),(475,1058442679187234862),(477,6936818037214422122542),(478,1121523315976249390),(479,8633918497493259206703),(480,183623811153934),(481,131957301846188),(482,70729060223369592003510319),(483,1040455773166034990),(484,102816485187731),(486,1040428280677720110),(487,1044962121572474926),(488,720663361889640494),(489,183623408467982),(490,270242368069033998),(491,2147737614),(492,252227969559552014),(494,1058449279075696686),(496,87421711753262),(497,8855495628299160141870),(502,842273747645980718),(503,9150602976892342558834),(505,1116992773347008562),(506,132505379938449),(507,1441251944437350432),(509,1121520566727778418),(510,11806974655894640771104),(511,6973675497664468336686),(512,131956429430928),(513,8670987630975223283758),(515,8486322025807008301102),(516,1085494515199189038),(518,986391134677852206),(520,53332421509149),(522,9150593966938469662752),(523,93698650796005209822994463),(524,170435509944375),(525,118211795902578),(526,120410819158130),(528,120410953375858),(529,8080525187430506258478),(530,118211661160562),(531,120410684416114),(533,963886882650996851),(534,69521278372114504304230430),(535,614089292400828640247793467506),(536,72844680538322124657705006),(537,120906233092572646318964786),(538,10470162465),(539,1080943079433035808),(540,1058472919582457970),(543,53332488683552),(544,7859263338288086687922),(545,1035947768780882007),(546,3758546994),(547,9150602992287317287026),(548,792726452881645614),(549,66524144877593),(550,1008908575005065249),(552,71031291678273249297186862),(553,66528238829624),(554,432),(555,420),(556,684626315781218328),(557,102815008645166),(558,517964540790104090),(562,720663362090917934),(567,8670811982342277775406),(569,1085494518957006894),(570,1013397337668722734),(571,824250549150687278),(572,1585333595798052896),(573,842267148361449518),(574,85772108693537),(575,413),(576,424),(577,1121522765482598514),(578,1558374128561127450),(579,63228026216518),(580,716158662683484206),(581,2147737626),(582,123709622419609),(583,1053962721878499375),(584,74962256293718159294316590),(585,131956428898385),(586,1040424433326628910),(588,6936818029516498550830),(589,8671005642624014049326),(590,72846303838283764163731502),(591,1040424983082360878),(592,12987052816778924843040),(593,343),(594,3383355),(595,5906292818),(598,6899902026120057217070),(599,8633913987296629211182),(604,1747449987975569480),(605,1017933926738837618),(607,1837521980522823709),(609,71032730817071915744944174),(612,1058469622188712090),(616,57494912166266087438690674832132268058),(617,517972787932479526),(618,63779392733266),(619,64985629576050469742846007),(620,124259646742642),(621,1080963976328511545),(622,1085494515131858990),(623,12987052816778589241376),(624,12987624799770459693088),(625,16375767154),(626,716158662750642222),(627,7627032830268672713277070407041111),(628,53332488618016),(629,14429904920),(630,8855473083357954768943),(631,10551929453568162258958),(632,1657403835830640743),(633,8855495621700211531822),(635,108203104088588605979025455),(636,97024377391585950889074720),(637,32989308665882),(638,66524144861216),(639,481918149437308975),(640,16644522142),(641,26391433527334),(642,11878760480),(648,986376289995808814),(649,129208120270962),(651,15436898419),(652,15705333875),(655,463901001410535438),(656,704545),(657,12765845020178352136279),(658,31133049948863736691679246),(660,11437229050620012666911),(661,9150666051479267647654),(662,6715330999843625779233),(667,72543814300094911564144672),(668,36573880323514957748928556),(670,1035907085977788447),(673,8264857496537065177121),(675,12683968544),(680,8892393607402762928297),(681,1116971880478400527),(685,71032915243979706371031154),(686,1441218405171699737),(687,614086267429588117407538749486),(691,188030649040983),(694,123155772473377),(696,123157785853984),(698,13429720619805338624043),(699,8264862008383767953441),(700,1080950779504500769),(702,53330273763357),(704,130307833036989),(717,119859249938463),(718,544997681010171936),(722,134705409581170),(723,62126433886240),(724,124808731189362),(725,70730425575205709320650908),(726,134155586650226),(728,93469629595694),(729,124258908258418),(731,1085487363003785247),(732,10604478497),(735,136905641074802),(736,136905640812658),(737,71032915284526946693070962),(743,4464621025927287398432),(744,517946946456313882),(745,6368825186185023938097789209231366),(753,12618608894186114187351),(754,12987624804171660402720),(759,213856219643910),(761,213308745809960),(762,222652312666118),(763,224851335921670),(764,224853617901608),(765,3449143),(767,3514655),(768,3547451),(769,66527433523256),(771,3514653),(776,1117015865104793657),(777,25841274978329),(780,220455571390504),(782,3186983),(783,62128917250080),(789,56630687907854),(790,166579770155046),(792,157233317150751),(793,3547439),(794,9664602161),(796,103916399558813),(797,12282175626),(798,2629943),(800,3837386676579871416367),(802,3547447),(803,409845160357371918),(804,96768432914478),(805,13873068559294688067700),(806,10551929453568162258970),(811,3547457),(812,31133049957870934872547345),(815,66524480462880),(816,224306009833544),(817,188023401275474),(819,3383631),(820,3481935),(821,3514703),(823,3514715),(824,103911432511520),(827,3514711),(829,3383643),(831,986403780672577675),(832,100953940049995807582715918),(836,396364600662482975),(839,3514721),(842,47834259308575),(843,481941791085092944),(846,3449191),(847,157232310509585),(848,990912328102273183),(850,136354475982937),(852,3481963),(854,842266599142613106),(856,1017931725836279922),(858,4169211886128809115673),(862,3449203),(863,4169401060403506962464),(866,1441184320109936669),(871,58830046847058),(872,8338770595064497520754),(873,1040432681274703918),(876,1585320401255899168),(877,1085496717980688557),(878,517970588104065111),(881,8080516178031825715357),(882,9150643533480057020530),(884,8486322008206566809616),(893,1116978479695863836),(895,16106528815),(898,1117015867252736089),(906,32438814482449),(909,981870490875019297),(916,117658348617867),(925,856725237389422654143160631322),(926,50029926801427),(928,1585329197751664672),(930,3506223),(933,11142297321521979711530),(935,128657558823059),(936,1360149213027319846),(937,71031291804385585078034547),(943,7626800098753644282063944331755574),(948,614085967375191324306421792800),(958,8486511197880870289497),(960,1035951070201561121),(961,15705260107),(964,7261716727097430492021553269448794),(965,9150296712869919252510),(976,1441283825912373280),(982,463901001343385614),(985,1080966175620202557),(987,986407080079966322),(990,9150621011627119288416),(991,9150621011629736509529),(992,1504258905356886023),(994,157233317142554),(996,36574175471422334782791712),(997,8080637777418975797363),(998,1058473471284658290),(999,3383599),(1001,1396172513092231215),(1005,12618090908207934595091),(1006,1058448728715944075),(1007,3481959),(1010,3547423),(1014,2039904),(1016,1441214006924009504),(1018,4026990640),(1019,594278926598772041047759052832),(1020,614085967374930066595136536608),(1021,846779544954364018),(1024,11142315338119512449038),(1025,123155906691105),(1028,842271545871089778),(1031,1121525514999529642),(1032,15033565217),(1033,1441184870067208224),(1035,1035951069262037025),(1036,8523287577596651708530),(1038,986376289995956359),(1040,102814874558598),(1042,3481903),(1044,50032745693198),(1045,3449175),(1046,3247018815222586793998),(1047,12765664862997775466522),(1050,34760196392146288641310745),(1052,1117016964952383602),(1054,103366643826827),(1055,10201727009),(1056,136354475475033),(1059,102815008776326),(1061,1062978720179241074),(1062,1396182408629633049),(1066,10469482555),(1067,1035930179346415677),(1069,8634112177563386011744),(1071,1008906378532036633),(1072,1288079523354763275),(1073,3481969),(1075,129206173802669),(1076,6494024117452704669832),(1077,3758489632),(1078,118208171425926),(1079,14429708426),(1080,102816753819802),(1081,17833685210871661313736710),(1082,136355885252797),(1083,581898015048859899945064489075),(1084,129207784136843),(1086,1117021357562339383),(1087,1540294301392265303),(1090,136349642858551),(1091,1540297598853234713),(1093,990912328639144095),(1094,129207784038539),(1095,96723216208173269390852128),(1097,990912328639144083),(1099,33853797224876791600390188),(1102,131951059410991),(1104,986406529451376754),(1105,121510599155912),(1106,120410617782426),(1107,131953543487632),(1110,1121524412870746278),(1111,1080983763846643793),(1114,75262532168530987465097330),(1115,720663361889640587),(1116,100617260679225),(1117,842273747041992818),(1118,1013397337668722827),(1119,119311374540934),(1120,1017933926604423282),(1121,62126165450784),(1122,1080957378722119729),(1123,1017928977057505394),(1126,4026990624),(1129,127007620407462),(1131,986391685037965471),(1134,1657386792527921199),(1135,58830449360938),(1136,1693419987324829721),(1137,1099002566443196530),(1138,1657386792527863855),(1139,986376289995956366),(1140,1585329197751697440),(1141,842260551761535118),(1143,950359589014364275),(1144,183628039061574),(1145,428),(1148,118761685926023),(1150,3691397158),(1152,1837521980254511180),(1154,11806425144171730042905),(1155,13208413754460270772294),(1160,8671014676764995158130),(1161,1044962122311344342),(1163,123155906789409),(1164,1117016966630621298),(1169,118208171581585),(1171,12322934004627232448586),(1172,12013617286),(1173,4026925088),(1174,128657558593683),(1175,103915929870504),(1177,124259109585010),(1178,3210111812980367835146),(1179,100615985381510),(1180,12282224778),(1181,10469253151),(1184,1117024661197946937),(1185,33853797224871843798065199),(1186,1445722004530806822),(1188,1116992773347049504),(1190,1008893184392298522),(1193,136899802136609),(1194,96723215838844014482128951),(1197,1121523315976626377),(1204,1085496717980950733),(1205,1441214007192518703),(1207,198465338834984),(1213,87421443195014),(1215,127008761258150),(1216,1058449279075737739),(1217,36574175471412439178207279),(1218,6899902032168378056819),(1220,91268995489841),(1221,7748434218219788238904),(1222,1080943082922696719),(1225,986391685037818015),(1226,123155906756641),(1228,70730241085215083955568755),(1230,842274297670320242),(1232,136903762043084),(1233,8634112174271494750222),(1236,6936818044912748806259),(1237,1040455772025462919),(1238,235850613473294),(1239,1017933924591100018),(1240,12987192428367037726752),(1241,846779546565034098),(1242,1121511768487010418),(1246,1121530463204868153),(1249,224857711607857),(1252,1121520566459342962),(1253,12323136689149311533103),(1255,8338914727845095194738),(1258,8264825971336050040848),(1259,963853889651212320),(1263,98967926177959),(1264,1008926173902356513),(1266,8080367511959618904096),(1267,8855495625552462184620),(1271,986403780672577695),(1273,102816485294234),(1277,1058472920589369458),(1278,1080950781651591198),(1282,1013412731167154318),(1283,1630361895557619754),(1285,824246153520496785),(1289,1121520564580032626),(1290,12483526717),(1291,1098998718152204402),(1292,8080637785666051260531),(1295,100615985537169),(1296,846779545021571226),(1297,8634062599486725767282),(1299,103915862761628),(1300,842273747042099354),(1304,986375739971616902),(1305,1017933926738862194),(1306,1117016964482875506),(1307,986407080079450226),(1310,131957301944492),(1311,123155772538913),(1312,100063678693408),(1314,11437499272096421175334),(1316,8855495625552529277082),(1317,8855495625550381531290),(1319,1116954833686224928),(1320,12214280217),(1322,8523224525001234464906),(1324,8486511180284925698087),(1325,11806461172968749006865),(1326,87421443260554),(1328,86871082655759),(1330,202317723664401),(1331,3154378783),(1334,3758546982),(1336,986391134678106271),(1338,86864572964890),(1339,53332220182560),(1341,1040455773099180166),(1342,1099002568590942322),(1344,14429708312),(1346,1040432681274720302),(1347,8670811987840976789619),(1348,1053962723422060682),(1352,118210050646062),(1353,85768417288283),(1354,14362935495),(1355,8264857502583775559738),(1358,102815948431406),(1359,9150593952648576835612),(1360,9150566928848098377817),(1363,11807033199947459985440),(1365,14160683078),(1366,8634062633022300250250),(1368,986391685037899935),(1369,119857237205085),(1370,69517699212831160720064556),(1371,986406527370879090),(1373,8043483056850581782560),(1376,995413728706117746),(1377,1117015862554853409),(1378,123159933321309),(1384,123709286916241),(1390,8855274910680699306016),(1391,1058472916428152946),(1392,1116978479159509025),(1395,544988887064903712),(1396,1058466322579603590),(1398,1441218405239021600),(1399,5839142982),(1400,1837532977048485940),(1402,9150548933144977547322),(1404,1117015863091470423),(1406,1058472370967634059),(1407,63225878478903),(1408,7895918098815776399390),(1412,91277847448039477437923375),(1413,8486511163792654278743),(1414,1008921775722152029),(1415,66498484158208914712928410),(1419,120410617364573),(1420,108203325485551235583762470),(1421,123151476981792),(1423,15435751495),(1426,119854485659731),(1427,136354877808745),(1428,720663362090942603),(1430,1116979579208007713),(1431,13208413754460270682150),(1432,8338910223695779127410),(1435,96767426256942),(1437,103371422700298190545748056),(1438,981871590655615114),(1439,12617998483),(1441,909812896971366493),(1443,842273747646120104),(1444,1017933924859535474),(1445,8338910223695174844530),(1448,990912328102273181),(1449,1058466323049701515),(1450,6899906535768945041562),(1452,15503999111),(1455,1269903),(1458,12012945463),(1462,8634062633022300176498),(1469,91268994965550),(1471,10201014327),(1472,1008926170479853643),(1473,96723215973965198516518944),(1474,1396146674501730335),(1475,9150620988537844391975),(1476,1008893184392421391),(1478,87971601793159),(1479,10201341985),(1482,990912328974418034),(1483,8302025743848803926161),(1486,8338914727844826472562),(1487,8670960626971792859293),(1493,87421711687819),(1496,1013413282802032797),(1502,111834161457776018038775858),(1503,8264961083726608728111),(1504,10200817695),(1512,7504788693721075031186426613301288),(1517,113652751966364216383176756),(1520,1396146674501828639),(1521,842272098311438490),(1522,96768164479022),(1526,9150233632238566301712),(1532,819741997224288271),(1534,1040455772226789511),(1536,1116992772810154000),(1551,108203325485551235583762519),(1552,13872496536165609562167),(1554,16643465271),(1564,117657945514073),(1568,14429905034),(1570,128655343083563),(1571,1058470170803527819),(1573,1777863),(1574,1040455771018895529),(1577,986376289995858059),(1578,827018904956652917954401984559),(1580,716158662213771398),(1585,827018908129600988872463540271),(1587,1558330690402746459),(1588,842273747645841542),(1590,8486466127797655748697),(1594,128650578813027),(1607,16644964449),(1609,6973639401789924311054),(1617,1035914782559707169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a100c5830401 0x2b403e42578222 0x2d640048adf07a2 0xbc2898257075a) (w 0x17a4011815103be 0x424524426b803e 0x6241004377873e 0xe6c1ab854d044a)) (q (w 0x144c2e1837704c2 0xd540c689e68403 0x156c5a584290536 0x1c1d142618a26) (w 0x9862898261000a 0x98410085e904ad 0x7c011801304d6 0x179c0ef82c1005e))) (q (q (w 0x4440bf401f803e 0x36c07b80a48047 0x1a2c58b88e8805f 0x142c2d0840508fe) (w 0x1e9413d84570d7a 0x8c01787b10f56 0xbe3cd8777003e 0x4d40a583e10e25)) (q (w 0xbc01187a50f22 0x1fa017c79b0eee 0x24b44cc807f81b6 0x29600981510a22) (w 0x1fe0a8807f029d 0x14403684930d01 0x4c479866b00fe 0x8c017844d014a)))) (q (q (q (w 0xc042e84023803e 0x180423f864f15da 0xbe13d801f08aa 0x1ddc01185e90769) (w 0x186413e84328047 0xcfc52240a583ce 0x9ec27f81991612 0x8c3bb87ab0f4a)) (q (w 0x7c22a86330c8a 0xc8c1f087248047 0x12c01788850546 0xbe57f82d90582) (w 0xfca0a5c06d0a85 0x5fe13d82c112f6 0x1cb400885e90609 0xbc2f4857083bf))) (q (q (w 0x2a020efc02303be 0x1c9a100caff05ae 0xf8423489c3097e 0x1c4c3a088e90446) (w 0x11fc12bc68b0f36 0x2bfc16b82d305b2 0x146c10087850f62 0x77e3bb81df0046)) (q (w 0x1ddc0ef85e9005d 0x77e088802f8046 0x17a4011804b0e7d 0x52c03f404b83be) (w 0x1bc0bf40f181e2 0xbc025807f00e2 0x12c07885e90eee 0x17c3d5402f805e))))) (q (q (q (q (w 0xbc3bb873f0f62 0x934447404b803e 0xde4308405f8f4e 0x146c12687f10b3a) (w 0xc8423f86b30c9e 0x227203fc2c10666 0x1ebc27e813b1246 0xccc191807f0e46)) (q (w 0xde203fc51b0582 0x146c3cd807f0b92 0x1ec402586b30046 0x1bfc27f832108fe) (w 0x7c3bb87ab04f6 0x1ec43f88335005e 0x8e017847f0c9e 0xbd2025c01f0f55))) (q (q (w 0x1ddc011804b03ca 0x10642574023805e 0x12e23a806d005f 0x15c1f485590781) (w 0x14e203fc20b029a 0x2c2078c3b10876 0x1ec401187b5164e 0xbc0a740b18eee)) (q (w 0xbe0a8801f0296 0x125c4e780490f09 0x145401182c10b36 0x135a09dc13f003e) (w 0xb044e7813507c2 0x1ec400f85150046 0x41209ac13b0e7e 0x1e0c0598405125a)))) (q (q (q (w 0x30e458f892715de 0x23a425b81350f0a 0x1e943d8873f0c3e 0x23cc335847f0d16) (w 0x1ea082c13b003e 0xb1a03dca811246 0x1e14236825705a6 0x1b45f2819100f6)) (q (w 0x88c12282590df2 0x1914010873f0c3e 0x1ddc3d8847f08aa 0x41428d85ed0b92) (w 0x2c243d240218f36 0x18cc3d8824d0f56 0x7c010877708aa 0x1ddc23f822280f7))) (q (q (w 0x1ec28d85ed0b92 0x1e6c3d88021049a 0x4441f087268043 0x21cc1a0844480f7) (w 0x239402e85730ba6 0x1d440468193032e 0x20c0f287b10dfe 0x18cc300847f0d66)) (q (w 0x7c3bb80f308aa 0x221a010c79b0042 0x18740cf405b80b6 0x1e142f9884d110e) (w 0x1ed416f81d90e26 0xc8450a87b107c2 0x193c3228677063e 0x11fc22a88f3119a)))))) (q (q (q (q (q (w 0x1cfc058851b0042 0x463bb8011184a 0x4402ec5e90041 0x4452787b08023) (w 0x1fc37c401180ba 0x1402046c7ab00bb 0x3ce01080b18bd2 0x1914079804b0041)) (q (w 0x10d2025c01f08aa 0x3094079804b07c2 0x12c41f40f38022 0x17a40088c2501e6) (w 0x57c39140118042 0x21cc222404b8e1e 0x1a6c28788df0062 0x1d4400681930bf2))) (q (q (w 0xc846228b091002 0x9344b587ab063e 0x11fc32787770046 0x4400f84550c66) (w 0x842f48c250f62 0x464b78544801b 0x32010c5eb0019 0x179c28040238bce)) (q (w 0x10fa079c00d0063 0x192c3018a7701e2 0x285418f83e102d6 0x1ed416c8aed0642) (w 0x193c160879b0f4a 0x3cc3bb847f0d8e 0x342f5800d0bce 0x3ce16c82c681e3)))) (q (q (q (w 0x19143d287b50332 0x179c078810588aa 0x3fc56140f1801a 0xbe01782d9110a) (w 0x1154322800d0222 0x26c2d940f181e2 0x4ee0098b4b026b 0x17ac011810501e1)) (q (w 0x225c3014023801a 0xc7c1f0816b14ee 0x2bb45208321142a 0xb043cd87b505b2) (w 0x193c011851b0b0a 0x1ddc280800d08fe 0x137a078c00d0bd6 0x1b0c3c28bdb112e))) (q (q (w 0x92437c85f91246 0x1e6c1908a15063e 0xb645768a4114b6 0x146c00685850582) (w 0x1b1c345864f0046 0x1ddc0dc87b508fe 0x342f5850101e2 0x17ac017800c81e3)) (q (w 0x3c428084550c8a 0x70c281402f801a 0x41616d81930c06 0x191416e805b1099) (w 0x16e479867708aa 0x250c2fc834d15e1 0x13fc3fa8273048e 0x15041a685ba827f))))) (q (q (q (q (w 0xc7c2fc86a30d86 0x1754082813f0642 0x1b1c3cd86a51842 0x2bfc0f282d908fe) (w 0x146c2c282d90eee 0x1484009800d0046 0x3c400f8083005e 0x342f380210f6a)) (q (w 0x245d5871c801b 0x47c208401f80fa 0x15f436284bd01c2 0x23cc34786070646) (w 0x15d2010c47f0c9e 0x173446e82bb0766 0x1a6c357850d0b3e 0x1af40d085f905f6))) (q (q (w 0xc8417286b30c66 0x11fc22a8457063e 0x8e12685a71186 0x230c319831f037d) (w 0xbe12684550b4e 0x28fa078c6130e21 0x343b34105816a 0x4fe2128290823f)) (q (w 0x52e08f80c90ae1 0x5540a6c0b50e25 0x15c41f2847f0d16 0x1ec408f814b0f0a) (w 0x2be447087088297 0x5563cc87bd016a 0x47a0a5c14b0f35 0x173c015417f8192)))) (q (q (q (w 0x1c920c9c3e5049a 0x67e2af86f70e2a 0x1c9c495855d08b1 0x193c0a5815b142a) (w 0x2f419c819f094a 0x47c06487770296 0x1f7c60f415b8a02 0x1e943d587b50902)) (q (w 0x1404064878502b6 0x2fc518415b823e 0x52c0ad8475018a 0x14020adc501023e) (w 0x31b42f1419f82fe 0x68619b835f047a 0x19dc0cf8785016a 0x140408f815b11e6))) (q (q (w 0x67e038800882b7 0x24aa0adc15b0f61 0x56a0dcc25910ae 0x52a0adc14b0bd2) (w 0x17a40a540b18162 0xb8c2798936837f 0x11d40628a3083b3 0x1bdc1d7872483bf)) (q (w 0x11c405a86e08403 0x80429a84e714ca 0x23cc43186c70cee 0x80628a848108fe) (w 0x5d4288881d0011 0x1e1410087768447 0x14544d7822303be 0x56c0bf811f03b2))))))) (q (q (q (q (q (q (w 0x1bc20bfc14b0162 0x77c111817f0372 0x47c0ec8515135e 0x1ec40ad80b10296) (w 0x220bfc14b0bd2 0xb8c0ba80bf08ca 0x74403788c48373 0xb4405f82ff076e)) (q (w 0x285449588cd048a 0xc420dcc14b0372 0x7460ba80bf08ca 0x32457a81190bad) (w 0x1dd43b78535016a 0x285431a881283b3 0x24e20efc4550cae 0x204c23a806d0086))) (q (q (w 0x195c0ec8a1503be 0x74423f86c708aa 0x10e0a580b1023e 0xe8427d81e30121) (w 0xe4c070830705c2 0x1ebc3d388130382 0x1c8c56e87730f1a 0x340e880430f66)) (q (w 0x23cc33784550cae 0x2c40bf811f0372 0x52c2f4814b02b6 0x2fc62983108087) (w 0x324058409182f6 0x2d408c40e1823e 0x47c0588775041a 0x12cc020807482b7)))) (q (q (q (w 0x132c07b88e7103a 0x13c462a417f82ea 0x193c329866710c6 0x6e442a83868373) (w 0x1e140ad87a50086 0x47c048817f0192 0x1ec40a580430162 0x1f22048c14b0bd2)) (q (w 0x1dd43b7811915ea 0x230c19186fa82b7 0x56e0ad817f8b4e 0x2d40ad819d0f5d) (w 0x2fc00480c91756 0x10c08f80b1018a 0x1e940db82128163 0x19a4631848110c6))) (q (q (w 0x10c24085a71186 0x2c43d880e10f0a 0x9fa021c1bf0122 0x47c02181d1142a) (w 0x17a43d8814b0a02 0x3c45e840918296 0x1af446182a70046 0xbec0f2832108ae)) (q (w 0x232011c5a7005e 0x2ca40208bab0872 0x2fc0ba802314aa 0x464017817f03ba) (w 0xb444318825016a 0x1d1446184810cd6 0x140428d814b001a 0x1ec4048811f0086))))) (q (q (q (q (w 0x2d2a011c14b0bd2 0x2fc62c402f84e2 0x1c9c0af814c8087 0x1d9c28080c50086) (w 0x1402021c00d0046 0x20fc0068767016a 0x8a021c0230086 0x24602185e90222)) (q (w 0x2c62bc85e90f2d 0x46c05f816d003d 0x31405a8713147e 0x17a40068767003f) (w 0x8e01180430122 0x10e02c847706e9 0x1e6a018c0310045 0x3dc4f2409189c2))) (q (q (w 0x1a2c2f2879a81c3 0x3de1f38ae681e3 0x138208cc7a90de6 0x1620a5c47f0d16) (w 0x1e6c0a6c7b5018a 0x1da20adc031023e 0x8454f41758192 0x2d407840219542)) (q (w 0x8605a802081e3 0x2fc05a8a0b00f9 0x31b20bfc7670062 0x67619b85e306be) (w 0x6e6383887f0e15 0x6fe25a809b1431 0x1e12070c0e10f35 0x3843c241d193ca)))) (q (q (q (w 0x47c05a80c90e0a 0x2d438440e18062 0x3c623f80f083b3 0x56a0efca1f0061) (w 0x27920adc0230bd6 0x42405a81e38e0a 0x1e6c46682d114aa 0x1e140708a15017e)) (q (w 0xc408f815b0192 0x77c078803081c3 0x840ba40f1823e 0x3c4562879b087e) (w 0x17ac0708031023e 0x340bf40218046 0x1d9c01881050042 0x8c2f5800d0042))) (q (q (w 0x860f987a4801b 0x3601185e70019 0x145c10e402385f2 0x3860738031801a) (w 0x40415b806b08a1 0x2bf407085b91006 0x122a018c00d0062 0xe3425980e181b6)) (q (w 0x23a428584b711be 0x39e23f868b0f4a 0xc6c13188ef1511 0x1e92078c00d13e6) (w 0xa3400641058a16 0x47e147800c8213 0x320adc3270019 0x7fc006417583ee)))))) (q (q (q (q (q (w 0x77e0fd800c82ff 0x320f2c8090019 0x434006410f821e 0x406080800c821b) (w 0x32085c10b0019 0xc3c0064107820e 0x3d607a800c83e7 0x32081c1030019)) (q (w 0xc4c00640f981f2 0x7ee18b800c83ef 0x320ffc3190019 0xc6c0064201862a) (w 0x84e14a800c841b 0x32111ca9d0019 0xa6400641f983f2 0x926149800c847b))) (q (q (w 0x3212bc30b0019 0xca400641f583ea 0x9ae423800c84c3 0x32139c8c70019) (w 0x8ec006427b907a 0x90e121800c8477 0x3213fca050019 0x224c006425d84ba)) (q (w 0xa3e356800c851b 0x32148ca4b0019 0x284c00642938cfe 0x98e131800c852b) (w 0x3214ccab10019 0x8c54b429b9442 0xaae155800c8577 0x32160c2fd0019)))) (q (q (q (w 0x21c40064137826e 0xb765a3800c85b7 0x3216fcb550019 0x238c00642e196a6) (w 0xbd64ce800c85cb 0x3217cc9b50019 0xd9c00642fb95fa 0xc06368800c85fb)) (q (w 0x32182c3710019 0x2d2400643078792 0xc3e1c4800c8617 0x3ba189c38f0019) (w 0x4f400640ef8046 0xc56410800c827b 0x3218bc6390019 0xfbc00643198f96))) (q (q (w 0xc7e1d5800c8637 0x32093c1270019 0x21c00643219762 0xc8e1dd800c810f) (w 0x32193cbe30019 0xf140064329877e 0xcd65a8800c8667 0x3219bcc470019)) (q (w 0x26a400643399176 0xd061ee800c867f 0x321a6c7dd0019 0x222c00642a98552) (w 0xd9e201800c86ab 0x3219dc33b0019 0x1b8c00643718e9e 0xde6350800c86ef))))) (q (q (q (q (w 0x321c3c8b50019 0x23ac00643899326 0x216042800c871f 0x321cfc9b30019) (w 0x2cfc00643a1891e 0xeae1fe800c8747 0x321d7c3ed0019 0x260400643b38ea6)) (q (w 0xede4f7800c876b 0x321ddc40d0019 0xb3c00643bf8846 0x9e013800c859f) (w 0x321e2c4310019 0xe400643c9930a 0xf7636d800c8073 0x321f5c8d70019))) (q (q (w 0x1ac400643ed9032 0xfce50b800c87df 0x321fec4510019 0x874006440388b6) (w 0x1036237800c843b 0x32208c8ad0019 0x20e400644199662 0x74e0e9800c8847)) (q (w 0x32212c9f30019 0x11ec006443194e2 0x25604a800c8867 0x320f6c02303d9) (w 0x1264006425f84be 0xc36186800c886b 0x3221cca910019 0x12b4006423f847e)))) (q (q (q (w 0x4e609c800c889b 0x32228cb9f0019 0xf8c0064417882e 0x1166261800c87c7) (w 0x3222dcc690019 0xcac00641a98352 0x206040800c8657 0x32232ca290019)) (q (w 0xadc00641bb8376 0xa160118284856f 0x32234ca870019 0x1dc0064045808a) (w 0xf601e800c80ef 0x32011c02303d1 0xc43d5400d8ff6 0x1cfc07387b083d3))) (q (q (w 0x4440ee81e90f36 0x1cfc07080f081cf 0x386088803101ce 0x39e25d81f316d9) (w 0x2bba0f4c22d0891 0x2a24224c405163e 0x11543f2864d01b6 0x39c3c287670e7e)) (q (w 0x384018851503f2 0x2e74223800888df 0x14407544478842 0x171c26c839c81d7) (w 0x28cc53e8421088e 0x63c1c080d8873b 0xd5c130812f0f6e 0x33405585ab1342)))))))) (q (q (q (q (q (q (q (w 0x2db45ca88a50006 0x2532055c42103f6 0x79451b84630c3e 0xfec05580db021e) (w 0x2e7425d8a33073a 0x38401885150f62 0x193439f40ab88de 0x13bc07582c881b3)) (q (w 0xd22070c6450fca 0x1d9a075c31d048a 0x9c4075873f01c2 0x1d9a070c1fb041a) (w 0x38406d80d981b2 0x1f9423f864f0f0a 0x2ae23780ab08aa 0x3861af8aab1511))) (q (q (w 0x16e44ca811b00f5 0x45c1eb407b8156 0x216c58c89070322 0x1e643c987950f7a) (w 0x1f7c3548c8f0e66 0x2be2055c7b10902 0x243bd81470172 0x23cc33b8c8f0f26)) (q (w 0x9cc1dd84bb080a 0x14540558213135e 0xb3a018c03100f6 0x2752055c2ef0346) (w 0x13c21f83f10052 0x12d458689d70f0a 0x1e6c0c182350432 0x2bc06182890136)))) (q (q (q (w 0x4340c782eb060e 0x1ec411181a90866 0xa603d80310156 0x2e4091849313ad) (w 0x240d481af0196 0xa410683bb021a 0xc4013807b0062 0x10ca014c79b00f6)) (q (w 0x2ac1bb80af0172 0xa44ca89170bda 0x198c3d1402980f6 0xc63c2836f08d6) (w 0x13e18e83f70f69 0x1ee100847f0c9e 0x2be18e8aed0f69 0x13f415185530289))) (q (q (w 0x2e6122803b0696 0x193c01487670686 0x2422a87e508fe 0x1ec06d81f9021a) (w 0x168463a87a481d7 0x2a2420284570d7a 0x7cc13881f903be 0x1964377411781d6)) (q (w 0xc43ae87330f26 0x39c20287850946 0x79419181e91512 0x3ac0f98257022e) (w 0xc60ef81f90a2a 0x7dc1068591077d 0x222073c517010a 0x2261968133025e))))) (q (q (q (q (w 0x2241fa84cd0819 0x63c14682050396 0x109403980a104f2 0x1ce15b83410792) (w 0x39c0398591061d 0xa412f8517010a 0xbf400440858062 0xeec073c10d0113)) (q (w 0xbec1fe40eb841a 0x63c102828b034a 0x3ac08f823d04f2 0xc4014825f010a) (w 0x17fc05c8766810b 0xc3c23f88f30c9e 0xc401480f101b6 0x14141df4085810a))) (q (q (w 0x2e60fb820d063a 0x24075c39901a5 0x9e40c78205034a 0x21405c811f047a) (w 0xc6014825f0062 0x1ac154807307f9 0x200c080825b064a 0x97c0ef8995122e)) (q (w 0x96c07040738052 0x245c40187810202 0xc42908073132a 0x843cd40318052) (w 0xc42f380288043 0x11543f280d88063 0xf1428b845880e7 0x2160ef82a90672)))) (q (q (q (w 0x216042810f01cd 0x2e606180cb0865 0x2e406cc09b1331 0x2e604281f91512) (w 0x1ed410284770f35 0x28d205cc5e70172 0x3862f382130602 0x85416e85470401)) (q (w 0x38405c824501fa 0x444042c0850a2a 0x10ca05cc0310052 0x2e4086828b0686) (w 0xec065802081c3 0x24080891701c2 0xa405c810f021a 0xc740fd40298062))) (q (q (w 0x21e4155403187ee 0x3863c4878c8173 0x39e05c82630555 0x8a08bc2fd0629) (w 0x38c245411b8e7a 0x11543f287910c3e 0x11fc479866b0d16 0x1d02071c0290f62)) (q (w 0x38c39f40a38146 0x38e3cd873f02ba 0xeaa073c51701cd 0x1ed422a82d90cae) (w 0xeb415541338ece 0x38c2f38132828b 0x1ac18a83fc8267 0x245c4018037064a)))))) (q (q (q (q (q (w 0xa40ef80e70266 0xc741d1403781c6 0x115432b8aed0267 0x91404383430866) (w 0x115432b82d909fa 0x46a043c7670f6a 0x1aa43d287ab0a16 0x11543f288610902)) (q (w 0x38c2f380868237 0x179c14f8798810f 0x19ac33784f50282 0xe4c47986890c56) (w 0x278434b873f06be 0x14843b380830f02 0xa40718037010e 0xa428b8144806f))) (q (q (w 0x17b40c28b3c810f 0x77c04383390102 0x1dfa043c0370052 0x3dc3bc40e38232) (w 0x11ac1b640f78dda 0x12e420586ce8233 0x1cf42fb85ef0cc2 0x3dc36c886108f2)) (q (w 0x1a2c22a87e501c6 0x2c0421640e388fe 0x10c00580cb01c6 0x1ed4021880300b2) (w 0x21c01b8029191e 0x1841b188288017 0x148439e88610046 0x1e5442d8b810472)))) (q (q (q (w 0x2c39987930f0e 0x115424087e50d52 0x49a005c029010e 0x32c061800910ea) (w 0x84c20c82e51266 0xa404385150016 0x179c10e400b806e 0x63c17582ce8087)) (q (w 0x16605582230432 0x21e11181a90865 0xf9413b83630235 0x1cfc3d287ab0f22) (w 0x145c02180290f62 0x1f0401140e38016 0x38a011c3930a16 0x1a52071c00b0bce))) (q (q (w 0x278439f835f081e 0x8a07bc5210f02 0x17fc33586a910c2 0x1e54479873d0902) (w 0x38c39987930f0e 0xa428b804301ee 0x2e01b803d0016 0x77c15480990791)) (q (w 0x36454440238216 0x10e4011844d0216 0xf8403c40238016 0x103c3d586cf158a) (w 0x115c41587850f22 0x1e1a014c43901ce 0x20ac014879310fe 0x10e4011878508ae))))) (q (q (q (q (w 0x1c415b40238016 0x1ed2014c49b07fa 0x10e43c289e508d6 0x1c2201bc00b0216) (w 0xc7444384350166 0x1e1422b84151056 0x1e6400580230872 0x1e1401b879306be)) (q (w 0xde005810b0872 0x53c021c92d03dd 0x42c014803702a2 0x80201bc0230016) (w 0x484222827105d2 0x2b421940798166 0x1e4057843481b3 0x2c23f864f0046))) (q (q (w 0x1e6382843e8047 0x3d41358ac50166 0x10e401b87670046 0x15da011c79b0016) (w 0x2c01180af82a2 0x46e17e81ba81c7 0x36c479866f0909 0x1b408d80f5158a)) (q (w 0x3d4083810302ca 0x2c011803701c6 0xaec1cb8008806f 0x221c38480ad0166) (w 0x1e64479835f0cee 0x8c0a880370f26 0x8e00584390f0a 0x10e43bd86c702a9)))) (q (q (q (w 0x2143d88c8f08fe 0xde011800b0216 0x21608381030621 0xaa4038806f08b5) (w 0x172c26a40e3856e 0x1f7c20786dd0a3a 0x1e5424084190a16 0x1e4c1af87870a2a)) (q (w 0x31415d41278ef6 0x5343cc812701c6 0x8c0058439006e 0x8e0058023003e) (w 0xa428b8367101d 0x2c085802303be 0x38e1b88432806f 0xdc005810b01e2))) (q (q (w 0x10c40b883fe824f 0x53c1b8843301a2 0x50608584350872 0x79421384330861) (w 0x49c0a0806f1512 0x49e01b800b0216 0x1e14577812d13c9 0x2cc5448405025b)) (q (w 0x10e401b81270006 0x49e3cd800b0216 0x110a0a0c0e70051 0x364106414588da) (w 0x19dc22689290372 0x1e14093814511e6 0xffa06cc00b0872 0x2d2c0f2806f0912))))))) (q (q (q (q (q (q (w 0x51e21c80ad0866 0x51c068823d0269 0x145421c80d9086a 0x36600581270282) (w 0x2a4a09ac1450371 0x124c457843f09ca 0x2cc2f389b101aa 0x8c23f80d90d16)) (q (w 0x49c00584390f0a 0x1d9c2f3853681ab 0x35408381270046 0x2cc09a40d58016) (w 0xd7c243878681b3 0x3543cd41278f26 0x53c01b804281ab 0x3540a8800b0216))) (q (q (w 0x2bc06c826a806f 0x1e1409388f30cee 0x2bc06a40438872 0x48c0c740af8016) (w 0x7cc0f282870036 0x46c28a82951696 0x10c21c816500da 0x3d401180d5006e)) (q (w 0x2c0578103020e 0x21c232401b8f36 0x233416880bf059e 0xc7c11181a8806f) (w 0x8c01b831d03f6 0xbfa01bc01b0016 0x67c3244043817e 0x40c083886b048a)))) (q (q (q (w 0x40c021808705a2 0x8c00d8037020e 0x2c00d801f0016 0x77c55684328017) (w 0x193c02782008037 0x10cc544847f0142 0xc32011c26303be 0x8341b3832d11de)) (q (w 0x8c0788425067e 0x50a011c5170016 0xc741008271020a 0x193c3d587b507ee) (w 0xf240ee81df08fe 0x12c2011c023000a 0xff201bc4c7083a 0x23e448c851505c2))) (q (q (w 0xdc2108b950506 0x16a418640438016 0x86c13c840d043a 0xbec1fe8017040a) (w 0xadc1548341084a 0x16c200bc00b03be 0x109409b864913be 0x289c0c48406809f)) (q (w 0x10425984cb065a 0x21e1068425009e 0x122057c8750b59 0x8c0218785092e) (w 0x1eac07d87a48087 0x120435481dd0f22 0xc2021c04301ce 0xc63da847f0c9e))))) (q (q (q (q (w 0x13bc3b340438086 0x35614082848093 0x354028819117c9 0xfbc3c2876709de) (w 0x95c05740d58866 0x17fc1a180d481f7 0x77c28a845511e6 0x91410f40438086)) (q (w 0x10e018873f0086 0x35606d848b0e7d 0x1cc3c240438086 0x2be05781f6820b) (w 0x1d9a08dc1010b71 0xaa41388123837a 0x45c2dc41278f6a 0x1e9208bc043024e))) (q (q (w 0x1eac3d887b5183e 0x10c290800b0bd6 0x49e08b84810fbe 0x7e407d8b0f0749) (w 0x141c23184a681f7 0x7ec04383a50772 0xc3419a840501f6 0x54400580370996)) (q (w 0x45c2dc85150a42 0x63a043c043024e 0x3ee111843303d2 0x2d2c1388c2517c1) (w 0x1154322873f0846 0x10c3b38013010e 0x21e09381170a2a 0x2d2c13881f3011d)))) (q (q (q (w 0x191439f82cb00a2 0x16e408080f908aa 0x1454093808701b6 0x10c0098767022e) (w 0x1e4443f87a48087 0x23e0ee81fa810f 0x10e00585e90085 0x8e021810b0045)) (q (w 0x1eac3c28475036d 0x17ac021843901ce 0x1f7c07085230016 0x1eac47984810cde) (w 0x2c01180e70bd6 0x8e02184390f0a 0xdc28a84491231 0x1e14005810b002e))) (q (q (w 0x5e01180430872 0x126c01481030111 0x53a014c0230086 0x39e0bc80ad03de) (w 0xd1a08bc75f0ec5 0xb141388201063a 0x1b1c0738121022e 0x115423f86570c8a)) (q (w 0x17ac021800b0872 0x41c52e41278016 0x4de02181358206 0x1154322802f0589) (w 0x1b1c0908117005f 0x8c21c813708fe 0x40c0148515002e 0x2c2f58043024e)))))) (q (q (q (q (q (w 0x10c073800a802f 0xdc40ce813a8047 0x23cc33b80230a5a 0x1c449482a90a2a) (w 0x1e141cb814f0f6a 0x5c0a880430872 0xba011c137002f 0x1d9c0d085150242)) (q (w 0x40c04488f30cee 0x8c00b810b020e 0x17a402184390f0a 0x17a400540178016) (w 0x116c28b888c8047 0xb8c15b82a90672 0xa60ef80170016 0xbe086810f0011))) (q (q (w 0xa400b800b05c6 0x2e428b803c8087 0xa601480170086 0xc7446682e709d5) (w 0x7e4065801a8087 0x10c0fd4089802e 0x4c04487b50087 0xa40714089802e)) (q (w 0x144cc831a8173 0x145400b81f90172 0x13a05cc0290112 0x92450c89990082) (w 0x22405c8339041a 0x2332044c0170052 0x32c00b40b99172 0x32c06184328197)))) (q (q (q (w 0x1842fa40c3802e 0xa8439381870c8e 0x704129818f062e 0x2e4466892b0346) (w 0x17fc11187b110c2 0x18618e879111e6 0x23cc33b80870a41 0x145420c8061010f)) (q (w 0x14840d780b880c3 0x18404582f30866 0x17fc3c88201063a 0x5c479866f0cee) (w 0x1541f489a280c3 0x30c030873e80ab 0x1be2030c0290112 0x18416e845b03d2))) (q (q (w 0x7e4061873f00aa 0x5c3d880290446 0x4c02140618112 0x8dc16e40438f6a) (w 0x6bc22d40b9845a 0x1be405c8313040a 0x10c39f820d00aa 0x1ec4014808900c2)) (q (w 0x17ac00585e9002e 0x46c24540438016 0x15639f804301b6 0x1cfc02a80870915) (w 0x2202ac04301b6 0x5c02a831b013a 0x10c0fc80290a2a 0x18606a804280ab))))) (q (q (q (q (w 0x46c0708783105d 0x1f7c03080130a42 0x36c47984810cde 0x2ba021c0290086) (w 0x5c02182131266 0x17ac02a80290a2a 0x24e2005c0230016 0x8e005801703f2)) (q (w 0xb342d84029841a 0x8c014845b00de 0x2140058017018a 0x2dea005c0170016) (w 0x10ca00bc92b00a2 0x146400580238456 0x3b45c240298552 0x2c39f87b505b2))) (q (q (w 0xaa422a86450a32 0x1403d87670026 0x2bb43d740298052 0x1e0c46f40438ec6) (w 0x1be407d8a230f56 0x1ed416c87f504b2 0x1d9c18e81f903ba 0x56c51a85090552)) (q (w 0x1ec3d882010b72 0x1ed2014c20d0052 0xa601482710246 0x2c21983c71331) (w 0x1560ef851903f2 0x1863c881190f35 0x424037c4730865 0xa428c837d031e)))) (q (q (q (w 0x77c03d82230016 0x10cc183818e810b 0x200c01d83cd06fa 0x146404285eb122e) (w 0xa400581df0446 0x17ac088403b8062 0xee014803b010b 0x21e26e80190481)) (q (w 0xc8a044c5810b29 0x2c12b81e5010e 0x85c2db409d83f2 0x3ec51a8a230a12) (w 0x20c401815b0e7e 0x274100807b0b72 0x17ac0ee81df03f2 0x2bb203dc0290076))) (q (q (w 0xd743ae4083928a 0x1cfc04187610eb6 0x6440d981e501d6 0x81442585b90e4e) (w 0x1443da822104c2 0xc740c7827904e2 0x7ec212820d009e 0x17ac03d8409051e)) (q (w 0xa600580290076 0x1464005810d0045 0xee0ef80290047 0x2c1e380970865) (w 0x1ee0ef85190052 0x1ec3c284d10e75 0x23cc2ff866f0076 0xee0ef802901b6))))))))) (q (q (q (q (q (q (q (q (w 0x1242011c1df0045 0x14416c8b850322 0x8c39d87b50596 0x23cc22a866f0c8a) (w 0x2c01d85210ece 0x77c28c802901b6 0xa4086806e8047 0x2c01181df0a32)) (q (w 0x17ac03087b48077 0x8c01d807b0f0a 0xee06a80288047 0x2d2c28483830f21) (w 0x1aa400981dd01f2 0x46c0ef81f30902 0x8c01d85b90052 0x1862c981fc8047))) (q (q (w 0xc540d980150b61 0x2c014803b0b72 0x19ec24240238046 0x1b4a014c3490c9e) (w 0x6c41c8852b189a 0x28f412a85068077 0x10412185ed0786 0x71c00a89291896)) (q (w 0x7ec18e821b031e 0x81405c88a7048a 0x146416081df03a6 0x2c01181b10076) (w 0x14640ef81d3075e 0xee00580230076 0x2a54004835302ad 0x63c0e783ed002a)))) (q (q (q (w 0x88c17a839f05b6 0x1be0fc81b11882 0xd4c214811b10d5 0xfb429782af0aaa) (w 0x5400e81cf1312 0x310403780970012 0xbd40e982d103f2 0x6c43d8803b0426)) (q (w 0x29ea01dc00b0046 0x14640eb801d1882 0x8c0d881df03f2 0xc14542407b8016) (w 0x1ec10283c501fa 0x2c011803b0362 0x74030834280f7 0x7e403780970012))) (q (q (w 0xec03d821303a6 0x1e6a011c00b0046 0x3c01685f71202 0x124577836f0916) (w 0x1cfc47986770bfe 0x2c2a683570752 0x244c2f0400f8046 0x101420f8785001e)) (q (w 0x22c0fc8a890036 0x80415e82db0bd2 0xef40c784330212 0x88c00580230a32) (w 0x37c245400f83be 0x1cfc3cd84e9115e 0x13a406f88ae8037 0x3c562801a805b))))) (q (q (q (q (w 0x10cc2f483070e4e 0x77c28c83bd031e 0x3e111800b0046 0x1e141ac8b2515dd) (w 0x6cc1e3853100aa 0x77c28c800b000a 0x17a418389168037 0x77c28c83bd031e)) (q (w 0x3c01182230016 0x354007c01b0866 0x245c5ac83148037 0x146400785e90036) (w 0x3e011800b03be 0x3c1e480990419 0xee18b81fa8037 0xcfa024c0d50035))) (q (q (w 0x56413788a70436 0x16c4102806b0032 0xc544a940558366 0x3c02a80490036) (w 0xf5a007c00b0046 0x10d439f831d002e 0x88c0c781a7001e 0x1a7c37c40178016)) (q (w 0x7a439f88f30bfe 0x5e111818f002e 0x22fc4d08ac10795 0x153c14b85a50bc2) (w 0xc5c2bf83bd02b2 0xd402081fb04c2 0x7942f480670802 0x6e005804f041a)))) (q (q (q (w 0x11841ab85a912b5 0x1264d0800b022a 0x149c1b289c906ad 0x2c56083cb0092) (w 0x289c110820501a6 0xd4200801b065a 0x17a40f280670082 0x83414783e30046)) (q (w 0x2c00b804f03f6 0x564497401b801e 0x6c0d98019040a 0x8c00b81fb009e) (w 0x17a408880d50016 0xb403940178046 0x1e14562873f0f36 0x17a4004813f084e))) (q (q (w 0x1c9c21281f905f2 0x8c00b818b0656 0x151c1914019801e 0x1441eb89fc8037) (w 0x6c122825d079a 0x2c0c584250032 0x3c0118017052a 0x91418e80288033)) (q (w 0xbc59b827b0072 0x36c08f85e9070e 0x1f94098873e8037 0xf2c1ed858f0d72) (w 0x14cc2a68357009a 0x1ec41e7841b0002 0x91400183a70046 0xe2a000c00b079a)))))) (q (q (q (q (q (w 0x1cfc22a876705a2 0xa63c284290882 0xa400088a70685 0x15fc08f815b0202) (w 0x6c04f80db031a 0x5c17c83e30032 0x6007800b0046 0x408984210209)) (q (w 0x36c04f801b0006 0x8c00b82f90032 0x6005800f07c6 0x16e44ca815b057d) (w 0x5c08f85c10002 0x179c011800f0bd2 0xb7c51340018046 0xd82007c2a90682))) (q (q (w 0x81400785190822 0x73c02c83390156 0x8c0d882cf05d6 0x73c5af80010016) (w 0x6c401182cf05d6 0x2522000c00b0002 0x10d4056800f863a 0x2c111823f0866)) (q (w 0x740e340178002 0x66038822b04ba 0x10cc00b80ad107d 0x63c24a80190002) (w 0x5e000800b0446 0xc200cc1890075 0x2b423e401b802e 0xf441cb80090047)))) (q (q (q (w 0x4e400c801b02a2 0x2c00b849f0872 0xcec00440198002 0x127c00c801b851e) (w 0x5e000800b002e 0x7ba00ccb830085 0x640a8814f09c6 0xaf423a847f0c9e)) (q (w 0x8fc19185ed063a 0x2c00b818b031a 0x127c00440178002 0x41c00582230033) (w 0x1c32014c0010206 0x1e44435815f140e 0x120435480b30242 0x77412e8509048a))) (q (q (w 0x2424f80710456 0xa411f83e30e4e 0x42c07a81070206 0x5e000800b002e) (w 0x1b424989ad11e5 0xadc2f4838d00a2 0x634111833f10ce 0x4f2016c4390272)) (q (w 0x2b1458d402f80da 0x17a4078803b0926 0xa40c48017005a 0x10e409c802f0446) (w 0x8a016c00b0002 0xe5c0fd800904c2 0x127c017802d02a2 0x2c09c82230052))))) (q (q (q (q (w 0x2f92011c0010872 0x24ac335824511e2 0x1f4249831d11e6 0x742198435015a) (w 0x56424a81a706b2 0x8c00b85e9031e 0x7611180010016 0x2c1e684e30011)) (q (w 0xb431a87b0805b 0xf442b6402d848a 0xb4495803982a2 0x1704191832b063a) (w 0x17a40fc801d0316 0x760008023002e 0x7424f84250035 0x6e01180010016))) (q (q (w 0x15b43cd849309d1 0x17a40858ac501f6 0x6c081801701ea 0x22bc4eb401d8002) (w 0x2cc3cd8a3f024a 0x10cc00e82f9080a 0x2b1408180db0872 0x3d401185e90216)) (q (w 0x6400b80010036 0x2c00d81070206 0x88c01840178002 0x11f200cc4390272) (w 0x6405681fb04c2 0xbc2f3849d0012 0x62411181f10052 0x10e40058139031a)))) (q (q (q (w 0x3200cc0170002 0x10cc1a888d30112 0x854120808706d6 0x88c0c781a70a96) (w 0x642f382f70872 0x3600b80010016 0x127c0048103051d 0x2c000833b001a)) (q (w 0x3fc270400d8032 0xc7446681210c22 0xc8c2f588f30d1e 0x3421c87850316) (w 0x5c00080190bce 0x17ac191815b0072 0x62c00b80010032 0x15b40a5400d801a))) (q (q (w 0x2b140d9837500a6 0x41c004401b8bd6 0x42c07a81030036 0x179c17b800d01b6) (w 0x2c3c280170032 0x22005c0010872 0x2c05f80c50806 0x2e19880018002)) (q (w 0x1ce40e489411709 0x8bc3a5812a801b 0x1d9c1368017849a 0x7740008481104a) (w 0x934031851e8033 0xc7413881fe8037 0x1e8c16c87f5088a 0x1cfc12687670036))))))) (q (q (q (q (q (q (w 0x115c2fd8767001a 0x5a006c0010032 0xc740478481104a 0x2fe41eb40178b4e) (w 0xb0a00bc73f002e 0x1ec200cc27505a6 0x83200bc001002e 0x17a452c401b83ba)) (q (w 0x9c400d401d8002 0x57400e82c90ea2 0x17ec24088250ece 0x2c439f800108ae) (w 0x2006c00d002e 0x7639f801794ce 0x1eb40e181e10021 0x6c3d640118a3e))) (q (q (w 0x17ec164827100c6 0x1d9c000819908ae 0x8e651819a8037 0x1cfc00e800d0036) (w 0x1204412822e801b 0xa62fd85288037 0x134a016c167069d 0x714052402f8422)) (q (w 0x2ec11384fd10d6 0x115c34e84f70d7a 0x66400c802f03c2 0x42017c4550c8a) (w 0xbc118824d01e6 0x115432286330032 0x115c34e84f706e6 0xb3a008c19909a6)))) (q (q (q (w 0x2200cc2ef0356 0x2ef43ed402f80ee 0x65c077827d0826 0x6c11880330322) (w 0x19dc2ff8b890f8a 0x1af422a863311e6 0x125c2f4852108ae 0x2c4126815302ba)) (q (w 0x162a018c001003a 0x14bc314853303da 0x6440cb83590bea 0x6c11880e915de) (w 0x2e243e2840f05e6 0x19bc33b85ff13c2 0x1acc22a863311e6 0xc42f4852108fe))) (q (q (w 0x1d9c058815d049a 0xc62ab8001003a 0x119c49a83df06b5 0xbcc0318aef072a) (w 0x1ec43da840f06da 0x19bc33b85ff0f22 0x26ac132403391e6 0x23bc1068565031e)) (q (w 0x2bbc234815b06b2 0x132c2028335012a 0x1c9c08085ed061a 0xc4000852102a2) (w 0xc4019801d02a6 0xc6000801d0a42 0x6c0ee83a10791 0x17a448b8b890202))))) (q (q (q (q (w 0xc40ae80b1049a 0xf2201cc001003a 0x8ec19a8999008e 0x4042f6830d0996) (w 0x4c00080390e4e 0xc600e81530062 0xcc00e815d0fd9 0x7429080010062)) (q (w 0xc4042801c8063 0x36c12880008063 0x17b2006c031001a 0x6c0ee83770032) (w 0x245c3cb8b89049a 0x18c1e0403182ba 0x118c01cc12907b6 0xc34202815106de))) (q (q (w 0x19ac2658335071a 0x1c9c29088f30cee 0x3400e81530062 0xbc416740318002) (w 0x93411881910bda 0x18cc4ca87971712 0x342f4815d08aa 0x72006c001003a)) (q (w 0xcc290403b9276 0x4018800d0067 0x3600e8085003a 0x18c315838d037d) (w 0x4c3c089170202 0x10f401c40318a42 0x6fc04d842b071a 0x19ac01d8101061a)))) (q (q (q (w 0x4c0a8803111e6 0xc6000800d003a 0xc407b85e90065 0xce000801d001a) (w 0xd7c01884870b6d 0x148400680330046 0x99c2ca400d803a 0x36006873e8047)) (q (w 0xc60a7801500e9 0x80418e85a70f61 0x80418e84368067 0x324c1004039853a) (w 0x29643a8403b8862 0x77405980d902c2 0x3400083c90012 0x23cc3478677089e))) (q (q (w 0x6e2021c4550c66 0x23cc33b80d910be 0x2b448287128093 0x2422a86570f62) (w 0x31c00083b30ece 0x21b4006404d801a 0xa4c22f8264809f 0xb5c1f2870e80a7)) (q (w 0x1e6c3d0876709d2 0xf240238053158a 0x1c22a86570a32 0x40278065071e) (w 0x13400680c71246 0x20d43c8404d8f0a 0x30e41f2890509f2 0x13e227879b0e26)))))) (q (q (q (q (q (w 0x400487b1015a 0x1e5a029c00d0ece 0x15940278a19019e 0x2cc1e4817316b2) (w 0x1d9c0298005171a 0x113c00680010766 0x24a4194404f809a 0xc0c0a740538002)) (q (w 0x13c029405580ca 0x34026844f00aa 0x1660c68202809b 0x18619483c9053a) (w 0x13c28c8b590099 0x341d9886c809b 0xca027c00d018e 0x2efa019c0011252))) (q (q (w 0x1e1401980b30fee 0x400683b3009e 0xac3cd4033809a 0xf240ee801b131a) (w 0x146c2e48053000e 0xcc0268493113a 0x16401c404f8002 0x13c00180050792)) (q (w 0xce000804d0066 0xe63d881330b4d 0x1d443d280a314b1 0x18cc479868f0cd6) (w 0x10c24b87b108aa 0x7740a7878502e6 0x241e48069018e 0x42ab83b30072)))) (q (q (q (w 0x372021c033001a 0x2eac023879b1686 0x3401c80090792 0xe6479868f0002) (w 0x1e143d089990091 0xc00280b3018e 0x10c22a86570072 0xe019800d0002)) (q (w 0x24a201cc1dd0611 0x7741e4820d000e 0xc44e80330612 0xe41e440078002) (w 0xc0038005113a 0x76a001c0010066 0x1e08580f5158a 0x582001c00d0006))) (q (q (w 0xac450c81910ea2 0x80419381dd008e 0x22dc0bb8027041a 0x7d416e40339756) (w 0xd2418e81fb0402 0x23cc3478033113a 0x32422a86330cae 0x3400180190012)) (q (w 0x3405f80c50002 0xcc01040198006 0x23cc34780c90012 0x6422a80bf0c66) (w 0x314000800d0006 0x340038003001a 0x6c0ee83c88007 0x5440a78051049a))))) (q (q (q (q (w 0x5bc03286f4800f 0x5400387970012 0x1c4a003c151029e 0x400380ad05da) (w 0x660018007801a 0xce07a8135147d 0x34019801f0031 0x64c30840038006)) (q (w 0x1ec4198851b1186 0xe600080030033 0x323c3cc82e703b1 0xc00680011186) (w 0x1a001c7b10072 0x7c00680030066 0x179c001c003001a 0x83c3e987be800f))) (q (q (w 0x7e22a8645087e 0x99400f82b90eb9 0x2dc22a81210c8a 0xde428c845f096e) (w 0x11c1d98a19096a 0x3400083c90012 0x341d98008803f 0xc7432f89548073)) (q (w 0x484222827104f6 0x340048767016e 0x10e00384550cae 0x248c5628841087d) (w 0x126479868f0bca 0x2e041e98229058d 0x18443ae879509fa 0x9941ac80430f32)))) (q (q (q (w 0x1914479866b0002 0x1464003801f08aa 0x443ca404d8072 0x10c3ae879310b6) (w 0x4601c8001009a 0x1fe455d83e717d9 0x1540a780d102e2 0x341e48009007e)) (q (w 0x443c28007003e 0x15410586ee803f 0xf24004801f03ba 0x1154319800d0002) (w 0x2841f540118022 0x12dc1a38355063a 0x48422a843f0cae 0x2b400380c10e0a))) (q (q (w 0x1e14159800d0022 0x2b400380c10e0a 0x1e6c000800d0022 0x11b40b387008023) (w 0x1e1409689e50efa 0x115c34e84550c8a 0x10e063800c803f 0x10c3c280b303c5)) (q (w 0x10e0038011001a 0x1363c287050565 0x1c02180c70166 0x1e6c008800d0002) (w 0x10e064800c8023 0x2f449c404f8022 0x14e008800d009e 0x22dc0bb8ac500f1)))))))) (q (q (q (q (q (q (w 0x138449c80599756 0x10c3c288f30d1e 0x44001800d0bce 0x32405e404380a6) (w 0x1e6a029c00d126e 0x7443cd40438086 0x10c405a80270e0a 0x3244cc8a19008e)) (q (w 0x4400680010742 0x1642f240278086 0x2fc38280091676 0x1a3c33b800d016a) (w 0x9c027800711e6 0x3400880c50022 0x2b400783a2800f 0x461af802c801f))) (q (q (w 0x179c3cd80b30091 0xc003826b0216 0x11743c84027801a 0x36c0138785158a) (w 0x34003810b01ea 0x1524011818e800f 0x158c43b830707f2 0x10c451f83b702ea)) (q (w 0xc449480ad0136 0x402980bd0072 0x53c00a80130006 0x8e006800702a2) (w 0x401c80ad0099 0x5440a780150026 0xc00685e7000e 0x19403e40238046)))) (q (q (q (w 0x9e05f80b50012 0x5440a780150046 0x1542011c00d000e 0xedc43b856307f2) (w 0x1eb4585402d84ce 0xc1c0c7802d0886 0x1d9c056809b147e 0x8340ee89390012)) (q (w 0xf7405480311252 0xc00080230a2e 0x5402885210026 0x340038151029e) (w 0xe8418c89988047 0x10e01f83c8805b 0x179c02680ad0012 0x8c01680150006))) (q (q (w 0x1c0098151029e 0x540138001001a 0x340038151029e 0xe003800d0066) (w 0x182003c069029d 0x17a400740238086 0x3e00680390006 0xc00688bd1271)) (q (w 0xc742f58436804f 0x340008009076a 0x3c05f80270006 0x17a4001400f801a) (w 0x195c2f587a0804f 0x9c016c12108aa 0x1ec2019c0010006 0x19ac45e8043811a))))) (q (q (q (q (w 0x1acc22a863311e6 0xcbc0ca404988fe 0x242f58048809b 0x40068003001e) (w 0x3e0068033017e 0x134003c17b000d 0x34001800f0bd2 0xe4011400f8002)) (q (w 0x5e40a780ad0166 0x40068003016a 0x1fc4a0400f801e 0x1ec4126801a8047) (w 0x410681dd0bd6 0xc45e892900a2 0x3c0a8814f002a 0x24c23e4033801a))) (q (q (w 0x2d42b585eb0442 0xecc0bf80350082 0x54001800100ea 0x3414d8033029e) (w 0x10a007c00f02a2 0x19ac01980030bd6 0x1acc22a86330e8a 0x3e007800108fe)) (q (w 0xb200ac00d04d6 0xc0008015018a 0xd12016c027001a 0x11741268657023a) (w 0x1484025872708aa 0x314090871b0bd6 0x4013802d04d6 0x42c07a80db0006)))) (q (q (q (w 0x52001c00d001e 0xe00680030166 0x17c43580231801 0x195c3a2866b113a) (w 0x11fc35984550c66 0x144c1f780cc801b 0x18c1ec400f86d2 0x8e3d88015849a)) (q (w 0xa9c43181eb1095 0xf5430781dd0412 0xc0318631067a 0x136c000824d0a36) (w 0x265439f80010046 0x8a013c5c90bce 0x152c4884023932a 0x24643728353031e))) (q (q (w 0x20b2016c51307ba 0x8c016840500c6 0x265401381210e0a 0x3c3c2873f0002) (w 0x27ec5cb400f8006 0x40426584511182 0x144c0a885b902d2 0x3c00e8003039a)) (q (w 0x8e4618000801f 0x1caa013c7b1132a 0x9c00b86fd05ae 0x6d40124027932a) (w 0xb639f80010ece 0x9c01685e70241 0x1c2a013c00f132a 0x17ec00082d70022)))))) (q (q (q (w 0x722008c69d1056 0x543b380250bd6 0x1cfc00780270002 0x542f48120802b) (w 0x17ac0c04015804e 0x9a41af86411306 0x1d9c2f48121165a 0x3c01380150a42)) (q (w 0xc01e400f8002 0x1ce2007c00f002b 0x2011c5eb0046 0x265400b40198032) (w 0x2f0400b40258e7e 0x1bf416b8022804f 0x159c4c540238e56 0x112c47982710cee))) (q (q (w 0x14842f48b2d0f16 0x1bf439582d70046 0x8e0018025004e 0x5c2f482071185) (w 0x400985eb0f62 0xca2012c0250046 0xc10980010e52 0x36c53a8000804f)) (w 0x3c0118025004e 0xda4017400f8e7e 0xc2f385130182 0x47))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,115),(3,1013397337668722823),(5,1117024664419745824),(6,74962256307204767443443744),(7,1294488),(8,15533194421546460323895),(9,1761313),(10,183),(11,262175),(12,1117024664017092640),(13,26391433527310),(14,1294368),(15,38219848680849970773813840976296665120),(16,1035951073960001568),(17,1121525515335426207),(20,15532406234983533125663),(21,36271944012020027274690592),(24,5903674260599868571695),(27,1013430326977052786),(29,542271540272727607577776750606),(33,111233499189806166619324463),(34,1080993118688469106),(42,7896026206101379883147),(45,8522940745993075220505),(46,111233499189753381940715567),(62,123155504037921),(64,100616723734642),(72,12987624843754078920736),(83,9187519000632232583282),(122,10671595675),(128,14698127515),(133,14698143899),(136,15033679905),(143,12148170866),(144,136351656902713),(148,8302021240248908120221),(164,4464621029226292109359),(181,136349643186265),(186,15772000427),(190,1396242332080594991),(191,15771984011),(230,1058472921126355058),(234,11208376458),(243,32340684347767820887670790),(262,11946770586),(274,71032952232041246001872943),(279,1360113478899417102),(280,1360113478899384334),(281,1360112928808026126),(293,359),(295,4169428079252425007121),(309,10671579270),(319,123705729720462),(328,1080993118353178778),(330,136904365744242),(332,120409141100703),(333,103364831731866),(338,436899195325374489),(346,71032915316054891789631602),(348,767592345856524664549379858479),(354,170428060852274),(355,170428060852262),(357,30238650351630),(378,101167352037490),(389,124259511984242),(390,123709756686493),(400,123707675893917),(408,9150666050926557913120),(409,8633769856713981050927),(410,120960977551517),(411,129207784521867),(418,175925887434800),(422,129204562944139),(436,1058472920454586482),(447,1049459124130234482),(452,120409141018783),(464,128657558495279),(474,129205234032779),(494,132506923581613),(501,120409141166239),(505,134155116634226),(523,11437674913581332963359),(526,120410819158130),(528,120410953375858),(529,136354609651826),(535,614089292400828640247793467506),(536,120408470012063),(543,53332488683552),(552,1058466873409642653),(553,66528238829624),(554,432),(555,420),(575,413),(576,424),(577,1121522765482598514),(582,123709622419609),(592,12987052816778924843040),(595,5906292818),(612,1058469622188712090),(630,8855473083357954768943),(649,129208120270962),(655,463901001410535438),(656,704545),(658,31133049948863736691679246),(662,6715330999843625779233),(670,1035907085977788447),(694,123155772473377),(723,62126433886240),(725,70730425575205709320650908),(732,10604478497),(735,136905641074802),(754,12987624804171660402720),(765,3449143),(769,66527433523256),(790,166579770155046),(797,12282175626),(798,2629943),(802,3547447),(811,3547457),(819,3383631),(820,3481935),(823,3514715),(824,103911432511520),(858,4169211886128809115673),(863,4169401060403506962464),(884,8486322008206566809616),(898,1117015867252736089),(909,981870490875019297),(936,1360149213027319846),(998,1058473471284658290),(999,3383599),(1016,1441214006924009504),(1018,4026990640),(1032,15033565217),(1035,1035951069262037025),(1042,3481903),(1073,3481969),(1076,6494024117452704669832),(1077,3758489632),(1079,14429708426),(1082,136355885252797),(1086,1117021357562339383),(1102,131951059410991),(1104,986406529451376754),(1105,121510599155912),(1106,120410617782426),(1118,1013397337668722827),(1120,1017933926604423282),(1121,62126165450784),(1126,4026990624),(1145,428),(1150,3691397158),(1160,8671014676764995158130),(1169,118208171581585),(1204,1085496717980950733),(1205,1441214007192518703),(1215,127008761258150),(1217,36574175471412439178207279),(1240,12987192428367037726752),(1246,1121530463204868153),(1253,12323136689149311533103),(1266,8080367511959618904096),(1267,8855495625552462184620),(1311,123155772538913),(1316,8855495625552529277082),(1320,12214280217),(1324,8486511180284925698087),(1328,86871082655759),(1334,3758546982),(1363,11807033199947459985440),(1369,119857237205085),(1370,69517699212831160720064556),(1371,986406527370879090),(1384,123709286916241),(1392,1116978479159509025),(1395,544988887064903712),(1396,1058466322579603590),(1431,13208413754460270682150),(1445,8338910223695174844530),(1452,15503999111),(1458,12012945463),(1462,8634062633022300176498),(1471,10201014327),(1475,9150620988537844391975),(1479,10201341985),(1482,990912328974418034),(1534,1040455772226789511),(1587,1558330690402746459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x15429680050665 0x451f807d01ea 0x19c41da40058006 0x1ec4000801310de) (w 0x2ff40c74025801e 0xe6c0ba800906ae 0xa4414a830b1182 0xc28980451492)) (q (w 0x2e3c2d38000804f 0xb600783eb063a 0x296416b862d0ea1 0x77401687090eba) (w 0xb600780010862 0x7e085801f0001 0x7c38486b50eb9 0xb413880990a5a))) (q (q (w 0x1ec4007810b0002 0x940858027003f 0x153c488402d801e 0x5d44f3818f06a2) (w 0x11415a8513052a 0x443f8402f8a26 0x26c422a868d0cae 0x2e3c1f280010ece)) (q (w 0x296416b8a6c8023 0x400887090eba 0xce152878c8023 0x443b187970e1e) (w 0xb401780118002 0x17b400180250f0a 0x16fc4de86be804b 0x22941ab84b71146)))) (q (q (q (w 0x22840538b9506fe 0xc000810b0842 0x248c02e402d8026 0x2acc3e7866710c6) (w 0x1afc32786530f56 0x1c4a01ac0130fe2 0x4016803514a2 0x3c012879b0f62)) (q (w 0xa64097814e805b 0x229402380410b56 0x10844508b9516da 0x2dfc01a40398216) (w 0x1c2416b88c2806b 0x120c3b38039006a 0x3c00987b1005a 0xb600180250002))) (q (q (w 0x1e6c12683e50055 0x146c00f80108057 0x3c00287b10056 0x1e1400080250b92) (w 0x4c4354011805a 0x440908001049a 0x42c4f2401f8f62 0x1d8c3cb870f0066)) (q (w 0x1e1400287051186 0x940088121003e 0x5f2008c00f0002 0x1154322800105ae) (w 0x962f38010803f 0xda40048b650699 0x1c4a015c0030182 0x7e3b3802b003e))))) (q (q (q (q (w 0x42c14c8ab716d9 0x2acc0b5843e8057 0x1a2c00985e51246 0xc74015879b08fe) (w 0x7c0098003119a 0x7e00780250242 0x6b40048ae9066d 0xd5c2a4897f044a)) (q (w 0x408588c112d2 0xae00185130846 0x63c2a5842f1221 0x108c0158b4b023e) (w 0xb6001851307ba 0xec421d82ad1569 0x114c30184a1048e 0x2334435879b15ce))) (q (q (w 0x423f868b0f6a 0x1c4c0b682b88067 0x1c143c281210066 0x7c01684550c8a) (w 0x40078011004a 0x16c38940118ece 0x143b380330f6a 0x7c3c287050022)) (q (w 0x1600780250242 0x9c437480570075 0x42c00082c5058e 0x7e2f480048023) (w 0x11421181d512fd 0x13241ab85130056 0x96001810b006e 0x2274553863d0021)))) (q (q (q (w 0x46000800f0242 0x24019c87507e5 0x5ec45e80070712 0xc08580370022) (w 0x3c002801f004a 0xcc2003c0050bd6 0x17ac0018001039a 0x1e003801f000a)) (q (w 0xe2401b80330a59 0x460a880030216 0x57c38f835f1305 0xc745c383210a42) (w 0x193c322896b058e 0x423f845509da 0x1c3c0a4870a804b 0x48400280250e22))) (q (q (w 0x960008521001e 0x73401285eb0009 0x3c00180070022 0x1e3b3801f000a) (w 0x14b4008c8c30f61 0x42c00080070742 0x17ac00f8121001e 0x319c14d4025800a)) (q (w 0x2019c31d0f56 0x4600f81210022 0x1c6c393811d0065 0x1ec44b5831d0642) (w 0x11fc479864f0cde 0x14007801102a2 0x4840128001000e 0x5400285eb003e)))))) (q (q (q (q (q (w 0x1e2678450800b 0x12007c1110039 0x2040bf80118c76 0x17a400740158006) (w 0x2274292853c803f 0xf6c56887cd14c2 0xd5c094838506f6 0x4040038037091a)) (q (w 0x1d9c29081510002 0x1400a800f0bd6 0x1e001801d0b72 0xb2c3fa80db082d) (w 0x115c031824d0bf6 0x43d1879f05b2 0x17ac00f8007039a 0x16e400a8767001e))) (q (q (w 0x147a003c01d0006 0x66403184570052 0x543b38001000e 0x1e39f801d0b72) (w 0xbd406b88690021 0x8cc00d8191048a 0x77400280030002 0x272a008c481104a)) (q (w 0x118c09483db15a2 0xe3424084a70cd2 0xc3419a8405083a 0x16e40a885210996) (w 0x40078003003a 0xb4c0cb81e6802b 0x8bc118887d05aa 0x3943d8824d12d6)))) (q (q (q (w 0x11fc24088250c9e 0x1c00085eb0596 0x1e0078767003e 0x1e3c3c682d912d5) (w 0xb2c06d8417000e 0x115c2fd847f0c9e 0x17ac3b3801f002a 0x18c000800f003a)) (q (w 0xb645c340078002 0x1e003873e802b 0x1c008889d0035 0x17ac04081dd0002) (w 0x18c00b81510b72 0x3c00380030002 0x42c01340078e7e 0x2d64004400f8bce))) (q (q (w 0x1142898005015a 0x2dc01640118006 0x5e00380050bda 0xc011800f005d) (w 0x19a4021400f800e 0x11fc24086b3104a 0x9ac18e829a8037 0x1405980010b4e)) (q (w 0x7e00d8000803b 0x7a00ec01d000d 0x3c002801d02ee 0x154004400f800e) (w 0x3c3d8401d84d6 0x2dc002400f8032 0x2cc056801c8033 0x11fc3458091000a))))) (q (q (q (q (w 0x3c2f380190f0a 0x154199400f800e 0xc00080b304d6 0x2044009c013000a) (w 0x3c008801f800e 0x7a011c5e7000e 0x3e0078023002e 0x2b405980190039)) (q (w 0x1a00bc007000a 0x3c00b80210032 0x83413888fc8033 0x664018814f007e) (w 0x15b40a8876701ea 0x3c00b8019102e 0x732007c0070002 0xc2f480110056))) (q (q (w 0x462f4800e8007 0x1c00780030016 0x22f2005c00f0bd6 0x2b4059800904d6) (w 0x400b800c8013 0x3c2f580110016 0x1ba459786f08017 0x93c38f400d8dea)) (q (w 0x4629081630e46 0x2c00180130035 0xe003800f0002 0x32004c0090009) (w 0x148457080110496 0x541a2400d8ece 0x195c18e80510462 0x1154190827f104a)))) (q (w 0x22742f4800d0902 0x243b380010006 0x17ac003800f0016 0x1400380b5001e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h55 h59 h61 h62 h75 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1070 u81 81),(R Z2061 u103 103),Z3339⟩,⟨Z400,(R Z1256 u17 17),Z2250,Z3741⟩,⟨Z654,Z1464,(R u128 Z2475 128),Z3923⟩,⟨Z818,(R u98 Z1829 98),(R (R Z2804 u114 114) u126 126),Z4120⟩⟩,⟨⟨Z184,(R u82 Z1120 82),Z2102,Z3498⟩,⟨(R u65 Z452 65),Z1288,(R Z2297 u61 61),Z3794⟩,⟨Z695,(R u32 Z1502 32),(R (R Z2619 u55 55) u59 59),Z3956⟩,⟨(R Z941 u17 17),(R (R Z1899 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z4155⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3577⟩,⟨(R u75 Z551 75),Z1341,Z2344,Z3847⟩,⟨Z726,(R u32 Z1618 32),(R Z2670 u50 50),Z4017⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2995,(R u18 Z981 18)⟩⟩,⟨⟨(R u39 Z318 39),Z1214,(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨Z628,(R u32 Z1407 32),(R u63 Z2388 63),Z3895⟩,⟨Z790,(R u39 Z1764 39),(R (R Z2726 u55 55) u61 61),Z4045⟩,⟨Z1027,(R u39 Z2016 39),(R Z3121 u123 123),Z1027⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1081 18),Z2067,Z3460⟩,⟨Z405,Z1264,Z2257,Z3756⟩,⟨Z659,(R Z1473 u61 61),Z2488,Z3931⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z4127⟩⟩,⟨⟨(R Z191 u66 66),Z1135,(R Z2112 u97 97),Z3524⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),Z2307,Z3806⟩,⟨Z705,Z1534,(R (R Z2641 u119 119) u123 123),Z3963⟩,⟨Z951,Z1905,Z2958,Z4160⟩⟩,⟨⟨Z244,(R u32 Z1187 32),(R u98 Z2160 98),Z3591⟩,⟨(R u75 Z557 75),(R (R Z1367 u11 11) u59 59),Z2357,Z3860⟩,⟨(R Z750 u11 11),(R (R u32 Z1630 32) u64 64),Z2679,Z4025⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3071,(R u82 Z998 82)⟩⟩,⟨⟨Z331,(R Z1230 u96 96),Z2228,Z3684⟩,⟨Z633,Z1423,(R u63 (R u39 Z2396 39) 63),Z3901⟩,⟨(R u32 Z794 32),Z1792,(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨(R Z1044 u17 17),(R u39 Z2021 39),(R u128 (R u127 Z3296 127) 128),(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1089 18),Z2077,Z3465⟩,⟨(R u1 Z426 1),Z1271,Z2267,Z3763⟩,⟨Z665,(R Z1494 u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3938⟩,⟨Z917,(R u39 Z1855 39),(R u128 Z2900 128),(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1154 u55 55),(R u34 Z2122 34),Z3542⟩,⟨(R u75 Z542 75),(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨Z716,(R u63 (R u32 Z1560 32) 63),(R (R Z2646 u119 119) u123 123),Z3971⟩,⟨Z961,(R u34 Z1916 34),(R Z2962 u123 123),(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨Z300,(R u32 Z1196 32),Z2172,Z3616⟩,⟨(R u75 Z562 75),Z1394,Z2368,Z3875⟩,⟨Z777,(R u98 Z1735 98),Z2692,Z4031⟩,⟨(R u82 Z1008 82),(R u39 Z1971 39),(R (R Z3092 u59 59) u64 64),(R u82 Z1008 82)⟩⟩,⟨⟨Z343,Z1235,Z2233,Z3706⟩,⟨Z645,Z1430,(R u63 (R u39 Z2402 39) 63),Z3912⟩,⟨Z804,(R u34 Z1801 34),Z2756,Z4060⟩,⟨Z1052,Z2031,Z3318,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1109 82),Z2091,Z3491⟩,⟨(R u75 (R u65 Z446 65) 75),Z1280,Z2281,Z3773⟩,⟨Z670,(R Z1498 u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3945⟩,⟨Z935,(R Z1877 u33 33),Z2920,Z4139⟩⟩,⟨⟨(R u65 Z226 65),(R Z1176 u95 95),(R u34 Z2132 34),Z3560⟩,⟨(R u75 Z546 75),(R u82 Z1329 82),Z2330,Z3832⟩,⟨Z720,(R u63 Z1571 63),Z2655,Z3977⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),Z2969,(R Z966 u81 81)⟩⟩,⟨⟨Z314,(R u32 Z1202 32),(R (R Z2196 u11 11) u59 59),Z3620⟩,⟨Z617,(R u32 Z1401 32),(R Z2379 u126 126),Z3883⟩,⟨Z784,Z1746,Z2710,Z4039⟩,⟨(R u82 Z1012 82),(R (R u39 Z1984 39) u55 55),(R u128 Z3109 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z351 u103 103),Z1247,Z2240,Z3724⟩,⟨Z650,Z1447,(R Z2458 u64 64),(R (R Z3917 u62 62) u126 126)⟩,⟨Z810,(R u34 Z1813 34),Z2782,Z4114⟩,⟨Z1063,Z2056,Z3328,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1072 u81 81),(R Z2062 u103 103),Z3341⟩,⟨Z401,(R Z1259 u17 17),Z2252,Z3742⟩,⟨Z656,(R Z1469 u61 61),(R u128 Z2477 128),Z3924⟩,⟨(R Z826 u96 96),(R u98 Z1836 98),(R (R Z2805 u114 114) u126 126),Z4122⟩⟩,⟨⟨Z185,(R u82 Z1121 82),Z2103,Z3500⟩,⟨Z492,(R u18 Z1290 18),(R Z2299 u61 61),Z3800⟩,⟨Z700,(R u32 Z1503 32),(R (R Z2620 u55 55) u59 59),Z3957⟩,⟨Z948,(R (R Z1900 u97 97) u103 103),Z2946,Z4156⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3578⟩,⟨(R u75 Z554 75),(R Z1363 u59 59),(R Z2354 u62 62),Z3849⟩,⟨(R Z747 u11 11),(R u32 Z1623 32),(R Z2671 u50 50),Z4018⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3001,(R u18 Z983 18)⟩⟩,⟨⟨(R u39 Z320 39),Z1215,Z2223,Z3661⟩,⟨Z630,(R u32 Z1411 32),(R u63 (R u39 Z2390 39) 63),Z3896⟩,⟨(R u32 Z791 32),(R u39 Z1765 39),Z2736,Z4046⟩,⟨Z1032,(R u39 Z2017 39),(R u63 Z3246 63),Z1032⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1083 18),Z2070,Z3462⟩,⟨Z406,Z1265,Z2259,Z3758⟩,⟨Z660,Z1478,Z2499,Z3934⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64),Z4128⟩⟩,⟨⟨Z194,Z1141,(R Z2114 u97 97),Z3536⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),Z2320,Z3810⟩,⟨Z707,(R (R Z1548 u96 96) u126 126),(R (R Z2642 u119 119) u123 123),Z3964⟩,⟨Z952,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨Z275,(R u32 Z1190 32),(R u98 Z2161 98),Z3596⟩,⟨(R u75 Z558 75),(R u75 Z1370 75),Z2359,Z3861⟩,⟨(R u75 Z751 75),(R (R u32 Z1631 32) u64 64),Z2680,Z4028⟩,⟨(R u82 Z999 82),Z1955,Z3085,(R u82 Z999 82)⟩⟩,⟨⟨Z332,(R Z1232 u96 96),Z2229,Z3686⟩,⟨Z634,Z1424,(R u63 Z2398 63),Z3902⟩,⟨Z795,(R (R Z1794 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z4055⟩,⟨(R Z1046 u17 17),Z2025,(R u128 (R u127 Z3298 127) 128),(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R u18 Z1094 18),Z2080,Z3467⟩,⟨(R u75 (R u65 Z434 65) 75),Z1273,Z2269,Z3764⟩,⟨Z666,(R (R Z1495 u95 95) u125 125),Z2525,(R (R Z3939 u62 62) u126 126)⟩,⟨Z922,(R u39 Z1866 39),(R u128 Z2903 128),Z4135⟩⟩,⟨⟨(R u1 Z211 1),(R Z1155 u55 55),(R u34 Z2125 34),Z3543⟩,⟨(R u75 Z543 75),(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3826⟩,⟨Z717,(R u63 (R u32 Z1562 32) 63),Z2647,Z3972⟩,⟨Z962,(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨(R u39 Z307 39),(R u32 Z1197 32),(R Z2191 u59 59),Z3617⟩,⟨(R u75 Z564 75),(R u32 Z1395 32),Z2370,Z3880⟩,⟨(R u32 Z780 32),(R u98 Z1736 98),Z2693,Z4032⟩,⟨(R u82 Z1009 82),(R (R u39 Z1979 39) u55 55),(R (R Z3093 u59 59) u64 64),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z348 u103 103),Z1236,Z2235,Z3716⟩,⟨Z646,Z1436,Z2435,Z3913⟩,⟨Z805,(R u34 Z1802 34),Z2757,Z4061⟩,⟨Z1053,Z2052,Z3321,Z1053⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R u82 Z1113 82),Z2093,Z3493⟩,⟨(R u75 (R u65 Z447 65) 75),(R Z1282 u81 81),Z2283,Z3774⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2594,Z3951⟩,⟨Z937,Z1886,Z2932,(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3561⟩,⟨(R u75 Z547 75),(R u82 Z1331 82),Z2331,Z3835⟩,⟨Z721,(R u63 Z1572 63),Z2656,Z3978⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),(R (R Z2990 u50 50) u62 62),(R Z967 u81 81)⟩⟩,⟨⟨(R u39 Z315 39),Z1205,(R u75 Z2200 75),Z3632⟩,⟨Z618,Z1403,(R Z2380 u126 126),Z3884⟩,⟨(R u32 Z785 32),(R u39 Z1751 39),(R (R Z2721 u55 55) u61 61),Z4040⟩,⟨Z1021,Z2011,(R u128 Z3110 128),Z1021⟩⟩,⟨⟨Z353,Z1248,Z2241,Z3733⟩,⟨Z651,Z1452,(R Z2459 u64 64),Z3918⟩,⟨Z812,(R u98 Z1826 98),Z2783,Z4115⟩,⟨Z1064,Z2057,Z3333,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1074 u81 81),Z2064,Z3445⟩,⟨Z402,(R Z1260 u17 17),Z2254,Z3745⟩,⟨Z657,(R Z1470 u61 61),(R u128 Z2481 128),Z3929⟩,⟨(R Z829 u96 96),(R u98 Z1837 98),Z2859,(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨Z187,Z1129,Z2106,Z3517⟩,⟨Z497,(R u18 Z1293 18),(R Z2300 u61 61),Z3801⟩,⟨Z701,(R u32 Z1512 32),Z2623,Z3959⟩,⟨Z949,(R (R Z1901 u97 97) u103 103),Z2947,(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u98 Z2154 98),Z3579⟩,⟨(R u75 Z555 75),(R (R Z1364 u11 11) u59 59),(R Z2355 u62 62),Z3854⟩,⟨Z748,(R (R u32 Z1628 32) u64 64),(R Z2673 u50 50),Z4023⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R (R Z3016 u114 114) u126 126),(R u18 Z985 18)⟩⟩,⟨⟨Z328,Z1218,Z2224,Z3670⟩,⟨Z631,(R u32 Z1412 32),(R u63 Z2392 63),Z3897⟩,⟨Z792,Z1780,Z2745,Z4048⟩,⟨Z1038,(R u39 Z2019 39),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1087 18),Z2074,Z3463⟩,⟨(R u1 Z423 1),Z1267,Z2262,Z3760⟩,⟨Z663,Z1481,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3935⟩,⟨(R u82 Z910 82),Z1852,(R (R Z2883 u55 55) u64 64),Z4129⟩⟩,⟨⟨(R u1 Z205 1),(R Z1151 u55 55),(R Z2115 u97 97),Z3539⟩,⟨(R u75 Z539 75),(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3813⟩,⟨Z712,(R (R Z1552 u96 96) u126 126),(R Z2644 u123 123),Z3965⟩,⟨Z953,(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z4162⟩⟩,⟨⟨Z288,(R u32 Z1191 32),(R u98 Z2163 98),Z3613⟩,⟨(R u75 Z559 75),(R u75 Z1381 75),Z2362,Z3866⟩,⟨(R u75 Z755 75),(R u34 Z1720 34),Z2681,Z4029⟩,⟨(R u82 Z1000 82),(R u39 Z1962 39),Z3086,(R u82 Z1000 82)⟩⟩,⟨⟨Z334,(R Z1233 u96 96),Z2230,Z3688⟩,⟨Z639,Z1428,(R u63 (R u39 Z2399 39) 63),Z3908⟩,⟨(R u32 Z796 32),(R (R Z1795 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z4056⟩,⟨(R Z1048 u17 17),Z2028,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R u82 Z1103 82),(R Z2088 u33 33),Z3488⟩,⟨(R u65 Z440 65),Z1274,Z2275,Z3765⟩,⟨Z667,(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3940⟩,⟨Z926,(R u39 Z1867 39),(R Z2908 u119 119),Z4136⟩⟩,⟨⟨(R u65 Z221 65),Z1156,(R u34 Z2128 34),Z3546⟩,⟨(R u75 Z544 75),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3829⟩,⟨Z718,(R u63 (R u32 Z1563 32) 63),Z2652,Z3975⟩,⟨Z963,(R u34 Z1918 34),Z2965,(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u39 Z309 39),(R u32 Z1199 32),(R (R Z2193 u11 11) u59 59),Z3618⟩,⟨(R u75 Z595 75),(R u32 Z1399 32),(R Z2376 u126 126),Z3881⟩,⟨Z781,(R u98 Z1739 98),(R Z2699 u114 114),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u82 Z1010 82),(R (R u39 Z1982 39) u55 55),(R (R Z3094 u59 59) u64 64),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z349 u103 103),Z1239,Z2236,Z3719⟩,⟨Z647,Z1440,Z2453,Z3914⟩,⟨Z807,(R u34 Z1810 34),(R (R Z2778 u50 50) u62 62),Z4063⟩,⟨Z1057,Z2053,Z3325,Z1057⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u82 Z1115 82),Z2096,Z3495⟩,⟨(R u65 Z449 65),(R Z1285 u81 81),Z2285,Z3787⟩,⟨Z687,Z1500,(R (R Z2615 u55 55) u59 59),Z3952⟩,⟨(R Z938 u17 17),Z1887,(R (R Z2933 u59 59) u61 61),Z4153⟩⟩,⟨⟨(R u65 Z231 65),(R Z1178 u119 119),(R u98 Z2145 98),Z3572⟩,⟨(R u75 Z548 75),(R u82 Z1332 82),Z2333,Z3837⟩,⟨Z723,(R u63 Z1573 63),Z2664,Z3979⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R (R Z2991 u50 50) u62 62),(R u18 Z971 18)⟩⟩,⟨⟨(R u39 Z316 39),Z1211,(R u75 Z2205 75),Z3635⟩,⟨Z621,Z1404,(R Z2381 u126 126),Z3885⟩,⟨(R u32 Z787 32),Z1754,(R (R Z2722 u55 55) u61 61),Z4041⟩,⟨Z1023,(R u39 Z2013 39),(R u128 Z3114 128),Z1023⟩⟩,⟨⟨Z363,Z1251,Z2242,Z3735⟩,⟨Z652,Z1453,(R Z2460 u64 64),Z3919⟩,⟨Z814,(R u98 Z1827 98),Z2789,Z4118⟩,⟨Z1065,(R Z2058 u103 103),Z3335,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1077 18),Z2065,Z3456⟩,⟨Z403,Z1262,Z2256,Z3749⟩,⟨Z658,(R Z1471 u61 61),(R Z2483 u111 111),Z3930⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1838 98),Z2872,Z4124⟩⟩,⟨⟨(R Z189 u66 66),Z1132,Z2109,Z3521⟩,⟨Z498,(R u18 Z1299 18),(R Z2302 u61 61),Z3803⟩,⟨Z704,Z1532,Z2636,(R (R Z3960 u62 62) u126 126)⟩,⟨Z950,(R (R Z1904 u97 97) u103 103),Z2948,Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1184 32),(R u98 Z2157 98),Z3589⟩,⟨(R u75 Z556 75),(R (R Z1366 u11 11) u59 59),Z2356,Z3858⟩,⟨(R Z749 u11 11),(R (R u32 Z1629 32) u64 64),Z2678,Z4024⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),(R (R Z3017 u114 114) u126 126),(R u82 Z997 82)⟩⟩,⟨⟨Z329,Z1227,Z2226,Z3680⟩,⟨Z632,(R u32 Z1413 32),(R u63 Z2394 63),Z3900⟩,⟨(R u32 Z793 32),Z1782,(R (R Z2747 u119 119) u125 125),(R (R Z4049 u62 62) u126 126)⟩,⟨Z1039,(R u39 Z2020 39),(R u128 (R u127 Z3295 127) 128),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1088 18),Z2076,Z3464⟩,⟨(R u1 Z424 1),Z1268,Z2265,Z3762⟩,⟨Z664,Z1490,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3936⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1854 39),(R (R Z2884 u55 55) u64 64),Z4131⟩⟩,⟨⟨(R u1 Z206 1),(R Z1153 u55 55),(R u34 Z2119 34),Z3540⟩,⟨(R u75 Z541 75),(R u82 Z1316 82),(R Z2324 u111 111),Z3817⟩,⟨Z713,(R u63 (R u32 Z1557 32) 63),(R (R Z2645 u119 119) u123 123),Z3970⟩,⟨Z960,(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z4163⟩⟩,⟨⟨(R Z298 u66 66),Z1192,Z2170,Z3614⟩,⟨(R u75 Z560 75),(R (R Z1389 u95 95) u123 123),Z2364,Z3868⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z4030⟩,⟨(R u82 Z1007 82),(R u39 Z1965 39),Z3091,(R u82 Z1007 82)⟩⟩,⟨⟨Z340,(R Z1234 u96 96),Z2231,Z3697⟩,⟨Z643,Z1429,(R u63 Z2401 63),Z3909⟩,⟨(R u32 Z797 32),(R u34 Z1800 34),Z2753,Z4059⟩,⟨Z1051,Z2029,Z3317,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1107 82),(R Z2089 u33 33),Z3489⟩,⟨(R u75 (R u65 Z443 65) 75),Z1277,Z2276,Z3771⟩,⟨Z668,(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3944⟩,⟨Z934,(R u39 Z1868 39),Z2912,Z4137⟩⟩,⟨⟨(R u65 Z225 65),Z1167,(R u34 Z2131 34),Z3553⟩,⟨(R u75 Z545 75),(R u82 Z1325 82),Z2329,Z3830⟩,⟨Z719,(R u63 Z1569 63),Z2653,Z3976⟩,⟨(R Z964 u81 81),(R u34 Z1922 34),Z2968,(R Z964 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R u32 Z1200 32),(R (R Z2195 u11 11) u59 59),Z3619⟩,⟨(R u75 Z599 75),(R u32 Z1400 32),(R Z2378 u126 126),Z3882⟩,⟨(R u32 Z783 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z4034⟩,⟨(R u82 Z1011 82),(R (R u39 Z1983 39) u55 55),(R (R Z3096 u59 59) u64 64),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z350 u103 103),Z1245,Z2239,Z3722⟩,⟨Z648,(R Z1446 u96 96),(R Z2456 u64 64),Z3916⟩,⟨Z808,(R u34 Z1811 34),(R (R Z2779 u50 50) u62 62),(R (R Z4064 u62 62) u126 126)⟩,⟨Z1058,Z2055,Z3327,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1119 82),Z2097,Z3496⟩,⟨(R u65 Z450 65),(R Z1286 u81 81),Z2294,Z3789⟩,⟨Z694,(R u32 Z1501 32),(R (R Z2616 u55 55) u59 59),Z3955⟩,⟨(R Z940 u17 17),Z1898,(R (R Z2934 u59 59) u61 61),Z4154⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3575⟩,⟨(R u75 Z550 75),Z1337,Z2342,Z3840⟩,⟨Z724,(R u32 Z1617 32),Z2665,(R (R Z3980 u62 62) u126 126)⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z2994,(R u18 Z972 18)⟩⟩,⟨⟨Z317,Z1212,(R u75 Z2211 75),Z3639⟩,⟨Z622,(R u32 Z1406 32),(R u63 Z2385 63),Z3886⟩,⟨(R u32 Z789 32),(R u39 Z1763 39),(R (R Z2724 u55 55) u61 61),Z4044⟩,⟨Z1025,(R u39 Z2014 39),(R u128 Z3115 128),Z1025⟩⟩,⟨⟨Z398,Z1254,Z2243,Z3739⟩,⟨Z653,Z1455,(R u128 Z2473 128),Z3922⟩,⟨Z816,(R u98 Z1828 98),(R (R Z2801 u114 114) u126 126),Z4119⟩,⟨Z1069,(R Z2060 u103 103),Z3337,Z1069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
