import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439284424723) (lf 999920078253867162) (lf 3162467)) (node (lf 5570207763) (lf 103916399583387) (lf 128108608643239) (lf 138548666662936)) (node (lf 10537361555) (lf 598087) (lf 13724918087124272316500) (lf 639043)) (node (lf 15100813457) (lf 16443416787) (lf 3293461) (lf 15100813457))) (node (node (lf 11208351879) (lf 1515699) (lf 123709890978005) (lf 3539315)) (node (lf 1243039678521843730) (lf 16980091067) (lf 16712016073) (lf 12214255651)) (node (lf 8043618171440365453450) (lf 50033081278475) (lf 16577880295) (lf 16912449603)) (node (lf 368681) (lf 9076798002144061571222) (lf 3309867) (lf 368681))) (node (node (lf 2885787659) (lf 135801968418983) (lf 9298167940976811344028) (lf 3506557)) (node (lf 10268893331) (lf 106115490054304) (lf 68726792478765) (lf 119858981978166)) (node (lf 14966595739) (lf 14832738445) (lf 1121531563521802424) (lf 133055269191766)) (node (lf 7046766601) (lf 136903762043093) (lf 3408193) (lf 7046766601))) (node (node (lf 112710479093899) (lf 12416639129) (lf 1859683) (lf 136349106503696)) (node (lf 48932092911641) (lf 1679561) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 53328528777241) (lf 102157552558725185994768402) (lf 2023647) (lf 15435874405)) (node (lf 11879669927) (lf 9150593986187843240088) (lf 3408215) (lf 11879669927)))) (node (node (node (lf 1204363) (lf 11289920813158002606098) (lf 53332555817045) (lf 3178857)) (node (lf 5570453523) (lf 103366643826842) (lf 135805190037671) (lf 105563585773596)) (node (lf 102814874558611) (lf 598025) (lf 136905641320661) (lf 14630469699)) (node (lf 123705863938201) (lf 16443482325) (lf 3490077) (lf 123705863938201))) (node (node (lf 13356032135) (lf 1548473) (lf 139103053766869) (lf 3375481)) (node (lf 10537312403) (lf 139101174472861) (lf 7315742795) (lf 14362001443)) (node (lf 121506840682651) (lf 981896882577490058) (lf 16577781943) (lf 15033172046)) (node (lf 10847144904496058220550) (lf 53332287348821) (lf 3359031) (lf 10847144904496058220550))) (node (node (lf 10403029131) (lf 1107986675685277846) (lf 1843423) (lf 85771570872336)) (node (lf 14429659287) (lf 581699) (lf 16980484301) (lf 128655075131446)) (node (lf 14966546583) (lf 5302214727) (lf 68727329235005) (lf 14630559834)) (node (lf 12550758539) (lf 123709622509721) (lf 3547567) (lf 12550758539))) (node (node (lf 9731956875) (lf 136901614297241) (lf 133056343859394) (lf 102264782405656)) (node (lf 101715094462613) (lf 1630279) (lf 135806129692899) (lf 138550948364346)) (node (lf 35736342700049) (lf 133604958691475) (lf 3227907) (lf 128658296356966)) (node (lf 11812552870) (lf 1794139) (lf 3359067) (lf 11812552870)))) (node (node (node (lf 2617319431) (lf 12550824083) (lf 68725718605909) (lf 3244397)) (node (lf 12013723795) (lf 35738222026797) (lf 1108013067185733798) (lf 117658213859356)) (node (lf 120409073885339) (lf 15638012103) (lf 16980582645) (lf 15435874371)) (node (lf 106113677861009) (lf 1540279456911474758) (lf 3227941) (lf 106113677861009))) (node (node (lf 22541666230281) (lf 2007229) (lf 123709890928797) (lf 3506553)) (node (lf 1237015) (lf 35738222010417) (lf 130307900334283) (lf 16241279011)) (node (lf 121506840682637) (lf 761933) (lf 1693419988130267224) (lf 16241279054)) (node (lf 127005875298439) (lf 66526426882121) (lf 3522871) (lf 127005875298439))) (node (node (lf 13624270987) (lf 35737953558569) (lf 1843297) (lf 13087408144)) (node (lf 14429642899) (lf 1630403) (lf 843855) (lf 105565599039546)) (node (lf 999887088542466190) (lf 5302198289) (lf 1711436585126035516) (lf 136354072559706)) (node (lf 128655344099466) (lf 123709622493337) (lf 3342661) (lf 128655344099466))) (node (node (lf 1171595) (lf 136902151184537) (lf 893029) (lf 10201186328)) (node (lf 7969822190145161576596) (lf 98531217785703672605851654) (lf 1108019665061036210) (lf 117660629778496)) (node (lf 10805813401) (lf 8043744303020015894674) (lf 3350935) (lf 133056611369066)) (node (lf 1450033) (lf 1558295504352788506) (lf 3539291) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 133603213631667) (lf 68725987057741) (lf 3359091)) (node (lf 14161436819) (lf 68723839311901) (lf 13282128667113555558440) (lf 128653330300956)) (node (lf 14698111115) (lf 15638012041) (lf 16712130803) (lf 16241279043)) (node (lf 319523) (lf 122610110882003) (lf 3211559) (lf 319523))) (node (node (lf 110511187435657) (lf 1396146674501828646) (lf 139103053717661) (lf 3375485)) (node (lf 47830433718279) (lf 1441187618644951072) (lf 129758144512170) (lf 12214362166)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 136905775456473) (lf 123159664394326)) (node (lf 7046766631) (lf 66526963769417) (lf 3506491) (lf 7046766631))) (node (node (lf 7453250302387237781643) (lf 66524816023593) (lf 1013431976714764448) (lf 123154966773776)) (node (lf 14429905047) (lf 630857) (lf 1933488) (lf 117660227125306)) (node (lf 122056126677134) (lf 63228026200147) (lf 139104597410012) (lf 128657893703776)) (node (lf 4094042157) (lf 136904298930329) (lf 3162443) (lf 4094042157))) (node (node (lf 792721505079378060) (lf 1414163272303001642) (lf 7047274567) (lf 126454038577176)) (node (lf 1269787) (lf 1035945575462789314) (lf 2007157) (lf 128655746220096)) (node (lf 10805780625) (lf 6241820755) (lf 3383707) (lf 138554706460786)) (node (lf 1581233) (lf 121510733373595) (lf 3440993) (lf 1581233))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 999920078253801626) (lf 3228003)) (node (lf 1812127763) (lf 102816351084699) (lf 135805324288199) (lf 10469269532)) (node (lf 10537361547) (lf 4899528713) (lf 13724936101522781798484) (lf 1597518)) (node (lf 15101075617) (lf 14832836821) (lf 3424537) (lf 15101075617))) (node (node (lf 13355835527) (lf 1548467) (lf 123709890977997) (lf 3309941)) (node (lf 86321931657363) (lf 139100906021021) (lf 136355080093896) (lf 12885426211)) (node (lf 1286173) (lf 99740291179273090748661770) (lf 16577880279) (lf 16913031292)) (node (lf 1315106069726691362) (lf 9076798002144061472918) (lf 3326251) (lf 1315106069726691362))) (node (node (lf 5033271307) (lf 135801968320663) (lf 9298167940976811278492) (lf 3539325)) (node (lf 100615582834835) (lf 106115489988768) (lf 13429720636300764741676) (lf 123157516910646)) (node (lf 10805764239) (lf 15906480269) (lf 1121531562716496056) (lf 136353804124246)) (node (lf 89464347826477860678582280) (lf 119311441764505) (lf 3440961) (lf 89464347826477860678582280))) (node (node (lf 112159850864778) (lf 16711622839) (lf 106993846205060452603936802) (lf 138548129792016)) (node (lf 84628054252200188107210772) (lf 1745097) (lf 1666395641519816754) (lf 128655343566906)) (node (lf 35736342732817) (lf 102158438020455122562727954) (lf 2015454) (lf 16241279077)) (node (lf 11879669903) (lf 9150562459341049888920) (lf 3424599) (lf 11879669903)))) (node (node (node (lf 1597579) (lf 12550856883) (lf 53332555817037) (lf 3211625)) (node (lf 10403094675) (lf 103366643761306) (lf 1108013067185963206) (lf 10469531676)) (node (lf 120407060603027) (lf 7047159881) (lf 16712114419) (lf 14631329882)) (node (lf 106113677893777) (lf 14832803989) (lf 3522845) (lf 106113677893777))) (node (node (lf 7305658333200028598407) (lf 1515669) (lf 139103053766861) (lf 3408249)) (node (lf 10537345173) (lf 16980091037) (lf 7315742763) (lf 15033172003)) (node (lf 86322065875085) (lf 1053954476615417994) (lf 16577650871) (lf 827470)) (node (lf 12282290311) (lf 53332287348809) (lf 3408183) (lf 12282290311))) (node (node (lf 11476770955) (lf 1107986675685179542) (lf 14967070935) (lf 100065222246416)) (node (lf 100615582834823) (lf 614467) (lf 138554371817676) (lf 133053121708086)) (node (lf 14966546575) (lf 6510207053) (lf 1711436585663037532) (lf 126458467762266)) (node (lf 15772115115) (lf 136903762043081) (lf 3178821) (lf 15772115115))) (node (node (lf 9731956871) (lf 12953526425) (lf 133056612294850) (lf 105563317338136)) (node (lf 101715094462601) (lf 47834058006599) (lf 134706483585203) (lf 12885450816)) (node (lf 53328528744465) (lf 133605361377491) (lf 3260675) (lf 133056342933606)) (node (lf 11812552846) (lf 1558296054712647754) (lf 3391835) (lf 11812552846)))) (node (node (node (lf 2617434119) (lf 16308986035) (lf 68725718605901) (lf 3309933)) (node (lf 14161207443) (lf 35738222026781) (lf 1108012517094375590) (lf 119857237147676)) (node (lf 12550627475) (lf 13490512009) (lf 16712114389) (lf 15436636262)) (node (lf 123705863905425) (lf 1540279456911474710) (lf 3309861) (lf 123705863905425))) (node (node (lf 40134926082057) (lf 2007189) (lf 139103322218701) (lf 3539321)) (node (lf 30238247673875) (lf 1441187618913452080) (lf 130307900334251) (lf 16643981347)) (node (lf 6936696433977169445004) (lf 893005) (lf 1693419988130267192) (lf 16643981390)) (node (lf 126456052375686) (lf 66526426882073) (lf 3359035) (lf 126456052375686))) (node (node (lf 11476885643) (lf 35737953558553) (lf 1585320401323098144) (lf 9664315408)) (node (lf 118209782145171) (lf 1663171) (lf 15906709681) (lf 12482797626)) (node (lf 122056529363094) (lf 6510206993) (lf 139104664527069) (lf 138553095848026)) (node (lf 3288703019) (lf 136903762026649) (lf 3162439) (lf 3288703019))) (node (node (lf 1171591) (lf 1116998273120780440) (lf 958565) (lf 117657945423896)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 1108019665060905138) (lf 119859653066816)) (node (lf 10805813393) (lf 8929188018558074372242) (lf 3449251) (lf 136355146301546)) (node (lf 35737416605713) (lf 122610379350227) (lf 3318163) (lf 35737416605713)))) (node (node (node (lf 11208302727) (lf 133602945163411) (lf 68725987057693) (lf 3391859)) (node (lf 7748434236364146507923) (lf 12953559227) (lf 16712016103) (lf 133051376877596)) (node (lf 14698373275) (lf 1663051) (lf 16712130791) (lf 16241942642)) (node (lf 352291) (lf 119311441748119) (lf 3309863) (lf 352291))) (node (node (lf 109960827576454) (lf 1396146674501828630) (lf 139103053652125) (lf 3391869)) (node (lf 47832447000599) (lf 106115557105825) (lf 129758144315562) (lf 13087719478)) (node (lf 8117414157133615890572) (lf 15906480331) (lf 136905641238745) (lf 14362124374)) (node (lf 3825606697) (lf 66526963769369) (lf 3522875) (lf 3825606697))) (node (node (lf 42333143965709) (lf 66524816023577) (lf 123709958095008) (lf 126453501706256)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 1900720) (lf 119859250413626)) (node (lf 1318945) (lf 63228026216531) (lf 139104597409980) (lf 133055940280416)) (node (lf 7315267629) (lf 136903761928345) (lf 3342667) (lf 7315267629))) (node (node (lf 792721505079378056) (lf 1414163272303001626) (lf 7047274535) (lf 128653061865496)) (node (lf 50031738724379) (lf 963880284776317062) (lf 68727597867123) (lf 133053792796736)) (node (lf 12953329817) (lf 7852433491) (lf 3178773) (lf 138555109113976)) (node (lf 1450129) (lf 122610245066907) (lf 3490145) (lf 1450129))))) (node (node (node (node (lf 1204359) (lf 63225610002451) (lf 999919527894007962) (lf 3309923)) (node (lf 5570224147) (lf 846779546229620890) (lf 135805324288167) (lf 100066027552796)) (node (lf 12550643867) (lf 729161) (lf 13724936103172250566740) (lf 14362001475)) (node (lf 88521223381137) (lf 16443449557) (lf 3522841) (lf 88521223381137))) (node (node (lf 11208417415) (lf 1466517) (lf 139103322218715) (lf 3342709)) (node (lf 10268876947) (lf 12953559197) (lf 1925227) (lf 1597475)) (node (lf 85837127663781805736280084) (lf 129207314784459) (lf 16577880247) (lf 14362001486)) (node (lf 1368103) (lf 9076798001593970114710) (lf 3162419) (lf 1368103))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 15101321435) (lf 3383707)) (node (lf 10268893319) (lf 106115221553312) (lf 16980484331) (lf 12214640694)) (node (lf 14966595735) (lf 647243) (lf 1121530463204868280) (lf 138552827412566)) (node (lf 1400875) (lf 123709622509769) (lf 3506497) (lf 1400875))) (node (node (lf 112160656171146) (lf 106115288719513) (lf 133606435250403) (lf 85772107743256)) (node (lf 84628054252196339615170568) (lf 1745101) (lf 1666395641519685682) (lf 133053390143546)) (node (lf 53328528777233) (lf 133605361361107) (lf 3162371) (lf 16643981413)) (node (lf 11879637135) (lf 9150593986187843141784) (lf 3490135) (lf 11879637135)))) (node (node (node (lf 1597587) (lf 12282388627) (lf 68725987057755) (lf 3309929)) (node (lf 14161191059) (lf 102816283967642) (lf 1108013067185963174) (lf 13087506460)) (node (lf 102814874558603) (lf 7047028745) (lf 139104664576213) (lf 15033172035)) (node (lf 123705863938193) (lf 1761367) (lf 3178789) (lf 123705863938193))) (node (node (lf 13745036271623) (lf 2007225) (lf 139103053766813) (lf 3424633)) (node (lf 117108525703317) (lf 1135012671898730652) (lf 59930565173323) (lf 15435874339)) (node (lf 103914386186381) (lf 1679437) (lf 9150697582724241866934) (lf 15435874382)) (node (lf 15503646887) (lf 66526963769431) (lf 3424567) (lf 15503646887))) (node (node (lf 10403045515) (lf 1107986125593821334) (lf 1827035) (lf 102264245534736)) (node (lf 118209782161559) (lf 680003) (lf 876647) (lf 136351656640566)) (node (lf 14966513807) (lf 5302231057) (lf 1711436585663037500) (lf 128657491050586)) (node (lf 15771984011) (lf 119311441666201) (lf 3195205) (lf 15771984011))) (node (node (lf 9731956871) (lf 16711688377) (lf 827491) (lf 10201096216)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 135805995344051) (lf 13087801408)) (node (lf 53330676293657) (lf 120410953375891) (lf 3293443) (lf 136354877866086)) (node (lf 11812520078) (lf 1558296054712647706) (lf 3440987) (lf 11812520078)))) (node (node (node (lf 4764917767) (lf 16308920467) (lf 68725718605853) (lf 3342701)) (node (lf 12013756563) (lf 68723839311931) (lf 1908841) (lf 123155772080156)) (node (lf 14698111123) (lf 15638143177) (lf 16980549845) (lf 15704342595)) (node (lf 123708011454617) (lf 1540279456911376406) (lf 3326245) (lf 123708011454617))) (node (node (lf 84122371432583) (lf 1098981675520901268) (lf 123709890863261) (lf 3187075)) (node (lf 47830433718291) (lf 1441187618913452064) (lf 130307900137643) (lf 102266795671606)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 1693419988130136120) (lf 16912449614)) (node (lf 3288670247) (lf 66526963769429) (lf 3391803) (lf 3288670247))) (node (node (lf 13624369291) (lf 66524816023607) (lf 123710025212065) (lf 117657408552976)) (node (lf 12282159239) (lf 1728707) (lf 1933544) (lf 13087752250)) (node (lf 122056529363086) (lf 6510157841) (lf 139104664395965) (lf 15033213024)) (node (lf 3020251149) (lf 136904298930377) (lf 3211591) (lf 3020251149))) (node (node (lf 6493974569610265067656) (lf 1531963) (lf 1892455) (lf 119856968712216)) (node (lf 7969822190145161576584) (lf 127007083520135) (lf 1099011914909499570) (lf 123158187999296)) (node (lf 12953329821) (lf 8929206032956583854226) (lf 3514795) (lf 138554169589866)) (node (lf 35737416572945) (lf 121510733439179) (lf 3375457) (lf 35737416572945)))) (node (node (node (lf 13355786375) (lf 133603213598867) (lf 68725718556701) (lf 3424627)) (node (lf 1220629) (lf 139101174472891) (lf 15638257865) (lf 136349911810076)) (node (lf 120409073868947) (lf 50033081294923) (lf 16712130775) (lf 16643981379)) (node (lf 417827) (lf 122610110881991) (lf 3424553) (lf 417827))) (node (node (lf 109961364447366) (lf 1396146674501730326) (lf 9298167940976811344076) (lf 3416479)) (node (lf 47832446984211) (lf 869298094524989600) (lf 129207784521898) (lf 12214452278)) (node (lf 10805797015) (lf 13758980237) (lf 1121531563521933528) (lf 126458199326806)) (node (lf 7046832169) (lf 66526426767385) (lf 3350935) (lf 7046832169))) (node (node (lf 86321394720907) (lf 66524279021593) (lf 123709958062240) (lf 128652524994576)) (node (lf 7896026202252887867526) (lf 1646787) (lf 1990771) (lf 123157785346106)) (node (lf 18143888220177) (lf 63227757748243) (lf 139104597278908) (lf 136354475212896)) (node (lf 7315365933) (lf 9150593986187843240136) (lf 3162451) (lf 7315365933))) (node (node (lf 792721505079361672) (lf 1414163272302936090) (lf 6913024071) (lf 133051108442136)) (node (lf 50031738707987) (lf 1035937878814244998) (lf 66528306159701) (lf 136352327729216)) (node (lf 15100813465) (lf 14564368595) (lf 3195157) (lf 15100813465)) (node (lf 12953460881) (lf 122610245001371) (lf 3514795) (lf 12953460881))))) (node (node (node (node (lf 1597575) (lf 11289668611578869858322) (lf 1810525) (lf 3342691)) (node (lf 5570256915) (lf 103366643826858) (lf 128108608413863) (lf 102265050841116)) (node (lf 14698127515) (lf 860233) (lf 139104933028083) (lf 14362894422)) (node (lf 106113677893785) (lf 14564368533) (lf 3391773) (lf 106113677893785))) (node (node (lf 13355901063) (lf 2007219) (lf 123709890977949) (lf 3252619)) (node (lf 117108257235091) (lf 16980123837) (lf 7315742819) (lf 639011)) (node (lf 85837127663781805736280076) (lf 129207314768011) (lf 16577781975) (lf 14630469710)) (node (lf 56628540153895) (lf 1777753) (lf 3277107) (lf 56628540153895))) (node (node (lf 5033385995) (lf 1107986675685277862) (lf 15101321431) (lf 83572547584016)) (node (lf 12282175639) (lf 1597507) (lf 15906726093) (lf 126456051843126)) (node (lf 14966595727) (lf 647239) (lf 2072701) (lf 123159932829786)) (node (lf 10994736873683535806474) (lf 136904298930391) (lf 3522881) (lf 10994736873683535806474))) (node (node (lf 9731956875) (lf 136902151184567) (lf 128658297348290) (lf 100065759117336)) (node (lf 84628054252200188107210760) (lf 116561924391106) (lf 1666395090623021106) (lf 136351925076026)) (node (lf 53330676293661) (lf 120410819158163) (lf 3187075) (lf 16912449637)) (node (lf 11476983951) (lf 9150593986187708924056) (lf 3539287) (lf 11476983951)))) (node (node (node (lf 106662426919046) (lf 16308953267) (lf 53332555816989) (lf 3178861)) (node (lf 10403111059) (lf 1548349) (lf 1044962122311188646) (lf 10469621788)) (node (lf 120407060603019) (lf 14564270279) (lf 16980549875) (lf 15033983072)) (node (lf 123708011454621) (lf 48934106587159) (lf 3195173) (lf 123708011454621))) (node (node (lf 22541129293831) (lf 1548437) (lf 139103322218709) (lf 3449251)) (node (lf 14295441557) (lf 1581121) (lf 7181459531) (lf 15704342563)) (node (lf 121506572230797) (lf 5167996941) (lf 2039929) (lf 15704342606)) (node (lf 15503515783) (lf 53332287348761) (lf 3506487) (lf 15503515783))) (node (node (lf 11476787339) (lf 1515577) (lf 1827031) (lf 105562780467216)) (node (lf 12282159251) (lf 811075) (lf 876623) (lf 138550679928886)) (node (lf 87971266216078) (lf 6510207049) (lf 1711436585662906428) (lf 133055537627226)) (node (lf 129205167022219) (lf 136904298930389) (lf 3293509) (lf 129205167022219))) (node (node (lf 1187983) (lf 16711622809) (lf 860261) (lf 13087473688)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 1108019665061036242) (lf 12885540928)) (node (lf 53330676293649) (lf 8929206034056162730178) (lf 3326211) (lf 138553901154406)) (node (lf 11409866894) (lf 1558296054712582170) (lf 3490139) (lf 11409866894)))) (node (node (node (lf 4765048839) (lf 102816619585683) (lf 68725987057749) (lf 3285391)) (node (lf 14161240211) (lf 68723570860061) (lf 66527500754985) (lf 126454307012636)) (node (lf 12550627467) (lf 14564270217) (lf 1135043461982863572) (lf 15705071722)) (node (lf 8265006124671490523280) (lf 1540278906820018198) (lf 3162407) (lf 8265006124671490523280))) (node (node (lf 110511187370119) (lf 1499191) (lf 139103322218653) (lf 3219847)) (node (lf 30238247673863) (lf 1441187618913386528) (lf 129758144512202) (lf 105565330604086)) (node (lf 8117414157133615939732) (lf 7315496973) (lf 1693419987324829752) (lf 119861129461846)) (node (lf 3825541159) (lf 53332287332377) (lf 3440955) (lf 3825541159))) (node (node (lf 13624500363) (lf 66524279136281) (lf 123709958095064) (lf 119856431841296)) (node (lf 14429642887) (lf 1859779) (lf 15839592624) (lf 12482887738)) (node (lf 122056529330318) (lf 1728595) (lf 139104127525053) (lf 126458870415456)) (node (lf 7315234859) (lf 123709622395033) (lf 3342663) (lf 7315234859))) (node (node (lf 720655664502898824) (lf 33539064487963) (lf 57731273482279) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 127008023044231) (lf 1108019114164240562) (lf 126456722931776)) (node (lf 15100813469) (lf 8929206034056095482002) (lf 3547567) (lf 136355683172466)) (node (lf 12953460881) (lf 121510733439131) (lf 3408225) (lf 12953460881)))) (node (node (node (lf 10134610055) (lf 1089973376620322962) (lf 68725718491165) (lf 3506547)) (node (lf 1243039678253408274) (lf 12685107357) (lf 136904835915977) (lf 138548935098396)) (node (lf 120409073868939) (lf 58829979639883) (lf 16712130743) (lf 16644595832)) (node (lf 811043) (lf 9076798002144061571270) (lf 3244331) (lf 811043))) (node (node (lf 109961364504713) (lf 1396146124410372118) (lf 8265136760400524181660) (lf 3441021)) (node (lf 47832446984199) (lf 106115490054320) (lf 1941613) (lf 117659958689846)) (node (lf 10805797007) (lf 15906611405) (lf 1121531563521933496) (lf 128657222615126)) (node (lf 7046897705) (lf 123709622509781) (lf 3375425) (lf 7046897705))) (node (node (lf 112709673787531) (lf 12953526455) (lf 123709823844512) (lf 133050571571216)) (node (lf 1253401) (lf 1745091) (lf 64329148424243) (lf 12483076154)) (node (lf 35736342732825) (lf 63228026183699) (lf 139104060407996) (lf 138553498501216)) (node (lf 7315234829) (lf 8265118743802991411352) (lf 3359063) (lf 7315234829))) (node (node (lf 1204243) (lf 1414162721943142426) (lf 135805324288227) (lf 136349643374616)) (node (lf 50031738707979) (lf 1646665) (lf 68727597867093) (lf 138551351017536)) (node (lf 12953329809) (lf 14832804051) (lf 3227925) (lf 12953329809)) (node (lf 1466419) (lf 999920078253867210) (lf 3539297) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16fa3bec3bb0cf1 0x15dc2e3477f8c8a 0x1db43be87568b8f 0x1e06317862c8efb) (w 0x119424547838b86 0xf361e682e68f0b 0x18b43c3c62f0bf1 0x1e2e32286288f13)) (q (w 0x16ca3c6c6450be9 0x17cc2c945b38c8a 0x1e3e16d81a30b9e 0x1e4629a87830571) (w 0x12da3c5c78b0b51 0x18c23c9c2d305ae 0x72c0f746318aea 0x32c0d5824a8f2b))) (q (q (w 0x1e660c081568f2f 0x16342d2c6350b49 0x562104c1a30412 0x95411c479b81b2) (w 0x1e7e14a82b28f3b 0x16fa3d0c01b0079 0x1e9613c87a38b66 0x1e9e224818302ad)) (q (w 0x1bcc37a84250dfd 0x1eae26284d48f53 0x116a2bfc6270afd 0x14ac2b147ad888a) (w 0x1ec626284b68f5f 0x17da3d9c3d708b9 0x158a3dac63b0c7a 0x1c1c00747b78a4e)))) (q (q (q (w 0x3a3ddc0710f73 0x18e23dec72300e2 0x17f42fd47bf8af2 0x16b23e0c5c50bf7) (w 0x18f42e045ad8ae6 0x1f1615b87c38c76 0x17d42f4c6450bd1 0x1f262ba85b88f8f)) (q (w 0x17ba2dac63d0b69 0x1c2c00747c98f92 0x1f362f486388f97 0x3a3e7c723001d) (w 0x1c3c00747d18dda 0x1f5636a800e8fa7 0xb9a3ebc1010206 0xf323ecc433085e))) (q (q (w 0xb541ff43c38786 0x19142d443cd85a6 0x18c631885348fb7 0x16fa3eec7830a69) (w 0x1f8611e87df8fb6 0x9ea3f1c52b0491 0x15d42d747e583fe 0x1f9e31785e28aeb)) (q (w 0x18a43f4c6450bbd 0x1fb635d800e8fd7 0x1fbe13280c701d9 0x1d0a318c6310bc9) (w 0x1fc637886bf04aa 0xb9a3f9c1ad0499 0xeb436647f58856 0x17d23fbc6c30d7e))))) (q (q (q (q (w 0x18f431d47f98fd2 0x177e3bf85de8c77 0x1b0c37a82550eb9 0x1fee14d86d88eff) (w 0x16523fec5cb05b5 0x158a2b8c1a30ae2 0x24c20045958a4a 0x200603881548fff)) (q (w 0x44c401c0c102a5 0xa240298286900b 0x20263e082b6900f 0x1f4a405c11b02b1) (w 0xdb41d0480d8392 0x45c08987ca901f 0x1c40ac48118236 0xe9240ac1171027))) (q (q (w 0x12ea40bc2d105aa 0x7e415f48198396 0x20762da85aa9037 0x54a40fc4650971) (w 0x18f42f54821822a 0xfb4412c5e11047 0x15f631b857c904f 0x1cf2414c35b07d9)) (q (w 0x8c42a0482b8936 0x65416083d90a3e 0x8bc3f7482d84ca 0x1fbe13281950582) (w 0x1a7a417c1ad03dd 0x1b92418c2950526 0x1dd2419c69b0526 0x124a41ac6990532)))) (q (q (q (w 0x3a41bc2d105ae 0x1cf241cc52b102e 0x3a41dc72509a2 0x7240f5483d8e06) (w 0x210618a84da907f 0x1a543af84150e8d 0x211624a84da9087 0x16dc30ec62f0c39)) (q (w 0x12c0278074908f 0x191632286189093 0x324425c17102a5 0x213e3e182b4909b) (w 0x18f42d548518a9e 0x186242ac61b10a7 0x215e2a787bf8f7e 0x18b42a785730c7d))) (q (q (w 0x149c291876a8ae7 0x1cf429087408c5b 0x8a4144462d8c5a 0x18ec31548598442) (w 0x21760ba815290b7 0x217e15a87a304f5 0x14ca430c6350ac9 0x13f429a4863892a)) (q (w 0x21961dd853489fb 0x18a230dc63d0c35 0x7c426c48678c8a 0x13ec28d874290d3) (w 0x21ae31687450e7a 0x7fc2bc861909c5 0x12fc26a45798b7e 0x21b618b803a8c33)))))) (q (q (q (q (q (w 0x21be3b685270e85 0x21bc28d851d0e79 0x1dcc12a86f890df 0x159c2b2800090e3) (w 0x159e0fc84da8acb 0x158408a87ff02b1 0x21ce27d84e48fff 0x207613c881d047d)) (q (w 0x8f443ac78b0a6d 0x21e60e881ee90ef 0x21ee12982550cfd 0x9fa43ec7a304f9) (w 0x15dc2dd487f8406 0x16ee27d854e8aef 0x2206392851d0e65 0x18e2432c25710c9))) (q (q (w 0x15425e48838b66 0x12fc25c488580a6 0x95c0bd8676910f 0x22263ae82370efe) (w 0x222e02780510979 0x12e2446c7890a6d 0x72c0f5488f898a 0x13e4147855c9123)) (q (w 0x225626285589127 0x225e28f851d0d7d 0x226637682550e3d 0x11a244dc20309cd) (w 0x1fd244ec5250a52 0x1f7c11d47f58852 0x8c42ac47df856a 0x14c0f7489f8abe)))) (q (q (q (w 0x80c13d48a190f2 0x95c0bd86729147 0x1352452c2370fe2 0x7c426d48a7893a) (w 0xb4c16a84049153 0x177631a85dc9157 0xd8616d83610b96 0x1762456c4f90a69)) (q (w 0x13ec39a45d98c6a 0x22c624a848e915f 0x8f2459c29d0ab9 0x95c37e48b5834a) (w 0x22e621182e6916f 0xb9a45dc2970d11 0x128c26a48bd8706 0xefc1e282e6917f))) (q (q (w 0x23060bb845a877f 0x17aa461c3d505cd 0xefc22b45eb90a6 0x14f4116854290a7) (w 0x22e621088b8918b 0x13ec463c3b30a69 0x215e42b84e49193 0x3a465c1cd03dd)) (q (w 0x8a416148cd8cde 0x21842e548cf858a 0x5522e5c2db0002 0xf8c22e486180ce) (w 0x1e9a468c2e105ca 0x1562469c155011e 0x3ec34848d5870a 0xc3c17d48d78e6e))))) (q (q (q (q (w 0x2026404845291b3 0x110622082e50885 0x110e10c85250499 0x20121c4c38909dd) (w 0x100246dc44902fa 0x13da46ec4050672 0x83412448df8432 0xc412e80e6841b)) (q (w 0x148c29384688063 0xfb42f5823a91c3 0x172a2f5c35b0406 0xcaa18ec31d0642) (w 0x15620083ff00aa 0xad2471c2990569 0xcfc26547dd8fba 0x239e08d828891cb))) (q (q (w 0x113c360835b0d7d 0x126c26d48e9889a 0x23b60c382c091d7 0xb9a477c51b0a7d) (w 0x21121e8c3d707a2 0x96c15c853703e2 0x230e1e788c291e3 0xa1a479c8e509a9)) (q (w 0xf247ac2270462 0x1f603e80790032 0x114a47bc40d07dd 0x176a47cc3ed0f8e) (w 0x4191856f0b7a 0x23f60bc815691f7 0x53a47fc10702a9 0x240e033890182f2)))) (q (q (q (w 0x8ea2bac5750bc9 0x1e1c229490583fe 0x17403b45e38bc6 0xaa4160478780ce) (w 0x17462e882da920f 0x1d2484c0290919 0x1e342d4407581d6 0x1e363e185508b53)) (q (w 0x242e14a816d056a 0x11722f2c5fd0bc9 0x5f406e490d8326 0x238a487c15502b2) (w 0x16c2488c5ff0b8e 0x9c1d045b18b92 0x9a42a04913873e 0x245e14b827a922b))) (q (q (w 0xb0248cc06500f1 0x16c411f491b832a 0x244c17e839e923b 0x247e1d384529227) (w 0x188a490c3c708ad 0xb6c28185cf0be6 0x17e43f383928a07 0x249604982489247)) (q (w 0x249e285820f09e1 0x122c246802905f5 0x24ae24d853c9253 0x24b6192842307fd) (w 0x24be285820f09e5 0xe7c1d280cd07cd 0x173e2e782da87cf 0x24c6277822709ed))))))) (q (q (q (q (q (q (w 0x1352499c18308b9 0x17f42f74935892a 0x24de08f84048bdf 0xca2488c91108a5) (w 0x24e625c84b700ae 0x156249dc7830569 0x12da286c50d085e 0xa3c15f493d8636)) (q (w 0x116c1c1845c927f 0x250e24a84d69283 0x158a4a2c4950a61 0x126c26a49478a42) (w 0x252e12d87dc9293 0xdc2234c2d708d1 0xb4417c437185aa 0xbee16882fa85f3))) (q (q (w 0xca21bac2d506e9 0xb541b7432985a6 0xdce16a837286df 0xbf21bbc2d506ed) (w 0xb4c19542fd85a2 0x236616888d88657 0x24aa46fc52511bd 0x1124499492b8a36)) (q (w 0x248622389209267 0x12620e3c19b038d 0xb2c191449988de 0x141623985048647) (w 0x81a280c4730a01 0x11c42614207833a 0xd8e16683628987 0xbc20d4c1990351)))) (q (q (q (w 0x67c23142f18592 0x232e03888ca88c7 0x822452c8a50e85 0xb2c47d419d833a) (w 0xc76165831c8413 0x22b6c56d0001 0x15a4000456f8ade 0x62b580008ad3)) (q (w 0x68a2b5c58d0345 0x16440d1458d8b1e 0x68e2c981a28b1f 0xb6a0e1c59d0385) (w 0x18f42c342db8b9a 0x160e31785828b0f 0x16220e1c62f0385 0x17242c245898bfa))) (q (q (w 0x162e2e4858a8b0b 0x174a2c8c6350c01 0x18d42cb45938c6a 0x163631b858c8b2f) (w 0x180a16dc63705b5 0x189c2b4459d8c4e 0x163e313858e8ad3 0x1602000c6170001)) (q (w 0x17cc2b645818be6 0x17262f985ce8adb 0x15ba2d1c5bd0b45 0xb3c231456f8b7a) (w 0xb5c233446388da 0x173616b889c8b7b 0x3a2e7c2d711c1 0x1a9400745d385ae))))) (q (q (q (q (w 0x17f6163800e8be7 0x3a300c713001d 0x1a3400746038e36 0x189e38f800e8c2f) (w 0x3a317c717001d 0x3ec48b46358ca2 0x18f614982b48c6f 0xe4a352c25b0571)) (q (w 0x22fa44ec5350fd6 0xdfc1c448e18992 0x13c41c084f68713 0x245e07c815491f7) (w 0xa224a6c4cb09a9 0x1f341f7494f820a 0x142449549518aa2 0x35406785d28a13))) (q (q (w 0x25563c682b692a7 0xdc24abc09306e1 0x8bc09c49598132 0x15bc3034139826a) (w 0x10d40c6845a92b7 0xae43c18536831b 0x136426a81f1092a 0x25761ab84f28f07)) (q (w 0x9224afc0050241 0x91a4b0c21b019e 0x23ca4b1c53f0902 0x7c44aa48f38936) (w 0x126c26a84db097e 0x24fe127893e92ab 0x152a1e7c3cf0a11 0x1f341f64509897e)))) (q (q (q (w 0x227605d889c8f9b 0x153a4b2c51b0ac5 0x1f3614b80fb0f9a 0xfac27084ad0a95) (w 0x137c1f644ad8c76 0xae24b3c54f0c6e 0x9ac16045df8bbe 0xe061c0855c92d3)) (q (w 0x105414c87c50a9d 0x25ae0b187c589f6 0x3a4b6c0bb0725 0x95c44e496f8042) (w 0x15ce2b98534913b 0x25c61f883490721 0x18a415a88930a69 0x224e2f387e90b8e))) (q (q (w 0x184a4b9c5290ac5 0x12624bac4c30b92 0x118a4bbc58d0c16 0x11f4270495b92b6) (w 0x1ac0ab49798722 0x1f3620a87cc92f7 0x25f612784f90a81 0x259e20a80fb12cd)) (q (w 0x25fe2af82311129 0x8c1d249818992 0x26162b0845a9307 0x20224c3c339096d) (w 0xd1c1c8498982ce 0xfaa4c5c5ed0fce 0x262e4c5898d868a 0x12624c7c44f0ac5)))))) (q (q (q (q (q (w 0xd6c4c541bf837e 0x113c06483a09323 0x10e421d82e69327 0x23561c188d4932b) (w 0xdd24cbc16d0569 0x26661d1839f0126 0x152c2a781dd0985 0x267629388be9337)) (q (w 0x14c42a584950c31 0x267e11382888c33 0xb0a4d0c35707d9 0x269615489a383fa) (w 0x24c24d3c1fd09b5 0xd8a4d4c52108ca 0x2161c88395010a 0x14d21b1c33b0655))) (q (q (w 0xb0a0dfc531037e 0xc9425b418b8316 0x7f416249ab898e 0x26be3da8452935b) (w 0x1f0422949b18a9e 0x112c2b149b3856a 0x1724309899a936b 0x124c188848c8c27)) (q (w 0x248e49184528623 0xa2a4c4c2931311 0x1eaa4dbc28d0446 0xc5426a49b9862a) (w 0x26f6086828a9377 0x26fe201809706e5 0xb942118325125a 0x2541244325888a)))) (q (q (q (w 0x13cc07c87e4925b 0xbb41c847e58802 0x142628484d49383 0x116a3c2c5210f09) (w 0x12744a649c3888e 0x1e0430c494d85c2 0x26e422e46198c76 0x271e264889e938b)) (q (w 0x25c4e4c32b0805 0x15602a83730012 0x11a24e5c3c508ad 0x13143d58939093a) (w 0x149410c82469273 0x273e2628782939b 0x27462c7859f038d 0x15424e9c44d0ac5))) (q (q (w 0x13242ac49d58f6a 0x934110824a93af 0x3544edc1b113b3 0x277e26384d493bb) (w 0xf061e583c105cd 0x2786245830f1251 0x278e1ed83d305cd 0x279624d851b1189)) (q (w 0xffa4f3c4a11189 0xa5415a49bf937e 0x27ae14a82b693d3 0x15024f6c2a10ab9) (w 0x12543d549ef84c6 0x27ce14a880893e3 0x230a4e0c35b1381 0x17a41f549f593be))))) (q (q (q (q (w 0x146428589ee93ef 0x27e614a895493df 0x13ca4fdc2190511 0x14224fec50b0426) (w 0x13c2284c40d0c72 0x259a4acc4ef12b2 0xb641784967852e 0x20c2b782090bae)) (q (w 0xfac1f68015008e 0x25b2104c3930722 0x13e42a242d9875e 0xe4400a82f08a8b) (w 0x260417340158726 0x8261ad820885e3 0x17e2284c9450a11 0x175e22985f70c32))) (q (q (w 0x13144dc88d507b9 0x142631485088c33 0x14243f4864512f1 0x114a4a2c35b09f6) (w 0xb6c2ea47898f12 0x1756171843e85b7 0xb0226fc4df0475 0x188c280426784ce)) (q (w 0x235417345018b92 0xf724b6c4c51372 0xf724bcc2e105ca 0x12ac13c49ff862a) (w 0xb0a500c2950aa2 0x8741464a0382ea 0x281e26284d8940b 0x17d43f485e90411)))) (q (q (q (w 0x169c1034a0988a6 0x282e24f853c8b4f 0x1f7a506c1ff09cd 0xdd23efc2950406) (w 0x164c00a4a0f86fa 0x28461ad83928b27 0xe42509c10102a1 0x13ec3ee4a1586b6)) (q (w 0x28660678152942f 0x1e460b4825b0f21 0xbc250dc5190ac5 0x14442ae42f18fb2) (w 0x287e287855c943b 0x2886173833f09a9 0xdca2f5c0bb0bd5 0x27542294a238132))) (q (q (w 0x289628f856293ab 0x26c2513c41b1361 0x152a514c41b02ca 0x31c0ab4a2b935e) (w 0x28be07d83ec945b 0x28c60128093001d 0x1af2519c3530d79 0xc9c51ac6c9099e)) (q (w 0x27ce20689f2946f 0x1fb251cc1c90515 0xd4c3614a3b8202 0x244620d8910947b) (w 0x28fe14c841b1011 0x1b32520c3530c95 0x28cc3254a4384b6 0x291e0e5828c948b)))))))) (q (q (q (q (q (q (q (w 0x1542524c053001d 0x40c51d4a4b852e 0x1e363c689ea9477 0x1a12526c1cf0519) (w 0x293e325840f02e6 0x294634281731481 0x294e1dd825b1365 0x295614a887d13d5)) (q (w 0x10c621a843105cd 0xa32405c5611015 0x7ec5224a578446 0x104c20882da94b3) (w 0x17a43f48209002a 0x13ec270401586b6 0xb6e0fd8a408413 0xf561ea86c31082))) (q (q (w 0x1b0c1eb87910ccd 0x7ec35b864b06a6 0x13ec1d381f103f2 0x1eac36783d50d9a) (w 0x133c36487850d96 0xc5418784d10d8e 0xf5635e831509b6 0x104627d840d0bad)) (q (w 0xb0a209c40f11f1 0x1afa2ebc1fd054a 0x113c47486bd1316 0x1124361498b881a) (w 0x262e36583a71316 0x1b0c52dc2db09b5 0x297e22686c094bb 0x2964361498b9316)))) (q (q (q (w 0x235435d83d505e2 0x261c44a42f1898a 0x14ee24d853b08d2 0x1b3c26282f109b1) (w 0x25b2178ca351316 0x14ee3d584c50a76 0x14e626a85390ac5 0x1afc20689910d79)) (q (w 0x131c46183c10d86 0x1aec29d86cf0a72 0xbc43658a35074e 0x25144c880148a73) (w 0x5627d8509081a 0x5b432589a70d6d 0x1afc1e1866702d6 0x14c424a8307002a))) (q (q (w 0x10442a5863f0f02 0x1a8435c86bb081a 0x5627d83a70d8a 0x28541f583490d79) (w 0x152c31c87e90bd2 0x5dc34243c386b6 0x116c35f83c3082a 0x13ec00a86c3077e)) (q (w 0x131417386cf0706 0xe9c35d84bf098e 0x1b2c51a84a507aa 0x2304342401585e2) (w 0x101c20684150d86 0x118425b831b07d6 0x1ada1e1c35b09c2 0x63c0ad86670d4a))))) (q (q (q (q (w 0x1b0c342845b0792 0x63e203840d082a 0x97401980a101c9 0x81c2c780b112ce) (w 0xd7c1ac83a50c26 0x118c27084e306ae 0x18442c885a50afe 0xcb4333899b0c1e)) (q (w 0x1ae435d83bf0792 0x7741d386c50d42 0xce27d854f0a96 0xa5432581fd0d6d) (w 0xd64309820706aa 0x118c27084e306be 0x266c30785910b4a 0x153c01986c30666))) (q (q (w 0x1afc4ce818f0a96 0x17a4322863b0786 0x18ac2e385850aee 0x13ec29886330c52) (w 0x12941d386c50d72 0x125417886cb146a 0x11d426c81f109aa 0x14e43668015117e)) (q (w 0x26742b1403387aa 0x25b44e387d90c32 0x1b3400a80330d9e 0x28d41ea86bb0a72) (w 0x134435e401585e2 0x3e413e40338d8e 0xe0c1be82950802 0x7140e582e70d6a)))) (q (q (q (w 0x158c23f84b91356 0x1aec26c81f90d6e 0x39626886c707aa 0x158c0c7c48503d1) (w 0x101c1be83ff096a 0x131c269854b05ce 0x15dc31d80e5097e 0x13ec29886330c56)) (q (w 0x1b1c1ea83a70d76 0x271a072c49509a2 0x1fb2103c96d0fea 0x123c0f281af0ffe) (w 0xffc51b84b113c2 0x131c173838306fa 0x1b1c07284db09aa 0x1b3c17886cb09a2))) (q (q (w 0x28d400a86c1040e 0x1b343db86bb07aa 0x1af426886c712ca 0xdf4277401585e2) (w 0x78440f40e5870a 0x39417384c709b2 0xcc29084650926 0x28d41ea86bb002a)) (q (w 0x81e03681ec802b 0x39212ec1cb0515 0x3040ac42f188ca 0xdf41b84355822a) (w 0xf0e0d981ee86bf 0x1b0a208c2230ab9 0x1484178447f88b6 0x12c60f184d885e3)))))) (q (q (q (q (q (w 0x142650a835b104d 0x1aec24d89f514b9 0x134436384cf0d92 0x296c35e45398d7a) (w 0x23641ce85628a77 0x120c24381ed0046 0x1b1c00a853b05b6 0x136216dc6bd09a2)) (q (w 0x120c26a439d898e 0x1af426886c70ac6 0xb6c3618449002a 0x1adc3c8864a8907) (w 0x7b40f881f903f6 0x1b2c011802909f6 0x1b3c17882fb0cce 0x131417383bf07a2))) (q (q (w 0xb6c3618483098e 0x1b2436385390d9a 0x5435e84cf09a2 0x561d386bb07aa) (w 0x1124082817702a9 0xbc651e864a85b7 0x14b21eac37d12ad 0xfaa241c46709ea)) (q (w 0xe42243c4530f8e 0xa1a26ac3f1104a 0x44c3f645398426 0xcec194453b822e) (w 0xf922bfc4bd0972 0x25a21f0c3e105c6 0x87414443e5854a 0x169600a845c8b23)))) (q (q (q (w 0x149c3fb460f8ac2 0xa9416046138a36 0xebc44b86cc8d4b 0xc5417347918776) (w 0x84c28584f08f8f 0xa2c04a8286904f 0x23060fc84d8912f 0x138a4a2c7f50801)) (q (w 0x69443b49578406 0x25a62458493092a 0x1002433c86709c1 0xada4c5c2e70706) (w 0x1f8415c499b90fa 0x267650783a28fc3 0xbf24d3c091001d 0xe941d08a0f861e))) (q (q (w 0x24c251ec36d146f 0x7244db4a5986d6 0x297624d856694b7 0x92a4c5c8dd1315) (w 0x7e40cb4a61835a 0x1f8612987e094c7 0xada532c0d702ad 0x54a533c29302c6)) (q (w 0xc542484a6981a2 0x19cc06888cc94d7 0x29be08c815494db 0x15742ad833f087d) (w 0x29ce10184e494e3 0x16253ac2030471 0x25f42a740598262 0xe840118a0e8263))))) (q (q (q (q (w 0x8c249497d874a 0x13ec2994a0f8042 0xe84179898a94ef 0x562179c817074a) (w 0x1ee24c5c1150126 0x100a53cc0d5019e 0x24de49b837306fe 0x29ee001800901b9)) (q (w 0x92c12380d5134d 0x216e42d854c8497 0x251253ec37f06e5 0x22ac17184290702) (w 0x13ec1dd85728703 0x15ce08181548853 0x1f1e11087c70a7d 0x12f24a2c2210a81))) (q (q (w 0xaa19dc4b90676 0xbc435e42f985f2 0x29fe20d845285e3 0xe644ac89ab0f8d) (w 0x13bc16a80e50ac6 0x13c44a2851909e2 0x46c14643998a32 0x251603981568f8f)) (q (w 0x4544014a81818a 0x7a4026896e9507 0xd6c47c496f83d6 0x2a1e1a9864c950b) (w 0x45c1454a898dae 0xa2c44b896e9517 0x216e42d8532951b 0x1f42547c22d09e1)))) (q (q (q (w 0x1cc0074a9180e6 0x13ec3e64a9380e2 0x2a460388a908f9b 0x1f4254ac7890a69) (w 0x193a54bc113022e 0xc4417d4a9986a6 0x2a76232848c9537 0x25ea54fc229050d)) (q (w 0xba42494aa182f2 0x2a961bf83709547 0x193436e83530dad 0x2aa61a98730954f) (w 0x2aae0bc8a870db9 0x1a7a54fc221153d 0x20f2556c40d081e 0x2ac631a8aaf86a6))) (q (q (w 0x2ace224817d02ad 0x2ad634e83bb0cc9 0x2ade3a883bb0ce9 0x1a1a55cc2210499) (w 0x135a55dc6dd081e 0x4045344abd898a 0x2afe1df845c94d3 0x1cc03780710c69)) (q (w 0x101446e832a9583 0x2b0e03981588657 0x2b1e2278ac581ae 0x2a52554caa90eb5) (w 0x103447c4ac989f6 0x2b3608d828a9597 0x1982567c3530cad 0x2b4e3998ad186a6))))))) (q (q (q (q (q (q (w 0x2ab4349841b0ea5 0x2b561a98726955b 0x2842457c8af0e61 0x165c30445e38bc6) (w 0x44c060814e8c13 0x4dc1a0806295af 0x72c2bf4ad98266 0x2b760e584bc95b7)) (q (w 0x2572241c5210905 0x27411a495d89f2 0x1c941a9865495bf 0x210e556884295c3) (w 0x119a571c3530e5d 0x13d427981cb0a42 0x342c88097112e 0x16461fb8aa488cf))) (q (q (w 0x2b9627884f50a46 0x2b9e50781af03d9 0x2ba600f802503d9 0x43c2014aeb934e) (w 0xa7415f4aed864e 0x25fe262897e95df 0x156a578c49b09ad 0x14442ac4af3898a)) (q (w 0x2bd608884008ab3 0xdd44cc800505f9 0x2bde155855c9333 0xbca57cc3c106bd) (w 0xecc44e42f38896 0x131c24e82e6913b 0x1b9c1d9866895f7 0x1b341d9866695fb)))) (q (q (q (w 0x2c06224845c95ff 0x2c0e1d683b30ced 0x2c0c33f83af0eb9 0x1ce41dd8672960b) (w 0x45408c800e960f 0x2c1458387429613 0x2c2e569875c960b 0x2c3633883af0e49)) (q (w 0x1ee2587c227048d 0xebc33d4b119072 0xebc3ad4b138eb2 0x13c0f44b158cfa) (w 0xf4422e404f83da 0x2c662688768962f 0x15840ac81e70519 0x2c6e06782170492))) (q (q (w 0xa2258ec071107d 0x2c860898b1f8422 0xa2414581c9134d 0x176e2d185da9647) (w 0x1eb2592c1cb11e9 0x10d458b4427884e 0x2ca605580f6964f 0x2740ff84f90469)) (q (w 0x2cae28a82e6813b 0x2cb606080c50fd9 0xf7a597c18108b5 0x11aa598c2e105ca) (w 0xb54518446b85ae 0xe6e1cd83d49463 0x1e6a1eac0d914f1 0x61c1f2479b889e))))) (q (q (q (q (w 0xf962948612830f 0x2cb2309cb03160d 0x147c4974a79818e 0xd562268354925f) (w 0x262a47fc44d11fd 0x314550498b889a 0x2a0e2268a829543 0x2be252cc52314b1)) (q (w 0x11cc2804af985aa 0x28fe0b38a3e8a03 0x24e21f3c52b07cd 0xf3402a493985ba) (w 0x12e402b832880ab 0x14944b04b03896e 0x209e28c882692c3 0x277210ec21d08cd))) (q (q (w 0xb8449c44678a52 0x27760b68a529273 0x27624c1c01f1305 0xa644284a538356) (w 0x285427d8630960f 0x234e22488d28c63 0xa94054810115b1 0x101c20040a98012)) (q (w 0x119448482fa95b3 0x257a17dc7850a42 0xa9c15f49098006 0xd4c331495f84be) (w 0xd4c3474b2d8e6a 0x13c0e84b338c92 0xb842654b3583d2 0x2cde067820c8997)))) (q (q (q (w 0xe8a59cc3530cb5 0x132c2514b3b85fa 0x132e0808a188947 0x86e067821b0499) (w 0x25ba59ec1610d11 0xd4c3994b3f80a6 0x33c4968a189683 0x7ac029814e925b)) (q (w 0x31c0a94b4380e2 0x241e0ba8906968b 0x2d1e12581ab001d 0x2d2606780d5001d) (w 0x1e625a5c2310a7d 0x14a4530479980de 0x2d3614b85ba94c3 0x1ce254dca9b0925))) (q (q (w 0x2d3e3ad87471422 0x2d463a084fb0e89 0x29c04d837d01e5 0x1e263c48536814f) (w 0x13825a9c08f0511 0x14ac4da4b5586b6 0x2d6621a83be96af 0x2d6e34d84150e9d)) (q (w 0x2a3257fcaff0d7d 0x14942794b5d8396 0x2d860fd81ea96bf 0xa125b1c20b0519) (w 0x9225b2c29f0416 0x273610c89cd004a 0xe9440b830f1179 0xecc50848bd8742)))))) (q (q (q (q (q (w 0x22c617488b096cf 0x136a5b2c10d16c9 0x34c3f144a38946 0x14a40d682468fc7) (w 0x1efe3df85ba96d3 0x25761f6895d0a9d 0x1ed622987b50b75 0x21da5b5c11d12dd)) (q (w 0x21de12b83b30176 0xa225b6c2030475 0x5dc22e4b6f8542 0x2dce2b08ae696e3) (w 0x2dd637184cd0dc1 0x206a5bbc08d0655 0x18025bcc26d054e 0x2dee0068717099a))) (q (q (w 0x156a5bec29d050d 0x7140f44b7f853a 0x5843234b81834a 0x7440f54b8382ca) (w 0x2e1e0018021170b 0xa9c1604b898366 0x237445e84009717 0x54a45ec44b06d6)) (q (w 0x2ec3f048dd803e 0x9ec02281c6971b 0x6dc0d14b8f84f2 0x12fc40f41a388e6) (w 0xe161c28516836f 0x130a28bc35b14e5 0x168e0e385a30c2a 0x1a4421a870707a1)))) (q (q (q (w 0xb5449846158792 0x8645af4a7385ae 0x2e460378b6096bf 0x5525c9c17d0f65) (w 0x17225cac4490306 0x96c4cb45c9882e 0x2e6608187b8972f 0x2e640aa4b9b9502)) (q (w 0x106420b85d09733 0x2e7e19384bc973b 0xb6a2e4c4190b91 0x6840d44ba180de) (w 0x80c53a8013171e 0x2e8e2d987db16da 0x1ee25d2c0130351 0x4044014ba78212))) (q (q (w 0x1d045a889569007 0x1f0e3e182b292af 0x6a25d4c06f02a9 0x7340f54bab8b2e) (w 0x20fa5d7c88b175b 0x283c54d483f80d2 0x2ec620d8690941f 0x9e25d9c10310c1)) (q (w 0x44c3dc4bb5908e 0x2ee6232883a976f 0x23ba5ddc4cf0e49 0x20ac26d4bbd8936) (w 0x2f06266873c977f 0x171c26d81f10f3d 0x13e457d854d0c86 0x119425f84f111f6))))) (q (q (q (q (w 0xe6257dc295103e 0x2f0e23283998a16 0x7a40f580210365 0x2f162d88a748043) (w 0x15b42cd85a11745 0x12fc4a44ba3808a 0x6360c68b16978f 0x53a5e4cbbb0e7d)) (q (w 0x214457d815b03ce 0x14049840d1536 0x13e41b880970e72 0x23ec27b84490e6e) (w 0x11944a389d309e2 0xa54383883b0a42 0x2f2e4f0854295f7 0x20ec26884651056))) (q (q (w 0x93c3f885190e4a 0x2bee378870715f6 0x9e404180131745 0x16cc5b68a7504f6) (w 0x80c15a85bf0fb6 0x1ce420689549747 0x259422684490e6e 0x1aa43828ba30fe2)) (q (w 0x11d437882950d7e 0x6a43048498979b 0x6d418580130c13 0x14cc29a8b6d14ea) (w 0x170431585ab0f3e 0x7142308886836b 0x18ec13c89570a9a 0x21ac0da85b50c36)))) (q (q (q (w 0xa542a3856310de 0x6d623a87410406 0x6942db85ad14e9 0x7ec0e281ed04f2) (w 0x5bc32a8b9100de 0xa540da84490e72 0x2bc20dac7410406 0x150c0fd89e3098e)) (q (w 0x1ce40b7882b0caa 0x146c4b286730892 0x6d412787f104a6 0x1d0441d8475179a) (w 0x1afc383873f15f6 0x1a42315cbbb0de2 0x5a40b186731006 0x1cc03886550f72))) (q (q (w 0x1ee2401c15b00de 0x4040a7482b80a6 0x23ec1b8486b8182 0x18ac36c495789ee) (w 0x7ac574882a8c57 0x2f0439f482b811e 0x19cc5cd869095e3 0x554047816902c6)) (q (w 0x2bee401815b02ae 0x2e6e26784d11745 0x1cdc20689551075 0x251c41d4955852a) (w 0x18ec411895c9747 0x2f360fc88ce92bb 0x7b40e281a51039 0x133c39f481d83d6))))))))) (q (q (q (q (q (q (q (q (w 0x2f460ad8bcc979f 0x18aa5e9c1870d21 0x9b42a04bd583f2 0x105439b4bd78a16) (w 0x5fc570873897b3 0x18ac4678bdb8306 0x1bc32a462b97aa 0x2f76129823a97ab)) (q (w 0x1fc25efc1fb0ca9 0x127426d4be18a32 0x7140db873e893b 0x2f8e2268ba2836f) (w 0x9e450081b70aa1 0x16fc2e085b30c76 0x255441d87f1056a 0x1cdc20686f1052a))) (q (q (w 0x11245d141b797c6 0x6de0ff81b70e72 0x3b4081801b0f71 0x8840588225029e) (w 0x7ec435881d03da 0x1a44339865500de 0x1afc0b3816d02de 0x56c378829503fe)) (q (w 0x207636c862b036e 0x55c32a81fb1055 0x11244018afb02aa 0x6dc0ad881d0e72) (w 0x6de378862b0db2 0x2ef43f881b51735 0x1c9441d84cf0e7e 0x6dc3a082270442)))) (q (q (q (w 0x18ac35f86a90e0a 0x6d636c86f1052a 0xb020c5c1f70315 0x206a0dbc2230442) (w 0x6d20fbc2230442 0x6d431581b717b6 0x6de2628bc8836b 0x1362315c31909b5)) (q (w 0x6c436481d8aae 0x8a411780f101da 0x25561558a1e9057 0x1412500c40f145d) (w 0x25fc39f450586f6 0x287e3a28725099e 0x8d257bc51115ed 0x278c2a14afb8156))) (q (q (w 0x287e0da8a1e9737 0x1eea5c0cb8104f1 0x1eee0a981550182 0x2e664358a811731) (w 0x1eec03881010f71 0x1eee0b88a811732 0x80c5c0cb8114e9 0x2e4c53d81209733)) (q (w 0x6043cc8155011e 0x1d1438387d9084a 0x2e8e0378a1f036a 0x144439f892b1781) (w 0xe9c58284a10f56 0xae42e285fb08a6 0x1c1c4ca840703e2 0x19cc21b873902da))))) (q (q (q (q (w 0x2f143164bc18f76 0x2f1622984cd0bfe 0x2f14582892b1711 0x158c39f8b35034a) (w 0x210426c8553098a 0x5b43838995080e 0x94c5e084370e72 0x287c35f87bb0ce6)) (q (w 0x1b640da87450de2 0x1ce40fd8ae09713 0x69c24b81c295c3 0xbe2c78569005e) (w 0xbc2cf84cd038d 0x286c39e87430fe2 0x80402081d5128e 0x9f413d81270e82))) (q (q (w 0x170c2d985871146 0x58c53385bf0b82 0x10945d188d70caa 0x1cec38281f115c2) (w 0x6d43a286bf0d52 0x1a441498a1f080e 0xbe37886d91712 0x136c5c384850365)) (q (w 0x13642b184c5166a 0xbe01781b50e8a 0x69e2df85b31145 0x70e39c835317bd) (w 0x70c26c84c5179d 0x70e39281b50e8a 0x246a017c02f0892 0x7e4017420184d6)))) (q (q (q (w 0x15a6116855c892f 0x125c0da881d0e89 0x6945e2458f943e 0x2af42b1873f166a) (w 0x1e0429b84950db2 0x229458284530bf2 0xa9c161815b02f6 0x6d43a286bf0e72)) (q (w 0x101c24b8743005e 0x60c161459f943e 0xbc24b859f0b1e 0x115415382c2892f) (w 0x125c50f81f90386 0x2de401781b50e8a 0xbe01781b50e8a 0x2ef427c8bc70a99))) (q (q (w 0x131c4a441b58e7a 0x210419f82e68387 0x1e2c5b6445589b2 0x163e206854e892f) (w 0x108c2cfc8c308b9 0x10d42cf44238f5a 0x141427346a988b6 0x1894231850589c6)) (q (w 0xe0c22a46078c0e 0x13d404b8ae488ab 0x22962ca802e8c4b 0x235e0f881c514a9) (w 0x19cc0ad88031459 0x6b455c8a609007 0x31c292891b9076 0x1b6414a89dd0ce6)))))) (q (q (q (q (q (w 0x1ce4206802f0e72 0x1d0c452844d0e6e 0x200c42848a58e8a 0x1b6414a873913ba) (w 0x5b450b4803805e 0x1d0c39c8673160a 0x200c3dd8bb0943f 0x158448d47bb8e72)) (q (w 0x287c01780c70f76 0xa54452874116a2 0x1eee3a186d90e8a 0x2a6a401c8d703d9) (w 0x298441d48a588ca 0x20ea46bc02f018e 0x19ca48dc02f12e6 0x1eec127825b11ae))) (q (q (w 0x7ec26c47bb8e86 0x249e28f892691af 0x20ea50fc103168d 0x18ec0da8ab988ea) (w 0x7c415b82630b82 0x1eec36c8745052a 0x2ae45df41b5805e 0x2baa0dac7bb036a)) (q (w 0x6b45308247009e 0x6d60da86f09573 0x1bc4358a1f029d 0x19cc32a8269018e) (w 0x59c0b6816f0d22 0x1eec28f81b502b6 0x1ce4378802f0e0e 0x131457084d8836b)))) (q (q (q (w 0x8a42ad47bb9792 0x1eec0da4a1f845a 0x1eee06187b8836b 0x91a570c1f1140d) (w 0x6d2572c2230452 0x1f620dac91b0892 0x64c22d491b9272 0x2bae2248b928327)) (q (w 0x1a7a5a3c1630d21 0x1cca5c3c69b09f6 0xad25c4c773099e 0x133c3984b9384aa) (w 0x133c37c4ba38ee2 0xeb45a04bb18dde 0xad42a485349683 0xd6c27245498c52))) (q (q (w 0x1804266862e977f 0x26f60e489bc9783 0x114a3cbc5610f2d 0x1a45b04b419682) (w 0xb241668396978b 0x9440fa82b8978f 0x1c0c2678716979f 0x2f7e14c868e97b7)) (q (w 0x1dd25f1c09706bd 0x1344267876f08ca 0x2f9e0e589b697cb 0x19825f4c3ad08a5) (w 0x2d065a08453075a 0x2fae599841b1659 0xc6401d4b419682 0x1cc41a9865e8633))))) (q (q (q (q (w 0x2fbe267877297db 0x2b525f8c2271779 0xf7a56ac453081a 0x150429f8383062a) (w 0x21ec521866697e7 0x21ec45b866a9487 0x2fd6267867a916f 0x10343c44bf78ce2)) (q (w 0x2fe6267862e8f13 0x1584288826f0a81 0xb9c264855e97f7 0x9841244bfd932a) (w 0xeb43c14bff8ac2 0x15c25a83629803 0x300e19384ba86c7 0x3016331840d0cad))) (q (q (w 0x26ca4cfc29f133d 0x1a3a4d9c3ad04aa 0x14c2603c72701f6 0x247a604c47308de) (w 0x126c2a1491f881a 0xb5c168848a9817 0x247648e85e6981b 0x3b25d3c10d174d)) (q (w 0xaac09b4c0f8156 0x11845514c118156 0x304e22687269547 0x283a60ac0c51079) (w 0x5bc3244a0f8ac2 0x89c2ad4c1782ce 0x9bc28585409833 0x9541d685369837)))) (q (q (q (w 0xe0c1c580ee983b 0x314035814e983f 0x1af412a87329843 0x30961d68a3e9847) (w 0x3c2613c1031205 0x1a3a056c3d3015a 0xd6c2734c2982ce 0x3fc2b64c2b8406)) (q (w 0x30b6264894881ff 0x29d207ec0fd01fd 0x9407740ff834a 0x88c11884f0985f) (w 0x6444d64c318ac2 0x26b65f9855c8323 0x30ce33883bb0e65 0x191a61ac3bb0dcd))) (q (q (w 0x30cc1a986610776 0x5ac32a4c3788a6 0x5ac3244c398ce6 0x1cd25c1cb830cca) (w 0xeec3bd4c3b881a 0x30d43344c3d8d02 0x30fe20d869c986b 0x3106347841b0e69)) (q (w 0x310e229840d1659 0x311661b840d1879 0x310a61fcc3f0ef5 0xebc33c4c45988a) (w 0x1d0c5a8854e988f 0xe045114c498e8a 0x4442168af50512 0x1d4c55b8ad48703))))))) (q (q (q (q (q (q (w 0x288e61b8c45180a 0x83255bcabb0db5 0x89407840c38186 0x13ec1d68a28841b) (w 0x1dac34b865b0e7a 0x2c4c39f4a298ede 0x29be0338a6e9577 0x6c600781b10495)) (q (w 0x286256ac1191179 0x259c3a84af5822a 0x2c4e081815292cf 0x2cba0d1c1990345) (w 0x5c44354b2f8892 0x2ece0b98bb290d7 0x2b52537c44d14dd 0x2445a94ad58a46))) (q (q (w 0x22f629188bc96a7 0x25d258dc1131635 0x6140c6497588e2 0xbce29382f2831b) (w 0x27321c0c2a30701 0x60c46949cd8a4a 0x1e66224879891a7 0x2a24fec51913f9)) (q (w 0x14a455c40a982ea 0x24460b389109573 0x27225f5cbeb08a5 0xcac1b9837f05ca) (w 0x260c011899c86e7 0x260e07d84128047 0x26762ae89c71655 0x12b24e4c4d10e51)))) (q (q (q (w 0x13ba256c8230c36 0x24b40d84b2b85aa 0x2ecc3e941b18a52 0x11744a083e2925b) (w 0x2bf657e86d89283 0x30de34b80fb0e95 0x3a4e4c9c90ead 0xeb436e4c4b842e)) (q (w 0x42d346d98db2 0x1cf41d986788003 0x6b441b8ab88b4f 0x313612f881a9573) (w 0x313e3ba84cd0edd 0x31463b884cd0ed5 0x1362629c29b1899 0x18ec52544a38946))) (q (q (w 0x17dc36b868f1882 0x31565148beb09a2 0x315462bc4d10e69 0x28a625f89c91452) (w 0x1d743bd8c3f13a9 0x27540bf8a2893ab 0x2e1a4eac15b097e 0x28a62a8854d0836)) (q (w 0xaec14789d509b1 0xa946268c53160a 0xea15dcc4d12e6 0x5ec15d462b8c56) (w 0x275662b876e8577 0x16545e681830575 0x2e1e20684528577 0x30fe34b84cd0d31))))) (q (q (q (q (w 0x31363a584cd0e99 0xb7e16882df07cd 0x1a521f3c40d0e95 0x71413e4ab5956a) (w 0x10545a64c5383d6 0x99613282c4969b 0x315626684cf0e59 0x315462bcb190e5d)) (q (w 0xaee3d782ba98ab 0x1b9a62cc43708b5 0x7e44af46d98db2 0x85c3f1495f8576) (w 0xb7416a82de8fc7 0x316e02b81ea85bf 0x203a62ec0691759 0x5ac327480f81a6))) (q (q (w 0x33c58d824498bf 0x5bc5604b1b842e 0x5b44664c619522 0x1b440b6866898c7) (w 0x31c630815698cb 0x3345884c6782b6 0x23f603788fc9623 0x26be20689af0b1d)) (q (w 0x65a634c40f0bc5 0x312c1444c6b80de 0x1eee06687ba9897 0x31b608981050c2d) (w 0x100c1ab84071245 0x317c3354923880a 0x56c5a2886118bf 0x31c65a288cc98df)))) (q (q (q (w 0x1a2406381610cd5 0x1340ad810302ae 0x31d629583a098e7 0x31de1d383ad036a) (w 0xf5608a83d51071 0x1eee04787bb1199 0x20e608180c70cc9 0x233263cc1cd173d)) (q (w 0x6140994b119622 0x72c10b828c98f7 0xb7e16f800e98fb 0x312a638c16d18e1) (w 0x21b40764c7f8546 0x319c631486d81e2 0x15dc6294c638fa2 0x319e01c807698a7))) (q (q (w 0x189a3cdc0710f35 0x65a640c113022e 0x20544008b91018e 0x103c61f41978392) (w 0x257c22881969907 0x32160b88b44832f 0x65e0cb81c916c9 0x2cea5b2c2ed0e61)) (q (w 0xdd61ba82e306fa 0x2cee37b84cd0df1 0xd2439784cd0e59 0x1fa42f48a1507d6) (w 0x13361ad84530bea 0x321e3a584d10e4d 0x3a251c1e10945 0x31f40e584bd05a6)))))) (q (q (q (q (q (w 0x138423e87689913 0x1fa432284ad142a 0xd6c22985f50bee 0x313c628840d09f6) (w 0xeb457844ad95e2 0x2c6a256c4ad1917 0x312c14782b5049e 0x17fc2e38bc1001a)) (q (w 0x322459d8c8308a6 0x2c6e4af819708d2 0x12b458d8b7b18fd 0x322c0cb84691912) (w 0x2c6e0cb84691912 0x2b225bdc1d90569 0x2b266278c51081a 0x2c6e2ca87af1635))) (q (q (w 0x65c2348c891899 0x1daa0cbc5951636 0x2c6e508839516ca 0x204a1bac375146d) (w 0x17d43f48b1b0162 0x2c6e0da83ad1886 0x1df63be84d11865 0x223c5e2879b1635)) (q (w 0x257c2348c55039a 0x2384173479b832e 0x1e6e2ca879a91c3 0x13ec58dc295135d) (w 0x1f3a621c76f16cb 0x1f443ea860316ca 0x31fe23c853096cb 0x17e43f48781142a)))) (q (q (q (w 0x13ec20684530bea 0xeb437086e50dd2 0x22bc58d86ee9907 0xeb458dc4d10e6a) (w 0x65c4af81b51906 0x323462186f6991b 0x257c0da8c83075a 0x13443984197832e)) (q (w 0x65e0cb8c438ed6 0x12dc4bf83390651 0x1e6c62a8197098a 0x2c6c3b7419788d2) (w 0x65e3d781968653 0x1bba19cc25b118d 0x65a3b7c6f709a2 0x312a0cbcc870b2a))) (q (q (w 0x257c59d479b9472 0x322419389369473 0x28e45ab8b1b98fa 0x2d8a51cc469032e) (w 0x15e004893700ae 0xa3412784a30489 0x314410b8093142e 0xa3c51c84011782)) (q (w 0x85e0cb88ab0f36 0x101c4d884fb18a1 0x22ac3cd828f042e 0x65c02b8c4f032e) (w 0x15e0cb84691636 0x85e62887b5189d 0x215a02bc7af00ad 0x7245b144a389f6))))) (q (q (q (q (w 0x203e295880e90af 0x2bc4407885705bd 0xeb41d3819708a2 0x72c5cf405780ae) (w 0x65c23480571912 0x20240f8881c80af 0x1e6a42bc28f080e 0x65c02b88ab0542)) (q (w 0x12fc2038a2a80af 0x1b5a3cdc4b70806 0xe4249bc6e109a2 0x170c3f4878118fe) (w 0x6140784a2b8b7e 0x7c40f988410ca6 0x2e742b88a2b13d6 0x2340da82e705fe))) (q (q (w 0x20f41b6809306ce 0x1c0462086a70ce2 0x28ae1ab84d10e56 0x18342318867037d) (w 0xb9c17f85c90c0a 0x1c443b0860106ce 0x1ed427d83571456 0x96c56c8937052a)) (q (w 0x1ed450b824f04b2 0x1e6c1938937052a 0x26ac25288ab09f6 0x1dbc62a84691886) (w 0x26449241bf93aa 0x65c02b81be8133 0x1ebc0da41bf92be 0x257c0df8367875a)))) (q (q (q (w 0x89c20841bf80ae 0xc3c18980f28823 0x6fc4bf8c548b93 0x204c5bb8bc08c1b) (w 0x2cd41208243046a 0x7c412784d90aa6 0x215c1498989056a 0x158c59d8b75187e)) (q (w 0x114c2ff85c7085a 0x12c40ac4241880e 0x13144478c791692 0x6d41d6860d0482) (w 0x6fc45585630a56 0x65c4af846900ae 0xa6461f40578b2a 0x2ab410b8c4f1676))) (q (q (w 0x65e02b895f021a 0x31320dfc4ad1899 0xb7c3f1824f1592 0x65e2288197037e) (w 0x19f455a87c50cd5 0xe840668675187a 0x25bc0f88c8b0a56 0x2c0048053021a)) (q (w 0xe9c02b845112be 0x31d2066c1970776 0x15c06681bf0f76 0x65c1dd83ad074e) (w 0x313c3e28c3e819b 0x7c459d8c4d18a2 0x134029810d03d6 0x33404b83771622)))))))) (q (q (q (q (q (q (q (w 0x257c0cb83ad0776 0x133462840cd80ae 0x6d46438c4f081a 0xd9c3d780cd12be) (w 0x1f2a066c0cd12be 0x47c5e0410d96ca 0x106c3444197823a 0x28fc61f41bf8dfe)) (q (w 0x25bc0f88c4f1676 0x2c0048053021e 0x13ec4188a26821f 0x313c5ba8b3b187e) (w 0x43c5e0810b18a2 0x4645e0410b832e 0xe9c1d681b5101e 0x257c06681970216))) (q (q (w 0xd6c56540cd80ae 0x180c3e787b90217 0x28a43a9410f8f96 0xc6c25f828f07de) (w 0x72c25e84b9112e 0x17d42fb85e90c76 0x43c0848aad08a6 0x426234888501f2)) (q (w 0x1ebc08483ad176d 0x15c23480cd110a 0x106c1d687b48213 0x1f3c3e887b90532) (w 0x47430b82df0c06 0x257c44281090222 0x334234805708a2 0x11a444280568213)))) (q (q (q (w 0x42c37f410f819a 0x74c0ce410b8df6 0xad413d827d04b2 0x11cc2ff85c70aee) (w 0x10344d784530f6a 0x42c19489f3052a 0x6d403f80f91906 0x43c0868237190e)) (q (w 0x1fe02b895f0212 0x23c03f852b146d 0x424087810d012e 0xb7a03fc05712be) (w 0x6d43dd8c77012e 0x43c03f83ad0776 0x42402b845112be 0x1804268883c80ff))) (q (q (w 0x42e14b87b48213 0x43634b84d10d1d 0x11a444281150211 0x1fe02b80cd00fe) (w 0x13640f08a1f0489 0xb4c0078095011e 0x13144478885096e 0x1fc234805718aa)) (q (w 0xe3408c83d480af 0x25404b84f680ff 0x15e2ca8056812b 0x3360b7816d0c8d) (w 0x56c63780c710c2 0x43c63887d0821f 0x43e0ad8a1902a6 0x55c0b3816d1071))))) (q (q (q (q (w 0x65e0ad804d18e6 0x15a0cec1670c2d 0x193a087c95f021e 0x85e60b868902ca) (w 0x23c080815700de 0x43c0ad819718c6 0x1cca02bc05712be 0x15c087c76d09a2)) (q (w 0x90643e8a66832f 0xa32011c0050045 0xb441cf42438392 0x34c51e425985aa) (w 0x213c2a640d38a56 0xca642388a285bf 0x25ea1b3c1630c8d 0x32447e437781ae))) (q (q (w 0xe861d98670873f 0xf560af81690c91 0x21421b3c3670cc9 0x1da256c29909f6) (w 0x5a431a44b180ca 0x183624d89e0899b 0x13ca324c17d08b1 0x8ac07a44838906)) (q (w 0x1314581479b81de 0xd9e1ea83668f5f 0xf56334815f0d0d 0x20f23ddc8b70d6d) (w 0x133c37147c597f2 0x133c39a47e38dae 0xa544ee480f8eea 0x211e596875e9073)))) (q (q (q (w 0x194a427cacf0e8d 0x215e39486ef02de 0x218632b816f0de5 0x193a433c16f0cb9) (w 0x133c3ac48b783f6 0x1be40b6867a924b 0x262612b896892f7 0x10f24d7c523131d)) (q (w 0x1d6221ec2e105c6 0x142c495486790ce 0x19dc0b4865893e7 0x133c39340cd819a) (w 0x13443a54a198e9a 0xa940c5864a944f 0x28a619f88be8317 0x245a515c1fd119d))) (q (q (w 0x315248bc17300de 0x24943944a378f6e 0x25ee4bd87589473 0x127251ec1fb03d9) (w 0x113c51b449d83f6 0x175617085d4947f 0x195a55ac1fb140d 0x317c37a4ac982c6)) (q (w 0x131450f4acb819a 0x2c461e287d895b3 0xae258dcc290ddd 0x2f7c39a4b3b9486) (w 0x2d8e1e4845c96af 0xa221cfc44f073d 0x6bc1034b658426 0x2136227884c840f)))))) (q (q (q (q (q (w 0x2a325bac4470f6d 0x2dde15a81f1051e 0x2e7e1bf83831225 0x1b741a98ab50c99) (w 0x30a60c0845c97bf 0x1ca25bbcb770571 0x16743084b1b9636 0x1846135881a8b3b)) (q (w 0x30fe0a98c6b02b1 0x2662460c4c51181 0x26664d78913173e 0x18da457c8af0e65) (w 0x217a441cb4d1106 0x2984126824f03fe 0x22e44cc485f835a 0x2cae16b8b2a9333))) (q (q (w 0x1464250850b0a79 0x2cac21987d91186 0x1b825a6c5190a0e 0x2f5a5cfc697052e) (w 0x1f245174bd78a32 0x2bbe1368aee9897 0x4d2011c01f0045 0x11246144c4d80ba)) (q (w 0x2d8e2238b62989f 0x34a628c45508b9 0x2c3c5de40d38896 0x21c2e54c5f84c6) (w 0x404301408786f2 0x309c550837982a6 0x1ac03386028b97 0x4be0978076984f)))) (q (q (q (w 0x1a6c0b785cb0cbd 0x56c0b6867d02ce 0x319e633899498c7 0x3040628bb30c05) (w 0x19f434d865f18c6 0x318e0b6816702de 0x180a635cbb317d9 0x175a637c0c50182)) (q (w 0x197c63186fb02b6 0x31ac637867d02d6 0x7f403a81908baf 0x31bc03381550092) (w 0x5840b2867d0cbe 0x1bec0ad85d70d36 0x172c5f6407598c6 0x59447e865e8b97))) (q (q (w 0x1d40ad85cb0d36 0x40461381568b97 0x58432f869b02a6 0x1d42e5867d02d6) (w 0x116c3ad407582b6 0x116a2e5c15b00ea 0x45c52645d788aa 0x2c9e593845a949b)) (q (w 0xf5c0b1890d0cbd 0x1c6c21b87d90d36 0x2f4437d80750eb6 0x318e5758430984f) (w 0x1d6c38d81630d36 0x197c5e886fb00ea 0x1340d888be98d7 0x1b2c5a280c702ae))))) (q (q (q (q (w 0xcfc3d9824f04aa 0x11741ec877707a2 0x1c6c03a875b02b6 0x14da0d8cbd10df6) (w 0xacc2e18781126a 0x6c426c81f1126b 0xf4414c8777067e 0x117434d83a707b2)) (q (w 0x309c3bc8c6b031a 0x1d43ad815b0e36 0x2cfa0c6cbd10df6 0x6342e541b18012) (w 0x2cbc22a8b70831b 0x1d43ad871b03e2 0x57c34d81690cbe 0x2f4437d818d0cfa))) (q (q (w 0xa5443e879e867f 0x7bc0e28c590ef2 0x180c365802504a6 0x23c5a486e501f2) (w 0x1bc3cc8ba11752 0x1a6c0ad871b067e 0x19f40b4865f02be 0x1d6c5e886fb031a)) (q (w 0x10c418b878700ea 0x197c0af869b1852 0x1bec0c6867d02d2 0x56c03a875b17a2) (w 0x40c09a418d8e36 0x63422d433f80ba 0x1d60ad80750eb6 0x1bca0c6c82d0575)))) (q (q (q (w 0x14a424942bb9422 0x474049832a8863 0x13ec3f588c68b97 0x208c1f5478796ce) (w 0x6b421847eb8bc2 0x35c06887d08863 0x21f62f28a14905b 0x145a59fc2290ab9)) (q (w 0x147c48a43298652 0x282e28d8a0a922b 0x3032306c51b0c19 0x120a613c51b0936) (w 0x120e27a84f30b9a 0x30a633580bb0d6d 0x7760ee81d704f9 0x1523ddca430f75))) (q (q (w 0x10cc4e34055884a 0x10dc0bb845898b3 0x31ae3c9871688b3 0x115c2a988a70fb1) (w 0x246e212891a8aa7 0x126c494cc0d1251 0x3431a4c718a36 0x1fd42ae4c738016)) (q (w 0x1b7431e869498eb 0x2a7c2a04c778dea 0x2dde0e58b7698fb 0x7ba63fcc230ddd) (w 0x71a641c461141e 0x15fa0e3c3230bb6 0x88c27945db910a 0x3122644c5610462))))))) (q (q (q (q (q (q (w 0x122429f87f10f86 0x1bc423481ad0902 0x12fc18d89508f87 0x10543e184b9097a) (w 0xa84146874501f2 0xa3c54f88f50446 0x9d43fd81f10396 0x1fee0b18bd48f87)) (q (w 0x1cc3dc811314ad 0x72c3e181ef1196 0x7e414d8a8c8f87 0x14945f049518396) (w 0xc2c102836097ab 0x138c270841d083e 0x1f0c6248a170a66 0x1c1439d874116a2))) (q (q (w 0x16fc32287450e86 0x170c3c085c10c76 0x2ee40f8828f0566 0xa7c150869102c6) (w 0x1bc423081cb050e 0x8160fd865503f2 0xa6c14f8b470de1 0x1ce4100867286c3)) (q (w 0x58c0b2815d0de2 0x1b401a807a883f 0x1ee45d38b1e8f87 0x56c0fd89bd0f86) (w 0x2c7446d800e8f73 0x1ee434881670e72 0x1f0c38389a30de2 0x5523dcc15b03f6)))) (q (q (q (w 0x1ce45b084490502 0x1fee0ad81670ff6 0x1bc43fd829f0d21 0xba3dcc7b90536) (w 0x56c3dc81b504ca 0x2e84348426583f6 0x1ee60b6815f0e72 0x1ee4378829b1345)) (q (w 0x996132867302b6 0x56c1328bcd0369 0x30e45e986f084cb 0x195439c816f02ca) (w 0x185422d47b984ca 0x117409187b902b6 0x1ee422487b902b6 0xd8410087b88c2b))) (q (q (w 0x55c00c87ef005e 0x58c3788449018a 0x19540ad86150d22 0xb6a30ac7b904ca) (w 0xb6e224810511ba 0x1124133c26712bd 0x1bc43dc82db005e 0x574348815b02d2)) (q (w 0x99432a86150ce6 0x5743788691054a 0x195430a867302d2 0x63433942db84ca) (w 0xa94153869102ba 0x99c3dc82650caa 0x2a406e418d82b6 0x107c3488ba702a6))))) (q (q (q (q (w 0x19540ad82c104d6 0x63401782db04ca 0x19540c6802f06c2 0x2a63dc844904ca) (w 0x19cc3488449164d 0x2a4378816902c6 0x56c13286550f72 0x17ec5c340a98e0e)) (q (w 0x9961148b4a831b 0x23ec04b83fb06e1 0x84c618828909ee 0x1f641eb890c84cf) (w 0x23d42ad41938326 0x72c44742db8542 0x6f60de897686c3 0xd8601783611791))) (q (q (w 0x7841428117176d 0x23bc132822109b6 0x21bc246848b0052 0xa63a1849b08ea) (w 0xbc014822d1795 0x126c23a886f0e0e 0x1fc442d40298e86 0x134c546828f0536)) (q (w 0x14bc383802f092a 0x44456d43d7897e 0xa6412e8691110a 0x170431d854d051e) (w 0x7e437887f10572 0x12fc29780a903e2 0x44601781cb0972 0x12e408883d709b5)))) (q (q (q (w 0x1d145e4802f0396 0x6260c48b268223 0xd840148b510221 0x4460e58af08053) (w 0x812014c0291075 0x1bc43f882b90af2 0x1afc05481f103f2 0x2f621b0c02f08c2)) (q (w 0x1a44523885116d6 0xa7c11186f10fe2 0xd84546828f0536 0x2a4383874516a2) (w 0x23d45de87430e82 0x11ac0e58469153e 0xb6a1b0c02f0052 0x11ac0e58361098a))) (q (q (w 0x2a52014c02f0052 0x164424142db84ae 0x87610e821316ca 0xa428781b70ab5) (w 0xdc20dbc02f0542 0xd861bf83f7012e 0x1ce21ebc29b005d 0x19cc1d383d914fe)) (q (w 0x1fc41298bd50a82 0x1d1401486bf0152 0x1cda1fbc6f1036e 0x13cc1fe835707e2) (w 0x3e418d80290ac6 0x81218dc02f148e 0x17ec1fb831b0a32 0x12e42df85c50bd2)))))) (q (q (q (q (q (w 0x88c15b8a9f1032 0x2a401081f109a6 0x1bc414780290d7e 0x2eec39f81cb07ae) (w 0xc6e017829f0d22 0xc6c4a384651861 0x8c45dd873f0052 0xf5e4468a7e8637)) (q (w 0x84c14381cb1791 0xc6e01780290636 0x99c01484651791 0xbc01489470a42) (w 0x30c4132820487f7 0x84c18d86bf0ac2 0xfdc0148bbb0e7e 0xa3c15b85c50bf6))) (q (q (w 0x8c405486f103e2 0x8a4017829f0d22 0x814443441f83f2 0x46c39b84150aa2) (w 0x291c20f85630a32 0x17ec39f83f70396 0x17042e28bbb0c76 0x8c411482b70d22)) (q (w 0x1afc054828f053e 0x84c0f881b70e8a 0x7e43788029005e 0x6dc0888286836f) (w 0xbc014821307f6 0xa418d84da8053 0xbe089896e8053 0x1b0c3fb841b0f69)))) (q (q (q (w 0x1a1436586cf0d9a 0xea41d585d08223 0x81626786c8836f 0xc6e2df862911e1) (w 0x192c35b816f1011 0x1b0c24e81f103f2 0x10943fa828f103a 0x131444a855b080e)) (q (w 0x134426786c70d92 0x146c36643f78d76 0x944d343fb8d8e 0x1b0220fc795148e) (w 0x1b3c3f484251422 0xa4c31e8a170b7e 0x5dc35b87bb0d0a 0x13de0ad86cd0306))) (q (q (w 0x14dc0ecc1d90379 0x1adc3dd89dd1676 0x1b3433386a10d8a 0x17e43c085ff0b8e) (w 0x12d426c457988a6 0xbac2bc81f903d6 0x17d43f483950d7a 0x56c27b86c308a6)) (q (w 0x5543658aff0052 0x1584290851b0a4e 0x1b1a2bcc475080e 0x1856293859189a2) (w 0xa4c12046558052 0x12242bf82048483 0x1a4635e81ef0366 0x56c0be87bb0c79))))) (q (q (q (q (w 0x16fc363851b08ba 0x9f42d9801509a2 0xa4c07d8691038a 0x2435e85610d6a) (w 0x1a4636088d30d6e 0x56435fc41f0409 0x158435d86910a76 0x164229dc0090d7a)) (q (w 0x2c420f86b50af2 0x262c20281590656 0x14ec08a87ff06aa 0x1af42b086bb0012) (w 0x14ee2b0890e86ab 0x7bc24488850409 0xcc293853b00a6 0xd561aa87ed0d7a))) (q (q (w 0xc35e86bb0d7d 0x13dc4bf86ce8a77 0x1b3457f87bb1192 0x1b1c290851b0d96) (w 0x5f433386bd09a2 0x299c2e187810052 0x7c429d86b510f2 0x9457486b70c96)) (q (w 0x2e540c080b101ae 0xc2b0815502b2 0xa4c4cd44f786aa 0x14ee07c86850d6a) (w 0x14ec2bcc7950409 0x13dc35e86b702be 0x2ba40f880c50cce 0xd5401281ef038a)))) (q (q (q (w 0xd5457481f90d0a 0x10944bf453b8d0a 0x1afe40181ee8d23 0x1afc39cc1af0b21) (w 0x48410286910d9e 0x1400186bd0d6a 0x1a1427b80f906aa 0x1adc2b0815702b6)) (q (w 0x1af2102c53b0f4e 0xd5410285790e72 0x183a102c6850d7a 0x11721aac205027e) (w 0x246c44a44f78bae 0x13e436784cf0d92 0x2bfc3dd87dd142e 0x148428d86cb0d9a))) (q (q (w 0x56c35e86bb0b22 0x60c35b829302fa 0x291a29dc6bd0c2a 0x14ec35a8a350422) (w 0x1fb41aa86850c1e 0x816102807100e6 0xd5635e85210b21 0x8142b0801516e1)) (q (w 0x2d9c17683fa840b 0x2dda176c35b072e 0x2e4435b87bb019a 0x146c36481cb12a2) (w 0x1aec26886c7099e 0x1b3a1fdc2050d7a 0xb14154824f1192 0x76229dc1f91406)))))))))) (q (q (q (q (q (q (w 0x2e5c29b82b9069e 0x14ec35b87bb02da 0x146c50086cd0d0a 0x13441fd86c70d6a) (w 0x1b0c3c886a10d8a 0x179c2e3835b040a 0x1fa431485e11046 0x76635e866705da)) (q (w 0xbb60ad8c6914a1 0x1a142078349090d 0xd6c0ad817507f7 0x157414789968a77) (w 0xc7427c83eb080e 0x232427e88c70d9e 0x1b1433387bb016a 0x1adc366835b0d42))) (q (q (w 0x15e40b883fa8af3 0xbac177851b0a76 0x1e044e08a150d8e 0x17e42e387e90bd2) (w 0xd6c0ad85ff0bea 0xd4c52742ed85da 0xbb60ad82ed08a6 0x1e4433381791481)) (q (w 0x1b0c35e82ed07f7 0xfec35e42ed840a 0x1b0a1fdc2050d86 0x15e6102853b9466) (w 0x4443ee84f907ed 0x1b3434284dd0526 0x107c2e583728223 0x158408d880b14b6)))) (q (q (q (w 0x1adc3dd811087ef 0x44428d85908223 0x1bc0b983f70d6a 0x15e4325817902fe) (w 0x56c17686c107f6 0x137410286bd0d76 0x7ec5744111871a 0x29bc0ab808f0fda)) (q (w 0x29042b0806f1752 0x81436186bd0222 0xfde51d815285db 0x81435e83e50b21) (w 0xfee1a3850887cb 0x3e451d8685081e 0x200453c8152883f 0x1af42b08a81083e))) (q (q (w 0x1b041f282050d86 0x107a284c11105da 0x2c40ab815300e6 0x1b041f2850903b2) (w 0x1b0c35e856105da 0x1af2088c111040a 0x2992088c1110caa 0xd5436541d980e6)) (q (w 0x11942bf41118222 0xf1c28e8998840b 0x1fca176c4471242 0xd6c3f543558a52) (w 0x105434c43e5942a 0x954368441f8eea 0x146c60545098dce 0x155e2ab88e48af3))))) (q (q (q (q (w 0x123a2ebc51f12bd 0x148454e42f585ea 0x18562ba8b6c8c1f 0x1a8605d8655872a) (w 0x16f45bf84b316f9 0x13a629084e909da 0x19f43bb89e30af1 0x1c6c127825304aa)) (q (w 0x1afe475877689db 0xdc07946c584aa 0x1ce612a8a78806f 0x253a3a1c46915b5) (w 0x73c54542a38546 0x1d163f482d8839f 0x1bc2094c129025d 0xfcc4ac412f8576))) (q (q (w 0xaee2b0838909de 0x2ffa1c4c44f0e49 0x7dc12443f3841e 0x1bc60bd82c489df) (w 0x13be12f856109dd 0x13ba392c3ad14fd 0x7e416244ef828a 0x2ae212fc25f09de)) (q (w 0x2ec1ca42c58a52 0x150a3c8c3af09df 0x15842eb47b99186 0x27ea12fc25f0ac6) (w 0x86429282490452 0x1fae21288528baf 0x562188c1af0621 0x29bc31747ef96a6)))) (q (q (q (w 0x1fce2268af48fe3 0xaea3fac11718d9 0x98406142bb935e 0x10ae21589c68187) (w 0x34a03fc44f00fd 0x113c3db40d3800a 0x6c600581b08ff7 0x172a19fc173067d)) (q (w 0x147c62f45cb8012 0x99e2b082668fff 0x2782401c2591225 0xb84514480b981a) (w 0x66e0cd89d09033 0x6f240ec447157d 0xb3404341bd88de 0x11be22387ea810f))) (q (q (w 0x11623f5c18518cd 0x14bc02b44598892 0x1836613860c80af 0x217a02ac44500a9) (w 0x31456148538a52 0x1134083884a90bf 0x120c16b84f49097 0x13d644983928907)) (q (w 0x18941b084e909e5 0xd8614e82891166 0x90a274c3ad1529 0xbdc2e94243823e) (w 0x2b5445e83a5022a 0xbde1b5844b0a46 0xb121d2c0fb0d29 0x319436e444b83e2)))))) (q (q (w 0x1a0443286ce8c4b 0x12da432c75f0ef6 0x1ad219ec343067a 0x9544f443438a12) (w 0x142c287877a8a13 0x223607c89a0910f 0x6600d801903d9 0x20c434382990dd1)) (q (w 0x20c661d87268037 0x10162018a7d0809 0x22fa3c6c2950f19 0x1f2413f48939396) (w 0xfc61ad820307e2 0x1f2611f8575072d 0x9840618797001d 0x7978ac2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602532670644250820614),(10,14564114486),(12,11812282503),(13,1135009371148263485),(16,126456052449450),(17,74357867130350348140667015),(20,14362787926),(23,873801143859626139),(24,693282995252667918627511648273),(25,15436529718),(27,65289410679054060817121415),(39,11812520075),(42,626470808524578760987141374156),(43,8486502173637977514081),(44,547230554390646771201988477067),(58,133055806062625),(62,7379490350989369811084),(63,986406528176316550),(66,846853145309220565352855535686),(67,2028471242300489109506482273075206),(74,1108019114163789971),(76,1108001519159402643),(78,846777892867563541),(83,527418073891008798754985894024),(84,14362001441),(86,75263491412736369298186390),(97,135252212392083),(102,1008889889078911009),(105,1035948325248360595),(114,1108019114164297941),(126,122407096840672632358789126),(127,11437733490063571353655),(132,126453636219014),(133,2535600816706162261670368614023197),(134,15436316700),(135,16644882552),(136,16577380406),(148,8154168030943002083464),(151,846816881224440323224990384150),(152,940909694565930950099722534969),(156,990879889489084556),(195,12953297049),(196,1013431974969450649),(197,869294794177167376),(198,15827869418528638173216),(199,1112517216568737962),(200,106115221364881),(201,9335065933272002535569),(203,9150621010532305518689),(205,3911160127781303812106),(206,47153494035810483368894497),(209,1819518574713471015),(211,11843327642267988451354),(212,1324114368224616454),(216,11812429963),(218,117660630597718),(219,123314123386405015691821122),(222,3874275662226704924706),(223,9298023790046486437952),(225,136904970133709),(227,32039412254177978139107338),(231,129205234262155),(236,122060220399751),(238,1414190210337841178),(251,1581235),(256,123708011675801),(258,8966176092743498285194),(259,127005405356167),(260,13651153631026661310546),(262,7969822200590991827094),(267,864776900026572833),(269,1108019111278198931),(270,5030641769895663143941465938821307),(288,19647221500734295620403217),(289,120409074057355),(293,9076671883760161308810),(300,1108007568621101251),(302,129205234262170),(303,1581239),(306,136905708339389),(307,1094498969231999163),(337,139100771729565),(349,1099011914909606109),(354,127005942538416),(364,12618009843415447429145),(365,299616551934913580619228512281),(367,37783211994006760236449824),(374,9187514500331140088002),(376,123157517303862),(377,8523382168583801094294),(378,8560329705973458714759),(379,8966158076146033025174),(380,569517102982069618609310728327),(381,8966176093294126874824),(382,126457260597382),(392,1108012517094400135),(396,128102769434758),(397,15200662100674456322073),(398,2028466290842674116885172300431366),(401,12175328513094859710474),(402,8929282601297611768013),(404,287236849089221411937397956634),(405,8634076146023963771018),(412,13872496542762008059929),(413,129207784546474),(414,129207784546445),(415,990878239617589387),(417,9150449853955188408377),(426,127005875388566),(431,981904030141407378),(432,76473561196225635710099634),(433,15906463915),(435,702645114417717281),(439,1089990970954121427),(440,981902380739747986),(441,599233709365912283561411625098),(442,4990071994998751012456905913286790),(443,999917325514842247),(444,599230080300777916171560206450),(448,76473487314676498885468317),(450,1135043461982863577),(452,14965981262),(460,136905507037410),(461,119861331779735),(462,15772262576),(463,14429659281),(464,684613669787197518),(466,8264843959346414444571),(479,1013429227600052418),(480,1121515618656944322),(481,1035927981263011974),(486,122060556427459),(487,1121529913382019285),(488,1013429226861772953),(490,6862891440529069260833),(491,309521583664748076135027572765),(496,1117015867454570648),(498,34760011924706101771714630),(499,8486484127351483146333),(504,284753715308100463677694885914),(505,1094497317279703190),(507,67102098324117011582468150),(509,34760011924706101771755546),(514,73148203427459771806204050),(520,16980345011),(521,29319808829438021958082586),(527,9298212941231439978587),(529,9187491980684004180128),(531,123709756276893),(532,309521584070576447955929595929),(533,16980336845),(536,127008761233591),(542,1135030266232520905),(544,1135030266232520860),(545,1094477526070509718),(549,127005942538289),(554,121510599082160),(556,139103322177693),(561,194620672491619),(563,15503646855),(564,16242229475),(565,16242262243),(567,9335065931624144797890),(575,8191345260711358758966),(577,74962403921718345767469234),(579,29319845736440270149992480),(587,13909362977973501091862),(588,1621353597059530792),(590,15503794321),(593,37783396492987539606962226),(598,309521584070553915114117136413),(600,61661120461090940959932552),(609,1639370194860736556),(613,999899733328896147),(614,44131105699797613446176793),(618,27506309415048039130251290),(623,93696068076206599713513494),(628,36574286124867380379582496),(630,73148535401244119391477815),(631,12617969311017995788313),(634,42041297796418856933272514776873041942),(635,1013431974969606304),(638,13872496542212319518776),(640,36272091640008665385730114),(641,307044495029306091031447011394),(642,112443752373287390525800498),(644,96718677800160054364004384),(646,1139544312227045589),(651,111829918476942290041921591),(668,133603280773290),(669,123157516566545),(674,1121523865061097589),(676,8357145076113027251948350610014240),(681,76473598035676636861104322),(683,130307833176253),(684,139104932954332),(690,14351864145614343323654),(691,1900737),(692,139102986404025),(693,1747451633954258978),(694,14942159955973048975366),(695,15089733908562725388294),(696,1842027226129039394),(697,999887088743727243),(698,2810167),(699,3547451),(700,136904701575352),(702,3219733),(703,1058470171877130378),(704,3318037),(705,3449113),(706,3547417),(707,3416349),(708,3514653),(709,3547421),(710,1769969632091111458),(711,14020088509750865256508),(712,126456051654710),(713,963220717485135060304172531784),(714,16309272759),(715,3186983),(718,2990435),(719,9187491980682997547168),(721,4021867631413578522634),(722,1013431974164168758),(723,8486466127797655748697),(724,2892087),(726,3449143),(728,3547447),(729,3383611),(730,3416379),(733,14020088512500852293692),(734,15705358563),(739,3547457),(740,7416487435122425118868),(741,8634076146022420242579),(742,16577749175),(743,16577749207),(744,15052993570294320398402),(745,124804368777350),(746,1008927827197239452),(747,1094477526070411414),(748,3187019),(749,1058470171877130395),(750,3187027),(751,1544770410074472480),(753,284755528881373903497283764246),(754,3514711),(756,3383643),(757,2332704912893443004169322554933273),(759,3514715),(761,80273610948643),(765,3514721),(766,80273610948675),(768,1035908187906162790),(769,1089951383434608754),(771,1010270902270517682980631920690),(772,3874275662226100903942),(774,1121523315976642774),(775,1094503917638443174),(776,12953551001),(777,1008923974476701785),(778,12654984380961251581974),(779,702641815480746012),(780,9335169523212271427798),(781,3416435),(782,3449203),(786,8265006138415116664865),(787,1116972981198831736),(789,96766688043142),(790,135797337276502),(791,1053922586415644778),(792,309521584070549424160954171448),(794,657604719695413264),(795,11585118278274758623261),(797,3416445),(798,11806208973589243494429),(802,3383667),(804,1013431976714764441),(810,284752808613717738307371589654),(840,139103993340123),(848,284752808613717738307371589657),(850,106115221422237),(852,9187491980682326179997),(863,1089998115228811378),(866,73148535275143329825103927),(876,9150593984536695742522),(888,106115221553305),(914,106390084357094681826557981),(924,5645383805973278761017),(929,8929282604046323507338),(930,15237447501882203758617),(951,15436611648),(958,9150621011629736468569),(959,9150593972441799458873),(960,3449209),(961,8707408186728694349856),(962,1094503917638443206),(963,309521584070549423609117614102),(964,309521583664748077786442694688),(965,3088695),(966,37782916774043986778521632),(967,247613398103517356856353030178),(968,12618009843414642122777),(969,15839617219),(970,129205166981262),(971,1004409381813690506),(972,15100723345),(973,972865490711134344),(974,11437526296992653131814),(975,11806479192865622130736),(976,109962371203209),(977,2629947),(978,1445688469694595114),(979,123708011364494),(980,8154325639884241059904),(981,16980467944),(982,123709823869088),(983,1139539913509388492),(984,139103993348298),(985,1013431975439237273),(986,309521584070576447957808676896),(987,15503966423),(988,75264709114053753524732088),(989,1116998272919207993),(990,1134987380043858044),(991,13688047119174080364604),(992,2892097),(993,792721505616273543),(994,128652659474566),(995,120409074057386),(996,26297162157928486757777430),(997,981864992377716826),(998,37783396492986989851140125),(999,1134987379708313724),(1000,864771402066083904),(1001,1008886590141939808),(1002,837749804301860922),(1003,837755852756664378),(1004,1139534415615557826),(1005,3383607),(1006,36574286084320138514333728),(1007,309519768837001462063827255318),(1008,19647073926779507122053142),(1009,15704997946),(1010,52177188911508635928551162068634927163),(1011,3449175),(1012,3383639),(1013,626464460187979977224034041996),(1014,819735405792378934),(1015,8191201148271659737230),(1016,70730240842016305963909226),(1017,120408805474451),(1018,102814740168732),(1019,9150593984536427307062),(1020,2892119),(1021,1892567),(1022,14315123807345938333762),(1023,136904701304998),(1024,122056529363083),(1025,74357424408491479600349384),(1026,999901932352118931),(1027,103366643826827),(1028,29319845722916825407553568),(1029,9076843046387410739414),(1030,8264983612170240573536),(1031,16913350780),(1032,102814740168794),(1033,122056126677131),(1034,122058341269643),(1035,1108007568553828502),(1036,136354878693581),(1037,12953551032),(1038,1013428127350145184),(1039,1094504467595583658),(1040,999919524538138771),(1041,3416411),(1042,2842967),(1043,136905506963643),(1044,12765664863547799822362),(1045,6973621448971180490896),(1046,968379483135492160),(1047,127005875323022),(1048,1135026959375114318),(1049,8929061886975671803965),(1050,9298212941231439749181),(1051,135255433961638),(1052,37783396411922745173434393),(1053,15436791894),(1054,80273610948686),(1055,102816149545099),(1056,14564270256),(1057,1135030266030686301),(1058,1441897),(1059,138553498665084),(1060,6494024117452704669832),(1061,120407060586646),(1062,118208037339289),(1063,1008926172962832463),(1064,37783211921949166198521888),(1065,571983612040409045366091284506),(1066,3039543),(1067,1008911879311573025),(1068,12550873242),(1069,37783396497499936803749944),(1070,999905230685683862),(1071,122056126701703),(1072,8043645186437167136801),(1073,1693481561117065272),(1074,931007081019835655304376189044),(1075,8634085111984552419361),(1076,1933361),(1077,86321931640974),(1078,55616491349509745386061958),(1079,135797739929686),(1080,9150639008432972570679),(1081,13651153631026661179442),(1082,1400686011545747512),(1083,4464580488031405129753),(1084,1053944578527314058),(1085,1116976274834137143),(1086,15827824379233628250182),(1087,11585073224686030372890),(1088,135797739798606),(1089,37783396492986988307562525),(1090,129207784136843),(1091,134706482872440),(1092,9150593955393597546551),(1093,129207784038539),(1094,1558361479949549659),(1095,139103993348266),(1096,129205167063182),(1097,74962108715261423993454807),(1098,139104597401820),(1099,103366643761299),(1100,1116999922856960055),(1101,13651108582383788974135),(1102,4464634531228745654297),(1103,16980476124),(1104,1053944578527420558),(1105,11585073225236054728730),(1106,74357904082392437474246790),(1107,15839584457),(1108,1900593),(1109,122060489121946),(1110,1693488158186602552),(1111,1135043461780512846),(1112,1040455769877454919),(1113,1139544860908855483),(1114,1396207697464320022),(1115,105564995059728),(1116,1013431426891710658),(1117,7084252354570109820987),(1119,136355281420488),(1120,16980467905),(1121,1121520016837673154),(1122,136905708339416),(1123,13872496542762007986201),(1124,113643639274792352479641625),(1125,15771943051),(1126,684627416971264024),(1127,12953452704),(1128,74961702850856956909060248),(1130,139104060383445),(1131,1933457),(1132,119311374540934),(1134,999887088542408839),(1135,1094498968359362743),(1136,9335169520462686912706),(1137,11806479192865420607517),(1139,120409141239986),(1140,1004402780179947574),(1141,16711999664),(1142,869298094524833945),(1143,1121530463204991160),(1145,1135044011000389853),(1146,16443203754),(1147,12765709902292852490266),(1148,29319845736440270149648410),(1149,1108019114164265138),(1150,122056059568273),(1151,120407261945998),(1152,693638465322098830),(1153,693638465322098827),(1154,1396214294534086678),(1155,139101174431901),(1156,981886983818403975),(1157,309517654397557380915957006361),(1160,4612122915974116999197),(1162,1121530462130856089),(1163,122056327962651),(1164,61661710774921745690378378),(1165,9335142501614574346434),(1166,1544764912113598486),(1167,12987485177736650776608),(1169,4503237210804313755287719671758870),(1170,128657893621839),(1171,136905506963639),(1172,9076843046387410714824),(1173,136905574113496),(1174,67708036959933376402341984),(1175,136905506832567),(1176,135256239522002),(1177,15101264065),(1178,71331087865681464382652464),(1179,15436562490),(1180,1139543762404065481),(1181,1697892797673570336),(1182,129758144512075),(1183,106114683740217),(1184,74961702850856956573515928),(1185,15839133801),(1186,122056529330311),(1187,16309346526),(1188,16712040679),(1189,36574286084320138514137113),(1190,138554170466505),(1193,124806851911818),(1194,139104530170013),(1195,74357904041852894002430098),(1196,74357941011906633402073300),(1197,262474119589653374185372729350),(1198,8458373944670886119360754182750234),(1200,133603012305043),(1201,616568497505077240885111349426),(1202,16711999710),(1203,63145348291007673556275872826944610333),(1204,4990044759108075033841701747089430),(1205,309521584070549411513952870417),(1206,1139539912905294018),(1207,873795096142897298),(1208,856757873700763987041237721114),(1209,15503966391),(1210,32947139672586426409041964),(1212,1117015867454570701),(1213,8634085138375918829601),(1214,74357424408490929508499599),(1215,16980467932),(1216,139103993299149),(1217,29319808829438023770046493),(1218,135804787327136),(1219,1062978719844114637),(1220,4990044759108075033841701679734806),(1222,1558296054712647759),(1223,2015447),(1224,4243165518152600313935),(1225,1108004270019068057),(1226,1139532215182966941),(1230,1139531665427153084),(1231,134702725046426),(1233,106115489857681),(1234,1139516819335520401),(1235,873796744135131270),(1236,133606435250386),(1237,129207784661197),(1238,5132066198221377662967195737981080),(1239,1990871),(1240,37783211944482009621430304),(1241,299610809352780439751368302624),(1242,16510574807),(1243,12550750362),(1244,139103993274569),(1245,15839469769),(1247,73148203431966121018425546),(1249,123709823836320),(1250,9335110970919423123616),(1252,15436873824),(1254,1094477526137757831),(1255,76473228605323876575412256),(1257,2015451),(1258,16913318012),(1259,139104597278925),(1260,135252212498582),(1261,1108012514208301191),(1262,4464548965583463874585),(1263,15772483789),(1265,1121515617918664857),(1266,16711999704),(1267,136905708208329),(1268,11806479192865622130720),(1269,11806479192865622065184),(1270,139104597278907),(1271,136905506881719),(1272,16980467817),(1273,136905507004632),(1274,9187537022178238865602),(1275,1860037229746470986),(1276,75264155229773255257055264),(1277,1094478076094898330),(1278,136905506832571),(1279,9150634522432981614804),(1280,12765583798204147130397),(1281,106115489988765),(1282,1094477525197996179),(1283,16980467888),(1284,1282437145588709876344517400990511179273355296),(1285,1121530463137759433),(1286,1666430276136091730),(1287,8523413698179507732623),(1288,12618090910408166268950),(1289,8191075030989150511246),(1290,12618090910408166268998),(1291,309521584070535900715876286496),(1292,15705260122),(1293,16712098014),(1294,139104932823228),(1295,16980476089),(1296,1044956623813542082),(1297,871585959134110364018242494496),(1298,16711925943),(1299,126458467663951),(1301,12953321617),(1302,999899733328863374),(1303,12765561280206010277917),(1304,116009685147786),(1306,15704965174),(1307,15705293015),(1308,15705309280),(1309,819741454247182390),(1310,11141259406),(1311,1917143),(1312,819734303528837174),(1313,1116992773347090489),(1314,100065222598710),(1315,129205167079578),(1316,873792346357121158),(1317,14020088505352482938909),(1318,129205167079563),(1321,135252212367495),(1322,37781330205425513064038426),(1323,103916399575194),(1324,133605831172311),(1325,12550619275),(1326,16711999681),(1327,122607761047606),(1328,127005942538390),(1329,8264938570677079965840),(1331,11806208973588706598929),(1332,999917325514940563),(1333,9076838535089524097190),(1334,5608490317826732245016),(1335,120407261847691),(1336,76473561110659443088392348),(1337,16510771395),(1338,11437499272096421175334),(1339,13872514559911175979064),(1340,84122774093878),(1341,963870386017198219),(1343,12987070831177165439005),(1344,122056529354887),(1345,120407261913235),(1346,284755528881373903497283764250),(1347,837748702038319162),(1348,102264245854266),(1351,1108019114164035762),(1352,105562915332160),(1353,13020315791),(1354,36574286124867380446691360),(1355,864793943195304000),(1356,864770299802542144),(1357,9076838540038198575238),(1359,12550873258),(1360,122056059527303),(1361,1108012513067032647),(1362,995415378779332754),(1363,123157785739322),(1364,133055940280337),(1365,8264979103073524375610),(1366,1135026963334570077),(1367,657601420891791377),(1368,657604719695413345),(1369,123705327009934),(1370,16980467857),(1371,8265123232005697019962),(1373,8634085150470546735193),(1374,139103993397424),(1376,9799065616),(1377,122056126677127),(1378,122060220350599),(1379,14429667463),(1380,8043428983966091452445),(1381,1008911879848984609),(1382,120409141239978),(1383,981863890114265167),(1384,1116971880478941263),(1385,136349106503777),(1387,842261101517365390),(1388,16980467897),(1389,1058470171877269642),(1390,129207784521915),(1391,1098981675520901141),(1392,16980467761),(1393,128649974784017),(1394,135252615291046),(1395,1108012517094195335),(1396,11812397191),(1397,15101141145),(1398,8670969634721742692491),(1399,1139547607875936432),(1401,139104597401788),(1403,139104932823197),(1404,9187460452737296728210),(1405,9002857885867223261337),(1406,9150548933144977547322),(1408,15101264032),(1409,1062978719844090060),(1410,1117015867252736089),(1411,37783211921949165929889821),(1412,120409543630982),(1413,136354475409528),(1414,963853889651286094),(1415,1108020210857074854),(1416,9335065932723790733506),(1417,999887088743792779),(1418,8929233021562488823895),(1419,8302034744449780940953),(1420,128658296356943),(1421,1008911880116879393),(1422,12550799499),(1424,12617998483),(1425,7158183480143924879494),(1426,16443596987),(1428,7969822190145430036616),(1429,135256306770115),(1430,138548129792097),(1431,15101296785),(1432,1008925627905581208),(1433,85771571437596),(1434,128655344140454),(1435,135252279746707),(1436,1035907085978312783),(1438,7084252339176946802713),(1439,139104597278905),(1440,871585959133831136440144814112),(1441,96767761891467),(1442,999899733328871577),(1444,106664910053514),(1446,1139547611231690973),(1447,846824135148410040490903928854),(1450,13651113095330339184727),(1451,1134992873239355453),(1452,8302030247998388715677),(1453,8929206002164486258781),(1454,1058452577677959344),(1455,1099011913835569335),(1456,11409694862),(1457,123709487841433),(1458,133603280773274),(1459,103367622207080622914215958),(1460,127005942538418),(1462,11437499272096421175318),(1463,139100771729562),(1465,1040455773703241863),(1466,15503990999),(1467,96722736412686113875361824),(1468,16980582593),(1469,11806208971939506397216),(1472,6369444191567960533318928238567474),(1473,702645114417979425),(1474,1053944579198402698),(1475,12987070831177367224352),(1476,16644915320),(1477,139101174431904),(1478,26296534901072137126412313),(1479,94911671576630870917136428),(1480,1392785),(1481,11806461178467179749408),(1484,777520042916010807289908232247),(1485,75264709114042207981469849),(1486,123315045737123898500644930),(1487,8486340029207381065789),(1489,16242262130),(1490,1324114368224616471),(1492,122056529363089),(1493,1751956332824813574),(1494,129204428587147),(1495,129207784308875),(1496,15705047104),(1497,122056327962763),(1498,1670868451063119914),(1502,136905574113464),(1503,13651113095329869389874),(1504,1053968766440915078),(1505,136905507037415),(1506,11409694859),(1507,188022327369750),(1510,1581216),(1511,11806208971389213605905),(1512,1581089),(1515,136905506881729),(1517,1917123),(1518,11437274089915626496022),(1519,9335110970367250391098),(1521,981904030141407387),(1522,1135040711994867791),(1523,15772115098),(1524,12987052816778924843040),(1525,106394769987741230205435936),(1526,133050571571297),(1527,136355146301519),(1528,136904701313203),(1529,616568497505045712391198146712),(1530,128653061644312),(1531,15704719384),(1532,1053922586415644751),(1533,1139547609889439897),(1534,9335007374382219100317),(1536,71331087906225955992436768),(1537,1062978719373934731),(1538,9298140877039728304144),(1539,981870485908709403),(1540,206716307021912),(1542,135255501365443),(1543,6789122481387425939592),(1544,9335043381186522202265),(1545,14966014030),(1546,689133765914607694),(1547,702640713217089569),(1548,139104060145843),(1549,1121531563454693529),(1550,113643491624268673533354039),(1551,8154420235271450837128),(1552,720660613043462279),(1553,1116992768381034553),(1554,37783396411919996394274845),(1555,16711999683),(1556,7084369463005371957271),(1557,111829881506892948957519927),(1558,139104932913357),(1559,65288156192370657376403591),(1560,133605831205053),(1561,1116976276981882958),(1562,9150422813660022513722),(1563,8486484144393913065499),(1566,9298275989428407902297),(1567,67708037117564861522575510),(1568,1134992874514653262),(1569,16242229362),(1570,871585959133813122041635364896),(1571,8486186877131357364311),(1573,11621863147636018077725),(1574,66496823744058005491163275),(1575,15101264017),(1576,8302034753795629908128),(1577,15975673079436241494042),(1578,1917158),(1579,15705358442),(1580,16980385997),(1581,111612242542731),(1582,129204428611723),(1584,864771402401325089),(1585,1013431425213636761),(1588,284755528844466903997535723542),(1589,15839289450),(1591,1089955232597753970),(1592,1121523315976618184),(1593,107212048482320),(1594,9335151500016058122428),(1595,792349332072929274772731658272),(1596,129207784661131),(1597,56825306493165181198278796),(1598,9187586568370605482154),(1599,1116998272918601785),(1600,1116995522328051832),(1601,8523400182429870506083),(1602,999899733127544985),(1603,15436824666),(1604,133605629771965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288245ecb5b0ef1 0x97c01443838706 0x58c32c41b5836a 0x85e10b86950dea) (w 0x15aa28cc5191835 0xad40dd855103b6 0x74c0cd456b856e 0x74e13d8279008a)) (q (w 0x14ac12780d90491 0x236e0d781ee91a7 0x220a048c091043d 0xd6c44e48e58406) (w 0x2436268867091e3 0x1eec3c183b30b4e 0x11244e2859502b6 0x20ec0fc876f15d6))) (q (q (w 0x2d344d78a07021e 0x1ebc63584690fb2 0x10cc62a84a5098a 0xa9c4d1490f884a) (w 0x80615382009227 0x1922490c2550d91 0x133c34c46498892 0x1f624a8c68f129f)) (q (w 0x1a343ec495f8dda 0x1b543ec4977886e 0x1a3c14986ee9317 0xc6e1d9831a932f) (w 0x1bca4ccc3491429 0x19d24cdc67504a6 0x1cdc37987510672 0x1a1412f86888673)))) (q (q (q (w 0x2cfa39bc25704b6 0x209451749a1845a 0x1982412c35b1422 0x1bc4d1c75d02de) (w 0x56c0a9814f0892 0x1cde39b8664937b 0x72c16b82d30979 0x1f6c26f83929383)) (q (w 0x119404a44df8fd2 0x27160af8694812b 0x29224e3c5cf0979 0x2ea45c88a810182) (w 0x261c3d749cb91fa 0x4043e84987898a 0xa6c29c49d182a6 0x278627d85168a73))) (q (q (w 0x542510c035185d 0x23fa514c06b018a 0x2376083844d11ba 0x1d243b18b550e75) (w 0x2dda39dc47308da 0x24c2eb47498b8e 0x149446f8957012e 0x184c4a548df8432)) (q (w 0x64e22481928c27 0x13a24a5c4cf0d1d 0x171c2a44a3389f2 0x21ca2a4c5e70fd2) (w 0x1f7c2df838f0c8a 0x32e0658a52871f 0x1cde39b88c90cc9 0x270e5808b111385))))) (q (q (q (q (w 0x2962524c44908b5 0x40431342f785ee 0x1f044f44a4f8206 0x2c8c0e48a568f83) (w 0x1d5e623875694a3 0x2d1252bc1811751 0x83c4ab4a5982fa 0x29f60be8aaa94cb)) (q (w 0x1cc0628909029d 0x29a62278a689517 0x55c0ac81751211 0x2242484c44f01ae) (w 0x133c3574a8d83f2 0x2aae14d8610953b 0x2e8a3c4c3bb0f11 0x17e43c08b8914ee))) (q (q (w 0x2d9253bc547188a 0x93c53b89470282 0x31540ad829b1036 0x2aac26d84951472) (w 0xa6c136881a94ef 0x29de467817f14ee 0x1b0c33b88770eb9 0x2ecc53486029573)) (q (w 0x5c0d44abf86ee 0x1fa42cc823d072a 0x238c2df858d0fb6 0x1b2c3dd83b30176) (w 0x25944b9862d0eee 0x1d43b186b10ac6 0x13443b586fb0cfa 0x44c30140178ef2)))) (q (q (q (w 0x1cc03886028353 0x1ecc45c845a8b1b 0x11142114599888a 0x111604287408847) (w 0x20021bccc6f06f1 0x2a041bc88e38206 0x28f4531437982e2 0x7e453b4a6383da)) (q (w 0x2b560fd8bec94ef 0x2bc6012801f0f29 0x180c4d3808f148d 0x296c57acaf10e36) (w 0x11a4244856295ff 0x2bfc02688850f2a 0x8f2026cba315ea 0x16fc5bd4af584ae))) (q (q (w 0x1f8443b87db037a 0x6940d686cb047a 0x1ac612d876b0d62 0x1f862b0826f1735) (w 0x8f43bc818d0b5d 0x231405d816d12da 0x13b43f0867d162a 0x126c0d686cb0386)) (q (w 0x1bec3ad85610e36 0x23d429f418d834a 0x70e2b081cb153e 0x7c415b81f90df5) (w 0x16c25585a28fc3 0x49c2a881d50082 0x10402d81c68957 0x49c13e83ef03aa)))))) (q (q (q (q (q (w 0x1062c385b51046 0x5fc3bb89dd0df5 0x154425f8bed1292 0x16e34d875b0836) (w 0x2fb41dd81fb0d7d 0x16c32085fb14fe 0x1cc40ad84d10ed6 0x16e33e869b0eb6)) (q (w 0x1d6c02d817917d9 0x5a02dc69b052e 0x5e37d81f303ea 0x11120e3c3b309dd) (w 0x1ff41d385dd0ff6 0x101c20e841508ae 0x1a6c3bc87630e32 0x3ec3a741d58892))) (q (q (w 0x25d422b81dd1172 0x96c3c184ff074e 0x12fc4a488a70eee 0xd1c0ea878d0a9e) (w 0x1fa431d8351069a 0x16fc2e0876b0b66 0x197c00b82b709a2 0x60c0c0867d0df6)) (q (w 0x1c6c38c844902fa 0x2e8c252873102b6 0x1a6c3bc86e5052e 0x6060378bec802f) (w 0x1de4372801700b5 0x180c0d78742802f 0x44c08d811703de 0x1bea02dc1cb027e)))) (q (q (q (w 0x7560f881f914aa 0x7760ea8183119d 0x7d616286c50d95 0x93c39884d10ed6) (w 0x9f42d985bf056a 0x1bec52a829503e2 0x93c0fa41dd83ba 0x13442df876b056a)) (q (w 0xa540f8827d0b66 0x5d400b41f594aa 0x151c13a81d5119e 0x75639881f50df6) (w 0x1f840faca071745 0x1de413e85b30b7e 0x14545fe434d83aa 0x1314579876b114e))) (q (q (w 0x1c6c3988ba309a2 0x7d40fc86fb1066 0x1de413a834d051e 0x147c12441d583aa) (w 0x88c52341f584d2 0x72c0ee86e4869b 0x112455441dd838a 0x10760638a6086a3)) (q (w 0x233a222c1f90de1 0xd4432f81fb02fe 0x2ec1a786b089df 0x6b40c686cb0eee) (w 0x5b45d184d10ed6 0x19f451e84ef0df6 0x1d04226874f0e62 0x1bc224875b089e))))) (q (q (q (q (w 0x7520c6c3510cbe 0x31bc372814f01f2 0x5e40378c5d1122 0x2e440e281fb031a) (w 0x1dc21a7c3510cbe 0xd3e398834f099e 0x2e8c62e87c30c05 0xd3c0b3869b10d6)) (q (w 0x1d6c0fd84ef0df6 0x6340bc806f0892 0x1d020c6c3510cbe 0xde40b98b15157e) (w 0x41412e434f831a 0x121455e4351853e 0x2c442e44858ac6 0x16c44f4823d0df6))) (q (q (w 0x13be0c680750b8e 0x1d4229834f17d9 0x1d021a7c451031a 0x180c1ab836d05b2) (w 0x10343a78aed0802 0x179c2ff834f080e 0xd3e5d1867d031a 0xd3c27782570d7d)) (q (w 0x6340d284850ef2 0x1dac5d1867d15aa 0x7b21a7c73109a2 0x2b541a781818302) (w 0x1dac0c68972869f 0x602277c73109a2 0x2c43ed823d034a 0x94c31e8c3f0b7e)))) (q (q (q (w 0x11440c68075055e 0xd3c34d867d15aa 0x13620c0c4ef0d96 0x18b405d892306c6) (w 0x25942b187b7160a 0x7140ea80fb0e9e 0x11440c6807503d2 0x13443b5867d15aa)) (q (w 0x13bc365834f0d36 0x5c46742af8e62 0x1bec157848506c7 0x2b540c6834f0302) (w 0x1cc4268876b1746 0x60627786cb04ea 0x6340c08ae91585 0x2e445f6418195aa))) (q (q (w 0x60407c81d5038a 0x30fa0c0c18d00ea 0x72c017829b053e 0x604372804d16ba) (w 0x11440c6871b1746 0xd345ae418195aa 0xabe56a871b1746 0x44c4b781cb1745)) (q (w 0xabe56a871b055e 0x6c463788fd17d9 0xd360c6818115aa 0x1214060801702a5) (w 0xde40f581e90b1a 0x281c00b434f831a 0xd3c0e68c6f02a6 0x2b5439884d10ed6))))))) (q (q (q (q (q (q (w 0xabc0c6818106f2 0x123a0c0cba3069a 0x6343db42af89a6 0x63422e434d8e82) (w 0x55c03981a8869f 0x634026805b102a 0x136a026c1cb136e 0x16e0c68563031e)) (q (w 0x79411e80b102b1 0x25fa0c7c18d034a 0x1c6c0bb80171236 0x18220d4c1810eb6) (w 0x39c29b802d061a 0x8f433e83b30062 0x6a40a980b118de 0x197c0c788cb005b))) (q (q (w 0xd3423a805b03f6 0x1e042df87db009a 0x95415a85c30b06 0x1d436589650eee) (w 0xc60c686fb051e 0x16e62c896d08b9 0x4fc2c68101055a 0x6043ad818d0e36)) (q (w 0x122458485da831f 0xc40c781ef035e 0x6342b1804d0e36 0x3e40d481548063) (w 0x63403a81c503aa 0x63e02680310dca 0x63c037802d0cbd 0x7140e681d501f2)))) (q (q (q (w 0x1f6c3c085830062 0x95415a85bf0b86 0x63403a89650eee 0x134372834d08ea) (w 0x25cc36586fb051e 0xc6152802d831a 0x7e401882a706c5 0x22f2016c04d005a)) (q (w 0x15442c680b11042 0x17043ed863b047a 0x131c27682b50b7e 0x6b436584d9097e) (w 0x1d40f481eb034a 0x1b943bc8297031a 0x5c16186fb0d36 0xc6016804d140e))) (q (q (w 0x3ec3a78c510f59 0x1de400b803103ba 0x63403a871b140e 0x13437281810eb6) (w 0x154c57940318d36 0x1c6c00b8c5912da 0x1d6c016804d031a 0xd3c3ad40178302)) (q (w 0x7fc56f418f8302 0x9cc05d823b01c6 0x12544ef83d10cfa 0x63c1d383850a6e) (w 0x2594365877704aa 0x16fc3ed834d12e6 0xadc2e185830f02 0x1bec419807503e2))))) (q (q (q (q (w 0x16c018802d03f2 0x6340c0875b002e 0x13da00bc04d0e36 0x6043ad818d0e36) (w 0x1f7404e823a8063 0xecc3ed858301c6 0x1ddc2df85c30176 0x27ac36582730f76)) (q (w 0x1bec4b98965052a 0x1de401881f103f2 0x1b941a6807500b6 0x62433e802d009a) (w 0x6043ad818d002e 0x1d6c00b81770e36 0x2c5a00bcba30302 0x7fc523402d832a))) (q (q (w 0x5c621403181f2 0x1362698020802f 0x33c12f8a91105d 0x7345a4407586aa) (w 0xd5412f86ed00ea 0x232c110824a80eb 0x1d40d685290dda 0x97c5d8807584be)) (q (w 0x6061078b68813b 0x224a0c6c0fb0d11 0xf1c2238819098e 0x2fd45ba866f077e) (w 0xdac3f2418f8ce2 0x243433c4195802e 0x115a0eacb750353 0x4c44f441dd921e)))) (q (q (q (w 0x23541f14131852a 0x2e02139c4c51372 0xab610185b10aee 0x234422e896d17ed) (w 0x1e8403d430d8cde 0x12740fd8a3d069b 0x19c4268867900de 0xd8e155843c869f)) (q (w 0xdae0818101001d 0x1ff21bcc1011199 0x3321f1c4090816 0xd821a7c15b069e) (w 0xafc42c82830a1e 0xa0e0fc8539053a 0x44c0f681af001d 0xb0c42c8bdb027e))) (q (q (w 0xafc54f81cb0392 0x21621b0c29d03f2 0xd8429685630282 0x7e415f82c315de) (w 0xa0e141829d04be 0x1d4214ec51b0919 0xe5c1ad86750766 0x2ec5a74361872a)) (q (w 0x251c00b44858cee 0x13b62ab84d88913 0xf32277c887002d 0x1c4a1e6c449084a) (w 0xf1c4014539981a 0xb5416e84470a3a 0x154e08c88008a9f 0x32022abca1b002d)))))) (q (q (q (q (q (w 0xcaa2c6cbe700e6 0x16345c445a3889a 0x176e50280168b1b 0xdc417284d31605) (w 0x2b9c0d789310c1e 0x11942278561000a 0x2c0c26981ea8c07 0x3c17281cd1116)) (q (w 0x1194113821512b2 0x19aa172c44f0ac2 0x2743b7460f869e 0x6ec10181d28cbf) (w 0x74e0fd8c5c8377 0x2a5233ec81f002d 0x2bca34dc8af1062 0x149400b46b189f2))) (q (q (w 0x148e29180168a4b 0x5a107c20f002d 0x85400b42138426 0x142e2858016842b) (w 0x5a287c50f002d 0x13cc00b44f189e2 0x1196232801689e7 0x5a235c4dd08d5)) (q (w 0xd9400b45078a0e 0xda61b4801686cb 0x5a1b7c4dd06dd 0x148400b44eb89d6) (w 0x14b626e852c8a43 0x5a10fc4dd043d 0x137423442198432 0x16562ca801688d3)))) (q (q (q (w 0x5a221c443002d 0x143400b46bf925e 0x1b164d480168a1b 0x5a1e7c3cf002d) (w 0x258400b46cb8f0a 0x1bc647d80168dcb 0x26fa37dc7e5002d 0x256400b471989ba)) (q (w 0x1cc64f780168e37 0xc923a0c4dd1271 0x39400b432589ba 0x1d0e413801681cb) (w 0x5a3a7ca8f002d 0x273400b42fb85f6 0x1d8e53980168eb7 0x5a3b5cb5f002d))) (q (q (w 0x249c00b477193fa 0x1de64ab80168eef 0x5a3c1c95d002d 0x30c400b478597ca) (w 0xe0626e83808f43 0xdd2011c4dd0045 0x2d9400b437589ba 0x1f864f980168f5b)) (q (w 0xdca3f2c4dd115d 0x137402a437389ba 0x120e241801680ab 0x5a401cb2b002d) (w 0x137448d481f97ae 0x99e13380169043 0x5a102c205002d 0x27ec00b421d843a))))) (q (q (q (q (w 0x20ce6448016904f 0xe1215dc2bb002d 0x175c00b438589ba 0x101626e84048baf) (w 0x5a048c4dd0121 0xe6400b485d92aa 0x21de4d780168733 0x5a443ca65002d)) (q (w 0x25400b42f785ee 0x1cee26e873a812b 0x5a445c8df002d 0x60400b421b8436) (w 0x224e45280168303 0x5a242c4dd0909 0xfcc00b45198a32 0x180e301801687e7))) (q (q (w 0x5a172c2e5002d 0x137434d40179786 0x15841168b0e89bb 0xe8e22783a28d37) (w 0x149c2e78adb18a9 0x2b1408d8003131e 0x29dc40745cf889e 0x30f43af48a59432)) (q (w 0x22f6267883c915f 0x174c08d8adb0f89 0x45c2e7811311ab 0x22f62e788bc91bf) (w 0x173c45e8be70c5d 0x88c44b45cf91be 0xa362e788df051a 0xa3614681cb147d)))) (q (q (q (w 0x3152256c2550959 0x1f9429945cf8936 0xa3245ec6ef1846 0x10a2146c8df14b6) (w 0x10a633586fd0f76 0xbce08a836d05e5 0x100a1b6cc4b0c6d 0xf0a02cc32700b2)) (q (w 0xf0e0018071039a 0x1b5a201c1031025 0x314c2ff48df94fa 0x23d6404845303e2) (w 0x23ee149894f132d 0x2b1440b8813001d 0x1f6c5b64813889e 0x246e3f1890d8b7e))) (q (q (w 0x734491c46b1535 0x20bc0d68529124f 0x28d2417c0710006 0xa3c358492f839a) (w 0x15dc30e827d09c2 0x3ec50085f10bda 0x11a445389950d0a 0x1124361898708c2)) (q (w 0x158c262897f0d6a 0x71435d81110396 0x134c24646b187d2 0x10544a5841e9263) (w 0x2fa43fc8a14883f 0x1a723fcc40f075a 0xd3a49cc75d1402 0xddc496494782da)))))))) (q (q (q (q (q (q (q (w 0xfde53c83f6925b 0x1fb24a5c43312f1 0x192c5508a8314de 0x192a4aaca5f0cce) (w 0xdf438c49578326 0x5f43dd43ff87fe 0x5dc21347198306 0x256614186ce884f)) (q (w 0x1adc32589a50d09 0x56c0b6816b02c2 0x258600a8c4e92bb 0x10dc342815d0c96) (w 0x2576333895d0d86 0x56c4bcc26b1715 0x1b0a4d4c95d134b 0x1aec0b3816312ae))) (q (q (w 0x255c4d486b692af 0x9ac48349a992ba 0x1b0c4ae816f0d6e 0x26be4d48685086e) (w 0x1dc4dcc05d14f1 0x26e40a7415182a2 0xe4037812900ee 0x26bc32586bb132a)) (q (w 0x56c4ae89a90d0a 0x29e42b480ec92bb 0x54402e812b025a 0x1ac1fb412d80ee) (w 0x3042096c12d00ce 0x303a0a8c0351476 0x4b460881491342 0x4b64ae815b02a2)))) (q (q (q (w 0x1a144ab89790d6d 0x1b0a096c15b025a 0x1a140b081519492 0x4b4333895d02b6) (w 0xaa42b4890687ef 0x5b459786c28ad3 0x199c4ae85690d6e 0x199a096c3f7025a)) (q (w 0x2924361816b04d6 0x192c4ae815b120e 0x5bc0a843f7825a 0x25740ad83f70d6e) (w 0x5421fbc12d0c96 0x192c1fb868502ca 0x4b60ad895d025a 0x5460ad801508bd))) (q (q (w 0x192c0c8c26b0321 0x1b0c0b0866702ca 0x25520a8c68502a2 0x11040b0816507d2) (w 0x544096815b0d86 0x5449941518d0a 0x11242d2415182a2 0x59c36183e982b6)) (q (w 0x54634281510d6e 0x3de0ad801501ed 0x3de07b80ab02a1 0x28c0958a290fd9) (w 0x540ad8a7901de 0x31ea095c15100ba 0x5443f6808f0452 0x1a407b812b01d2))))) (q (q (q (q (w 0x4ac0ad8077003e 0x7e0ad80150f36 0x5440ad8a3b02a9 0x7e037801f006a) (w 0x9ac0a8815b0d49 0x1adc0b7847e80d3 0x7c325815b00d2 0x5bc63186c281d3)) (q (w 0x192c0a886bb0d6e 0xb207bc0e9003e 0x3a407b853b086a 0x7c32586bb02a2) (w 0x133c0e986c8803f 0x1bc43586bd0fda 0x1adc361816f0c96 0x3ba016c15100d2))) (q (q (w 0xb401a80c5002a 0x5bc325815b0156 0x54403486b70d86 0x1b0a00fc01f0892) (w 0x5a40b6864b12c2 0x62a016c01f0cce 0x1adc1f486c302d6 0x7c3338151005a)) (q (w 0x540bb8b00803f 0x28642078950805b 0x3a6267870280d3 0x31ca077c9a30df9) (w 0x257c4bb800702c6 0x1b7207bc43305ce 0x4ae368868702ce 0x1bb4346815f0cdd)))) (q (q (q (w 0x18cc29b8b8882a3 0x62e49c875082bf 0x3ec31e8293034d 0x1d3434c86f90dc6) (w 0xfde3bf8c7687d3 0x1d1a0c6c18d0de5 0x24ec29943a5874a 0x59c5f4444184aa)) (q (w 0x11fe3b986f90d32 0x188c19184af0a09 0x27c2bd85810bb2 0x2041ac825504a6) (w 0xfbc31e832f0086 0x16fc0938125145e 0x16cc2c485ef0c3a 0xa4c13d85b90b6e))) (q (q (w 0x8e2021c20301f6 0x29aa040c23b174a 0x7e4501409f861e 0x12744e441258552) (w 0x1c3c37a82e7019a 0x133c3a086f88553 0xaa2197c2e70dde 0x10e421d8125128e)) (q (w 0x1bb419742a9886e 0x10b421c81250552 0xddc3e841258876 0xaa62278a691766) (w 0x1bd2197c16d1389 0xcbe307832f167a 0x1bbc26889730ded 0xfb40188bb087df)))))) (q (q (q (q (q (w 0x1b442d888230476 0x4bc41285e70bc2 0xfbc0968c290f76 0x230c1df80a906b6) (w 0x5743278c4f074e 0x151c344866b0f52 0x11242288151080e 0x49419784250866)) (q (w 0x1bc53d84b08063 0x1240aa412f8f32 0x56c03784b100ee 0xcbc62783170892) (w 0x10cc01887d906ce 0xc60928151065e 0x313c18b83bf025d 0x4940ad812f8fb2))) (q (q (w 0x546219803104be 0x2ec2f580e11049 0x1edc48740e181f6 0xa0c070898a87df) (w 0x97c09684070152 0xb74346866f07de 0xc4224812502a2 0x544385812e82a3)) (q (w 0xc412f812502b6 0x19d2097c433084a 0x54632b869302ba 0x2a414180e10c99) (w 0x20740ae825f025a 0x101c0ad815d0ca2 0x10940a884330062 0x56c40e40e1824a)))) (q (q (q (w 0x494346843307df 0x127c477443781c2 0x95c160869d0aaa 0x13e45054439849e) (w 0x28445df869d074e 0x16ac2f2861b16ce 0x243c21c8b6d0b5e 0xa0c05d86870406)) (q (w 0x3844bb84370152 0xc412f812d02b6 0x494212812f02a2 0x19bc2cf830c81c3) (w 0x11240ad80e103aa 0x56c48940e18866 0x57434a40318062 0xc45c186590cee))) (q (q (w 0x2694018c12501c2 0xc410080e1842e 0x3de57580f6824b 0x4b60078a931759) (w 0x38421780f70061 0x58c34e4031824a 0x8cc07840e18cc2 0x49617182fa81ef)) (q (w 0xe0c4fa87ab0879 0x1e402e800e825f 0x1bfa0a8c1fb0f86 0x2184602840d02de) (w 0x1cc63087d283ab 0x8340fa420180e2 0x5e407b41f5818e 0x28f42bc81b281ef))))) (q (q (q (q (w 0x15040fa80f7018a 0x3de2b0817900de 0x7d628882a71359 0x1a453a85a917d1) (w 0x6945c487e31472 0x206c53188c1049e 0xa44608a3502b6 0x5d4226814704be)) (q (w 0x5ec22784490506 0x1212106cb79054e 0xbee2f285fb1682 0x16e453a893f04f1) (w 0x2a9c10182fb0b5e 0x1a1217dc25f0052 0x297c47486c31306 0x71417d86b5061b))) (q (q (w 0x7e453181eb034a 0x113c12f8449089a 0x5ec0bf817502b6 0x224445242fb828e) (w 0x112422682fb03f2 0x83652e820d028e 0x113c1068a5d1609 0x8365e6844902f6)) (q (w 0x227217dc3530c8d 0x213c609442f89f6 0x7c255864a8867 0x211c14b88a304fa) (w 0x17a42c585770c72 0xd6c51780fb0be2 0x10e61358444886f 0x1b0c36e80bb16d9)))) (q (q (q (w 0x133c57986e2887b 0x127e36b8229045a 0x14d41a489f70c51 0x1b9c36c84fb0c62) (w 0x1b7420681b506b6 0x127c374826f0963 0x112436d86d70cd2 0x127e227824f089a)) (q (w 0x17b43f383471429 0x21ac0074505931a 0x7c4037820718ba 0x1c7c4f4879f01de) (w 0x2f405f831c8a77 0x1f6c2f48b6d07d6 0x14ec3b285bf06b6 0x80c1b6869d0ee6))) (q (q (w 0xeac1d487f70d66 0x8342278991075a 0xc761ad84cf0892 0x1bf429dc3ad1321) (w 0x128a18ec20d063a 0x1bd43ae8203052a 0x984137831d0d86 0xd6c127820d0892)) (q (w 0x29d442a8c2a863b 0x113c18e81b48947 0x1dec1d68504863b 0xc72282c35b04de) (w 0x112436186cf081a 0x3e4194455584c2 0x8ac3ae813709f6 0x5c414a826f0452))))))) (q (q (q (q (q (q (w 0x101c20688430dea 0x6d4106844d063a 0xc762aa8449089e 0xfc42dc834910f9) (w 0x6bc0f781c504fe 0x3e4080814b001e 0x4ec09b83ad0092 0x9bc114822b0ef6)) (q (w 0x5c420387230406 0x11243af8505155a 0x6d42aa831d089a 0x7ec1564049889e) (w 0x285c29a88610c66 0x9bc3a883ad09f6 0x1d1c3798753052a 0x83422680490d82))) (q (q (w 0x112422781b5049e 0x1efc4f0404984c2 0x4ec13787328277 0x1af439a8831052a) (w 0x12439387290dde 0x834224844d04c2 0x2c12024c44f036a 0x19d4206899113f2)) (q (w 0x19ac34086770ce2 0x113422480490c1e 0x127c22781b5041a 0x133c56c867a8093) (w 0x1aec07f88368277 0x9bc09d40ff8ac2 0xeb432a431d8092 0x133c5c48a390d92)))) (q (q (q (w 0xc4c0b8879b0162 0x24a440582e90baa 0x2bcc269846b0916 0x8a44d0822d143e) (w 0x1134227856104c2 0xdba189c449049e 0x52c0f5450586fe 0x24060809b03a2)) (q (w 0x52c0d88b848aab 0x24bc26783e88ad3 0x79c0a7815b02e2 0x15ee106844d03a2) (w 0x1e6c60f89ff0a71 0x7ac31581471526 0x158423a857b1722 0x15a42358b73089e))) (q (q (w 0xfa451a45818892 0x12c0998217099e 0x3ac0f581d11092 0x15a42c0814d028a) (w 0x14145038b350aaa 0x8a44d082210456 0x1134224831304c2 0x113c0da824f041a)) (q (w 0x12424f831d0276 0xad413b84e681d7 0x17d425785c70c8a 0x23e450484870bfe) (w 0x4ee1d6835b17d2 0x31ec480805d1829 0x4a4189c06f10d6 0xe403782290456))))) (q (q (q (q (w 0x4ec42b8b1b132a 0x1c9c1278475080e 0x1c0c38086a7089a 0x112410686ef0e52) (w 0x113c0da87331342 0x124075867104de 0x104c3474039893e 0x3e408283ad1636)) (q (w 0xd6c13788590e66 0x1c9c39483890ce2 0xe4106844d0892 0x101c4d088428093) (w 0x320429d881081d7 0x4a62248113101a 0x1e6c1d382171509 0x124c219801d1472))) (q (q (w 0x3ac09481af147a 0x5240a581cb08d6 0xa407c8141020a 0x9841378859153e) (w 0x834226844f0ac2 0x24ac58241298892 0x41407588f9074e 0x113c116885901f2)) (q (w 0x19cc1ad844d0892 0x4a430786770cea 0x112422780390092 0x264201cc20d089a) (w 0x15e45824049881a 0x19dc3408049074e 0x26b2075c6730cea 0x1992094c5610a22)))) (q (q (q (w 0xa2415180f90826 0xc7c262867a8457 0x104218ec35b090e 0x8ac60c831d080e) (w 0xd6c33b8129160a 0x19c407586730cea 0x112401c820d0c1e 0x3ac150844d089e)) (q (w 0x1134224844f0ce2 0x1fa44cc40eb8072 0xd6c22984870bea 0x18340e1846a8253) (w 0x70e22785790936 0x12bc5b786451419 0x114c24380f90bea 0x2bcc203872f11f2))) (q (q (w 0x1a2115c2a10aba 0x89c5928a950546 0xeb426e822b09f2 0x1ca463f873306b6) (w 0x83422684490e4e 0xf72115c44f0052 0x52407680f1062e 0x8cc28a8b6f0282)) (q (w 0xc76224844f044e 0xa8c11a838b14e1 0xa842ae8449089a 0x2c7457386268547) (w 0x158424a84d30a6e 0x172405883948713 0xe24245892905d2 0x17d42fc87e90f02)))))) (q (q (q (q (q (w 0x1074014856108a6 0xeb45f74389889e 0x8ac22780290712 0x2494235841d0386) (w 0x101c1518211044a 0xa8418e855d0ab6 0x112420e81c30456 0x1f3c1d680488713)) (q (w 0xe2e3e586270fa6 0xf72208c11714b5 0x2be07680f5015e 0x1be436484ad0ee5) (w 0x210c26787750d32 0x124c00e80af02e2 0x158406281af0622 0x834226846b089e))) (q (q (w 0x29a057c449083a 0x79c1b789010c56 0x8444db809b03c2 0xe2c08980c1014a) (w 0x11342b080af1536 0x70c11584110052 0x11ac2278449083a 0x3c44c87ec814f)) (q (w 0x6bc4988b72815f 0x156c1518211015e 0x29c150831d0712 0x1074208820d0ac2) (w 0x1e52053c46b0386 0x52c089800f035e 0x29c4e081cb136e 0xd4410b40a78822)))) (q (q (q (w 0x2be22481cb1722 0x2e4410b8105136d 0xc4c0628bf88387 0xd041008063029e) (w 0x8d409b81330422 0x4144cf80ab053e 0x1f42031c15b0892 0x2b5c573880d033a)) (q (w 0x18c10b806f03f6 0x56c057846b0386 0x15840758411014e 0x18e01c820d0892) (w 0x133c51c806908fd 0x2c411f85af0bf6 0x11ac2b48c71029e 0x6d4106844d0892))) (q (q (w 0xe7448c40a7889e 0x6940538c5d015f 0x1bc0fd849d147a 0x4ac58d82170406) (w 0x29e0ad820d0892 0xeb424a88750471 0x14e444c871f0406 0x4b43ea87d3184e)) (q (w 0x11242b0847518ba 0x81c106844f036a 0x1bc51e81a503f6 0x16d413c87e2833b) (w 0x1ba20e1c23f0b56 0x1b6c36b83430962 0x1fac14781c30406 0x17419f80b118f6))))) (q (q (q (q (w 0x744638814f0016 0x6940ce846b0ad2 0x7ec24e8a3d10d6 0x714227844d00de) (w 0x7c05380ab02b6 0x13b20e1c449041a 0x2a6c09a813303c2 0x74400181030096)) (q (w 0x8e6227856108d6 0x18d43e9816f0fa1 0x6bc0f3886b0547 0x229c01d80ec8623) (w 0x2a6c00784b30182 0x158441b81cd089e 0x7541fd88608627 0x1bd43bf893483ab))) (q (q (w 0xe1411a828f03aa 0x12cc24d80ef0c32 0x741d384930922 0x3b407881f101f2) (w 0x31410f81ed029e 0xc44189800500e6 0x70c42b8239039a 0x56c00f80a70156)) (q (w 0x10740da844d0ac2 0x1124031820d0072 0x2f44ad4005889e 0x18741cb8c2b017e) (w 0x16dc19083490bca 0xd6c13f83f10b72 0x78c315401d8406 0x29e0a780ed00e6)))) (q (q (q (w 0x29c06080c5001d 0x3e41d281710156 0x1c3c36e86c3003a 0x1aac38687470e52) (w 0x71422781b5089a 0x70e22481cd094a 0xb4c61387b10715 0x3142e9800f107a)) (q (w 0x11240e6844d0182 0x283c05285d283ab 0x113c0a780a703ce 0x185c07d801c814f) (w 0x17cc3e585fd107a 0x2cca10fc7ed0faa 0x5c40e18a7d01f6 0x11d40318039083a))) (q (q (w 0x10740e1844d159e 0x8d623a803900c6 0x25fc07985d50075 0x103c4c18437074e) (w 0x74342423986b6 0x129411c86830d16 0x113c0da844d14fa 0x8d456781710892)) (q (w 0x29400281d50386 0x12940e68171043e 0x6d401c841d038a 0x11d42268063089e) (w 0x1b5c11c868e846b 0x87c05282350e4e 0x71422680a702e2 0x11d40e181cd094a))))))))) (q (q (q (q (q (q (q (q (w 0x112420e800503aa 0x113c03181b50072 0x301c120868e800b 0x72053c6ef0ca6) (w 0x1ac42bc86b30e3a 0x260c21b83a7075a 0x56c252840f01f6 0x107400181d10386)) (q (w 0x29c1ad84750072 0x7b40f8817902e2 0x7142248073035e 0x8342278063036a) (w 0x70c0b88b33089a 0x10740bc800303a2 0x237c23a803900c6 0x1e9453340a780c6))) (q (q (w 0x195c34982030526 0x29c36086f30db6 0x834226817902e2 0x71401c841d00c6) (w 0x1cc0d781ed03e2 0x2443580ae814f 0x18c50c819d03f6 0x37c01c841d0d82)) (q (w 0x2b3c0378179089a 0x11342248c130e8e 0xfa43068870815f 0x113400a823508d6) (w 0x18c01c841d041a 0x29c0b8815b089e 0x15ec54d419d81be 0x15e423586c910e2)))) (q (q (q (w 0x10742278561046a 0x504031820d0072 0x67406f80a7028a 0xdb402140a7899e) (w 0x1af43478203081e 0x83405386ef0dae 0x2bc1ad8039083a 0x113c06f8063036a)) (q (w 0x72021c17102b6 0x1b0c1d280a7899e 0x1aac38687290dba 0x80c14986b6833b) (w 0x17c42bb827f04fa 0x6720e1c0fb1402 0x113423a81c50086 0x2bc01c8449083a))) (q (q (w 0x113c06f8063036a 0xd2436b404382e2 0x1fe41d68983090e 0x1b5a0eac40f06b6) (w 0x15e41d389830252 0x103c1ad81d515a6 0x18c0da80391666 0x756057844f01be)) (q (w 0x299a10fc17102b6 0x1a541d28293034e 0x1b743618659034f 0x7ac0f8821f0dea) (w 0x11340a381710086 0x112420e8063041a 0xaca021c0df0072 0x13e42df8bbd0efe))))) (q (q (q (q (w 0x7c445183290b66 0x4da10fc6c30dea 0x126c2bc8231025e 0x1c3c51c80ab177a) (w 0x30ac0d28c82825f 0x16fc3ed86450f3a 0x4bc3ae877f0566 0x69c101821f01f2)) (q (w 0x7c437a86c30cb2 0x87e4478a38826f 0x534055861901e1 0x11ac25181a503de) (w 0x1b0c32c81a708c2 0x4dc14a875f03e2 0x113c0da80af0086 0x1bd403186dd089a))) (q (q (w 0xe4224841d0efe 0x1d7c10f820d01be 0x1bd40218137052a 0x2bc36e8039083a) (w 0x83406f8063036a 0x4de226844f0892 0x4040f781af0fa5 0x4dc097814b0206)) (q (w 0x1b743618659034e 0x112420e844d0dea 0x37c031820d0072 0x15e2097c1f10086) (w 0x16bc2f28a11074e 0x53c09bc0b1047e 0x6940d78aaf0206 0x6d401c81ef10d6)))) (q (q (q (w 0x2bc22780df00c6 0xdba0d3c12f0086 0x304051809b015a 0x2a6a056c44f089a) (w 0x1cc03881e50ba6 0x4da10fc44f0ac2 0x87c0f7814f034a 0x2bc22781b5015a)) (q (w 0xe40318bf10086 0x6bc31a40ad81be 0x40c08081ef034e 0x4ba056c0ad0296) (w 0x834224821703aa 0x3b404f803a826f 0x79410f80a301e2 0x27e2b08073029a))) (q (q (w 0x12e20d3c1031561 0x11845c4848b09a6 0x186c5088c2b075a 0x16bc2d582e90bca) (w 0x53c058823f0f92 0x21ac0d281af034e 0x4dc056809f03de 0xd6c01c85610406)) (q (w 0x37c03181b5015e 0x29140978043089e 0x4bc06f8039083a 0x37c031812f1512) (w 0x20dc493800e813f 0x37c0318aa6815b 0x2ac078412f8892 0x285455184e6826f)))))) (q (q (q (q (q (w 0x9fc2bb85e70c42 0xd6c1d380150406 0x22c09b8120834f 0x3e402981a701e2) (w 0x10742268561029e 0x37c03181b50072 0x7840e280af089e 0x314056413783c6)) (q (w 0x78409781370182 0x10c2278561013e 0x4d41b1803a813f 0x12c0558b290266) (w 0xb7401d8b28825f 0xe4226812f001e 0x524060804301be 0x2472097c449018a))) (q (q (w 0xe9c00a8a110406 0x185c0e6894e8267 0xd6c0ce81c30d1e 0xeb45c44135838a) (w 0x13e457d41379472 0x186c13c8bbf051e 0x80c11f85ab0b6a 0x1aec0a841a7838a)) (q (w 0x4cc09a812f034e 0x6d4106844d08ea 0x2440a280b1015e 0x37c01c841d00c6) (w 0x53406280ad034a 0x11242b0844f0182 0x1f540e687e28123 0x18c06080c50122)))) (q (q (q (w 0x6418c409181be 0x150c021809f01ea 0x37c01c856101ee 0x5e401a80f48033) (w 0x1cc0d781ed013e 0x1f52056c0df0072 0x22c0908a3b10fe 0x240407880f900a6)) (q (w 0x714226817900de 0x14e4052800e825f 0x3c407a8b430632 0x158423a8043013e) (w 0x24405680df0072 0x16b444c80fe814b 0x28ec2db800f0faa 0x3c4029808b0242))) (q (q (w 0x5e40378901025e 0x113400c80ad014a 0xe420e8063041a 0x29a00cc09101be) (w 0x1f5441e85f30bfa 0x1a3c34180a6814b 0xd6c1f881c30596 0x4ac55b88f8814f)) (q (w 0x294080819d014e 0x7141ad80f900a6 0x3b418c8490814f 0x21ac051806f03ce) (w 0x4a2051c56102e2 0x1b5c36e812b156e 0x3fe0378900815b 0x1a3c26780050d31))))) (q (q (q (q (w 0xd6c056819d0386 0x5405380ff038a 0x6d40578019074e 0x18c01c841d089e) (w 0x11d4226820d01be 0x174a002c4490122 0x283c0028b430146 0x10c04f814f03ce)) (q (w 0x11d446c80a701fe 0x18c0da820d089a 0xe9c04880af089e 0x112420e8019002a) (w 0x2a2a002c0df0072 0x27c0bc8035181e 0x1403981af03da 0x18c01c844d0122))) (q (q (w 0x1cc46d400581be 0x7ac0fd809e8033 0x23ac1ee4035800a 0x3d2021c3871082) (w 0x27c43680430c56 0xd40378147029a 0x37c01c80050032 0x2c1201ac44f0892)) (q (w 0x1d242f3404391d6 0x1b0c2428a3904a6 0xa456586f50e1e 0x246586872880c7) (w 0x13c1108b490499 0x20dc2b081ad058a 0x2312027c561035a 0x13d204fc5610936)))) (q (q (q (w 0x198c2f180a3880e 0x193c1ad80490176 0xd4c32b86610c96 0x29e3dd802905f6) (w 0x2ec09d80a309b9 0x8ac39986d706b6 0x1c0437786710d7a 0x1eec05387270d4e)) (q (w 0x113423a8043013e 0xa422480351596 0x27e106804f089e 0x179c03185b10879) (w 0x1b0c37a8253090a 0x10c031c6770052 0x83401a844d013e 0x10e227804f0892))) (q (q (w 0x113c02188eb07c1 0x2c12021c449006a 0x113c22483a713ca 0x119c491404f806a) (w 0x1ccc12d84dd15e6 0x6b43ff8ae50d36 0x1ca4226844f0ac2 0x19c410686ef0892)) (q (w 0x177c16c409f806a 0xd6c04f86bd04a6 0x1c9c39486ef0ce2 0x83401a8acb089a) (w 0x10c02781f10892 0xd1c50a8656813f 0xae42df87e906a6 0x94c02486808147))))))) (q (q (q (q (q (q (w 0x2ef400a899b0a22 0x28c12787bb0af2 0x18e56580631532 0x20dc227882f0495) (w 0x1d7a053c561035a 0x1e04579875d1192 0x28e43ff8ae50d36 0xe415c80a30b86)) (q (w 0x2740d680a7049e 0x113c2b0809f00c6 0x83401a8acb089a 0x10c02781f10892) (w 0xd544038b488073 0x6d40d6820b15ca 0x113c01c87070052 0x10e0fd80398ac2))) (q (q (w 0x40451d80a50f95 0x53c5a180f9020a 0x113c014844d02e6 0x13e03781eb038a) (w 0x17942fd84530909 0x27e05686da80c7 0x12144218a0700d1 0x29d42d785e500c6)) (q (w 0xa458287bb013e 0xc3404f4063865e 0xa42268b0500c6 0xcbc03781ed034a) (w 0x10c103804f0892 0x83422780350072 0x10a437f406388ea 0x2dbc1478843056a)))) (q (q (q (w 0x1eec19782111642 0x1f2c05d8c68813f 0x171c04f86170fda 0x24a424a8ab902be) (w 0x224403d846b0282 0x1eec03180eb107e 0x127401e88eb160a 0x7b40d2804f065e)) (q (w 0x112423a8043040e 0xd42b0820d089a 0xe4037844f0052 0x7b424e834c809f) (w 0x1bc02781450086 0x28f2021c039006a 0x10c01c81ad00de 0x158a027c9730073))) (q (q (w 0x79c3f740638072 0xa8403dc113112e 0x26da04fc4110f8a 0x72c4e0800f0226) (w 0x104401c81af013e 0x72c1508896813f 0x72c4e08019001e 0x1cc3e240a38822)) (q (w 0x29e10887c4814b 0x2be15080ad8512 0x2bc075c1130f89 0xaba07ac41100e6) (w 0x89c057855b004e 0x11ac01c81590512 0x267426982f4804f 0x17a41f684070abe))))) (q (q (q (q (w 0xae450c85bf06b6 0x3ac5d8800704aa 0xa0c01380f90236 0x104415081f108d6) (w 0x44405180f503da 0x9e0278029013e 0x2ec406281fb06cd 0x5540ab810501d6)) (q (w 0x7b4208803902b6 0x2bc0138b88815f 0x27c28d80a301ea 0x2002013c0630506) (w 0x205408b8a7b02f6 0xe40758158813f 0x3742e588a48147 0x28c5e68aab0306))) (q (q (w 0x7e40f68891035e 0x97c01c809f004e 0xb0c09f8858813f 0x27c14d81f91036) (w 0x72c07580ac813f 0x2b6038807303d2 0x1fd43de896b1581 0x1634057ca971022)) (q (w 0x1cc28d828b112e 0x174c089825c81eb 0x78c07a8a9b08d6 0x27c01380ad03e2) (w 0x2ba056c07100e6 0x146c2c689b70226 0x9c0f481f100c6 0x292031c073013e)))) (q (q (q (w 0x218a052c1cb00e2 0x203c26d80af89f6 0x261207ac5c30f02 0x56c40280cd18a2) (w 0x3d45c940cd801a 0x2945d88255019a 0x2a6c28d81110b1a 0x72c0f1846b12e6)) (q (w 0xe4056828f00c6 0x1bc039809f004e 0x3ac053828480c7 0x2944e08b5c814b) (w 0x7940f3807100e6 0x8a41188bbc814b 0x27040178be6814f 0x2b620f880e805f))) (q (q (w 0x22f4299831f1241 0x18fc2f4878107d6 0x125405685bb0c72 0x286426d84fb06b6) (w 0x3361478bb1101e 0x1f1c01780a70b1a 0xa4052829f0446 0x18c0d681e703ca)) (q (w 0x2e22017c09f004e 0xa04518832b019a 0x22440f581af0146 0xa7c01c81ed163a) (w 0x64089800e80c7 0x2ec40e58a4d17ce 0x6446a40a38dda 0x29608981170502)))))) (q (q (q (q (q (w 0x286412185cb06e5 0x170431d85bb015a 0x291c5c4880f056e 0x88c03181f10146) (w 0x56c0ac828f053e 0xe401480a502aa 0xd6c4738a1880c7 0x28e27184e103fe)) (q (w 0x22f429a830b0379 0x19142e386290566 0x130425380a30c42 0x2e2440784fb1762) (w 0x29e2678c7f0d4e 0x12542e388a90565 0x2b62a6885b0c86 0x2ec42678c7f014e))) (q (q (w 0x29e5c4880f09f6 0x2b640780ad1711 0x19ec1d38649026d 0x2e2427d88c90a6a) (w 0x118c2ce84c2819b 0x191415980a303b6 0x33431986290b8e 0x2e2427d8407066a)) (q (w 0x76c1d881bc8147 0x1e0415985350a66 0x16ec321863f0b8e 0x1abc43880ad0146) (w 0x2ec427d80a70d92 0x28e23a8b89101e 0x73c03d8019001d 0x660e589c10f2a)))) (q (q (q (w 0x18c00c80a30051 0x1ec3e240a38072 0x1ee0d780390032 0x286451c81370bc5) (w 0x56c0b8817d1086 0x200453d8acd0162 0x1ec0e48815022e 0x1ee01c80190052)) (q (w 0x1e041cb88b10a65 0xae42df85c30fd2 0x2b639c87ba814f 0xd5c1ad85a31431) (w 0x11ac0ad813d014e 0x20d42678b56814f 0x2b405880a6819b 0x334082815902aa))) (q (q (w 0x2e244078bb109f6 0x7bc0f681c903e2 0xe400c802900f6 0x27c01780630146) (w 0x18344f34027804e 0x26da031c51b18e2 0xe40e58019014a 0x6423580628033)) (q (w 0xe44b9802f004e 0x6c45d86fe8033 0xbe52e8b88804f 0x294a03dc3c91325) (w 0x614626409f81b6 0x9c00d86d08147 0x2960c586e6804f 0x316a053c17111c5))))) (q (q (q (q (w 0x4dc29b405180a2 0x2b62fc87811712 0x233a06dc0bb15e9 0x14744da40eb82ea) (w 0xb34167820881eb 0x4be26787008253 0x1822099c49507ad 0x2b8415c41358372)) (q (w 0xb3c44d413b84aa 0x99c244413d859a 0x1fec097871508ca 0x103442e8720827f) (w 0x208c34583eb080e 0xe4426a85e101f6 0xb241cc871d075a 0x1c3438482cd0596))) (q (q (w 0x1c142448449089a 0x119409f86d30ff6 0x28ba09fc12f0e2a 0x19243458709080e) (w 0xb1c0be81890b32 0x259438e4145859a 0x19b40a2870d075a 0xe445e383a70176)) (q (w 0x179401c82cd0592 0x4fc09e861f0bde 0x4f43fd8704827b 0x25b44a5889e827b) (w 0x186c0948721098a 0xb241d383910bc2 0x1c1438e82cd058e 0x1a2c0b3870c828b)))) (q (q (q (w 0x171c1c084250276 0xe441f285e70e12 0x1c7416682cb0592 0xa0c375870512ca) (w 0x1b4c09f80390f6e 0x101c0978715027a 0x1c340be805a828f 0xb1c1d983ad0cda)) (q (w 0x18a4456405b8072 0xe440a387e9112a 0xa0c375825500b6 0x259438e82cd0592) (w 0x4fc01c87b70e0a 0x4bc38a813d0da6 0x16641f5870880b7 0x1c34324817d080e))) (q (q (w 0x17942f78391075a 0x4a4217861f0cda 0x1c140a2805b0e42 0xb244b287b70e3a) (w 0x1c5416682c70596 0x16e09f8039025e 0x1c02094c7e90635 0x16c097c71109a2)) (q (w 0x604107874e80b7 0x39438d413d88ca 0x4be09f812e81cb 0x1c4209fc91f0261) (w 0x1ae409784d1009e 0x279202dc70100b6 0x12c63d412f874e 0xa7c3d6404b80a6)))))))) (q (q (q (q (q (q (w 0x51628982e680a7 0xb9a0a3c3f9113d 0x1504250835f06d2 0x142c11482651066) (w 0x5bc328414d8ac2 0x3a0c2c70f0dda 0x72c039814b0bb6 0x3920c5c9c11122)) (q (w 0x140a072c44f0ac2 0x67602d840b0812 0x6720d3c44f04cd 0x21942298537060e) (w 0x37c3b3875f115e 0x5cc50941c38a5e 0x7564c3897e839f 0x9e41a582910f1d))) (q (q (w 0x18842e38577179e 0x13e432d84e502de 0x9bc101854101ee 0x15fc56d81c50dc2) (w 0x1ab43b4876d0786 0x158437b86790ec2 0x113401c846906b6 0x134402d844f0052)) (q (w 0xebc1d583ad074e 0x113c01484cf0752 0x9bc07b8a4083b7 0xe9c0ed87f70cce) (w 0x113c01483af0892 0x17ec0b88b4081ef 0x19044de80ff01e2 0x1de42c780970126)))) (q (q (q (w 0x13bc2758233052a 0x158427c822d0a1e 0x49204bc44f089a 0x25c278871b05ca) (w 0x69c36c86030d8a 0x11342b083a708ca 0xeb433f871f0892 0x2e242278029075e)) (q (w 0xa41d6876d0dfa 0x25e26880f7089e 0x19e2078cc55025e 0x25c07880170a32) (w 0xe9c1d780f709a2 0x272204bc44f0052 0x112451c8449002e 0x3de27c84f081e3))) (q (q (w 0x1e2097c449026d 0x1134581833d03f6 0x272203cc06f02f2 0x2c1403c81db88ca) (w 0x4b203cc44f0892 0x7ec26382e706d2 0x272430186c5093a 0x1e422684490e1e)) (q (w 0x1e62278029025e 0x24269812506e1 0x113c226857f03d6 0x3cc116871a824b) (w 0x28c43158369011a 0x4940e681e10fa6 0x272430188930d8a 0x1e45828561074e))))) (q (q (q (q (w 0xa4224812f089a 0x224c4e44079889e 0x1cc038857f03ce 0x1134224844f0ac2) (w 0x224c0f084d8811b 0x1e425c89c90c06 0x4bc2268561011a 0x76c22780290892)) (q (w 0x112404b80f1025e 0x272203cc44f0052 0x25c03c808d8072 0x146439940798892) (w 0x1ccc1378090812f 0xa42248729075a 0xa545da40f1889e 0x1b5c0e282030a2e))) (q (q (w 0x31541e18adb0afe 0x113c01486bd0e6a 0x3ce226803908d2 0x3c42a084f917f6) (w 0x1ca41d68733012e 0xe9c03c80910dde 0x113c01484490ac2 0x1c9c01c8a2680f3)) (q (w 0x1d4433a8519089a 0x1e43a383ad075e 0x1134224844f0052 0x41434c4079874e) (w 0x23dc3c184a90532 0x17dc206856101f2 0x1daa04bc5f50bd2 0x13e43f18827111a)))) (q (q (q (w 0x15442a5828f052a 0x17dc31d85f50bd2 0xad41278b6881e3 0x86404b8827051e) (w 0x251c07885ff0b8e 0x25e2068451013a 0x27a44f5824f0895 0x2744a380970fc6)) (q (w 0x25e2ff85c708a2 0x114c1d387e11609 0x113c04e8947012e 0x1cf204bc40d08a2) (w 0x11943d040f18eae 0x42e20d810a825f 0x296a0edc4d10cf1 0x31540f2cadb110a))) (q (q (w 0x61c03c41e988d2 0x7461b899101e2 0xf0c39e857f038a 0x114436386ad089e) (w 0x10340f486e1099e 0x11a462a81d513aa 0x2520f4c05b0e96 0x243431e40958a42)) (q (w 0x8260d6821a83d7 0x29a2106c1731751 0x2d6422d421182b6 0x86e223845d088e) (w 0x15ba10fc05b0ad9 0x16c3fe422b80b6 0x8d602d85d08467 0x140211cc05b0ac9)))))) (q (q (q (w 0x16c4ba424180b6 0x92e02d8b9c8487 0x6da07ec05b01f9 0x16c00041b780b6) (w 0x93602d83e28003 0x294200ec05b0039 0x112452c405b822e 0x99e2248a5684bb)) (q (w 0xdda140c451128d 0x153c1764285889e 0xa2e1e6846e8513 0x5a14cc5211125) (w 0x1494104429b8072 0xa7e29288868413 0x276a02dc00300b5 0x106c42842af8a52))) (q (w 0x98c04c835e8587 0x1ffa162c7310d7e 0x2a7a163c9d5035a 0x9d440786e90396) (w 0x1f3c526880e84eb 0x86413a86e50eb6 0x4eb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416862474357566423046),(2,1040454120945950835),(10,14564114486),(11,136904970133618),(12,127007955837043),(13,1135009371148263485),(14,156547503123606954285140045239261426106394),(15,12214255649),(16,126456052449450),(17,74357129242571347149774963),(19,1135012671697158205),(20,14362787926),(22,123707273224246),(23,128658364178552),(24,9335047882586253582369),(25,15436529718),(26,127008559538291),(27,65289410679054060817121415),(28,15503974515),(32,567608602161276519391595796357003050434577),(33,127008559775859),(36,37783175050993312446734415),(37,56825823015510043947835531),(38,1067481220227973290),(39,15503646835),(40,13624541323),(41,102814874550386),(42,626468390340871114055342456947),(43,8486502173637977514081),(44,4766915968430546500521529831440523),(45,106665178488971),(49,136904701657302),(52,1053962170041901149),(58,129208119910464),(60,122608432889945),(61,1108009217821393049),(62,7379490350989369811084),(63,986406528176316550),(64,93702598165047054264844328),(66,846853145309220565352855535686),(67,2028471242300489109506482273075206),(70,123160268529760),(72,1008923974476439630),(74,1058472916428152946),(75,4746655842957007361353084870336603),(76,1108001519159402643),(78,15503646784),(79,135254360121479),(81,66496713050082214595928203),(82,856729468851422489244722987090),(83,122056328028299),(84,14362001441),(86,106696854220017049692463160),(87,13873000950870357991480),(97,135252212392083),(101,135252212392071),(102,1135035759427330109),(105,1035948325248360595),(109,11437526309087280939033),(112,9150287701274698194977),(114,9003029044096224927858),(116,1597547),(117,12953452701),(119,9150593972439249518625),(120,8486511197880870289497),(121,623989184129412497740726386753),(122,16711901399),(123,1108009765093417074),(126,14942272559708702466054),(127,84672664223889),(132,126453636219014),(133,309521584070576445756839034909),(134,15436316700),(135,16644882552),(136,16577380406),(146,4807512977707715034689579489804402),(148,12655011417952782385177),(149,8265006138415385100321),(150,1058452576872317062),(151,1058472920991899762),(152,63144820787425168969048615455581233184),(153,576917841703399128648537866269),(154,472934040799076358),(155,1117021365481447511),(156,990879889489084556),(157,96723400680084068257685536),(158,1108014716453052530),(159,4237620758467613838740568924691081802153418784),(162,1121531011081502914),(163,1139540462795317403),(166,616561545222307191097082224754),(168,58638805916562365965541518),(175,15939103901042480971832),(192,127005942538354),(194,1008913531800780833),(195,12953297049),(196,1013431974969450649),(197,8670974120176542367858),(198,8043645193032022056987),(199,1013429227599626264),(200,12953264273),(201,1139534413803233425),(202,52177188911502288994206703165536436283),(203,9150621010532305518689),(205,3911160127781303812106),(206,307044495029306098179413598280),(209,1819518574713471015),(211,124259780747378),(212,15436283928),(216,11812429963),(218,14362820694),(219,15052993577442018517068),(221,6368961373795883989433495803322417),(222,3874275662226704924706),(223,9298023790046486437952),(225,4193019256771607409588994902262042270351228953),(227,12618117929805699014681),(231,8191061516341776359566),(233,15771771019),(234,139103993348314),(236,122060220399751),(237,126454038388760),(238,1139537164663242968),(242,129207784652987),(244,569519823729318576528397443151),(245,284745856257174233466464870422),(250,626472924587480438007410393240),(251,1581235),(256,1008911879446323233),(258,8671010166015588909170),(259,127005405356167),(260,127005875134578),(262,122056328036497),(263,12282388594),(264,118208037281825),(265,12550824050),(266,12013690994),(267,1008911880117420065),(268,102816619585650),(269,1013428126678778013),(270,5030641767175100402926440936857714),(271,1823976541990764550),(277,1841990940500246534),(281,1747451636638908488),(282,1837523629186318408),(284,1751918947952836614),(288,4427745561524495286344),(289,4021867635813772754988),(293,15053106169082507141192),(294,14315123814493904920648),(300,1108007568621101251),(302,123707340308633),(303,1581239),(306,136905708339389),(307,15100756113),(313,9335169523211801641112),(314,1135009922716500082),(320,83569393803297),(321,139102583791803),(322,118208238592135),(324,1121522766153703624),(325,1139534415481462988),(326,1761467),(332,8671010163816297185394),(333,136904970133727),(334,1121523866068074662),(335,8338910223695510388850),(337,67706930105748257946779681),(340,7932964730795029831744),(342,130872713745144500380434487),(343,127005875159175),(349,1099002568859426930),(353,309520072249075010235386822685),(354,9187586554076820070514),(355,138555176706172),(364,12618009843415447429145),(365,299616551934913580619228512281),(367,37783211994006760236449824),(370,4766943206740143849328799751651442),(376,123157517303862),(377,1040451924875460755),(379,1040451924875460722),(380,569517102982069618609310728327),(382,126457260597382),(392,38386002113461326630566613891157147681),(401,12175328513094859710474),(402,8670983144970533838963),(407,1008911880117485601),(412,931005870987166365753912754266),(413,129207784546474),(415,990878239617589387),(417,9150449853955188408377),(423,1008889883777048600),(431,981904030141407378),(432,846825948315481241548315213846),(434,120410819158130),(435,702645114417717281),(437,106663165255814),(438,37782326473739374294351901),(442,4990042282019808936601927029932147),(444,5792975780659187466264),(449,1044956624149086402),(453,41875712459469585054825261708742418511),(455,3579439765654531617179110517549393493321203744),(461,119861331779735),(462,15772262576),(463,14429659281),(464,684613669787197518),(465,1108004270018969750),(466,8265123215508995792923),(479,1013429227600052418),(480,1121515618656944322),(481,129208052793483),(487,1121523315909501042),(488,1013429226861772953),(490,6862891440529069260833),(491,309521583664748076135027572765),(499,8486484127351483146333),(500,38884340917427581238689006064270499872),(503,1013428127350145057),(505,1004403332486447218),(507,6490985159134950370192605347315744),(511,67103500542411981167607923),(513,122056328003723),(514,67103463626397585247453299),(529,1121520016971808928),(531,15101288605),(533,16980336845),(535,37783396492984790827851801),(536,127008761233591),(540,1581209),(542,6288101630491383426676629151612953),(544,36574286156377732552253472),(545,842273746773524594),(546,12953518233),(554,121510599082160),(556,139103322177693),(561,194620672491619),(562,129208120270962),(564,15436898419),(565,15705333875),(577,74962403881174953736159346),(579,29319845736440270149992480),(580,15503966322),(587,13909362977973501091862),(588,1621353597059530792),(590,15503794321),(597,63144090313623758366330402801736433681),(598,309521584070553915114050027549),(613,999899733328896147),(614,44131105699797613446176793),(622,41875712444584986988392238206501191712),(623,1022573837773095336522956595222),(628,36574286124867380379582496),(633,1108019662846050418),(635,1013431974969606304),(638,13872496542212319518776),(643,139104933027954),(644,96718677800160054364004384),(645,16712114290),(646,1139540463198052466),(647,16980549746),(652,136903694426226),(656,16577781874),(657,16577650802),(662,9150697576126098096243),(674,1121523865061097589),(676,849264650346164774728439889952),(681,122060488835211),(683,16711925874),(684,139104932954332),(691,1900737),(693,64475265903537215234865257122017591328),(696,1842027226129039394),(697,999887088743727243),(698,2810167),(699,3547451),(702,3219733),(705,3449113),(706,3547417),(707,3416349),(708,3514653),(712,126456051654710),(713,963220717485135060304172531784),(714,14899667058),(715,3186983),(716,1013430325702033561),(723,8486466127797655748697),(724,2892087),(726,3449143),(728,3547447),(729,3383611),(730,3416379),(733,14020088512500852293692),(734,15705358563),(739,3547457),(742,16577749175),(743,16712024297),(745,124804368777350),(747,842273745968218226),(748,3187019),(750,3187027),(753,284755528881373903497283764246),(754,3514711),(756,3383643),(761,80273610948643),(765,3514721),(768,1035908187906162790),(769,8671010168767589179506),(771,1010270902270517682980631920690),(775,1008911879848075288),(776,12953551001),(777,4543789635498434097596882393235481),(778,12654984380961251581974),(779,702641815480746012),(781,3416435),(786,8265006138415116664865),(787,1116972981198831736),(790,135797337276502),(791,1053922586415644778),(794,657604719695413264),(795,11585118278274758623261),(797,3416445),(802,3383667),(804,123709823844505),(815,12886401088),(830,1062978720179241074),(840,139103993340123),(848,284752808613717738307371589657),(852,9187491980682326179997),(863,136903292018802),(866,129208120131698),(869,1058473471284658290),(888,1108009767442727026),(893,52177188911502288994206700416757366843),(908,1117016414861140025),(914,106390084357094681826557981),(920,136903694671986),(923,930978063257944152151251673116),(925,1666451723256750181),(928,1139539912972378227),(929,136904365793394),(930,15237447501882203758617),(932,130874890816799388060811296),(935,1108009765563678834),(945,16510378098),(951,15436611648),(952,136903292051570),(955,136904365760626),(958,9150621011629736468569),(960,3449209),(962,1135031908989550671),(963,309521584070549423609117614102),(964,309521583664748077784295014425),(965,3088695),(966,37782916774043986778521632),(968,12618009843414642122777),(969,15839617219),(970,129205166981262),(971,1004409381813690506),(972,15100723345),(974,11437526296992653131814),(976,124259780763762),(977,2629947),(979,123708011364494),(981,16980467944),(982,103366643630194),(983,1139539913509388492),(984,139103993348298),(985,1013431975439237273),(986,309521584070576447957808676896),(987,15503966423),(988,75264709114053753524732088),(989,1116998272919207993),(990,1134987380043858044),(992,13023964301730452537376),(994,128652659474566),(997,981864992377716826),(998,37783396492986989851140125),(999,1134987379708313724),(1000,864771402066083904),(1001,1008886590141939808),(1002,837749804301860922),(1003,837755852756664378),(1005,3383607),(1006,36574286084320138514333728),(1007,309519768837001462063827255318),(1009,15704997946),(1010,1135043453391888462),(1011,3449175),(1012,3383639),(1014,819735405792378934),(1016,70730240842016305963909226),(1017,120408805474451),(1018,102814740168732),(1021,1892567),(1024,122056529363083),(1025,135256306376818),(1028,29319845722916825407553568),(1031,16913350780),(1033,1108003716169121938),(1035,1108007568553828502),(1036,136354878693581),(1037,12953551032),(1039,136903694753906),(1040,9335110970919355957363),(1044,12765664863547799822362),(1045,6973621448971180490896),(1046,968379483135492160),(1048,1135026959375114318),(1049,122609640906866),(1051,135255433961638),(1052,37783396411922745173434393),(1053,15436791894),(1054,80273610948686),(1056,14564270256),(1057,1135030266030686301),(1058,1441897),(1061,120407060586646),(1062,118208037339289),(1064,37783211921949166198521888),(1065,571983612040409045366091284506),(1067,1008911879311573025),(1069,37783396497499936803749944),(1070,139102986150002),(1071,122056126701703),(1075,8634085111984552419361),(1076,1933361),(1077,86321931640974),(1078,55616491349509745386061958),(1079,135797739929686),(1081,13651153631026661179442),(1083,1761394),(1084,1053944578527314058),(1085,1116976274834137143),(1086,15827824379233628250182),(1088,135797739798606),(1089,37783396492986988307562525),(1090,129207784136843),(1092,9150593955393597546551),(1093,8338910223695779127410),(1095,139103993348266),(1100,1116999922856960055),(1102,4464634531228745654297),(1104,1053944578527420558),(1105,11585073225236054728730),(1109,122060489121946),(1113,1139544860908855483),(1114,1396207697464320022),(1115,105564995059728),(1116,1013431426891710658),(1119,136355281420488),(1120,16980467905),(1121,1121520016837673154),(1122,136905708339416),(1123,13872496542762007986201),(1124,113643639274792352479641625),(1125,15771943051),(1126,684627416971264024),(1127,12953452704),(1128,74961702850856956909060248),(1129,118209782366265),(1131,1933457),(1134,120407261945991),(1136,9335169520462686912706),(1137,122056529387659),(1138,37783396492986988307603485),(1141,16711999664),(1142,869298094524833945),(1144,36574286205931623916429337),(1145,1135044011000389853),(1146,2880342351894699334834249099640858),(1147,12765709902292852490266),(1149,8633941003390794833979),(1150,122056059568273),(1151,120407261945998),(1153,693638465322098827),(1154,1396214294534086678),(1156,8043748796172604653703),(1157,309517654397557380915957006361),(1160,4612122915974116999197),(1162,1121530462130856089),(1163,122056327962651),(1165,97024930938033243708383254),(1173,136905574113496),(1174,554664240915659589030952181856),(1179,15436562490),(1182,129758144512075),(1184,74961702850856956573515928),(1185,15839133801),(1186,122056529330311),(1188,16712040679),(1190,138554170466505),(1193,124806851911818),(1196,7896075761092322623542),(1201,616568497505077240885111349426),(1202,16711999710),(1203,63145348291007673556275872826944610333),(1204,4990044759108075033841701747089430),(1206,1139539912905294018),(1207,873795096142897298),(1208,856757873700763987041237721114),(1209,15503966391),(1213,8634085138375918829601),(1214,74357424408490929508499599),(1215,16980467932),(1216,139103993299149),(1217,29319808829438023770046493),(1220,4990044759108075033841701679734806),(1223,2015447),(1225,1108004270019068057),(1226,1139532215182966941),(1227,864776895597092923),(1230,1139531665427153084),(1232,16980345017),(1235,873796744135131270),(1237,129207784661197),(1240,37783211944482009621430304),(1241,299610809352780439751368302624),(1245,15839469769),(1249,1139534415212855456),(1251,1112518315006836906),(1252,15436873824),(1253,999905780642816145),(1255,76473228605323876575412256),(1256,549703411785715595456784941120),(1257,2015451),(1258,16913318012),(1259,139104597278925),(1260,135252212498582),(1264,916113412467674390415538610231),(1265,1121515617918664857),(1266,16711999704),(1267,136905708208329),(1268,11806479192865622130720),(1269,11806479192865622065184),(1270,139104597278907),(1272,16980467817),(1276,75264155229773255257055264),(1283,16980467888),(1288,12618090910408166268950),(1290,12618090910408166268998),(1291,309521584070535900715876286496),(1292,15705260122),(1294,139104932823228),(1296,65288156192370657376477319),(1297,871585959134110364018242494496),(1298,16711925943),(1301,12953321617),(1302,999899733328863374),(1305,74051171000361621890990112),(1306,15704965174),(1307,15705293015),(1308,15705309280),(1310,11141259406),(1311,1917143),(1313,1116992773347090489),(1314,100065222598710),(1315,129205167079578),(1316,15101296800),(1317,14020088505352482938909),(1318,129205167079563),(1319,1116979029653635192),(1325,12550619275),(1326,16711999681),(1329,8264889031081178890382),(1332,118208238690451),(1334,5608490317826732245016),(1336,76473561110659443088392348),(1338,11437499272096421175334),(1339,8634085138928023609435),(1341,963870386017198219),(1344,122056529354887),(1345,120407261913235),(1347,837748702038319162),(1348,102264245854266),(1349,8043618173639455875207),(1350,129205569806478),(1357,9076838540038198575238),(1358,15704121379),(1359,12550873258),(1362,995415378779332754),(1363,123157785739322),(1365,12953542809),(1369,123705327009934),(1370,16980467857),(1373,8634085150470546735193),(1379,14429667463),(1380,8043428983966091452445),(1381,1008911879848984609),(1384,1116971880478941263),(1385,136349106503777),(1387,842261101517365390),(1389,1058470171877269642),(1390,129207784521915),(1393,128649974784017),(1400,129205166858375),(1401,139104597401788),(1403,139104932823197),(1404,9187460452737296728210),(1406,9150548933144977547322),(1408,15101264032),(1409,1062978719844090060),(1410,1117015867252736089),(1411,37783211921949165929889821),(1413,136354475409528),(1417,999887088743792779),(1420,128658296356943),(1421,1008911880116879393),(1426,16443596987),(1430,138548129792097),(1431,15101296785),(1432,1008925627905581208),(1433,85771571437596),(1434,128655344140454),(1435,135252279746707),(1436,1035907085978312783),(1440,871585959133831136440144814112),(1444,106664910053514),(1452,8302030247998388715677),(1456,11409694862),(1457,123709487841433),(1459,103367622207080622914215958),(1462,11437499272096421175318),(1467,96722736412686113875361824),(1468,16980582593),(1475,12987070831177367224352),(1476,16644915320),(1478,26296534901072137126412313),(1479,94911671576630870917136428),(1480,1392785),(1481,11806461178467179749408),(1484,777520042916010807289908232247),(1487,8486340029207381065789),(1492,122056529363089),(1493,1751956332824813574),(1495,129207784308875),(1496,15705047104),(1497,122056327962763),(1502,136905574113464),(1504,1053968766440915078),(1506,11409694859),(1510,1581216),(1511,11806208971389213605905),(1512,1581089),(1517,1917123),(1518,11437274089915626496022),(1519,9335110970367250391098),(1521,981904030141407387),(1523,15772115098),(1524,12987052816778924843040),(1525,106394769987741230205435936),(1529,616568497505045712391198146712),(1530,128653061644312),(1531,15704719384),(1536,71331087906225955992436768),(1537,1062978719373934731),(1539,981870485908709403),(1540,206716307021912),(1542,135255501365443),(1545,14966014030),(1547,702640713217089569),(1550,113643491624268673533354039),(1552,720660613043462279),(1554,37783396411919996394274845),(1555,16711999683),(1556,7084369463005371957271),(1557,111829881506892948957519927),(1558,139104932913357),(1561,1116976276981882958),(1562,9150422813660022513722),(1563,8486484144393913065499),(1568,1134992874514653262),(1576,8302034753795629908128),(1578,1917158),(1579,15705358442),(1580,16980385997),(1582,129204428611723),(1589,15839289450),(1594,9335151500016058122428),(1596,129207784661131),(1597,56825306493165181198278796),(1598,9187586568370605482154),(1599,1116998272918601785),(1602,999899733127544985),(1603,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28f2164c17d0b31 0xc3c015406d80da 0x11744a0802b862e 0x24dc3c689d48597) (w 0x101c167c76f059b 0x12fc015825f08ae 0x56c0f882e11606 0x7b415784690596)) (q (w 0x16544ec851f0a56 0x11240d580730f2a 0xac01f82f88057 0x276429582af00da) (w 0x1cc55981ab00e6 0x1654157846903aa 0x26ec45f402b8892 0x7bc22b83ff096a))) (q (q (w 0x2764295851f055e 0x16540d580730056 0x89401b403f8892 0x1c13083d1048a) (w 0x12fc16740378356 0x56c0ac83f9096e 0x101c45c80370596 0xac1928691007e)) (q (w 0x2764234851f0a56 0x1c12f8595055e 0x7b40f887950892 0xae06a81ab00e6) (w 0xde13c804504f5 0xfe39982570ce1 0x2b2a022c4650e9d 0x37c228815b179a)))) (q (q (q (w 0x24c02186c480db 0xdac3e8814f02aa 0x1bb403a8c5d040e 0x1bc4678bb10ede) (w 0x1d6036816d02b6 0x7ec03a88cf0d11 0x1b40b6816102b6 0x8140f3829880db)) (q (w 0x4045348153006a 0x18d4541886b0182 0x19f409286c480eb 0x1c40e6803508ca) (w 0xd43014093814e 0x24c03a8a8111ba 0x133c268865d0cb6 0x183c10b815b10ae))) (q (q (w 0x1d62288bd100da 0x2a040a981010ba5 0x85c23280390126 0x2a044e8412582b6) (w 0xc443018a9a82c3 0x15842278035040a 0x56c049884b02c2 0x1f42092c125042e)) (q (w 0x49406280c10126 0x1d40b7876f1762 0x11445e8860f042e 0x1bc4173407580da) (w 0x3c10a849d08ca 0xe741038561006a 0x2e440fd89cb039a 0xd404a40c58dda))))) (q (q (q (q (w 0xd606088fd01fe 0x1b1401c89170039 0x1f2c16a86bb0daa 0x1c1c0e281cb035a) (w 0x2e4451e88ff001e 0x20f42f9806f073e 0x74c23a84a50c2e 0x76307815b006a)) (q (w 0x59c00e81fb040d 0x1144036860f018a 0x1d8a00ec15b00ea 0x56204ac00f0a42) (w 0x2c405d866f000a 0x2784455870a800b 0x309c503871f0f9e 0x9fc26780f90e2e))) (q (q (w 0x80c2d585b50c36 0x17ec5a040c5907a 0x1f4c38b8c270f62 0x133c2dc815b02e2) (w 0x9fc0ab8ab311fa 0x1405d80f90cde 0x784062823f0162 0xb4c2e981c5034a)) (q (w 0x16007883d0406 0x21e40f684d3096d 0x49616982d1091e 0x174c09280430009) (w 0x1f543f68095001e 0x2264222866e800b 0x10e38f824f04ae 0xa5433786110dd9)))) (q (q (q (w 0x2db442d80bb051e 0x1f3c27d80c50086 0x12fc38f84950f62 0x2cd42e982d3096e) (w 0x20dc24785610a36 0x71400281e703c6 0x3c3ea82d10ba6 0x1e2c2984005846e)) (q (w 0x96405883a7047e 0x1f3c27d844f102e 0x69461387b10e3e 0x303424987c5092a) (w 0x80c00281b50a4e 0x1f5416982d10ba6 0x10c435d4005801e 0x3c16885d3000a))) (q (q (w 0x72c3e24005812a 0x300a002c109000a 0x3441794043839a 0x3160068004812b) (w 0xf9a092c47709c5 0x74e41889d509a2 0x78645187a31725 0x1b9c61a82db0cd1)) (q (w 0x8961558af2842b 0x96615589951339 0x886116822109e5 0x9fe534844f1259) (w 0x1a2209ccb590271 0x5761b3864f02ba 0x35c0ad844f1289 0x113c47e821681af)))))) (q (q (q (q (q (w 0xabe5e8832f0192 0x9fe157815b04fd 0x2f4406482811059 0xb2c22788fc8597) (w 0xb2c14082a88597 0x9fc1578bd102b6 0x9fe157844f1766 0xa8a01ec03d00ed)) (q (w 0x2c4c5e880d70422 0x2b2c064815b089e 0x1de157827f17a2 0x205c03d816914d9) (w 0xb5400586ed0ca2 0x35c5e8844f071a 0x40c03081388423 0x18426687d080c3))) (q (q (w 0x29a422f83c9031e 0x35c5e8815b086a 0xf240ae818e80c3 0x56c227845d17a2) (w 0x4e403083ee8273 0x149c4e38bc080c3 0x2c1698211000a 0x56c09c8a6900c2)) (q (w 0x2e42030c07701ae 0x35c0688139800a 0x34603080770f32 0xf141df805f0079) (w 0x35c2278b6308ba 0x3440ad80670016 0x4e201ec07700c2 0x113c1428a691766)))) (q (q (q (w 0x23743f8405f82e6 0x41402d890280c3 0x18bc0378ad680b7 0x1c5c0828c2100b6) (w 0x31ec552883280b7 0x1da401c80ab0146 0x18bc5d9805d09a2 0x1cbc07f80c100c2)) (q (w 0x40c080862e80bb 0x6bc58c405d80ba 0xc035872f10f2 0x59c34c805b00ba) (w 0x114437c897b10ce 0xa94001c03d02b6 0x9ac0fe82bc80b7 0x16e001815b00b6))) (q (q (w 0x16e02d806d0cf5 0x19740b588ed0cf5 0xc152800300b6 0x19740b5867b04d6) (w 0x197202dc00300b6 0x16c34c81651456 0x197202dc15b0006 0x9f202ec19115c6)) (q (w 0xc041ca40618956 0x19e20c824b036e 0x3152035c4fb09d1 0x19ec1dd877313ca) (w 0x1da203bc3a700ba 0x28e39784d114ba 0x14840d880510809 0x24268876903f2))))) (q (q (q (q (w 0x14651b85630e5e 0x13e42d889050905 0x34622984e90bfe 0x1b8a06bc1150801) (w 0x1dd445985b116da 0xb6421784f90bce 0x19ec05d8257113a 0x3fe12f86c900ba)) (q (w 0x6bc08d80731141 0xd5c20080d70c5e 0x28dc39f805101fe 0x14605187730912) (w 0x114c27484df0be9 0x16c2448051080e 0x28c3b9825700ee 0x19ec51b873f0176))) (q (q (w 0x315c12f86c900ba 0x16a406d4051889a 0x2cd403481a508a6 0x1de0fc828301d6) (w 0x1dd42b384950f11 0x1443a6825700ee 0x1b2402e867b0e7e 0x1da4017805b04be)) (q (w 0x11ec5d5402f89a2 0xc2400881c1049a 0x39c06d8be90a6e 0x16142d885f50c52) (w 0x2ec0e385e70fd2 0xbc397401184ae 0x14744c7402f947e 0x2aec33d83bb0ee6)))) (q (q (q (w 0xbe228802f00ba 0x230c3dc822d0a79 0x17626880f080a3 0x24426889e501e1) (w 0x28e2278b05074e 0x15840e58b2518f9 0x28e22480a281af 0x285a075c039021d)) (q (w 0x20e44ea40f1852a 0x1dbc0ea80ff83a6 0xe42348c55126e 0x2932081c0eb04be) (w 0x11a462a8adb0416 0x40e04681030072 0x40a09cc25f0cbd 0x18545084103889a))) (q (q (w 0x59e26881e882cb 0xcc0ea825709ba 0x3ac01c846918aa 0x3ae04681030146) (w 0x40e17481290f21 0x3aa094c3470d41 0x1b404640eb889a 0x1f045c340eb81d6)) (q (w 0x5ce104829e82d7 0x113c0878b8908ca 0x64612d89ce831f 0x6041108aa51341) (w 0x15840c88c550412 0x5ca0c0c0a3089e 0x20e20b9c465089e 0x64636b87351062))))))) (q (q (q (q (q (q (w 0x203a07fc0ff126d 0x3fc0b98a19012e 0x6ac3fa41b18302 0x29344a984430bae) (w 0x25c50c41b78432 0x9d448881b718aa 0x96c0d8888b0302 0x28c227818f0272)) (q (w 0x158409e409781d6 0x25e2268096827b 0x4f651c813d1391 0x4f204bc0eb012e) (w 0x3ac04b813902da 0x4e62328968812f 0x43c09ec46503a9 0x1b9c0b5877b1712))) (q (q (w 0x290c07580a30ea2 0xba40084181812e 0x2ec23280119312 0x158435a86df126e) (w 0x273a0c7c44f0052 0x2ec00841b18146 0x64407f87850ece 0x63c0b581b10d9e)) (q (w 0x113c01480a30ac2 0x119408189888023 0x1b0426880bb0e96 0x28c2b080110e4e) (w 0x290c227802901d6 0x1d12008c181012e 0x114c06885f506ae 0x217403440d1889e)))) (q (q (q (w 0x2ec06840ff880e 0x5ac4078a3501fe 0x6040088a190fc6 0xa407580a31486) (w 0xafa008c44f012e 0x7e40fb87a1008a 0x1bf4087804588ca 0x158409c40ff8ac2)) (q (w 0x1b1c097881a8207 0x95c3dd86bd09a2 0x4be04b80eb049e 0x1af426880450d8d) (w 0x67209cc5610d6e 0x2e1c60488c70612 0x17d431480e708a6 0x1e442f387e90b0a))) (q (q (w 0x9dc47b41818176 0x12fc1a4823b0aa2 0x1cb42d885e90c76 0x17fc2fa85f709ae) (w 0x1e245c3849508f2 0x7e446089d503a6 0x60417481030ede 0x113c01480bb031e)) (q (w 0x1344022874a831f 0x4e40c787270de6 0x28c2b080ff025e 0x3fe008809701d6) (w 0x34403b840d101d 0x28d45d880bb04ae 0x4407f8a191712 0x25c01480eb0146))))) (q (q (q (q (w 0x2e1c0e14011889e 0x170c2e287810bf6 0x3fe23281a680ef 0x1dc5bb412f821e) (w 0x28c2b081b10ec6 0x3ac008812f1486 0x3fc3a54077812e 0x1dc07fc72709a2)) (q (w 0x1eb203bc01101d6 0x1034082880f0542 0x28d405d80d100d2 0x290c03b8a191712) (w 0x25c01480eb0146 0x1ada03bc011089e 0x3ac09c418f92b2 0x62a09cc077012e))) (q (q (w 0x40c3b781f90786 0x2ec12b818105d2 0x3ac051812f0272 0x4422780970052) (w 0x29dc0c7412f80ee 0x29dc3bd41398d6e 0x203a0c0c6fd0506 0x3442068bb10506)) (q (w 0x4e405d818104ae 0xa407580a3025e 0x1dc008844f012e 0x286407580fe80ef) (w 0xa62008c01100ee 0x16c406d8603034a 0x40c17481c70bce 0xa405d80779392)))) (q (q (q (w 0x28e43618257089e 0x3ac05180110eba 0x1b4008c44d012e 0x3ac051807681a3) (w 0x95c22780290176 0x4400f80d10eba 0x34451c844d012e 0x1d2433440118892)) (q (w 0x134401c867880ef 0x11940ed40978ce2 0x25c338844d03aa 0x5cc33c40d18022) (w 0x25c226867109a2 0x1dc2ff40eb8022 0x3443408b8702d6 0xd3c33a80eb0f76))) (q (q (w 0x19ac224844d0cee 0x1de008866f0146 0x25c26880450cf1 0x19c400880770ac2) (w 0x19c40088bf50022 0x26457c40118022 0x1cc435f82631662 0x116008844f0ac2)) (q (w 0x258a03bc4651471 0x98c2858777041e 0x158416240998ac2 0x2f7400a40d1889e) (w 0x884279854103fe 0x16b43f3839306ae 0x4428580a30ac2 0x291c5f180d681d7)))))) (q (q (q (q (q (w 0x84c3b887430b7a 0xff456e40d7889e 0x1243a540ff97ce 0x9dc2b5404989a2) (w 0x11c27382390002 0xb6405a80b908fa 0x284450a84871052 0x1a9c609872d06b6)) (q (w 0x191431d873b0092 0x17dc2e387e90bd2 0x275422985ff0bea 0x113404681d503a6) (w 0x20ec62a876f0892 0x113c01c84690146 0x113c04c80288003 0x26400840b58022))) (q (q (w 0xae40f888408133 0x3ac1be85c307be 0x14fc05d82530442 0x173c5d88a35118a) (w 0x113c2b0850b002e 0x2640088449016a 0x275c0a640998002 0x15842858803089e)) (q (w 0x8a45f940b5943a 0x113c2b080b515e6 0x5205ac0110a16 0x18ec07581310176) (w 0x17fc2fb85f90b8e 0x2d44ea81d308a6 0x272402280d7126e 0x31543b78449089a)))) (q (q (q (w 0x113c2b080991076 0x600080110146 0x1b4008829b1471 0x272200ac4490002) (w 0x400a806d0892 0x158413681f48003 0x4200ac011089e 0x1c9a022c00114ba)) (q (w 0x1240e980bb0bc6 0x54046803313aa 0x412f80290146 0x562268045089e) (w 0x2cc4401814d1035 0x158440f850b04da 0x540008011089e 0xf7c1b284f2808b))) (q (q (w 0x207c28581f71082 0x158400a804503f2 0x11240008011089e 0x25c000c00117a2) (w 0x5400b8bf4802b 0x6a400086710022 0x87c2cd40018002 0x2db415881ba8023)) (q (w 0x5e4ca8af6802b 0x16c42bb801513d5 0x1e5c00040158b8e 0xb4c00284bc808b) (w 0x32c022800d801a 0x11663c80010ac2 0x150c2a084a10289 0x1584381826f13c6))))) (q (q (q (q (w 0x1c006408d8002 0x5c442182ce801b 0x12e40f8814f097e 0x1c40e68baf110a) (w 0xe2c41e40978002 0x75406380c3012e 0x113c0da803908d2 0x11400085610196)) (q (w 0x1372022c03908d2 0x7540b3873318fe 0xe4234804500f2 0x11622680391392) (w 0x23441e81cd0675 0x25c02489c8812f 0x2cdc1138915074e 0x32c06382c70492))) (q (q (w 0x6d4000856104d2 0x12623481d5089e 0xd6c263893d090d 0x59c393808d1062) (w 0x113c0da846903aa 0xe402480791392 0x792022c44d008a 0xe4234804501fe)) (q (w 0x11401c8c54808b 0x2214006800e808b 0x32c0618201029e 0x56c01c84690ac2) (w 0x315400080c7008a 0xe7404640498072 0x7540fd80f30fca 0x11343b781670e4e)))) (q (q (q (w 0x11401c846900ea 0x272401c8c550092 0x2c00640398072 0xe62248038801b) (w 0xe2022c1870001 0x91a01cc0010872 0x15840d68261041e 0x2ef2024c0390002)) (q (w 0xe4000826f0a16 0x25e01c813c811b 0x2e2403488fb1365 0x1a65d88a350fc6) (w 0x12422781b5012e 0xb9407b85308133 0xe4417486cb092a 0x1b143018357014a))) (q (q (w 0x1fa42f4878108ca 0x114c2fa85f900d2 0xe43b180991086 0x1e422781b50ac2) (w 0xd5c36240698092 0x1fa42f489711472 0x1d1c36e85bf074a 0xe403483f70e52)) (q (w 0x12403c844f036a 0x74267800280d3 0x28e401a812c8007 0x85c54581fb0006) (w 0x1d8c034815b1636 0xe00085610072 0xd6037886b02a1 0xae40de8a9d0d4d)))))))) (q (q (q (q (q (q (q (w 0x17fc14880ad0b8e 0x1f8c22989b304aa 0xbfc5d88b89146a 0x217412c8097080e) (w 0x6d403c800308ea 0xe40248763089e 0x79c43540698ac2 0x180c14c8205001e)) (q (w 0x1d8c000844f0126 0x5aa049c5610072 0x28d43f18a1904aa 0x24c5d88b89101e) (w 0xc024807900d2 0x24e0498a3880d3 0xaea034c00300d2 0xcfc02584810462))) (q (q (w 0x7ec51e81d109b6 0x7403a806f16c2 0xc00080ab0072 0xe001809300d2) (w 0x1e8428782bb0ab9 0x31c1f9404b8072 0x20ca034c0390002 0x2bcc40c843f06fe)) (q (w 0x24e01c850f12fe 0x43c04bc9b30065 0x113c00181b50ede 0x6cc51e409980d2) (w 0x56c10b8a8b00de 0x264051c0690002 0xc0498843004e 0x26628782248127)))) (q (q (q (w 0x27540e98295012d 0x6d43b78937021e 0xd2034c069089e 0x1a201ac00102e2) (w 0x26401a800300ea 0x158401c87630126 0xc62a80031392 0x234001c0010872)) (q (w 0x7c4404876e806b 0xa3c20384550146 0x16f400b8a711302 0x1e41ed83d313c6) (w 0x406885190096 0xc2838803006a 0x202200bc0390ac2 0x27540e9829510d2))) (q (q (w 0x235c3b7893700ea 0x278c07285bd098e 0x1464285876300f2 0xc000856101a2) (w 0x272400b80350072 0xe6c4364017806a 0xb0428c8833045e 0x28ac13880451516)) (q (w 0xe4001801702f6 0x8744f640038002 0xa8428782d708ca 0x5e01c844f034e) (w 0x2e2451a80cd1365 0x72400240359762 0x2e440fd820715ae 0x40ad821700de))))) (q (q (q (q (w 0x210c01a40458006 0xe40d3801708ca 0x12422780290006 0xe40294017808a) (w 0x2340018017020a 0x8bc1af8a20802f 0xa1c27985d31056 0x52c0a4814103de)) (q (w 0x291c0e58b250226 0x69c10985bd149a 0xe4000844f0ac2 0x69a00bc003002e) (w 0x5c001803900ee 0xd400b89c8806b 0x113400080031556 0xe16b800c8003))) (q (q (w 0x1654000c4490001 0x5e0008488801b 0x1b343bd82951145 0x1c8c0c440358dfa) (w 0x11600089728073 0x25fa024c29503c1 0x13143c9804b9042 0x1af4284873480a7)) (q (w 0x1a637786d70e66 0xa4c2af842d1665 0x158a03bc4c5051e 0x246c15a40798002) (w 0x24e07c8048811b 0x8ca04bcbdf0dad 0x14ac04f40998b2e 0x28e0008057013f)))) (q (q (q (w 0x6d4051859100d1 0x190c12a83ad0b8e 0x13ec2dd88510f6a 0x24dc4ea8295021e) (w 0x1a5c0c4867880d3 0x10ac14540a38002 0x28e38980a2814b 0x28c055c4d10e05)) (q (w 0x406f81230312 0x2d61828242815b 0x2e623984710a99 0x434781890ce1) (w 0x32e00081dc8187 0x32c3d5831511c1 0x12942628c6b0a1a 0x401c86808197))) (q (q (w 0x3360008a248073 0x279a068c00112c9 0xe8439940d78796 0x1d4c27d875081cb) (w 0x10541b640eb89c6 0x16e02d875881e7 0x71a017c02f0eb1 0xfc072853708f2)) (q (w 0x396087872d0ce2 0x2d2055c0ab0e25 0x114c525833703be 0x16242fd8639024e) (w 0xdb42dc85b306b2 0x1a5c5cf8c370c6e 0x2d63a5840d0dc2 0x101207bc0010aa5)))))) (q (q (q (q (q (w 0x40048119064e 0x3fe1d6810a8013 0x8e00080231211 0x3ae1018c2b01d5) (w 0x1a3a081c00103b1 0x46639a8c411496 0x49e000848918a9 0x4a2096c41b1495)) (q (w 0x13ec10a412f84ae 0x1ba434386e70836 0x1df4085810c8263 0x5ec09889d5021e) (w 0x4c64608bcd02ea 0x17d423c87e90f21 0x1b8412b872507ae 0x1ba433486870dce))) (q (q (w 0x12fc4a183d68273 0x1a5c33c812d04ae 0x18ec3c080e509a2 0x17dc2fc81f90fd2) (w 0x27540878b410bea 0x148c0da8b050272 0x5fc0bd81310ac6 0x44608bcd02ea)) (q (w 0x1a3c1d38982825b 0x25f426883a306ae 0x80c53180b50286 0x6cc4ea8937190e) (w 0x3d406b802305fa 0x5ec252825f0a3a 0x4b44608bcd02ea 0x17404840238002)))) (q (q (q (w 0x9e42dc85fb17d6 0x206c1478021038a 0x24dc10181f904da 0x5fc0bd825f0046) (w 0x4b44608bcd02ea 0x86000812d0aae 0x1a043bd812f0e69 0x17639b869c8047)) (q (w 0x4a41ae821f0345 0x75c11f82ef006e 0x9e405d82d90f22 0x1acc33f87331362) (w 0x106c08582971496 0x18ec3c0802300ba 0x17e42d885770fd2 0x2d042ff85f50bee))) (q (q (w 0x80c3db81b5160a 0x5d40bf817b154e 0x8424488c1179a 0x401089650002) (w 0x17600081568043 0x54a048c00102b1 0x40aa410b8002 0x4b600088d08253)) (q (w 0x2a02097c0010df5 0x43d941318002 0x4f600084ca8273 0x15a0a0c0010d51) (w 0x440040578002 0x51600083748287 0x15ca0a4c001032d 0x4642414b8002))))) (q (q (q (q (w 0x53e0008ba8829b 0x217a0a8c0010311 0x42ab41538002 0x55e00089ca82ab) (w 0x28b20acc00111c5 0x427b41678002 0x6060008c5082e7 0x29a0c3c0010329)) (q (w 0x402c40a78002 0x626000840280b3 0x8320c5c001039d 0x40b0418f8002) (w 0x6000894482c3 0x57a0c8c02118a9 0x65653a85b1108a 0x206c12787e31866))) (q (q (w 0x7e459a81a5054e 0x2f340bd8017099e 0x2de40c88021005e 0x2e2401f8132832f) (w 0x23ac4078c330ace 0x5d426781f90d1e 0xbc0c8819702f6 0x14ca010cbcd0042)) (q (w 0x80c27d8a75024a 0xfe4608a38805f 0x6d421e878b1191 0x5c3ae88890ff6) (w 0x272401f875f14ba 0x2f34010817b0cee 0x259c3bd402184be 0x7e40b9403f8dce)))) (q (q (q (w 0x2c06241258306 0xf40544007800e 0x865e880208153 0x1192062c0c10215) (w 0x2912099c4611856 0x843618bcd02fe 0x1c5a010c12504be 0x84074c0e90006)) (q (w 0x49608880788043 0x27220b9c0210edd 0x16fc2d9827900ee 0x223c0e2813b156a) (w 0x8dc03c852d007a 0x80c0b9846903aa 0x281a03bc10f012e 0x1bd43778353116e))) (q (q (w 0x30044e440978042 0xa4262809704aa 0x8dc03b80790a46 0x25e08080c480ef) (w 0x55c0988c17001e 0x4060ad816d069e 0xc03b81731392 0x2b4203bc2370786)) (q (w 0x1d7439984c511ae 0x5b64ea807780ee 0xee43568013010d 0x29d401b88730832) (w 0x12407887df005e 0x954010820300d2 0x16fc32285b30fb6 0x18ec05c85c30f02))))))) (q (q (q (q (q (q (w 0x5d614a85090b82 0x5ee1a9805f0cb5 0x21423c83470e59 0x105c18382330bba) (w 0x2fa460e816b0832 0x5d443b8029075a 0x18ec3c085fb0172 0x17042e185c50fd2)) (q (w 0x5b428482950b7e 0x5cc49b8255046e 0x61203bc9c900ee 0x1e08080071722) (w 0x1dc0b980858786 0x85a03bc021046e 0x55c3e98101812e 0x5b6387815b0262))) (q (q (w 0x1de08780771391 0x5dc10d815104e5 0x1a440ea417588b2 0x32e03b80cb08d2) (w 0x4c40b080c10fa1 0x5fe0eb819a82c3 0x86c0a88c290051 0x1020c1c6ed02ee)) (q (w 0x15f43054041882a 0x13fc04484990142 0xbac11d80e30372 0x36c46385370726) (w 0x19e42d381c70176 0x8dc01480e509a2 0x224055821a8113 0x1f6c3f487810b06)))) (q (q (q (w 0x275428485bf0b86 0x9540918177015a 0x321c60380408113 0x3940ab82c90ca6) (w 0x1a3c03c85230052 0x129411b84d1005e 0x30dc20a80608083 0x55c164865b0e96)) (q (w 0x6e40bf40618d2e 0xdc13c82df0882 0x95410184fb14ea 0x2e42df85b30fb6) (w 0x2865c985c10c76 0x14dc17582ef0269 0x18b42d381c701b6 0x19e405080790a46))) (q (q (w 0x1294020872d00c2 0x1fa42d987db04aa 0x18ec2c385bf0c8a 0x2e4c2e187810b82) (w 0x10604489d50156 0xbc07288770051 0x71a017c23709a2 0x28403c862d068e)) (q (w 0x1294017872d0cf2 0x19143f487db04aa 0x2e4c2e187810b7e 0x6c020817d13aa) (w 0x32c0b989370112 0x58c329401b80ee 0x2b40ab802f8d1e 0x7ec0c0404182b6))))) (q (q (q (q (w 0x5a43298061965e 0x56c26880410ce2 0x28c0b1865a8083 0x2260ad80df02ae) (w 0x19e40b480610cb5 0x5cc0ad80410112 0x43c00180770036 0x11cc23684e28037)) (q (w 0x19343eb818e8083 0x1894095816f0262 0x56c01086dd0da2 0x1534026854480ef) (w 0x16fc31c813e809b 0x2262dc85b30bf6 0x286147851115e5 0x32e44781c504f2))) (q (q (w 0x66c25c81d70099 0x129401b8279038a 0x19c400a89e30c86 0x26ac25282370e56) (w 0xa54101800308d2 0x563ef8251049e 0xada026c17902ad 0x281c2df81f10142)) (q (w 0x2e3a050c0cb0b66 0x31042d082cd03e6 0x12e4425821f097e 0x20c0e280b1017e) (w 0x228c01b8279002a 0x8dc07a8029094a 0x80c05089d5052a 0x843b7801b08d2)))) (q (q (q (w 0x13432980df0d4e 0x2c403340158006 0x12fc08c85511096 0x7c40f984d90ae2) (w 0x16fc31c89eb179e 0x542dc85b30bca 0xa4001804d0ca6 0xa544e4823701ea)) (q (w 0x11a410180a113aa 0x24dc010801b0ede 0x1f7a00ac6a70e56 0x19c2033c2530176) (w 0x2844ea8067002a 0x843b784690406 0x6c07a8029126e 0x13459c4015846e))) (q (q (w 0x19c00a84d10cf2 0x27243b780a113aa 0xc01489370406 0x6c11b802101ea) (w 0x220403c401588d2 0x25c41e40cb8a5e 0x3cc34781710262 0x8aa065c0cb06b6)) (q (w 0xccc0448235006e 0xc141db80b3016e 0x5ac3ef890b1102 0x32c338825300ce) (w 0x80c297872b0d4e 0x25c3004089852a 0xa2059c1710262 0x2cc33c806702f6)))))) (q (q (q (q (q (w 0x275404484d1016a 0x27243b78c8703a6 0x540ea89370406 0x11a400d84a50042) (w 0x1dba00ac2370786 0x8400a89c9010a 0x5600d8155046e 0x21628e80d70511)) (q (w 0x22605184d10185 0x28e0d480030591 0xd6c079868d0111 0x6a405680a3190e) (w 0x2754042802900ce 0x5cc49b82030142 0x11a400a801b046e 0x108a042c01b02aa))) (q (q (w 0x2ac0a040898006 0x80c1ad80f3021a 0x28649b89d5190e 0x282051c0b10215) (w 0x224054846903aa 0x6c00a808502b6 0x58200ac01b02aa 0x216053801b82e2)) (q (w 0x2ec085817d0ce1 0x7840f580f90162 0x22612a89970d1e 0x482050c61516cd) (w 0x1e641338a7b011e 0xa2055c03d06ce 0x6845c740ad9802 0x87c2cd85a10102)))) (q (q (q (w 0x13143fd80ac8167 0x17c54440ad846e 0x63c54340b58dba 0x103436d81070dae) (w 0x1b7405a802909d2 0x8411b83430dce 0x9c1618686816b 0x2b437484fb016a)) (q (w 0x1b7437386d10686 0x2d60108015046e 0xaac2038a3315e5 0x8dc3fd802912fe) (w 0x2db400d8c288187 0x18cc37985b10012 0xeb42748535081a 0x1fec37f802909f6))) (q (q (w 0x1eea00dc2370186 0x1bf411b801b010a 0xdc00880808037 0x29d429b828f0372) (w 0x1e0457980bf017a 0x13e426f85b10aee 0x13a42ff85f50bf2 0x25fc1d6840708a6)) (q (w 0x11d411b87fb0052 0xa2008c6a30406 0x1fec37f81bf00d6 0x26a008c2370022) (w 0x12ec3e883f50182 0x6340e281530012 0x8bc13d827901f2 0x26010828f0446))))) (q (q (q (q (w 0x2bcc27c89f10a61 0x17e42bb87810012 0xeb420384530bfe 0x13143fd802912fe) (w 0x261018015046e 0x1fec37f80ff0051 0x1a2400887bb0012 0x8dc37e86f50036)) (q (w 0x2605a8021002a 0x19143a381330f5d 0x16fc014842d0876 0x4ec3fd80ad12fe) (w 0x1f3a008c255046e 0x21340818a690126 0x16200dc171014e 0x1f3c3de80f7039a))) (q (q (w 0x6244664059820e 0x3c43ef83bb0162 0x2540838ac700b2 0x288a02cc01b04aa) (w 0x2cb428485c50bf6 0x21ca02cc01b00b2 0x191419a8037010e 0x21441de80b70b66)) (q (w 0x3c43ef85bf05be 0x142427d82950092 0x19dc35587550ebe 0x80c02f801b00b2) (w 0x25c3e7401b84aa 0x8c0b880a70262 0x8e12a83ad01e2 0x1d7c284838f01e1)))) (q (q (q (w 0x4400d80290046 0x4612a8203046e 0xdc05f80bd0165 0x1f6c2d9829303d6) (w 0x16fc01486ab0d2a 0x8dc09d87fb015a 0x9541018475094a 0x4c04180b28037)) (q (w 0x29d45b680370332 0x7842df87db0b66 0x6c01380139726 0x11d425282550022) (w 0x2d41018021002a 0x10b43a040118012 0x2b4200dc97f04b2 0x1f6c2d98b9903f6))) (q (q (w 0x8e4f487330b7e 0x189a02cc77b052a 0x29c0988a4f018a 0x6c02c887b02e2) (w 0xdc11586068037 0x2fc05e85b30c8a 0x80c15a81eb0b7e 0x13458540598526)) (q (w 0x1e4437805910f6 0x1acc23a84a50a8e 0x134569405f8d3a 0x17c3bd802310f6) (w 0x1d7400d869d0526 0x5405a80090022 0x4600e86f48013 0x7ec0a7820706d5))))))))) (q (q (q (q (q (q (q (w 0x44003816d1596 0xcba008c15b02b2 0x4400dc217009a 0x2600a80210012) (w 0xa427d88f10db5 0x86c3748669084e 0x8dc0bb817502a2 0x22008c6e70012)) (q (w 0x1fec57e401d8096 0x285c20383a70c92 0x7401386e9095a 0x1b441a180110d0e) (w 0x5411b80210dce 0x1e1c379401d8012 0x1bf40c186ff0cd6 0x2ec05040238f76))) (q (q (w 0x28a01cc0390ea6 0xe402487df01f2 0x19c33f404982ee 0xa401180490ef6) (w 0x54410d87bb084e 0x12611b817702ea 0x19ac61484971191 0xa437982c90f76)) (q (w 0x1a2437f87fb11ca 0x954009405f846e 0x1294025802700be 0x124101801508ea) (w 0x4e0108009003a 0xa4580871900b1 0x151c62c87fb12da 0x1acc23a84a5046e)))) (q (q (q (w 0x19fc05d886e8097 0x18ec01f82c913a6 0x16fc2e085b30bd2 0xa4c23a82b503d6) (w 0x1bf4024869d0096 0x84004801d0026 0x21bc03d403f802a 0x3cc1ab835b0052)) (q (w 0xfc43d82c90ea2 0x1bf434e804b0ef6 0x7410180490026 0x8400a8475046e) (w 0x58c32640138012 0x441ea8687009a 0x4600980210da2 0x5d40a884270045))) (q (q (w 0x7ec24e807c803b 0xc94335806502ba 0x239437982c901ee 0x1bf400e86890dfe) (w 0x2a401e815b046e 0x42c0008378803b 0x8e0ac80b10176 0xe427d89e10671)) (q (w 0x3f201cc2370f76 0x1ccc3a8860505de 0xe401a819f08c6 0x186c314836101d6) (w 0x16ac3ed85e50b6a 0x109c0118b6d0b5e 0x129411b81510f76 0x1a7c0b18662806b))))) (q (q (q (q (w 0xfe56486928073 0x171c15681f10565 0x127421082e68093 0xd9c055812d165e) (w 0x1882025c03d02b6 0xfc12a89e10092 0xb2402680e10072 0x7401a80270096)) (q (w 0xf4054801100a6 0x8dc004801302b6 0xc010801508ea 0x8f2001c015002e) (w 0x34400a40098aea 0x10344fc40038006 0x8040808aca8023 0x2282009c06f02b6))) (q (q (w 0x17409480b1116a 0x56c00180210026 0x19740b18698802b 0xc0108bb0803b) (w 0xd600187e2804f 0x78201cc00318a9 0xfa42678997180e 0x2cd40d28194807f)) (q (w 0x9c12a80350006 0xcc404c80808093 0x13f422981b9060e 0x17ec0af879d0082) (w 0x171c3ed86450f02 0xae42df85c30b8a 0x80c09b804903e2 0xe451c825508ea)))) (q (q (q (w 0x1260018027006a 0x8dc02487fb0051 0x1260018b890072 0x2c053804d042d) (w 0x2284012883d01ba 0x17409484cf011e 0x56c01e805b0026 0xc11b80210092)) (q (w 0xa401181648017 0x109c4e183a71432 0x8dc0a8817708b2 0x133c044402397b6) (w 0xb243fd83e90052 0x8c5ed82370042 0xfa012c00304aa 0xf612a80030042))) (q (q (w 0xa3c33d80bb0119 0xb8c044899d099e 0x10ac05280550052 0x8c012803d084a) (w 0x2f6c11b802104aa 0xd400580390006 0x960018b89004e 0x12c0c980311491)) (q (w 0x2e2462a82550046 0x2c012815b17b6 0x9c0018237006a 0x9600181268047) (w 0x93c5de40238046 0xa740d2851114ea 0x1e42018c49b08d6 0x1b7433480bb0012)))))) (q (q (q (q (q (w 0x16bc43e86748013 0xa400480310d42 0xe0c2ac84c90782 0xc3c127826f18ea) (w 0x9944958bbd074e 0x122c0d282e90a22 0xc11b846b053a 0x8c24d8c270a36)) (q (w 0x142004c039002e 0x146c613849b185a 0x2601180090072 0x21ec44c804d01dd) (w 0x56010801504aa 0x6945c480af0919 0x170c3ed878114ea 0x11ac01c89e90b7e))) (q (q (w 0x9545c440238006 0xe429380230063 0xec404340238006 0x3c443982df066a) (w 0x6645c484fb0b76 0x29d445180370082 0x1f6c2d986450c76 0x1f7c2df85c1017e)) (q (w 0xa54101800313d2 0x203c01180290062 0x9c0018009046e 0x1343354023806a) (w 0x1bb437a806d00ea 0xc004880e8063 0x12a41a28322806f 0x17641f683eb008e)))) (q (q (q (w 0xccc4c9823306ae 0x15441d383b50772 0xbdc50c840d170e 0xa5405c85210192) (w 0xeec5fa8c32807b 0x101c0c3403f9712 0x1f742298a1909f2 0x17ec01e803f02d6)) (q (w 0x17142d985e90c76 0x95428485bf0b82 0xa542908a391712 0x8cc1a38592807b) (w 0x4bc1ab83070722 0x11cc27c85b302be 0x152420b84191432 0x1f742df85c7080e))) (q (q (w 0x95428489b302d6 0xa451c8b89026e 0xd401b8295007a 0x11d40018237004e) (w 0x2e01c800b0a42 0x7140a58bc5042d 0x23c13e81af107a 0x1742da80f91142)) (q (w 0x5400985ab0252 0x1dc01884cf052a 0x2c0ad805b006e 0x2e01080390006) (w 0xba009c0230049 0x19ea00ac01d099e 0x19c200ec65d02d2 0x74267865302d2))))) (q (q (q (q (w 0x1845d8801502a2 0xc0058bdb0042 0x2862005c01302b6 0x28e43f1801113a6) (w 0xc010880f1762 0xe4005851b0012 0x2c6c0ac80068023 0x16c2678bb11472)) (q (w 0xc010801102b6 0x18c1e389e4800f 0xc0c120401188d6 0x1534073839506f6) (w 0x1fa431d85830726 0x27ac2df85c10b86 0x94c05d815b052a 0xf6425f802917ee))) (q (q (w 0x292419683a7078e 0x7c44f2894911e6 0x441e784db05ce 0x25344078bb10fc6) (w 0x14bc613849b000e 0xc00480390016 0x204a001c021046e 0x51406c80d300fe)) (q (w 0x27c06c89d9035a 0x2003c0d30a56 0xc019400981aa 0x1ada008c0cd0017) (w 0x4e0018021013a 0x210c3b780691391 0x24408a81d5002b 0x31745a480050316)))) (q (q (q (w 0x6ac5c884690042 0x7ec03781ed0016 0x2e1b5818e800b 0xbc2002c00518a9) (w 0x51c048401d8006 0x10c50381e31692 0x13140ea87b1111e 0x275407f810c8047)) (q (w 0x6d449b810f1392 0x7406380071096 0x9e02b87d2804b 0x534098813d149e) (w 0x54063818902e2 0x5600e8021004a 0x6a414a84fb0c25 0x1dbc49b810f13aa))) (q (q (w 0x5400e80070042 0x27240e98068802b 0x8401180150ede 0x3154002801d08d2) (w 0x6b408889d2800b 0x56001806f147a 0x5400ec04f0039 0x3ec47a4015800a)) (q (w 0x1a141dd8293081e 0x1b0c36686c10cce 0x2c51e81ad0d6a 0x1bc02681fb040e) (w 0x5400e80130006 0xc0924005800a 0x84009876e8017 0xecc50b89d48027))))))) (q (q (q (q (q (w 0x6d4348829304b6 0x315449b810d0352 0x2c21382c9000e 0x2c0228013000a) (w 0x1c027810e800f 0x56408440078016 0x140bb813d0012 0x14001802d009e)) (q (w 0xd6c46981b4802b 0x220c3e68b0703fe 0x7544ea84fb082a 0x315449b8c87021a) (w 0x1c005804508d2 0x189a00ec0150026 0x6b442988cb019e 0x1d4414980fb0056))) (q (q (w 0x1b9c3668b89021e 0x4c00a801d0d3a 0x1600380050006 0x2409e8159001d) (w 0x1e0ad8003003e 0x2407b87f3001d 0x8400d401582b6 0x984076401b800e)) (q (w 0x1c4090803b0116 0x31c12e813902ce 0x5400d806106ce 0x56c00480070026) (w 0x160018005003e 0x3400280d10021 0x134438940058016 0x1aec16882d70862)))) (q (q (q (w 0xe00287030006 0xa002c52d00f1 0xa8400140078426 0x2e0e580028013) (w 0xa006c11f0005 0x46c0014011823a 0x5608b80028027 0xa00dc1050005)) (q (w 0xa1c001401d8226 0x8652d8002803f 0xa011cadb0005 0x2a7c00140258f2a) (w 0xb610580028057 0xa017ca470005 0x2bc40014031951a 0xd614680028067))) (q (q (w 0xa00cc0190005 0xb4017400397ce 0xcc0d58244806f 0x44016802b001e) (w 0x360058037001a 0x8a007c0270c4d 0x840114011910a 0x12010c4690022)) (q (w 0xc62a4005806a 0x1c00f40278026 0x309408640078012 0x27244ea876f021e) (w 0x174c03980070062 0x744b781f10022 0x2c1e180030036 0x9c00280350052))))) (q (q (q (w 0x1cc048400598aa 0x3152003c14901aa 0x3c03981ab004a 0x27240038015003a) (w 0x840aa4005800a 0x1662a8027000a 0x6943b78b8d0351 0x7c401287a71566)) (q (w 0x174c4b780730066 0x4940018023003a 0xa4002800b0786 0x1662a8027006a) (w 0x1cc4d3802f18a9 0x56c0a1810b0252 0xcc0004007800a 0x7462a80230ba6))) (q (w 0x56c0038013002a 0x17340084001800a 0x4001800d00f2 0xd400c800198aa) (w 0x748001002e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h79 h87 h90 h95 h103 h120 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1247,(R Z2325 u125 125),Z3765⟩,⟨(R u1 Z415 1),Z1481,Z2624,Z3939⟩,⟨(R u79 Z645 79),(R u40 (R u34 Z1800 34) 40),(R Z2989 u26 26),(R Z4079 u103 103)⟩,⟨(R u79 Z812 79),(R u98 Z2151 98),Z3418,(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u82 Z1316 82) 90),Z2356,Z3841⟩,⟨(R (R Z484 u2 2) u26 26),(R u90 Z1533 90),(R u120 Z2690 120),Z3983⟩,⟨Z669,Z1867,(R u127 Z3055 127),Z4101⟩,⟨(R u18 Z890 18),Z2219,Z3524,(R u18 Z890 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1382,Z2378,Z3878⟩,⟨(R u79 Z539 79),(R (R Z1655 u95 95) u128 128),Z2762,Z4040⟩,⟨(R u79 Z754 79),(R u98 Z1949 98),(R Z3120 u128 128),Z4121⟩,⟨(R u18 Z986 18),Z2252,Z3615,(R u18 Z986 18)⟩⟩,⟨⟨Z282,(R u90 Z1423 90),Z2488,Z3916⟩,⟨Z584,(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨Z790,Z2086,(R u127 Z3258 127),Z4141⟩,⟨(R u87 Z1156 87),Z2272,Z3718,(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1259 u26 26),Z2330,Z3793⟩,⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),Z2635,Z3946⟩,⟨Z650,(R u40 (R u34 Z1812 34) 40),Z2994,Z4083⟩,⟨Z816,(R u98 Z2160 98),Z3456,Z816⟩⟩,⟨⟨(R u65 Z130 65),(R u90 (R u82 Z1325 82) 90),Z2361,Z3858⟩,⟨(R u90 Z491 90),Z1542,(R u55 Z2703 55),Z3995⟩,⟨Z701,(R Z1900 u103 103),(R u127 Z3062 127),(R Z4105 u103 103)⟩,⟨(R Z940 u23 23),Z2224,Z3572,(R Z940 u23 23)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1390 u95 95),(R u127 (R u79 Z2418 79) 127),Z3896⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1663 1) 34),(R u120 Z2793 120),Z4045⟩,⟨(R u79 Z763 79),(R u55 Z1970 55),Z3196,Z4125⟩,⟨(R u87 Z1063 87),Z2256,Z3620,(R u87 Z1063 87)⟩⟩,⟨⟨(R u87 Z329 87),Z1430,(R (R Z2538 u81 81) u114 114),Z3924⟩,⟨Z594,Z1746,Z2940,Z4064⟩,⟨Z794,Z2100,Z3321,Z4153⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2276,Z3733,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 Z1267 90),Z2335,Z3813⟩,⟨(R u65 Z446 65),Z1502,(R Z2645 u119 119),Z3950⟩,⟨Z654,(R u98 Z1828 98),(R u90 Z3004 90),Z4091⟩,⟨Z820,(R (R Z2191 u47 47) u59 59),Z3491,Z820⟩⟩,⟨⟨Z158,(R u90 (R u82 Z1332 82) 90),Z2368,Z3863⟩,⟨Z512,Z1617,Z2732,Z4011⟩,⟨Z712,(R u40 (R u34 Z1916 34) 40),(R (R Z3092 u59 59) u64 64),(R Z4111 u103 103)⟩,⟨Z963,Z2231,Z3579,Z963⟩⟩,⟨⟨(R u65 Z233 65),Z1399,Z2435,Z3905⟩,⟨(R u79 Z551 79),(R u98 (R u65 Z1689 65) 98),(R u63 (R u55 Z2823 55) 63),Z4050⟩,⟨(R u79 Z772 79),(R u40 Z2018 40),(R (R Z3201 u61 61) u64 64),Z4131⟩,⟨(R (R Z1074 u81 81) u86 86),Z2262,Z3641,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1439,(R u34 (R u18 Z2560 18) 34),(R Z3928 u103 103)⟩,⟨Z614,Z1769,(R Z2960 u125 125),Z4068⟩,⟨(R u79 Z804 79),Z2112,Z3328,Z4159⟩,⟨Z1182,(R (R Z2302 u47 47) u61 61),Z3741,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1274,Z2343,Z3833⟩,⟨(R u65 Z452 65),Z1516,(R Z2670 u56 56),Z3956⟩,⟨(R u79 Z659 79),(R u98 Z1841 98),(R u127 Z3045 127),Z4097⟩,⟨(R u18 (R u1 Z833 1) 18),Z2197,Z3500,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z185,(R (R Z1363 u31 31) u59 59),Z2374,Z3873⟩,⟨Z521,(R (R Z1631 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z4036⟩,⟨Z721,(R u98 Z1936 98),Z3105,Z4115⟩,⟨(R u18 Z974 18),Z2240,Z3595,(R u18 Z974 18)⟩⟩,⟨⟨Z244,Z1412,(R Z2484 u128 128),Z3909⟩,⟨(R u79 Z557 79),(R u34 Z1719 34),(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),Z4054⟩,⟨(R (R u79 Z776 79) u95 95),Z2070,(R (R Z3224 u125 125) u128 128),Z4136⟩,⟨(R u18 Z1087 18),Z2268,Z3661,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1469 u31 31) u61 61),(R u55 Z2600 55),Z3934⟩,⟨Z618,(R Z1793 u103 103),Z2965,Z4074⟩,⟨(R u79 Z808 79),(R u34 Z2122 34),Z3341,Z4166⟩,⟨(R u120 (R u87 Z1217 87) 120),Z2311,Z3760,(R u120 (R u87 Z1217 87) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,(R Z2326 u125 125),Z3769⟩,⟨(R u1 Z417 1),Z1490,Z2628,Z3941⟩,⟨(R u79 Z646 79),(R u34 Z1803 34),(R Z2990 u26 26),(R Z4080 u103 103)⟩,⟨(R u79 Z813 79),(R u98 Z2154 98),Z3434,(R u79 Z813 79)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 (R u82 Z1319 82) 90),Z2357,Z3848⟩,⟨Z486,Z1536,(R (R Z2697 u84 84) u114 114),Z3987⟩,⟨Z671,Z1875,(R u127 Z3056 127),Z4102⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2221,Z3525,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩⟩,⟨⟨(R u1 Z201 1),Z1387,Z2379,Z3879⟩,⟨Z541,(R (R Z1656 u95 95) u128 128),(R Z2776 u56 56),Z4041⟩,⟨(R u79 Z755 79),(R u98 Z1950 98),(R Z3122 u128 128),Z4122⟩,⟨Z995,Z2253,Z3616,Z995⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1424 90),Z2511,Z3917⟩,⟨Z588,(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z4060⟩,⟨Z791,Z2089,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4147⟩,⟨(R u87 Z1158 87),Z2273,Z3719,(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1262 90),Z2331,Z3794⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R Z2641 u119 119),Z3947⟩,⟨Z651,(R u34 Z1813 34),(R u90 Z2995 90),Z4084⟩,⟨Z817,(R u98 Z2161 98),Z3458,Z817⟩⟩,⟨⟨Z139,(R u90 (R u82 Z1328 82) 90),Z2363,Z3859⟩,⟨(R u90 Z497 90),(R u90 Z1545 90),(R u55 Z2704 55),Z3999⟩,⟨Z702,(R Z1901 u103 103),(R u127 Z3063 127),(R Z4106 u103 103)⟩,⟨(R u87 Z960 87),Z2228,Z3574,(R u87 Z960 87)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1392 u95 95),(R u127 Z2420 127),Z3901⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),(R (R Z2804 u86 86) u114 114),Z4047⟩,⟨(R u79 Z765 79),(R u40 Z2013 40),(R (R Z3198 u61 61) u64 64),Z4127⟩,⟨(R u87 Z1064 87),Z2257,Z3632,(R u87 Z1064 87)⟩⟩,⟨⟨(R u79 Z331 79),(R u90 Z1432 90),(R (R Z2539 u81 81) u114 114),Z3925⟩,⟨Z599,Z1751,Z2948,Z4065⟩,⟨Z795,Z2102,Z3323,Z4155⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3735,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1268 90),Z2337,Z3816⟩,⟨(R u65 Z447 65),Z1503,(R Z2646 u119 119),Z3951⟩,⟨(R u79 Z656 79),(R u98 Z1829 98),(R u90 Z3007 90),Z4092⟩,⟨Z821,(R (R Z2193 u47 47) u59 59),Z3495,Z821⟩⟩,⟨⟨Z161,(R u90 (R u82 Z1334 82) 90),Z2369,Z3864⟩,⟨Z515,(R (R Z1628 u31 31) u64 64),Z2733,Z4013⟩,⟨Z718,(R u40 (R u34 Z1917 34) 40),(R (R Z3093 u59 59) u64 64),(R Z4112 u103 103)⟩,⟨(R (R Z967 u81 81) u84 84),Z2233,Z3589,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1400,(R (R Z2458 u47 47) u64 64),(R Z3906 u103 103)⟩,⟨Z554,(R u98 (R u65 Z1692 65) 98),(R u120 Z2898 120),Z4051⟩,⟨(R (R u79 Z773 79) u95 95),(R u40 Z2020 40),Z3220,Z4132⟩,⟨(R u18 Z1077 18),Z2265,Z3642,(R u18 Z1077 18)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z1445 u84 84),(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z615,Z1780,(R Z2961 u125 125),Z4069⟩,⟨(R u79 Z805 79),Z2114,Z3333,Z4160⟩,⟨Z1196,Z2303,Z3756,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1277,Z2345,Z3835⟩,⟨Z455,(R u90 Z1527 90),(R u120 Z2678 120),Z3958⟩,⟨(R u79 Z660 79),Z1852,(R u127 Z3049 127),Z4098⟩,⟨(R u18 (R u1 Z836 1) 18),Z2200,Z3505,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1364 u31 31) u59 59),Z2375,Z3874⟩,⟨Z522,Z1646,(R (R Z2750 u119 119) u125 125),Z4037⟩,⟨Z723,(R u98 Z1937 98),Z3111,Z4116⟩,⟨(R u18 Z981 18),Z2242,Z3596,(R u18 Z981 18)⟩⟩,⟨⟨Z262,Z1413,(R (R Z2485 u104 104) u128 128),Z3912⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),Z4055⟩,⟨Z777,Z2076,(R (R Z3225 u125 125) u128 128),Z4138⟩,⟨(R u18 Z1089 18),Z2269,Z3670,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1470 u31 31) u61 61),(R u55 Z2601 55),Z3935⟩,⟨Z628,(R Z1794 u103 103),Z2966,Z4076⟩,⟨(R u79 Z809 79),(R u34 Z2125 34),Z3412,Z4167⟩,⟨(R u120 (R u87 Z1218 87) 120),Z2315,Z3762,(R u120 (R u87 Z1218 87) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1251,(R Z2328 u125 125),Z3773⟩,⟨(R u1 Z421 1),(R Z1494 u95 95),Z2629,Z3944⟩,⟨(R u79 Z647 79),(R u40 (R u34 Z1810 34) 40),(R Z2991 u26 26),Z4081⟩,⟨Z814,(R u98 Z2157 98),Z3439,Z814⟩⟩,⟨⟨(R u65 Z128 65),(R u90 (R u82 Z1322 82) 90),Z2358,Z3849⟩,⟨(R u90 Z488 90),(R u90 Z1538 90),Z2700,Z3990⟩,⟨Z694,Z1886,(R u127 Z3057 127),(R Z4103 u103 103)⟩,⟨Z917,Z2222,Z3553,Z917⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),(R u127 Z2411 127),Z3881⟩,⟨(R u79 Z543 79),(R (R Z1657 u95 95) u128 128),(R u120 Z2781 120),Z4042⟩,⟨(R u79 Z757 79),(R u55 (R u40 Z1961 40) 55),(R Z3123 u128 128),Z4123⟩,⟨Z1023,Z2254,Z3618,Z1023⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1426,Z2525,Z3918⟩,⟨Z589,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z4062⟩,⟨Z792,Z2096,Z3317,Z4149⟩,⟨(R u87 Z1161 87),Z2274,Z3722,(R u87 Z1161 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1264 90),Z2332,Z3799⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),(R Z2642 u119 119),Z3948⟩,⟨Z652,(R u34 Z1815 34),Z2997,Z4085⟩,⟨Z818,Z2170,Z3488,Z818⟩⟩,⟨⟨Z146,(R u90 (R u82 Z1329 82) 90),Z2365,Z3860⟩,⟨Z498,(R Z1550 u86 86),Z2706,Z4005⟩,⟨Z705,Z1905,Z3068,(R Z4108 u103 103)⟩,⟨(R u87 Z961 87),Z2229,Z3575,(R u87 Z961 87)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1393 u95 95),(R u127 (R u79 Z2424 79) 127),Z3902⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2817 55) 63),Z4048⟩,⟨(R u79 Z768 79),(R u40 Z2015 40),(R (R Z3199 u61 61) u64 64),Z4128⟩,⟨(R u87 Z1065 87),Z2258,Z3633,(R u87 Z1065 87)⟩⟩,⟨⟨(R u87 Z332 87),(R u90 Z1433 90),(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z612,Z1763,Z2953,Z4066⟩,⟨Z796,Z2103,Z3325,Z4156⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3737,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u90 Z1271 90),Z2339,Z3817⟩,⟨(R u65 Z449 65),Z1504,Z2647,Z3952⟩,⟨(R u79 Z657 79),(R u98 Z1839 98),(R u90 Z3010 90),Z4093⟩,⟨Z822,(R (R Z2195 u47 47) u59 59),Z3496,Z822⟩⟩,⟨⟨Z172,(R u90 Z1337 90),Z2370,Z3866⟩,⟨Z516,(R (R Z1629 u31 31) u64 64),Z2736,Z4034⟩,⟨Z719,(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64),(R Z4113 u103 103)⟩,⟨(R u18 Z971 18),Z2235,Z3591,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1401,Z2465,Z3907⟩,⟨(R u79 Z555 79),(R u98 (R u65 Z1694 65) 98),(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),Z4052⟩,⟨(R (R u79 Z774 79) u95 95),(R u40 Z2029 40),Z3222,Z4133⟩,⟨(R u18 Z1082 18),Z2266,Z3644,(R u18 Z1082 18)⟩⟩,⟨⟨Z400,Z1447,Z2594,Z3930⟩,⟨Z616,Z1782,(R Z2963 u125 125),Z4070⟩,⟨(R u79 Z806 79),Z2115,Z3337,Z4161⟩,⟨Z1199,Z2307,Z3758,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1280,Z2348,Z3837⟩,⟨Z459,Z1530,(R u120 Z2679 120),Z3959⟩,⟨Z663,Z1854,(R u127 Z3050 127),Z4099⟩,⟨(R u18 (R u1 Z838 1) 18),Z2201,Z3510,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1366 u31 31) u59 59),Z2376,Z3875⟩,⟨Z528,(R Z1653 u95 95),(R (R Z2752 u119 119) u125 125),(R Z4038 u103 103)⟩,⟨(R u79 Z751 79),(R u98 Z1938 98),(R Z3118 u128 128),Z4118⟩,⟨(R u18 Z983 18),Z2243,Z3613,(R u18 Z983 18)⟩⟩,⟨⟨Z275,Z1414,(R (R Z2486 u104 104) u128 128),Z3913⟩,⟨Z562,(R u98 Z1730 98),Z2912,Z4056⟩,⟨Z788,Z2080,(R (R Z3226 u125 125) u128 128),Z4139⟩,⟨(R u18 Z1094 18),Z2270,Z3697,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1471 u31 31) u61 61),(R u55 Z2606 55),Z3937⟩,⟨Z637,(R Z1795 u103 103),Z2968,Z4077⟩,⟨(R u79 Z810 79),(R u98 Z2145 98),Z3413,(R u79 Z810 79)⟩,⟨(R u120 Z1228 120),Z2317,Z3763,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1256 u26 26),Z2329,Z3774⟩,⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z2630,Z3945⟩,⟨(R u79 Z648 79),(R u40 (R u34 Z1811 34) 40),Z2992,Z4082⟩,⟨Z815,(R u98 Z2158 98),Z3452,Z815⟩⟩,⟨⟨(R u65 Z129 65),(R u90 (R u82 Z1323 82) 90),Z2359,Z3854⟩,⟨Z489,(R u90 Z1539 90),(R u55 Z2701 55),(R Z3993 u103 103)⟩,⟨Z695,Z1898,(R u127 Z3061 127),(R Z4104 u103 103)⟩,⟨Z926,Z2223,Z3559,Z926⟩⟩,⟨⟨(R u1 Z212 1),(R Z1389 u95 95),(R u127 Z2414 127),Z3895⟩,⟨(R u79 Z544 79),Z1659,(R u120 Z2782 120),Z4044⟩,⟨(R u79 Z759 79),(R u55 (R u40 Z1964 40) 55),Z3177,Z4124⟩,⟨(R Z1046 u23 23),Z2255,Z3619,(R Z1046 u23 23)⟩⟩,⟨⟨(R u79 Z328 79),Z1427,(R (R Z2537 u81 81) u114 114),Z3923⟩,⟨Z590,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2938 u59 59) u61 61),Z4063⟩,⟨Z793,Z2097,Z3318,Z4151⟩,⟨(R u87 Z1167 87),Z2275,Z3724,(R u87 Z1167 87)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1265 90),Z2333,Z3810⟩,⟨(R u65 Z443 65),Z1500,(R Z2643 u119 119),(R Z3949 u103 103)⟩,⟨Z653,(R u98 Z1827 98),(R u90 Z2998 90),Z4086⟩,⟨Z819,Z2174,Z3489,Z819⟩⟩,⟨⟨Z147,(R u90 (R u82 Z1331 82) 90),Z2367,Z3861⟩,⟨(R u90 Z501 90),Z1606,(R u55 Z2712 55),Z4007⟩,⟨Z706,(R u34 Z1912 34),Z3071,(R Z4109 u103 103)⟩,⟨(R u87 Z962 87),Z2230,Z3578,(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z232 65),Z1394,(R u127 (R u79 Z2427 79) 127),Z3903⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2820 55) 63),Z4049⟩,⟨(R (R u79 Z771 79) u95 95),(R u40 Z2016 40),(R (R Z3200 u61 61) u64 64),Z4130⟩,⟨Z1069,Z2261,Z3639,Z1069⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u90 Z1436 90),(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨Z613,Z1764,(R Z2959 u125 125),(R Z4067 u103 103)⟩,⟨Z797,Z2111,Z3327,Z4157⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3739,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1273,Z2341,Z3823⟩,⟨(R u65 Z450 65),Z1510,Z2656,Z3955⟩,⟨(R u79 Z658 79),(R u98 Z1840 98),(R Z3012 u114 114),Z4094⟩,⟨Z829,(R (R Z2196 u47 47) u59 59),Z3498,Z829⟩⟩,⟨⟨Z176,Z1341,Z2371,Z3868⟩,⟨Z520,(R (R Z1630 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z4035⟩,⟨Z720,(R u34 Z1924 34),(R (R Z3096 u59 59) u64 64),Z4114⟩,⟨(R u18 Z972 18),Z2236,Z3593,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1404,(R (R Z2482 u104 104) u128 128),Z3908⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1695 65) 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z4053 u103 103)⟩,⟨(R (R u79 Z775 79) u95 95),Z2064,Z3223,Z4135⟩,⟨(R u18 Z1083 18),Z2267,Z3651,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z401 u104 104),Z1453,Z2598,Z3931⟩,⟨Z617,Z1792,(R Z2964 u125 125),Z4073⟩,⟨(R u79 Z807 79),Z2116,Z3339,Z4165⟩,⟨(R u87 Z1216 87),Z2309,Z3759,(R u87 Z1216 87)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1287 u81 81),Z2349,Z3840⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 Z1532 90),Z2681,Z3960⟩,⟨Z664,Z1866,(R u127 Z3051 127),Z4100⟩,⟨(R u18 (R u1 Z840 1) 18),Z2217,Z3521,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z1367 u31 31) u59 59),Z2377,Z3876⟩,⟨Z532,(R (R Z1654 u95 95) u128 128),Z2753,Z4039⟩,⟨(R u79 Z752 79),(R u98 Z1948 98),(R Z3119 u128 128),Z4119⟩,⟨(R u18 Z985 18),Z2250,Z3614,(R u18 Z985 18)⟩⟩,⟨⟨Z277,(R u90 Z1421 90),(R (R Z2487 u104 104) u128 128),Z3915⟩,⟨Z565,(R u98 Z1732 98),Z2922,Z4057⟩,⟨Z789,Z2083,(R (R Z3227 u125 125) u128 128),Z4140⟩,⟨(R u18 Z1095 18),Z2271,Z3716,(R u18 Z1095 18)⟩⟩,⟨⟨Z406,(R (R Z1473 u31 31) u61 61),Z2622,Z3938⟩,⟨Z638,Z1799,Z2977,Z4078⟩,⟨(R u79 Z811 79),(R u98 Z2148 98),Z3415,(R u79 Z811 79)⟩,⟨Z1235,(R Z2323 u125 125),Z3764,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
