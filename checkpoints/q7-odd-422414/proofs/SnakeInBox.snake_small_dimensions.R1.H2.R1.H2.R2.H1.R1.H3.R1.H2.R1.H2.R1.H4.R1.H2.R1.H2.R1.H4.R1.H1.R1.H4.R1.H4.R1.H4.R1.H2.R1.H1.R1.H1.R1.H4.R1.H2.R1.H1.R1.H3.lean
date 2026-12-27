import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2573409 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1908903) (lf 136904298930377) (lf 3228003)) (node (lf 82208726765350394861289480) (lf 133602945163411) (lf 1612345848116297766) (lf 123155772080156)) (node (lf 119307280507029) (lf 68723839311931) (lf 134706483716307) (lf 131956831289446)) (node (lf 999887088878010510) (lf 7584096333) (lf 3514795) (lf 999887088878010510))) (node (node (lf 11208351879) (lf 4094009387) (lf 999920077649821850) (lf 3506545)) (node (lf 10134659219) (lf 101717107957911) (lf 16712016073) (lf 100067235512366)) (node (lf 10404224881745549475850) (lf 1441187618913452064) (lf 139104664576213) (lf 10404224881745549475850)) (node (lf 35736342732817) (lf 133605092909203) (lf 3178789) (lf 35736342732817))) (node (node (lf 9597722763) (lf 1071953480082833550) (lf 16980353237) (lf 83572547584016)) (node (lf 17044108140563) (lf 11511308765289750364184) (lf 1941613) (lf 117660227125306)) (node (lf 12550627467) (lf 14228750536) (lf 1024115) (lf 12550627467)) (node (lf 123708011454623) (lf 1761367) (lf 3424567) (lf 123708011454623))) (node (node (lf 17043571204107) (lf 132503030849681) (lf 14967038111) (lf 100065759117336)) (node (lf 118209782161559) (lf 3959840795) (lf 1974385) (lf 1835104)) (node (lf 8117414157133615939732) (lf 1044953874296258696) (lf 139104597410012) (lf 8117414157133615939732)) (node (lf 1368103) (lf 66526963769431) (lf 3293509) (lf 1368103)))) (node (node (node (lf 9799024774) (lf 1515657) (lf 8265118743802991411352) (lf 3424615)) (node (lf 720655664502898824) (lf 133053390676114) (lf 8781695141208057757862) (lf 138548935098396)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 134156727894226) (lf 133057014022256)) (node (lf 18144022470673) (lf 7583899665) (lf 3424537) (lf 18144022470673))) (node (node (lf 13356032135) (lf 1433647) (lf 122059885199514) (lf 3252619)) (node (lf 12013723795) (lf 101167352135830) (lf 15906660555) (lf 131953073193006)) (node (lf 10671595675) (lf 106115557171361) (lf 138554908754132) (lf 10671595675)) (node (lf 53328528744465) (lf 7852499029) (lf 3309861) (lf 53328528744465))) (node (node (lf 11476787339) (lf 26941189365777) (lf 16980353181) (lf 100065222246416)) (node (lf 30238650327059) (lf 12416639129) (lf 1639378441399271468) (lf 133053390143546)) (node (lf 33537051025421) (lf 127008023044231) (lf 2072701) (lf 33537051025421)) (node (lf 106113677893777) (lf 1540278906820018198) (lf 3211577) (lf 106113677893777))) (node (node (lf 25840603750407) (lf 132504104607889) (lf 123709890961569) (lf 117657945423896)) (node (lf 100615985488007) (lf 103916399648923) (lf 1657386792527921200) (lf 2031736)) (node (lf 18144022454287) (lf 1663115) (lf 1958111) (lf 18144022454287)) (node (lf 11745419399) (lf 123709622509781) (lf 3424599) (lf 11745419399)))) (node (node (node (lf 1543626759) (lf 1400875) (lf 14967087259) (lf 3342697)) (node (lf 792721505079361672) (lf 4094107701) (lf 66528037642343) (lf 1294366)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 2007157) (lf 138554706460786)) (node (lf 35736342749209) (lf 47834460741651) (lf 3326235) (lf 35736342749209))) (node (node (lf 9731907719) (lf 11142049619144025096206) (lf 68725987057741) (lf 3539321)) (node (lf 14161436819) (lf 1515577) (lf 16040878251) (lf 117659958689846)) (node (lf 10537361547) (lf 106115490054320) (lf 1693419988130267192) (lf 10537361547)) (node (lf 88521357631633) (lf 14832804051) (lf 3440943) (lf 88521357631633))) (node (node (lf 13624500363) (lf 62125695688721) (lf 139103322218653) (lf 123154966773776)) (node (lf 87421443301523) (lf 16711688377) (lf 139104396091597) (lf 117660629778496)) (node (lf 121506840682651) (lf 126458200121478) (lf 8389500989) (lf 121506840682651)) (node (lf 123705863905425) (lf 999917878962176198) (lf 3375425) (lf 123705863905425))) (node (node (lf 96216999387271) (lf 63225610018867) (lf 123709958062240) (lf 133051108442136)) (node (lf 6715326495144419672198) (lf 103366643826842) (lf 132507124957360) (lf 133055269191766)) (node (lf 1288047087694561294) (lf 630797) (lf 3227907) (lf 1288047087694561294)) (node (lf 15503515783) (lf 136904298930391) (lf 3318163) (lf 15503515783)))) (node (node (node (lf 4765048839) (lf 12550791339) (lf 14967005387) (lf 3375473)) (node (lf 3422740499) (lf 1396146674501828630) (lf 16712016103) (lf 131951999451166)) (node (lf 17044376608779) (lf 138551351550108) (lf 13724918087124272185396) (lf 17044376608779)) (node (lf 53330676293663) (lf 133605092925651) (lf 3440927) (lf 53330676293663))) (node (node (lf 13490069641) (lf 1360112928808026126) (lf 15101305045) (lf 3277179)) (node (lf 116558434312338) (lf 66524816023607) (lf 130857723248810) (lf 136351656640566)) (node (lf 102815008776331) (lf 178126521466952) (lf 136905574121688) (lf 102815008776331)) (node (lf 106113677910169) (lf 16443449557) (lf 3277107) (lf 106113677910169))) (node (node (lf 112710479126669) (lf 11879702673) (lf 15101321431) (lf 136349106503696)) (node (lf 100615985504407) (lf 4094124083) (lf 16175194287) (lf 133053792796736)) (node (lf 121508719763613) (lf 598025) (lf 139104664527069) (lf 121508719763613)) (node (lf 8265006124671624773784) (lf 999917328870719638) (lf 3522881) (lf 8265006124671624773784))) (node (node (lf 711647915559436422) (lf 11289920813158069854226) (lf 16309346531) (lf 100066027552796)) (node (lf 7896026205551422750854) (lf 1548349) (lf 7852679251) (lf 131956428636256)) (node (lf 720663361889681550) (lf 15906611405) (lf 3326211) (lf 720663361889681550)) (node (lf 127005875298439) (lf 136903762043033) (lf 3490145) (lf 127005875298439))))) (node (node (node (node (lf 1138823) (lf 1515697) (lf 123709622395033) (lf 3260771)) (node (lf 88520417992841) (lf 133603213598867) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 88520954929289) (lf 68723570860061) (lf 134706483716275) (lf 133056342933606)) (node (lf 999886538786652302) (lf 6510190609) (lf 3547567) (lf 999886538786652302))) (node (node (lf 13355835527) (lf 7315234859) (lf 122060556353690) (lf 3539313)) (node (lf 10403094675) (lf 100617327796375) (lf 16040960227) (lf 105564793733166)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 139104933028053) (lf 87421711769747)) (node (lf 53328528777233) (lf 16309182611) (lf 3195173) (lf 53328528777233))) (node (node (lf 10403029131) (lf 1071952929991475342) (lf 14832803997) (lf 85771570872336)) (node (lf 30238650343447) (lf 12953526455) (lf 68727060930637) (lf 123157785346106)) (node (lf 6862900449933387776138) (lf 1630279) (lf 1024059) (lf 6862900449933387776138)) (node (lf 88521223381137) (lf 1540279456911474758) (lf 3473719) (lf 88521223381137))) (node (node (lf 17043571204103) (lf 12953460881) (lf 1843297) (lf 102264782405656)) (node (lf 100615985488019) (lf 3959775259) (lf 62129722695729) (lf 1884262)) (node (lf 8117414157133615939724) (lf 1679563) (lf 139104597409980) (lf 8117414157133615939724)) (node (lf 30239724199943) (lf 53332287348761) (lf 3342661) (lf 30239724199943)))) (node (node (node (lf 1105927) (lf 1908921) (lf 9150562459341049888920) (lf 3457383)) (node (lf 792713258540826760) (lf 3825639475) (lf 1071984270166769830) (lf 100066161770526)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 134156727894194) (lf 136355548954736)) (node (lf 35736342749213) (lf 7584096273) (lf 3490073) (lf 35736342749213))) (node (node (lf 7305658333200028598407) (lf 26941189349415) (lf 1810525) (lf 3375481)) (node (lf 14161207443) (lf 828762948696850582) (lf 15906660523) (lf 102266795671606)) (node (lf 102814874558611) (lf 106115557105825) (lf 138555110105300) (lf 102814874558611)) (node (lf 53330676293657) (lf 6241820693) (lf 3326245) (lf 53330676293657))) (node (node (lf 13624270987) (lf 62125695688749) (lf 139103322218709) (lf 102264245534736)) (node (lf 47830836371475) (lf 16711622839) (lf 16980517101) (lf 136351925076026)) (node (lf 51131384569883) (lf 126458200129735) (lf 8389566557) (lf 51131384569883)) (node (lf 123705863938193) (lf 122610110882003) (lf 3359035) (lf 123705863938193))) (node (node (lf 87420906365067) (lf 1080969475564880016) (lf 123709958095064) (lf 123155503644696)) (node (lf 118208171532423) (lf 103916399583387) (lf 132507124990184) (lf 2064508)) (node (lf 17044242358287) (lf 1679437) (lf 1949918) (lf 17044242358287)) (node (lf 15503581351) (lf 136903762043093) (lf 3490135) (lf 15503581351)))) (node (node (node (lf 2617368583) (lf 32438747504683) (lf 14832787659) (lf 3244397)) (node (lf 1812111379) (lf 7852204085) (lf 1621361844068098120) (lf 117658348077086)) (node (lf 7969822190145161560200) (lf 105565801365660) (lf 68727597867123) (lf 138555109113976)) (node (lf 53328528793625) (lf 63227757748243) (lf 3391773) (lf 53328528793625))) (node (node (lf 110510650499207) (lf 1360113478899417126) (lf 53332555702301) (lf 3187075)) (node (lf 7748434236364146507923) (lf 35737953558581) (lf 16040681643) (lf 123157516910646)) (node (lf 12550643867) (lf 106115490054304) (lf 1693419988130136120) (lf 12550643867)) (node (lf 106113677910173) (lf 16443416787) (lf 3457327) (lf 106113677910173))) (node (node (lf 86321394720907) (lf 62126769446957) (lf 139103053652125) (lf 126453501706256)) (node (lf 100615582834835) (lf 136902151184537) (lf 138554573168844) (lf 123158187999296)) (node (lf 121506572230805) (lf 1646665) (lf 8389369917) (lf 121506572230805)) (node (lf 123708011454617) (lf 999917878962176150) (lf 3440961) (lf 123708011454617))) (node (node (lf 96217938927759) (lf 32439284424723) (lf 123709823844512) (lf 136349643374616)) (node (lf 7895918115861830975622) (lf 103366643761306) (lf 132506990739632) (lf 136353804124246)) (node (lf 1288046537603203086) (lf 14832738507) (lf 3260675) (lf 1288046537603203086)) (node (lf 100617059360903) (lf 123709622509721) (lf 3375457) (lf 100617059360903)))) (node (node (node (lf 9597689991) (lf 11745452171) (lf 14967005339) (lf 3441009)) (node (lf 5570224147) (lf 1396146674501730326) (lf 136905372803273) (lf 133051511095326)) (node (lf 32437673631771) (lf 1581121) (lf 13724936101522781667380) (lf 32437673631771)) (node (lf 18143888220177) (lf 16309199059) (lf 3473695) (lf 18143888220177))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 15101305037) (lf 3391869)) (node (lf 116558702747794) (lf 66524279136281) (lf 130857723052202) (lf 138550679928886)) (node (lf 10671579275) (lf 1679561) (lf 136905574121656) (lf 10671579275)) (node (lf 123705863954585) (lf 14564368533) (lf 3309875) (lf 123705863954585))) (node (node (lf 112159850864778) (lf 16174686383) (lf 15101321375) (lf 138548129792016)) (node (lf 118208171548823) (lf 4094124075) (lf 1958119) (lf 136352327729216)) (node (lf 121508719730837) (lf 14564270279) (lf 139104664527037) (lf 121508719730837)) (node (lf 8265006124671624773776) (lf 1777753) (lf 3547567) (lf 8265006124671624773776))) (node (node (lf 783705509597364358) (lf 11289920815357093109778) (lf 16242229475) (lf 102265050841116)) (node (lf 1253401) (lf 35738222026805) (lf 7852679219) (lf 133055940280416)) (node (lf 8191075032088930599054) (lf 14832738445) (lf 3350935) (lf 8191075032088930599054)) (node (lf 1450151) (lf 136904298930389) (lf 3514795) (lf 1450151))))) (node (node (node (node (lf 1204359) (lf 1450121) (lf 136904298930329) (lf 3342691)) (node (lf 97317584773261) (lf 102266796662930) (lf 1071984270166999238) (lf 131951865233436)) (node (lf 119307817394327) (lf 35738221977629) (lf 134706483585203) (lf 136354877866086)) (node (lf 1318945) (lf 7584096329) (lf 3211529) (lf 1318945))) (node (node (lf 11208417415) (lf 7315267629) (lf 122060556288154) (lf 3309941)) (node (lf 12013707411) (lf 828762948696850582) (lf 16040960203) (lf 1425454)) (node (lf 87421711769739) (lf 1441187618644951072) (lf 138555110105330) (lf 87421711769739)) (node (lf 53330676293661) (lf 1089988771796639890) (lf 3227941) (lf 53330676293661))) (node (node (lf 11476770955) (lf 1450033) (lf 16980353229) (lf 86871082516496)) (node (lf 47830836387863) (lf 106115288719513) (lf 68727060930605) (lf 126456320278586)) (node (lf 1286173) (lf 127008023060679) (lf 942139) (lf 1286173)) (node (lf 106113677893785) (lf 1540279456911474710) (lf 3506487) (lf 106113677893785))) (node (node (lf 25840603766799) (lf 16174817457) (lf 1585320401323098144) (lf 105563317338136)) (node (lf 118208171532435) (lf 11584825526706189451290) (lf 7584194609) (lf 1966192)) (node (lf 8117414155484147122316) (lf 13758980235) (lf 139104597278908) (lf 8117414155484147122316)) (node (lf 56628540203047) (lf 66526426882073) (lf 3342675) (lf 56628540203047)))) (node (node (node (lf 1006706695) (lf 1908873) (lf 9150593986187708924056) (lf 3506535)) (node (lf 792721505079378060) (lf 3557187605) (lf 1071983720075411622) (lf 102265185058846)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 134156727763122) (lf 138554572243056)) (node (lf 53328528793629) (lf 1728595) (lf 3522841) (lf 53328528793629))) (node (node (lf 1188989885655097350) (lf 26941189316623) (lf 68725987057749) (lf 3424633)) (node (lf 12013756563) (lf 101167352037526) (lf 15906463915) (lf 105565330604086)) (node (lf 10537361555) (lf 106115288670369) (lf 2039929) (lf 10537361555)) (node (lf 53330676293649) (lf 7852433429) (lf 3162411) (lf 53330676293649))) (node (node (lf 11476885643) (lf 35737416622097) (lf 139103322218701) (lf 105562780467216)) (node (lf 47830836371463) (lf 136901614297241) (lf 16175177933) (lf 138550948364346)) (node (lf 85837127663781805736280076) (lf 117661167575174) (lf 8389566525) (lf 85837127663781805736280076)) (node (lf 123708011454621) (lf 119311441748119) (lf 3391803) (lf 123708011454621))) (node (node (lf 96216999387275) (lf 1466419) (lf 1013431976714764448) (lf 126454038577176)) (node (lf 118209782210711) (lf 102816351084699) (lf 1085498367919587504) (lf 123159664394326)) (node (lf 1288047087694594070) (lf 761933) (lf 3162371) (lf 1288047087694594070)) (node (lf 12282290311) (lf 119311441764505) (lf 3539287) (lf 12282290311)))) (node (node (node (lf 4764852231) (lf 1342104577746755594) (lf 14832787611) (lf 3309933)) (node (lf 3422724115) (lf 1499191) (lf 136905372803303) (lf 123155906297886)) (node (lf 1269787) (lf 138551351550138) (lf 68727597867093) (lf 1269787)) (node (lf 35736342749201) (lf 1522279351851835410) (lf 3359007) (lf 35736342749201))) (node (node (lf 10268844169) (lf 1360113478899417102) (lf 68725987057693) (lf 3219847)) (node (lf 86321931657363) (lf 66524279136309) (lf 15235375275) (lf 126456051843126)) (node (lf 102815008776339) (lf 106115489988768) (lf 1693419987324829752) (lf 102815008776339)) (node (lf 123705863954589) (lf 14295916693) (lf 3506479) (lf 123705863954589))) (node (node (lf 112709673787531) (lf 62126769446929) (lf 9298167940976408625308) (lf 131951059927056)) (node (lf 118207768879251) (lf 16711622809) (lf 1974511) (lf 126456722931776)) (node (lf 103914386186381) (lf 598087) (lf 68727329235005) (lf 103914386186381)) (node (lf 123708011454609) (lf 972895731106496662) (lf 3473729) (lf 123708011454609))) (node (node (lf 96217938911371) (lf 63225878470707) (lf 1859683) (lf 138548666662936)) (node (lf 7896026205551489900690) (lf 846779546229620890) (lf 1990771) (lf 138552827412566)) (node (lf 122606352326811) (lf 15906480331) (lf 3285391) (lf 122606352326811)) (node (lf 127005875364007) (lf 136903762043081) (lf 3408225) (lf 127005875364007)))) (node (node (node (lf 10134560903) (lf 12550758539) (lf 14966939803) (lf 3457393)) (node (lf 3422773267) (lf 1396146124410372118) (lf 16712081641) (lf 136350046027806)) (node (lf 32437673615379) (lf 35738222010417) (lf 139104933028083) (lf 32437673615379)) (node (lf 35736342732825) (lf 16309215443) (lf 3490079) (lf 35736342732825))) (node (node (lf 2885804043) (lf 1071953480082866342) (lf 16980386013) (lf 3416479)) (node (lf 116558702772373) (lf 66524816023605) (lf 129757540335786) (lf 105565599039546)) (node (lf 12550660251) (lf 1745097) (lf 136905573990584) (lf 12550660251)) (node (lf 106113677910161) (lf 16443482325) (lf 3326259) (lf 106113677910161))) (node (node (lf 112160656171146) (lf 106114751783057) (lf 1827031) (lf 85772107743256)) (node (lf 100615582834823) (lf 4094124059) (lf 1958063) (lf 138551351017536)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 139104664395965) (lf 6936696433977169445004)) (node (lf 8265006124671490523280) (lf 53332287348821) (lf 3178821) (lf 8265006124671490523280))) (node (node (lf 783713206245908618) (lf 102816619585683) (lf 1892455) (lf 105563585773596)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 64329148424243) (lf 136354475212896)) (node (lf 999887088878043286) (lf 15906480269) (lf 3449251) (lf 999887088878043286)) (node (lf 1515687) (lf 123709622493337) (lf 3539297) (lf 1515687))))) (node (node (node (node (lf 1204363) (lf 1908913) (lf 136903761928345) (lf 3359079)) (node (lf 6493974569610265067656) (lf 133053122240658) (lf 1071984270166999206) (lf 136349911810076)) (node (lf 119307817394325) (lf 35738221912093) (lf 133605898215603) (lf 138553901154406)) (node (lf 18144022470681) (lf 6510157841) (lf 3490065) (lf 18144022470681))) (node (node (lf 13355901063) (lf 7315365933) (lf 120960373571738) (lf 3342709)) (node (lf 10403111059) (lf 101167352135846) (lf 16040960171) (lf 123156980039726)) (node (lf 102815008792731) (lf 106115557171377) (lf 136355885498580) (lf 102815008792731)) (node (lf 35736342700049) (lf 6241820755) (lf 3260709) (lf 35736342700049))) (node (node (lf 10403045515) (lf 35737416622125) (lf 14832738461) (lf 95667175669776)) (node (lf 47832447000599) (lf 136902151184567) (lf 1639371844329504812) (lf 131953878499386)) (node (lf 33537051025429) (lf 118210990497927) (lf 207816020082746) (lf 33537051025429)) (node (lf 123705863938201) (lf 1540279456911376406) (lf 3522871) (lf 123705863938201))) (node (node (lf 25840603750411) (lf 16174686353) (lf 123710025179297) (lf 1245208)) (node (lf 118209782145171) (lf 103916399648939) (lf 7584161841) (lf 1982578)) (node (lf 1302559) (lf 13758980235) (lf 139104060407996) (lf 1302559)) (node (lf 12282355879) (lf 66526963769369) (lf 3359063) (lf 12282355879)))) (node (node (node (lf 4764803079) (lf 1044936280432230536) (lf 14967087315) (lf 3539303)) (node (lf 792721505079378056) (lf 7852171315) (lf 1908841) (lf 105563719991326)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 133605831098546) (lf 136355683172466)) (node (lf 18144022437905) (lf 63227757764691) (lf 3244315) (lf 18144022437905))) (node (node (lf 84122371432583) (lf 25841409253391) (lf 53332555767837) (lf 3449251)) (node (lf 14161240211) (lf 100617260679318) (lf 16040878283) (lf 1490998)) (node (lf 102814874558603) (lf 869298094524989600) (lf 1693419988130267224) (lf 102814874558603)) (node (lf 88521357631641) (lf 14564368595) (lf 3359023) (lf 88521357631641))) (node (node (lf 13624369291) (lf 62126769446959) (lf 123709890863261) (lf 1179664)) (node (lf 47832447049751) (lf 12953526425) (lf 16980484301) (lf 1572928)) (node (lf 103914654638235) (lf 126457260597382) (lf 8389501021) (lf 103914654638235)) (node (lf 106113677861009) (lf 122610110881943) (lf 3350935) (lf 106113677861009))) (node (node (lf 87420906365063) (lf 32439284441139) (lf 123709958095008) (lf 131951596797976)) (node (lf 118209782145159) (lf 103366643826858) (lf 132507124990128) (lf 131955757547606)) (node (lf 1288047087694594062) (lf 893005) (lf 3195139) (lf 1288047087694594062)) (node (lf 15503646887) (lf 123709622509769) (lf 3244381) (lf 15503646887)))) (node (node (node (lf 2617434119) (lf 102816082649227) (lf 14832722075) (lf 3285391)) (node (lf 1812127763) (lf 1396146674501828646) (lf 16175145191) (lf 126454441230366)) (node (lf 17044376608787) (lf 138551150198940) (lf 68727597867061) (lf 17044376608787)) (node (lf 53328528793617) (lf 14430150867) (lf 3408159) (lf 53328528793617))) (node (node (lf 110511187435657) (lf 1360113478899384334) (lf 12839492372788570325020) (lf 3244411)) (node (lf 117108525703317) (lf 35737953558553) (lf 130857723248842) (lf 131953610063926)) (node (lf 10671579283) (lf 106115221553312) (lf 136904835801273) (lf 10671579283)) (node (lf 88521357598865) (lf 14832836821) (lf 3522863) (lf 88521357598865))) (node (node (lf 112710479093899) (lf 12953460911) (lf 1843423) (lf 133050571571216)) (node (lf 87421443301511) (lf 1531963) (lf 16175194343) (lf 131954281152576)) (node (lf 103914654638229) (lf 7047028807) (lf 14020088509751603462204) (lf 103914654638229)) (node (lf 8264866511433774596240) (lf 999917878962077846) (lf 3506497) (lf 8264866511433774596240))) (node (node (lf 96217938911367) (lf 63225610002451) (lf 23757471843) (lf 86871887822876)) (node (lf 7896026202252887867526) (lf 102816283967642) (lf 7852679267) (lf 126458870415456)) (node (lf 122606352326807) (lf 13758980237) (lf 3293443) (lf 122606352326807)) (node (lf 127005338427527) (lf 119311441666201) (lf 3440993) (lf 127005338427527)))) (node (node (node (lf 10134610055) (lf 102266259726474) (lf 122060556353738) (lf 3482023)) (node (lf 5570256915) (lf 101717107957927) (lf 16175145161) (lf 138549069316126)) (node (lf 32437673615371) (lf 1441187618913452080) (lf 136905641320661) (lf 32437673615371)) (node (lf 53328528777241) (lf 14430134419) (lf 3522847) (lf 53328528777241))) (node (node (lf 2885902347) (lf 1071953480082866318) (lf 15101304989) (lf 3383707)) (node (lf 1237015) (lf 66524816023577) (lf 130857051963562) (lf 1523770)) (node (lf 12550627475) (lf 1745101) (lf 136904768684216) (lf 12550627475)) (node (lf 123705863954577) (lf 14832803989) (lf 3359031) (lf 123705863954577))) (node (node (lf 1171471) (lf 132504104607919) (lf 1826975) (lf 86871619387416)) (node (lf 118207768879239) (lf 3959840811) (lf 16040911023) (lf 1753174)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 139104127525053) (lf 8117288054694580748428)) (node (lf 19596214316) (lf 53332287348809) (lf 3227973) (lf 19596214316))) (node (node (lf 783713206178758790) (lf 133603213631667) (lf 57731273252903) (lf 1277980)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 7718199347) (lf 138553498501216)) (node (lf 999887088878043278) (lf 1062970472097464460) (lf 3482023) (lf 999887088878043278)) (node (lf 1368201) (lf 136903762026649) (lf 3162467) (lf 1368201))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a38ac39d07a1 0x1a8a353c65104a2 0x1932351c25104aa 0x191e3518647049e) (w 0x1652303c63f0c0d 0x1a8e2e885958c7e 0x18bc2d8471782da 0x1c6e31f85d08e33)) (q (w 0x175a2ecc5830bb1 0x1c762ce83250b02 0x18b238fc11505e1 0x1c8e2e987218c5e) (w 0x186e316862f0c35 0xd02392c4790909 0x18fc2d7472787ee 0x18b431785f68e53))) (q (q (w 0x1cae248852e8c5b 0x5c4396c5950be5 0x1cc631f862a8e5f 0x172a399c63f0be5) (w 0x17c42d445cb8c7e 0x1cd619c81df0bc2 0xabc39bc1fd0551 0x16be38d85ae8e73)) (q (w 0x167a38dc7310b7d 0x18a4309459f8b06 0x161a264c4c90b4a 0x86412145878bf6) (w 0x184e0f282328b4b 0x1862398c21105e5 0x93c19246198e52 0x16cc30f859a8e77)))) (q (q (q (w 0x1cf606f83d68c3f 0x1cfe0cc81950ca1 0x60a3a0c2830011 0xae414b474381da) (w 0x1d1e30f816e8e8b 0x5c238fc2f90e3d 0x17423a4c1930186 0x10f436e45cb8b96)) (q (w 0x132c275474b8da6 0x1d3e22b846e8e9b 0x12da3a8c51d0a19 0x1a8c0b847538996) (w 0x100c23847558646 0x1d6618782f08eaf 0x17e23adc0db02f9 0x1d7e2eb875d8bf6))) (q (q (w 0x17023b0c265066d 0x4c4004457d8afa 0x18f42e64763825a 0x113422583408b9b) (w 0x1c9e1f68726889b 0x1d3a3b2c1f50479 0x15fc2d94767887a 0x1da62ea82370b67)) (q (w 0x14ca3b5c63f0b7d 0x1dac2e8476d8e46 0x17123b8c29b0edf 0x167414d87738b02) (w 0x1dde21e846e8eeb 0x16642f4c62f0bd1 0x179a3bdc3c70ef3 0x18fe31585e78c7e))))) (q (q (q (q (w 0xa723bec57d0b31 0x3e23bfc59d0ee6 0x160c2db4781814e 0x16de22283408b07) (w 0x1acc35883e10d71 0x18ee31e863a8f07 0x1bf22c0c5810b39 0x167635986d30572)) (q (w 0x77c2e486350b45 0x172609c80088b47 0x169c13d85750b71 0x77c2bd85aa8aeb) (w 0x16ae068817c8af7 0x147429e4785826a 0x1e2622c856a8f0f 0x14fa3c5c14105e5))) (q (q (w 0xc34178478d8402 0xbc402682ee8f1f 0x1e4e3af83228f23 0x223cac13d0305) (w 0xe7c1e94797842e 0x1e6e10c823c8f33 0x77a3cec2190975 0x1da419144c98992)) (q (w 0x1e8609b817c8f3f 0x17023d1c51d0a71 0x56c05d45c18e32 0x90a0adc0a1077e) (w 0x9fc346471983ea 0x1a7c2a085430d36 0xc0417f86888f4b 0x1b1417f86828f4f)))) (q (q (q (w 0x1eae38e81708f53 0x2ea160c5a30581 0x54e05183bf02a6 0x5c22d1c217047d) (w 0x9023d6c2370c3e 0x1ec60f387af84ae 0x1b1434b811b0d05 0x34c13e82a88f67)) (q (w 0x1ede1af84f08f6b 0xc923dcc57f0c39 0x186427447bb849a 0x11402480868c33) (w 0x1efe0d7817c8f7b 0x9b417747c181b6 0x1f1617c87c38422 0x8e23e3c20b06c1))) (q (q (w 0x18cc2b645c18b82 0x77c00085a10adb 0x1f2e24785308f93 0xc8a3e6c3e70a65) (w 0x223e7c2350b5e 0x1c6c29a47d1826e 0xae4339471b8536 0x4f421147d3856e)) (q (w 0x1cc617c87308fab 0x1f323ebc2bb0a65 0x79424147cd8576 0x170e2bf85c28fb3) (w 0x1f6e024804b097d 0x1d123eec38b0c9d 0xc923efc3250ede 0xe2c37247e18572)))))) (q (q (q (q (q (w 0x1f9624885348fc7 0x17523f3c4cb0971 0x14442b0457f8afe 0x15fe2bf861c8fd3) (w 0x1a6230ec4cb0ac1 0xae434747eb8716 0x16de22085b68fdb 0x1f7437247ef883e)) (q (w 0x8d23f9c6e10fe3 0xe7c21446198c32 0xee429347f5827e 0x1fe63b782988fef) (w 0x13043f447fb8642 0x1ff620a82f28fd3 0x8fa3ffc13f0845 0x170c305480183f6))) (q (q (w 0x182e21587e88b87 0x159a401c3b30749 0x7040be4805877a 0x202621e846a900f) (w 0x1a62405c30d0ac9 0x93432a480d89e2 0x8a412786a98d52 0x1aa632386a8901f)) (q (w 0x11aa408c2bb0db5 0x10a2409c3af0762 0x18bc3044815873a 0x205e21d83408c13) (w 0xd02181c3030cf9 0x81c2774819876e 0xfbc1a0481b89d6 0x10041a0481d87d2)))) (q (q (q (w 0x208621c8816903f 0xbda411c3e50a65 0xf34235482584da 0x14e4105853c904f) (w 0x20ae2d982349053 0x38c0be80ad0e71 0x20be2be8298905b 0xce4000856d0bb9)) (q (w 0x177628686e68adb 0x9be13782730f91 0xcca139c55d0a55 0x5fa418c3350406) (w 0x11d4285483380d6 0x20de13f82ae906b 0xcec19f840b08e1 0x20ee13f82f69073))) (q (q (w 0x158241ec2c30665 0x128429c483f8772 0x1ac0df817e9083 0x211601c83409087) (w 0x1192423c35b0699 0x17ec31047938f26 0x21261ce83d28c43 0x212e22283630849)) (q (w 0x142239ec7270e79 0x21361cd8423077a 0x1592427c3e308c9 0xfd429c4851887a) (w 0xd6c1e948538942 0x194324485587b2 0x15d40ef46a18d42 0x215e1bd808a8aeb))))) (q (q (q (q (w 0x21660b687790789 0x216e21483730845 0x143a42ec0c502d9 0x754237485f84fe) (w 0x218e23c850890c3 0x219614c877d02e1 0x149a433c3090641 0x1db419048698a0a)) (q (w 0x21ae09e82f08edb 0x4f421484b505ed 0x21be13284ec90db 0x21c62b4849509e1) (w 0xd02439c1c50665 0x207a43ac40307fa 0x46c0b6481f87f6 0x3141f1877a90ef))) (q (q (w 0x62432e477b90ba 0x200412148798c82 0x21ee26784b69003 0x5fa2fcc6210bf1) (w 0xda425f46218252 0x1dce3b985ea90fb 0xbe4179487f8532 0x17f42cf885c9103)) (q (w 0xf143bc81709107 0x20ee10e883a8ef3 0x222442c263066d 0xb24156488780a6) (w 0x21ca444c0dd03da 0x178c19c48738616 0x16fe39985be8bc7 0x15aa399c29908ca)))) (q (q (q (w 0x17ec2f5488b8946 0x223610e87408bd7 0xcda447c1d108e1 0x17644334891859e) (w 0x176c2e348678bfa 0xf4401383d28b8f 0x22561ed846a9127 0xa7244bc2650661)) (q (w 0xd3c1e848998b8e 0x33c0b6489b9126 0x17dc2f483c4913b 0x228626d856a913f) (w 0x126424381fd0a7d 0x177e2ef83389147 0x229624380290699 0x14742b048a7890a))) (q (q (w 0xd8c21d841e9153 0xce62f083389157 0x14222f0c363083d 0x13542b548ad8a56) (w 0x22c626a881a915f 0x107a459c3ff0a79 0x50421448b5876e 0x22e60678298916f)) (q (w 0xc82433c86708c9 0x22f629a88bb8e46 0x112e290844b0ac1 0x22fe23783b708e1) (w 0x11aa460c44d0ac1 0xd8c1a048c388ae 0x5f40238180918b 0x232608a82f6918f))))))) (q (q (q (q (q (q (w 0xc92465c2bf0ed9 0x9415348cd856e 0xb1c29e48cf8552 0x29605280ba91a3) (w 0x1aa240ac45d1029 0xef413946a98636 0x210e22d884284e7 0x22bbc5770001)) (q (w 0x15bc00045798af2 0x15c62b880008adf 0x77a000c5730001 0x169c0ef45738b42) (w 0x77e2d481de8b43 0x151a2d3c6370a8d 0x18f42c945478c72 0x162631785888b27))) (q (q (w 0x16322c5c5fb0b15 0x18cc2ff458d8bb6 0x16b631985ac8b53 0x18022b7c6350add) (w 0x18a42b845db8c52 0x177e31485de8ae3 0x22fdc6170c05 0x185c2d040018c2e)) (q (w 0x15de2f885768b43 0x164219cc5f10671 0x173c2de45918b9e 0x15e62e785788b7b) (w 0x1dea2e7c3b310d1 0xd8c25b45f18326 0x180617f83208bff 0x1ce2301c01f01ed)))) (q (q (q (w 0x176419146178156 0x18be2bb85ba8c53 0x18ce299863f0789 0x18d62cc87210a69) (w 0x143a31bc4d11035 0x15aa31cc50b0766 0x32c2bc463d89ae 0x2231fc171019a)) (q (w 0x18123bdc0e901c6 0x72c23746058af2 0x1c8c29a4869889e 0x123c469c3250e47) (w 0x13ae27784eb048a 0xaa241ac26d1069 0x159a46ac28101c6 0x7ec15348d7861a))) (q (q (w 0x236e062885891b3 0xc82319c0c70c65 0xecc2b248dd8d46 0x238606383c491bf) (w 0x18ca471c0210011 0x63c3bc46338576 0x1852472c3e5018a 0x602263c4c70672)) (q (w 0x13f4299461580de 0x130c39a48e78532 0x148c2b044c3898a 0x185e0588616898b) (w 0xf6239ac26d05e1 0x149c2b048e98046 0x23b60d2879291d7 0x23be23080db07a5))))) (q (q (q (q (w 0x20fa478c09f0af1 0x6ac190483f876e 0x23d606d83d691e7 0x146a392c4db0e49) (w 0xa4e29785350526 0xe5247bc1ef0559 0x26e1e183c70136 0x10de2ef85ef086d)) (q (w 0x2222efc4cd0bfd 0x13543a6437786ee 0x17fe3af84648bdf 0x11742b5474d8642) (w 0x23e609888148ebf 0x50447dc3690849 0x23fe27c872a91fb 0x24060a08369084d))) (q (q (w 0xf12481c0a5021d 0xd7424344f989f2 0x227c2324905891a 0x23b617f88ec920f) (w 0x17ba484c28705ed 0x4bc179490b86be 0x2bc1d2490d843a 0xd8c455890f884a)) (q (w 0x244622b833f0876 0x22ba489c0ad0551 0x56c089491588ae 0x23620adc3330222) (w 0x1164237491784fe 0x246e26788ea9233 0x2ea48ec27f054d 0x28608881130142)))) (q (q (q (w 0x110e22384430681 0xf5a48fc37909a5 0xb1c1984921868e 0x249614482ae9247) (w 0xd02493c55f05e5 0x229a1f5c3f507d6 0xd02453c48506b6 0x14fa494c40707fe)) (q (w 0x24b6276892b8406 0x14fa487c90f083d 0xc0419042d385a6 0x24c60968422925f) (w 0x21ea499c3110acd 0xbac25e487b86c6 0xd8c42584cf0ace 0xbcc0568286926b))) (q (q (w 0x129c2ad893785de 0x21ec2b489349273 0x24ee26d847a926b 0xaba49ec9350ad6) (w 0xb2c29f493f84fa 0x24b24a1c4991283 0x24b626584d5093a 0x107a4a2c5b71151)) (q (w 0x22a24a3c37906ea 0x251c1f54949888a 0xbc24a3c39d08ba 0x251c4a4494b84fe) (w 0x4f4179494787d6 0x253622f817e9293 0x20a24a7c51d1051 0xf8c47049518a46)))))) (q (q (q (q (q (w 0x16dc262834091c3 0x5bc08c863e898b 0x246e48d83408c7f 0xbba316c62d08c9) (w 0x13f414c4953861a 0x2556067817089fb 0xcca4abc1c90665 0x189428c4959858e)) (q (w 0xe7428445198672 0xc34167833292b7 0x257e0a0883a92bb 0x25861d080e707a5) (w 0x10a24b1c51f0a11 0xd024b2c3a3027e 0x259e265890b107e 0xf1a4b4c28305ed))) (q (q (w 0xce4312496b8686 0x24c61d189308c4b 0x25b624c82d50a7d 0x174429a84e70649) (w 0x1c9c47a496f8e42 0x144e289876c91eb 0x246a4b8c0e302f9 0x2c41d2491b889a)) (q (w 0x25d61dc852892e7 0x3640c049778a76 0x25ee10e82f292f3 0x8d24bec21705e5) (w 0x10d4433497f8422 0xc2421a879290cf 0x260e15f86b89303 0x1ada4c2c21905ed)))) (q (q (q (w 0x974120498784aa 0x262e10e82f69313 0x1d324c6c5430d55 0x15ca4c7c3e7057e) (w 0x91c0ef4991848e 0x265609e84289327 0x14224cbc13305e5 0x9024ccc3b9075e)) (q (w 0x11ec25f499b80e2 0x267e23c8998933b 0x34609b80d10305 0x205a314c6290bd9) (w 0x10ac2324817876e 0xa4e31282929343 0xbc2312c2631121 0x124446949a38506))) (q (q (w 0x7ac11e48d3849e 0xbcc05682ee934b 0x26a62f98464934f 0x1504361827f0df5) (w 0x68c33b49ab8a86 0x26be2db8422935b 0x20a24d8c1e1046d 0x1fac34a49b38a52)) (q (w 0x78438d47eb8c8a 0x26d6242848d091e 0x26de054801f0011 0x26e61a083b70845) (w 0xc924ddc2a305ed 0x3ac00447718ee2 0x26fe0548008937b 0x1e824e0c2850a1d))))) (q (q (q (q (w 0xd6c1a747a181ca 0xe7c4e1c3d907a6 0x271e1ce850e938b 0x2702110c2210f91) (w 0x216c4dc47c9873a 0x1dc615b87709373 0x121624282010919 0x5f24e0c13b0fa1)) (q (w 0xbdc35f49c981ca 0x19fa13ac26d04ea 0x4ec0bf49cb8892 0x7f414482a8939b) (w 0x8444124925924a 0x1ca43b58233053a 0x15ce2d68572904b 0x8ca2d6c24f1199))) (q (q (w 0xd741eb45af8b5e 0x1dac14b48cd86be 0x12bc45a49cf8ba2 0x2746045864e916b) (w 0x12f24e9c55d0a51 0x27561b1842506f2 0x275e01080230919 0x60a4ecc24f0f9d)) (q (w 0x10924edc1370156 0x10924eec1290892 0x277e45b83a50762 0x2786001800701ed) (w 0x1bda1d8c3b10749 0xe6c4d749e383ca 0x237c4d749e58682 0x8ca220c33d0882)))) (q (q (q (w 0xb9c25e48df83c2 0x26be2b085630826 0x10923fec55f0ff9 0x15aa4f3c4bf0ad2) (w 0x279a20cc4a50832 0x1ff63fe856505d2 0xb9c2b5840f0ac9 0x26bc20c87fd094e)) (q (w 0x142c28480b1050a 0xdd425f44198a3a 0x93c30c47fd8972 0x17c37286198d9e) (w 0x19432749af8116 0x18644f4c69113cf 0x1a9422f89af0dca 0x15ac25b84c106fa))) (q (q (w 0x8344cc8341091e 0x10924d7c35f040e 0x215e02f89e910ae 0x1a04369830913b1) (w 0x139411a49d98dfe 0x276423285fd0b06 0xdec30c8091030a 0x1094215843b088e)) (q (w 0x81c42b848f07b6 0x26641af8341041a 0x3d41a5802a86f7 0x1b84015c40507e2) (w 0x2c41bd807d0fba 0x83435282010a16 0x1bba03ec50906be 0x15f414e80cf102a)))))))) (q (q (q (q (q (q (q (w 0x1c040f282390b62 0x215c03e86b70d32 0xd04285826d0d4a 0xd7c103820d1332) (w 0x109421d840880fb 0xd7c1a080eb01ae 0x10ec22389d881eb 0xd0437287dd084a)) (q (w 0x60c037805f06be 0x266407a817d030a 0x26bc2b4807d0d4a 0x2234173833106c6) (w 0x84410c821d05da 0x26641a085370832 0x2c41af8285040e 0x1aca03ec50b0a12))) (q (q (w 0x15a44ea40f593c6 0x26641af83410ffa 0x93c06787ac8697 0x1b8c36786df03ca) (w 0x21621bdc6910d5e 0x1adc34c86ef019e 0x76c045805f06f6 0x215e06783c48c33)) (q (w 0x215c36885ad0cd1 0x16642ca85e90ba2 0x7943b8488d82de 0x1a5c32f80c7049e) (w 0x1abc44686930d1e 0xae015805f0dca 0xdf43528619080a 0x4f409984bd0012)))) (q (q (q (w 0xd8c1ce841511fa 0x2c414283db071a 0x13742b4850b0a12 0x1b9230cc1150ffa) (w 0x1a9404889e906f6 0xd8c09e84bd06fa 0xcc430c87fd09ba 0x142c058828505d2)) (q (w 0x81c03e834b0a6e 0x26641a08201041a 0x14241ce835f0a12 0x1b3c39f87ea86f7) (w 0x1a3c0cb864c8c33 0x24430c47eb8da6 0x4f425e846f06fa 0xdec0c28363082a))) (q (q (w 0xba41988569041a 0x142c05882850696 0x1f43fe8537040e 0x14244cc835f0682) (w 0xd8c21d842480fb 0x824015434b88ae 0x4f40c2800905a2 0xd2c23788fd022a)) (q (w 0x7f4352881f102e 0x115c202856b09ba 0xa141ed838d0802 0x142c058807d0a76) (w 0x1022015c509073a 0x21fc470420985aa 0x1dcc470437b818e 0x1b841bd86668c33))))) (q (q (q (q (w 0x82420386af0dbe 0xe34136839d0056 0x1f429d82b11332 0x19fa015c50b0a12) (w 0x1f635f86910236 0x82636185430dfd 0x229a1bdc43508c9 0x228426d83cb0932)) (q (w 0x30c3d543cb8a12 0xae1e5802a8ee7 0x12843db82030a75 0xac26a85df0682) (w 0x33c432402b9332 0xae01588288797 0x13a4446c24f0d9d 0x1ff426984b891c3))) (q (q (w 0x276609e82f6935f 0x1de06b80770301 0x238a2d5c1370b55 0x238e11f823d008e) (w 0xaba4f1c2f3134e 0x14aa157c1f301ba 0x13c231cc50b0c72 0x18b429949eb89b2)) (q (w 0x172609a85c88c5b 0xd324f6c0b10851 0x11e4246434d920a 0x27be23c8486920b) (w 0x27c610181fd0479 0x149a4f9c1b70c29 0x22292c525100a 0x17243614805826a)))) (q (q (q (w 0x1b1c1c5864a93eb 0x27e626584ec93ef 0x11c24fdc1231391 0xe844e149fd903a) (w 0x118409a89c893ff 0x1ac0378008826b 0x280626d848a9393 0x60a501c0230305)) (q (w 0x280a502c9bf00f6 0xbca501c46101d6 0x281e09c817f0092 0x26de0bf89b705e1) (w 0x26da504c51d0ac5 0x13742d249b7940e 0x281e10c84be8b4b 0x3c2505c2d1066d))) (q (q (w 0x266a506c3d31126 0xc64179499b83d2 0x7a4038823a941f 0x941204a1184b2) (w 0x26fc509c569003e 0x14ea50ac2ad054e 0xee43c64a178402 0x11c250cca170a52)) (q (w 0x12442744a1b830a 0x11c250fc24f143b 0xc3c4cb4a2183aa 0x288e1868330932f) (w 0x288a512c04f0285 0x12742784a2785a2 0x28ae12d84f09453 0x1592516c5450d35)))))) (q (q (q (q (q (w 0x4cc2114a2f8b6e 0xd7c1ad87249463 0x121c10382409467 0x28d61b48008890f) (w 0x18ca51bc5430d3d 0x28dc346463387ca 0x28ee16382a69473 0x28f636583e50cc5)) (q (w 0x28fe35c83e50cc1 0x19aa520c2c70a7d 0x1bf2521c3e107ca 0x2916521867307c6) (w 0x1bb637683e70cd1 0x1bca523c2c3066d 0x1b7a379ca450dda 0x1c62524c66707c6))) (q (q (w 0xd94210471989be 0xd7444d44218876 0x12411e4a4b87a2 0xa9c0548288949b) (w 0x13742b54a4f855a 0x2936526824094a3 0x902529c87508e1 0x14fa52ac2070402)) (q (w 0x26fa1e8c3d106ba 0x295e17882f3042e 0x1a5252cc42b0845 0x1cfe39f8645035a) (w 0x294a52dc43f0e9d 0xfbc40b4a5d889e 0x297e0df846e902f 0x298619d833f0811)))) (q (q (q (w 0x1c524e9c3bd13a5 0x13542ef471588ba 0x1e7626e879c8bbf 0x1faa3a1c4610e85) (w 0x117c4ee473f8e7e 0x27760e786248fd7 0x342376ca430dd9 0x117c31040d188be)) (q (w 0x1e8623087a08c43 0x26924edc45f13b5 0x35c4f944df89be 0x16ae22f85aa934b) (w 0x10824f9c4d513f1 0x117c436442188ae 0xf461fa83d090db 0x260247ac46111e9))) (q (q (w 0x13642b54981834a 0x22ae22b88aa93f3 0x263a49ac4451269 0x111449e498f8356) (w 0x23a600f88e8927b 0x50e00180050285 0x22921c8c3910671 0x2342452c72508f2)) (q (w 0x7c15648d1903e 0x48e09189709487 0x201a531c19f0cf9 0x244c4b8480788b6) (w 0x117c2b5491381c6 0x299e06c817c94cb 0x14410f4a698252 0x1c3a10fc4b9096e))))) (q (q (q (q (w 0x123225bc7030922 0xecc1e9434d869a 0x29ae05380f0891b 0x172536c4570849) (w 0x29c1784a6f86fa 0x29ce07082a894e3 0x207253ac4d509dd 0xe242614a77889e)) (q (w 0xece1d985288713 0x26ca53cc2570661 0x124429849b3877a 0x4fc4f682f094f7) (w 0x86426e89e293db 0x29fe1ce889294fb 0x2a0608c81170af1 0x22da541c1330849))) (q (q (w 0x1c41214a8586d2 0x12ec49d84bc950f 0x24ee13f82ee897b 0x9fc48e80250551) (w 0x149629285629513 0xf4c1ec835b1031 0x148c1db853c9033 0x290e0108a429517)) (q (w 0xdfe025804106fd 0xfc4546c40501e5 0x14a613f8528951f 0xaa2548c1f30485) (w 0xe3452c4a9381ce 0x2a56248848094b3 0x290254bc1410011 0x125c278497792ee)))) (q (q (q (w 0x4fc471449784ca 0x14ec4ba853e91c7 0x11b4102815a9533 0x1c6a0adc1d3066e) (w 0x1c6e15d83e5018e 0xb2454dc1e70559 0x1b8c0f286ae953b 0x14ec2ad84f2953f)) (q (w 0x13ce1328897093a 0x1f9a44bc51d0a75 0xc342b147e789aa 0x2a8616884f28ac7) (w 0x19a606780c30cd1 0x2a8e0d1819f0c81 0x198c34680c50d81 0x198406286b0954b))) (q (q (w 0x64c32846698cd2 0x79438246b1831e 0x206421147058d72 0x2a9e22e839d10b6) (w 0x882554c0cf0535 0x2aae11b8233007a 0x13de29884f70901 0x1d1424085111069)) (q (w 0x1c842be86090a62 0x170e2e18480906b 0xc8a556c01f02f9 0x150437d4aaf849e) (w 0x16f43134ab18dfe 0x203c32386d68b7b 0x23410280888c4f 0x81612e8334811b))))))) (q (q (q (q (q (q (w 0x16b212ec27f0a19 0x5fa323c2b70ff2 0x23ca3fcc45b0382 0x10b419c480f8bb2) (w 0x2ace10c899691e7 0x49c4dbc9b702f9 0x23ce21888f2956b 0x2ade0fc80dd0559)) (q (w 0x120255cc4f5149d 0x8743c54abb83ca 0x2af61d187fe8f17 0x168a55fc21b047d) (w 0x275c1a645a380da 0x2b06092883293af 0x14ea561c3a30a19 0x101429e4ac5892a))) (q (q (w 0x13341b184ba958f 0x2b2e4348a529593 0x2b3612b81c51121 0x23023e5c5110f95) (w 0x103c28648c1899e 0x2b462ca816e959f 0x2b4e2ca82e102d9 0x5b42cc82d9105d)) (q (w 0x2b562a286f0905f 0x24a429f4ad78d82 0x2b6616a84d1093a 0x58256dc4570845) (w 0x14742b24add816a 0x225644a853495bf 0x120424183570925 0x1edc1bc834086af)))) (q (q (q (w 0x10ec43a448389de 0x207c238449388de 0x29d2570c46f089e 0x11e420c4a758996) (w 0x2b9622f818295c7 0x15da4f9c26513e5 0xa12573c06900ce 0x19a43494ae98162)) (q (w 0x2bae1328a748d27 0x8d2241c3b70905 0x7043a74aed8c3e 0x2bc6267881e95df) (w 0x13ba1a6c4790699 0x26c41564af384c2 0x1d542e880bf0e52 0x293450a49b18646))) (q (q (w 0x2bd60698008942b 0x29d257bc207112d 0x13044544af9848a 0x123c3c984e90856) (w 0x2bee3c3889707b6 0x11aa24fc49f0681 0x11ba57ec8510fee 0x129448741d183a2)) (q (w 0x15043784aff8a46 0x2c0615c83208de3 0xc8412a82b90d6d 0x11942fe85d90f26) (w 0x2c1615c86789607 0x76a583c3e10dd1 0x29542784b0988be 0x9ea52ac2f91606))))) (q (q (q (q (w 0x1cd43a2462f8c5e 0x171c12081e114aa 0x1cd636784650bfa 0xbe452ac54b0ed9) (w 0x15542994b0385e2 0x1744585c62b0642 0x2c0c13687450ed6 0x1b3c12081e10572)) (q (w 0x1ba435787350dd6 0x86411f47358266 0x954247880c9607 0x95615c83250a6a) (w 0xae44aa848f0c69 0x1b3c357869109e2 0x18d6374805f0fc6 0x6bc0c28b03160e))) (q (q (w 0x9343f0480d9612 0xc8c39882348fc3 0x16544aa86908e63 0x1f843674b038ba2) (w 0x1ba435789e91606 0x2034586c6a50fc3 0x203658481af030a 0x18c44e88f110ad)) (q (w 0xe1c34885e300c2 0x14cc23283a90862 0x16542f387210eba 0x17442e985d71606) (w 0x1abc36782b9064a 0x18637486eb048a 0x6bc0c2880d160e 0x78411840639612)))) (q (q (q (w 0x2fc17982ad0422 0x5bc0b882f9022a 0x17642c1859f0646 0x123c2a5852e8463) (w 0x79c50a480d89e2 0x119440687e291e3 0x93411885fd0c62 0x203634888f10d4a)) (q (w 0x90411f81f30f2d 0x203402f89e90d4a 0x1bac37486cf0f6a 0x20362a086e68f2f) (w 0x1bac3cb81fb123a 0x6bc0318b070f2f 0x1192031c1851612 0x155629983210aaa))) (q (q (w 0x165439085d10be6 0x18ac2aa48f18b32 0x17143b5875d0ba2 0x1db428b827a8aab) (w 0x417c85b90a26 0x4c136809d05e2 0x2aa414c81150076 0x19140678955113a)) (q (w 0xae4478855508be 0x196c0c282d70c92 0x193a000c3e10c9a 0x1df4554401380c6) (w 0x1a9431a873480c7 0x76c58380610fc2 0x1962030c45f030a 0x18603080018002)))))) (q (q (q (q (q (w 0x1192289c38b0e19 0xb2403045b9960e 0x1b400440138026 0x86411f89a71422) (w 0x52c190406184b2 0x1d742e8889d08ca 0x18d62e2876b0b02 0xbc2030c31900c1)) (q (w 0x13c438647358632 0xc9424784e7048a 0x165439085d10a6a 0x1823bec16d0b32) (w 0x482581c0130386 0x2742b8c5710b1e 0x5c40b681e300ce 0x219c0f1caa90532))) (q (q (w 0xae406788f10aaa 0x219a2c7c3e10d5e 0x163c34586770572 0x9b439a4b0f87c2) (w 0x18d43be8299022a 0x2c3c375477d819e 0x45c5734b0f85ae 0x264c2cf8955113a)) (q (w 0x219c23282b30bfa 0x1ba2588c4351302 0x1b3c58186a5161e 0x4c0db81c3030a) (w 0x2c3e0a082f69607 0x2c4e02280490115 0x5c430fc61f0471 0x78405f8211162b)))) (q (q (q (w 0x2c5e15382a905ee 0x222418c897b0011 0x2258cc7b512f7 0xe3412e4b1b9512) (w 0x2c7e10e8a0e963b 0x2672590c8890011 0xaa415682ed03f2 0x10740048a8901ba)) (q (w 0x7e63da8b190282 0x7e24cec5410e1d 0x4c5818b198386 0xac4433867e9607) (w 0x1df2591c6cf07c2 0x1a2436e83e10562 0x1df416486ba8efb 0x1ba43becb230d3e))) (q (q (w 0x70c0db8b031647 0x1eb2009c1850026 0x4c3704b0380ca 0xaa406e8a968027) (w 0x16442f24b258f6a 0x48604f83950242 0x1a921cac2190d49 0x78411685918482)) (q (w 0x18ba593c24500be 0x1694352462f813a 0x1a8412687ce9653 0x84432482190d4a) (w 0x2cb64f483949657 0xe52597cb2b12aa 0xd541cac8f31326 0xacc0678465078e))))) (q (q (q (q (w 0x131a479c3230642 0x155c11284e506de 0x14f42888395044b 0x23cc1ed83df07ba) (w 0x17cc19183210566 0x165431d85e90ba2 0x2cac59785970b32 0xe5617b82f105f2)) (q (w 0x8f4263ca290d51 0x1396191824511e6 0x14fc24e879b0d51 0x78412284e507b6) (w 0x17442f9829d0646 0x16642ca857d0bd2 0x200435244e5819e 0x2cbc4aa805f13d2))) (q (q (w 0xe54357826d09ca 0x13a43f1865489cb 0xf6c29f848f093a 0x17cc14c8465063a) (w 0x166c2ca857d0f72 0x1abc06789550b32 0x15441798b2d0fc7 0x9b427282f90aa6)) (q (w 0xf6c4d44395872a 0x70c0c2839491e7 0x1a440998013035e 0xe5600982d5035e) (w 0x14fc281849d135d 0xe5437549a98a7a 0x41410082ac872b 0xb3429e853b1657)))) (q (q (q (w 0xbcc0228164965f 0x1aa44f48754808b 0xab405f823d0d4a 0xb9c1008207093a) (w 0x2224004804505f2 0x14a44ba80b70a7e 0x6bc0c2827f165e 0x11616687b50386)) (q (w 0xaa415381050f19 0xb3409980451663 0x1e92022c3950026 0xb340228b31035e) (w 0x1d52022c013072a 0xacc4c941af80ca 0x19e419c87fb0646 0xd5421a842d0aa6))) (q (q (w 0x17442f983c708ca 0x5b42cc85950bd2 0x93c26686b6872b 0x33c33c89810976) (w 0xf6c494836b072a 0x45450886a51352 0xa1c20e82ed04da 0x5040568009015a)) (q (w 0x5d402281db030a 0xc6417743958026 0x1336184867e885b 0xc242a888e10d09) (w 0x1e9411283228f4b 0x81c24e8a130d4a 0xf7429f810f091e 0x17cc23283db07be))))))))) (q (q (q (q (q (q (q (q (w 0x165431d87b90ba2 0x1abc44e85970b36 0x10d433f47a5805e 0x147c05d87a51327) (w 0x1e9628680090a22 0x20324d4c2671451 0x13420d813f0f4a 0x6141ca8115085a)) (q (w 0x5d402281db0026 0x10b601a810e872b 0x4c16a83950dd5 0xd020bac1750d22) (w 0x2c9c44c436b86d6 0xf6c23287930bfa 0x1e9610c8a0e872b 0xf7c1ee85190449))) (q (q (w 0x534191846506e2 0x164c31d85d10be6 0xc2444e85970b2a 0x14f42888224829b) (w 0x11941ed83df07ba 0x18ec2e885f30646 0x2312112c5970b2a 0x147c28284270942)) (q (w 0xe5439a853d0a7e 0x19fc184822512aa 0x2034067873504da 0xe5610c8a8686e3) (w 0x5d40c2899306e1 0x5c20bac013008a 0x141c0154519844a 0x5d435745938a0a)))) (q (q (q (w 0x19da0bac01305aa 0x128429f489988be 0x1a42507c341118b 0x1145848a11836e) (w 0x220bac6eb02ea 0xb345924a1381ba 0x2455b847a950f 0xbb40a0841d097e)) (q (w 0xb343da8a8704fe 0x5d416687b512f6 0x4e3678013008a 0x1b82022c24d035d) (w 0xcac11f40138026 0x7843d7417585e6 0x33c4aa829d00be 0xf8432c41af84da))) (q (q (w 0x19fc21a86ea897f 0x28a24bdc5b90f5f 0x12543714a2984ca 0x11941ed82d30fe2) (w 0x17cc14e81e51326 0x25542cc85950afa 0x9b44f486af019e 0xf6c24e82d2950f)) (q (w 0x1aba169c4650fe2 0x17f42cf85c7035e 0x6bc4c982d2835f 0x6be3758a870d4a) (w 0x255444e8b2d1191 0xb4c2fe859f0d5e 0x7140c281af0f5e 0x6e434881b9039e))))) (q (q (q (q (w 0x4540ba86a4835f 0x227402f89e9165a 0x167c357818512aa 0x1a440c2897b0bfa) (w 0x6e40e781c5035e 0x6be13f880c82eb 0x23260ba82d38dd6 0x5d41628b310026)) (q (w 0x1ec435249938026 0x167c0b8805f13d2 0xaa405f897b0bfa 0x6144c982d30f63) (w 0xb140dc81cf038a 0x6e4348801302ea 0x1bfa009c6e10026 0x15443f141b99356))) (q (q (w 0x10ac596826d09ca 0xbcc0c286cf0dd6 0x4c0ed815902a2 0x1396593895485a7) (w 0x1cca2dfc5bf0531 0x1c4c06783e10572 0x2c32399c6dd0d76 0x5640a882f30432)) (q (w 0x61400982d303b6 0xdaa000c2d30002 0x14f42f184a1077a 0xf6c1ef83dd0a7e) (w 0x22740348a811622 0x19fc18482250a32 0x1e9435280cf0856 0x1abc112c6cf0822)))) (q (q (q (w 0x4c00081c3030a 0x18435242d38dd6 0x1ba436782d70b1e 0x40e182d30e66) (w 0x9b4009842b030a 0x54417840018d22 0x150434f406182b2 0x184208873482a3)) (q (w 0x4c22f800100c3 0x12fa169c2d50003 0x1d74352846500ca 0xa6402f85c50482) (w 0xc921b5c0cf0796 0x1a942ec89eb130e 0x1e0c23287e10bfa 0x70c1b586ad0c92))) (q (q (w 0x117c21581850782 0x7f413682b10026 0x4169820b0406 0x422f81851646) (w 0x1c8412a42d385a6 0x11942fe85f70bb2 0xb54101869d07c2 0x10ac0c281c30c8a)) (q (w 0xb5434e42558d1e 0x95433b886707c2 0xb4c34f868f0d16 0x61400082b100c2) (w 0x14a2000c01308be 0x45978255877a 0x1e5c32742d38026 0x70c000845f030a)))))) (q (q (q (q (q (w 0x416982c9160e 0x76c58c800086d7 0x1c4a25fc45f06d6 0x12fc3be8519933a) (w 0xdac000827f030a 0x4c03082d308be 0x1ec2009c8c90003 0xa9c08286910f1a)) (q (w 0x5d416280130552 0x61400081c5039e 0x1022000c6e108be 0x14f429d83b706be) (w 0x1f4c4c186608027 0x1f4c408866480c3 0x19a4063865e82eb 0x150433a41c58782))) (q (q (w 0x19d42a0867085a7 0x9640f3824086d7 0x594267805a8483 0x159c1438007016a) (w 0x2a4087405b95be 0x1e1c2918287014a 0x12fe01a82d51052 0x14a601a82d5021d)) (q (w 0x13aa2bfc57f09d1 0xc1c0ef458f8996 0x93c39d8323057a 0x1cce1338a748cc3) (w 0x176411882b10f75 0x132c3854231849a 0x167c27283248efb 0xbc2272c5690bb2)))) (q (q (q (w 0x1124187813300b6 0xbe456f405b83b6 0x188c2ec85b70646 0x1e1c247840709d2) (w 0x93c28e84c10a76 0x1eee49484be8f63 0x15a400081c3099e 0x22a422287ba8fa7)) (q (w 0x16dc1b184268f77 0x2c425f84071252 0x1f4c3dd8287027e 0x15a4000805b0386) (w 0x123c16a853a897f 0xc8c2ea87b911c2 0x81c04547bb849e 0x14a429f8781003e))) (q (q (w 0x2ec49482d5006a 0x4fc53785650a46 0xf0417887910822 0x1eec3724529899e) (w 0x132c29482f90ab6 0x16c0e181850982 0x12fc2b480010d4a 0x159c20882f08f03)) (q (w 0x147456788a88f23 0x127413384ec8f77 0xf6c4b542678ad2 0x1b8c4b684990916) (w 0x84411981e103ca 0x33c44e811505ee 0x1ca42f385690d5e 0x93c19185d10b2a))))) (q (q (q (q (w 0x13b413386e489db 0x12fc3c0879105f2 0x4352805b030a 0x117c34886cf0ad2) (w 0x99e56c826680b7 0x173c25fc4ad084d 0x4cc2b282f10ace 0x265c276c449061e)) (q (w 0x13fc28885dc8b9f 0x18c442b8533071a 0xa64272826d0bda 0xae41f086350536) (w 0x1abc374867f019e 0x61422f84e58d22 0x16c37086cf0b9e 0x12fa02dc5690002))) (q (q (w 0x159456f85671006 0x265c224830f0266 0x1e0625083408c6b 0x14fc29e8523099e) (w 0x240a084268fa7 0x16dc1d2837503da 0x101c1ff8929055a 0x6143d887d3020a)) (q (w 0x41616687b50782 0x4141bac4cb0dc9 0xda425d41058d4a 0x2224004821d07ff) (w 0x12ee16687b50ad2 0x12ea3e9c56907fd 0x402d86cf020a 0x7b400441058ad2)))) (q (q (q (w 0x1ed40a08a13055a 0x1f8610e80088977 0x1ed425d82f31112 0xba446780088977) (w 0xe3444f47e38282 0x240fd8b129023 0x2a2415482f70206 0x40e3da827f123a)) (q (w 0x15a447b847b10f9 0x93c31483c4913f 0x132c48086e5071a 0x227c05f87d30abe) (w 0x1ba41f088890012 0xb9c314c2f90f6a 0x1f4e0c285690002 0x1f4c46787e105ed))) (q (q (w 0x1a9425d87e30206 0x173c0ed86cf0f6a 0x117c2b48001020a 0x16c16486e100b6) (w 0x1a14184870c80b7 0x41622e86de8207 0x10bc2f1405b80b6 0x1cdc41b47d38866)) (q (w 0x166c16d882a8e6f 0x11d42478aba8fc7 0x20de22f8a369057 0x93402282db0469) (w 0x25542cd85b30c9e 0x1abc0b389e9019e 0x1b7c0c286bf113f 0x233e22f86909193))))))) (q (q (q (q (q (q (w 0x232602d86a51192 0x1afc470c5430dd5 0x14ec41586e292d7 0x147457184190562) (w 0x18242e886e70642 0x21dc2cc85950a8a 0x1a44067867f05fe 0x25ac415c6bf0d5e)) (q (w 0x6dc0e186a5030a 0x260e02d86df1192 0x261e1f082b90e99 0x6dc36f84e50dc1) (w 0x6144c188c90386 0x16c35f48c98d9e 0x264e1008a4e9307 0xb024cec53f0f0e))) (q (q (w 0xc8c1928305060e 0x127429f42c18bae 0xbe456f86e693d7 0x59c4f489b10a8a) (w 0x284c12284c69427 0x6142b481db0892 0x23843528167059a 0x2512263c8c91306)) (q (w 0x101c49486e509a2 0x1514373878715f6 0xbfc19185d50f72 0x2512268c2cd0cfe) (w 0x1b9c3c384cb080e 0x28de12786e50a8a 0x1c243c38b2b112d 0x93c2a28a75059a)))) (q (q (q (w 0x131c0e184d1048a 0x2324352818511c2 0x187434c44c79306 0x1a6c224851d0716) (w 0x151422f81db0c8a 0x28444c184c7106e 0x2b42263c6e1098e 0xc8c3e785d105c6)) (q (w 0x1f4c1aa809a906f 0x119204dc5790bca 0xab43e980bf0e5e 0xc1c15881e10af6) (w 0xc8c1928237060a 0x1f8c16e816e8bcb 0x20dc0b389e90e5f 0x23260b389e9030a))) (q (q (w 0x1aa42a18a750cb5 0x1afc4648245049a 0x19fa354c05b0d4a 0x151404d48c985fe) (w 0x23b443b842f0196 0x19c374867f07c2 0x16542f3883700d2 0x26e46483230ba2)) (q (w 0x93c1228a750dc9 0x26c41bc5430dd6 0x61435f86a90386 0x131c02d86df0d4a) (w 0x117436788cf0dc2 0x9340cc89b080b7 0x25fc17944c780ca 0x1142cd82f90b66))))) (q (q (q (q (w 0x66435780cf12aa 0x193c126816713d2 0x1bac0d78b168d53 0x66416687b50c6a) (w 0x1e5a0d7c6a50266 0x1ba42e783e10592 0x193c09986a9035e 0x59c2b486df13d2)) (q (w 0x11920d7c1990d4a 0xe1c3e9833907ba 0xc1c2bd81df0706 0x165402285f3060a) (w 0x19fc3578955019e 0x59c36f89e90c9e 0xc160d786a50332 0x2042c283870059))) (q (q (w 0x52408c80cd0ade 0x16040b78171022e 0xb616084c70b0e 0x16542d985d10bc9) (w 0xe1c3e9863f0b36 0xb2040c5b907c2 0xa5407d852d059a 0x664352824d0dbe)) (q (w 0xb404086e8805b 0x19fc12682310bfa 0xc1436f89e90c9e 0x6643528167035e) (w 0x2063b78aa8805b 0x222066c1990e76 0xc8a08cc92900b2 0x174414e82330f8a)))) (q (q (q (w 0x166c2ca857d0b66 0x20942e841498b32 0x2b9c0ef83070646 0x52444e8115022e) (w 0x33c0cc80cd0566 0x20419240cd849e 0x154c52a41178332 0x6be103808e8293)) (q (w 0x14fc20388a512e9 0x8c624a8569158a 0xd408c81af0a7d 0xd5a08cc05f05aa) (w 0x184423b86e303ca 0x26442bd85a90462 0x91c29682b10566 0x1b8a0d7c24f0dca))) (q (q (w 0x6bc4388aa903ca 0x1cc4122824f0dca 0x15f430485b30ba2 0x16642cd85950a82) (w 0x664375811912aa 0x18d208cc1330dbe 0x464187844915ba 0x8941b841198266)) (q (w 0xac4159814d022a 0x10d429681990ad2 0x45439a414d8a82 0x17441368595113a) (w 0xc240a683210ff6 0x1abc06781990dd6 0xa1c294414d8cfe 0xc8c17c8adf0ace)))))) (q (q (q (q (q (w 0x4fc44e85950ba2 0x6640b381150822 0x1440141af8d5e 0x16dc1b18847084e) (w 0x101c494853b0916 0x1b8c571896d0932 0x1b9406681e103ca 0x1b7c357856904ce)) (q (w 0x25141be808c819b 0x2363c384071252 0x6bc12782670dc9 0x46433f814d019a) (w 0x1b7c357805b005a 0x1cc2066c2d50d4a 0x99c372824f035e 0x166c2ca85b30ba2))) (q (q (w 0x4640a680cd12aa 0xb435786df0332 0x78a066c05b0d4a 0x173c37588f10aaa) (w 0x13941f082b9028a 0x1abc06780cd0dd2 0x66435281670dbe 0x7ec04340cd85ae)) (q (w 0x1cec0814119806a 0x12408c41038642 0x14c13f891d05ee 0x1ed44448009101a) (w 0x46616486eb0266 0x173c178827d0c69 0x4660998119061e 0x5040a6c13f0011)))) (q (q (q (w 0x9fc3d887ba835f 0x11ec05f88f683c7 0xb042c087db02e2 0xa540cc856900be) (w 0x24a44a880a0844b 0x78c112808900aa 0x99c372824f006a 0x19fc07d852d163e)) (q (w 0x22243da8009035e 0x66401680cd0232 0x1ef202ac05b0d4a 0x9fc48e82f703f6) (w 0x2843f086288143 0x1540fc84bb006a 0x6bc2b487b50012 0x33436f81191112))) (q (q (w 0x16c3528199005a 0x222016c0cd0592 0x1bc437a40558092 0x1c342a186c68143) (w 0x466016896a819b 0x14fc29e85230f01 0x148c29e41e39252 0x1d442a286e683f3)) (q (w 0x1afc096841b050a 0x17c04686e6844b 0x2360cc87550a8a 0xbe40b1805903c5) (w 0x99c372824f011a 0x227c067822505aa 0x46435f86af0892 0x1b7c0cc86a500b6))))) (q (q (q (q (w 0x126c29f408d805a 0x24a408942258682 0x2d40af803500b2 0x8c62b4881a8227) (w 0x225a0f1c2cd03c5 0xaa415682890402 0x2402b815f0202 0x114c166899d1112)) (q (w 0x93450940578226 0x22080c1990c9e 0x1d8c02b4113825a 0x11240f181011112) (w 0x1a9402d81190d7e 0x15e04682cd005a 0xab202dc5430c95 0x59c415408d83fe))) (q (q (w 0x1b7c352896b0332 0x1b22080c057005a 0xc4c2b241198a82 0x1afc51b84d082bf) (w 0x15c08082cd12d6 0x15e01681990d4a 0xe041c2839115cd 0x66442c816d0fc6)) (q (w 0x272c2b3410185ba 0x1cba0f1c2f905fe 0x4041ba42678332 0x77c1338ae70196) (w 0xf8417e82fb03c6 0x78e39286e28203 0x14bc3958343091e 0x10dc1d383a90786)))) (q (q (q (w 0x99e1b683e1070a 0x99c37284cb0461 0x174c37385e70e42 0xc8c3c985450ba2) (w 0x150c1f088e10202 0x664352809b028a 0x15c35f86e9106e 0xb6352802d0dbe)) (q (w 0xb202bc75d1341 0xa72016c6e108ba 0x20ec004409b8b82 0x5162b489a88203) (w 0x275a016c02d119d 0x6b432142318ad2 0xb544f54267834a 0xae41f085348583))) (q (q (w 0xbee0d28866859b 0x2406b806f02f1 0x5e6582868681af 0xc1635782b90dd1) (w 0x142a183c3e10e99 0x4421abc50915d2 0xb4367408d811a 0xdc61c7856c805b)) (q (w 0x19f21bac95f0011 0x150c35e437d831a 0xe1e16787608707 0xe3e0c681970c85) (w 0xe46070890314e5 0xe3e1c789ad0c89 0x193a1e1c1fb0559 0xb2208c6e504a2)))))))) (q (q (q (q (q (q (q (w 0x18940164387870e 0xe1e37083870fe2 0x25aa20dc18d10ed 0x73c3f8802d15d6) (w 0xe1e370802d070e 0x10d62a285430e21 0x46621a81190d99 0x41221ac5691451)) (q (w 0x29d42b483370002 0xe1c0168265059e 0x44ee87f28003 0x6243404001805a) (w 0x192c08d8642805b 0x10de0098564870f 0x114e33781ab0dad 0x12560cc81930cc9))) (q (q (w 0x12ee0cc81ab0cbd 0x7bc24c8897149d 0x134613181d6898f 0x13a2272c9230666) (w 0x63432e422b8456 0x67c33b45298326 0x2682294c5290cbe 0x12440f145538be6)) (q (w 0x213c2178293091e 0xd0c39085f30dce 0x16541c283810a8a 0x1f420d85f10b32) (w 0x31435f867f0dd2 0x1bcc33381e38dca 0x1b7c23182290002 0x106e186854915d6)))) (q (q (q (w 0x106c19984d10661 0x106e23182290002 0x22a424084c10455 0x10ac247847505ca) (w 0x225c28e850904da 0x17cc373875108ca 0xe342e686090f72 0x16642cd85950a8a)) (q (w 0x1b8c43b88db0b2e 0x1afc372867f00fa 0x8a40008667018a 0x131c1ed86df08c6) (w 0x13cc17c830d133a 0x420d84e50836 0x8ae16184630452 0x106e33383e70dd1))) (q (q (w 0x14a4348845d0455 0x8ae23182290002 0x724268c2650fe1 0xc4416183330662) (w 0xf0a115c6cf0456 0xb0c199833102ee 0x13960de888482ef 0x2a8c32e81a90c85)) (q (w 0x8ae22f822a89e7 0x1556231845d0de5 0x15be333807d10b9 0x15ee33185450ce1) (w 0xb0c198826309a1 0x199c062810489a3 0x1ebc232458582da 0x282a2cbca490b0f))))) (q (q (q (q (w 0x1fc22d4c2630392 0x17062d485691452 0x144429785430d95 0xe3421384a90a12) (w 0x166439085e9078a 0x41437580bf02e2 0x7241568a4f13d2 0xcdc2478201029e)) (q (w 0x15a413284ef09e2 0x10ac268830b0586 0x42e0855508ca 0xcda0a7c4630452) (w 0x1fc2277c2630392 0x53e16184ef029e 0xab40f082e30471 0x5c40b780bf154a))) (q (q (w 0x53c2fe85830b3e 0xc2c23182290002 0xb0c27789e909a2 0x25da0a7c69108ba) (w 0xb0c0fd8207123a 0x8cc27184808aab 0x144410884750aae 0x285c17b850f0dc6)) (q (w 0x9fc1c681e103de 0x1b9c06283c5123a 0x150433386df0dca 0x45451487af0dd6) (w 0x179c303863b0b0a 0x17cc2fa85830b3e 0x42b485970bfa 0x1a4416182f90452)))) (q (q (q (w 0x1344231814f062e 0x422e8a4908ba 0x165a271c4630452 0x8a4000845d029e) (w 0x12ac437455788c6 0x9fc10082f70c72 0x150416186e7123a 0x45437584e30ad2)) (q (w 0x155c2fe859f0b0a 0x13440a783170d22 0x161623182290002 0x18e437184751529) (w 0x247413f81e103de 0x150437486e50dce 0x17cc30386eb0b0a 0x53c18b82c30aae))) (q (q (w 0x11920a7c4e309a2 0x6a432f43178836 0x64c32044d1832e 0x13bc268c4d10c8a) (w 0x4161814f0a52 0x1d820a7c4630452 0x117c0a744e38586 0x13be1c186dc829f)) (q (w 0x5740b183bf0171 0x8ac0a786ce82bb 0x8ae1888956829f 0x1e1c4cc84a10811) (w 0x12c442f4557912e 0x185c05389690b0b 0x15ac15480f30b2f 0x1afa2e0c27f1512)))))) (q (q (q (q (q (w 0x179637385cd8a8a 0x17c618d814f1141 0x17d626a84cb043d 0x1baa304c63d08f6) (w 0xe342c24611901a 0x24ec178811511b6 0xf8c0c9827f0ad6 0x53c4574585861a)) (q (w 0x150c35f46258636 0x1424254841e8c53 0x14741c680130ac2 0x118c03e81e311b6) (w 0xf8c1e0819301f6 0x22bc3f8822b0a92 0xc6c0a7896b0586 0x53c2e041e38bca))) (q (q (w 0xb0c1e080fb0636 0x25ca31ac61103c6 0x112451882f10882 0xccc13181d70266) (w 0x18d418685851446 0x118c1e082c303c6 0x78e07d831b029e 0xab41ec80291385)) (q (w 0x5b439683168053 0x10a420f81150856 0x110603e816c862f 0x107a2c2c9991159) (w 0x78c36f4635895e 0x165447987148c77 0x10ac1e8816d069e 0x205420f8317022a)))) (q (q (q (w 0x2fc07780e7146a 0xb0c1ce88a10052 0x3ec31d831b029e 0xb1c4bb43d18326) (w 0x18fe2a086ea8c77 0x1842354c6171249 0xe7401446c987a2 0xf641ad840c8de3)) (q (w 0x10c045435b87a6 0x2451a8425008e 0xa2415381ff03f6 0x16542f984650856) (w 0x39c3f8822b0882 0xc6c0a780bf01de 0xa430b82888457 0x53c11582898552))) (q (q (w 0x8ae36f82c30636 0xb1c206c9931481 0x3ec11583db0836 0x189436481e30326) (w 0x149a0f1c5f107a2 0x1c3a115c7f7091a 0xb0c58d43d18a8a 0x134258885f0c2e)) (q (w 0xc3449d827f05e2 0x1fc2293c56b091b 0x17c61618a2304c6 0x17c21e1c3c31445) (w 0x1a4436481e30c4a 0x198c2a1867483c7 0x1b2631287f08be3 0x22120f1c1e30ccd))))) (q (q (q (q (w 0x78c16287f1039e 0xf4436541e38c4a 0x1896516868c87a3 0x12f237ac7470469) (w 0x3b4378470d882e 0x19bc1f186ee8de3 0x144e289865a8e1f 0x1b2238ac54313ed)) (q (w 0x27320f1c1e309ca 0x3a430a44e580d6 0x144e38a85128d93 0x29fc1ad88b51331) (w 0xb0c0f14715873a 0x1c9622e8a7e83c7 0x712313c2290c4d 0x116c52f41c5852a))) (q (q (w 0x1cbe0d88ac08e5b 0x29c2272c45f09c9 0xb3c0ad47318152 0x1cd626e89f082b7) (w 0x2b2a3a3c5691429 0x654022474d8386 0x131e16584c6808b 0xe523b0c1b30c41)) (q (w 0x12c4ef439589ba 0x25c400f80090f03 0x1e5e09e817f02fa 0x291a3d8c1391075) (w 0x1c544e147bb84c6 0xb0c1444715873a 0x1ef607683c28513 0x11c4898a430011)))) (q (q (q (w 0x1f16076817d0302 0x1b823e9c39d11d1 0x1f860e087db83c6 0x13a428b85150711) (w 0x1c3c043898a5e 0x145e2a286c28a2b 0xe223f1c1e31561 0x1c843dc88a1096e)) (q (w 0x3140b885990b36 0x19c4384806504a2 0x18fc34d87110cae 0xdaa1c4c5190142) (w 0x14641c480a107ca 0xdae16185c08143 0x1f8437f85430d86 0x1eb21c4c1e30c22))) (q (q (w 0x2fc0f086f90d4e 0x26ac15482a7115e 0xb140e7865100ca 0x8a434a86ff0712) (w 0xb163f0818503c6 0x1bac2a1836b0d7d 0x1f8430882c503a6 0xdae2a2868c858b)) (q (w 0x2bf21c4c7e10d21 0xb1418684b7887a 0x151432545198fb6 0x23fc1e245c18cae) (w 0x28f436586c70d8a 0x1c842f486e70a8a 0x1a9e06281710b32 0x1a9a384c5450cc5))))))) (q (q (q (q (q (q (w 0x2b5c2e0857b00ca 0x74c28c86091142 0x61411487db03aa 0x236a28cc389058a) (w 0x2892304c8e5070e 0x143c211841f0502 0x182403283868d4f 0x1a9a1c3c3e511b6)) (q (w 0xe3421e841f095e 0x18241c386e88c13 0x74c24686df0cce 0x15ac3ed81cd03aa) (w 0x1f840c283890a32 0x9542354387858a 0x28ec488881f11a2 0xe1c16389770402))) (q (q (w 0x235a1c4c1190fb6 0xc3421e885115fe 0xe1c3ed83890ad6 0x156c48884c4891b) (w 0x285c20081fb1246 0xb1c2468a4f081a 0xe261c487db070e 0x14742348af10ac1)) (q (w 0xb1c1c482c50f0e 0x22162c7db070e 0xb143cb43878e5e 0x63c32143898232) (w 0x11a643c865e881b 0x123634f81870d11 0x146605084690a82 0x1462304c2c51079)))) (q (q (q (w 0x1eec1c486090616 0x63c0504519858a 0x1eec34d86710cae 0x2861c482c50a32) (w 0x2840adc49302b5 0x28608c82c50fc6 0xe260e8843b14a5 0x28616284e30141)) (q (w 0x103623481870819 0xb1c19b82070c75 0x1bea050c2c50142 0x1ddc0f1843b8a2e) (w 0x2841628333061a 0x245c4b540a18586 0x291c0508609064e 0x1ddc37040a1858a))) (q (q (w 0x28605082c503c6 0xb1650e861b0e55 0xc9e0f384dd0f35 0x1b0a249c27d0011) (w 0x1a92271c6c107c2 0x1826050851994a2 0xe3c328802d0d29 0xe3e05086a4805b)) (q (w 0x1a9225cc4dd0971 0x2a941e2461b89ba 0x61c340463b8d82 0x1c0412886528caf) (w 0x2a2454983748ce3 0x1824308827f0586 0x226a304c6eb0c52 0x1a6e1ce88ab103a))))) (q (q (q (q (w 0x120a360c39d083d 0x9a6238846f04d2 0x75c37dc90d0011 0x3bc0738263096e) (w 0xcb43de83c301c2 0xcb6304838f061a 0x182419682c31445 0x149c304830d107a)) (q (w 0x107a196ca510c12 0x10ec21e8a35104e 0x78c14480ef01ce 0x182419686a50142) (w 0xe7421e86a68513 0x7344288503071f 0xcc446c86f10fb6 0xcb435280a10c12))) (q (q (w 0x22a25bc2c30512 0x1fbc02380430072 0x75c0048a35102a 0xa407080ef01ce) (w 0x18d41c74039873a 0x15ac1c7c39d087a 0xcac19487e10072 0x1a9405084b70622)) (q (w 0xe63048289065a 0xccc188838f0dc1 0xa243e2856b03c6 0x1a9405086090072) (w 0x66c3224039865a 0x28620684690cee 0x1b1201cc2c30071 0x151436342898a8a)))) (q (q (q (w 0x1bbc1f086f88653 0x1514365432b8e16 0xf8456a84e2865b 0xcda1c7c43b07a2) (w 0x1c8414943d184ae 0x22845288038881b 0x10ee13e8a928073 0x11a61ce8369062d)) (q (w 0x2afa25bc1e71499 0xee41ad44e380da 0x258414080e70a1a 0x39c3cc435b8742) (w 0x140e15f88d28773 0x149e24a84bb0d1d 0x23c045805303b1 0x6a60d4864c8c13))) (q (q (w 0x18d635e81ab0cc5 0x3ca353c27f0e6d 0x1a9c2cb80090f62 0x10a2377c6110ad6) (w 0xda405f85871022 0x144c035872f0306 0x238431d45138dbe 0x10ac23285f30bce)) (q (w 0xda42148425071a 0x1bbc28984630de6 0x199a289c4630de6 0x4c434885871106) (w 0x1b7c23186f30276 0x14aa289c513022a 0xe8c2868423077a 0x167c2b743bd8502)))))) (q (q (q (q (q (w 0x161c2b7c6910bfa 0x241de8137025a 0x184437786df0a26 0x1fc209bc4630de6) (w 0x20b400443bd89ca 0x4dc2938185077a 0x275426941378072 0x5041b4821d097a)) (q (w 0x39c39c43bd88f6 0xef400444d384fa 0x144e09b84d3077b 0x118c289835b06e9) (w 0x1e9c4c74513826e 0x10ac346865f0d1e 0x205420f83170262 0x1c541b480bf01da))) (q (q (w 0x1d7c1ce835b0012 0x4dc08c803908c6 0x231c00443178a26 0x614293882d01da) (w 0x4de09b8039062e 0x34c3da81fd127d 0xd6e09b83bd062f 0x299a1dec1b70f09)) (q (w 0x6643428699024e 0x152c3c94513834a 0xc5c1ba454b8a9a 0x4641adc13706b6) (w 0x15442a7879286eb 0x150c2a586c5058a 0xb1447086cc858b 0xe435284ef049e)))) (q (q (q (w 0x1d8c53342c586b6 0x1a7a2a5c67b0d1a 0x152c2a1868914d2 0xb140c281a50332) (w 0xe409b835b09de 0x3361ad80cd14a2 0xf8436f80e11091 0x4dc1ba80cd07b6)) (q (w 0x4de10b8b0e819b 0x10b2162c9270979 0x9f437d435b8592 0x1b3a1bac30f05e2) (w 0xafc333442d8072 0x10b435286e311a6 0xc3c55a454b8836 0x6940d585270cba))) (q (q (w 0x33401c854b030a 0xbe43e7454f885a 0xbdc17885878422 0x1c1b489de8c23) (w 0x1a16070883b0c77 0x1fa450f46ef8a9e 0x15c2da46f18e56 0x8440288233084a)) (q (w 0x15c0f082ac80af 0x16d621588fc80af 0x15c17982f90f26 0x10b412786ef0592) (w 0xbc202bc54f0d4a 0x1bc437146ef8926 0x175421587210f72 0xbe419187930ba6))))) (q (q (q (q (w 0x93c06680570dde 0x50402bc6a5085a 0x11941d483388bab 0x17442f9872b0cc2) (w 0x16541c083850e42 0x53219cc16d0b32 0x1b7a02bc0570baa 0xb1421243a981c2)) (q (w 0xb160c1804b0092 0xb24046835b03b5 0x18ec1e98397014a 0xb1410e82f7132e) (w 0x118c01c83a90d4e 0xf841ed854f019a 0x1ca446f405780ae 0xc8c16485d1054a))) (q (q (w 0x1bbc17b82f90422 0x15c57a800904fa 0x153c352842d049e 0xdd433b4057835e) (w 0x6142a780cd14ce 0x10b402b8199034a 0x4e40978676811b 0x4ae0958008814b)) (q (w 0x23405288050cee 0x10b402b81a50332 0xbe42da898e80af 0x1b5c337821d05e6) (w 0x1c9a046c0570072 0x270c1cb83911096 0xab40ff821d132e 0x1a1416486a70c76)))) (q (q (q (w 0x1582046c0cd011a 0x10ac2888425095a 0x76e15f898f0eda 0x19ba152c5af0645) (w 0xcac17c81db062e 0x9f426986ef05ee 0x334231808d0012 0x6bc02b80390dae)) (q (w 0x6142898452811b 0xe402b86d7011a 0xe34215890680af 0xda4046c429084a) (w 0x152c07086df07c2 0x23b433f41db817e 0xda4212842b0892 0x1aa2162c24f0d7e))) (q (w 0x1b7c18bc3d3073a 0x1a9416283db07c2 0x11243d48792858b 0xb14367432b8856) (w 0x15c066803903b6 0x299c419864083b7 0x6b40cc81ab0d22 0x162c1850d9e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(9,75264635291046463315312792),(20,69521425950599285541626006),(21,1121530463943147702),(22,1008893188419747873),(28,136354341593271),(34,2398346971400487747601),(42,6309507128873035325576),(43,41210936217156788815089842547478962273),(45,102264246083600),(48,1116992773347090489),(49,10588822942266880737311),(59,8191142586633432539271),(62,102265185861659),(64,11843201539279130247199),(70,549706433878633453079281008662),(77,16624574905800796888285198),(80,711654513233231905),(82,842258351797813276),(102,5111781310923742174502445749575777),(104,87421443268750),(107,48362899542839071679324298),(122,8486511180284925698087),(128,8965959893568810270854),(129,792357796324418850233786949664),(130,1826902),(137,86322065784966),(139,240186664156269352916145717279),(140,16913416378),(144,34457485285851971472023562),(145,8191178615430451536019),(149,842259452384067718),(154,968376734960574611),(155,102816284008587),(161,837756402579759239),(162,136905372721297),(164,37783396393906147640672288),(166,102814740201606),(167,1004403328727646255),(168,138549069242398),(169,14832328853),(173,1013431974902366361),(174,56825417187140972361957516),(175,9335151500565276999836),(186,1116998270905163831),(187,1004408832393666719),(188,9150404801458388541468),(212,7084198295981418356761),(215,12550627462),(220,1135030263682064480),(226,711652309847171095),(232,1013431976714248337),(237,22655951781149486263192324145772677573801673498656),(239,27112407084),(241,106115153797167),(252,1139547609419653304),(258,869298093920878737),(260,138553499009120),(271,1071986468854382766),(272,2250736987813896601606),(274,9187564034979037544632),(277,9150688575524450263190),(280,8523413698179507732623),(288,1071957328373358734),(298,9298262516566905512115),(302,1099011913835569335),(307,702640713217089569),(308,72846562295392468424982673),(311,2176963526717731848198),(313,136355885326525),(314,765696606766293043),(324,126456320385126),(329,7626493056676983223126425174900808),(338,19647258394225192691089440),(343,824256600088977543),(352,136905372663961),(354,67102467362579627197079585),(358,113643491624268673533354039),(361,138548666589208),(381,4612122915974116999197),(385,7084252354570109820987),(386,136351656190009),(387,299610809352780439751368310816),(395,8191327264456536678550),(403,102816619561135),(404,131953878524016),(405,42041500868132520543103256494675984416),(406,136351925076083),(412,1349348909256729021607836169419165082312720406),(421,15101173914),(422,8966189603542111928454),(427,1099011914909302966),(437,102265185525790),(440,284752506234715910802440798214),(443,7564079388915934544008),(445,12987070831177165439005),(446,7084252339176946802719),(447,1062970472096981131),(449,105565599539264),(451,8191070527389254688902),(452,1013431972687716497),(455,9150675054829426393177),(458,842269348726972551),(472,1089992620221554834),(473,138554908754131),(476,999917878961954963),(478,8191196629278802469009),(481,9334921798841802350742),(485,26296202859679909463449614),(488,106115221545120),(501,136903762043084),(511,130857722790027),(518,8539201488841308392204051482771528),(520,131951059410991),(524,1139547611231699126),(525,136349643186265),(528,1013425378637856907),(534,136354341511232),(538,136905372721345),(539,626472924513693461712236642456),(541,968376736571383955),(544,86445059002895911123935254),(545,14832697501),(549,1139544312227045589),(550,139103322218696),(564,41210997044576442229880418508474671126),(577,1085498366912831664),(578,130857387704518),(579,8781690634856228503694),(582,9297870667660967288857),(585,842273747645841542),(586,864774697848676383),(587,132507124949185),(591,132506789249228),(603,1071957328440713355),(604,129757540114602),(605,711652310518341665),(606,133056746307754),(607,1067474072060125338),(609,4612194985114302218292),(610,1139547610761756872),(611,1139547610426065079),(612,558506282278354988),(614,85770296107069),(616,711652313672720417),(623,127005405601962),(625,1071953480082661515),(626,87971601719435),(629,596759038729228549665967243296),(630,1139547057717338269),(631,138551351525440),(633,702645114417979425),(635,931039112868091513011654033446),(636,12618099930801560543254),(638,93696068076206599713513494),(641,299615645461891771488432029721),(650,73148203404926927041061003),(651,123157785501792),(652,1818670),(658,1139547061408858300),(659,864778000075071521),(660,711654513232846881),(675,219910647988282),(681,1855604549021794336),(682,9298280515572252205233),(683,626472924476808986263375249560),(689,1139544861982597307),(694,3099395317538511470598),(695,106694566481440957853786144),(696,2139948428184489377798),(697,20065976364),(698,4206118886174890491922),(699,222652312666118),(700,224851335921670),(701,133053390454808),(702,3449143),(703,1445717610041507888),(704,3514655),(705,3547439),(706,9298276039463033053394),(707,57128054056024804384047118),(708,3449113),(709,3514649),(710,3547417),(711,626470506440229363530265460768),(712,1071953479478657070),(713,1121529912039489715),(714,3383583),(715,8966194082950402990227),(718,9150593972441799458873),(719,3547423),(720,26911080492),(721,8781492448984833335435),(722,102816082608270),(723,217711624732730),(724,136902150955153),(725,87971601784979),(726,96718234826095207838384153),(729,3481903),(731,16980353224),(732,12987624773931600896032),(734,3055923),(735,1589801458478759958),(736,133053390389264),(737,1400676665629884454),(739,3547447),(740,102815008776326),(741,2629947),(742,1523827),(743,139104865443997),(748,3547457),(749,3252579),(750,134154512908402),(751,16175087821),(752,122060556353741),(753,224306009833544),(754,1982650),(755,3383639),(756,3449175),(757,3514711),(759,16980517096),(760,138550948593688),(762,1139543212044009646),(764,3023201),(765,3285347),(767,1445708812874612768),(768,11806208973589243494429),(769,7896026202252887867535),(770,195164521971718),(771,3383655),(772,4543735173391625679787588941078664),(773,139096073543773),(776,463043377573595008880301309966),(777,11142297321521979711530),(778,8191075032088662122631),(779,14161469587),(780,11474311710845455228953),(781,1957934),(782,139104597450972),(783,1292558934397468686),(784,87971601817742),(786,133053390503966),(787,1080969473349263407),(788,1523837),(790,36574286124867380446691360),(791,34456525915544701768908806),(793,4464634531228745654297),(794,7084387477404552478753),(795,139104396099789),(796,1135043461848514738),(797,8929224048452994023563),(798,16175128798),(799,2064499),(803,279794095952431733781381193750),(811,8264843959342521901081),(820,963870386016215063),(824,8855473062466562695215),(841,7896026205551489368087),(845,8966153571447095353544),(848,6715398548333900587023),(849,2629919),(851,133603213631638),(856,1008885483583037465),(864,1094496770007425226),(868,8191178615430451437703),(886,1008923974476701785),(887,6936818045460759527558),(889,1117015867252736089),(890,14508844018487257410519054),(898,9150620988537844391975),(900,102264782872600),(902,1090000867028189339),(903,8855401009271242760281),(907,1445673074652561430),(908,1040432130981970062),(909,4464580488031405129753),(910,1292568830941724704),(911,102816283074587),(912,3449209),(913,1445722007819452472),(914,133605160050823),(915,119311441690777),(916,3383599),(917,13872496542763753201752),(918,123709823377553),(919,999886538987937931),(920,103366643605651),(921,16980517009),(922,12416573610),(924,12282380438),(925,11806425149669892284448),(926,8191322754810400415879),(927,1008911880251637793),(928,1094477525801844870),(929,968374535870169230),(930,11437526296992653131814),(931,8228076619823022727334),(932,10551974489564368805902),(933,995401079087431744),(934,1013431972486389905),(935,15101296800),(936,1139547611231568050),(937,1139543212849643722),(938,19647258394216945615552526),(939,1013431975439237273),(940,1139513522008596634),(941,8191322730618527367321),(942,3514721),(943,1949911),(944,106113543676046),(946,8781690611216795689130),(947,16980385952),(948,1445681871819423758),(949,3383607),(950,36574286084320138514333728),(951,2629943),(952,19647073926779507122053142),(953,160949132097932079029763121166),(954,1292563883072208918),(956,26599578134303431016497166),(957,100615985488010),(958,1139547061072363632),(959,1292563332980850710),(960,599230082293161386320573096075),(961,9150593984536427307062),(963,1139547611231617208),(964,15973753047),(965,12617998475),(966,136903694680231),(967,1139516821147631770),(968,9335115473417257050290),(970,999901932284985486),(973,1071959527463968934),(974,129755929600175),(975,19647258394225192422604814),(976,118208238706835),(977,1139547611231748312),(978,9298023807094151676058),(979,1134992872366907451),(981,19647110820264355939139598),(982,14508844000472858901004302),(983,138548934877277),(985,8486340030308973068315),(987,1085498366644265136),(988,3481969),(991,8191070527389791625366),(992,8191322730068637335705),(993,103366642786347),(995,972888033719689352),(996,8966135551548611543186),(997,1693488165703065656),(998,13872496542762679066649),(999,19647258394225192691040270),(1000,87421577412742),(1001,1094496769671291015),(1002,999920077649698975),(1003,13872496542762075086873),(1004,13208332681418425950255),(1005,123158255820847),(1006,9664602209),(1007,299601136617913825975664427040),(1010,13872496541113814548536),(1011,139104396001450),(1013,139101778206877),(1014,7084261359569871495198),(1015,1139532765609935048),(1016,16107307105),(1017,16107962512),(1018,999917328333758611),(1020,1013416029702013070),(1021,19647258430258388293386262),(1022,130857051988138),(1023,999920077649698963),(1024,130853629149326),(1025,1103514963975757970),(1027,1013416029702013078),(1028,139103322226904),(1029,1139544860908855483),(1031,15975317252734481530905),(1033,123709958037715),(1034,133605092835482),(1035,123709890961623),(1036,8191349782456284315798),(1038,123709622509772),(1039,136904298930380),(1040,15101305032),(1041,13872496542762007986201),(1044,16712106200),(1046,999899733328912531),(1047,151046518514938761147261861910),(1048,12953551008),(1049,8191075032088930558091),(1050,8539496118570289373311757392994342),(1052,74961702850856956909060248),(1055,139104060383445),(1056,136905573990601),(1057,1013397337668722827),(1058,116561923940489),(1060,1094496769738989718),(1061,139103120760986),(1062,1094498969164882074),(1063,12986944727638752886809),(1065,136905573982409),(1066,999917328870744214),(1067,12617969311018801094687),(1068,26599578134303431016529942),(1069,122059885224090),(1070,10551929440923711389721),(1072,1013431976714576017),(1073,134156727935186),(1074,16926990841650492131688462),(1076,1013431975707648145),(1077,103366643826847),(1078,1022432576684834975),(1081,869297544769020057),(1082,123709622419609),(1083,10551803340134145040406),(1085,139104194674893),(1086,130857051701387),(1087,1544765462205054998),(1088,102815746965565),(1091,5903665248452677296264),(1092,12282175623),(1093,15906660574),(1094,105560699969583),(1095,1013431976445812881),(1096,106114684551321),(1097,999917878962176135),(1098,113647329078528383396937784),(1099,1139547611231748280),(1100,122606015725596),(1102,10551929453568162258970),(1104,1892574),(1105,1121527164602958040),(1107,8781695141208057913558),(1108,1139547611231781084),(1109,15101214925),(1110,9298276039463033012434),(1111,1974494),(1112,1974508),(1113,1121530461929537689),(1115,999914579554689163),(1116,11437373169657520209951),(1117,1697892797673570336),(1118,36573843362462369485094944),(1119,123709958037664),(1120,1139544861244498120),(1121,15101296856),(1122,136903694819512),(1125,36574286084320138514137113),(1126,1049460773398061206),(1127,1826846),(1128,9187577550725185020087),(1129,299615645461891771489036132384),(1130,1094475876803010707),(1131,1139540462862344379),(1133,26599578134303431016529945),(1134,1292568831210225696),(1136,2064443),(1137,8781492448984833540251),(1139,7626953570371634206016490371997718),(1141,9335169527061367455956),(1142,29319845722916825340444701),(1143,972895731106177177),(1146,968386083359547545),(1147,127005942538390),(1148,1094492920508293259),(1149,122060555894923),(1150,122060556165259),(1152,120960373448843),(1154,1094505566838505638),(1156,8929066404872709161106),(1157,139104395927753),(1159,8929224051753341321418),(1160,133056008208589),(1162,1974497),(1163,1094477526137757873),(1164,123709823836320),(1165,9335169527060629192904),(1166,1094477526137757862),(1167,138554573168861),(1168,8191327264457543041159),(1171,9335119975917305544858),(1172,136903761952921),(1173,136904768684209),(1174,139104932995288),(1175,11806479192865622130720),(1176,1094496770006950035),(1177,1139540462862344349),(1178,139103389196475),(1179,1089974476467519658),(1180,76473598085223930349969590),(1181,1094478076094898346),(1182,1139543761531543739),(1183,842273746773524627),(1184,136904768684215),(1185,136904701575351),(1186,1139547611231781064),(1187,1139547611231625431),(1188,103366643761311),(1189,1094478076094898330),(1190,87971601793166),(1191,139104933011672),(1192,139104932790485),(1193,1139516821147631786),(1194,10551929453568162258958),(1196,1121502422705299616),(1197,134156727894231),(1198,1139516821147484313),(1199,133603213631627),(1200,8966117537701804040339),(1201,1121529913046376658),(1202,1094496768799236243),(1203,139104395927756),(1205,2064570),(1206,136904701575321),(1207,1042470036902331519248535846944),(1208,8191178615430451511443),(1210,138554908754137),(1212,8191178615430451503246),(1213,106394770402078992993280032),(1214,846779546028163211),(1216,4612122915974116933661),(1218,102816284008602),(1219,299610809352780439751368302624),(1220,8781519470032237764750),(1221,102816283836555),(1222,102266796220470),(1223,4464548965583463874585),(1226,999914579554689183),(1227,139100771664029),(1229,1071953480082661511),(1231,133606166700245),(1233,1094478076094660755),(1234,999886538719502471),(1235,103366643761299),(1239,1135039063466459306),(1241,9298280544163245826264),(1242,4827785482278861670450123736801302),(1243,8191201148272062488730),(1244,999918428382363802),(1245,6899906535768877908119),(1246,968361341193699466),(1247,98416425255046),(1248,10671579270),(1249,8486502191235264069766),(1250,8486502191231237513350),(1251,133605831139506),(1252,87420973490319),(1255,1445686270402904102),(1256,792711609139134480),(1257,134706416558269),(1260,102816283967647),(1261,116009148244110),(1262,12953264273),(1263,599230082293228958457462407307),(1264,963870386017198219),(1265,8781496958631842013354),(1266,9335146998065966678170),(1267,79167991570447),(1268,86871082655759),(1270,999910180568653971),(1271,1094505566905884838),(1272,130854300278954),(1273,139104396050625),(1274,8264857502583775559738),(1276,16175055023),(1277,8191322730618527391891),(1278,1013431976379121824),(1279,73450730043779953600913542),(1280,127558852591782),(1281,968383331963191431),(1282,549699483293319691374515273862),(1283,1071980969685639343),(1284,1139547611231781052),(1286,549710667370013839713662861458),(1287,1121515068699803832),(1292,1135044011536875687),(1293,123709958062113),(1294,13577348635934797389872),(1296,1013431976446140561),(1299,1139547607875936432),(1301,132507124957359),(1303,139104597115068),(1304,999920077649698973),(1305,133606166700233),(1308,138550948642846),(1309,1121502422369714342),(1311,9150404799260976144438),(1313,101167351849095),(1314,1117015863091470423),(1316,117657945514073),(1317,8597218688323234226386),(1320,1818799),(1323,6936818041062713122950),(1324,122056126210131),(1325,15100805277),(1326,8302034753793348051097),(1328,1008925627905581208),(1329,7084252339176946802713),(1330,1949855),(1331,8191178615430451511449),(1333,6715326496793754263686),(1334,123709823729818),(1335,130302598029450),(1338,16980517040),(1339,1013431426757615773),(1340,106115490054319),(1341,13872496542763753201720),(1342,103366643810479),(1344,1841989291971141638),(1345,999920077112828061),(1346,122059885076619),(1348,1094477526137757831),(1349,1139547609755197624),(1350,616562149648323484972597002374),(1351,75263934283211826116313222),(1352,8781474434036232470663),(1354,13208413754460270772262),(1355,102814740267142),(1356,1135044011537268920),(1357,101167352111254),(1358,100617059246230),(1359,126456051392551),(1360,139104932995265),(1363,133605092442262),(1364,11437373169657520111647),(1365,747734221765796391422965989382),(1366,8191075032088930541703),(1367,11806425149670160719904),(1368,138554707279968),(1369,139100771704989),(1370,8191201148272062488733),(1371,1040432681274515591),(1372,837770698042949747),(1374,1094496770007195795),(1377,134156727500947),(1379,1121530462734844057),(1380,132507124736170),(1382,106114617417881),(1385,15237276345301798739990),(1389,123709823795354),(1391,1139547611231649980),(1392,1121520017172856989),(1393,1139547611231740086),(1394,87421510402190),(1395,1823983689688825871),(1398,1292559484488859662),(1399,123709823656095),(1401,1085498367919120529),(1402,824242854582894726),(1403,1139547611231355057),(1404,16980516913),(1407,5132066197919072488653884682371286),(1408,11806461178467179749408),(1409,14508844000472858901004305),(1413,8357145076113027251948350610014240),(1418,14206428078128464511811598),(1422,1099011912292032595),(1424,100615582793866),(1428,102815478431790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573409,get4 s2573409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76a0d4c1a90cc9 0x220edc039058a 0xf6c1f086df12c2 0x2446a85c0858b) (w 0xd6c0db866686b7 0xac415f877b02fa 0x23ba1adc8d30716 0x1b7c004857b073e)) (q (w 0xf6c1f083e7058a 0x70c08442c586b6 0x41c0474109816a 0xdc10081fb06c2) (w 0x279415583510166 0x212c55382810746 0x1afc32785450dce 0x199c57a800900fe))) (q (q (w 0x234c1c582b1057e 0x2203fc6a5058a 0xf6c1f086df0772 0x258436f407f80fe) (w 0x108c19583db07c2 0x242a287030746 0x15c066807f0d8a 0x1a94216824f03b6)) (q (w 0x1894224893080ff 0x244b8867712e2 0x1fc0c281a50332 0x15c06681db085a) (w 0xf841e986de80ff 0xdf434741db87b6 0x197c19c865c8557 0x107a162c8d3057e)))) (q (q (q (w 0x5b41c685950aa6 0x38436f869110b2 0x22a162c0bf058a 0x193c15681fb03fe) (w 0x234c1c582b1058a 0x4ec021804f022a 0x1a9436780470262 0x10e371807f0072)) (q (w 0x38432f84690af5 0xf9c36f8317017e 0x4ec02183db07c2 0x174a021c05700fe) (w 0x23b4191842f081a 0x1afc33f854505fe 0xe041c281130922 0x1a94371824f0a92))) (q (q (w 0x44e0538008809f 0x44c0ed80af0011 0x1fc3678043009e 0x10e01c80cd00ae) (w 0x13e09280d90cb9 0x60202bc1310ced 0x13e02b8047009e 0x1f44004812d0ced)) (q (w 0x6940cc81ab009e 0x1fc3678043030a 0x159a021c6e50072 0x48c1c3404f8952) (w 0x137410d887c80af 0x10e528804280ff 0x33610c827d05ed 0xaac0d281990ced))))) (q (q (q (q (w 0x1b3c0cc86908247 0x76e22484228263 0x48a155c30f0ddd 0xd4084412b8256) (w 0xc5e26e84e2858b 0x22021c0430dd1 0x18dc1a040cd819a 0x96e12d84b68657)) (q (w 0x277a19cc1e70479 0x25243778051000e 0xd464be86ee80a3 0xd6e05680af0a1d) (w 0x19021bac8af0085 0x4aa1bec1ad0356 0x1932095c123025e 0x68e133867d0346))) (q (q (w 0x1444a480490e85 0x99e1c9837080a3 0x5921b8c1850ecd 0xcec46041658266) (w 0xe462508940870f 0xe4e003814113bd 0x10921d4c0e71389 0xd3a1b2c3650282)) (q (w 0x93c3b4434f86ba 0xe7c3ff435d8e76 0x7160e28692881b 0x26da216c9b31051) (w 0x6843204453827a 0x12de075861488d3 0x246c40e839d1155 0x69c32143e987d2)))) (q (q (q (w 0x11a432e44d3833a 0x138e09d88fa88d3 0x210a289c05d0111 0x134c234454b8272) (w 0x5d60ba86ac88d3 0x153e011801f07ad 0x154e0ca818b0c85 0x134433586b10d29)) (q (w 0x4c609886e089a3 0x19f433281870d1d 0x16be0c8865c8af7 0x19422dac2bb1369) (w 0xdf61be866b034e 0x16ba0e6c1cd15c1 0xb3c1e845af8316 0x17561a3873c8b83))) (q (q (w 0x1b4c340818b0d29 0x1dd40b641238246 0x18962b48af28c2b 0x18de05a80d50215) (w 0x2482195c4d50655 0x132c458464381de 0x1a16127831e8cc3 0x21da312c4cb0c49)) (q (w 0x1b4a349c2ff11ba 0xc920d4c37d0352 0x152c32046a980c2 0x152e0ce81a10012) (w 0x24052884309a5 0x2960b3854b0cba 0x134e32f819d0ced 0x3ac0c0806f08d1)))))) (q (q (q (q (q (w 0x29609a8459014a 0x134e2bd85af09a5 0x11c2266c4cd0dd5 0x794324454b87e6) (w 0x11843e0457b8ca6 0x17fc2d64127824e 0x1b9435786670356 0x8f22d7c6e10d9e)) (q (w 0xbe44f145ff840e 0x1e72358c321048a 0x20d21bcc37906e6 0x189400046ef8572) (w 0x1bc60df84708c4b 0x19de33b81a10c89 0x1fca358c6b10649 0x80c57b46fb837a))) (q (q (w 0x252c026893a8e03 0x1c0e3518aae809b 0x19da385c2f90ea9 0x27c415645538aa6) (w 0x1c462b4867783ce 0xa8c004801f0485 0x7c548471584fa 0x19a40e2868a8e6f)) (q (w 0x19a60f2809a838b 0x1b7c35783cb0d21 0x116e22d86f08797 0x8ea378c4590a95) (w 0x1cf610b81411376 0x5c21d4c45d0751 0x27c2b6476395da 0x24c2b6409f874e)))) (q (q (q (w 0x5c11043ab8756 0x8dc11a8097007e 0x167c2c1817102de 0x176419283230522) (w 0x3f4049816c802f 0xb3c197403f8182 0x2084237409384c6 0x54c08540978eae)) (q (w 0x4e44c540c188da 0x88652e846e82a7 0x8d628d85bd04f5 0x27c213dc309155d) (w 0x1092148c2190ad2 0x117c31d432f827a 0x9f405382f68a37 0x160e13e82a90adb))) (q (q (w 0xcaa2dec5111639 0x17ba195c33b067e 0x1840ba433f893e 0x127e21e88c282eb) (w 0x1a4455a80a50dc1 0x6140d587910dbe 0x9b406380c305f2 0xa5c14d831f064a)) (q (w 0x16c4394857d0ba2 0x1a9454f824f0466 0x151435f82110432 0x9d2052c6670d5e) (w 0x30c14b8691027a 0x6742e887710ed6 0x93c17c867f063e 0x1a9449b8997153e))))) (q (q (q (q (w 0xb5433380a50972 0x1b9c2a286bf0562 0x12844a0853f0d5e 0x131449686e50d9e) (w 0x1b9c2a286bf126a 0x21042db40a5929e 0xe441a042758ab2 0x9d42b28523050e)) (q (w 0xb5649a82ef134e 0xe4606181910ee1 0x1b9c2a282d50d7d 0x156c41442d5929e) (w 0xb5605282d50973 0x233c00083910ccd 0x1abc54f856b08ae 0x148c1a084a11282))) (q (q (w 0x12e413a86a50aca 0x129c10c86a5049e 0x1afc49a80a505aa 0x1b3c4a786e70a8a) (w 0x11ea052c92d0dca 0x24aa052c0a5129e 0x1afc10c84df0932 0x9d64a786e70a8a)) (q (w 0x10f42d783e30dc1 0x24da16ac6670856 0xf2225cc5670956 0x6742f3864709fe) (w 0xc3c18f867f0ba2 0x31c16a84b905f2 0x1b3c372824f0dbe 0x1abc37385450d7e)))) (q (q (q (w 0x24f41a042d58cce 0xd0c16a845d068a 0x148c15881fd0916 0x228c4b688290a7e) (w 0x151435f84991286 0x1a9426d894f0dce 0x29649680a504ea 0x9d616581e70e8d)) (q (w 0x1b3a16ac1d5066d 0x3141e24305860a 0x8c4243434587ca 0x64442e42318ad2) (w 0x167c190871f0793 0x29e2243c1910bb2 0xc2c179448b8586 0x131616788728973))) (q (q (w 0x24226fc71d02dd 0x16544b745b18406 0xefc05d45ef8b32 0xefe00084088177) (w 0x15a424c88a71145 0x74c000463b9142 0x1c7612783908c8f 0x223a058c0b1050d)) (q (w 0x744226871f8806 0x86426e86b0889b 0x133c1b1879c8d63 0x1da626085628eaf) (w 0x1f9a226c4570899 0x71c11047718432 0x1dd609984268443 0x1dde17884150a1d))))))) (q (q (q (q (q (q (w 0x1aaa3c2c3631505 0x6d452d47918a8a 0xfa61f783e8836b 0x19da3a3c2c30e8d) (w 0xc9a33bc4dd0432 0x1c5c19047938406 0x1e4e3c982a68e2f 0xbdc3c981f3152d)) (q (w 0x1d522b6c6770ada 0x195436b8699032a 0x1b4122825700ea 0x90c11e871500be) (w 0xbe42b682a309ba 0x1c52036c677017e 0x11e1518243008e 0x1b417782f309ba))) (q (q (w 0x1af2036c2190cee 0x1b4a2b6c6cb0572 0xa1c0a94495892a 0x8ce12782328cef) (w 0xcde1638555066d 0x1f3a2aac9671259 0x17238ac6f505ba 0x1e4e04780910082)) (q (w 0x1c540b782db0e05 0x11245414797849e 0x1dce15b87728f33 0x137411f81fb0b49) (w 0xae43ef479d8432 0x43c041810c8f53 0x45410886f48107 0x5ba086c61105de)))) (q (q (q (w 0x43408a82f90e06 0x246a086c24f0c22 0x208a177c3fd0806 0x13fc31943fd89f2) (w 0xadc14d440389f6 0x183c31884f68c23 0x1741b184bc89ef 0x2b1c079463394de)) (q (w 0x81c19346f587e2 0x78c0dc47039532 0x1c0a3d8c6a50373 0x281a381c27f0542) (w 0x2a341df47b589ba 0x117407943bf879e 0x1eee22b83cf8002 0x16923dec45f1329))) (q (q (w 0xa842498a430546 0x112409981608f83 0x1f16044805d061e 0x214187844902c9) (w 0x21613187c503b2 0x1b840f1855504d5 0x290c10786a5010a 0xd7c54c835f0676)) (q (w 0x7407482a304fe 0xcf405c82a10f82 0x231413e849301ba 0x19b2042c4570542) (w 0x2e634b86f70326 0x19ac34a81910929 0x18cc4e841658a4e 0xb9c1878207008a))))) (q (q (q (q (w 0x28bc29d814f05f2 0x1bac43d83410a46 0x233c37086e70a82 0x15a400e8a43017e) (w 0x11ec1508457010a 0x1f04352849304fe 0x53e12a8012810b 0xa8c04284991401)) (q (w 0x14f2013c493004e 0x2161d983a5075e 0x76431980870fe1 0x7452181e3040e) (w 0xbb45188a9901d2 0x9fc13e80850846 0x124c06e80ef029e 0x9c45780270542))) (q (q (w 0x200c2528560810b 0x10a2043c423084a 0x15741d282f30966 0x21e0438a8b0026) (w 0x53e00985590e19 0x53c2b38aff0ac9 0x21e04382e905da 0x9f413f856b010a)) (q (w 0x9c07780dd0542 0x9fc55840858926 0x21c2b54085810a 0x9c150827d010a) (w 0x124c077827f01ba 0x124c52182a31652 0x207c40440858542 0x3bc48840879222)))) (q (q (q (w 0x53e042827f0926 0x53c40f842d08d5 0x9c077827f010e 0x3ca013c493010a) (w 0x112042c3eb1252 0x1c1c34186530612 0x117c3ea40458daa 0x3b409c851a810f)) (q (w 0x21020a7c02704fe 0x22dc2db855d079a 0x11740258703084a 0x9c0a0800306a2) (w 0x2144e98364841f 0x1cf4103853f0a76 0x50422e8351041e 0x9c001827d04fe))) (q (q (w 0xc07982a1029e 0x1a9413e814f004e 0xc0a08350841f 0x216a12ac6a5004e) (w 0xba410b82430ad2 0x156c1bf82a3004e 0x14ec042880313a6 0x9f413f82070a7e)) (q (w 0xa8410780e10006 0x1a943818255004e 0x1e0411d4243829e 0x954174824304ea) (w 0x384151827d04fe 0x1a940138217041e 0x83e1e688b681c3 0x1bd210bc78b004d)))))) (q (q (q (q (q (w 0x115c0e8423b92ea 0x95644686e48487 0xdcc1df820f0725 0x14ec04283b706be) (w 0x21600189d30a7a 0x21400183cf11f9 0x53c0708229042e 0xa8413f827d004e)) (q (w 0x9ae1b384bc841f 0x8ec29e83b315b5 0x8a4042820f0006 0xa84013814f01c2) (w 0x85c174827f04fa 0x3861fd81f8810b 0xd020fcc6f50a79 0x2a3c29f84a104d6))) (q (q (w 0x21407081f90ab6 0x9fc10b82e7041e 0x9c00182a104fa 0x173c0eb4027829e) (w 0xcc41e18263004e 0x5dc16180010666 0x6e4042c30d0916 0x38424586a481c3)) (q (w 0x15a412b833881c3 0x21407082e70f62 0x3863988008810b 0x79c0a7c7db0d49) (w 0x2161618085054e 0x1d1a0bbc40f0a11 0x1c1a0dcc25703ce 0x53a0fcc6c50a86)))) (q (q (q (w 0x27a43d641b98372 0x85e06383c6841f 0xc3419b423b87c6 0xe1c468426b92b2) (w 0x150c37386eb0a3a 0x1b8401c86bf0a8a 0x78e52886a503c6 0x10440e0820f0d21)) (q (w 0x6e213ac1850dc2 0x78e0f181b988ae 0x53c0f1808514a1 0x9c0f382a6829f) (w 0x78c01c82c71536 0xe213ec14f08ae 0xab2150c14f08ae 0xb1c51d82a3804e))) (q (q (w 0xf0c1638a188587 0xa8416182c7004e 0x2fc13a42e983c6 0x118c17482758552) (w 0x754163827d0d4a 0xb0c0f0814f04d6 0x9d2174c1e30542 0xb0c0f082e904fe)) (q (w 0xa84163826b03aa 0x53c231827d0d4a 0x2120a7c4d503c6 0x1e340a7856b08ce) (w 0x78c161826b058e 0x159a01cc1b90072 0x165c35340858eee 0x3a409e8100829f))))) (q (q (q (q (w 0x6e62b586a7029e 0x15ac0a0814f0011 0x4062b5814f0202 0x179c3b685bd0689) (w 0xc7c37485d107ca 0x1b7c12782cb0322 0x1b9436786910cce 0x1b420f1c2b10072)) (q (w 0x9ae347866511b6 0x137454481e30d49 0x6e408080dd01de 0x1a9c2b588af05f2) (w 0x18e425380848203 0x24ec13f82cb0962 0x40402680e11512 0x28aa042c56b0d4e))) (q (q (w 0x242080c4d9093a 0xf84395409183b2 0x78e4e7873a8373 0x13e213ac2a3054d) (w 0xfac321427d8bce 0xb2c13a42a18682 0x117c3dd41ed83da 0x13602680e08547)) (q (w 0xec00681470ae1 0xfc07f80fd05ba 0x167c2c6832102e2 0x21641e285ed0bb2) (w 0x48a070c0c50322 0x1cec352414783b6 0x1a3c0c4864c8587 0x20b20c4c5530cfa)))) (q (q (q (w 0x136412d42c788be 0xba622e83b884b7 0xcba18fc45d0d81 0x136c4f7432f88be) (w 0xce622e840c866f 0x125a049c1cf0125 0x141d4433d89ae 0xd9622f845286a3)) (q (w 0x17521b3c4d51591 0x6443b943738676 0xe4e22c89fc86ff 0xbba023c2ed008d) (w 0x4e402842ef880a 0xea6003867680a3 0x8fa1d9c4590d35 0xdd21dbc21909ba))) (q (q (w 0x50428a43b98a5a 0x14622f8050877f 0x1c921e1c3f107d1 0xec4aa43cd87e6) (w 0x9cc28643cf8ae2 0xeb404a823487c7 0x1f5c07e8299051e 0x16341f280c70576)) (q (w 0x179c31585ed0b8e 0x117c09487be812b 0xa3e0e08766846b 0x7941d6c4910e35) (w 0xfee1f0862c87d3 0x1a2a070c3e501c1 0xc1c34a44058fda 0x144440543078d1e)))))))) (q (q (q (q (q (q (q (w 0x106020815c881b 0x19aa0aec6350d85 0x143a207c5290cae 0x1e2216c3a10506) (w 0x18ba229c005000e 0x101434e428b8516 0x122e2b686aa88cf 0x24ba24bc08b0fe5)) (q (w 0x15a44cd44a78572 0x35408444b184b2 0x135e39386368213 0x79c19382031239) (w 0x1ba420d85028407 0xc9e37186e50cce 0x1b3220dc05f0f39 0xc263d3867b0612))) (q (q (w 0x1fea26cc2831585 0xec421444f98572 0x259c3d143b1884a 0xcee24d833b0bca) (w 0x179224dc98d0d75 0x222c20c4509929e 0x101c1fa80130596 0x16dc2f2851d0a12)) (q (w 0xfd62f28a09087a 0x142616884490625 0x68432843f587ea 0x6860d186810da6) (w 0xfd444b835f0f0d 0x196a0d1c5e50b6e 0xda447c405b80b6 0x68e0d1896a87eb)))) (q (q (q (w 0x12ac4f885af0d49 0xb4416585091412 0x253c1ed89290026 0x5dc22e85690856) (w 0xcec222843d0a3a 0x25ac2f281a30b6e 0xf4c08984228027 0xc7c1ce889306d2)) (q (w 0x150c344411388ba 0x2b421341778cf6 0x7c24b41a3850a 0xc4c21382a302aa) (w 0x68c01c8281055a 0x12a42558751047a 0x8342048557075e 0xd7c29b82070402))) (q (q (w 0x132c22e856915be 0x22a4267881f1252 0x25ac28e80131052 0x68c3a841558bca) (w 0x22a416584190952 0x25ac0098155112e 0xc8436741a38bca 0x7141e285ed0bb2)) (q (w 0x68c1c6845f02ca 0x225c15882d10596 0x133c494881f02aa 0x1b7c56f82f91152) (w 0x4c41483db08ba 0x5562f2896b0a3a 0x17b432f880f0d29 0xe341e2885904d6))))) (q (q (q (q (w 0x107c0b281c5022a 0x1d420d1c7eb084a 0x68a056c0af015a 0xb2c18984190952) (w 0x2b7c17c82b105a2 0x207c49483db02aa 0x133c41483eb0dbe 0x4c2f2851d1152)) (q (w 0x222c2ab40af92d6 0x24a41f5881f015e 0x133c0aa851d1052 0x4c2f2896b1152) (w 0x1a4442b86ae8027 0x1b8c50e86e8815f 0xf8439286de82ab 0x115c52841a387b6))) (q (q (w 0x74438f8820840f 0x115c1c441d188ae 0x9ae4348392841b 0xa0613188450f25) (w 0xa8e33f82ff0d9d 0x20c2120c2410d49 0x112c19f42d18622 0x7bc13a42ff8996)) (q (w 0x1422e89fe8677 0x1dac27e83c4867f 0xfb41e9435f8bce 0x19921c4c45d0732) (w 0xe6632e866b034a 0x11aa1d7c19d0d01 0x1b743a583ed8786 0xeaa20fc6d308ba)))) (q (q (q (w 0x37c004435986b2 0xdd43a543ab81aa 0x15242db88f710a6 0x5644e98319053e) (w 0x1a9c197805105ee 0x8423080ed02fa 0x107a028c7430096 0x150445786d70716)) (q (w 0x193435386d908c2 0x1d0c076893f1392 0x1d0c024805082b3 0x7f421d405182b2) (w 0x56401080510012 0x21b428740218e86 0x136c48240518e82 0xa7e22e87d282b3))) (q (q (w 0x289a18cc7411309 0x28cc1a0432f8e02 0x2ab4310441f933e 0x296a21dc12908be) (w 0x19434c44458396 0x140c335444b8caa 0xf94391873a892f 0x1bb446544fd857e)) (q (w 0x142622c8a1a8a07 0xd0c11d450d87e6 0x146e27280088a2b 0x2c2a293c5851125) (w 0x14b62f685e70bb2 0x5ea142c28507c5 0x4960d8812500d6 0xeda0bdc46113f5)))))) (q (q (q (q (q (w 0x1c6c37e41b184ae 0x9aa1f1c6b30cd6 0x1174457426b8396 0x1146228874e8a6f) (w 0x14f610c84dd135d 0x15aa2a9c3e106f5 0x115c04b45578c8e 0x74c22b815a812f)) (q (w 0x15661a5881c82b7 0x157643a83f31221 0x159a1b7c36f0991 0x26fc4c244c9895a) (w 0x9400f85a48adb 0x163615d829a8b0b 0x48210bc3e5042d 0x7d41dc41218076))) (q (q (w 0x1724010459783e6 0xe436740218072 0xd3626d834c8b7b 0x5b2020c04102fd) (w 0x153c03d43cf879e 0x179609a80088bab 0x132c485883f0815 0x5660ac86e68817)) (q (w 0x1886335845f0975 0x1cbc25b817b0011 0x4964f0812482f7 0x1b9a02bc6c900ad) (w 0x1442f844198832 0x76c33a85410dce 0x49421d80090156 0x6140be837d00ae)))) (q (q (q (w 0x188433584bb0252 0x18840bd831b0732 0xc6c1be84bb0732 0x1b9a028c66b030a) (w 0x1e840044057938e 0xdf62728125896e 0xe6612b830d14f9 0x98c21e844903ad)) (q (w 0x12ee1868831144e 0x14003845f1409 0x6f4435828705da 0xe425d89371062) (w 0x12ee1978399061a 0x20c455081c10fe5 0x18861868a2704c6 0x243c099845703ad))) (q (q (w 0x235c17884ad0c42 0x24dc418880b0a46 0x98c186832f0072 0x12fa291c4bb144e) (w 0x24dc29180b105da 0xe419784bb11ae 0x24e446b42ed861a 0x2192197c0391016)) (q (w 0x194a25dc7630f86 0x190432c857b075a 0x19b21d6c44b00ca 0x12ec38281e50576) (w 0x1a5a225c3ad0f5a 0x1a2c34c869d07d2 0xac455443e98cbe 0x166419881e50afa))))) (q (q (q (q (w 0x112c0b882450ce2 0xeb601c83e9075a 0x14bc27485110ed1 0x16642cd87210f72) (w 0x1ad40b8849104a2 0x1a8435c86490d6e 0x7141f483ad147e 0x20c40c281c10d4a)) (q (w 0xbb41cc830d0dbe 0x20c2128c9150072 0x946186825103aa 0xf8a1d6c30d1061) (w 0x3d437b86f90922 0xe435740f58dfa 0x1b7c33380c707c7 0x112e12886e087d3))) (q (q (w 0x103225dc2bb0dd1 0x1ba423285330856 0x17143b5875d0c56 0x6140f284bb0536) (w 0x94417686f30d4a 0xeb422583e90732 0xe435786670dc6 0x197c201869c84a3)) (q (w 0x9b41788115113a 0x17b42cf85c70532 0x12ac2448343078e 0xcdc37389370a4a) (w 0xac40fe820b09b6 0xe418682630662 0x7540de86f3038a 0x94401c82ed0dbe)))) (q (q (q (w 0x942105c18507c6 0x228412842ed867a 0x82c3f9425188ae 0xc3441882ed04a2) (w 0xb3c2ab83328417 0x9461058399061a 0xccc0e981cf0fe5 0x1354105830d059e)) (q (w 0x7c03d41d384a2 0xe440387f913c2 0x94621e8ada8417 0x1b9a176c50f0dcd) (w 0xcfc37343338ea2 0x6240c2820c867b 0x1992106c4d30246 0x16a4268433f80a2))) (q (q (w 0xeb62d487f28733 0x19021f1c5690ec9 0x197a1f4c6450322 0x69e1f481a7032a) (w 0x1b9a1cec39d0dcd 0x11e437343e98a16 0x103628386e68807 0xa1a225c5010dcd)) (q (w 0x1474373428789ea 0x122629086e688f3 0xe921cdc39b0dcd 0xe8c37343a589ea) (w 0xe861d086e68747 0x1b9a25dc5050dcd 0x147c373427f84fe 0xa0e14186e6897f))))))) (q (q (q (q (q (q (w 0x11ea280c8150dcd 0x2134373447b89ea 0x141e45686e68a0b 0x1b9a285c4f511d5) (w 0x13d449e450f928e 0x147e4b286e68a3b 0x1b9a290c4f51221 0x1f2437345239262)) (q (w 0xae01586e68a5f 0x274a2abc4f51211 0x268c37345a989ea 0x18be31c86e68c43) (w 0x1b9a319c7250dcd 0x245c373463592b6 0x18e654486e68c6f 0x1b9a292c4f50a49))) (q (q (w 0x2514373425d84ba 0x191655386e68c87 0x1b9a25ec4f50979 0x2af4373464795c6) (w 0x195627a89368c93 0x8aa1abc3570dcd 0x218c373422b89ea 0x46627a81188caf)) (q (w 0xefa1d9c3b30dcd 0x1a9c37343bf89ea 0xe3e27a838e8cbf 0x1b9a1adc35b0dcd) (w 0x1bbc373431f863e 0x164e2c986e68cdb 0x1b9a338c7010dcd 0x13d41d44337866e)))) (q (q (q (w 0x21604286e68753 0xbba026c04d0dcd 0x53c37342ef89ea 0x19de4b186e6829f) (w 0x1b9a1d8c4f50761 0x253c37340ad815a 0x44e08986e68d33 0x1b9a17fc2ff0dcd)) (q (w 0xfd437341a38346 0x10b621686e687eb 0x1b9a26cc4d90dcd 0x107c37342038406) (w 0xa1614286e6883f 0x15721e6c3cd0dcd 0xc64373455d89ea 0x1a6e4af86e68633))) (q (q (w 0x1b9a350c8490dcd 0x13d405843898712 0x149e29386e68163 0x1b9a14fc29f0dcd) (w 0x13d4197434d869a 0x8642ab8318865f 0xeec0ab80bc89eb 0xe841e980b3020e)) (q (w 0x39409a82830c42 0x86c40040b388c2 0x5ca03ac4dd00ea 0x117428e40bd8efe) (w 0x55e22e88a0820f 0x20c21d0c1850b81 0x7260e483bb8616 0x1ba436788bb0a61))))) (q (q (q (q (w 0x10f42074531860a 0x5ea310c44902ce 0x3944de417b88c2 0xebe0d583ae8d4f) (w 0xcfc1d78a630da5 0xebe224843d067f 0x19ea294c5290d29 0x67c0e986ab8a8a)) (q (w 0x614272845f024a 0x1884224843d0a52 0x74c28b4125875e 0x49621e8125075e) (w 0x4941bec46106f9 0x112421e8529030a 0x1a02092c6670c42 0x13cc328866b0336))) (q (q (w 0x496224843d024a 0x6144ae818d0a2d 0xdac0c2895d0d56 0x61421e812312ba) (w 0x6943414125824a 0x51a0d2c6f70daa 0x93c2bf414784a2 0x2a4322436b955e)) (q (w 0x14bc02bc05706b6 0x22c13181d8875f 0x14be52486e08117 0xc0e18483030db9) (w 0x11ca10ac2230429 0xc2c19a457f887e 0xc0c18486bc866b 0x1a340c986628607)))) (q (q (q (w 0x1636063858c8613 0x18860c580cf0d25 0xdb407e835901fd 0xc94116829a86b3) (w 0xadc1ac858b0bae 0x5b4367806700d2 0x1dac2ca80c30e92 0x9cc2ee422d88ca)) (q (w 0xdb63af81d286b3 0x332271c45f09c5 0x7cc066c07f029a 0x11f423d85cd029b) (w 0x177640983a483e7 0x1b8406683950fb9 0x11ec0f985cd040e 0x74c36940cd88fa))) (q (q (w 0x116413541f38dfe 0x199c1e486de840f 0x1b603686c68793 0xab419180471101) (w 0x165415885d1054e 0x17c122816f09be 0x16f410c85a5047a 0x1b2023c4dd03ea)) (q (w 0x1b61448545019a 0x16fa0fac1930dfd 0x64c316846509f6 0x60a144c2bb0186) (w 0x4f4075818380de 0x11743ca85cc854f 0x104c40c447d80be 0x8ac1f580a48827)))))) (q (q (q (q (q (w 0x104c252832f0ac2 0x173431f845d0ad6 0x22c289422b86c6 0x22e02e805f13d2) (w 0x243da81f708f5 0xe5c3f741f78b4a 0x2074045432f8682 0xdcc1a3803306c2)) (q (w 0x147419789e9119a 0x1fd40fb86a508fa 0x1734115879900be 0x1fd4004845d0c7e) (w 0xce22e85cd0456 0x10ac28b83e70511 0x9443c8868d0e12 0x39c07280d50846))) (q (q (w 0xcb4004839f014e 0x18fc22e85450026 0x1fd425982f681cf 0x1d7c00481af137e) (w 0x39e019845d01ce 0x10940fbc43d0115 0x142ab84b30f32 0x161435280df003a)) (q (w 0xcc07380ef01d6 0x8ae31f845d0a3a 0x22a0fbc13303ed 0x8ac09981f707da) (w 0x7431f845d0a3a 0x3ac2c286a501be 0x17343af803301ce 0x23f449384bc803b)))) (q (q (q (w 0xda42e6821d0282 0x7631f845d003a 0xa2a019c4170acd 0x255414e8aa90076) (w 0x22e2cf85c7113a 0x1a3a073c5690f35 0x69c332864d031e 0xe341368332834f)) (q (w 0x179c3b583c50532 0x8ae20188a283ef 0x8643c685ff0a7d 0x18ba144c5690522) (w 0x7d434f432d8806 0x196a0fac45f08ae 0x64c0c786ff04d6 0x2072135c69f091a))) (q (q (w 0xcbe1ce81131156 0x100c19b87cb07d1 0xa6414d826d03c2 0xf62199c57d0e42) (w 0xd8622e8349073a 0x4a1f3c4ad0a15 0xf6c23180010512 0xfb622b86e087d3)) (q (w 0x1aba209c4570fe5 0x1b7c05f80cf153a 0x233c22b800108ba 0x118e330897a882f) (w 0x105c0b685950be6 0x233c2098457005a 0x1b7c1f6845f00fa 0x1b8203ec01308ba))))) (q (q (q (q (w 0xb436f87f308c6 0x117422b801308be 0xb42b786de87db 0x117422b807d08be) (w 0x106c4aa407d87da 0x941a4815887db 0x277403e402586c2 0xd2606a881880fb)) (q (w 0x15aa1b0c1e50b19 0x29dc237414f829e 0xf4a209c47108b2 0xd8c3f7441781aa) (w 0x103e0b3840e8837 0x14a2231c45d0d41 0x118425b440f881e 0x4ae2e4812a88c3))) (q (q (w 0x10223ec45d0fe9 0xc1c34e4041800e 0x9dc14e430788ce 0xb06160853c84ef) (w 0x196c33a89dd0db9 0x65c0c98199091b 0x108e1ce8422894b 0xdda216c42d075d)) (q (w 0x152c33a4377805e 0x9ae0c2845904d6 0x1a7c13584a50dfd 0x116610c873484d7) (w 0x9fc31c804d0551 0xaa615c88e6809b 0x119204bc1bb012d 0x179c3ae83c514b2)))) (q (q (q (w 0xf3a252c5d10bae 0x3fc01f83c7001e 0x17142c585810bd6 0x15c2007c0c31172) (w 0xec07f803f001a 0x1ba415d8666801b 0x1af40cc868c81ff 0x1a7c0cc86dc879f)) (q (w 0x86e10d83fe896f 0xcee26382cb0675 0x1a421ffc1c91471 0x12c00444c78326) (w 0x4a43b0843b0852 0x10ee3d0839d08ba 0x10ec27984610a35 0x10ee26381850f42))) (q (q (w 0xb4226fc37d09e5 0x137c21d863f030a 0x173221dc185098e 0x10ec33344c785ae) (w 0x5f402086a68877 0x4a4104831108ba 0x12425c843b030a 0x4a40be817f0d4e)) (q (w 0x22020c18508ba 0xb5c09a89f51066 0x1942024c46108ba 0x104340819b06fa) (w 0x10621d8667030a 0x205c23741358a12 0x614020813502ff 0x13c1d7404188ba))))))))) (q (q (q (q (q (q (q (q (w 0x8241888449063e 0x13e01c82d7098e 0x61402783350d85 0x13e13182070876) (w 0x11741f7882110c1 0x104207845d1442 0x113c1c9404f809e 0x13c26880a1030a)) (q (w 0x13c268846f0082 0x1060c2845d0082 0x102027c5410d11 0x10209ac1850de2) (w 0x614448433593ba 0xcd43f982650082 0xfcc0604041826a 0x3ac11a40c188ba))) (q (q (w 0x304020806f0342 0x1174075817d0036 0x6b437b401b830a 0x602060c6d50ca6) (w 0x3ac0c2845d0036 0x11b420a817c8037 0x4d6075845d07aa 0x6a40c2845d02fd)) (q (w 0x8c0d481350082 0x6c020818500de 0x19340cd867c8037 0x6c0c0402388d2) (w 0x6e075818508ba 0xfcc09ac207034d 0x6c020820d0c66 0x1cfc1bb872682ff)))) (q (q (q (w 0x61418f817f02ca 0xa7c319801b0082 0x110c1fb816482ff 0x834319817f14ee) (w 0x110a0bfc01b0082 0x11740b2812306e6 0x11c20c0c01b0082 0x61422e8181102e)) (q (w 0x6040c289188303 0x5fc09985cc835b 0x6c0d680410246 0x48c22e878482ff) (w 0xc52103c0410036 0x5fc0b182071096 0x61422e872700b2 0x59439f81230302))) (q (q (w 0x58e020801b035a 0x1641a083470f8d 0x5fc2a7808882ff 0x58c0858111016e) (w 0x48c39f80df005e 0x61422e81ad02ca 0x1b0a00dc01b0082 0x4d4269402f879e)) (q (w 0x4b40a3826a8113 0x104091845d073e 0x42e25b86fe816f 0x142440e84210011) (w 0x27040c287a10036 0x105448c41118036 0x22088c111030a 0x4d60c287a10036))))) (q (q (q (q (w 0x11a20b1c45d0eb5 0x61409a816309ca 0x66c272864c826b 0x19f400481630cce) (w 0x1e8400d8041026a 0x44608881b5030a 0x4d622e88550681 0x104011c0230ccd)) (q (w 0x104044816482c7 0x35606a833c82ff 0x1baa088c11102fd 0x17342a184230892) (w 0x44419f815d0252 0x446020845d02fe 0x36c00d89c10c89 0x44a0aec5cd0222))) (q (q (w 0x574020820d087e 0x22088c11107e6 0xbc2a180b707ea 0x5742e6820d0222) (w 0x221a05bc01b0082 0x110c00480370096 0x108c280885b0692 0x61422e8133073a)) (q (w 0x1cfc09181650036 0x2da01bc0b70082 0xc3c31f404b85e6 0x48c09780370096) (w 0xd402a80b70082 0x10439f8165030a 0xd42d88108806f 0x6c0c280370012)))) (q (q (q (w 0x10439f812302ca 0x2401a84d6806f 0x1cfc01b805300b2 0x1040c281650246) (w 0x22428680358036 0x179401ac0350082 0xde00d8185016e 0x5f406d841302c5)) (q (w 0x117401b81391086 0xde0c280b7006a 0x36c024812b02f9 0x61422e833f0342) (w 0x2dc01a801b0082 0x5ec0d4401b806e 0xd401b801b024e 0x6e0c28041016e))) (q (q (w 0xd61cf80e507a5 0xde3ab8291141d 0x106370845d1491 0x102024c5690455) (w 0x9f42f9404188ae 0xff2025c84f07f6 0x19fa029c7210bd2 0xf242e7804b0296)) (q (w 0x12e19086e1119e 0x173402985d30b32 0x1042de86e9057e 0x1562a086eb08ba) (w 0x41402a80c5119d 0x166402586ce80ab 0x74c0ba80530ba6 0x150437586e90b9a)))))) (q (q (q (q (q (w 0x10402a86df038a 0x145a025c45f08ba 0x15140fa81d30612 0x117c02581650a82) (w 0x15a42c7404b88ba 0x156136800e80a7 0x208c288838d04b9 0x121c2f68631068a)) (q (w 0x48202cc2bf04fe 0x21740b882dd0296 0x18b431883a70b3e 0x195c28885330a06) (w 0x31415f80e1071a 0x11742de86910113 0x17c12040b78082 0x17bc0b887f3064e))) (q (q (w 0x2dc2b480c50dca 0x41415f805308be 0x1a44020804b0dd2 0x2de01c86cf08be) (w 0x263c070c54d07f5 0xe0c084c2bf0292 0xe402080b70dd6 0x1a4205bc1050dd2)) (q (w 0x2dc367845f00b2 0x41437480390096 0x2de224868080b3 0x59202cc0590dc1) (w 0xe402c811188be 0x8ec170887e80b3 0x16d42cc8343113a 0x31c2b484030666)))) (q (q (q (w 0x2b4c14c41138576 0x486318862b0b8e 0x49e2b484031369 0x8ea006c5530019) (w 0x18bc1a1826d10fe 0xaec0638403024e 0x4be0d983ba8257 0x1f9209cc0590d5d)) (q (w 0x1b9435f86e30242 0x1bac029845d0112 0x1ba434880410212 0x71436f804b00c2) (w 0x4e402c845d08be 0x49c04a85148113 0x1b8a04ac2bb0226 0x123c4f986e50922))) (q (q (w 0x1b3c35f81210a6a 0x233c2a482bb012a 0x10404486e912d6 0x117422f81c50dbe) (w 0x22609c80590096 0x2562a480950dd1 0x1bac19682fb00a9 0x1a9202ac2d7012a)) (q (w 0x1b942f783ed064e 0x1ba408486eb00a6 0x12c020806100aa 0x117422f81c50dbe) (w 0x14e09c808900b2 0x1b7c02580410129 0x16422e845f038a 0x4ac37440558272))))) (q (q (q (q (w 0x1b7c025804100aa 0x1b3a025c13908ba 0x15f42c6405583a6 0xfb411e859903c2) (w 0x1862b4821904be 0x16043ae800d12a9 0xd8430a85c50b16 0x3637182bb153e)) (q (w 0x166437287210fc9 0x3435283ed00c2 0x15437586cf0dc6 0x14c02586e90576) (w 0x117c0e286df0082 0x22416b805908ba 0x1b8422f86910272 0x134416883fe801b))) (q (q (w 0x61422f889902ca 0x12e006819f0326 0x134416881c90411 0x61422f8165081e) (w 0x3622b800d0096 0x15f42f482a90789 0x199a025c5990e42 0x14e009800d801a)) (q (w 0x23c30482ab03b1 0x7fc3d6805f13ce 0x9d412781e103f6 0x1b8c06682cb0d4a) (w 0x7b419d86e5035e 0x1b3c0528a6112ce 0x4140628167001a 0x18fc22b805308ba)))) (q (q (q (w 0xf2c27f877880ab 0x1d74116405982ce 0x1a942d685d10bae 0x1b9402c805f0f3a) (w 0x29415b8a610aaa 0x10422e86cf0d5e 0x1b840068457018a 0x41402a845700a6)) (q (w 0xe6c33b40538c7e 0x1b9412782a480ab 0x3cc2c184f10422 0xbe40f086cf0402) (w 0x9d4352865f0c6e 0x4c10181ed009a 0x3422e85690596 0xb0a026c05302ce))) (q (q (w 0x1b940fb85d10d62 0x1b3c3578555056e 0x4c22e869914c2 0x31402684570082) (w 0x166029800d020a 0x126420188a70091 0xdfa024c45d0ad2 0x40412286a513d2)) (q (w 0x12fc20487b7028a 0x15a424e853b0a7e 0x1860b3800d08ba 0x261435281e50e39) (w 0x1b94007813304da 0xbec03086e30cfe 0xb5c22b8041056e 0x186375800d0092))))))) (q (q (q (q (q (q (w 0x15d42c5828d01f9 0x185412385c5013a 0x2a7c00783911552 0x18417d82910d4a) (w 0x16437586af056e 0x31416b80490d9e 0x414006804d0026 0x115c370804100a6)) (q (w 0x115c088400f919e 0x74c009400f801e 0x18fc026c45d001a 0x34024800f00a7) (w 0x15040e986ea8093 0x1a9454f808a80b3 0x1d241f683c7002a 0x17f42f9859f0bce))) (q (q (w 0x213c1d687ae802b 0x10421a86af002a 0x3c01c845d0dbe 0x14c2a1800d0026) (w 0x1bac22e8039038a 0x233c0078049009a 0x5622b845f0dc2 0x3c0068399081d)) (q (w 0x199c22b845f002a 0x295c122870a801b 0x45455b805f017e 0x116438c871107c6) (w 0x410c85bd008e 0x1674358400f801a 0x1e0c1f685950ba2 0xe3c0068001001e)))) (q (q (q (w 0xf8434a86d308ba 0x5622f81050dd2 0xfb2007c00f0b99 0x1b3c35785cd0096) (w 0x33c35740418dd2 0x40078041008f 0x233c0828015001a 0x1d5c494896c801f)) (q (w 0x3c00985410dd6 0xba007c00d0002 0x15042a286eb1566 0x34000800f0246) (w 0x1a8c358400f88be 0x19fc1c68774802b 0x17a42f9837b078a 0xd8c2cc85950dd6))) (q (q (w 0x1061f6875706f2 0x12600682c91571 0x12200ac01507d9 0x1e42d2404983ce) (w 0x8640a68a9d0e6e 0x1fc00685690092 0x1e7422985568093 0x1afc10c87b5083a)) (q (w 0x59c024816708f6 0x4007854508f6 0x29d408c4049801a 0x2a40fe82c48097) (w 0x5344c287a509ea 0xedc07388e300e2 0x342b482190ee2 0x984025826100fe))))) (q (q (q (q (w 0x34000800f08f6 0xe542b6404b8092 0x1ed40a68a9d083a 0x4036807f001a) (w 0xf2a026c47b001a 0x17c029c26d060a 0x1ed420e879d130a 0x11ec00680010d7e)) (q (w 0x124025804d02ce 0x1262a2845d001e 0x343b889290581 0x124009847b0bbe) (w 0x12e007800d0002 0xda026c0130091 0x14f43fe892912a2 0x124025804d0432))) (q (q (w 0x11ec00680010ad2 0x48a007c8cf001e 0x117c375802f1566 0x3400085410a8a) (w 0x32007c457001e 0x3c566803780fa 0x3c02c800d0002 0x1702007c45708ba)) (q (w 0x18843404049839e 0x2bd2025c6b30b3a 0x3454e888904b6 0xd5400c809e809b) (w 0x1dac1e388570536 0x17442968431023e 0xc0425389870e2e 0x11242b040198572)))) (q (q (q (w 0x1174201823080b3 0x3400081eb001e 0x96418b800880c3 0x34c3f9800d0002) (w 0x454e8889009a 0x19843f9404d801a 0x1c6312800c80db 0x1b7c22f80470881)) (q (w 0x1f62fe859f08ba 0x1a2c34b84910599 0x17dc390807d0d3a 0x1f622e86df08be) (w 0x12b4255835b084d 0x1ba2044c00f0746 0xe0427383a70526 0x29c04183db015e))) (q (q (w 0x117c00684270146 0x16e4215800f0746 0x5c42cc85e90e42 0x14c176408380be) (w 0x1ee40aa80830952 0x1b7c02381710b36 0x1b3c03e83a308ba 0x1304007845f041a)) (q (w 0x27c411f869100be 0x133c1a083530112 0x10ac0af85670912 0x1b7c2b4807d0b72) (w 0x1c4372854908ba 0x12c412c83170012 0x834006800100da 0xc4c22f800f0d9e)))))) (q (q (q (q (q (w 0x1a52029c061009a 0x1b3c02986c30096 0x13422e86df08be 0x1ba424885308097) (w 0x12a41ab40538dc6 0x1b9203ec00f0ab6 0xbe4038806100a6 0x109c03e80590a22)) (q (w 0x2d40e181610746 0x96418b8009025a 0x403684b1001e 0x12c0268449001a) (w 0x62025c45f0262 0x1b7c35f86e907c2 0x126c1c186eb08ba 0x13422e86df008e))) (q (q (w 0x117c51c804b0dd6 0x150c01740198096 0x12c375845f0032 0x190a00cc04b0412) (w 0xbe2038929099e 0x197a00cc0130031 0x4dc157800901a6 0x34000800f04fe)) (q (w 0x1abc18280148097 0x1b7c00680010d9e 0x233c00c804b08ba 0x541f4800c802b) (w 0x1044948288809b 0x540068001009a 0x12c36f86af019e 0x1b84467845d0032)))) (q (q (q (w 0x168c2588318802b 0x4cc39f856904b2 0x400c800f041a 0x5622f8015001a) (w 0x5200cc06312a9 0x1240004037806e 0x2020c015001a 0xdc00a800d159a)) (q (w 0x247c241810e806f 0x86c20689010176 0x261403c80f900fe 0x39c47181e903fe) (w 0x27c4262825708a6 0x3c2b482190362 0x11740e9803908be 0x1040068001002a))) (q (q (w 0x181423b4001806e 0x622b8000801b 0x431e400f94a2 0xde00088a0802b) (w 0x1a92020c1cb08a1 0x42b54049801e 0x21ec20f846a8097 0x420184db087a)) (q (w 0x14e19985d2809b 0xdba02cc6450dbd 0xaf418e8a1d044e 0x174c390889480c3) (w 0x18e00084910642 0x27e2036c32b05fd 0x76c34040718002 0x2da03cc00104a2))))) (q (q (q (q (w 0x165c156407d887a 0x3bc1dc407f8002 0x112c10f40838002 0x135422481db0ac2) (w 0x427086870efa 0x22e04186448113 0xc8c3e7816b0949 0x2be4047c001022a)) (q (w 0xee40d1808b0dbe 0x1a9417182dd022a 0x17d204ac00100e2 0x1e403e861d0896) (w 0x4540388089012a 0x199a03ec96b0236 0xac415f807f01ba 0x1a94129808e80ff))) (q (q (w 0x22f415e807f03be 0x1b9437184910aee 0x22c0d1800b0dbe 0x47408f81150772) (w 0x71c333407f8002 0x124452d86a509fa 0x1b8c33f86e114a2 0x1e41ce86df0dca)) (q (w 0x46c08a86e900fe 0x25ac00082e305ba 0x1afc2e6803700fa 0x2fc067805880f3) (w 0x19e403ec7fb00b3 0xae403e407f82f2 0x1aba03ec7130936 0x2bc2f685d91602)))) (q (q (q (w 0x13e4357408987c2 0x108c36f86e9008e 0x1e403f807d0892 0x1afc08d82e105ba) (w 0x1e600085cd022a 0x1f62e880610645 0x1c5a03fc001115d 0x10f4197408b905e)) (q (w 0x1c5416d8322811f 0x5bc2ca85d115f2 0x27a204ac0710d4a 0x1c435280950e66) (w 0x1c603c86bf02ce 0xe241b9841b0269 0x1ba419380430106 0x23c00786a50dc2))) (q (q (w 0x1462041c001073a 0x25600086e50f2e 0x166c2ca87b900f9 0x2abc2e582e480fb) (w 0x77c13c82fd0426 0x5b40658ae70b76 0x68c46982bd00fa 0x199c22686e10086)) (q (w 0x1a9412789e909fa 0x1b943718491001e 0x20c36f80950dd2 0x435f8167052a) (w 0x173403c803700e2 0x106c393407192d6 0x30c23188550cce 0xae435f808b017e)))))))) (q (q (q (q (q (q (q (w 0x1f6000839d0d5e 0x1afc18280470115 0x1ba403e86df0d5e 0x11e2e6807100f2) (w 0x5dc2fe85d90c01 0xc7c215844708ca 0xfcc39386ff06c6 0x1b7c33a846307b6)) (q (w 0x22c05f80cf0186 0x1b3438986bb0572 0x173403c8071008e 0xf8427540478c52) (w 0x11e02386ce80e3 0x41ce88550765 0x11c0cc86e080f3 0x6143b3805a80fb))) (q (q (w 0xdc43a685f080b7 0x59c03e820d00b6 0x402381950322 0x24a433340478d9e) (w 0x1f6009804680b7 0x11e42878a4b0a71 0x2882041c001073a 0x42f0408b8002)) (q (w 0x2765668640812b 0xf4204fc4bf1165 0x100441040a3830a 0x22e000808b10c2) (w 0x61c32584450cf5 0x29e0ad8663031e 0x5a417082e30135 0x26e00d86df019e)))) (q (q (q (w 0x2f40b982df0c3d 0x2de2248932815f 0x2ee309824b04dd 0x1b8a05ec11500b1) (w 0x12442e140c58cd2 0x2a7c374800d053a 0x31403486e50dc6 0xb8c05e82e10026)) (q (w 0x2f62a2811f023a 0x12a439380b70ce9 0xe74221831f012a 0x2dc0a189c2816f) (w 0xebc1ce846310aa 0xdc0b3803900b2 0x33c36f80bf0186 0x1662a185450002))) (q (q (w 0x1b9416f80bb0dc5 0x2bc14e806900ce 0x16cc2cc857d153e 0x164352816d0b36) (w 0x3c3528039017a 0xe43578059806e 0xb604e802c816f 0x28c18882cf081d)) (q (w 0x25ac04ec185040a 0x64c0cb8167005a 0x24a051c0b7005b 0x1ecc0fc80938622) (w 0x26c334857b0172 0x59c0cb80a30d4a 0x6c36f80cf006e 0x2dc0b480390d5e))))) (q (q (q (q (w 0x1a9204dc2e305c2 0x26c37b800f0cd2 0xdc0b482e105c6 0x1abc00d86df019e) (w 0x1342007c039016e 0xb4104809d0742 0x27a4057402d82ce 0x33c01b81670af6)) (q (w 0xe4357801b0dbe 0x65c01686a5001e 0x24c33f400f816e 0x64c007896b0cce) (w 0x1fc37080b7031a 0xa74145829a801f 0x5c401d81e500d2 0xb62cf85c702da))) (q (q (w 0x1afa007c00f0d7d 0xee01c86af00b2 0x421e840b08d5 0x56c29b896b00b3) (w 0xee009803b001e 0x2382049c00104d1 0x61400780a70ece 0x1cc4c4400f8076)) (q (w 0x3e00786908077 0x1c09d83690761 0xe7c20b409b8002 0xa14418409d8002) (w 0x1e843af84af063e 0x28e01c83af073a 0x1c6c3f981e10075 0x124426e85c10cce)))) (q (q (q (w 0xee37286e90dc6 0x1c6c32789dd0ccd 0xec3528a9f0716 0x1ba424880a30dbe) (w 0x3c01c86e30dca 0x228400986e10b9a 0x1abc00088af0002 0xd7c3e6403b8072)) (q (w 0x28e33380ff018e 0x22bc01d86fb001d 0x41eb403b8002 0x2be00083d8814f) (w 0x10a205bc0010849 0x40be40b98002 0x2f600088388177 0x1412062c0011095))) (q (q (w 0x447e40cd8002 0x376000851e81a7 0x1ffa073c00112e1 0x429140ef8002) (w 0x3f600089b881f3 0x1da080c0010fdd 0x450640778002 0x42600089c2820b)) (q (w 0x2a12087c0011349 0x44f641118002 0x46e00088be8227 0xa208ec0010c91) (w 0x41df40298002 0x486000872e823f 0x10a093c0010d91 0x404640438002)))))) (q (q (q (q (q (w 0x4ae0008a66811b 0xef2096c00103b5 0x42a741358002 0x4e60008372826f) (w 0x88209dc00106e9 0x40e641438002 0x2160008084828b 0xec20a5c0010541)) (q (w 0x4293414d8002 0x57e000897882bb 0x51a0b1c0010ba9 0x43c241478002) (w 0x5a600082a682cf 0x60a0b5c0010f31 0x40a7416d8002 0x5c600085dc829f))) (q (q (w 0xd20b9c0010949 0xa3c00740018002 0x1ea007c96b0076 0x1cc35240358452) (w 0x1ce03b86a48077 0x58a03bc2290415 0x1d4352407b8452 0x58e00d86de80eb)) (q (w 0x25320bcc07f0fe5 0x6c0c280bb0c06 0x3c023869082f7 0x7841228590808f) (w 0x5fe00786ce82fb 0x174a01dc03b0fe5 0x122c35e873b0cda 0x1b2c248800f052a)))) (q (q (q (w 0x5f4192418183ca 0xb642ec85c70e8a 0xf8416688bd0c62 0xec15c875f0dbe) (w 0x5fc35f86e30922 0x1b9437080470c36 0x1cc2d580088077 0x1b840c281ab00a2)) (q (w 0x11c03a803b02fe 0xb7c0f1403b8dd2 0x93c0f281810c26 0x1b8c39d85d10e52) (w 0xae4372803b0b9a 0xb643a2407382fe 0x17642e386bf0d0a 0x12440f282cd0c62))) (q (q (w 0x3e406b40758572 0x694224812909c6 0x3060c2800f0182 0x14406080750dc9) (w 0x58c0bf80470356 0x1b842e6803b00e6 0x2ba01dc6610dd2 0x13ba028c343017e)) (q (w 0xec4b54073801e 0xa6c02887d88077 0x1460f2876b0c0e 0x264363800d1529) (w 0xa6c16f8011007a 0x79430987a9046e 0x1744303876b0e52 0x13da006c2b9064a))))) (q (q (q (q (w 0x46248873b0bb2 0x93c372403d8652 0x79401e800d00eb 0x124371817f0572) (w 0x11fc10b400d8cc2 0x17443b585e70b1a 0xc0c1f28b01117a 0x1d7c0da85f10dbe)) (q (w 0xae4007861b012e 0x2fc03c403d80e6 0x1dac2c6829b0dbe 0x17c41818b010ba2) (w 0xf40f28097036a 0x4640fc80730572 0x11c01d800f001a 0xf601d8371001b))) (q (q (w 0x6d42f8819d02ed 0x3401e8073012e 0x4c374803b008e 0x24a404f8224801b) (w 0x3601b800c8077 0x278201ec1bb0ccd 0x2d41d24073836e 0x11240968161076a)) (q (w 0x1bdc379849680f3 0x57c19f40998df2 0x3c03e8690813f 0x2d600686ae80fb) (w 0xc9c060c10f0fe5 0x2d4024804302fe 0x2d601b801300fa 0xa41ed82b111a5)))) (q (q (q (w 0x4aa014c39d08c6 0x1fcc08781b71382 0x3c36980290132 0x34359807d0df2) (w 0x1bf402486f70b9a 0x36404c4029816a 0x1f437e802901da 0x2d4369800d0d66)) (q (w 0xdc0098049001e 0x1d9c15f803c8053 0x10f40da82a300c6 0x3c37486e311c2) (w 0xa403e817f0d7e 0xa601b80130dca 0x116c20088210e59 0x18e1b88028807b))) (q (q (w 0x240358121013d 0x6140078127058e 0x3401486af008e 0x18c4b5400d8fe6) (w 0x22006c013001a 0x6140d481270242 0x2e430b814c801f 0x3603f800c8027)) (q (w 0xdb4006402985ae 0x18e276800c808f 0x3203ec21d0019 0x4fc00640998282) (w 0x2d6099800c813f 0x3206bc13d0019 0xbcc00640ed8616 0x46617a800c81f3))))))) (q (q (q (q (q (w 0x32090c2f10019 0xbdc0064127861e 0x4b613f800c8253 0x32099c30d0019) (w 0xb9c006413d8506 0x506175800c827f 0x320afc86d0019 0xa42d340d381a6)) (q (w 0x58e014854682c3 0x3206ec0dd0019 0x265c00640ef81de 0x5f649f800c82ef) (w 0x32088c1110019 0x44c006417f8e62 0x6062b1800c8227 0x320c1c9530019))) (q (q (w 0xa42b8411d823a 0x6360d7800c830f 0x3208fc11f0019 0x4d4006418f8cbe) (w 0x4be097800c826b 0x320cac6550019 0x21c006415382a6 0x6661b2800c810f)) (q (w 0x320cdc3a90019 0x1ef4006419d8672 0x216042800c833f 0x320d0c2750019) (w 0x155c0064027804e 0x436086800c8347 0x320d2c4d90019 0x1a6c00641a98f1e)))) (q (q (q (w 0x6be0e9800c835b 0x32010c0210019 0xa410a41b193b2 0x41e083800c8367) (w 0x32059c0b30019 0x124c006416782ce 0x70e0f9800c8377 0x320e3c1ed0019)) (q (w 0x5a400641cb88fa 0x5ae0b5800c82d3 0x320a7c14f0019 0x72400641cd8eb2) (w 0xa6014802c801b 0x49c0b584490991 0x10b40ae8008805b 0x3c19f415d873a))) (q (q (w 0xb60168176801f 0x29b20b5c77b15c9 0x2b6a0e4c43d07ce 0x2aa20e7c4390736) (w 0x69a0e9c5c7060a 0x90c0c440418082 0x4960e6812509a6 0x62040c0810641)) (q (w 0xd6408e41898572 0x14084411d8746 0x6bc14380b10152 0x3f2054c63f0352) (w 0x16a429d88290942 0x49409140ef81de 0x53409c800881fb 0x1b3c04486e8824b))))) (q (q (q (q (w 0x1b82044c6df0dc2 0x4943678139864e 0xe342db80890396 0x12c25980b9016e) (w 0x4fc09380fd00fa 0x2da044c04905f2 0x22421e804b0966 0x44c25685248113)) (q (w 0x2a40448121050e 0x2de54f82328113 0x1cea044c0890c7d 0x2dc39485d1060a) (w 0x1b9402480a90d9e 0x2e605486ce816f 0x12415c8a9f06b9 0x1e7c17c819481fb))) (q (q (w 0x12412780fd0e0a 0x45c22686e081fb 0x1b7c38e83050cce 0x3f44f4801d045e) (w 0x93c05b80890152 0x2de35780490172 0x1a7420281e50021 0x2e405b86970d16)) (q (w 0x4637280490152 0x440a380b10251 0x4631f80890152 0x31438e805b0149) (w 0x440548a9f0092 0x1a4435780490172 0x88c2b981b28023 0x4600886e480b7)))) (q (q (w 0x22613882b3052d 0x1e2008c0110c7d 0x1fc0084079824e 0x29606482768023) (w 0x8e410882870305 0x5bc2cd85b3153e 0x45402481af003a 0x504019409f813e)) (w 0x13543f384cb0ea6 0x2240528aaa8067 0x1b3c54f8aaf049e 0x44c0690dca)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118761685508243),(6,12953297041),(7,67706930272389691436318753),(8,1035927980457803891),(9,963881383213875315),(10,1974503),(11,130868618266211813188427790),(12,26296202859673312393682958),(13,1761313),(14,14429347855),(16,968374535870005312),(17,864776900563828769),(18,127008022519922),(19,136901480046743),(20,1072090532207275337998464704534),(21,1121530462801936498),(22,2072733),(23,1139547609486270578),(25,139104396001435),(26,648596970684858415),(27,231),(28,1581239),(29,9187564028380088311922),(30,136904298455185),(31,708186330525489717430808944659),(32,76472859990236465009459233),(33,9150666050926625734753),(34,5111736730572487595988783275958294),(35,16980492481),(36,46),(37,238),(38,139103724904562),(39,138548935024668),(40,1022603459960624828984276213807),(41,97024819964834275916177430),(42,136904366006386),(43,124259243548786),(44,9335169526510873395352),(45,59926873726986),(48,911161350079068965054987083833),(49,139104865312925),(54,139104395993202),(56,4888650045269840319408095535497248),(57,64684246689392452439253131),(58,131945757810735),(59,557137702330929875830688579631),(60,76472454017751105366335603),(61,7969961792936845852719),(62,1400971),(63,241),(64,215421214094086426219935694879),(65,1139547610359193714),(66,1499250),(67,14765670559),(68,29233489773224811356457478855939135738366369456143),(69,136904298733713),(70,61056435924611024069853206),(71,139103322169458),(72,4543735173391625697805835942592648),(73,8892402623947329503377),(74,14765670605),(75,15100797081),(76,1269899),(77,117658415620211),(78,118761685459091),(79,626467180234293213080439750687),(80,711654513233231905),(81,68629022082471458098062449039140118583),(83,118761685827734),(86,1139547605325471858),(87,118211594469526),(88,116010692010099),(89,968361341395034226),(90,1286299),(93,87971601793174),(94,9150598488137598763160),(96,1080987066542792839),(98,16980222106),(102,124259109388402),(104,87421443268750),(105,1802379),(106,1035946122064060530),(107,1302683),(110,13557194866),(112,309521583406471140555536924704),(115,824246703410593939),(118,12953559197),(119,75263380754803119115886707),(122,5030631862445970836595770831593519),(124,12617859226),(127,136349642858551),(128,139102315430088),(129,792357796324418850233786949664),(130,65289927304997658451706002),(131,139102650998899),(132,1035946125889290374),(133,9298167925029865488417),(134,53801368229771473083162638),(135,87421443252359),(136,1720459),(139,240186664156269352916145717279),(140,103366039781530),(141,15101239456),(142,1116996623383289970),(143,117657341878387),(144,12617924762),(145,1008911880251736097),(147,16980091037),(148,11946770586),(149,824246703410593945),(150,12282388594),(151,12953313437),(152,123158188507169),(153,16980123837),(154,87421443268753),(155,118761685377159),(156,614090803521236657890618892320),(157,1117019163707097185),(158,12013690994),(161,15100780697),(162,136904298733725),(164,37783396393906147640672288),(165,9187446939189165613191),(167,12282126450),(168,138549069242398),(169,11946680459),(170,13577920657409239253040),(171,1892567),(172,127006881923186),(173,15101075609),(174,76171477238713923444752498),(175,124808664072351),(176,26576126066),(177,26844561522),(178,1008911880251703329),(179,14765629597),(180,118208171483271),(181,824246153319137418),(182,716157013214765191),(184,1013427578063700083),(185,97021979058146242017361942),(186,1116998272919207993),(187,16979935389),(188,1835152),(189,6715330999843625779233),(190,100616455241875),(191,12617703571),(192,139104597409985),(195,126115634181390342),(196,299607786041963093164753674254),(198,1269894),(199,12282151026),(202,103366308216947),(204,12617777311),(205,100066229575795),(206,14765711507),(207,14094516383),(208,136901547188390),(209,819748601005752435),(210,16375767154),(212,139101174382746),(214,12282060914),(215,16980295873),(216,11946770591),(218,15100797085),(220,113643491678320666228826199),(221,100617327558790),(225,1008923972597448768),(226,963870386419859479),(227,16711606407),(228,76473708689112331105550451),(231,123709353574514),(232,15100747921),(233,1072131034506324852340569718815),(262,105563720744993),(263,391232575514785414669884710934),(296,139103322128538),(298,131954280636463),(307,34759827421229969580310534),(313,136355885326525),(317,96718677764131256539545629),(320,7822338327690444243089),(323,100067571810419),(338,19647258394225192691089440),(361,138548666589208),(362,1013416031379914897),(372,118761685704851),(374,124258908258418),(375,1139534415346737267),(381,4612122915974116999197),(386,136352328237113),(387,41210611604507597074156980532410581022),(403,614090803520912368480878452768),(411,127558852329586),(421,15101173914),(422,1040449172807925874),(423,128108541304966),(424,126458267099283),(435,16174915754),(437,34156139369243294849949728),(440,16980385825),(446,118208238706833),(451,139104597319885),(462,14430134386),(469,118207768879242),(473,1035951623783383154),(481,139103322185943),(484,10552501464049366851610),(486,1013428123927109746),(501,136903762043084),(513,15504007282),(518,124808731189362),(519,1008893188419813409),(520,131951059410991),(524,1139547610090487922),(527,127008157302898),(539,626472924513693461712236642456),(550,139103321661585),(561,118761685434482),(563,9150449851754554531870),(572,139104933027954),(573,15436898419),(578,130857387704518),(582,1134975280113451024),(586,8265006119717513207839),(591,16980386008),(605,134704335839346),(606,129755929460851),(609,4612194985114302218292),(614,138548934615101),(616,1008893188151312417),(638,299615645498780756036223762457),(640,118211057238130),(643,9298276030116244635762),(656,123709421101171),(663,123159664853081),(667,1974487),(684,123709622509722),(686,123709622001779),(700,224851335921670),(702,3449143),(703,123709554950301),(707,57128054056024804384047118),(708,3449113),(713,1121512317907263602),(714,3383583),(720,26911080492),(726,96718234826095207838384153),(727,594278925787250414191070871599),(729,3481903),(732,12987624773931600896032),(734,1499200),(748,3547457),(749,3252579),(753,224306009833544),(755,3383639),(764,3023201),(765,3285347),(773,139096073543773),(776,11437274089914821189654),(780,11474311710845455228953),(787,1080969473349263407),(791,1135043460707270770),(793,118761685311602),(794,134155586953330),(797,136904701657302),(799,2064499),(802,118207835979890),(803,1139547610426032242),(816,2072817),(824,139104932470898),(844,139104932790386),(852,96723215973969593341706272),(889,1117015867252736089),(903,8855401009271242760281),(909,4464580488031405129753),(910,34154552728566677006180377),(912,3449209),(915,119311441690777),(924,12282380438),(925,11806425149669892284448),(938,19647258394216945615552526),(942,3514721),(947,16980385952),(949,3383607),(951,2629943),(957,100615985488010),(964,15973753047),(975,19647258394225192422604814),(976,118208238706835),(981,19647110820264355939139598),(982,14508844000472858901004302),(983,138548934877277),(1004,13208332681418425950255),(1017,16107962512),(1038,123709622509772),(1039,136904298930380),(1048,12953551008),(1057,1013397337668722827),(1063,12986944727638752886809),(1068,26599578134303431016529942),(1092,12282175623),(1102,10551929453568162258970),(1121,15101296856),(1129,299615645461891771489036132384),(1146,968386083359547545),(1167,138554573168861),(1172,136903761952921),(1184,136904768684215),(1190,87971601793166),(1192,139104932790485),(1203,139104395927756),(1216,4612122915974116933661),(1246,968361341193699466),(1247,98416425255046),(1248,10671579270),(1261,116009148244110),(1262,12953264273),(1268,86871082655759),(1281,968383331963191431),(1314,1117015863091470423),(1328,1008925627905581208),(1330,1949855),(1333,6715326496793754263686),(1338,16980517040),(1341,13872496542763753201720),(1344,1841989291971141638),(1359,126456051392551),(1367,11806425149670160719904),(1394,87421510402190),(1399,123709823656095),(1409,14508844000472858901004305),(1418,14206428078128464511811598),(1424,100615582793866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573409 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b8c0f28255046d 0xcc04f8049014b 0x166c2d9847b0c7e 0x2240088115113a) (w 0x16542be85b30ba2 0x12444e85990b36 0x18fc019809f022a 0x292044c47b0022)) (q (w 0x740b7859b0b66 0x27c01980890dbe 0x4408a847b0092 0xdc35786910c7e) (w 0xda403e84bc8023 0x2260e886588067 0x2162031c06302ed 0x99c54085790196))) (q (q (w 0x10cc21783850bc6 0xca04fc3e10b72 0x42052c0d3123e 0xd3c4a040a98b7a) (w 0x9c4a880a70296 0x1b94083810d07d6 0xdc0548049003a 0x3e2013c63f0022)) (q (w 0x34c04c80330abe 0x222409c403380fa 0xd4401980090b7a 0xdc00880270092) (w 0x8040d040278c7e 0x127a053c2cb1282 0x18fc01380b78786 0x2ac16580ee804f)))) (q (q (q (w 0x71c004818d02fe 0x71c0dd87390022 0x150437580110066 0x55430581b88173) (w 0x17f4311863108ca 0x17e404f40c987c2 0x5c557806700c2 0x2c46980c90bb2)) (q (w 0x1b7c33f804307c2 0x93c37186e10dd2 0x1b3c03185490092 0xdc00886e50072) (w 0x2e31f80b9004e 0x44290881f014d 0x230a008c00b004e 0x124427e866705de))) (q (q (w 0x2a437186e90dbe 0x4401380370092 0x18fc372800b087a 0x1b4a005c07f0d22) (w 0x1e2008c0390276 0x48c24a8017816a 0x123400d8185035e 0x6c0e18193032e)) (q (w 0x2a013c5410016 0x9c375804386e2 0x3b441840278a82 0x1e6044867280c3) (w 0x10c091801702c9 0x5e005801b030a 0x42c169855d0afd 0x13c00581850a82))))) (q (q (q (q (w 0x6440c5831b002e 0x462013c00b004e 0x5c34f4043896a 0x54200bc0270a82) (w 0x6c0138017035e 0x4004400b8016 0x2c36f816907d6 0x2ec00f80348003)) (q (w 0x280c01a4017929a 0x12406d88f515ca 0x400b81dd0dbe 0x35c01680c50066) (w 0xa92000c00b0092 0xbe41088017953e 0x93c4df817f0362 0x161c09040278092))) (q (q (w 0x2a7c3cf402d8362 0x13e127819505f2 0x13c044c4b30095 0x93c01680b1033e) (w 0x1b3c0138ae500be 0xdc02480090dca 0x5a013c00b0336 0x5cc1904017849e)) (q (w 0x19bc35b870f056e 0x48417c80170df2 0x2fc3678211050e 0x140b6810f0346) (w 0xf040058049004e 0x2c06b80370002 0x12cc094404f8fe6 0x71c01980130376)))) (q (q (q (w 0xf04027804b01ae 0x2532000c00b0002 0x4e0358ae500e6 0xd400480e515c9) (w 0x13e005819b0092 0x1fca000c0010c7d 0x9ec32e406b82da 0x40c15b86750cde)) (q (w 0x6c4044819e80e7 0x47c00489bf0156 0x2ec4a6801f0036 0x35c000800b030a) (w 0x66c00440018016 0x1c8405140898016 0x17442e986e90d5e 0x27e1278a450d52))) (q (q (w 0x1c09a803501a1 0x74143802c800f 0x28e002800b0092 0x1b8436780c1013d) (w 0x12412780a30dbe 0x2c01380010d9e 0x9e00580d70dca 0x2407181ef02f9)) (q (w 0x4400580210136 0xb2008c0270002 0x18fc00e80330376 0x5aa00ec00b0092) (w 0x26c0dd802d00be 0x1d40058049003a 0x4600880270092 0x2c00880e900d5)))))) (q (q (q (q (q (w 0x4600580d7004e 0x1bcc043842b0b5d 0x47c00480070156 0x7c00d80010092) (w 0x61406b80bb129a 0x3a000c00b0022 0x40c280e70256 0x6008800b01ae)) (q (w 0x1e54f86110ccd 0x1e82000c07f0001 0x224005804f037a 0x6bc31f400f8072) (w 0x3e000800f0002 0x18fc01c82870351 0x600780050002 0x6f4007c06f1299))) (q (q (w 0x2c06b80008023 0x67406980088003 0x13c0df87a0803b 0x7e000800b0112) (w 0xba403f80a50011 0x207400e843d003e 0x2ea00ec0010696 0x2ac00fc035037e)) (q (w 0x94431f402193b6 0x402480890042 0x86005801d0136 0x843bd801f15c9) (w 0x2c024801d0136 0x1cc357401d8002 0x861f88136803f 0xf541cb81c90c7d)))) (q (q (q (w 0x68c501834b103a 0x3ac5728021000a 0x8600e80010016 0x942007c1bf001d) (w 0x14010802782e2 0x8631f8001003a 0x4024855900f5 0x18fa016c00b15ca)) (q (w 0x14001802d004e 0x7401080e9001e 0x2c06b800b0002 0x44420681288003) (w 0x10640d2800900fa 0x10da002c00108f2 0x1eac3aa82b105f2 0x1a4423c89e90c4e))) (q (q (w 0x2e000804902ca 0x1405680990011 0xf6c2d740058002 0x11e42b2842b0d32) (w 0x24200ec0010092 0x19c40188a6100ba 0x2c00e81270d32 0x191c04181c50d9e)) (q (w 0xe00280030002 0x20c0e380f3031d 0x160008037029e 0x1a640018a6112cd) (w 0x400286470106 0xc1c3881e8007 0xe00084790d32 0x26fc02b811d0085))))) (q (q (q (q (w 0x1404322811101e2 0x160018001073a 0x191435780bf000d 0x17443b580490002) (w 0x1401286cf0e76 0x59400181750092 0x422002c0010dca 0x40ab8a6b073a)) (q (w 0x1443714005800a 0x1abc0b085db08ee 0x17440008049073a 0x1401286cf0e76) (w 0x5d42a480010dca 0x1602481650006 0xf1c2f681d30d5d 0xd3424281e10686))) (q (q (w 0x426d84030d22 0xc9c07a400b8dbe 0x1ba200ec1650d9e 0xf1c2f3862b0a6a) (w 0xcdc0ac848f0686 0x1bcc00e800b03e2 0x12400286df038a 0x198400181750002)) (q (w 0x2e000804c800b 0x1200eca9f0e39 0x1c3574021816e 0x1b9439d85d10ed6) (w 0x832012c1750d9e 0x16401240278082 0x2c01081c5004e 0xe0018049000a)))) (q (q (q (w 0xc002c0010109 0xfc17d81868007 0x199c29786eb0792 0x1a437085950b12) (w 0x1eac2e885d300ce 0x1b940e2824f0e76 0x199c15b86ae8043 0xc02486cf0042)) (q (w 0x1fc0b281570d22 0x4201863a8007 0x1ba4029873a8043 0x12436786e50d5e) (w 0x107c23940258002 0x614106843f02ce 0x5401240278002 0xc0108175004e))) (q (q (w 0x1aba001c157038a 0x1b3c3488667003a 0x1fc37280490006 0x71c0044003800a) (w 0x1600081ad029e 0x54c000877b031d 0x26f200ec12d0006 0xe7405986450222)) (q (w 0x4001802181ae 0x6ac0b985ac804f 0x1abc29786e5018e 0x12406b86e10cce) (w 0xc01386df0d9e 0x1c024402780fe 0xc60638666805b 0x1dac3578049000e))))))) (q (q (q (q (q (q (w 0x1b7c34c801f0ba2 0x6d40108023103e 0x12406b803d0696 0x1fc01380370d9e) (w 0xb2003c0030002 0x189c01886a90ede 0x69200fc0490d9e 0x1d9c00480238a56)) (q (w 0x7c0df8843001e 0x8436f80d7039e 0x9c00380370002 0x3dc05d401f8006) (w 0x7a007c1bf001e 0x8c0bd401f80fe 0x406b8767039e 0x9c001801f030a))) (q (q (w 0x400e86af000e 0x1a54038869c8007 0x4cc41840078996 0x6042518634803b) (w 0x1ba200fc1af008e 0x8e028862b14f6 0x8c15882630661 0x75c371801f0a22)) (q (w 0x58c2fd8477003a 0x15240248063073a 0x20c03f86e50266 0x402384db035e) (w 0xc01c86af0006 0xc04781ae803b 0x15a00ec01d0002 0x4145358501095e)))) (q (q (q (w 0xc01c84630c66 0x1b8200fc001073a 0xa42fe802388ca 0x199c02480010186) (w 0xfac04a842b0d22 0xe74371801f07b6 0x1abc000804b006e 0x1ba2013c0030072)) (q (w 0xa430784810922 0x1240f280010186 0x1b8c0ae84750cce 0x7401c839d0222) (w 0xc03f86e5006e 0x1abc34880270002 0x1eba013c0030072 0xe2c427864f001a))) (q (q (w 0x1b8c37080290bfa 0x1b7c00080490dca 0x1a4435786670006 0x9c0e2801d00fe) (w 0x7601b80030072 0x1e241d983ef003d 0x7e00e80370002 0x91420882b105a9)) (q (w 0x27a2013c7ad0032 0xe454f80270116 0x71436f801d0092 0x1fc01b8039003e) (w 0xe435786910006 0x135404940278006 0x12444f486e503aa 0x1ba407f871b0032))))) (q (q (q (q (w 0x740248a9f0dc6 0xe400f80270dbe 0x1a4433380370006 0x7600180390d5e) (w 0x21a00fc0010042 0xac22a81b10976 0x12bc1b184b300aa 0x2400887f2804f)) (q (w 0x67c06e859302a6 0x7409780d7004e 0x6bc000807f0096 0x4600f80030072) (w 0xa72013c0010041 0x141c136838d0c32 0xae06380cd0c5e 0x35c01584af14c9))) (q (q (w 0x12437181e50002 0x7406b80c7011a 0xc36f81af006e 0x199c008801f0de6) (w 0x35c03b40118dc2 0x402480210116 0x694007401f8006 0x2bbc0cc807704e6)) (q (w 0x70401c804901ae 0x7c01380030002 0xe4357801d0022 0x34268400f8006) (w 0x36001800f081e 0x3c04581450141 0xa02008c003001a 0x28400d8011017a)))) (q (q (q (w 0x34007818500c2 0x3c0c2811b0006 0x57c176400d801a 0x5ec05d813d0156) (w 0x3c006818501ae 0xe00080030072 0x401780010d31 0x4441d5400d8006)) (q (w 0xc1fc839d08c6 0x2a7c08b400f8002 0x19fc4c086ea8023 0xdaa00dc6cf049e) (w 0x123c37584cd0986 0x4415882b30a7e 0x6c12783df07ba 0x1b8437286910d9e))) (q (q (w 0x33c348401d8092 0xf6c00d86e4803f 0x1b7c02486e1003a 0x1abc01b800d001e) (w 0x154402d80168037 0xa4033862309d2 0x2a7c37186eb0f5a 0xac4159853f091e)) (q (w 0x124367824f0022 0xdc36f800d0002 0x7c00786e10d22 0x59a006c00f0dbe) (w 0x343724017888e 0xc00d80171252 0x444004400d8d5e 0x1403f800c802f)))))) (q (q (q (q (q (w 0xc1d58462800b 0x36000839d0222 0x1f64306875d0045 0x11d406f80af0686) (w 0x404215815d0012 0x1c9c1fb8363012a 0x444371800d07b6 0xc000839d01aa)) (q (w 0x3601b8049000a 0x1b3c12783050021 0x1a4436f80490dc2 0x1401b800d0dca) (w 0x1534375400d8d5e 0x914318853314ea 0x44040802907c2 0xc1454f86e30dd2))) (q (q (w 0x33c00080490d9e 0x1400685370dbe 0xc1a008c6e1006e 0xf8434f814901c2) (w 0x119c34a869d000e 0x1b7c26a80110d1e 0x1abc002800d0a6e 0x6b40a78b20800b)) (q (w 0x160018001000a 0x17443b58a9f0535 0x1e37482b90e76 0x7440248627041d) (w 0xea006c0050006 0x2c54158821106ce 0x79400689e90032 0x402480cf0dc6)))) (q (q (q (w 0x1400181d1006e 0x3600786df0d5e 0x9240b182b50b41 0x7940328b030032) (w 0x1b6c36a864d019e 0x3e00080490d5a 0x1b92008c00100d9 0x1abc0678049000e)) (q (w 0x1b7c005800f0022 0x42a4844d011e 0x1e00680050006 0x3406783050049) (w 0x55c36f80150d5e 0xe7404e80168017 0xc00083cd07e6 0x1eb41268078801f))) (q (q (w 0x27a402281e50312 0x3ec067814303a2 0x1b7c35780490006 0x1c00586cf001e) (w 0x214348800d000a 0x1e09880058002 0x83400381430005 0x4c0044005800a)) (q (w 0x6dc1be40079382 0x4d40038003000a 0x1fcc0028003021e 0x25c001400780fe) (w 0x63a003c005000e 0x4002800701b2 0xc4ee80018006 0x56c001400582f2))))) (w 0x1000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h40 h59 h61 h84 h90 h95 h103 h109 h117 h123 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2573409 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u84 (R u82 Z1000 82) 84),Z2266,Z3769⟩,⟨Z374,Z1277,(R (R Z2616 u55 55) u59 59),Z3952⟩,⟨Z595,Z1504,Z2946,Z4154⟩,⟨(R Z775 u95 95),(R u40 Z2025 40),Z3337,(R Z775 u95 95)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1081 18),(R u109 Z2324 109),Z3831⟩,⟨(R u65 Z434 65),Z1370,(R u84 Z2693 84),Z4017⟩,⟨(R Z643 u45 45),(R (R Z1629 u31 31) u64 64),Z2997,(R Z643 u45 45)⟩,⟨Z791,Z2106,Z3488,Z791⟩⟩,⟨⟨(R u65 Z221 65),(R Z1180 u95 95),(R u109 Z2361 109),Z3895⟩,⟨Z513,(R Z1418 u20 20),Z2753,Z4054⟩,⟨(R u109 Z664 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u61 Z3125 61) 63),(R u109 Z664 109)⟩,⟨Z813,Z2170,Z3575,Z813⟩⟩,⟨⟨Z302,Z1218,(R u127 Z2427 127),Z3923⟩,⟨Z548,(R u61 Z1466 61),Z2859,(R (R Z4105 u39 39) u103 103)⟩,⟨Z720,(R Z1850 u104 104),(R (R Z3224 u125 125) u128 128),Z720⟩,⟨Z917,Z2229,Z3639,Z917⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u84 (R u82 Z1010 82) 84),Z2271,Z3787⟩,⟨(R Z401 u104 104),(R (R Z1286 u81 81) u90 90),Z2643,Z3960⟩,⟨Z612,Z1516,(R (R Z2959 u123 123) u125 125),Z4162⟩,⟨Z779,(R u40 Z2030 40),Z3434,Z779⟩⟩,⟨⟨(R u65 Z130 65),Z1129,(R (R u109 Z2328 109) u125 125),Z3854⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R u117 Z2732 117),Z4030⟩,⟨(R u109 Z648 109),Z1644,(R (R Z3016 u90 90) u114 114),(R u109 Z648 109)⟩,⟨Z795,(R u34 Z2134 34),Z3495,Z795⟩⟩,⟨⟨(R u65 Z232 65),Z1185,(R u109 Z2365 109),Z3901⟩,⟨Z524,(R u84 Z1428 84),(R (R Z2778 u50 50) u53 53),Z4062⟩,⟨Z679,Z1792,Z3177,Z679⟩,⟨Z817,(R (R Z2196 u47 47) u59 59),Z3582,Z817⟩⟩,⟨⟨Z317,Z1228,Z2474,Z3929⟩,⟨Z555,Z1479,(R (R Z2881 u55 55) u64 64),(R (R Z4112 u39 39) u103 103)⟩,⟨Z726,(R u117 (R u109 Z1898 109) 117),(R u127 Z3260 127),Z726⟩,⟨(R u84 Z949 84),Z2250,Z3719,(R u84 Z949 84)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1023,(R u109 Z2306 109),Z3800⟩,⟨(R Z405 u104 104),(R u18 Z1299 18),Z2652,(R (R Z3969 u39 39) u103 103)⟩,⟨Z616,Z1542,Z2965,Z4166⟩,⟨Z783,Z2068,Z3449,Z783⟩⟩,⟨⟨(R u84 Z173 84),(R Z1150 u31 31),Z2343,Z3864⟩,⟨(R u65 Z452 65),Z1394,(R u117 Z2739 117),Z4039⟩,⟨(R u109 Z653 109),(R (R Z1654 u95 95) u128 128),(R (R Z3093 u59 59) u64 64),(R u109 Z653 109)⟩,⟨Z805,(R u98 Z2148 98),Z3539,Z805⟩⟩,⟨⟨(R u65 Z239 65),Z1192,Z2371,Z3909⟩,⟨Z539,(R u84 Z1438 84),Z2793,Z4068⟩,⟨Z701,(R (R Z1798 u97 97) u103 103),(R u61 Z3186 61),Z701⟩,⟨Z821,(R Z2217 u123 123),Z3614,Z821⟩⟩,⟨⟨Z332,Z1239,(R (R Z2486 u104 104) u128 128),Z3937⟩,⟨Z559,(R (R Z1496 u95 95) u125 125),(R (R Z2910 u104 104) u128 128),Z4121⟩,⟨(R (R Z749 u31 31) u47 47),(R u40 (R u34 Z1918 34) 40),Z3321,(R (R Z749 u31 31) u47 47)⟩,⟨(R u84 Z953 84),Z2255,Z3756,(R u84 Z953 84)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u117 Z1064 117),(R u109 Z2313 109),Z3826⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R u84 Z2682 84),Z3977⟩,⟨Z620,(R (R Z1552 u86 86) u90 90),(R Z2989 u50 50),Z620⟩,⟨Z787,Z2093,Z3463,Z787⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1155 u31 31) u55 55),(R u109 Z2356 109),Z3870⟩,⟨(R (R Z509 u66 66) u90 90),Z1401,(R (R u117 Z2748 117) u125 125),Z4048⟩,⟨Z658,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3118 u123 123) u128 128),Z658⟩,⟨Z809,(R u98 Z2157 98),Z3559,Z809⟩⟩,⟨⟨Z288,(R u84 Z1214 84),(R u127 Z2414 127),Z3916⟩,⟨Z544,(R u61 Z1454 61),(R u127 Z2841 127),Z4076⟩,⟨Z713,(R u40 (R u34 Z1812 34) 40),Z3220,Z713⟩,⟨Z826,(R Z2222 u123 123),Z3619,Z826⟩⟩,⟨⟨(R Z348 u103 103),(R Z1259 u17 17),(R u117 Z2525 117),Z3944⟩,⟨Z564,Z1500,(R u61 Z2918 61),Z4137⟩,⟨(R Z771 u95 95),(R u98 Z1948 98),Z3327,(R Z771 u95 95)⟩,⟨Z963,Z2259,Z3762,Z963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 (R u82 Z1007 82) 84),Z2267,Z3771⟩,⟨Z384,Z1280,(R (R Z2620 u55 55) u59 59),Z3955⟩,⟨Z596,Z1510,Z2947,Z4155⟩,⟨(R Z776 u95 95),(R u40 Z2026 40),Z3339,(R Z776 u95 95)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1083 18),(R (R u109 Z2325 109) u125 125),Z3832⟩,⟨(R u65 Z437 65),Z1381,(R u117 Z2727 117),Z4019⟩,⟨Z645,(R (R Z1630 u31 31) u64 64),Z3003,Z645⟩,⟨Z792,(R u109 Z2109 109),Z3489,Z792⟩⟩,⟨⟨(R u65 Z225 65),(R Z1181 u95 95),(R u109 Z2362 109),Z3896⟩,⟨Z518,(R u84 Z1425 84),Z2767,Z4056⟩,⟨Z665,Z1746,(R u63 (R u61 Z3128 61) 63),Z665⟩,⟨Z814,(R (R Z2191 u47 47) u59 59),Z3577,Z814⟩⟩,⟨⟨Z305,(R u84 Z1225 84),Z2435,Z3924⟩,⟨Z550,(R u61 Z1467 61),Z2872,(R (R Z4108 u39 39) u103 103)⟩,⟨Z721,(R u117 (R u109 Z1886 109) 117),(R (R Z3225 u125 125) u128 128),Z721⟩,⟨Z934,Z2230,Z3641,Z934⟩⟩⟩,⟨⟨⟨Z88,(R u84 (R u82 Z1011 82) 84),Z2273,Z3789⟩,⟨(R Z402 u104 104),(R u18 Z1290 18),(R Z2645 u123 123),Z3964⟩,⟨Z613,Z1529,(R (R Z2960 u123 123) u125 125),Z4163⟩,⟨Z780,(R u40 Z2031 40),Z3437,Z780⟩⟩,⟨⟨Z139,Z1130,Z2329,Z3858⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R u117 Z2733 117),Z4034⟩,⟨Z650,Z1646,(R (R Z3017 u90 90) u114 114),Z650⟩,⟨Z796,(R u34 Z2135 34),Z3496,Z796⟩⟩,⟨⟨(R u65 Z233 65),Z1186,Z2367,Z3902⟩,⟨Z525,(R u84 Z1429 84),(R u117 Z2781 117),Z4063⟩,⟨Z681,(R (R Z1793 u97 97) u103 103),(R u61 Z3183 61),Z681⟩,⟨Z818,Z2197,Z3589,Z818⟩⟩,⟨⟨Z328,(R Z1232 u86 86),(R (R Z2482 u104 104) u128 128),Z3931⟩,⟨Z556,Z1481,(R (R Z2906 u104 104) u128 128),(R (R Z4113 u39 39) u103 103)⟩,⟨Z735,Z1905,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z735⟩,⟨(R u84 Z950 84),Z2252,Z3722,(R u84 Z950 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1025,(R u109 Z2307 109),Z3813⟩,⟨(R u1 Z411 1),(R u18 Z1303 18),(R (R Z2673 u20 20) u50 50),Z3970⟩,⟨Z617,(R (R Z1547 u86 86) u90 90),Z2966,Z4167⟩,⟨Z784,Z2080,Z3452,Z784⟩⟩,⟨⟨Z174,(R (R Z1151 u31 31) u55 55),Z2344,Z3866⟩,⟨Z455,Z1395,(R u117 Z2742 117),Z4041⟩,⟨(R u109 Z654 109),(R (R Z1655 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),(R u109 Z654 109)⟩,⟨Z806,(R u98 Z2151 98),Z3540,Z806⟩⟩,⟨⟨Z275,Z1197,Z2375,Z3912⟩,⟨Z541,Z1439,(R (R Z2805 u86 86) u114 114),Z4070⟩,⟨Z704,Z1799,(R u61 Z3187 61),Z704⟩,⟨Z822,(R Z2219 u123 123),Z3616,Z822⟩⟩,⟨⟨Z334,Z1247,(R (R Z2487 u104 104) u128 128),Z3938⟩,⟨Z560,(R (R Z1497 u95 95) u125 125),(R (R Z2911 u104 104) u128 128),Z4122⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1936 98),Z3323,(R (R Z750 u31 31) u47 47)⟩,⟨Z960,Z2256,Z3758,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u117 Z1065 117),(R u109 Z2315 109),Z3828⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),Z2690,Z3978⟩,⟨Z621,Z1606,(R Z2990 u50 50),Z621⟩,⟨Z788,(R u109 Z2096 109),Z3464,Z788⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),(R u109 Z2357 109),Z3874⟩,⟨(R (R Z510 u66 66) u90 90),Z1404,(R (R u117 Z2750 117) u125 125),Z4049⟩,⟨(R u109 Z659 109),(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),(R u109 Z659 109)⟩,⟨Z810,(R u98 Z2158 98),Z3560,Z810⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1215 84),(R u127 Z2418 127),Z3917⟩,⟨Z545,(R u61 Z1456 61),(R u127 (R u117 Z2843 117) 127),Z4077⟩,⟨Z716,(R u98 Z1827 98),Z3221,Z716⟩,⟨Z827,Z2223,Z3620,Z827⟩⟩,⟨⟨(R Z349 u103 103),(R Z1260 u17 17),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3945⟩,⟨Z565,Z1501,(R u61 Z2919 61),Z4138⟩,⟨Z772,(R u98 Z1949 98),Z3328,Z772⟩,⟨(R u84 (R u82 Z997 82) 84),Z2261,Z3763,(R u84 (R u82 Z997 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 (R u82 Z1008 82) 84),Z2268,Z3774⟩,⟨Z393,(R (R Z1282 u81 81) u90 90),(R Z2641 u123 123),Z3957⟩,⟨Z598,Z1512,Z2948,Z4156⟩,⟨Z777,(R u40 Z2028 40),Z3352,Z777⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),(R (R u109 Z2326 109) u125 125),Z3848⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),(R u117 Z2729 117),(R (R Z4022 u39 39) u103 103)⟩,⟨Z646,(R (R Z1631 u31 31) u64 64),(R (R Z3013 u90 90) u114 114),Z646⟩,⟨Z793,(R Z2114 u97 97),Z3491,Z793⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R u109 Z2363 109),Z3897⟩,⟨Z519,Z1426,Z2768,Z4059⟩,⟨Z671,Z1780,(R u63 (R u61 Z3137 61) 63),Z671⟩,⟨Z815,(R (R Z2193 u47 47) u59 59),Z3578,Z815⟩⟩,⟨⟨Z308,(R u84 Z1226 84),(R (R Z2458 u47 47) u64 64),Z3925⟩,⟨Z551,(R Z1468 u31 31),(R u40 Z2875 40),(R (R Z4110 u39 39) u103 103)⟩,⟨Z722,(R u109 Z1887 109),(R (R Z3226 u125 125) u128 128),Z722⟩,⟨Z935,Z2233,Z3706,Z935⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u84 (R u82 Z1012 82) 84),Z2275,Z3791⟩,⟨(R Z403 u104 104),(R u18 Z1296 18),(R Z2646 u123 123),Z3965⟩,⟨Z614,Z1530,(R (R Z2961 u123 123) u125 125),Z4164⟩,⟨Z781,Z2064,Z3439,Z781⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1135,Z2341,Z3860⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R u117 Z2736 117),Z4035⟩,⟨(R u109 Z651 109),Z1649,Z3071,(R u109 Z651 109)⟩,⟨Z797,(R u34 Z2137 34),Z3517,Z797⟩⟩,⟨⟨(R u65 Z237 65),Z1190,Z2369,Z3903⟩,⟨Z530,Z1430,(R u117 Z2782 117),Z4064⟩,⟨Z695,(R (R Z1794 u97 97) u103 103),(R u61 Z3184 61),Z695⟩,⟨Z819,Z2200,Z3591,Z819⟩⟩,⟨⟨Z329,Z1235,(R Z2484 u128 128),Z3934⟩,⟨Z557,Z1490,(R Z2907 u128 128),Z4115⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 (R u34 Z1916 34) 40),Z3317,(R (R Z747 u31 31) u47 47)⟩,⟨(R u84 Z951 84),Z2253,Z3724,(R u84 Z951 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1048 u17 17) u53 53),(R u109 Z2309 109),Z3816⟩,⟨(R u1 Z414 1),Z1341,Z2678,Z3972⟩,⟨Z618,(R (R Z1548 u86 86) u90 90),Z2977,Z618⟩,⟨Z785,(R (R Z2089 u33 33) u45 45),Z3460,Z785⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1153 u31 31) u55 55),Z2345,Z3868⟩,⟨Z486,Z1398,(R u117 Z2745 117),Z4044⟩,⟨Z656,(R (R Z1656 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),Z656⟩,⟨Z807,(R u98 Z2152 98),Z3542,Z807⟩⟩,⟨⟨Z277,Z1202,Z2381,Z3914⟩,⟨Z542,(R u84 Z1440 84),(R u127 (R u117 Z2834 117) 127),Z4073⟩,⟨Z705,(R u40 (R u34 Z1800 34) 40),Z3196,Z705⟩,⟨Z823,(R Z2220 u123 123),Z3617,Z823⟩⟩,⟨⟨Z340,Z1248,Z2488,Z3939⟩,⟨Z561,(R Z1498 u125 125),Z2912,Z4123⟩,⟨Z754,(R u98 Z1937 98),Z3324,Z754⟩,⟨Z961,Z2257,Z3759,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u117 Z1069 117),(R u109 Z2317 109),Z3829⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R u84 Z2691 84),Z3979⟩,⟨Z630,Z1617,Z2992,Z630⟩,⟨Z789,(R u109 Z2102 109),Z3465,Z789⟩⟩,⟨⟨(R u1 Z206 1),(R Z1177 u95 95),(R u109 Z2358 109),Z3875⟩,⟨(R (R Z511 u66 66) u90 90),Z1407,(R (R u117 Z2751 117) u125 125),Z4050⟩,⟨(R u109 Z660 109),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),(R u109 Z660 109)⟩,⟨Z811,(R u98 Z2160 98),Z3561,Z811⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1216,(R u127 (R u109 Z2420 109) 127),Z3918⟩,⟨Z546,(R u61 Z1457 61),(R u127 (R u117 Z2847 117) 127),Z4078⟩,⟨Z718,(R u98 Z1828 98),Z3222,Z718⟩,⟨Z829,Z2224,Z3632,Z829⟩⟩,⟨⟨(R Z350 u103 103),Z1273,Z2594,Z3946⟩,⟨Z588,Z1502,Z2922,Z4139⟩,⟨(R Z773 u95 95),(R u98 Z1950 98),Z3333,(R Z773 u95 95)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2262,Z3764,(R u84 (R u82 Z998 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u84 (R u82 Z1009 82) 84),Z2269,Z3784⟩,⟨Z400,(R (R Z1285 u81 81) u90 90),(R Z2642 u123 123),Z3959⟩,⟨Z604,Z1514,Z2958,Z4157⟩,⟨Z778,(R u40 Z2029 40),Z3397,Z778⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1094 18),(R (R u109 Z2327 109) u125 125),Z3849⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),(R u117 Z2730 117),Z4025⟩,⟨Z647,Z1643,(R (R Z3015 u90 90) u114 114),Z647⟩,⟨Z794,(R u34 Z2122 34),Z3493,Z794⟩⟩,⟨⟨(R u65 Z231 65),Z1184,(R u109 Z2364 109),Z3900⟩,⟨Z522,Z1427,(R (R Z2776 u50 50) u53 53),Z4061⟩,⟨Z677,Z1781,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z677⟩,⟨Z816,(R (R Z2195 u47 47) u59 59),Z3579,Z816⟩⟩,⟨⟨Z314,(R u84 Z1227 84),Z2468,(R (R Z3928 u39 39) u103 103)⟩,⟨Z554,Z1478,(R u40 Z2878 40),(R (R Z4111 u39 39) u103 103)⟩,⟨Z724,(R u117 Z1888 117),(R (R Z3227 u125 125) u128 128),Z724⟩,⟨(R u84 Z948 84),Z2242,Z3716,(R u84 Z948 84)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u84 Z1021 84),(R u109 Z2303 109),Z3792⟩,⟨(R Z404 u104 104),(R u18 Z1297 18),Z2647,Z3966⟩,⟨Z615,Z1536,(R (R Z2964 u123 123) u125 125),Z4165⟩,⟨Z782,Z2067,Z3445,Z782⟩⟩,⟨⟨Z172,Z1141,Z2342,Z3861⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),(R u117 Z2738 117),(R (R Z4038 u39 39) u103 103)⟩,⟨Z652,(R Z1653 u95 95),(R (R Z3092 u59 59) u64 64),Z652⟩,⟨Z804,(R u98 Z2145 98),Z3536,Z804⟩⟩,⟨⟨(R u65 Z238 65),Z1191,Z2370,(R (R Z3906 u39 39) u103 103)⟩,⟨Z531,(R u84 Z1437 84),(R u117 Z2787 117),(R (R Z4067 u39 39) u103 103)⟩,⟨Z700,(R (R Z1795 u97 97) u103 103),(R u61 Z3185 61),Z700⟩,⟨Z820,Z2203,Z3613,Z820⟩⟩,⟨⟨Z331,Z1236,(R (R Z2485 u104 104) u128 128),Z3936⟩,⟨Z558,(R (R Z1495 u95 95) u125 125),(R (R Z2909 u104 104) u128 128),Z4120⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1917 34) 40),Z3319,(R (R Z748 u31 31) u47 47)⟩,⟨(R u84 Z952 84),Z2254,Z3745,(R u84 Z952 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1063,(R u109 Z2311 109),Z3823⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R u84 Z2680 84),Z3975⟩,⟨Z619,(R (R Z1551 u86 86) u90 90),Z2978,Z619⟩,⟨Z786,(R u109 Z2091 109),Z3462,Z786⟩⟩,⟨⟨Z185,(R (R Z1154 u31 31) u55 55),(R Z2354 u45 45),Z3869⟩,⟨Z498,Z1400,(R (R u117 Z2747 117) u125 125),Z4046⟩,⟨(R u109 Z657 109),(R (R Z1657 u95 95) u128 128),Z3117,(R u109 Z657 109)⟩,⟨Z808,(R u98 Z2154 98),Z3543,Z808⟩⟩,⟨⟨Z282,(R u84 Z1213 84),(R u127 (R u109 Z2411 109) 127),Z3915⟩,⟨Z543,Z1447,(R u127 Z2837 127),Z4075⟩,⟨Z709,(R u34 Z1802 34),(R Z3203 u64 64),Z709⟩,⟨Z825,(R Z2221 u123 123),Z3618,Z825⟩⟩,⟨⟨Z343,Z1251,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3940⟩,⟨Z562,(R (R Z1499 u95 95) u125 125),(R u61 Z2917 61),Z4135⟩,⟨Z757,(R u98 Z1938 98),Z3325,Z757⟩,⟨Z962,Z2258,Z3760,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1070 u81 81) u86 86),(R (R u109 Z2323 109) u125 125),Z3830⟩,⟨(R u1 Z424 1),Z1369,(R u84 Z2692 84),Z3980⟩,⟨Z632,(R (R Z1628 u31 31) u64 64),Z2994,Z632⟩,⟨Z790,(R u109 Z2103 109),Z3467,Z790⟩⟩,⟨⟨(R u1 Z211 1),(R Z1179 u95 95),(R u109 Z2359 109),Z3881⟩,⟨Z512,Z1413,(R (R u117 Z2752 117) u125 125),(R (R Z4053 u39 39) u103 103)⟩,⟨(R u109 Z663 109),(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),(R u109 Z663 109)⟩,⟨Z812,(R u98 Z2161 98),Z3572,Z812⟩⟩,⟨⟨Z300,Z1217,(R u127 (R u109 Z2424 109) 127),Z3919⟩,⟨Z547,(R u61 Z1465 61),(R u127 Z2850 127),(R (R Z4103 u39 39) u103 103)⟩,⟨Z719,(R u98 Z1839 98),Z3223,Z719⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2228,Z3635,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩⟩,⟨⟨(R Z352 u103 103),Z1274,Z2604,(R (R Z3949 u39 39) u103 103)⟩,⟨Z590,Z1503,(R u61 Z2931 61),Z4140⟩,⟨(R Z774 u95 95),(R Z1955 u104 104),Z3335,(R Z774 u95 95)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2265,Z3765,(R u84 (R u82 Z999 82) 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
