import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1414162721943142426) (lf 127558852821190) (lf 3187075)) (node (lf 10403111059) (lf 98531217821732469624815622) (lf 132506990543024) (lf 15704899690)) (node (lf 1368227) (lf 7583965257) (lf 8658067569) (lf 1368227)) (node (lf 62126769446957) (lf 51133398278171) (lf 3162443) (lf 62126769446957))) (node (node (lf 11208417415) (lf 68723839311917) (lf 132506789404841) (lf 10604445720)) (node (lf 118207768879251) (lf 14027399367) (lf 2007157) (lf 133053792796736)) (node (lf 127005875314855) (lf 63227757748243) (lf 3449251) (lf 127005875314855)) (node (lf 133602945179827) (lf 8389369947) (lf 3359067) (lf 133602945179827))) (node (node (lf 13624270987) (lf 1532087) (lf 129758144512170) (lf 12886196288)) (node (lf 87421711769747) (lf 99740291233316286277107722) (lf 139104933028053) (lf 87421711769747)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3260711) (lf 12416589993)) (node (lf 1499191) (lf 778319) (lf 3424615) (lf 1499191))) (node (node (lf 113810124955783) (lf 581699) (lf 131957302050988) (lf 12483584058)) (node (lf 10671546511) (lf 12322848423588720623630) (lf 68727329235005) (lf 10671546511)) (node (lf 7315234859) (lf 1540282755446259734) (lf 3375425) (lf 7315234859)) (node (lf 35737953443865) (lf 128658297348258) (lf 3506545) (lf 35737953443865)))) (node (node (node (lf 1335435) (lf 12550824091) (lf 1908841) (lf 3416479)) (node (lf 14161240211) (lf 127008023060679) (lf 64329148555347) (lf 16912859260)) (node (lf 434217) (lf 132505178595529) (lf 1056889) (lf 434217)) (node (lf 11216124826914660876304) (lf 12765570287405265141786) (lf 3457359) (lf 11216124826914660876304))) (node (node (lf 84122371432583) (lf 139100906021037) (lf 136905372803241) (lf 136349643374616)) (node (lf 118209782145171) (lf 1712329) (lf 68727329415221) (lf 15704342629)) (node (lf 6715398561535624495238) (lf 102158438020455122562727954) (lf 3383707) (lf 6715398561535624495238)) (node (lf 1482805) (lf 8389369933) (lf 3539291) (lf 1482805))) (node (node (lf 86321394720907) (lf 1499295) (lf 1941613) (lf 14631026778)) (node (lf 120407194820755) (lf 129207314768011) (lf 1117027414004367540) (lf 120407194820755)) (node (lf 58827831877675) (lf 7852433491) (lf 3326257) (lf 58827831877675)) (node (lf 1396146674501828630) (lf 6241787937) (lf 3309929) (lf 1396146674501828630))) (node (node (lf 1187857) (lf 630857) (lf 62129722695761) (lf 16241680498)) (node (lf 2214830105) (lf 113813078204559) (lf 14020102025498287898684) (lf 2214830105)) (node (lf 11879686315) (lf 118211594469526) (lf 3522881) (lf 11879686315)) (node (lf 136901614297257) (lf 860261) (lf 3506547) (lf 136901614297257)))) (node (node (node (lf 1543626759) (lf 35738222026797) (lf 66527500754985) (lf 3408255)) (node (lf 117108525670547) (lf 127007486173319) (lf 1666395641519816754) (lf 12483076154)) (node (lf 1482925) (lf 114912791167120) (lf 1056833) (lf 1482925)) (node (lf 132504104607917) (lf 120960977617098) (lf 3277139) (lf 132504104607917))) (node (node (lf 1812062219) (lf 139101174472861) (lf 1925227) (lf 100066027552796)) (node (lf 6715326495144419672198) (lf 1663051) (lf 112434676543674628493180980) (lf 6715326495144419672198)) (node (lf 3825541159) (lf 133605361361107) (lf 3178789) (lf 3825541159)) (node (lf 7852204085) (lf 139103053766869) (lf 3375457) (lf 7852204085))) (node (node (lf 43431850270727) (lf 35738222010417) (lf 68727060930637) (lf 16107421808)) (node (lf 1286173) (lf 5436448843) (lf 13872528070710125199416) (lf 1286173)) (node (lf 129204361732267) (lf 14832804051) (lf 3473719) (lf 129204361732267)) (node (lf 35737953558581) (lf 1585337443887480864) (lf 3457387) (lf 35737953558581))) (node (node (lf 7674638256168252850316) (lf 1745097) (lf 13577380161132188991536) (lf 12483674170)) (node (lf 4362346513) (lf 113813011087502) (lf 139104597410012) (lf 4362346513)) (node (lf 15906250925) (lf 14430052505) (lf 3227973) (lf 15906250925)) (node (lf 136902151184553) (lf 57731273482311) (lf 3309941) (lf 136902151184553)))) (node (node (node (lf 13355786375) (lf 68723570860077) (lf 108807751456828358694338600) (lf 3539327)) (node (lf 47832447000599) (lf 1646665) (lf 134156727894226) (lf 117660629778496)) (node (lf 56628540137479) (lf 63227757764691) (lf 3260675) (lf 56628540137479)) (node (lf 132504104607889) (lf 120410617757850) (lf 3424599) (lf 132504104607889))) (node (node (lf 5033517067) (lf 1581243) (lf 1630361895557480490) (lf 1335454)) (node (lf 50031738724379) (lf 50033081278475) (lf 136905641320629) (lf 50031738724379)) (node (lf 7046832169) (lf 120410953375891) (lf 3309861) (lf 7046832169)) (node (lf 12685058227) (lf 121510666338460) (lf 3539297) (lf 12685058227))) (node (node (lf 113810124972175) (lf 11806492703664571351072) (lf 139104396091627) (lf 1425443)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 136905641238713) (lf 8117414157133615890572)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 3506491) (lf 8633913990596238000266)) (node (lf 66524816023607) (lf 106993846205060452603936802) (lf 3375473) (lf 66524816023607))) (node (node (lf 5570224147) (lf 56630687899719) (lf 132507057856689) (lf 14362722390)) (node (lf 864779649745649816) (lf 7583965263) (lf 1139544861982818492) (lf 864779649745649816)) (node (lf 11879702671) (lf 136353804878024) (lf 3162439) (lf 11879702671)) (node (lf 32439015923739) (lf 1612345298024710182) (lf 3408249) (lf 32439015923739))))) (node (node (node (node (lf 1138823) (lf 12685107379) (lf 127558852821158) (lf 3219847)) (node (lf 12013723795) (lf 118211393167559) (lf 132506722107568) (lf 16107552880)) (node (lf 1400995) (lf 5436416017) (lf 1056893) (lf 1400995)) (node (lf 62126769446953) (lf 51133398212635) (lf 3244363) (lf 62126769446953))) (node (node (lf 13355901063) (lf 68723839311901) (lf 136904835915977) (lf 10939990040)) (node (lf 87421443301511) (lf 1646791) (lf 68727597867123) (lf 138551351017536)) (node (lf 127005875364007) (lf 63228026183699) (lf 3482023) (lf 127005875364007)) (node (lf 133603213615283) (lf 6241869853) (lf 3391835) (lf 133603213615283))) (node (node (lf 11476885643) (lf 1532079) (lf 1062978719843958954) (lf 1294403)) (node (lf 120407194837147) (lf 129207314800843) (lf 139104933028021) (lf 120407194837147)) (node (lf 11879653513) (lf 1089990970819895442) (lf 3244331) (lf 11879653513)) (node (lf 31339772796967) (lf 6376087639) (lf 3457383) (lf 31339772796967))) (node (node (lf 113811198697607) (lf 614467) (lf 138554371817644) (lf 12885426211)) (node (lf 720663361889681550) (lf 12322848423588720590862) (lf 14020102025498824900700) (lf 720663361889681550)) (node (lf 4094042157) (lf 14430134471) (lf 3408193) (lf 4094042157)) (node (lf 66524816023593) (lf 133056343859362) (lf 3359091) (lf 66524816023593)))) (node (node (node (lf 1335443) (lf 12550758555) (lf 66528037642343) (lf 3506557)) (node (lf 14161436819) (lf 118210990497927) (lf 64329148555315) (lf 102266795671606)) (node (lf 10773348927599370633250) (lf 114912858284177) (lf 8658034753) (lf 10773348927599370633250)) (node (lf 132503030849709) (lf 121510733439179) (lf 3490127) (lf 132503030849709))) (node (node (lf 110510650499207) (lf 139100906021021) (lf 132506789159081) (lf 10604478492)) (node (lf 118208171532423) (lf 15638077641) (lf 68727597867093) (lf 16643981413)) (node (lf 8486322021408760414342) (lf 120410953392339) (lf 3375385) (lf 8486322021408760414342)) (node (lf 3825639475) (lf 6241755165) (lf 3244381) (lf 3825639475))) (node (node (lf 94567664820362) (lf 1433759) (lf 68727060930667) (lf 1294437)) (node (lf 120407194820747) (lf 119860593516682) (lf 1135043461982617780) (lf 120407194820747)) (node (lf 58827831861259) (lf 7852499029) (lf 3359031) (lf 58827831861259)) (node (lf 1396146674501730326) (lf 1585337443887579216) (lf 3342697) (lf 1396146674501730326))) (node (node (lf 114908697059469) (lf 696393) (lf 62129722499121) (lf 16644333688)) (node (lf 2214830097) (lf 114363102478534) (lf 139104664527069) (lf 2214830097)) (node (lf 12684992683) (lf 16711868629) (lf 3547567) (lf 12684992683)) (node (lf 136901614297241) (lf 893029) (lf 3539315) (lf 136901614297241)))) (node (node (node (lf 4764852231) (lf 35738222026781) (lf 66528037642313) (lf 3441023)) (node (lf 117108525703317) (lf 127008023044231) (lf 1666395641519685682) (lf 136351925076026)) (node (lf 98967590600866) (lf 131955422724240) (lf 3162371) (lf 98967590600866)) (node (lf 132503030833297) (lf 990912328639266970) (lf 3342675) (lf 132503030833297))) (node (node (lf 2885804043) (lf 139100905971869) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 10330428900450345598996) (lf 50033081294923) (lf 112434676557187076642734132) (lf 10330428900450345598996)) (node (lf 2751782921) (lf 120410819158163) (lf 3195173) (lf 2751782921)) (node (lf 4094074901) (lf 121510733455517) (lf 3440993) (lf 4094074901))) (node (node (lf 113809185431691) (lf 35738222010401) (lf 68727060930605) (lf 16241639538)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 1693423836756607032) (lf 8117288054694580748428)) (node (lf 129204227498123) (lf 16443416787) (lf 3522871) (lf 129204227498123)) (node (lf 66524279136309) (lf 1585337443753263136) (lf 3244397) (lf 66524279136309))) (node (node (lf 7674638256168252850312) (lf 1736904) (lf 13577380161132188794928) (lf 12886327360)) (node (lf 88521357631633) (lf 1712209) (lf 139104597409980) (lf 88521357631633)) (node (lf 15906349229) (lf 16711868569) (lf 3260741) (lf 15906349229)) (node (lf 136901614182553) (lf 1612345848116297798) (lf 3342709) (lf 136901614182553)))) (node (node (node (lf 10134610055) (lf 68723570860061) (lf 108807751488355205353373736) (lf 10604380176)) (node (lf 47832446984211) (lf 7047028807) (lf 134156727894194) (lf 119859653066816)) (node (lf 10846928731713944436742) (lf 63228026200147) (lf 3293443) (lf 10846928731713944436742)) (node (lf 1466419) (lf 1810525) (lf 3473751) (lf 1466419))) (node (node (lf 13624254603) (lf 1581239) (lf 130307900334283) (lf 1425566)) (node (lf 50031738707987) (lf 58829174300683) (lf 139104664576213) (lf 50031738707987)) (node (lf 7046897705) (lf 133605092909203) (lf 3326245) (lf 7046897705)) (node (lf 16443154611) (lf 138553297895580) (lf 3162467) (lf 16443154611))) (node (node (lf 113811198713999) (lf 11806492703664571285536) (lf 132507057873069) (lf 1425571)) (node (lf 88521357615255) (lf 1695823) (lf 136905574121656) (lf 88521357615255)) (node (lf 1417261) (lf 1761367) (lf 3522875) (lf 1417261)) (node (lf 66524279136297) (lf 106994141352965631956762658) (lf 3441009) (lf 66524279136297))) (node (node (lf 5570256915) (lf 56630687948871) (lf 132506990739664) (lf 14631157850)) (node (lf 319523) (lf 5436465169) (lf 1056863) (lf 319523)) (node (lf 11745419407) (lf 136353670561944) (lf 3211591) (lf 11745419407)) (node (lf 1414163272303001642) (lf 128108608643271) (lf 3424633) (lf 1414163272303001642))))) (node (node (node (node (lf 1335431) (lf 12685107355) (lf 127558852591782) (lf 3375485)) (node (lf 14161207443) (lf 127007486189767) (lf 1085497268139327664) (lf 16241770610)) (node (lf 1466531) (lf 7583965201) (lf 8658067521) (lf 1466531)) (node (lf 62126769446929) (lf 12765570287955625001034) (lf 3342667) (lf 62126769446929))) (node (node (lf 13356032135) (lf 95507501207548606221221916) (lf 136904835915945) (lf 11678187544)) (node (lf 118208171548823) (lf 15638012103) (lf 66528306159701) (lf 117661569302606)) (node (lf 127005338427527) (lf 102157552558725185994768402) (lf 3514795) (lf 127005338427527)) (node (lf 133602810945683) (lf 8389369941) (lf 3440987) (lf 133602810945683))) (node (node (lf 13624369291) (lf 1532063) (lf 129758144315562) (lf 13825720398)) (node (lf 120407060603027) (lf 120410416439435) (lf 139104664330421) (lf 120407060603027)) (node (lf 15637815465) (lf 1744981) (lf 3309867) (lf 15637815465)) (node (lf 31339772698647) (lf 6376087631) (lf 3506535) (lf 31339772698647))) (node (node (lf 113811198828687) (lf 680003) (lf 138554573168812) (lf 15435874339)) (node (lf 1318945) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 1318945)) (node (lf 7315267629) (lf 14430036119) (lf 3440961) (lf 7315267629)) (node (lf 66524816023577) (lf 133056612294818) (lf 3391859) (lf 66524816023577)))) (node (node (node (lf 89070240874630) (lf 1548349) (lf 62129454243913) (lf 3359103)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 64329148424243) (lf 105565330604086)) (node (lf 1417385) (lf 132505178595473) (lf 1056881) (lf 1417385)) (node (lf 132503030849705) (lf 121510733373595) (lf 3211601) (lf 132503030849705))) (node (node (lf 92919001391241) (lf 139101174472885) (lf 1117020816129196200) (lf 10940022812)) (node (lf 118209782210711) (lf 1908937) (lf 68727597867061) (lf 138553901154406)) (node (lf 1384489) (lf 133605092925651) (lf 3277083) (lf 1384489)) (node (lf 7852171315) (lf 8389369885) (lf 3342685) (lf 7852171315))) (node (node (lf 94568470126730) (lf 864793395251757214) (lf 62129722712109) (lf 15436333158)) (node (lf 120409073868939) (lf 128656686538890) (lf 2039929) (lf 120409073868939)) (node (lf 10994520700901422022666) (lf 6241820693) (lf 3408183) (lf 10994520700901422022666)) (node (lf 12416639143) (lf 1585337443887579168) (lf 3359083) (lf 12416639143))) (node (node (lf 7674566190327676371080) (lf 696397) (lf 62129454063665) (lf 16912449571)) (node (lf 4362346525) (lf 114363102478478) (lf 139104664527037) (lf 4362346525)) (node (lf 15906218155) (lf 14430150809) (lf 3178821) (lf 15906218155)) (node (lf 136902151184565) (lf 958565) (lf 3178869) (lf 136902151184565)))) (node (node (node (lf 2617434119) (lf 68723839311931) (lf 66528037642281) (lf 3473791)) (node (lf 1237015) (lf 963883583378350214) (lf 1666395090623021106) (lf 138550948364346)) (node (lf 1368103) (lf 1728595) (lf 3187075) (lf 1368103)) (node (lf 132504104607913) (lf 120960977617050) (lf 3359063) (lf 132504104607913))) (node (node (lf 5033287691) (lf 139100905906333) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 6789122479188201341064) (lf 58829174317131) (lf 139104933028083) (lf 6789122479188201341064)) (node (lf 7046766631) (lf 133604958691475) (lf 3227941) (lf 7046766631)) (node (lf 7852236853) (lf 139103053766813) (lf 3490145) (lf 7852236853))) (node (node (lf 87420906365063) (lf 35737953509409) (lf 110016824868412175078228012) (lf 16644292728)) (node (lf 8117414157133615939732) (lf 7315497035) (lf 1693423836756508728) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 1810645) (lf 3359035) (lf 129204361715851)) (node (lf 35737953558569) (lf 1859683) (lf 3342701) (lf 35737953558569))) (node (node (lf 1812127763) (lf 1630279) (lf 13577380161131920359472) (lf 1425475)) (node (lf 88521223381137) (lf 5436465229) (lf 139104597278908) (lf 88521223381137)) (node (lf 15906218125) (lf 16711852185) (lf 3293509) (lf 15906218125)) (node (lf 7084382990303170461848) (lf 1612345848116297766) (lf 3252619) (lf 7084382990303170461848)))) (node (node (node (lf 11208351879) (lf 68723839311925) (lf 136905372803303) (lf 11678122000)) (node (lf 47832446984199) (lf 7047094345) (lf 134156727763122) (lf 126456722931776)) (node (lf 10847144904496058220550) (lf 63228026216531) (lf 3326211) (lf 10847144904496058220550)) (node (lf 32439284441139) (lf 6241869909) (lf 3490135) (lf 32439284441139))) (node (node (lf 10403045515) (lf 1581231) (lf 130307900137643) (lf 12215107638)) (node (lf 50031738707979) (lf 58829979607051) (lf 139104664576181) (lf 50031738707979)) (node (lf 11879653543) (lf 133605361344659) (lf 3162407) (lf 11879653543)) (node (lf 12685090997) (lf 778331) (lf 3309923) (lf 12685090997))) (node (node (lf 113810124955787) (lf 11806492703664302850080) (lf 139104127639725) (lf 12215148598)) (node (lf 10805829775) (lf 44535523139655) (lf 2072701) (lf 10805829775)) (node (lf 3288703019) (lf 1540282755446358086) (lf 3244349) (lf 3288703019)) (node (lf 66524279136281) (lf 106994141370980030466244642) (lf 3457393) (lf 66524279136281))) (node (node (lf 5570453523) (lf 47834057990151) (lf 132506990739632) (lf 1425509)) (node (lf 352291) (lf 62127843434513) (lf 25636634718) (lf 352291)) (node (lf 792729753094504590) (lf 1794139) (lf 3293511) (lf 792729753094504590)) (node (lf 1414163272303001626) (lf 128108608643239) (lf 3449251) (lf 1414163272303001626))))) (node (node (node (node (lf 1204363) (lf 12550824107) (lf 127008761233574) (lf 3391869)) (node (lf 12013756563) (lf 113812943986823) (lf 1990771) (lf 16644423800)) (node (lf 1859747) (lf 101553901283135817486237712) (lf 8658034801) (lf 1859747)) (node (lf 11215908654132547092496) (lf 12765570287955624935450) (lf 3359055) (lf 11215908654132547092496))) (node (node (lf 7305658333200028598407) (lf 139100906021045) (lf 136905372803273) (lf 105563317338136)) (node (lf 118208171532435) (lf 13490512009) (lf 66528306159669) (lf 136354072559706)) (node (lf 127005875298439) (lf 102158438002440724053245970) (lf 3547567) (lf 127005875298439)) (node (lf 6863008549520194945170) (lf 6241820701) (lf 3490139) (lf 6863008549520194945170))) (node (node (lf 13624500363) (lf 1499311) (lf 129207784521898) (lf 14362591318)) (node (lf 120407060603019) (lf 129206509461643) (lf 1135043461982863540) (lf 120407060603019)) (node (lf 1400875) (lf 6241820755) (lf 3211569) (lf 1400875)) (node (lf 1396146674501828646) (lf 6376054863) (lf 3211625) (lf 1396146674501828646))) (node (node (lf 6420178585566483398790) (lf 811075) (lf 1974385) (lf 15704342563)) (node (lf 35736342732825) (lf 114912858300615) (lf 14020102025498824769596) (lf 35736342732825)) (node (lf 7315365933) (lf 118211661586583) (lf 3506497) (lf 7315365933)) (node (lf 136901614297269) (lf 827491) (lf 3424627) (lf 136901614297269)))) (node (node (node (lf 1006706695) (lf 35738222026805) (lf 66527500755017) (lf 3383707)) (node (lf 86321931657363) (lf 118211393151111) (lf 1666395641519816786) (lf 105565599039546)) (node (lf 1482921) (lf 132505178546321) (lf 8657969217) (lf 1482921)) (node (lf 132503030849681) (lf 120410684874907) (lf 3162451) (lf 132503030849681))) (node (node (lf 900812294652502150) (lf 139101174472877) (lf 1117024664621220008) (lf 11678220316)) (node (lf 118209782145159) (lf 15638012041) (lf 112434528969722038816768052) (lf 138554169589866)) (node (lf 3288670247) (lf 118211795902611) (lf 3293467) (lf 3288670247)) (node (lf 4094107701) (lf 105181121517887267174711324) (lf 3318163) (lf 4094107701))) (node (node (lf 1171471) (lf 1581121) (lf 68726792478765) (lf 15704768618)) (node (lf 6862900449933387776138) (lf 128657491845258) (lf 1693423836756607080) (lf 6862900449933387776138)) (node (lf 10994736873683535806474) (lf 1745107) (lf 3424567) (lf 10994736873683535806474)) (node (lf 1515577) (lf 12987084340327048937504) (lf 3391851) (lf 1515577))) (node (node (lf 7674638247921714299016) (lf 11953940565911115726914) (lf 13577380161132188991568) (lf 12215238710)) (node (lf 4362346521) (lf 114363102445710) (lf 139104127525053) (lf 4362346521)) (node (lf 12685025453) (lf 16711868617) (lf 3195205) (lf 12685025453)) (node (lf 136901614280857) (lf 1892455) (lf 3277173) (lf 136901614280857)))) (node (node (node (lf 4764917767) (lf 68723570860085) (lf 108807456308923179341512744) (lf 3506559)) (node (lf 47830433718291) (lf 1035945575462789254) (lf 134706483716307) (lf 113262583201856)) (node (lf 56628540153895) (lf 50033618231379) (lf 3195139) (lf 56628540153895)) (node (lf 132503030800529) (lf 120960977551514) (lf 3408215) (lf 132503030800529))) (node (node (lf 2885902347) (lf 7084401006900703232156) (lf 1630362445917274154) (lf 1294371)) (node (lf 1269787) (lf 58829979639883) (lf 136905641320661) (lf 1269787)) (node (lf 3825606697) (lf 133605361377491) (lf 3260709) (lf 3825606697)) (node (lf 12416622771) (lf 139103053717661) (lf 3514795) (lf 12416622771))) (node (node (lf 113809185431687) (lf 11806492703664571351088) (lf 110016824881924623227781164) (lf 16912728188)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 16712114409) (lf 8117414157133615939724)) (node (lf 6862972516324592599178) (lf 2007253) (lf 3391803) (lf 6862972516324592599178)) (node (lf 35737953558553) (lf 63229100089443) (lf 3285391) (lf 35737953558553))) (node (node (lf 3422740499) (lf 47834058006599) (lf 132507057856721) (lf 13825851470)) (node (lf 106113677893777) (lf 5436465225) (lf 139104060407996) (lf 106113677893777)) (node (lf 11879702695) (lf 16711753881) (lf 3342661) (lf 11879702695)) (node (lf 33539064487979) (lf 1612345848116068390) (lf 3375481) (lf 33539064487979)))) (node (node (node (lf 13355835527) (lf 35738221912093) (lf 132506789404873) (lf 102264245534736)) (node (lf 87421443301523) (lf 12101532530700077023240) (lf 133605831098546) (lf 128655746220096)) (node (lf 127005338443943) (lf 50033618214931) (lf 3350935) (lf 127005338443943)) (node (lf 63225878470707) (lf 6241869901) (lf 3539287) (lf 63225878470707))) (node (node (lf 11476787339) (lf 1581215) (lf 129758144512202) (lf 12483543098)) (node (lf 10404368996933625331722) (lf 99739700883462732043010058) (lf 134706483601589) (lf 10404368996933625331722)) (node (lf 15637749927) (lf 981902380739747986) (lf 3211559) (lf 15637749927)) (node (lf 16443220149) (lf 778327) (lf 3359079) (lf 16443220149))) (node (node (lf 113811198697611) (lf 869298094524989600) (lf 139104396091565) (lf 12482723875)) (node (lf 10671579279) (lf 12322848423588720623686) (lf 68727329366109) (lf 10671579279)) (node (lf 4094009387) (lf 1540282755446358038) (lf 3350935) (lf 4094009387)) (node (lf 66524816023605) (lf 133606435250403) (lf 3482023) (lf 66524816023605))) (node (node (lf 14161191059) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 15436464230)) (node (lf 811043) (lf 7583965261) (lf 8658067577) (lf 811043)) (node (lf 1450033) (lf 51133398278219) (lf 3424585) (lf 1450033)) (node (lf 1414163272302936090) (lf 128108608413863) (lf 3539321) (lf 1414163272302936090))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a22ac3eb08a9 0x1ace17c86b18782 0xbb235ac2a904e5 0x16fa35bc2f10542) (w 0x183c2b046b98c1e 0x15a629385688d77 0x17f42fd46bd84ba 0x176a360c5650d7f)) (q (w 0xdea2edc5fb0bfa 0xf7c20046c38552 0x1b1e1b882728d8b 0x17ee2fd85fd0b65) (w 0x102c26746c987a2 0x14a430684fc8d97 0x1b3e307860c8d9b 0xf44368c4fd0b62))) (q (q (w 0x1ae635c85f68da7 0x1b5620586cb07e6 0x186a2aac60f0aa9 0x14e236bc651060a) (w 0x9bc08585750b5e 0x1b6e29185c28db3 0x1b3c2fb46dd87f2 0x1b2c36fc4fd0d9f)) (q (w 0x1b8e16183908dc3 0xbba372c13f085d 0x183c2ec46e78d6a 0x1bae18582728dd3) (w 0xbc2376c61709f9 0x9d41ae46ef84ea 0x1bce1de86488de3 0x95a37ac1d9038d)))) (q (q (q (w 0x85c27246f7842a 0x16fa37cc4ff095a 0x69a2dfc46f0dd2 0x5b427941b7836e) (w 0x15542b046e982d6 0x1bf622c847a8df7 0x10fa37fc4b50939 0x8f431d470188b2)) (q (w 0x16dc2da4703847e 0x1622383c5670e0b 0x1c2e30a87098bbe 0x162a386c5110c81) (w 0x14842a7458b8b6e 0x181c30485628a43 0x158e1e186488a9f 0x1c3e06280c70019))) (q (q (w 0x3622d0c60f0b41 0x14942ac47118462 0x155e30485568a4b 0x32292c5250b4d) (w 0xa3417545598cc2 0x1c4e30984fc8cc3 0x19e2363c36d0d8d 0x1a961df86a500ca)) (q (w 0x7f238ac60f0a95 0x17f42cc47178336 0x1c6e30785948e33 0x16c232ec65d0019) (w 0x1824303471d8e36 0x1c862b6826e8e3f 0x147e085851f0a75 0x126a1b3c36705e1))))) (q (q (q (q (w 0xf7c220453b896a 0x1c9630785868e47 0xbba2d1c6090b45 0x108420247278506) (w 0x19a08fc11f0e53 0x1cae17782eb0082 0xe422b1c5630c8d 0x1aec306472d858a)) (q (w 0x32397c4fd04b6 0xefc32347318cb6 0x1cd61eb864e8e67 0x4fc24147378ca6) (w 0xaac2164739827a 0x185a39dc48108fa 0xab424146178b6e 0x148c2ee473d8552))) (q (q (w 0x5ac0b984448a47 0x1d0613883128e7f 0x17dc3a1c60f0b99 0x11bc2ed84d48e8b) (w 0x179e2fe85e68bb7 0xbba3a3c60f0bc5 0x1aec2e64749851e 0x18c31d45cd84b2)) (q (w 0x181235dc3c10c8a 0x17623a1c4330e86 0xcac139474b8e8e 0x1794304854c8e9b) (w 0x1d3e2fb84d48a9b 0x1d4605580a70019 0x13ec225840b0bb5 0x96437d81fc8ea7)))) (q (q (q (w 0x1d5630085128df7 0x19523abc4a509a5 0x18242f247598946 0x12442a681c88bcb) (w 0xf0435287328a9b 0x1d663ac86568d4b 0x144e28a85130001 0x1456294854b0391)) (q (w 0x18a22a5c5f70336 0x19ca314c1d703b2 0x9ca3adc66f03b2 0x149c2ad475d8612) (w 0x1d7e0ee84d28a4f 0x18121f1c10707c5 0xb0c17847618aaa 0xfc02084468ec7))) (q (q (w 0xf4c2fd84d48ecb 0x17ee205874e87a7 0x11023a7c40b09a9 0xf04322476788b2) (w 0x1dae37982c30ed3 0x1bea3b6c4a109e1 0x13d237dc4fb0426 0x13c23b7c4a1041a)) (q (w 0x67c37d477188b2 0x1dce0ec86408df7 0x323bac3b104e5 0xd5c26446398c72) (w 0x123c224876c8eef 0x1de602f863a8edb 0x7f22e8c5df0ba1 0xef433d477b833e)))))) (q (q (q (q (q (w 0x173e30485ce8efb 0x11ea3bfc52703f5 0x112423d4781883e 0x1e160bf84828f07) (w 0x163a3c3c35909ed 0x1e262b6858f8c02 0xf4e182840b07a5 0x15b42c0c6010b01)) (q (w 0x1cc23c5c26f057e 0xe62030c06100ca 0x112c27440658586 0x1e3e12586728f1b) (w 0x9ca3c8c28505dd 0xcdc1cc4793869e 0x17062fe85c08f2b 0xda23cbc03d05d9))) (q (q (w 0x9ca010c021004a 0x1e6e154879986aa 0x19023cec28305d5 0xaa4177478f8f1e) (w 0x12040a2842c8f3f 0xd5c139414588f6 0x1e8e14783688f43 0x1e9613983550729)) (q (w 0x178e29485e3091d 0x1e9e34e83d70d3d 0x13a23b6c76d0865 0x1cc23a1c4fb0e86) (w 0x188c00647a98192 0x14a430284e88c47 0x43aa856c8a53 0xf1c33c456d84de)))) (q (q (q (w 0x5fc24247558cee 0x1eb61ab84f08f57 0x19ea3d7c52703f9 0x18923d8c6790786) (w 0x19da3d9c66f03ae 0xc141e847b58782 0x38c02282f08f6f 0x16dc2f047b980ba)) (q (w 0xe541ac84988f77 0xb0c17547bd8662 0x1f0615183688f7f 0x11823e1c4f50d11) (w 0x13c424c81730876 0x1b3c26947c589ea 0x1f1e25186cf89fa 0x18423e4c6d10799))) (q (q (w 0x1f2e27e83850b46 0x1f361de85030742 0xace15982b90ad9 0xb3215cc17309e1) (w 0xb361ca8391008a 0x7e621c81f90929 0x126420484a1099d 0x65423e47cf8802)) (q (w 0x1f4e22584328fa3 0xbe00c82a7005d 0xf42153c41d0905 0x15b23eac3610e3a) (w 0x13f23ebc31f062e 0x1f6e2ef87d98c2a 0x102424145c38b86 0x79412e84d502fe))))) (q (q (q (q (w 0x11ec0b884628fbb 0x94c26947df8906 0xa341b447e1879a 0x1f961d083868fc7) (w 0x1cae177801d0e55 0x139a3cbc0450f2d 0x16d23f0c4a30fc2 0xc0423747bb8f76)) (q (w 0x664339440d881a 0x1fa604c86248fcf 0x1fae1e882f90d05 0x183c34485b108b2) (w 0x13f43e4860d0742 0x13f430b859c8fdb 0x13f23f7c3610c2f 0xeb43e447f18c22))) (q (q (w 0x1fd6115862e8fe7 0x1fde1d083a30d12 0x1f223e1c3a10f86 0xe6c3e147f98742) (w 0x181c30486108f87 0x182627184fd0c0f 0x13922bbc57704dd 0x92431d46118c0a)) (q (w 0x102c2e183f28ff7 0x1ae426a45c38d06 0x19fc341840b07e6 0x153e2a784e88d73) (w 0x1ff610a80ef04b2 0x1ff43ffc7030ce5 0xe8431d82450ce2 0x9d435c84590d12)))) (q (q (q (w 0x1ff60ee844906d2 0x34058805d05e1 0x18943fe808306ca 0x1274337865b06da) (w 0x1a1c1ab849907aa 0x2c633d87fb06d6 0xfca2e1c5c30cfd 0x1ff620585bf8b7e)) (q (w 0xc4c400c0590c75 0x19cc10a86709007 0x201631d8703048a 0x16d42db860b09d2) (w 0x116434483a10796 0xbc417984491006 0x1772305c29705d6 0x1ec430545dd8fb6))) (q (q (w 0x176a058c67b0162 0x1fb22edc40b05f2 0x18943ff83c501de 0x1f6e056863a8c17) (w 0x1892305c36d0c15 0x3bc3ea47ed86ea 0x1fa41b047d58132 0x184c2fe859906ea)) (q (w 0x9ec1e2866f09fa 0x16fa2ccc7fb0cfe 0x16722dfc40b05f2 0x85429446138b6e) (w 0x13f433986710c1a 0x14a631d8703048a 0x116434483a1078a 0x112413d85bf0d06))))))) (q (q (q (q (q (q (w 0x13f430384e88fd3 0x8543d786188c0f 0x19c427e85290702 0x1a242ce824506ba) (w 0x1ae437684590b6e 0x18ec38186730eb6 0x126424e83d50336 0x9ec1e2844906ae)) (q (w 0x1a1c3fd867f0cee 0x19dc30586790b32 0x1862058c67b0162 0x13f410085998a4e) (w 0x7f43b084e88b3b 0x3406686710436 0x18bc05b819b010e 0x1a2424e865b0e1e))) (q (q (w 0xe441cd83b106b2 0x2c622480b10732 0x18ea066c6e10d05 0xd5c24c421b848a) (w 0x2c435cc43b0c17 0x154e2b585528163 0x1b8627e81c90c32 0x14a2387c7dd0ce5)) (q (w 0x14a61de84490742 0x7e176801f05d5 0xbcc3b0c6d10795 0x14a6294867a8f5f) (w 0x1e8c147801b05e1 0x19bc0578368900f 0x176c2df81dd04ea 0xdac33b86250d0e)))) (q (q (q (w 0x18922dfc80706da 0x8fc1ba86730faa 0x1ff434345db8c76 0x15c17882750bb6) (w 0x112400f82f30626 0xc4e22c86830cfe 0x1fa417c85db0d0d 0x19bc189867704f6)) (q (w 0x1fec22c86830cfe 0x12641ea85bf0cf2 0x2c422c86830976 0x16fc3d884490cfe) (w 0x12ec341849907aa 0x1124294868908b2 0x1ae433d80b10cfe 0xc4e1aa83908163))) (q (q (w 0xf2a058c6b90162 0x182a294c46f0f76 0x2c605885bf87be 0x1a222edc50d0d05) (w 0x2c42ed84590a06 0x176e400861c8163 0x182e175801f052d 0x9ca35cc23b0ce5)) (q (w 0xd72058c7930162 0x48420147e98c2e 0x15c413747fd884a 0x1d8617c87608ae3) (w 0x202620180250529 0x2036204880b8802 0x101a407c0e507a1 0xbba372c4010dca))))) (q (q (q (q (w 0x12d42784811803a 0x20561b986249027 0x1d4632d87510c75 0x187440bc0f10ffd) (w 0x206e12286709033 0x1c761b0871d0795 0x12622bac57504dd 0x207e250881d87aa)) (q (w 0x126424f81bb0995 0x1b7e36f84d49043 0x176a411c0ef0ffd 0x3c412c482581e2) (w 0x209e12486730eb6 0x5418f83170565 0xfe416f835d081e 0x17142c3859507e6))) (q (q (w 0x16d42d885b70c1e 0x9ec28483cb0e3a 0x16563c4826e8b0f 0x1fb22e2c25b0ce5) (w 0x1fe4381867301de 0x169a3c4c37d0f62 0xd5440945a78b6e 0x1a2428187888f63)) (q (w 0x9cc1b580b10f62 0x156c40281fc8f13 0x19c427e86190ad6 0xd541ca80b70412) (w 0xec440942098336 0x1d5428182088ab7 0x8261b583130586 0x1a222b5c59909f9)))) (q (q (q (w 0x1e2433d855b0412 0x9cc25b849d0162 0x336066867e8413 0x19ea2adc1450d05) (w 0x166641187f90dc6 0xf4417982f90ab5 0x13f4306860f0b62 0x18942cc86771046)) (q (w 0x13c434482090d8e 0x2c43d0827306aa 0x16662ed82ee8ab7 0x16c41e582f3060a) (w 0x13f413a860d0c1e 0x176e1d086830b86 0x18ec3818805104d 0x18742da85b70ace))) (q (q (w 0x16d6179830d0796 0x2c41d085db028a 0xf54371867b0d0e 0xd5427886890932) (w 0x9cc10487a10162 0xbcc1d085868b6f 0x196433a85c3028a 0x19fc13d86870cfa)) (q (w 0xbcc2c482de8bb7 0x170c30a81450bbe 0x19ec1c882b109fa 0x16dc33b827b0bb6) (w 0x13c4344855b0cf2 0x1a1c13980b106aa 0x12641ea867f0412 0x4440d3455b8f42)))))) (q (q (q (q (q (w 0x21c06781570492 0x11141cc82070086 0x33e37182c30766 0x1df2222c3b109e1) (w 0x12742ad87b5019e 0x9cc058865b0f42 0x10fc02382ca819f 0x15ac0fe42cb8882)) (q (w 0x15ae27886888ab7 0x161c2c4c39b0742 0x161e33e86590cea 0x8243438509019d) (w 0x82613d82de819f 0x1a1c4058409099d 0x9cc2df80ce8b6f 0x16fe38584fc819f))) (q (q (w 0xf822edc1ff0ce1 0x40409443e1820e 0xf9608383e48253 0x5620abc10302ad) (w 0x40409541598206 0x4ae08281a68203 0x1820d3c105036d 0x3f40a7405d80ba)) (q (w 0x53e28386ca80c3 0x12c20dbc3e9082d 0x984140441787da 0xb0613182c08503) (w 0x106215fc263057d 0xfa420d441987d2 0x12c61f684b28837 0x46a257c3ed095d)))) (q (q (q (w 0xfac22b411b81f6 0xca6132832888af 0xc9a192c2650649 0x3f40a6432784ca) (w 0x47607d811c829b 0xf6a130c26104fd 0x3fc1ec427f81fe 0xf6e07f83dc87b3)) (q (w 0x1f921eec5090ebd 0x141c36a44b3877a 0x183628687b68bbf 0x1fe2131c2630565) (w 0x9943eb42b3877a 0x183e1df871c84cb 0xf4a294c50d0a51 0x146c00043d38a1a))) (q (q (w 0x147628e80008a37 0x228bc5170001 0x14c408540018a32 0x14c6299810a8a33) (w 0x42a299c5350215 0x14e408545358a6e 0x14de2b7826e8217 0xa7a137c57304dd)) (q (w 0x186427e429f8afe 0xa7e2fe829e89fb 0x15e229cc6010b75 0x180429e456f8c02) (w 0x145e30185168a7b 0x14da298c6030a61 0x17d429945378c06 0x15c62fa85708a67))))) (q (q (q (q (w 0x22a0c5d70a81 0x175c29a40018bae 0x9be2eb826e8a6b 0x15f2297c5af0a5d) (w 0x16bc28d45738b5e 0x15d62d785748a37 0x14722a4c55f0a91 0x41c006451d8abe)) (q (w 0x40e081800c820f 0x32082c1050019 0x18b4006455f8cd2 0x36335800c8af3) (w 0x44a002c0050225 0x2c08940098012 0x44e133827e8017 0xf6a13fc26707b1))) (q (q (w 0xf9c089426784ce 0x9fe1f3827e8227 0x1bda133c3e704cd 0x140c15943d98a0a) (w 0xf6e3c980ce8567 0x1a1a2bec3150fd1 0x9d4175457f819a 0x82615b82088b5f)) (q (w 0x5c4086842d0905 0xf8424c442d88c6 0x2400281048b77 0x175e1098258820b) (w 0x17d619f808b0935 0x15822fec6bf099d 0x177423946018d9a 0x18ec124866e8bbb)))) (q (q (q (w 0x72230ac0990c07 0xc413246198aa6 0x126c1a9849e8c5b 0x19a611d866e8cb7) (w 0xbac335c041059d 0x2ec0a646cb85de 0x1f4c2e887d88dab 0x144a37bc6810d06)) (q (w 0x15d439085450daa 0x9f413b816105b2 0x10e41c283890066 0x169c17082df0866) (w 0x1f6437687090ba2 0xadc32c86750cfa 0x1b560b984608a8b 0x88428f470b89ea))) (q (q (w 0x9f413b856c8e3b 0x1d7e14887308eab 0x10ca3c4c3151039 0x180412e47b187aa) (w 0x153e2a7825a8f6f 0x1bc23ebc3d51019 0x1439847e5862a 0x12723f6c0090016)) (q (w 0x10123fcc19b062a 0x38a406c409022a 0x52436c4827812a 0x1a0c22586069053) (w 0x5fc2a746078d02 0x107423d84830892 0x177622585dc8a9f 0xafa415c47b0d05)))))))) (q (q (q (q (q (q (q (w 0xe5215fc4350072 0x962416c0b7062a 0x7c43f6482f8ad2 0x180412c483183da) (w 0xc14b82ee8c03 0xa5e30582cf0082 0xf54305c6f10dc9 0x1bb42f28613091e)) (q (w 0x5b423246f18fe2 0x20d621f8833888e 0x11ba41bc6e50cfd 0x1b6241cc4f10892) (w 0x1be4209841502c6 0x1814237847309ca 0xc41c4483b8bb2 0x15d42e4483d85c2))) (q (q (w 0x210628e85ca907f 0x1f5e24787d7099d 0x6da421c4590595 0x1f4a422c5310b8e) (w 0x128c1eb814f0e8a 0x9d413d88368e8b 0x1b941eb867e906f 0xb9c34083e50dee)) (q (w 0x1a141c886e30562 0x1e5c00f8730908f 0x8c406a4849871e 0x114c22886d89097) (w 0x1ea606587a8909b 0x13c2427c44b08dd 0x2146260870b8e16 0xe42429c4c109e1)))) (q (q (q (w 0xb0c41a48558562 0x1284251856a906b 0x215e0df84c88ad7 0x2166267840908f5) (w 0x1c4c2f386bf0fad 0x215c27b47d7819a 0x2c436a485789e2 0x12ec1cd858909ea)) (q (w 0xcc13246d584e6 0x10e435982e104fa 0x196433e82b70a8a 0x162c3f885cf05f2) (w 0x13c17245458dda 0x44c13c835c90b7 0x42c29c83150aea 0xf540ef85190932))) (q (q (w 0x10dc21986730292 0x18bc22486710462 0xe8c2c487c309ea 0x19d433e839b073e) (w 0x6da42ec6850cb2 0x12642e383e107de 0xa7417a83150a6e 0x12ec42e83cb070a)) (q (w 0x133c09d8273068a 0x1afc2d185cf0e0a 0x1fc437686cf0e32 0x19f434082b70e26) (w 0x1a1433d86770cea 0xbcc2c3485d88ce 0xf7c24b867f028a 0x33c058868707aa))))) (q (q (q (q (w 0x21742c3c0b10596 0x1a1433d86770d0e 0x2ec3aa485d8cf2 0x66c18a81fd06ba) (w 0x52c1ea865b0932 0x83421b843304e6 0x1f0c27a84490ce2 0xe6c1cf834b0b12)) (q (w 0x128432c86750cfa 0x58422b4755856e 0x174c0b0c4390866 0xbd424c857107aa) (w 0xf2c18a831705ee 0x173c3828755070a 0x1bb429387190b46 0xadc27e87130fe2))) (q (q (w 0x119c34486750cfa 0x161c34047558942 0x19dc33c885d0eaa 0x161e34286890cf6) (w 0x13da42ec595064d 0x20da3fbc39b0fee 0xd7413d867f07be 0x1f5a41bc0cf062a)) (q (w 0x1d428e47d78ad6 0xadc21b8389006e 0x98c41e851c90bf 0x217c13f849500ee) (w 0x15dc2de87d70892 0xe6c1cf839d0aea 0xf2c13d827704fa 0x162c382835d06be)))) (q (q (q (w 0x1c642f385a30b9e 0xbe438987f10dda 0x196433a867d0d06 0x1f5e33c831d0cee) (w 0xf2a3e5c2b70f95 0x1c141ae838505ba 0x1fc437687190b46 0x4c140483d8e26)) (q (w 0xbe417086b30027 0x8340ae81fe8503 0x1f0c27a810b0ce2 0x196433e84a1094e) (w 0xdfc24748618736 0xadc1c1827f10c2 0x15d42bd85bd0502 0x102c20a84130a6e))) (q (q (w 0x19d433e846f08e6 0x149c17c839d073e 0x162c38985e709fa 0xa0636685d90dda) (w 0x1bd420481150805 0x19cc338819f09aa 0x1c0c122866f0eb6 0xf5c33f863b0492)) (q (w 0xf9415b84490866 0x6da1c1c4870862 0x218e26788618276 0xf5c24488658d9e) (w 0x584433c7130d7e 0x14dc2b885c70ba6 0x173c15b87cb0636 0x67c33741618fe2)))))) (q (q (q (q (q (w 0x10ca2e9c2490ce2 0x116434082b707ae 0xc7441e48698892 0x21b612c867290d7) (w 0x13dc437c3b704e5 0x21ce158838490e3 0x33c1ef8315087e 0x21de18a836890eb)) (q (w 0x1f5a43cc7610d05 0x1a0c343828106b6 0xd5c42b42818cee 0x121c14084490b12) (w 0x1b5434242818736 0x1a2433b88790502 0x1afc2e783828503 0x13f438987f10aa6))) (q (q (w 0x1a241c1c4590d02 0x8cc27946d58d0e 0x133c07684a10c5e 0x66420487ed0ce6) (w 0x120423d81970326 0xf2c17982fb0c3a 0x1c4c3e487050d7e 0x1eb23ebc6890dda)) (q (w 0x1b543eb47ad86aa 0x207421946d58d0e 0xd3c15b87f10b9e 0x2c434082730976) (w 0x21d40a2481d8892 0x38c13a885a90f3 0xe1c18a80b706d2 0x21e434082b70f96)))) (q (q (q (w 0xf2c31d82f3014a 0x1bb42d1858b0e0a 0x64c3f640a58fe2 0x2074052485b832e) (w 0x20743d6837b06f2 0x1a2433b86d50d0a 0x215a052c67b0502 0x121c1c186d58f5a)) (q (w 0x173421943838d0e 0x18941ea80ef03ca 0x19cc2c386c70932 0xd3c27a820d0462) (w 0x1a0413982b70976 0x19dc34384490162 0x161e34486850cf6 0x161c2e6c7ad04e5))) (q (q (w 0xe6c1d1862f0706 0x19ec33b8281014a 0x7e41c440a58d12 0xbdc17a816083f3) (w 0x4dc26841618796 0x138a140c41508ea 0xe843b043838896 0x129c0ef86ce88eb)) (q (w 0x104c0c085750216 0xbe42378473082a 0xe741cf87d90a46 0xdf416d80a48b0f) (w 0x161c3ff481d88ea 0x9c424388570892 0x1bb4382880f103a 0x1a243b0839b05f2))))) (q (q (q (q (w 0x19d432c868708ea 0x107c20044758cfa 0x11643eb45878512 0x10243c147d78d12) (w 0x1f5c25184cf09c6 0x1fc438f87130d7e 0x1bb438283cb05e6 0x4ec227810a8faf)) (q (w 0x133c27184e7035e 0xc6c25187c70aea 0x1f5c34087cb02c2 0x1c7c1e582f705ea) (w 0x1c4c3f887050d7e 0x196433a867d0dda 0x58623a86830d0e 0x3d407b870f0c49))) (q (q (w 0xf4417982fb0c3a 0x19fc2c380a501ca 0xb6c22c886907ca 0x1c14344848706fa) (w 0x215a18dc6870dda 0x1f5e052870f84e2 0x1f5a40ec68901ca 0xf4417d861d01ea)) (q (w 0x1f5e34482db103a 0x1f7624087dd0fcd 0xf4417982fb0c3a 0xc6c3eb86251046) (w 0x1bb4382848706fa 0x217c340431b8d0e 0x196433a844908b2 0x3d43ee86248faf)))) (q (q (q (w 0xf4417982fb0c3a 0x1f5c38780a501ca 0xd7413e82770aee 0xc6c33c831d06be) (w 0x1c142b486bf0b9e 0x1c4c3f886130b4e 0x19d433e86ed09fa 0x1a1c243837d05b6)) (q (w 0x18bc1ce839f0736 0x5841d086890746 0x100207ac4750d06 0xc6e1ef81618512) (w 0x161a23ac2b70d01 0x1ec193470f87be 0xa94150847a864f 0x1204155847c8faf))) (q (q (w 0x1f9e38780b08fbb 0xc9e25983270709 0x4e170801305bd 0x19cc40ec1990905) (w 0x1044085822110bf 0x99c16e83f30812 0x18742c885bd064e 0xbd417d826f0aea)) (q (w 0xf2c25684ab05e6 0x1c7c38284e309d2 0x1fc437685c10b46 0x1a2433f82990e26) (w 0x10c422c87e70162 0x1a1432c86750cfa 0x9ca193c44906b6 0xdc43124869868a))))))) (q (q (q (q (q (q (w 0x2174434882310f7 0xf2c03d82f705ea 0x1f242d18705070e 0xadc3e587f10dda) (w 0x19d433e83270d02 0xbcc43c432786b6 0x1bb42d187050796 0x1a1434383270fe2)) (q (w 0x21e63b0868301ea 0xf2c17982ad08f5 0xc9c43c86ed0e0a 0x1a1c07a87610d06) (w 0x21741a4885890f3 0x1ec17982f705ea 0x168c38283870796 0x1c4c3f886ed0d7e))) (q (q (w 0x21e434082b70f96 0x19d433e835b064e 0x1d8434180f50d0e 0x1f2e1ef8820864f) (w 0x144c1c3803105c9 0xd841fc801504c6 0x15d439085bd04ce 0x162c38283cb05ea)) (q (w 0x1bb438c85c10b46 0xc5c18f87130fe2 0x19fc131c27b107a 0x9c414c87cb04cf) (w 0x19f421884590162 0x3d434286590cea 0x20f418a87610d06 0xb9242cc3270cf2)))) (q (q (q (w 0x217613e83610022 0xdc17b82f504ca 0x1c141c384370796 0x1c642d185cf0b16) (w 0xadc38987f10dda 0x19f422488590d02 0xc9c33c883d0cb2 0x98c1ef867e90b3)) (q (w 0x10c406782990596 0xb6c32c86750cfa 0x20f418a868506fa 0x10e413d811284c7) (w 0xc401b887985ca 0x1c842de885d0a26 0xf2c17b82f50aea 0x173c2c58705070e))) (q (q (w 0x1fc437687190b46 0x98c34082b70e26 0x20f418f831710b2 0x19d433e83270cf2) (w 0x1a02131c0f50cb2 0xf7c21f431f8d8a 0x1a0418d80b0864f 0x14dc2bd8013056e)) (q (w 0x112423784090826 0x19fc1ad86750cfa 0xb2e1ef82ca8637 0xc6c009847505b6) (w 0xd6c1be86870cfe 0x14dc2bd868305f2 0x105a18dc6750cfa 0x53c23ac4d50362))))) (q (q (q (q (w 0x9bc2f7831b0816 0x148c40780a50532 0x1f6435f858b0e0a 0x1a0c17c87130dda) (w 0x1a1c16d86750cfa 0xe841ce839f06fa 0xc6e07a868504c6 0xd5c2bdc32d0931)) (q (w 0x10cc1ea858704e6 0x11243f38681056e 0x203e09084048fcf 0x9cc210875b0512) (w 0x128425d87ed0d9e 0x162411a82310466 0x1fc42e787e709ee 0x1a241d1862f0736))) (q (q (w 0x3d434286870742 0x15ea144c2630636 0x11d4267457b8976 0x6d4118886c88eb) (w 0x1b3c250841709ea 0x6d627e85690d12 0x1f9e33981e510f5 0x66442cc23104bd)) (q (w 0x6d40e787e701ee 0xb7c17d83c90c3a 0x9bc2f7847507e2 0x10cc2bd82730532) (w 0x116434083e1056e 0x1a1433a867d0892 0x18bc1ce839f0736 0x1afc1d086890746)))) (q (q (q (w 0x162c3f885cf0e26 0x29207bc67f0dda 0x29634380e50fce 0xf4412d82f30f55) (w 0x1b3c2678409014a 0x83411884a10ce6 0x1c1407b84f70b12 0x1c4c37685690d7e)) (q (w 0xb6c18d828909fa 0x18bc1cd837d0d0e 0x98c1d086890746 0xdfc35940a581ea) (w 0x151418f40f786ba 0x16f4342867f0226 0x9ec33a867d0aea 0x9bc2f784750812))) (q (q (w 0x162c07b827504ee 0x1c4c37687190d7e 0xe841cf86750cfa 0x1d542db41b5873a) (w 0x44c2de85750532 0x1a0415b843307aa 0x19d433e844908b2 0x1a241ce839f05b6)) (q (w 0x1a0c33f86850742 0x98c0528679036a 0x1c4c35f868701ea 0x203a144c7f10b9e) (w 0x9cc210875b0fae 0x128425d87ed0d9e 0x162411a82310466 0x18bc1cd828909ee)))))) (q (q (q (q (q (w 0xe8434486850746 0x19e40da86830cfe 0x1a1c07a8263014a 0x116421b86808513) (w 0x8342ed431b8892 0xcc18d84f70fee 0xb7c17282f704ca 0xd741bf838110ba)) (q (w 0x149c38c85cf0b16 0x13f438987f10dda 0x6d4341828904f6 0x196433e80a50cf2) (w 0x1a241cf839b0d0e 0x29607a82630742 0xb6c07ac4590599 0x3c0e2811a836b))) (q (q (w 0xb8c1fb84d50266 0x9bc17b840f053e 0x170433a867d0a82 0x8843ff400f8d7e) (w 0x103c0d785750216 0x1f1c26784e50276 0x3c2c883290946 0x11240da86890752)) (q (w 0x19ec32c86750cfa 0x1fc438f86bf0736 0xd1c18a86ed0b16 0x1c641ae836100f2) (w 0xb7a08dc27b0e26 0xc42099c2d705a6 0x9c423d847d10b6 0x6fc267840910ae)))) (q (q (q (w 0x1a1c27b84f10942 0xd4028851c838b 0xc3c17182df0c3a 0x196433a847b05e6) (w 0xfbc179814480a3 0xd4008851c84c7 0x98a008c2e305be 0xd7403c801100a2)) (q (w 0x196433c827b06c2 0x102420785770cea 0x71434484a3099e 0x3c2c88329090e) (w 0xd1c03c811b0266 0x1afc2c5835d06c2 0x9ec38986ed0e32 0x1a1c16d86750cfa))) (q (q (w 0x3e33c839b014a 0x42409d84170d9d 0x171c2f88475036e 0x1c4c35f85370aea) (w 0xb743d8840080a3 0xd74084c41f04ea 0x1441a2834704e6 0x19fc23386750cfa)) (q (w 0x1fc42e787130e32 0x87c0f1810a8237 0x1fb412d825d0352 0x5fc0cc81970ce6) (w 0x10d210fc6590cfa 0x6240ae81fb0916 0x19c4339825b03c6 0x13d41068227045a))))) (q (q (q (q (w 0x133c26a87ed0942 0x87c24184090842 0x15d42a385ab075e 0x19d433e85370ae2) (w 0x137430e84670736 0x107c13a8400843f 0xd141a3827306ba 0x121c1f2821f04c7)) (q (w 0x117c22c86810236 0x149c2b4867f09ba 0x1c4c35f871909fa 0xbcc22487f10b9e) (w 0x1f2c3f286c48237 0x87e138841f0fbe 0xd741b080790651 0x1a0421982dd0513))) (q (q (w 0x1a14089821f0162 0x87e17984490cfe 0x87c25188630f8d 0x1c842e385bd0b1e) (w 0x1a241d285370aea 0xbd417d83c90236 0x1a1c33a867d05ee 0x3c2338679014a)) (q (w 0x173c38986bf0e32 0xcc40da411b8fe2 0x19f4028829904e6 0x1a1426e84670cea) (w 0x87e04d8602836b 0x172421982bb0a36 0x4ec20081b707aa 0x133c20f801704ea)))) (q (q (q (w 0x9cc1af835d0d9e 0xd1413583470696 0xe6c32c8675036a 0x1afc38c867f08ce) (w 0x11243f885cf0e26 0x1ffa0dac4590d02 0xc8400841b781da 0x15c413b835d06c2)) (q (w 0x9ae1d785ab0b5a 0x6d424383e504c6 0x19ec32c86750cfa 0x162c38987190cfe) (w 0xf440db845909ba 0x11d20dac6ed0e0a 0x14e420085ed0812 0x98e1ea867f0226))) (q (q (w 0xa7e190884110cd 0xc7e31d80c301c5 0x98c14f835f012a 0x10cc13a804f0066) (w 0x4cc170885d0636 0x6d4134826d05a6 0x116434081b70c5e 0x19ec32c867509ba)) (q (w 0x1c4c35f871908ce 0x11242c587f10b9e 0x1bb438283d101ca 0xca400885928067) (w 0x1e61ae836100f2 0xf7c34088550865 0x1c4c35f83150f9e 0x1a1433d87f10b9e))))))))) (q (q (q (q (q (q (q (q (w 0x107c36241b584ea 0xaec21942698162 0x87c28e82690d02 0x16f408981b506be) (w 0x9dc13e85750aee 0x19f4342807904ea 0x1c6433f86590cea 0x162c3f885cf0e26)) (q (w 0x139214fc4490dda 0xe9414f84a3100a 0x46c01986890752 0x19e41cd80a50d0e) (w 0x11243f8871f001e 0x9a421986808067 0x44c144827505ba 0x15d439085bd0b1e))) (q (q (w 0x19fc33a867d05ee 0x1e208dc6850892 0x96a134c2f704ee 0x664267867309c2) (w 0x11ec240840902fe 0xbcc17d83c90c3a 0x1c4c35f84fd0ad2 0x1c4c35f8864853f)) (q (w 0x394027831e8653 0x30c1cb431f812a 0xaec10f851c87ef 0xb8415883270d02) (w 0x137c0da835f063e 0x9f414f83d10652 0xeb408982890c5e 0x1442e385bd0b1e)))) (q (q (q (w 0x14dc2ba85770e42 0x19fc233839b0cfa 0x9a433d86850e0a 0x1c4c38c86ed0b16) (w 0xd7a14fc6750cb2 0x9d418f8263036a 0x4cc31783d105c2 0xeac16c82d705a6)) (q (w 0xe6c33d829f0752 0x1c4c35f87190cfe 0x6d637687050b16 0xa7e29b85c70651) (w 0xf441b0831f05c5 0x18bc14f82f704ee 0x1a241d683a90946 0x19f40da8487038a))) (q (q (w 0x19ec34382db0cea 0x119c33c839b014a 0x1c4c35f8719001e 0xcc37687050b16) (w 0x101409e87ec836b 0x102423e82350466 0xd7426784f704ea 0xd1c1a5862f0d12)) (q (w 0xcc0da83a7074a 0x1a1c38987190d7e 0x3c33f86790736 0x10843eb86c4801f) (w 0x6fc25d87ed04e6 0x13dc278872302d6 0x1654144403388b2 0x33c14c826e836b))))) (q (q (q (q (w 0xd7414483150b22 0x6fe34286750cfa 0x105e1398331019d 0x18ec270c0c30729) (w 0x133c43084d28a83 0x164633486728a8b 0x151629b85c70a89 0x1392042c0850e61)) (q (w 0x42c229847302c6 0x16f413f84910356 0xa0426784130aea 0x1afc2f384a30f8e) (w 0x148c3f8871f0e26 0x137c26741ab8fb2 0x9d4362428188de 0x10c40d58685037e))) (q (q (w 0x1c6432c86750cfa 0x892229c67f0e26 0x20ec12a81af02c6 0x89625187c709ca) (w 0x57408586f90299 0x44c37b84350576 0x1a042258473044a 0x196433a867d08a6)) (q (w 0x1fc438f85cf0d9a 0x16f434187d90a46 0x15d42a1855d0816 0x102420a84130ae2) (w 0xeb41d483a50502 0x1c4c35f86750cfa 0x1c141e887d90a46 0x53634182f90dda)))) (q (q (q (w 0x5fc12a88590ce5 0x114e16c828188e6 0x73c0db862f04d6 0xbe432c86750cfa) (w 0x9aa2c9c68901ca 0x196433a867d036e 0x117411987ec84d7 0x1656250856b09ea)) (q (w 0x16522d6c0c50e61 0x72433784050242 0x9d418f835f091a 0xb4c099862f05c2) (w 0x1024135839b0756 0x19ec2c986cf09aa 0x1afc38c84fd0aa6 0x1f64291858b0e26))) (q (q (w 0xbe4376870507a2 0xab420041338d12 0x1e41ef8275106e 0x196433a81330d0a) (w 0x1bb42c587130e32 0x3c0a6868305f2 0x4ce05286870cf2 0x10cc18f848906bd)) (q (w 0xb64169862f05c2 0x164c367826b0756 0x173c38987190cf6 0x1f64291858b0fe2) (w 0xbe4376870507a2 0x15c42d583ae84d7 0xb4c13184328757 0x19f40db83ab05b2)))))) (q (q (q (q (q (w 0x9a403c82750cea 0x19fc099868104d6 0x1afc38c86590cea 0x162c3f885cf0e26) (w 0xbe4376870507a2 0x19e4007814d0d06 0x1e2099c0a50d0e 0x53c2e1835d0912)) (q (w 0x19d409983ef04f6 0x19e405286870cb2 0x1c4c35f871905f2 0x3c34186ed0b16) (w 0x123c1ea84008267 0x18ec3d48396829b 0x1c0c202875b024e 0xc7c20482e10562))) (q (q (w 0x33436784cf04ea 0xd2c317835d06be 0xf4409983a7068e 0x1c6435f858b0e0a) (w 0x1a0c17c87130dda 0x19ec3438679001e 0xc92007c39b014a 0x1f6248848f00fa)) (q (w 0x4ce19b870f019d 0x1cc414980210809 0xe441ca82c9018a 0x31c39842638e9a) (w 0x9ae1c883970672 0x98c1f284010526 0x102414d82df0562 0xa7c267829905ee)))) (q (q (q (w 0x19d433e84870946 0x1bb42c587130d7e 0xb32131c3ef08ce 0x98c34283370266) (w 0x3c1cd868705b6 0xe941d480a50cf6 0x96a099c3ad0c5e 0x42c11084e502ca)) (q (w 0xf2430e885f03be 0x196433e82f305f6 0xb7c01a82c082cb 0xfc41eb803585c6) (w 0x160c2c7816500fa 0x103c2b885750e42 0x128c26784090822 0x15a433a867d0f8e))) (q (q (w 0x1c4c35f85e709fa 0x1bb42c587f10e3e 0x189203ec3a50752 0xcdc2a041658d8e) (w 0x8861d6862f0736 0xbe414f807d0d05 0xea433a867d05ee 0x19fa131c4a3074a)) (q (w 0xd6c343813300fa 0x19ec00782210d0a 0x894239407d814a 0x6ac2b8844b0aba) (w 0x1f4341814f0826 0x128c267826307a2 0xea41d282210d0a 0x196433a867d075a))))) (q (q (q (q (w 0xd6c052867b0d0e 0x1c4c35f86cd001e 0x1bb438287f10e3e 0x9a03ec7d90a46) (w 0x2ac02a828b0056 0xfe408a863b0f52 0xf4417d82dd0c3a 0xad41cb83ab036e)) (q (w 0x123c21984a50562 0xa642c3867f07ae 0xb3418a832b04e6 0x112422c868107ca) (w 0xb6c33a867d038a 0x1704007839b0d0e 0x173c38986bf0bce 0x1a2437687050fe2))) (q (q (w 0x121c052867b00fa 0x18bc22983aa8057 0x133c0e78413036e 0x1afc33a867d0d9e) (w 0x1a243ec85230e26 0x1bb438283d101ca 0x102c2b980128267 0xb4c33981810216)) (q (w 0x6dc31783ab0462 0x11bc23984150826 0x129c2b584f50892 0x19d433e81330942) (w 0x148c2c5839b0cb2 0xbe41e886890fb2 0xa02009c6ed0e0a 0x215c31781cf0892)))) (q (q (q (w 0x4c1a283a70eae 0x1a0c17c83d101ca 0xe6c34384870056 0x1c4c35f800f06b6) (w 0x1f6429186ed0e0a 0x4e052807d0d12 0xae20486fd0599 0x19f42ba85f108ea)) (q (w 0x1a2433d839b0cea 0xd2c01584ce8267 0xbe417a86830266 0x1a1c16d82f305ee) (w 0x1a1419b86890736 0x2ac31d402b8cf6 0x9d43a883688267 0xac4022802b05be))) (q (q (w 0x1a1419b8391072a 0x1afc2c5807d0026 0x3c1cd87130dda 0x97a007c0a50cf6) (w 0x4e10686730332 0x128c27387e1039e 0x8ac338402b8f8e 0x128428e84f50296)) (q (w 0x19d433e85450aee 0x107c0a640458cb2 0x1141a284a504e6 0xb7433f8437043e) (w 0xd7c13a827b04fa 0xb34317831506ba 0x112422c8681036e 0x18740158689038a))))))) (q (q (q (q (q (q (w 0xf2c17b82f505f6 0x173c38f870501ca 0x1f2438c85e70d7e 0xb6c38987f10dda) (w 0x19e4052867b0d0e 0x121c00787610d06 0xed40db862e808b 0x1874015868900fb)) (q (w 0x1c1407283cb05f6 0x1bb43e486bf0e3e 0x1a1c02287130fe2 0x1d8434180a50cf6) (w 0xa64422402b801e 0x16dc0b381af0276 0x138c27384cf09a6 0x19fc34386590cfa))) (q (q (w 0x1b1420f8416808b 0x9d425581be829b 0x1a1c1ef814d008a 0x19fc34286790cf6) (w 0x6bc28f40458d06 0x133c09d85cb089e 0x1b3c19484e309ce 0x1fc438f87130d7e)) (q (w 0x13540f186728277 0x11ec24084090332 0xb74219844f0216 0x16f42c781130512) (w 0x12ac08d85750e42 0x114340813b095a 0xb6c32c86750cfa 0x1a0c33c80a50d0e)))) (q (q (q (w 0x1afc38c802b0ec2 0x1fc438f85cf0e26 0x187417a82f705e6 0x1bb438283cb05f6) (w 0x94c0094045801e 0x1c7c36784e7039e 0x6d2009c0e50fe2 0x11413d80130956)) (q (w 0x29434386750cfa 0xac3b086830cf2 0xbdc38987190f92 0xf2c17d861d05ea) (w 0x4e00786ed0e0a 0x2074022c7fb0eb5 0x1afc36784cf0812 0x1124084413b8e26))) (q (q (w 0xd24278835d04e6 0xd14340813b0942 0x19f433f80510066 0x1c4c38c86850cea) (w 0xbdc17987f10b9e 0xf2c17d861d05ea 0x1a0c34486ed0e0a 0x215417240338ec2)) (q (w 0xc540db862f063e 0xcc13d835d06c2 0x162c38987190f92 0x4c344807d0dda) (w 0x1a1c33c802b0f92 0x4e00780a50cf6 0xeea015c82302c9 0x1f22019c795018e))))) (q (q (q (q (w 0x13ac23d40518056 0x4c007805080fb 0x4e41785b8801f 0x2963e58271019d) (w 0x33c16482710065 0x128c1c14033866e 0x426076862e818f 0x4ee1ef8833064d)) (q (w 0x28c061805501c5 0x3c4312862f0c3a 0x18ec072882301da 0x100a02ac7030ce6) (w 0x1bf20a6c407054a 0x9720a7c2a9055a 0x2241a041658ac2 0xab43ef4167872e))) (q (q (w 0x127405b87168357 0x85439741c5872a 0x89615186c4843f 0x18940ee81e50b21) (w 0x8ae13d835c83cb 0x95a12fc31506b9 0x12ac42681e30306 0x98e27484e7095a)) (q (w 0x1f7a13ec45108dd 0x1dbc12c4281883e 0xfdc31742898d9e 0x202c23d83ad0876) (w 0x9ca145c41d0a9e 0xa7e007829386ea 0x1c0c33988050515 0xc54270428b8c76)))) (q (q (q (w 0x1c641d6835d0c5e 0xad613d87130f92 0x9241e887b30025 0x1c0c1798673100a) (w 0xa7c15a867f0516 0x3c1ad863b05b6 0x67c04c85148027 0x19bc3d986250ac2)) (q (w 0x2014124837704b6 0x1a2431d87030ce6 0x109c241817f0d0a 0x1a2400982a9001e) (w 0xf42009c63b1036 0xbe4369428b8e0a 0x4c15ac683053f 0xa4e1bb82928027))) (q (q (w 0x3c160c8230c4a 0x38c051808485a7 0xac416482e1009e 0x18940618395072e) (w 0x39407680ef0c5e 0x4a051c7ff010b 0xddc139401385a6 0x3b4312862f0766)) (q (w 0xb4e38186731046 0x3a16ec3b304e5 0xb4e1cd87c905a6 0x150c03040138026) (w 0x7440ae80618a66 0x96412d8037026e 0x155c2b481fb03fa 0x19bc0cf87f109fa)))))) (q (q (q (q (q (w 0x201412282490ce2 0x196433e87030ce6 0x1a24218863b0d0a 0xb84411881485c3) (w 0x1b441e742e1801e 0x4c170867885c7 0x11ec26086b48027 0xb8622c8771083a)) (q (w 0x171217dc00f056a 0x109c3ee87d102fe 0x8340b582730fda 0x13dc22084c10986) (w 0x7f218fc4590ee2 0x19c4337819f0426 0x8fc12282490ce6 0x15a418f87ea864b))) (q (q (w 0xf8c37684fd0e0a 0x21217dc00f05f6 0xb8434182f90b7e 0x3c31d87030ce6) (w 0x6dc3fa8156810b 0x10fc22082c902d6 0x28a0b5c45909ee 0x1c240b5868305f2)) (q (w 0xbec04283e30fb2 0x1bf2042c67b0c76 0xbcc17c8683084e 0x28c0db83ce8147) (w 0xed431786ed0e0a 0x4c042839b0eea 0x11f2009c67b001e 0x43409e808588c6)))) (q (q (q (w 0x100c12480250252 0x10620b5c41d0802 0x5ac15a42e1907e 0x20b424a42b5801e) (w 0x19c4337819f03fa 0x18ec40282450492 0x123c26f843285f7 0xe541cb83150562)) (q (w 0xc7e1d6862f0186 0x1fc42f3855705f5 0xca633f83d70e26 0x1a0431d867b056a) (w 0x29c33c42b58d12 0xf9415a86848683 0x5ac19442b58026 0x18ec00782f90d06))) (q (q (w 0x71a1adc6890d02 0x19bc245811504aa 0xbec20184e50ce6 0x18ec402823f0492) (w 0x148c23784730812 0x14842f385570e3e 0x112c38987f10fb2 0x1a041c1c68305f7)) (q (w 0x1a2431d800f02d6 0x1a24340832906b6 0xf9433d8685056a 0x9409442b58026) (w 0x100412487390653 0xb321adc41d0806 0x174a1d3c495062a 0xac43b643af848a))))) (q (q (q (q (w 0xece1ca8397062a 0x1c4c2f383af074d 0x1a0c1ad867f07ae 0x1a0416d82f305f2) (w 0xca4200435b801e 0xd6c36943298806 0xd6e33d83e50d0a 0x118421481f309b5)) (q (w 0x13c411981730fda 0xc5424984a109ea 0x189407683950c5e 0x208c1d786730f52) (w 0x179c31d823f00aa 0xd6c342800f0e26 0x4c33d863b056a 0x9ca009c67b05a6))) (q (q (w 0x73c26d42b586d6 0xd6e213827285a7 0x55a15ac36f0569 0x108c20040438086) (w 0x5862118160874f 0x202a1fbc3a50795 0x10a208c4010546 0x59c1c840438416)) (q (w 0x117439f84f682cf 0x82c02184468417 0x85412c4043872e 0xb8609c82e08417) (w 0x96a20cc0c50729 0x135c41c4451842a 0x79c26d44538812 0xd1c2bb41e78986)))) (q (q (q (w 0x122615a8678868f 0x1236261822709e9 0x19cc31287d50cdd 0x1fb441881f303d2) (w 0x11bc204840089c3 0x148611a84f68a2b 0x130c3f6453388ba 0x189404c866e8a87)) (q (w 0x1fb22a7c1e903e6 0x14722aec233046a 0x19c40fc814b0646 0xe7c1ce87f70aee) (w 0x10e432c86750cfa 0x12220fcc4330892 0xe84342800f10d6 0x157427a43238026))) (q (q (w 0x12261cd83a30c5e 0xe6c1d185330c5d 0x15c62ae84f88a67 0xe6c1d184490c5e) (w 0x176417c876108de 0x107421286cd0d06 0x1a24009840909ae 0x1a0a2b9c00f0646)) (q (w 0x160e17982f90dfa 0xdcc31288230da5 0x15b22c1c583001e 0x1d404e8277017a) (w 0x169c1af835d0712 0xe7424a85e90c26 0xc7443583d5073e 0x19c42c186790822)))))))) (q (q (q (q (q (q (w 0x9241d782450cde 0x196433a867d0c76 0x1a24342801305b6 0x3a03ac5730646) (w 0xb6c2084277856a 0x1d603a83e50ae6 0x1d22c7c2f30905 0x17943f8407584ee)) (q (w 0x104418e83d5092a 0x18ec1d785830cf2 0xb6c03a82b70d02 0xc8c34486850026) (w 0xc7411540758ae6 0x8ac13b86788457 0x1d433f86ed0c26 0x33a009c6850026))) (q (q (w 0xf7c151841106c6 0x2c416540758d8a 0x1dd4409422b8846 0x1212191c0b10597) (w 0xaa414043638326 0x17840db828a8ae7 0x157417c84530c5e 0xa2e20e84250d06)) (q (w 0xdcc31288230565 0xbd43164453801e 0x217425982e505ee 0x169c13d82b70796) (w 0x1a042d8858b0c26 0x33c36686ed0cfe 0x196433e82ad083a 0x1d843418013001e)))) (q (q (q (w 0x114c33c883d062a 0xa6413345838742 0x19f421880cf00ea 0x121c16d86590cea) (w 0x99e41e83150026 0xdc01885bd10f1 0xbdc17a82650aea 0x173c1e5885d0966)) (q (w 0x16c42c586130b4e 0xadc36686ed0fe2 0xc5c2c182670d02 0xe842298679107a) (w 0x121c32c86750cfa 0x105c33d40318026 0x114e17c884e84cb 0xf8413d825f0931))) (q (q (w 0x114c341841d0cfe 0x1b3437685d90c26 0xab426b82650d02 0x4c018800f0812) (w 0x1e212fc2770cf2 0x1d842c58613074a 0x99617c827b0dda 0x33c1bb86150c49)) (q (w 0x185c1ae8361062a 0xb6c03a867f04f6 0x9dc33c8013001e 0x9a417044b384be) (w 0x1d841fb84730752 0xbe4225845304ca 0x162c36685d90b62 0x4a2132c6ed0c26))))) (q (q (q (q (w 0x136c0f581f300aa 0xb3441184970c4a 0xe6c03c8275080a 0x19d41e583d107ee) (w 0x19ec24382db0cb2 0x11ec434811a83d7 0x10440f582f305ea 0x121c16d867f0ae6)) (q (w 0x1e208dc6890cf2 0x1e0c27141eb87ee 0x9a617986cd0c0a 0xbd413483a50369) (w 0x126425081eb05ee 0x9ec1f0835d062a 0x994341811b07de 0x16c42c586130b9e))) (q (q (w 0x1a0436686ed0fe2 0x9dc33c825f0966 0x19d433e86890062 0x4c24384cd0cb2) (w 0x1b6c1f94031801e 0xd7424d859b07aa 0xd3c19f827b0116 0x8ac067867f062a)) (q (w 0x12d416d8409055a 0x184c07b411b8cf2 0x9ec37682670b16 0xdf408d80750cfe) (w 0xb6c009800f0062 0x1a0a07bc2770cf2 0x99c07b839b0ee2 0xc400784b50236)))) (q (q (q (w 0xdf413b86790026 0x1614136803481ef 0x1c9438d801100f2 0xf2c30785b1012e) (w 0x11740de84e08023 0x441cd881309ea 0x136c03a867f04f6 0xddc15680a30c4a)) (q (w 0x19e407b867b0646 0x196433a843104ee 0x3c25a848705b6 0x1f22008c0130062) (w 0x1d600780358582 0x1c6c0e487f906bd 0x3bc12c85610e2a 0x153c0f486250cde))) (q (q (w 0x20c43f6867303e6 0xa2c26d81cf037a 0x204c27a820d02e6 0x19e425a80750736) (w 0x3c0098031056a 0x9ec2be849880eb 0x19e403a867f07c2 0xc425a8011056a)) (q (w 0x13ca007c00f0026 0x17d424c401188be 0xc61ef81608027 0x18ea03ac2b10b5d) (w 0xc541cc809781be 0xf342d8871b06ba 0x3de14684008147 0x1b8a08dc0390f15)))))) (q (q (q (q (q (w 0x1e6c2784161869e 0xe141798074836b 0x184c2d383cb06ba 0x19dc36686ed0b62) (w 0x7a618e8075801e 0x18ea0f5c05d0c75 0xc541cc822b8f52 0xbac00f827506ba)) (q (w 0x9960b6815684bf 0x6260c485310a8d 0x99e02b80530e61 0x123c24a81ad0961) (w 0x15d42f785bd04fe 0xd4c37141ad84de 0x734094426986b2 0xe441998266839b))) (q (q (w 0x9ca0b3c2ed02ce 0x214c139426d90a2 0x5c13042778eea 0x18ea130c35f06ba) (w 0xac33c40e181c2 0x19ec34281e90f92 0xfe01f82ec8517 0x178a160c2c7088e)) (q (w 0x1b9418a85b107aa 0xaa43cd88470796 0x334146866105e6 0x1a14251800f0cee) (w 0x3c33b82c30d0e 0x1e6c3c986e285b7 0x1dd402142e18552 0x198417583e30506)))) (q (q (q (w 0xb6c34482e10586 0x58216dc00f0cee 0x20943ff416186aa 0xbb413a80a305c3) (w 0x19e4007867705d6 0x19dc16187af0147 0xd416d82f5801e 0x1b1c36142db8516)) (q (w 0x19dc161866102c2 0x128c30442f7801e 0x10fc22484590d12 0xd434382f707c6) (w 0x19dc14582c30d0a 0xa2c17a82db001e 0x1b8c19c81ea8517 0xbd6044884885b7))) (q (q (w 0xbde16186e3072e 0x2241ae81eb0ddd 0xb0c3718397062a 0x198433582ee85f3) (w 0x19dc1458323851a 0x1eb4344433f801e 0x10241bbc4cf0946 0x1afc007867701ee)) (q (w 0x1a1434383cb0b66 0x1b94139847705e6 0xcfc1558035051a 0x19dc14583e501ee) (w 0x2a43f1433f801e 0x9cc39881290656 0xbbc15682c5003a 0xfde09f828d0cc2))))) (q (q (q (w 0x11dc35f837704e5 0xaac1e586e50b66 0x102419f83f705e6 0x1a1c14680f7080e) (w 0xa2c1f28685006a 0x19ea19fc00f0cee 0x19e405181e983d2 0x1ae409440a38d0a)) (q (w 0xbbc09f801d104a 0x4221bbc4070802 0x1c0c1ca8673018a 0xd743988775062a) (w 0xddc13a8291050a 0x181430980c70d12 0x1a0c3e486cd0dda 0x7a400786770d02))) (q (q (w 0x743fd8128818f 0x10041778109827e 0x114e0078677080e 0x17e438f880509cd) (w 0x1f7c2518409099e 0x32431d44b38d12 0x12cc3ba839509c3 0xa1439882730666)) (w 0xb1406384530522 0x7a400786770146 0x28e34283e50cf2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,98967590600839),(4,98967590600843),(5,98967590600851),(6,1116972981198831736),(7,95666102321231),(8,1139544862318100653),(9,9003105606939157643476),(15,114363102478471),(16,118211594215559),(21,14429831201),(23,109412682498185),(24,9187573052624927908041),(25,623995230714338377843613221003),(26,1121491973317574748),(31,936862535503929483),(33,76473229078274415552708782),(34,105564794200121),(40,968369585986977884),(42,120408201289761),(46,113810124980367),(48,262473513392650549699564290058),(50,1058466323049865370),(58,52592995943108187360256082),(60,3813882065134348640283093646355903765662941218),(62,9335156015712461103312),(66,9298244509318241452204),(75,11678212239),(81,40213893528333943002043668269724581980),(82,76171477315286115515252910),(88,1094505017351143598),(102,72544035462848368903880798),(103,1094503916161794222),(112,11678179471),(122,76473450488742895968469198),(123,1044962122311327951),(128,1035927981128999046),(129,94018043199622),(130,810746350761476242),(131,124804368777350),(132,128104782946447),(133,14905419600110310195234),(137,194621209362531),(141,2028463814962558657141726528421931),(142,1324114368224616454),(143,1085494517078286505),(148,819750800968704134),(149,837769598330101906),(153,118209178165383),(157,9298253519816232853706),(162,9150670557827942711496),(166,127008761258150),(167,139104396075209),(171,837765199746654346),(172,1053944578930204810),(176,129207314849999),(178,15200693613226860347424),(179,4908887883897574577143220933083281),(181,623997044324487282064853680287),(196,277328793864097631546246447120),(211,837771247731761298),(213,1135039612953690313),(214,4125806661722910743014263376529046391998709826),(218,139104597410001),(219,11677212701),(223,56829263616899603234751989685663924294),(226,777500098112323837167787278395),(230,833261599850815622),(242,95667713155129),(243,1139547610493149365),(245,113811131613327),(252,276899940508884174517193856664947793233092460054904838),(260,826976288808761382545797021775),(261,96718788498638895130804256),(269,1532078),(271,38690238337060664039047200),(272,8966104026350414176349),(274,1094503917638443209),(277,120408201453702),(303,846817183234601899826707415127),(304,846849518089057877544720253000),(305,34714232180086052712446159812967899255549509206050),(306,1067455377946534026),(307,932340790176391311),(308,1103511116020621519),(309,66499000721093871629738118),(310,9335174029561348980936),(311,14794739153262386675778),(315,1139547610761879752),(318,111225898334040836526440525),(319,194620672491619),(320,9298244509318174605513),(324,6490997537324055928356929943306272),(325,8929282573253957369948),(329,2039961),(331,70730646931632093585334472),(335,576522881019273248),(339,1121528813870252208),(345,8389353504),(346,2040023),(348,1139544860908822701),(351,7343049349592778218679346689310795),(352,1058470171206344843),(357,9335174031210750632136),(358,1053963273782313166),(361,136905574121529),(365,71032509456158426003783823),(366,121510733349021),(368,113811131588641),(369,576512435524599840),(378,8080624278169261031579),(379,8670960626971994349742),(380,846822019380656262056742994007),(381,21102950172657218878247374696919375796262782238753),(393,120410819150026),(397,109417121813123051345756202),(399,503678055072470576503757586962286996373597),(401,8634116677871190278351),(402,11585338992043653046298),(403,1094504467595583690),(404,8560329705972183711912),(415,73148535450816704869548124),(416,783713756471517270),(419,123314123368387317909225538),(429,136905372803284),(433,8892393620597372199057),(435,7933050325029493072014),(443,69823804947928686792130593),(449,21925100603685791968719121047225802832530335465505),(467,1121523315976511686),(469,2515266406971510306941989988876316),(471,95668182868019),(473,7505387898412236316570225952514146),(489,36574175471424533805924369),(492,11806479192865622130736),(493,133606434996398),(494,1693419988129865753),(496,15705358563),(497,16242229475),(498,16242262243),(507,576949881853712245505601683623),(518,13577380161132188983369),(520,1044962122311319758),(523,1094503916765773998),(524,990912328638898323),(525,13282196226605859799080),(534,623996742093045890855978270920),(546,1139544861982810325),(552,96718788498638895130738720),(554,13429788191944845393964),(555,13429788193594314162220),(570,931043344366755122988932989012),(580,9335151475274898186331),(582,1139547609687875765),(599,13724918087124272185396),(600,13724936103172250435636),(624,120408201453715),(638,28992077918),(649,14351864145614343323654),(650,911193692718942731579859763280),(651,14499438098204019736582),(652,14315123789751604543522),(653,14942159955973048975366),(654,15089733908562725388294),(655,15089887040847405711394),(656,1139540462862180509),(657,3481969),(658,2842939),(659,3547451),(660,4169450606599028310096),(663,3318043),(664,14499591230488700059682),(665,9335110942878587396187),(666,14794739135668052885538),(667,14499591248083033849922),(668,3187043),(669,1139547611231699122),(670,3186983),(672,990912328639037597),(673,9335174032306101125288),(674,511805949951482805687534735418538844553282),(676,3350833),(677,1697955469567909910),(678,35063091961344752762634262),(681,3547447),(682,3383611),(683,3416379),(684,837749804301860922),(685,4722789854223926706202),(686,1139514621251879069),(687,1089951383434608754),(689,119861130018911),(692,3547457),(693,8707854090374562619507),(694,2028448957264014187361744988487686),(695,3187015),(696,76473561164703735578165405),(697,1135039612953878729),(698,14942313105852063088706),(699,15052993570294320398402),(700,702641815480746012),(701,1139544311555875029),(703,74962256289185969814274142),(704,3187019),(707,1085494518957662409),(708,1099008063128182875),(709,3514703),(711,132506721845329),(716,936862535235518480),(718,4722789853673566847002),(720,3383643),(721,3416411),(723,3514715),(726,8080457616942011859078),(730,4888578235984805069650386009964636),(733,1099011915446534354),(736,3449191),(737,594280738511653838059383537734),(738,96721149902591346377883680),(742,16980476104),(743,3416427),(744,3481963),(747,96718788228419618752167965),(750,38690238422652149052342320),(751,4464634545523806453830),(754,3416435),(755,3449203),(765,15200693644017011580984),(766,1896085819988279400),(768,4722789856972772933664),(771,594281947437473454887313047612),(773,6937198175252429424169587458105426),(774,1585329197549879313),(776,15200693646216236204092),(777,3514711),(780,1950089428668399638),(785,684627416971264024),(788,1116976274834137143),(796,86871217619078),(813,133605831123122),(814,819735405792378934),(816,1040449725382910154),(850,14362468447),(856,1504246261309063238),(859,113813011112078),(861,86871016267871),(862,15975456864322661515296),(863,3449209),(864,3088705),(865,136353670635672),(866,1094503917638443206),(867,1761433),(868,1697927434571743264),(869,1053962173532463302),(870,27717009502),(871,576527280542302264),(872,23690477662),(873,70375053066272),(874,1139547061408858332),(875,131951999713361),(876,2028448957264014187371642338213922),(877,3481959),(878,1914086473058533414),(879,576527279736995896),(880,4722789852024635015190),(881,1058466873409683663),(882,9150666051479267770566),(883,116562125701262),(884,139104596893867),(885,116562259992721),(886,28723642462),(888,41210936219626017624635148325777760338),(889,14631026783),(890,11437526296992653131814),(891,594281947437473454887581499466),(892,14020088512500382261301),(893,2332712332674627857776404397793306),(894,1139543212648366288),(895,1139547611231568050),(896,1139543212648317130),(897,193),(898,3514721),(899,2892097),(901,1139544862251368668),(902,12886196353),(904,76472675527300427052908684),(905,28186771550),(906,3383607),(907,1414228693312036890),(908,3449175),(909,3383639),(910,1012672734756945604285477224482),(911,3416445),(912,14315123807345938333762),(913,1094504467595583658),(915,968388282987126926),(916,1085494517078237350),(917,62871780463815627778539664),(918,990912328639307915),(919,4722789856972772868128),(920,95667310641286),(921,14362591327),(922,1053929181941653603),(923,1089999763288154211),(924,132505111175335),(925,9150670557827942449320),(926,16174882992),(928,131955691233424),(929,309517654766519300482801418300),(930,37783396492999086157127754),(931,3383667),(932,968388282986643591),(933,3039601),(934,120410953375944),(935,13872528070709923864632),(936,118209178165386),(937,309521583996834513707028054072),(940,1135043456143368307),(941,864791195691196473),(942,132505379938511),(943,8523328116589763641482),(944,576522881019379791),(945,1058466322848465038),(946,129207784038539),(947,1139543212648317098),(948,13825720415),(949,129206240657503),(952,1139544862318485724),(953,864777997994369079),(954,139103053766856),(955,136355885498548),(956,113810057846923),(957,11585073225236054728730),(958,14631157855),(959,1950091627960090666),(960,1085497268072218825),(962,132506722107441),(963,1139545411738575036),(964,134156726853715),(966,114852675792884724251983932),(967,1572928),(968,1040445877025054862),(970,1094495120404332698),(971,114363102093451),(972,1810632),(973,1810641),(974,968388282987135177),(975,113812943978638),(976,2007240),(977,968389382498336903),(978,120410617741466),(979,8634112159971199967296),(980,986383986577334406),(982,16980476117),(983,114907555807324),(985,819750799894126649),(986,13825851487),(987,4722789856972504432672),(988,7637843847213575487627),(989,3023201),(990,1094498968963555482),(991,1058466322915647686),(992,118211594494102),(993,1098981125093302363),(994,76473561196239931173388491),(995,4722929499351238295608),(996,70375053164576),(998,68725584314442),(1000,1085497268139204777),(1001,13356005721448725102666),(1003,132506990485703),(1004,28455207006),(1005,118209782333591),(1006,132506990485680),(1007,1135039612953886928),(1009,1040449725517127830),(1012,576512435189071942),(1014,98967724851368),(1015,576512435188973590),(1016,27918336094),(1017,576529478088654877),(1019,9335115453625107456091),(1021,1499310),(1022,1121523315976364201),(1024,113811131605135),(1025,8855378521515581882511),(1027,968389382498762887),(1028,70126220951341723301773511),(1030,127006881423399),(1032,936862535235461255),(1033,1139547611231781084),(1035,11677212689),(1036,11678122017),(1038,1085495067505336465),(1039,133604756594787),(1040,9298276039463033012434),(1041,11677212697),(1042,932340789974409249),(1043,720663361889615895),(1044,145657470096019569166547312004427082432546),(1045,1062977069368328304),(1047,15975456864322930016288),(1048,1121502422503899308),(1050,9298240006267967594703),(1057,9335137998015014060238),(1061,76472675527300427052957844),(1062,20771479616325677961960456857401491490),(1067,9335169527061367455956),(1079,139103053611165),(1080,1139540461520126109),(1081,12766061181414587195474),(1082,57494040027610030316901101398695575643),(1083,118210788769875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c2b587750d11 0x31e2048477099e 0x28a0f4c2e70721 0xd4343833f0f5e) (w 0x1d4443b40a38516 0xbbc1588041070a 0x57421a433f85d6 0x4c4085844d08e2)) (q (w 0x129c26a83f50aea 0x102c18082ff094a 0x19d433e8683019a 0x17dc2ec83d70cb2) (w 0x173c38985c10d9a 0xbba226c67f0fe2 0xb861e582f305c2 0x10d416880390ad9))) (q (q (w 0x103c23d84490866 0xc6419080150812 0xfe41ae836107e6 0xbcc22682e104ea) (w 0x14433c87c90796 0x19dc32c86750cfa 0x1b342d883d7001e 0x1c4c2e086ed0c26)) (q (w 0x1a1c33f87f10b9e 0xa2c05186850d02 0x8b43f64039806a 0x9c41dc40a3845e) (w 0x6040c1851e8517 0xb4605184f48303 0xbb2170c0b110e9 0xcec3e682670562)))) (q (q (q (w 0xcfc14180cf062a 0xd8614280ce867f 0x1cc4067833504e5 0xe12207c291050a) (w 0x12ba226c7d30f12 0x9ca229c5750be2 0xf7c01884a58af6 0x38607086e68063)) (q (w 0x12ce14687e306d6 0x1a1a273c2750fd1 0xc5403a4035806a 0xbb22a3c679014a) (w 0x11342a7c2b11002 0xbcc18284a10c3a 0x169c2e783cb09c6 0x1bb43f885b10c0a))) (q (q (w 0x151c340844b0d9a 0x3c33b86890d06 0x151e161813a889b 0x160408982bf0ded) (w 0xc0425587210a72 0x173c1e584e305fe 0x1b343f885b10c0a 0x19ec2a386810896)) (q (w 0x19f41f78051089a 0x121c00786770cea 0xd434484cd0d06 0x4dc0c342bf8072) (w 0x112c129847102c6 0xcfc2a486810c0e 0xbfc180861d0aee 0xf2c26a82f3060a))))) (q (q (q (q (w 0x16c42ec85f70b4e 0x33436686ed0956 0x19dc33a867d0566 0x1a0c33f840b001e) (w 0xcc2d683ba830f 0x1b8c403839904e2 0xce19b82c3019e 0xf8424c84a10199)) (q (w 0x61c33d83370066 0xd4344800f0cee 0x11c2019c2bf0072 0x213408584e902c6) (w 0xc041fa85750262 0xf2c26a83d505fe 0x17dc30285c10932 0x128425685b10bb2))) (q (q (w 0x1b343898315062e 0x19d433e8075019a 0x1a0c33f840b0cb2 0xbac13a81be830f) (w 0x184c1e582f305fe 0x1b3437684ab0b62 0x19ec1618683019a 0x6fe243800f0cee)) (q (w 0x13540b181370a3d 0xbfc180857708e2 0x12b425585d90bee 0x33436686070a52) (w 0x61c0df86810896 0x19fc20580330cf2 0x19d433e8689057e 0xd434180390cb2)))) (q (q (q (w 0x61e15686e48067 0x6fe14683df0d8a 0x4c18a82710c15 0xa1417042538932) (w 0x128426784090d8a 0x1c6c2d086bf04a6 0x3c33b85b10b66 0xf7c1be84cd0cf2)) (q (w 0xb04207837684a7 0x94c1e683cb05e6 0x94e007867707be 0x11d4234854f0865) (w 0x9bc29c85ef0226 0xbfc180861d0e42 0x173c1e582f3060a 0x1fc418b85b10bee))) (q (q (w 0x94c34080750d9a 0x1a0c24386750cfa 0x3c33b83ef09ba 0xaac17540758cf2) (w 0xb0c20b82850d8a 0x9be40684d484a7 0x127415fc0870729 0x1cc425d82e18662)) (q (w 0xa14162877504e6 0x200417782ed0522 0xf2c17983050c3a 0x14403a867b0da2) (w 0xd4341800f0cee 0x1d6a019c0390066 0x17dc26a80758e06 0x19fc20587fb0d9a)))))) (q (q (q (q (q (w 0x200417743178d06 0x33440f85c2867f 0xd40198316819b 0xc5e0e781c68067) (w 0x99c39882c705d9 0x105e25b84988777 0xf6a226c34f019d 0x1f7a1edc6c5050a)) (q (w 0x11d61398309084e 0x1732271c3090f39 0x16e2294c459029e 0x50424145498d7a) (w 0x1cc400e84068a9f 0x77413781ca8adb 0x25431d80ad0cde 0xde2056c28d0fc6))) (q (q (w 0x2941ed834f055a 0x1b2c15f8266814b 0x127424c83fb05de 0x9be1ab8355069e) (w 0x1874137857306f1 0x29605287df102e 0x2062137c44d06f1 0xbbc4128673103a)) (q (w 0x16ea15fc2a3055a 0xde41378357069e 0x19dc3e480a5057e 0x13340198039001e) (w 0xcc2da8051006a 0x1a2401a800f0cee 0x29614186ca80a3 0x103c19a856d05dd)))) (q (q (q (w 0x33c1ef82c104e6 0x10b40a2426f828a 0xf6e1f084a48583 0x13d2137c45904dd) (w 0x2841b4440f876e 0x10b617782670676 0x9bc216828d07b5 0xc3419f43db861a)) (q (w 0x18bc0dc840e885b 0x117c0cb81b70fda 0x12641fd847b0906 0x21ca1fdc4bb093a) (w 0x19ec2cb82ed0b46 0xcd4198835d04ce 0xfec1f04335862a 0x9cc25d83350932))) (q (q (w 0xf6c33c842d04ea 0x189430e830d04de 0x13343e48823102e 0x1272137c00f0cee) (w 0x1fb439884bd034a 0x101422f8739003a 0x1f7219ac41f08f6 0xafc3e443db88b2)) (q (w 0xd4028826f0612 0xe400786770066 0x11bc3dd83d08067 0x101c20483f705e6) (w 0x46a01ac28d01ee 0x173c2918435081a 0xf5c3f887d90dee 0x112c00786750cfa))))) (q (q (q (q (w 0xbc201cc6810d06 0x9ac147805185b6 0xeb4317839b0586 0x19dc01983a10cf6) (w 0xd433f411b801e 0x1a041f280390896 0xe9400786770236 0xcc1d0867b0752)) (q (w 0xd634486830d0a 0xf442d8871b05f1 0xcc1cd82f705e6 0x151208dc00f0cee) (w 0x17dc1e884cf053a 0x16c4306426b8b62 0x10e2137c6830d9a 0xc24393414b8296))) (q (q (w 0xcac19c827300ba 0x18ec0618395006a 0x19dc1cd83ad0c5e 0x1a241d0867b001e) (w 0x209c1af40358066 0x1874309805901e6 0x3c33b826f0dda 0x124a079c67b0186)) (q (w 0x128c1358747075e 0x19f41f7816b0d0e 0x3cc23383e50cea 0xe5418a80350cf2) (w 0xe6c06183970586 0x18ec00786770cf6 0xea41d6862f0d0a 0x1a2401983a1074a)))) (q (q (q (w 0x173c2f2831e806b 0xb0c34083d70fe2 0xeb431780c3072e 0xcc1d0867b0736) (w 0x19fa079c00f0cee 0x1a1431d80f3006a 0x19ec11080358d12 0x5ae01986890742)) (q (w 0x1012110c33d0831 0xa44184841f1022 0xb14198873104e6 0xbba137c397072a) (w 0xafe1ae827503d6 0xbcc15f83150a81 0x1bb42d8861307a2 0x8840b586790d9a))) (q (q (w 0x18bc0078677006a 0x1a241d0867b075a 0xd0a01ac0330736 0x1cc400d87e3069e) (w 0xa3433082ef0082 0x12cc1b583428083 0x1b9c1a780ac82d7 0x16cc35f85b90aa6)) (q (w 0x1b1c312828d0d0e 0x1f8c1a786c2857f 0xb1c39880ab0d8e 0x5ac31d805d05e2) (w 0x3c33b828d0082 0x3dc21d88568083 0x1f8c1a78273055a 0x198415a863b014e))))))) (q (q (q (q (q (q (w 0x19dc01a80330736 0x200c15f416b801e 0x1040b582b50552 0x10600786770cf2) (w 0xf4430682f30b31 0x19e414686830082 0xc8a020c00f0cee 0x1b342d883d105e6)) (q (w 0x19e400786770082 0x11f409e84048083 0x116427b855d0842 0x9cc1ab84f882d7) (w 0x4fc2ae832308ee 0xf9420384010b0e 0xd41cd804102d6 0xcc33d83a30c5e))) (q (q (w 0x19e40078677051a 0x22404087e28083 0xeec133874882d7 0x135436381e4857f) (w 0x9cc1b586870816 0x19dc40082ef0506 0xbcc2fb867f001e 0x16c4306861d07a2)) (q (w 0x79633c86830d9a 0x10fc22082c702ad 0xb6e22c85330fee 0x19c1b280c10119) (w 0x1c19780910336 0x1a417681eb092a 0x9cc18382b106fe 0x14dc224858d0866)))) (q (q (q (w 0xfcc204829d08f6 0x1b2c13a8283051e 0x17942e083d105e6 0x1fc438985b10b9e) (w 0xb6c34083d70d9a 0x19fc1f181e508ce 0xe7c33a867d0082 0x18bc33c8685073a)) (q (w 0xcc01a867b0746 0x1222003c00f0cee 0x17aa020c42509ae 0x19cc24787b3105e) (w 0x157411884a10242 0x10ec27b8589041a 0x104200840507aa 0xe8c317839b0526))) (q (q (w 0x19e0c384008083 0x1c6c25085f7099d 0x102409f82610912 0x1c8420384010ade) (w 0x9cc42b82990876 0xe7c1cd86750cfa 0xfbc342831d073a 0x15ac378408d8d0e)) (q (w 0x23413886e50876 0x1c18e80330736 0xd4007867b0d0a 0xbac020808d8d0e) (w 0x1c18e800f0cee 0xcc01a86850cf6 0x10440182f0830f 0x19f426681ad0532))))) (q (q (q (q (w 0xe7c01a84dd0cea 0x19dc2188033073a 0x982020c3ef001e 0xbc20d6c7210ade) (w 0x9cc3a08801011a 0x1c6c0d682990cee 0xcc1cf839d07de 0x10433e8675001e)) (q (w 0x1c18e85b10e8e 0xbcc1e886850cf6 0x8c42e24041830e 0x139c020408d841a) (w 0x19ec3428007063a 0x61e0bf808c8083 0x10842f5847d0ad2 0x13dc250855d091e))) (q (q (w 0xb6c22c877107aa 0xe8c317839b0082 0x1a14003831d0066 0xd400786770cf6) (w 0x187413a833e8083 0xf44306835d05e6 0x1b3437685b10c26 0x1041f182db0d06)) (q (w 0xcc01a800f0cee 0x19ec3428007063a 0xf4418081ac8083 0x1b3437685b10c26) (w 0x3c33a867d0d06 0x1fb40f3812883cb 0x120c23d813d02e2 0x1c642d983d105e6)))) (q (q (q (w 0x100c13a829106ba 0x1e1209ec41d0802 0x13d4244808d0842 0x1c6c2b4826b0942) (w 0x1b2c13a835d0b3e 0x18bc1cd86750cfa 0x4f434384670746 0xe7c1ce83ef03ca)) (q (w 0xc7402083e50066 0xd400386850cf6 0x15c20f3c00f0cee 0x101c200812108ee) (w 0x133c25087030eb6 0x6b413a829b09aa 0x16cc38d86bf06ba 0x19f417983d10b62))) (q (q (w 0x4f434383ef0cea 0x117c3f641218cee 0x122413984f7098a 0xe6c210841f0aba) (w 0x79a09ec3a30c5e 0x3c1f781e50242 0xe741cf80350736 0xc7401983a30c5e)) (q (w 0xf9433d8685000e 0xaf428e41218082 0x9e403b857703f2 0xd7c1ae8495002e) (w 0x184c2d385cf0bca 0x19fc1eb86ed0fe2 0x19f402086810242 0xe7c01a86590cea)))))) (q (q (q (q (q (w 0x1c18e8033073a 0x142003c67b0d0a 0xa34019839b0586 0x4a200bc00f0cee) (w 0x1d343f180210fb6 0x101c1fb813f0556 0xa3400b83e501ee 0x5e0078677000e)) (q (w 0x5c33c811b000d 0x14614283a68083 0xa4417387390399 0x1304200840309b6) (w 0x1441368273083a 0xeac192863a80a3 0x155c1e882d70602 0x1a0c36687f10b62))) (q (q (w 0xdf426e86750cfa 0x1a1400b86790632 0xe6c18a8395016e 0x1de01a80070066) (w 0xe6c18a80970729 0x31a04bc0070066 0x25c17782f30d92 0x1a1c3428401083e)) (q (w 0xf9418a839100a2 0x1dc019839b0082 0x3c33b8007006a 0x144148822a80a3) (w 0xcc1cd8315072a 0x1460078677000e 0x100203bc4e103d5 0x1041f284070212)))) (q (q (q (w 0x139c007867705de 0x5e02880170cf2 0x5c020c2f30da5 0x1024234882a802f) (w 0xbbc224827507e6 0xf4403b843305e6 0x1c4c2d885cf0b82 0x1a041eb86cd0fe2)) (q (w 0xe441ca86e30562 0x3c33b80330736 0x1a1400b867f000e 0x10e161804280a3) (w 0xf441d982f305e9 0x1fc42d885cf0bca 0x10c34083d70d9a 0x1c01a80330736))) (q (q (w 0x19fc1f1800f0cee 0x1e0288685002e 0xbba00bc031037d 0x6b4400831506c2) (w 0x183417983010c3a 0x1bb42d8861307a2 0xe7c33a867d0d9a 0xb6c34183ef073a)) (q (w 0xcc01a800707be 0x1fb2018c00f0cee 0x5340dd8401027e 0x33c24f8499050a) (w 0xc433c404387be 0x19dc1ef82db002e 0x1c33d8033001e 0x3843e04017806a))))) (q (q (q (q (w 0xc606782710506 0x1a0c16d84970ee1 0xcec15f861d060a 0xc6179839b0062) (w 0x9d425a80cd0d0d 0x200417682ef0f8a 0x19dc341860d0c3a 0xd4003839b001e)) (q (w 0x1461e882f30066 0x13dc23d842b0ab9 0xe6c067805108b2 0xe8c3178035000e) (w 0x25e1e882f30066 0x37402e807f01a5 0xb1c31d804b01be 0x9d417782eb1002))) (q (q (w 0x19e404b831506ba 0x184c1e882f30062 0x19dc36686ed0b62 0xe8c317839b001e) (w 0xd400380330a66 0x10ac18486fc8063 0x13dc24b855d019e 0xe6c16d84590ee2)) (q (w 0xc2025c3a30c5e 0x13da00bc67b002e 0x10cc224846b011a 0x14e417681130562) (w 0xc0430e87211002 0x173c1e8860d05e6 0x1b343f887050ac2 0x19d433e86830dda)))) (q (q (q (w 0x121c1cd800f0cee 0xe741cf8035000e 0x1a0401983a30c5e 0x154c35f80ac8063) (w 0x1a1c2dc85b3065a 0xad41e882730c4a 0xc8c17983090d8e 0xfbc018800f0cee)) (q (w 0x1fe33d8007002e 0xc541c087170939 0x15842aa871b06ba 0x1f0c106808d0ce2) (w 0x5fc13984bb09ea 0x1b2c2418275050a 0x18bc1cd800f0cee 0xfbc018813d0746))) (q (q (w 0xd433d8007002e 0x1fe03f86790066 0x73c26d80450d0d 0x834381867304b2) (w 0x16e425d856909ea 0xbcc18483d104e6 0xfbc018813d00fe 0x1c1cd800f0cee)) (q (w 0x5c019867b006a 0x11614182728063 0x9d41ae86790af6 0xc5430e880105de) (w 0x1c34180510c1a 0xbcc0078677006a 0x294139405187a2 0xa5c03fc3e10af6)))))))) (q (q (q (q (q (q (q (w 0x6bc0af851e811b 0x5fc367812d04b6 0x1a1c3f6837f086e 0xd74224845f0906) (w 0xa9425084b5097a 0x4c2bb82750fae 0x23413882990d96 0x1fc33c87030ce6)) (q (w 0x173c1e882f300a2 0x1fc430987050ac2 0xc41f086ed0d9a 0x19dc32c86750cfa) (w 0xe7c01a8007001e 0x5c3408033073a 0x12d42bf40178cf6 0x11b412e40318942))) (q (q (w 0x1afc2b083d109aa 0x1bb438986cd0e0a 0x5ac099873080a3 0x4cc1b4407f8fc6) (w 0xdec04382830e62 0x1fc1f0857b093e 0x1cb41ca86e30d8e 0xcc1cd8337056a)) (q (w 0x19dc00b8035000e 0x94c385407f801e 0xcf403b8394812f 0x1b44306861d04ce) (w 0xe6c139828505de 0x19dc00b80070066 0x25c25d8041001e 0xd4019839b0d06)))) (q (q (q (w 0x3c33b8017000e 0xa44093872880ef 0x6e4398812b0fda 0xe5424e8205010e) (w 0xc2417a40978e5a 0xcc419e827304de 0x13c427a845f012e 0xb1424b8334812f)) (q (w 0x107c17582ef0802 0x1d7425d8273050a 0xe6c03b80970976 0x19dc00b80350066) (w 0x61a03bc007001e 0x1b3411b84830ac2 0x4ac3f6823b0856 0xcf410181b904e6))) (q (q (w 0x118424c849b0662 0x10427884f502e6 0x46c1f080330736 0x1fc33c8035000e) (w 0xc2020c077002e 0xd4003804100ee 0x147c1a3835c812f 0xc6c219814907e2)) (q (w 0xb5c204847b0892 0x97c1e884cf0562 0x1afc2e781e303be 0x1fc436786130e0a) (w 0x19c433986ed0e26 0x19d433e82410476 0x1a0400786770cb2 0x5c03f86790236))))) (q (q (q (q (w 0x12d434384a10cfe 0x10425d82730532 0xd40038077012e 0x1d436740178066) (w 0x12d434384a1002e 0x1d7401a80070082 0x19dc02084bb012e 0x1e0038035001e)) (q (w 0xbdc34083c90705 0xcc1d0867b0736 0x5e0078677000e 0x1cc413983330831) (w 0xa4430e8167058a 0xf940158377102e 0xf9400b828105ee 0xeb4317839b05ee))) (q (q (w 0x1a241d0867b000e 0x1a1400786770066 0x1a041f282fa802f 0x1874185827302c2) (w 0x1c1e4839b102e 0x19dc01983a10cf6 0x5c3448685001e 0x3cc31d40358d06)) (q (w 0x1a2434280170cfe 0x19fc0b08038802f 0xc34185803504e6 0x19dc40b861d002e) (w 0xea41d28007001e 0xcc34483a10cf6 0xb143af40178d0a 0x145201ac2ed05de)))) (q (q (q (w 0x1b3437b85d907aa 0xcc41c882b105ce 0x99c01a830b04e6 0x1c1e488170c3a) (w 0xe6c1d6862f0442 0x19ec2a386810896 0x19dc00b80330742 0xe63448683001e)) (q (w 0xd401c830d1031 0x18bc00b822103d6 0x1a241d0867b075a 0x19dc00380330736) (w 0x1d3c3434035801e 0x1c4c1ba81cf0d7e 0x8c1398093016a 0xb1439882870032))) (q (q (w 0x189407282ed05de 0x5c11081eb1046 0xe8433d83ad0c5e 0x1c019839b0d12) (w 0x1a0c33f800f0cee 0xcc42a04019806a 0x1874185802384e6 0x19dc1d6862f002e)) (q (w 0x1a241d0867b001e 0x205c00c80330736 0xa1c0114019800e 0xbb417782c50e62) (w 0x205c30e8019061a 0xe6c00b822103d6 0xeb4317800f0cee 0xcc34483a10cf6)))))) (q (q (q (q (q (w 0x154c18b4017800e 0x9c2d480b5022a 0x2dc39883890052 0xbc407187b90562) (w 0xd741af8275012a 0x93406080e28033 0x1572011c0950e06 0x35c038806d0286)) (q (w 0xd72013c7970092 0xdb41394029863a 0x9d401486790506 0x208c312880105de) (w 0x184c0078677000e 0x6412640358dda 0xc741af87030046 0x67c049802b0cf2))) (q (q (w 0x86c33786250ce2 0x1c07287fb1046 0xc2c13986ed0c26 0xcc1d1862f006a) (w 0x3c33b867b0d0a 0x19cc04887108033 0x64412826700d6 0x39401a830b04e6)) (q (w 0xe8c3178685000e 0xcc1cd80170cf6 0x206400cc00f0cee 0x8c3f7402b800e) (w 0x9c13a82910e62 0x1fec10d80e505de 0x208c31286c70cf2 0xcc1cd8017000e)))) (q (q (q (w 0x1182011c00f0cee 0x13c427a80b1046a 0xd618582730976 0x2240ba804308c1) (w 0x8c427b80d501b2 0x20941338673011e 0x39441186250046 0xe8c3178035000e)) (q (w 0x19dc019839b002e 0x20940394023801e 0xb4239867302fe 0x12242ec84490462) (w 0xc436684f109ea 0xd401188230c4a 0x18bc1e480e50736 0x19dc00380330746))) (q (q (w 0x206400b8683001e 0x8e33d80070056 0x9e1768027059d 0x2074152813d0119) (w 0x1b2c01388250ce6 0x187418680190096 0xe8c3178023102e 0xe6c00786770cf6)) (q (w 0x5c019800701ca 0x8e16287308033 0x38c02a8397013e 0x394381824d0186) (w 0x208c312821b0ff6 0xe6c00c800f0cee 0x212a013c0070066 0x99c33980c5011e))))) (q (q (q (q (w 0xcc1cd8027104a 0x208c312801701ca 0x3c33b8019000e 0x206400381b70c5e) (w 0x1b342fd4007800e 0x5e29281fe801f 0x6621484d705a1 0x1fb405184c309e9)) (q (w 0x11ec241845f032a 0xab413940278032 0x136a016c3550057 0x11ec275845f1062) (w 0x14443398027005a 0x143434185090d0e 0x28a013c5030d12 0x136a018c4f70fa2))) (q (q (w 0x117c139883106ae 0xaa43cd80190062 0x142434385110ce6 0x140c344850d0d06) (w 0x72a003c007004e 0xb400c40278aa6 0x12b4255884c8033 0xc61ef86e4805b)) (q (w 0xce41b482e90731 0xa3c1c782f08067 0xd3c37340358f46 0xb8201cc7a3051e) (w 0x106365835506ae 0xde4050833b0fc5 0x1262021c04106f6 0x19ba024c357069e)))) (q (q (q (w 0xf7c024404b8496 0xe5c044839080ab 0x1ce11984f480d7 0x1b40388143005d) (w 0x1b609f8100805f 0x1d60d184b90935 0x9ca03bc16f0901 0x1de431c407f850a)) (q (w 0x236381878e8113 0x23e05b80e90df6 0x10cc37384490f59 0x15342a887590ba2) (w 0x1e8c04a801b0392 0x18ac0628639051e 0xb14158819f011e 0xad432a81dd071e))) (q (q (w 0x1bcc3b486c70c42 0x1dac32783d70e66 0x18fc121863a811f 0x25430c408f811e) (w 0x18e41ee87a30bfe 0x12640cd80870942 0xf840478653093e 0xe3c162876b07de)) (q (w 0x188415a865503ba 0x1ccc37987690d8e 0x13542a5849c811f 0x1b9c1f2840906ae) (w 0x8400d8407080a 0x5ac14680950c72 0x774047864d0fc6 0xad436386550c42))))))) (q (q (q (q (q (q (w 0x13ec3b582c5071e 0x8637987690e66 0xbc401e86bb0c71 0x1da4399816b051a) (w 0x246075862a811f 0x1ccc14786bb05e1 0x1e6c0f440938ed2 0xcac189409786d2)) (q (w 0x27e39986f304e6 0x8431c80af0c79 0xb143cd83950102 0xcac3b48097013e) (w 0xc2c379873304e6 0x20431c40978ed2 0x1d642ef40818726 0x18ea04fc65507ae))) (q (q (w 0x1da417680a180b6 0x15c17740a3812e 0x3e401740a5851e 0x5140b9823b009a) (w 0x8431e82c109ea 0xe3406282b506ae 0x9cc1b6876b051a 0x29431c82ef0506)) (q (w 0x28c1628733012e 0xe52017c7690de6 0xbc3d2404d8eea 0x18e419c82ef0506) (w 0x28c1628097014a 0xbe37987330ed2 0x4a424e810f0995 0x2b6200840507ca)))) (q (q (q (w 0xba058c5f707b9 0xbba017c7690142 0x2863b480970142 0x1ccc05480af0c71) (w 0x1da414180a08153 0x2a431e40a18e66 0x2d60528638815f 0x1ccc1b48021015d)) (q (w 0x2be3b486f3058a 0x8431e82470c75 0x9cc3ba832b072a 0x1bcc05187330142) (w 0xad404f86528143 0x21e19c8087093e 0x1e3c3a182230c55 0xe54381839b05ba))) (q (q (w 0xce404387bd0e6e 0x19341f0863904e6 0x9d4146828f0506 0x1bcc16282b10e66) (w 0x28432b844b0ed2 0x1dac327802f0ca2 0x127c329409f8146 0xad404186550e8a)) (q (w 0xf8405a833906d2 0xac404b873307de 0x193c3b486f3058a 0xbc32880a30ed6) (w 0x2d604f80a10cae 0x10402182ad0159 0x2a4041806707ca 0x16c19c8369056a))))) (q (q (q (q (w 0x1ccc05282ef0c72 0x1932020c6f30ed2 0x28404f8041016a 0x28c3b582c5005e) (w 0xbe3798769012e 0xb02020c3050ea5 0x1ccc15a80438356 0x1ccc4038080812f)) (q (w 0xe52040c6f30ed2 0x25c3cd8081015e 0x18f40ee80410ca2 0xbc30d86f30152) (w 0xda41f7864f0cae 0x1b1c31082b50caa 0xf41c940418e66 0xb1417582f10f36))) (q (q (w 0x1bcc3b48041007b 0x1e641c886f28083 0x1da439980410506 0x25e14187988103) (w 0x27e3b487330082 0x21c32882b50581 0xf84327809f072a 0xa0c173827507de)) (q (w 0x1bcc04082c50c72 0x1da43998041051e 0x2060cf84908083 0x102c247874b08dd) (w 0x21e27d86550eb2 0x1d743b484750085 0x10419583ef0ed2 0x21a021c7330de6)))) (q (q (q (w 0xbc30d8305056a 0x194432786570896 0xcdc32987370086 0x10418a87330de6) (w 0x119427182728083 0xf8c21f844702da 0x1da439983370656 0x1efa021c76b0de6)) (q (w 0x25c043c6e30f36 0x1ccc02080430dc6 0x1061f786f30ed2 0x1da417880930111) (w 0x11439986f30672 0x1bcc399832b0ed2 0x18e4031879e8087 0x9cc1418339058a))) (q (q (w 0x1bcc3b480430656 0xe52021c63b0e66 0x8637983910042 0x5e41e9873d0ca1) (w 0xdc437386550c52 0x1dd41d8828306de 0x1e3c01080f10736 0x18ec123823d0c7a)) (q (w 0x1da439980410086 0x106017861b0de6 0x1b9c202817b0e55 0x1dd41d8879b055a) (w 0xf4054863d0042 0x1934146802f0fc6 0x1bcc39987690082 0x9cc2c380668043)))))) (q (q (q (q (q (w 0xa343b583e5056a 0xcdc3b480410c9a 0xbe37987330656 0x9a010c0430041) (w 0x133c31e85ff03ba 0x1d6431080950152 0xad436387e30caa 0x101c2048115005e)) (q (w 0x13ec32983e50802 0x1ccc020864d051a 0x1bcc162876b0042 0x128405840218ed2) (w 0x20c0e5849d0e2a 0x6c2028639022a 0x9cc37381dd055a 0x195431083550c7a))) (q (q (w 0x1b1c1ca80950152 0xcdc3f180af056a 0xa3437982c50042 0x1ccc3b480410c9a) (w 0x18e419c83928037 0x1984379801d0f36 0x1da4399828d05e2 0x104326801b011e)) (q (w 0x24c19c8638803b 0x7420383e5010e 0x23c3ca8769051a 0x1bcc00d80410c9a) (w 0x6c17887790e66 0x1043268733051a 0x62c39d401b8ed2 0xd44139401d821a)))) (q (q (q (w 0x1392010c399072e 0x6ec24f4027889e 0x127a017c3370932 0xbe19b802f0256) (w 0x4a201ec24b0035 0x1062008407027e 0x10fa021c03d0ef9 0x19da022c44704ca)) (q (w 0x6a031c3c1007a 0x1f043d2405d80ba 0x17405386a480cf 0x18a041c01b00c6) (w 0xcc352405d80ba 0x18c021805d0192 0x32019c0830036 0x75c0ec862306e6))) (q (q (w 0x3407686fa801b 0x15e4083802f0abe 0x19da006c65d0ab2 0xf0401e800d006a) (w 0x30c05b82450492 0x1e3c02180e30196 0x3600d8033047e 0x19e2017c27507f1)) (q (w 0x361df803d001a 0x1761df803d0cf1 0xbc417682a10041 0x18e1b383988043) (w 0x2ac39882c50196 0x6c006805d0cee 0xcc1e08043007a 0x3241a080e2801b))))) (q (q (q (q (w 0xf400d8033001a 0x1df2006c3bf0086 0xce00d803d0f52 0x36c01980350085) (w 0x18a019c00d0036 0xf43be8033058a 0xf405380ab0e62 0x67c0e340358036)) (q (w 0x8419c80228087 0xef401c867b00ce 0x1ed4019803d006a 0x3400d80dd007a) (w 0x1074201400d80ba 0x67410b81fa8037 0xce39e82728047 0x13d41c582b50025))) (q (q (w 0x126c1038203088e 0x136a009c4b50932 0x22c00981a70056 0x12425a849b0932) (w 0xae22d84408027 0xd610a877f09f9 0x2c00280090c71 0xf60a682948073)) (q (w 0x17634e827b0d31 0x72031c7870991 0x18c263406788be 0x20e15b82de80c7) (w 0x193a043c4b509e5 0x118427940898896 0x6340c58038811f 0x21bc3ba83b88127)))) (q (q (q (w 0x15c31c409586b2 0x65c01c405380a6 0x25427b40578326 0x107423e409589e6) (w 0x1de22f8076812f 0x27e261822709e5 0x3441be83550771 0x1dd443786490c56)) (q (w 0x2862468483084e 0x144407785490799 0x73c0f686210c82 0x130c00684db0526) (w 0x5fc23c80a38736 0x123404f879b0142 0x1e6c214854e813f 0x28403e84da8143))) (q (q (w 0x18ea03ec4290f36 0x163c1e840938126 0x3bc12c85670e0a 0x83432086210a22) (w 0x73c0f881f30282 0x3421484db09ea 0x6cc16b86d88143 0xf441e68163069a)) (q (w 0x16c412c825d0166 0x3bc36685610a56 0x188414c81d70132 0xad414982730c8e) (w 0x3432586430c6e 0x4b4120863d0a22 0x28603e80a10982 0xe405082390c81))))))))) (q (q (q (q (q (q (q (q (w 0x1164279409f813e 0x78413c86d88143 0x10d412c83f30292 0xb5c2e785610db6) (w 0x1fc436687d90f92 0x190407385110da6 0x8cc11687370c56 0xd1427a8049041a)) (q (w 0xa4c13986470c42 0x18dc2788449056a 0x6a4204864b0c86 0x193c1f08427001a) (w 0x107432684d70ee2 0x10a421380390f32 0x28a024c09f0c7e 0x27e3cd848302fe))) (q (q (w 0x12404f807d0071 0x27e049848280fb 0x16e42b482d304b1 0x28e28880ef07a2) (w 0x28c32081f109b5 0x3426084f5041a 0xbcc14982730c42 0x12401c809f0552)) (q (w 0x6f426d409f80fa 0x1f404f84c309ea 0xc3c13940498092 0x27e0a8863a80fb) (w 0x892051c3a10c91 0x15413940a5855a 0x27e04f8038814f 0x2a619e82c90c71)))) (q (q (q (w 0x1c8a053c2a3014d 0x1ff401c845d0dd2 0x12d4009849b0342 0x107c139401387be) (w 0x2b625e813b0157 0xe40d0849b0cb6 0x11c0aa81530082 0xf7c203813f0006)) (q (w 0x18e2001c0a70d8a 0x126c0ab808b024a 0x10625c80750932 0x68c31c812502ad) (w 0x1d624c849b0116 0xe403a84bf0159 0x101c09f816d087a 0xc05386c507be))) (q (q (w 0x2be1d08384815b 0x158c05785fd0b49 0x18e4054833b0c92 0xc5427f863b024a) (w 0x12fc25e88210cae 0x10403a86550942 0x10241ef84070222 0xac400180a70d8a)) (q (w 0x4fc04f80ad064e 0x29c36283df080e 0xbf4037861a8007 0x1764238846f02fe) (w 0x192432283c50d9a 0x2a43b282c70076 0x126431d81250c72 0x141c15582af097a))))) (q (q (q (q (w 0x1954328842f0072 0x1024009845908ba 0x29c3628407027e 0xc2208449088e) (w 0x90c095401387be 0xee31d81110246 0x10bc13884cb0936 0x29c3628407027e)) (q (w 0x110400984650222 0x196a020c3df0006 0x10421182730076 0x29c20386c508ca) (w 0x4c1ef80030882 0x4c02a80aa8027 0x196a009c0a70d8a 0xac0558039034a))) (q (q (w 0x29c3628407027e 0xae00983df0006 0xc613884b70061 0xc4410842304e5) (w 0x69424c803908ba 0x1b14203813f0116 0xf7c0018441014e 0x132a009c02b0026)) (q (w 0x1192018c03908ba 0x108c0188111097a 0x4c24d865b04e6 0x4fc00184410056) (w 0xf7c05386c5080e 0x4e16182ec8007 0xae1eb86dd0fb1 0xc626d83570065)))) (q (q (q (w 0x13d201dc0f10c35 0x106154879b0f42 0x14a01dc03b0c81 0x12ec222405380b2) (w 0x1be282845080b3 0x1e3203ac00b0209 0xf14104409f8a02 0x2a61f68452814f)) (q (w 0x1d82055c4ff0f8d 0xfac01640ad8a1a 0x2be286840c805b 0x2b2014c3c30051) (w 0x141410f40ad8782 0xd628280348163 0x2ce36283df1011 0x1b2010c2c30041))) (q (q (w 0x101a012c02507fe 0x18c008403d807a 0x2c083406d88be 0x13ca05ac0050012) (w 0x1794248406380c6 0x1e613d80788183 0xe32980030c9d 0x13d2061c19f0391)) (q (w 0x1408140c78572 0x13b423e400b8016 0x10424140c989b6 0x32e0ca84290083) (w 0x6611e80190081 0x64279847909b5 0x33620e83288083 0x32c11e85430081)))))) (q (q (q (q (q (w 0x1fb200cc0190322 0x8b41178041847a 0x12d426d40cb8032 0x65421480c8819f) (w 0x10200cc0190196 0x640f881ed08be 0x7c40f680408193 0x136400840418032)) (q (w 0x8bc0c8801908fa 0x120a00cc0c90082 0x14043ec4041861a 0x4c40d8810a8193) (w 0x7643db40cb87da 0x5e00b838681a7 0x1c60ba817100e1 0x1c7206ac3a50ae9))) (q (q (w 0xbfc13e40d7843a 0xea41d2857681b3 0x3561d480d481b7 0x10d200ac0150239) (w 0xb0c03540dd8ba2 0x7e161801e81bf 0x322070c41d09b5 0xd206ec44b01ba)) (q (w 0x3427e4035801a 0x3a612d856901c7 0x117c27b87dd10dd 0x3ce3ee877481d7) (w 0x3de00685110c01 0x3e600685110e5d 0x1462080c3490961 0x343f841058a7a)))) (q (q (q (w 0x43e0fe85570213 0x13d208dc4a10ee1 0x92c3234121896a 0x16e4293877a8247) (w 0xfe414d841a824b 0x48c33c412787ea 0x124408084948247 0x22e045812a8203)) (q (w 0xca094c4590901 0xd6c241403386aa 0xf5c24a412b80fa 0x484156886e825b) (w 0xc3c3c04131819e 0x4ee16a84568267 0x4f620f830f0905 0x18c2099c13310e1))) (q (q (w 0x5bc04b413f83b2 0x264310414182e6 0x26004800a8287 0x195a005c4090b1d) (w 0xfa426740a38146 0x764300414587da 0x36a0a6c6550c7a 0xa7405440d781ae)) (q (w 0x36e0cf855a8153 0x54628881d909a9 0x18d20a9c27b07f1 0x109426d413f827e) (w 0xc7424a415583e6 0x2f428d4157833e 0xe8c31940bb8176 0x260b48008817b))))) (q (q (q (q (w 0x1882048c0910c35 0x1d429d40ef81de 0x40e081844680eb 0x20a065c0fb0195) (w 0x140406c4083878a 0x1b6088806c81b3 0x34a0afc50f04c5 0x14042ee40d38a16)) (q (w 0x4ae0c9812a82cf 0x1e2075c23501d5 0xe8c3534079878e 0x5ae077864082d3) (w 0x1a05ec0bd0d35 0x3b43154171848e 0xfa0bcc64102eb 0xc74096403f808e))) (q (q (w 0x1b342b08288808f 0x3ce27780f2825b 0x1a02ec05d0d2d 0x31431c417b8496) (w 0x61e19882cc818b 0x5320c9c41d0821 0x343e4414d801a 0x5ee006817a832b)) (q (w 0x5c2058c00d0161 0x2243284171801a 0x1e00680068113 0x1a09ec18f0279) (w 0x2d403a41978486 0x686006835c80eb 0xf320d1c00d07a1 0x341e741a5801a)))) (q (q (q (w 0x6ae00683ca834f 0xb920d6c00d06bd 0x3405541af801a 0x6c600686e08157) (w 0x1b3a0d9c00d0d99 0x3438941b7801a 0x6f600686ec8377 0x16720dfc00d0fb1)) (q (w 0x3436941cb801a 0xae006802a839b 0x5a0eec00d05c5 0x340694017801a) (w 0x32600680c881a7 0x59a06ec00d01b9 0x3406d4167801a 0x3e006800e81b7))) (q (q (w 0x1fca0efc00d0dbd 0x3414f41e1801a 0x146006805083c7 0x1a006c00d0259) (w 0x2e400b412d8316 0x69c16c8472802f 0x79617f85b10bb2 0x14240de87050355)) (q (w 0x15a4302815e8357 0x141410a80e30366 0x79e38f810882bf 0x7a615482a30f7d) (w 0x9da0c6c18d000d 0x5ec38641eb861e 0x7c60c7800683db 0x1f720bbc177000d))))))) (q (q (q (q (q (q (w 0x109c24141f3825a 0x7fe22f852083f3 0x2520b2c1b302c9 0x179c0dd420388b2) (w 0x3d427842058922 0x81e186848081eb 0x6fa104c3a10349 0x6cc30841bf8ba2)) (q (w 0xbba10bc44b0a02 0x23a03fc6eb00fe 0x49a047c1110986 0x162c0de41278386) (w 0x79e0f384e88437 0x79a053c21b014d 0x7b408441e7842a 0x6fe0df8438843b))) (q (q (w 0x1a3a014c0290c91 0x124210fc69303b2 0x67c0e542218946 0x5b421e81588397) (w 0x12ba01fc17d007e 0x8540f384e50696 0xfa0acc1b30c0a 0x81c17682ef004a)) (q (w 0x91c0c7805b0082 0x5ec3294025861a 0x1dd41348770807f 0x1e420b6c3090eba) (w 0xf5c102417d8dd6 0x1cdc060821c840b 0x7d2060c6530c9a 0x4ac25b80e106ea)))) (q (q (q (w 0x1a82070c10d0222 0x7b434f869d040a 0x81625a849883eb 0x82a111c70303d9) (w 0x140c104420b8a0a 0x89639682cc8413 0x1820f2c50d03c9 0x9c40be406181fa)) (q (w 0x78628181e082fb 0x32028c51100a1 0x7b412d400d8a16 0x141c0074227849e) (w 0x79e28281e6801f 0x118a0f1c50d03c5 0x18f2070c09701c2 0x47c003422b8ee6))) (q (q (w 0x9e10c8026823f 0x1a2a10cc22b0ca9 0x5cc409421f843e 0x61430d41738242) (w 0x8b632081858ca2 0x682039c4bd00e5 0x57403041a184f6 0x1860fe81fb006e)) (q (w 0x7b4320818501d1 0x9cc3ae81f881d3 0x5840f48272830b 0x6be2c581ae82c3) (w 0x9ca0f4c05b000d 0x6aa02ac055014a 0x11c32740a58742 0x79a0f6c64d0c92))))) (q (q (q (q (w 0x7e605881dd08d6 0x1952118c7070415 0x17cc0ac423782f6 0xd40c0848b02b3) (w 0x17442258023086a 0x85c07185270192 0x6040ac4239842a 0x122c054847082b3)) (q (w 0x8c21a80350472 0x149c06485d10a46 0x85410b834b01c6 0x8e22581e705ae) (w 0xb5c011829d1051 0xf640b3847103aa 0x38c2b480c90a46 0x79c10a82170696))) (q (q (w 0x3cc3b840238896 0x6061ed82028153 0x2e43194217841a 0x20e10d80828473) (w 0x3ba10dc18f0081 0x79a077c6250496 0x14240d1423b8892 0x2563ee8094847b)) (q (w 0x189a11fc6ff007d 0xf6431f40ef81de 0x182120c6410cae 0x91609b819f03a2) (w 0xf92123c4bd007d 0x88c12e4249890e 0x93e1118256849b 0x6920d1c2230345)))) (q (q (q (w 0x12d401f41a58446 0x95e25d803e84a7 0x133a12dc22309a5 0x88c268425d8446) (w 0x986198803e84bf 0x11ca131c33d007d 0x88c23742658446 0x9a611184e884cf)) (q (w 0x1392135c22308e1 0x88c0d3426d8446 0x9661118258834f 0x1dda137c48707c5) (w 0x88c0ca4271890e 0x6c611181b0832b 0x6da0d9c2230365 0x88c07141b78446))) (q (q (w 0x6ee11181ba81c7 0x6f2084c2230211 0x16401f41bd8446 0x7160e2803e80b3) (w 0x73213cc4870da9 0x88c01541cd8446 0x9f629d803e8057 0x772059c0b3007d)) (q (w 0x121c03641dd8446 0x21e043803e80db 0xfa031c48700c5 0xb2c01f40cf819e) (w 0x43e111810e8503 0xfa090c121007d 0x88c0a641318262 0x5161118144829b)))))) (q (q (q (q (q (w 0x77a06dc22301b5 0x61c01f41df8446 0x5961118164830f 0x72a102c205007d) (w 0x88c2eb41cb8446 0x6fe11181be8507 0xfa053c223014d 0x121c0fa40e181c2)) (q (w 0x30624380c083eb 0xfa013c223004d 0x5cc01f4285882e 0x1d603a803e82e7) (w 0xfa039c073007d 0x88c0fc403f80aa 0x8e111802280ab 0x20a0acc22302b1))) (q (q (w 0x75c07b40838446 0x194436b826483f3 0x1a340cf81f48447 0x9961cd819483eb) (w 0x7ca025c04b0c79 0x1a0f9c77508be 0x1f4188406780ce 0x5bc3ee80770eba)) (q (w 0x117c02c81f309ee 0xa1e187836280b3 0x31a144c4d708f9 0x5bc23e81f309ae) (w 0x7ce22f81f309ee 0x5bc22f80f304f1 0x16602c81f300da 0x1b2079c17b02f1)))) (q (q (q (w 0x9cc156848502de 0x31c22f879b06aa 0x18a063c11104e2 0x252031c1110452) (w 0xea04ac45f0322 0x64604a811182f6 0x6441dc813300cd 0x13cc12b84f700b2)) (q (w 0x3ca063c0c708be 0x31e0638235045e 0x3ce063801901e5 0x7fa099c427050d) (w 0x44422f813310de 0x66063801901e6 0x43404b818b0199 0x33609680ea818f))) (q (q (w 0x18fa04ac22f0129 0x49c08040eb8086 0x14d428f85ef0b96 0x1202079c1d103aa) (w 0x62c00e8289036a 0x25a00ec45f000e 0x3dc07c813f02fe 0x43611c869a812f)) (q (w 0x924101828b09ed 0x31e22f80c70282 0x1284278839b034d 0x159c35f870504be) (w 0x87c34782590aca 0x49e23e84090d26 0x4ce2b38705034d 0x18cc0d380b90249))))) (q (q (q (q (w 0x49609982590d36 0x4fc0ec80b90d4d 0x16e4293877b021a 0xe6c0e08125034e) (w 0x5bc03b82f3024e 0x31c031806d041a 0x25400e8059019a 0x18e0e0845f0032)) (q (w 0x1b612f86c104b1 0x74063806304f1 0x33402c845f0382 0x18e0ec806c803b) (w 0x2f40318169012d 0x6402c81c103ba 0x11f42048095019a 0x117c033848105e6))) (q (q (w 0x117c03b808680cf 0x7403381730f36 0x640e6401d825a 0x440b7848105e6) (w 0x4600e84a108be 0x13dc27983590771 0x1640668011041a 0x540e3401188be)) (q (w 0x66401940158392 0x1cf200cc1790122 0x1c0c01d827303e2 0xea00cc019076e) (w 0x1c0c0bc401d83e2 0x11640a782808067 0x19e0ec825880b3 0x1b60718569049d)))) (q (q (q (w 0x1de04f871f0211 0x8fa043c39b03b9 0x184c0cd81ad062a 0x24604c81bd0362) (w 0x256320822d044d 0x854105824500dd 0x19c0bf821680df 0x18a033c1d9049a)) (q (w 0x1024106886f0236 0x116423e818107b6 0x190c125867480c7 0x2661308284812f) (w 0xa0a04fc07d0901 0x54c33240b981ce 0x194205ec0fb01fe 0x75c05c40c782f6))) (q (q (w 0x604b80008173 0x144a066c0970ae9 0x25c28b40e7812e 0xb604b802c821b) (w 0x1e206ac09701a9 0x25c05d4079812e 0x46e04b815e8177 0x35a011c0970045)) (q (w 0x90c0124097812e 0xd3c3cd8224804b 0x17c17686b704e6 0x17e0038161058a) (w 0x41c02f80df0205 0x52a035c06b00be 0xdc0fe40d78576 0x39c28c403783f6)))))))) (q (q (q (q (q (q (w 0x7c161806a81cf 0x12e0b8804a80d7 0x18dc10c80ab00f1 0x2940de858b0c26) (w 0x9ec0d781bc80f3 0xc620e8030814b 0x42a006c39b0019 0x1b1c0b5410381aa)) (q (w 0x1a083c17b0e06 0x58c1344025804a 0x99c135810b0792 0x12ac06c802d019a) (w 0x6ac26f8266805b 0x74c12e802d0602 0x1c7c2ec85f703b6 0xb608481b303be))) (q (q (w 0x77a066c17b0c9d 0x7e2005c1cd0016 0x340ca40d9842a 0x4961188208801b) (w 0x49e179817f054d 0x86a096c2510489 0x5fc0054133883a 0x86402886508017)) (q (w 0x1ba028c6410caa 0x4242ab81b30ac2 0x16002803c80df 0x1da01ec40b0059) (w 0x190432b80a3042a 0x5060518054827f 0x2820a5c6d703b9 0x27a0a7c2470466)))) (q (q (q (w 0x8540a64153831e 0x560828014829b 0x1aaa082c14d0cad 0xd4c0264145828a) (w 0x6041ed82730152 0x5b43ba806a809b 0xa6408d86568153 0x5e41cd82dd076a)) (q (w 0x5360a481fa8237 0x7120afc0250075 0x16c03f416184c2 0x5a60ec823682c7) (w 0x5e1d18213002d 0x1c2a005c00b01a5 0x10d2069c4910942 0x6fa0a4c149089e))) (q (q (w 0x4040fb84350276 0x84428f85d50be6 0x4ee0dd85e7041e 0x1aa0a9c153000d) (w 0x69411e839b05e6 0xfb41f5826c80d7 0x5c612b877082df 0x1aa0c0c18f040d)) (q (w 0x932035c5670e0a 0x4a20c1c1d50306 0x1aba094c45903d6 0x19b20c5c6a900de) (w 0x3f407f866701ba 0x4f405980e081bb 0xca059c41d031e 0x9bc0224033876a))))) (q (q (q (q (w 0x84029805b04c6 0x8602f82c300ca 0x14c179808701bd 0x1efa022c7630f7e) (w 0x5b405484590fae 0x19140f1865080a7 0x9f4045820480b7 0x1cd43ac808080cb)) (q (w 0x1a040c63f0c9a 0x2cc00340878266 0x2a60b180068117 0x48a003c181000d) (w 0xf432b40b3820e 0x1201ec64b0c6e 0x67c1104005816a 0xe1f7800304fe))) (q (q (w 0x52401387590225 0xc22586f90216 0x18142f380d50b7a 0x6ec2e88413082a) (w 0x2b4064802d0366 0x192c31b83ef0c8a 0xe32a86570ca2 0x70410c800f0ca1)) (q (w 0x9e38186550c9a 0x45c10880bb0215 0x7ec10081a90232 0x1c542aa80930086) (w 0x19c315856100c6 0x1c324803b002e 0x1904325863700a6 0x132003c19f08b2)))) (q (q (q (w 0x158405b8067003a 0x1c42181b30396 0x1c0422082b1028e 0x193432a863f04de) (w 0x70438182190c82 0x27a003c02708b2 0x5d401d814f00ae 0x640b884590c82)) (q (w 0x1c0d9856100ce 0x1c0c3208655004e 0x85401e80f6800f 0x1c0c320863f0cae) (w 0x1954035820a802f 0x1c0c320863f0432 0x8400f80c4803b 0x740ba803b061a))) (q (q (w 0x76381864100be 0x190432482190249 0x18fc32b801d02be 0x11fa00ec7030ca2) (w 0x1e417983c90476 0x68420481b70692 0x184c059817f02a2 0x6f407b806d0bee)) (q (w 0x194400e86450366 0x1c32b8215002e 0x195432686410432 0x5ec38181c10c7e) (w 0xe6c17981aa800f 0x128420487710dfa 0x190200bc1b703be 0xa4c003401d8e06)))))) (q (q (q (q (q (w 0x30c1498142803f 0x8607185530c7e 0x7a41f880130051 0x68c111826b05e6) (w 0x17bc2ea810108aa 0x3e410885350a3e 0x1934328812d03ca 0x18fc0cf86370c96)) (q (w 0x48c01081d503a2 0x13742668431056a 0x8742f28557003a 0x6cc2ec85b10e06) (w 0x4e00381bd0c26 0x3dc10682650241 0x9e14986208043 0x4c010802983ae))) (q (q (w 0x1912009c007003a 0x4c02d402183c6 0xe6c10681208027 0xf6149816a805b) (w 0x5ec00387030026 0xfb41f384908027 0x73c04880ee809b 0x14e05980cf0526)) (q (w 0x195a02bc17b0c7d 0x1124221405f80de 0x1f340f381470562 0xc7432080a3006a) (w 0x67c32b80b30c92 0x179c026805e80c7 0x112033c19f0376 0x70c3268095005e)))) (q (q (q (w 0x5bc09b81d100c2 0x195c10a80b10416 0x1584218883507aa 0x38c29381b30c0a) (w 0x195a017c1bb0b82 0x50432840458026 0x4c381802f008a 0x5ec02d863f003a)) (q (w 0x1c381803c8027 0x195a009c17b0026 0x10c4033402f8a52 0x23431f80130a52) (w 0xbe0178012808b 0x5fc0c283750c41 0xbc00e80d90162 0x5ec02b80070026))) (q (q (w 0xbc0128110805f 0x282017c0130e06 0x634004820d0986 0x9dc0a383db03f6) (w 0x1902004c4590ece 0x179c026800900be 0x10c407181bb0a4e 0x1c0c31f819f04de)) (q (w 0x1ac2004c013000e 0x112415881e70792 0xd40a38441088e 0x6f432b858b0c82) (w 0x9ec0cf81f10252 0x193431f803b0c8a 0x1c38180090166 0x26137802f0026))))) (q (q (q (w 0x210c02280630c7d 0xbc00987030012 0x1882004c17b04de 0x15c00f865701b2) (w 0x4c0bd8059011a 0x122004c009000e 0xacc324401f8022 0x5ec004801f0cae)) (q (w 0x14b2004c0070026 0x26c04e80bf0002 0x149c0d8810f006e 0xf4004400181c6) (w 0x1e003870302f6 0x1c0c0e0817b00a1 0x4bc07d80148013 0x5940218211041e))) (q (q (w 0x134071855301ee 0x4e0cf81bb0bce 0x4342988211006d 0x129c075811d0a7e) (w 0x154c04e809b082a 0x6c40ef81b70aae 0x67c381821d01c6 0x2405983ef002b)) (w 0x19440e086550456 0x192c31b86410c7e 0x7e0bd8703000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825632284031550256575039469273116),(1,5111781310923778995919250201698337),(2,69823362217048873356296358),(3,129208052826167),(4,136355548422176),(5,8891875614820802158624),(6,1139477230540750880),(7,66528037625912),(8,139104395567159),(9,34760380742478040651980832),(10,16991718457558205877684497191025123630615309508642),(11,1139543212647456824),(12,1139543211708235809),(13,1121528813870399654),(14,1294400),(15,9150666053675605975095),(16,113260301787168),(17,170161124172583240076370522944585802842146),(18,16174932113),(19,16711401496),(20,1121483172996390967),(21,517972787932479526),(22,1139547602573566013),(24,1121528813870055600),(25,1139532216457740321),(26,562985691509047338),(27,1414163272303001611),(28,98967590600862),(29,105563720646689),(30,136902083854369),(31,15772475506),(32,1085495067438088337),(35,111829881547431942942285874),(36,1139547611097039006),(37,54),(38,203417369485362),(41,76473745614114676973953057),(42,4612194975767178207264),(43,1523770),(46,8486466157489234174016),(50,76473745587089785239273586),(56,8744693534779314937998),(57,1139531664151781490),(58,9335173996571838972018),(59,563012083009683516),(60,337592013149259568437031938208624085172303),(62,132505379938449),(63,1040448076047851662),(64,7505115550092952816782716517113911),(65,481935193277063238),(66,9298244509318241452204),(67,1121528813870243985),(68,1080992564033593453),(69,41875732783973081560175833236875911282),(70,64),(71,9335174029561348718773),(75,309515236398254127075517857826),(76,1121520566727778418),(82,463918595677175822),(83,3948067152569081397327),(84,127007821783185),(85,68727597850680),(86,7584055375),(87,1657386792527913033),(88,562985691509030944),(89,704545),(92,11806208973589176360985),(94,1612415116274950179),(96,70730646814507710773354546),(99,1966192),(101,1819518574713471015),(102,1917034),(103,1139547610493157490),(105,916152102484763147368038940722),(107,13355924648407215857675),(108,4611978784842451255321),(109,517946946456313882),(110,138554169499683),(113,432),(115,247603725516224686323537100806),(116,8855301933380122673184),(121,276899572657911084732245871725231149004965029429477410),(122,76473561187221736735260878),(123,35738154893344),(124,35738154827808),(129,309515236398254119927551426594),(130,76171477040524195906674720),(131,1761313),(132,416),(133,14905419600110310195234),(136,12886081569),(141,300846003869108083301354254151590361710625),(143,132506654916777),(147,1121528813869211697),(149,1121528812594897041),(152,9335174000970690699378),(157,33067857354168633469377840186987115144480955891746),(159,76170370280915772828901435),(162,25234964581),(164,13356005718149585920045),(165,1080950781651943456),(166,11585037196439035723821),(168,1693419987324641335),(169,132506990575761),(170,1121530463137374361),(171,111829881506892948957519927),(172,170161124192880507379636556270046649131042),(176,777500097263769102872543199291),(178,35737886392352),(179,563012083009585200),(180,136343804387383),(181,105563720712225),(183,208915598712892),(185,1139547609687761010),(187,1450151),(188,105563720744993),(189,159),(190,1040445326866129038),(193,11806425149669825126432),(195,8634067138824910782578),(196,277328793864097631546246447120),(197,623992506203507668607664840736),(201,9187564043226314358990),(202,753696),(203,187),(217,413),(219,8121122872),(221,420),(230,655392),(239,8121024568),(240,8388870173),(243,563009333223759931),(244,13892722831),(246,916146359718113004726369574962),(248,16174686353),(250,579425458704555253046377447483),(261,11806479192865622130720),(268,1116998272919257145),(277,864791194617454649),(283,2031736),(288,96723363592976877230686256),(292,15705333875),(297,139104933027954),(301,206716307144760),(306,1810464),(318,1139547610090455154),(345,8389353504),(492,11806479192865622130736),(496,15705358563),(659,3547451),(663,3318043),(681,3547447),(736,3449191),(743,3416427),(755,3449203),(890,11437526296992653131814),(897,193),(901,1139544862251368668),(922,1053929181941653603),(967,1572928),(979,8634112159971199967296),(1079,139103053611165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8ac00b80ab0cad 0x7c38181c10caa 0xfc003401782f6 0x4c31f4017802e) (w 0xa4003801d07de 0x7e0bd801d002e 0xbe381817b0079 0x1c01f801f002e)) (q (w 0x1cd413280d2800f 0x1c32681bb0bce 0x40a00bc63f033e 0x1542548149015e) (w 0x1cd406086570112 0x1e3c0c581830c9a 0x17642b080c701ba 0x13408485cf0366))) (q (q (w 0x5c0dd85e7033e 0x5e00387030c7e 0x85401182550001 0x12a432086510c6e) (w 0x13424881570946 0x67c0dd85e707ae 0xcc069401f8166 0x55c324801f0cae)) (q (w 0x5e41eb819f01a2 0x2cc327864d00ae 0x6ec2f38703002e 0x3a00bc17b000e) (w 0x464073400f83b2 0xac1f98321026a 0x52406b84950952 0x1a7c3d381f500ba)))) (q (q (q (w 0x198c34e86a30d2e 0x4242e785c10382 0x6ec2f3819f009a 0x8e0bd8080803f) (w 0x704381817b0431 0x4a019c3ef0026 0x15c01983ef0052 0xa60bd8017011a)) (q (w 0x86431b80150ca1 0xfbc0e087030caa 0x134059808d002e 0x179c0148057033e) (w 0x5ec014802f0376 0x7a41ba807e802b 0x6e404740178c42 0x1c0e0827d00ca))) (q (q (w 0x108c0294029802a 0x3c32a402f90de 0x1c0c0bd86410c9a 0x21bc385400f818e) (w 0x1284019c1e902fa 0xe6c385403d836e 0x128401e8645015a 0xec32a8219036e)) (q (w 0x3c0bd81c102f2 0x31c38180070012 0x52c01680e8807b 0x18ac05c8016805b) (w 0x6cc2b082530066 0x1904016802102f6 0xf8402b870302f6 0xf400a80070052))))) (q (q (q (q (w 0x8cc0024017818e 0x33c09883fd046a 0x1d40178172800b 0xcc0aa800503de) (w 0x41c0bc803b02d6 0x94c381817b002e 0xf401483e1002a 0x5ec32b4005800e)) (q (w 0x46c0b080a8802f 0x195c09f803b042a 0x12840bd80e30a4e 0x17dc066814504b6) (w 0x8dc06e81690366 0x1c0c004800f011a 0x1c00a8057000a 0x5ec0014021818e))) (q (q (w 0x1402b800f0042 0x1400b40038012 0x56423581cc8013 0x5bc05884cd01ba) (w 0x31c10a81b30c0a 0xc10a80f703a2 0x15c0468009002a 0x2004c007000a)) (q (w 0x59c12a8159033a 0x112c03b83c90742 0x8540b780ed01ba 0x31c05981b30c0a) (w 0x23400480cd002e 0x1c0028003099a 0x2c001c057002a 0x102402080f4800b)))) (q (q (q (w 0x640a881ed03e2 0xc5400280b30076 0x193425083d7092a 0x70410c864f0182) (w 0x6ec2f381b30bee 0x1c0c32a80070006 0x1602b819f011a 0x9240a884090805)) (q (w 0x1bd408a81b30bee 0x195400380e30aa6 0x15c0468005033e 0x3432a400582f6) (w 0x23438181c10432 0x9d408f400982f6 0x192405380830c9a 0x120c179807d030e))) (q (q (w 0x191401c81df0812 0x640f8802500e6 0x86432a81790076 0x240bd80cd0166) (w 0x1c0c00880070382 0x592002c0050006 0x2fa004c1cd024e 0x5ec024400b80f6)) (q (w 0x1600180050022 0xf5c09d814d01e5 0x173c2e080e30a4e 0x179c0cf804d0212) (w 0x8a006c1d50376 0x1c00281bb0bce 0x15841058656801f 0x3435640118366)))))) (q (q (q (q (q (w 0x2c24a400d8cda 0x193439a82b303c2 0x3f40ae810b0a5e 0x2c401a80db006e) (w 0x7440ea800d042a 0x119c320818b0022 0x13426680e30a4e 0x5ec0dd85e7033e)) (q (w 0x14001870300ae 0x2fa005c00f000e 0xac06d80cb0a5e 0x35c13d82150002) (w 0x191400f8321017a 0x940a48491092a 0xec1eb804701a2 0x5ec32b864d02f2))) (q (q (w 0x2cc08380030e06 0x179c2e0800b019a 0x1408485cf0376 0x602b819f000e) (w 0x2e00281c10209 0x2c32b80d9004d 0x5ec02b8005003a 0x113c1e481e6801b)) (q (w 0x12b4255818900f2 0xf643228139036e 0x192c012806902a2 0x193432a82190c6e) (w 0x119c0e0803b0cae 0x2cc0d985f70ac2 0x14001817b019a 0x1c0c046800d000e)))) (q (q (q (w 0x4ac231400f80ae 0x4601d809902a6 0x1204027807108c5 0x29c15b82f3014a) (w 0x7c432280110c92 0xf8401d864d004a 0x5ec06680b301ca 0x1400080030e06)) (q (w 0x6007800d000e 0x2340bd800b0c7d 0x6240ad80848017 0x102409c825b095a) (w 0x17dc23380f102a2 0x195c120817f0366 0x86432a86370c96 0x6cc2b087030382))) (q (q (w 0x2c00380050006 0x22a005c17b011a 0x232007c111010e 0x2c00080030012) (w 0x187c18180968013 0x7c40e6819501f2 0x73c0ea803102fe 0x197c34886950012)) (q (w 0x2c001808d000a 0x5dc01840098002 0xfbc0048013039e 0x1c124801b011a) (w 0x2600580010006 0x5ec0c980870075 0x1c0c1248009020e 0xc0058001000e))))) (q (w 0x34083800e800f 0x140e08703000e 0x12c00580030002 0x32e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h15 h23 h48 h55 h59 h61 h95 h97 h102 h108 h112 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨(R u65 Z443 65),Z1770,(R (R Z2909 u119 119) u128 128),(R Z4029 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2028 48),(R u63 Z3266 63),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1197,Z2283,Z3661,Z1197⟩⟩,⟨⟨(R u65 Z128 65),Z1515,Z2680,(R Z3919 u15 15)⟩,⟨Z542,(R u98 Z1826 98),Z2965,Z4076⟩,⟨Z952,Z2080,Z3333,Z952⟩,⟨Z1265,(R u48 Z2332 48),Z3733,Z1265⟩⟩,⟨⟨(R u65 Z233 65),(R u127 (R u95 Z1592 95) 127),(R (R Z2748 u119 119) u125 125),(R Z3966 u15 15)⟩,⟨Z645,Z1877,Z3003,Z645⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3503,(R u82 Z1007 82)⟩,⟨Z1341,(R u63 (R u48 Z2390 48) 63),Z3787,Z1341⟩⟩,⟨⟨Z344,(R u34 (R u1 Z1663 1) 34),(R (R Z2802 u102 102) u114 114),Z3986⟩,⟨(R u95 Z767 95),(R Z1982 u55 55),Z3196,(R u95 Z767 95)⟩,⟨(R u18 Z1083 18),(R (R Z2195 u44 44) u59 59),Z3614,(R u18 Z1083 18)⟩,⟨Z1411,(R (R Z2537 u97 97) u114 114),Z3831,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1485 95),Z2647,Z3875⟩,⟨(R u65 Z450 65),Z1780,Z2920,(R Z4033 u23 23)⟩,⟨(R u18 Z891 18),Z2043,(R u63 (R u48 Z3270 48) 63),(R u18 Z891 18)⟩,⟨(R Z1205 u23 23),(R Z2302 u61 61),Z3684,(R Z1205 u23 23)⟩⟩,⟨⟨Z172,Z1535,Z2691,Z3938⟩,⟨Z554,(R u108 (R u98 Z1836 98) 108),Z2972,Z4143⟩,⟨Z964,Z2089,Z3341,Z964⟩,⟨Z1288,(R u48 Z2343 48),Z3741,Z1288⟩⟩,⟨⟨Z275,(R u127 (R u95 Z1598 95) 127),Z2753,(R Z3971 u15 15)⟩,⟨Z657,Z1898,(R Z3015 u114 114),Z657⟩,⟨Z1032,(R u34 Z2125 34),Z3551,Z1032⟩,⟨(R (R Z1364 u31 31) u59 59),(R u48 Z2450 48),Z3799,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z353,(R u34 Z1719 34),Z2871,Z4012⟩,⟨(R u48 Z790 48),Z1997,(R Z3201 u61 61),(R u48 Z790 48)⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3619,(R u82 Z1103 82)⟩,⟨Z1429,(R u34 (R u18 Z2557 18) 34),Z3840,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1502,Z2656,Z3882⟩,⟨Z492,Z1791,(R (R Z2934 u59 59) u61 61),Z4057⟩,⟨(R u82 Z910 82),(R (R Z2059 u102 102) u112 112),(R u63 (R u48 Z3274 48) 63),(R u82 Z910 82)⟩,⟨Z1223,(R (R Z2323 u111 111) u125 125),Z3703,Z1223⟩⟩,⟨⟨(R u1 Z205 1),Z1542,Z2700,Z3944⟩,⟨Z559,Z1852,Z2990,Z559⟩,⟨(R u18 Z972 18),Z2096,Z3488,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2361,Z3758,(R u18 Z1303 18)⟩⟩,⟨⟨Z307,Z1617,Z2767,(R Z3977 u15 15)⟩,⟨Z671,(R u34 Z1906 34),(R Z3093 u59 59),Z671⟩,⟨Z1053,(R u98 Z2148 98),Z3577,Z1053⟩,⟨Z1395,(R u48 (R Z2460 u44 44) 48),Z3806,Z1395⟩⟩,⟨⟨Z403,(R u98 Z1736 98),(R Z2881 u55 55),(R Z4018 u23 23)⟩,⟨(R u48 Z797 48),(R (R Z2010 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R u48 Z797 48)⟩,⟨(R u82 Z1115 82),(R u108 Z2258 108),Z3635,(R u82 Z1115 82)⟩,⟨Z1438,Z2597,Z3848,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1509,Z2671,Z3886⟩,⟨Z522,Z1799,(R (R Z2959 u123 123) u125 125),Z4068⟩,⟨Z937,Z2067,Z3323,Z937⟩,⟨Z1228,(R (R Z2328 u111 111) u125 125),Z3719,Z1228⟩⟩,⟨⟨(R u1 Z213 1),(R u127 (R u95 Z1583 95) 127),(R (R Z2726 u55 55) u61 61),(R Z3962 u15 15)⟩,⟨Z628,Z1867,Z2995,Z628⟩,⟨(R u18 Z983 18),Z2103,Z3495,(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),(R (R Z2377 u102 102) u112 112),Z3764,(R u82 Z1319 82)⟩⟩,⟨⟨Z335,(R Z1629 u31 31),Z2781,(R Z3981 u23 23)⟩,⟨Z723,(R u34 Z1922 34),Z3112,Z723⟩,⟨Z1074,(R u98 Z2160 98),Z3595,Z1074⟩,⟨Z1401,Z2511,Z3826,Z1401⟩⟩,⟨⟨(R u1 Z421 1),Z1754,Z2898,(R Z4023 u23 23)⟩,⟨(R Z826 u112 112),(R u48 Z2019 48),(R Z3229 u128 128),(R Z826 u112 112)⟩,⟨(R u95 Z1163 95),(R (R u108 Z2270 108) u112 112),Z3642,(R u95 Z1163 95)⟩,⟨Z1464,(R (R Z2620 u55 55) u59 59),Z3859,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1474 95),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨(R u65 Z446 65),Z1777,(R (R Z2910 u119 119) u128 128),(R Z4030 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2029 48),(R u63 (R u48 Z3267 48) 63),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1200,Z2285,Z3665,Z1200⟩⟩,⟨⟨(R u65 Z129 65),Z1516,Z2681,Z3921⟩,⟨Z543,(R u108 (R u98 Z1827 98) 108),Z2966,Z4078⟩,⟨Z961,Z2083,Z3335,Z961⟩,⟨Z1268,(R u48 Z2333 48),Z3735,Z1268⟩⟩,⟨⟨(R u65 Z237 65),(R u127 (R u95 Z1594 95) 127),(R Z2749 u119 119),(R Z3967 u15 15)⟩,⟨Z648,Z1892,Z3004,Z648⟩,⟨(R u82 Z1008 82),(R Z2115 u97 97),Z3521,(R u82 Z1008 82)⟩,⟨Z1343,(R u63 Z2394 63),Z3789,Z1343⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1666 1) 34),(R (R Z2804 u102 102) u114 114),Z3987⟩,⟨(R Z772 u111 111),(R Z1983 u55 55),(R Z3198 u61 61),(R Z772 u111 111)⟩,⟨(R u18 Z1087 18),(R u108 Z2198 108),Z3615,(R u18 Z1087 18)⟩,⟨Z1412,(R (R Z2538 u97 97) u114 114),Z3833,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1487 95),Z2652,Z3878⟩,⟨(R u65 Z452 65),Z1781,Z2921,Z4034⟩,⟨(R u18 (R Z900 u2 2) 18),Z2044,(R u63 Z3271 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1212,Z2307,Z3686,Z1212⟩⟩,⟨⟨Z174,Z1536,Z2692,(R Z3940 u15 15)⟩,⟨Z556,(R u98 Z1837 98),Z2977,Z4149⟩,⟨Z967,Z2091,Z3432,Z967⟩,⟨(R u18 Z1290 18),(R u48 Z2344 48),Z3745,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u127 (R u95 Z1599 95) 127),Z2755,(R Z3973 u15 15)⟩,⟨Z659,(R (R Z1900 u97 97) u102 102),(R Z3017 u114 114),Z659⟩,⟨Z1043,(R u34 Z2134 34),Z3572,Z1043⟩,⟨(R (R Z1366 u31 31) u59 59),(R u48 (R Z2456 u44 44) 48),Z3800,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z383,(R u34 Z1720 34),Z2875,Z4014⟩,⟨(R u48 Z792 48),(R (R Z2005 u111 111) u119 119),Z3220,(R u48 Z792 48)⟩,⟨(R u82 Z1107 82),(R u108 Z2252 108),Z3620,(R u82 Z1107 82)⟩,⟨Z1430,(R u34 (R u18 Z2560 18) 34),Z3841,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1503,Z2664,Z3883⟩,⟨Z498,Z1792,(R (R Z2935 u59 59) u61 61),Z4063⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2063 u102 102) u112 112),Z3317,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1224,(R Z2324 u111 111),Z3706,Z1224⟩⟩,⟨⟨(R u1 Z206 1),Z1545,(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨(R Z588 u44 44),Z1854,Z2991,(R Z588 u44 44)⟩,⟨(R u18 Z973 18),Z2097,Z3489,(R u18 Z973 18)⟩,⟨(R u18 Z1305 18),Z2362,Z3760,(R u18 Z1305 18)⟩⟩,⟨⟨Z330,Z1618,Z2768,(R Z3978 u15 15)⟩,⟨Z719,(R u34 Z1910 34),(R (R Z3094 u44 44) u59 59),Z719⟩,⟨Z1059,(R u98 Z2151 98),Z3579,Z1059⟩,⟨Z1398,(R u48 (R Z2461 u44 44) 48),Z3813,Z1398⟩⟩,⟨⟨Z404,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R Z2883 u55 55),(R Z4019 u23 23)⟩,⟨Z805,Z2011,(R (R Z3225 u125 125) u128 128),Z805⟩,⟨(R u82 Z1120 82),(R u108 Z2259 108),Z3637,(R u82 Z1120 82)⟩,⟨Z1440,(R (R Z2615 u55 55) u59 59),Z3849,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1510,Z2673,(R Z3897 u15 15)⟩,⟨Z528,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z4069⟩,⟨(R Z938 u23 23),Z2070,Z3325,(R Z938 u23 23)⟩,⟨Z1235,Z2329,Z3721,Z1235⟩⟩,⟨⟨(R u65 Z227 65),(R u127 (R u95 Z1586 95) 127),Z2732,(R (R Z3963 u15 15) u23 23)⟩,⟨Z637,Z1868,Z2997,Z637⟩,⟨(R u18 Z985 18),Z2106,Z3496,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),(R (R Z2381 u102 102) u112 112),Z3765,(R u82 Z1323 82)⟩⟩,⟨⟨Z336,(R Z1630 u31 31),Z2783,(R Z3982 u23 23)⟩,⟨Z751,Z1958,(R (R Z3119 u123 123) u128 128),Z751⟩,⟨Z1076,Z2170,Z3596,Z1076⟩,⟨Z1403,Z2512,Z3828,Z1403⟩⟩,⟨⟨(R u1 Z424 1),Z1763,(R (R Z2906 u119 119) u128 128),(R Z4024 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2020 48),(R u63 Z3235 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u95 Z1172 95),(R (R u108 Z2275 108) u112 112),Z3644,(R u95 Z1172 95)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2623,Z3860,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1476 95),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R u65 Z447 65),Z1778,(R Z2911 u128 128),(R Z4031 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2031 48),(R u63 Z3268 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,(R Z2297 u61 61),Z3670,Z1202⟩⟩,⟨⟨(R u65 Z130 65),Z1521,Z2682,(R Z3922 u23 23)⟩,⟨Z545,(R u98 Z1828 98),Z2968,Z4103⟩,⟨Z962,Z2086,Z3337,Z962⟩,⟨Z1271,(R u48 Z2341 48),Z3737,Z1271⟩⟩,⟨⟨(R u65 Z238 65),(R u127 (R u95 Z1595 95) 127),(R (R Z2750 u119 119) u125 125),(R Z3969 u15 15)⟩,⟨Z651,Z1893,Z3010,Z651⟩,⟨(R u82 Z1009 82),Z2117,Z3524,(R u82 Z1009 82)⟩,⟨Z1349,(R u63 Z2396 63),Z3791,Z1349⟩⟩,⟨⟨Z346,(R u34 (R u1 Z1668 1) 34),(R (R Z2805 u102 102) u114 114),Z4005⟩,⟨Z777,(R Z1984 u55 55),(R Z3199 u61 61),Z777⟩,⟨(R u18 Z1089 18),(R u108 Z2205 108),Z3616,(R u18 Z1089 18)⟩,⟨Z1413,(R (R Z2539 u97 97) u114 114),Z3835,Z1413⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1500,Z2653,Z3880⟩,⟨Z455,Z1789,Z2922,Z4035⟩,⟨(R u82 Z906 82),Z2047,(R u63 (R u48 Z3272 48) 63),(R u82 Z906 82)⟩,⟨Z1215,Z2311,Z3690,Z1215⟩⟩,⟨⟨Z184,Z1539,(R Z2697 u114 114),Z3942⟩,⟨Z557,(R u108 (R u98 Z1839 98) 108),Z2978,Z4157⟩,⟨Z970,Z2093,Z3446,Z970⟩,⟨(R u18 Z1297 18),(R u48 Z2345 48),Z3749,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u95 Z1600 95),Z2757,(R Z3975 u15 15)⟩,⟨Z664,(R (R Z1901 u97 97) u102 102),Z3071,Z664⟩,⟨(R Z1044 u23 23),(R u34 Z2135 34),Z3574,(R Z1044 u23 23)⟩,⟨(R u95 Z1372 95),(R u48 (R Z2458 u44 44) 48),Z3801,(R u95 Z1372 95)⟩⟩,⟨⟨Z401,(R u34 Z1723 34),Z2878,Z4015⟩,⟨(R u48 Z793 48),(R (R Z2008 u111 111) u119 119),Z3221,(R u48 Z793 48)⟩,⟨(R u82 Z1109 82),(R u108 Z2253 108),Z3632,(R u82 Z1109 82)⟩,⟨Z1433,(R u34 (R u18 Z2561 18) 34),Z3842,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1504,Z2665,Z3884⟩,⟨Z512,(R Z1794 u97 97),(R (R Z2938 u59 59) u61 61),Z4064⟩,⟨Z917,Z2064,Z3318,Z917⟩,⟨Z1226,(R (R Z2325 u111 111) u125 125),Z3716,Z1226⟩⟩,⟨⟨(R u1 Z207 1),Z1546,(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨Z612,Z1855,Z2992,Z612⟩,⟨(R u18 Z974 18),Z2100,Z3491,(R u18 Z974 18)⟩,⟨(R u18 Z1306 18),Z2365,Z3762,(R u18 Z1306 18)⟩⟩,⟨⟨Z331,Z1623,Z2778,(R Z3979 u15 15)⟩,⟨Z720,(R u34 Z1911 34),(R (R Z3096 u44 44) u59 59),Z720⟩,⟨Z1065,(R u108 (R u98 Z2154 98) 108),Z3589,Z1065⟩,⟨Z1399,Z2488,Z3817,Z1399⟩⟩,⟨⟨(R u1 Z417 1),Z1746,(R Z2884 u55 55),(R Z4020 u23 23)⟩,⟨Z814,(R u48 Z2013 48),(R (R Z3226 u125 125) u128 128),Z814⟩,⟨(R u82 Z1121 82),(R u108 Z2265 108),Z3639,(R u82 Z1121 82)⟩,⟨Z1441,(R (R Z2616 u55 55) u59 59),Z3854,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1513,Z2678,(R Z3900 u23 23)⟩,⟨Z532,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4073⟩,⟨(R Z940 u23 23),Z2076,Z3327,(R Z940 u23 23)⟩,⟨Z1236,(R u48 Z2330 48),Z3722,Z1236⟩⟩,⟨⟨(R u65 Z231 65),(R u127 (R u95 Z1588 95) 127),Z2736,(R Z3964 u15 15)⟩,⟨Z638,Z1872,Z2998,Z638⟩,⟨(R u82 Z997 82),Z2109,Z3498,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R u63 (R u48 Z2385 48) 63),Z3773,(R u82 Z1325 82)⟩⟩,⟨⟨Z341,(R Z1631 u31 31),Z2788,Z3984⟩,⟨(R u95 Z758 95),Z1959,Z3177,(R u95 Z758 95)⟩,⟨(R u18 Z1077 18),(R (R Z2191 u44 44) u59 59),Z3601,(R u18 Z1077 18)⟩,⟨Z1404,Z2513,Z3829,Z1404⟩⟩,⟨⟨(R u1 Z426 1),Z1764,(R (R Z2907 u119 119) u128 128),(R Z4026 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1178 u119 119),Z2276,Z3649,(R Z1178 u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2624,Z3861,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u95 Z1484 95),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u65 Z449 65),Z1779,Z2912,(R Z4032 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2034,(R u63 Z3269 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1203 u23 23),(R Z2300 u61 61),Z3680,(R Z1203 u23 23)⟩⟩,⟨⟨Z139,Z1533,Z2690,Z3925⟩,⟨Z551,(R u98 Z1829 98),Z2969,Z4131⟩,⟨Z963,Z2088,Z3339,Z963⟩,⟨Z1282,(R u48 Z2342 48),Z3739,Z1282⟩⟩,⟨⟨(R u65 Z239 65),(R u127 (R u95 Z1597 95) 127),(R (R Z2752 u119 119) u125 125),(R Z3970 u15 15)⟩,⟨Z653,Z1894,(R Z3013 u114 114),Z653⟩,⟨Z1023,(R u34 Z2122 34),Z3546,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z2399 63),Z3794,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z347,(R u34 (R u1 Z1669 1) 34),Z2859,Z4007⟩,⟨Z789,Z1985,(R Z3200 u61 61),Z789⟩,⟨(R u18 Z1094 18),Z2211,Z3618,(R u18 Z1094 18)⟩,⟨Z1424,(R u34 (R u18 Z2551 18) 34),Z3837,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1501,Z2655,Z3881⟩,⟨Z486,Z1790,(R (R Z2933 u59 59) u61 61),Z4050⟩,⟨(R u82 Z907 82),Z2056,(R u63 Z3273 63),(R u82 Z907 82)⟩,⟨Z1218,Z2320,Z3697,Z1218⟩⟩,⟨⟨(R Z191 u66 66),Z1541,(R Z2699 u114 114),(R Z3943 u23 23)⟩,⟨Z558,(R u98 Z1841 98),Z2989,Z4161⟩,⟨(R u18 Z971 18),Z2094,Z3447,(R u18 Z971 18)⟩,⟨(R u18 Z1299 18),Z2354,Z3756,(R u18 Z1299 18)⟩⟩,⟨⟨Z300,Z1606,Z2762,(R Z3976 u15 15)⟩,⟨Z665,(R (R Z1903 u97 97) u102 102),(R (R Z3092 u44 44) u59 59),Z665⟩,⟨(R Z1046 u23 23),(R u108 (R u98 Z2145 98) 108),Z3575,(R Z1046 u23 23)⟩,⟨Z1394,(R u48 Z2459 48),Z3803,Z1394⟩⟩,⟨⟨Z402,(R u34 (R Z1729 u2 2) 34),(R Z2880 u55 55),(R Z4017 u23 23)⟩,⟨(R u48 Z796 48),(R (R Z2009 u111 111) u119 119),Z3223,(R u48 Z796 48)⟩,⟨(R u82 Z1113 82),(R u108 Z2257 108),Z3633,(R u82 Z1113 82)⟩,⟨Z1436,Z2594,Z3847,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1507,Z2670,Z3885⟩,⟨Z516,(R Z1796 u97 97),Z2946,Z4067⟩,⟨Z926,Z2065,Z3319,Z926⟩,⟨Z1227,(R (R Z2326 u111 111) u125 125),Z3718,Z1227⟩⟩,⟨⟨(R u1 Z211 1),Z1547,(R (R Z2724 u55 55) u61 61),(R Z3961 u15 15)⟩,⟨Z618,Z1866,Z2994,Z618⟩,⟨(R u18 Z981 18),Z2102,Z3493,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),Z2374,Z3763,(R u82 Z1316 82)⟩⟩,⟨⟨Z333,(R Z1628 u31 31),Z2779,(R Z3980 u15 15)⟩,⟨Z721,(R u34 Z1916 34),(R u108 Z3111 108),Z721⟩,⟨Z1070,(R u108 (R u98 Z2157 98) 108),Z3591,Z1070⟩,⟨Z1400,Z2499,Z3823,Z1400⟩⟩,⟨⟨(R u1 Z420 1),Z1751,Z2897,(R Z4022 u23 23)⟩,⟨Z817,(R u48 Z2016 48),(R (R Z3227 u125 125) u128 128),Z817⟩,⟨(R u95 Z1160 95),(R u108 Z2269 108),Z3641,(R u95 Z1160 95)⟩,⟨Z1452,(R (R Z2619 u55 55) u59 59),Z3858,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1514,Z2679,Z3902⟩,⟨Z539,(R Z1824 u44 44),(R (R Z2964 u123 123) u125 125),Z4074⟩,⟨Z950,Z2077,Z3328,Z950⟩,⟨Z1248,(R u48 Z2331 48),Z3724,Z1248⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R u95 Z1589 95) 127),(R (R Z2747 u119 119) u125 125),(R Z3965 u15 15)⟩,⟨(R Z640 u15 15),Z1874,Z3001,(R Z640 u15 15)⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3500,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R u63 (R u48 Z2388 48) 63),Z3784,(R u82 Z1332 82)⟩⟩,⟨⟨Z342,(R Z1658 u128 128),Z2794,Z3985⟩,⟨(R u95 Z764 95),(R Z1979 u55 55),Z3194,(R u95 Z764 95)⟩,⟨(R u18 Z1081 18),(R (R Z2193 u44 44) u59 59),Z3613,(R u18 Z1081 18)⟩,⟨Z1407,Z2525,Z3830,Z1407⟩⟩,⟨⟨(R u65 Z441 65),Z1769,(R Z2908 u119 119),(R Z4028 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2025 48),(R u63 Z3265 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2281,Z3654,Z1182⟩,⟨(R (R Z1471 u31 31) u61 61),Z2630,Z3864,(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
