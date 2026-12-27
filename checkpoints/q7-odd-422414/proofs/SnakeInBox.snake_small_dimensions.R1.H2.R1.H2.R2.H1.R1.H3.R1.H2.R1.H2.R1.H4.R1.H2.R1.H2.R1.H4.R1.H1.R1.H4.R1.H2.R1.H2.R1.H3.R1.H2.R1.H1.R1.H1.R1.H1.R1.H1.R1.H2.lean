import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1557620 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 131957301805228) (lf 141838208024582) (lf 141838208024582)) (node (lf 10671571094) (lf 3391835) (lf 10671571094) (lf 10671571094)) (lf 12685090997) (lf 15906611405)) (node (node (lf 3154239499) (lf 136905641107641) (lf 3154239499) (lf 3154239499)) (node (lf 127005875364007) (lf 3506559) (lf 127005875364007) (lf 127005875364007)) (lf 66524816023577) (lf 1761367)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 3020251149) (lf 1753174) (lf 3020251149) (lf 3020251149)) (lf 1581121) (lf 14564270233)) (node (node (lf 101715094462601) (lf 3522871) (lf 101715094462601) (lf 101715094462601)) (lf 106114751783081) (lf 6912925767) (lf 15571148966))) (node (node (node (lf 11208417415) (lf 132507057660081) (lf 11208417415) (lf 11208417415)) (node (lf 2214797329) (lf 3285391) (lf 2214797329) (lf 2214797329)) (lf 1396146674501828630) (lf 7583965201)) (node (node (lf 783705509597364358) (lf 136905573990584) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825606697) (lf 136349106503696) (lf 3825606697) (lf 3825606697)) (lf 136902151184567) (lf 118761685926086)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (lf 12684992653) (lf 11806492703664302850080) (lf 1810525)) (node (node (lf 972861642219094152) (lf 3522875) (lf 972861642219094152) (lf 972861642219094152)) (lf 106114751733905) (lf 126457260597382) (lf 66528037642343))) (node (node (node (lf 900812294652502150) (lf 132506990543024) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1417385) (lf 3277173) (lf 1417385) (lf 1417385)) (lf 101167352037526) (lf 14027399313)) (node (node (lf 792713258540826760) (lf 1941725) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416589993) (lf 136349643374616) (lf 12416589993) (lf 12416589993)) (lf 136902151184553) (lf 66526426882073)) (node (node (lf 47832447049751) (lf 3522847) (lf 47832447049751) (lf 47832447049751)) (lf 97318524477583) (lf 12953551024) (lf 14832836817)) (node (node (lf 10403070090) (lf 3260741) (lf 10403070090) (lf 10403070090)) (lf 3691421747) (lf 14564335817) (lf 132506789404873))) (node (node (node (lf 1171471) (lf 16712114357) (lf 1171471) (lf 1171471)) (node (lf 30239724216359) (lf 3416479) (lf 30239724216359) (lf 30239724216359)) (lf 66524816023607) (lf 1744981)) (node (node (lf 3422724115) (lf 3129472) (lf 3422724115) (lf 3422724115)) (node (lf 3154485291) (lf 1490998) (lf 3154485291) (lf 3154485291)) (lf 1548349) (lf 14564384921)) (node (node (lf 118209782161559) (lf 3457327) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 1745097) (lf 1769680)) (node (node (lf 157232310509590) (lf 3457359) (lf 157232310509590) (lf 157232310509590)) (lf 1482805) (lf 14564270217) (lf 1117020816129196200)))) (node (node (node (node (lf 1138823) (lf 1974385) (lf 1138823) (lf 1138823)) (node (lf 10671571086) (lf 3490139) (lf 10671571086) (lf 10671571086)) (lf 16443187381) (lf 22415016006)) (node (node (lf 3154239495) (lf 136904835801273) (lf 3154239495) (lf 3154239495)) (node (lf 127005875298439) (lf 3539327) (lf 127005875298439) (lf 127005875298439)) (lf 106115288719541) (lf 1540279456911474710)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 1884262) (lf 12684992683) (lf 12684992683)) (lf 11806208974138999439392) (lf 16711884953)) (node (node (lf 119309428007061) (lf 3391803) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607919) (lf 5839052807) (lf 127558852591782))) (node (node (node (lf 13355901063) (lf 132506789224625) (lf 13355901063) (lf 13355901063)) (node (lf 4362346521) (lf 3375473) (lf 4362346521) (lf 4362346521)) (lf 1396146674501730326) (lf 16174948557)) (node (node (lf 97316511015049) (lf 136904768684216) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879653543) (lf 100065759117336) (lf 11879653543) (lf 11879653543)) (lf 106115288703129) (lf 118761685926038)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 26941189316623) (lf 106115557171377) (lf 761933)) (node (node (lf 972878684850667668) (lf 3375425) (lf 972878684850667668) (lf 972878684850667668)) (lf 132504104607913) (lf 14027399367) (lf 66528037642313))) (node (node (node (lf 10403045515) (lf 132506722107568) (lf 10403045515) (lf 10403045515)) (node (lf 1482921) (lf 3375481) (lf 1482921) (lf 1482921)) (lf 100617260679318) (lf 16174948497)) (node (node (lf 936845489248256140) (lf 1941693) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879653513) (lf 1294366) (lf 11879653513) (lf 11879653513)) (lf 136902151184537) (lf 14564384981)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (lf 96768768688294) (lf 12953518256) (lf 14765719760)) (node (node (lf 1279072875734892564) (lf 3375437) (lf 1279072875734892564) (lf 1279072875734892564)) (lf 3691405331) (lf 15638077641) (lf 136905372803273))) (node (node (node (lf 25840603766799) (lf 13872528070710125068344) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239724199943) (lf 3359103) (lf 30239724199943) (lf 30239724199943)) (lf 31339772715033) (lf 14832836821)) (node (node (lf 5570453523) (lf 8658034801) (lf 5570453523) (lf 5570453523)) (node (lf 3154468875) (lf 136351656640566) (lf 3154468875) (lf 3154468875)) (lf 532541) (lf 16711885013)) (node (node (lf 100615985488007) (lf 3506479) (lf 100615985488007) (lf 100615985488007)) (lf 35737416622097) (lf 1745101) (lf 14765719760)) (node (node (lf 157232310509582) (lf 3490127) (lf 157232310509582) (lf 157232310509582)) (lf 3557187605) (lf 12249124504285802504204) (lf 1117024664621220008)))) (node (node (node (node (lf 1204359) (lf 13577380161131920359472) (lf 1204359) (lf 1204359)) (node (lf 10671538318) (lf 3514795) (lf 10671538318) (lf 10671538318)) (lf 12685058197) (lf 22415015950)) (node (node (lf 3154370575) (lf 136905574121688) (lf 3154370575) (lf 3154370575)) (node (lf 1035923583082487942) (lf 131951059927056) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 136901614297269) (lf 1540279456911376406)) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 1966192) (lf 12685025453) (lf 12685025453)) (lf 11806492703664571351072) (lf 2834524)) (node (node (lf 119309428007049) (lf 3473723) (lf 119309428007049) (lf 119309428007049)) (lf 106114751766673) (lf 127008023060679) (lf 15503769766))) (node (node (node (lf 13356032135) (lf 132506990739664) (lf 13356032135) (lf 13356032135)) (node (lf 4362346513) (lf 3482023) (lf 4362346513) (lf 4362346513)) (lf 101167352135846) (lf 14027432081)) (node (node (lf 114908697059465) (lf 2007261) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524455) (lf 105563317338136) (lf 12416524455) (lf 12416524455)) (lf 136902151184565) (lf 118761685827734)) (node (node (lf 30238247673863) (lf 3522845) (lf 30238247673863) (lf 30238247673863)) (lf 1360113478899417102) (lf 106115490054320) (lf 1810645)) (node (node (lf 972878684850667656) (lf 3522881) (lf 972878684850667656) (lf 972878684850667656)) (lf 132504104607889) (lf 14564270279) (lf 66528037642281))) (node (node (node (lf 11476787339) (lf 204517015191604) (lf 11476787339) (lf 11476787339)) (node (lf 12081004712) (lf 3449251) (lf 12081004712) (lf 12081004712)) (lf 1515577) (lf 1728595)) (node (node (lf 936845489248239752) (lf 16443613405) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15637815465) (lf 1425454) (lf 15637815465) (lf 15637815465)) (lf 21072674866) (lf 14564384969)) (node (node (lf 87421443301511) (lf 3260709) (lf 87421443301511) (lf 87421443301511)) (lf 96768768688270) (lf 178126521466952) (lf 1802456)) (node (node (lf 1279072875734892556) (lf 3408207) (lf 1279072875734892556) (lf 1279072875734892556)) (lf 1378131176279400466) (lf 14027399305) (lf 136905372803241))) (node (node (node (lf 2080514063) (lf 13872528070709319761976) (lf 2080514063) (lf 2080514063)) (node (lf 127005338443943) (lf 3383707) (lf 127005338443943) (lf 127005338443943)) (lf 66524279136297) (lf 16443482325)) (node (node (lf 10134659219) (lf 8658034753) (lf 10134659219) (lf 10134659219)) (node (lf 385067) (lf 1572928) (lf 385067) (lf 385067)) (lf 12953559221) (lf 14564368537)) (node (node (lf 118209782210711) (lf 3522863) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446929) (lf 14228750536) (lf 1612345848116068390)) (node (node (lf 1288047087694561294) (lf 3539279) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 7852171315) (lf 14832771277) (lf 62129722466349)))) (node (node (node (node (lf 9597689991) (lf 132507057856721) (lf 9597689991) (lf 9597689991)) (node (lf 2214846481) (lf 3424615) (lf 2214846481) (lf 2214846481)) (lf 1499191) (lf 1712209)) (node (node (lf 96217938927759) (lf 136905574121656) (lf 96217938927759) (lf 96217938927759)) (node (lf 1384489) (lf 1179664) (lf 1384489) (lf 1384489)) (lf 106115288719529) (lf 119311441649815)) (node (node (lf 116560313360530) (lf 3514795) (lf 116560313360530) (lf 116560313360530)) (node (lf 15906250925) (lf 2031736) (lf 15906250925) (lf 15906250925)) (lf 11806492703664571285536) (lf 2834514)) (node (node (lf 828746454143238280) (lf 3506491) (lf 828746454143238280) (lf 828746454143238280)) (lf 132504104607917) (lf 117661167575174) (lf 1908841))) (node (node (node (lf 900812294115631238) (lf 132506990739632) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 160532187676712) (lf 3178869) (lf 160532187676712) (lf 160532187676712)) (lf 101167352135830) (lf 16174948553)) (node (node (lf 114910844559497) (lf 2007229) (lf 114910844559497) (lf 114910844559497)) (node (lf 15637749927) (lf 1245208) (lf 15637749927) (lf 15637749927)) (lf 106115288604825) (lf 1777753)) (node (node (lf 47832447000599) (lf 3490079) (lf 47832447000599) (lf 47832447000599)) (lf 1360113478899384334) (lf 12953551032) (lf 1810637)) (node (node (lf 972878684850651272) (lf 3547567) (lf 972878684850651272) (lf 972878684850651272)) (lf 8855234388183685070992) (lf 15638012103) (lf 136905372803303))) (node (node (node (lf 3020005387) (lf 16712114389) (lf 3020005387) (lf 3020005387)) (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (lf 35737953558553) (lf 14228807826)) (node (node (lf 1204243) (lf 134156258083004) (lf 1204243) (lf 1204243)) (node (lf 15637881001) (lf 105565330604086) (lf 15637881001) (lf 15637881001)) (lf 21072674858) (lf 16711885015)) (node (node (lf 100615985504407) (lf 3408175) (lf 100615985504407) (lf 100615985504407)) (lf 96768768655502) (lf 1679561) (lf 1802448)) (node (node (lf 1302559) (lf 3440975) (lf 1302559) (lf 1302559)) (lf 12081062034) (lf 15638143177) (lf 1080992019110232232))) (node (node (node (lf 3154255887) (lf 136905641238713) (lf 3154255887) (lf 3154255887)) (node (lf 127005875314855) (lf 3473791) (lf 127005875314855) (lf 127005875314855)) (lf 66524279136281) (lf 14832803989)) (node (node (lf 10403094675) (lf 8657969217) (lf 10403094675) (lf 10403094675)) (node (lf 11544125578) (lf 136352327729216) (lf 11544125578) (lf 11544125578)) (lf 12953559213) (lf 16711885001)) (node (node (lf 7896026202252887867526) (lf 3162419) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106114751783085) (lf 1630279) (lf 15571148998)) (node (node (lf 157232243326990) (lf 3490135) (lf 157232243326990) (lf 157232243326990)) (lf 12416622771) (lf 15906513101) (lf 16175177933)))))
set_option maxRecDepth 65536 in
private def p1557620 : Prog := (q (q (q (q (q (q (q (q (w 0x9aa164c17102b9 0x92413642cb853a 0x92c14d823884db 0xa4c14e829a8497) (w 0xb361248250853b 0xa8a150c2a10471 0x94612882390492 0x97a167c0bd0199)) (q (w 0x23c07a8253052e 0x97e05081e081eb 0x54a13cc28d04f1 0x63c0ec428d81d6) (w 0x9ee142827a85a3 0x91c133425b84b6 0x7340ae42678506 0x91412c42d3839e))) (q (q (w 0x966124825c848b 0x97609f80df02a1 0xb4a123c247049d 0xa64140424f831e) (w 0x4fc07381508503 0x4140cf804685ab 0x11a01ec03d033f 0xb2c14d403f807e)) (q (w 0x84a023c239028e 0x87214dc17102ee 0xa5c12042cb8526 0x94e047800104a6) (w 0x612182410001 0x906131829904ad 0x90e08b81190561 0x802124c24904d1)))) (q (q (q (w 0x5e401a42018412 0x82604b810a82f3 0xa1a131c11f057d 0x6cc0ea4269852a) (w 0x84405a81f8850f 0x6d40ae41f9841a 0x6fc0ae42958366 0x8a405b81f6852f)) (q (w 0x3640a94299844a 0x54c08081508563 0x3c40798252857f 0x3ce0c7815c81e3) (w 0xb5e0ec817d03a9 0x10604180410109 0xb660a980c5029d 0xb6e0eb817103a9))) (q (q (w 0x8a20b6c16d02cd 0x86a16ec225016e 0x83a10dc239053a 0x6f40ae429d81d6) (w 0x79c10942df8382 0x4840a4821d01b2 0xa5e0dd8296843b 0x42079c18b01e5)) (q (w 0x4601a8033000e 0x9fa019c2070449 0x924151427f850a 0x986137826085c3) (w 0x42611c81090546 0x6aa171c04f023e 0x6a20d5c1a90016 0x2920b4c1ab02d2))))) (q (q (q (q (w 0x26086810f0012 0x892087c03303a5 0x2bc0fb41ab83de 0xa0e142828285cb) (w 0xa1609a82e10471 0x23a170c1610305 0x9c40aa408f84aa 0x5ee139817a82ab)) (q (w 0x8e212ac2a30471 0x9bc1264239853e 0x23e144808e849b 0x8020aac28902a9) (w 0x7240eb417f82fe 0x9be125826a8403 0x5220fcc1ff03f1 0x2a407a414984de))) (q (q (w 0x17602e81ac8153 0x1e207ac00500e1 0x51203cc2a1048e 0x4540a7426f84da) (w 0x53c06280ee84e3 0x1140cb40ef82a6 0x542022c1ad0352 0x5bc0f0419781da)) (q (w 0x3cc0eb41ad83ca 0x1b401e806e84e7 0xa1c139403d829e 0x5640b5804480db) (w 0x5640b2804484e7 0xa26094814c850f 0x44c08880ff01ed 0x16e02d80a301ff)))) (q (q (q (w 0x28e0cd817d0591 0x44e10c8125044d 0x5f60ac82170531 0x4fc14cc13d0129) (w 0x1f6028807c853f 0x3a151c129029d 0x99c09b402b8056 0xa7e14f814e84cf)) (q (w 0x572164c2190451 0x6fc169419d833a 0x4da0dfc1d903ae 0x2d40fd42e78492) (w 0x48415d40b582ee 0xba605f80d28577 0xbae095812f0129 0x4da176c0a10221))) (q (q (w 0x62410242418482 0x38406f8094840b 0x59e0d6816685df 0x6b605880ad01a5) (w 0x54a109c0f30425 0x6440ae42f18262 0x5dc17242f3831a 0x2fa172c2270452)) (q (w 0x2440d680d7002a 0x74a056c0b1015a 0x43c11b41ad81e6 0x5dc0fd410f85a6) (w 0x7ee0b981fa85eb 0x38417bc12702a5 0x7540b9819c85f3 0x8a411581d905ae)))))) (q (q (q (q (q (w 0x6a40b7816882e7 0x37c09f814c82d3 0x5600a80d2833b 0x444086804301ed) (w 0x4360ba800e8087 0xb4200ac01501ad 0x7620d4c15705be 0x31c0bf42d1852a)) (q (w 0x5fe0b88272818f 0x87202dc00500b5 0x4ec023421d847a 0xe00180f4808f) (w 0x3d6091813d0299 0x2920eec16103b9 0x83a052c0f7000a 0x58416140f78466))) (q (q (w 0x2ae05580428467 0x53a013c0270109 0x7a41634273827a 0x59c0f242d78586) (w 0x8ce11981a482cf 0x44217dc189054d 0x2cc01e42fd8016 0x33217fc15303aa)) (q (w 0x4fc04a42418482 0x7d411782268603 0x7520fac29f029e 0x7cc111822785a6) (w 0xc0e0fa814b041e 0x87c0f98223021d 0x8dc0e8820c821f 0x8b40ea41d1844a)))) (q (q (q (w 0xc0c08781d10442 0x8d40d6410f83ea 0x7fc14b8225042e 0xb4c0ed41ad821e) (w 0xa5c0d681f3040e 0x252087c10f03fe 0x8dc07381038206 0x75a073c29d041e)) (q (w 0x39e0738151018e 0x8320a5c14b01ed 0x52c0738231049e 0x39c07b814c81cf) (w 0x33412d818481ef 0x53614c814e8297 0x39c07b80eb053d 0x3de0e1817281cf))) (q (q (w 0x3e0ba802d001d 0x542016c1190291 0x99c0e2417381ca 0x6b6173825482eb) (w 0x53a0e8c0dd0409 0x6f4179412b8256 0x8da0edc1d503ae 0x5720f9c1d7018e)) (q (w 0x576108829b0302 0x2ec04d809901e1 0x64c0eb41818172 0x5760cd815c83eb) (w 0x8a20cdc01505d1 0x44c10c81f702ee 0x96012807a8227 0x75c0c6829703a9))))) (q (q (q (q (w 0x5dc0c882d282ef 0x2f41204177837e 0x32c06b82b4831b 0x32e06c8019012e) (w 0x35e12182bb0555 0x7de12182630559 0x10a04bc09703b9 0x7bc115409f813e)) (q (w 0x7be10b822883bb 0xa320b9c13f02e5 0x24c04f41ff824e 0x92c165409f824e) (w 0x5b2103c1e9040b 0x10a0b6c00b034e 0xa2004c009014a 0xa604080850026))) (q (q (w 0x3a052c01f054d 0x8fc0e8400f800e 0x4be09782fe834f 0x54a016c23d0059) (w 0x7460a7813d0156 0x9ca106c0e905ed 0xb7c0ec41238246 0x4fc0e88094841f)) (q (w 0xb3a0e8c123029e 0x39411c8245014a 0x49c0a880d9012a 0x49c180812303a2) (w 0x420e8c12303a2 0x1ba008c1d902f2 0x252037c1d9021a 0x7fc15a80e3057e)))) (q (q (q (w 0x2be057819a821b 0x2520bcc1d10569 0x5e412e812305f2 0x66e0fb82b682f3) (w 0xaa20c8c19103b1 0xb4a0c4c23b0312 0x35415a41b5836a 0xb0206ac019003e)) (q (w 0xad40b480d3012e 0x50c0e380db032a 0x9dc136828104d2 0x3540c2827d04ea) (w 0x4e408080950186 0x79c1058115046e 0x89416e82290066 0xaf40d5808d0586))) (q (q (w 0x61c08782d3042e 0x6ec0c982a7031e 0x692019c1bf01e6 0x3417e409784fe) (w 0x7640bf82d2801b 0x2f40a540d583aa 0x1a4051803481b7 0x1a6128807e806b)) (q (w 0x71203fc0eb02b9 0x28e0e482a10506 0x7f40bd40eb83ae 0x23c0aa80170396) (w 0xa440b1803b0002 0x8540d281a3051e 0x9fc0f681eb01fa 0xa8412582050436))))))) (q (q (q (q (q (q (w 0xae408f804f05c6 0x6cc16381790582 0x7340ea81af0376 0x3ac0c382f30332) (w 0x61578089054e 0x411d8177058d 0x61578089054e 0x1fc04a80c90021)) (q (w 0x7d40cb82bf03b2 0x416280ed0326 0x61578089054e 0x6b412c8181019d) (w 0x460528255050a 0x6a400bc2d303ad 0x154037403b8002 0x7340ea405580d6))) (q (q (w 0x401d80f3037a 0x7c06c82ce8077 0x9741538151056a 0x95412c8173027e) (w 0x409982c70476 0x1ae16c803b058a 0xbbc07480110569 0xb1c11d813d012a)) (q (w 0x54c06c803b058a 0x1ac175814f0272 0x4600080570572 0xf40cf802f00a9) (w 0x70c0ea81d9025e 0x53c0a980530022 0x46000806b05d6 0x764097800f0079)))) (q (q (q (w 0x1c015400f83aa 0x1e04a810500ce 0x24c059803f00cd 0x3c0e081bd000e) (w 0x53c00880850102 0x403582eb02a6 0x3e04382a6800f 0x54c00382b301d2)) (q (w 0x54c0a780c50532 0x3e072800e8023 0x76a015c00105d6 0x32404382a7006a) (w 0x18c032802b02a2 0x4417580070566 0x28c0ea402b8002 0x4cc163823b0056))) (q (q (w 0xec16280010022 0x1c00782b28057 0x1a2007c00105d6 0x21c15380310032) (w 0x8ec00781510192 0x4cc1758061058e 0xacc01d82c50002 0x440158049000e)) (q (w 0x1e0e081908003 0x7040468191054d 0x76c00082bd05a6 0x3c04682a6801f) (w 0xaba007c001057a 0x415e800f0116 0xaf411e82c68003 0xb1411f82bc801f))))) (q (q (q (q (w 0x3e019800e8023 0x42015c0d70335 0xbcc0eb400f801e 0xbe0c882268023) (w 0x952018c1870309 0x32c085403384de 0x76c00382d2806b 0x7340f88212800f)) (q (w 0xa4c10e403b85a6 0x25c150403d84d6 0x1f2029c161007f 0x15615c82b30002) (w 0xc613c803103ad 0x40a025c04b00f1 0x15e0a8814f0162 0x1ea030c1bb03dd))) (q (q (w 0x31404a406384a2 0x252032c20d02a6 0x8340b980678246 0x48c03282a280d3) (w 0x8bc17240658252 0x1a6034800e80d7 0x44a037c23b040d 0x624162407b824a)) (q (w 0xaa411d82a480fb 0xb540ff806680ff 0x21e12e809480cf 0x7c09182b505f2) (w 0x5e4034806700fe 0x9940e48030803f 0x712018c13702ea 0x61c12b82810402)))) (q (q (q (w 0x36403fc0db059e 0x2f4018813902a2 0xc616a810d003e 0x364034807d01b5) (w 0xad400f812702a6 0x2260bc803105f2 0xad4045c0d901b5 0x25409f825d02a2)) (q (w 0x1a403e81230112 0x7e00f803102f2 0x24c00f81290155 0x3d409480428063) (w 0x5b40f24043803e 0x44404982c900f6 0x10a034c01f0252 0x7c094828900d6))) (q (q (w 0x2540ce80088087 0x7c094803100f6 0x19407740098086 0x10e018801f0252) (w 0x67405080690129 0x7c09480310086 0x27c04a40318012 0xc414480f5027e)) (q (w 0x26033801f0012 0xa9a00fc0450581 0xc615e82c5034e 0x10e17a81fb03b1) (w 0x30401c80fb0151 0x1d40398145028e 0x6b201cc24d04da 0x13c02940458276)))))) (q (q (q (q (q (w 0xa140c081ac80a7 0x19e090806e80cb 0xbb2006c1150019 0x2c07f405980b2) (w 0x160f28167000a 0x2e050805b02cd 0x54c04a80b701cd 0x29403f405b857e)) (q (w 0xb5402d80d901da 0x3a4052405b856a 0x4c415882f1031a 0x4e409e813f012a) (w 0xb1411d82c7056a 0xbec045406980b6 0x2540a88173014a 0x1a40a78131025a))) (q (q (w 0x16c162823b058e 0x4031405b856a 0x6e15382b30036 0x194084813904e1) (w 0x96406680cf0302 0x194085406384aa 0x5440a98139022a 0x98403180d900d3)) (q (w 0xc014406384aa 0x29403180490102 0x16c00482b90036 0x3e4129401b856a) (w 0x2ec05c809b0132 0x39406680cf012a 0x2415c80d901d2 0xabc02680f08053)))) (q (q (q (w 0xae404a82eb014e 0x2ec05c813f0012 0x54c09c81ad050a 0xdc0148151057e) (w 0x21400980710032 0x95412c80490102 0x95413080688027 0xabc07b82c68053)) (q (w 0x45408d811d006f 0x19405c80f10216 0x95413081ad050a 0x7ca024c0090572) (w 0x15c02f802f036a 0x25402481390256 0xc01480e901ca 0x840418041010a))) (q (q (w 0x4c03180190046 0x92001c0090572 0x91c00182b30002 0x16c15a801b0542) (w 0x2f409d81368007 0xad400782550492 0x2ba001c003057a 0x1c15740138122)) (q (w 0xae402c82ae8033 0x45400181190242 0xb1c0db81dc8037 0xaf40a481150036) (w 0x400180e3001e 0x2d200dc0d90582 0xaca010c0d5036e 0xb1c11d804b010a))))) (q (q (q (q (w 0x6e40db816d055e 0x34416981d50002 0x77c0f082b902ca 0x6c162802104be) (w 0xbea00dc2c10006 0x9e41598183004e 0xb1c11d82390096 0x6e40db816d055e)) (q (w 0x57c0b282d303aa 0x412f81df0572 0x8600182c50582 0x89a011c1b705e9) (w 0x6c0098023050e 0x4e16080210006 0xb04009803b00d9 0x403c40138036))) (q (q (w 0x4c0288141001e 0xae405080048037 0x4c0d080030036 0x46401a802c800b) (w 0x415c805500a2 0x98416680770026 0x6e0a0800f04aa 0x464010c117006d)) (q (w 0x4ec0194023822a 0x9e0078001004b 0xae2014c0230282 0xacc014800b8016) (w 0x4c0d08003000a 0x5406180be800b 0x1415e815101a6 0x27404340158006)))) (q (q (q (w 0xaf400182bf002a 0x37c0a64005800a 0x56001800501c2 0x8240f14029822a) (w 0xfc12a815f04c2 0x10c02781b10476 0xbac09682af058e 0xb1404a8029002a)) (q (w 0x38c07080df0572 0x1400980030012 0xc011800a802b 0x5415e80130342) (w 0x1406c80010292 0x2e00a82bd001e 0x40b3800d0291 0x1406c80130342))) (q (q (w 0x79400a82bd001e 0x82006c0030142 0xae40a4801b022a 0xaf400582b3001a) (w 0x1406c8015001e 0x70c11340058002 0xb1c0a48117055e 0x40a0802d001e)) (q (w 0xb4c02b82368017 0x38406f8095027a 0x364063800b057a 0x2b404a400d8006) (w 0xc0a982bf04ba 0x5602982c08027 0x8ca006c00d0025 0x6f416082af009e)))))))) (q (q (q (q (q (w 0x6bc00280f300da 0xac102401383aa 0x6ec0de82c705ae 0x6e0d7800f000a) (w 0xbcc15380dd0015 0x75400982c50036 0x9fc15e810705a6 0x5c006800f0542)) (q (w 0xb0c170801e8017 0x9ec0ac800d800a 0x5ac0b881870542 0x6bc00a40138016) (w 0x1416181d905a2 0x4c0ab820f055e 0x38c14d40138016 0x6fc163823b058a))) (q (q (w 0xe007800303b2 0x3413a82810389 0x5c40b582db0392 0x5640098003030e) (w 0xf415740038016 0xaf400081af05be 0x2e00182b90012 0xb7c1638067055d)) (q (w 0xaf400282c3052e 0x6bc00182b90012 0x11401c81348027 0x92415e80010276) (w 0xae4004800f04aa 0x402340158006 0xae4004800f057a 0x6ec0be40178006)))) (q (q (q (w 0x5c06e82a705e6 0xae400482bd000a 0x9200bc2030006 0xc400382af0242) (w 0x80c00b82c705ae 0x92c14582bd0002 0xc15c8009001e 0x1741594001800a)) (q (w 0xb040af801d052a 0xa9c1708183030a 0x4162818b0326 0x2400782a104f6) (w 0x1416180030572 0x9c15e4001830e 0x1e00182b90012 0x7a409080190061))) (q (q (w 0x2415e80050586 0x5e10180030572 0xb0c0db82e10581 0x5bc0064019800a) (w 0x640e9822b05a6 0x45400b82c700c2 0x92c1458001000e 0x2400782a104f6)) (q (w 0x52003c0030572 0x64006c1d30392 0x3c150827b0002 0x5600182b90012) (w 0x3200bc15703f1 0x5416380170016 0x92c0008007058a 0xc15c8009001e))))) (q (w 0x40064007800a 0x56c0e78010801b 0x3400382fb0026 0xb1c00b800a800f) (w 0x24007824b0002 0x3400280030572 0x40df8007058a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1557620 : (runProg 5 (evenMask 217) (s1557620,get4 s1557620 0) p1557620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h57 h59 h78 h80 h97 h103 h112 h114 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u14 := (R (R (R Z3958 u57 57) u78 78) u121 121)
  have u17 := (R (R Z4011 u57 57) u121 121)
  have u81 := (R (R Z4012 u57 57) u121 121)
  have u29 := (R (R (R Z4062 u57 57) u93 93) u121 121)
  have u33 := (R (R Z4097 u57 57) u121 121)
  have u39 := (R (R (R Z4111 u57 57) u103 103) u121 121)
  have u45 := (R (R (R Z4130 u57 57) u109 109) u121 121)
  have u50 := (R (R Z4147 u57 57) u121 121)
  have u53 := (R (R (R Z4159 u57 57) u117 117) u121 121)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u37 := (R u53 (R u45 (R u39 Z1866 39) 45) 53)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s1557620 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2802 u114 114) u117 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z3735,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R u82 Z1325 82),(R u98 Z1948 98)⟩,⟨⟨(R u39 Z316 39),Z3113,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z961,Z3885,Z961,Z961⟩,Z1413,Z2170⟩,⟨⟨(R u65 Z443 65),Z3317,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u18 Z1082 18),(R (R Z4121 u57 57) u121 121),(R u18 Z1082 18),(R u18 Z1082 18)⟩,Z1606,(R u112 Z2267 112)⟩,⟨⟨Z599,Z3579,Z599,Z599⟩,Z1213,(R u39 Z1763 39),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2901,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u14 Z788 14),Z3823,(R u14 Z788 14),(R u14 Z788 14)⟩,(R (R Z1364 u31 31) u59 59),(R u39 Z2021 39)⟩,⟨⟨(R Z349 u103 103),(R (R Z3120 u123 123) u128 128),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u18 Z981 18),Z3916,(R u18 Z981 18),(R u18 Z981 18)⟩,Z1427,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨Z512,Z3339,Z512,Z512⟩,(R u82 Z1119 82),(R Z1631 u31 31),Z2329⟩,⟨⟨(R Z613 u80 80),Z3596,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1225,(R (R Z1795 u97 97) u103 103),Z2652⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z2909 u119 119) u128 128),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 Z906 82),Z3847,(R u82 Z906 82),(R u82 Z906 82)⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2055 112)⟩,⟨⟨(R Z400 u80 80),(R u126 (R u125 Z3211 125) 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u82 Z1007 82),Z3938,(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1438,Z2233⟩,⟨⟨Z531,Z3467,Z531,Z531⟩,Z1161,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u112 Z2472 112)⟩,⟨⟨(R (R (R Z669 u78 78) u93 93) u109 109),Z3637,(R (R (R Z669 u78 78) u93 93) u109 109),(R (R (R Z669 u78 78) u93 93) u109 109)⟩,(R u29 Z1236 29),(R u98 Z1836 98),Z2679⟩⟩,⟨⟨⟨Z300,(R u126 Z3004 126),Z300,Z300⟩,⟨Z922,Z3875,Z922,Z922⟩,Z1401,Z2117⟩,⟨⟨(R u1 Z414 1),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1025 29),(R (R Z4047 u57 57) u121 121),(R u29 Z1025 29),(R u29 Z1025 29)⟩,Z1500,(R u112 Z2256 112)⟩,⟨⟨Z548,Z3540,Z548,Z548⟩,Z1182,(R u98 Z1736 98),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R (R (R Z747 u13 13) u31 31) u47 47),Z3684,(R (R (R Z747 u13 13) u31 31) u47 47),(R (R (R Z747 u13 13) u31 31) u47 47)⟩,Z1288,(R u98 Z1840 98),(R Z2697 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z3739,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,(R u82 Z1329 82),(R (R (R u39 (R Z1979 u37 37) 39) u47 47) u55 55)⟩,⟨⟨(R u39 Z319 39),Z3117,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z963,Z3886,Z963,Z963⟩,Z1421,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u65 Z446 65),Z3318,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1107 82),(R (R Z4155 u57 57) u121 121),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R Z1627 u31 31),(R u112 Z2268 112)⟩,⟨⟨Z607,Z3591,Z607,Z607⟩,Z1217,(R u39 Z1764 39),(R (R Z2643 u113 113) u119 119)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2904,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u14 Z789 14),Z3826,(R u14 Z789 14),(R u14 Z789 14)⟩,(R (R Z1366 u31 31) u59 59),(R u112 Z2051 112)⟩,⟨⟨Z385,(R (R Z3122 u123 123) u128 128),Z385,Z385⟩,⟨(R u82 Z997 82),Z3923,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1432,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨Z518,Z3341,Z518,Z518⟩,Z1135,Z1643,(R u45 (R u14 Z2338 14) 45)⟩,⟨⟨(R Z614 u80 80),Z3614,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1226,(R u98 Z1826 98),Z2664⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2910 u119 119) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z907 82),Z3858,(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2057 112)⟩,⟨⟨(R Z403 u80 80),(R u126 (R u125 Z3212 125) 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u82 Z1008 82),(R (R Z3978 u57 57) u121 121),(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z1439,(R u112 Z2250 112)⟩,⟨⟨Z539,Z3488,Z539,Z539⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z3671,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,(R u29 Z1247 29),(R u98 Z1837 98),Z2690⟩⟩,⟨⟨⟨Z308,(R Z3094 u59 59),Z308,Z308⟩,⟨Z934,Z3880,Z934,Z934⟩,Z1402,(R u98 Z2154 98)⟩,⟨⟨(R u1 Z426 1),(R u63 Z3269 63),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u29 Z1037 29),Z4048,(R u29 Z1037 29),(R u29 Z1037 29)⟩,(R u29 (R u14 Z1503 14) 29),(R u112 Z2261 112)⟩,⟨⟨Z555,Z3542,Z555,Z555⟩,Z1190,(R u98 Z1739 98),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,⟨⟨(R (R (R Z748 u13 13) u31 31) u47 47),Z3686,(R (R (R Z748 u13 13) u31 31) u47 47),(R (R (R Z748 u13 13) u31 31) u47 47)⟩,(R u18 Z1296 18),(R Z1929 u37 37),(R Z2699 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2884 u55 55),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z3763,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,(R u82 Z1331 82),(R (R (R u39 (R Z1982 u37 37) 39) u47 47) u55 55)⟩,⟨⟨(R u39 Z320 39),(R (R Z3118 u123 123) u128 128),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z966 u81 81),Z3914,(R Z966 u81 81),(R Z966 u81 81)⟩,Z1424,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u65 Z447 65),Z3335,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1113 82),(R (R Z4162 u57 57) u121 121),(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R Z1629 u31 31),(R (R (R u45 (R (R Z2300 u13 13) u37 37) 45) u47 47) u61 61)⟩,⟨⟨Z611,Z3594,Z611,Z611⟩,Z1222,Z1780,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2906 u119 119) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u14 Z791 14),Z3830,(R u14 Z791 14),(R u14 Z791 14)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2052 112)⟩,⟨⟨Z386,(R u126 (R u125 Z3209 125) 126),Z386,Z386⟩,⟨(R u82 Z998 82),Z3925,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1433,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z520,Z3458,Z520,Z520⟩,(R (R Z1153 u31 31) u55 55),(R (R Z1654 u95 95) u128 128),(R u126 (R u112 Z2367 112) 126)⟩,⟨⟨(R Z616 u80 80),Z3619,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1228,(R u98 Z1827 98),Z2665⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z2990 u50 50) u57 57) u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3861,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,Z1394,Z2064⟩,⟨⟨(R Z405 u80 80),(R u126 Z3220 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u82 Z1009 82),(R (R Z4031 u57 57) u121 121),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R u112 Z2254 112)⟩,⟨⟨Z543,Z3493,Z543,Z543⟩,(R (R Z1179 u95 95) u119 119),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z3682,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,(R (R Z1259 u17 17) u57 57),(R u98 Z1838 98),Z2691⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z3096 u59 59),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z950,Z3881,Z950,Z950⟩,Z1403,(R u98 Z2160 98)⟩,⟨⟨(R u65 Z434 65),(R u63 Z3271 63),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R Z4076 u57 57) u121 121),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R u126 Z1539 126),(R u112 Z2262 112)⟩,⟨⟨Z557,Z3543,Z557,Z557⟩,Z1202,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z3688,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u18 Z1297 18),(R u98 Z1942 98),Z2769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z2897,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u14 Z779 14),Z3787,(R u14 Z779 14),(R u14 Z779 14)⟩,Z1341,Z2011⟩,⟨⟨Z334,(R (R Z3119 u123 123) u128 128),Z334,Z334⟩,⟨Z970,(R (R Z3915 u57 57) u121 121),Z970,Z970⟩,Z1425,Z2205⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3337,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨(R u82 Z1115 82),(R (R Z4165 u57 57) u121 121),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R Z1630 u31 31),(R (R (R u45 (R (R Z2302 u13 13) u37 37) 45) u47 47) u61 61)⟩,⟨⟨(R Z612 u80 80),Z3595,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1223,(R (R Z1794 u97 97) u103 103),Z2647⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z2907 u119 119) u128 128),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3842,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2054 112)⟩,⟨⟨Z398,(R u126 (R u125 Z3210 125) 126),Z398,Z398⟩,⟨(R u82 Z1000 82),(R (R Z3937 u57 57) u121 121),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1437,Z2223⟩,⟨⟨Z522,Z3465,Z522,Z522⟩,(R (R Z1154 u31 31) u55 55),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u126 (R u112 Z2369 112) 126)⟩,⟨⟨(R Z617 u80 80),Z3620,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1231,(R u98 Z1828 98),Z2678⟩⟩,⟨⟨⟨(R u14 Z255 14),(R u126 Z3003 126),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z917,Z3866,Z917,Z917⟩,Z1400,(R (R (R Z2115 u97 97) u109 109) u121 121)⟩,⟨⟨Z406,(R (R u126 Z3229 126) u128 128),Z406,Z406⟩,⟨(R u82 Z1011 82),Z4035,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R u112 Z2255 112)⟩,⟨⟨Z544,Z3538,Z544,Z544⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1735 98),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨⟨Z724,Z3683,Z724,Z724⟩,(R (R (R Z1286 u81 81) u93 93) u121 121),(R u98 Z1839 98),(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z3112,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z952,Z3884,Z952,Z952⟩,Z1404,(R u98 Z2161 98)⟩,⟨⟨(R u65 Z437 65),(R u63 Z3273 63),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z4077,(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,(R u126 Z1541 126),(R u112 Z2266 112)⟩,⟨⟨Z562,Z3553,Z562,Z562⟩,Z1210,Z1746,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨(R (R (R Z750 u13 13) u31 31) u47 47),Z3722,(R (R (R Z750 u13 13) u31 31) u47 47),(R (R (R Z750 u13 13) u31 31) u47 47)⟩,(R u82 Z1316 82),(R u98 Z1943 98),(R u126 Z2793 126)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1557620 ok1557620)
