import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2088313 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16913031292) (lf 90119) (lf 90119)) (lf 12282290311) (lf 1080987069898653896) (lf 3326211)) (node (lf 1207006483456303114) (lf 132503030849681) (lf 15101272279) (lf 3547567)) (node (lf 1677910035) (lf 11658900736126696718364) (lf 1843297) (lf 3219847)) (node (lf 121506572230797) (lf 13490512009) (lf 16175177933) (lf 15704342563))) (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (lf 15771984011) (lf 133605092909203) (lf 3522841)) (node (lf 96216999387275) (lf 102266796662930) (lf 1558296054712647754) (lf 3539279)) (node (lf 118209782145159) (lf 1441187618913386528) (lf 1013430876934635680) (lf 13087408144)) (node (lf 2214830105) (lf 129206375243915) (lf 7852679267) (lf 138550143057966))) (node (node (lf 13745036271623) (lf 1062952877965000844) (lf 14832836821) (lf 3309861)) (node (lf 114910844559501) (lf 100617260679318) (lf 53332555816989) (lf 3490145)) (node (lf 14563877001) (lf 696387) (lf 15168225446) (lf 13087473688)) (node (lf 53330676293657) (lf 14832771277) (lf 16980549875) (lf 117660227125306))) (node (node (lf 2885804043) (lf 96218677297294) (lf 119311441748167) (lf 3359031)) (node (lf 12013707411) (lf 846779546229620890) (lf 139103322218709) (lf 3309933)) (node (lf 120407060603027) (lf 14430052551) (lf 129758144512170) (lf 117658213859356)) (node (lf 319523) (lf 6510223433) (lf 1711436585663037500) (lf 133053792796736)))) (node (node (node (node (lf 1138823) (lf 128657222615126) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 1080987069898621072) (lf 3514795)) (node (lf 10537279629) (lf 132504104607889) (lf 14564384921) (lf 3260741)) (node (lf 3691175955) (lf 12685107357) (lf 1585320401323098144) (lf 3473789)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 1657386792527921232) (lf 100067235512366))) (node (node (node (lf 4765048839) (lf 16241279077) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 8929206034056095482002) (lf 3391773)) (node (lf 95667176464518) (lf 7852171315) (lf 14832853203) (lf 3211609)) (node (lf 48929945346057) (lf 106115489988768) (lf 133056612294850) (lf 9664503824)) (node (lf 2214797329) (lf 1053962173196812426) (lf 7718199347) (lf 13087719478))) (node (node (lf 40133852274697) (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3162411)) (node (lf 7674638256168252850316) (lf 1581209) (lf 68725987057749) (lf 3309923)) (node (lf 3959660571) (lf 827477) (lf 1974505) (lf 10201374744)) (node (lf 123705863938201) (lf 14832738445) (lf 138554908754132) (lf 128655343566906))) (node (node (lf 5033517067) (lf 35737416622097) (lf 14430036119) (lf 3391803)) (node (lf 14161207443) (lf 102816283967642) (lf 139103322218653) (lf 3457393)) (node (lf 120409073868947) (lf 1646665) (lf 68727060930667) (lf 128653330300956)) (node (lf 434211) (lf 6510223377) (lf 139104664527037) (lf 14630469699)))) (node (node (node (node (lf 1597579) (lf 123159932829786) (lf 1597579) (lf 1597579)) (lf 10994520702000933650442) (lf 63228026216531) (lf 3195149)) (node (lf 3154255887) (lf 32439284424723) (lf 15101272265) (lf 3211591)) (node (lf 5838921751) (lf 16980123837) (lf 15101305049) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 1663051) (lf 132507057660081) (lf 13087653934))) (node (node (node (lf 13355786375) (lf 138554169589866) (lf 13355786375) (lf 13355786375)) (lf 1400973) (lf 6241853525) (lf 3440927)) (node (lf 44532435656719) (lf 1499191) (lf 14698569931) (lf 3473755)) (node (lf 10330573015638421438472) (lf 680003) (lf 958565) (lf 138548129792016)) (node (lf 6509830161) (lf 7315529805) (lf 133605898215603) (lf 12214640694))) (node (node (lf 110510650499207) (lf 97318524510351) (lf 5973401671) (lf 3359023)) (node (lf 1543675923) (lf 33539064422427) (lf 68725987057693) (lf 3309929)) (node (lf 50031738724379) (lf 1745091) (lf 1925227) (lf 138548666662936)) (node (lf 106113677861009) (lf 183623811153990) (lf 205616325509174) (lf 12885450816))) (node (node (lf 13624254603) (lf 62126769446953) (lf 53332287348809) (lf 3277117)) (node (lf 46731190542357) (lf 68723839311931) (lf 8265136760400524181660) (lf 3277173)) (node (lf 981886983818403978) (lf 4899528713) (lf 139104396091627) (lf 11677319203)) (node (lf 1315106070263562274) (lf 62128917192721) (lf 139104060407996) (lf 1597541)))) (node (node (node (node (lf 1006706695) (lf 133055537627226) (lf 1006706695) (lf 1006706695)) (lf 11745452171) (lf 133605092925651) (lf 3326229)) (node (lf 122891) (lf 102816619585683) (lf 8265118743802991411352) (lf 3359055)) (node (lf 100615582834823) (lf 1581121) (lf 15101272225) (lf 100065222246416)) (node (lf 157232310468622) (lf 6107521035) (lf 132506990543024) (lf 11677769774))) (node (node (lf 11208417415) (lf 1941681) (lf 14564368595) (lf 3178789)) (node (lf 82209907429036952849072136) (lf 1396146124410372118) (lf 1810525) (lf 3375457)) (node (lf 10268876937) (lf 1728707) (lf 15235342503) (lf 100065759117336)) (node (lf 53328528777233) (lf 14027432139) (lf 133605831098546) (lf 138550679928886))) (node (node (lf 1138699) (lf 96768768688294) (lf 47834326425623) (lf 3522863)) (node (lf 3422773267) (lf 1414162721943142426) (lf 121510733455517) (lf 3457387)) (node (lf 6107127819) (lf 116561924391106) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 1008894837687255184) (lf 1712209) (lf 1908953) (lf 123158187999296))) (node (node (lf 11476885643) (lf 11879702673) (lf 12691760790363645214744) (lf 3408193)) (node (lf 85772108734610) (lf 35738221977629) (lf 1843419) (lf 3309943)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877768) (lf 16980484331) (lf 1597475)) (node (lf 10846928731713944436742) (lf 132506252353737) (lf 3195139) (lf 16107724912))))) (node (node (node (node (node (lf 155655) (lf 119861129461846) (lf 155655) (lf 155655)) (lf 100067236438150) (lf 1008921229187940496) (lf 3350935)) (node (lf 9731940491) (lf 12953460881) (lf 123709622509721) (lf 3178821)) (node (lf 1677910023) (lf 12953559227) (lf 53332555800657) (lf 3375485)) (node (lf 121506572181645) (lf 14564335817) (lf 16980484301) (lf 16107044899))) (node (node (node (lf 4764852231) (lf 133055940280416) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 133605361344659) (lf 3244315)) (node (lf 96216999387271) (lf 133053122240658) (lf 1558296054712647706) (lf 3162451)) (node (lf 819738705199775878) (lf 175926222913568) (lf 1859683) (lf 117657408552976)) (node (lf 2214830097) (lf 129207314768011) (lf 7852679251) (lf 102266795671606))) (node (node (lf 22541666164743) (lf 1433647) (lf 16443482325) (lf 3326245)) (node (lf 6493974569610265067656) (lf 12953510041) (lf 68725718605909) (lf 3514795)) (node (lf 7969714099905612644488) (lf 696393) (lf 1908841) (lf 117657945423896)) (node (lf 53330676293649) (lf 15906513101) (lf 16443662549) (lf 119859250413626))) (node (node (lf 5033287691) (lf 1450033) (lf 14564384967) (lf 3424567)) (node (lf 14161191059) (lf 103366643826858) (lf 123709890928797) (lf 3285391)) (node (lf 102814874558603) (lf 13490512007) (lf 129758144315562) (lf 119857237147676)) (node (lf 352291) (lf 7583965257) (lf 1711436585662906428) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 1728595) (lf 3547567)) (node (lf 112710479126669) (lf 1080969475564880016) (lf 15101272277) (lf 3293509)) (node (lf 5838659603) (lf 16980091067) (lf 1585320401323032608) (lf 3506557)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 1657386792527921200) (lf 102266258800686))) (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 1053944579064422538) (lf 1744981) (lf 3490077)) (node (lf 95667109314694) (lf 4094074901) (lf 14832853195) (lf 3277145)) (node (lf 10330320810210796666888) (lf 1597507) (lf 827491) (lf 128652524994576)) (node (lf 4362346521) (lf 1679437) (lf 134706483716307) (lf 117659958689846))) (node (node (lf 40134926082057) (lf 1360113478899384334) (lf 1761367) (lf 3244331)) (node (lf 7674638256168252850312) (lf 12886392984) (lf 53332555767837) (lf 3342691)) (node (lf 6107144219) (lf 11953940565911115726914) (lf 16175145161) (lf 128653061865496)) (node (lf 106113677893777) (lf 15906480269) (lf 942167) (lf 131953878499386))) (node (node (lf 9597722763) (lf 62126769446959) (lf 972895731106496662) (lf 3473723)) (node (lf 12013756563) (lf 1548349) (lf 139103053717661) (lf 3482023)) (node (lf 120409073868939) (lf 5436416071) (lf 68726792478797) (lf 131951865233436)) (node (lf 434217) (lf 7583965201) (lf 139104597410012) (lf 14631329882)))) (node (node (node (node (lf 1597587) (lf 14630559834) (lf 1597587) (lf 1597587)) (lf 10994736874783047434250) (lf 63228026183699) (lf 3326221)) (node (lf 139279) (lf 63225878470707) (lf 123709622395033) (lf 3342663)) (node (lf 84023517546404981246148614) (lf 139101174472861) (lf 15101305041) (lf 85771570872336)) (node (lf 2214813711) (lf 6107537483) (lf 132506789224625) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 1941675) (lf 7852466261) (lf 3473695)) (node (lf 44533509398541) (lf 3691405351) (lf 14698569883) (lf 3490139)) (node (lf 10268893333) (lf 811075) (lf 15638225095) (lf 85772107743256)) (node (lf 6510092321) (lf 5436448781) (lf 134156727894226) (lf 128655075131446))) (node (node (lf 110511187435657) (lf 97318524477583) (lf 48934106488855) (lf 3408175)) (node (lf 1812111379) (lf 1414163272303001642) (lf 139103322218715) (lf 3342697)) (node (lf 3959644179) (lf 1679561) (lf 59930564976683) (lf 10469269532)) (node (lf 123705863905425) (lf 183623811153934) (lf 16443580633) (lf 13087801408))) (node (node (lf 10403045515) (lf 62126769446929) (lf 53332287348761) (lf 3326269)) (node (lf 10182981059645553156114) (lf 33539064504349) (lf 9298167940976811344028) (lf 3309941)) (node (lf 981886983751221386) (lf 5973352521) (lf 132507057873101) (lf 12214255651)) (node (lf 1368103) (lf 132506252353741) (lf 1139544861982818492) (lf 15704342595)))) (node (node (node (node (lf 2617319431) (lf 138553095848026) (lf 2617319431) (lf 2617319431)) (lf 15772016811) (lf 133605361361107) (lf 3277079)) (node (lf 3154239495) (lf 133603213631667) (lf 1794139) (lf 3408207)) (node (lf 118207768879239) (lf 35738221944865) (lf 15101206689) (lf 102264245534736)) (node (lf 157232310435854) (lf 7181262859) (lf 132506722107568) (lf 128654538260526))) (node (node (lf 13355901063) (lf 1548429) (lf 14832804051) (lf 3195173)) (node (lf 88520417992845) (lf 12282388647) (lf 53332555817045) (lf 3408225)) (node (lf 14563877013) (lf 1859779) (lf 15571108038) (lf 102264782405656)) (node (lf 53330676293661) (lf 14832738507) (lf 2007157) (lf 105565599039546))) (node (node (lf 1006739467) (lf 792729753094504590) (lf 5839151127) (lf 3326257)) (node (lf 5570256915) (lf 103916399648939) (lf 139103053766861) (lf 3506539)) (node (lf 6107389979) (lf 1630279) (lf 1630361895557480490) (lf 105563585773596)) (node (lf 1008911880453062808) (lf 6510223437) (lf 16376463576) (lf 12885729344))) (node (node (lf 13624369291) (lf 16174686383) (lf 14564384981) (lf 3473729)) (node (lf 116558434312338) (lf 68723839311925) (lf 1843415) (lf 3342711)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 15906726093) (lf 14362001443)) (node (lf 100617059360903) (lf 123709085524113) (lf 3227907) (lf 16241279043))))) (node (node (node (node (node (lf 548871) (lf 123159664394326) (lf 548871) (lf 548871)) (lf 3288670247) (lf 1080978823225868432) (lf 3449251)) (node (lf 10537246859) (lf 16174817457) (lf 14564384969) (lf 3195205)) (node (lf 3691192343) (lf 106115557187741) (lf 53332287299617) (lf 3391869)) (node (lf 121508719730837) (lf 15638077641) (lf 1135039063399416012) (lf 16241279011))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 8043744303020015894674) (lf 3277083)) (node (lf 79174434898054) (lf 133053390676114) (lf 1558296054712582170) (lf 3277139)) (node (lf 1253401) (lf 12953559201) (lf 13060808269526108487714) (lf 119856431841296)) (node (lf 4362346525) (lf 1053962173263995074) (lf 7852679219) (lf 105565330604086))) (node (node (lf 40133852209159) (lf 26941189316623) (lf 14832803989) (lf 3162407)) (node (lf 7674566190327676371080) (lf 1581239) (lf 68725718605901) (lf 3539297)) (node (lf 1269787) (lf 827465) (lf 62129453998121) (lf 119856968712216)) (node (lf 88521223381137) (lf 14027432077) (lf 139104664576213) (lf 123157785346106))) (node (node (lf 2885902347) (lf 35737416622121) (lf 14430134471) (lf 3522871)) (node (lf 10403111059) (lf 103366643826842) (lf 139103322218701) (lf 3375473)) (node (lf 120407060603019) (lf 14430036103) (lf 129207784521898) (lf 123155772080156)) (node (lf 417827) (lf 5436416017) (lf 1711436585126035516) (lf 14362001475)))) (node (node (node (node (lf 1597575) (lf 133055269191766) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 50033618231379) (lf 3383707)) (node (lf 13758603405) (lf 1466419) (lf 123709622493337) (lf 3342661)) (node (lf 3691175943) (lf 139100906021021) (lf 1585320401054597152) (lf 3539325)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 1657386792527724592) (lf 105564793733166))) (node (node (node (lf 10134560903) (lf 131957099724906) (lf 10134560903) (lf 10134560903)) (lf 1450155) (lf 5973385299) (lf 3359007)) (node (lf 1187857) (lf 7852236853) (lf 14832853147) (lf 3359067)) (node (lf 10330573015638421454868) (lf 581699) (lf 860261) (lf 131951059927056)) (node (lf 6509830169) (lf 5436448843) (lf 134706483716275) (lf 119858981978166))) (node (node (lf 9740205152083120300038) (lf 1360112928808026126) (lf 5973401683) (lf 3309867)) (node (lf 7674638256168252833928) (lf 1531963) (lf 68725987057741) (lf 3178857)) (node (lf 32437539397651) (lf 1646787) (lf 1908937) (lf 131951596797976)) (node (lf 123705863938193) (lf 8707854109071898132620) (lf 942135) (lf 133053390143546))) (node (node (lf 10403029131) (lf 62125695688721) (lf 1777753) (lf 3506491)) (node (lf 14161240211) (lf 35738222026805) (lf 139103053652125) (lf 3506545)) (node (lf 981870491076804746) (lf 5973286983) (lf 13429734148749317144652) (lf 133051376877596)) (node (lf 827433) (lf 62128917192781) (lf 139104597409980) (lf 15033172035)))) (node (node (node (node (lf 106662426919046) (lf 128657491050586) (lf 106662426919046) (lf 106662426919046)) (lf 10994736881380117200906) (lf 102158438002440724053245970) (lf 3457297)) (node (lf 3154255887) (lf 92487031301390908245950482) (lf 15101272217) (lf 3424585)) (node (lf 100615582834835) (lf 16980091037) (lf 15101304993) (lf 9663963152)) (node (lf 1812127759) (lf 7181279307) (lf 132506990739664) (lf 119858445107246))) (node (node (node (lf 11208351879) (lf 138554572243056) (lf 11208351879) (lf 11208351879)) (lf 1548465) (lf 5973385237) (lf 3490079)) (node (lf 82209907356971112272592904) (lf 3691405335) (lf 14698504347) (lf 3539291)) (node (lf 10805780631) (lf 1630403) (lf 15638225063) (lf 10200834072)) (node (lf 53328528777241) (lf 7315628109) (lf 134156727894194) (lf 131953610063926))) (node (node (lf 109960827576454) (lf 96218744414351) (lf 5973401623) (lf 3457327)) (node (lf 1812127763) (lf 1414163272303001626) (lf 123709890977949) (lf 3359083)) (node (lf 6107127827) (lf 1745097) (lf 1630362445917470794) (lf 95667980976156)) (node (lf 123708011454617) (lf 183623811121166) (lf 2007273) (lf 117660629778496))) (node (node (lf 11476787339) (lf 11216124826914795094032) (lf 53332287332377) (lf 3350935)) (node (lf 86321931657363) (lf 68723570860085) (lf 9298167940976811278492) (lf 3252619)) (node (lf 1286173) (lf 7047159881) (lf 16175177963) (lf 12482723875)) (node (lf 30239724216359) (lf 123709085556881) (lf 3162371) (lf 15705071722)))) (node (node (node (node (lf 4764803079) (lf 15033213024) (lf 4764803079) (lf 4764803079)) (lf 12550758539) (lf 133604958691475) (lf 3375385)) (node (lf 122887) (lf 133602945163411) (lf 51133398212635) (lf 3457359)) (node (lf 118209782161559) (lf 175926223011888) (lf 123709890961569) (lf 105562780467216)) (node (lf 157231907782670) (lf 99740291233316286277107722) (lf 1085497268139327664) (lf 131953073193006))) (node (node (lf 13356032135) (lf 1941693) (lf 16443416787) (lf 3227941)) (node (lf 114908697059469) (lf 12282388631) (lf 53332555817037) (lf 3440993)) (node (lf 10805780617) (lf 598083) (lf 15571108006) (lf 105563317338136)) (node (lf 35736342700049) (lf 15906480331) (lf 68727329415221) (lf 12482797626))) (node (node (lf 5033271307) (lf 96768768688270) (lf 5839052823) (lf 3162419)) (node (lf 10134659219) (lf 103916399648923) (lf 121510733389981) (lf 3539307)) (node (lf 85232590957988797898440714) (lf 4899528711) (lf 130307900137643) (lf 10469531676)) (node (lf 1008911880453062800) (lf 7583965261) (lf 2072701) (lf 128655746220096))) (node (node (lf 13624500363) (lf 106114751783057) (lf 119311441764505) (lf 3506497)) (node (lf 116558702747794) (lf 68723839311901) (lf 1794263) (lf 3449251)) (node (lf 121506840682651) (lf 14564270279) (lf 139104396091597) (lf 14630469667)) (node (lf 12282355879) (lf 132505178546321) (lf 3260675) (lf 16241942642))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362124374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 1080987069898653840) (lf 3482023)) (node (lf 13758472331) (lf 16174686353) (lf 119311441666201) (lf 3227973)) (node (lf 5838675991) (lf 139101174472891) (lf 1585320401323098192) (lf 3416479)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 1974385) (lf 16912449571))) (node (node (node (lf 4764917767) (lf 16107044965) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 8929206032956583854226) (lf 3375389)) (node (lf 95667176464522) (lf 4094074931) (lf 1558295504352788506) (lf 3293523)) (node (lf 48930482233367) (lf 12953460897) (lf 16309379299) (lf 123154966773776)) (node (lf 6509830173) (lf 981896882577490058) (lf 7718330451) (lf 12214362166))) (node (node (lf 22541666230281) (lf 1360113478899417126) (lf 16443416725) (lf 3211559)) (node (lf 7674638247921714299016) (lf 1499289) (lf 68725718605853) (lf 3162467)) (node (lf 1946378251) (lf 827469) (lf 1621353596925313064) (lf 123155503644696)) (node (lf 106113677893785) (lf 15906611405) (lf 16980549845) (lf 12483076154))) (node (node (lf 5033385995) (lf 62125695688745) (lf 14430134423) (lf 3359035)) (node (lf 12013723795) (lf 103366643761306) (lf 123709890863261) (lf 3408241)) (node (lf 120409073885339) (lf 963880284776317062) (lf 1941613) (lf 10469810204)) (node (lf 811043) (lf 7584096337) (lf 139104664527069) (lf 14362894422)))) (node (node (node (node (lf 1204363) (lf 138552827412566) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 63228026200147) (lf 3178761)) (node (lf 1171471) (lf 32439284441139) (lf 14564368537) (lf 3162439)) (node (lf 5838659591) (lf 12953559197) (lf 12986944727638820388896) (lf 3383707)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 11677491246))) (node (node (node (lf 11208302727) (lf 133056611369066) (lf 11208302727) (lf 11208302727)) (lf 1548459) (lf 5704933397) (lf 3408159)) (node (lf 26940249612303) (lf 7852171285) (lf 121510733439179) (lf 3391835)) (node (lf 10330573015638421454856) (lf 614467) (lf 893029) (lf 133050571571216)) (node (lf 4362346513) (lf 6241755211) (lf 134706483585203) (lf 123157516910646))) (node (node (lf 84122371432583) (lf 97318524510375) (lf 48934106587159) (lf 3326251)) (node (lf 1204243) (lf 33539064487963) (lf 53332555702301) (lf 3211625)) (node (lf 32437539397643) (lf 1679555) (lf 16175145161) (lf 133051108442136)) (node (lf 123708011454621) (lf 5033746447) (lf 712759) (lf 138550948364346))) (node (node (lf 11476770955) (lf 35737416572945) (lf 53332287348821) (lf 3522875)) (node (lf 14161436819) (lf 35738222026781) (lf 9298167940976811344076) (lf 3539313)) (node (lf 981886983818403986) (lf 7047028807) (lf 13429788191944845590604) (lf 138548935098396)) (node (lf 827445) (lf 62128917192777) (lf 139104597278908) (lf 15033983072)))) (node (node (node (node (lf 1105927) (lf 131956025983066) (lf 1105927) (lf 1105927)) (lf 12550791339) (lf 120410953392339) (lf 3522833)) (node (lf 3154239499) (lf 92487031319405306755432466) (lf 14564270233) (lf 3244363)) (node (lf 118207768879251) (lf 1135012671898730652) (lf 15101272273) (lf 95667175669776)) (node (lf 157232310468630) (lf 7181393995) (lf 132506990739632) (lf 123156980039726))) (node (node (node (lf 13355835527) (lf 138554706460786) (lf 13355835527) (lf 13355835527)) (lf 1450125) (lf 7852433429) (lf 3522847)) (node (lf 82209907429036952849072140) (lf 3691307031) (lf 990912328639266970) (lf 3318163)) (node (lf 10805780629) (lf 1663171) (lf 15637995687) (lf 95667712540696)) (node (lf 35736342732817) (lf 7315496973) (lf 134156727763122) (lf 133053121708086))) (node (node (lf 109961364447366) (lf 792729753094504590) (lf 5839151175) (lf 3506479)) (node (lf 3422740499) (lf 1414163272302936090) (lf 139103053766869) (lf 3391851)) (node (lf 3959644171) (lf 1745101) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 123708011454609) (lf 183623408467982) (lf 2007257) (lf 119859653066816))) (node (node (lf 13624270987) (lf 12953460911) (lf 53332287234073) (lf 3375425)) (node (lf 117108525703317) (lf 68723570860061) (lf 9298154428528259072156) (lf 3277175)) (node (lf 85835946946058649289785356) (lf 7047028745) (lf 139104127639757) (lf 12885426211)) (node (lf 30239724199943) (lf 132505178579089) (lf 3187075) (lf 16107044931)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 15772115115) (lf 133605361377491) (lf 3424537)) (node (lf 385039) (lf 133603213598867) (lf 50033349713947) (lf 3490127)) (node (lf 118209782145171) (lf 175926223011872) (lf 123709890896033) (lf 9664225296)) (node (lf 1318945) (lf 129207314784459) (lf 1990771) (lf 133052584837166))) (node (node (lf 1122313) (lf 1941645) (lf 14295916693) (lf 3260709)) (node (lf 114909770817679) (lf 12282290327) (lf 68725987057755) (lf 3473761)) (node (lf 14563942553) (lf 630851) (lf 15570878630) (lf 10201096216)) (node (lf 53328528744465) (lf 13758980237) (lf 13724904574675183108148) (lf 13087752250))) (node (node (lf 1812062219) (lf 96768768655502) (lf 14564384979) (lf 3309875)) (node (lf 10403094675) (lf 102816351084699) (lf 139103053766813) (lf 3244397)) (node (lf 102814874558611) (lf 12027664485213765386246) (lf 129758144512202) (lf 13087506460)) (node (lf 1008911880453030032) (lf 5436448785) (lf 1711436585663037532) (lf 131954281152576))) (node (node (lf 7453250302387237781643) (lf 132504104607919) (lf 123709622509769) (lf 3522881)) (node (lf 1237015) (lf 11658900734477227950108) (lf 15034171606) (lf 3187075)) (node (lf 121506572230805) (lf 15638012103) (lf 16980517101) (lf 15033172003)) (node (lf 11745419399) (lf 132506252353681) (lf 3293443) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e6393826d0f2d 0x1e3241dc52f0add 0x1c7241ec26d04e6 0x20f641e871704d6) (w 0xd6241fc3e707a1 0x1c3c31648418706 0x65c422c6771087 0x21263878676908f)) (q (w 0x19fa425c15b032d 0x2136191867f8c16 0x18d419186090cf9 0x21460a282e4909f) (w 0xd62429c5270a75 0x1c3c3284487890e 0x215e0d9850c90ab 0x66c42cc8430d71))) (q (q (w 0x199e387866690b7 0x210242ec8490ca1 0x1c3c372485f8772 0x218e1e6835890c3) (w 0x1b7a31bc60b0c6d 0xd2c2b786870dea 0x219611282608adf 0x9240a2820d05cd)) (q (w 0x183431686510332 0x194642a86e48c5b 0xc8a433c14505cd 0x13043b5486984d6) (w 0x1bac319486b902e 0x7cc160486d8caa 0x21c60ad819890df 0x83c12448738366)))) (q (q (q (w 0x6cc0d7872690eb 0x21e614f801490ef 0xa5431c86ff0cb9 0xbc418e429583e2) (w 0x21ee01780568cbb 0x205c43ec27b0b2d 0x158a43fc5670ad2 0x9ec2ba825d00ee)) (q (w 0x4140cd48818436 0x8cc2f64883835a 0x199c33b4885845e 0xbc418f82d3110f) (w 0x15c42ca48898366 0x22360fe853c9117 0x1f7c3c687a50a92 0x22462e085b6911f))) (q (q (w 0x224e19088450335 0x225638287070d75 0x5244bc54f0bb5 0x183438148998fce) (w 0x227636186c09137 0x2286285889f8cfa 0x1a7a34ec6eb0d39 0x228e32b869f8d86)) (q (w 0x142a302c6050cc5 0x1c1c33c466390b2 0x1c3c35648a58e0a 0x19b2454c6b9114f) (w 0x1c1c33448ab8c12 0x1aca457c62f115b 0x1fac00a48ab9156 0x22ce45387029163))))) (q (q (q (q (w 0x5245ac8010029 0x1fbc00a48b78fa6 0x22ee3df80149173 0x190c1a586030d19) (w 0x13942708358917b 0x230611c8328917f 0x96223ec47d090d 0x227c190448783fa)) (q (w 0x195630386549187 0x5ba462c67b0496 0x19820b7c171001e 0xa3416a41718e1e) (w 0x163c30586ee8cc3 0x23262e787a4918f 0x1ea400a48cb8faa 0x233e3058658919b))) (q (q (w 0xca2468c21904b9 0x235618888d384ee 0xb0246bc5cf0f71 0x136c1ac48d983fa) (w 0x2376383870491b7 0x142a31ac6090c69 0xd2a304c6090d82 0x180c32148df8d06)) (q (w 0x1cc130460383e2 0x3ac15d80150c87 0x238610b82e705c6 0x238e172807905c5) (w 0x158a472c8550d71 0x172c3f048e7844a 0x173c3d748e98faa 0x23b62e085b491d7)))) (q (q (q (w 0x158244dc89b0d31 0x7f412f48ef8a4e 0x23ce387869891e3 0x23de1ea88f58d72) (w 0x16e247cc7070d5d 0x152441a48fb8a4e 0x23fe2e085da91fb 0xf54480c69d0c65)) (q (w 0x24162a4880a9207 0x616222818501f9 0x14fa483c9030335 0x7f4130490983fa) (w 0xbc4177876e9217 0x1db417787cc921b 0x1d5417e87a0921f 0xcd419d85409223))) (q (q (w 0x2456427819a9227 0x190e111864305cd 0x204248bc7910029 0x66a48cc7650296) (w 0x63a48dc24b10da 0x166a48ec4ed062a 0x1ba248fc3830712 0x158c29449218c0e)) (q (w 0x2042491c01100f6 0x24963b28825098e 0x249e117823d0ac5 0xb5a494c70f0da9) (w 0xc8a495c2f7041e 0x2314191492d84d2 0x24c6328858a925f 0x165a499c8610da9)))))) (q (q (q (q (q (w 0xa6417249358ace 0x24e6452831e926f 0xb5249dc677063d 0x24f618f8887910e) (w 0x18e449fc6ff0be9 0xc824a0c1f1000e 0x1a4a1c24910ba 0x155a2fac5f70bea)) (q (w 0x1b9a2fbc60d0daa 0x16ec2f0460d91ba 0x1b9e38386528dab 0x182c33746698cd2) (w 0x1e403d85648c17 0x1a6643086988cdf 0x181c33d48618b1e 0x135c46d46078dd2))) (q (q (w 0x236e49882488dd3 0x19ac498c6eb0db1 0x8bc11a825c928b 0x25261078558928f) (w 0x15644a2c94505ad 0x253638386d69297 0x253e17585670be1 0x9224a8c54b0b29)) (q (w 0x1b9c36b46518ca2 0x1a0c37f86a28daf 0x1b9e18385ee8d47 0x254e3ce82690e59) (w 0x254a4aac24304d6 0x15a42f24953907a 0x25662b4858c92af 0xd624adc2f70eb5)))) (q (q (q (w 0x83c3dd495d8922 0x25862b187dc92bf 0x176a4b1c5c90bb5 0x23024b2c5430b76) (w 0x231c32c48c1847a 0x1c49f86828cb3 0xfe41ac48c78696 0x24fe29185b487f3)) (q (w 0xba24b3c29b0581 0xc0c17349698536 0x22f645e81f092d7 0x13d2461c8c30a11) (w 0x1432279c4f306ae 0x1b0c37644f587e2 0x25be22185b292db 0x14224b8c27d04b9))) (q (q (w 0x25d60cb897390b2 0x16e24bbc107032d 0x1c1c31749798536 0x25f6457819892f7) (w 0x25fe1c98399118d 0x26061c2837b0a7d 0xb5a4c1c5270b65 0x8f42f54985915e)) (q (w 0x262617e831e930f 0x15a4c5c5690aa9 0x166a018c0310702 0x1154284498d8a92) (w 0x264617887b8931f 0x212c357c97b0d5d 0xd624bdc15b094a 0x2572246c493091a))))) (q (q (q (q (w 0xfcc1fc44938916 0xe5c0a584a487f3 0x166c11c859492bb 0x1b6437586b09327) (w 0x265610c80148db3 0x16041ac499783fe 0x14324ccc91f0b2e 0x26760cc899b90b2)) (q (w 0x65a4cfc09307d2 0x105c1d349a18292 0x1cca20bc33706b2 0x15a4d1c7110346) (w 0x269606680c90056 0x14224d3c4bf0949 0x26ae25189a99152 0x16d2360c96d0d81))) (q (q (w 0xf9c2c6496d8536 0x26be1f3850a935b 0x16e44d8c2bb0405 0xd541bf84250a7a) (w 0x16d24d9c52706ce 0x15341ac85c30576 0x1e4429d85410406 0x170c1ac49b58a4e)) (q (w 0x26cc23283610b66 0x15941d183a1136a 0x26ce00785270f22 0x26d628688f507a1) (w 0x65a4dbc47b08d5 0xf9c2c449b99336 0x26f61f3879c9377 0x1d524dfc5c30b65)))) (q (q (q (w 0x1a341a549c1861a 0x270e01e853c8d1b 0x17924e2c527137d 0x70418f88a5914a) (w 0x27263c589c785e2 0x177a4e5c3d90a15 0x21640cb49cd912a 0x1b1433f898890b3)) (q (w 0x19963408664939f 0x141a4e8c9cf0a11 0xf9c4e9c5890d82 0xbdc171878a93ab) (w 0x1a642c449d785d6 0x1c5a4ecc3e7107e 0x2bc0cf82630192 0x15ec1ac40af811e))) (q (q (w 0x27163c889c513b7 0x1cda4eec8a90a15 0x4440cb49df858e 0x1b1c37f868293c3) (w 0x173c3c446838696 0x14ec2a189d48d8f 0x272439b49d588ca 0xb14163829b0f1a)) (q (w 0x1e244ed843d0b6a 0x12fc4ea87930b9e 0x149c4e285670f22 0x1e4420d89da9393) (w 0x261c2f749d5938a 0x17041ac843b130f 0x241b349e38aee 0xaec2b28541074e))))))) (q (q (q (q (q (q (w 0xd5c21e85b50466 0x1e4c2e7878913b6 0x27144ea852709f6 0x277c3c449db8f22) (w 0x10643c985cf08e6 0x1e5c4e4857b06b2 0x1e544f187a113b6 0x1e744e2879113aa)) (q (w 0x27261f38506938b 0x1c3e356870f0d72 0x2722343c6870695 0x1c1638287070d76) (w 0x18362c4860d0bbd 0x14ec29e803d06cd 0x176a4eac5431393 0x15d44e249db8a92))) (q (q (w 0x277e0ad878a938b 0xb624f1c5c10bd5 0x13c06249e582b6 0x27a60a284a493cf) (w 0x12624f5c1cd0e2d 0x56c25249ed858e 0xfac4f5852093df 0x1a2c1a549eb87b2)) (q (w 0x27c629185b28d17 0xf4c4f9c8f50a15 0x27d61f481b10126 0x56c0a589c10f15) (w 0x1a8e351834a9383 0x1aca47bc8f70a19 0x212435646b38d86 0x1f41d346ad863e)))) (q (q (q (w 0x17aa424c5610abe 0x17ac3d049f789c2 0x17aa4fcc4b9097e 0xa7410149fb917e) (w 0x14ec29e803d002a 0x16e403e85b30baa 0x149c2af879111de 0x15242ca49fd938a)) (q (w 0x2806049819893ff 0x24c501c9030331 0x21be07f886e940b 0x109207ec0e101f9) (w 0xcd41b344258672 0x109e19c842686cf 0x10a21d3c337074d 0xcdc1d244298672))) (q (q (w 0xea619b83a8874b 0x254a42fc33710bd 0x78c10949538632 0xd7e196835e8427) (w 0x8521cec32f0739 0x14b42a3421583c6 0x16fe29885be8a8f 0x15b214bc1e5052d)) (q (w 0xcc420a456d8a5e 0x8460f18210882b 0x14920f0c1e103f1 0x23448e41f983ce) (w 0xa560f282948a4b 0x212a48ec32f12fd 0x17fc003497f8352 0x180630080068bff))))) (q (q (q (q (w 0x1a2fcc5f9000d 0x17f400345fb8bf6 0x17f631c81f0800f 0x7c231cc63b03e1) (w 0x18fc0f8463b8c7a 0x7c632081f08c7b 0xd2a31fc6850695 0x1a541bc434b8d12)) (q (w 0x190637b85d086f3 0x1742342c6f90ba1 0x1c1c31445d18df6 0x187e37e861e8c53) (w 0x18521bcc6fd06f1 0x1b0c31546158dd6 0x185e34086168c57 0x1a3a310c6810c41))) (q (q (w 0x1bfc32246818dfe 0x192637f86488c8b 0x17e2308c7010c21 0x1c0431c45f98e02) (w 0x18fe380863e8c73 0x18ea2fdc6f50bf5 0x1bd4343463b8dea 0x1e37180068d0f)) (q (w 0xd2a31ec6e30c79 0x1adc353434b8dc6 0x17fe35b85fe8d13 0x184a345c6b70d15) (w 0x19d430c46138cea 0x193e33a864e8c33 0x19ca32dc6750cb5 0x19d430046738cea)))) (q (q (q (w 0x14ac19981f88c03 0x19d619d801483f3 0x52347c32b0029 0x1fe400a46958ffa) (w 0x1ade3fa80148d4f 0x248a361c7210029 0x6c44cf46e380f2 0x3bc2ea85b48dd7)) (q (w 0x27241d38357084a 0x157c03e84fb09f2 0x27144fe852711de 0x23e434d46f58f22) (w 0x1be645682d48def 0x129a37dc2bd0541 0xbbc18f46fd872e 0x1c061cb897a8dff))) (q (q (w 0x1c1e174822f05c9 0xb442ac472181da 0x2574357897685a3 0x662491c7370296) (w 0x17fc32f499f8d5e 0x281e37c862e8cbf 0x16e24b7c43b12dd 0x1d52504c5b5087a)) (q (w 0x1e5425c84e712ba 0x24040cc4a0b89f2 0x129a507c3d7141b 0x8f42f74a118d5e) (w 0x18024fbc9f71427 0x28560cd810f0216 0x5442f288b30949 0x276a50bc2f7098e)))))) (q (q (q (q (q (w 0xc3c1944a198b86 0xbc430383209437 0x257436c898a943b 0x138c4b787550a46) (w 0x150250fc3970972 0x1e245048a218576 0x262c2e7835b0a46 0x1b94479892907a2)) (q (w 0x170c2ed85430b12 0x1e6c3ce85690f26 0x74c26389229447 0x148438b8755033e) (w 0x288c1ec83eb13d6 0x1e441ac879d143e 0x1e541cb84fb0f26 0x248e37a879b09f2))) (q (q (w 0x248a50fc4c712b9 0x248e3c883591432 0x129c2aa840b13e1 0x22fc2e289f693e3) (w 0x1e441ac89230f42 0x1552491c7910926 0xc824fbc9290a46 0xa6c4eb48a5914a)) (q (w 0x173c2f2820d0f12 0x24c4381878b0ab2 0x275e35888a7142e 0x12e42738a0b0eaa) (w 0x282e1cb84fb0f26 0xe5c26389d712b9 0x162429189d493af 0x23cc4a686e51316)))) (q (q (q (w 0x14824eac5690d36 0x24c38b83f5039a 0x1d544f589d507a6 0x1e442b48a0b13ae) (w 0xe5c27d87931246 0x264a4eac6f50f36 0x282e1f989eb8a92 0x1e4c4eb856713fd)) (q (w 0x2754505879c9447 0x148c4c549d59246 0x289607784249417 0x289e0fc86010d95) (w 0x129a514c2eb0bc9 0x5140c64a2b8db2 0xb143634a2d85d6 0xc82363c4fb0f26))) (q (q (w 0x22c0648a2f84c6 0x24c172871705d6 0x25dc0cd8145011e 0x6ac083867f0c6e) (w 0x27242e985b49463 0x28c436e898b0a46 0x28c63c987910536 0x212c519c8431275)) (q (w 0x1e24518878b05e2 0x1b1c3c681ab0b9e 0x1d5424a8737020e 0x14643c9839713ae) (w 0x1e742b484fb0a2e 0x275437a879b1246 0x25f64be82d68d8f 0xa344ebc40b0b6d))))) (q (q (q (q (w 0x1b7431b819a9463 0x41c2aa81a90126 0x1cdc2b385230e2e 0x12542ca89c90512) (w 0x1e4c3c88549131a 0x248c1f989d5072e 0x1bd43cd86c709f6 0xc845168976946b)) (q (w 0x155436e867f0c6e 0x159c1e585230356 0x16544e482630e6e 0x1e342a4898d092a) (w 0xe5c5118755146a 0x13ec28c85110f26 0x1e444ea86c707e6 0x146637a879b1246))) (q (q (w 0xf4a363ca33032d 0x283604989d5941a 0x288e04983eb13a9 0x19dc453892913e1) (w 0x159c17585e9063e 0x27c60a589768bd3 0xb542aa828d127d 0x25dc31788ad129a)) (q (w 0xc4c3c587550342 0x17a249fc2eb060e 0x1cdc49f878d0356 0x13ec3c98521092a) (w 0x159c37a879b072e 0x17042f789c10786 0x1e8449184e513c6 0x17a43c6493f8a32)))) (q (q (q (w 0x270449f819f064a 0xe5c2e089e30bde 0x1e6c28c87a109ca 0x285a192c9230dea) (w 0x229228cc569072e 0x16542cd856704c6 0x25342aa45e98a92 0x229618385f08deb)) (q (w 0x1d5417881670f15 0x1e52491c989063e 0x2862192c32509f2 0x23742f1493f8916) (w 0x28b6209891c942f 0xc7a51ac35b07a1 0x226c1e84a378cfe 0x226e2b483970bbe))) (q (q (w 0x1e4a37ac6f50d35 0x1e7c27d8a398b96 0x128a51ec3251477 0x159c2cc4a3f8d5e) (w 0x290e1cb84a09483 0x29162c4869907a1 0x1592523c30d0bdd 0x159c2c44a498466)) (q (w 0x52526c5eb1497 0x1a2c3704a4f806a 0x5245004a518ada 0x295646e85e094a7) (w 0x295e14283030651 0x261a52cc5690b11 0x15d42cb4a5b8b8e 0xc8c303858e94bb)))))))) (q (q (q (q (q (q (q (w 0x52c26384a294bf 0x63406f80fa94c3 0xb0c39b4a638322 0x29960d981ad0f1a) (w 0x15f4533c3150be1 0x29a626087550972 0x17b41e082350b31 0x1052535c57d0bd6)) (q (w 0x8c1af46a38d46 0xf9c1e9883f14db 0x8c300869294df 0xf4c537841300be) (w 0xf9c25084a5107e 0x13ac276835894df 0xc4c539c5f114e3 0x69c0d987550f1a))) (q (q (w 0x29cc3aa4a758f22 0x27063c8814b1382 0xe442504a73894a 0x27f4293840b0abe) (w 0x1aec53a850a94ef 0x29b41e84a7591f2 0x7e437a4a6d87a6 0x1ae44538a728deb)) (q (w 0xc7a53dc50714f3 0x15a42ef4a7d8382 0x15b636f856c94ff 0xca236fc40b0945) (w 0xd8429d4a818512 0x2a1606d84149507 0x2a1e1bf837b0b29 0x2a262cc83850b2d)))) (q (q (q (w 0x7e420a86890d91 0x269c250855501b6 0x177c38188a71252 0xd9410085408d13) (w 0xa24191878c9517 0x2a142504a8d84c6 0x2a3438b4a85934e 0xf6428283e90b32)) (q (w 0x1ac433f869d14da 0x1a443528a850d6a 0x1a242b5863f0696 0x14161cb878f0f32) (w 0x166a542c2630645 0x36c5134a8d8512 0x12842aa805f0046 0x29b2513c3d3094a))) (q (q (w 0x1a9434884150686 0x8c06d80070bf2 0xf4c25284a100be 0x1ae447988a707a2) (w 0x149c2af40db8a0e 0x171420c85b2882b 0xd6420d89fc8b8b 0xefc06246a58f22)) (q (w 0x2a3e000835e94db 0x1a92369c6030da5 0x225428446a5873e 0xf4a549c5e31523) (w 0x2a5e0478a958722 0x29262938a490829 0x2a662a0837f0a79 0xb9a54dc637032d))))) (q (q (q (q (w 0x59c1724a9d860e 0x10541dd8848953f 0x198c0cb4aa18a4e 0xe0c1c4888a9547) (w 0x2a9e0b182e6954b 0x2aae48b8aa98452 0x2ab62a1835b0a75 0x1e6a390c0ef0e41)) (q (w 0x24c1e9839710a6 0xfec1c2837b0e2e 0x87c2b24aaf87b2 0x2ace10f82e69563) (w 0xc922a5c54b1325 0x24041e94aaf955e 0x28fe51f8196956b 0x40408180991281))) (q (q (w 0x65c0cc82f904e2 0x19fc31b831f0646 0x2ade1aa896285f3 0xd6249ac2631269) (w 0x1e7a55cc4dd09b2 0x28dc3624abb8b96 0x17a41ec850b157b 0xf4c34c858c8bd3)) (q (w 0x142c44a85e4957f 0x80a44ac4d105ee 0x2b0629e853b007a 0x100a561c2a50581) (w 0x2b162cb8595050e 0xd62563c54f06b1 0x2a0a564c48508f6 0xdf44e44a838a9a)))) (q (q (q (w 0x123c1ac4acb8a76 0x13f451c4497892e 0x258a566c7950f3e 0x15244ed8acf8886) (w 0x11041e0884095a3 0xd542a789629083 0x2b562b9859495a7 0x165a56bc54d12c5)) (q (w 0x15c42a485f1046a 0x15e449385f095b3 0xc8c142878c95b7 0x66a56eca8904c6) (w 0xc7a094c0b90252 0xbc41904adf85e2 0x150c2e98a4c95c3 0x15e418585f0949b))) (q (q (w 0xb9c07582a295c7 0x258a573c2e315cb 0x2802574c355070a 0x150c29d4aeb8c6e) (w 0x28e62408a3895db 0xb0249bc937122d 0xf644c64aef8532 0xd5c2ba8ac495e3)) (q (w 0x2bce2a48ad312c6 0x24842ef89650b11 0x259635d88dd0d7e 0x128c07f840b136d) (w 0xbac55549b7832e 0x11ac2f18121023e 0x17343c4840b0b46 0x1e2c1848ab29557)))))) (q (q (q (q (q (w 0x5140a5875502b6 0x9024dbc533136e 0x1e2c1318089043e 0xbc4488832312a6) (w 0xb142f1878d05d6 0x1e844db85db0b76 0x26dc56b8358936f 0x2b3424d87911092)) (q (w 0x1d54555878a936f 0x20fc0a5815b06b6 0x23cc25f84a1094a 0x1aec46e86b9114e) (w 0x3fc205846a9557 0x1e2a56bc1970946 0x14cc56b815b043e 0x2aac1c885630abe))) (q (q (w 0x159c4db835712c6 0x18dc45388dd12ca 0x1b1435c86bb0cfe 0x17343c484bf0a16) (w 0x1e84566879d07ce 0x17343c48a650f3e 0x1e5c55d879315e6 0x15e453349b78f3e)) (q (w 0x142c44f8adc94cf 0xa1438b878d0386 0xf641e08ac507fa 0x15242cb85950972) (w 0x2aae3cb857115b2 0x12e42608a670ea9 0x13b417c875495b3 0x1e643c883591382)))) (q (q (q (w 0xbac2f887710f1e 0x2b5a17cc67f063e 0xda41b08a6f093e 0xb1417c878c95e7) (w 0x14cc08985db0b8e 0xe44003855f0c36 0x2b5c2528099013a 0x2bcc4e081970332)) (q (w 0x18dc3b8878f0826 0x1ae445388f30d8a 0x2b64532850b0af2 0x1e245668abb0f26) (w 0x1e5c1f3879f0b9a 0xbe64db8aab0f3a 0x1e2c55dc21f0ac5 0x128c250815b0722))) (q (q (w 0x1ae4453857905f2 0x17343c48a650a16 0x2aac3ce83e715b2 0x26dc3cb879f159a) (w 0x26de1aa8a3c85f3 0xbe250eca1d0b1d 0x24a44c542f99476 0x162430686e50b42)) (q (w 0x15243ce83e70ad2 0x1e6c1cb879f0a86 0x182251ecacd097e 0x177c2cd870b07b2) (w 0x2aae2b385850472 0xf9c2b489650a15 0x7045558ac50f3a 0xb1c16287370f1a))))) (q (q (q (q (w 0x1e241aa83570b76 0x1e7c2e689630bb6 0x28f456684bf0f36 0x28f617c87970f42) (w 0x129c0a282e713bd 0x15542ac85a7041a 0x162437288a71252 0x1e7c3cd83970ace)) (q (w 0xc542f8879d07ce 0x150c25c84c10eaa 0x229c53745a78a92 0x274c372836d11e6) (w 0xf9c1cb89d90b12 0x1a6c47c8a7293b3 0x159c53a8a7293bf 0x1e741f385a713b2))) (q (q (w 0x150c2e585490a9a 0xe5c3cf87710f1e 0x1e5c56682f90f36 0xf6451a45a7947a) (w 0x17c22cac5950a76 0x2a0c1ac89d98b06 0x176c3c985c7062a 0x12e426087550b96)) (q (w 0xbe42948acd0f3e 0x169c51e87970f22 0x160c4ef8594946b 0x1e442ed85c706b2) (w 0xf9c53c850a8b2b 0x160c0e085950f3a 0xb141ac87370f1a 0x1e4c3c48a83058e)))) (q (q (q (w 0x176c2e385cb0b9a 0xe5c3c885290f3e 0x1e5c56682f90f36 0x28ec51a85a7147a) (w 0x16562078a2c85f3 0x166a2d3c5d905f1 0x1e7438b89df850e 0x28b61ec83e707d2)) (q (w 0x178c1758aa9126d 0x5142d187550f16 0x14a4100814b02b6 0x14ec29f89a70942) (w 0x172c3c9879108c6 0x229c3cf85cd0f12 0x141c35d88dd0d72 0xde249bc46d097e))) (q (q (w 0x18ec022835d0a8a 0x84c32585fb0d0e 0x127c2f182d905ea 0x168c20784130b52) (w 0xe5c3b8878f0f32 0x159c51440458732 0x2aea1aec56305ce 0x1142ef878b0ace)) (q (w 0xe5c3cd83910b46 0x1e2c10f835c808b 0x277a1aec14502b6 0x11438b879d07ee) (w 0x6b41ae84a31402 0x24dc1c883970f36 0x18dc30588a711ba 0x1b1435c86bb0d7a))))))) (q (q (q (q (q (q (w 0x1cdc2d38a2d0a0e 0x1e4c56484890756 0x2b343c884bf0b96 0x11617c846d0f3e) (w 0x1d541aec3150bdd 0x29ea1bcc4b90982 0x248452684b9078e 0x1e741f3850d0d7e)) (q (w 0x1e44564846d0a92 0x22a4252440f890a 0x270456c8509093f 0x103c29d85290aee) (w 0x11b4566846314ca 0x1e243cb80450f42 0x12143c88ac90b9a 0xbe43cf85cb0f26))) (q (q (w 0x210405580c6881f 0x2b6c11682210462 0x176429f887b0402 0x118c4e086eb0e2e) (w 0xe5c3cd85770ac6 0x1214244840f0722 0x17343c987891592 0x2b343cf87910b96)) (q (w 0x1143d082f908da 0xfe456a40458f2e 0xbe451c8044881f 0x1c3c3ce40458f3e) (w 0xbe64e2854914ee 0x15161c4846d097e 0x15143ca839f0829 0x27f44e2843906b2)))) (q (q (q (w 0x27f22a2c7910712 0x149c1be8acb08c2 0x1514230c79110a6 0x2bc2854545808a) (w 0x248435d83d30b1e 0x23e41df83b90d3a 0xf9c1c888490d62 0x1e7452489c514ee)) (q (w 0x1e4429385490a9a 0x150c3d084bf0936 0x169e1ec8598815f 0x178a057c0af0089) (w 0x87c171464b9272 0xbc43c586bd8536 0x1cdc0e0864b05d6 0x1c3e16282c70f1a))) (q (q (w 0x16ec38785271581 0x11425f80af0bb6 0x2922057c7a10a8a 0x15922a2c54d0d4a) (w 0x108c25889170442 0x16e2352c2bb0b72 0x804352470f8846 0x173c3c485270a7a)) (q (w 0x1e542a284fd0f26 0x2be0228797015e 0xe244e289f905f1 0xbe62e0846108da) (w 0x15344e28aa113c5 0x126c17c85db0f22 0x278a17cc5c10f2e 0x1e444e284618dd2))))) (q (q (q (q (w 0xdf41c488528a8b 0x245e2a685da8d4b 0xbe43ca85450d4a 0x2be02280af0b82) (w 0x1e3c06d85491379 0x15a44e942f98ee2 0x15243ce454587ce 0x1e6c2a185450d4b)) (q (w 0x1b1249bc4bf08da 0x270628489bd909a 0x166c3c682630382 0xfa43ce8717151a) (w 0x1e3c06d83d907ce 0x2716022859f0ee2 0x1cda2cec2870b39 0xe5c2258489138a))) (q (q (w 0x24dc25f846d0f36 0x274e17885e8926f 0x13fa4efc3830a95 0x2bc3d089370936) (w 0xde417c49378f2e 0xc7c44f850c85f3 0xf9c3c681c113f3 0x1d543ce82eb0626)) (q (w 0x12e42608a690bde 0x122439b82f9138a 0x167c3c8844b1592 0x1704236879b072e) (w 0x115c25042f9808a 0x1ae447988a7107e 0xde4189c3e70a0e 0x2b124e2c5490f3a)))) (q (q (q (w 0x29ac2bf867f15ba 0xc4c284879d0d8a 0x1cdc162878d0382 0xe5c23689c5058e) (w 0x1e2402285c10f36 0x24dc17c87930b9e 0x17041bc8797015e 0xbe63cb8045126e)) (q (w 0x229c1e981930949 0x162428586e511e6 0xe5c1f3856912ca 0x150c3cd86a5097e) (w 0x24de360850a8327 0x1a24453842d0941 0x25942ef85070e06 0x12fc1cb83e70ad2))) (q (q (w 0xf644c949c58896 0x1dc43c780db13fb 0x1e6c1cb80450b3e 0x141206dc7a1097e) (w 0x11dc23a86890ace 0x12fc1cb80450b3e 0xc8c49a85548a0b 0x1b1435c867f1252)) (q (w 0x1a244fe850a8d13 0x2b043c685230366 0x141439b82c70592 0x112c25f839701b6) (w 0x176c2dd89c50f3a 0x167c3cd87a10326 0x114452240db808a 0x1e741f385690626)))))) (q (q (q (q (q (w 0x12fc1cb85430a92 0x129414d88508327 0xbac17888a70f16 0x704284864b0d72) (w 0xb1439b878d08e6 0x1142ed85bb058e 0x173c3c48193097e 0xe5c3d080db0f26)) (q (w 0x292c53940db8f36 0x1ae435f88a71242 0x6ec3c6419387ce 0xc4e18a87550622) (w 0xd6437289f712dd 0x17b42b383c70b12 0x64c28583130bde 0xe5c3c883e70a9a))) (q (q (w 0x1142e085db0a86 0x17042ed879b0d4a 0x17041bc804501b6 0x1e5c02282f901b6) (w 0xd0c2a340db815e 0x18e437886cf0b7e 0x179410582ad0c7a 0x248446e858d0bbe)) (q (w 0x151428386bf0d76 0x64e2cf83e70ad2 0x64a17cc105032d 0xa6c54f419388da) (w 0xbac17889110f16 0x1cdc3c681c10bd2 0x1e8402282c7058a 0x1dc43cc81930f3a)))) (q (q (q (w 0x1e842e78789008a 0x36c3ca84fd0f26 0x64e3cb80af0f36 0xe2c4a981db0199) (w 0x137c420857f047e 0xbac2f785ed0dd2 0x19fc191831f04c6 0x1e340e085090d8a)) (q (w 0x170416382c50e6e 0x1e4c2e787890326 0x1e543cb879109fa 0x64e236804501b6) (w 0x27e2189c68303f1 0x1e343c581c105e2 0xb1c162829b0e6e 0x6221a1c0450b6e))) (q (q (w 0x175c1a1437982ca 0x1e4c2e7878908da 0xd0e06d879509fa 0x8421c5c79707ce) (w 0x262c2ab82f10736 0x7e433f8929063e 0x193c36486c50d72 0x704346868b0a1a)) (q (w 0x1cdc24c878d06d2 0x1e3c3cc82c7058a 0x1334264846d0b3e 0x13f43c985cf0f12) (w 0x11406d87950326 0x1e6c2b4879707ce 0xe2e1c58439015e 0x1432282c89d0db5))))) (q (q (q (q (w 0xd0c3cb45458382 0xe2c3ce854913fa 0x10e44f643438f42 0xe2c3ce89df0686) (w 0x13f43c985cf0f12 0xd0e06d87950f42 0x17041c5ca1313c5 0x64c25c83430d07)) (q (w 0x11cc2a24193808a 0xb1c16287370f1a 0x1624376889d0687 0x1e741f385430ad2) (w 0xa6c17245458a92 0xbac178878b0d13 0x70433f831f1246 0xd0c39b878d0d8a))) (q (q (w 0xd0e02282c7058a 0x1e4c2e7878907ce 0xd0a352c7a109fa 0x1514352879d13fa) (w 0x13f43c985cf0f12 0xe2a1a1c79b0f42 0x17042ed854d0dd2 0x36c3ca81930686)) (q (w 0x1e5c0228791015e 0x36e1f38a58815f 0x64e10f892705cd 0x17b21a1c0890185) (w 0x28942da438b8afe 0x153419245458b66 0x2a0a352c045015e 0x15744d946ed8a4e)))) (q (q (q (w 0x29241b18849074e 0xd4c3c888530a4e 0xd8e02280af064a 0x23cc4538929144d) (w 0xe5c44d85df0e06 0x1e3c1b1879b0ad2 0x16ec3d0859f0ee2 0xc9424886a50bb6)) (q (w 0x13e43ca80af008a 0x8e40634771815e 0x21241d3807700e2 0x214c2938a490702) (w 0xc4a3c5c3530f22 0x24a4250898b081a 0xe5c2ef8703114e 0x1e643c5879b0ad2))) (q (q (w 0x1e841b4859f0f1e 0x1e4c3ca85db0b76 0xc9424886a509f6 0xf741ec8045015e) (w 0x13e43b883eb0e2e 0xfe42a5440d815e 0x1e44206879d0ee3 0x2bc0228325136e)) (q (w 0xd8e3528362881b 0x24c352c1071229 0x1c5c39b878d107a 0x67c0e681c9039e) (w 0x148437a8aae8e2f 0xe5c27d87930e2e 0x167c1b1879b0ad2 0x131c3aa84b90922))))))))) (q (q (q (q (q (q (q (q (w 0x1e64261868b0d92 0x2bc19283690f1e 0x1e843ca84c5008a 0x1e443b84363881a) (w 0xd8a206c325136e 0x114206879d09f2 0x170448b4363815e 0xc942488363081b)) (q (w 0x125a022c045015e 0x81445e40af8afa 0xd8e1438598864b 0xb1c56046f58aea) (w 0x1cde52d83588e2f 0x13c23aac15b0339 0x9c4301478b86aa 0x1e5e0a281988f23))) (q (q (w 0x16fa3ccc1110335 0x14fa3cdc68b0de6 0x18dc425479d8a86 0xab4219879a9093) (w 0x214620c89be855b 0xab62f282ad0bbd 0x67244dc29f05d1 0x56c25289118d5e)) (q (w 0x24d62a487169247 0x16244d9c6c10a19 0x2716100853e936f 0x13d44efc6c10b1d) (w 0x21e417249ed87e2 0x27e645582d693ef 0x1b6a4fec10512f5 0x267c50f4a138d3e)))) (q (q (q (w 0x289e01c8122944b 0x1432514c2390bd9 0xf9c2c749df93be 0x5442514a2d8a86) (w 0x28e644e89ae946b 0xb9a51dc1ff04bd 0x11442864a3d8446 0x13444e84a4587aa)) (q (w 0x19dc47983d493a3 0x22845704a4b86b6 0x149c2b24a4d897e 0x2996106825c94b7) (w 0x13d2534c3970949 0x256227ac273137a 0x21741244a6b8c0e 0x54c0ab860090bb))) (q (q (w 0x29ce17d831e94df 0x17fa53ac2650bf9 0xd6253bc15502b2 0xc7a53cc4e709c6) (w 0x9940f84a7b85da 0x2aa61f48718953f 0x80a555c16705cd 0x26aa557c03504a6)) (q (w 0x148c5764ac58982 0x2b56051825e959b 0xb9a56bc28104b9 0x127c2834ad9844a) (w 0x164c12f4adb82b6 0x9ec12e4add8a6a 0x97c116826095db 0x122c207849295e7))))) (q (q (q (q (w 0x2bd6140825e881f 0x128257bc3970ab5 0x2bee2848af99152 0x15942b083bd074d) (w 0x23d647a83d295fb 0x31257fc2831435 0x37c0c84b018062 0xe344d24b03831a)) (q (w 0x8e42f84b05819a 0x3ac1714b07846a 0x52c0cc4b0985ce 0x2c3617582d69617) (w 0x156a567cacf0bb5 0x8cc12e4945928a 0x196412545918b22 0x256410786508cb3))) (q (q (w 0x2c3e1dc84028ca3 0x2b82588c2a10b71 0x165a535c27314d6 0x80c2a04b138466) (w 0xbbc0db8320962b 0x1594119855e836f 0x1b5e36b8558962f 0x143a1c4c3890a7d)) (q (w 0x13c2287c9590d82 0x2c662f785ed078e 0x176a58dc26d0e35 0x2c7e2dd8b1d88da) (w 0x2c8601a80370a81 0x14f2591c26915c1 0xbd41694b258a92 0x158c40a4b27851e)))) (q (q (q (w 0x2cae2e0896c9653 0xa842bc830b0bd9 0x17042da85b301de 0x15841de8564965b) (w 0x2cbe1f58a04877b 0x9ac46d4b318e36 0x2cce1f5858e91b7 0x1c9a4dbc3e7136d)) (q (w 0x23d42864b3587d6 0x245259bc3e711eb 0x6440b64b3984d6 0x2cf617e87649677) (w 0x2cfe3ec81b10e39 0x14225a0c5cf1009 0x41448a4b4389a2 0x1eb42e78802968b))) (q (q (w 0xb9c03d83a6968f 0x158411e85651693 0x87c1de83590836 0xce42da80ef0542) (w 0x12c42a24b4b8b66 0x107c5a44b4d8b66 0x8f45a58355169a 0x87c1de85650ac2)) (q (w 0x16d42d980ef0542 0x2d261f383d2883f 0x2d2e2b0823d05cd 0x2d3610885ff0c99) (w 0x2d3e397827d0fc1 0x293a5a8c6f707a5 0x293e12e825900e6 0x85c5a9c2e71612)))))) (q (q (q (q (q (w 0x2d5e13d8a4e96ab 0x2d660fd81190581 0x50a5adc3970fad 0x2a641b34b5d80aa) (w 0x2d86293854096bf 0x10925b1c30b15cd 0x251c1734b658876 0x23cc54a4b67842e)) (q (w 0x12fc260876e96d3 0x24de49b858e96d7 0x100a5b6c3e70a19 0xfe42cd4b6f86ae) (w 0x218e204886296e3 0x2dce3e284c10eb1 0xf425bac5710b2d 0xe5c1e94b77872e))) (q (q (w 0x2dee13c872a96f3 0x206a5bec1fb0581 0x2dae5b5876309a2 0x14f25bfc5c10bd9) (w 0x89457e4b818a86 0x275e2dd89d69707 0x2e161a9835509ed 0x155a492cb6b1249)) (q (w 0x13ec2124b6b8a46 0x2c8451d4b8789f2 0xfd41fd83589477 0x22fc37484f087f7) (w 0x110e2218a710782 0x10225b7c35516dd 0x962203c40706a6 0x50a204c2330472)))) (q (q (q (w 0xc345554b8980a6 0xd541a687709557 0x2e2e33b83228ee3 0x110c2f84b8d90aa) (w 0x15242cb44438bda 0xd625c8c235171f 0x17c16b4b9387fa 0x83c42a86670492)) (q (w 0x2e5e1078556972b 0x17c25ccc2bb1531 0x1ec0b94b9b8972 0x29c418a85f2973b) (w 0xd541ab84048be7 0x2e861cb8830973f 0x2e8e3a784731045 0x121a5d2c07504b1))) (q (q (w 0x2e9412f4ba7845e 0xbe60d082f8974b 0x191431f800503c1 0x81c2a386cd0d9e) (w 0xf9c3da40058a5a 0x1b3604f819c8c8b 0x6625d4c09f0335 0xcec2944bab813e)) (q (w 0x21de43b8b3e8a53 0x27c259fc12116f9 0xcc435149f18342 0x1e6e298879a8d47) (w 0x2a25a6c1e31699 0xe9a053c0a70012 0x2a62af856100fa 0x192a5bec1fb1585))))) (q (q (q (q (w 0x15c43da4bad85fa 0x149c4e18366975f 0xf0c20149c390a6 0x2ece44e85089763) (w 0x1c4a5dac3e90e61 0x8cc12c4bb787d2 0x4400988b69773 0x2ef61dc83a69777)) (q (w 0x26525dfc0bf0149 0x155a4cacbbb053a 0x1e45274bbb8ad2 0x2f0e1c88b489783) (w 0x23ba5e2c23b0651 0x3c445e4bc7845a 0x1b4e369854681e3 0x15025e4c44701f5))) (q (q (w 0xe5c4b04b5f96be 0x172c40249618722 0x2f36072816c9797 0x15a55ac3971569) (w 0x3941724bcf871a 0x1b6636c855a97a3 0xb8a5e9c57f0be1 0xaec1714bd58466)) (q (w 0x10f42e4425784ae 0x2f5e1f5872e887b 0x2c24173807b02d9 0x15a447387b297b3) (w 0xcdc55848e78ace 0x40c3004ab18676 0x2f7618482e697b7 0xb8a5efc0a304c1)))) (q (q (q (w 0x57c1704be18536 0x2f8e17582e285c3 0x14fa5f2c4e902d9 0x22745b64be786ca) (w 0xba4039894697d3 0x8d45d24beb85c6 0x2fbe11c856097db 0x275e25189d70bc5)) (q (w 0x293a5f8c6b30e06 0x2efc1944bf382d2 0x3c2cb823d0b22 0x80c09182850b36) (w 0x14fc15f80390596 0xc722c8c54908d2 0x11740cd4bbf918a 0x1c8639085b697eb))) (q (q (w 0x1d8a5fbc2171611 0x6644388bf98292 0x83c36b887497f7 0x2ff62a48ac08daf) (w 0x20424a5c20f1295 0x56c5fc4bff872e 0x27ee2a789fa97f3 0x962600c3070bd9)) (q (w 0x17343d54c03841a 0xa142cb4c05901a 0x4440828742980f 0x17b42ea8c069813) (w 0x100a603c57f0622 0x17343d64c0b8782 0x17343d74c0d9032 0x30460a58758981f))))))) (q (q (q (q (q (q (w 0x304e39d81070f81 0x302439c81070f55 0x30565bc87b29813 0x305e0d481ad0e4d) (w 0x3066124886d10e1 0xf4a472c8e50491 0x3062451c2491146 0x27c42d4c1b8122)) (q (w 0x27c1eb4c1d935e 0x30860a482f8983f 0xc7a611c26b0641 0x81c2a34c258356) (w 0x45c08d8014840f 0x246e04f891a984f 0x30a613480911229 0x200c3b084df0bdd))) (q (q (w 0x173c4064c2b901e 0x1ac1204c2d8b9a 0x20f43ef4c2f80ea 0x15a45cb483d92aa) (w 0x139c3f3848c92ab 0xca2241c4830ec2 0x30ce0eb8c3184fa 0xca261ac29b0b6d)) (q (w 0x27e42524c378506 0x30e60fe840893f3 0xf6405880c90e45 0x83c60d40b1833e) (w 0x30ee33f8a7c9837 0x180a61ec4c90d15 0xf9c4ac4c3f85f6 0x1334264868c9883)))) (q (q (q (w 0x31161d185649887 0x1b2a61ec4cd1879 0xdec4e44c478f22 0xfbc1894c498a76) (w 0x256426684c90b42 0x237449089570bc2 0xc4e19086790cf6 0xfbc2c483750a19)) (q (w 0x19ec4908c408b43 0xc4e2b483129883 0x2f0a625cc3d0bbd 0x313e2b28c4d811e) (w 0xc825f5c22317d5 0x57c44c4c419882 0x2c604780b098a3 0x30b2629c46d10ad))) (q (q (w 0xed42b74c558a4e 0x15045908366876b 0x12fc285456f9532 0x31663008c4298af) (w 0x180462dc69306bd 0x317e268876098bb 0x2222630c1fb04bd 0x55c2fa4c63851a)) (q (w 0x319e10d880898cb 0x2e3a2b6c63b0ad9 0x31a6405863b8466 0x1b72635c80b04f6) (w 0x31ac2b48557146e 0x31a2636c20d0366 0x13e44014c69845a 0x182c16b8c6f82b6))))) (q (q (q (q (w 0x31a42b485570dba 0x16d42918c6d100a 0x319c10687d505e2 0x311c32e4c698f82) (w 0x24a4593855703f2 0x1c34381867f0c16 0x16ec63585690bc2 0x1eac3bd880718d2)) (q (w 0x319c10687d505e2 0x1eac616859f0f82 0xf4405883d6964f 0x19fc479835b063e) (w 0x1c0c11f823910a6 0xd642f0854d0e1a 0x28242dd85670722 0x107c1de85610aca))) (q (q (w 0xbc43d587e718aa 0x311e60288090faa 0x16ec1f48c5313b5 0x159c14085e10e46) (w 0x314e2a489ff0b36 0x17842b3827b171d 0x215c23689db0b76 0x215a629cc5307b2)) (q (w 0xf9c2f08543163e 0x314c405856901b6 0x2374490889d163f 0xc7c33c867b0cfa) (w 0x2dc2629c8050366 0x1524633c93f04f6 0x28ac2aa4c698fce 0x13e4401815b072e)))) (q (q (q (w 0x16d42db85230816 0x14c1ac4a2b8ad2 0x22429080cd09ce 0x1254391876107f6) (w 0x67c0d781a504c6 0x309418f865d0e86 0x170c2f0870d0cfe 0x202c2b48a2b0b76)) (q (w 0xbc43f38c5318d2 0x2c9c6168c470faa 0x2cca32ec7c10f56 0x28242124a2b84e6) (w 0x29441564b278b72 0x314e1648c08988f 0x128c35a86371096 0x31a60ad85b90816))) (q (q (w 0x1e6a4b8c20d12e1 0xa3c1d6842d06e6 0x128c2f1850b0a12 0x237435c82d5134e) (w 0x18bc42188ad11f2 0x199c5f84c6b897e 0x212c15a82d50cda 0x56c2cf84bf18d6)) (q (w 0x31b649f83f897e3 0x275e46e88f913ad 0x1d84638c1cf1435 0x18bc13b89d7098e) (w 0x1c8c4a38c3298e7 0x56c4388a01011e 0x30cc0ad8c729867 0x1f943d58bf1100a)))))) (q (q (q (q (q (w 0x30240e388d297e3 0xa4416c4c339096 0xab440486a30aa6 0xeb41b98c55085a) (w 0x142c63484a30a12 0x201c3f284bf134e 0xa463d5815b0b3e 0xa4440281cf11a5)) (q (w 0x18bc46e88f9115a 0x1d8461988430d72 0x200c5f882eb05ee 0xb5c0478a648523) (w 0x23c12f4a658332 0x30ce0e38a1a97e3 0x1c8c50dc1cb1435 0x10405a4c698126))) (q (q (w 0x184c537808118e7 0x14341b684cd1886 0x1c8c1f483d50a16 0x1ae418783290396) (w 0x18cc42186150d3a 0x30cc3a18c691106 0x5240ab876104ee 0x1eac3bd88070fca)) (q (w 0x65a63ac65d0f82 0x1e6c2f04c7798a6 0x11d42858567099a 0x1bac1f48c2f08ee) (w 0xca40e58723014a 0x1f94619830f0e86 0x10dc3cd4c798b3e 0x5e42f183b106e6)))) (q (q (q (w 0x134428485e50a16 0x9640ff8c790ec2 0xb5c147820d04ba 0x22b446e86b905aa) (w 0x31dc31788430c52 0x13e44028c7504ee 0xa442cf87ab0fca 0x20263bc7c10cba)) (q (w 0x184c02380b500ba 0x30f462184cd03e2 0xfa423b850b07a6 0x185434e86b90dd6) (w 0x1d0c31988430e46 0xca461981990396 0x201463a827718d2 0x1dec40387e509f2))) (q (q (w 0xbd417587610cba 0xa4463b87c105ee 0x30ca023c65d0f82 0x11c616429184ee) (w 0xa443a140478f56 0x30ce0d381ad0ec2 0xb5c634c8af0339 0x31de164865c98eb)) (q (w 0x1d0c0d0830f0ec1 0x197413b832918ee 0x315a023c047033e 0xbc449e465d87e2) (w 0x31545f74c5798de 0x31e658f8c779012 0x19e446e87ab100a 0x19f444e867b1242))))) (q (q (q (q (w 0x13e40cf82630642 0xb4c0ad820d1006 0xc8433b866705aa 0xbc4023828d04c6) (w 0x31ee0cf87c10faa 0x14ea63ec10d0be9 0x125c1bd85db0b5a 0x2e3c2a483c30806)) (q (w 0x292c4294c7f931a 0x287440483210a86 0x31fc4058a6b04e6 0xbc43f3809307d2) (w 0x71450ec723100a 0x67c3e080470392 0x7cc106825a9497 0x66c15c82d3011e))) (q (q (w 0x19dc42181710cce 0x1eac3a18c09184a 0x52449e417185e2 0x31ec0b88a4b0ec2) (w 0xbc4023828d033e 0x1eaa12dc7c10faa 0x248433c88dd18f2 0x83433e889d0cf6)) (q (w 0xc8433b866705a6 0x11c14682f104c6 0x13e44024a4b8f82 0xb540ad88031496) (w 0x98c19086770cce 0x1f041788047051a 0x125c50c83589497 0x31e64c683f707fa)))) (q (q (q (w 0x202412e8c55189d 0x22741698b1f041a 0x199c47988dd1242 0x19dc33c867b0cfa) (w 0x31e4405831f05e2 0xa343d587e7143a 0x292c023850105e2 0x201250ec7d50f82)) (q (w 0x11c1468a1d18ae 0x29e250ec7c10faa 0x2240a1818900a6 0xa8407380eb01c2) (w 0x20143918761092a 0x28740d981af034a 0x96c3ea80470fce 0x6ac525817084b7))) (q (q (w 0xa343e0825b0e86 0x1eac61687d5008e 0x7c1b988c682e3 0xecc02d843701a2) (w 0x65c284850b0bc6 0x1c0c0bd81790332 0x199c3158635113a 0x52426882d50cda)) (q (w 0x3bc150401f85ee 0x96e13e8a1a81a3 0x18ae0ad84bf1545 0x29457981f30571) (w 0x18c4005800f0c0a 0x1c8c04988830542 0x30243a187ab04b6 0x30cc00f87610522)))))))) (q (q (q (q (q (q (q (w 0x1dec3e08047051a 0x96e0b887e5100e 0x28766378a07032d 0x73c60488d305d6) (w 0x11c14687c10522 0x292e12d880502e2 0x234c13b822f04b9 0x302404781d5163f)) (q (w 0x20140b88a1d0332 0xb54336863504b6 0x292c3b082f70292 0x11e023828d0f82) (w 0x6840eac2c90e85 0x11c13b8c710ec2 0x11e0b8825b100a 0x5c6421866714c9))) (q (q (w 0xc8a12dc31f0fa9 0xc544074a1d9142 0x142c2b38b9a9497 0x19f4490889d0b1a) (w 0x313e1918b9b8cf6 0x292c13d880b07e2 0x1f54023880f04c6 0x31c62e085ee98af)) (q (w 0x31fe0238c7b901e 0x1c8a36fc6df0b6d 0x13a44028c5704f2 0x11c407831518e2) (w 0x292e0238a4a98af 0x21c431788f90dbd 0x56c442825d011e 0x137c4018b7f0bce)))) (q (q (q (w 0x315c5258c7f0972 0x1b7e023880f0f82 0x16c1f78435118d 0xfb44618109021a) (w 0x20144d081991736 0x210c3bd88070fca 0x5240bc817b0cee 0xbbc19086790c52)) (q (w 0xfbe357895c87db 0x424086842f1239 0x200c4d08a3513de 0x22fc269817906d2) (w 0xfb442188a70c52 0xc8425c86770cf2 0x8d413d880b18e2 0x1f9c3bd880704c6))) (q (q (w 0xbbc023880f0f56 0x1b7c3b081490faa 0x210c50043ed8f82 0x9cc190842f8cee) (w 0x28e651c867c886b 0xbbc18f81710ced 0x1f543e087610292 0x292e25485b682e3)) (q (w 0x5c262bc8430331 0x32a0b8c3ed0dbe 0x130451a43ed80a6 0x32062b88b8e8dbf) (w 0xd72641c14905a9 0x1a0c602435d8b82 0x2032642c047101e 0x1f04146829302e2))))) (q (q (q (q (w 0xeb446341718f56 0x4340318293885a 0x128c284850b0212 0x2274425887113de) (w 0xb5433686350d66 0x200c1b4880502b6 0x1f9426f8a7109d2 0x12e43f3877b100e)) (q (w 0x221e0a48886990f 0x96a644c54f16e1 0x1eac6438761110e 0x434030829284b7) (w 0x128c284850b0212 0x65c0cc82d913de 0x210c33388a7113a 0xa4e0ad86770cfa))) (q (q (w 0x18c16c88ab13dd 0x42408685f500c2 0x1860ad81970332 0x202c0e283fd07d9) (w 0x17f413782710e46 0x1f940cc8061011e 0x98c0ad877b100e 0x19341cb821280c3)) (q (w 0x1a421683ad0d16 0x27bc25185090a16 0x22b447c86b905b2 0xc8c030862f1086) (w 0xda4402815b0526 0x137c53884e91006 0x96c17782ed0ec2 0x1f9c3bd88070fca)))) (q (q (q (w 0x12e43ea82430f56 0x1424216832480c3 0xc8c1d684a30572 0x23e430286b914f6) (w 0x18c442182931546 0x56c425897b0c5e 0x13a44018369100a 0x201c3f284df14e2)) (q (w 0x18e25c87e70ef6 0xbbc0a48a071841 0x1d0c60480630ec2 0x1f040b88c8500c2) (w 0x1f54023880f0f56 0x13a418a8c7e80c3 0x11c40781a50ec2 0x1f5403081b3100a))) (q (q (w 0x200a030c7ab185a 0x137c3a18c0912fe 0x294c3b040638522 0x142c362863700c6) (w 0x1a64e5859880c7 0x1b12086ca8f0739 0x203a0b8c50b15d6 0x96e03080470622)) (q (w 0x9f439183f100c5 0x30cc603880b0972 0xfc45514063900a 0x72c401872302b6) (w 0x2a8a149c4b909be 0xa4c3b0814907ce 0x96c19482c91812 0x1f044028c3300c6)))))) (q (q (q (q (q (w 0x12e40308c071016 0x18e023880f190a 0xc4413b85150651 0x184023880f00c6) (w 0xc4c4aa4047990a 0x2222030c26b05e2 0x202410782470566 0x8e41168c0511de)) (q (w 0x19dc42a87930f56 0x1f540d9826315c2 0x96e15982d280c7 0x18c4074293848e) (w 0x16ec23689da80c7 0x159c1ec85e110ae 0x202c4828b8f0b36 0xc4e2ea8ac085db))) (q (q (w 0x1844048c55083e 0x24a446e889d05da 0x301433b86790cfa 0x1eac40387e5063e) (w 0x1f540d982f10f26 0x186407880500c6 0xa4c106820f18ed 0x2b8433b88550cce)) (q (w 0x203c17887930f56 0xffc4c9406384c6 0x252a192c80b120a 0xe764048569072e) (w 0x30b41928239178e 0x1c8c27c880302b6 0xbc43d58063035e 0x1843c9880f0faa)))) (q (q (q (w 0x2dc2031c0470f82 0x1f9c4058905127e 0x107c2b386d4875b 0x83c4048c5511de) (w 0x199c46e8293041a 0x2b8433b867910aa 0x1eac61683ad04d6 0x139c29043ad85e2)) (q (w 0x170c2a683fb06b2 0x1f9c62a841f0e2e 0xe743d58c2d092a 0x13e4401815b064a) (w 0x6943a187230ec2 0xeb40cf81ab035e 0x203c3ea82f100c6 0x11c3e080610f26))) (q (q (w 0x2154333829280c3 0x18d444181d480c7 0x19b2149c65703ab 0x93415982d303aa) (w 0x11c3c9809f0526 0x7563d580610f82 0xb620a9c15318c9 0x7d42fe815318d2)) (q (w 0x54e0fb82b70566 0xb3e16782b50339 0x1f940a982930499 0x1eac3c9877b100e) (w 0x1e4c0ea809f05ea 0x1843e0880f008e 0xd642a68ac080c3 0x315420f85c3077a))))) (q (q (q (q (w 0x834107880903ab 0x1eac3e087e700c2 0x30b440280470f26 0x42463e40618f56) (w 0xadc32a824c8213 0xa4e16b8c750cd6 0x22b431a82cf05b1 0x54c12686530cae)) (q (w 0x1f9404f829305ea 0x31bc3d5877b100e 0x1eac3f381d482a7 0x54c106820f1012) (w 0x11c030880f0f26 0x178a030cc050f82 0x2e3c4054153897e 0x91c2b3826304d6))) (q (q (w 0x149c404820f0aae 0x19dc18e41d58a46 0x15f41ac406380c6 0x276c5c7891f0872) (w 0x18c131826b1016 0x16dc62a8809041e 0x17043f3828d11da 0x1eac62a8b2c8527)) (q (w 0x241456589da859f 0x91c0ea826b1016 0xb4c33586551262 0xa4c1678809041e) (w 0x7562e087ab0fce 0x276c5c780af0e85 0x9ac33b880b14fa 0xb4c031866704c6)))) (q (q (q (w 0xa4c1678809041e 0x1eac3e087e70b82 0x201403080470f26 0x2cb2031c7ab185a) (w 0x18c3ea40af8a4e 0x7045d986da80c7 0x125c4048743172e 0x176c291852708da)) (q (w 0x13b426f854d0a8a 0x159c25c84eb14e2 0x1f9c2e08b7f18e2 0xbac6168293900a) (w 0x1f5403182ef0ec2 0x11c3c987ab0f82 0x26044a8406380c2 0xe76131824a864b))) (q (q (w 0x93428480b10a0d 0x176c467889d08da 0x8fc2a686dd0db6 0x159c1ac8b970472) (w 0x2dfc25c83c70876 0x16dc29183110bde 0x83c2e087e711da 0x159c5bf40b19012)) (q (w 0xeb62918311172e 0xeb41f6c0d10b65 0xa34169866b1262 0x2bc404820f0b82) (w 0x11c3c987c100c2 0x1b74305825a89d7 0x13ac47680b1075a 0x1eac0578809041e))))))) (q (q (q (q (q (q (w 0x1e4c030880500c6 0x1eac61687c1008e 0x26c04b85fe84b7 0xeb41f688ec812f) (w 0x1f0405785c11012 0x18c03080470f26 0xa3415980b08137 0x199415c40b1985a)) (q (w 0xb3c40280b118a6 0x1eac616809b0dba 0x11c3c9806300c2 0x5342ff43ad8f82) (w 0x18f43388301029e 0x56c615414d83e2 0x7dc0fa814d05e6 0x182c05882d9075a))) (q (q (w 0x26c40486dd041e 0x1f9461682cf0b82 0x1eac3e0877b100e 0x1842ee80470f26) (w 0xbac0318319100a 0x2445df406384b6 0x13a43b0409b84d2 0x2c617582ef18e2)) (q (w 0x2c43d582b303a9 0x176c2bf89fa829b 0x202c2e087e7092a 0xc74612826b0e86) (w 0x53416a86670cee 0x30b43ea8c6f0162 0x11c3c987ab0f82 0x245a023c06300c2)))) (q (q (q (w 0x31c42c188bf0926 0x17043f3831116fe 0x30b4023806300c2 0x21b412440478f56) (w 0x12fc0ad89d680c3 0x66c04e8a6e80c7 0x198403140b1832e 0x19e4333806382b6)) (q (w 0xe5c4f7414d8cee 0x16ec2a18b1c829f 0x22742f089bb0a1a 0x19ec33e88dd1242) (w 0x16620eac3e70cf2 0xfa42b387230502 0x142c2f2880b07b2 0x227433c88dd135e))) (q (q (w 0xf6454b41f58cfa 0x86c2cc825d0ac6 0x19dc479827b0aea 0x974626856283ef) (w 0xd2c320425b8436 0x96c131858f06ea 0xf9c0ea850d0ace 0x201c3f281f71016)) (q (w 0x19dc479859f0562 0x19f444e867b1242 0x7de0fa84c9099a 0x63408181c50e85) (w 0x22411e80b114de 0xfa42cc8c430e46 0x201c3f283d907c2 0x13443b084b90ef6))))) (q (q (q (q (w 0x40c537425b828a 0x2c623b8c430162 0x143405882c70e85 0x1f9413d8a6504b6) (w 0x210c023877b100e 0x19f444e86770cce 0x7520fac7c103ea 0x20240fa880b0ad2)) (q (w 0x203c178831f03ee 0x20140d980470f82 0x7de2ba859883eb 0x11e212dc21b0ac5) (w 0x158a159c63f0d52 0x3102167c22d0472 0x2b1a179c2f104d6 0xc062cc859b0b02))) (q (q (w 0xc041d6c3f71725 0x66c437824c87db 0x19dc146884310aa 0x6cc178831f1112) (w 0x9453785d089d7 0x210c42a81990496 0x98c19088930cee 0x1e4c04f877b0fca)) (q (w 0xbc42cf81b303ea 0x11c1588805101e 0x2da42b146418f82 0x13ac2ba8677041a) (w 0x1f0440782f1063e 0x27c40281b3008e 0x7d43c981f707b2 0x83c27541f78c82)))) (q (q (q (w 0x1e4c04f81f71012 0x11c402880f03ea 0x2f0c2b141f78f82 0x83440488f30ace) (w 0x250c328867703aa 0x202c13583e70642 0x7d43c9809f03ee 0x203c17888050366)) (q (w 0x159c03441d58f82 0x19f446e889d0bca 0x227417640698cf2 0x201433c867d11ba) (w 0xc7c2c381f585e2 0x1f0440782f104f6 0x24c5e141f78f26 0x9e411c87230ac6))) (q (q (w 0x23cc243821b100a 0xbc418f821b0cee 0x11c3c987c1101e 0x242a176c1f71016) (w 0x162a275c08f041a 0x1a342de85430f22 0x13242f085a1111a 0x2374490889d099a)) (q (w 0x19e433d867d138e 0x1f94163831f0e86 0x1f04178877b100e 0x22322d0c80d008e) (w 0x168440245bd8a86 0x15a40ea85290f26 0x202c40782ed1012 0x12e44e941d583ee)))))) (q (w 0x5140a48761031a 0x1c8c0ef80910332 0xb1c1438235046e 0x19dc42181d5008e) (w 0x203c17882630642 0x202c3ea88050f82 0x3ef 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3874194599633979097127),(3,14794586003383372562438),(15,2535548817783202240660741470552093),(24,13355909257),(34,1425454),(35,117660227911766),(48,1292559484488859662),(49,1032536902406527520764768780347),(52,794830349495662835124685733920),(75,14942159963120948363279),(77,292766964282343441),(83,11678122127),(84,1062978719844090060),(87,139104530292918),(88,3189176721190657149798090365424248148235345945),(104,116010960470195),(109,13577366650333239771233),(120,16616891588724640790009755555990806549),(126,116560246309013),(132,14351864157160289263626),(134,6694002338150520328914122431856711),(148,5801442612927300169786127634538510),(166,97025262704697099954913339),(167,1558304301117038651),(169,14020088509750865256508),(183,119859250954395),(184,3579082725447983906833),(194,121508719665298),(201,129206173786266),(219,11806208973588706598929),(234,623989487541774258144683606048),(240,1324087979945549830),(248,1819509228529057826),(250,6511208144593811222758360923775035),(251,5111721881942436534071672433197088),(252,23757471843),(259,197919140020263),(264,1342104577880973322),(265,1342130966160039946),(266,1342130966965346314),(299,56826413428426639160983694),(301,129758144315567),(328,106114617417881),(329,42041764546893473904378547418733961263),(330,34458075451054643992657938),(331,11289920815357093109778),(342,63140865383266934065693321275441217602),(345,247614909629780805311978291224),(359,15772238001),(360,109411771653769707727052827),(368,6936818042713054355603),(377,309519165923789298674753200160),(380,1288059731944095769),(384,1085484072389066928),(393,134705342496942),(402,132506990485670),(417,6493974576207536177288),(421,14794739153262386675778),(430,139104530170013),(431,1468220762355195910),(433,132506990542993),(435,117661167575174),(444,66499000473371151367766155),(452,119310502117542),(453,139104597450940),(462,1360184397399375886),(466,128657491853515),(467,119860459298954),(468,128657491845258),(470,1085484072456175761),(474,307042076882518961542083969090),(478,129207784546474),(502,1085484071449395345),(503,1292591923102179357),(508,1085491219483205826),(509,1013426478418247825),(515,131956429430928),(516,15906234534),(518,139104530137289),(519,8892389116998886039746),(522,133606502392010),(523,7933050323380293140618),(527,1099011915513610422),(530,981902380739747986),(531,1089990970819895442),(532,1089990970954113170),(535,176473763954705),(538,4169256927621634277393),(542,138554908754131),(545,9335115465721481019580),(560,9335147005763554705602),(574,977399330331181209),(577,8302030247994227081244),(579,100617126535338),(582,1013429226861772953),(585,123709622419650),(587,119310703411353),(591,1589821252104175642),(629,100617058344975),(633,1135030266232520860),(634,4169401058205087563793),(642,2974049),(647,2535581007247682056356713288040480),(652,4612194984015260246045),(658,1139523416203935892),(660,16242262243),(674,9003105606939157643476),(675,197919140020264),(677,16174940361),(694,277331515939669825596508405794),(695,124259176595599),(712,132505580798103),(714,284756435538809090376894529542),(718,1085497268139327633),(723,132506990280785),(734,124257096294505),(735,1675403390463148084),(738,1139544311555875029),(744,224308023181366),(756,72842392754699580916334624),(761,9335151509361906958493),(762,14351864145614343323654),(763,1860046026913366058),(764,14499438098204019736582),(765,14647012050793696149510),(766,1747451634491129890),(767,14942159955973048975366),(768,15089733908562725388294),(769,1842027226665910306),(770,3449143),(771,3023169),(772,1932097572630560800),(773,3547451),(774,37783212016548400826384464),(776,3219725),(777,3350797),(778,3481873),(779,3547409),(780,3350805),(783,3449113),(784,3547417),(788,3416349),(789,37782510941179011878092822),(790,124828527693181698831548430),(794,3514655),(795,3547423),(796,1769969632627982370),(797,16174678187),(798,1805998429646946338),(799,14499591248083033849922),(801,846779546028261515),(802,1080963972637270070),(804,3186987),(805,4612208486566060326944),(807,3350827),(810,3481903),(812,34155991687194967395319822),(813,3350833),(814,106390084321065885076029457),(815,11326598117525976858630),(816,1414228693312036890),(817,1292586425543950368),(818,3547447),(819,3383611),(820,2580783),(823,129207784136843),(825,3350845),(826,124804368777350),(831,3547457),(832,3187015),(833,16980533468),(834,222108999925814),(835,14647165200672710262850),(836,1094478076094898330),(837,14942313105852063088706),(838,15052993570294320398402),(839,80273610948675),(842,1089951383434608754),(844,3023183),(846,3481935),(847,3514703),(849,282280555275775397087943393298),(850,3210026229191667818510),(851,1080944184179867760),(854,190769629986848),(855,2842911),(857,3514715),(859,1053922586415644778),(862,1094503914685292727),(864,3023201),(865,657604719695413264),(867,292766963275612182),(870,157233317101590),(873,3874266655027651477538),(875,32644945066125572801159182),(876,1562807901146923050),(879,12765583798204147130397),(881,1090000867430719627),(883,1139544860908855483),(884,1139532216458084546),(885,53332219740177),(886,133606435119305),(890,132506923434129),(891,2842959),(892,1878034033922162714),(893,102266595106962),(894,1558304301049856026),(895,1441187618846146589),(896,3948017612971300880406),(898,1715933586945441880),(899,12550815898),(903,1094498968963268755),(907,127558516850841),(912,1099011912291991699),(923,1139531665695637698),(938,1288079525166628878),(952,16175079625),(965,8265136760399987286172),(968,123616834470152191827386402),(971,157240564908046),(972,1288077325875019790),(973,35365286459720864111280180),(974,13288915049),(1052,8264925050529462878257),(1053,1639378441399517260),(1054,8855301942176215605295),(1055,1504264404458881094),(1056,121510599205058),(1057,3383583),(1058,2629919),(1059,176473763954710),(1060,1950108670390173718),(1061,1288079525166710806),(1062,238048629882912),(1063,157784281055264),(1064,133605831139541),(1065,133606435258566),(1066,3383599),(1067,1585320401054597185),(1068,194065949999126),(1069,194065949966350),(1070,1445681871819456526),(1071,119311240405195),(1072,1508768004556062768),(1073,39881627076877574323592755460892131468),(1074,1058448728514674830),(1075,103366643761179),(1076,1441214007527989280),(1077,8855419025868775497821),(1078,2482463),(1080,1288079525166710798),(1081,10551974509357860085774),(1082,11142315338119512449038),(1083,123158188392481),(1084,8965991420966902775942),(1085,109962371203209),(1086,132506990739631),(1087,70125741106263291079778394),(1088,132506923163787),(1089,1288082823433101326),(1090,16980541611),(1091,1445688469694595101),(1093,1139543212648366288),(1094,127558516924591),(1095,8338793074022119030830),(1096,139104530088114),(1097,2398346971950310670350),(1098,37782916796570231252451357),(1099,134156593594569),(1100,963850593868234838),(1101,1094477525197996179),(1102,3514721),(1103,2892097),(1104,1445708812874547232),(1105,2951812344557387202574),(1106,1139540462862344379),(1107,3383643),(1108,2892123),(1110,3416379),(1111,2580767),(1112,981864992377716826),(1113,3121499),(1114,1134987379708313724),(1115,864771402066083904),(1116,1008886590141939808),(1117,837749804301860922),(1118,247613398103517356856889901090),(1119,1139534415615557826),(1120,15906381984),(1121,29319845722916825407553568),(1122,1445681871819423758),(1123,2028448957264014187361744988487686),(1124,105565330792512),(1125,117660630564928),(1126,819735405792378934),(1127,3547439),(1128,96768768458891),(1129,106115489980576),(1130,139101174358176),(1131,138550679928919),(1132,100617260753046),(1133,34156139369243293977493518),(1134,3416445),(1135,14315123807345938333762),(1136,7158183480145871233158),(1137,103366643826827),(1138,1589797059895312398),(1139,500184299868763656465291255862),(1140,133055269830720),(1141,123157516910679),(1143,133606502391978),(1144,100617126535310),(1145,3383631),(1146,3579064711052293046286),(1147,3579064711052024610830),(1148,3416411),(1149,133606435078322),(1150,138554102481008),(1151,139104530268376),(1152,2744607),(1153,157785287868430),(1154,128107466850390),(1155,360326455244275726),(1156,127556637876399),(1157,100617059385486),(1158,1134992872366907451),(1159,8929061886975671803965),(1160,190767012429838),(1161,1597606),(1162,292760366205812750),(1163,16376332489),(1164,1008926173768187931),(1165,216198623187435542),(1166,247615514018863101733507317766),(1167,132505715417264),(1168,3481969),(1169,3394610777814538043406),(1170,1135030266030686301),(1171,15772238013),(1172,3383659),(1173,94905289007684416478355482),(1174,1441187618040840209),(1175,2398292928205429145614),(1176,3481963),(1177,3023211),(1178,132506319175833),(1179,34155991763780352531103776),(1180,209461327659040),(1181,226503757889568),(1182,2398346977998832664602),(1183,133606837854421),(1184,247607957051741242705001398278),(1185,19647258394225192691040270),(1186,32342381569829139229523994),(1187,12685009038),(1188,13355929156954310008879),(1190,3416427),(1191,139102985756733),(1193,1080959577744744497),(1195,14020088508102268911676),(1196,13577366650333239574576),(1197,7084252354570109820987),(1198,1558304301117038621),(1199,7084387452663326171179),(1200,8707727987383959380032),(1201,1135040162575352020),(1202,106695673137442950270910544),(1203,1094477526070509718),(1204,1094477526070542490),(1205,106115422830746),(1206,1099011914909311159),(1207,133605831188693),(1208,869290945081884715),(1209,1292586425544015904),(1210,3579082729846030417942),(1211,1288077324331466777),(1212,1094498968359362743),(1214,2213875024315052933134),(1216,14027399334),(1217,134156727967954),(1218,1292566082363932698),(1219,16980541660),(1220,1441220604597633053),(1221,13356005721448725102666),(1222,16174940336),(1223,12986944727638752886807),(1224,9297978704020017471542),(1226,601696894284350887331099623488),(1227,873794546454290578),(1228,8892375597952794116272),(1229,1292586425275514912),(1230,3579064711049474424846),(1231,190767415115790),(1232,1288061931168702486),(1233,702645114417455128),(1234,62871522110311706454532236),(1235,12765709902292852490266),(1236,1562802403186245664),(1237,29319845736440270149648410),(1238,1657386792527863856),(1239,1585329197751697440),(1240,98417968996486),(1241,1661881594719895584),(1242,3579064711052293357600),(1243,4169450606599229603872),(1244,3579064711049474424854),(1245,1657386792527921249),(1246,194068164771872),(1247,133605831123154),(1248,3579082729848245190688),(1249,1094503917638303944),(1250,127556637876359),(1252,1044959372726829250),(1253,1585381974309830688),(1254,1589839395724034140),(1255,1589839392300859421),(1256,4612122915974116802589),(1257,72842392754699580916326432),(1258,360328654267564046),(1259,1032515441575152628765896966170),(1260,139102986543292),(1261,16376537304),(1262,1562802403186180128),(1263,34155991763778153507848224),(1264,1288077325875019802),(1265,139104530301148),(1266,1414180314733232170),(1267,62870046267194771252543623),(1268,1558330689396105290),(1269,1974480),(1270,34155991763778151360233489),(1271,1558296054712582203),(1272,1288079527045734425),(1273,1508759207657734176),(1274,53332488568849),(1275,73449401725068866288173190),(1276,27808651491857247890653210),(1278,27808651491856697866321945),(1279,16175169744),(1280,157232310468625),(1281,360326455244308494),(1282,360326455244308497),(1284,133605831123122),(1285,13356465095208189386826),(1286,360328654267564049),(1287,333304857480085518),(1288,1292583126337929242),(1289,2974031),(1290,1012721393541574235948188811274),(1291,1878069771875614780),(1292,133606837780693),(1293,106114684526737),(1294,3579082725450198679584),(1295,1558314197728321565),(1296,124258102993075),(1297,508947441970790417),(1298,37782879876034095776743438),(1299,819746951604134034),(1300,139104597016753),(1301,1657386792259166225),(1302,1657452763561074736),(1303,1441249191900184608),(1304,134156726722611),(1305,157784281153568),(1306,12765561280206010277917),(1307,238048629981216),(1308,1445717609303212064),(1309,124256626532487),(1310,846779546028163211),(1311,3394610782210772647958),(1312,132505111232621),(1313,1558304301117038674),(1314,106397794988025603334340622),(1315,1139544860908806301),(1316,16309379274),(1317,1099011914574028978),(1318,309514329630138468605683433504),(1319,7158129430352400441490),(1320,277331515939669829996165791810),(1322,1878069771875745852),(1323,132504104689824),(1324,13577366650333239771216),(1325,133606435012778),(1326,132506923630768),(1327,4169432579004432777248),(1328,1558314196654506013),(1329,66498742345056558871937164),(1331,139103993299101),(1332,1558304301117038618),(1333,309519165923712737481087778833),(1334,62871706699349633019265160),(1335,15089733922307694616582),(1336,1139532215182966941),(1337,1441220604597805088),(1338,117269494144196338226946082),(1339,14942272563556993163270),(1340,1013431425616593053),(1341,1441187618846318624),(1342,1441205211435073561),(1343,14020088509751939129436),(1344,1085473625686147217),(1345,15168364745),(1346,175933739245600),(1347,132506990485703),(1348,132506990485680),(1349,124259243843719),(1350,1085495067505336465),(1352,1715924790516842528),(1353,37783211944482009621430304),(1354,183632065593358),(1356,15168250022),(1357,238046415110166),(1358,1139516821147566234),(1359,122105197422654854925770786),(1360,8966180598542350631106),(1361,3579082725447983906838),(1362,1139543212648243401),(1363,846779545692643467),(1364,819734303528853558),(1365,1139531114798727325),(1366,15167463495),(1367,100067437764751),(1368,15772180667),(1369,129205234262170),(1370,1292591923034980366),(1371,1135040162575352009),(1372,995415927595483293),(1373,129758144315579),(1374,194068164870176),(1375,4169450593403546238990),(1376,127558516916398),(1377,8929061901822569136274),(1378,29319808829438021958082586),(1380,119311441690818),(1381,1044959372928270530),(1382,13288415331),(1383,1135040162575392984),(1384,1135040163179372760),(1385,1135040163179331785),(1386,792729752825897095),(1387,1085463728873414798),(1388,1058449279075868826),(1389,29319845736440270015774779),(1390,8892380107049778143374),(1391,1441220604597854240),(1392,11806479192865622065184),(1393,139103993299131),(1394,8929070911221921112234),(1395,1089974476467519658),(1396,1135040161501552841),(1398,132502896590990),(1399,842273746773524627),(1400,16174678097),(1401,11745411214),(1402,1085463728604979342),(1403,1630361895557619754),(1404,1589821252104241226),(1405,29319845736440270149992480),(1406,1058470171877130378),(1407,106113610784913),(1408,62871485144761566481203340),(1409,8117414157133615882380),(1410,70427603630808318149271692),(1411,16980345009),(1412,103366643761299),(1413,1288079523354746894),(1414,1414234190802927642),(1415,1008921229120831632),(1416,8966135548799832473746),(1417,132506721845419),(1418,1017922379652120710),(1419,15772434634),(1420,76473561110659443088392348),(1421,6862837375892594237487),(1423,106114617442446),(1424,15167774855),(1425,96718677547955175890878481),(1426,16175087782),(1427,8966135553199758000274),(1428,8707845098571758911578),(1429,1139544311555645623),(1431,508945242947534865),(1432,56220363783318729667117082),(1433,1657386792259026961),(1434,1008885488952279121),(1435,4169401058205691543566),(1436,4169256920474808664078),(1437,4462669911485913097198725470716042),(1438,8264843975289668640829),(1439,968374537145409671),(1440,123159664394295),(1441,12987070831177165439005),(1442,2398324453952173842446),(1443,119861130215514),(1444,1504264404458881038),(1445,1058470169796755610),(1446,19949416053143155257720838),(1447,8929021365024385925136),(1448,190770636734478),(1449,7158183480145401471146),(1450,873801694353686703),(1451,8892204438074390962322),(1452,824256600088977543),(1453,981890279064297536),(1454,534850549165912247018506551430),(1455,124259176595590),(1456,133606434980006),(1457,1139543759182545066),(1458,995415378779332754),(1459,102816082509966),(1461,1630427866926506026),(1462,1585329197751664672),(1463,123159598211216),(1464,8892375602350840627376),(1465,8264979100320718872634),(1466,1139543212648366256),(1467,1504261105521393734),(1468,1504261105521393678),(1469,1053939631328673808),(1470,73146875099735434166681735),(1471,139104530301116),(1472,15167963241),(1473,8670987648018593210506),(1474,1135028616763613340),(1475,123709286932626),(1476,65289410570967669760229521),(1477,226503757791264),(1478,166580374077472),(1479,16175169712),(1480,16175169725),(1482,124825538748690652589318155),(1483,13355929156955920621615),(1484,124258304319667),(1485,794833976715789493584905240608),(1486,981896331680506002),(1487,131955691233424),(1488,1135035757280059467),(1489,8929233021562488823895),(1490,96768768655499),(1491,103916131188911),(1492,157233317150742),(1493,157233317150746),(1494,4612208486566060097565),(1495,9335119983613550919734),(1496,1067476271016509584),(1498,1134986279256858705),(1499,702640713217220636),(1500,130303940485286),(1501,13356005721448725102634),(1502,119860794843274),(1503,2398346971951317434382),(1504,7158129430351393734795),(1505,1504313883556061198),(1506,106114684551309),(1508,134700376170642),(1509,123159664549984),(1510,981870491076845706),(1511,128103306305670),(1512,846779546229465235),(1513,139104395952316),(1514,130304745889970),(1515,1089950282312196177),(1516,8043694750228364476572),(1517,123615100178949695544115210),(1518,102815746990234),(1519,788223404419457159),(1520,1094478076094898346),(1521,102816283967549),(1522,76472860120873839417770122),(1523,127557778587783),(1524,1932106369059192864),(1525,102816284008587),(1526,103915594236043),(1527,129207784317098),(1528,96768768655375),(1529,66195846802871445708161179),(1530,1288077326948761614),(1531,103366643802259),(1532,119857236893723),(1533,10552519480646496944142),(1534,132506319241390),(1535,1008926170479853643),(1536,1139544861982597307),(1537,96768768655403),(1539,16980517057),(1540,117659959230487),(1541,1008927826593251472),(1542,133055538184282),(1543,123157517066336),(1544,837755298705260571),(1545,963872585039691799),(1546,100953939833753197487767566),(1547,123154966257689),(1548,27505239328232134907527182),(1549,32342123247851515010088977),(1550,4169401060402902859798),(1551,183623408468015),(1553,11806425149670160719904),(1554,175926223011865),(1555,968380582781444234),(1556,292759816449998865),(1558,16242098231),(1559,1062952877964779659),(1560,869298093920878737),(1562,1099011913835569335),(1563,106115489857681),(1564,15906300079),(1565,1950111969327939609),(1566,122408351372412926619615298),(1567,123617277192009961460531234),(1569,123315045737123898500644930),(1570,1058470171944239243),(1571,4237311747848049698407693203666397393345642562),(1572,1044959372726902978),(1573,8215316761691995404733564278341698),(1575,626454483561325360477209231392),(1576,64684431138816591129526358),(1579,227051298832398),(1580,20771215915288153484462596383238602758),(1581,1837515931799576582),(1582,212947450041573385342862573574),(1583,7895909093815544946774),(1584,824255500577259655),(1585,6604497381672117297194),(1587,8966203114891488280751),(1589,390664928725106378055877600119264175718426),(1590,1094507215703384258),(1591,1013427569674379291),(1592,139104530170044),(1593,673463561068343382183501725703),(1596,8966203093997478682769),(1597,8966108529401225248854),(1600,139104396075184),(1601,1414163272303001629),(1604,8892344070005885255856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088313,get4 s2088313 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088313 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc176c575171d 0x27c5e141f79016 0x664058850c8b43 0x1d0c04f83e7135e) (w 0x11c40387e5058e 0x1dec33e889d1086 0xbc413583210cee 0x20140ea87c1101e)) (q (w 0x1c8a058c7d503ee 0x98c14388750122 0xc7c33b81f510aa 0x202c3e0880f05e2) (w 0x202417981d51012 0x203c40287c10162 0x1f540d987d503aa 0x13ac16b40b1900a))) (q (q (w 0x7d60ad887103ab 0x261a0fbca890885 0x19f444e850b0972 0x17cc3b082ef063e) (w 0x166454485d507b2 0x1f9c13d857f0b2e 0x1f54402880b0f82 0xf9c5cd44eb8162)) (q (w 0x98c11a86418646 0x11c10d81fd04b2 0x16f42c74651900a 0x19ec1f885291242) (w 0x8d4191872316fe 0x11c13182790472 0x19ae294856e8b7b 0x9645dc822f16fe)))) (q (q (q (w 0x11c0fe85bd04be 0x20143c984eb0ca2 0x2872275c0b10faa 0x98c11a85f10972) (w 0x15c44458b7507b2 0x167c2e845bd8a92 0x36429e86010a52 0xb5c16981f30042)) (q (w 0x21543338b95048e 0x83c19089430cee 0x19462bf8b8e8043 0x1dec3f2802104c6) (w 0x11c2a482b10f82 0x2a1c4e446719012 0xa4c294853b0afe 0x19c417582ef0ec2))) (q (q (w 0x1f043f385490b7a 0x168449345bd900a 0xbac190867711e6 0x16f4405826b100a) (w 0x168605884eb0faa 0x1684320c26b0c81 0x2c42de880b100a 0x822d0c4eb0faa)) (q (w 0xc8433d8921145a 0x1dec3f282eb0043 0x202413580470562 0x9ac01046718f82) (w 0x7cc5c682468043 0x16f4405826b0a7a 0x15342ea85f28d53 0x1bba2f9c7e70d52))))) (q (q (q (q (w 0x1b562c586a9909a 0x91c0f9853d0a86 0x14a42f98567171a 0x8417787610526) (w 0x1684404820f0ce2 0x13ac2de880b04d6 0xac43e0877b0fca 0x2c43ea8805008e)) (q (w 0x863ea88050366 0x1f0427c81f51005 0x2a542b141f5808e 0x210c33381f4848f) (w 0xbc40108adf0cee 0x7d63ea87c1101e 0x2e2149c09f10e1 0x1c8c52880950092))) (q (q (w 0xf641ff82630bc2 0x27fc2cb88dd0c2a 0x130c26286790cf6 0x192c18f87430aea) (w 0x103c2ed85bb058e 0x161c27c85491006 0x843f388070fca 0x1f543e0880f05e2)) (q (w 0x7d43c98551008e 0x210c6378baa8093 0x202c1358ae10cee 0x843ea87c10092) (w 0x1260fa8793101e 0x210c33381d50331 0x2b7a0eac0470f82 0x1f0417881d50cee)))) (q (q (q (w 0x83c04f897c83eb 0x8463781f50f26 0x1f543e0880f05e2 0x2522024c0491012) (w 0x75449d41f5872e 0x1f040108c6f0faa 0x13a461c85f083ab 0x75417582ef0ec2)) (q (w 0x1243ea80470f82 0x144444b41d58042 0x27fa262c5eb117e 0x1f9c26285c707f2) (w 0x13ae434880a898b 0x210c33b87d5098a 0x84637809f0332 0x7543c980490f82))) (q (q (w 0x13142bf84ea898b 0x27c0cc88430cee 0x1f0463781d50f26 0x8602480210faa) (w 0x83c43a866905ad 0x75616380468093 0x1f5401081ab0e86 0x131624a85208043)) (q (w 0x82275c1a50ec1 0x197c14b45a195fe 0x16f642d850c852f 0x2a9a2f0c21717b9) (w 0xd6c29f45f38446 0x19a6118818e8cbf 0x572338c0a11199 0x9322fdc5fb0c46)))))) (q (q (q (q (q (w 0xb9a311c19b10da 0x216e11e87938466 0x42c1d9805b118d 0xece422819880b7) (w 0x7cc122825f0089 0xa5a122c263011e 0xb9a06cc1e501b2 0x116c42c42978cd2)) (q (w 0x28fa334c9ab0a12 0x19a6334844d08aa 0x18dc4798bf507a9 0x241a42cc6c50d72) (w 0x2164286845508a2 0x1c64554809310b3 0x21be0cf886d8b9e 0x224a444c2c7038a))) (q (q (w 0x149c1de488b8122 0x231e2bd85629157 0x23b62e785cb0f6d 0x229c0cb844f14c1) (w 0x27444c486771086 0x113e2e787570f5a 0x6640bd805b0a15 0x210c314889d032e)) (q (w 0x11bc33b86790cfa 0x27444c4801708e2 0x1d5c46684d105fa 0x173c3d887730f4e) (w 0x514227816b02d2 0x113e5c7883480b7 0x11202dc05b11ad 0x241e047809f16ce)))) (q (q (q (w 0x17ee04c809d0bf5 0x26ba4a4c22517bd 0x13442f487b5139e 0x107a4a5c75705fa) (w 0x252a2d7c5af0b62 0x2226444819f0b9e 0x235a4a8c23d1721 0x172c3b648899112)) (q (w 0x25ee2e5883692ab 0x22224bec28707d9 0x87c4634889858e 0xb1c44488c8918f) (w 0x222e134888a9113 0x2b5a444c88911d5 0xb1c44448c9817e 0x21be0e8886e9113))) (q (q (w 0x1cb24bfc5490f69 0x25d24c9c3e907ce 0xb0c43749758296 0x222416188eb1112) (w 0x210c22a819a90df 0x26244e889070cee 0x22262e787a50eae 0x1ce24e3c5cf0f69)) (q (w 0x9e412e49cf8b9e 0xb2a503c21713f7 0x7cc32f4a2d90de 0x2996542898c94a7) (w 0x14341ec83e71066 0x2a1e14d86770d72 0x210c547c1071751 0x23a40cf8045150e))))) (q (q (q (q (w 0x2a1e14d85cb0896 0x2a1c27f81670bc1 0xa6c2e58ba30e9e 0x76c225886f145a) (w 0x31c41514a2d90de 0x2a1e186815f02fa 0x151254ac2330be1 0x15fc2cc4a978b82)) (q (w 0x2aa618588e2954f 0x25d2563c30b17a9 0xc3454a49758982 0x774555caab09be) (w 0x261c25682e695d7 0x170458ec30b0466 0x2b961198ae4965b 0xcd458a4b678616))) (q (q (w 0x2cb45b34b69801a 0x2cb622584ff10de 0x23b45b3c30b16fd 0x21ba596c86f165a) (w 0xb925bacb2d158e 0x278a5c6c5f1095a 0x23b4525c5c11496 0x112c27f8b2d16ea)) (q (w 0xc2c559486f90de 0x1e4e18587929567 0x142a596c0950e5d 0x2544a148e591ca) (w 0x7dc1804b7584d2 0xb9c1c5822d0b8e 0x2f4a0fbc30b0f26 0x7dc25687938616)))) (q (q (q (w 0x26b613589ac9723 0x21ba5c9c3a30ac5 0x1b044d7486f858e 0x26ea5d9c9ad172b) (w 0x24da360c9af0d82 0x16b42b2493787ce 0xb8c5848bd90546 0x1cc425f87249787)) (q (w 0x2f5622380fc978f 0x2f7e13583ed1015 0x142c36286370331 0x3016022809f1326) (w 0x34346842b0601 0xf641f083db187e 0x1c5439487310d86 0x142c13182650e3e))) (q (q (w 0x1ae4191892d063e 0x228449643018cee 0xc02361c3e90857 0xfa4331430198ae) (w 0x3014180871d0332 0x27c0a2816302be 0x20f44724301808a 0x1662472c0451326)) (q (w 0x63c4728a891816 0xb9c106822d0462 0x27c184830110b6 0x1f6c1a54301808a) (w 0xf4c49686ab075e 0x10c434e867708f2 0x18cc421832d06da 0xfa40cc8a050dd6))))))) (q (q (q (q (q (q (w 0x2a240a282969513 0xc2418084b9178e 0x63a544c045013e 0xb9c18082310972) (w 0xc061848a8902ce 0x19dc42a82b70495 0x9a44968c291513 0xc043ec87af0e4e)) (q (w 0x21bc0cf8125013e 0xc060ee8137008a 0xf64405885b06c5 0x66428589af028a) (w 0x19dc33e8843113a 0x1d84268809f1312 0x20d21b1c7d5101e 0x5b2602c76b05fa))) (q (q (w 0x2c240638c0b80e6 0x30142cc8233047e 0x142c175826307b2 0x1ae418f88690646) (w 0x30860a28c570cee 0x10b41c983e1188d 0x269c28589af0a12 0x1ae42e6895d14c2)) (q (w 0x18bc42188f911ba 0x1f5c3ad87a50332 0x30843ed87d10fc6 0x169a610c145013e) (w 0xc8c2858c0504c6 0x19dc35c831f10d2 0x1dac0a588169857 0x26bc44f88689867)))) (q (q (q (w 0x216c1438b8e913f 0x310461981989883 0x241c6158843113e 0xd8c27e8c2110b6) (w 0x1f7a483c19f008a 0x210c35c8c41135e 0x1f5c04f875b1616 0x13f44928c21120e)) (q (w 0x241e022819f06c6 0x246404f83b31311 0x20943ec876509fa 0xc040e28907100a) (w 0x114437819f027a 0xc0633f892c827b 0x13241d9c36d0565 0xf54285850d075e))) (q (q (w 0xc0435086c507a6 0x241e407872307d2 0x1b1417386370f2d 0x264c472850b041a) (w 0x4f457584fe91cb 0x30862e089da95d7 0x1b0c615c5cd0e5e 0x313618086c4988f)) (q (w 0x2392629c6c30e31 0x27c6298045188e 0x5140fb4c47808a 0x142c36286370332) (w 0x1c743e988e507d2 0x7de022809f188e 0x1aac1a585cd1051 0xebc218836d08f2))))) (q (q (q (q (w 0xf4c1ea850d065e 0xfa418086a10d8a 0xc3454a82e68697 0x11e45438ac688f3) (w 0xc340fb84b90be2 0x67c575848903ba 0x26b45d741f7827a 0x159c35086ef182a)) (q (w 0x1734610882288f3 0x159c55d881e8d57 0xf4c2c6839117fe 0x1bbc3558821166a) (w 0x9a404a83010d42 0x1140cf84890e4e 0x201427e87af0fb2 0x7de09e886f03ee))) (q (q (w 0x2e42316c62d0ced 0xd6c3ce46ab8fce 0x92c1ea858f03e6 0x19ec42a88f31242) (w 0x190417583210cee 0x1aac40583e704d6 0x1aae3ea84ff013e 0x15e410f8bc30bd9)) (q (w 0x66426083ee91cb 0x30cc40b882d013e 0xfdc2784a878ed6 0x15fc14385c70b32) (w 0x2c2a54ac7930716 0x1f7426083ef87de 0x19043ad809f0fae 0x13f44728a95150e)))) (q (q (q (w 0x2aee2e687e091cb 0x67c355830b11c9 0x21a441048e5838a 0x6644218677152a) (w 0x27c18584fd1232 0x67c47288050fb2 0x18b419148e5838a 0x133c265868c8c5b)) (q (w 0x159c2a98b28952b 0x26b44d78391093a 0x248444e81991692 0x19f4106884311e6) (w 0xc844a186770cf6 0x7da575c09f04d6 0x21bc022813d11ca 0x7de25c850a827b))) (q (q (w 0x2c2a09ec2c70279 0x444445486f8c6e 0x1ebc39387c505e2 0x56c33448e5904a) (w 0x8443688e48cd3 0x2ca62e787a291cb 0x67c5d7c86d11d5 0x1ee25e1c13d0042)) (q (w 0x20ba4a5c5cf1296 0x30863fa882d18f2 0x30840578c811065 0x9ac16b85cb041e) (w 0x22b433b832104c6 0x5240cc862f1086 0x173c3ab809f05de 0x1140cf894b1652)))))) (q (q (q (q (q (w 0x845e188eb038a 0xc8a4a5c8cb027a 0x2ec45c74bc38cfa 0x2f4e18a8bd29763) (w 0x1f3a4a5c2c71295 0x12e425f834b06ba 0x30863e181250d86 0x3084623c2c70f45)) (q (w 0x67c38d84fd0896 0x26a610c1dd013e 0x206c178888b056e 0x19dc496409b8f5a) (w 0x26c14988431117 0x12e41ae834a8137 0x11e4123434b8d86 0x18dc3d9820d0d3a))) (q (q (w 0xa4c60d8c190c66 0xfa404d834b0f5a 0x31aa04dc12504d2 0x21d4395424785e2) (w 0x1cc461580af107a 0x19542e6872f048e 0x1c7c0ad82930c66 0x112c04d87190e4a)) (q (w 0xb1c244809f09fa 0xbc4031409b808a 0xe5c395434b915a 0x67c04d8c2086bb) (w 0x252c0ee813d008a 0x30662e6882288f3 0x308640f87af015e 0x19dc59182c7104a)))) (q (q (q (w 0xa4c13488431836 0x11e43e288110e4e 0x13f409e8045033e 0x19dc53244799296) (w 0x210c35c850b07b2 0x1ae44d787cb1616 0x27c5b98b0b1086 0x1d8a532c7c30eb2)) (q (w 0x2fec42186770dfe 0x2a1a591c4fd013e 0x170405789db10d2 0x17343b682470ede) (w 0x210c33b875d0eae 0x91e42186770dfe 0x1224591815b058e 0x13f4022809f17f6))) (q (q (w 0x4f4022819f14ca 0x11e40e2894b09fa 0xa4c1778a3294cb 0x29943e288110eca) (w 0x1140cf8479038a 0x11e64a584fd027a 0x142c1b684bb0565 0x28143e887db0dd6)) (q (w 0xfa41e9839307d2 0x112c0cf81250e3a 0x299627e87d70fb2 0x14241f0842d0565) (w 0x13043e887db0a16 0x130436f89ef0726 0x1ae453281c50eb6 0x18cc42188f90d3a))))) (q (q (q (q (w 0x1f5c438815b0c5e 0x11e43ec87bb013e 0x1144a5844b09fa 0x4f6092819f027a) (w 0x1d5c5e186351615 0xec452844798366 0x2b9456343b18bbe 0xcec19a853a8dbf)) (q (w 0x2bc10f8ae69297 0x31c436f85f094a3 0x299610e82e68dbf 0x632543c16318a1) (w 0x2c0b64ae58112 0x21a46024b238012 0x87c2b04bc3863e 0x6cc4364c1b90b6))) (q (q (w 0xf541d9885690db 0x1f9440389068767 0x61a483c09f0366 0x30ae18482e70462) (w 0x494022886d120d 0x29961848a64920f 0x241e27f8aab120d 0x3d4555c5cf1199)) (q (w 0x2aaa628cc2b14ca 0x314e00680110026 0x8b413583ed138d 0x30ac173862d01ee) (w 0x27c00681b30612 0x8b45ef43ed98a2 0x30ac173862d01ee 0x6cc1f687e70612)))) (q (q (q (w 0x241c0b38045013e 0xfb616384ff027a 0x1b1426784cb0765 0xfa418086c30d42) (w 0x1f9440387230ec2 0x27c0d9812510da 0x23b21d9c3ed008a 0x13443b644cb9122)) (q (w 0xbac36f805a899f 0x6644218677063e 0x16e0d98145095a 0x1ee2256c1b31111) (w 0x19dc42187990616 0x1b0e0d982eb063e 0x173c42c8af10f69 0x1b0c316826304d6))) (q (q (w 0x27c0d9805b095a 0x16e1f684ff008a 0xecc02d86ab06c5 0xb1c1f680450366) (w 0x24005817280b7 0xece175824086c7 0x2e221f6c28714b9 0x2c0c2768a71092e)) (q (w 0x12b6044831501ea 0x2162355c31515c9 0xc8c13180cd07b2 0x27c0d98015009e) (w 0x3455546c38112 0x173c322885890db 0x19dc09e86c28c8b 0x27c0a281991086)))))))) (q (q (q (q (q (q (q (w 0x23940b2816110da 0x16c01084ff0366 0x114c0cd46c3808a 0x23cc44e83d510ae) (w 0x19dc33e83d91086 0x8d409c831f019a 0x6cc0c6818905d6 0x6cc32241398112)) (q (w 0x27c09c84d912fa 0x2da209cc04509fe 0x1b0c09c44538676 0x1140d9813d11ca) (w 0x4e602d802108a6 0x132a229c1b3175d 0x1aac0b084b30542 0x13fc09c84df08a6))) (q (q (w 0x4e602d8021027a 0x114e1e68b031739 0x2762265c0f70311 0x4e226cc31509da) (w 0x28cc0cc4139858e 0x173c3ab82ef0292 0x6cc022809f1652 0xb1c09c805b0042)) (q (w 0x4e625f866880b7 0xc8c322ca891229 0x1b0e04f81b30d57 0x27c0d982eb0c59) (w 0x22262f487b490db 0x1eb425f886d15d6 0x21b602281b30d86 0x1ee423c830d0c59)))) (q (q (q (w 0x13f40d986c30f5a 0x11427e886d013e 0x24d419d8c7888f3 0x23962e6881910db) (w 0x1eb440b88ed8e4a 0x15b2483c05b09fa 0x1a34156842d1486 0x142428583db07c2)) (q (w 0x210c47c88dd0d72 0x4222b6c4bf0c5e 0x15b40cd819902b2 0x1e0c3fb8c3f14ea) (w 0x9ac04f81b3104e 0x142a084c2fb04ca 0x210c35c856d95e2 0x195c44e856c938f))) (q (q (w 0x514173820d049a 0x271c0cd8199056e 0x98c0d985cd0212 0x426175809f097e) (w 0x15b63da84bf138d 0xf5c1cb821f0f65 0x83412686570d3e 0x29dc1738025004e)) (q (w 0x15b40cd8199028a 0x1ec43b987a7153e 0x6cc17582fb0212 0x42604f826b04c6) (w 0x1a417383091865 0x19dc42a824d041a 0x66415b8145063e 0x27c0d98a330336))))) (q (q (q (q (w 0x424444826b04c6 0x9ac27e81b3097e 0x42642d859880d3 0x15b618583090edd) (w 0x12e41cb89e910b5 0x29446388b7f105a 0x23f2444c8351066 0x15d45d048fd8dbe)) (q (w 0x165c1ec86df07a6 0x271a47ec8fd0b36 0x173444488fd0972 0x18cc34e862f11f2) (w 0x23f42f38b8e93d3 0x27a43dc87b50716 0x7da4f4c6330d3a 0x222408488fd07b2))) (q (q (w 0x195c47c869f113a 0x173415b824d0ca6 0x426173820d008a 0x170415180130959) (w 0x1ed438c87570716 0x51417281090f72 0x66c0cc8b0b01fe 0x426022809f13d2)) (q (w 0x19dc4218b0b0ad9 0x1a408482eb063e 0x98c04f81b3120e 0x16c23c826904d6) (w 0x1a61638045027a 0x98c13588e5102d 0xbbc3b1809b0d86 0x13f43e181b3008a)))) (q (q (q (w 0x98c13488ec8213 0x42457588170d86 0x1eb427e81b3008a 0x1c4a084c2c709fa) (w 0x6cc38d809b05de 0x1f3443687ca83ef 0x20d443688368547 0x9a40fb82a305e2)) (q (w 0x1b0c2e6826304d6 0x26443d14479808a 0x2bc416447988f2 0x12e42b389c703ea) (w 0x18bc4a68c7116fe 0x12b43288832895b 0x9a40fb82a30526 0x1b0c2e6826304d6))) (q (q (w 0x11e417581b3008a 0x24d41f6852883ef 0x1ed41c585c112fe 0xa4c123809b0c82) (w 0x11e40fb87a302b6 0x42427e81b30912 0xbac022805b00d2 0x7de151871a8137)) (q (w 0x7dc123ca330525 0x1b0c2e6826304d2 0x1e8a0fbc1b3008a 0x2bac0fb4247848e) (w 0x91c0d9804509fa 0x1a408481b30136 0x2dfa02dc04500b6 0x16a034c579062a)))))) (q (q (q (q (q (w 0xcbc507405b858e 0xb1c3d7409b865a 0x16c0fbc5cf0213 0x216a123c05b100a) (w 0x57c45c42a3828a 0x31e4393438b82c6 0x98c13582691042 0xadc5df44798fde)) (q (w 0x27c316891505d6 0x51415b819c895b 0x233c31b82e70496 0x162c46d86ef041a) (w 0x309c1b2846a8adb 0x16ac17288e30716 0x1fbc2ed8ac10b5a 0x87c477438b8912))) (q (q (w 0x15b42b38569103e 0xe2c2a185491042 0x17344118045013e 0x6943b283090f5e) (w 0x1ebc0228247095a 0x208a1c5c05b104a 0xe2c23cc5cd08f2 0xe2e02d87af008a)) (q (w 0x176c2b6c54d14e1 0x17043b2830b0dbe 0x12b441181a50912 0x1ebc3e287ef0b9a) (w 0x91c3d7838b08f2 0xb1c02d87c5008a 0x12b61d385628717 0x13f426c821f0af2)))) (q (q (q (w 0xee4229818c8c5b 0x15ec04684151542 0x1fbc376885106b2 0x192a229c52709fa) (w 0x1d9449285bb034a 0x208c2938453083e 0xb3409e87af0b9a 0x20941788049103e)) (q (w 0x20441c5815b013e 0x16c022824709fa 0xd6411783bc827b 0x208c376852710a2) (w 0xb1c3d7813d0b9a 0x27c3f78049103e 0x13f4408815b008a 0x16c41282f1048e))) (q (q (w 0x11e4084413d8716 0x16c022813d08a7 0x159c5ff86d6827b 0x30640578b7f103e) (w 0x11e63d784fd013e 0x11e417580491841 0x13f4408815b013e 0x91c1c58045058e)) (q (w 0x112024c13d00b6 0x12602d804908a6 0x19d202dc8d7101d 0x1654251413d8402) (w 0x25543b04247894a 0x209c3fb88bc8717 0x12fc40a44538f06 0x8ec0c444799062))))) (q (q (q (q (w 0x165611785608af7 0x3462d980d10b69 0x159c17185ad0bd9 0x14a42ad8555041a) (w 0x8f42b046418a46 0x190618586408d87 0xfa42cc82870e39 0xc2c06846df87b2)) (q (w 0x159c3f085c116fe 0x23cc37289bb0b9a 0x1c5c3ef85431692 0x156a376c7a5126a) (w 0x1a6c4a6864112be 0x17044ed87df1692 0x122437685230a52 0x1f6424d839709fe))) (q (q (w 0x1243c6809f0fba 0x1f5c27e88ca8c83 0x190602486410ddb 0x1f7c06d86991691) (w 0xe5c38b89350a86 0x1bb43c6809f0fb2 0x216c4ff486d8092 0x1f7c1ec81450f76)) (q (w 0x2d241e989a713de 0x12fc1cb869f0d66 0x16b45f185e29113 0x83c4ed87bb0b76) (w 0x262c2ad87df041a 0x122444486db0e16 0x13fc25f83970a46 0x222604f87d90936)))) (q (q (q (w 0x22f61c884b9096d 0x21b429488890dd9 0x1e343ee86410fc6 0x1bdc4f746418092) (w 0x10543dd83911692 0x18341de8567043e 0x1f8c2dd8359097e 0x1f84057841f10a2)) (q (w 0x2a0c3d287d30b9a 0x24d42a187df07ce 0x1f6424d84ff0e2e 0x1243c6809f0c82) (w 0x2aea306c0490dda 0x19043d2860d0a4e 0x69c3ad40498092 0x190610789e48c1b))) (q (q (w 0x122376c4c10eb5 0x15f44ff4049858e 0x1f7c2bf86de8afb 0x13044ae46f787ce) (w 0x83c36c89ee8e2f 0x21b611e85968db3 0x22da444c8b30bbd 0xb2402448d782c6)) (q (w 0x236e0a481988093 0x1c5c0d3886f0d69 0xe5c0a58a2290df 0x13043318b0a91cb) (w 0x69c0d887128cc7 0x23f65638b8c91db 0x241e3e5820f1059 0x1f2a49ac6ef12b1))))))) (q (q (q (q (q (q (w 0x83458649559636 0x26460d1876492bf 0x1f7a4d3c303186d 0x1cf24e3c74d0382) (w 0x1c424f2c1b3035a 0x27a60d881ad0506 0x290e0d681a70e65 0x294654783e71335)) (q (w 0x4a631b86170251 0xe5c3dd8ab30fb9 0x51427e87d710e2 0x2a3c0cc83d30faa) (w 0x1b1435c863711e6 0x2aae54187369513 0x1a0c53387d50a52 0x142c28684b908e6))) (q (q (w 0x1cf426c86f71512 0x90c02489e50fa6 0x13f43ea4abb8a02 0xb1404f8aba95d7) (w 0x1f5c2398aea9577 0x1bdc3318a890a1a 0x90c02489e50e7a 0x27c55d875b0a02)) (q (w 0x1e742c746f7858a 0x13f462f880e8f3b 0x1cca544c501124a 0x13443b54abb951e) (w 0x11cc4074aeb906a 0x25cc1494b0d8ea2 0x27c5854b1b897e 0x6c40d687109653)))) (q (q (q (w 0x1d340da876a96d3 0xf6411c898c971b 0x29443ef88590dbe 0x1cf427e80b1013e) (w 0x1404121804913ca 0x2c458d87d68163 0x1244f287bb0fc6 0x1c72058c5010486)) (q (w 0xf641f487df0dea 0x29a428589af0fba 0x18bc42188f90d72 0x1f5c0ad84bf0526) (w 0x2c423987d509fa 0x27943f187bb0e7a 0xb1428082430092 0x25cc54740b18dee))) (q (q (w 0x1cf427e87d508e6 0x1404121804913ca 0x28b4118818c90b3 0x59c3ea82e505ce) (w 0x1f5c3ad84fd0612 0x140425c84bf09a2 0x5144bb49738fc6 0x93410281e0945b)) (q (w 0xb9c323820d0492 0x5140ac85f90612 0x66406a81030eb6 0x233c31b819b1616) (w 0x1ddc15885090d8a 0x27944b987d70fa2 0x90c28080490e7a 0x29a22fcc6f7058a))))) (q (q (q (q (w 0x2c6e0cc8a518d5e 0x216c3ee8baf828a 0x1f7c38e86df0dea 0x142c4d783d907d2) (w 0x1a341ed83d28dbf 0x40c0ac8601123a 0x23cc0cd819901aa 0x1b7c36286b90c6e)) (q (w 0x27c2fc847508ee 0x27944b988590fae 0x140412180490e7a 0xb143ed87d10eee) (w 0x3ea058c0b10dee 0x11160c3818d088a 0x16822fcc03312cd 0x56c40d45a18396))) (q (q (w 0x72c57f46df8f9e 0x1bde0ad871a8deb 0x216608f81210ce9 0x1cba48ec3e71065) (w 0x27c59b497387d2 0x27c1f385bc95ff 0x2dce5b987c28b7b 0x1f0a5dfc15b05a9)) (q (w 0x163a5efc7590296 0x922556c3d5155a 0x9b44f64be3813e 0x2684425876293db) (w 0x30861068bdc9833 0x309e5da84d1176d 0x30de3a684731015 0x1f02628c957102d)))) (q (q (q (w 0x22523e0c73b08e6 0x11cc3b048958ad2 0x315e2688c558e66 0x21b6142886d0651) (w 0x30c064838700ad 0x20f6121883c870f 0x82532c16314c9 0x39c5e845a18b42)) (q (w 0x18b6532862c97a3 0x1b4a4f4c9e913c9 0xa7c39046d38a5a 0x317e1aa8c888e43) (w 0x30a21dac52f0769 0x68c4724c29835e 0x7e0d3801e8347 0x2ba2094c1a90251))) (q (q (w 0xd3462f43838706 0x23960d38974869b 0x198a4bac1bb13a1 0xfa41e94663834e) (w 0x1c94260871293a3 0x2b160a88ac495d3 0x207a62fc35b071d 0x41c4d04c658ad2)) (q (w 0x31ae19c85b298d3 0x83c483826d0e55 0x1c940d4874498df 0x31de0d4871298eb) (w 0x31da63cc1a10ed5 0x20224d1c9a30342 0xa6400a4c7794d2 0x8945588b5298fb)))))) (q (q (q (q (q (w 0x1d34634876a9563 0x23b44c8872698ff 0x202c63f87ca91db 0x31fe25f85089323) (w 0x1d32469c30f11a5 0x6843b24c7998f2 0x321e0498730990b 0x229c16a8a311469)) (q (w 0xbdc6414a358cce 0x21665d288589913 0xa54323800303c1 0x2e5a001c1e50c72) (w 0x814001852b0a5e 0x190416b824d054e 0x253432a820f10ea 0x56c3178633115a))) (q (q (w 0x78614686408007 0x13044d788a914d1 0xc14941e582a2 0x8c41c34205813e) (w 0x6fc38e429584ba 0x1eec0e0873a837f 0x14ae5f4867c854f 0x54e25f8a9102a5)) (q (w 0x3be16080ef1585 0x87431cc30b05cd 0x1d6c0af88d68c8f 0xbac4a148a9834e) (w 0x235e17482e5041a 0x1cf24a1cc7d05c9 0x89c62241bf837e 0x2e5e20c85b69523)))) (q (q (q (w 0x1832376c6ed0fad 0x1bf43eb460d8366 0x6cc4544be98fba 0x31160d988b69153) (w 0x50a387c29d0e1d 0xeec1d341dd83ba 0x28f651e89429917 0x323607580ed0b71)) (q (w 0x70e0e181c10e21 0x982647c96f09dd 0x88c1744c91842e 0x234613b88d09927) (w 0x2316434826b1189 0x1f0a64ac26b0b15 0x4143a54c9794d6 0x300e1318c029933))) (q (q (w 0x326e39681bd0e99 0x1ed25bac20f16e9 0x2b2a64ec7191456 0x29ac3d14c9f8a92) (w 0x4c5884ca18e32 0x206a651c33b0672 0x2052652c83114d2 0x83c4514c5198a2)) (q (w 0x14643f14ca7872e 0x1f7c3ad87d70fba 0x32a604987128a33 0x1abc655c15b0945) (w 0x2ffc4fe4cad9096 0x27f63d7881f0e8e 0x2da65b48c170e8d 0x207a60bc1050e01))))) (q (q (q (q (w 0x1f72657c7010c56 0x1f5a658c81f0366 0x22cc4ab4cb38366 0x207c5ff82f113de) (w 0x32d63ec88211022 0x156404789710089 0x24c439388710526 0x1ad43588a230c6e)) (q (w 0x2ffc2b489ef02b6 0x25c64108811103e 0x1cf2511c8a714d1 0x1cca65bc75b0342) (w 0xbdc4fc4cb98356 0x32ee1cb89f982a2 0x1f7c4ab856905a1 0x19fc534839715be))) (q (q (w 0x1ae449488a70d8a 0x32f628486bb11ba 0x32fe3eb82f118a1 0x1f72382c8170e0a) (w 0x1b1433f8cbd15be 0xf9c56d4cc18a12 0x32c41cb81b30fbe 0x1c1628087051982)) (q (w 0x205a451c0951145 0xb44534414f829e 0xb4649488a7072e 0x1eb456dc0931105) (w 0x18dc0e582c50e4a 0x6ac3e94cb18d8a 0x24ac4578bfa9983 0x275a457cbf9013e)))) (q (q (q (w 0x2dd439246618cc2 0x1d1c0de87269257 0x286427741c38386 0x13ec4ebc9eb0782) (w 0x149c1e38c8e96eb 0x199c3304c8f9542 0x5c2330c6770cf2 0x27c022417187d2)) (q (w 0x33160b8872a9987 0x323a663c4210541 0xdd43694cc989f6 0x1a8e1f086a286eb) (w 0x229c44e84a10a16 0x10cc56f86770cfa 0x178c2b58397197a 0xf6c35144338bca))) (q (q (w 0x2274250850b085a 0x10cc381870b114e 0xdd2216c397197a 0x256428380db0416) (w 0xb441f386b90dca 0x1f7c3ee87d90ad2 0xb4617882f50eee 0x10b430580d705a9)) (q (w 0x6cc35a862f1096 0x209c0a7815b0696 0xc7a06bc7df0b3e 0x1f740ad81b30cc2) (w 0x36c1ad8acc85eb 0x24a44908b770aaa 0xf9c381870911e6 0xdd61cb89570ad2))))))))) (q (q (q (q (q (q (q (q (w 0xb4465a82f501ae 0x12e422584fb191e 0x39c37d40d796ea 0x15a44448a6885a3) (w 0x255c4598a6885eb 0x18e4568062885b 0xf2458244338c5e 0x14cc2d9456b8782)) (q (w 0x7842da46618bb6 0x1b6435a85230c16 0x7860ad839714d2 0xf9c0d68105195d) (w 0x20b440f874b0f66 0x19020f0c2c903c2 0x1ed435a860b056a 0xe5c17a8a691246))) (q (q (w 0x3072320c09f02b6 0x21c2351c1ad020a 0x264c28586c50c6e 0x97c5b4808f13fa) (w 0x11429a82770dea 0x176c0f082c901a2 0x1caa0f0c2cd058a 0x229c0ad817114d2)) (q (w 0x25c44c9850b0d72 0x207a369c19f0396 0x1243208b69198a 0x1bd446982c5008a) (w 0x7842dd86d302b6 0x12e427d84f3191e 0x16d206bc0d716ea 0x78616285b3198e)))) (q (q (q (w 0x1c2c44e8cb3135d 0x13ec4088c8f197e 0x35c5ba88170972 0xca416489e88c83) (w 0x15a44b289af033e 0x12e4647830f102a 0x20441f384f30c82 0x2dd406b881709f6)) (q (w 0x6cc4ee89ee81af 0xf9c41883970c83 0x12e427d8825191e 0x35c41a87e31036) (w 0x234c02246d396ea 0xf4c4d7809f033e 0x1ac4453869d0d72 0x206c4188ca5072e))) (q (q (w 0x20940ad8c8f07ce 0x20d436984fb09e6 0x12e45ba80d71036 0x1b4e0d28cb881af) (w 0x32d236cc48101ad 0x319441046fb8e0a 0x1c262b481f48e0b 0x205a308c6110d9d)) (q (w 0x1bd45b4488987ce 0x20b2491c9711167 0xe5c4c5414f829e 0x1ed40d68c1692af) (w 0x1caa4b8c74d105a 0x56c3758a690dea 0xf9c28386b9114e 0x248e162892312e2))))) (q (q (q (q (w 0x237419482eb18a1 0x143c35d8cb104c6 0x205c0d683e70a12 0x12e43a28811102a) (w 0x27ac37d84f31246 0x122425c846d1082 0x2042287c0d70a22 0x323c28746fb8526)) (q (w 0x26a2287c0d70a22 0xe5c25c89ef035a 0x1d44236881b1062 0x1b644128c8f0912) (w 0x1d9206bc0d70a1e 0x143e30687d9034a 0x13c2306c1fd15e9 0x2a8429383c70b8a))) (q (q (w 0x1b661a9878a8b8b 0xc721bdc37b10a5 0x153445f431d84d6 0x297a3c5c5c10bb6) (w 0x21063ec8821166a 0x6fe0e181bf0fb1 0x56c1778a351275 0x143c40887d90eca)) (q (w 0x119c16888908387 0x221412c804885a3 0x10ec58c82cb046a 0x34429a853308d6) (w 0x1984235492389f6 0xc7c65587d68cc3 0x1b1435c867f114e 0x8d42b589930a16)))) (q (q (q (w 0x10ec2788b1905d6 0xb1c0ed86610816 0x12e42a481c31246 0xb3416885c10bb6) (w 0x26ea0e1c4fb0a1e 0x70a2b5c8690c0e 0x35c2e085db0ada 0x15b627d85c48387)) (q (w 0x181e655815b1221 0x24460cf8c3116d1 0x11aa49dc1cb1861 0x14cc1ac843b05a2) (w 0xc445bf83c70a9a 0x70c2e085db03c2 0x22fa0e1c0d7059a 0x242402241e188fe))) (q (q (w 0x117e22f85b688ff 0x1ad430582d5051a 0x207c3b2815114d2 0x271a4b8c5c10902) (w 0x141e284850707ce 0x56c5df8a310945 0x1ae445386c50c16 0x26a44ff85069353)) (q (w 0xf1c1e0848908da 0x2c64175897109e2 0x70c24085c10882 0x2c6418884b901ae) (w 0x120406b85c10882 0x30ec36244f18386 0x11b425c87d70a12 0x17042208b1905d6)))))) (q (q (q (q (q (w 0x1d143b181b501ae 0x120427888110912 0x110458c83110386 0x35c2e081c30902) (w 0x70c24280d714e2 0x35c24085c489e3 0x121453884f10386 0x13ba06bc0d70386)) (q (w 0x17041a7835109f6 0x70e19d83390b66 0x1b4c65b40d781ae 0x1dbc4ae8830869f) (w 0xe5c1f588a286a3 0x20f43ee87df0e3a 0x20b46198a24890b 0x141e27d84f289e3))) (q (q (w 0xb9a2e2c5f313ed 0x7fc56a4971842e 0x664528872a9353 0x21e438349c782e2) (w 0x804090896693ef 0x28c60af8014944b 0x28d65f0868900f2 0x110427783c113d5)) (q (w 0x19d21e0c4fb13ae 0x17cc2e284ef82be 0x29461f3882c93af 0x1b944d7831b12b1) (w 0xf9c36d8929113a 0x19451186e48637 0x193c3c8821112b2 0x262c2ac81f90d96)))) (q (q (q (w 0x15a41f382fb0636 0x1f2c3e2839706ea 0x1f243e387cf0f76 0x3242108c2430eea) (w 0xd940ff846b0066 0xc6c18489d68637 0xc2410b82e28637 0x210218dc31b0b62)) (q (w 0x98c43b808f138e 0x90413c814504c2 0x2f9c2a18971042e 0xf2418489d703fe) (w 0x84418d8ac9078e 0xc6e25c859f09f6 0xf261b281ff0a81 0x17162f98a310b89))) (q (q (w 0x84418d83c90612 0xf0406b859f0972 0x13ba108c50709f6 0xe5c528431b82c6) (w 0x2ea2277c3d707aa 0x1a8c3a546cb8c6e 0x20923c8c7b3105a 0x289416547058e0a)) (q (w 0x1e4653487909083 0x15a45d98049054d 0x1eec3e587c5008a 0x28d2153c7c90f9e) (w 0x2cd445149c7944a 0x207c4108727072e 0x27dc0b18a309147 0x12e442082a693af))))) (q (q (q (q (w 0xa9c0248a6513ae 0x2ea2153c4b909f6 0x21063da874d020a 0xa9a4ebc2b71829) (w 0xf0428380d70422 0x26ec6598b948423 0xd940ff853f0a86 0x20542b483090b8a)) (q (w 0x32cc5d942a7902e 0x13ec40882a70f2a 0x1f5c40a88170ad2 0x12e4108881b0f86) (w 0x8461e0850701ae 0xbac49d89f50e35 0x1cea153c39706ea 0xb143d186a30592))) (q (q (w 0x1f2c3e282a7008a 0x234a153c7c90f9e 0x27de182897102fa 0x20e641088391145) (w 0x23cc12689d71751 0x1b1435c88cf0c6e 0x20e2451c09f0a16 0x5f40e582e7041a)) (q (w 0x2da45d74839860a 0xca411686f505ce 0x12e440f809f1072 0x228a41cc2c9060a) (w 0x72c1738993041a 0xc1425c819f02fa 0x27c5b481989147 0x1e4435a86370506)))) (q (q (q (w 0x275e11682e68f23 0x228c1948791028a 0xb2418284b91072 0xc144fb89c7008a) (w 0xa9e27d84b9054e 0x1d143ca86a30f59 0xc1416489f7138e 0xa9c3e188171022)) (q (w 0x35c25c821109f6 0x2d4a108c3c10a0e 0xa9e18f826305d6 0x2f8a108ccc90421) (w 0x7843c543c184d6 0x27c43741e18422 0x1b141758c3a8a0f 0x12242848b190e76))) (q (q (w 0x6ec25c846d0882 0x248a220c7c50eb2 0x1eec22085db05a2 0x2b2448b44418b82) (w 0x1e2e2768a710d47 0x78410885c10882 0x69c4ee444181ae 0x1f0c25c87590e2e)) (q (w 0x301c3e583e70f92 0x17043c580d70422 0x7843e282110882 0x78610880af01ae) (w 0x1f72220c09f1635 0x24523c5c75b07de 0xc8a3c8c09304e6 0x6cc3d742a7854e))))))) (q (q (q (q (q (q (w 0x20e631b86dc8f2b 0x228e3da8b2f0e31 0x2d4a48bc401018d 0xc2c10b8b7f0472) (w 0x78427d82cb0092 0x2c8c09149238422 0x13ec58c843b0cc2 0xb241198a9d1612)) (q (w 0xc1c60083c71592 0x8442e081e11246 0x248e0b1818683c3 0x29c427685c10d45) (w 0x12820f0c21103c2 0x2f82351c39716a2 0x16624e3c68900f2 0x1f2c1408ad70466))) (q (q (w 0x1ae428589af07b2 0x21bc02288a7011e 0x27d438d850712ba 0x23c3514507872e) (w 0x11ac06383e70816 0x2dfc11f82390f96 0x153c1bf838d070a 0x2b242ed831505a2)) (q (w 0x141c3ac84ed14e2 0x1f140d989f50e36 0x12e43e4839709f6 0x1eec3e182110b82) (w 0x1a42b640d781ae 0x271a034c21101ae 0x2cac51286750616 0x35e2e08c350842)))) (q (q (q (w 0x78406b82c500d1 0x17042d940698422 0x1a60e1806881af 0xb0459f811f0029) (w 0xb04146893c8387 0x2fb432141e183fa 0xb4664880448423 0xfe21c6c33b18d5)) (q (w 0x131c4fc45078676 0xdc015838e8adb 0x1f241f787588057 0x212c608438f8f86) (w 0x24c0cd43ef832e 0x8945ec85648c87 0x246048819a8acb 0x52c351c4fd1031))) (q (q (w 0x1d3c08283e71546 0x72c0e888230eda 0x21be0cf8c2d03ae 0x27de2a181f30a7d) (w 0x27c135864510d1 0xadc36586ee8c8b 0x2f5c13686590b1e 0x208a32cc09f0e5e)) (q (w 0x27e61f386cb89f6 0x24f2511c4c10d45 0x52451989a1056a 0x28c63e6876d121e) (w 0x294661688710d45 0x51452885e10f99 0xaca528c0931402 0x142c1b683af0862))))) (q (q (q (q (w 0x1ae41ea83d310ae 0x294431988430d3a 0x208c39789730126 0x1fec41481c9038a) (w 0xb243f081250b9e 0x1ff41534a51833e 0x24944d78832953b 0x13ec27e89511046)) (q (w 0x227410b8b6315ce 0x28c410b8a9d0cfa 0x30b415882c90fc2 0x29460cf8a51153b) (w 0x15d45c782630d55 0x19144198bfd0a52 0xac4528879f013e 0x19160cf82c90fc2))) (q (q (w 0x152528c43d13b5 0xd940a181910112 0x11ac1aa844705d6 0x10f42e4864b159e) (w 0x12242ee85bb0baa 0x2ac43e6443d985a 0xc7c56f882f05d6 0x2594131867f0ad2)) (q (w 0xf9c4d789370d8a 0x276c2ed88330a86 0x206425f8a9d087a 0x30b424484fd0092) (w 0x140432282c90fc2 0xc7c51c8832887b 0x2141bc45c98bd2 0x134425f876d1032)))) (q (q (q (w 0x21449143798972 0xbf4178876d0f9a 0x4cc1bc85c905d6 0x1a5432282c90fc2) (w 0x30b421e811b022e 0x2472042cc2d0d96 0xe441d386411102 0x86c31685630f9a)) (q (w 0x13f402488190db2 0x153429485db0bce 0xb243f083531506 0x21441b84fb1046) (w 0x46e25c8c2d0912 0x124518821716c5 0x13ec15882c90fc2 0x29c46168085106e))) (q (q (w 0x1ff404288370236 0xc541858a308237 0xb243f083798be2 0x10f604288370236) (w 0x10f42e4c5830e6d 0x21441b811b0ffa 0x14a42bc8378887b 0xb243f0843d1506)) (q (w 0x30b404288370236 0x2140d986ca810b 0x21661682c90fc2 0x21408dc3190595) (w 0x11dc34643798562 0x12fc351443d88ea 0x20dc61683e90a16 0x66c42186b90d96)))))) (q (q (q (q (q (w 0x41461680930352 0x30c22f3c0850e9e 0x15d42948bfd1192 0x2a345c7823312a2) (w 0x301c2f3872f0512 0x10022f3c2b10a92 0x258c1ab840189f6 0x100461646418706)) (q (w 0x10061bc87e10bce 0x1145a789a9070d 0x1916397808f013e 0x18fc34b86910219) (w 0x132425f84770d0e 0xf541e989af0a1a 0x248434e86b901b6 0x6b40cd86331086))) (q (q (w 0x72c267886e821b 0x208c0868645099f 0x10041d583f5078a 0xf641c186410a86) (w 0x173c61687fb1052 0x20cc042874f020a 0xde43f0872f0bce 0x26a414a410d906e)) (q (w 0x27c0228b4f0803 0x2ada320c72f011e 0x2145e289a5160a 0x19163f0872f0506) (w 0x19140eb84cf1045 0x179c4198837021a 0x43639783790fc2 0x208c267ca230ed9)))) (q (q (q (w 0x30b40eb81cb10de 0xde43f085e71066 0x26ec2a9883a8c8b 0x246c31182670a8e) (w 0x99c46a804484cf 0x1b84348835f0052 0x11dc345863f0da2 0x26bc28683af08ea)) (q (w 0x1a7435c83d507a6 0x6b431988431242 0x27e432088231106 0x4342ee864509f6) (w 0x173c61687fb1052 0x20cc042874f020a 0x1cbc1bc87e10bce 0x72c267886e821b))) (q (q (w 0x1b1431b88830c82 0x208c0d683e70a1a 0x1cbc086846d0902 0x20cc042874f185a) (w 0x4361bc87e10bce 0x7405ac0810169 0x184c348835f0002 0x11dc1d7868d0c7e)) (q (w 0x14344d7817508ea 0x1fec414882303b2 0x99e1f580ad0e9e 0x26bc51188d30ed9) (w 0x30b427d882304ce 0x210c35c86150b9e 0x18cc34e83d507a6 0x1d3c08281a90336))))) (q (q (q (q (w 0x4341f58093010a 0xde43f085e71066 0x19644fb891a84cf 0xd6c133879f04da) (w 0x66c319869d07aa 0x2b404983eb0352 0x1f842f38833021a 0x2143a7810506f2)) (q (w 0x91406c82b8821b 0x2b7c191819705f6 0x19fc31b8665184a 0x13ec4e440d9820a) (w 0x92c52983d4848b 0x19dc42a826791e6 0x1cbc59681bd0646 0x9ec14383d90f3e))) (q (q (w 0x15d45c789ff04c6 0xb1c3a782450a52 0x1ff41628ad30fc2 0x6f62a4810d0f6e) (w 0x12042078529193d 0x6f62a487fd037a 0x27fa122c3f30af9 0x276c2e383f90afe)) (q (w 0x1ff40de82450926 0x9164228ade837b 0x41c3c842fb90e2 0xebe163874e86f3) (w 0x1a921bcc72f06f2 0xebc207c26b013e 0x6f4419810d0f6e 0x6ac1d744cf901a)))) (q (q (q (w 0x4343db84cf075f 0x154e1358a5e899f 0x14a2267c4fb099d 0x26a412c8b5f0436) (w 0x4343db81fd04f2 0x13ec40683790bcf 0x6f4419810d0f6e 0x1edc1d784cf008a)) (q (w 0xb143f041bd821a 0x4343db81bd06f3 0xebe03982e6837b 0x1edc162826b0fc1) (w 0xb1c5d144cf821a 0x190608687b7037a 0x23cc322c09f07a9 0x1f340a28c208c97))) (q (q (w 0x21cc0cc82490eda 0x6cc42188551616 0x4343db82c50fc2 0x142a32cc1bd1046) (w 0x2e2a332c3db097a 0x13f440c809f0cb2 0x1edc16287e10366 0x20340de8823021a)) (q (w 0xde43db46598c82 0x86c12c4379821a 0x1a4608f86948d0f 0x1a4234bc9011691) (w 0x240c43846918242 0x13f41ad881907ce 0x2b24579846b011e 0xb1c3a781c10ffa)))))))) (q (q (q (q (q (q (w 0x1f341bc81bd1046 0x1edc15e82bb01de 0x13d439740ef821a 0x3bc4068ba30bce) (w 0x208c163874f0382 0x4343db8379037a 0x13d613d865081df 0x1db4487888714f9)) (q (w 0x13d441980ef0a4a 0xa3415280eb01c2 0x1d3c1bc81bd1046 0x1f3408687b7058e) (w 0x96431d883281df 0x2454397826304e6 0x1a44579808f0bce 0x1d3c0e082c101fe))) (q (q (w 0x208c08687b7058e 0x2e6a27ac379037a 0x63a292c72f07e2 0x7f427a4651847e) (w 0x4343db80ef09eb 0x95c051872e81df 0xf9c627826304e6 0x2fdc5ab86951066)) (q (w 0x3bc10b830b05ce 0xb1c3a781c10ffa 0x6f4411810d0f6e 0xc2c47040ef86f2) (w 0x4343db80090ffa 0xc8c292883284af 0x704131827b04f2 0x4343db82c70e9e)))) (q (q (q (w 0x14961bc81bd1046 0x4343db8219090d 0x236a292c0ef0a4a 0x19dc421890b011e) (w 0xbac18a8a7d0eda 0x86412b87cd0a4a 0xb1c3a781c101de 0x6f4411810d0f6e)) (q (w 0x86448540ef86f2 0x111210cc10d0f6e 0x262418f876d05d6 0x6f4411874f0382) (w 0x11dc62c425786f2 0x143428581010206 0x19f4421889d0c86 0x77c4b982570cee))) (q (q (w 0x284039806b0e5e 0x20a400780590432 0x70418c87850ff6 0x4343db82c70e9e) (w 0x20dc1bc81bd1046 0x404300405981de 0x19c23b8c4300d7 0x143428581990336)) (q (w 0x5c051897307a6 0x7043c287fb1052 0x23c1bc81bd1046 0x227433b88f31086) (w 0x19c30040178cfa 0x86628583d31886 0xf6c4198a410559 0x8641ec850307ce))))) (q (q (q (q (w 0x1e143fd882908ee 0x1edc163874f0382 0xde40de8823021a 0x1a1210cc0ef106e) (w 0x215c28483e1187a 0x6640cd81030432 0x20a413c85e70896 0x6f441181c10ff6)) (q (w 0x23cc421808f06f2 0x227433c88dd0cee 0x5c34a80cf0cfa 0xb1c3a780ef106e) (w 0x29402c810d0f6e 0x1edc163874f002e 0x1640778837021a 0x33e14c82e0802f))) (q (q (w 0x33c34a803504b1 0x1db43e682eb042e 0x262456f831f04c6 0x1d3c0e080170646) (w 0x208c08687b7058e 0x3bc41b8379037a 0x242c3db401780b2 0x13d200bc017021a)) (q (w 0x19dc33382d3051a 0x85c3e682f115be 0x20dc02c8017041a 0xb1c3a781c101de) (w 0x6f4411810d0f6e 0x59c5ee401786f2 0x186030819a80b3 0x3be00b86590f3d)))) (q (q (q (w 0x19fc10cc32306f1 0x6f4411850d0d8a 0x4c41b8804c84af 0x186c089831f0556) (w 0x17d4003860f14ea 0x3545fa802700ce 0x2ea432283d30332 0x95c1348265013e)) (q (w 0x19fc31b862111e6 0x20a428686c50d72 0x208c08687850ff6 0x5c3cf8379037a) (w 0x44e1318af1009b 0x572098c2631319 0x18943468a950976 0x9403280070c02))) (q (q (w 0x92c124887501aa 0x210c42a8ba90332 0x15c441782190cee 0x208c3c287fb1052) (w 0x5c3cf809f037a 0x940328600800f 0x664125824901aa 0x27c42188551752)) (q (w 0x1c41b8c431716 0xde43c287fb1052 0xf6c1f080170f3e 0x44c0de8823009a) (w 0x270402683d913fe 0xde40de88230226 0x1c09880ee800f 0x174461f85e8804b)))))) (q (q (q (q (q (w 0x20a427e8819097e 0x6f4411810d0f0a 0x3bc1328641101a 0xde400b879f000e) (w 0x44e2e389da821b 0xeb4236810d106e 0x1c07782690e5e 0x941bc80170f3e)) (q (w 0xf9c02640078ffa 0x1c41981bd1046 0x1360f9892e804b 0x1c41984cf01dd) (w 0x1e01280170f3e 0x40409680d3032d 0xde40d98006802f 0x2f02003c1bd1046))) (q (q (w 0x27c5074025801e 0x3be1f388f681a7 0x4360e9848d0a41 0x1282098c26b1099) (w 0x2944a3415d897e 0x74e0508a06837b 0x2faa10cc8f9094d 0xc2406742578576)) (q (w 0xab60fe8540819f 0x255a058c0b10fb1 0x13fa169c9af0a0a 0x17cc2b242e182d2) (w 0xb4218ac4f91706 0x3321b8c08f013e 0x2bb21bcc2350476 0x252a246c27b1626)))) (q (q (q (w 0xc3463844cf8a92 0x14164a589c889eb 0x284443845258a92 0x1bfc3b2456582b6) (w 0x1f0a2e8c7d90f8a 0x2d521f7cc1907de 0x89415345e784f6 0x50453c85208c1f)) (q (w 0x50604480cd00a6 0x2bf418a8077128d 0x89427c852714b6 0x186e10d89fa862b) (w 0x25da312c27704bd 0x12e425146418356 0x2b1c17285f1028a 0x1ab425342e58616))) (q (q (w 0x1dbc3f18397034a 0xc2c18483031062 0x2e84253465985d6 0xb96383814505ca) (w 0x24c457b8b7f1061 0x83411982e50d62 0x1c1c0a2865905c6 0x2dfa172c5230536)) (q (w 0x65a32cc30b158e 0x19dc421866788b6 0x1dbc3f181a5063e 0x19e617583090606) (w 0x1a7c0ce845907ad 0x1b7436d809f0c6e 0x83410b8af70f42 0x1c1c0a2867905c6))))) (q (q (w 0x13ec4078831072e 0xa6c17286590a46 0x13e432c881a85cb 0x323459344598536) (w 0xa6c383845905ca 0x1212172c4fb09f2 0x11404f883d125e 0xb1c16280c9069e)) (q (w 0x83411682310156 0x2c245fb85130a2a 0x2c1858ac70be2 0xb040f9815f001e) (w 0x64c70701ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,710612040883680386502728474638),(2,3874194599633979097127),(3,1982578),(11,10552798666438186573843),(15,309515236545801054768156917789),(16,117660630597718),(18,873795096478441611),(21,8560262142083443318919),(24,13355909257),(34,1425454),(35,117660227911766),(36,15033811097),(38,6161505280986202767374),(44,120409073991837),(45,138552827887740),(48,1771099123350495215630),(49,126039482375448200147861563),(52,133605495619799),(53,123615100178949695544049670),(66,133051175551031),(72,1288055334098878481),(75,14942159963120948363279),(77,36835787227150),(83,11678122127),(84,1062978719844090060),(87,139104530292918),(88,1008911881928704047),(90,45199187740554295383354310704821780488),(100,5132043911673191924353329752334427),(103,842273747042017427),(104,1099011914909302966),(105,333304858486767642),(107,139104530219218),(108,589389831006857680577628895298177871200262),(109,13577366650333239771233),(119,4169401058205423108110),(120,16616891588724640790009755555990806549),(126,116560246309013),(132,123155570753590),(134,68010194857576208979402897),(137,139104395919573),(141,12215058497),(148,130869503854043088608698382),(152,1950120765420855328),(156,4612122917624860860448),(158,1022417731935420554),(160,557135888979170506526881423505),(166,97025262704697099954913339),(167,104580938887782971285930043),(169,37783211944481459865616416),(174,12765709902292852555850),(183,119859250954395),(184,436899743537512465),(194,121508719665298),(201,129206173786266),(209,508965587872096273),(219,11806208973588706598929),(222,851276546505261190),(223,1008911879848984609),(225,64986920965243517535568010),(233,102816082436235),(234,117660227674198),(238,4543794599349140874029354768793736),(240,453138950417373309717425946650),(242,34156102444244243623182365),(248,1819509228529057826),(250,13355929156955450859567),(251,123155570753623),(252,23757471843),(258,34458333872108710631170080),(259,197919140020263),(264,102816082608267),(265,1342130966160039946),(266,1342130966965346314),(268,1878051077896093722),(290,1292601816894627872),(291,7017998479299053705291418459914246),(299,842273747377643659),(301,129758144315567),(307,124832733753510080094265358),(328,106114617417881),(329,1288079525166833696),(330,53199193144128995025076358),(331,8117414171977022914708),(337,15906332699),(339,96721223748140282277273632),(342,124258102993071),(345,247614909629780805311978291224),(359,15772238001),(360,102815478431790),(361,309519165923793819868781568032),(368,1008923976825790611),(370,8966171585843255763068),(374,16175161520),(377,309519165923789298674753200160),(378,37783212016547850265255962),(380,1288059731944095769),(381,4612095881731566206990),(384,1950094375933706257),(393,134705342496942),(394,1094503917168320687),(397,1022419930287661190),(398,1441214007528095791),(402,132506990485670),(417,6493974576207536177288),(421,126039482375448200147902523),(422,132506252288176),(423,105563586494497),(424,104581381609606656260014171),(430,1053921483749416976),(431,1468220762355195910),(433,119859250946183),(435,117661167575174),(440,12550717455),(442,37783101309056312685584444),(444,936852637080494216),(445,1094503917638262985),(449,138554707157193),(451,53198639705774138227523718),(452,119310502117542),(453,133055269535772),(454,16376553667),(455,579421831705618373486062075918),(462,1360184397399375886),(466,128657491853515),(467,119860459298954),(468,128657491845258),(470,1085484072456175761),(471,846779545692528779),(472,517249969260297448407461202620828797698114),(473,1062946280492335165),(474,37480722275694266527842370),(478,129207784546474),(480,1360149214235320362),(484,124259243778183),(502,132506923630737),(503,10552519497145680920598),(508,1085491219483205826),(509,1013426478418247825),(512,6494042131851683963022),(515,131956429430928),(516,15906234534),(518,139104530137289),(519,4169356009563222179865),(522,133606502392010),(523,7933050323380293140618),(527,1099011915513610422),(530,981902380739747986),(531,1089990970819895442),(532,1089990970954113170),(533,29319845686888027516043281),(534,37783101309053563839152154),(535,176473763954705),(537,86749393237972751969910843),(538,4169256927621634277393),(542,123314123386405014953541657),(544,3948017612970495574042),(545,9335115465721481019580),(546,56825417187140972361957516),(551,1135036860281618544),(553,72539681625894416395173928),(559,1099011914305560754),(560,9335147005763554705602),(572,9298212975316300472413),(574,977399330331181209),(575,127556637876270),(577,8302030247994227081244),(579,100617126535338),(582,132506721837198),(585,123709622419650),(587,119310703411353),(591,1589821252104175642),(598,8707921668563799457930),(610,1013430876397371545),(613,66498779112442267255906444),(615,1974467),(620,16980222109),(629,963856087936147489),(631,100954161428872561898864654),(632,39881586497183740525574657474623152142),(633,1135030266232520860),(634,1139544311152992413),(642,127558517178568),(643,1085492319867273425),(647,123158188490785),(652,623994323983066653078063677499),(658,132506319503560),(660,16242262243),(661,1445717609303179296),(674,9003105606939157643476),(675,197919140020264),(677,16174940361),(681,4169432579004432769056),(690,3357676757270472687630),(693,34156139369260887371538464),(694,4612095886679368613917),(695,124259176595599),(701,8117418660733243310228),(702,139104395854029),(712,132505580798103),(714,129758144512189),(718,1085497268139327633),(720,963872585375948886),(723,132506990280785),(727,1094503916228755635),(734,4169401058203879604246),(735,1675403390463148084),(738,73449401725068867697614982),(740,1139541012618215618),(744,96722330575308749361905696),(752,102816082534554),(755,1085474175442182319),(756,72842392754699580916334624),(761,846779546028187787),(762,14351864145614343323654),(763,1860046026913366058),(764,8965959893569615552647),(765,222849156487367541195838472207),(766,1747451634491129890),(767,14942159955973048975366),(768,15089733908562725388294),(769,1842027226665910306),(770,3449143),(771,3394610782212584554510),(772,1932097572630560800),(773,3547451),(774,1085468127255470222),(775,96722736412686121257410592),(776,2957581),(777,3350797),(778,3481873),(779,3547409),(780,3350805),(781,129204361502862),(783,3449113),(784,3547417),(785,1734183115005916004366),(786,106114617491598),(788,3416349),(789,37782510941179011878092822),(790,1139539912770936989),(794,3514655),(795,3547423),(796,139100771664026),(797,16174678187),(798,1805998429646946338),(799,14499591248083033849922),(800,1288077326546059289),(801,157232310435857),(802,183623811121199),(803,139100771532939),(804,3186987),(805,227054520418351),(807,3350827),(808,8744747586220979339412),(810,3481903),(813,3350833),(814,106390084321065885076029457),(815,15570616391),(816,9003105601441398145174),(817,436899197002948622),(818,1585320401255899168),(819,1288077327754067994),(820,3579082731498989117472),(821,1089999767046766735),(823,129207784136843),(824,55012581810496695578968118),(825,3350845),(826,124804368777350),(831,3547457),(832,3187015),(833,16980533468),(834,222108999925814),(835,129204428857510),(836,1094478076094898330),(837,14942313105852063088706),(838,15052993570294320398402),(839,80273610948675),(843,1292595221972467726),(844,3023183),(846,3481935),(847,3514703),(851,1080944184179867760),(852,202864257794080),(853,2398324453953180532750),(855,2842911),(857,3514715),(859,1053922586415644778),(862,1094503914685292727),(864,4169450606599229636640),(865,129207784415402),(867,292766963275612182),(870,157233317101590),(873,85772108046369),(874,4169450606597081792544),(875,32644945066125572801159182),(876,1008927827197239452),(879,1135026965348057115),(881,1090000867430719627),(883,1139544860908855483),(884,1139532216458084546),(885,53332219740177),(886,8043645193034236928064),(890,12953297041),(891,837748701635239952),(892,1878034033922162714),(893,86446461225628507155324960),(894,1558304301049856026),(895,1441187618846146589),(896,3948017612971300880406),(898,9298240005718076661856),(899,12550815898),(900,109412398870107955571154991),(903,1094498968963309715),(907,1558304301452582941),(912,134156727574675),(938,1288079525166628878),(952,16175079625),(965,579413972580698003048348516366),(968,508942494168432657),(969,139104395952315),(970,1008906376451637281),(971,157240564908046),(972,1288077325875019790),(973,35365286459720864111280180),(974,13577695442243498410032),(992,7896044216647773003834),(1052,2973983),(1054,1080969473349263407),(1055,1504264404458881094),(1056,86447051359340069157986336),(1057,3383583),(1058,2629919),(1059,176473763954710),(1060,1950108670390173718),(1061,1288079525166710806),(1062,238048629882912),(1063,157784281055264),(1064,133605831139541),(1065,133606435258566),(1066,3383599),(1067,1585320401054597185),(1068,68614473187337401349226647),(1069,15906332826),(1070,1445681871819456526),(1071,119311240405195),(1072,1508768004556062768),(1073,39881627076877574323592755460892131468),(1074,1058448728514674830),(1075,103366643761179),(1076,1441214007527989280),(1077,8855419025868775497821),(1078,132506721984672),(1080,1288079525166710798),(1081,10551974509357860085774),(1082,11142315338119512449038),(1083,123158188392481),(1084,8965991420966902775942),(1085,109962371203209),(1086,132506990739631),(1087,70125741106263291079778394),(1088,132506923163787),(1089,1288082823433101326),(1090,16980541611),(1092,1080983763846643793),(1093,1855518783758925841),(1094,127558516924591),(1095,8338793074022119030830),(1096,139104530088114),(1097,2398346971950310670350),(1098,309519165923789306921090285597),(1099,134156593594569),(1100,963850593868234838),(1101,1094477525197996179),(1102,3514721),(1103,4169401060404110942240),(1104,1445708812874547232),(1105,72542264440277413631623194),(1106,1139540462862344379),(1107,3383643),(1108,7084391982655930638369),(1109,133606435037354),(1110,3416379),(1111,539789009847558706420095647773),(1112,981864992377716826),(1113,1008912429940408353),(1114,1134987379708313724),(1115,864771402066083904),(1116,1008886590141939808),(1117,837749804301860922),(1118,986403777450582091),(1119,1139534415615557826),(1120,15906381984),(1121,29319845722916825407553568),(1122,4169256920475211399182),(1123,129206375235771),(1125,117660630564928),(1126,819735405792378934),(1127,3547439),(1128,106114617294987),(1129,106114617442461),(1131,463043377573595008880301309966),(1132,100617260753046),(1133,1288061931168702478),(1134,3416445),(1135,14315123807345938333762),(1136,7158183480145871233158),(1137,103366643826827),(1138,436899197539819542),(1139,500184299868763656465291255862),(1140,133055269830720),(1141,123157516910679),(1142,123155772473377),(1143,133606502391978),(1144,100617126535310),(1145,3383631),(1146,3579064711052293046286),(1147,3579064711052024610830),(1148,3416411),(1149,133606435078322),(1150,1139531114865975474),(1151,139104530268376),(1152,2744607),(1154,128107466850390),(1155,8855491099955487432747),(1156,127556637876399),(1157,100617059385486),(1158,1134992872366907451),(1160,8265010643115799937057),(1161,1597606),(1162,292760366205812750),(1163,4868332963676597042799325387784328),(1164,1008926173768187931),(1167,132505715417264),(1168,3481969),(1170,1135030266030686301),(1171,15772238013),(1172,3383659),(1173,4421921852669464723331234958532640),(1174,1441187618040840209),(1177,3023211),(1178,15938549891768062181424),(1180,209461327659040),(1181,869298093920854161),(1182,2398346977998832664602),(1183,133606837854421),(1184,247607957051741242705001398278),(1185,58639839069354975732777094),(1186,32342381569829139229523994),(1187,12685009038),(1188,8670811983992216232071),(1189,1900739),(1190,3416427),(1191,139102985756733),(1192,1974461),(1193,1080959577744744497),(1194,8855274904080005603375),(1195,13356005721448725102683),(1196,13577366650333239574576),(1197,7084252354570109820987),(1198,1558304301117038621),(1199,1414234198319259674),(1200,8707727987383959380032),(1201,1135040162575352020),(1202,106695673137442950270910544),(1203,1094477526070509718),(1204,1094477526070542490),(1205,106115422830746),(1206,1099011914909311159),(1207,133605831188693),(1208,103366643802266),(1210,563003285641371677),(1211,1288077324331466777),(1212,1094498968359362743),(1213,138554706460759),(1214,132505379815569),(1215,128105319366710),(1216,14027399334),(1217,134156727967954),(1218,1292566082363932698),(1219,16980541660),(1220,1441220604597633053),(1221,13356005721448725102666),(1222,16174940336),(1223,12986944727638752886807),(1224,708174245916458613843268861984),(1225,131951059804241),(1226,601696894284350887331099623488),(1227,873794546454290578),(1228,8892375597952794116272),(1229,1292586425275514912),(1230,3579064711049474424846),(1231,190767415115790),(1232,1288061931168702486),(1233,85772108693537),(1234,62871522110311706454532236),(1235,106115422748817),(1236,96768768483463),(1237,29319845736440270149648410),(1238,13577312604388260847663),(1239,1585329197751697440),(1240,98417968996486),(1241,1661881594719895584),(1242,3579064711052293357600),(1243,4169450606599229603872),(1244,3579064711049474424854),(1245,1657386792527921249),(1246,194068164771872),(1247,133605831123154),(1249,1094503917638303944),(1250,127556637876359),(1251,1094478076094898315),(1253,1585381974309830688),(1254,1589839395724034140),(1255,100065759387672),(1256,1504255606821888014),(1257,72842392754699580916326432),(1258,360328654267564046),(1259,103366643818650),(1260,139102986543292),(1261,16376537304),(1262,1562802403186180128),(1263,34155991763778153507848224),(1264,1288077325875019802),(1265,139104530301148),(1266,105563317608481),(1267,62870046267194771252543623),(1268,97316980400161),(1269,1974480),(1270,34155991763778151293124625),(1271,1558296054712582203),(1272,1288079527045734425),(1273,1508759207657734176),(1274,53332488568849),(1278,38884462676256876118072180736528965664),(1279,16175169744),(1280,157232310468625),(1281,360326455244308494),(1282,360326455244308497),(1283,102816082436238),(1284,133605831123122),(1285,13356465095208189386826),(1286,360328654267564049),(1287,333304857480085518),(1288,1292583126337929242),(1289,2974031),(1290,1012721393541574235948188811274),(1291,1878069771875614780),(1292,133606837780693),(1293,106114684526737),(1294,3579082725450198679584),(1295,1558314197728321565),(1296,124258102993075),(1298,1094492919501873287),(1299,819746951604134034),(1300,139104597016753),(1301,1657386792259166225),(1302,1288114711417847833),(1303,1441249191900184608),(1305,157784281153568),(1306,73449401725068868234485894),(1307,238048629981216),(1309,124256626532487),(1310,58639839069354977142194310),(1311,3394610782210772647958),(1313,85772108308513),(1314,106397794988025603334340622),(1315,1139544860908806301),(1316,16309379274),(1317,1139544312226996402),(1318,309514329630138468605683433504),(1319,7158129430352400441490),(1320,1135040163179331795),(1322,1878069771875745852),(1323,132504104689824),(1324,13577366650333239771216),(1325,133606435012778),(1326,132506923630768),(1327,4169432579004432777248),(1328,1558314196654506013),(1329,66498742345056558871937164),(1330,12550643851),(1331,139103993299101),(1332,1558304301117038618),(1333,309519165923712737481087778833),(1334,62871706699349633019265160),(1335,15089733922307694616582),(1336,1139532215182966941),(1337,1441220604597805088),(1339,14942272563556993163270),(1340,1013431425616593053),(1341,1441187618846318624),(1342,1441205211435073561),(1343,14020088509751939129436),(1344,1085473625686147217),(1345,15168364745),(1346,175933739245600),(1347,7896048723000072126550),(1348,1134992874514653270),(1349,124259243843719),(1351,1288077325338148889),(1352,1058470171944280203),(1353,37783211944482009621430304),(1355,9335147000265929572564),(1356,15168250022),(1357,238046415110166),(1359,122105197422654854925770786),(1361,3579082725447983906838),(1362,1139543212648243401),(1363,139104395854000),(1364,139100771729547),(1365,9335070435773527982274),(1366,111233498847462765615251470),(1367,100067437764751),(1368,1058449279075877039),(1369,139103993028762),(1370,1292591923034980366),(1372,995415927595483293),(1373,86443952171191958642098204),(1374,194068164870176),(1375,4169450593403546238990),(1376,127558516916398),(1377,8929061901822569136274),(1378,29319808829438023770046493),(1379,139104127246514),(1380,119311441690818),(1381,1044959372928270530),(1384,1135040163179372760),(1385,1135040163179331785),(1388,1058449279075868826),(1389,1288082823433101329),(1390,8892380107049778143374),(1391,1441220604597854240),(1392,11806479192865622065184),(1393,139103993299131),(1394,8117414157133615939729),(1395,1089974476467519658),(1396,8043483056850581823504),(1397,9298239962829606887517),(1398,132502896590990),(1399,842273746773524627),(1401,11745411214),(1402,1085463728604979342),(1403,1630361895557619754),(1404,1589821252104241226),(1405,29319845736440270149992480),(1406,1058470171877130378),(1407,4169401058205691666464),(1408,62871485144761566481203340),(1409,8117414157133615882380),(1411,16980345009),(1413,1288079523354746894),(1414,9298122867041077305433),(1415,1008921229120831632),(1416,8966135548799832473746),(1418,1017922379652120710),(1419,15772434634),(1421,3948017612969488891918),(1422,1139544862049919163),(1423,106114617442446),(1424,15167774855),(1425,119857237680263),(1426,16175087782),(1427,8966135553199758000274),(1428,1288079524361404445),(1432,56220363783318729667117082),(1433,1657386792259026961),(1434,1008885488952279121),(1435,4169401058205691543566),(1436,4169256920474808664078),(1437,4462669911485913097198725470716042),(1438,8264843975289668640829),(1439,968374537145409671),(1440,123159664394295),(1441,12987070831177165439005),(1442,2398324453952173842446),(1443,119861130215514),(1444,1504264404458881038),(1445,1058470169796755610),(1446,19949416053143155257720838),(1449,7158183480145401471146),(1450,873801694353686703),(1452,824256600088977543),(1453,981890279064297536),(1454,534850549165912247018506551430),(1455,124259176595590),(1456,133606434980006),(1457,1139543759182545066),(1458,995415378779332754),(1459,139104530301115),(1460,123155504037921),(1461,1630427866926506026),(1462,1585329197751664672),(1463,123159598211216),(1464,8892375602350840627376),(1465,8265123232005697019962),(1467,1504261105521393734),(1468,1504261105521393678),(1469,1053939631328673808),(1470,73146875099735434166681735),(1471,139104530301116),(1472,15167963241),(1473,8670987648018593210506),(1474,1135028616763613340),(1475,123709286932626),(1476,65289410570967669760229521),(1477,226503757791264),(1478,8855139800492855271457),(1479,16175169712),(1480,1139543211574313147),(1481,1062978719373934731),(1483,1099011914171326642),(1484,124258304319667),(1486,981896331680506002),(1487,131955691233424),(1488,1135035757280059467),(1490,96768768655499),(1491,103916131188911),(1492,157233317150742),(1493,157233317150746),(1494,4612208486566060097565),(1496,8892339564756923187344),(1498,1134986279256858705),(1499,702640713217220636),(1500,130303940485286),(1501,13356005721448725102634),(1502,119860794843274),(1505,96723363809133160428855328),(1507,9298140877039728304144),(1508,134700376170642),(1509,123159664549984),(1510,981870491076845706),(1511,128103306305670),(1512,103366643605651),(1513,139104395952285),(1514,134702188167317),(1516,8043694750228364476572),(1517,123615100178949695544115210),(1518,102815746990234),(1519,981886983817609243),(1520,1094478076094898346),(1521,166029477404714),(1522,76472860120873839417770122),(1524,104580717454782197068726298),(1525,102816284008587),(1527,129207784317098),(1528,96768768655375),(1529,66195846802871445708161179),(1530,1288077326948761614),(1531,103366643802259),(1532,119857236893723),(1533,10552519480646496944142),(1534,132506319241390),(1535,1008926170479853643),(1537,96218407903275),(1538,9298239962829606625341),(1539,16980517057),(1540,117659959230487),(1541,981870491076804751),(1542,133055538184282),(1543,123157517066336),(1545,963872585039691799),(1546,100953939833753197487767566),(1547,32342160285460898355871769),(1549,129207784399002),(1550,4169401060402902859798),(1551,183623408468015),(1553,11806425149670160719904),(1554,175926223011865),(1555,9297861653862831333457),(1556,35737282199569),(1557,842261101785858196),(1558,16242098231),(1559,1062952877964779659),(1560,869298093920878737),(1561,1080983767806246939),(1562,1099011913835569335),(1563,8855401009271242760281),(1564,15906300079),(1568,132503701766289),(1569,123315045737123898500644930),(1570,7084207325725359611937),(1571,102264849514550),(1572,1044959372726902978),(1573,8215316761691995404733564278341698),(1574,1589806405744066577),(1576,940906974040123966614305194044),(1577,13087719511),(1578,7895909108658951888924),(1579,64683287418149527574257753),(1581,1837515931799576582),(1582,212947450041573385342862573574),(1583,8560262142083443261511),(1584,824255500577259655),(1585,6604497381672117297194),(1587,8966203114891488280751),(1588,10551929455767185498137),(1590,1094507215703384258),(1591,594281947880267333963476230187),(1592,139104530170044),(1593,673463561068343382183501725703),(1594,981868291314892833),(1595,104580717436712823582015514),(1596,1080949682677350433),(1597,8966108529401225248854),(1598,7158178974346951868550),(1599,12987070831177367224352),(1600,139104396075184),(1601,1414163272303001629),(1602,1008892084880678937),(1603,138548129792015),(1604,1414199006430904349),(1605,121510666264714),(1606,133605830647955),(1608,102816082608270),(1609,842270998598467723),(1610,13577312604388730609711),(1611,36225235722844402671085378305479933969),(1612,1053925882802397207),(1613,8855121781696299016225),(1614,111230030661435568656228406),(1615,1085491769574604994),(1616,30908242657111673064529238687224348704),(1617,133603750527158),(1618,104581381609640741120475162),(1619,32342123342433154566053902),(1620,85771570872335),(1621,1558296054712647739),(1622,3394610782212584636438),(1629,37782879880570133010530333),(1631,7707909931336695836263705259753531),(1632,107215268880409),(1633,1425423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088313 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203a22cc1d7134d 0x13ec064848592f6 0x121627d84848193 0x2aa45638be50be1) (w 0x13e406484850616 0x200a064c70705ca 0x13e406488190b96 0x22fa064c2e509f6)) (q (w 0x1c2e587e71732 0xb94064852909f6 0x17242f840c98bba 0x172c3fe42e58616) (w 0xb9627d82e50fce 0x190a242c21b0d85 0xbe22e4c733020e 0xc1449d42f98296))) (q (q (w 0x19e60ff89488cb3 0x183e496860f0089 0x1a462c9853504b1 0x166411e87e70bcd) (w 0xc0c54046958502 0x1a8c0d987d48d47 0x75434a83ff100a 0x1a8c3ea41d5833e)) (q (w 0x7543a1819f0356 0x11c5d38a8083ab 0x67c14081d50042 0xb0c0d0874283ab) (w 0x8402385a10ec2 0xb0c0cf89a68587 0xb0c0d587d48587 0x1241ff81408b43)))) (q (q (q (w 0x1d0c0ea819f0fce 0xb0c3ea84eb0b42 0xb0c0d287d483ab 0x75614381d489d7) (w 0x30aa2d0c1b31009 0x840cf889901ea 0x6ac3a184eb0ec2 0x8453282c30faa)) (q (w 0x1a5616184eb0ec2 0x3dc262c3fb0989 0xb0c3ea81ab0e86 0x67c3f384eb0ec2) (w 0x1a8c0c289d68d47 0x2c010819f019a 0x3dc1fd8695009e 0xb0c3ea81ab0e86))) (q (q (w 0x6163f384eb0ec2 0x61404581830219 0x1d843f380f707f6 0x1f540d5874309d6) (w 0x840cf8c2b0586 0x60e27587610586 0x67431989210f39 0xcc168826b013e)) (q (w 0x50c07f80390076 0x202c0cf83d90a2e 0x1d0c02781d5028a 0x60c54387d50356) (w 0xb0c01084eb0ec2 0x22c18481908073 0x67c3f38039021a 0x1d843ea81ab0e86))))) (q (q (q (q (w 0xe6161802109d6 0x6040a180330189 0x67c01c84830a26 0x1f540d58743009e) (w 0x13ac3b08183150e 0x131201cc2c30042 0x1d0c01c80f702fe 0x67c3f381830356)) (q (w 0x13ac3b082c30faa 0xe616187d50b42 0x1c8c0d782c90fa9 0x6a43a1404f8072) (w 0xe601c8723009e 0x12fc027c39713e9 0x2845fb8898821b 0x5fe5b9838e8287))) (q (q (w 0x60640485cf0f65 0x159c2b48b67101d 0x150c0c2c6d50307 0x1aaa0eac0390bb6) (w 0xb0e3d58039013e 0xb4640485271835 0x130440784f50ec1 0x26ba241c4b9097e)) (q (w 0x13164028039137a 0x142c1ec827b1319 0x131440589bd0072 0x201416180450072) (w 0x23c5038722898b 0xe402381991402 0x9ec42d8b8e89d7 0x19dc42184eb028a)))) (q (q (q (w 0xb0c02280390646 0x59c16844eb808e 0x278c02d8a8912b2 0xf9c25c858d0ace) (w 0x30b402384831006 0x13ac40586a90f56 0xb4601c8805098a 0xe42a181851209)) (q (w 0x130c2ef4185985a 0x23fc34585bb00b6 0x7e456586c903aa 0x15541f183dd0a46) (w 0x1f9c40381830b1a 0x2d1c1cb85cd0fca 0xc540c0818509f2 0xb0c0228c2d05a2))) (q (q (w 0x1c3436e80470f56 0x7e63f38c6683ab 0x6140fc81d51015 0x11416883150302) (w 0x11c3d58c2d0586 0xc8c33d867f1242 0x9dc5a941858072 0x1f9c0eac2170606)) (q (w 0xf9c4d9858c83f3 0x26e2161c0390306 0xf645c78c090546 0xe44f582850092) (w 0x202a151c501008e 0x13e440282a30586 0x1f5402387ab185a 0x255a161c46d030a)))))) (q (q (q (q (q (w 0x2ea402d82d19072 0x27ac6048c711016 0x13fc28b84950a22 0x2d1c3d58c2d0072) (w 0xc0c0228ac10a46 0x6143ea81f90586 0x60c2ab42c3808e 0x2e3c317880b129a)) (q (w 0x834119822d032e 0x16b438382e3028a 0xb246048ac10a46 0xe418182c30bb6) (w 0x30b40c287d503f2 0x2eaa161c0470f56 0x8345f143dd8072 0x1141ee814505ce))) (q (q (w 0x233c31b830303f2 0x24140c1858b0dde 0x1eac61682c30a86 0x60e0c287d5008e) (w 0x153410f88ab06b1 0x1f540fc87e71582 0x107c2e18047030a 0x30b40c188090a4e)) (q (w 0x131c21641838f56 0x5140b48181168e 0x1d8438388ef00b6 0x8f4185889910f2) (w 0x50c05082eb0612 0x1c8c4d48217140e 0x60c13187e704e6 0x1eac61681f90faa)))) (q (q (q (w 0x25442f34143808e 0x202a0fcc7e7030b 0x50e02381f90286 0x307425c84d118f5) (w 0x1d840eb8c09100a 0xc0c37a89a70592 0x9ac13687d50e46 0x1eac6168039008e)) (q (w 0x75e0a180450306 0x125c40282a30595 0x16b44ed846d0a2e 0x2544119858105c6) (w 0x202c5fe8b8f131a 0x1eac61687e703ae 0x50c0c18263008e 0x21a404f885c808f))) (q (q (w 0x2dfc573414384d6 0x12920c1c22d0472 0x32743d241d78982 0x934637895483f3) (w 0x11c434642a38496 0x8b419442c388de 0xf8e239850c87bb 0x25020ebc15103ad)) (q (w 0x4b410480190556 0x66c0978323002e 0x4b62938afc8033 0x1d343ef86590091) (w 0x6b40d9872d0ed6 0x82641081b1034e 0x1a9a241c1a50dfd 0x962261c15f02c6))))) (q (q (q (q (w 0x13ae0fe84c5846a 0x1cc51e44f58446 0x13d400487f904c2 0x242a111c1fd0446) (w 0x85c4b385291642 0x7f411182990d4e 0x514217860e89eb 0x131456c872d1936)) (q (w 0xb1c10b84f51292 0xa6435382c50fbe 0xb0411181fd0ff2 0x6418f422383fa) (w 0x85c26282e28033 0x88e11182bf057a 0x47e08f81210d4d 0xafe3b189ef0eb1))) (q (q (w 0x10be40b815b0f95 0x1fca262c9e50fb1 0x13d619783330aaa 0x29b22d0c6c5135d) (w 0x10fc0c7460f8772 0x1a360e28b888cb3 0x26c234ac0eb1815 0x1dc5de46a3806a)) (q (w 0x158c0388c8a8d4b 0x87c2bc8ae30482 0x2460d780908d53 0x2092355c22d171d) (w 0x9ec12c46ad9692 0x13c627888168d93 0x1d1c262c1ab0989 0x29c40b646cb93ca)))) (q (q (q (w 0x1b865718ab30dd2 0x2562397c4730e21 0x172c003473784d6 0x1db62e587d48e9f) (w 0x27623c2c231018d 0x3252272c4e50616 0x1e763ec88210e0a 0x205a3cfcc371041)) (q (w 0x9023d0c82d1636 0x9ac3f147ab843a 0x240460f47b7906a 0x2cf43ec47cd9752) (w 0x264c59a88208fc3 0x8a43378b4a8ff7 0x2404183868453 0x1cc4a882e68ffb))) (q (q (w 0x1b8c29e407580ea 0x8d411c859305ce 0x175429f4807843a 0x144c1b384290892) (w 0xfe424984fb09f2 0x10a6008800907e6 0x21c03f82dd0f55 0x1ff42018b0f0b02)) (q (w 0xe0c403842903b6 0x299407c821d00ea 0xb1c14c82bb058a 0x84203ac9eb0536) (w 0x13ec058407f83fa 0x14a45af40878faa 0x3141bc83ae81f3 0x142c1ec89930106))))))) (q (q (q (q (q (q (w 0x19f4490889d0f3a 0x76c4928bc30cf6 0x112c27d84fd010e 0x242a18bcf01f2) (w 0x14f4532834f043a 0x1d3c04340838a52 0x2e4a07cc34f1786 0x84610e816b10b6)) (q (w 0x66461989af1231 0x200a16ec92506e2 0xb7427d838b1652 0x210c44e82110e9e) (w 0x20c07c86770cfa 0xb1c162834f008a 0x1d403f8a650576 0x13f403440758536))) (q (q (w 0x16cc254854480ff 0x16644c9408392de 0xf9c41a421187b2 0x178c1c5c50b05bb) (w 0x100e1f3879e875f 0x10a63e788db0edd 0x19ee317894d15ed 0x1e7640f839713a9)) (q (w 0x1edc13585690fb9 0x13c23d5c58f0b12 0x13c641a876b013e 0x210c0a5866714c1) (w 0x17745e14667914e 0x2f8411986aa900f 0xc7c17582f10eb2 0xa6c38346ab900e)))) (q (q (q (w 0xfbc406c145100f 0x1aac33b884312ee 0x1d5c399875b020e 0x126c3a785cf069e) (w 0x206633386768d57 0xe444b6856d0f75 0x23bc20a8527041a 0x41c025812e8adb)) (q (w 0x276c163846d0e7a 0x15b43ee85690fbe 0x16fc3cd86f10c7a 0x10dc15785670b76) (w 0x5e42f285e3076e 0x1f443bb84c702f6 0x1f7a025c14b0fb6 0x2e3c2dd87dd14fe))) (q (q (w 0x8cc11685b70a4e 0x271c0b680ed191a 0x1eec14d8be10d12 0x1c0c02582eb05ee) (w 0x1e94333861d0c4e 0x5d426388191312 0x126c2e5874f0b9e 0x1c7408687d88097)) (q (w 0x4be3e983ad07f2 0x12fc61a86690f75 0x170c50c87d90872 0x1f7c4ff812f127e) (w 0x63a097c5670ad2 0x10fc20e843b173a 0x5e629389830a8a 0xe44205809f0ac9))))) (q (q (q (q (w 0x65c22d84a682f7 0x19b431a82af8d66 0x5ec2dc828d05b2 0x87c02287bb02b6) (w 0x5ee10683910436 0x1f7447784150a4e 0x1e943a78567025e 0x5ec524412f8b9e)) (q (w 0x1120bdc74f0a4e 0x214c446835b01a6 0x170c0ad83590a9a 0x8f435e81790f76) (w 0x5ec2b083bd047e 0x112c2938a490722 0x173c3d2849b0e9e 0x18dc15740d38fa6))) (q (q (w 0x5e62ac86dd0db6 0x5ee2e785cb0409 0x242c106839702f1 0x5e62e787a50fba) (w 0x2fa41cb845707ad 0x18bc31988f90d3a 0x1e340bc808f0332 0x1f7424d815b02f6)) (q (w 0x8345b58b2682f3 0x112c3448be102be 0x1cf20bdc74f0536 0x1b741638637145a) (w 0x1eec184868902f6 0x4bc06987dd02f2 0x1d3c2e7875b0f4a 0x2bda069c04b0936)))) (q (q (q (w 0x2c9c2918be1041a 0x57c24d829b0896 0x21a2097c74f0d12 0x1b74097882d108e) (w 0x8044b380ff1536 0x2c9c0228b8f0cea 0x57c10b8233045a 0x1a244e38be1028a)) (q (w 0x126c22583090d7a 0x2f32097c74f0536 0x1aaa0bcc8d917d6 0x1c1c0bc8045058e) (w 0x34c025849b025e 0x112097c74f0536 0x51431b89710122 0x19741f88aa30d8a))) (q (q (w 0x10ac0224091897e 0x1ed44f5818507b2 0x24625f87a90122 0x25f450c848f0595) (w 0xabe25f85a082f7 0x5144b88c1d0089 0x1ed41578637032e 0x1d3c048871902f6)) (q (w 0x12c3ab83090f52 0x4bc3d784bf01a6 0x99442640918b9e 0x25c453985fd008a) (w 0x19c0a2867f0bea 0x263c57d89ab0d8a 0x42c22a810f08b6 0x34c3d784bf0122)))))) (q (q (q (q (q (w 0xc243d887730f4e 0x12c2e7812f0eae 0x42e63689ea8123 0x62c04481451145) (w 0x72427180f70322 0x2241fd89e6821f 0x58c0af80151146 0xc2408781c90f52)) (q (w 0x25c4661410f811e 0x42c1848199021e 0x302422e874f0f52 0x112087c44b0b9e) (w 0x43c0a289710262 0x42c3da83090c6e 0x43e2e7874f0f52 0x6020b1c3eb07a9))) (q (q (w 0x1d3c1c883971492 0x6541eb42af8896 0x1a8435a82af094e 0x43e22e845b021e) (w 0x24c0228a070e31 0x282a1dbc08f013e 0x4b459087b3055e 0x17142f981ff04c2)) (q (w 0x253459c8045042e 0x43c1db819b0c5e 0xc24048810b0f6a 0x173c09787570f52) (w 0x1d3c069804b0936 0x43e36e89568123 0x1b52097c0930e31 0x188400c426184d6)))) (q (q (q (w 0x1b140ac867f0c6e 0x12fc3e0850b1546 0x27ac08583d90f8a 0x1ef43ba87bf0896) (w 0x2bca157c73b0f8e 0x21a40cd8045011e 0x1f2c087867f0c6e 0x34c1638c13055e)) (q (w 0x1e8c29387c90a46 0x112c3a780910b9e 0x1f2c04f88c4821f 0x34c1638c13055e) (w 0x1140f9844b0e9e 0x173c3d1810f03fa 0x31244f5410f8122 0x1cea157c5490f7e))) (q (q (w 0x1143d1840f058e 0x112c15787cb111a 0x2bca1f8c5cf0f46 0x103e0fe8b5f1642) (w 0x1f2460f83911491 0x2ce42b486a108ba 0x9ac04f8261109a 0xfc42a1840f008a)) (q (w 0x1e8c08782af0f96 0x1d3c2e7844b0122 0x133c3fc409181a6 0xdac1b7858881a7) (w 0x98610b825c821f 0x259a157c5c11451 0x17e21b5c03d0076 0xce44bc43f1806a))))) (q (q (q (q (w 0x2d8a20ac0150cea 0x7fc54c442b8466 0x2162e68084886f 0x20a21cc1250989) (w 0x684634408380fe 0x9600880248877 0x32ea085c4cf0215 0x6ac5a2445b898e)) (q (w 0x6162678184891f 0x5c2262cc791321 0x252c62441718362 0x60e11a81828363) (w 0x16120bdc4cf02f5 0x5d4457442b8856 0x15664fe881089c7 0x1e4206cc1ab01b1))) (q (q (w 0x133c64f456d835e 0xa5613c82948b13 0xdd22d0c1c50281 0x14ac4344375897e) (w 0x17160b58c928a57 0xd642f783c716fd 0xf1e2e0854d0616 0x17ba2fcc6970335)) (q (w 0x98c5f845ef8616 0x283c22b82188bfb 0x2dfc3a742198c5e 0x189e1f388948c3b) (w 0x20445ff815b1419 0x19761cb87c28c7b 0xe92333c54301b5 0x1cc3fe43a58772)))) (q (q (q (w 0x18f631e87268cd3 0x1a5e40a892b0fad 0x1f5c3ec86ed0f15 0x98c2b38b8e8d57) (w 0x19dc65283210bca 0x18bc42188f911ba 0xe3c4868bf917f6 0x1e6c2f143218da6)) (q (w 0x11d400f82f7051e 0x1d143b187ad07b6 0xdcc3be87e91026 0xbdc58d8768851f) (w 0x142c284828f00c6 0x23e446e86b9194a 0xb1431788430ab2 0x24942cf86ab17f6))) (q (q (w 0x32143a3406397f2 0x18c1c7428f9486 0x24941908373851e 0x239464c87b28643) (w 0x9f4130438f92ba 0xfbc39280450fae 0x27c04c809d01b2 0x220c0828adb011e)) (q (w 0xe3c3f487450f5a 0x1ae445386c50c6e 0x17a462840d98a12 0x1aec46e87d705fa) (w 0x25d43ee426189fa 0x364162826112ba 0x1ae445384fd0b3e 0x36627d828f0a12)))))))) (q (q (q (q (q (q (q (w 0x1ae4453868306a1 0x31c41758a7c84c3 0x98440d87450fae 0x19fc03f84fd058a) (w 0x1b9c3eb42618d8a 0x41417583ef184a 0x206c3a287ad18e2 0x13f406c8261071e)) (q (w 0x1b1431b867f00fe 0xa3c28486b9114e 0x2745a640d989f6 0x1d5c57b8883013e) (w 0x102c2d98c350a46 0x27bc57d815502b2 0x1d8c1cb8a69057e 0x3643ae87690e66))) (q (q (w 0x229c362863709fa 0xa3c28486b91252 0x2ef42b140d989f6 0x86c440827b0b32) (w 0x267c25142618aea 0xbc40a68ae084fb 0xbc42198872829b 0x1d1408287ac86a3)) (q (w 0x2bf433782e6871f 0x1ace044818e8867 0x64235ec6df1949 0x1b60b9816f00da) (w 0x1f3a0b7c57b0315 0x15ee418881b040a 0xc6427e84fb06e5 0x174e2e9846a86e7)))) (q (q (q (w 0xce419a894b071a 0x174e2e985b28da7 0x2c5436ac1d50595 0xa7c14d81230da6) (w 0x175436a8ac08dcf 0x1b4c37384650b66 0x48e14f829b0246 0x74c02ac05503b9)) (q (w 0x21e42348a6517aa 0x1244a5853b0592 0x17542448a8309f6 0x1520eec1230b66) (w 0x75453281d301fa 0x77419c846710f2 0x1244288a830912 0x10e202ac4fb0246))) (q (q (w 0x2ea43b28b690dea 0x3f63a3810505f2 0x48e31886050571 0x1ebc3a3810501fa) (w 0x48c5d441dd9022 0x7cc08281ad051a 0x22406341238a82 0x1c5c38c87570573)) (q (w 0x30543d983d907d2 0x934131820d025a 0x23e432a869d0496 0xbe63d6862f0c66) (w 0x1d5c0a28309052d 0xedc17c8b0b0332 0x13f40d681230f5a 0x15040f9829b00fe))))) (q (q (q (q (w 0x2da43cb82e68247 0xa5e18480890462 0x6440a2819f0331 0xa5e1848297031e) (w 0xa5c5218b0b0e65 0xf6415c8710852f 0x1c5c1e989d10e66 0x834096874b072e)) (q (w 0x1a74125824d04c6 0x18bc31988f90caa 0x48c3a2809f052e 0x3ec590800900fe) (w 0x774017829f10a2 0x1141b2854103e6 0xa6c02a83c90092 0xbe27e84fb051a))) (q (q (w 0x17c202ac217054d 0x14ea091c30b158e 0x16e42da84650baa 0x1c92017c02f03bb) (w 0x1c6c38e8731149a 0xa9e0ad86fc852f 0x205c41682050f95 0x108451082a08573)) (q (w 0xbe601781dd08ca 0x14ea1dbc5d50a79 0xaec1db43c98ba6 0x119617c81dd0b66) (w 0x119e5fc898517f5 0xdca06bc2f901ad 0xc3c234c08f124a 0x14f627d84fd128e)))) (q (q (q (w 0x29412a80bb0481 0x16d6304866c8177 0x1f2c3ac814b05e9 0x174e3e187cf0f92) (w 0x2fe42ac85b505b1 0x63c1ec89250ba6 0x9741068231079a 0xea427d807f0176)) (q (w 0x63c23440bb89fa 0x2ec119823f04ba 0x9dc29e89110652 0x1fc27d84fd0596) (w 0x243449e40bb8406 0x143c2e98bf90a32 0x7140de4469924a 0x11a4046816f031e))) (q (q (w 0x13ec27e80bb0592 0x4b205dc20300fe 0x160443e412d8436 0x80c29b812d0176) (w 0xd641e483b709fa 0x38407380d71506 0x2c44005800f191a 0x16cc2dd84651946)) (q (w 0xbc0ee828d05f2 0xd443ef402f90a2 0x2ee41a88170f96 0x35e1e583bf0abd) (w 0x1ae42ef838b1049 0x6f6317884311ba 0x7765fd8bdf0331 0x119a17cc66f02e5)))))) (q (q (q (q (q (w 0x2ec410438b921a 0x1ce03981728177 0x1f3c41883970ac9 0xd443ee43b79036) (w 0x22ea1dfc8150f92 0x22d445888b706a2 0xf2604780a11172 0x119640f863d0f89)) (q (w 0x1c12233c0770751 0x6f446e86b9075e 0x2920dec62f1086 0x206a1d7c00b001e) (w 0x20d435684699742 0x14de0248b688a33 0x157e0cf818d0a1d 0x20422dac3e713a9))) (q (q (w 0x2cd450646058f3a 0xe5c304c8210e4e 0x2f1a31ec811103e 0x127c285466d941a) (w 0x24d224fc3970cda 0x206c40b87d7109a 0x5c2336c877093e 0x98c3368b7b08f2)) (q (w 0x9e443b863d1326 0x2d540ea85e70a4e 0x17bc19d84fb09fa 0x51403f802f0b5a) (w 0x149c017466d85ce 0x176c33388168d5b 0x142c2368479097e 0x11a449086b90a1a)))) (q (q (q (w 0x6644ea86331086 0x2da431e89930ccf 0x12fc3d046d3813e 0x199c1f38835102e) (w 0x2792333c4fd013e 0x1b4c333819f134e 0x3f2333c4fd09f6 0x1ebc40f882105a2)) (q (w 0x199c168c811104a 0x2662333c4fb09fa 0x152423d82cb050a 0x114356866713b6) (w 0xb9c0a2866d0092 0xa6c291833b09f6 0x1fc01785ad0bde 0x26bc25f85188ccf))) (q (q (w 0x22745d48841071e 0x146604f86350d3e 0x30742348bbb08f1 0x176433080ff0bf2) (w 0x20b22fcc09f09fa 0x13f42fc881715ee 0x9340f9853f0db6 0x13ec04f85190cae)) (q (w 0x269c5b4451989fa 0x13ec28c819f13ca 0x1141b28b8f05a2 0x8b410e80150092) (w 0x83410f82170466 0xcec27d84fd0cce 0xa6c14f85b10a46 0x1fc01785ad0bde))))) (q (q (q (q (w 0xf3423e85da843b 0x14d433a81d3080e 0x251c12c8467006a 0xa7c19d82cb0092) (w 0x8ec11a82db0536 0x1fc2d684fd047a 0xbc27d821d0606 0x87411e8235171e)) (q (w 0xb2a10ec02f0a4e 0xb4627d829f8092 0x16dc2dd81bd0331 0xbac4a38421011e) (w 0x85c5f582e30cea 0x2494356814505a2 0x2c8c27d807f0246 0xbc10e870709fa))) (q (q (w 0xb460c2829e837b 0xc241718217053d 0x87427d82d1037a 0xb462eb845e837b) (w 0x10642a686f510c5 0x1c842db85db02da 0xcec383807f09f6 0x8cc27e88e30752)) (q (w 0xb4418182e30462 0x14fc5e88a2682db 0x192c35c441988d6 0xf3449283d90a16) (w 0xd841b283590636 0x170c2ea841906b6 0x2e3c168816d0b56 0xea41198231045a)))) (q (q (q (w 0x11402488e305c6 0x13ec0de81d50606 0x48c27e87070676 0xbc356807f043a) (w 0xc0c1ee82e282db 0x1240518a06837b 0x6f445489e510ee 0x13ec0b68707033e)) (q (w 0x27ac410416d843a 0x18144a683d912ae 0x11407e809f0c5e 0x3f640f88110092) (w 0xbac18489250859 0x85c0c282e31042 0x1c1c0a2852301fa 0x209427e8811005e))) (q (q (w 0x207c3d7807f0246 0x85c02440fd89f6 0x10e4184874705c6 0x3f40cf81bd0a1e) (w 0x1ab410e84fb02da 0x2044220881e81fb 0xf644f584f082db 0x210c35c850b135e)) (q (w 0x24940b6809f0332 0xc6c2878179008a 0x13ec07e82c5144a 0x48c27e8707028a) (w 0xbc356807f043a 0x1ae44d7814e81fb 0xfbc317884311f2 0x16ec23585d301fe))))))) (q (q (q (q (q (q (w 0x5424685db0842 0x23444d485350a72 0x23c16881d90c4a 0xcec29e83730652) (w 0x2494017827701fa 0x53e16484fb09fa 0x1c443958c170e35 0x56c3e4416d8e32)) (q (w 0x5b60b68171009e 0xe5c5da86df1419 0x5b423c84bf178e 0x204639835e82f3) (w 0x10f446f86130d02 0xe6c1ca84c908ee 0x27441ea850b0a1a 0x210c30a869d0d72))) (q (q (w 0x2b6c1f480930c66 0x206c3d687250e8a 0x5e43f48813102a 0xc3c49d8291043b) (w 0x13f4225814f02ea 0x27aa0a7c2c501fa 0x24ec304846507b2 0x20443e2815b061e)) (q (w 0x1562148c81f17fe 0x1f1414889250592 0xbc27d8527029e 0x53e07e84fd058a) (w 0x207c37d820f0cf5 0x2bda148c8110f8a 0x18dc14942d1841e 0x5e2149c2d10dba)))) (q (q (q (w 0xb1404f817f0dea 0x5b437a806285a3 0xb441498479013e 0x5b614882c50632) (w 0x138c03186f50439 0x205440d87c3013e 0xc64291829102da 0x1142938063858a)) (q (w 0x112c0a7816d8092 0x3f401784fb09fa 0x1bd44698536829f 0xb24147421d833e) (w 0x13ec0a7821d843a 0x87627d821c829f 0x18bc5fc82eb0df1 0xdcc0bf81d11862))) (q (q (w 0x249404783af03ba 0x1f120e8c4fb09fa 0x11b409f80d90ab2 0x2c7c312853908d6) (w 0x16b4146852703a2 0xa84073802f0b62 0x8740a782c501fa 0x5b427d84fd124a)) (q (w 0xbc27d84fd0896 0x18a06cc21d01fa 0x9741d380450ac6 0xc9c118823f011a) (w 0x62c0c783af038e 0x87406c830f0dea 0xa8400780eb01c2 0x13ec27e844b029e))))) (q (q (q (q (w 0xb1407e802f00fe 0x18c1888c7080c7 0x1fc341406380fe 0x2afc535865c81b3) (w 0x24c05d83bf0ad2 0x4fe43b8993052e 0x20443e2815b0c79 0x1f740ad849e829f)) (q (w 0x5b643b87bb0fae 0x206c36f849f1061 0x264c0b6813f038f 0x9ec13c8877029e) (w 0x2e3c40b413f84c6 0x1f0c3eb872514d6 0x1bdc24f41d1902a 0xd2c3e4404f809e))) (q (q (w 0x142c35d816d009e 0x8440e381d1097e 0x11942d3814e809f 0x19fc56f404f809e) (w 0x166438285550dba 0x209440f839707b2 0x9741068944829f 0x56c0a78605011e)) (q (w 0x207c3ec839705e2 0x53e40888250f8a 0xafc0a281c515c9 0x5b650f8a69072e) (w 0x5b43e4834b0fb9 0x142c35c86bb114e 0x237465f416d897e 0x71e28586bb171e)))) (q (q (q (w 0x2c0c0c680250ce9 0x1f0a012c1c50112 0x229c35e816d038e 0x7a0b6c50b0d72) (w 0x20b43b58701056a 0x1ed43fb88270f06 0x222416e83e70f96 0x53c0b683d90b32)) (q (w 0x94492813f009e 0x4fc291804f1352 0x143c4d4802482db 0x1224235402590ee) (w 0x14e41e48421022e 0x940b6840903fe 0x12427e807f027e 0x179435e41c789f6))) (q (q (w 0x243431788f911ba 0x249435581dd02fe 0x63c09b818c83a3 0x71c1d78a4f03a2) (w 0x8cc11f825d011e 0x1fc012816d0ace 0x12406c813f0676 0x13ec01780fd00c6)) (q (w 0x293c0b7402589fa 0x11ac08b81350266 0x1fc24485db0b56 0x13ec024802f0676) (w 0xc5c12c85350a72 0x36409f8025045e 0x18c07e802f09fa 0xbc29384fb0092)))))) (q (q (q (q (q (w 0x45e293813e804b 0xebc0e88a4f0889 0x8cc11f825d011e 0x149c0278567047a) (w 0x2da419d81170267 0x123c3eb411783be 0xa440bc87ad0e8a 0x149c04f8b690a46)) (q (w 0xbc27e8117008a 0x13ec031802501fa 0x111c1508b96822f 0x8fc0c88b0301f6) (w 0x13f4190804f047a 0x77c5b480fd00fe 0x27c13184fb004a 0x149c0318117107a))) (q (q (w 0x4cc022404f805e 0x77c08b8263009e 0xcec27d84fd16d2 0x9403180fd005e) (w 0x237462586d0809f 0x14b4105836f0a8e 0x3bc35d832f08d2 0x3ee5b68b37136e)) (q (w 0x20943e282fb0fb1 0x3ec27d84fd1022 0x11ac2db846d0b76 0x108406e80e101f7) (w 0x45e27e84fb0176 0x63c07580e501f5 0x2fc2cd80bb022e 0x159c03f81d11606)))) (q (q (q (w 0x14e429a823f047a 0x9741e484210812 0x26a407e80630466 0x13c01782790a4e) (w 0x66a07dc4fd09f6 0xefc31b8397071e 0x2afc2c684690dde 0x123c3a3411787ce)) (q (w 0x2ec08b87af0fb2 0x3ec58180bf0b36 0x97429a83c903a2 0x8f4119823f0812) (w 0x3f403f84fb0ace 0x149c4d4802500c6 0x13c017827909fa 0x5405f8b0281f7))) (q (q (w 0x1a4456e8ba5045e 0x165c2cc80890a6a 0x9e44d4833b0642 0x1b7c23485b4822f) (w 0x155450983d28267 0x4de122819a826b 0x5b63e1838f0fae 0x5b40b7c4bf05a5)) (q (w 0x53c0b6c133077e 0x13ec07d81170176 0x18c07e852300fe 0x13c13c8527004a) (w 0x17da07dc4fd005e 0x18ac33b881510fe 0x45e178810514fa 0x5e63a583750e89))))) (q (q (q (q (w 0x45c3d683750f65 0x45e1f382f102f2 0x5be3e1816f0f91 0x1f5c39e81050c55) (w 0xf9c0b781170f4a 0x41442486dc822f 0x1f3c418875115ee 0x1c020bcc81b0f72)) (q (w 0x205c4168105097e 0x45c3e587b50e9a 0x8cc246814f02f2 0x97c12e8535041a) (w 0x148c27d80fb011e 0x149c07e802500c6 0xbc27e804f04f2 0x148c293829081f7))) (q (q (w 0x5b40bd80ba820b 0x4142918527013e 0x13c07d80450d96 0x1b2c07e802f09fa) (w 0x1a0c27d8063004a 0x23c4022402580fe 0x98c027c08f013e 0x32fa05dc14d06a2)) (q (w 0xbc44e980bb1272 0x4fc5f88b1a8177 0x1f74022815b03fa 0x21e05d80870fae) (w 0x9641068c630385 0x13f40fe813f174a 0x11ec50c40bb89f6 0x1a5c15c80fb92fa)))) (q (q (q (w 0xbc405d804505e6 0x21c23c84bf0fae 0x13ec27e859f0896 0x3ec38d40878562) (w 0x1f240b7810d0f96 0xcec27e80870f86 0x20d2043c5270a46 0x97c5c7808f0266)) (q (w 0x11461c81fd027e 0x13f42cf80870af6 0x1b2c29382b109f6 0x4fc42c408789f6) (w 0xbc402281e103fa 0x1f143ec829102b6 0x149c0438811104a 0x13ec27e86cb01b2))) (q (q (w 0xe2c0bf40878a46 0x11ac09d818f0d56 0x8c411783650abe 0x2e9412c8015041a) (w 0x23c03985eb027e 0x2bcc2d685b1053a 0x149c61c81fd11b2 0x12419d807f09fa)) (q (w 0x94043811d09f6 0x9601780fd00c6 0x4d2017cadf0f85 0xbf43e74063872e) (w 0x62a03fc90d0eb2 0xb14023406d80da 0x3ac44840218042 0xf84621408781da))))))))) (q (q (q (q (q (q (q (q (w 0x27c205dc5090a1a 0x68c3d940d98d5e 0x3ae3da87570e32 0x11a042cc0d010a) (w 0x8e430e40fb8e9e 0x158c63b40fd846a 0x19dc45384a50722 0xb143ea80390646)) (q (w 0x200c1738145008e 0x8b413180fd0042 0x8e411a84d30972 0x1d3a07ec4fb160e) (w 0xfc62f41058b82 0x28ac05c81630a86 0xfac49086150d3a 0x1dc645403f84e6))) (q (q (w 0x4763a78020822f 0x2fe45ef413389f6 0x3f435480c8826b 0x1d3c023830b13d6) (w 0x13e428984fb0266 0x2c2c55d87608193 0xcec54b40fd813e 0x22fc288840c8277)) (q (w 0x32427c84e10276 0x4cc34180c989f6 0x4fe341874e8277 0x1c620a6c1af0869) (w 0xfea0a7c7a5035e 0x3ac5a3416d98a6 0x16b4219416f8b9e 0xa6c172417985c6)))) (q (q (q (w 0x5fe064813b0246 0x1e4c2728c710855 0x32418585f115c6 0x14a45cc418b8276) (w 0x48c0c5829b02fe 0x326064813b15c6 0x48e11b80c50515 0x4ee11d823117c1)) (q (w 0x26320bfc59f15a5 0x23620c5cb8f0786 0xb0a0d1c29d01ca 0x104c62e41c7942a) (w 0x1284011805f0822 0x229c5bc83d114d2 0x3052011c39711e6 0x8342b18b470b9e))) (q (q (w 0x1b9446788f30492 0x56c253405f8dde 0x786116878483a3 0x82e21786410e99) (w 0xeca108c00b16f9 0x876191831f04c6 0x201a122c26b13bd 0xa6c4bc8b2701da)) (q (w 0x7ec10b86c8851b 0x87c37184ac83f7 0x200a148c57510a6 0x210c149c74f01fa) (w 0xd3c27d80f90cee 0xa5e1628045058e 0x11215ac5cb0ec1 0x9400342bf8aa6))))) (q (q (q (q (w 0xb4627d87fa8587 0x9b42c782070495 0xb4e49f8506840f 0xc8c41a82730e61) (w 0x197c1ea42dd95be 0x2cca129c08f04a6 0x2bdc3c042e58d32 0x2ac20f1c1e303ce)) (q (w 0x79e11286c317de 0x6c2179c4f90091 0x10f218bc9eb0a92 0x24c17d406b80d6) (w 0xc860fe86c88633 0x14fc1e9854310c1 0xe4438e803707d6 0x8d4167827911c2))) (q (q (w 0x9641318865011e 0xc843ef81fd0fa6 0x962190c2c5044a 0x242c03b81fd059e) (w 0x2921a5c2c5116e 0xd2c007835184f2 0xd2e0fe890b04b2 0x7f40e188fb11d1)) (q (w 0x89c45b87d301d2 0x3a616288d90696 0xec59f8b6111d1 0x7f416288d901d2) (w 0x96451d89948077 0x23ba074c1fd058a 0x3a411682278472 0x11aa074c03b0a4e)))) (q (q (q (w 0xa921a5c5330bb2 0xec4858279075e 0x1a1c116832101d2 0xee162878d03fa) (w 0x2d7c1eb84fd16b5 0xd6c01d87dd03fa 0x3a6162878d055a 0x1f6437280db0fc5)) (q (w 0x3a427d88f30bda 0x8bc47485d5111e 0x23c1288b211772 0x150c3ee81fd0562) (w 0x1e3401d8529111a 0x6a432140e9858a 0xa96116825e84a3 0xb143c681fd01d2))) (q (q (w 0xb96172816281d3 0x9ec13c87df0e3a 0x242c12c808f04c6 0xab42a1835b01d2) (w 0x1e340fe8529111a 0x2ec2074c2c50076 0x27ac13d810b1302 0xb14074878d03fa)) (q (w 0x2eec4998a588643 0xdcc5bf87e286e7 0x24245dc8543045e 0x22dc51d80370a46) (w 0x7f412c8ba5041a 0x3a401d87dd0f1a 0x21da1bac2c50fbe 0x13f43ea8bf509f2)))))) (q (q (q (q (q (w 0x18dc4798b790fae 0x2ccc17286ef0dca 0x1c743ef83eb0a86 0x256415787e285cb) (w 0xd6c0b188f30dca 0x98c11a82e51212 0x1e34074803b0fba 0x1c7419087df07d6)) (q (w 0xfac1d78375058a 0xb1438e83210fbe 0xa96152890a855f 0xb143c681fd055e) (w 0xabc049871c855f 0x9e43c642af858a 0xd3a172c2af058a 0x18dc0cd819f030e))) (q (q (w 0x1f8c2b485570dba 0x8c45c78b7f0fbe 0x8343ee8233045e 0x3fc01d81a3011e) (w 0x148c46c80dd022a 0x22dc14e81c316be 0x1f4c12c8ba501d2 0xb944d481fd04be)) (q (w 0xee162878d055e 0x1a001c0030ea9 0x12f446f40dd96c2 0x6cc3a340e98976) (w 0x67c4f48328822b 0xc3c3a381150e7a 0x1d1c52181150e7a 0xabe16280fa8347)))) (q (q (q (w 0xca2172c5c11109 0x60e18382c50306 0x2c8c34a8057122d 0x160c11f83270db2) (w 0x31c40be81d916fe 0x60c064896b180e 0xabc16482e505c6 0x18dc4bb4057860e)) (q (w 0x11b428489cf0d8a 0x15c26b83c70bb6 0x31c42e0838d0972 0x60c0cf896b028a) (w 0xc1c15782c905ca 0x32447582c5008e 0x1e8a02bc2c5008e 0x11c2e78181041e))) (q (q (w 0x1e8c22d875682fb 0x7662dc80068307 0x1a172c891000d 0xb1c3ab43219136) (w 0x13ec01c85cf064f 0xdd6287834f034a 0xdd427d82c71195 0x1f8a1bac50f069e)) (q (w 0x13e406487d70096 0xea1c5c0250faa 0xe56465838f8162 0x943ad83750716) (w 0x11430687228717 0x23c04f80931016 0x11c4048b1b085a 0x52c02582fd098e))))) (q (q (q (q (w 0x1140fe82a48737 0xea6047809f054b 0x203c1d482191615 0x52c1cd805b08d2) (w 0x86606484f9004a 0x210c0cc880d03b9 0x206c1d489890cee 0x3241c58219168e)) (q (w 0x7761ba802509f2 0xea42b28457141d 0x2441cb875717f2 0x1d8c3b787690b9e) (w 0x941ba81dd0ec2 0x6620eec0c909f2 0x1fc1ba8a330752 0xa3409a80c90716))) (q (q (w 0x13e401281dd0a4e 0x2d1c02587568433 0x86402385cf00b6 0x941ba84f90192) (w 0x8e45aa829e8097 0x15c19d830b0bda 0x1cf210cc0c9004a 0x7041ca4115822a)) (q (w 0x290a0e0c025022a 0x60a14fc5011166 0x6045a3805b02fa 0x14040e041838b9e) (w 0x6cc1ca41c1853e 0x9428081c10592 0x15a452a869a804b 0x1ec26541c196f2)))) (q (q (q (w 0xcdc1d3807107f6 0xdcc3da439b87ea 0x173c0c0805b02fa 0xb4c4a38045008e) (w 0x3dc068806d0a46 0xb242a181dd14ca 0x13ec2e182c70bb6 0x146c28b851307b2)) (q (w 0x1b600780c909f2 0xd5427d85290a49 0xbb45cf893f173e 0x13ec07d417d973e) (w 0x164c16385db0b86 0x5f628b8b9f02fa 0x7761fc85931295 0x1e8a1b9c4fb0361))) (q (q (w 0x2d1c38c814f0632 0xb8c2e788cb00b6 0x32427c83730b5a 0x8b411a84fb008e) (w 0xb1c4b182c90bb6 0xece0be85170192 0x1ed43dc88e700c5 0xdc42e787ad0f66)) (q (w 0x16dc29185350542 0x13e427d80470a8a 0x1d3c031cb870192 0x2d721dfc4fb008e) (w 0xefc00580e501be 0x158c28d851707b2 0xe1420283c30772 0x634025808481bf))))))) (q (q (q (q (q (q (w 0xa2c2b1823501be 0x13e416485d5045a 0xee41e1851b0a26 0xecc1c28405078a) (w 0x216163817d03ba 0x37e27d82c701f5 0x1f7c39681111851 0x20f402f858f03f2)) (q (w 0x13ec02384f9013e 0x18c1d7825e81cb 0x149c29a80e5008a 0x10142a283c30772) (w 0x13e42a183850baa 0x18e08583d909f6 0x1ee40a782fb0f45 0x29942e787ad0f4a))) (q (q (w 0x32427c808f014a 0x39602584fb008e 0x251c07dcb03132d 0xd9c29f80e504ba) (w 0x146c2898353078a 0x7e627d894b0096 0x9744a3823101f5 0x7e41ac898101ca)) (q (w 0x252c025851b0a26 0x14fc4c0836681cb 0x39627d80e50406 0x173c465814f0645) (w 0x20f41ea86a10cfe 0xdc12f8045013e 0x13ec023853f06b6 0x1e940a7888a81f7)))) (q (q (q (w 0x92c2e788550e32 0x7fc022809f107a 0x18c07280fb03e6 0x5f41ec80df0216) (w 0xb1c02380850592 0x5b4023406389f6 0x1b40b9408589f6 0x64420e830900e6)) (q (w 0x170c07b84490312 0xe6c0448a49010a 0x37c16382c90096 0x146c28984f900c6) (w 0x60c022406d8a2e 0x344117853504b2 0xa0c37a89a70652 0x1b428d80470596))) (q (q (w 0x13e427d85db0192 0x82c3ef40858a2e 0xc744b087d681a3 0x1b9433f88f307a6) (w 0x32427c87ab0dde 0x1d340d582b881bf 0x13e41d480df0fbe 0x11416282b10b3e)) (q (w 0xbac11a822f090e 0x176c2a1806d07b2 0x11740ce40e58a2e 0x18dc47986450752) (w 0x3243d586ef0dca 0x3de27d8021058a 0x205c3e583a9194d 0x98c02280f7105a))))) (q (q (q (q (w 0x5cc1b187fd052a 0x2c0c0c6814500e6 0x144c1ec84f901ca 0x3242c2806d0a36) (w 0x176c2a183ff07ea 0xb1402580890a2e 0x30d421f819080e7 0x12c04480730612)) (q (w 0x144c2e18085058a 0x17544a540738a36 0x1ce03983fb071a 0x2403e8227070d) (w 0x29245de86a500e2 0x1b428d84f900e6 0x634110817280e7 0x2e7a042cb030482))) (q (q (w 0x3ee03980f7927e 0x13e407d85270a89 0xca4025416d89f6 0x231c1678927010a) (w 0x13e41e183b9078a 0x632042c51b0a26 0xb3c11b8bbd00f6 0x1ee28d851309f2)) (q (w 0x5ce18483030095 0x5e627c821f02f2 0x10120bec1dd14b9 0x170c042817d06f6) (w 0x216039816d0baa 0x4ec1698b9f14c5 0x13e402582cb051a 0x1b428d851309f6)))) (q (q (q (w 0x176a09dc17300e6 0x5b628b83730b5a 0x150c278805f0b1d 0x5b446089a3013e) (w 0x8dc13b8a63008a 0xca40238b9f04c6 0x4ec1628a57037a 0xf6406484fb02e6)) (q (w 0x1cc036851b0a26 0x17e27c8085074a 0xc3c194823714c5 0x173c07587ac8277) (w 0x146c28983f90276 0x1b427d802109f2 0x1cc07b82c51946 0xfe2075c05f010a))) (q (q (w 0x41c2b640f7899e 0x1cac41687dd0277 0x24c55a416d8e96 0xea40e0417d84a2) (w 0x1cc4396871d05e2 0x5320c1c0c90e36 0x1d3439e82f102b6 0x5f20cec73b0ea2)) (q (w 0x3240c1819d020e 0x298a0c1c4fb0042 0x10141e183c501ca 0x145c28985db070a) (w 0x39607b806d0a36 0x31d43928c97102d 0x16ec0c187d71036 0x3ec07b816d01ca)))))) (q (q (q (q (q (w 0xf64075804b0596 0x13e4042807300da 0x13ec02f80210192 0x14a2039c13300bf) (w 0x1c1c2a481b10522 0x13e4005829906ce 0xfcc064838309f6 0x2e3c2ba8528810b)) (q (w 0xc2453140e58a4a 0x13c452f88e881d7 0x231c2a180eb1346 0x20f44b183b9078a) (w 0xf6427d8b9f080a 0x1b428d85170a26 0x324022838309f2 0x1d42238b3a81d7))) (q (q (w 0x164c17382e30bb6 0x7741168237046a 0x13e4075808501ca 0x145c28d851309f6) (w 0x292042c0c90706 0x9ec576825904ae 0x242a075c21703f6 0xee446381fd0cd6)) (q (w 0x13ec10b80eb080a 0xb2c04280c90706 0xabc02f806d00e6 0x11a039c05f09f6) (w 0x1a943fe40858b96 0x13ec15740eb977a 0x34440540f780be 0x1a8c33480df0e0e)))) (q (q (q (w 0x2c8402280ab0a86 0x18d424381b10ade 0x146c1ec84fb09f2 0xfd406485850596) (w 0x8bc11a82eb07fe 0xe418f40df811e 0xbac33e874f11d2 0xc443d854081f7)) (q (w 0x8d407d80df0186 0x14a428d84fb0476 0x37e63082948063 0x30c11882e30239) (w 0x146c27d887b0576 0x1141a782928187 0xb0416f836281f7 0x6341208387005a))) (q (q (w 0x144c27c80890686 0x211407d41338a36 0x30c09980f981f2 0x13ec27c80df008a) (w 0xfd406485850a36 0x2c8405540c387fe 0x85c08e40df8a52 0x30bc12084fb01be)) (q (w 0x161416580c3017a 0x3dc01883ff07ea 0x17c064838300e6 0x154c40540bd80da) (w 0x150c3a788e90072 0x298c0c884470bb6 0x145c28983d909f6 0x3e4061c06d0a36))))) (q (q (q (q (w 0x2f40608279008a 0xe0c27d84f90062 0x1cc1ff80c900be 0xc603680f70596) (w 0xb3c03d8bd90239 0x13ec27c822d046a 0xa5c04480c280f7 0xb2c1ff80c9008a)) (q (w 0x3dc03d80eb124e 0x13e428d806d00be 0x121a039c0730062 0xc403d80730436) (w 0x3dc02f806d0596 0x8dc11a8a628063 0x1b618c872c80bf 0x1ce0d781ab0e21))) (q (q (w 0x1ee010828d008d 0x1a05ec2f105ad 0x16cc00340c191de 0x37e2db80068187) (w 0x1a075c527000d 0x167c29440f790f2 0x3ee2d6800681f3 0x109a08ec5ab000d)) (q (w 0x170400341338b3e 0x64620d80068307 0x1a0cec41d000d 0xa6c00341af8846) (w 0x6f62e180068363 0x258a0e0c29d000d 0x278c00341dd8b3e 0x82e4b3800683f3)))) (q (q (q (w 0x1a110ca19000d 0x214c0034227927e 0x9064b780068477 0x2b4212bca09000d) (w 0x151400342778b3e 0xa462cf8ac28517 0x1a149c41f000d 0x270c00342959492)) (q (w 0xa6e4b68006852f 0x1a14ecbe1000d 0x30d400342af96fe 0xb3e58880068573) (w 0x1a169c461000d 0x2bc00342d7964e 0xc0e52d8006815f 0x1a18cca4b000d))) (q (q (w 0x3234003431d8e1e 0x1a603480068687 0x1a1b3ca25000d 0x28d40034373938e) (w 0xe0e651800686f7 0x29421c2c5af000d 0x25a400343878b3e 0xe962cf8ae68737)) (q (w 0x1a1c6c38d000d 0xc5400343b391fe 0xee64558006862b 0x1a1dfc689000d) (w 0x20c003417b82f6 0x42e08580068107 0x1a1e1c415000d 0xfc400343c5900e)))))))) (q (q (q (q (q (q (w 0xdae1b58006878f 0x1a1e4c59f16c5 0x1a0c00343cd937e 0x21e043800687a3) (w 0x842096c12d000d 0xa3400342118b3e 0xe2e1c58006851b 0x1a025c04b000d)) (q (w 0x9400342198432 0x5ce0b98006804b 0x3920bcc179000d 0x1ec00340e58b3e) (w 0x1ee0188520800f 0x2dda151c09f0545 0x1b04479802306de 0x1ee428585690d72))) (q (q (w 0x1ebc3d687b50f66 0xf762e687a70ee6 0x13ca1f7c3e71369 0x1eca1f8c48109fa) (w 0x142435c88a712ba 0x1eb446383f388da 0x1ebc0da83f109b6 0x2b2424087390776)) (q (w 0x1d5c3d484b90912 0xf2610b83c88777 0x29841f8c4fd0f59 0x2a4c35c85a3114e) (w 0x1ee417e84d11686 0xa3c3ab846d0792 0xa3e24087af0912 0xc1c45282330749)))) (q (q (q (w 0xa3c0ea87a487eb 0x62c3da428f8f52 0x1e944618c2304c6 0x1b1433f82eb060e) (w 0x15dc1f943078a12 0x1eb426083070be2 0x1141dd846d09fa 0x6d43d48ac9051e)) (q (w 0x122439c84810f5e 0x2ca402243078eae 0x2d0c362863707e2 0x1ebc0da83070f72) (w 0x11b424484810e72 0x1eba147c28f0eae 0x13041f843078902 0x2af428443bb8eae))) (q (q (w 0xbbc23681bb0776 0xc1c14787a30eae 0x62c13f8bfc860f 0x13f40f287ac84ff) (w 0x1ecc07c827f0f6a 0x1ebc0da828f0f46 0x1ea456487570902 0x158a13fc3070f4a)) (q (w 0xb640eb820d0722 0x1b1435c860b114e 0x2b1426085a90a12 0x11b42bb83f102a2) (w 0x1ebc0da828f0f46 0x1ea456487570902 0x1694644415184fe 0x13443628a930c16))))) (q (q (q (q (w 0x5443dc82f71686 0x1e8c3ab846d036a 0x54624087af051e 0x2140a884890e71) (w 0x6d6240808482a3 0x298a0ebc4890109 0x11ec27685f10796 0x11213fc30d1592)) (q (w 0x1ed41c88c2311ce 0x1e942d185e915f6 0xbac18281530bca 0x2374362867f097e) (w 0x1e920a9cc7f0d76 0x6b40d987390592 0xc1e239899a851f 0xa3c3d7430d951e))) (q (q (w 0xb2439c428f8192 0x1e920d0c7570342 0x6863ab81a1034a 0x53a0d2c7950f49) (w 0x67c469414f8592 0x69602481a50342 0x3ec3d188e30155 0x2b042ed86d70056)) (q (w 0x15342b483970246 0x30453c87b300a6 0x8b424a85cb0a42 0x1ea42c382350472) (w 0xc414787b9033e 0x13ec02384f90f5a 0x6840a7828304c6 0xae0d28789013e)))) (q (q (q (w 0x1ed2029c0ed170d 0x9e40a7802b050e 0xc40a78141029e 0x6840cf87a9034a) (w 0x1e9437a87188057 0x1ce40d081ab0352 0x1ea42d0402b8056 0x3ee46982ca81db)) (q (w 0x9e401881cd01da 0x124c04589a48283 0xc40e684950922 0xbac19487a4829f) (w 0x237433b85e310d2 0x1ce4547862f1086 0x15342ed85bb01da 0x1ed425c84fb008e))) (q (q (w 0x53c2908a79069a 0x3243dc81410f12 0x1ea401881cd0056 0x1ecc102809081db) (w 0x2b04075814f8506 0x1ea42908a790a9a 0x1e2407680310056 0x1eb406487b90282)) (q (w 0x13ec02381cd09f2 0x8341dc814e8343 0x12542498c0900c2 0x27c07682630342) (w 0xac3d481410f12 0x13e43d684fb008e 0x11c2e580c90f72 0x13ec02340ed89f6)))))) (q (q (w 0x13e43d641418b96 0x536178814d02b6 0x1c640a680c90f71 0x234531414d81da) (w 0x1254249848b061e 0x1e940e787a900f6 0x115c502408d829a 0x1a40ad804704fa)) (w 0x23425c84d50f5a 0xac3da812f07d6 0x3b438c87a30282 0x11b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282282671080314557490545213454),(2,3874194599633979097127),(3,1017933376915390550),(11,10552798666438186573843),(12,3568508561317665567577734331330720945796202506),(15,309515236545801054768156917789),(16,14362820694),(17,8376919924859335808025885948788770),(18,7651205153),(21,12214255649),(23,96722109187324727548977184),(24,1843409),(28,14362001441),(29,12281446446),(31,8620558934520489934477180711084046),(34,1425454),(35,14362787926),(36,15033811097),(37,123707944304754),(38,6161505280986202767374),(39,12282363919),(41,123709286932635),(42,11806790008317904691232),(43,139102583791803),(44,120409073991837),(45,138552827887740),(47,8117522252870723018904),(48,1771099123350495215630),(49,123709085130896),(52,121510666362994),(53,16617317561419301641822431885672923142),(54,594254744798679130219664072736),(57,83572547919905),(58,1135009922716950667),(61,123709823844512),(63,1135009371148263485),(65,134155587002482),(66,14362787955),(67,139098623991922),(70,8855450567563539619894),(72,7084112724291507142688),(75,14942159963120948363279),(77,36835787227150),(83,11678122127),(84,1062978719844090060),(87,139103992987762),(88,1008911881928704047),(90,45199187740554295383354310704821780488),(93,1010265462141132823407404531744),(94,11585118263981107396634),(96,129758144053362),(97,134155586912370),(100,2072801),(103,842273747042017427),(104,708174246064059604523383914583),(105,1597552),(107,129207784546445),(108,1562799104315334681),(109,13577366650333239771233),(110,129205905178738),(111,134154512908402),(114,1085485171363676275),(116,117269494288334069109948482),(117,15772442738),(118,1013409982253768758),(119,4169401058205423108110),(120,16616891588724640790009755555990806549),(123,7158178972145177116786),(124,15705333875),(125,819751350187565208),(126,86446092011554644540383264),(130,16980549719),(132,123155570753590),(133,16175079538),(134,563008783803703313),(135,1657386792527667271),(137,139104395919573),(138,1008911879848075288),(139,121510666264719),(141,12215058497),(142,134705409843314),(143,8855405529915917942896),(145,594274090083949449775426945160),(148,130869503854043088608698382),(150,1058465770944675954),(151,100065222246415),(152,1950120765420855328),(153,981901281160478835),(154,119859250954267),(155,4611978784840907669518),(156,4612122917624860860448),(157,508954591010955281),(158,1022417731935420554),(159,16980344919),(160,15100985459),(161,508942495175229472),(168,977381185167450166),(169,257284543788418249606955007266481326440480),(174,12765709902292852555850),(177,1504264402646474766),(182,72544183117878947555917911),(183,594281949061174274281950019671),(184,53332488175633),(185,123707743232114),(188,1103511116423061618),(189,1085473075527557234),(190,3948013103322077773841),(191,1135039611745673331),(192,128657223237738),(193,16980549746),(194,16174768303),(197,16174915760),(200,120410819158130),(201,129206173786266),(206,117112149532786),(209,123155503128600),(215,120410684416114),(216,102816619585650),(218,123709622239347),(219,11806208973588706598929),(222,16443416690),(223,1008911879848984609),(224,100617327632498),(225,64986920965243517535568010),(227,389299645075115024828657456275669410496522),(232,1558295504352788539),(233,102816082436235),(234,106665581437103),(235,119309226680435),(236,124258908258418),(238,1135034663943438451),(240,936842740469186696),(241,199027308847139),(242,34156102444244243623182365),(243,129207784399023),(248,1819509228529057826),(250,13355929156955450859567),(251,123155570753623),(252,139104060407922),(253,1085470326815842439),(259,7464818142250168895203232654172174),(260,1080987068421505057),(261,842273746773524594),(264,6863013050369096867955),(265,1342130966160039946),(266,1342130966965346314),(268,9335151504413232119922),(270,11806979150154056605728),(272,132505648406642),(273,1080966727188471920),(275,132506252386418),(276,129207784398987),(285,129208187142258),(288,124259646742642),(290,279805884528870633537433624608),(291,7017998479299053705291418459914246),(296,157231840673809),(297,12323469973670054715472),(299,124259109585010),(301,129758144315567),(304,132506923516079),(307,124832733753510080094265358),(315,1135039612081340531),(318,3394610782210772647950),(319,626463252037090265569577640088),(325,9003029041347177382002),(326,8338910223695779127410),(328,6863013045421294633075),(329,1099007516862759026),(330,15772237938),(331,1058473470143823986),(333,1099002566443196530),(334,846779546565165170),(335,106113073422369),(337,91282754872004460325232678),(338,12282085422),(339,1558304301049856059),(342,124258102993071),(343,139104060145778),(345,247614909629780805311978291224),(346,117658214096924),(348,1098993770350174322),(351,6419975901588790714400),(353,1761394),(359,8338874179505261527154),(360,131955824918609),(361,9335115471219039158386),(363,8338910223695174844530),(366,96723363809126563359186976),(368,1008923976825790611),(370,139102315233394),(374,16175161520),(377,14698266777),(378,37783212016547850265255962),(380,8670987648018525937810),(381,4612095881731566206990),(384,1950094375933706257),(385,129206173646962),(387,10588867995307262345241),(390,3579060207450853736473),(393,134705342496942),(394,1058469620040982642),(395,16175087830),(396,1139540462795112562),(397,1022419930287661190),(398,1017933924591100018),(400,842266599142613106),(402,132506990485670),(403,85772175065116),(417,124255217016946),(421,1049463522177204374),(423,105563586494497),(424,797233350909706374),(430,1053921483749416976),(431,1468220762355195910),(433,119859250946183),(435,968376736503881842),(437,896319142465953906),(440,12550717455),(441,846779546564911218),(442,12886179873),(444,936852637080494216),(445,58639839069354975934070898),(449,107214867447922),(450,1058461923124076658),(451,1135039611745755251),(452,119310502117542),(453,105563586183232),(454,16376160370),(455,123158188712000),(458,123159665180736),(461,842273747041992818),(462,1360184397399375886),(466,846779546498056307),(467,119860459298954),(468,1499151),(470,1085484072456175761),(471,9866182799),(472,517249969260297448407461202620828797698114),(473,139103791939698),(474,37480722275694266527842370),(475,623992510003897268199158448142),(478,129207784546474),(479,846779546565034098),(480,1360149214235320362),(481,6899906522572792053874),(482,102816619380850),(483,842273745229897842),(484,1139513522277179507),(486,124259109847154),(488,16980344946),(494,41875550224953372672428192123352383520),(497,12986944724889504055321),(502,132506923630737),(503,4169401058205691854880),(506,9335043399330477555827),(508,1085491219483205826),(512,6494042131851683963022),(513,72543814282076662012780625),(515,131956429430928),(516,15906234534),(519,124259176734895),(523,7933050323380293140618),(530,981902380739747986),(532,86447494099214436525146126),(534,37783101309053563839152154),(535,1080983769819512859),(539,124258304254087),(541,1288077326143430681),(542,123314123386405014953541657),(545,9335115465721481019580),(546,56825417187140972361957516),(551,1135036860281618544),(553,72539681625894416395173928),(556,123708011667601),(564,1135035763588563019),(575,127556637876270),(577,175926223003677),(578,129207784415407),(579,100617126535338),(582,132506721837198),(587,119310703411353),(609,8855279414832968810608),(610,86447051503473951885164656),(615,1974467),(620,16980222109),(629,103916131180714),(631,100954161428872561898864654),(634,199027308986435),(642,127558517178568),(658,132506319503560),(661,4169401058205087686688),(675,197919140020264),(677,16174940361),(681,4169432579004432769056),(693,34156139369260887371538464),(695,124259176595599),(701,5111746641951926421105099669889056),(702,139104395854029),(708,132506319528150),(712,132505580798103),(714,129758144512189),(718,1085497268139327633),(734,4169401058203879604246),(735,1675403390463148084),(738,986391134678147211),(740,86443952171191957635432465),(744,96722330575308749361905696),(752,102816082534554),(755,1085474175442182319),(756,72842392754699580916334624),(761,846779546028187787),(762,14351864145614343323654),(765,222849156487367541195838472207),(766,96218407903247),(767,14942159955973048975366),(768,15089733908562725388294),(769,1842027226665910306),(770,579423646274669193570778562574),(771,3394610782212584554510),(773,3547451),(775,7564079388915934544008),(776,2957581),(777,3350797),(778,3481873),(779,3547409),(780,3350805),(781,129204361502862),(783,3449113),(784,3547417),(785,1734183115005916004366),(787,37783101309056310470508573),(788,3416349),(790,1139539912770936989),(794,3514655),(795,3547423),(796,139100771664026),(797,16174678187),(799,14499591248083033849922),(801,157232310435857),(802,183623811121199),(803,139100771532939),(804,3186987),(807,3350827),(808,8744747586220979339412),(810,3481903),(812,66498779342142890883367052),(813,3350833),(817,436899197002948622),(818,1585320401255899168),(823,129207784136843),(824,55012581810496695578968118),(825,3350845),(826,124804368777350),(828,1058448728514502791),(831,3547457),(832,3187015),(834,222108999925814),(835,129204428857510),(837,14942313105852063088706),(838,65289410557456870878118033),(839,80273610948675),(846,3481935),(847,3514703),(851,1080944184179867760),(857,8117414155484147122321),(859,1053922586415644778),(862,104581381609640745281486940),(864,4169450606599229636640),(865,129207784415402),(867,292766963275612182),(869,123158188458017),(870,157233317101590),(879,1135026965348057115),(880,76473228961166529441972362),(884,1139532216458084546),(885,53332219740177),(890,12953297041),(895,1441187618846146589),(899,12550815898),(900,109412398870107955571154991),(907,1558304301452582941),(919,5608458770086332391440),(923,111225787599529898595065903),(950,117660630016064),(952,16175079625),(971,157240564908046),(972,1288077325875019790),(975,8855446079355061403737),(987,9298239982621621100591),(998,333304858486767638),(1008,8265006121920630620221),(1021,131956428898385),(1055,1504264404458881094),(1057,3383583),(1061,1288079525166710806),(1062,238048629882912),(1063,157784281055264),(1067,1585320401054597185),(1071,119311240405195),(1074,1058448728514674830),(1075,103366643761179),(1077,8855419025868775497821),(1078,132506721984672),(1080,1288079525166710798),(1082,11142315338119512449038),(1085,109962371203209),(1090,16980541611),(1092,1080983763846643793),(1094,127558516924591),(1097,2398346971950310670350),(1099,134156593594569),(1100,963850593868234838),(1102,3514721),(1103,4169401060404110942240),(1104,1445708812874547232),(1107,3383643),(1110,3416379),(1112,981864992377716826),(1114,1134987379708313724),(1115,864771402066083904),(1116,1008886590141939808),(1117,837749804301860922),(1118,986403777450582091),(1123,129206375235771),(1125,117660630564928),(1126,819735405792378934),(1127,3547439),(1129,106114617442461),(1131,463043377573595008880301309966),(1132,100617260753046),(1133,1288061931168702478),(1134,3416445),(1135,14315123807345938333762),(1141,123157516910679),(1142,123155772473377),(1144,100617126535310),(1145,3383631),(1146,3579064711052293046286),(1147,3579064711052024610830),(1148,3416411),(1150,1139531114865975474),(1155,8855491099955487432747),(1156,127556637876399),(1157,100617059385486),(1161,1597606),(1162,292760366205812750),(1164,1008926173768187931),(1167,132505715417264),(1168,3481969),(1172,3383659),(1185,58639839069354975732777094),(1187,12685009038),(1190,3416427),(1191,139102985756733),(1192,1974461),(1193,1080959577744744497),(1195,13356005721448725102683),(1196,13577366650333239574576),(1197,7084252354570109820987),(1199,1414234198319259674),(1202,106695673137442950270910544),(1208,103366643802266),(1210,563003285641371677),(1211,1288077324331466777),(1214,132505379815569),(1215,128105319366710),(1219,16980541660),(1221,13356005721448725102666),(1222,16174940336),(1225,131951059804241),(1227,873794546454290578),(1228,8892375597952794116272),(1230,3579064711049474424846),(1232,1288061931168702486),(1234,62871522110311706454532236),(1236,96768768483463),(1238,13577312604388260847663),(1239,1585329197751697440),(1244,3579064711049474424854),(1245,1657386792527921249),(1250,127556637876359),(1253,1585381974309830688),(1254,1589839395724034140),(1255,100065759387672),(1256,1504255606821888014),(1257,72842392754699580916326432),(1261,16376537304),(1262,1562802403186180128),(1263,34155991763778153507848224),(1264,1288077325875019802),(1266,105563317608481),(1269,1974480),(1270,34155991763778151293124625),(1273,1508759207657734176),(1279,16175169744),(1280,157232310468625),(1281,360326455244308494),(1283,102816082436238),(1287,333304857480085518),(1288,1292583126337929242),(1291,1878069771875614780),(1293,106114684526737),(1294,3579082725450198679584),(1295,1558314197728321565),(1303,1441249191900184608),(1307,238048629981216),(1311,3394610782210772647958),(1314,106397794988025603334340622),(1315,1139544860908806301),(1319,7158129430352400441490),(1327,4169432579004432777248),(1330,12550643851),(1331,139103993299101),(1332,1558304301117038618),(1335,15089733922307694616582),(1336,1139532215182966941),(1337,1441220604597805088),(1339,14942272563556993163270),(1340,1013431425616593053),(1341,1441187618846318624),(1343,14020088509751939129436),(1345,15168364745),(1346,175933739245600),(1347,7896048723000072126550),(1348,1134992874514653270),(1349,124259243843719),(1351,1288077325338148889),(1352,1058470171944280203),(1356,15168250022),(1359,122105197422654854925770786),(1361,3579082725447983906838),(1362,1139543212648243401),(1363,139104395854000),(1364,139100771729547),(1365,9335070435773527982274),(1366,111233498847462765615251470),(1367,100067437764751),(1372,995415927595483293),(1376,127558516916398),(1379,139104127246514),(1380,119311441690818),(1388,1058449279075868826),(1391,1441220604597854240),(1396,8043483056850581823504),(1397,9298239962829606887517),(1399,842273746773524627),(1401,11745411214),(1402,1085463728604979342),(1403,1630361895557619754),(1404,1589821252104241226),(1406,1058470171877130378),(1407,4169401058205691666464),(1408,62871485144761566481203340),(1413,1288079523354746894),(1414,9298122867041077305433),(1415,1008921229120831632),(1418,1017922379652120710),(1419,15772434634),(1422,1139544862049919163),(1425,119857237680263),(1426,16175087782),(1432,56220363783318729667117082),(1435,4169401058205691543566),(1439,968374537145409671),(1440,123159664394295),(1441,12987070831177165439005),(1443,119861130215514),(1450,873801694353686703),(1452,824256600088977543),(1455,124259176595590),(1458,995415378779332754),(1462,1585329197751664672),(1463,123159598211216),(1464,8892375602350840627376),(1467,1504261105521393734),(1468,1504261105521393678),(1472,15167963241),(1473,8670987648018593210506),(1474,1135028616763613340),(1475,123709286932626),(1477,226503757791264),(1478,8855139800492855271457),(1479,16175169712),(1480,1139543211574313147),(1484,124258304319667),(1490,96768768655499),(1494,4612208486566060097565),(1496,8892339564756923187344),(1498,1134986279256858705),(1499,702640713217220636),(1508,134700376170642),(1509,123159664549984),(1513,139104395952285),(1517,123615100178949695544115210),(1518,102815746990234),(1529,66195846802871445708161179),(1534,132506319241390),(1537,96218407903275),(1538,9298239962829606625341),(1539,16980517057),(1540,117659959230487),(1543,123157517066336),(1545,963872585039691799),(1546,100953939833753197487767566),(1551,183623408468015),(1555,9297861653862831333457),(1563,8855401009271242760281),(1564,15906300079),(1568,132503701766289),(1569,123315045737123898500644930),(1570,7084207325725359611937),(1571,102264849514550),(1574,1589806405744066577),(1578,7895909108658951888924),(1579,64683287418149527574257753),(1581,1837515931799576582),(1582,212947450041573385342862573574),(1585,6604497381672117297194),(1598,7158178974346951868550),(1599,12987070831177367224352),(1600,139104396075184),(1601,1414163272303001629),(1603,138548129792015),(1605,121510666264714),(1608,102816082608270),(1616,30908242657111673064529238687224348704),(1620,85771570872335),(1621,1558296054712647739),(1622,3394610782212584636438),(1632,107215268880409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088313 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234165806313d5 0xa145b8406381da 0x1ea403182270a92 0x1a2031c08d0282) (w 0x125403d406989aa 0x1a40488046811b 0xb340a0802b0592 0x23427487b900c6)) (q (w 0x2b02046c4f90f5a 0x1534075814d83ce 0xfac604817d0f66 0x18c3d48a7900d2) (w 0x5043da87390e32 0xf4c1c8829480d3 0x18cc0be869d0f66 0x3024321809307d6))) (q (q (w 0x1ed4034807b0902 0x1eb407687190056 0x23439c814109f2 0x244142898c80d3) (w 0xac06480310f72 0x1eb427d8047059a 0x1a403dc06309f2 0x18c0c18a4680d3)) (q (w 0x2443dc408d8282 0xac27c87ad011a 0x11c0e78063059a 0xfa046c06909f6) (w 0x18cc53c851d0a3e 0x13ec6048643011a 0x1e9403d87b5025e 0x1c6403481cf0392)))) (q (q (q (w 0xfe01587a901da 0x1a62a783fd0b39 0x15fc0348a7117a5 0x4462287ee80d3) (w 0x172c01c407b801a 0x3b62a683b2811b 0x7620a0c37d0711 0x2a9444b414f81c6)) (q (w 0x5f62b882d30306 0x68607c8bfd0f69 0x1ea42e58ac9008d 0x73e27e8084834b) (w 0x79e1f3857d0f69 0x1ae404a88cf04cd 0xfdc28687190d8a 0x15cc13189ff07b2))) (q (q (w 0x1ed44bf81a10316 0x6d43d7802b08da 0x92a0d0c789034a 0x150c29f81f3013e) (w 0xf9c3c4826313be 0xac5b686c5119e 0x9ac50d87a4840b 0x27c29f81f30496)) (q (w 0x1b144678789040a 0x1912102c02b16da 0x101c2ec820506b6 0xf9c2c3878902a2) (w 0x1ebc5b686b911e6 0x11b401581a1036a 0x31443d853e840b 0x21ec06640c59602))))) (q (q (q (q (w 0x3bc1ad853f155e 0x1e92062c0c5011e 0x176406281cb0262 0x2db436283530116) (w 0x81a045c46d0056 0xddc02e80810c22 0x25405b80b913a2 0x22c38c89ed04da)) (q (w 0x185c4798921040a 0x1b1435c86bf119e 0xac23683e716da 0x6d43d7815102ea) (w 0x12243c481a50756 0x1760d085cb008e 0x1eca040c4ed07e9 0x434045c14515b2))) (q (q (w 0x1ee427e87ad0dd6 0x72c18287190102 0x19e418d40818f5e 0x25fa04acb8315b2) (w 0x3e429d854301b6 0x17cc49080950f66 0xac63f81530d7e 0xf243dc40958f5a)) (q (w 0x11b427e8463012a 0x1740da87af02a2 0x2de140818a812b 0x1264040809503bd) (w 0xd4c0da815108da 0x75c02e81a506ae 0x4340a9808a8103 0x1ee43d687190dd6)))) (q (q (q (w 0x122413f84fd012a 0x1ea4015846d010a 0x1740da87af02a2 0x59446640818102) (w 0x253c16a408b82c2 0x129c1f785a9021e 0x1ae445386c50c16 0x2565b686bf1242)) (q (w 0x15dc2f8895f0ac5 0x2541c883970f66 0x12e425f80e90f72 0x182c3d187a70f62) (w 0x2560158b6d0d8a 0x29a42d4821305b1 0x17fc32680951956 0x40430588a70bea))) (q (q (w 0x2db44dc86c50d72 0x26405b87b507ce 0x1e9c3b9812f013a 0x122439c815b0056) (w 0x90c04087a3010a 0x11b40da87af034a 0x79c3dc405d80ba 0x210c1ec86b918fe)) (q (w 0x56c02e8871133a 0x6d43d7802b08da 0x17604087a3034a 0x17602e81cf0f59) (w 0x142a040c2811319 0x20943988bb50372 0x2de2e58742812b 0x15ba05cc72f0e4d)))))) (q (q (q (q (q (w 0x96412f822501f2 0xf644c687fa818b 0x247c5d8898c819b 0x43608b85f081b7) (w 0x45e1ec89eb0805 0x4c6292858902fd 0x5461aa854d03b9 0x54e03f895b0fc5)) (q (w 0x28420b2caf90a15 0x1eea0bac84b02b6 0x1e8a03fc15300fe 0x2d920a9c7ad02ea) (w 0x13ec0244175895e 0x195c34f8c1e82ff 0x26a0c5c32f065a 0x21d43de8639028a))) (q (q (w 0x26e0c58249041a 0x66c2c582b70009 0x1b7449486370dca 0x26c3ff85691316) (w 0xccc197818b0496 0x161a0833d067e 0x173416185cf0fc9 0xcc419781d08137)) (q (w 0xcc4197815c8317 0xf9c0dd89f282bb 0x137c3f6875d107e 0xcbc19684b909a6) (w 0x15543ff856703f2 0xb143e883331316 0x1a6c4a6809b0f4e 0xcbc27c87ed107e)))) (q (q (q (w 0x6441e641a1865a 0x1a3c1008a9906b2 0xc7458b839f0746 0xcac0d087f301d6) (w 0x6463fb809b0f4e 0x1f320d0c57504b5 0x1e3c179873f020e 0x121a0d2c32f065a)) (q (w 0x1f940d2827b0c76 0x1f440d981910586 0x1fb404d87a7058a 0x12fc4ee419189f2) (w 0xf643f681bf02ba 0xb1c4f5810b12fa 0x152411083b30ffe 0x26c3d382c50656))) (q (q (w 0x5920d2c1910fd2 0x1d720b2c331065e 0x12fc26087ff17a6 0x6d60c887e90972) (w 0x1f440da81b302c9 0x1fa404d87a7058a 0x122c1fc41658322 0x5920d2c1a50656)) (q (w 0x27ac0d287ed07b2 0x1a7c1d483d682cb 0x3ac3f9898b0db6 0x1e9c199832f065a) (w 0x6960b287f70136 0x1ffc0dac0c909fd 0x1e9c161828d034a 0x2f20d2c1910136))))) (q (q (q (q (w 0x32448587ff041a 0x182c0ad82c50fa2 0x1fdc41f87ed0d6a 0x1a7460f878f02ca) (w 0x6443f4818b0d62 0xcbc19681a50f7a 0x62a05ec09b0f4e 0x23c1eb869b11f2)) (q (w 0x1fa40d287bd017a 0x2f6197832d0322 0x320a0b2c5cb0fc9 0x13f43f2418b85de) (w 0x1ffa0c8c0bd0b96 0x9ac0ae87f71902 0x1a6c42688f904c6 0xcbc1968c1f0d42))) (q (q (w 0x1fb416287d10366 0x6443f4809b0f4e 0x6cc135800482bb 0x26c3d382c50fa2) (w 0xe745c740058fda 0x13d4592856703e6 0x14467894d0fee 0x307c04f86a10d36)) (q (w 0xcb40ae87f301f2 0x163a002c0bd065e 0x2534372855b1806 0x20fc1f3869b11e6) (w 0xcbc1968b250fee 0x150c0fe87ed0666 0x2f42a880f9111a 0x143c7809b0f4e)))) (q (q (q (w 0xc8c2fe819a82bb 0x1c7a0c8c67f0c6e 0x24c04787f715ea 0xcb435083d7107e) (w 0x1e9c0fe87ed065e 0x696002878f0136 0x1a1a0dcca8504bd 0x1f440d9832304c6)) (q (w 0x1e9c0fe87ed058a 0x1fcc002878f0136 0x160d2867f02ba 0x1405e84fb02c9) (w 0xb5c0bc82a0800b 0x2c075829309f6 0xb5a04dc0dd0402 0x2f607582cf070a))) (q (q (w 0xc5405e800f0259 0x26c0758b150586 0xd0c0a7818e817b 0x5406b85950382) (w 0xcdc1d38c8b0aba 0x196206bcb1715fa 0x2f2206ecb8702ea 0x4b60c6818f0392)) (q (w 0x30c096854d14f1 0x1c403e86c301ba 0x44007866f162e 0x3ac161804b01ae) (w 0x2f4162809b0476 0x1f65cc835880e3 0xb3a04dc0eb077a 0xb5c212809b029a))))))) (q (q (q (q (q (q (w 0xdfc1b083a7001e 0x3ac1de830306b2 0x12a038c071066a 0x8fc16282f9031e) (w 0x6741c2843f0536 0x3041e681bd0d86 0x3ac038824104ae 0xa2c2ea829680e3)) (q (w 0x2a41a980eb09f6 0xd5c054409b81d6 0xa5204dc0eb0136 0x1c6038809b0aba) (w 0x26e115828d0405 0x4b428a82c70889 0x80c162822f0096 0x3c03c806f132e))) (q (q (w 0x1be14580090022 0x1e614681fd0455 0x1c403c83130515 0xb3c16f82db12e2) (w 0x1bc03c82d7084a 0x175428240a980e2 0x14540c384f6817b 0x3040c7816e8183)) (q (w 0x30a06bc0e30187 0x31c06b81d901c2 0xd4c2a6853b0702 0x8c44a389ff017a) (w 0x26c12782550466 0x1e4054800b0686 0x1c038806f0062 0x704165406f8516)))) (q (q (q (w 0x22ec0ad82f480f3 0x1a9c45a88b10d6e 0x97204dc2cf0402 0x3043468237075e) (w 0x4c1ac851101ea 0x70410180fb09ce 0x27ac04d800b01ce 0xc42dd807103b2)) (q (w 0x2a617385150972 0x13e41618b850179 0x173c03140c18106 0x1af453f80d080c7) (w 0x195c47c88dd0c6a 0x32c151816d0ca6 0x153429d83810246 0x7f416380450156))) (q (q (w 0x29e43b88063058a 0x7cc03783210182 0x14c005800f16be 0x90425c8339084a) (w 0xb0c00385150062 0x13e403880830b76 0x251c34680a4800f 0x234c53c80a900f2)) (q (w 0x2d7c10180c100de 0xd0c07080e70382 0xb0c0058013001e 0x20c0ec851509f2) (w 0x14e2888241000e 0xb9c0378a990179 0x18e0b984f90586 0x2a645af8a791645))))) (q (q (q (q (w 0x20c16180bc80df 0x14ec01e80f680f3 0x1e45c2854d14ca 0xf627c82c300de) (w 0x1fd43fc82f51001 0x18c0a2803d0fd6 0x7642dd84b9059e 0x90400389eb0106)) (q (w 0x14c27c80710062 0x4404d8912807b 0xa345cc804b14f2 0x27ac029803d058a) (w 0x1c42dd800703b2 0xb0c27c80310106 0x25d43ab40078972 0x462e7805b0f5e))) (q (q (w 0x1e8c3ab84551341 0x19dc42185cf0022 0x1fc1c58375063e 0x27ac3da40118042) (w 0x11cc4dc83d907ce 0xb240a48c090e72 0x173c3d187af0eae 0x13f427c82c50042)) (q (w 0x17341618394807b 0x14c1c787a480a7 0x2640ac819880a7 0x140808bda80c7) (w 0xdbc0338c5c80df 0x3bc4ce80d5004e 0xf9c04f8aff0b7a 0x8d44d24027800a)))) (q (q (q (w 0x1e616184fe80cf 0x66204dc3090539 0x88c3e540a9909e 0x23c13180a8817b) (w 0xec112886504b2 0x1d12060c1fd0486 0xaa061c7d70356 0x32e16280c78b9e)) (q (w 0x1cc39e81a90e39 0x346660874080e7 0x35602585cf007d 0xa34105815f0279) (w 0x35e08c8373077e 0x3842b086510021 0x3dc00a821b090a 0x6f41ac81d9086e))) (q (q (w 0xe7c25584b1096a 0xa541498a91066e 0x4616180af01d6 0x1a8433f821d00a5) (w 0x376184837a815f 0x13e427e81f70041 0x321c2688ca881c3 0x4fc22883d501c7)) (q (w 0x1fec286850b0972 0x39e35084f911da 0x309c077c6a11489 0x23b425c813f01c6) (w 0x13f401080e109f2 0x48e13d8aa681f7 0x178c15485cb0b7d 0x48c04a82f7003e)))))) (q (q (q (q (q (w 0x1c54394868b0de6 0x2edc1f483db0e36 0x142c238846f07b2 0x1c3407380fb0a12) (w 0x12447684fd0042 0x7e00280e109f2 0x236c4f082c7025d 0xfa438d80958292)) (q (w 0x71c28640e7976e 0x1d643a9819902ae 0x10a426884cd0ece 0x84073850b01c6) (w 0x38427c88ed09fa 0x7e002801f0c6e 0x8428584b9027d 0x38427c88ed09fa))) (q (q (w 0x48c4c940e3803e 0x12400f80e307b2 0x1c4a00fc0e109f2 0x311a04ac71b012a) (w 0x254049879911b6 0x23b400f86c50c6e 0x38627e802109f2 0x3840498799064d)) (q (w 0x7c3628637012a 0x13e447684fd0042 0x190c46d8c12803f 0x13f401085c90126) (w 0x25627c801f11da 0x1744070c2c511d5 0x5da071c02107c6 0x29ec059826f01e2)))) (q (q (q (w 0x18bc31482ef036e 0x2ce00288430cee 0x52405980e10fb1 0xf7c3bf881d0f8a) (w 0x8407183e907ca 0x2ce42186b90cee 0x2cc3a383e901dd 0x210c35c86370126)) (q (w 0x84476801f012a 0x1cca059c4f909fa 0x2cc3b28bb707c6 0x8404a88430d72) (w 0x7c27c88ed09fa 0xbbc51780cc812b 0x14246138c070e3a 0x210c3fd86770d72))) (q (q (w 0x524083843b1372 0x2e4388871b0e26 0x23b400f80950e4e 0x25627e802109f2) (w 0x1ed41628483071d 0xf9c1ec84f913d6 0x842e788430cee 0x27ac3e540b389fa)) (q (w 0x2ce1f383d90166 0x8454780810089 0x25427e80b3098a 0x1fa040c3e707b2) (w 0x224c2e5876902fa 0x11404f8061041e 0x98c14482810eb6 0x1d7c3b58107131a))))) (q (q (q (q (w 0x13f401080810eb2 0x1861f383d9012a 0x1843a682871319 0x18604a83d907ce) (w 0xc3401d81570031 0x1d4c3ab81071372 0x13f401087670eb2 0x1b1431086370cfe)) (q (w 0xe3a03fc0050a1a 0x62040c2c50dfe 0x26e4162838f028e 0x1f1c3ba8c130f46) (w 0x19fc27c807f0876 0x13f401085cf0c42 0x1428686c50c6e 0x1ccc040873880ff))) (q (q (w 0x19fc2e7807f0e76 0x13e4030850d0d8a 0x112030c4fd0042 0x1fe047809f140e) (w 0x206184821f0749 0xb4406781db0c1d 0xe8447a86a70156 0x14fc43d88c70722)) (q (w 0x82423684630bb2 0x5fc16284fb1042 0x1ed41118045013e 0xe84353409586a6) (w 0x11ac29c8aef118e 0x2563da83bd012a 0x3c577853915f9 0xd642e380748157)))) (q (q (q (w 0x14cc1b082c10bb6 0x1a9c1148ac90a72 0x254564846b0156 0x13f43fc87b5043e) (w 0x2ae2e682c2812b 0x25616185cd0129 0x105c13e81450325 0x4cc41a8357097e)) (q (w 0x15341a586e10816 0x4842a0853f06e2 0x17343da83650402 0x13ec10488171042) (w 0x243fc82c309fa 0x168c50b40098016 0x66413e8c050c5e 0x2ce41a81450986))) (q (q (w 0xba403ac07518f9 0x1fe441a84bf0166 0x47c15e8aa88167 0x21ac13e840b012a) (w 0x2cc31c81450986 0x205c41087b5043e 0x13ec00480ab013e 0x2602282c309fa)) (q (w 0x2bac40585cb010d 0x131442186b90a12 0x1dac0d38169186e 0x13e4410408782c2) (w 0x1ed41638086812b 0x13e440588210b9e 0xd44243408789fa 0x83448380451216)))))))) (q (q (q (q (q (q (q (w 0x202a055c00f0016 0x2e62e780b389fa 0x1c342ad88bd0bc5 0xbc40558a370dba) (w 0x16ec0c1882d106a 0x1f7c06f852301d6 0x21c16281c1063a 0x1ed2055c1af0f96)) (q (w 0x2ae05580b98172 0x2ac059c5cb0165 0x33607b87068157 0x3c009800b0166) (w 0x252007c0ab010e 0x3c16287df0366 0x2de4416400f8172 0x21ac5c68508810f))) (q (q (w 0x2ae4508ade812b 0xbac4a140b3897e 0x33e1d482fa8173 0x37e0cb806300dd) (w 0x1a2a070c0050c01 0x1446f40e3800a 0x3c6002863e81cf 0x29da07bc0050be9)) (q (w 0x1453740fb800a 0x4860028c42823f 0xed204bc005012d 0x141d84123800a) (w 0x4ce00285fa825b 0x6209ec0050879 0x141594019800a 0x2ee00280ba827f)))) (q (q (q (w 0x3a2011c0050045 0x1403540e9800a 0x1ae5438020800b 0xe3a058c2c50161) (w 0x6b41864147858a 0x142c25e813c8293 0x32843da414d90ae 0x173c465818100b6)) (q (w 0x27ac41a414f808e 0x57e1ec83e702bb 0x19fc31b86210031 0x215c4dc86c502ae) (w 0x1d44586810702be 0xb3401087871056 0x6616287e30366 0x16a0abcb6d1069))) (q (q (w 0x1b140ab415f89fa 0x1f8c0fe8191030a 0x55e4078107058a 0x5242de83d902b9) (w 0x41c3e78157008a 0x27943a88b0d0032 0x203c0af82c5058e 0x6627c882509fa)) (q (w 0x52623486df141d 0xdec0b3836701ad 0x1d4404d822f077e 0x1f8c40081ab06ea) (w 0x25c34240d7858a 0x210c4bb81010152 0x2e3c33b87510f6e 0x1e1c18f86c7058e))))) (q (q (q (q (w 0x51416287e30562 0x6c411e82350e0e 0x113a04bc2eb008a 0x11416287e30286) (w 0xa74119822d041a 0x3fc46c4097812e 0xe6c17581450d8e 0x1f8c0d8821705c6)) (q (w 0x25e06b8097058a 0x20d43e5806d102d 0x1b7433f82dc80db 0x4ec39240d795ee) (w 0x2443e7413b8e8a 0x21c438d40d781ae 0x297c33b83eb1086 0x83412c82630646))) (q (q (w 0xec036813b01ae 0x734053816d0486 0x153453c8521033e 0x150c2a485d9058e) (w 0xc400685230a7e 0x13ec01080c909f2 0xa440258037011e 0xb140058033006a)) (q (w 0x7341bc8444801b 0x342a040a78112 0x13e40388035006e 0x2c01980350522) (w 0x304c36e81f4801b 0x245442685690276 0xb144a9816d00da 0xce022809f0042)))) (q (q (q (w 0x22402880670889 0x2e00581cd014e 0x2c03980330af5 0x32415880710216) (w 0x12c16383630062 0x13ec01085cb058a 0x34579804509f2 0x1c43ee400b8402)) (q (w 0x18bc4a687090b96 0x27ac01d87df0d9a 0x1f5c39e815b020e 0xb1c00587e30f76) (w 0x13e406482c50042 0x1ca005c4fb0062 0xb408c809b03c2 0x24410583c70096))) (q (q (w 0x2c16680310b96 0x1f5406487e30402 0xb1427c87d709f6 0x52c5ee82b4801b) (w 0x50c054820d028a 0x27c4f5880b04d6 0x13e42e580391006 0x3400584fb0062)) (q (w 0x8d443380a88067 0x172c01c822d06e2 0xd610080c504c6 0x2c27d8033008a) (w 0xf1c6484033801a 0xde019800b0402 0x27c4a980731229 0x11411681e1131a)))))) (q (q (q (q (q (w 0x3fc0168119006e 0x82c1e3804b0136 0xb14100800d0066 0x3da005c00b0062) (w 0x52006c0e90132 0x2c5c115402d8706 0x19d42e687a9055a 0xce00a8337066a)) (q (w 0xb415682950455 0xcdc19a86750066 0x14ac45c402d802a 0x11ac240846d01a6) (w 0xcd419c862301fe 0xcc27d807a8067 0x226404f891303e6 0x11416288b70b96))) (q (q (w 0x83433a8335055a 0xce00a802d0786 0xb419a82171629 0x4c0198675002a) (w 0x14a009c1c3167e 0x3e4555402d922a 0x8b411a82e68067 0x14610b8486806f)) (q (w 0x102444284eb0bd9 0x55407b406783fa 0x299c26c803280db 0xce27d84fd00f2) (w 0x13f43fc8095106a 0x142463f84b913d6 0x34123407b824a 0x6640cb809d0202)))) (q (q (q (w 0x25604e8246801b 0x66204dc14b1616 0x1bc62d4095812a 0x240cd84ef0206) (w 0x56c21780bd00fe 0x18c16280530896 0x29e27d84fd0f06 0x1cb405383e10019)) (q (w 0x23cc45389eb0f06 0x1ec36286b90c6e 0x13f403c83d907c2 0x24043400d89f6) (w 0x56c21780bd00fe 0x9e412f400989fa 0x23c04f804503fa 0x1cb4004807b933a))) (q (q (w 0x23cc27d82c500a6 0x1aca004c50d0d72 0x44c13b844712a2 0x133c1d6847b13b6) (w 0x13ec27e807913d6 0x18ea062c145010f 0x31438d8bdd006e 0x1232069c14502b6)) (q (w 0x23c04f80450a92 0x4d206bc0d3133a 0x13f403d81451882 0x2c3c0d0804481ef) (w 0x1c5c1b4809f0e56 0x1c4c4f5809b1616 0x35c07b871515d2 0x1ae431b88a70012))))) (q (q (q (q (w 0x1e4006850d0d8a 0x2cc2004c4fb09fa 0xf3c02280c10316 0x129404f872b0b52) (w 0x2c2c38b807b0946 0x18dc1f384c10296 0x1ae445386c50c16 0x2de43b4400d96da)) (q (w 0x4d4173807f043e 0xc7c03d82eb028a 0x1b1433f83e70e26 0x1fe5b686b911e6) (w 0xc7c53282010171 0x3e43fa87c90a82 0x159c12d80448173 0xd7c10a810f0782))) (q (q (w 0x1bc07d86930c9a 0xd6c05c81930eea 0xf545bc81030722 0x1e4225819b166e) (w 0x13ec162805309fa 0x23cc467867f07ce 0x18c35f89210d72 0x5145b686c50c6e)) (q (w 0x7f40c840b982b6 0x2e404f8195008a 0x13ec162805300f6 0x1ee5b686c507ce) (w 0xb9c022822d00a1 0x56c05c871b013e 0x1ec18f82eb028a 0x13f403c800d00fe)))) (q (q (q (w 0x19fc27d82c500a6 0x2672006cb6d0d8a 0x241f3800d0752 0x2f42a489088013) (w 0xc8c1348273008a 0x19fc47983d506b6 0x14340ad86c50d72 0x241f480930dd6)) (q (w 0x2627d82c500a6 0x2e9405281fb0421 0x11405e81fd04be 0x21c4131826901fe) (w 0x1e431b812904a2 0x13ec162805309fa 0x2d2006c093015a 0xd7c31980410c2a))) (q (q (w 0x127430986811402 0x142c0a6839901ce 0x1b144e883d50cca 0xfa404986630d42) (w 0x4a4139800c8083 0x112c1f480930082 0x11d427d82c500a6 0xbfa006c00908ee)) (q (w 0x4f4002867303d2 0x10608184bf097a 0xd7c1c9868101cd 0x1ae447983d507a6) (w 0x40c18f80410a16 0x18dc03188710336 0x198c23b84750cfe 0x48c4dd404187ce))))))) (q (q (q (q (q (q (w 0x210c5c582710a8e 0x12fc24e86cf0332 0x2de4332850b01e2 0x1a8436286ef07a6) (w 0xf9c23b84750082 0x2ddc091858c8083 0xd7c42686a10dde 0x11d425f80e90d02)) (q (w 0x10404e83e708ee 0x23c2031c3e7143a 0x27c022806304c6 0x6e2020c041011e) (w 0x65c421867703fa 0x27c04c8045000a 0x18e50184bd011e 0xd7c031815900d9))) (q (q (w 0x18e23b80e90d02 0xab4243821b01f1 0x1b627d84fd00f2 0x93454f8a7b0429) (w 0x2a4131806d008a 0x2de41ad8029093a 0x1a7433b83d507a6 0x66c31988430caa)) (q (w 0x18c000809d0206 0x112c27d82c500a6 0x12f4074864901c6 0x6004847508ee) (w 0x1e0c38a80690ea5 0x130400087790f0e 0x24020800d097e 0x112c27d82c500a6)))) (q (q (q (w 0x18dc053872c8003 0xa635c88f30d8a 0x1da4031c54907d9 0x26c01480d30e26) (w 0x3423b8023012a 0xb1402980090082 0x112c27d84fd00f2 0x1ae445386c50c6e)) (q (w 0x78a011c0010a16 0x8c3c1871500c6 0x14c0048041001a 0x24a422584fb058a) (w 0x6000850b0d72 0x83410f82d90f95 0x20b441a85790ac6 0x16a41c8812d13d6))) (q (q (w 0x128c53484a50b46 0x18bc45688f911ba 0xf6c09e83d901be 0x14c02080010a06) (w 0x11d423b844b058a 0x13ec27e80790012 0xc8c12682748047 0x7c2014c1eb042a)) (q (w 0x66c421867714e6 0x18c021812a80c7 0x187c30c8a7301e6 0x66c42186770c62) (w 0xf5c1cb80288087 0xaac095801d0036 0x19dc021831f05fe 0x210c30f86550d3a))))) (q (q (q (q (w 0x2740cd86310c66 0x5540a5806f01c2 0x34011815b02b2 0x13ec16280530082) (w 0x11dc23a80e30896 0x4f4339865b0c9e 0x36004800107b6 0xf6400689eb0f05)) (q (w 0x14c00480410002 0x627d844b058a 0x1e8a004c1250236 0x198c43887570102) (w 0x4bc30d8044801b 0x18dc006808f013e 0x26bc1ee800d8d8a 0x1ee425f858707ce))) (q (q (w 0x974560401b8b9a 0x2dbc11980f9017e 0x21b40ee8b8f05da 0x1ed44bf828513d6) (w 0x1e42e6805d0036 0x1d5a00ec4fb09fa 0x1754331898714e2 0x1ea40228ac1013e)) (q (w 0x1d5c53880328047 0x8c0ea87a303ca 0x1ea407c87b31506 0xf9c27d84fd00f2) (w 0x26ba011cc070f6a 0x15e42f884b9001a 0xc443da83e70046 0x24029801d180e)))) (q (q (q (w 0x13f403c85cd0002 0x11dc091400189f6 0x2db428589ad08ea 0x9ac42686c50dde) (w 0x8d4086400987ce 0x86c243890b0ac6 0x15442bc8009008a 0x1754033400d8bba)) (q (w 0x1bbc556401d911a 0x27c135884d0d42 0x3407c801d008a 0x173400087ad028e) (w 0xf9c27e84fb00f2 0x1c946268044801b 0x12e4143827b0a16 0x25442bf85f1171e))) (q (q (w 0x3440b89eb07b2 0x173400087ad028e 0x3627e84fb00f2 0xaec33f82e3005d) (w 0x18ec1ea8b250d42 0xfb4143835b01f2 0x7741c38b6f08d6 0x13f403c881b028e)) (q (w 0x8e1ec895109f6 0x1604116856301f1 0x2b2442f89990a76 0x1644011847b08c6) (w 0x1fac27d807913d6 0x8e022809f09fa 0x133403281030009 0x50c054802d004e)))))) (q (q (q (q (q (w 0x22241358553113e 0x4942258023102e 0x1eb40a382c50efa 0x206c27d80790b9a) (w 0x27c00084fd001a 0x22242a94005808a 0x142a18549102e 0x43d68147008a)) (q (w 0x13f427d80790b9a 0x4c63187c2800b 0x121c0288ba5041a 0x7f427d814709fa) (w 0x297c2a182528027 0x205c444890b015e 0x98c13d822d046e 0xb140028c390026))) (q (q (w 0x1e42e687ad028e 0x13f4006881b09f6 0x13419240018002 0x15fc5c7844304c6) (w 0x15ac22989eb12a2 0x14bc3f8852d013e 0xd140f781ed068e 0x17343d881470692)) (q (w 0x13ec27e80790002 0xf9c1318a5e800b 0x98410d8827090e 0x14022801d01f2) (w 0x17343d881470a5a 0x13ec27e80790002 0x22744e589ea800b 0x177c360870b08a6)))) (q (q (q (w 0x204c002882b097e 0x7b40f783450692 0x14c4296852f068e 0x2872000c4fd0002) (w 0x17c45c784b904c6 0x27ac4a8857f07b2 0x11fa002c4fb028e 0x29c444f83610a9a)) (q (w 0x13ec0a380330972 0x4002874d0e82 0x9e4200400d858e 0x5c404780450e22) (w 0x13040a58663113e 0xf9c00681db0e66 0x51c16280050e9a 0x427e874509f6))) (q (q (w 0x19fc02a4005858e 0x2cc36280450e76 0x1d041f389af113e 0x314388400d897e) (w 0x18dc180809f0332 0x179c39986c5008a 0xf6439d82fd0a16 0x27ac4a889d30bd2)) (q (w 0x1d4425f800d0e9a 0xb1c3a28741000a 0x427d84fd028e 0x362e68738800b) (w 0xdb45bb8a670f65 0x130409f87b90eae 0x199425c8431097e 0x1a7435c850b0a1a))))) (q (q (q (q (w 0x4e3d886331086 0x13043dc80330ead 0x1eb43d484b9097e 0x13ec27e80790b9a) (w 0x4bc30d87b28047 0xa63318717011e 0x3e40ad862d0f45 0x29c41b48a83012a)) (q (w 0x12401487570066 0x4c3d487b10ee6 0x1aec47c85cd0f5a 0x400680230a16) (w 0x112c27e84fb00f2 0x23c60a4013800a 0x1ed44bf848d04c2 0x4c2e687ad0036))) (q (q (w 0x8c28586b911e6 0x4002800d0092 0x4e27d84fd00f2 0x124140898d0f69) (w 0x13f403c8001001a 0xf641f4871909f6 0x1400983e70f6a 0x13ec27e80790b9a)) (q (w 0x86c07c801c8003 0x97c04782fb104a 0xb143ec81fd090e 0x1e440885cd0f5e) (w 0x1627d800109fa 0x9e439380930151 0x1f640ad800504c6 0x1f142e687af058a)))) (q (q (q (w 0x427e80791022 0x2a43ec400589f6 0x27c2e687af058a 0x1f140ad8005008a) (w 0x427e80791022 0xfb4302400d89f6 0x1c9c4f5854907b2 0x3413582691042)) (q (w 0x1f640028045013e 0x56c2e687af058a 0x440880790f8a 0x1812002c4fb09fa) (w 0x20844f582ed07b2 0x14028804504d6 0x13ec27e82c50fb2 0x21c393400d8002))) (q (q (w 0x1f6413582691042 0x448c8145058a 0x2d52009c4fb09fa 0x1fbc00980450612) (w 0x13f400084fb1232 0x2a2a006c005001a 0x299410f88b901f2 0x1e446b829917ba)) (q (w 0x13ec48c82c50fb2 0x140a284fd0002 0x4c2f080448027 0x1427e81451232) (w 0x2a400684fb0002 0x416287d9001a 0x1e4607804f09f6 0x3600084fb09fa))))))))) (q (q (q (q (q (q (q (w 0x1ebc05880130151 0x1e4022809f0b9a 0x98c27d84fd0002 0x98c4274013801a) (w 0x416287d9001a 0x1e5c01b401b89f6 0x3400281fd06e2 0x4607801b0026)) (q (w 0x627d84fd00f2 0xb14002c5cd0055 0x1734084400d8d96 0x13f403c8001001a) (w 0xb1c002400d89f6 0x427d84fd00f2 0x13ec14f86ca800b 0x6002800d0002))) (q (q (w 0x160b1835d07ad 0x1d0a006c09d023d 0x1d1c0008b0d020a 0x6e00084fe8027) (w 0x1e7a00ec001016d 0x276c08b8067057e 0x1d1c58685db0a86 0x45423680010026)) (q (w 0x1d0c4e782c50e7a 0x8cc14e40138002 0x20c18585ed0432 0x4e416280908047) (w 0x1d0c4e780010e86 0x400987470e8a 0xb616289ce8053 0x43a18029022a)))) (q (q (q (w 0x66c00681968053 0x48418f86771086 0x1d2422a81170156 0x1d0c3a384710e6a) (w 0x1cf417880010346 0x273c39d8013058a 0x2a8a006c0010e86 0x1c1c0a2816718ae)) (q (w 0x1d1c3a18455022e 0x401481a30026 0x273c006801d0362 0x191a006c0010e86) (w 0x3e45c0401382d6 0x11400485510aa6 0x1f5408b80350402 0x1f9c5c8879f058a))) (q (q (w 0x23f414c80131132 0x84586801b0616 0x40068473008e 0x5a40b580148013) (w 0x39200ac0750e0e 0x1b143cf884d04c6 0x45c0a8850b113e 0xb143ea8035008a)) (q (w 0x6c00485dd002a 0x11c01087e708da 0xa6000800d08e6 0x8b40a1863b0f3d) (w 0xa45448059041a 0xb143ea8035008a 0x6c00485dd002a 0x11cc02380210fce))))) (q (q (q (q (w 0x45e58001001a 0x8a004c001011a 0x84011c3d10306 0x16ec5d640298002) (w 0x59c15c8c551512 0xa4586801b0966 0xb140d887d50e0e 0x11cc01c80470042)) (q (w 0xa6004800d0002 0x12e41e88adf1049 0x11344218a3f0cee 0x2044083884b02b6) (w 0x201416287d90f8a 0xa4000800d0012 0x4014880511d6 0xc2c56382ae8067))) (q (q (w 0x20440488804806f 0xdc41282c5059a 0x400480330362 0xa440288eb0052) (w 0x153437440338002 0xa9201bc3d10766 0x210c0cd8a8f011e 0x64020cadf0cee)) (q (w 0x11b416287d9006e 0xcc08387ef0012 0x1f140008805001a 0x45a040438052) (w 0x13402187ae809b 0x1f8436340438052 0x1f64383814502ce 0x23ac00c82c50362)))) (q (q (q (w 0x201400681070046 0xcc00480430052 0xb1436540098002 0x2440280c70012) (w 0x112004c0010052 0x19dc060884301fa 0x202c216831f1012 0xbf4263802113d6)) (q (w 0x416287d50ec2 0x1d4383814500d6 0x1f9c401880f001b 0x32401880010042) (w 0x172c004800b09f2 0x232011c001010a 0x8e01180298002 0xce00580dd0095))) (q (q (w 0x11c01087e7058a 0x32b404840438002 0x1c4228844d0292 0x13e402180c90752) (w 0x2401184b9058a 0xa9c002882c809b 0x52447c869d0122 0x1144226862f0c66)) (q (w 0xea44f580710336 0x13e402180c90062 0x13429081cd058a 0xb14025803108da) (w 0x41c002c0230012 0x13600480230086 0x1f0c3eb83a9026d 0x324162804d1036)))))) (q (q (q (q (q (w 0x8c27c8043020e 0xe5c0a9404d8012 0x1c42e7844d0302 0x2d1c27c80430002) (w 0x10c0008107009a 0x136004802309f2 0xa34025831b0e0d 0x4162800b0362)) (q (w 0x11640b7404f89f2 0x24401f89eb00e2 0xc400085cf00b6 0xb3427c80430192) (w 0x45a38051809e 0x13402784f900ab 0x1ce2026c0230012 0x1d0c2e78455000a))) (q (q (w 0x13427c87450002 0x1343a280510012 0x16011800909f2 0x1eec22683a90c0d) (w 0x401c82c50186 0xc40cf85210972 0x2427c812708da 0xe406380050356)) (q (w 0x31a026c001000a 0xe4011804d009e 0x13600480050002 0x13c1d486070e75) (w 0x173c22684550056 0x12e400080390046 0xc4002819f0a42 0x13427c874508da)))) (q (q (q (w 0x18dc54740058012 0x2ea004c6c5008a 0x19dc35c8a7b0c06 0x2a3c449884304ca) (w 0x8e1788107013e 0x25d410f80590569 0x13e44028021000a 0x6d2015c0010b96)) (q (w 0x9c122404d8002 0x31f41f38035008a 0x4c5c888fd1016 0x324402830b009a) (w 0x1f9c0108047000a 0x4e00085cb0ef6 0x13fc018800b0019 0x203c3f38021008e))) (q (q (w 0x1d82006c0011006 0x4c4405402792ea 0x114015852b01f2 0x13e400a8805006a) (w 0x1f9c009880f001a 0x172c3b680470042 0x13fa006c0050002 0xc62009c0010086)) (q (w 0x840d88183163a 0x9a00ac001008e 0x5404b870702ce 0x1400984f9100a) (w 0x402380210362 0x4e00680010faa 0x561db84570291 0x19dc01782fb0121))))) (q (q (q (q (w 0x9e083819b1086 0xec3dd87090fbd 0x5401387d70fba 0xea40cd862f129a) (w 0x6c06480710216 0x560098107001a 0xa3419d80330035 0x560068001002a)) (q (w 0xb9415d8141006d 0xe341e884a90dd2 0xf3403e40278306 0xa541cf84b103b2) (w 0x209c011402b81d6 0x41c2de87cb0f06 0x5c3ba81328047 0x18dc3108adf0336))) (q (q (w 0xf8c4dc86c50cfe 0x19d200bc975020e 0x103c57980a10146 0xf9c022800f03fa) (w 0x27ac4c980010046 0x4c002801707b2 0x1f12007c0190936 0x4c083800f0082)) (q (w 0x13e4029801909f2 0x3e00a800d004e 0x19d41b585d51389 0x12cc0b581d90572) (w 0x3c0d8870702d2 0x36165800d002a 0xf340ec807d0021 0x2c5c19b839f0962)))) (q (q (q (w 0x32007c4f901d6 0xc3dd40118052 0x41c1d4803b0fba 0xac400080390356) (w 0x122c02f89a48007 0x4e04485210922 0x1c400580dd0005 0x1b2c1a780d10596)) (q (w 0xe008800d0186 0x3400184f90d95 0xb1400080848007 0x137c01e400d8006) (w 0xc0c18057130e 0x245a140118002 0x14030875703aa 0xb143d48001008e))) (q (q (w 0xc1c32140098006 0x1bd4004401587d2 0x11c2e780150e32 0xc16280011812) (w 0x6c00680110032 0xb14000804711d6 0x36450f40098006 0x16c0c0803f0eae)) (q (w 0x1c40238b470b9e 0xc16280010192 0x31c00484f9001a 0x400182c5008e) (w 0x1e4004c01d0007 0x1cec0b383be801b 0x1b14399867f15be 0x25441ec885712ea))))))) (q (q (q (q (q (w 0x1cf43a3800513d6 0x240068003022a 0x1145aa873a8023 0x1cdc17582f104c6) (w 0x19fc490831f12b2 0xf9c5b686c50d7e 0x9c3a880110e9a 0x1d04002802b0e96)) (q (w 0x2408a873d0e8e 0x1d0c4e78003001a 0x1d0c01680030002 0x1ce2002c0010006) (w 0x1d0c2e78091019e 0x3243a887450002 0xc39e800509f2 0x16ec3818a7e801b))) (q (q (w 0x15344ab85db1252 0x1c53c874d0a46 0x4c08584b90a22 0x1d2c006819f00e6) (w 0x1d14018874100e2 0x2402580c90ea2 0xb400284f90006 0xe00080030e86)) (q (w 0x40428005858e 0x29c424b80ec800f 0x1c00183d109b2 0x363fd814e8013) (w 0xc163800702f5 0xf4426d84968023 0x4e0038003006e 0x1d5c3d986270f69)))) (q (q (q (w 0x4c00c85cf0f46 0x3c16383830022 0x7c00080210092 0x6c00383750006) (w 0x4010800303ee 0x142c1ec854a8027 0x12e44e684b91572 0x4740528077096e)) (q (w 0x276c52781ff0b76 0x18ec1d785670812 0x9ec246859701b6 0x12400083170a92) (w 0x9400d80190006 0x40068009000e 0xc024800f004a 0x1c00283830012))) (q (q (w 0x2592006c01b0026 0x12e426e850b092e 0x3d433840158006 0x540c68189128e) (w 0x1ed4045856907ce 0x12400085cf0302 0x6c0448003038a 0x3413c89a90022)) (q (w 0x3c0008021004a 0x2400c80030092 0x4c00380050706 0x8400288eb0036) (w 0x1ae407740058002 0x190c04988430c6e 0x1c1e1400987d2 0x3417083c4801b))))) (q (q (q (w 0x40d885c516b2 0x6c0018049000e 0x173c0048718801b 0x14000800d008e) (w 0x28c5f980cc8013 0x85c0e98a0704f2 0x6c0018049000e 0x11c2e787a9001f)) (q (w 0x140048001001a 0x115422e88f68013 0x44438c812f07d2 0x2408887a9001e) (w 0x14000800d008e 0x14006804711d6 0x31c02340098002 0x140048001001a))) (q (q (w 0x261648002800b 0xb1c06a4005800a 0xc00380010042 0x11a001c009000a) (w 0xcec06e400981aa 0x13e4000800b051a 0x40048007000a 0x1c002804b0006)) (q (w 0x13e400380548013 0x241628003000a 0xe406580088007 0x10006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h39 h59 h79 h86 h92 h95 h115 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2088313 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4102,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u115 Z963 115),(R Z2058 u103 103),Z3327⟩,⟨(R (R Z272 u2 2) u22 22),Z1218,(R u124 Z2255 124),Z3620⟩,⟨(R u15 Z513 15),(R Z1526 u22 22),Z2435,Z3868⟩,⟨Z706,(R u98 Z1829 98),(R u86 Z2795 86),Z4007⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u86 Z1059 86),Z2106,Z3439⟩,⟨Z329,(R (R Z1282 u81 81) u90 90),(R (R Z2297 u47 47) u61 61),Z3688⟩,⟨Z558,(R (R Z1630 u31 31) u64 64),(R Z2487 u128 128),Z3905⟩,⟨(R u15 Z778 15),Z1888,(R u59 Z2914 59),Z4033⟩⟩,⟨⟨Z146,(R u86 Z1126 86),(R u98 Z2154 98),Z3495⟩,⟨Z395,(R (R Z1393 u95 95) u123 123),Z2333,Z3762⟩,⟨(R u92 Z611 92),(R u34 Z1716 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3927⟩,⟨Z796,(R u98 Z1942 98),(R u124 Z2992 124),Z4054⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1181 u95 95) u119 119),Z2198,Z3572⟩,⟨(R u65 Z440 65),(R Z1494 u95 95),Z2367,Z3816⟩,⟨Z651,(R u115 Z1780 115),(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2016 39),(R (R Z3199 u61 61) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),(R Z2062 u103 103),Z3337⟩,⟨(R u86 Z287 86),Z1228,(R u124 Z2259 124),Z3637⟩,⟨(R u15 Z524 15),(R u86 Z1534 86),(R (R Z2458 u47 47) u64 64),Z3877⟩,⟨Z719,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z4017⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,Z2116,Z3452⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1297 18),(R u111 Z2303 111),Z3726⟩,⟨Z574,(R (R Z1656 u95 95) u128 128),(R (R Z2539 u81 81) u114 114),Z3910⟩,⟨(R u15 Z782 15),(R Z1904 u103 103),(R u59 Z2928 59),Z4037⟩⟩,⟨⟨Z159,(R (R Z1153 u31 31) u55 55),Z2166,Z3517⟩,⟨Z403,(R u124 (R u92 Z1439 92) 124),Z2341,Z3773⟩,⟨(R u15 Z621 15),(R u34 Z1726 34),(R u124 (R u115 Z2678 115) 124),Z3932⟩,⟨Z816,(R u98 Z1949 98),(R (R Z3016 u90 90) u114 114),Z4060⟩⟩,⟨⟨(R u1 Z213 1),Z1190,(R u111 Z2214 111),Z3591⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),Z2371,Z3829⟩,⟨Z663,Z1799,Z2755,Z3956⟩,⟨(R u18 Z887 18),(R u39 Z2020 39),Z3221,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4124,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1044 u22 22),Z2076,Z3373⟩,⟨(R u15 Z308 15),Z1247,(R u124 Z2266 124),Z3644⟩,⟨(R u15 Z531 15),(R u86 Z1541 86),(R u111 Z2462 111),Z3895⟩,⟨Z723,Z1852,Z2901,Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4161,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u86 (R u82 Z1108 82) 86),(R u34 Z2128 34),Z3463⟩,⟨Z362,Z1341,(R u111 Z2313 111),Z3738⟩,⟨(R Z591 u28 28),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3917⟩,⟨(R u15 Z786 15),(R u34 Z1917 34),Z2958,Z4042⟩⟩,⟨⟨Z174,Z1158,(R u59 Z2178 59),Z3536⟩,⟨(R u1 Z408 1),Z1455,Z2345,Z3799⟩,⟨Z628,(R u98 Z1732 98),Z2700,Z3939⟩,⟨Z820,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4065⟩⟩,⟨⟨(R u65 Z227 65),Z1200,Z2228,Z3602⟩,⟨Z472,Z1504,Z2377,Z3847⟩,⟨(R Z668 u79 79),(R u34 Z1803 34),Z2781,Z3981⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2031,(R (R Z3227 u125 125) u128 128),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u86 Z1052 86),Z2093,Z3420⟩,⟨(R u39 (R u15 Z315 15) 39),Z1273,Z2271,Z3680⟩,⟨Z546,Z1606,(R u111 Z2468 111),Z3901⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u39 Z1867 39),(R (R Z2909 u119 119) u128 128),Z4026⟩⟩,⟨⟨(R u65 Z128 65),(R u86 (R u82 Z1115 82) 86),(R u98 Z2145 98),Z3488⟩,⟨Z378,(R (R Z1362 u28 28) u31 31),Z2329,Z3758⟩,⟨(R u92 Z605 92),(R u98 (R u65 Z1694 65) 98),(R u115 Z2636 115),Z3923⟩,⟨Z792,(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),Z4049⟩⟩,⟨⟨Z194,(R (R Z1177 u95 95) u119 119),Z2185,Z3543⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),Z2362,Z3806⟩,⟨(R u15 Z633 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨(R Z825 u79 79),Z2011,(R u124 (R u92 Z3117 92) 124),Z4070⟩⟩,⟨⟨(R u65 Z237 65),(R u86 Z1211 86),(R Z2247 u60 60),Z3615⟩,⟨(R (R Z506 u66 66) u90 90),Z1512,(R u127 (R u111 Z2411 111) 127),Z3856⟩,⟨Z694,Z1824,(R u86 Z2788 86),Z3990⟩,⟨(R Z941 u51 51),Z2054,Z3319,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z964 u81 81) u84 84),(R Z2059 u103 103),Z3328⟩,⟨(R u86 Z276 86),(R u86 Z1222 86),Z2256,Z3632⟩,⟨(R u15 Z517 15),(R u86 Z1528 86),Z2446,Z3873⟩,⟨Z715,(R u98 Z1836 98),(R u86 Z2799 86),Z4009⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4138,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,Z2109,Z3445⟩,⟨Z332,(R (R Z1285 u81 81) u90 90),(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨(R Z559 u79 79),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2488,Z3907⟩,⟨(R u15 Z779 15),Z1898,(R u59 Z2915 59),Z4034⟩⟩,⟨⟨Z149,Z1129,(R u98 Z2160 98),Z3496⟩,⟨Z400,(R u92 Z1426 92),Z2335,Z3763⟩,⟨Z613,(R u34 Z1720 34),Z2647,Z3929⟩,⟨Z797,(R u98 Z1943 98),(R u124 Z2994 124),Z4055⟩⟩,⟨⟨(R u1 Z207 1),Z1182,(R u111 Z2201 111),Z3575⟩,⟨(R u65 Z441 65),(R (R Z1495 u95 95) u125 125),Z2368,Z3823⟩,⟨Z652,(R u115 Z1782 115),(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2017 39),(R (R Z3200 u61 61) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),Z2064,Z3339⟩,⟨Z288,(R Z1233 u84 84),(R u124 Z2261 124),Z3639⟩,⟨(R u15 Z525 15),(R u86 Z1535 86),(R (R Z2459 u47 47) u64 64),Z3878⟩,⟨Z720,(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),Z4018⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1075 u81 81),Z2117,Z3456⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1305 18),(R u111 Z2304 111),Z3729⟩,⟨(R Z586 u28 28),Z1659,(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨(R u15 Z783 15),Z1905,Z2946,Z4039⟩⟩,⟨⟨Z161,(R (R Z1154 u31 31) u55 55),Z2170,Z3521⟩,⟨Z404,(R u92 (R (R Z1441 u84 84) u90 90) 92),Z2342,Z3774⟩,⟨(R u15 Z622 15),(R u34 (R Z1729 u2 2) 34),(R u115 Z2679 115),Z3935⟩,⟨Z817,(R u98 Z1950 98),(R u63 (R u59 Z3030 59) 63),Z4061⟩⟩,⟨⟨(R u65 Z221 65),Z1191,(R Z2220 u123 123),Z3594⟩,⟨(R u65 Z449 65),Z1500,Z2374,Z3830⟩,⟨Z664,(R u34 Z1800 34),Z2761,Z3957⟩,⟨(R u18 Z891 18),(R u39 Z2021 39),(R (R Z3224 u125 125) u128 128),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1046 u22 22),Z2083,Z3380⟩,⟨(R u39 (R u15 Z309 15) 39),Z1248,Z2267,Z3651⟩,⟨Z536,Z1542,(R u111 Z2463 111),Z3896⟩,⟨(R u15 Z726 15),(R u39 Z1854 39),Z2904,Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u86 (R u82 Z1109 82) 86),(R u34 Z2131 34),Z3464⟩,⟨Z369,(R u59 Z1356 59),(R u111 Z2315 111),Z3739⟩,⟨(R u92 Z594 92),(R u34 (R u1 Z1669 1) 34),(R u115 Z2623 115),Z3918⟩,⟨(R u15 Z787 15),(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125),Z4045⟩⟩,⟨⟨Z185,Z1161,Z2179,Z3538⟩,⟨(R u1 Z411 1),(R (R Z1469 u31 31) u61 61),Z2358,Z3800⟩,⟨(R u15 Z630 15),(R u98 Z1735 98),Z2710,Z3941⟩,⟨Z821,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u124 Z3111 124),Z4066⟩⟩,⟨⟨(R u65 Z231 65),Z1202,Z2230,Z3604⟩,⟨(R Z484 u2 2),Z1506,Z2378,Z3848⟩,⟨(R Z670 u79 79),(R u34 Z1810 34),Z2782,Z3983⟩,⟨Z917,Z2051,(R Z3229 u128 128),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4132,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u86 Z1053 86),Z2096,Z3427⟩,⟨(R u15 Z317 15),Z1274,Z2276,Z3682⟩,⟨Z547,Z1620,(R u111 Z2470 111),Z3902⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u39 Z1868 39),(R (R Z2910 u119 119) u128 128),Z4029⟩⟩,⟨⟨(R u65 Z129 65),(R u86 (R u82 Z1119 82) 86),(R u98 Z2148 98),Z3489⟩,⟨Z381,(R u92 Z1369 92),Z2330,Z3759⟩,⟨(R u92 Z607 92),(R u98 (R u65 Z1695 65) 98),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3924⟩,⟨Z793,(R u98 Z1936 98),Z2965,Z4050⟩⟩,⟨⟨(R u1 Z195 1),(R Z1178 u119 119),(R u59 Z2186 59),Z3551⟩,⟨(R u1 Z424 1),Z1478,Z2363,Z3808⟩,⟨(R u15 Z634 15),Z1746,(R (R Z2726 u55 55) u61 61),Z3946⟩,⟨(R Z826 u79 79),(R u39 Z2013 39),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4071⟩⟩,⟨⟨(R u65 Z238 65),(R u86 Z1212 86),(R u124 Z2252 124),Z3617⟩,⟨(R (R Z509 u66 66) u90 90),Z1513,(R u127 (R u111 Z2414 111) 127),Z3857⟩,⟨Z695,(R u98 Z1826 98),(R u86 Z2789 86),Z3995⟩,⟨Z960,Z2055,Z3321,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4115,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z971 18),(R Z2060 u103 103),Z3333⟩,⟨(R u86 Z281 86),(R u86 Z1223 86),(R u124 Z2257 124),Z3633⟩,⟨(R u15 Z518 15),Z1529,Z2453,Z3874⟩,⟨Z716,(R u98 Z1837 98),(R Z2800 u114 114),Z4011⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z2112,Z3446⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1286 u81 81) u90 90),(R (R Z2300 u47 47) u61 61),Z3703⟩,⟨Z565,(R u92 Z1644 92),(R Z2512 u51 51),Z3908⟩,⟨(R u15 Z780 15),(R Z1899 u103 103),(R u59 Z2916 59),Z4035⟩⟩,⟨⟨Z150,Z1135,(R u98 Z2161 98),Z3498⟩,⟨Z401,(R u124 (R u92 Z1427 92) 124),Z2337,Z3764⟩,⟨Z618,(R u34 Z1721 34),Z2666,Z3930⟩,⟨Z814,(R u98 Z1944 98),Z2997,Z4056⟩⟩,⟨⟨(R u1 Z211 1),Z1187,(R u111 Z2207 111),Z3579⟩,⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),Z2369,Z3826⟩,⟨Z653,(R u115 Z1792 115),(R (R Z2752 u119 119) u125 125),Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2018 39),(R (R Z3201 u61 61) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,Z2065,Z3341⟩,⟨(R u86 Z293 86),Z1235,Z2262,Z3641⟩,⟨(R u15 Z529 15),Z1536,(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨Z721,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z4019⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4158,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u86 (R u82 Z1103 82) 86),(R u34 Z2119 34),Z3460⟩,⟨Z353,(R u18 Z1306 18),(R u111 Z2306 111),Z3733⟩,⟨(R Z588 u28 28),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨(R u15 Z784 15),(R u34 Z1906 34),Z2947,Z4040⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1155 u31 31) u55 55),(R u59 Z2173 59),Z3524⟩,⟨Z405,Z1447,Z2343,Z3793⟩,⟨Z624,(R u98 Z1730 98),(R u124 (R u115 Z2681 115) 124),Z3936⟩,⟨Z818,Z1955,(R u63 (R u59 Z3031 59) 63),Z4062⟩⟩,⟨⟨(R u65 Z225 65),Z1192,Z2223,Z3595⟩,⟨(R u65 Z450 65),Z1501,Z2375,Z3831⟩,⟨(R Z666 u79 79),(R u34 Z1801 34),(R Z2776 u22 22),Z3958⟩,⟨(R u18 Z893 18),Z2025,(R (R Z3225 u125 125) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4128,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R Z1048 u22 22),Z2088,Z3395⟩,⟨(R u39 Z310 39),Z1259,(R u124 Z2268 124),Z3654⟩,⟨Z541,(R u86 Z1546 86),(R u111 Z2465 111),Z3898⟩,⟨(R u15 Z735 15),(R u39 Z1855 39),(R (R Z2906 u119 119) u128 128),Z4024⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u86 (R u82 Z1113 82) 86),(R u34 Z2132 34),Z3465⟩,⟨Z375,(R u59 Z1357 59),(R u111 Z2317 111),Z3741⟩,⟨(R u92 Z597 92),(R u98 (R u65 Z1689 65) 98),(R u115 Z2624 115),Z3920⟩,⟨Z790,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125),Z4046⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1167,(R u59 Z2180 59),Z3540⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2359,Z3801⟩,⟨(R u15 Z631 15),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3943⟩,⟨Z822,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u124 (R u92 Z3112 92) 124),Z4068⟩⟩,⟨⟨(R u65 Z232 65),(R Z1205 u22 22),Z2236,Z3613⟩,⟨Z486,Z1507,Z2379,Z3854⟩,⟨Z671,(R u34 Z1813 34),(R u86 Z2783 86),Z3985⟩,⟨Z922,Z2052,Z3317,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4133,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u86 Z1057 86),Z2100,Z3432⟩,⟨(R u39 (R u15 Z318 15) 39),Z1277,Z2285,Z3684⟩,⟨Z548,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2474,Z3903⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1877,(R Z2911 u128 128),Z4030⟩⟩,⟨⟨(R u65 Z130 65),(R u86 (R u82 Z1120 82) 86),(R u98 Z2151 98),Z3491⟩,⟨Z383,(R u92 Z1370 92),Z2331,Z3760⟩,⟨(R u92 Z608 92),(R u34 Z1714 34),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3925⟩,⟨Z794,(R u98 Z1937 98),Z2972,Z4051⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1179 u95 95) u119 119),(R u59 Z2190 59),Z3553⟩,⟨(R u65 Z434 65),Z1479,Z2364,Z3809⟩,⟨Z643,(R u39 Z1753 39),Z2736,Z3947⟩,⟨(R Z827 u79 79),(R u39 Z2014 39),Z3177,Z4074⟩⟩,⟨⟨(R u65 Z239 65),Z1216,Z2253,Z3618⟩,⟨(R (R Z510 u66 66) u90 90),Z1516,(R u127 (R u111 Z2420 111) 127),Z3861⟩,⟨Z701,(R u98 Z1827 98),Z2793,Z3997⟩,⟨(R u115 Z961 115),Z2056,Z3323,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4116,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R Z2061 u103 103),Z3335⟩,⟨(R u86 Z283 86),(R u86 Z1224 86),Z2258,Z3635⟩,⟨(R u15 Z519 15),Z1530,(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z718,(R u98 Z1838 98),Z2859,Z4015⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,Z2115,Z3451⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3704⟩,⟨Z572,(R u92 Z1649 92),(R u115 Z2525 115),Z3909⟩,⟨(R u15 Z781 15),(R Z1900 u103 103),(R u59 Z2926 59),Z4036⟩⟩,⟨⟨Z158,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3500⟩,⟨Z402,(R u124 (R u92 Z1430 92) 124),Z2339,Z3765⟩,⟨(R u15 Z620 15),(R u34 Z1724 34),(R (R Z2671 u51 51) u60 60),Z3931⟩,⟨Z815,(R u98 Z1948 98),(R u124 Z3003 124),Z4057⟩⟩,⟨⟨(R u1 Z212 1),Z1189,(R u111 Z2209 111),Z3589⟩,⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),Z2370,Z3827⟩,⟨Z654,(R Z1794 u103 103),Z2753,Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2019 39),Z3220,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,Z2070,Z3351⟩,⟨Z300,Z1236,(R u124 Z2265 124),Z3642⟩,⟨(R u15 Z530 15),(R u86 Z1540 86),(R Z2461 u64 64),Z3881⟩,⟨Z722,Z1850,(R (R Z2884 u55 55) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4159,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u86 (R u82 Z1107 82) 86),(R u34 Z2126 34),Z3462⟩,⟨Z361,(R u18 Z1308 18),Z2307,Z3735⟩,⟨(R Z590 u28 28),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨(R u15 Z785 15),(R u34 Z1910 34),Z2948,Z4041⟩⟩,⟨⟨Z172,Z1156,Z2174,Z3525⟩,⟨Z406,Z1453,Z2344,Z3794⟩,⟨Z626,(R u98 Z1731 98),(R u124 Z2690 124),Z3937⟩,⟨Z819,(R u39 Z1971 39),(R u63 (R u59 Z3037 59) 63),Z4064⟩⟩,⟨⟨(R u65 Z226 65),Z1199,Z2224,Z3596⟩,⟨(R u65 Z452 65),Z1503,Z2376,Z3832⟩,⟨(R Z667 u79 79),(R u34 Z1802 34),(R Z2778 u22 22),Z3960⟩,⟨(R u18 Z898 18),Z2028,(R (R Z3226 u125 125) u128 128),Z4086⟩⟩⟩,⟨⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R u86 Z1051 86),Z2091,Z3399⟩,⟨(R u15 Z314 15),Z1260,(R u124 Z2269 124),Z3665⟩,⟨Z542,(R Z1549 u90 90),(R u111 Z2466 111),Z3900⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u39 Z1866 39),(R (R Z2907 u119 119) u128 128),Z4025⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u86 (R u82 Z1114 82) 86),(R u34 Z2137 34),Z3467⟩,⟨Z377,(R u59 Z1361 59),(R Z2327 u125 125),Z3756⟩,⟨(R u92 Z603 92),(R u98 (R u65 Z1692 65) 98),(R u115 Z2630 115),Z3922⟩,⟨Z791,(R u34 Z1924 34),(R (R Z2961 u123 123) u125 125),Z4047⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1176 u95 95),(R u59 Z2184 59),Z3542⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2361,Z3803⟩,⟨(R u15 Z632 15),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨Z823,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u124 (R u92 Z3113 92) 124),Z4069⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1210 86),Z2241,Z3614⟩,⟨Z498,Z1510,Z2380,Z3855⟩,⟨Z692,(R u34 Z1815 34),Z2787,Z3987⟩,⟨Z934,Z2053,Z3318,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u86 Z1058 86),Z2102,Z3434⟩,⟨(R u39 (R u15 Z320 15) 39),Z1280,Z2294,Z3686⟩,⟨Z554,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2476,Z3904⟩,⟨Z777,Z1886,Z2912,Z4031⟩⟩,⟨⟨Z141,(R u86 (R u82 Z1121 82) 86),(R u98 Z2152 98),Z3493⟩,⟨Z388,(R u92 Z1375 92),Z2332,Z3761⟩,⟨(R u92 Z610 92),(R u34 Z1715 34),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3926⟩,⟨Z795,(R u98 Z1938 98),(R Z2989 u60 60),Z4052⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1180 u95 95) u119 119),(R u111 Z2197 111),Z3560⟩,⟨(R u65 Z437 65),Z1490,Z2365,Z3813⟩,⟨Z650,(R Z1770 u51 51),(R (R Z2747 u119 119) u125 125),Z3948⟩,⟨(R Z828 u79 79),(R u39 Z2015 39),(R (R Z3198 u61 61) u64 64),Z4075⟩⟩,⟨⟨Z244,Z1217,Z2254,Z3619⟩,⟨Z512,(R Z1525 u22 22),(R u111 (R (R Z2430 u79 79) u103 103) 111),Z3866⟩,⟨Z704,(R u98 Z1828 98),(R u86 Z2794 86),Z3999⟩,⟨(R u115 Z962 115),Z2057,Z3325,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
