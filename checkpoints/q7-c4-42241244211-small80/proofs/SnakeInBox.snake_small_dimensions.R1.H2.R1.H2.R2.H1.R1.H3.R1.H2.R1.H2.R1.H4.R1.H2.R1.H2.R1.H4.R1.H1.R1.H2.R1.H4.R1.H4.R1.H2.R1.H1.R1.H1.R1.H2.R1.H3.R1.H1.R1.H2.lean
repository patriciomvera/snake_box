import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2076577 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751783057) (lf 53332555816989) (lf 3359091)) (node (lf 114910844690577) (lf 1414163272303001626) (lf 129758144512202) (lf 95667980976156)) (node (lf 7969822186296669536392) (lf 116561924391106) (lf 136904768684216) (lf 13087719478)) (node (lf 352291) (lf 50033618231379) (lf 3424567) (lf 786522))) (node (node (lf 4764917767) (lf 102816619585683) (lf 53332555800609) (lf 3219847)) (node (lf 10134659219) (lf 68723570860077) (lf 876647) (lf 286750)) (node (lf 85772310036618) (lf 15638012103) (lf 3195139) (lf 12483035194)) (node (lf 7046766631) (lf 6241853525) (lf 3178821) (lf 15704342629))) (node (node (lf 106507) (lf 1396146674501730326) (lf 7047274595) (lf 13087408144)) (node (lf 14295441557) (lf 16980091037) (lf 1666395641519685682) (lf 16912449566)) (node (lf 8117288054694580748428) (lf 7315497035) (lf 3277077) (lf 12885819456)) (node (lf 3288703019) (lf 1540279456911474758) (lf 3342675) (lf 16912449648))) (node (node (lf 86321394720907) (lf 66524816023593) (lf 66528037642313) (lf 102264782405656)) (node (lf 100065759912082) (lf 581699) (lf 16980549875) (lf 105564793733166)) (node (lf 35736342732825) (lf 8707854109071898132620) (lf 3227941) (lf 1597552)) (node (lf 97318524510375) (lf 66526963769369) (lf 3375457) (lf 97318524510375)))) (node (node (node (lf 1204363) (lf 1466419) (lf 68725987057741) (lf 3539315)) (node (lf 936845490254913676) (lf 103916399648923) (lf 1941613) (lf 10469531676)) (node (lf 17044376608779) (lf 13490512007) (lf 1711436585663037500) (lf 12214640694)) (node (lf 1315106069726691362) (lf 50033618214931) (lf 3391803) (lf 917594))) (node (node (lf 13355786375) (lf 1548467) (lf 1585320401054597152) (lf 3506557)) (node (lf 12013723795) (lf 68723839311901) (lf 7584194665) (lf 12885426206)) (node (lf 85837127537679366701088780) (lf 15638143177) (lf 3326211) (lf 12483166266)) (node (lf 7046897705) (lf 6241820693) (lf 3293509) (lf 16912449637))) (node (node (lf 614411) (lf 101167352135846) (lf 6913024071) (lf 9664503824)) (node (lf 17044108140551) (lf 1441187618913452064) (lf 134156727763122) (lf 12885426211)) (node (lf 1288047087694594070) (lf 5436448781) (lf 3522841) (lf 704579)) (node (lf 3288702989) (lf 1777753) (lf 3490135) (lf 3288702989))) (node (node (lf 2080514059) (lf 12416639129) (lf 15638249672) (lf 10201251864)) (node (lf 48929945346069) (lf 1630403) (lf 16712114389) (lf 11677679662)) (node (lf 53328528744465) (lf 13960298694) (lf 3162407) (lf 16644595832)) (node (lf 11745444006) (lf 136354006204616) (lf 3490145) (lf 11745444006)))) (node (node (node (lf 1105927) (lf 11289920813158002606098) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 1812111379) (lf 103366643826842) (lf 110016382146554406048989228) (lf 10469769244)) (node (lf 32437673615379) (lf 5436416071) (lf 139104664527037) (lf 133053121708086)) (node (lf 127005875364007) (lf 133055135768770) (lf 3277117) (lf 827488))) (node (node (lf 891803995751907463) (lf 2007225) (lf 128658297348290) (lf 85771570872336)) (node (lf 14161436819) (lf 106115557187741) (lf 7584161841) (lf 737310)) (node (lf 88521223397525) (lf 12175328511995280900106) (lf 3514795) (lf 12885450816)) (node (lf 102816082649227) (lf 16443416787) (lf 3293511) (lf 136354877866086))) (node (node (lf 10403029131) (lf 1515577) (lf 128108608413863) (lf 133050571571216)) (node (lf 30238650327059) (lf 106115557105825) (lf 66528306159701) (lf 15435874339)) (node (lf 35736342749213) (lf 14832738507) (lf 3490077) (lf 786499)) (node (lf 1433647) (lf 53332287348809) (lf 3391835) (lf 1433647))) (node (node (lf 3154370567) (lf 136901614297241) (lf 7315742795) (lf 126454038577176)) (node (lf 88520954929301) (lf 630857) (lf 1693419988130267224) (lf 128654538260526)) (node (lf 106113677893785) (lf 62128917192777) (lf 3309867) (lf 786518)) (node (lf 35737416622097) (lf 1558296054712647754) (lf 3309923) (lf 35737416622097)))) (node (node (node (lf 188423) (lf 16308953267) (lf 138553297895628) (lf 3449251)) (node (lf 5570224147) (lf 35738222026797) (lf 16913375436) (lf 10469900316)) (node (lf 50031738740763) (lf 5436416009) (lf 139104060407996) (lf 12482797626)) (node (lf 126455515504774) (lf 5973385299) (lf 3440961) (lf 16241279072))) (node (node (lf 110511187435657) (lf 1499191) (lf 860261) (lf 100065222246416)) (node (lf 1243039678521843730) (lf 139100906021021) (lf 1990771) (lf 15704342558)) (node (lf 121506572230797) (lf 1053954476615417994) (lf 3244301) (lf 12885688384)) (node (lf 102266259726474) (lf 14564368533) (lf 3342667) (lf 136355146301546))) (node (node (lf 13624369291) (lf 31339772715033) (lf 1044962122311188646) (lf 10200793112)) (node (lf 47832447049751) (lf 106115490054304) (lf 13724936103172250566740) (lf 16643981347)) (node (lf 53328528793625) (lf 15906513101) (lf 3440927) (lf 15436636262)) (node (lf 401455) (lf 48934106505241) (lf 3244381) (lf 401455))) (node (node (lf 5436219409) (lf 136902151184537) (lf 130307900334283) (lf 136349643374616)) (node (lf 119309428007049) (lf 1679555) (lf 136905641238745) (lf 138550143057966)) (node (lf 105563922071704) (lf 14027432081) (lf 3309875) (lf 917590)) (node (lf 62126769446957) (lf 1810525) (lf 3309933) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 12886352046) (lf 68725718605901) (lf 3391859)) (node (lf 792721505079361672) (lf 1414163272302936090) (lf 129758144512170) (lf 100066027552796)) (node (lf 7969822190145161560200) (lf 1630279) (lf 2072701) (lf 12214517814)) (node (lf 417827) (lf 63227757764691) (lf 3506487) (lf 827482))) (node (node (lf 4765048839) (lf 133603213631667) (lf 1585320401323098192) (lf 3375485)) (node (lf 10403094675) (lf 68723570860061) (lf 876591) (lf 11677319198)) (node (lf 102264984453258) (lf 14564335817) (lf 3227907) (lf 12483076154)) (node (lf 3825606697) (lf 7852466261) (lf 3195205) (lf 917605))) (node (node (lf 2885787659) (lf 1396146124410372118) (lf 57731273482311) (lf 9664380944)) (node (lf 954848893111279762) (lf 1581121) (lf 1666395090623021106) (lf 11677319203)) (node (lf 8117414157133615939732) (lf 5167996941) (lf 3375385) (lf 133053792796736)) (node (lf 4094009387) (lf 1540279456911474710) (lf 3359063) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 66524816023577) (lf 66528037642281) (lf 105563317338136)) (node (lf 100065759912070) (lf 614467) (lf 16443662549) (lf 11677491246)) (node (lf 53328528777241) (lf 1712331) (lf 3260709) (lf 16241279043)) (node (lf 96768768688294) (lf 103972048106303450790821912) (lf 3408225) (lf 96768768688294)))) (node (node (node (lf 1597579) (lf 63225878470707) (lf 68725987057693) (lf 3277173)) (node (lf 936845490254913672) (lf 103916399583387) (lf 68727060930667) (lf 13087506460)) (node (lf 32437673631771) (lf 15503777927) (lf 1711436585662906428) (lf 126456051843126)) (node (lf 1368103) (lf 63227757748243) (lf 3440955) (lf 16241279066))) (node (node (lf 11208417415) (lf 1466517) (lf 1859683) (lf 3539325)) (node (lf 14161207443) (lf 68723570745373) (lf 7584194641) (lf 548894)) (node (lf 85837127663781805736280084) (lf 14564270217) (lf 3350935) (lf 133053390143546)) (node (lf 7046766601) (lf 7852433429) (lf 3342661) (lf 128658296356966))) (node (node (lf 2885902347) (lf 101167352135830) (lf 6912794663) (lf 126453501706256)) (node (lf 30238650343447) (lf 1441187618913386528) (lf 133605831098546) (lf 704547)) (node (lf 1318945) (lf 7315628109) (lf 3244315) (lf 1597526)) (node (lf 7315267629) (lf 53332287348821) (lf 3539287) (lf 7315267629))) (node (node (lf 2080514055) (lf 16711622839) (lf 16644907208) (lf 10201284632)) (node (lf 84628054252200188107210772) (lf 1663171) (lf 16980549845) (lf 11677728814)) (node (lf 53330676293657) (lf 1712209) (lf 3211559) (lf 16912449603)) (node (lf 1450033) (lf 119311240331416) (lf 3514795) (lf 1450033)))) (node (node (node (lf 73735) (lf 11289920815357025861650) (lf 105181121531399715324264476) (lf 3375481)) (node (lf 3422724115) (lf 103366643761306) (lf 139104127639757) (lf 10469810204)) (node (lf 50029859659795) (lf 7047028807) (lf 139104597410012) (lf 136351656640566)) (node (lf 127005338427527) (lf 116562394103954) (lf 3350935) (lf 15435874400))) (node (node (lf 9740205152083120300038) (lf 2007229) (lf 133056343859394) (lf 9663922192)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 7583965233) (lf 786462)) (node (lf 103914654638235) (lf 15772262603) (lf 3547567) (lf 13087801408)) (node (lf 129205167055019) (lf 14295916693) (lf 3342663) (lf 138553901154406))) (node (node (lf 11476770955) (lf 35737953558569) (lf 127008828350631) (lf 136349106503696)) (node (lf 47830836371475) (lf 106115288670369) (lf 68727597867093) (lf 15704342563)) (node (lf 53328528793629) (lf 15906480331) (lf 3522845) (lf 1597536)) (node (lf 3288719403) (lf 66526963769431) (lf 3440987) (lf 3288719403))) (node (node (lf 1215997189231296518) (lf 12953526425) (lf 59930565173323) (lf 128653061865496)) (node (lf 119307817394327) (lf 696397) (lf 1693419988130267192) (lf 11677859886)) (node (lf 106113677893777) (lf 53331750363153) (lf 3326251) (lf 827478)) (node (lf 62126769446959) (lf 1558296054712647706) (lf 3342691) (lf 62126769446959)))) (node (node (node (lf 319495) (lf 12550824083) (lf 121510263619740) (lf 3506553)) (node (lf 3422773267) (lf 35738222026781) (lf 925803) (lf 133051376877596)) (node (lf 85232590957988797898440714) (lf 7047159881) (lf 1139544861982818492) (lf 13087752250)) (node (lf 126456052375686) (lf 6241820755) (lf 3506497) (lf 16643981408))) (node (node (lf 109960827576454) (lf 11437233557518980268054) (lf 893029) (lf 102264245534736)) (node (lf 10537312403) (lf 12953559197) (lf 64329148424243) (lf 917534)) (node (lf 121506840682645) (lf 1679437) (lf 3211535) (lf 12885729344)) (node (lf 128654538793098) (lf 16443482325) (lf 3211601) (lf 138554169589866))) (node (node (lf 13624500363) (lf 66524279136297) (lf 127558852591782) (lf 10200834072)) (node (lf 100615582834835) (lf 106115489988768) (lf 139104933028083) (lf 16912449571)) (node (lf 35736342749201) (lf 14027432077) (lf 3490079) (lf 15704342595)) (node (lf 3154468903) (lf 66526426882073) (lf 3277149) (lf 3154468903))) (node (node (lf 97316510998665) (lf 1531963) (lf 130307900334251) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 1679561) (lf 136905574121688) (lf 102266795671606)) (node (lf 105563922071696) (lf 14027399313) (lf 3326259) (lf 16241279062)) (node (lf 35737416572945) (lf 53332555817045) (lf 3285391) (lf 35737416572945))))) (node (node (node (node (lf 1204359) (lf 11879694480) (lf 68725718605853) (lf 3424627)) (node (lf 936836693155217544) (lf 1414162721943142426) (lf 129758144315562) (lf 102265050841116)) (node (lf 1269787) (lf 12027736542807803314182) (lf 68727329235005) (lf 12214550582)) (node (lf 811043) (lf 63228026200147) (lf 3522871) (lf 15435874394))) (node (node (lf 10134560903) (lf 133603213598867) (lf 1585320401323098144) (lf 3391869)) (node (lf 14161191059) (lf 35738221912093) (lf 843823) (lf 12214255646)) (node (lf 1286173) (lf 15638077641) (lf 3260675) (lf 126456320278586)) (node (lf 3288670217) (lf 5973385237) (lf 3227973) (lf 16241279077))) (node (node (lf 221195) (lf 101717107859607) (lf 7047274567) (lf 9664413712)) (node (lf 1237015) (lf 35738222010417) (lf 134156727894226) (lf 12214255651)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 3424537) (lf 136352327729216)) (node (lf 7315234859) (lf 1540279456911376406) (lf 3408215) (lf 138554706460786))) (node (node (lf 112159850864778) (lf 66524279021593) (lf 108807456308923179341512744) (lf 10201096216)) (node (lf 100065692762246) (lf 680003) (lf 139104933028053) (lf 13087653934)) (node (lf 53328528777233) (lf 1712327) (lf 3309861) (lf 16241942642)) (node (lf 11812593834) (lf 136903762026649) (lf 3440993) (lf 11812593834)))) (node (node (node (lf 1597587) (lf 63225610002451) (lf 68725718556701) (lf 3309941)) (node (lf 1204243) (lf 102816351084699) (lf 68727060930637) (lf 10469687324)) (node (lf 50029859676187) (lf 1035937878814244998) (lf 1711436585126035516) (lf 128655075131446)) (node (lf 88859811084653856798556166) (lf 102158438020455122562727954) (lf 3506491) (lf 16643981402))) (node (node (lf 13355901063) (lf 2007219) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 12013756563) (lf 11658900734477227884572) (lf 7584194609) (lf 1597470)) (node (lf 85837127663781805736280076) (lf 15638012041) (lf 3449251) (lf 136351925076026)) (node (lf 1400875) (lf 14564368595) (lf 3162439) (lf 15435956326))) (node (node (lf 5033385995) (lf 101167352037526) (lf 128108608643271) (lf 128652524994576)) (node (lf 47830836387863) (lf 1441187618644951072) (lf 2007157) (lf 737315)) (node (lf 18144022470681) (lf 7315496973) (lf 3326235) (lf 737347)) (node (lf 7315365933) (lf 66526426882133) (lf 3293529) (lf 7315365933))) (node (node (lf 3154370577) (lf 106115288719513) (lf 1925227) (lf 10201333784)) (node (lf 84628054252200188107210760) (lf 1728707) (lf 2039929) (lf 11677769774)) (node (lf 53330676293649) (lf 62128917192781) (lf 3309863) (lf 16913031292)) (node (lf 35737416622125) (lf 51133398278171) (lf 3539297) (lf 35737416622125)))) (node (node (node (lf 2617319431) (lf 12550856883) (lf 139103053717661) (lf 3408249)) (node (lf 5570207763) (lf 102816283967642) (lf 16913375466) (lf 126454307012636)) (node (lf 32437673615371) (lf 5973352521) (lf 139104597409980) (lf 138550679928886)) (node (lf 127005875298439) (lf 133055068520594) (lf 3375425) (lf 15704342624))) (node (node (lf 84122371432583) (lf 2007189) (lf 133056612294850) (lf 9663963152)) (node (lf 1220629) (lf 12685107357) (lf 62129454063665) (lf 827422)) (node (lf 121506840682651) (lf 13758980235) (lf 3383707) (lf 12885606464)) (node (lf 129204361715851) (lf 14832836821) (lf 3162443) (lf 15704391786))) (node (node (lf 13624254603) (lf 35737953558553) (lf 127558852821190) (lf 138548129792016)) (node (lf 30238650327047) (lf 869298094524989600) (lf 13724918087124272316500) (lf 917539)) (node (lf 18144022437905) (lf 13758980237) (lf 3359007) (lf 1597541)) (node (lf 3288719399) (lf 53332287348761) (lf 3490139) (lf 3288719399))) (node (node (lf 1187857) (lf 16711688377) (lf 7181459531) (lf 10201464856)) (node (lf 119307817394313) (lf 11953940565911115726914) (lf 1693419988130136120) (lf 133052584837166)) (node (lf 106113677861009) (lf 62128917192721) (lf 3162419) (lf 15435874390)) (node (lf 62125695688721) (lf 1558296054712582170) (lf 3309929) (lf 62125695688721)))) (node (node (node (lf 581639) (lf 16308986035) (lf 138553297895580) (lf 3539321)) (node (lf 5570256915) (lf 68723839311931) (lf 925799) (lf 136349911810076)) (node (lf 102814874558611) (lf 7047028745) (lf 3162371) (lf 12482953274)) (node (lf 3288670247) (lf 7852433491) (lf 3522881) (lf 16912449632))) (node (node (lf 109961364447366) (lf 1396146674501828646) (lf 958565) (lf 105562780467216)) (node (lf 10537345173) (lf 16980123837) (lf 1666395641519816786) (lf 16241279006)) (node (lf 121508719763613) (lf 5436448843) (lf 3244303) (lf 126456722931776)) (node (lf 128655344099466) (lf 14832803989) (lf 3244369) (lf 16241279088))) (node (node (lf 42333143965709) (lf 66524279136281) (lf 127008761233574) (lf 95667712540696)) (node (lf 100615582834823) (lf 106115221553312) (lf 136905641320661) (lf 100067235512366)) (node (lf 53328528793617) (lf 15906611405) (lf 3522847) (lf 15705071722)) (node (lf 385067) (lf 53332287332377) (lf 3342685) (lf 385067))) (node (node (lf 114910844559501) (lf 33539064487963) (lf 130307900137643) (lf 10469228572)) (node (lf 7969714099905612644488) (lf 1745097) (lf 136905574121656) (lf 105565330604086)) (node (lf 105563922038928) (lf 114912656949392) (lf 3359031) (lf 16643981398)) (node (lf 62126769446953) (lf 53332555817037) (lf 3309935) (lf 62126769446953))))) (node (node (node (node (lf 1597575) (lf 12886352016) (lf 68725987057749) (lf 3506547)) (node (lf 936845489248239752) (lf 103916399648939) (lf 129207784521898) (lf 105563585773596)) (node (lf 17044376608787) (lf 15503794375) (lf 1711436585663037532) (lf 12214599734)) (node (lf 368681) (lf 63228026216531) (lf 3359035) (lf 15704342618))) (node (node (lf 11208302727) (lf 1515699) (lf 1585320401323032608) (lf 3416479)) (node (lf 10403111059) (lf 68723839311917) (lf 1648379043383132206) (lf 12482723870)) (node (lf 51131384569883) (lf 14027399305) (lf 3293443) (lf 128655343566906)) (node (lf 7046832169) (lf 7852499029) (lf 3260741) (lf 16643981413))) (node (node (lf 352267) (lf 100617327796375) (lf 7047274535) (lf 9664462864)) (node (lf 17044108140563) (lf 1441187618913452080) (lf 134156727894194) (lf 12482723875)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 3490073) (lf 138551351017536)) (node (lf 4094042157) (lf 1540278906820018198) (lf 3424599) (lf 138555109113976))) (node (node (lf 112160656171146) (lf 12953526455) (lf 136904835915977) (lf 13087473688)) (node (lf 1253401) (lf 811075) (lf 16980582645) (lf 11677646894)) (node (lf 53330676293661) (lf 1663175) (lf 3326245) (lf 16643981379)) (node (lf 11812593830) (lf 136903761928345) (lf 3473761) (lf 11812593830)))) (node (node (node (lf 106662426919046) (lf 11289668611578869858322) (lf 68725718491165) (lf 3342709)) (node (lf 1543675923) (lf 103366643826858) (lf 68727060930605) (lf 10469720092)) (node (lf 50031738724379) (lf 1646665) (lf 139104664527069) (lf 12214730806)) (node (lf 100617059360903) (lf 133604958691475) (lf 3522875) (lf 16912449626))) (node (node (lf 13356032135) (lf 1548473) (lf 133606435250403) (lf 83572547584016)) (node (lf 14161240211) (lf 12953559227) (lf 7584161873) (lf 704542)) (node (lf 85837127663781805736230924) (lf 1663051) (lf 3482023) (lf 138550948364346)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 3211591) (lf 133056342933606))) (node (node (lf 5033517067) (lf 100617260679318) (lf 128108608643239) (lf 9664593936)) (node (lf 47832447000599) (lf 106115557171377) (lf 68727597867123) (lf 786467)) (node (lf 18144022470673) (lf 14027432139) (lf 3391773) (lf 1597530)) (node (lf 7315234829) (lf 48934106603545) (lf 3359067) (lf 7315234829))) (node (node (lf 3154370571) (lf 136902151184567) (lf 7315742819) (lf 10201374744)) (node (lf 84628054252200188107194376) (lf 1859779) (lf 66528305946681) (lf 126455514972206)) (node (lf 88521223381137) (lf 53331750395921) (lf 3244331) (lf 737366)) (node (lf 35737416622121) (lf 51133398212635) (lf 3162467) (lf 35737416622121)))) (node (node (node (lf 4764803079) (lf 12282388627) (lf 139103053652125) (lf 3424633)) (node (lf 1812127763) (lf 1548349) (lf 15906717900) (lf 128653330300956)) (node (lf 50029859659787) (lf 7047094345) (lf 139104597278908) (lf 105565599039546)) (node (lf 100067236438150) (lf 1744981) (lf 3408193) (lf 917600))) (node (node (lf 110511187370119) (lf 1098981675520901268) (lf 827491) (lf 95667175669776)) (node (lf 1243039678253408274) (lf 16980091067) (lf 13577312604388730732592) (lf 15435874334)) (node (lf 121506572230805) (lf 15772246155) (lf 3260681) (lf 12885639232)) (node (lf 129205167022219) (lf 16443449557) (lf 3260747) (lf 133056611369066))) (node (node (lf 11476885643) (lf 66524816023607) (lf 127558852821158) (lf 85772107743256)) (node (lf 47830836371463) (lf 106115490054320) (lf 13724936101522781798484) (lf 16241279011)) (node (lf 35736342749209) (lf 14832771277) (lf 3408159) (lf 15435874371)) (node (lf 3288719399) (lf 66526426882121) (lf 3539291) (lf 3288719399))) (node (node (lf 5435957261) (lf 16711622809) (lf 7181262891) (lf 133051108442136)) (node (lf 119309428072601) (lf 1646787) (lf 1693419987324829752) (lf 136351119769646)) (node (lf 88521156264080) (lf 12396716465226405969936) (lf 3277107) (lf 15704342614)) (node (lf 35737416605713) (lf 1558295504352788506) (lf 3244397) (lf 35737416605713)))) (node (node (node (lf 2617434119) (lf 16308920467) (lf 138553297830044) (lf 3187075)) (node (lf 5570453523) (lf 33539064438813) (lf 925743) (lf 138548935098396)) (node (lf 102814874558603) (lf 14564270279) (lf 3187075) (lf 12482986042)) (node (lf 3825541159) (lf 5704933397) (lf 3547567) (lf 15435874405))) (node (node (lf 1138699) (lf 1396146674501828630) (lf 1892455) (lf 9664225296)) (node (lf 117108525703317) (lf 139101174472861) (lf 1666395641519816754) (lf 16643981342)) (node (lf 6936696433977169445004) (lf 6241755211) (lf 3178773) (lf 128655746220096)) (node (lf 1053944579064422538) (lf 48934106587159) (lf 3293521) (lf 16643981424))) (node (node (lf 9887797121270329483274) (lf 35737953443865) (lf 1908841) (lf 100065759117336)) (node (lf 83573018345606) (lf 1597507) (lf 16712114419) (lf 102266258800686)) (node (lf 53330676293663) (lf 15906480269) (lf 3178789) (lf 917571)) (node (lf 385063) (lf 66526963769417) (lf 3318163) (lf 385063))) (node (node (lf 114910844559497) (lf 1414163272303001642) (lf 129207851638955) (lf 10469269532)) (node (lf 7969822190145161576596) (lf 1745101) (lf 136905573990584) (lf 12214362166)) (node (lf 319523) (lf 1728595) (lf 3408183) (lf 16912449622)) (node (lf 62126769446929) (lf 68725987057755) (lf 3457393) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d60fa81ff0dc1 0x7d431b81f30c79 0x1f26191830083eb 0x1bbe3d6849f0ddd) (w 0x1bbc24e84a50de5 0x155631685548ddf 0x1f360a487cb8b2a 0x1f3e0a487cb0595)) (q (w 0x1efc3cb83e10ce9 0x1f4e08c81488fa3 0x1e3435f872d02be 0x1676299859c8fab) (w 0x185a3ebc1050521 0x1f6e2cc87d98c32 0x17923eec42f08a9 0x185e30b87df8c32))) (q (q (w 0x17823f0c15f0851 0x18b430947e38aaa 0x1f9e31685e08fcb 0x17842c3c62d0b0d) (w 0x1eb41ba864a8fd3 0x16a42ef85648fd7 0x15f23f6c2f50312 0x94412547e58fca)) (q (w 0xd3e1a787c88fdf 0xdee1bc837b0601 0x7a22aec5330ab9 0x63c12647f18366) (w 0x7cc16647f381ba 0x1e2420086988feb 0x1fe606c87d28fef 0xa6c34c47fb82be)))) (q (q (q (w 0x1a8c0d986a68ffb 0x2006062824a8fff 0x200e1ba81690851 0x1eb624d84a10f59) (w 0x56e0af815b0c8d 0x15d2402c225001d 0x95c11e45758c3e 0xb1e14e82c6900f)) (q (w 0x16523ebc2970fad 0xb2413f88098b0e 0x1322405c15f053a 0x189c2f1480d89b6) (w 0xae4148480f8c4a 0x204e3a5800e9023 0x166c40ac5eb0bd1 0x160240cc427102f))) (q (q (w 0x1f8c213452d8a5a 0x189431385968b03 0x173e31685ce9037 0x14c42c6481d8bc2) (w 0x16263138588903f 0x207c2ea48218aae 0x208e3a7800e903f 0x209638f811d023e)) (q (w 0xb2a413c5cf0c45 0x1db400748199032 0x20a6399800e8edb 0x3a415c753001d) (w 0x205c165482d8e36 0x20c6316857c905f 0xb2a419c7db09e9 0x20c42ca48358b3a))))) (q (q (q (q (w 0x20e61048280906f 0x90441dc5310b05 0x18642e3483d8ab6 0xf14420c559107f) (w 0x211631685c29087 0x14b42ac48478c26 0x212e380800e9093 0x1cd438182570ef9)) (q (w 0x213e0c8824e909b 0x1c1c38183d30e25 0x214e42285e090a3 0x156a42ac6270c49) (w 0x95c3cd45318a62 0xbd22adc7070e72 0x127c3e048578b42 0x624295856690b3))) (q (q (w 0x159e0d881e88a57 0xa3a42dc4db09fd 0x217e148885d80ae 0x131a430c1b30909) (w 0x10bc241486389b6 0x219e0c881e690cb 0x1714434c6270ba1 0x132a436c3f310d7)) (q (w 0xe1c1f9486f885e 0x21ce174830c90e3 0x1d8243ac2290491 0x21d243bc759093a) (w 0x126c35c48758322 0x64422d48798d76 0x21f60c881e890f7 0x21fe14e829b0d3d)))) (q (q (q (w 0x2206392829b0d29 0x220e34d829b0e55 0x221617482ef08b9 0x1e02443c6e5001d) (w 0x792444c691021a 0x12743da488b8362 0x884125488d8942 0x14bc2ff488f81b6)) (q (w 0x1ed425186f28a5f 0x127c24d86f08bff 0xf4c37b45ff8bfe 0x128c3ca46f18dce) (w 0x10143c048918dd6 0x1262449c6910f3a 0xbfc1be489586b2 0x7ac0f3489785fa))) (q (q (w 0x226e03686ea9133 0x1802302c6190c09 0x206c164489d8c5a 0x189c2bf489f8a16) (w 0x82414748a18c06 0x89c11782909147 0x229e42a8614914b 0x1472454c8090501)) (q (w 0x42af88ab8c3e 0x134427a48ad8312 0x22be1f084f489a3 0x180a458c4cf0d7d) (w 0x180425f46038c4e 0x22c436045358a6a 0x147c28e80008c03 0x9043f284f68a3b)))))) (q (q (q (q (q (w 0x22c60de81e88a3f 0x22ce12a82570cf1 0xa12404c8090505 0x14cc2c748b58416) (w 0x163e267850a8a67 0x188a457c25d115d 0x102c28348b78b0e 0x22ee12b82cc9173)) (q (w 0x62c45ec1ad03d1 0x23060d981e4917f 0x230e26682970a2d 0x8fa462c2570d51) (w 0x1b432348c7906e 0xfe426685169193 0x146411985129197 0x233e1058280919b))) (q (q (w 0x13da2dac61f0b69 0xacc28b48d188be 0x1bcc0f8864e91a7 0x62c12041f583ea) (w 0x122e245850c91ab 0x1a1a46bc25d0e89 0x8c428048d98546 0xf6c27a48db89f6)) (q (w 0x237e23484fa91bb 0xb6a470c1b503d1 0x814471c2dd045e 0x445585a091cb) (w 0x88c14a48ab85ea 0x23a61db851291cf 0x107a417c82f0849 0x10a220ec41d05fe)))) (q (q (q (w 0xeec262441f86ea 0x23ae1ea84248777 0x23b636e806d0c71 0x1092477c8410785) (w 0x23ce0a488f18fc6 0x132a47ac0cd0291 0x85c12548f78446 0x23ee313855691f3)) (q (w 0x23d447ec8210505 0x8bc27f48ff8216 0x240e15482c89203 0x10a2419c8330591) (w 0x241e1e2890590a6 0x1742484c17105b1 0xfd43e985d191f6 0xe0445548fb8232))) (q (q (w 0x8cc147490b8712 0x1f8c214490d845a 0x24460858148921f 0x23d406683d51085) (w 0x24561ff83f49227 0x245e1f9881d0849 0x175425e85eb0c0d 0x14a42c985b89233)) (q (w 0x131a48dc0010662 0xcdc243491d8446 0x20ee41d85c8923f 0x8fa490c209047d) (w 0x24960a489239092 0x171e2e387df0849 0x5223efc90f0291 0x243e06c88439086))))) (q (q (q (q (w 0x101414b81450d01 0x6e2493c5070a12 0x16ac17a4929900a 0x24ae15f89088b57) (w 0x10942bec7e70af9 0x203c28347e7847e 0x24be2f585c8925b 0x240a498c1b71009)) (q (w 0x1612499c5ed0b3a 0x9c427f45858b3e 0x24de1518280926b 0x189631386250a19) (w 0x17a42f586290a19 0x24e62c282428bd3 0x24ee017802d0499 0x662186c30d06d1))) (q (q (w 0x666124824b0056 0x24f6262822d0995 0x2506377893f885e 0x16824a1c0d90291) (w 0x168617a85ef0c3e 0x135c2d485df0c19 0x20fc1e1494585ea 0x92a4a4c5e5128f)) (q (w 0x137c27f494b8156 0x137c10c84c6929b 0x24064808516929f 0x136c18083ad075e) (w 0x169417a49518926 0xe4c17f84988b4b 0x10bc26f84c70162 0x1b944a089510dde)))) (q (q (q (w 0x254e11384c692a3 0xc2c22e4955929a 0x2566235845492af 0x1be426384cd124d) (w 0xd7c05780b1014a 0xc041c9849306ba 0x10bc4a084890dca 0x46414149278dde)) (q (w 0x121c49881ad0dbe 0x1b941b3830b0d46 0x126428b8297085e 0xbfc1d883af098e) (w 0x17ac311858d124e 0xf042e185c90c5a 0x25041bf86e70de2 0x10bc4a889590606))) (q (q (w 0xa422e1c6e90dde 0x170c37545c98466 0x18b626d85128b87 0x132236fc4cd0a15) (w 0xda2493c4df0432 0x4641fa49318606 0x16a62d482f492a3 0x1b824adc61709e1)) (q (w 0x17ac2ea495d8596 0x257e06c823e8bab 0x10923f4c7e90501 0xa5c16b49339266) (w 0x2564185892892c3 0x16c26584c509ba 0xccc18044dd8dca 0x10bc24086e509ba))))))) (q (q (q (q (q (q (w 0x13762e186ef10ca 0x2196125802b0491 0x10ca494c26f09fd 0xbb41c9443385de) (w 0xe4617683908727 0xce21cac2ed0729 0xbac1a7433985d6 0x7d616181f4869f)) (q (w 0x11920d7c181035d 0x10f426b44658872 0xcc6171833089af 0x135226cc43d09b1) (w 0x60c10944d5887a 0x8460c182108427 0x1242107c183041d 0xb941c644918876))) (q (q (w 0x6360bf818c871b 0x10b2182c2e10609 0xb3c43a442d830a 0x21d6171891a859f) (w 0x1f4a485c2e51215 0x149c000491b82aa 0x14a629480008a4f 0x2290c5210001)) (q (w 0x149400045238a46 0x14962af81888003 0x6222afc5610311 0x15940c445618ac6) (w 0x158e2d182f48313 0x129a17ac5a705e9 0x189c2a744a78bfa 0x151630c85448a9f)))) (q (q (q (w 0x15422a3c5eb0a8d 0x167c2a445518bd6 0x154e2cf85528a93 0x16b22b2c61f0bdd) (w 0x187c2b4459f8c3e 0x148631085208ad3 0x148a2b1c6210ac5 0x18442af45238c22)) (q (w 0x168e30885a48abf 0x16da29bc5fb0a6d 0x17ec00045a58bf6 0x15862fd85608003) (w 0x16c217ac5fb05e9 0x177c2df45a78bbe 0x16c62ef85cc8b5b 0x16a2293c5df0a4d))) (q (q (w 0x164c2a645a98bbe 0x15ce2c985728a9b 0x14a22bdc5930af5 0xb9c21645298b26) (w 0xbbc218442d886e 0x16de177800e8b27 0x3a16fc2df001d 0x1ab400745bf8eaa)) (q (w 0x177e3ac800e8b9b 0x3a2f5c765001d 0x1a2c00745ef8ec2 0x17f63b4800e8bf7) (w 0x3a308c75d001d 0x53447f46198c82 0x18860ac89128c3f 0x24da313c5890501))))) (q (q (q (q (w 0x46447a4641821e 0x1d5614d82c88d17 0xa5247fc0570375 0x149c2bc49138376) (w 0x13d442383c2926f 0x189e313855692c7 0x250a4b2c7d909ed 0xebc1dd4967821a)) (q (w 0x131c1d884ca8777 0x25ae153852a92d3 0xe4a4b6c0ab0725 0x654126496f8162) (w 0x25ce0f582ca92e3 0x1f6e16687db09ed 0x23d24bac37f0991 0x8243f74977821a))) (q (q (w 0x15641ed89468fdf 0x25e61598518928f 0xfca4b0c25112c1 0x21ac1e1497b904e) (w 0xe1c1ed80cd07e6 0x258e067896292fb 0x142a4bfc5d107e5 0x11cc283497b92f6)) (q (w 0x11ce42a83f1097a 0xb224c0c4bb07e5 0x12ec28549838f96 0x261e15c8516930b) (w 0xf0a4a3c0cd128d 0x8244004989819e 0x258e12e89629317 0x13d24c6c0cd0785)))) (q (q (q (w 0x167430982c91186 0x17e24c7c5cb108a 0x7344c8c4910b52 0x265622484bc9327) (w 0x265e11f84bb09e9 0x21d24ccc03b0201 0x12343f6499b8682 0x1394480448d891e)) (q (w 0x26760828148891f 0x250a4cfc4970a25 0x133427f49a1820a 0x269628582511347) (w 0x269e086840507e5 0x20ba48cc91907e1 0x6a423249a982ce 0x105420b83009357))) (q (q (w 0x26be1bf83f0935b 0xdfc240832f07e1 0x23a24d8c4dd085e 0x17dc24848e9876a) (w 0x26ce11682908bef 0x1b822d0c5a10859 0xb3437049b5857e 0x26e62178480936f)) (q (w 0x131a26bc4d709e1 0x33435149bb89c2 0x6224dec9090cba 0x26ac27a49bf84c2) (w 0x5cc16d49ab89e2 0x168c2ec84109383 0x14240e582ca9387 0x203c21249c5854e)))))) (q (q (q (q (q (w 0x205c212480f8a16 0x6324e4c2c9138f 0xbec24c49cb8ada 0x115a4e6c9b90b86) (w 0xa4a190c45d0642 0x149c4e549cf8566 0x25264a484249397 0xa4a4d4c29b1351)) (q (w 0x5224e8c2950452 0x47c14945818b02 0x26ba4eac1b713a7 0x26be4e6893f065e) (w 0x12624ebc2230491 0x6ba4ecc48106ba 0x109a2b7c55f0ade 0xbc0cb45e98bd2))) (q (q (w 0x932017c45708aa 0x13fa4edc24f044e 0x119c22a49dd8792 0xf9c1f2830093bf) (w 0x9e415d890893c3 0x279613c82dc93c7 0xd5e1da83570f91 0x1f2628c84930601)) (q (w 0xb224f3c2790a01 0xa7416549e9853a 0x139c13584fc93d7 0x27be15b851693db) (w 0x15ac0c649f189ce 0x56406689068ad7 0x27d613584fe93e7 0xad44fbc2150521)))) (q (q (q (w 0x27ee26f89f493f3 0x100428b82c10d01 0x32c0a449fd87f2 0x25c606e897093ff) (w 0x1322500c2230521 0x131a501c4df043a 0xc124b7c4c512de 0x14a443a85b305e2)) (q (w 0x840268097812e 0xf0c1e083f107e6 0x6760ce87ec85e3 0xcc220ac415091d) (w 0x1202247c8570b6a 0x136425e45b58866 0x94413c89b6940b 0x12cc28384cd09fe))) (q (q (w 0x10b450249b78956 0x16a430585f1140b 0x8404b4a0785ea 0x25e02683c10786) (w 0x1334504c27709fd 0x123c32e83410a0e 0x25c1e883cb07aa 0x21541f883f3009a)) (q (w 0x17842f188450b9e 0x1bac36186e30dda 0x282e37c843f070e 0xba4c4c3d51311) (w 0x123a017c50104e2 0x8b42e44a0d809a 0xb40148100941f 0x84182402990e6))))) (q (q (q (q (w 0x141a010c3c30782 0x12a626784f10952 0x16d2178c38705e1 0x12a22dac32f087e) (w 0x178c2f288550fb2 0x12c416644a98846 0x1044564a1189ee 0x185c2124a138392)) (q (w 0x28562b185ae8c2f 0x14aa50bc2fd0835 0x13c20fcc1f903fa 0x12ac2578507114e) (w 0x8fa254c4cf0952 0x16d41f848a78976 0x2114236838705e2 0x26d434045b58b9e))) (q (q (w 0x26c62e189b09433 0x135250dc17305b1 0x26c250ec5a90c1a 0x26c622f87dd060e) (w 0x137250fc45f08b5 0xfc43ee837f08ce 0x141c1d18a1c9443 0xbec17f83e88747)) (q (w 0x288e18183c487d3 0x178442285cf05e1 0x26dc21342f1884a 0x16742f18623136f) (w 0xfc42eb88690b9e 0x289e1168248944b 0x13fc280836908a2 0x1974512832f04e2)))) (q (q (q (w 0xbc41e486f107aa 0x1b8c361846d087e 0x28a637486e7070e 0x167442a85e5136d) (w 0x26de2e585c5107e 0x3644db8931078d 0x28941978a290dba 0xf2437883d50cba)) (q (w 0x1b0c371843f05e2 0x1b9c37483870d46 0x45c24749b788da 0x1bc450584269453) (w 0x26dc178836b0792 0x1b0c37186ef093a 0x1bd437c86e90dd6 0x26de23686f30dce))) (q (q (w 0x282e37b86f10951 0x1a024dbc9b70bfd 0x54c32e86e113c6 0x282c4db815902be) (w 0x1be435186eb0de6 0xd9c51049b78dea 0x173c37789cd065e 0x282e37484250bc2)) (q (w 0x119c512837f09b9 0x10bc4e6802f065e 0x197437786f30df2 0x1b9c50583c907aa) (w 0x26ba017c5ff0dd2 0x17fc26ec6ef0b9e 0xbc37884250bc2 0xcf4514402f8dd2)))))))) (q (q (q (q (q (q (q (w 0x1baa4e6c3f107e6 0x1bba017c9b7005e 0xdfc4a049af935e 0x171443489ae9283) (w 0xa5c255850c935f 0x36436e826d137a 0x108c4a089af0786 0x1be426e85e10c46)) (q (w 0x57c37081590cba 0x137637981530d02 0x52c4a0c27305b1 0x57c37081590cba) (w 0x1bc426e85fe935f 0x1974370868113c6 0xbc0ac815f02a6 0x1a8c37386eb136e))) (q (q (w 0x1274178402f8dd2 0x139c23384fa89bb 0x1a0419d84150602 0x1bbc24e810d140e) (w 0x1b942e7889d07e6 0x1bcc28186e30dda 0x281a20ac46d09da 0x27342e98605093a)) (q (w 0x10542f0842706da 0x13741e483d10796 0x1b0c37186ed08da 0x13b437983870a06) (w 0x105437884dc882b 0x1b8c37985ff08da 0x178220ac6e70d86 0x183227dc4250b6a)))) (q (q (q (w 0x105437a45b58b52 0xfc220ac6e90d46 0x13141bf8917012e 0x11b4377849d085e) (w 0x10942f085cf108a 0x1b0c37184db012f 0x26c427846e58de6 0x1b8c04b86ef099a)) (q (w 0x17842e786f30d86 0x1bdc21285e50fb2 0x105437486e70dca 0x136c504865c812f) (w 0x25c1e486f107aa 0x1bac01784150dce 0x28644d740978bfe 0xbc04b815f02a6))) (q (q (w 0x255a017c6eb0d46 0xc2c22d4097832a 0xffc3744415832a 0x1b0e01786eb0df2) (w 0xdc4230895b0851 0x215c2cf80208dcb 0xa5c15f895c92b7 0x181a4aec4cd0a2e)) (q (w 0x281c4ad89b1925e 0x26f626684c0936f 0x9c4125820913fa 0x33406c865d0dba) (w 0x211444e83c3018a 0x26dc1b884290bc2 0x140c37186ed09da 0x11b41c383fb07fa))))) (q (q (q (q (w 0x13344fe465d887e 0x1784422895b0dca 0xfec1fe86e30dda 0x12cc4ae46e5887e) (w 0x10b42ce8603097a 0x256c2b285cb0b8a 0x1b94214837110ae 0x1bcc351865d0dee)) (q (w 0xff41fc86e30dda 0xbc200868107f6 0x1bd437383870dd6 0x10fc361846d0dd2) (w 0x27f232ec5ff0dde 0x1bc4375802f09ce 0x1b0c37586e90cba 0x257618389de8cbb))) (q (q (w 0x170e217862d0b86 0x184c26b84af0851 0x20fc422860d0bca 0x10a41b8895b0b52) (w 0x170c1bf86f70dca 0x1b8c376843f127e 0xff425c850307f2 0x1b0c32e86f307f6)) (q (w 0x1b9c37786eb005e 0x1a428e45c38dd2 0x170e2e185fe8c1b 0x1ba437884db13f9) (w 0x170c01786c30cba 0xe1c1e145c38dd6 0x57c4da89ae8c5b 0x1ba420086810d46)))) (q (q (q (w 0x1bac2e186c3005e 0x170e1c383c0805f 0xa4232ec4cf1065 0xccc2ff46c3900a) (w 0xfc443583c68dcb 0x1bb640f82828dd3 0x145a379c4e709fd 0x138428b46f789ce)) (q (w 0x26be270851492b7 0xe1c4dac97f1285 0x273621784c6936f 0xfca4efc35500c9) (w 0x10bc4ac49e3821e 0xac055800e92b3 0x79c0c9843093fb 0xae434144318366))) (q (q (w 0x281e1ff84010e2a 0xa4a505c1b50909 0xe943f64a198362 0x4ac0d181c90692) (w 0x102c49943a5825a 0x288626487109267 0x2896154840b105d 0xa52514c2630e25)) (q (w 0x15c0074a2b8366 0x28be2178486945b 0x28c614181ad03c9 0x28ce28e853f016d) (w 0x28d623084630919 0x288626684cf1441 0x28de1f082631391 0x28e608881150a51)))))) (q (q (q (q (q (w 0x28ee0f681ef0a49 0x28f614e880913d5 0x28fe08981170a4d 0x54c37e82bf0d05) (w 0x10044d44a4182be 0x7b40f781889353 0x291624e870e9487 0xffc3824a478e16)) (q (w 0xda423c88cc9493 0x1c5424d870d07f2 0x1c3c24e870b08aa 0xc8c18f83291492) (w 0x1b74100808a9493 0x57c24f86390dfa 0x13ec387814b02ba 0x11e435287030e0a))) (q (q (w 0x1bfc3ee871106d2 0xcac19183c90d8a 0xc7c19484551492 0x126c387431f8e16) (w 0xc7c195c70d0647 0x245a18fc707148a 0xeb426244fb8802 0x13e44b74a49876e)) (q (w 0x1f7421789591492 0x2566199836889f3 0x1a0c525c2c10a2d 0xed41ff84010e2a) (w 0xb72526c705076e 0x197c100808b01f2 0x5740ac86fd0c72 0x293426e814b02be)))) (q (q (q (w 0x1bfc35287070e06 0x127c36e846d0d8a 0x1c444ac83010e0a 0xf2424e870b09f2) (w 0x1c3c1958701063e 0x3e60d982928117 0x1b7426ec49f0e1d 0x29362178a4889f3)) (q (w 0xa5c160861f0d05 0x12641f285170cbe 0x120424381ad08d6 0x22c1ab831f08aa) (w 0xedc17f86a50e02 0x17b441a86fc8c3f 0x79421481eb0402 0x145c23d82971482))) (q (q (w 0xd5c1b583c911d2 0xfca41ac3b70e02 0xdf2520c423103a 0x29041ff8715106a) (w 0xdac18f81190c3e 0x2934388838705fe 0x1c1c1b18a450e16 0x1c0c1e4808b0d4a)) (q (w 0xdf441a84988c3f 0x1bec0d98861090e 0x1c1c352831f0c3e 0x13e4045836305fe) (w 0xe1c43a83f68c3f 0x26e4381871101a6 0x1f4c08c806900d6 0x21842ae85cf0df6))))) (q (q (q (q (w 0x1c2c36e85ed0bc2 0x127424f815d083e 0xd641bc870f0c72 0x1c04180834f0676) (w 0x22c18f83c90d8a 0x1c1c30f86a508da 0xe4a045c32b0e0a 0x114c0f4434f875a)) (q (w 0x6d4243808b06b3 0x127424d870b0e1a 0x66c0f4461f8e1e 0x29061ac8486906b) (w 0x187a527c2290a2d 0xd9e27c808b06ce 0x1c52211c3ff0845 0xfe41ff84cd0a36))) (q (q (w 0xa0c1f984bd052e 0x171429988690c06 0x4642e183870b96 0x6b437d87050e0e) (w 0x1214430842b0e22 0x1c0c18184811372 0x11ec1ac451b8d4a 0x170c1c3886c86b3)) (q (w 0x1c4426f896e8c3f 0xfa408c83ff0c3e 0xc0c1e487050e0e 0x1bec045870305fe) (w 0x1c541ac84870366 0xccc352851b0926 0x291c387849f0dba 0x1f821acc08b0792)))) (q (q (q (w 0xcbc28d43e990a6 0xe1c38383ff07e2 0x1c142e185c510d2 0x1c5404583030792) (w 0xc7c1ac830111d2 0x1c4452384f90e02 0xd6428184988a37 0x104a28dc7030a36)) (q (w 0x35c2ed87d302be 0x13c19888750b4a 0x187c1fb8283067e 0xafc37d86fd0232) (w 0xe1c36281250572 0x21a42e585330aba 0xa5c38a85c30b8a 0x187c20087068b4b))) (q (q (w 0x2342d28683021a 0x1274385830b1096 0x146c38a85170e1e 0x22c18183c90e06) (w 0xed41cb846d06ce 0xd641808705076e 0x1a943888701063e 0x22c5268a468117)) (q (w 0xd64380831f0602 0xeb44b6408b8656 0x109440e83f0863f 0xfdc43583c086b3) (w 0xe5e10e828e86cf 0x25021dbc5b509ad 0x89414844d78576 0x169615d82d88a37))))))) (q (q (q (q (q (q (w 0x131a2dac4991371 0xa3a30fc21d09be 0x19f240ec293015a 0x82c25f486d82ca) (w 0x117c0c5851e91d3 0xb2a4b6c45508ba 0x2a400748099012 0x29460d889d0949b)) (q (w 0x932529c18f1161 0x65c22e4a558322 0x295e0dc8486832f 0x145452cc35d0835) (w 0x8b427e4a5b8a2e 0x297e10584c094bb 0x22b2530c20b0479 0x17a531c2e7086e))) (q (q (w 0x1e6202fc5230a72 0x136c4b745398992 0x89c27f4a659492 0x299626d84c714ca) (w 0xd4e2418353090d 0xf0a533ca4912dd 0x57431e4a6981b2 0x1092535c7390d52)) (q (w 0x127c3a04a6d8816 0x2556533895494df 0x299e32882010e85 0x7a2538c387122d) (w 0x3741274a73831e 0x8c42634a75831e 0x185e30b84f494ef 0x117253cc30b0061)))) (q (q (q (w 0x8bc1474a7b885e 0x29fe181845c94fb 0x29f2540c3af0725 0x100434f4a7d844e) (w 0x10043424a8387fe 0x102c3c74a858e42 0x18b2543ca830d1e 0xabc16c45c78b8e)) (q (w 0x2a2e1ae84969513 0x2a3628b85150366 0x7a2547c23114fa 0x6cc2434a918326) (w 0x2a5601587f09527 0x1d0a4bac4cd12e9 0x2a1c4494a978992 0x146c05784c89127))) (q (q (w 0x145454585168a37 0xabc54782d89517 0x2a6e0c981e69533 0x1a8a54ec02b03cd) (w 0x6540c786b7094a 0x2a861948468953f 0xa42551c4fd09fe 0x8b4119890d00ae)) (q (w 0x2a9e15982d6954b 0x2aa627382b70a29 0x25ba555c3ff0d61 0x16d2556c42f05fe) (w 0x173419b8aad14ca 0x10bc26f84c70162 0x137c2624aad8616 0x2832556c42f155a))))) (q (q (q (q (w 0xfc41f983cd07ae 0x188c42285cf0782 0x51433e84050a0e 0x1ad435580af0d62) (w 0x1334119837f0d5e 0x24f41c980a512de 0xd741af84930d82 0xcec19989b90912)) (q (w 0x1afc217846d05fe 0x283624f86ba814b 0x121c0da8aaf8d46 0x10bc1c785cd066e) (w 0x2ac427184c49563 0xc1c55680a50602 0xc0c21786ad0616 0x138e1ed8962814b))) (q (q (w 0x138423582fb0b69 0x86426384df0b6b 0xc02d81b5032e 0x258e05287dd085e) (w 0x6e405881930b99 0x137c30f84c5098e 0x17340c981b8955b 0x131426380b1043a)) (q (w 0x11f455685b51563 0x2943ee842f08ba 0xffc35945b592c6 0xf4c3594ab387e2) (w 0x2acc2e987d909e2 0x1b041bf86b10d5e 0x1afc26684e1127a 0x10bc22e8aad1562)))) (q (q (q (w 0x258c05287dd08be 0x16d62da89b9065e 0x1a8c0c983370b99 0x29422e86bb093e) (w 0x87c21785b5090e 0x131c2708498814b 0x16d42418353014a 0x140435f40a5885e)) (q (w 0x1ba22dac3c907a6 0x1bc437546a3870e 0x258e192846a8de3 0x19b2137c26f0a01) (w 0x1e6a280c3d307b6 0x26e6280867907aa 0x2ab63b883e10cd1 0x19ca4dcc9b90efa))) (q (q (w 0x1e62558c79507aa 0x792559c67707aa 0xd7c0324ab5836a 0x51c28c8051156f) (w 0x29435e4ab98286 0x130a55ec6b71577 0x26c61c3862d1362 0x293255fc14d13fd)) (q (w 0x2b0614882930362 0xb622b9c5730b71 0x1aca2dcc2790562 0x56e0ad863302da) (w 0xc020b6c25b09ed 0x2f4081425b89d2 0x82426682369587 0x4ac140850b016a)))))) (q (q (q (q (q (w 0xa8c2a7858910aa 0xa6c0b38818816b 0x278413b8ac29033 0xbec17f83ea9587) (w 0x10d61778434958b 0x277a4fec2ed13f9 0x56c53549df80aa 0x135e0b884d694d7)) (q (w 0x16e2280c5011559 0x5344bb45b982e2 0x6160c28a6292ef 0x27ca50ec43d1439) (w 0xb8c24749f387aa 0x28960b38a24891f 0x28d2246c43b0919 0x140714a358872))) (q (q (w 0x89428d40e181c2 0x8960b58a3681c7 0x1ca218c0070861 0x276a28dc5230a7a) (w 0xaa444f453d831e 0x28de40a842493b7 0x298e13382bd05ad 0x2ab623e805b0379)) (q (w 0x79a563c26705ad 0x8a41254ac98316 0x9340c88aa29597 0x115c190846a959b) (w 0xeee1dd896e8643 0xd4e24183530931 0x115e3c0862d0ee1 0x133c3bf4acf8f32)))) (q (q (q (w 0x29c0904ad18ef6 0x269c413850a95a7 0x2b560538290904f 0x12f247fc8ff0521) (w 0x6441904ad7870e 0x2b6e0f082d695b3 0x1c4a2c8c5610b21 0x48256ec711099e)) (q (w 0x2b7e40e829300b2 0x10ca570c0cd0c59 0xb440f24ae38326 0x2254229836895cb) (w 0x424083852895cf 0x2ba61ba84268213 0x2bae44787f30b99 0x215436fc6df09fd))) (q (q (w 0x2bbe10a829495db 0x92a578c223051d 0x275e11189d70056 0xac579c2150495) (w 0x2bde0c781e695eb 0x21f257cc3db0c59 0x121c24b4afb8362 0xc26184836895fb)) (q (w 0x92257fc221051d 0x102c3594b018322 0xfcc4ba850a9607 0x2c1624e86b692eb) (w 0x2c1e35e80a50d71 0x123451a83d709e1 0xf6c067851e946b 0x82c11f451f84ba))))) (q (q (q (q (w 0x2c2e13a84fc9613 0x92a586c2b70521 0x85c1244b0f845e 0x129425187aa9623) (w 0x464085868e9627 0x2c5e159828e962b 0x19a258cc2b30a29 0x19258dc0d90196)) (q (w 0x2c760a3814300a2 0x19f24ffc11913fd 0x1a1258fc10f0232 0x3343814b21821a) (w 0x191a58dcb1b0cbe 0xb62591c15502b2 0x1b435f4b25857a 0x2ca606c8240964f))) (q (q (w 0x26ea595c10b157d 0x63c3f84b2d843a 0x9540ab82c8965f 0x2bd657a824c9663) (w 0x9fc140804b035d 0x2cd61af84989667 0x2cde3ca849b0f2d 0x1bac59cc49f0f2d)) (q (w 0x2a9456a800e9677 0x924125802b0466 0x269a59ec22d0462 0x22240a48b3f8ba2) (w 0xb64484814b0d22 0x76c1204b418f02 0x15642c4852d0506 0x18c20c4b438aae)))) (q (q (q (w 0x297a20cc143027e 0x12743cb4a5f870e 0x13542bd860e968b 0x13344ee44d58422) (w 0x2d1e285842513bb 0xb6a5a4c2030111 0xbb449e4b4b8402 0x1014413493d85de)) (q (w 0x88c26448278552 0x1bb637683f4969b 0x13dc0d380171159 0x1f6416680ed078a) (w 0x17942ce8549108a 0x109414c85ed0bc2 0x15142f24b4f844a 0x2e41a280eb0852))) (q (q (w 0x14742ee853f0822 0x45408881191472 0xf141cd801d0216 0xfe43c7898f0786) (w 0x1d3436680cd169e 0x44408a81190f06 0x28e42e045dd82ae 0xf0c1e2801d071a)) (q (w 0x19741648595108a 0x2d3c2ee8407053a 0x1e0c08a811102ae 0x33408c86cd0e9a) (w 0x140408c876f0f02 0x2e407745dd81ce 0x14742d5853f0632 0xa0c21480470a52))))))))) (q (q (q (q (q (q (q (q (w 0xfec2c38545102a 0x16642cd840107fa 0x55c16482250b2a 0x145a077c0c9018e) (w 0x2d461fc8b4f8462 0x2d4e2cd8815084a 0x28ec29d81fb00e5 0x12428e85210a4a)) (q (w 0x5244a880c70192 0x17b42f0855d0b9e 0xb345a88157084a 0xa7414c877f16a6) (w 0x1d240ab8251052e 0x1f3251dc6cb0ee6 0x1dbc51d82c901de 0x1d243b986cb0ee2))) (q (q (w 0x1774073850102ae 0xdbc3ef40ef84a2 0x158417a80330d9e 0xa6405c85410a6e) (w 0x5c04a82e50536 0x10e40d383ab063a 0xf0c1e282c9059a 0x13dc27a80ed01d6)) (q (w 0x1f642a2883f0b2a 0x33447a85590aaa 0x94428085dd01de 0x1de200bc15701ce) (w 0x2563bb80338936 0x3be321806d0d5d 0x16aa0d3c5f90921 0xd4a203c409080e)))) (q (q (q (w 0x3741264537835a 0x17760c989568ac3 0x63251dc21b0521 0x298400f8b33030e) (w 0x161c4188b090416 0x2cce08e8812830f 0x23a25a8c1910fe1 0x632474c77b15a2)) (q (w 0x7c29285698ad2 0x2d561ff842696a7 0x26425abc1fb06ed 0xe6419e83150396) (w 0xfcc21384250a1a 0x161c2ea88150c46 0x28f414186ed0b1a 0x57c14e83ff0232))) (q (q (w 0x1dcc3a4876f16b3 0x1dd25adc735035a 0x2d7e2178b5d893a 0x2d6e3bb8b5b098e) (w 0x1de25b0c1190edd 0x2d8e1e487e10966 0x202c165884d09fe 0x16542c6881502be)) (q (w 0x1cd414e827f0b0e 0x2d9e24e877896cb 0x28e406a801b0481 0x101c41885870506) (w 0xb2444f83df0b2a 0x1d243be884d1066 0xa7438186cb0ee6 0x133426f873502be))))) (q (q (q (q (w 0x17da1efc1ad16b6 0x12b4204855f8abe 0x1334284850b0396 0x16543118b650596) (w 0x202c2c3825104a6 0xf7c3bd820b04fe 0x1c0c365877302be 0xf7e0d68735053a)) (q (w 0x1dc22fbcb670ee9 0x1c7401986af07be 0x2d6e250877487bf 0x140c3bc8b5f06a5) (w 0x2d96199848496bf 0x7925afcb5f0eed 0x28e42f94b6783d6 0xa04474801f085a))) (q (q (w 0x161c44e88071612 0x140c36587491062 0x23a63bd820b053a 0xc6c1a584ad1321) (w 0x163c28481cb0742 0x188c16384f509e6 0x2b4447485950c26 0x1dcc3a4877d109a)) (q (w 0x1dec39a829d0a06 0x15c40c342c78e06 0x34402585270ada 0x8f45848281003e) (w 0xb242ca88310b0e 0x82c14e815f1016 0x1dec36587490ee2 0xa0200fc5f7087e)))) (q (q (q (w 0x14220c3c58716c2 0x12cc25687e113ba 0x16542f086230596 0xa740af8779030e) (w 0xb1c00f82510ee2 0x82c39a85f7087e 0x2d7c35787030ef6 0x113c0f4401f83a2)) (q (w 0xf7c019801e858f 0x25a41c9401f8e3a 0x62c12140338996 0xd2e5ad87768637) (w 0x131c1bf84cd12f5 0x10bc04a43a18996 0x4641ff83a107bf 0x1abc3b785f70ee2))) (q (q (w 0x15c60da84868743 0x246a1d0c3a10e39 0x24223f0c3ff11e2 0x15743e98b1b14ee) (w 0x132c1bf83f30bae 0x1dc41ff83df0232 0x1a34357876f0bee 0x1c741d082970546)) (q (w 0x135c58d43a1803e 0x2154434897487bf 0xf7e1ef87d29017 0x21d2474c5331461) (w 0x354024833d08e2 0x2454213850d01a2 0x175440a86230fa6 0xa042c685870a62)))))) (q (q (q (q (q (w 0x123a484c3ff0232 0x11dc19e8385062a 0xfcc2128427009e 0x21a42f08285122a) (w 0xf7c2ab85550b12 0xffc48482a30d1a 0x1c0c10586cb0ee6 0x1dbc38e87710232)) (q (w 0xe844bac6af0ef6 0x135c33443a1803e 0x54c0ac897b8d1a 0x25ea5adc77114ef) (w 0x8043218155029e 0xe845ad86ae92f7 0x9d427f401f803e 0xdd45aa43a189be))) (q (q (w 0x2d6e12a823e96ab 0x1dba5afc15f0ee1 0x1c0c36589099212 0x1cd414e801f0412) (w 0x2cc25b4c7710e3a 0x19a458d8255118e 0x2d7c39a48c78e06 0x22aa5b4c6af16d2)) (q (w 0xeac0478019062a 0x109c28583490082 0x4b40958149084a 0x154429888150c46) (w 0x102c140858d0b0e 0x1c0a1a4c2a30216 0x24263658a771212 0xe8c2d48471094d)))) (q (q (q (w 0x140421f885506ea 0x160419e831507ba 0x23ec3f085f70aae 0x1dbc08c83df07fe) (w 0x29dc0e887730e92 0x1abc26b8b1b0cd2 0xf7e10089c087bb 0x242414b83dd0c86)) (q (w 0x1b2c53b83490d1a 0x12e435787490ee6 0x4641ff858087bb 0x7c10483dc894f) (w 0x29dc4ba8b690e3a 0xb6200fc6af16d2 0x7c3b843dd844e 0x17de2c38a30803f))) (q (q (w 0xd744f047e196c2 0x1dd421789ba9213 0x105c3bc8497093a 0xb0427085170a2a) (w 0x1ca4bac01f0efe 0x2062039c1d100ea 0x165c2a7812d00ee 0x1dba03bc29b0596)) (q (w 0x190c3b880770802 0x11c290853b00e6 0x244414180d101aa 0xb2c2ca85550b0e) (w 0x42c14d86cb0e92 0x1a3439a870303d6 0x1ce38e86af12ea 0x213203bc8e90bd9))))) (q (q (q (q (w 0x1dd4164842f10c6 0x126c24e85950eee 0x1dfc3bc87350bee 0x42c39a829b003e) (w 0x25d4039871d0d1a 0x1f4c3b740738d5e 0x17de160895a8a77 0x165240cc40113c5)) (q (w 0x82c39a82cb030e 0x1abc0f587030ef6 0x13661ce84d8830f 0x218e14b85170efd) (w 0x2c2422381a116a5 0x1df442684f3100e 0x1dec10586cb0ee6 0x68639a82990e06))) (q (q (w 0x1f6443184cd09ce 0x1dfc2ca85991062 0xb3437b884c90c7 0x7ac3bf81d110c6) (w 0x61e0c38735052e 0x2134431c4e71495 0x1c743f085950592 0x1f8639a801f0efe)) (q (w 0x298412880bd046d 0x23a638e81e70316 0x1ddc3ba895d0f91 0x13943bc849b093a) (w 0x133425f81a10856 0x20c444e87d911d2 0x7443a585950b32 0x1dec105801f0efe)))) (q (q (q (w 0x68614b871d0e06 0x17cc309842d0a69 0xb3425881f909e6 0x1b2c3b9877d109a) (w 0x139c24e849b0e6a 0x82c00f877f0ef2 0x133438e87030ef6 0x7c3bf81a10a2e)) (q (w 0x1c740c387e1052e 0x68603986af003e 0x12c627f8b630ee1 0x213400f877f09ce) (w 0x205416482cb04a2 0xa042c685870b2a 0x42c381877b0416 0x1c7439a868d0536))) (q (q (w 0x1cc35781a109cb 0x1a342fb81868343 0x16542c382810216 0x1cd43bf81eb0596) (w 0x136c25841878d5e 0xb241658251109a 0x16342c388150b2a 0x1a34272810b0502)) (q (w 0x1dfc38e81870fc2 0x8243578735003e 0x8b428b41878342 0x1dfc0d08187052e) (w 0x1cc3bd4187803e 0x1c0c38e82090416 0x68646386ae80e7 0x68414b895b0efd))))))) (q (q (q (q (q (q (w 0x7c03981870e6a 0x160c298853a8343 0x1c743818b1b1612 0x19a412a81a10ef6) (w 0x1abc39a8703030e 0xe6419e88aa830f 0x34406a80490343 0x25441f98425084e)) (q (w 0x14c42ea88150fa6 0x1dc408c82810b1a 0x1d244d6876f061e 0x1abc3a586cb0ee6) (w 0x42c45444b187f2 0x354020851c89cb 0x724292891101a2 0x16342a88531025a))) (q (q (w 0xb2c16482530502 0x1c0c36587730e92 0x139408583f90e6a 0x1abc38184b10d1a) (w 0x35402381a08963 0xfcc212842701a2 0x20540a4828512a2 0x166c2aa85870b9e)) (q (w 0x25420d0c1190b2a 0x11c0248285103e 0x52406880d50a3a 0xe141f140478232) (w 0x21a42f083f3084a 0x1dec02385570aaa 0x14940c485b110b6 0x213412b825307ce)))) (q (q (q (w 0x1b2c3b9874904a2 0x46418780e70e06 0x7f43bc43858e6a 0x1dcc3a480470a4a) (w 0x16ec5ab40478d96 0x16ac2b1818903f2 0x109c1cc833d0b52 0x17844a883f3084a)) (q (w 0x11c2ab855510d2 0x4640d08385059a 0x26b43b7830f0ee2 0x12c414c829b0d1a) (w 0x1d2c36587730e92 0xfe435787350e06 0xa641cc819c808f 0xcf41f9823b084a))) (q (q (w 0x14b42f08b31059a 0x15540d0858110d2 0x1f4c47d85570ab2 0x1dbc18787710232) (w 0x1b2c3b98749135a 0x67612a83f90e96 0xa6c08586271655 0x19a458d819d0d1a)) (q (w 0x1c740398187008e 0x1cd400f877f0e06 0x1cd43578b5f0d5e 0x1ce26d8516808f) (w 0x233a0c3c49b0eed 0x2c220cec5950b0e 0x1dec12e841f0afa 0x17dc3348b1b1372))))) (q (q (q (q (w 0x1de43be870309ae 0x1dc44bd82010c86 0x2c6c48d876e8343 0xb5a0fec4d70cd2) (w 0x7c3bf82bd169e 0x157429d423b808e 0x2c6c4dc84250bda 0x6121c2c77107f2)) (q (w 0x12dc034829f08c6 0x227429788cf097e 0x179c06880d50a66 0x109c2c085ed0bc2) (w 0x1a34085876f0802 0x1dc41ba86af0342 0x1de4100864303d6 0x146424484cd0efa))) (q (q (w 0x82c11882d90296 0xaf428b84e10ef6 0xaf43bf41858e06 0x11c0c2823a8343) (w 0x61638e801f0efe 0xbcc02e80b70251 0x14fc4a8849b10ea 0x354034851d0ede)) (q (w 0x173c085891101a2 0x1784346855d0aa6 0x109c07384d70bda 0x1b2c3a4897b070a) (w 0x1dc41ba83f90e06 0x1abc10086430ef2 0xaf413982d680bb 0x61402e8a77070a)))) (q (q (q (w 0x1c7400f877f008e 0x1bda02ec6af0ee2 0x7c0d040d1857a 0x34402e40d5808e) (w 0x346023801f0efe 0x5dc28a890909fd 0xb642f6855d03fa 0xaf42738275084e)) (q (w 0x1d2c100864306ea 0x1dc453b877907f2 0x9d416b41298d5e 0x17438e812901aa) (w 0x7c3bf80d1008e 0x11e24f8778803f 0x7e00f805d8dce 0x10b2068c27505b1))) (q (q (w 0x130a06ac5250aca 0x183c21684bf09b2 0x4a6292852b0aca 0x10bc532418584a6) (w 0x7f624f86e68343 0x8ee038806f0a4d 0x202a14fcb1b0d5d 0x21f2179c3ff0232)) (q (w 0x20e41794385835a 0x3143e942f38232 0x12743ba8a550ede 0x2a8a1f1c01f0e3a) (w 0x57c3574463845a 0x1f4c4c582808963 0xb2c2ca85550b0e 0x8bc28a44d98232)))))) (q (q (q (q (q (w 0x9a433444e58462 0x1df400f871d002e 0x36c40940178d5e 0x5e00b873489e7) (w 0x155c2c483850509 0x1dbc10483e30232 0x12743ba8b010d5e 0x1b9c1c2c01f0e3a)) (q (w 0x7a00bc779002e 0x1de400b838504d6 0x1dc425880470dce 0x8bc12440178e6a) (w 0x73c02f43858452 0x31c064834d0086 0x244409682830a1a 0x15742a9853310aa))) (q (q (w 0x42c15185ed0bc6 0x1eb444687aa8087 0x7fc12b870e80bf 0x17b42ce882f0592) (w 0x95c34140c9884a 0x32614b80c887c7 0x1c2c0c9821b1095 0x824403870d0942)) (q (w 0x79c0c580c90522 0x16140f281b10366 0x84a064c4250bda 0x44c0358535926e) (w 0x250c121862d008a 0x1cdc37e853b81b2 0x157436487310d52 0x178442285ed0b0a)))) (q (q (q (w 0x62c13d80c90aa3 0x1afa064c42503ce 0x1b643c687130a76 0x161442280c90ece) (w 0x10942f685e10aba 0x3260f3818b04f6 0x165421480790599 0x2ca42c18831102a)) (q (w 0x1cdc38286b104ae 0x250c1f68a6880f3 0x2ca42c18531125e 0x1d1c38a86c104ae) (w 0x1e3229dc07907fe 0x14ec2bec7c707fe 0x3260f3818b0192 0x184c164850509e9))) (q (q (w 0x17ce01381008b63 0x183e425808b153a 0x173435e84310995 0xdfc1c3860f1286) (w 0x17b42ae81b1122e 0x62c03c853b084a 0x12840c987b08863 0x10c43dc860f8bfa)) (q (w 0x414146811d0262 0x6cc0f3814b0192 0x17f2218c1e50362 0x12843d881930436) (w 0xa4408e860e8c4f 0xf4c3dc82b50c4e 0x7940d981b10862 0x1aea307c17b03ce))))) (q (q (q (q (w 0x7fe12b82cd03fe 0x22ea313cab70289 0x1b435241f183e2 0xffc4e381f08dcf) (w 0x1eae03686b10d52 0x1b436046e78dce 0x1f2659386e70f5b 0xbc3e483d3164d)) (q (w 0x13023f0c14b0c1e 0x6cc1954839870e 0x20bc14b82931153 0x22ee38281eb07fe) (w 0xb3413080691159 0x17b415383890b3a 0xffc212882f122e 0x47442587050022))) (q (q (w 0x1a9445d8105023e 0x1c2436286ff0dfa 0x27408d48bb83d6 0x1a44a18a690a9a) (w 0xdcc3a686b10b56 0x10e41d3840907fe 0x13dc27a84250852 0x155442287d9102a)) (q (w 0xb342ca85990b36 0x117c0b643a784ae 0x1cf42b6845b031a 0x44c181844b0a4e) (w 0x250c1e2806900d6 0x157442287d90316 0x17b42f085e50aa2 0x1cdc06c83ff084a)))) (q (q (q (w 0xe9c36487310d52 0x49413d88bb02db 0x1e3a0c6c1d103d6 0x250c534842507da) (w 0x166c2aa8845102a 0x1b0412b82cd0b2a 0xba1d3c7470e2a 0x7ac1d3818d0dce)) (q (w 0x62651f8188831b 0xb341d3c94304a6 0x17b4153859d0aba 0x1e341ff8425105e) (w 0x1f1c38986bf00d6 0x1d9c3d386d90e8a 0x6220c6c1eb031a 0xb2c4a18253054e))) (q (q (w 0x17b42ce855d059a 0x14a408989b48a9b 0x109c1b785ab1216 0x1ac3c683ff0a9a) (w 0x1d143e386bf00d2 0x21443b387a70db2 0x6341e983d10796 0x5ec0a587e103d6)) (q (w 0x1b9e4458aea8adb 0x129435c82f11579 0x1b9c01787e18946 0x1a8435586b107fe) (w 0x177c25086109177 0x7940c781910366 0x1b4017888b03ce 0x2bba445c88f1176)))))))) (q (q (q (q (q (q (q (w 0x1db445dc1b1023e 0xba474caf7118f 0x1b04474890980da 0x1e22445c88f1116) (w 0x23a6212841f07fe 0x17aa485c1b113a5 0x93406280dd0c5a 0xa44149822303c2)) (q (w 0x63c2f5491b911e 0xe1c125824d0446 0x4140a483f3018a 0x208c44783ff1236) (w 0x1fcc447890b15d6 0x157442285cf056a 0x231c47485ed0bc2 0x1f82463c88f0fe6))) (q (q (w 0x1aac35086b107fe 0x231c01789090fc3 0x231c01787ad1116 0x22ec2fe47ad9116) (w 0x1afc484888f0fe6 0x5ec2b687ad07a6 0x1414212456d8296 0x17843d6c4f50592)) (q (w 0x15642aa87d90b2a 0x165430987ac9117 0x1eb62c18831102a 0x84a463cac91651) (w 0x414b85770cba 0x6c104809b0522 0x2ca411f8105008a 0x1eb431980d91286)))) (q (q (q (w 0x9ec31c82571116 0x195431a863f0296 0x1862474c3d30c7a 0x10bc01948bb9176) (w 0x192c17886510446 0xffc25184a50c9a 0x18dc31a863f0c8a 0x223c3f988ba8c6f)) (q (w 0x223c0a5817b0c6e 0x194c1e988e90c6f 0x1c422b6c56d0caa 0xe1c26486bd1286) (w 0x1e429d891706fe 0x212459440799116 0x1e438986bf1286 0x414146818b0462))) (q (q (w 0xbc06481e503ce 0x1e6128818d0f92 0x4142c185311285 0x89c14888499652) (w 0x9440f382b50316 0x22942aa89a09177 0x9440f582cd0b2a 0x1b445d86f09237)) (q (w 0xf4c42886bf1236 0x62c424407980f2 0x1f2437c81e70192 0x1c5436083d31236) (w 0x1e612880790f8e 0x62c2a8853b0849 0x1eac0c686e103ce 0x1d1c3a286fd07a6))))) (q (q (q (q (w 0x52c13d817b00f2 0x23a432940798ada 0x15b413480790193 0x109409382c880f3) (w 0x14c440a85951286 0x1c12093c5831062 0x8cc264837f134e 0x10942f085cf0522)) (q (w 0x284a29dc21d0816 0x52409680d701a6 0x163c388853b020a 0x178c2ae855310aa) (w 0xaa451284250bda 0x1bfc34186a50816 0x95c13087090d8a 0x1974388456d87a6))) (q (q (w 0x14ee34182a90a76 0x212634b849b0d31 0x7ac0c58a250fe2 0x1eb429d88c71652) (w 0x19f434189a107a6 0xf4c2b6888b1266 0xb3425a87c08a77 0x15543ec859509ee)) (q (w 0x12d60a487df0ab2 0x36425a810d0f1d 0x1c5434f86c104ae 0x14ee1e9853b0adb) (w 0x1574445c9670f19 0x102c38984250bda 0x122c3df48bb8f8e 0x21540f281b30f72)))) (q (q (q (w 0x1afc0a5888b0aae 0x1f1c0b7869d0816 0x165c24686248917 0x1d9c0f582cb0f7e) (w 0xaa4245448d8db2 0x14ec34e87130f8e 0x12340a5807902de 0xaa4205871304a6)) (q (w 0x22ec1e583d10f8e 0x5bc29d869d0d7e 0x222a245c14b00f2 0x122c48185950aaa) (w 0x1f1c34e87130d7e 0x1e40b7814b0a76 0x15744b387368917 0xf4c20584250bda))) (q (q (w 0x1d1c3a286870dfa 0x7cc387448d8d52 0x14ee1e98683144a 0x46e291854b0235) (w 0x95c3d681df1651 0x24ca291c3d30a76 0x148c352867d04ae 0xf4c2b6852387a6)) (q (w 0x250c083823a8a77 0x10942f68a430aba 0x14322a5c40b144a 0x109c52185a9068e) (w 0x21542ca85e10596 0xf2c44585570aaa 0x102c154854b07a2 0x1f1c34e87130d7e)))))) (q (q (q (q (q (w 0x14ec3b387a70db2 0x52c246848b005e 0x1a62245c07902de 0x6c443e8695093a) (w 0x24742f5453b8bf6 0x6cc0d882330b26 0x152e10a82950522 0x314125828d03c9)) (q (w 0x152c37381050292 0x21542c781e70322 0x7ac2f685e30aba 0x102c1548a25084a) (w 0x14ee3f9888f0a76 0xa3c14b8893105d 0x6c40f281eb042a 0x223c1e9853b0eda))) (q (q (w 0x3144ce453b8fe6 0x92c14a85550a97 0x7ac16582150b2a 0x17f415481b103ca) (w 0x14ec3e3869d0d7e 0x1a6229dc88f0fe6 0x15b6017882f03e6 0x224c2b6829713ed)) (q (w 0x1a3c538869a8adb 0x524062824b0446 0x224c21285ed0aba 0x19f42b683d3020a) (w 0x22b22b6c3d30a76 0xb9426486d70f4a 0x1bc038810706fe 0x31411981490786)))) (q (q (q (w 0x1ef2312c24b0522 0x6dc35c46e78446 0xa5431280dd0b9a 0x189644786e70496) (w 0x1d8c373c5271485 0x92c11186d70f4a 0x1bc03880c501a6 0x189408287e10292)) (q (w 0x211442a858f0946 0x17b42f085e30aba 0x10940f981ef03da 0x15b420582a9144a) (w 0x7be1e9853b005e 0x1b9a0f9c37f1699 0x20bc0378071020e 0xa4406282970292))) (q (q (w 0x17b42ae82150496 0x1ea43b5802f084a 0x224c360869f0db6 0x15b60f783d30a76) (w 0x88c3c78a710f89 0x15740a480c50496 0x41444984250bda 0xf4c0f786c10ada)) (q (w 0x6dc25187b883df 0x92c14a80dd001e 0xbc10a8769111e 0x52c0b781ef0a76) (w 0x1e3440585568adb 0x88c12580c50292 0x7641654625820a 0x269c2eb86d78b3a))))) (q (q (q (q (w 0x18943e1878d070e 0x1afc20582a90ada 0xbc0f787c70d3a 0x14ee0b7814b0a76) (w 0xf0c2c7837f152d 0xa440628233052e 0x3522b6c7470496 0xaac23781a90882)) (q (w 0x22e427a84bf09e2 0x88c3a184cf0b1e 0x2274364873b0412 0x1f642f188550bc2) (w 0x35620584250bca 0x354125854b0ad9 0x178442285ed0aba 0xf4c21285e310aa))) (q (q (w 0x1d143a386870816 0x52c245853b0d52 0x231a06ac07902de 0x148c34186811236) (w 0xf4c499867d0f5a 0x1cda220c26904a2 0x1d0c5a6837f134e 0x1f6427a84cd099e)) (q (w 0x10942f085e50b9e 0x1aa4343848d0816 0x11061e982510882 0x12d4245c1051149) (w 0x1d1c1e9825101b2 0x12341348714891b 0x1efa220c4410d82 0x2054213850d0956)))) (q (q (q (w 0xaa42cb859b10aa 0x1f1c34e89030816 0x35412884410e8a 0x1e60a5807902de) (w 0x2114264837f14d1 0x20cc3cc8595099a 0xa4414b865d0592 0x7ec45640d58d66)) (q (w 0xb24166809d054e 0x24bc2ca894314d2 0x20c4034806b0a62 0x354104823f0b06) (w 0x3643a886cf0f22 0x1fc459b448d8d66 0x2ca4036818b0de2 0xa5c16485951062))) (q (q (w 0x6243c044b58522 0xb2416682a703f6 0x1ac29885951286 0x1e4411f85831062) (w 0x1acc06c87510d9e 0x1acc25a848c8313 0x1e6c3ce81890412 0x62c44c802e8313)) (q (w 0x165459481f1059a 0x250c2ac85550a5a 0x1c1c2ad8189020a 0x62639c86b30f36) (w 0x1e02246c2b50521 0x12d644e84c1070e 0x20ac13487f31135 0x6244fc811f023a))))))) (q (q (q (q (q (w 0x1e4323814b0d66 0x103c2c7418982f6 0xf341eb82130b56 0x82400080d50aee) (w 0x6c08281070212 0x250c594823f008a 0x165c2aa883110aa 0x156c06c89030b2a)) (q (w 0x1b3c3c8827b0e0e 0xaa4359879b0ea2 0x63ce87390d22 0x3c0d881b71121) (w 0x1d4c14a824b01ba 0x28d43cb40d5911e 0x142c2848261081a 0x165430986231206))) (q (q (w 0x88c3cc84cf096a 0x1b3c06a83cd8412 0x1ce434882a90ea2 0x1e6206ac2690f3a) (w 0x224c3c0858f1016 0x3140a4855710aa 0xf34082879d0496 0x1a4415487510d9e)) (q (w 0x10451943cd8f3a 0x227c096812b09a6 0x240c2cb854f0552 0x1d4436780e71126) (w 0x34c348879d020a 0x16542aa814901ae 0x4141e682511206 0x1a44359800101aa)))) (q (q (q (w 0x1e6c3ce818902de 0x60a580790e72 0x17842ab8855168d 0xb941e340418aaa) (w 0x79c017407985c2 0x3560f5818b03aa 0x26e0c1809b0a69 0xbc0c4c06d0c89)) (q (w 0xf3610e878a83ab 0x16544228a2306d1 0x2a6c23443d78596 0x22a0fac1eb03ea) (w 0x3c0fa83d701b2 0xf241f382f906b6 0x13f44ef805300ca 0x86c149814509fe))) (q (q (w 0x123415a80bd045a 0x7d60a5800102de 0x13021ebc49b0f11 0xf343a6811b0716) (w 0x1140bf83ff0a0a 0x17844a18243084a 0x21142ae85850c06 0xc0c1e285cb0b8a)) (q (w 0xd6c007801106d2 0x14c03283c905f2 0x86c0a284ff13be 0x52c13d80bd045a) (w 0x8240b781250002 0x123406c82970526 0x8b427f405383ea 0x14c1c5c08b03eb))))) (q (q (q (w 0x101a029c001091a 0xf36212842906e6 0x7ac0eb81e3005d 0xd4c2ff41e38316) (w 0x109c1a38506881b 0xf441e584070b56 0xc0c0188824880f 0x3d421283c507fe)) (q (w 0x13fc0c583c901e6 0x9ec104822d0486 0x156441f852d01b2 0x4144a185550bc2) (w 0x7ec16640318296 0x101c1e640f584a6 0x1e0c36680f50a56 0x12ac4c841fb8c8a))) (q (q (w 0xf2c21d83cd88e2 0x109c283833d07a2 0x7ec1ff8915084a 0xc411b84cd138a) (w 0x21a4099813102de 0x17842ca855710aa 0x156441f80790aaa 0x3640a581051286)) (w 0x63 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76171477085576141542203479),(11,12886425686),(15,12483739734),(16,103375185313602399407587400),(20,69521204522110359302250644),(23,1425454),(24,22746704601112815229756574771306994921993279037471),(25,133605830836370),(32,710652844971044110869247524896),(33,480499473145944359174848778923432426545168),(35,704559),(41,1544920146277349940254883154706542256157054132367198265375),(46,1425494),(47,1917158),(57,1139547611231649980),(59,13024194045784655093786),(60,188022327369750),(69,14564114486),(74,1917014),(75,127008761110663),(77,34456821090471478885957638),(82,133606435250206),(90,8458230325792717672424338740191258),(100,41875712380232054693728072333961912336),(104,136902151209120),(106,401447),(112,12215058583),(113,1099011912359174291),(119,9664380975),(122,11806208971389213605905),(124,1058449279075868826),(132,123615100178952994481725446),(141,1825580289944514897476308764278790),(147,51675705947773902220299130318660821021),(148,503638508511097502809358322311511610294306),(173,9664208929),(182,143688082931263007184217797628936894388719049448325137),(194,33798608172834084806772845579824859166915435003938),(195,15704399958),(196,79170877382687),(198,2810231487028109246886795042135817543804518417),(203,8523413684433464967302),(204,1035929081647349934),(206,11843327642267988451354),(208,1139547611231772903),(211,14905473674646081077292),(215,10994736874783114616842),(234,95667176030239),(241,11408908327),(247,2810231486197280904761944737111588785189560352),(248,96718529974000387191210001),(249,1099011912292032595),(250,136903694680243),(252,15089945614032249954338),(254,11677868118),(255,96718529974000386184560657),(263,1378133375436873746),(264,1378164161762451474),(265,1378164162030886930),(274,4464548965583463874585),(285,14942159963120948469778),(301,1121531011081502914),(311,1121523865061171383),(335,100065759379479),(355,1049465722005479594),(359,8523265060698026549423),(367,80273610948675),(376,156547503123621811077211596800598703620128),(377,8458542304514273450104985848602655),(378,14794739153262386675778),(386,1468229558448218118),(388,114362766925959),(390,8486439133692984574086),(397,1396207697397170198),(399,14564352151),(400,136354945843366),(401,12214689846),(405,15704965174),(408,1486246156249423882),(412,128656552321162),(420,20771215915279992755492794126762762269),(421,15705358422),(423,14564352146),(425,138554237534378),(427,121510599205058),(428,29319845736440270149992480),(435,27506309415048039130251290),(445,116562259886225),(450,12685074598),(453,1121497474500288566),(454,12470512453668838203410),(456,16242082003),(457,14228807826),(458,16242073746),(459,133603280773290),(464,136905506881729),(465,517249969341432039186687935647780430217282),(466,212523165492200682788326650029407069528578917757329434),(467,26125456928427054446523688106842994351275981922310),(475,511805285337479959051515661745160391819330),(477,134156727894237),(486,2211030260196320079027192029790252),(491,876634),(494,106115490013344),(495,869298093920854161),(497,6715317470896962609180),(500,12654903332112488210463),(515,555403968284489056433938178999252209385504),(518,138553633128618),(522,127558852468871),(524,623985859804967667872587481233),(526,16913244316),(527,12987016787981636993041),(529,12987070831177367224400),(534,194620672491619),(536,1544941098364822716079118827013016088747638347901637943313),(537,16242229475),(538,16242262243),(544,343045835818860992957530306375642228908064),(555,1540294300922478614),(561,136904634204339),(562,13282160193960348811304),(569,69293514628534381390676508779802746962),(581,12550873115),(582,102816283861146),(583,32040223946946570214768650),(584,13429734148749316948012),(595,309514329630138465305336471574),(596,37783396492999085485949016),(600,53332085841953),(616,13872496542212319518776),(618,36272091640008663909163026),(619,12953297049),(620,3732416480631746550397719739105311),(622,12214255663),(625,4464634531228745654297),(626,16980476089),(633,6752197464743073595478),(636,12215238710),(637,29319808829438021958082586),(640,10201538649),(653,19948973277228446670471174),(654,14351864145614343323654),(655,4464580488031405129753),(656,14499438098204019736582),(658,1747451633954258978),(659,14942159955973048975366),(660,15089733908562725388294),(661,1842027226129039394),(662,3449143),(663,3481969),(664,3514655),(665,3547451),(667,138554237534251),(668,1098993769745629280),(670,100617059221639),(674,3449113),(675,3514649),(676,3547417),(678,32245773806316022298375644657554082278776754135046),(679,3416349),(680,58656079987290087890533557402243170321),(681,3547421),(682,3383583),(685,1116998272918749241),(686,3547423),(687,277331515939669825595971534882),(688,828762947891437703),(689,14499591248083033849922),(690,3187043),(691,102816082608267),(692,14352026281799475060742),(693,14462706746241732370438),(695,262473513171289620815049670666),(696,1058470170803429515),(697,2711851),(698,3186995),(701,3350835),(702,1135043453593067613),(704,29319845686869884500394006),(706,3547447),(707,3383611),(708,3416379),(711,14020088512500852293692),(712,1427696060410953762),(713,15705358563),(718,3547457),(719,3187015),(720,262474119626695508612178575426),(721,14647165200672710262850),(722,106115221422237),(723,3318087),(724,14942313105852063088706),(725,15052993570294320398402),(726,3318097),(728,8357145076113027251948350610014240),(730,8560117965864955469854),(731,124804368777350),(732,1121502422637977753),(735,80273610948709),(737,12618090910408166268998),(739,284755528881373903497283764246),(740,134702725218458),(742,80273610948638),(743,3383643),(744,2842911),(746,3514715),(750,127008761045127),(751,1035908187906162790),(756,37782916796576829731733536),(757,1089951383434608754),(759,80273610948720),(761,65288783413194361027068039),(763,139104530170013),(765,702641815480746012),(766,1116972981198831736),(767,1917102),(768,1135043453391888414),(769,3416435),(770,3449203),(774,117570471080879847869915142),(775,188591442671487147958876809938112315502932600453521425),(776,1053922586415644778),(779,36574286124867380446691360),(780,657604719695413264),(783,136905506963643),(784,3579060201952221806617),(787,586850076478031976435410927754),(790,12618090910408166268950),(795,2141126100845352666231572266573750998072483856),(800,11585118278274758623261),(814,309521584070535900715876286496),(837,86441553801713006451875865),(849,34760011924705551143452694),(865,73449401725068866288173190),(875,1950094376806244384),(879,114857140314817161924935740),(882,13758980270),(884,27808651550416138681237526),(886,27808651491857247890653210),(887,1884334),(889,139104932790456),(891,139104932823228),(938,11806208973589243494429),(950,1134987379708313724),(981,3894532165484527174506436148592657),(996,5111781296414860888693633473314833),(997,2629919),(998,1445673074652561430),(999,19647258394216945615585302),(1000,136349643309145),(1001,10551947470165694996502),(1002,86447346525242053827764246),(1003,102816283074587),(1004,3449209),(1005,36573843362462369216593952),(1006,1094503917638443206),(1007,29319698112917294823981078),(1008,37782510927672060481372190),(1009,2892063),(1010,3088695),(1011,240188176162094098593387642902),(1012,1589803657770450970),(1013,1035907085978312785),(1014,247613398103517356856353030178),(1015,100615380738099),(1016,129205167055014),(1017,828762948495417479),(1018,11806425149669892284448),(1019,85769423954013),(1020,86441553801713007995387935),(1021,708131022280062442320593084447),(1022,702623118883528763),(1023,1058439924568932382),(1024,101167352135703),(1025,12987016787981636935697),(1026,8965991420966902775942),(1027,11437526296992653131814),(1028,19647258443765338347929626),(1029,1032515441575152628765896966170),(1030,1139547611231568050),(1031,37783211944482009621430304),(1032,1139513522008596634),(1033,80273610948694),(1034,3514721),(1035,2892097),(1036,12765583798204147130397),(1037,3121473),(1038,103366643761299),(1039,2842939),(1040,2580767),(1041,80273610948698),(1042,707150362641645626),(1043,37783211917454912755327005),(1044,864771402066083904),(1045,80273610948704),(1046,837749804301860922),(1047,29319845722916825407553568),(1048,3383607),(1050,1035927981598785670),(1051,2629943),(1052,13651113095329869389874),(1053,2810167),(1054,1292563883072208918),(1055,3449175),(1056,2810143),(1057,26599578080260235488083990),(1058,3383639),(1059,3088727),(1060,15704752156),(1061,819735405792378934),(1062,1116998272918667321),(1063,1040432131183337622),(1064,136351656386614),(1065,2892119),(1066,3416445),(1067,14315123807345938333762),(1068,16912449583),(1069,1139547611231617208),(1070,846779546229497995),(1071,103366643826827),(1072,1062978718233223343),(1073,139104932823197),(1074,101167352135815),(1075,127005875372207),(1076,3416411),(1077,2842967),(1078,702614870398582801),(1079,1094503917571162290),(1080,12765664863547799822362),(1081,126457260597382),(1082,32039338462675541940060166),(1083,1884355),(1084,1916958),(1085,1044962120432017583),(1086,127005875364010),(1087,1134992872366907451),(1088,8486340029205837258813),(1089,8929061886975671803965),(1090,15503745190),(1091,783706608773414958),(1092,85768349671451),(1094,1917031),(1095,842274297670213779),(1096,15704899680),(1097,16912711773),(1098,16913375441),(1099,14295900304),(1100,11745411121),(1102,3383667),(1104,3039543),(1105,103366643761203),(1106,12550873242),(1107,93696068076206599713513494),(1108,842273197621862454),(1109,2028448957264014187361744988487686),(1110,247607956756593337525648572422),(1111,13872496542762679066649),(1112,1053944579131490442),(1113,1116976274834137143),(1114,11585073224686030372890),(1115,3121467),(1118,11745411115),(1119,11744403495),(1120,129205167063215),(1121,139102985822269),(1122,864757652734271518),(1124,79171280035871),(1125,139100838338653),(1126,16980476124),(1127,11585073225236054728730),(1128,1693481561116835896),(1129,1139544860908855483),(1130,1396207697464320022),(1131,9150449786876590481433),(1132,7084252354570109820987),(1133,16712007896),(1134,13872496542762007986201),(1135,1121530463070650568),(1136,129204361674891),(1137,12953452704),(1138,106114550333584),(1139,1094477526070542490),(1141,12986944727638752886809),(1142,819750799357165599),(1143,1292581477406097430),(1144,1292586425544015904),(1145,29319845722898681519357974),(1146,10551929440923711389721),(1147,1094498968359362743),(1148,101167351906451),(1149,27808651491856696322809878),(1150,1292566082363932698),(1151,8633923006042299809963),(1152,1139547611298758872),(1153,11806479192865420607517),(1154,1544788004408262688),(1155,29319698144468883111936022),(1156,11677196305),(1157,846779546028187787),(1158,16443203754),(1159,26599578080272879938953242),(1160,10551803340134145040406),(1161,8633918497494601515146),(1162,12765709902292852490266),(1163,29319845736440270149648410),(1164,35063091961364546388115530),(1166,1099011914909311159),(1167,129207784259723),(1168,1396214294534086678),(1169,1292563883072307222),(1170,16926990841650492131721238),(1171,136905506832567),(1172,1121530462130938039),(1173,1139516820946133145),(1174,1589839395724034140),(1175,3514711),(1176,13960298567),(1177,37782510927659966457446429),(1178,1121530462130856089),(1180,1950088878576943126),(1181,109413756493959),(1182,1990851),(1183,133606435250386),(1184,106115489857689),(1185,10551929453568162258970),(1186,307044495029306091031447011394),(1187,10588976081698453446681),(1188,29319845722928921511723030),(1189,950360688727310483),(1190,136905506881720),(1191,136905506963639),(1193,134156727894201),(1194,136905574211810),(1195,127008760971399),(1196,129206576586950),(1197,139104530170044),(1198,136904701657289),(1199,11437373169657520209951),(1200,106114683740217),(1201,16644907217),(1202,1896081970556502072),(1203,86441553801710807428620317),(1204,133605831123122),(1205,123617277192009961460531234),(1206,571996609764109550677930729494),(1207,134156727894228),(1208,1040432681274515591),(1209,1441249191900184608),(1211,10551947485558790660121),(1212,1139540462862344379),(1214,299616249518986732073845473305),(1215,1292583676697788442),(1216,104576400452743212436971546),(1217,1292568831210225696),(1218,114852565067372739238002739),(1219,1139544860908806301),(1220,12618009843415447429145),(1222,12617969311018800898073),(1223,849303339624973870246088081440),(1224,2271899778577775247328590166507564),(1225,2271899778577775247328590166507581),(1226,13651113095330674655303),(1227,7626953570371634206016490371997718),(1228,534850550051355962556565028998),(1229,32947139632030936394186758),(1231,1139544861848600780),(1233,136903694680181),(1234,114857140314784724117061689),(1235,12765709898993713274909),(1236,29319808829428677921341469),(1237,931039717331005828323848421448),(1238,1139532215182966941),(1239,139104530301116),(1240,34760233285634986286137366),(1241,134702792401050),(1243,284754017687187864519253942298),(1244,16644243545),(1245,139104530219186),(1246,1666466560019677234),(1247,122105972343539085047332898),(1249,2515266406971510306941989988876316),(1252,29319845722916825407619104),(1253,2068969201561778894192116961984518),(1254,1099011915513651378),(1255,1139516821147566234),(1256,12550750362),(1258,1058449279075721355),(1259,1094477526137757831),(1260,1135036313882042570),(1261,37783211921949165929889821),(1262,136901546647641),(1263,13624279181),(1264,1121515617918664857),(1265,12765561280206010277917),(1266,1121502421899804825),(1267,1121523865061171353),(1268,11806479192865622130720),(1269,11806479192865622065184),(1270,139104932921527),(1271,139104597278907),(1272,139104932823227),(1273,3579060207452397232153),(1274,136905573990583),(1276,102816619405466),(1277,136905506881719),(1278,116009685147786),(1279,86441553675610017862246425),(1280,1094478076094898330),(1281,136905506832571),(1282,61816607172050968150277726847409750098),(1283,57128644878783260614418486),(1284,136905573990553),(1285,1062978718233125003),(1286,385054),(1287,16443203738),(1288,931027628072796158036596424736),(1290,12064621030353373036610),(1291,121509726724252),(1292,846779546028163211),(1293,869298094524833937),(1294,36272091640008665385730114),(1295,127006881923177),(1296,63475320946320323218677814),(1298,4612122915974116933661),(1299,134702523932838),(1300,9150404751430072582169),(1301,1058448728716075162),(1302,873792346357121158),(1303,1094503917571096746),(1304,11585348008035310067738),(1306,511805451490984386646572047264784639655970),(1307,1932097572630626336),(1308,123615100291544634567647238),(1309,103366643630227),(1310,37781330205425513064038426),(1311,122407096840658888262115334),(1312,8671010157221442347178),(1313,14905419607257471377442),(1314,12214657078),(1315,15436529718),(1316,133605831155925),(1318,873796744135131270),(1319,139104597278899),(1320,102816082509963),(1321,8633913996643820191879),(1322,1040432681274695830),(1323,8670987639222433071242),(1324,130306960687260),(1325,1139544860371943580),(1326,136904768422067),(1327,111829918476942290041921591),(1328,11437499272096421175334),(1329,139101174423728),(1331,8929021365024385925136),(1332,12617969311018801094687),(1333,12886081569),(1334,12987070831177165439005),(1335,12885426223),(1336,284755528881373903497283764250),(1337,100617059385479),(1338,824256600088977543),(1340,1040422783455133831),(1341,1094503917571063974),(1342,12550873258),(1343,127008760971335),(1344,14832787602),(1345,1134992874514653275),(1346,837755298839748666),(1347,138548934877277),(1348,106115422945440),(1349,139104597393596),(1350,9335151482972755321003),(1351,1139514072368619695),(1352,127005338452103),(1353,1058470170803527855),(1354,1058448728514551943),(1356,1139516821147607200),(1357,127005405601927),(1358,96768768532615),(1359,100616522227742),(1360,15638249689),(1361,136905574105272),(1362,16443203723),(1363,1139516821147680944),(1364,139104932954299),(1365,68725987057694),(1366,130305752514731),(1367,1425438),(1368,1053925882802675799),(1369,1089954680358510679),(1370,129204428857483),(1372,76472675504782428916056208),(1373,129208119345182),(1375,10551785325185745502233),(1376,58639839069350577686372486),(1377,75263159416379038799962248),(1378,14564303000),(1379,106115490046128),(1380,11812593703),(1381,103916198355094),(1382,9187577528183787217046),(1383,1540364119910842390),(1384,1135040155125456982),(1385,85772310077578),(1386,846779546229465235),(1387,13651113095330339184727),(1388,1117019716348993711),(1389,7121289990348647784615),(1390,9150675031733708955702),(1391,914334090999971996),(1392,103367400738063698075312153),(1393,1089995916138832007),(1394,869298643676774561),(1395,9298226493270129197223),(1396,12987016787981905428497),(1398,126039704146252481790967868),(1399,102816619511962),(1400,1094478076094898346),(1401,102816686727318),(1402,842274297670189191),(1404,103367622207080622914215958),(1405,1040434330542137483),(1406,1067477370192609450),(1407,846779546565165203),(1408,1040432681274720431),(1409,68725718106141),(1410,15435964446),(1411,127001244287006),(1412,11437499272096421175318),(1413,136905574121665),(1414,139100771729562),(1415,103916131205270),(1416,101167352037523),(1417,15705358383),(1418,85765866643483),(1419,1139516821147631786),(1420,1139544861982597307),(1421,100065758928919),(1422,66498447197151379519078544),(1423,85768014356507),(1424,6862891406993494630427),(1425,79167052046361),(1426,139101174431904),(1428,11437373169657520111647),(1429,10551803352778528759833),(1430,139104530219195),(1431,1058448729051619463),(1432,11806208974138932191257),(1433,6899789433930282745942),(1434,16913375373),(1435,1917024),(1436,786479),(1437,1425504),(1438,134703195054263),(1439,10588994098295986184221),(1440,3914970574575776663767414210813974),(1441,710595718614070529746301829142),(1442,843872),(1444,7674710321459878830220),(1445,869298093920878737),(1446,1099011913835569335),(1448,1058472918575931567),(1450,106390084321065885076029457),(1452,170159794802593255868650828357602610855967),(1453,11437274089915626496022),(1454,15435964502),(1458,129758144340138),(1459,11745443889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076577,get4 s2076577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe040fdc4711321 0x215448a83f30a0e 0xdbc1b9837510d2 0xffc0a485810aae) (w 0x103c1538040881f 0x1302207c3ff0292 0x16ac302857b041e 0xfcc1e883cb0ba6)) (q (w 0xc041c3833b122e 0xdc26f84e90e22 0x103c06280d30202 0xffc04584ff099a) (w 0x18e44258705000e 0x4c401887090dfe 0x14c082811f023a 0x40b7814b04f6))) (q (q (w 0x1aec0528b048063 0x1ffc43c403790f2 0x2961e487e100a7 0x13fc1c383c9122d) (w 0x12d610e822d0d7a 0x3d4285896b080d 0x173c2ce85e10c46 0xe1c48b83f30bae)) (q (w 0x8dc26684df0d7a 0x4cc35883ff096a 0x1a840a581050262 0x5bc31986b50d56) (w 0x128c01744b58d4a 0x8b405284fe8a13 0x12d415a82930522 0xc4000814b04f6)))) (q (q (q (w 0x36449189428063 0x413b8030814b 0xab62c882ac8063 0xfec2258a150609) (w 0x10941e2833b06e6 0x7d41e489e10fbe 0x8241218011000e 0x14b406c87a90ed6)) (q (w 0x15542f08559107e 0xdce38a81051286 0xff422484750b41 0x12f41e383d10796) (w 0xe1c31683f307ee 0x8dc26684df0f8a 0x3643d4876b06e6 0x20fc2ab860310d2))) (q (q (w 0x1c5408289430ab2 0xb240fb82ac86e7 0x3d41b98251059a 0x1db43c785550b2a) (w 0x47409881331286 0x52c13d8105023e 0x195436d87a9024a 0x7de38a86c102de)) (q (w 0x165412181e30595 0x78e2ac85550a5a 0x1f02156c3750f81 0x29a442285e1083e) (w 0x1f1427f83870792 0x19540a5821d045a 0x1e3c24686c102de 0x401881f70e2a))))) (q (q (q (q (w 0x752018c00104ee 0x75644788230fe6 0xdbc3d28a1d081d 0xe041c383bf07a2) (w 0xfcc212842705c6 0x155443485e1122a 0x7de1ff84ed0aae 0x3140178a5508c5)) (q (w 0xdce082814900da 0x41413881f703a9 0x75613883730446 0x3741e485f30499) (w 0x52c0ea86190c6e 0x103a0eac271111e 0x209416f85bf099a 0x3cc06e84ff0c32))) (q (q (w 0x4c40ea824b018a 0x52c13d8105023e 0x4c6138888f02de 0x27e20eac3ff0a15) (w 0x4c601880010262 0x173406e8a9f0499 0x4c44fc888f023e 0x4c6000803104e2)) (q (w 0x6540fbc4a50f65 0x3743f9824d005e 0x9c4447811f0eda 0x4018813113f2) (w 0x4c605681208063 0xd8422683530929 0x27841bc830d06d2 0x8b427f84fd07ce)))) (q (q (q (w 0xc005805900a2 0xc40bd828d0262 0x12cc21341318002 0x209c4ee891685bf) (w 0x1a0c3888705070e 0x1a3a186c0411286 0xaa4341869b136e 0x2bc1a74361861a)) (q (w 0x13fc1868a0306e7 0x414147890d052e 0x2bc5018360861b 0x224c18680570242) (w 0x40a58131020a 0x6cc51741318062 0x127437c87bb0f66 0x16ec1bb849f0936))) (q (q (w 0xfd4197833d0ac6 0x414186c7a90ed6 0x1f121bcc78f00ea 0xf2c1bc840f90e2) (w 0x1e3c2c0842507a2 0x155c43480d91126 0x1c544a185550bc2 0x5ec0a58131020a)) (q (w 0x4c600082770062 0x173c1e486230dbd 0x1af41c383f3122e 0xaa458186b1006e) (w 0x1b041bcc67d020a 0x52c098827708eb 0x2532098c0310002 0x15542f084250792)))))) (q (q (q (q (q (w 0xd86449894306c2 0x13fc1bf83c91291 0x125606c84df1406 0x127c34c44b59126) (w 0x101c129896a897b 0x2054311823f0a16 0x1824303889d0b0a 0x8242e444078982)) (q (w 0xf2427f84cd080e 0x1a6c34783870b8e 0x130634486930cfe 0x20bc2f680d51271) (w 0x8b427f83c9084a 0x261453445238412 0x161442288550486 0x17b42f085e301aa))) (q (q (w 0x13fc1e48425105e 0x1e2c29182910466 0x36426082a9021a 0x52c4498361096a) (w 0xd8600080310262 0x209c31483bf146d 0x22c27f84cd0a16 0x104382810d0292)) (q (w 0xd84341840b0552 0x9dc01880010296 0x6cc43c43618002 0x12d61148293077f) (w 0xbc25a83bf0529 0xd8409883bf941a 0x12d6205867c86c3 0x155c10e8869081d)))) (q (q (q (w 0xa443c7810d12ce 0xc343e2440f852e 0x10941cf838707a2 0x21a42f0812b07e6) (w 0x16042ab85550a9e 0x3643c7810d12ce 0x52c0bd8075081e 0x1c5444986c10d3e)) (q (w 0x4c6018813106c2 0x174c27f86051379 0xe1c48b83f30792 0x1a3c104869b061b) (w 0xa5c154828f15e2 0x19fc25e851a86c3 0x644231439f8d12 0xf245768596881f))) (q (q (w 0xe7c0ec8a250596 0x92c126840f005e 0x52406280d701a6 0xfc02b83610082) (w 0x1d408288930242 0x5ec1bc8271111e 0x27ea1b0c2710296 0x9c4111824b01e6)) (q (w 0x8cc07984fe86f3 0xe7e13882910496 0x7a21b0c361042a 0xba207c1b1081e) (w 0x223c090840f10b2 0x15c3b6446384e2 0x223c125828f01ba 0x148e48684fe8983))))) (q (q (q (q (w 0x92c26080f30516 0xd84231836104e2 0x1e3c086830c8517 0x1b0444982090d3e) (w 0x1f141cf82710296 0x4c41b0828b06f2 0x1d02018c0010062 0x1cdc2aa85e116aa)) (q (w 0x1d02098c1050292 0x1bf2145c73f0936 0xf240fa430d892a 0x1d0c1bcc5c706c3) (w 0x1aa406c8737061a 0x1cda186c2770dfa 0x12343a3830d07fe 0x18f437e80d90262))) (q (q (w 0x52c0b787470d52 0x1fb2186c17b0263 0xe0419e819f07a2 0xfd412184250556) (w 0x14b42f08041134e 0x15642aa825110d2 0x259c2c080a50aae 0x1cdc06c840b021a)) (q (w 0x1b2439d814b0412 0x67e3a386870e62 0xe8c40581cd0799 0xe1c19e83d10e86) (w 0x269c1fa84250702 0x155443488550bc2 0x4344b385810aae 0x36420587310e76)))) (q (q (q (w 0x13b40a5819f0e6e 0x4c435487470d0e 0x4c601880010dfa 0x37427f8aa51051) (w 0x9c4447824b01e6 0xc40988001042a 0xfcc1c4860c8063 0xc2c53d41318a4a)) (q (w 0x1bac44884a50f26 0x67c41c8798833f 0x62c098850503d2 0x180c29682a70486) (w 0x94c0f1801110d2 0x20ac3c085570ab2 0x4741468149014a 0x1b3c3c88105023e))) (q (q (w 0x82435980d90ea2 0x67e296831a8263 0xda4250830b0f25 0x277c032835b0f2a) (w 0x2f414981450366 0x2cda146c82b056a 0x86c14642ab8366 0x191c036802f14a2)) (q (w 0x191c0a581310d66 0xaac01741318e0e 0x4cc147828d80da 0x4cc14682948267) (w 0x1ce40bd81310d66 0x4c601886470f3a 0x202c4d383870f31 0x1e52099c55710d2))))))) (q (q (q (q (q (q (w 0x6cc1fa850d08e2 0x155c0f1886910aa 0x224c3c0888912ce 0x3643ce86910552) (w 0x78e0a58b39005e 0x1e04444813312cd 0x4ce348879d1126 0xaa40a581e30412)) (q (w 0x1acc0f1c79d0d22 0x1ce4383813102de 0x37441541318062 0x1234125811f0557) (w 0x9c40188215111e 0xd6e0bd81310002 0xbc3f9840f1055 0xf36138888f1672))) (q (q (w 0x133442a88930a15 0x4140a484ff0aae 0x92c1cf80c501e6 0x1acc138814b079a) (w 0x1ce40b786910552 0x4018835b0f3a 0x1b432740018262 0x4c60178031893e)) (q (w 0x5242b3819f0ab1 0x82408280ad0242 0xd6e5728292833f 0x86c007843512ad) (w 0x17c0f08885043a 0xa1c0d981b105ae 0x52c06c819f06b6 0x9e40b8838b033f)))) (q (q (q (w 0x1af2143c1750262 0xdc24d849d05e2 0x1a8435883610d76 0xa1c36084b50d56) (w 0xa1e0b8814b04f2 0xd6e1e988f112cd 0x1f0a1b0c7bf0d32 0x1b4318438b870e)) (q (w 0x127c1b0439f92ce 0xbc47688930312 0x103e1e98424879b 0x67e0b88273033d) (w 0x245c1c3821d0e21 0x21443418705021a 0x52c44983cd033e 0x67e143817502e2))) (q (q (w 0x1aec01b84a90d79 0x1afc25a83d3079b 0xa1c0cf84638d82 0x81416b419f82e2) (w 0x9e40208297050f 0x6241cf849f0f82 0xe7e44988ed005e 0x119c00280a71331)) (q (w 0x279c27f8121046a 0xf2402b81b300be 0xa5c2128291051e 0x9e42aa80410bc2) (w 0x12361578290846b 0x12d64a18495820a 0x5d40b8814b046a 0x4341568580846b))))) (q (q (q (q (w 0x8d434f86550f1e 0x5d40b8814b01b2 0xabc454828e846b 0x67c1cf8893046a) (w 0x8d60a5817102ea 0x28c080832d0075 0xf242da8005014e 0x15c02987e10242)) (q (w 0x1b041578291051e 0x52c13d8279046a 0xee0cf817502e2 0x163c28584d30719) (w 0x42414885c1052e 0xf0c0358105020e 0x157442288551286 0x10942f685e10bc6))) (q (q (w 0x1914366874d07a6 0x40606c878d0d1e 0xe8c40581cd03f5 0xdbc48a83870f86) (w 0x194c08689a716aa 0xf441e587a70d3a 0x1e4213842507a6 0x21a442a883f0bc2)) (q (w 0x41e2ab85590aaa 0x52c06c8101096a 0x11c41a0855e8203 0x142c0d48a35039a) (w 0x288427a84f10a0e 0x1f641bf8381122a 0x179448b85cf10aa 0x109408685e10bc6)))) (q (q (q (w 0x214434187130e0a 0x40438486c50dfe 0x1e3a080c8930296 0x1f1c34f871506b6) (w 0x118c0a588930202 0x5d40b8819f0076 0x4061eb87868077 0x1232084c49f005d)) (q (w 0x3cc4948aa50242 0x9b444781710496 0x67e000803b042a 0x19441e9810d14e1) (w 0x6a632986310c8a 0x1e3408681070291 0x522083c3d30d3a 0x10942f6855d092a))) (q (q (w 0x224c12580c5020e 0x4344794107842a 0x1f1c3c783d303f7 0x31444981070d3e) (w 0x52c0cf82150496 0xec136817502e2 0x37451641078002 0x8541258291051e)) (q (w 0x223c08382af0d5a 0x41e000803b04da 0x10941ba83d30f7d 0x8743cc419f884e) (w 0x155c43489a7070e 0x1a443ce878112ce 0x1e4a11ac6b30e0e 0x2d045a2837f10de)))))) (q (q (q (q (q (w 0x1e740998297166e 0xa5c5a042ad81b2 0x3643c08133070e 0x1c1c15687990f3a) (w 0x5c408382350d66 0x4139814b0002 0x20ac157885e8267 0x9b4447824b01ba)) (q (w 0x40838133042a 0x5fc22589ca8003 0xf140358069013a 0x250c1218a6900f2) (w 0x15742c2884501ea 0x3642f685e10b3a 0x7d41e4808b084a 0x3d61fc820900da))) (q (q (w 0xe1c1e489a3080d 0x87432886450b8e 0x192431a863f0412 0x3d41fc863901b2) (w 0xfe41bc87c481eb 0x1c5406c878f043a 0x40a5830d01ea 0x67c2a6878c81eb)) (q (w 0xf4c3b387a70db2 0x41e30781eb031a 0xbc0d888050022 0x4f409a829307f2) (w 0x24f40a5817b0002 0x1542099c06d01ea 0x10943d5816d01aa 0x9ec099874507a6)))) (q (q (q (w 0x49400083f90296 0xba06ac0f502f6 0x21440c687c90862 0x3d40bd814b01aa) (w 0x5ec035810681ab 0x1ae0a5800107f2 0x1d0c1e985c70e6d 0x1ac48441078e8a)) (q (w 0xfe40a580d9020e 0x11bc386406b8002 0x21540d984bf0a0e 0x17842f1802f113a) (w 0x214456e84250f92 0x52c06a806b0e22 0x4d4149820907f2 0x3d4000817b027a))) (q (q (w 0xf4c12b87e680d7 0x1d1c38a87c701b2 0xfe410480f500d6 0x3d4064814b0002) (w 0x1ac0b7841c80d7 0x2834029406b8002 0x4f409a829304f6 0x11d41df405382f6)) (q (w 0x40a5805302de 0x18ca029c06b0d52 0x19f42ce816f03fe 0x95c21289330bda) (w 0x1a9402986bf07a6 0x52c03586c10d52 0xa42029c00107f2 0x1074035c13d026a))))) (q (q (q (q (w 0x14e00080530193 0x402982270191 0x14e00080c9042a 0x14c06ac1710839) (w 0xa3432340538002 0x4f40b781350526 0x3d600080530d66 0x14c35981e30e71)) (q (w 0x85438340f581ea 0x4064805301ea 0xfaa000c00101aa 0x13fc27e83b50652) (w 0x3261ff85c680a7 0xbc06ac49f0f11 0x41e24f867481eb 0x4ce4598a290cbd))) (q (q (w 0x4f645988d70cc5 0x5b658d80cf0cb1 0x2822083c107005d 0x65c234417b89ce) (w 0x13f4177800705d2 0x3dc4f884e7135a 0x2aa207bc17b07ce 0x5ec1f289f114b2)) (q (w 0x124c5b2417f8002 0x407b817e831b 0x259c20088f081ef 0x67e1e4817a82ff) (w 0xbc506816f0261 0x7d610a80f683c7 0x7d412580f302f5 0x17400080f704e2)))) (q (q (q (w 0x49c0b7868e81ef 0x95c06c823f0312 0x1e34382873707a6 0x1092093c14b0d62) (w 0x1f6440a84f51196 0x7c40fac5990b36 0x1afc31983d304ae 0xae409886a90d4a)) (q (w 0x3dc000814b02de 0x95c34e41f1805e 0x14c42ca8967059a 0x77c12185831062) (w 0x137410480d903b2 0x1bf41e9817e83ff 0x7fe0ff87450d0e 0x17b42ce87f50d75))) (q (q (w 0xf4c12b8401084a 0x1aa435286bf0cfa 0x52c09381f103fe 0x49e10480f7005e) (w 0x12120f8c49f0f7d 0x100417841ff866e 0x1a643de86d50ebe 0x128c11ac7bf07a6)) (q (w 0x3d4111849f094a 0x49c0f1802f0296 0xc2c4b6412781ee 0x17bc06c83d304ae) (w 0x2834377870f0f7e 0x6ec23d849f14de 0xa44147885f023a 0xbc03582b90a32)))))))) (q (q (q (q (q (q (q (w 0x1c3c200836080d7 0xab635d828d8d32 0xbc06a802f093e 0xd6e1818a1e861b) (w 0x3dc0a5806b0619 0x7fa035c1270002 0xc450641ff836e 0x2bc23d84ca86c3)) (q (w 0xa44147885f0242 0x7c60f8802e86f3 0x245c1bf8b3d0991 0x1a5c3ae8401021a) (w 0x1bbc28889cc871b 0x283411a838d06f2 0xbc24f84a50946 0xe36134824a86f3))) (q (q (w 0xde20fdc40103f5 0x36c2fd437987a6 0xe321cfc38d01ba 0x7fc1cf81fb018a) (w 0xde450683d30bfe 0x78c017814b03e2 0x3dc093806b01ea 0x1ae0178b390002)) (q (w 0x1334568842f1239 0x142c36b862a81ef 0x1ac02340f781ee 0x23fc147406b805e) (w 0xa2443285ee824f 0x9c406e8af483c7 0x19541ff86448513 0xe7e55586c086f3)))) (q (q (q (w 0xefe34c82a90f81 0xf5e34c810d0f11 0xe32203c2b51365 0x2d6432a441d842a) (w 0x77431f86490c76 0x128c24f806d0312 0x180c14c81848863 0x10c6218802e830b)) (q (w 0x2322231c06d06f1 0x10c6035802f0862 0x155c32885891169 0x19343e981190342) (w 0x77406c863b0c96 0x128c25288ed00da 0x1bbc0d085fe88df 0x90c0ed828488eb))) (q (q (w 0x6220edc0d90416 0x52c00b802f08de 0xbc506806b0862 0xa0c0e982ca8863) (w 0x155c2aa85890b2a 0x1c540ee8b5883a7 0x74c4a187090dfe 0x3d4394887f0232)) (q (w 0x2ce4017849f0946 0x220a237c017005e 0x22040ed86970342 0x74c2c4852d0536) (w 0x12943fc85570ab2 0x35438781190946 0x11bc017849f0e52 0x10c40b78a0d002e))))) (q (q (q (q (w 0x686035802f0296 0x1afc36083d30fc1 0x10c6036863a83b7 0x2d0a1b0c361005d) (w 0x1e0444487f90536 0xc342ad87210d22 0x26a2186c02f01b2 0x2144341870503b2)) (q (w 0xbc18687070df6 0x95c4e4430d802e 0xa6c200846f87a6 0x1acc35286a70d62) (w 0x5c186867d0d7e 0x52c0d0836102de 0x6860178a6f00d6 0xbc186c49f0e51))) (q (q (w 0x76426c448d80d6 0xbc24f80d50ffa 0x8244008910892b 0x5bc24a44b58082) (w 0x684138814b0262 0x2c1c35b41a1891a 0xbc0d08a0c897f 0x1a641e989a88343)) (q (w 0x77414144c18f7e 0x134e16585950b0e 0xbc24f84c101a9 0x1234098816f03b2) (w 0x1ac01780170342 0x68611d89be80d7 0x4640ec81dd1479 0x1ae0358b3a83bb)))) (q (q (q (w 0x8ee21e843909e1 0xba035c06b155d 0x1ae035848d94de 0x17fc4ea89710bdd) (w 0x127c260c88f0dde 0x1c1226ec271005e 0x17e2278c76f01b2 0xd1c24883770b5a)) (q (w 0x10442a82a70a0e 0xd1c4c944918aae 0x26a1a3c5070a16 0xc1419e82430d46) (w 0x18ac2d985ab0b0a 0x1ba2282c3470a52 0x142e17082e305ca 0x141431581831271))) (q (q (w 0x44c3d1850b068e 0x124438780d91286 0x109c27f87c1099a 0x10941e583d10792) (w 0x2ca4387434782be 0x94416685951062 0x127c03a815f068e 0x1bc03884a3094a)) (q (w 0xd1e01781df03b2 0x142c0c1843b074d 0xa9c06c82430a0e 0x13fc3e0870f099a) (w 0x26a1d3c25102be 0x250c12182e5070e 0xf240458a6901b2 0xb2c16683a70923)))))) (q (q (q (q (q (w 0x15742c2884510aa 0x17b42f085e30b3a 0x1c424f815f068e 0xbc0ef81d900de) (w 0x57c0cf8424868f 0x2114248817a833f 0x17b42f0855d0b0a 0x9ec0af8347033e)) (q (w 0xbc0ef806f00e2 0xbbc1748454833f 0xffc4f887c0868f 0x127c06a819f07f2) (w 0x20dc594419f805e 0x115620384fe874f 0x67e098819f00b9 0xe9e0af83a70599))) (q (q (w 0xe9c248c2570f7d 0xbc24f81d903be 0xbc023819f09f2 0x223c0f184c0833f) (w 0xad426e41e3823e 0xdac0628580874f 0x4840288b4915e6 0x146138888f00d6)) (q (w 0xa242f781b715dd 0x127c138888f0bfe 0x4342008051005e 0xbc24f80f50d32) (w 0x4c40cf83a702be 0x3740ca8a7880a3 0x47c59940f5806a 0x127c13481e2836f)))) (q (q (q (w 0x1efa0f1c02f13f2 0x11043df41ef83de 0xbc24f815f03de 0x1ddc15480f683df) (w 0x1df4346877f0eea 0x78c0af8a8703de 0x128c252819f00a2 0xadc42f40f7805e)) (q (w 0xe320f7c121042a 0x3dc0f7822101b6 0x18420f7c19f03c6 0xa262518b1301ea) (w 0x3521d3c2231619 0x128c02383a7046a 0x57c017849f094a 0x1440f780f703c6))) (q (q (w 0x140914051833e 0x10bc2ff40f78006 0x7743e0419f8dde 0x127c0af80d50e52) (w 0x7be02881e3805e 0x278401c825b09fd 0x61405242359586 0x1fe4105855703a6)) (q (w 0x1c3c3d186d50f7a 0x140c276815f08ea 0x46425184a5093e 0x127c00b872901aa) (w 0x6160f78051005e 0xb0411a84170a2d 0x21211ac27709ce 0x1b430c43a78072))))) (q (q (q (q (w 0x1106003800b001a 0x2ae223ac9e102f5 0x11d420b80bd0582 0x295c14444178882) (w 0xbbc005800d05d6 0x7bc0178417046a 0x1ae0c2805100d6 0x57c01784950619)) (q (w 0x144035818504e2 0x9841fe87ec80d7 0xb34212839b0622 0x178414c83c3078a) (w 0x15540e9883f0b2a 0x57c3e987df0ab2 0x1b543d1811907a6 0xb320c2c49f0ebe))) (q (q (w 0xa5c14c81a103ea 0x57c26941a182be 0x61406981a083df 0x127c3d186d50ebe) (w 0x61608c81ef07a6 0xff42d185bd06ed 0xf14212839b0622 0x178411d80790786)) (q (w 0x15642aa87d9107e 0x4641e987d30fbe 0xbc0c280d48343 0x127c0f1872903e2) (w 0x14400b806b005e 0x3fa028c02f03b2 0x14459d406b817a 0x47c08e882a80a3)))) (q (q (q (w 0x92c06d8032830b 0x1460288aae83c7 0x145428b847b0775 0x7c606d85cc83df) (w 0x1eca0fac2771299 0xf4c27b423587fe 0xf8c34e426184ae 0xc361e9882e8513)) (q (w 0x2fe1f280bf01fd 0xdde10583870985 0x1e0c366874d0fd9 0x1e8c3af87ec87c7) (w 0xffc3c344178daa 0x224c28644418f76 0x125626f84fc88eb 0x1232260c18b14fd))) (q (q (w 0x54c343405180a2 0x134e08f8828891b 0x13760a9815d0c61 0x131a282c2bd1515) (w 0x2502263c2290466 0xaf44a04507855e 0x137443686328a17 0x14460a9891089bb)) (q (w 0x14662ef849d0bdd 0x3a0a7c14f0d21 0x14a6125886501b6 0x17ba0bfc15302fd) (w 0xaf40284535893e 0x152e26b80508a77 0xb6416b81750409 0x1aec0a982ac840b))))))) (q (q (q (q (q (q (w 0x127c59c80d50d32 0x14ec2a5820504f2 0xab600f8051005e 0x144414682790081) (w 0x1f0406c81530546 0x1ca438786990d76 0x224c24f80d50f2e 0xbc00f82ad0a96)) (q (w 0x1384545404180a2 0xa36139820484f3 0xab602080510566 0x60ba800101dd) (w 0x127c3bc803b0a0d 0xab40208051005e 0x48201dc02f1672 0x812020c29110be))) (q (q (w 0x14401d826d057a 0x76e0ed86ae840b 0xd24217820903c5 0x6a431d864b0c9a) (w 0x195431f86490c6a 0x128c252806d0c62 0x78e0a984bc8353 0xab602884d7141a)) (q (w 0x1ca41a482a30969 0x1b543d1875f0d32 0xab424f84a38f82 0x135c4498a0d04da) (w 0xab610280510076 0xab4000c0010a0d 0x2b2a156c051040a 0x1ca43df81a1018a)))) (q (q (q (w 0x1d40ba849f05b2 0x35426b826d0352 0x224c50681e3008e 0x814028803b09ae) (w 0x8140288001055a 0x145a000c02f1672 0x564331403b80a6 0x5ac32c405182be)) (q (w 0x7ec34e407582be 0x2b4c125416b8f1a 0x6a610a829110be 0x78e0ac81530cad) (w 0x78c32c81630cf9 0x1a6406681fa83c7 0x406a86750ef2 0xf54102c49f03a2))) (q (q (w 0x450680470cea 0x40f1849f03a2 0x5cc018404783a2 0x11c13382bf05b2) (w 0x1bca018ca6f141a 0x133441c404784d6 0x19ec1f087c6855b 0x1a340368042896b)) (q (w 0x19a43bf86cb0e92 0x74400081db0e3a 0x44dc40439126 0x33428844bd83a2) (w 0x1ac4335871f0d1e 0x43b785ed0aba 0x23d4317450783a2 0x10c6218811900da))))) (q (q (q (q (w 0x1b0432c83d50fc1 0x17b42ae80ef0862 0xe7a218c1d10002 0x18ba231c42508c6) (w 0xf5433a867b16aa 0x421880ef08c6 0x62435840ef83a2 0xb640a5817301de)) (q (w 0x23ac3b740ef84ce 0x744000866b1126 0x1b9418041898a0e 0x1144233836905d6) (w 0x8b427482490332 0xf2425e826f1252 0x9be54181d1084a 0x127c10284a30fa1))) (q (q (w 0x81654181d10002 0x1a9c33e8b1f0169 0x9bc2f182050d82 0x5dc04081891506) (w 0xb6416b814b01de 0x2d60e8800104ce 0x1dfa077c3390611 0xa1a0c4c67b07aa)) (q (w 0x5cc0d4420583a2 0x99c05a82d9040a 0x13f4227840c816b 0x68434241a983a2) (w 0x127c02181fb00da 0x26e40b584250a0e 0x240dc81a903b6 0x66443280c501be)))) (q (q (q (w 0x8cc1c288930496 0x74400082bb0452 0x99c05a82af016a 0x10c15d81e28087) (w 0x10e05a81d10002 0x2d60ae81690cb1 0x2d431981590c5d 0x5a61ea8670816b)) (q (w 0xc6018804314dd 0x1f4a021c2bf1435 0x666316816b9082 0x1e3a0d0c2c30061) (w 0x1ee20d4c72f0232 0xd2434e41b98936 0x1d9c36c87a70f8e 0x225424241db8e5a))) (q (q (w 0x9be06d88f8840b 0xa1e34e815303b5 0x103648887d30d1d 0x10c61758337001d) (w 0x114633a83d50ef1 0x1c72231cab10eed 0x1a32242c66107aa 0xfaa251c65707aa)) (q (w 0xc9c01e44bd88ce 0x5b2041c0830112 0x2a456a40898472 0xc9e21d899082db) (w 0xd2221dc43b0abd 0x8ec1db434982a6 0x13a621784c4876f 0x24ca0fdc15303f5)))))) (q (q (q (q (q (w 0x1004318450782ce 0x43c27d453b8c8a 0x152e1338b2489f7 0x11ce434860308e5) (w 0x2ce22a6c0cd1221 0x127c3de45518342 0x1e603c87488abf 0x1efa2b1c221001d)) (q (w 0x12743c9456d8372 0x1c822bdc7970aef 0x1ec22c8c71d07a6 0x16b63df85a1893a) (w 0x1eca054c0a901bd 0x1aca2d9c7bb0942 0x53e26e8647029e 0x16d63ce83d30efd))) (q (q (w 0x16ee34a84a10d2d 0x16f63c284a10f0d 0xde22dfc14d0d21 0x76c3cd437986ea) (w 0x170624e872483b7 0x42c14045c98e52 0x16922f9c2a30bbf 0xf4c3cb45a584ce)) (q (w 0x1cb22fcc7bf0ef2 0x10043c645fb8b22 0x183e0ae841e8c1b 0x37c00680a71581) (w 0x9240f0828e8c33 0x186654e86188c4b 0x3a312c2150c49 0x11144b2462991c2)))) (q (q (q (w 0x1aa2318c5590c5f 0x1d02319c05100ea 0xd4a31ac73d093a 0x18f602f86378366) (w 0x89231fc49d0ce1 0x10042e3422587fe 0x1a1c08e84d28c8f 0xa42269c6a902a6)) (q (w 0x123435445638ac6 0x192612381e8891b 0xa52325c91f00bd 0x284232ac1b30442) (w 0x17b42f2859d0fb2 0x12cc25787da8cff 0x19f233fc67f0852 0x59e246816702be))) (q (q (w 0x123639e815f0d6d 0x474340c15f0b99 0x20a2269c16709a6 0x7ac03b46818d02) (w 0x1a4e219864a80ef 0x1cfa34ac22b0289 0x3a351c73d0942 0x19540d9848705d6)) (q (w 0x1b5e50c85628cab 0x293a058c0b11295 0x5f458e46df845a 0x2b405784ca82fb) (w 0x59c08f84d28dcb 0xb243f7828089a7 0x29f2373c59b0b1a 0x7ac56446eb8376))))) (q (q (q (q (w 0x226044829e8de3 0x20d214fcadf090d 0x4f437e46f98362 0x1cf608c83f2827b) (w 0x1aca3aec7d30ba2 0x2d605a866d1646 0x1db63ca815f0e7d 0x1eae358815f0e6d)) (q (w 0x3423d6c76d0d71 0x16744f547c98576 0x198c0a686a88fa3 0x55c32b414d8d0e) (w 0x43c15186ec8fb7 0x2cc406587cc8ddb 0x1eae3d587808f9b 0x1f6a179c58905e5))) (q (q (w 0x54435947db82a2 0x59e0b387390d22 0x285a3f0c83d0291 0x260c48847e785f6) (w 0x2c7c14047ed8536 0x1fd609982cc8fdf 0x1ff6393849b0e51 0x1f6c32c81610cf9)) (q (w 0x43455f414d829a 0x1b0e48586c28fb7 0x3a400c21d0521 0x280402b8805823a) (w 0x4742db482395e2 0x134e2698184904b 0x1b0e48588050d85 0x3a402c11f1049)))) (q (q (q (w 0x2d9c16641b18362 0x1e6c0af86be904b 0x1c1c0af86a4904f 0x280402b8af09067) (w 0xa0445b858e906b 0x76e0ed86be8b1f 0x20de10a8a7d0495 0x22658d80890d49)) (q (w 0xf1a376c4050dd9 0x207c4f148399082 0x5243e98b20907b 0x21660d9829e9083) (w 0x14aa030c0610281 0x289c27f486d84be 0x26b40a3486f84d6 0x117423f8434828f))) (q (q (w 0x2406f488186d2 0x27445548898006 0x244455409d8736 0x2440a443a98752) (w 0x212048c0c701d6 0x4e409b80fd06ae 0x4de2af86f4818f 0x2121abc27305b9)) (q (w 0x126c3db41398272 0x1bd61f084248abf 0x1f0a440c1e11101 0xf2455983d302f6) (w 0xffc1f8488b8f32 0x226e42283c2911f 0xa5244fc62d0e6d 0x8841258221014e))))))))) (q (q (q (q (q (q (q (q (w 0x22a653980de8443 0x2be4267884711b9 0x7ce26681f29157 0x1ce2459c19108b9) (w 0x133c46e40318062 0x90c26083c6916b 0x14e2260c52d107e 0xfda29cc37f070e)) (q (w 0x139c48048b7870e 0x17462e883f69173 0xa0a45dc2090509 0x4f20e2c1cd038a) (w 0x82c121413d8266 0x1e562508794839b 0x210438f48c78f26 0x29f427f4841881a))) (q (q (w 0x1f32465c4e71193 0x6cc41247cd82ae 0x235e1ed898c904b 0xcfc1988573035d) (w 0x1cf41fb81c3009e 0x14cc2ea82850502 0x46426186090c0e 0x6be0ab88f4809f)) (q (w 0x16742ae82c90fae 0x8a426441c382ae 0x189416b43318466 0xac41ef4573855e) (w 0x1fc410e8ae28c13 0x204c0db8a3a8c4b 0x238c100805c8faf 0x12c43b8405d8296)))) (q (q (q (w 0x1aba02ec05d0e6a 0x174321877102ba 0x12c61ff842480bb 0x7c01587f10129) (w 0x2540db8ac0812b 0x25600f82b50e96 0x13241ff8ad10c2d 0x1df43b7834f0efe)) (q (w 0x89c13b80c70a2e 0xf2412888a50462 0x1401a80fd01f6 0x242c05e80950fae) (w 0x5bc3b8805d0e96 0x256000801f056a 0x12c2063c2750929 0x2bc1c940fd925a))) (q (q (w 0xa442658969092b 0x10bc265c21d098e 0x190e5ae801f030e 0x6cc46547d78ef6) (w 0x6344f0801f03fa 0x954334884d0e96 0x61c0d987350e06 0x81a465c1fd003e)) (q (w 0xaa40f2868d012a 0x218442a84890a1a 0x278425883330bc6 0x213402e874b0792) (w 0x1cd438182550cd2 0xffc0fe801f0366 0x1dfc3b787710a46 0x7f40c381b31196))))) (q (q (q (q (w 0x2564268251003e 0x61c11e81b31145 0x20940c345239062 0x1cd404a805d0b2a) (w 0x148a426c01f03fa 0x7f4381884d056e 0x276a291c095003e 0x6dc34684051302)) (q (w 0x28ac082876f1522 0x8f424e82090eea 0x20942ca88310b9e 0x1dfc0c3805d0366) (w 0x1cd43eb80950a46 0x25600f81fd0e06 0x2b7c2b38ae703fd 0x207454881b71026))) (q (q (w 0x10cc0d9835301f2 0x190c15781b306a6 0x25400f81fd030e 0x7fe44b8368836f) (w 0x8043f8845314b6 0xa3c1ee813503ca 0x2c6423c81b301f2 0x3e409a8adf090e)) (q (w 0x8f60d9828f07ba 0x4d411e8433053d 0xf7411681b70dbe 0x190c15780f9051e) (w 0x7f404a81870366 0x1fc40fe4095803e 0x61c04a818b003e 0x25619c8368803f)))) (q (q (q (w 0x2c6200fc01f0ef1 0xebc24a418789d6 0xa3c0d98592836f 0x2c242778a5e83fb) (w 0x175c2c280d914d2 0xe1c2e98605107e 0xf2c1e885aa847b 0x10a4429862c853f)) (q (w 0x1ec0a343dd87aa 0x71c45640398072 0xb3404881a50026 0x1824000407b81da) (w 0x193c34c86750e82 0x5740a9815902be 0x110c26141478f2e 0x15e42d7820f0042))) (q (q (w 0x46408b8a3f0a42 0xf0c06980d714d2 0x83e2e18313070e 0x17a189c1b300bd) (w 0x854587444386a6 0x63c3b086d6892b 0x47c2f744ef892a 0xc4c57f411f823a)) (q (w 0x64410a885d0bde 0x7a40c784ef092a 0x13be241805e892b 0x85442783130929) (w 0x1ee03d82c88627 0xf1427b835b00bd 0x166442287d90fe2 0x18640f582cd0b2a)))))) (q (q (q (q (q (w 0x1efc062877907b6 0x94433a86bb02ae 0x8bc1348313048a 0x91613582670e82) (w 0xabc3a081510f9d 0x1aec14b81e503d6 0x63c08f8699020a 0xc4c062829503d2)) (q (w 0xa3a24ac3130c92 0xc4e18984950c92 0x92224ac19100bd 0x12541228523842a) (w 0x251a122c3130366 0x13c43584313870e 0x1c5a24ac5c3078a 0x1ca22b3c72d04ae))) (q (q (w 0x1ce22bcc7890232 0x2cfc3ed405180a2 0x174e41085f28b5f 0x15ca2f7c20b1656) (w 0x20ec584457384ce 0x1dea302c3c50be7 0xcdc2b8460981b2 0x18661ef86508ae3)) (q (w 0x190e3d7849d0f79 0x13ca324c90d0a2d 0x21144c444f381ba 0x4e609a81388c9f) (w 0x19b4359815700a1 0x206c0ea40518c66 0x127c22841d58596 0xdac1ee46339672)))) (q (q (q (w 0x1c0e44f87348daf 0x6243ce47cf8e86 0x114622887968faf 0x1f6e3a083bf0595) (w 0x37a40dc39f0d65 0x1544017483b8002 0x20ac0d088868aa3 0x2194125885f02da)) (q (w 0x99c2b982af042a 0x78421984ee8343 0x298c11682491602 0xaf428a84e109ca) (w 0x1dd4107878489df 0xa143d786b70da2 0x1e42e4849d096e 0x14cc422889d0a5e))) (q (q (w 0x17b42f085e706d6 0x26b421283210612 0x26e40d6847d08f6 0x122406e8a7302ee) (w 0x298c10081eb0296 0x8242a5824d018a 0x13bc11685050432 0x92436f83f90342)) (q (w 0x1414588862904ce 0x83e1338249045a 0x17e43bc85c70f11 0x3140a5820f0f7a) (w 0xfe410c854b049a 0x83e13382490dbe 0x83e107888510ed 0xbbc17582f915f9))))) (q (q (q (q (w 0x8dc287862685f3 0x92c0bb80a70142 0x12de007821704de 0x83c0c8849300bd) (w 0x10cc2b8451589de 0x5da297c51709c2 0x143c11b813b01e2 0x1a4a078c24b0a5e)) (q (w 0x145424b80f10432 0x78417c84b70322 0x298c100820f031e 0x13bc15e854b04ce) (w 0x1afc345878c81e3 0x4ee21285ed0aba 0x4ea107c1490d7d 0x5c433c877d1372))) (q (q (w 0x1e341ff85a50296 0x3c43e381a10e5a 0xdbc1c0848e8277 0x1d740fd84a1062a) (w 0x3143d8858111f6 0x92c580803f0efa 0x5dc104826d0a52 0xffc3b487a7050e)) (q (w 0x1e3409d869d021e 0x68439680f10f8e 0x5c635f86530296 0x27c1ce84bb09a9) (w 0xa8c1ff84fb101e 0x5d40ed89b9013f 0x1a7411c814b02e2 0x3c43e3878d0276)))) (q (q (q (w 0x19e20b8c1a10e5a 0x92c095826d01d2 0x1d742eb80c50aa6 0x1df2074c10f1032) (w 0x9b416c83310716 0x82407489b906fe 0xa8c1ff86bf03b6 0x684396869d0f8e)) (q (w 0x29b404f87e881d3 0x1f1c151823901d2 0x684396869d021e 0x27c0a986be813f) (w 0x1e3409d869d02e2 0x80426e409f81e2 0x78c0a5826d05ba 0x3a6017814b0b4a))) (q (q (w 0xc5419e8399091d 0x23ec3ae81fb0942 0x2c0406287750b02 0xfc1a482090496) (w 0x1dcc3a486cb0d1a 0x2c7c13388130d5e 0x864320869a807f 0xa8c405410f8412)) (q (w 0x3140a4867d0d7a 0x1574299810f0496 0x245c2f685e3070e 0x99c01f83d3084a) (w 0x8641c6403f963e 0xe1c06287c5021f 0x1a7c3bf891703f6 0x2c7c01f85b50d82))))))) (q (q (q (q (q (q (w 0x27c26b87f304de 0x1b0201fc26701e2 0x10942f6855d0d16 0x4ee33d84b50efe) (w 0x10cc0d6864b0a31 0x85c10c818f050a 0x92c1268a550412 0x99c08c87d3018a)) (q (w 0x10942f685330aba 0x27c28086af02e3 0x5c41e6426d807e 0xfc09d826d07a6) (w 0xbc078809f01d2 0x1f7c066877e807f 0x1b043e0811906f2 0x135c0b9867b096a))) (q (q (w 0xfc1ff88930b4a 0xfe01780f101d2 0x1cac10c8b010b81 0x1ca438e88d7070e) (w 0x211413384d70cc2 0x1cbc1ff84250bc2 0x3c404f80e9007e 0x210209dc1a1005e)) (q (w 0x68410c824b018a 0xe1c38e417184ce 0x1a144d381710e56 0x173c2f6855d0276) (w 0x1cbc1ff84250bc2 0xbc07880e9007e 0x68401f86a70342 0xfe0d0803f0bf6)))) (q (q (q (w 0x12040d6832f0dd9 0x1e7421987950906 0x3a63c087930d22 0x2ac4fe84311415) (w 0x3a426383310b26 0xe1458088650496 0x1c8415e82bb0452 0x1e02074c1a104ce)) (q (w 0x22f4142413b8fa6 0x16243c0811902e3 0x314359813b0aae 0x6445808a550412) (w 0x3a416c814b0af6 0x3a60d0872104ce 0x1e7414b82bb08e9 0x9b61338a6305ae))) (q (q (w 0x238410c843515b1 0x99c0c88b0110de 0x3cc4158577050f 0x1e5c13387f304de) (w 0x2cd41ae814485f3 0x12dc05d80a70932 0x2ee444817701be 0x7a443281ad1175)) (q (w 0xbe405d4145831e 0x3a4244826d05a2 0x1e0408c814510aa 0x31409d85570b12) (w 0x1d4c133814b0d66 0x28c205dc1a10e42 0x42c48885570b12 0x5cc16b8691052e))))) (q (q (q (q (w 0x52c35980bb0402 0x31413381a10e42 0x1e5c16785768177 0x3a613382dd05b2) (w 0x3a405d8a550af5 0x78422140bb84ce 0x2b34563843301e2 0x295411682290432)) (q (w 0x99c05d824d0496 0x1e1424e878881d3 0x2ec0e8803f01e3 0x135c4d386848217) (w 0xf742f086610b9e 0x1c741c3837516aa 0x1cbc38f863b0d4e 0x1d7209dc7290e56))) (q (q (w 0x1de40a2c38707fe 0x1f043c486bb0f7a 0x27ea09dc13b093a 0x68409d8927063e) (w 0x3a410080c50176 0xea09dc10b0296 0x5de02384e701e6 0x1fac35b84a70f09)) (q (w 0x5dc09d87250f66 0x68416882010216 0x3a406282670176 0xf4c536413b8296) (w 0x1784536868e82ef 0xf4c358840d0aaa 0x52c38f876f0f1e 0x7440d0809f007e)))) (q (q (q (w 0x298c16b82bb0176 0x99c07480c50276 0x4ec16b82331546 0xa1c007403f84ce) (w 0x2c4407487f301e6 0x99c01f8191110a 0x11ac4b18308813f 0xfac44b88808177)) (q (w 0x11fc05d892908ce 0xb4458887b08ba 0x68406f88891152 0x2c0410c822d1622) (w 0x219c10080e9013e 0xfe133803f0322 0x8cc1678aa30215 0x99c01f82dd05b2))) (q (q (w 0x153441087ee807f 0x1dc434886b30f02 0x154204fc7210cda 0x33c1e2403f807e) (w 0x2b7a074c3d50177 0x2c5c4e786df026a 0x136c54540f38566 0x4ee2e989108217)) (q (w 0x2520d0c1050281 0xbb447b409585f6 0x8ce0b6800f0b6e 0x88c125822f1401) (w 0x9b644d859484cf 0x9ba0f8c0dd03e1 0x20d4119426f84d2 0x6060c0856e8467)))))) (q (q (q (q (q (w 0xf0a04ec2e50139 0x6dc2644287931e 0xb3e159829111a6 0x1a92168c3d30c2d) (w 0xaf44ad42dd918a 0xc2658286ba85f3 0xc7e0f185bf0cd9 0xcc635986f50d7d)) (q (w 0x50e0a581430299 0xd261af83550901 0x1d120a3c1470d75 0xb7435f4355904e) (w 0xd7e2b386fa86bb 0xdbe38784910e81 0x1021bcc25713d1 0x874157804181c6))) (q (q (w 0x8c411780408717 0xaa43974041843a 0x53a154c87f0d0a 0x29320a7c0b509ae) (w 0x2954580819111c2 0x1114225851e871b 0x9bc3f9800e8733 0x36435b439d84d2)) (q (w 0xfc00f43cd8e16 0x137c4aa4017802e 0x14340e58524881b 0x72e16582c90346) (w 0x9fc02581c10301 0x98c35f404b8502 0x86433b41818cb2 0xc5618a83a484ff)))) (q (q (q (w 0x14ac05b81c9025d 0x2de17a85ab0a82 0x1acc02882b103c5 0x1fc40c98b04825f) (w 0x275408e85cd0d76 0x726097887901f2 0x4bc0e48b4b0299 0xabc16d412f8296)) (q (w 0x5360a581670402 0xa3c2e6862506a5 0x7443ff89d5103a 0x53415a887904f6) (w 0x173454a80fa8393 0x7443ff881d14fa 0x1ab401c887904f6 0xe605e82b51216))) (q (q (w 0x72401c88c110f1 0xe60a5812f029a 0xa3a097c38709c5 0xadc10e827903de) (w 0x43458f8684829b 0x5220e4cb150e3e 0x258446742db92fe 0x14b42ab85891612)) (q (w 0x230c52f43a58ab2 0x10c63018589119e 0x110e33582550e6d 0x196223ac0d90e25) (w 0x25c2240c6bf07b6 0x9d4544448384e2 0x20c445383c28923 0x8bc42d4497908a))))) (q (q (q (q (w 0x10bc372422f80e6 0x1c1c05286b28933 0x12de18c83a8896b 0x15821cbc2af072d) (w 0x8f439e44d584e2 0x1b5c1b444ef870e 0x117453d847f0e86 0x126c31a873f0616)) (q (w 0xe743318051019a 0xbc0c781e90e82 0xc435487390e6e 0x1cd4414803f0e66) (w 0x14c36f450f807e 0xfc02845158492 0xfde08c83f68a33 0x79a28fc03f0061))) (q (q (w 0xbfc0be4525840e 0xebc1d98041070a 0x88c5a68a750726 0x8c40c7803f13ae) (w 0x854127404193ae 0xbec19280ee82fb 0x2b5c3b940ef8006 0x10f421b87830f4a)) (q (w 0xbee1e983c0849f 0x654192c26b0a45 0x10d437589d6875f 0x2c4c21bc003012e) (w 0x10421a443d805e 0x1421e805f012e 0x10459783608083 0x19e457086be8083)))) (q (q (q (w 0xd863be87c30f1a 0x10f633c81570d7d 0x2be410481c30b95 0x1e2435d89b104c6) (w 0x1ef43df86750ef2 0x10dc4dc8a7b093e 0x25c0be842b018a 0x1bbc0ca830b01ea)) (q (w 0xc002850f005e 0x3bc23540418082 0x3bc20a805e81df 0x106020818f0fe2) (w 0x3be02083af0ddd 0x104077818f0649 0xaa4417809e8083 0x127422840ef9126))) (q (q (w 0x9ac52e824882fb 0x1f409f4195831e 0x25c550413f8102 0x4fc1b4847f10de) (w 0x79c0f4803f040e 0x924115893b070a 0x22c407b818f04d6 0x3de0208003031e)) (q (w 0xf54242813b0cb1 0x3bc04f81890946 0x143c0ca80f70552 0x14640f381eb002e) (w 0x82412680c5000a 0x63c020826b0492 0x92411685150006 0x63c26a818f04d6)))))))) (q (q (q (q (q (q (w 0x19d2077c001013f 0x3de35d8579035e 0x25e04b809f033d 0x23ba084c09f0211) (w 0x19d407b8387019a 0x11443de87890d76 0x1428780ef0212 0x10400b80970006)) (q (w 0x27a43e587d2812f 0x3de1e4819881df 0x19ec36081a911e9 0x1adc0ee87848213) (w 0x1bba09fc4a503ee 0x294a04bc097013e 0x2ac133409f8006 0x88c47b8033015e))) (q (q (w 0x65619b8a0a831f 0x2a420d4c0030df1 0x12ac21341f78366 0xcb4235424d8a1a) (w 0x21142ce85b0864b 0x37429e432d8b96 0x10de2818892875f 0x1a4434e83d30d19)) (q (w 0x1a7434884370952 0x12b425985e8886f 0x12a640b89e88947 0x1e4a256c2290d29) (w 0xf541ac416982d2 0x145610c803289ab 0x6cc1a983970865 0x14be24d87bc8a53)))) (q (q (q (w 0x19fa299c30b0bd5 0x3cc54c453d87c2 0x1eda2a5c1b31526 0x974120452f8a5e) (w 0x29f448684fc8a9b 0x6cc29745518366 0xf6c05d4561826e 0x159e13b82368177)) (q (w 0x1e2a2b7c1b31219 0x18240a4457387fe 0x17b42ae85778d7a 0x9322d8c4270b4b) (w 0x16342c388150c46 0xdd430c424d8506 0xa8c34d85b1026e 0x1c443cc824d052e))) (q (q (w 0x1ef43cc8573007e 0x1ef42b984a2849b 0x9343a18a3d053a 0x2c04388424d8f32) (w 0x139c05e85668547 0x95c12a87c30cee 0x3d4134838c8acf 0x33406c86770e22)) (q (w 0xa8a07ac1370eca 0xb3410482510ace 0x15542c48595050a 0x1ebc07a81490aae) (w 0x220c35e877b093a 0x9ec09b8809052e 0x1d0c3de824d0f8a 0x1ef4103855f01eb))))) (q (q (q (q (w 0xf4c3bd42a383d6 0x157c2d2841e8abf 0x1c4428b84e70f86 0x9343e282bd007e) (w 0xa8c1618a670f7a 0x15dc3884567826e 0x2ba42f6855d007e 0x1ef43cc856707f2)) (q (w 0x4dc15182c314ce 0x159e138824a8547 0x1c440f381910c85 0xa8e15181371286) (w 0x19dc3a18a6706ad 0x52c0ac815f02ba 0x15840f2415d826e 0x1e2c08c872b026e))) (q (q (w 0x1c441348a5486af 0x31406680d90cee 0x14cc22e4561826e 0x3e40f0821b086a) (w 0xad4149829114a2 0x43408c869b0e56 0x1e2c1ab8105026e 0xb5c07a43578c86)) (q (w 0x107c12884b30ca2 0x1c4444587e10fbe 0x190c2b0818b0322 0x178412687c50f7a) (w 0x162414182970aaa 0x5743bd82a30aae 0x4dc0d9872b0f32 0x4dc0f381ad06ae)))) (q (q (q (w 0x3d6297813703ca 0x107c5aa888b0f89 0x5242aa85e10f16 0x5743bd86430ac2) (w 0x9361ab87bd0f32 0x13fc4f5856f0e55 0x157c44587c30f8a 0x94424d87b70792)) (q (w 0x4dc1268a67059a 0x15840a485550b2a 0x5741ab877b0c86 0x3d40f587bd0f32) (w 0xfe437b87c28547 0xdb41c087c5076e 0x12c42128311095e 0xa8c42187df0786))) (q (q (w 0x93453382cb052e 0x1f6441f85950bc2 0x15840a485590aaa 0x190c1ab81370ec6) (w 0x1dec3c580f503d6 0x3d63de879902ba 0x1af209bc227109d 0x64407240f581ea)) (q (w 0x57654d800903ce 0x15741fc81430fa5 0x1f3c08c85cb12fa 0x198c1ed86a90e6e) (w 0x1d1427480f50e6a 0x2841358231070a 0x20a405580a701b6 0x1c5c0c8887d036a)))))) (q (q (q (q (q (w 0x213c062803f16a2 0x1428740a19602 0x28610b80a10006 0x64405088e10a1d) (w 0xfc145803f0dc2 0x36e1e988428143 0x50e24f80a10c69 0x27a2126c49b0ce5)) (q (w 0x19d2151c29d134a 0xad40b643578c7e 0xdb653d80f482db 0xf6e1fd83fd10ad) (w 0x41a03ac0750cd9 0xbcc07a41079696 0xe5c2708a8c85e7 0x1f9c1be44e98566))) (q (q (w 0x6cc0f4845306d2 0x4d42a584790866 0x234c545849301f2 0x80427482b31632) (w 0xc8402f40f99532 0x2434273843503c2 0x3e627480f90ade 0xacc07c8a8f05ad)) (q (w 0x139c113805281f3 0xef405180c283c3 0x28c13a82368147 0x78414880d1026a) (w 0x28e4f882b309ce 0x30e270821d059d 0x2a2a068c0f90ddd 0x13e2093c127045a)))) (q (q (q (w 0xcc209ac03f01f2 0x243c42286590bc2 0x205419841e1878a 0x9043f085830cb2) (w 0x258c1928086846f 0xc0c11b818b08b2 0x124c03383f903c2 0x41402b88d308f6)) (q (w 0x22941188a7d09ca 0x5cc0a5825105a6 0x3ce23e80f2810f 0xf5a0f0c9311085) (w 0xfc00f81e1093e 0x3e4051802f1372 0x61c1a8841a83c3 0x782079c0f312f2))) (q (q (w 0x3cc0438aa70102 0x26e404482b3024e 0x28c06881350296 0x5cc01f801f01f2) (w 0x19f432386b0810f 0x3d40b980870d66 0x52c4dc80890186 0x21e01f801f0146)) (q (w 0x30e20f853b0849 0x3ce33680cf159d 0x4c2093c0f9155d 0x21e043812701f2) (w 0x1f8408381591675 0xc82093c2d904a2 0x22450681270316 0x2394017813501a2))))) (q (q (q (w 0x3e40dd847b020a 0x139453e88a500ae 0x21c16c80a3007e 0xacc07c828d0566) (w 0x28e4188542810f 0x3d2068c3a50291 0xd1c3ac40f98216 0x49e27085048217)) (q (w 0x3d2098c3f90861 0xc6c0f44135901a 0x1c4c157828f0412 0x61e2ac852d007e) (w 0x61e0c381b30ad9 0x6ee34e81530f35 0x10fc0f488370335 0x68c05b41e1800a))) (q (q (w 0xfd416582c90686 0x21a42ca8745025a 0x155c2aa81870a9e 0x250c1ea83d10796) (w 0x213c389817f01b2 0x1e9c3b381e10f62 0x29c04681050db2 0x1df435f81bb015a)) (w 0x1e6c200881d052e 0x2363c6811d0d3a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(11,1523798),(15,1491030),(16,103375185313602399407587400),(20,69521204522110359302250644),(23,1425454),(24,105565397712943),(25,133605830836370),(27,1990686),(28,842269347316768798),(29,9335174031757284933784),(31,1581239),(32,12550856839),(33,1139516820946133137),(35,139104932790455),(37,6368939089060312379132159126257704),(39,2332739577330310856679650824142879),(40,12886147105),(41,1121530462466408600),(46,704545),(47,1917158),(48,66496823744058005491163275),(53,7969822190145430036630),(57,1139547611231649980),(58,83567246057496),(59,13024189478963041935386),(60,22951780374),(61,239478555724302879372056982676053456799775627191435274),(65,6493974573458757091462),(67,16980123835),(68,12215058455),(69,14564114486),(70,74960300686613979885363320),(72,708186330525489717430808944659),(74,1053956675504488586),(75,16711606407),(77,34456821090471478885957638),(78,2028471242300489109506482273075206),(79,1053944579668435079),(80,127005874454574),(81,2547993),(82,26296202859679909463449626),(84,98416492470406),(88,116010826260627),(90,10201727009),(93,12618117929805699014681),(95,75263491412736369298186390),(97,106391228158818840012849184),(99,136905507012801),(100,309519770017737215563647942678),(104,3914940843157395123115444261830678),(106,737327),(109,299610809168236419676719235094),(112,12215058583),(113,1099011912359174291),(116,12618009843414642122777),(119,309512515282083774287235506198),(120,1884250),(121,103372086485782395685101623),(122,1982578),(123,537300737024868226915453100054),(124,1139547610627407986),(126,309520072655047512639608127520),(128,1917018),(131,7121289977152964534296),(132,86447494099212237502341152),(133,15570853990),(135,133602944950422),(141,1825580289944514897476308764278790),(143,842259452384034928),(147,139104530284737),(148,503638508511097502809358322311511610294306),(151,36574286205931623916429337),(152,8458391237142673787398800298926106),(153,1116992773347090489),(154,1139547609016713330),(155,1040433231030509718),(156,8154397715624180719752),(157,37781108803955435071840278),(158,1116998272919207993),(159,9298194876801996939296),(161,105565398114368),(162,2535585955985303265378411156332566),(163,12550275105),(166,139104597467323),(167,12953190433),(173,9664208929),(174,1040428282691117195),(179,12886179873),(180,1035911484024758359),(181,12654876294568583880726),(182,102814874525843),(184,11585343499487813189658),(187,106390084357094681826557981),(189,139104932790425),(190,10201391193),(191,29319808829440772280672285),(192,1116976274834137118),(194,842259452384034912),(196,1134990677303369817),(198,139103993176234),(199,133605830910135),(202,129758144094347),(203,8523413684433464967302),(204,284753715345052498618726211606),(206,11843327642267988451354),(207,16309313710),(208,8117288054694178029595),(211,14905473674646081077292),(212,1035930730847658123),(215,10551929459065653248025),(216,7158178969948368552070),(219,14832787611),(220,136355146301553),(221,1116978477548183583),(225,1072112597870639041122626953241),(226,1414190210337841178),(228,102265050619931),(229,64475265903537215234865257122017591328),(230,11437499272096353927190),(233,86742825904327641916506138),(234,309520072249192106574746091552),(237,76171477058537498595442720),(238,37782289463144991374442527),(241,85772108308513),(247,9335151513212546416811),(248,824242854582894622),(249,1094477526070108243),(250,136905506881689),(251,1058472918575865991),(252,15089945614032249954338),(253,3579078226246335963158),(254,8486524694388450672815),(255,117111545970832),(258,1135036312741036202),(263,10552654568842296770582),(264,1378164161762451474),(265,1378164162030886930),(272,842274297670353043),(274,37783396411922195417628697),(279,1139547611231650008),(281,8965964399369407094918),(282,9298194897145512566875),(285,206716307021912),(286,859166961513258265664530341919),(290,102816619552880),(294,128653061922840),(295,24832262245),(301,1121531011081502914),(304,113643491624268673533354039),(307,1094477526070411414),(310,1445703864736694294),(311,12282175635),(316,139104530284732),(319,824257148300967960),(323,42041297796418856933272514776873041942),(324,9150404801458388541468),(325,15705047104),(335,123314123386405015691821122),(337,7708108006276379231926934898696224),(340,1135009371148263485),(341,6752197464743610499168),(342,13651694059681800183858),(355,1049465722005479594),(360,36574286124867380379582496),(365,27808651527870649867649046),(366,864791192133902366),(367,12987016787981905567776),(376,156547503123621811077211596800598703620128),(377,1032479775902164654429017956383),(378,14794739153262386675778),(380,139104530170049),(381,12618117935304398225478),(386,1468229558448218118),(388,1884190),(390,299610809352780439751368245280),(393,86744892187379471762055193),(394,25942769225122153660669548427196984680334556897306),(399,85772107784223),(400,136354945843366),(401,12214689846),(403,277331515939597768003812868140),(405,15704965174),(406,849264650346164774728439889952),(412,128656552321162),(420,129207784546445),(421,15705358422),(423,14564352146),(425,138554237534378),(426,136352327729185),(427,15436283928),(428,29319845736440270149992480),(429,127004733939783),(430,1116998272918429726),(431,9150449853955188408377),(432,12618689972176029679704),(435,27506309415048039130251290),(438,1058472919313989746),(439,1116998272918880313),(441,14564352155),(443,111829881506892948957519927),(444,96718677800160054364004384),(445,116562259886225),(450,12685074598),(453,1099011912694718620),(454,71032915171921012888821894),(456,16242082003),(457,14228807826),(458,16242073746),(459,133603616317610),(460,4464575984432851640345),(462,873798944769122442),(463,138544975421470),(464,136905506881729),(465,517249969341432039186687935647780430217282),(467,7674750846159474008204),(468,16617236399593237087901235419493253126),(471,100617059246215),(475,62476231120297846563851675032787419202),(477,134156727894237),(479,1134992875521056829),(486,1035927976699158551),(491,85769423413275),(493,117269494288334069109948482),(494,284755528844462396549617623062),(495,869298093920854161),(497,3320792277422692466728),(500,12654903332112488210463),(507,12765556771658043711519),(515,134702725046426),(518,16712098018),(519,12987052816778924843040),(522,127558852468871),(523,4132449016665912737832),(524,623985859804967667872587481233),(526,102816619372694),(527,12987016787981636993041),(529,12987070831177367224400),(534,194620672491619),(537,16242229475),(538,16242262243),(539,9150287690829002579996),(541,33853944816841030470271010),(542,1116976278525190177),(544,1135035756072149085),(545,864774697379110967),(552,10201464921),(554,9187451429043555246234),(555,1540294300922478614),(561,128653061865561),(562,13282160193960348811304),(567,299610809352780439751368302624),(569,1032479775976032704315389599826),(570,9150404781668655423511),(576,1116976276444995614),(577,1121523313090437255),(578,837753100084912186),(581,12550873115),(582,1035933474257379361),(583,32040223946946570214768650),(584,136902151200928),(586,12618392664777339625542),(587,1022573837773095336522956595222),(588,1094503917570711699),(593,37783101264017565484982304),(595,309514329630138465305336471574),(596,13023964301730452537376),(598,990890334849548428),(600,12987070831177367224352),(602,55009666959171736945557530),(603,136128400686889749762659555718424179056646),(606,9187528014428691398808),(607,62679277158430),(608,1042415336882693115867868577814),(611,16309305533),(613,16309305531),(616,13872496542212319518776),(617,7084391983756851855393),(618,240188176272914189469111025689),(619,12953297049),(620,3732416480631746550397719739105311),(622,85771571437601),(625,4464634531228745654297),(631,299616249518986732075724759071),(632,100061598179351),(633,824242854582894678),(637,29319808829438023770046493),(640,10201538649),(643,4612122915974116999197),(644,1425515),(645,139101174235289),(647,100615112966208),(648,10551974491763392094230),(650,133605830877330),(652,12282167329),(653,19948973277228446670471174),(654,14351864145614343323654),(655,12281446447),(656,14499438098204019736582),(657,102816686727334),(658,105564861677712),(659,14942159955973048975366),(660,9298217485518836818095),(661,1842027226129039394),(662,3449143),(664,3514655),(666,80273610948655),(667,138554237534251),(668,9002812801486598889555),(670,36574175444388092634726425),(674,3449113),(675,3514649),(676,3547417),(678,11437526291493953937430),(679,3416349),(680,1121525515402305711),(681,3547421),(682,3383583),(685,1116998272918749241),(686,3547423),(689,58639839069354975732777094),(690,3187043),(691,1121496924475826326),(692,14352026281799475060742),(693,14462706746241732370438),(694,16644915320),(695,134705946517679),(696,129207784300683),(698,3186995),(700,102262097829915),(701,1884256),(702,1135043453593067613),(704,29319845686869884500394006),(706,3547447),(708,3416379),(711,309521584070553912365539541018),(712,102262702284858),(713,15705358563),(718,3547457),(719,3187015),(720,136354877866097),(721,14647165200672710262850),(723,3318087),(724,14942313105852063088706),(725,15052993570294320398402),(726,16644882552),(727,37782289539703984942719001),(729,138554170458236),(730,138546787590233),(731,124804368777350),(732,1121502422637977753),(733,128658296766492),(734,15705358426),(737,12618090910408166268998),(739,284755528881373903497283764246),(740,15436562490),(742,80273610948638),(743,3383643),(744,1292583126337929242),(746,3514715),(750,127008761045127),(751,11584825526706189361181),(759,37783174879836731571675161),(761,12654984380961251581974),(763,139104530170013),(764,16643915865),(765,136351924822074),(766,1116972981198831736),(767,1917102),(768,1135043453391888414),(769,3416435),(770,284752808613717738307371589654),(774,1116958684795871261),(775,12987016787981636984849),(776,1053922586415644778),(779,36574286124867380446691360),(783,136905506963643),(784,3579060201952221806617),(790,12618090910408166268950),(791,15532703502249109282872),(792,10588976090494949449784),(793,10201276463),(794,15436611648),(795,1135036313881764015),(798,1135033565102694575),(800,11585118278274758623261),(803,284755528844466903997535723542),(804,1139531664621789354),(807,15237447501882203758617),(810,581900129672843494267743715462),(814,309521584070535900715876286496),(831,36574175444400737622622240),(832,7084207325725359611937),(849,128658297061440),(865,73449401725068867697614982),(879,16980345011),(883,1059731987518848873676346228762),(884,27808651550416138681237526),(887,1884334),(888,11744452647),(889,139104932790456),(897,12618437700773613142038),(926,12765561280206010277919),(938,11806208973589243494429),(942,27808651527885493341773846),(950,1053947873034772511),(981,12885639201),(982,128655746220065),(996,136902150979741),(997,2629919),(998,2398346975798534291481),(1000,15975443353523980730400),(1001,10551947470165694996502),(1002,86447346525242053827764246),(1003,138548666663001),(1004,3449209),(1005,96723363592960381469196320),(1006,1094503917638443206),(1007,29319698112917294823981078),(1008,16926990787607296603275286),(1009,2892063),(1010,3088695),(1011,14832705692),(1014,19647221536757595215470614),(1016,129205167055014),(1017,828762948495417479),(1018,96723215973969593341706272),(1019,85769423954013),(1020,86441553801713007995387935),(1021,708131022280062442320593084447),(1022,15704997946),(1023,1058439924568932382),(1024,133603280773274),(1025,12987016787981636935697),(1026,1022419930287661190),(1027,11437526296992653131814),(1031,37783211944482009621430304),(1032,1139513522008596634),(1033,80273610948694),(1034,3514721),(1036,12765583798204147130397),(1037,16912195614),(1039,2842939),(1040,2580767),(1041,73449401725068868234485894),(1042,96722736381154319414001696),(1046,837749804301860922),(1047,29319845722916825407553568),(1048,3383607),(1049,100059920646177),(1051,102816619511958),(1052,1292580927314640918),(1053,95667646251142),(1054,11621863147636018077725),(1055,3449175),(1056,10552375365456609140758),(1057,26599578080260235488083990),(1058,3383639),(1059,3088727),(1060,15704752156),(1061,819735405792378934),(1064,136351656386614),(1066,3416445),(1067,14315123807345938333762),(1068,8670987631525918793884),(1069,1139547611231617208),(1073,139104932823197),(1076,3416411),(1077,2842967),(1078,123616354697175889837572121),(1079,136903694672038),(1080,12765664863547799822362),(1081,126457260597382),(1082,32039338462675541940060166),(1083,1884355),(1084,1916958),(1086,127005875364010),(1090,15503745190),(1092,10201784459),(1094,1917031),(1095,12765709902292852555850),(1096,15704899680),(1097,16912711773),(1098,16913375441),(1099,14295900304),(1100,11745411121),(1102,3383667),(1104,3039543),(1106,12550873242),(1109,309521584070549423609117614102),(1111,13872496542762679066649),(1112,1053944579131490442),(1113,1040455772025577647),(1114,113643639274792352479641625),(1115,12765664862997775466522),(1116,139104932823256),(1119,11744403495),(1120,129205167063215),(1123,15705358432),(1124,1121530462130888874),(1126,16980476124),(1128,1693481561116835896),(1130,1396207697464320022),(1131,12618117929806504124441),(1132,7084252354570109820987),(1133,16712007896),(1134,13872496542762007986201),(1135,1121530463070650568),(1137,12953452704),(1139,1094477526070542490),(1143,1292581477406097430),(1146,10551929440923711389721),(1149,27808651491856696322809878),(1150,1292566082363932698),(1153,11806479192865420607517),(1154,1544788004408262688),(1155,29319698144468883111936022),(1157,846779546028187787),(1158,16443203754),(1159,26599578080272879938953242),(1161,8633918497494601515146),(1163,29319845736440270149648410),(1164,35063091961364546388115530),(1168,1396214294534086678),(1170,16926990841650492131721238),(1171,136905506832567),(1173,1139516820946133145),(1175,3514711),(1178,1121530462130856089),(1182,1990851),(1183,133606435250386),(1185,10551929453568162258970),(1186,307044495029306091031447011394),(1191,136905506963639),(1193,134156727894201),(1196,129206576586950),(1198,136904701657289),(1199,11437373169657520209951),(1201,16644907217),(1204,133605831123122),(1206,571996609764109550677930729494),(1207,134156727894228),(1209,1441249191900184608),(1211,10551947485558790660121),(1217,1292568831210225696),(1219,1139544860908806301),(1220,12618009843415447429145),(1226,13651113095330674655303),(1227,7626953570371634206016490371997718),(1229,32947139632030936394186758),(1231,1139544861848600780),(1233,136903694680181),(1235,12765709898993713274909),(1237,931039717331005828323848421448),(1238,1139532215182966941),(1239,139104530301116),(1240,34760233285634986286137366),(1244,16644243545),(1245,139104530219186),(1249,2515266406971510306941989988876316),(1256,12550750362),(1258,1058449279075721355),(1259,1094477526137757831),(1260,1135036313882042570),(1264,1121515617918664857),(1266,1121502421899804825),(1268,11806479192865622130720),(1269,11806479192865622065184),(1270,139104932921527),(1271,139104597278907),(1272,139104932823227),(1273,3579060207452397232153),(1274,136905573990583),(1277,136905506881719),(1278,116009685147786),(1279,86441553675610017862246425),(1281,136905506832571),(1282,61816607172050968150277726847409750098),(1283,57128644878783260614418486),(1287,16443203738),(1301,1058448728716075162),(1303,1094503917571096746),(1308,123615100291544634567647238),(1309,103366643630227),(1311,122407096840658888262115334),(1312,8671010157221442347178),(1313,14905419607257471377442),(1314,12214657078),(1315,15436529718),(1316,133605831155925),(1318,873796744135131270),(1320,102816082509963),(1322,1040432681274695830),(1323,8670987639222433071242),(1325,1139544860371943580),(1327,111829918476942290041921591),(1328,11437499272096421175334),(1332,12617969311018801094687),(1333,12886081569),(1342,12550873258),(1344,14832787602),(1346,837755298839748666),(1349,139104597393596),(1352,127005338452103),(1353,1058470170803527855),(1354,1058448728514551943),(1358,96768768532615),(1360,15638249689),(1366,130305752514731),(1367,1425438),(1368,1053925882802675799),(1370,129204428857483),(1373,129208119345182),(1378,14564303000),(1389,7121289990348647784615),(1391,914334090999971996),(1396,12987016787981905428497),(1401,102816686727318),(1405,1040434330542137483),(1408,1040432681274720431),(1412,11437499272096421175318),(1413,136905574121665),(1414,139100771729562),(1421,100065758928919),(1428,11437373169657520111647),(1430,139104530219195),(1432,11806208974138932191257),(1435,1917024),(1437,1425504),(1438,134703195054263),(1442,843872),(1446,1099011913835569335),(1453,11437274089915626496022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5c15782cb0e89 0x16541218209051e 0x2b62ac85550a5a 0x155414a8105041d) (w 0x7ac16582290b2a 0xabc3a2829703ca 0x61e43e85ac816f 0x83a05bc0b70525)) (q (w 0x61c389818b015a 0x2dc0f281eb020a 0x2344e840ad83d2 0x20dc23a877c811b) (w 0xad40dd80ad018a 0x2b406c877c816f 0x1d141008652815b 0x3ec33c843d02aa))) (q (q (w 0x242c2fe802b004e 0x1c4c056814b0376 0x79410a82270456 0x23405b828f03d2) (w 0x10343a240278d7e 0x236217873507a6 0x2b6343817f0e6d 0x1bf4056808d0c69)) (q (w 0x1d02046c7390e6a 0xa2c04680ad8286 0x1d4331408d8d52 0x52c3e481e2816f) (w 0x50e10089e481f7 0x187446b81f311b9 0x3d411181c30b96 0x61e21b869882ab)))) (q (q (q (w 0x12e0d1820b0095 0x3d20ddc42f0819 0x87407a41e18432 0x83e10f80f483e7) (w 0x3d210cc4df01e9 0x131407a421d89c2 0x8a626480f4843f 0x10d2115c42f01e9)) (q (w 0x136c07a42378972 0xa361c780f48517 0xe52147c4b90721 0x88c07a42958972) (w 0xace25c84328447 0x3d2164c92701e9 0x25a407a42cf8fba 0xb5e4b780f485a7))) (q (q (w 0x3d218dc9fb01e9 0x187c07a43259492 0x38e07180f48663 0x3d21a3c9d701e9) (w 0x2d3407a43519376 0xe3e50180f486fb 0x3d21c8cb2d01e9 0x216c07a407380e6)) (q (w 0xe964a780f4872b 0x3d2019c03301e9 0xdc07a43bd945e 0x67e0cf80f4806f) (w 0x3d2206c95301e9 0x7bc07a441b898e 0x9e613c80f483df 0x3d2217c6c301e9))))) (q (q (q (q (w 0x200407a44319046 0x10d649e80f48867 0x3d221bc8e701e9 0x132c07a43a18742) (w 0x31e06380f4887b 0x3d21ddc3bb01e9 0x8cc07a426784ce 0x5360a680f48467)) (q (w 0x3d217cc2f901e9 0xe2c07a44538bee 0xe5e1cb80f48717 0x3d222cc51501e9) (w 0x12e412744758932 0xd8625c8360849f 0x3d2117c22f01e9 0x12e4079418f831e))) (q (q (w 0x11f64d780f481e7 0x3d2093c12701e9 0x43c07a41f583ea 0x23604680f4821f) (w 0x3d224cc93f01e9 0x70416540f58376 0x706306879a8377 0x109225cc83d0c81)) (q (w 0xa4203bc82f00ee 0x1e320dec1bd0dbe 0x23d2262c78107a6 0x21c38a43138626) (w 0x1a940a98706898f 0x56438341538d06 0x238a264c65f0d4a 0x136e00084cb8402)))) (q (q (q (w 0x54c41984d70df9 0x137e11583ba82a7 0x1c2a264c1530991 0x127436e86370456) (w 0x1386387849f0656 0x10ca272c22b0c6d 0x5fc35344338562 0x1a1438f87210b22)) (q (w 0x1a72274c239003e 0x53c53541c18382 0x2c3408752829f 0x200c322400b800e) (w 0x24bc40a84570c5a 0x141629a802e89f3 0xa3a0f1c1e30d65 0xaf401d428f875a))) (q (q (w 0x133c271451589ce 0x1c840678b0889c7 0x22841bb452f8e0e 0x11ac085453394c2) (w 0x6cc11b410b85ee 0x4a614c812885ef 0x28229ac9a314bd 0xfe414340318062)) (q (w 0x161429740a18b8e 0x205421280f28a5f 0x262439c453b925e 0x152e2218255070e) (w 0x2cea2afc57d0f35 0x126c228456187aa 0xbdc2ee457388c6 0x119c46d42f79522)))))) (q (q (q (q (q (w 0xaa446c87468aef 0x167431182a28b0f 0x95c1e9867e8547 0x7c404b84808b23) (w 0x211c27b44818b9a 0x60422f85a58786 0x120404b84150d7e 0xdfc062888901be)) (q (w 0x1abc01f86a90156 0x6d443c44158612 0x7c41848aaf10fa 0x60429e41f1882a) (w 0xdec1b444158d7e 0x1f4c08c85d088bf 0xb344dc826c8903 0x7ac0f0824904a2))) (q (q (w 0x10400b86ef03ce 0xdfc06280df012e 0x2ac14a850f13fa 0x16dc526803284db) (w 0xbb414a826d01ba 0x4643ef426d8156 0x22444dc87870e4e 0xce41b4836b0a12)) (q (w 0xa5417f836d013e 0x16dc02080970726 0x11742db80dd08ba 0x7c405580c504da) (w 0xaac028409f93fa 0x2ac287809f02be 0x50204fc1f1007e 0x40a02cc05500b2)))) (q (q (q (w 0x116203fc07f04d2 0x37655a815d0b26 0x225c444800100fe 0xa541c983b3069e) (w 0xca03fc09f0156 0x3720aec2470b26 0xda403f88970102 0x405582950726)) (q (w 0x7a203fc09f1112 0xcdc02d887d02ba 0x27c444800100fe 0x1c8202dc0ab052a) (w 0x18203fc7810902 0x6c4000406182de 0x4140308841086e 0x2bec000409f8292))) (q (q (w 0x14243b640dd802e 0x18402b83bd10fa 0x27c0a5816700b2 0xfc1e385cb0aba) (w 0x3741bf83030766 0xa541c982fd10e6 0x1d0202bc2ed1502 0x644292405982be)) (q (w 0x21cc02b803f0002 0x7c4062839305fa 0x16c055802d01be 0x16c01682ed001e) (w 0x16d43e340578156 0x161c154871680b7 0xf4c48283c280c3 0x1fc1e988ee813f))))) (q (q (q (q (w 0x12b418481db1082 0xb4c289814f0412 0x11fc556812300ca 0x446f81e9152a) (w 0x7fc197833906da 0x38400f837f018a 0x394016802b0006 0xa54540834f00ae)) (q (w 0xe4c1d882ff05fa 0xf4c2be40658156 0x20fc2f083c3084e 0x1d1203fc5590aaa) (w 0x1fc04f80dd8faa 0x27e2c9843c80ff 0x22c20aec3e90785 0x76a04fc003013e))) (q (q (w 0x224c0468061061a 0x1b7c081814b02de 0x7d4169840d0412 0x1fc0a081668207) (w 0x144c1b5807d0102 0x40c23f847b06d2 0x40fa820103d6 0x27c54a81230af6)) (q (w 0x7a40fa846b08b6 0xec40328001153a 0xe4c14a82fd0766 0xb4012834f1502) (w 0x7c07080030056 0x2ac1bf80c501ca 0x120437d400380ae 0xe9c18040258e0a)))) (q (q (q (w 0xdec22f833500aa 0x1b4c22082f08057 0x1532016c7870eb6 0x3643f64055819e) (w 0x12dc076405782a2 0x12fa032c34501d6 0x1f60178509094a 0xb740c083af0719)) (q (w 0x94427686ad0d52 0xacc1638b0a80ff 0x1ffc31b856f072e 0x1aec043849b0d72) (w 0x56a040c6a703a2 0x27c440d40398072 0x36403c409f87f2 0x9f44af40ab8e92))) (q (q (w 0x39612a8b31035e 0x40e17282e307ed 0x48e17282e3111d 0xbea081c1030d55) (w 0x1b8a0a0c2e505c2 0x1d5a0a8c75f093e 0x13920adc75f093a 0x1aaa0c0c22b0722)) (q (w 0x21a408141af8156 0x1aac055874d0b8a 0x2ac43588b68207 0xb8c355874d0e92) (w 0x130c1048a2b020a 0xb9c303815b0302 0x1d7c24d875b05ca 0x2ae0a881030e32))))))) (q (q (q (q (q (q (w 0x2ae055892f035d 0x502081c0c50acd 0x48e3a8812310d6 0xf241ea89350cc9) (w 0xb5a0d7c0ab0dfe 0xfe44f741db864a 0xb8c14581af06b2 0x57c3a4874d05ca)) (q (w 0x1bfc01f87310d56 0x19920d7c7510156 0xffc26a86e90206 0x1aac0af81af0ed6) (w 0xb8c17087490ea2 0x1d3401f873105ca 0x40e05586ff0446 0x1d3408181230ecd))) (q (q (w 0x1a22091c76b0e92 0xf4c11981fb0572 0x1d4435587490082 0x1d9c3a680ab0dfe) (w 0x48e06281230206 0x1d443a483d306cd 0x1d9c0918267020a 0xb9417182e10206)) (q (w 0x40e3a680ab0dfe 0xf4c1b381190d55 0x1c6417282e305c2 0x40e3a8874d0206) (w 0x1d5c3ad822b0749 0x2ac37f849d0936 0x1d2408187670ebe 0x48e24f875e8207)))) (q (q (q (w 0x19941388a5502a1 0x50406283d50ece 0xb843a480790782 0x1e605586ff05ca) (w 0x158a0a0c29b0bbd 0x24bc03c415193aa 0xb9c10484c30c0e 0x56c3a8810305ca)) (q (w 0x167444c82cc8207 0x6bc2e58078835f 0x57c0818b0104a2 0x1d4401f87310d56) (w 0x1b8c05586ff0322 0x1ce203cc15b0246 0x28ea055c79d010e 0x260c0a44103856a))) (q (q (w 0x47440280328247 0x1ca2019c0410446 0x66c3f8415b848a 0x7a60d989d08337) (w 0x26a0f8c8fd0291 0x16144a18243008a 0x2a122c0790aba 0x4640f8400b801a)) (q (w 0x91e258871483e3 0x75614e84a303a9 0xba07ec3ff01f9 0x127424f867109ca) (w 0xfec4a2426d8cea 0x1d5213ec07907fa 0x2ca400f416182c2 0x76416685951062))))) (q (q (q (q (w 0xdf2145c25503be 0x1dd214ac4cd0006 0xf54214416982d2 0x50e0ba81428553) (w 0xaae4a1810503d1 0xb344128a43005d 0xb861a6843a85af 0x149c0d342e3825a)) (q (w 0x641a08049039e 0xfd4096850d0132 0x153c42a8149134e 0x16542cb85550b9e) (w 0x266a00cc079080a 0x10144d383f50132 0x175c2a982e28093 0x21d2024c4050092))) (q (q (w 0x4ac1fa808f0686 0x188c2a985cf025a 0x1014024850d0c56 0x4b4170850c8093) (w 0x5242ab854f10aa 0x7b4038806f0092 0x68c0f588c1005e 0x101400c89030fb6)) (q (w 0xb0c36a87c1077e 0x1e2434c86bb08da 0x1263f1840e8033 0x502037c7e509e9) (w 0x9f2038c5111042 0x178427a84250962 0x15642aa83110fb2 0x3644a1890f0fbe)))) (q (q (q (w 0x1d041b7815f011f 0x2663df870f0f46 0x1094258831704f9 0x1f642f084f509ee) (w 0x5243ef85590aaa 0xafc3e687408257 0xfe43e08073052e 0x1a642f084250962)) (q (w 0x32c0a481fb0aaa 0x1e44e1412d82b2 0x68e03c85a28283 0x16a20d3c07905e9) (w 0x1e442b41cf80f2 0xb8603c85aa83db 0x1482171c0790a39 0x1e41d142e580f2))) (q (q (w 0xbb603c8a3e85cf 0x28e2178c07905e1 0x1e41db42f580f2 0xbf603c832685f7) (w 0x26a08dc0790235 0x1e41d4409b80f2 0x1ee03c807a85ff 0x146a14fc079053d)) (q (w 0x1e418a430d80f2 0xc9603c83da862b 0x10da032c07900c9 0xf5c00c40798066) (w 0x9ec00b40198d76 0xc601f8030864f 0x5320f1c31f03c5 0x3cc3b8414d843a)))))) (q (q (q (q (q (w 0x36441c894281e7 0x21e406c832a863f 0x1c1c5748638866b 0x97403243398e1e) (w 0x83417181ec8683 0xd3a106c23f09a2 0xc6c164826b0162 0x20fc3eb862c8163)) (q (w 0x55c32a81090ab2 0x1b0415980c5014e 0x9bc580824b0cf6 0x1d1c0028009042e) (w 0x163bf878f007e 0x6d42b8887d0565 0xd1c119824a8013 0x95c4cb41098446))) (q (q (w 0x13fc2bb825a842f 0xb2a111c9e104ee 0x714286419d833a 0x4c08d41c58542) (w 0x24602280ed0122 0xc6400983fd05fd 0x3b407584250852 0x1142c18547102a)) (q (w 0x32c0ac823f124a 0x4c08b80648237 0x3b40a484250852 0x5642a38531102a) (w 0x12ec48b42338196 0x69c109811707fa 0x14fc2a0857505c6 0x5404983ab0172)))) (q (q (q (w 0x56407680eb063a 0xc5c106809a8127 0x10a408b801b07fa 0x15542f68149084a) (w 0x90404985430a92 0x186c2c188af09ee 0x564065811b0466 0x764017409387c2)) (q (w 0x166c3e982cd02b6 0x5642a185470aaa 0x19204dc03f0e82 0x1de42e383dd0026) (w 0x26c07686d50f46 0x1aec08b83e102b2 0x4c0cf818e8027 0x1aec08c857902b6))) (q (q (w 0xff41fd84168027 0xb3421281c7034a 0xc642aa85950bc2 0x4c3ef81490246) (w 0x1aec0ac809b01da 0x4e01f874107c2 0x52c02884cb0169 0x1960ac8aaf01ce)) (q (w 0x29ac26e84d70169 0x16602c86ba8137 0x32e38b815f0d4d 0x39e360815f0e8d) (w 0x3a0acc1b3032d 0x126c3b0415b886a 0x67e174845c832f 0x162414281190e9d))))) (q (q (q (q (w 0x173406c82430afe 0x16dc0d6819f0316 0x212c0ad820b001e 0x6fa0adc239105a) (w 0x56c00b419f94ae 0xa0c40f887082b7 0x1c04459819e834b 0xbac17485b702b6)) (q (w 0x22cc282415b801e 0x67e00785b705d2 0x16dc0ac81970c21 0x67c0ad800f05d2) (w 0x29520acc00f10ee 0x46438b4137826e 0x135c26e41978e6e 0x52c471419f8402))) (q (q (w 0x8a20cfc001033e 0x163a0dfc231044e 0x19ec08c820b07fe 0xa5c15882bf0cc2) (w 0x61e0c3869e838f 0x1e4a0ecc1df005d 0x32c390420d891a 0x39e073879c8197)) (q (w 0x1e5a01ec03d0109 0x127402c408580b2 0x80c0414059841a 0x80e15d87ac8107) (w 0x52c16a82010bfd 0x1eb413987ad0406 0x80c03286728407 0x136c339409b8136)))) (q (q (q (w 0x1a5c0b281630c9a 0x26e0a587ad0136 0x250c0b1c1050865 0x1eec25885ed0aba) (w 0x7ec34b809b010e 0x1c343bb80d90f0e 0x26aa0b2c6b9007e 0x1ee426682fb095e)) (q (w 0xafc2fa80730a2e 0xfe422083fd039e 0xf0c21284b10736 0x1f6441f85e10622) (w 0x15642aa87df121e 0x59439387f90232 0x26c3d081fb0d2e 0xfc386877701b2))) (q (q (w 0x1ee2039c7870d72 0x1cc1e483d303ea 0x1ce02f8777087e 0x4343dc85b90d2d) (w 0x11042e382db07a6 0x1c3406c809b010e 0x1cc1c386b9007e 0x1a5a0b2c7770f0e)) (q (w 0x110420082511256 0x82c08c875d014a 0x1cc1c381650e4e 0x1ddc06c809b0f0e) (w 0x1ce35c803f0e1a 0x10a4188801d0139 0x11406c860514d2 0x160c40a892f014a)))))))) (q (q (q (q (q (q (q (w 0x90a052c20b12be 0x6e06c88310036 0x13342c289210451 0x59621282d10bda) (w 0x1a5a101c3df0c99 0x25dc4a1872702c6 0x17b42ae86b913fe 0x26c28184b1005a)) (q (w 0x1cc339803f0e1a 0x58e3bb888d0f0e 0x1f7c15f83750405 0x26c0bf81190d2e) (w 0x1cc33980cf0f0e 0x1c9c35c803f0e1a 0x1ed40b187bb010e 0x111c2b4409b8eee))) (q (q (w 0xc6400a81ab064a 0x3b402a840f09ee 0x15242c285e10c26 0x2ec48385cb108a) (w 0x26a02ac25d019e 0x13fa04dc07308c6 0x1d2c0b1c26b167a 0xba0d5c01f002e)) (q (w 0xb6405b42038c66 0x139c4dc42138296 0xb32118c66d0312 0x16742f0845105be) (w 0x196439e85d70b9e 0x8c427f82510cda 0x2dc33583c91372 0x22416d425b8cc6)))) (q (q (q (w 0x96c08c803f01f6 0x1964335866d1372 0xa0e0d98a7c84b7 0x127c24d802f08c6) (w 0x19b412d848508a2 0xf244dc823109fe 0xfe4334866b070e 0x26e433681891172)) (q (w 0xe8405b42a18792 0x22940db838e8593 0x26e411889f4836f 0x82409a42cd8792) (w 0x96c08c837f124a 0xfe412886590112 0x13fc45c81b70cc2 0x62411882a10592))) (q (q (w 0x19ac1e489b90cda 0x1b9a09ac2cd0cbe 0xa743ae85d5018a 0x12120c4c1190e7a) (w 0x2dc331818902c6 0x199c4dc83c9007e 0xe1c09a866d07fe 0x58e32c866b0cd2)) (q (w 0x26e41e488a509fd 0x1d742428105080e 0xe1c16d810d0cae 0x4d433683ff0cd2) (w 0x196433581630112 0x62607d80b682c7 0x58e33689b902c6 0xc6a118c8a508a9))))) (q (q (q (q (w 0x96e4dc81630792 0x71423884ab05f9 0xcf42c4885505ce 0x1fe447d84a70aae) (w 0x19bc32c80890232 0xffc33483d10796 0x19b4280825b0cbe 0x7160b181350cd6)) (q (w 0xdfc27f848b05b5 0x15ca12dc38f0432 0x19b40e2848504da 0x6240b181350a06) (w 0x19b209ac66d1372 0x8042b041638312 0xe520c4c0b511c6 0xc6c00f41b7836e))) (q (q (w 0x4d41ea83c91372 0x6de0db822e838b 0x1ce435982550385 0x1dc41e483a103e6) (w 0xf540d541c38e0e 0x6ae09a89b90792 0x15840c8817d02d1 0x4d44dc83c910de)) (q (w 0x58420941698ee2 0x14ac2ec825f13d2 0xcfc2ca82e10346 0x12043e9875d0aaa) (w 0x6ec0f84161819a 0x5842aa82990b2a 0x1b3c39c80510fa6 0x58635980cd0f22)))) (q (q (q (w 0x155c12886030a69 0x4643b887d3096a 0x68e383820b0d66 0xfc0d1814b0311) (w 0xf644dc83c902c2 0x3343c08387079e 0x6ac3b881350d66 0x5a60d581688313)) (q (w 0x139c54582831675 0xc120d1c2b70de6 0x100c0f6859f02fa 0x61416d831f0022) (w 0x16bc3488231020a 0x26e41e481a30f3a 0xe1c1e783d90f22 0x4d435980cd0f02))) (q (q (w 0x1c1c0c487210ee2 0x1420b4c1ab02d2 0x1c840b4814b0922 0x5a64dc81ab0312) (w 0x58427f82270a71 0x1c843b883a10432 0xf643c089b90792 0x5a40e28771079e)) (q (w 0x12841824161826a 0x6142cf8ab10022 0x29f445281ed0366 0x224c20183c70406) (w 0x96c1bf84ff0b96 0xe3c18d82190386 0xf3c1ec87810f22 0x1dc409a86b3019a)))))) (q (q (q (q (q (w 0x26e40b081b70f3a 0x460b481c50792 0x5a400883a100a1 0x13fa008c3c91372) (w 0x13a09ac8a5141e 0x23220b0c31f0892 0x5020b4c1b30ade 0x18b43c64141868a)) (q (w 0x98c33f877882fb 0x1df43b8803f0e6a 0x261c10482ac830b 0xfe42af869d1022) (w 0x171c32380dd020a 0x3342ae88f50c06 0xd8435f85cb0b8a 0x61401f879b0f1a))) (q (q (w 0xe1c05041898022 0x15742a4807a8143 0x2843c441a38b3a 0x6de131867f0357) (w 0x6dc31a41bb8062 0x1f020ddc03f0376 0x19720e1c2631156 0x70c38f878f053a)) (q (w 0x71600882630cfe 0xfc00881bb015a 0x1aa420a86ba8377 0x6ec066803f03e3) (w 0x6ee00881850312 0xfc0568011036d 0x6de0c48011030a 0x15742a4809111e9)))) (q (q (q (w 0x1e3c45a85070c3a 0x19fc0e186cd0d62 0x1d1a0e1c01104c6 0x6dc0e187370192) (w 0x6240088185007e 0x7c20dbc1bb04f6 0x61401f81b7019a 0x68c2e541b78022)) (q (w 0xc4c13183c3022e 0x1acc39c8387019a 0x6dc36787910f02 0x440c2803f0312) (w 0x82409e811a830b 0x4143968811010e 0x1a742af89430fa6 0x172c0bf85c70aba))) (q (q (w 0x1c4c1b086bf019e 0x443c687a70db2 0x7a08dc185003e 0x70a0c4c67f0356) (w 0x4cc0c481c504f6 0x626044801f0022 0x4641ff84c70df5 0x1a9438283130b8e)) (q (w 0x22400f825d027a 0x9436380928347 0x16941f781190872 0xe1c2e386470626) (w 0xaa41a280a4804b 0x2c242c188150a76 0x1b343c187050e3e 0x17cc3164025804a))))) (q (q (q (q (w 0x9435286b10d4e 0x1cec3238092804b 0x1aa439b86c90dfa 0x1b6c3d48092814b) (w 0x191c45587150357 0x102c0488942836f 0x187430b855d0a92 0x1c143c788b5099e)) (q (w 0x4ba048c1b70d9a 0x24435286b10c02 0x9413d80a5010e 0x4404481890346) (w 0x9608d8185003e 0x150c2ae807b0155 0x125c2e587210b2a 0x3cc2718119022e))) (q (q (w 0xc4c097808904ba 0x1acc3cd8707070e 0x9436787910f02 0x960c2801f0022) (w 0x22ac2e580ab0a5d 0x132412e878108ae 0x1440ab80cd007e 0x17403286b30f36)) (q (w 0x10c2012c011004a 0x12a425840918572 0xa6443680ea814b 0x8442a082810172) (w 0xd142ba81a705c2 0x109419283810712 0x20fc2f083110786 0x18843ef85890a8a)))) (q (q (q (w 0x4642ab85590aaa 0x1e9c11c872d01ba 0x7ec01f87450db2 0x2ae35f878d019a) (w 0x99c14b8295101d 0x201421887c70afa 0x2ac0c780410122 0x1afc06681fb0d3a)) (q (w 0x2ae3c687690efa 0x4a056c03f0159 0x19fc00b86bb019a 0x19fc3c482630022) (w 0x2ac05682630022 0xdf2009c0250022 0x185c48b84cd06fe 0x89205cc401021a))) (q (q (w 0x244218877f052e 0x1abc13180b90d1a 0xbbc01f87350ede 0x98c0aa40b9831e) (w 0x10405c803701bb 0x1e40d986a28173 0x147c0468031005e 0x2ac01f80130172)) (q (w 0xb3a009c011004a 0x156418187d911a2 0x33408c87d31086 0x1dc4055c6b300f3) (w 0xfc39c879b04c6 0x18c442140b98f02 0x1acc06681190fa6 0x2cda075c7710f26))))))) (q (q (q (q (q (q (w 0x4439080eb0172 0x1ce43cd8263004a 0x2e60098781007e 0x9405c80dd0d65) (w 0x4c39c879b0ee2 0x25b2009c519007e 0xdb43d840b98456 0x1f84181818b0896)) (q (w 0x1afc06ec119121e 0x1bc43fa40f38f1a 0x8cc08c859b0fc2 0x3cc3dc85090d7e) (w 0x1b64389872d019e 0x94008878d0f4e 0x3ce0098133003e 0x1a9c08dc1250125))) (q (q (w 0x1bec363872309d2 0x1aec2bc8098825f 0x1e24161801f02ab 0x44079867f004a) (w 0x193a079c0130266 0x10940b285e106fe 0x194c30787be82af 0x1784212855f0086)) (q (w 0x3742aa869d04a2 0x1afc3c687d303f6 0x1c4c3a2872d019e 0x11142324043803e) (w 0x73c17d85f5095e 0x1094258838107fa 0x20fc2f083110786 0x155431087df0fb2)))) (q (q (q (w 0x1a943e981190ab2 0x99438487050df6 0x18bc38540dd84ba 0x46403c85590c42) (w 0x1c1437d86a50fa6 0x1f6411d407981ba 0x1f4c08c85590256 0x7441cc805482cb)) (q (w 0x1ad455d807d0d6e 0x1e406e812f02ca 0x541a04055803e 0x17840768241084a) (w 0x211408a85490b0a 0x3a448789f30b96 0x2e41cc8784802b 0x1ac438f80150606))) (q (q (w 0x1e402a86cd0f06 0x7c008808901ba 0x237418c827c802b 0x3b421284b10476) (w 0x21142a485e10c26 0x33c07489070b96 0x4400a804280ab 0x560798013004a)) (q (w 0x374097816510f1 0x2242b68101003e 0x5400980250022 0x9040eb802e802b) (w 0x166c2c187f5104a 0x1b6438986bf0466 0x10e099878d0f4e 0x24a03cc67f0e1d))))) (q (q (q (q (w 0x12940fd879f0da2 0xda03ec02f00fa 0x20942ca85550556 0x15418180b900fa) (w 0x1e43c4827b003e 0x4404480430cfe 0x4c0998015004a 0x1e6115843c8087)) (q (w 0x160c3fa86f10481 0x1afc28482330b36 0x1e9c36c87130f72 0x22409980110f1a) (w 0x4c021832a8127 0xfb404c803681bb 0xfe433f82c3050e 0x6ac36040ed803e))) (q (q (w 0xffc20080ed01e7 0x40400f815704f6 0x44044809301ba 0x4c0998015004a) (w 0x21c29440438086 0x740ef82448127 0x211415580e9005e 0x12c42f685e10aba)) (q (w 0x33c04387c70d7e 0x9ec00f87130e8a 0x1bf404384e081bb 0x10c00a8013004a) (w 0x23408d86a881d3 0x3b612e86c90e76 0x9ec008807d0126 0x2e412e801f019e)))) (q (q (q (w 0x33c12e80550606 0x9400880dd01d2 0x10c00a8013003e 0x3b404380f280ab) (w 0x9740ab83ff0802 0x15419580cf0ada 0x4c00f80250022 0x156021801504f6)) (q (w 0x1f62528529005d 0x21c01280790f0a 0x10c02a87370202 0x2ac0754015802a) (w 0x97400f87810e42 0xaaa021cb370e0e 0xbc02ac8250f96 0x1acc03c8793094a))) (q (q (w 0x1e4a049c707003e 0x1ce4043807900fa 0x9740218b370126 0x4400a879b0e0e) (w 0x19400ac013004a 0x8fc10482d28087 0x172c03185850602 0xc1c1b280bb007a)) (q (w 0x8ac05c83030616 0x78c05a8b450f26 0x97406787530296 0x5426480430f36) (w 0x440128013003e 0x542009c043166e 0x41433082b90082 0x172c2ae81490fa6)))))) (q (q (q (q (q (w 0x199c050862d0266 0x7ec32b86690cf2 0x19d200ac0130022 0xff417d8025895e) (w 0xc441e184250702 0x1f7c3ec883f0bc2 0x4642ac85551086 0x24201ec5030fa6)) (q (w 0x133403740418082 0xa4c10481ef047e 0x4f409581051022 0x198415c80410cbe) (w 0x199c3378015007a 0x195c33186690cf2 0x4c008866b03f6 0x9440848132802b))) (q (q (w 0xbb40e582d7052e 0x44c00e866105c6 0x5243e983c5022e 0x16742ae884510aa) (w 0x171c2f685e10bc6 0x5433d83ff0962 0x19a432d866f0022 0x56009866b0cc6)) (q (w 0x46448b83f90dbd 0x19a41c380110cc2 0x9441258af30026 0x2240098659018a) (w 0x10e33f86748083 0x198c33c80110082 0x9fc12540418026 0x4c04480c504a2)))) (q (q (q (w 0x44020804300c7 0x10600986630cf2 0x133c17889950b85 0x227442283ff070e) (w 0x99a021c4b10bc2 0x141c33086570066 0x19ec0218063014a 0x5406280890082)) (q (w 0x196c008866d00ea 0x198c23686790cd2 0x56009866b0cb2 0x14b441f82170785) (w 0x1062ac80338fb2 0xf427781310aad 0x196404487f90232 0x19e433480110cd6))) (q (q (w 0x1984336803f0cbe 0xf60098015010e 0x78c05a82bf020d 0x4c00a803d0296) (w 0x52c08380b4807b 0x19e432d8043038e 0x195c01e867b08da 0x1964008866d02fe)) (q (w 0xfc32f866b0cd2 0x762031c013002a 0x414330824503d2 0x5243e983c5003a) (w 0x17b42f0855d108a 0xaec10940658962 0x13dc012842280df 0x198417986150bc6))))) (q (q (q (q (w 0x94408382970562 0x1940a580b500de 0x2240bf865700c6 0x19ec336866b0cb2) (w 0x5401f865f007a 0x4c33486790022 0x19cc24d8674802b 0x4e0098015004b)) (q (w 0x19c0e980830c75 0x724444802f00da 0x92c0c881791082 0xa5c1c282c108d2) (w 0x14c01d83290dbe 0x1bcc27389ed158a 0x1cba00ac013012e 0x2c0201dc71f0192))) (q (q (w 0x35201ec1370152 0xbc24f87c103ba 0x4c1358097007a 0x140a280f080c7) (w 0x18c0048877001e 0x9ac00a80110076 0x3340568013012e 0x4fc0174005802e)) (q (w 0x5401d8063000a 0x2b400b80cd0022 0x267a002c01304d6 0x139c0238053158a) (w 0xb200ac01304d6 0xb621f803d0a12 0xb42de81450b65 0x9ac00280150076)))) (q (q (q (w 0x25c00b80cd0022 0x5ac39040058026 0x4400284570f02 0x4a002c017019a) (w 0x1600280158162 0x95447a811700f5 0x1c8c2ce855d0a92 0x172c37d87170d8e)) (q (w 0xb6066862d0332 0x151c298859500f5 0x24942c18831022a 0x1c7c12a820b1612) (w 0x1b343c187370e0a 0x1ff2016c0cd005a 0x5c2023c01301ea 0x8a427e8209089e))) (q (q (w 0xf0c1bf81bf043e 0x155c2ac8589107e 0x4402381190fa6 0x4c10c8017019a) (w 0x1401680f50202 0x11e0098011002e 0x1424386828b0e7d 0xb407a8047005e)) (q (w 0x4c0088017000a 0x14e46a81ae808f 0x13fc1048b5b0115 0xf0c1bf81bf0452) (w 0x864008852d107e 0x1f4c2e440638026 0x1ea033c017019a 0x1c7c22180e50146))))))))) (q (q (q (q (q (q (q (q (w 0x11436687830e0a 0x156403380cd11ea 0x11c31a80630b32 0x5c002802d019a) (w 0x2c3400c40058022 0x29c24f816d1226 0x2bcc017883b1112 0x25c1358215007a)) (q (w 0x204a00cc0310026 0xbc0d985710442 0xd2c1358775094a 0x191c463402d812e) (w 0x5b432a85bb0b7a 0x92c44480df014e 0x25c008826b042a 0xacc01682b30026))) (q (q (w 0x8d42e340318026 0x33401886ee808b 0x641598013005a 0x152c4124019800a) (w 0x155441f85950e06 0x5a404582ab0ab2 0x7c00280130022 0x2ca016c0191636)) (q (w 0xa3c1f583b90436 0x274409a8a5102b2 0x18b408040318026 0x41447a8559107e) (w 0xb411b895d0062 0x2c6c00f80130022 0x1417b801901c2 0x1c3c1458740808f)))) (q (q (q (w 0x64023802f093e 0xffc4f885b2808f 0x16f446385c707f2 0x140098011005a) (w 0x11c00c8b1b003e 0x13f200cc0470dde 0x4d445283ad097a 0x172c2ae88f5020a)) (q (w 0x8641c7837f0786 0x2c6c00f80130022 0x640028015005b 0x28ac1b98168802b) (w 0x7cc1c783310b26 0x540098019000a 0xc32002c0150dde 0x9ac01e4015803a))) (q (q (w 0x2c243534019812e 0x171c2e58585013e 0x1a9404482551312 0xe1c3598aaf0032) (w 0x4435486b10d5e 0x1418480050026 0x160288005006e 0x6635281990df5)) (q (w 0x7600982750a29 0xf604581350df5 0xc201dc03b0e41 0x119c22e802f0616) (w 0x13f4215818b03be 0x82411689b10486 0x9d401e82af0522 0x172c2c280e10026))))) (q (q (q (q (w 0x7c04480110c5a 0x23d4082803b007e 0x172c2ae801d0332 0x7c04480110c5a) (w 0x171a018c005007e 0x4401886b3073e 0x7401f8089003e 0x9642b54031800a)) (q (w 0x90c08a811105ca 0x160c3ef801b1612 0x183c27c83750bc2 0xaec16c81730c8a) (w 0x7c10585ef0d1e 0xfc38287810d9a 0x15441638636807b 0xf4017871f0366))) (q (q (w 0x9d408080d50f12 0xfc044843f0022 0xc43c786b10026 0x4b2018c005003a) (w 0x26c016849b0af2 0x22c2ff8037166e 0x4c00883a101ea 0xb60188005007e)) (q (w 0xb401ec0f50201 0x1e12016c0130062 0x1ca2018c793008a 0x1aec3e08789028a) (w 0x127444686370f2e 0x22401884a5005e 0xacc01f801f0022 0xbe0168005003a)))) (q (q (q (w 0x4c1d08aa1018d 0xb6017802d000a 0x1400987c903c5 0x195a002c02d0296) (w 0xffc200867b10c6 0x19d424d82f107f2 0x19a421f865b0026 0x19b400880050cd6)) (q (w 0x141ab8005016e 0x4c07a824c805b 0xd5c0028675005a 0x21c33d402d800a) (w 0x171c0cc83ff0cc2 0x3ec044866b0cd2 0x19b400980110cb2 0xbe016803f000a))) (q (q (w 0x7433d80650049 0x19b400886590112 0x19a4016803f0cbe 0x58c002866b005e) (w 0xaaa002c0050026 0xb1402540118082 0x9dc03540139612 0x26004839c803b)) (q (w 0x140c88321046e 0xb624988cc804b 0x6742ca801b05e9 0xa7410581f913d6) (w 0x5c279841c8037 0x2214004402f800a 0x2600280010322 0x64400482370641)))))) (q (q (q (q (q (w 0x1cba018c0050002 0x1bec02180d90142 0x1cb438b86c706be 0x10600f871f0bf6) (w 0x1c0a008c0d90021 0xaac0088559107e 0x192438a401181b2 0xbc402183f9140e)) (q (w 0xf4c00887050d8a 0x11b402081b3004e 0x7c21f80050002 0x28401d40118062) (w 0x1c5c1af86fb01b2 0x7c38f85fb0e5a 0x4740e082da8077 0x43416d4041820a))) (q (q (w 0x40c586869d0afa 0x9c0d8821b0082 0xf4c06c83870ed2 0x140008851098a) (w 0xcc0be4027803e 0x6f44e84033907e 0x109408283f914a2 0xadc2ac85e50292)) (q (w 0x20fc01987028083 0x274408181588067 0x179421280411126 0x15640a4810514a2) (w 0x6e2020c0050002 0x102022c5f907a6 0xcac19a80450066 0x4411b85dd0076)))) (q (q (q (w 0x140008031003e 0x1e3c3e885ca8023 0x13042ac4033878a 0x11e10583870ff2) (w 0xc9c42884c501b2 0xe1c215804e8097 0x2144262804b0416 0xc9c002800103a2)) (q (w 0xc9403482e28097 0x5bc1808639061e 0xb428b80ff09d6 0x1c2400282c1017a) (w 0x9441fc87010d8a 0x34c06b86830e2a 0xbc4021867f018a 0x1c3c1c3801909f6))) (q (q (w 0x1c4c37e808b0d8a 0xc9c13d843f0e0a 0x16443c4401988da 0x3640cc878d0e6e) (w 0xc9c236804b0032 0x40200cc0110062 0x6402283350332 0x4600883270062)) (q (w 0x662004c009166d 0x11b402a87210096 0x3643c080050002 0x156c59b87710e0e) (w 0x2600887390012 0x21bc08080f70ff9 0x22141c680c5002e 0x6442418a550a46))))) (q (q (q (q (w 0x2462008c00504e2 0x45c2b2848f085a 0xffc19d82db03da 0x13fc3978223099a) (w 0x10fc002827702f6 0xe1c06c87230e36 0xf2c236871f0df6 0x5a41e4801f07a2)) (q (w 0x182c50240198792 0x180c19281a70aca 0xffc0ae85c506e2 0x36453483fd07f6) (w 0x1bec394838705e2 0x1c5c38f87230d8e 0x14604581688063 0x176c15282a70821))) (q (q (w 0x12cc0d383e30596 0xc443c48253068a 0x209421284290706 0x29a424a862d0e06) (w 0x20fc2ca85e1049e 0x155c2ac85550c06 0xc402880d90556 0x7c276843f0032)) (q (w 0x5a200cc46d0022 0x156441f8a690792 0x1c8438383870556 0x4400f80190f02) (w 0x6600280010012 0x1c5426683ff03a9 0x1413b817b09fe 0x4438286fd0e1e)))) (q (q (q (w 0x156421584c08063 0x3641c387f9009e 0x6c14f40518416 0x5ec111878f0676) (w 0x1e0c36683c9000a 0x14439b87890e9e 0x7c0e883c90062 0xc200dc46d0022)) (q (w 0x218a018c0110116 0x45400a4055935a 0x52424a841f0222 0x364298892f102a) (w 0x27ac09482ca802b 0x181c584801304a6 0x542cd85830b1a 0x1cdc36687830f12))) (q (q (w 0xc406c820b00a2 0x13b421f81d10036 0x4e2368011003e 0x4c3c080510e0d) (w 0x7c0e8846d0032 0x1400080090022 0x41422082da8027 0xe1c002813502f6)) (q (w 0x1fdc16d4015803e 0x126c09a8105023e 0x8dc2ee87fd002a 0xe1c009832b01b2) (w 0x40048011003e 0x1043fe4015800a 0x541e4862d107e 0xcac06c82370bba))))))) (q (q (q (q (q (q (w 0x24008801f0026 0x4c08080050002 0x40200ac013166e 0x7c1958335008e) (w 0x4c00a8019846e 0x1400080090022 0x4633f86ba8013 0x1aa4002800100fe)) (q (w 0x2435986af07a6 0x5608e81028027 0x2435f801310f1 0x6e0b486a68027) (w 0x2784178818d1035 0x7443ff801b0792 0x1ab421f80050002 0x1ac435786b30d42))) (q (q (w 0x120c1c6401b88da 0x752018c00504e2 0x13fc40d86c1099a 0x1acc002827702f6) (w 0x6c35d86b10d52 0x206a00dc0090026 0x278417883f9005a 0x14236801b0792)) (q (w 0x1acc35086ad087e 0x4c00486af0d62 0x7a2004c00910f2 0x1400081f709a6) (w 0xa12009c00902ce 0x13040d6801b8b16 0x13c197842b090e 0x36411e820b116e)))) (q (q (q (w 0x1eac0a983870232 0x11b400980cb004a 0x174002800103a2 0xb600483550016) (w 0x22dc26084770035 0x32c08c823d0416 0x54c1c380d9028e 0x8dc24d80250f56)) (q (w 0x41aa802d0f5a 0x24005805d000a 0x15429b82848037 0x10ac4ae84c10b16) (w 0x46406c820b009e 0xc43d58153070e 0x74423680130196 0x59c02e80050002))) (q (q (w 0x4e00d80090016 0x1eb400dc49b0109 0x982009c0090026 0x24bc309849506b6) (w 0x14cc303889d0316 0x982016c3d306ee 0x24bc309802108c2 0x169c40385831062)) (q (w 0x10b419085f10316 0x82c35d802d0856 0x941e982dd02a6 0x1acc005843f06aa) (w 0x11b435480390196 0x1ac41c380050002 0x86004805d0026 0x134247833b0445))))) (q (q (q (q (w 0xf2c1e883f107e6 0x1741c380050842 0x27841bd8958804b 0xc0c13b801d017e) (w 0x944d88495018a 0xddc303892f0baa 0x82c236805d0296 0x76002803102a6)) (q (w 0x6b44ec81a10349 0xd4c14e83330692 0x2f4073881b0446 0x74215895d00aa) (w 0x1740a586b10042 0x1ad40058a6b02ce 0x1aa401c80cb0d66 0x2400280010026))) (q (q (w 0x7a004c01310f2 0x564243400b805e 0x732006c00d05d6 0x1c006401381b2) (w 0x3601d86a6800f 0x1ecc38a820b02c1 0x1bf200ec119070e 0x3642eb85cf0546)) (q (w 0x741ff81450e7a 0x24002800103a2 0x1200ec38708da 0x1e2b88007073a) (w 0x861e985a10bf1 0x1aa435f835d0021 0xf3406c8a448023 0x4601080110332)))) (q (q (q (w 0x1e2438282570cfd 0x1cdc012c4c50f1a 0x15c4005800d0022 0x400482b3000e) (w 0x5ec00e400d800a 0xacc2b8800b000e 0xc2400280010012 0x3640cc40118012)) (q (w 0x441e4808b0612 0x1c2b8800b0b92 0x1400080090566 0x15ec00480f1001a) (w 0xd409c400b8012 0x81c0cd89ef10b2 0xd8c4e8890d056e 0x6cc549863703ca))) (q (q (w 0x1400080070016 0x2402f80090566 0x1c0048058800f 0x1cba003c0090af6) (w 0x263c787150ff2 0xce2005ca8505b5 0x12c2e781430bc2 0x1420084fb1032)) (q (w 0xfc383801f070e 0x135c341400d800e 0xfc00286fb001a 0x724005400d800e) (w 0x3406c805109ae 0x7c1c381d1000a 0xda2005c007007e 0xabc56f8a41040a)))))) (q (q (q (q (q (w 0x1404381b309ae 0x5ec025400d800e 0x1e3c2f080c30792 0x34409d85550402) (w 0x140e4868f1082 0x1c7c10584f10f02 0x135c003803f0e0a 0x14006800b0f12)) (q (w 0x53a005c46d000e 0x2c006c14b0996 0x643fe400b800e 0x460058007007e) (w 0x61c013817f0655 0x1c043803f003e 0x7601f83228033 0x171c08283c90269))) (q (q (w 0x6400e80d905b6 0x1cc01f801f070e 0x224c0808007000a 0x1426b8007010e) (w 0x8dc2ee8011000e 0x2cdc0cf800b166e 0x40058007000a 0x22fc009400b800a)) (q (w 0x15642c4852d050a 0x291c4a1820b0aae 0xfc00f81c90b92 0x14000800b000e) (w 0x46002800709ae 0x36002800d0001 0x415980870c79 0x2c0068011000a)))) (q (q (q (w 0x5ec35f400b800e 0x13ec36083c907a6 0xe1c10584010972 0x1ac435286a70cfa) (w 0x2c01f801f0d66 0x46002800709ae 0x2c003819f0d65 0x460088013800a)) (q (w 0xf4c2f184730085 0xe1c35f860102ee 0x19f404086c11036 0x1acc35086b109ae) (w 0x4005803f003e 0x44043827b000a 0x922003c013000e 0x140c8826903c2))) (q (q (w 0xf240fa400b800e 0x13a4342872d02fe 0x14390871f0df6 0x1da008c017000e) (w 0x1a0c428829b0802 0x4e0e480050002 0xa2434e83d302c9 0x1e9c18a401981b2)) (q (w 0x95c16585810306 0xa6c200817f00e2 0x153c2ca801900ae 0x3644a185570aaa) (w 0x72400b80070026 0x1e3412b80568027 0x1a4200cc7050d1e 0x4c383855b00ae))))) (q (q (q (q (w 0x182009c0170032 0x7ac165829701f2 0x113c2aa81e70b2a 0x22c0ed84fd1286) (w 0x9dc0fa821901ea 0x400580110026 0x7240468017000a 0x16544b94019800e)) (q (w 0x6d42aa806103ca 0x164c2db8149043a 0x1fcc06280030452 0x9bc08781e108b2) (w 0x724003800504d2 0x13f200ec0050002 0x7d410c83e708d2 0x44009802784ee))) (q (q (w 0x23400c801d000a 0x2c0004011800e 0x3f43974013800a 0x66390871f0bf6) (w 0x1364421829d00b5 0x1314019401d8232 0x36c3a2401d803a 0x5c00e8739032e)) (q (w 0xc0c44a8368803b 0x133410e8019003a 0x794114848903d6 0x164c0ca8337036a) (w 0x1fcc2db80c50006 0x9bc08781e108b2 0x14000800704d2 0x4e00380b10026)))) (q (q (q (w 0x55200cc58500a5 0x1c5c39685fb0b22 0x4c00b87210df6 0xa74179401d800e) (w 0x157c14e8076805b 0x46400280010f8e 0x15740168008805f 0x5c00385ed0bc6)) (q (w 0x83c1a8857c8013 0xdfc00788690e7a 0x12642b885570bba 0x1141e987fb0456) (w 0x14000800710a2 0x87426f8278801f 0xb600384530582 0xbc0048591048d))) (q (q (w 0x10d400b800f0132 0x1fe2004c119000e 0x1bf43a283ff0092 0x5c01680090e8e) (w 0x3bc016879c8013 0x1ce4383855b01b2 0x4c00e80170012 0x8c04e40098022)) (q (w 0x29a412084290622 0x4544188815078a 0x16542cd832d0812 0xa741bc846f0246) (w 0x943c0400f84ae 0x4c00b80090e6e 0x29a41f6840e8013 0x23c00c85cb0bda)))))))) (q (q (q (q (q (w 0x1cb41af85fb01b2 0x1c8437d87170e46 0x5c0028001000e 0x12742c887b0803b) (w 0x8404c8a470c6a 0x4640048017000e 0x242bd8013003a 0xc441cd81408013)) (q (w 0xf145348429081e 0x3c00c85cb0bda 0x1c7c3c684c504ae 0x1e0c3c0870509e2) (w 0x400487370d9a 0x440928017000a 0xac45840098026 0x113c0f3820702de))) (q (q (w 0xf940ed84fd089a 0x7d410c827701ea 0x10d40028001000e 0x3e00380110012) (w 0x3c00380270009 0xa3420c40098012 0xd4c2b8815b08ea 0x8ac24c85dd0836)) (q (w 0x1405e8001000e 0x6c3b6400f805a 0x29ac0b3814b001e 0x57c31a400f8012) (w 0x24007820d168a 0x2400380368013 0xbe410e84de8013 0xc82007c007024e)))) (q (q (q (w 0x8ac20d835315b6 0x3c0028273000e 0x2cdc022817e801f 0x3c424832b0202) (w 0x5c002800109ae 0x402007c009007e 0x46424804502fe 0x3041da802903fd)) (q (w 0x5d423e8a5b08f2 0xaf410e87e70776 0x1c09382f90a16 0x4e002827309ae) (w 0x17842bd80210849 0x224c52389430aaa 0x1426b81c90026 0x34007803f002e))) (q (q (w 0x3600380370012 0x22c59b817f1091 0x7d407a803d0792 0x5c01f8005000e) (w 0x12007c009001a 0xf9c234401389ae 0x4c00781f5018e 0x140048007001a)) (q (w 0x532004c007006e 0x44270400d800e 0x60400f800d006e 0x400380090016) (w 0x254235400b800a 0xc2c0c9845b12c6 0xad4085890b085e 0x2c0038181087e))))) (q (q (q (w 0x3600480050002 0x113c14b8899105d 0xd3c27e889301c6 0x86413b814d0792) (w 0x241c7843d03ea 0x34003808d02ce 0x7d2007c0050002 0x141c78015069e)) (q (w 0x34004800f000e 0x48420e81a8801b 0x28ac11480af0006 0x10f40f985930ade) (w 0x140008007000a 0x3e00680038012 0x10f40f982b503f9 0x340078011800e))) (q (q (w 0x3600480050002 0x140008181166d 0x36003800d0012 0x44004400f8006) (w 0x3400780050002 0xe2c10c800a8003 0x160008009000e 0x2cda003c00700f1)) (q (w 0x40098007000a 0x400980030012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h90 h95 h103 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076577 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1216,Z2333,Z3833⟩,⟨Z399,(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3943⟩,⟨Z615,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3122 u123 123) u128 128),Z4037⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,Z3575,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z103 1),Z1273,Z2448,Z3868⟩,⟨(R u65 Z434 65),Z1509,(R u63 (R u55 Z2817 55) 63),(R Z3961 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1828 98),Z3319,(R Z4056 u112 112)⟩,⟨(R u18 Z974 18),(R u34 Z2128 34),Z3632,Z4143⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1366 u31 31) u59 59),(R u55 Z2595 55),Z3905⟩,⟨(R u90 Z501 90),(R u90 Z1545 90),(R (R Z2935 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨Z719,(R u34 Z1911 34),Z3417,(R Z4075 u120 120)⟩,⟨(R u18 Z1077 18),(R (R Z2191 u47 47) u59 59),Z3706,(R Z4164 u120 120)⟩⟩,⟨⟨Z275,Z1412,Z2664,Z3924⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 (R u1 Z1663 1) 34),(R u90 Z2998 90),Z4019⟩,⟨Z789,Z1955,Z3491,(R Z4096 u120 120)⟩,⟨Z1156,Z2242,Z3758,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2343,Z3841⟩,⟨(R Z403 u71 71),Z1479,Z2753,Z3947⟩,⟨Z620,(R u103 Z1779 103),(R (R Z3199 u61 61) u64 64),Z4042⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2077,Z3591,(R (R Z4129 u109 109) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u90 (R u82 Z1319 82) 90),(R (R Z2460 u47 47) u64 64),Z3878⟩,⟨(R u65 Z446 65),Z1516,(R u55 Z2860 55),(R Z3966 u79 79)⟩,⟨Z693,(R u98 Z1839 98),Z3327,(R Z4061 u120 120)⟩,⟨(R u18 Z985 18),(R u34 Z2135 34),Z3639,Z4151⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1389 u95 95) u123 123),(R u55 Z2606 55),Z3910⟩,⟨Z517,(R (R Z1629 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z3987⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1918 34),Z3439,(R Z4081 u107 107)⟩,⟨(R u18 Z1088 18),Z2223,Z3722,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z302 7),(R u90 Z1423 90),(R (R (R Z2696 u84 84) u114 114) u120 120),(R Z3929 u107 107)⟩,⟨Z569,(R u98 (R u65 Z1689 65) 98),(R u90 Z3007 90),(R Z4024 u109 109)⟩,⟨Z795,(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3498,Z4100⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3762,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,(R Z1259 u26 26),Z2354,Z3854⟩,⟨(R u1 Z411 1),(R (R Z1496 u95 95) u125 125),Z2776,(R Z3952 u112 112)⟩,⟨Z630,(R u34 Z1800 34),Z3221,Z4047⟩,⟨Z961,(R (R Z2111 u107 107) u109 109),Z3602,(R Z4133 u112 112)⟩⟩,⟨⟨(R Z139 u71 71),(R u90 (R u82 Z1329 82) 90),(R (R Z2537 u81 81) u114 114),Z3896⟩,⟨(R u65 Z452 65),Z1529,(R u55 Z2866 55),(R (R Z3971 u79 79) u109 109)⟩,⟨Z698,(R Z1875 u39 39),Z3337,Z4065⟩,⟨Z1063,(R u98 Z2151 98),Z3649,Z4156⟩⟩,⟨⟨(R u65 Z225 65),Z1394,Z2630,Z3915⟩,⟨Z524,Z1646,Z2968,Z4005⟩,⟨Z780,(R u98 Z1936 98),Z3456,(R Z4085 u112 112)⟩,⟨Z1129,Z2228,Z3735,Z1129⟩⟩,⟨⟨(R u7 Z317 7),Z1430,(R u55 Z2703 55),Z3934⟩,⟨Z592,(R u34 Z1719 34),(R (R Z3092 u59 59) u64 64),Z4029⟩,⟨Z815,Z2028,Z3524,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1190,(R (R Z2297 u47 47) u61 61),Z3773,Z1190⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1265 90),(R (R Z2376 u109 109) u112 112),Z3861⟩,⟨(R u1 Z421 1),Z1502,(R (R (R Z2805 u86 86) u114 114) u120 120),(R Z3957 u120 120)⟩,⟨Z634,(R u34 Z1812 34),(R (R Z3227 u125 125) u128 128),Z4051⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2119 34),Z3616,(R Z4138 u112 112)⟩⟩,⟨⟨Z185,Z1341,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R (R Z484 u2 2) u26 26),Z1536,Z2912,(R Z3976 u79 79)⟩,⟨Z706,(R Z1903 u109 109),Z3375,(R Z4070 u112 112)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2158 98),Z3670,Z4160⟩⟩,⟨⟨(R u65 Z238 65),Z1402,(R Z2643 u119 119),(R Z3919 u79 79)⟩,⟨Z531,(R (R Z1655 u95 95) u128 128),(R Z2991 u26 26),Z4013⟩,⟨Z784,(R u98 Z1943 98),Z3463,Z4092⟩,⟨(R u55 (R u7 Z1139 7) 55),Z2232,Z3745,(R u55 (R u7 Z1139 7) 55)⟩⟩,⟨⟨(R u7 Z363 7),Z1439,Z2732,Z3938⟩,⟨Z611,(R u98 Z1731 98),Z3111,Z4033⟩,⟨(R (R Z826 u79 79) u112 112),(R u103 Z2041 103),Z3560,(R (R Z4120 u107 107) u120 120)⟩,⟨Z1197,Z2329,Z3816,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1230 u84 84) u86 86) u120 120),Z2337,Z3835⟩,⟨(R Z400 u71 71),(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3944⟩,⟨Z617,Z1746,Z3177,(R Z4039 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2067,Z3578,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z104 1),Z1274,(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨(R u65 Z437 65),Z1510,(R u63 (R u55 Z2821 55) 63),(R Z3963 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1836 98),Z3321,Z4057⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),Z3633,(R Z4145 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1367 u31 31) u59 59),Z2597,(R Z3907 u107 107)⟩,⟨(R Z507 u66 66),Z1606,(R (R Z2938 u59 59) u61 61),Z3981⟩,⟨Z720,(R u34 Z1912 34),Z3432,Z4076⟩,⟨(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3716,Z4165⟩⟩,⟨⟨Z288,Z1413,Z2665,Z3925⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 (R u1 Z1666 1) 34),(R u90 Z3001 90),Z4020⟩,⟨Z790,(R u111 (R u103 Z1986 103) 111),Z3493,Z4097⟩,⟨(R (R Z1177 u95 95) u119 119),Z2247,Z3759,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1248,Z2345,Z3847⟩,⟨(R Z404 u71 71),Z1481,Z2755,Z3948⟩,⟨Z621,(R u103 Z1791 103),(R (R Z3200 u61 61) u64 64),Z4044⟩,⟨Z917,Z2080,Z3593,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u90 (R u82 Z1322 82) 90),Z2488,Z3879⟩,⟨(R u65 Z447 65),Z1520,(R u55 Z2862 55),(R Z3967 u79 79)⟩,⟨Z694,(R u98 Z1840 98),Z3328,Z4062⟩,⟨(R u18 Z986 18),(R u34 Z2137 34),Z3641,Z4153⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),(R u55 Z2613 55),Z3912⟩,⟨Z518,(R (R Z1630 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨Z777,(R u34 Z1922 34),Z3445,(R Z4082 u107 107)⟩,⟨(R u18 Z1089 18),Z2224,Z3724,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z305 7),(R u90 Z1424 90),(R (R (R Z2699 u84 84) u114 114) u120 120),(R Z3930 u109 109)⟩,⟨Z588,(R u98 (R u65 Z1692 65) 98),(R u90 Z3010 90),(R Z4025 u112 112)⟩,⟨Z796,Z2011,Z3500,Z4101⟩,⟨Z1182,(R (R Z2271 u107 107) u112 112),Z3763,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1260 u26 26),Z2355,Z3858⟩,⟨(R u1 Z414 1),(R (R Z1497 u95 95) u125 125),Z2787,Z3953⟩,⟨Z631,(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),Z4048⟩,⟨Z962,(R (R Z2112 u107 107) u109 109),Z3613,(R Z4135 u112 112)⟩⟩,⟨⟨(R Z164 u2 2),(R u90 (R u82 Z1332 82) 90),(R (R Z2538 u81 81) u114 114),(R Z3897 u79 79)⟩,⟨Z455,Z1530,(R u55 Z2869 55),(R (R Z3972 u79 79) u112 112)⟩,⟨Z700,(R u103 Z1881 103),Z3339,Z4066⟩,⟨Z1064,(R u98 Z2152 98),Z3651,Z4157⟩⟩,⟨⟨(R u65 Z226 65),Z1399,Z2636,Z3916⟩,⟨Z525,Z1649,Z2977,Z4007⟩,⟨Z781,(R u98 Z1937 98),Z3458,(R Z4086 u112 112)⟩,⟨(R u55 Z1133 55),Z2229,Z3737,(R u55 Z1133 55)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u90 Z1432 90),Z2706,Z3935⟩,⟨Z598,(R u34 Z1723 34),(R (R Z3093 u59 59) u64 64),(R Z4030 u120 120)⟩,⟨Z817,Z2029,Z3525,(R Z4116 u107 107)⟩,⟨Z1191,(R (R Z2299 u47 47) u61 61),Z3774,Z1191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1267 90),(R (R Z2377 u109 109) u112 112),Z3863⟩,⟨(R u1 Z423 1),Z1503,(R u63 (R u55 Z2808 55) 63),Z3958⟩,⟨Z643,(R u34 Z1813 34),(R Z3229 u128 128),Z4052⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2122 34),Z3618,(R Z4139 u112 112)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1362 u31 31),(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R u90 Z491 90),(R u90 Z1538 90),Z2922,(R (R Z3977 u79 79) u120 120)⟩,⟨Z710,Z1905,Z3384,Z4071⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2160 98),Z3690,Z4161⟩⟩,⟨⟨(R u65 Z239 65),Z1403,(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨Z541,(R (R Z1656 u95 95) u128 128),Z2992,Z4015⟩,⟨Z785,(R u98 Z1944 98),Z3465,Z4093⟩,⟨(R u55 Z1142 55),Z2233,Z3746,(R u55 Z1142 55)⟩⟩,⟨⟨Z391,Z1447,Z2733,Z3939⟩,⟨Z612,(R u98 Z1735 98),(R (R Z3118 u123 123) u128 128),Z4034⟩,⟨(R (R Z827 u79 79) u112 112),(R u103 Z2044 103),Z3561,(R Z4121 u107 107)⟩,⟨Z1199,Z2330,Z3823,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1231 u84 84) u86 86) u120 120),Z2339,Z3837⟩,⟨(R Z401 u71 71),(R (R Z1473 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3945⟩,⟨Z618,(R Z1769 u39 39),Z3196,(R Z4040 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2070,Z3579,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z116 65),Z1280,(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨(R u65 Z441 65),Z1514,(R u63 (R u55 Z2824 55) 63),(R Z3964 u79 79)⟩,⟨Z671,(R u98 Z1837 98),Z3323,Z4059⟩,⟨(R u18 Z982 18),(R u34 Z2132 34),Z3635,Z4147⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1375,(R u55 Z2600 55),(R Z3908 u109 109)⟩,⟨Z512,Z1617,(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z722,(R u34 Z1916 34),Z3434,Z4077⟩,⟨(R u18 Z1083 18),(R (R Z2195 u47 47) u59 59),Z3718,Z4166⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1414,Z2670,Z3926⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R u1 Z1668 1) 34),Z3003,Z4021⟩,⟨Z792,(R u111 (R u103 Z1989 103) 111),Z3495,Z4098⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2265,Z3760,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1251,Z2348,Z3848⟩,⟨Z406,Z1490,Z2767,(R Z3950 u107 107)⟩,⟨Z622,(R Z1796 u107 107),(R (R Z3201 u61 61) u64 64),Z4045⟩,⟨Z940,Z2089,Z3595,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 (R u82 Z1323 82) 90),Z2511,Z3881⟩,⟨(R u65 Z449 65),(R Z1525 u26 26),(R u55 Z2863 55),(R Z3968 u79 79)⟩,⟨Z695,(R u98 Z1841 98),Z3333,Z4063⟩,⟨Z1023,(R u98 Z2145 98),Z3642,(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1392 u95 95) u123 123),Z2623,Z3913⟩,⟨Z519,(R (R Z1631 u31 31) u64 64),Z2965,(R Z3997 u109 109)⟩,⟨Z778,(R u34 Z1924 34),Z3449,(R Z4083 u109 109)⟩,⟨(R u18 Z1094 18),Z2226,Z3730,(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z308 7),Z1426,Z2700,(R Z3931 u112 112)⟩,⟨Z590,(R u98 (R u65 Z1694 65) 98),Z3071,Z4026⟩,⟨Z797,Z2025,Z3505,Z4102⟩,⟨Z1184,Z2283,Z3764,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 Z1262 90),Z2374,Z3859⟩,⟨(R u1 Z415 1),(R (R Z1499 u95 95) u125 125),(R (R (R Z2801 u86 86) u114 114) u120 120),Z3955⟩,⟨Z632,(R u34 Z1810 34),(R (R Z3225 u125 125) u128 128),Z4049⟩,⟨Z963,(R (R Z2116 u107 107) u109 109),Z3614,(R Z4136 u112 112)⟩⟩,⟨⟨Z172,(R u90 (R u82 Z1334 82) 90),(R (R Z2539 u81 81) u114 114),Z3898⟩,⟨Z459,(R u90 Z1532 90),Z2878,(R Z3973 u79 79)⟩,⟨Z701,(R u103 Z1882 103),Z3341,(R Z4068 u107 107)⟩,⟨Z1065,(R u98 Z2154 98),Z3661,(R Z4158 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z1400,(R (R Z2641 u119 119) u123 123),Z3917⟩,⟨Z529,(R Z1653 u95 95),(R Z2989 u26 26),(R Z4009 u120 120)⟩,⟨Z782,(R u98 Z1938 98),Z3460,Z4089⟩,⟨(R u7 Z1135 7),Z2230,Z3739,(R u7 Z1135 7)⟩⟩,⟨⟨Z353,(R u90 Z1433 90),(R u55 Z2712 55),(R Z3936 u120 120)⟩,⟨Z609,(R u34 (R Z1729 u2 2) 34),(R (R Z3094 u59 59) u64 64),Z4031⟩,⟨Z820,Z2031,Z3553,(R Z4118 u107 107)⟩,⟨Z1192,(R (R Z2300 u47 47) u61 61),Z3799,Z1192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u90 Z1268 90),(R (R Z2378 u109 109) u112 112),Z3864⟩,⟨(R u1 Z424 1),Z1504,(R u63 (R u55 Z2811 55) 63),Z3959⟩,⟨Z650,(R u34 Z1815 34),Z3317,(R Z4054 u107 107)⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3619,(R Z4140 u112 112)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨(R u90 Z497 90),(R u90 Z1539 90),(R (R Z2933 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z713,(R u34 Z1906 34),Z3385,Z4073⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2161 98),Z3691,(R Z4162 u120 120)⟩⟩,⟨⟨Z262,Z1404,(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨Z546,(R (R Z1657 u95 95) u128 128),Z2994,Z4017⟩,⟨Z786,(R u98 Z1948 98),Z3467,Z4094⟩,⟨(R u55 (R u7 Z1145 7) 55),Z2236,Z3749,(R u55 (R u7 Z1145 7) 55)⟩⟩,⟨⟨Z395,Z1453,Z2736,(R Z3940 u79 79)⟩,⟨Z613,(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),Z4035⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z2063 u112 112) u120 120),Z3572,(R Z4122 u107 107)⟩,⟨Z1200,Z2331,Z3824,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z1234 u84 84) u86 86) u120 120),Z2341,Z3840⟩,⟨(R Z402 u71 71),Z1478,(R (R Z2752 u119 119) u125 125),Z3946⟩,⟨Z619,(R u103 Z1778 103),(R (R Z3198 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨(R u18 Z890 18),Z2076,Z3589,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),(R u90 (R u82 Z1316 82) 90),(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨(R u65 Z443 65),Z1515,(R u55 (R Z2829 u39 39) 55),(R Z3965 u79 79)⟩,⟨Z681,(R u98 Z1838 98),Z3325,Z4060⟩,⟨(R u18 Z983 18),(R u34 Z2134 34),Z3637,Z4149⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1381,(R u55 Z2601 55),(R Z3909 u112 112)⟩,⟨Z513,(R (R Z1628 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨Z723,(R u34 Z1917 34),Z3437,Z4078⟩,⟨(R u18 Z1087 18),(R (R Z2196 u47 47) u59 59),Z3719,Z4167⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 Z1421 90),Z2681,Z3927⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R u90 Z3004 90),(R Z4023 u107 107)⟩,⟨Z793,(R u111 (R u103 Z1995 103) 111),Z3496,Z4099⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2269,Z3761,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z1256 u26 26),Z2349,Z3849⟩,⟨(R u1 Z408 1),(R (R Z1495 u95 95) u125 125),Z2768,(R Z3951 u109 109)⟩,⟨Z628,Z1799,Z3220,(R Z4046 u120 120)⟩,⟨Z960,Z2100,Z3596,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),(R u90 (R u82 Z1325 82) 90),Z2525,Z3895⟩,⟨(R u65 Z450 65),(R u90 Z1527 90),(R u55 Z2865 55),(R (R Z3970 u79 79) u107 107)⟩,⟨Z697,Z1852,Z3335,Z4064⟩,⟨Z1046,(R u98 Z2148 98),Z3644,Z4155⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1393 u95 95) u123 123),Z2624,(R Z3914 u120 120)⟩,⟨Z522,Z1643,Z2966,(R Z3999 u112 112)⟩,⟨Z779,(R u98 Z1932 98),Z3452,(R Z4084 u109 109)⟩,⟨(R u18 Z1095 18),Z2227,Z3733,(R u18 Z1095 18)⟩⟩,⟨⟨(R u7 Z314 7),Z1427,(R u55 Z2701 55),Z3932⟩,⟨Z591,(R u98 (R u65 Z1695 65) 98),Z3087,Z4028⟩,⟨Z814,Z2026,Z3521,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1187,Z2285,Z3765,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u90 Z1264 90),Z2375,Z3860⟩,⟨(R u1 Z417 1),Z1500,(R (R (R Z2802 u86 86) u114 114) u120 120),Z3956⟩,⟨Z633,(R u34 Z1811 34),(R (R Z3226 u125 125) u128 128),Z4050⟩,⟨(R (R Z964 u81 81) u84 84),Z2117,Z3615,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨Z176,(R u90 Z1337 90),(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 Z1533 90),(R Z2885 u64 64),(R Z3975 u79 79)⟩,⟨Z704,(R u103 Z1894 103),Z3355,(R Z4069 u109 109)⟩,⟨Z1069,(R u98 Z2157 98),Z3666,Z4159⟩⟩,⟨⟨(R u65 Z237 65),Z1401,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨Z530,(R (R Z1654 u95 95) u128 128),(R Z2990 u26 26),Z4011⟩,⟨Z783,(R u98 Z1942 98),Z3462,Z4091⟩,⟨(R u55 Z1136 55),Z2231,Z3741,(R u55 Z1136 55)⟩⟩,⟨⟨(R u7 Z357 7),(R u90 Z1436 90),(R u55 Z2716 55),Z3937⟩,⟨Z610,(R u98 Z1730 98),(R (R Z3096 u59 59) u64 64),Z4032⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2034 u39 39),Z3559,(R Z4119 u107 107)⟩,⟨Z1196,(R (R Z2302 u47 47) u61 61),Z3813,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1271 90),(R (R Z2379 u109 109) u112 112),Z3866⟩,⟨(R u1 Z426 1),Z1508,(R u63 (R u55 Z2815 55) 63),Z3960⟩,⟨Z652,(R u98 Z1827 98),Z3318,(R Z4055 u109 109)⟩,⟨(R u18 Z972 18),(R u34 Z2126 34),Z3620,Z4141⟩⟩,⟨⟨Z194,(R (R Z1364 u31 31) u59 59),Z2594,Z3904⟩,⟨Z498,Z1542,(R (R Z2934 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z718,(R u34 Z1910 34),Z3412,Z4074⟩,⟨(R Z1075 u81 81),Z2174,Z3694,(R Z4163 u120 120)⟩⟩,⟨⟨(R Z270 u2 2),Z1411,Z2647,Z3923⟩,⟨(R (R Z560 u79 79) u107 107),Z1659,(R u90 Z2995 90),Z4018⟩,⟨Z787,(R u98 Z1950 98),Z3488,(R Z4095 u120 120)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z2240,Z3756,(R u55 (R u7 Z1148 7) 55)⟩⟩,⟨⟨Z398,(R (R Z1469 u31 31) u61 61),Z2745,Z3941⟩,⟨Z614,(R u98 Z1739 98),(R (R Z3120 u123 123) u128 128),Z4036⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3574,(R Z4123 u107 107)⟩,⟨Z1202,Z2332,Z3829,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
