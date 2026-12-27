import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2546772 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 7047159881) (lf 1974385)) (node (node (lf 936836693155217544) (lf 11677777966) (lf 936836693155217544) (lf 936836693155217544)) (lf 62125695688721) (lf 123709085524113) (lf 136905641238745)) (node (node (lf 50029725442059) (lf 136354072559706) (lf 50029725442059) (lf 50029725442059)) (lf 1396146674501730326) (lf 66526963769369) (lf 3162419)) (node (lf 53328528793629) (lf 139101174472891) (lf 123709890961617) (lf 3342701))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 1679563) (lf 1990771)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 120410953375891) (lf 139104597278908)) (node (node (lf 102814874558603) (lf 16644874360) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023605) (lf 120410684874907) (lf 3522875)) (node (lf 53330676293649) (lf 9298023808194401632412) (lf 1941733) (lf 3539321))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 14027432139) (lf 66528306159701)) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (lf 92487031319405306755432466) (lf 16443416787) (lf 3457297)) (node (lf 51129237069845) (lf 1116998273120780456) (lf 68725987057693) (lf 3162443)) (node (lf 352291) (lf 106115490054320) (lf 136905372803273) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 16107462768) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719375) (lf 53331750395921) (lf 2039991)) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (lf 3825639445) (lf 14430134471) (lf 3490079)) (node (lf 8117414157133615890572) (lf 35738222026805) (lf 139103322218653) (lf 3318163)) (node (lf 1026919682631073954) (lf 125358554317000) (lf 68726792233005) (lf 12214255640)))) (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (lf 7046766601) (lf 15638012103) (lf 7584161873)) (node (node (lf 7674638256168252833928) (lf 138550143057966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 1728595) (lf 2072701)) (node (node (lf 32437673615371) (lf 15033221216) (lf 32437673615371) (lf 32437673615371)) (lf 100617327796375) (lf 136904298930389) (lf 3309875)) (node (lf 35736342749201) (lf 139100906021037) (lf 123709823844560) (lf 3359091))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 11745468587) (lf 1663115) (lf 1666395641519685682)) (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 1089990970819895442) (lf 3187075)) (node (node (lf 120407194820755) (lf 16241279078) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 990912328639266970) (lf 3440961)) (node (lf 106113677910161) (lf 35738222010417) (lf 57731273482279) (lf 3391869))) (node (node (node (lf 5033385995) (lf 12885426211) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 14832771277) (lf 139104933028083)) (node (node (lf 30238650343447) (lf 12885737536) (lf 30238650343447) (lf 30238650343447)) (lf 133603213615283) (lf 14564368533) (lf 3375385)) (node (lf 103914654638235) (lf 1414163272303001626) (lf 123709890977997) (lf 3293523)) (node (lf 1400995) (lf 581699) (lf 1080992018976014504) (lf 119856431841296))) (node (node (node (lf 25840603766799) (lf 16644333688) (lf 25840603766799) (lf 25840603766799)) (lf 11142049619144025096206) (lf 16174948557) (lf 136355683942582)) (node (node (lf 963870385950048390) (lf 15369683030) (lf 963870385950048390) (lf 963870385950048390)) (lf 12685058227) (lf 972895731106496662) (lf 3227941)) (node (lf 1288047087694561294) (lf 33539064504349) (lf 8265136760400524181660) (lf 3473761)) (node (lf 56628540203047) (lf 12027736542807803314182) (lf 16175177901) (lf 14362001432)))) (node (node (node (node (lf 1105927) (lf 10469818396) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 14027399305) (lf 132507057856689)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 97318524526737) (lf 50033618214931) (lf 1711436585662906428)) (node (node (lf 50031738707979) (lf 138553498501216) (lf 50031738707979) (lf 50031738707979)) (lf 35737953558581) (lf 1117015867454570696) (lf 3506487)) (node (lf 35736342732825) (lf 106115557073053) (lf 13060754226330580041762) (lf 3539315))) (node (node (node (lf 22541129293831) (lf 15369224222) (lf 22541129293831) (lf 22541129293831)) (lf 11745452171) (lf 7315497035) (lf 16443662515)) (node (node (lf 1220629) (lf 15369453626) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 6241820755) (lf 3293443)) (node (node (lf 120409073868947) (lf 136355548954736) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719541) (lf 53332555817037) (lf 3547567)) (node (lf 123705863938193) (lf 1441187618913386528) (lf 6913024071) (lf 3539325))) (node (node (node (lf 11476885643) (lf 14362632278) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 14832738445) (lf 139104933028053)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (lf 133603213598867) (lf 1761367) (lf 3244315)) (node (lf 121508719730843) (lf 103916399583387) (lf 121510733455517) (lf 3490135)) (node (lf 1417379) (lf 630857) (lf 15906463915) (lf 131951059927056))) (node (node (node (lf 44533509398543) (lf 102266258800686) (lf 44533509398543) (lf 44533509398543)) (lf 11812593834) (lf 14027399313) (lf 1693419988130267192)) (node (node (lf 48932092846101) (lf 136353804124246) (lf 48932092846101) (lf 48932092846101)) (lf 16443187381) (lf 53332287348809) (lf 3162407)) (node (lf 87971601793174) (lf 68723570860061) (lf 9298167940976408625308) (lf 3195235)) (node (lf 96218610196615) (lf 117661167575174) (lf 139104396091597) (lf 835608)))) (node (node (node (node (lf 2617368583) (lf 138548935098396) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 8560262142083443769480) (lf 132506990739632)) (node (node (lf 5570224147) (lf 15369420854) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 133605092925651) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 16108003440) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023607) (lf 1558296054712582170) (lf 3359035)) (node (lf 53330676293661) (lf 139100905906333) (lf 893029) (lf 3408249))) (node (node (node (lf 109962438189190) (lf 136350046027806) (lf 109962438189190) (lf 109962438189190)) (lf 4094009387) (lf 5436448781) (lf 16309182643)) (node (node (lf 10182981059645553156114) (lf 136351925076026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 32439284424723) (lf 6241820693) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 138555109113976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 136902151184565) (lf 68725718605901) (lf 3293509)) (node (lf 1008894837821505680) (lf 106115557171361) (lf 66528037642343) (lf 86871082516496))) (node (node (node (lf 15944059559947) (lf 15033720928) (lf 15944059559947) (lf 15944059559947)) (lf 1433647) (lf 1704138) (lf 9150688575524852891828)) (node (node (lf 100615985488019) (lf 835651) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 1540279456911376406) (lf 3359007)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 139103322218709) (lf 3440987)) (node (lf 1876137) (lf 1876169) (lf 129757540335786) (lf 10469212184))) (node (node (node (lf 82209907429036952849055752) (lf 119858445107246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622125) (lf 132506252353741) (lf 16712114393)) (node (node (lf 1269787) (lf 15369715802) (lf 1269787) (lf 1269787)) (lf 31339772796967) (lf 66526426882073) (lf 3244331)) (node (lf 1318945) (lf 68723570745373) (lf 1585320401323098144) (lf 3309929)) (node (lf 783718705347707014) (lf 7047028807) (lf 925799) (lf 16912449560))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 7047028745) (lf 7584194665)) (node (node (lf 936845489248239752) (lf 131953073193006) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416605713) (lf 132505178546321) (lf 136905641107641)) (node (node (lf 50031738724379) (lf 138553095848026) (lf 50031738724379) (lf 50031738724379)) (lf 1396146124410372118) (lf 123709622509781) (lf 3195187)) (node (lf 18144022437905) (lf 103916399665309) (lf 123709890961569) (lf 3211631))) (node (node (node (lf 11208302727) (lf 102265185058846) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 14698520779) (lf 64329148424243)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 120407060603019) (lf 16912449637) (lf 120407060603019) (lf 120407060603019)) (lf 66524279119897) (lf 120960977617098) (lf 3350935)) (node (lf 88521357631633) (lf 9298010295745849426076) (lf 2007269) (lf 3187075))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 14832738507) (lf 68727597867093)) (node (node (lf 17044108140563) (lf 123158187999296) (lf 17044108140563) (lf 17044108140563)) (lf 102816619602099) (lf 14295916693) (lf 3522833)) (node (lf 85837127537679366701088780) (lf 1531963) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 417827) (lf 106115490054304) (lf 136905372803241) (lf 105562780467216))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 3154468903) (lf 53331750363153) (lf 1990871)) (node (node (lf 118209782145159) (lf 119861129461846) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 118211661586583) (lf 3522847)) (node (lf 1302559) (lf 35738222026797) (lf 139103053717661) (lf 3375457)) (node (lf 1368103) (lf 1630279) (lf 13429734148748914294828) (lf 12482723864)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 89464347826477860678582280) (lf 13490512009) (lf 7584161841)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 50033618231379) (lf 68727329235005)) (node (node (lf 50029859659787) (lf 131956428636256) (lf 50029859659787) (lf 50029859659787)) (lf 12282388631) (lf 136904298930377) (lf 3359031)) (node (lf 53328528793617) (lf 139100906021021) (lf 123709823844512) (lf 3391859))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 12550774955) (lf 14698504331) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 119859250413626) (lf 12013756563) (lf 12013756563)) (lf 132503030800529) (lf 1089990970954113170) (lf 3227907)) (node (node (lf 102815008776331) (lf 16643981414) (lf 102815008776331) (lf 102815008776331)) (lf 66524279021593) (lf 120410617757850) (lf 3473729)) (node (lf 123705863954577) (lf 11806208974138999439392) (lf 7047274567) (lf 3416479))) (node (node (node (lf 5033517067) (lf 12886237248) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 15906513101) (lf 139104664576213)) (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 102816619585683) (lf 16443482325) (lf 3424537)) (node (lf 121506840682651) (lf 1414163272302936090) (lf 139103322218715) (lf 3359063)) (node (lf 1466531) (lf 614467) (lf 1117020815994978472) (lf 123154966773776))) (node (node (node (lf 25840603750411) (lf 16912449571) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510375) (lf 14027432081) (lf 2039929)) (node (node (lf 963870386419851398) (lf 14362132566) (lf 963870386419851398) (lf 963870386419851398)) (lf 16443154611) (lf 1777753) (lf 3260709)) (node (lf 1288046537603203086) (lf 68723570860085) (lf 9298167940976811344028) (lf 3490145)) (node (lf 56628540137479) (lf 14430052551) (lf 16980484301) (lf 14630469656)))) (node (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 15638143177) (lf 132507057660081)) (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 63228026183699) (lf 1711436585126035516)) (node (node (lf 85232590957988797898440714) (lf 835685) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279136309) (lf 1794139) (lf 3522871)) (node (lf 53328528777241) (lf 139101174472877) (lf 133056209641634) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 10604036126) (lf 22541666230281) (lf 22541666230281)) (lf 12550758539) (lf 5167996941) (lf 134706483716307)) (node (node (lf 15944596496403) (lf 12483084346) (lf 15944596496403) (lf 15944596496403)) (lf 8855301943827363070096) (lf 7852433491) (lf 3326211)) (node (node (lf 120409073868939) (lf 138554572243056) (lf 120409073868939) (lf 120409073868939)) (lf 136901614297269) (lf 68725987057755) (lf 3178821)) (node (lf 123708011454621) (lf 1441187618644951072) (lf 6913024039) (lf 3383707))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 15906480269) (lf 139104933028021)) (node (node (lf 30238650327047) (lf 14362001475) (lf 30238650327047) (lf 30238650327047)) (lf 6863008549520194945170) (lf 1540279456911474758) (lf 3391773)) (node (lf 103914654638229) (lf 102816351084699) (lf 139103053766861) (lf 3539287)) (node (lf 1482915) (lf 11953940565911115726914) (lf 15235375275) (lf 133050571571216))) (node (node (node (lf 44533509398541) (lf 105564793733166) (lf 44533509398541) (lf 44533509398541)) (lf 11812593830) (lf 16175079633) (lf 1693419988130136120)) (node (node (lf 48932092911641) (lf 138552827412566) (lf 48932092911641) (lf 48932092911641)) (lf 16443220149) (lf 66526963769431) (lf 3326247)) (node (lf 10738720922) (lf 68723839311925) (lf 1843297) (lf 3309923)) (node (lf 100616656707719) (lf 1646665) (lf 139104396091565) (lf 16107044888)))) (node (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 1663051) (lf 132506990543024)) (node (node (lf 3422773267) (lf 12214648886) (lf 3422773267) (lf 3422773267)) (lf 106114751783057) (lf 118211795902611) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 16241279077) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 1558295504352788506) (lf 3391803)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 958565) (lf 3424633))) (node (node (node (lf 109962438246537) (lf 138549069316126) (lf 109962438246537) (lf 109962438246537)) (lf 3020251149) (lf 7315628109) (lf 1099011914909499570)) (node (node (lf 99516339626131) (lf 138550948364346) (lf 99516339626131) (lf 99516339626131)) (lf 63225878470707) (lf 7852433429) (lf 3514795)) (node (lf 8043618172539877081226) (lf 136902151184553) (lf 68725718605853) (lf 3342661)) (node (lf 8265006124671624773776) (lf 106115557105825) (lf 66527500755017) (lf 10939924496))) (node (node (node (lf 24740957921293) (lf 835619) (lf 24740957921293) (lf 24740957921293)) (lf 3288719403) (lf 1704134) (lf 9298262528114529304756)) (node (node (lf 118208171532435) (lf 16107044931) (lf 118208171532435) (lf 118208171532435)) (lf 4094074931) (lf 1540278906820018198) (lf 3408159)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 123709890928797) (lf 3490139)) (node (lf 1482925) (lf 1745101) (lf 15839346858) (lf 10603446296))) (node (node (node (lf 114910844559501) (lf 123156980039726) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 123709085556881) (lf 16712114361)) (node (node (lf 32437673631771) (lf 14630568026) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 66526963769429) (lf 3326251)) (node (lf 18144022470681) (lf 106115557187765) (lf 1585320401323032608) (lf 3342697)) (node (lf 819747502366670982) (lf 5973352521) (lf 925743) (lf 86871887822876))))) (node (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 14027399367) (lf 7584194641)) (node (node (lf 936845490254913676) (lf 133052584837166) (lf 936845490254913676) (lf 936845490254913676)) (lf 62126769446957) (lf 132506252353681) (lf 136904835801273)) (node (node (lf 32437673615379) (lf 15033213024) (lf 32437673615379) (lf 32437673615379)) (lf 12416639155) (lf 123709622509769) (lf 3227955)) (node (lf 35736342749209) (lf 139100906021045) (lf 123709890896033) (lf 3285391))) (node (node (node (lf 13355786375) (lf 105563719991326) (lf 13355786375) (lf 13355786375)) (lf 10994466657705893576714) (lf 1794251) (lf 1666395641519816786)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 981902380739747986) (lf 1139544861982818492)) (node (node (lf 120409073885339) (lf 16913309820) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 120960977617050) (lf 3375425)) (node (lf 106113677910173) (lf 9298023808193998979228) (lf 7047274595) (lf 3219847))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 15906480331) (lf 68727597867061)) (node (node (lf 30238247673875) (lf 12885729344) (lf 30238247673875) (lf 30238247673875)) (lf 100617462112403) (lf 14832836821) (lf 3178773)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 105181121531399715324264476) (lf 3457357)) (node (lf 811043) (lf 106115489988768) (lf 132506789159081) (lf 9664225296))) (node (node (node (lf 17043571204107) (lf 16241680498) (lf 17043571204107) (lf 17043571204107)) (lf 3154468879) (lf 62128917192721) (lf 1990839)) (node (node (lf 963857191810515078) (lf 123159664394326) (lf 963857191810515078) (lf 963857191810515078)) (lf 7852171285) (lf 14430134423) (lf 3178789)) (node (lf 1288047087694594070) (lf 35738222026781) (lf 139103053652125) (lf 3408225)) (node (lf 30239724216359) (lf 56630687899719) (lf 16980517101) (lf 12885426200)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 14564335817) (lf 7583965233)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 63228026200147) (lf 1711436585663037532)) (node (node (lf 50031738740763) (lf 133055940280416) (lf 50031738740763) (lf 50031738740763)) (lf 828762948696850582) (lf 1008925627905638600) (lf 3408183)) (node (lf 53330676293663) (lf 106115557138589) (lf 123709823778976) (lf 3424627))) (node (node (node (lf 891803995751907463) (lf 123155906297886) (lf 891803995751907463) (lf 891803995751907463)) (lf 102816082649227) (lf 5436448843) (lf 16443662563)) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (lf 132504104607889) (lf 1744981) (lf 3260675)) (node (node (lf 120407194820747) (lf 16912449638) (lf 120407194820747) (lf 120407194820747)) (lf 94300641405253634983526424) (lf 1810525) (lf 3506497)) (node (lf 123708011454623) (lf 1441187618913452080) (lf 7047274535) (lf 3441021))) (node (node (node (lf 10403029131) (lf 1335363) (lf 10403029131) (lf 10403029131)) (lf 12685025453) (lf 14027432077) (lf 139104664576181)) (node (node (lf 47832447000599) (lf 133053792796736) (lf 47832447000599) (lf 47832447000599)) (lf 133603213631667) (lf 16443416725) (lf 3490073)) (node (lf 103914386186381) (lf 1414162721943142426) (lf 123709890977949) (lf 3408215)) (node (lf 1859747) (lf 680003) (lf 15906660555) (lf 15369109520))) (node (node (node (lf 25840603750407) (lf 16912769148) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 15101206729) (lf 66528305946681)) (node (node (lf 48932092846103) (lf 131955757547606) (lf 48932092846103) (lf 48932092846103)) (lf 12685090997) (lf 53332287348821) (lf 3309861)) (node (lf 88521357615255) (lf 33539064438813) (lf 9298167940976811278492) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 13490512007) (lf 16980484269) (lf 15033171992)))) (node (node (node (node (lf 2617319431) (lf 133051376877596) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 14564270217) (lf 132506789224625)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 102158438002440724053245970) (lf 139104664527069)) (node (node (lf 87421711769747) (lf 1876070) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558569) (lf 1558296054712647754) (lf 3211577)) (node (lf 35736342732817) (lf 139101174472861) (lf 827491) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 131951999451166) (lf 40134926016521) (lf 40134926016521)) (lf 6862972516324592599178) (lf 6241787981) (lf 16309313747)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 6241853525) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 136355683172466) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288719529) (lf 53332555816989) (lf 3227973)) (node (lf 123708011454609) (lf 11806208974138999439392) (lf 6912794663) (lf 9663873040))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 14027415751) (lf 139104664330421)) (node (node (lf 47830836371463) (lf 14630469699) (lf 47830836371463) (lf 47830836371463)) (lf 8929043885775664726162) (lf 12617969311018801217558) (lf 3490077)) (node (lf 121508719763613) (lf 103366643826858) (lf 121510733389981) (lf 3359067)) (node (lf 1417385) (lf 1679561) (lf 15839543498) (lf 136349106503696))) (node (node (node (lf 44533509398537) (lf 11677491246) (lf 44533509398537) (lf 44533509398537)) (lf 11745444006) (lf 15101206673) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210772) (lf 123159932829786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9002857885867424759956) (lf 53332287348761) (lf 3424553)) (node (lf 10738720918) (lf 68723839311917) (lf 53332555800657) (lf 3342691)) (node (lf 100617059360903) (lf 5436416071) (lf 132507057627309) (lf 16241279000)))) (node (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 1486229663507824650) (lf 132506722107568)) (node (node (lf 5570256915) (lf 131953610063926) (lf 5570256915) (lf 5570256915)) (lf 132504104607919) (lf 133605361361107) (lf 139104597410012)) (node (node (lf 102814874558611) (lf 16242221170) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136281) (lf 121510733439131) (lf 3440955)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 1876195) (lf 3449251))) (node (node (node (lf 1006739467) (lf 11677319203) (lf 1006739467) (lf 1006739467)) (lf 7315234859) (lf 7315496973) (lf 2007157)) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (lf 63225610002451) (lf 14564368595) (lf 3547567)) (node (lf 1286173) (lf 1116998273120780468) (lf 68725987057749) (lf 3293511)) (node (lf 1008911880453062800) (lf 106115288670369) (lf 66527500754985) (lf 95667175669776))) (node (node (node (lf 42333143965709) (lf 1335398) (lf 42333143965709) (lf 42333143965709)) (lf 26941189316623) (lf 1654982) (lf 2040051)) (node (node (lf 100615985488007) (lf 16241279043) (lf 100615985488007) (lf 100615985488007)) (lf 7852171315) (lf 14564384979) (lf 3440927)) (node (lf 8117414157133615939732) (lf 102816283967642) (lf 139103322218701) (lf 3539291)) (node (lf 1876141) (lf 1876173) (lf 15168258218) (lf 1335320))) (node (node (node (lf 114910844690577) (lf 11677769774) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622097) (lf 132505178579089) (lf 16712016089)) (node (node (lf 50029859676187) (lf 131956025983066) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828646) (lf 66526426865689) (lf 3457327)) (node (lf 18144022470673) (lf 106115557187757) (lf 1585320401054597152) (lf 3244397)) (node (lf 1384489) (lf 7047094345) (lf 843823) (lf 10940022812))))) (node (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 14564270279) (lf 7584194609)) (node (node (lf 936845490254913672) (lf 136351119769646) (lf 936845490254913672) (lf 936845490254913672)) (lf 35737416572945) (lf 8855446076609772716176) (lf 1121530463204868280)) (node (node (lf 50029859659795) (lf 15369764960) (lf 50029859659795) (lf 50029859659795)) (lf 12416639143) (lf 136904298930391) (lf 3277107)) (node (lf 53328528793625) (lf 103916399599773) (lf 123709622460577) (lf 3482023))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 14698504331) (lf 1666395641519816754)) (node (node (lf 12013723795) (lf 12482797626) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 1089988771796639890) (lf 3162371)) (node (node (lf 102815008776339) (lf 16107044966) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 120960977551514) (lf 3408193)) (node (lf 123705863954589) (lf 1581121) (lf 57731273482311) (lf 3375485))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 13758980237) (lf 112434676543674628493180980)) (node (node (lf 17044108140551) (lf 15369502784) (lf 17044108140551) (lf 17044108140551)) (lf 102816485367955) (lf 16443449557) (lf 3277077)) (node (lf 85837127663781805736280076) (lf 1414163272303001642) (lf 123709890978005) (lf 3162451)) (node (lf 1368227) (lf 106115221553312) (lf 1117024664621449384) (lf 117657408552976))) (node (node (node (lf 17043571204103) (lf 16643981347) (lf 17043571204103) (lf 17043571204103)) (lf 3154436111) (lf 15101206733) (lf 1761463)) (node (node (lf 963870386419851410) (lf 14362124374) (lf 963870386419851410) (lf 963870386419851410)) (lf 12416622771) (lf 14430036119) (lf 3195173)) (node (lf 1288047087694594062) (lf 68723839311931) (lf 9298167940976811344076) (lf 3440993)) (node (lf 56628540153895) (lf 56630687883271) (lf 16175177933) (lf 548888)))) (node (node (node (node (lf 89070240874630) (lf 15369207836) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 15638077641) (lf 132507057856721)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 63228026216531) (lf 1711436585663037500)) (node (node (lf 50031738707987) (lf 136354475212896) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 1117012018962530504) (lf 3424567)) (node (lf 18143888220177) (lf 139101174472885) (lf 123709555343520) (lf 3506547))) (node (node (node (lf 1122313) (lf 10604027934) (lf 1122313) (lf 1122313)) (lf 12550791339) (lf 6241755211) (lf 16443662547)) (node (node (lf 14161436819) (lf 12483076154) (lf 14161436819) (lf 14161436819)) (lf 7084346957107568115856) (lf 5973385299) (lf 3285391)) (node (node (lf 120409073901723) (lf 133057014022256) (lf 120409073901723) (lf 120409073901723)) (lf 94300641436780481642561560) (lf 53332555817045) (lf 3522881)) (node (lf 106113677893777) (lf 1441187618913452064) (lf 57731273252903) (lf 3506557))) (node (node (node (lf 13624254603) (lf 14362001443) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 15906611405) (lf 134706483601589)) (node (node (lf 30238650327059) (lf 136352327729216) (lf 30238650327059) (lf 30238650327059)) (lf 133602945163411) (lf 9003002018649834406036) (lf 3522841)) (node (lf 121506572230797) (lf 103916399648923) (lf 139103053766869) (lf 3424599)) (node (lf 10773348927599370633250) (lf 811075) (lf 15906660523) (lf 9664512016))) (node (node (node (lf 1187857) (lf 100067235512366) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 16174948553) (lf 1693419988130267224)) (node (node (lf 31337759285257) (lf 133055269191766) (lf 31337759285257) (lf 31337759285257)) (lf 12416622741) (lf 48934106603545) (lf 3326245)) (node (lf 87971601793174) (lf 68723570860077) (lf 9298154428528259072156) (lf 3539297)) (node (lf 100617059377319) (lf 14430036103) (lf 15906480301) (lf 1875992)))) (node (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 15638012041) (lf 132506990739664)) (node (node (lf 3422740499) (lf 12214640694) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 120410953392339) (lf 139104664527037)) (node (node (lf 87421711769739) (lf 16107044965) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558553) (lf 1558296054712647706) (lf 3326265)) (node (lf 53328528777233) (lf 139100905971869) (lf 860261) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 133051511095326) (lf 110512261177481) (lf 110512261177481)) (lf 3288703019) (lf 7315529805) (lf 16309313715)) (node (node (lf 10182981059645284720658) (lf 133053390143546) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 32439284441139) (lf 5973385237) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 138554706460786) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136902151184567) (lf 68725718605909) (lf 3260741)) (node (lf 864779649745649808) (lf 106115557171377) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 909820593553113227) (lf 15033172003) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906218125) (lf 13960298694) (lf 9298276040563618513076)) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (lf 8929061900174174208146) (lf 1540279456911474710) (lf 3522845)) (node (lf 121508719730829) (lf 103366643826842) (lf 139103053766813) (lf 3391835)) (node (lf 1482921) (lf 1745097) (lf 15839543466) (lf 138548129792016))) (node (node (node (lf 82209907429036952849072136) (lf 117659421818926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 16174948497) (lf 16712114409)) (node (node (lf 84628054252200188107210760) (lf 14630559834) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 48934106505241) (lf 3457321)) (node (lf 10671571094) (lf 68723839311901) (lf 1585320401323098192) (lf 3211625)) (node (lf 819750800968704162) (lf 5973286983) (lf 9298240007367613317292) (lf 16643981336)))) (node (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 14698520779) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 133053121708086) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 133605361377491) (lf 139104597409980)) (node (node (lf 120407060603027) (lf 16643981413) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 121510733373595) (lf 3506491)) (node (lf 53330676293657) (lf 9298023808194401697948) (lf 1908965) (lf 3506553))) (node (node (node (lf 2885787659) (lf 11678277678) (lf 2885787659) (lf 2885787659)) (lf 3288702989) (lf 100344827939109294114947084) (lf 68727597867123)) (node (node (lf 116558702747794) (lf 117660629778496) (lf 116558702747794) (lf 116558702747794)) (lf 92487031301390908245950482) (lf 14832804051) (lf 3383707)) (node (lf 33537319477275) (lf 1116994424628740264) (lf 68725987057741) (lf 3342663)) (node (lf 319523) (lf 869298094524989600) (lf 108807456308923179341512744) (lf 100065222246416))) (node (node (node (lf 86321394720907) (lf 16107044899) (lf 86321394720907) (lf 86321394720907)) (lf 3288719399) (lf 1712209) (lf 2040023)) (node (node (lf 118208171532423) (lf 16643981379) (lf 118208171532423) (lf 118208171532423)) (lf 4094107701) (lf 14564384967) (lf 3473695)) (node (lf 8117414155484147122316) (lf 1548349) (lf 123709890863261) (lf 3244381)) (node (lf 1876149) (lf 1876181) (lf 1941613) (lf 11677319192))) (node (node (node (lf 792721505079361672) (lf 15369355310) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446959) (lf 132506252353737) (lf 16712016057)) (node (node (lf 50029725442067) (lf 133055537627226) (lf 50029725442067) (lf 50029725442067)) (lf 1396146674501828630) (lf 66526963769417) (lf 3211569)) (node (lf 35736342749213) (lf 106115557187741) (lf 12986944727638820388896) (lf 3309933)) (node (lf 3288670247) (lf 5436416009) (lf 201218144911406) (lf 95667980976156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa06140828b10e5 0xa043de827f0f85 0x24ee20683e08503 0x24f622e840508b1) (w 0x24fe49385fb1101 0x24fc2fc85fd1105 0x25063d986d8927f 0x25160b289438e4a)) (q (w 0x1c924a3c5010fe1 0x250c1d849498f66 0x242c28087f29297 0x4340b2494d9262) (w 0x25462358458929f 0xecc397c6bd0e5d 0x24ac4a3890892a7 0xecc35d872c928f))) (q (q (w 0x1e743cd49558dc2 0x19c44acc72912af 0x434456495b8766 0x19cc35e87a092bb) (w 0x1e743b3495f8dc6 0x15f44b1c79b12c3 0x19ba4b3c67312cb 0x43445949698b72)) (q (w 0x25043b1496b91f6 0x25be3d9879692db 0x1d8c38cc7b30e31 0x1f3a4b9c34b12e3) (w 0xeca4bac92708ca 0x1c2a4bbc67312b2 0x14043f4496f92de 0x25ee212852292f3)))) (q (q (q (w 0x116c4bec4411275 0x11ac23883e092ff 0x11c635e86e288d7 0x1fc24c0c22f04e9) (w 0x13e43f649838652 0x261e07c8358930b 0x262647e85351025 0x11724c5c11502e5)) (q (w 0x35c4a7498d87c6 0x204a4c8c18d131f 0x2940b9499386ca 0x8bc411499582ea) (w 0x6742be4997903e 0x4340b3499988ca 0x25fe4bf845c9337 0x26760c681890f95))) (q (q (w 0x5e42be84f312f1 0x72c168800e933f 0x268623a845a85a3 0x1c024d1c1ab02e9) (w 0xafc37289a58f46 0x3840bb49a7839e 0x26ae18c82fc9353 0xeb24d6c4090b95)) (q (w 0x3240b449af86ce 0xb9c16949b1830e 0x924125869e9367 0x26de38c8724936b) (w 0x5a24dcc1ad02e9 0x179430b49bb8dba 0x26fe2398616937b 0x162c2c684bd12f9))))) (q (q (q (q (w 0x1cd24bec5270a4a 0x27061e9875f0f2a 0x17942ea49c38a86 0xec44a18168938b) (w 0x1ea43d58764938f 0x272e239858e9393 0x1e9a4e6c851001d 0x1db43b549cf8d7e)) (q (w 0x15ec4e9c72d13a3 0x275e15483c693ab 0x1c3a4ecc47f0b1d 0x277618089db8d6e) (w 0x1c9a4efc96d0af5 0xec44f0c7a90f56 0x47c091800e93c7 0x279e3d9875493cb))) (q (q (w 0x1aec38f49e98ec6 0x1c6e3d5871a93d7 0x27ac3ad49ed8db6 0x211c4f288aa93d7) (w 0x215642a800e93cb 0x2794092811d0242 0x27be4f387a693cb 0x3a4f8c9d50761)) (q (w 0x212c00749f390da 0x216642c800e9097 0x1baa423c847001d 0x2dc0e786c70f0a) (w 0xf4c35a873a816f 0x11b41f049f58dde 0x163c2ae855913ef 0x15244fb49f98b16)))) (q (q (q (w 0x15742ac83e093ef 0x27f64e983b093f7 0xf8235cc6b90df9 0x27fe46386fd88ce) (w 0x19ca500c7b30e15 0x28043924a0392b2 0x1c42503c301140b 0x1b841808a098d76)) (q (w 0x16842d1869c9417 0x283e3ce874e941b 0x284e26c8a118dba 0x1e5c50ac7b30e95) (w 0x28664ed86dc942f 0xf12421c843001d 0x28761c98a1b851e 0x22fc448831911e1))) (q (q (w 0x28862a983e0943f 0x225444884f31141 0x289650a87629447 0x1b82513c7ab0f51) (w 0xc6448746bb8d76 0x1b9a370c8951186 0x1c560e787150f4a 0x1bac16086af0e0d)) (q (w 0x23a442881e08d5f 0x214639983d28dd7 0x28a62d085a30d3d 0x21b6492886d03c1) (w 0x1ad60e786b50ddd 0x1bbe1e982e10e76 0x149a515c74b09b1 0xe041ab4a2d884e)))))) (q (q (q (q (q (w 0x28c60288354945f 0x5da519c22f04d9 0xa741e04a358256 0x28e638d870c946f) (w 0x27ea51dc12902e1 0x1eac3ab4a3d88fe 0x145c520c74d147f 0x291623989329487)) (q (w 0x291e444829d1265 0x1c3e387879d1375 0x119c22c84430b19 0x292615183c49377) (w 0x284c0b44a4b8726 0x293e24788fa949b 0xd9440c4a519252 0xd944084a5386ce))) (q (q (w 0xd9445b4a559166 0xddc4444a57902a 0x25540b44a598ffe 0x247c38a832c92ab) (w 0x1c5641f800e865b 0x296e40680fd11e9 0x172a0fcc1c703f1 0x297630d8619081e)) (q (w 0x297e0f7829504e5 0x22cc41980fb1021 0x298e161835494c3 0x104c30e4a6586f6) (w 0x13cc4434a67881a 0x14ec47a4a6990ee 0x17da535c80d1222 0x121a536c5a10896)))) (q (q (q (w 0xf12537c3d707b6 0x19ec19e833f042a 0x75c19e4a7185e2 0x76c19f433d8682) (w 0x9f41d9434183aa 0x1e363ce878c94e7 0x1ecc3c44a758e3a 0x29e610a82ae94ef)) (q (w 0xeba53dc3ef0059 0x29fe3488a7d93c2 0x1e22540c7ab0e19 0xfbc22e4789939e) (w 0x15fe4b1857e939f 0x1eb2541c2ed0745 0x1ade3cd86910d6e 0x2a1606f80db001d))) (q (q (w 0x24ba543c45f08b5 0x24a2544c8ed0cc6 0xd5a545c8eb0cc6 0x1e62546c2e705da) (w 0x2a3e338868d144e 0x1fa2548c725075d 0x1e8c3534a93833e 0x73c00086e5152b)) (q (w 0x2a663208672952f 0x20e254dc5010ce5 0x1eac3c54a9d8c7e 0x2a7e13b861a8f17) (w 0x1fb2550c3290fd9 0x23aa551c90f063a 0x20ea552c92b0cbe 0xc5c3f44a9d953a))))) (q (q (q (q (w 0x197432f88ee954f 0x24d433188f09553 0x19944774aab9552 0x198c44f4aad9122) (w 0x2556caad0cce 0xfc2353c6a90d4e 0x1aa622e8459080a 0x2aaa557c003084e)) (q (w 0xc04181831d0576 0x2ace014845a9563 0xc0a55ac63f0c51 0x19d255bc3471472) (w 0x1fa255cc30112de 0x12fc2b84abb8652 0x71c0e482748ae3 0xc5c18c87f6957b))) (q (q (w 0x2b064db834a957f 0xea0fbc1c703ed 0x7de0fb8a7b0822 0x75c15483a30781) (w 0xc644394a7b83aa 0xc743ed4ac390de 0x2b1e23783e0958b 0x125c22784570bee)) (q (w 0x2b26295852709c2 0x1a4a35ec6bd0e41 0x18fc34847218bbe 0x2a6e18e8a9a9597) (w 0x164a2bfc5010afe 0x1e9a566c1cd0b3a 0x14c2ee4acf8e32 0x109422e4ad180a2)))) (q (q (q (w 0x17541258ac895a7 0x198c56684250bba 0x2b564b186749593 0x9d256bc5e50bad) (w 0x9ca56cc1e30446 0x132c2b44adb8056 0x8bc1384add8d46 0x2b7656e869e95bf)) (q (w 0x2b8631e835f0d41 0x1a72571ca3905f9 0xc743f44ae58bca 0x2ba618c882495cf) (w 0x2bae330865f1121 0x1fb2576c2bb0c55 0x19742c94aef862e 0x2bce332859295e3))) (q (q (w 0x148c510c54f1441 0x4c4250852a95eb 0x2be650282fe95ef 0xfac5104afb875e) (w 0xd1a57ec45d0a46 0x9c251ccab11472 0x9c2558c24b04a2 0x2c061248aff849a)) (q (w 0x7ea581c20d04e1 0x9c413a820d004e 0x2c1e15d8348960b 0x2c262a7849d0a45) (w 0x1a8431d82e905a5 0xcd41e04b0b8cca 0x2c3e153807e961b 0x185a588c46f08b5))))))) (q (q (q (q (q (q (w 0x132c3514b138bbe 0x1ccc3d18746962b 0x1d063d187408e8f 0x27da58bc1ad02e1) (w 0x162c2c789f78a8e 0x2c6e23985889633 0x19d258ec27704e5 0xe043504b1f8b6e)) (q (w 0x220c13e87d09643 0xc7446742818502 0x2c9635188d09647 0x5da593c02702ed) (w 0x127c2954b298a42 0x27fe23689fe9657 0x2012596c54907c1 0x13141f04b2f86e2))) (q (q (w 0x2cce1f584569663 0x172a59ac1db0565 0x2cde30b861b0432 0xf8259cc4c707c1) (w 0xe6a59dc5030a0a 0x69c2c64b3d849a 0x2d06239861a967f 0xf825a1c50b07c1)) (q (w 0x2a043ab4b45880e 0x2cb62a38b2c9503 0x18fc5a3c4f90ce5 0x2d2e11882749693) (w 0x115a37ec46d0df9 0x1f740074b4d88e6 0xf1c17683c48fbb 0x75c0ed82b1169f)))) (q (q (q (w 0x1afc3d3869296a3 0x454a87328d7f 0xba41e1473387a6 0xcfa54ac9b305a6) (w 0xf141e18b53842a 0x11fe23f83e096ab 0x2d5e2c784490b15 0x2d661ea83db0a1e)) (q (w 0x2d6e0b980a51371 0x162a4fac9f5039d 0x1a725aec58d081a 0x40c4044b5f898e) (w 0xdc1f04b6191c6 0x2a4074403783b2 0x27f64fe857896c7 0x15ae2b583db0ad9))) (q (q (w 0x115a2b6c4650af9 0x152c3504b65884a 0xbfc50283b296cf 0x21bc43988871586) (w 0x2da63508888940b 0xbfc07a80b30581 0x1e8c38586cb0e02 0x1ca437287b30f3a)) (q (w 0x19141d781cf0e4a 0x73a380c63f06ee 0x25b42bc46af8d5e 0x2db6065816496d7) (w 0x1b6a5b7c3710695 0x11ec2c64b718f56 0xcac07b4b73836a 0x198c2c940338066))))) (q (q (q (q (w 0x145c54082fe8b27 0xd2a540c48f0576 0x3ec5b68b7593da 0x2de612a869c96ef) (w 0xeba387c70f05fd 0x280c1d74b7b86ee 0x145435f87549407 0x14ac2e9835c8d7f)) (q (w 0xaa430c4b7d825e 0x94205803896ff 0x2e06512857c8817 0x2dc43ab4b8389b2) (w 0x43428c894f0eaf 0x1244245873296e3 0x9dc2db861c970b 0xca41d98675170f))) (q (q (w 0x2d0e2848b429713 0xd5223fc47908fd 0x15f25c5c2eb05e6 0x2e3e0b38b8d92da) (w 0x19d25c8c0fb02c9 0x25962dc850112ca 0x2db406584f51425 0x1ed40be87d89727)) (q (w 0x2e56299851882fb 0x1162581cb0304e9 0x27a42bc4b9780a6 0x1e3a5cdc5171733) (w 0x2e763ad86250eda 0x107435987230e85 0x17ac2ea4b9f8002 0x5ca5d1c4211743)))) (q (q (q (w 0x10a42ee4ba58236 0x2ea60c387de974f 0xbfc504ca090ea1 0x286650c82fe9757) (w 0x17944444bad82ca 0x2ec606687de975f 0x25863a789610af1 0x1c445d9c5b50605)) (q (w 0x2ed606b876b0eda 0x5a25dbc477127d 0x5925dcc4d71422 0x284c0b24b8d971a) (w 0x1ffa5ddc0d71427 0x61c0c9881f022e 0x2efe10681f8977b 0xf0a5e0c19d0fbd))) (q (q (w 0x2ebc49f4bc3872a 0x1d8c2bc8533178b 0x21c44a786d90f66 0xe2c3ff46d9903e) (w 0x2f1e29985351112 0x1d8c5da87b31455 0x14cc5e38b689457 0x28ac2bc4b698a5a)) (q (w 0x2ea440f4a2b81ae 0x2ed628087de9753 0x136239dc73b07a5 0x67c3ef4bc99762) (w 0x13e43ef4bcb90e6 0x207c0c386d8979b 0x2f462d68300979f 0x2a6c3ef4bd38ce2)))))) (q (q (q (q (q (w 0x1ea43d5879917ab 0x2f5e2ef85330d1a 0xebc5ecc9e10d25 0x1a325edc367033e) (w 0x62c5154bdd9392 0x2f861f8845c97bf 0x21bc5f1c31d0fbd 0x2f9e18e867497cb)) (q (w 0x1f7a5f0c66317c1 0x1db43a84be989ea 0x2fb629d87fe97d7 0x2f5a5f7c9710af5) (w 0x2f5e32588890c7a 0x16245f8c473127d 0x21bc5eb887b17e7 0x21e432e88870cca))) (q (q (w 0x2dea5ebc4cb098e 0x2fde3b78bf58e5e 0x2fe632e86630a21 0x15ac0b881a510e5) (w 0x33418e8bcf17b6 0x29c43887df099e 0x3c16880ab0146 0x20fc34485330852)) (q (w 0x21dc332886f0bbe 0x198c43c865d110e 0x21ec2e68bd70c76 0x15ae2f2893e8147) (w 0x2f845fc80a31789 0x1c4e39887128147 0x24fc5e2c47308b5 0x2f3433183f10146)))) (q (q (q (w 0x1974443866310ee 0x21da051cbe1084a 0xdc41a44bcf97d2 0x132c4bd8bd697b7) (w 0x5dc014845c97af 0x177440f823506a6 0x20fc15a863717be 0x21dc332886f0006)) (q (w 0x2f7e331865d14d2 0x69440f80d70db1 0x21cc3ff83c502f2 0xd54438836706e2) (w 0xd7c5ef863b0b9e 0x1dac3b687af0d26 0x11dc30985770f7a 0x2224299845908be))) (q (q (w 0x177c49f85e50bd2 0x21dc332886f1102 0x29a443c80a317ae 0x1b66331865d10f6) (w 0x14cc5b48b0b1111 0x5da585c83f0a5a 0x87401483c1069e 0x2da6154861d08b6)) (q (w 0x1a4c5ca835f130d 0x1db43d987af0eaa 0xf1a4c3c76b0ec6 0xaa430e8bdf843a) (w 0x117c0bc8bcb17c3 0x7844c385770af2 0x21e443f883f0592 0x261e331865d14d2))))) (q (q (q (q (w 0x1d543ff81031729 0x1d8c40f87b3034a 0xf0c0bc85791456 0x19d42d689aa9457) (w 0x1ea43d587990e1a 0x21cc56183670d26 0xb4c4d982e91456 0x17a4444898710e2)) (q (w 0xad4585893f0bca 0x106c2e685d10c76 0x20fc43d8a690db2 0x21bc00288810bbe) (w 0x197444388770cca 0x198c43c80a317ae 0x1ea623984588db3 0x1d624c3c6d9127e))) (q (q (w 0x19d428c879b0f3a 0x1ffc18e853b01fa 0x18740d985b70fbe 0x1362515c2a917c2) (w 0x1e5c3a886750b56 0x1c2c38887b30eda 0x35c5158ac305fe 0xa0c380470b90de)) (q (w 0x1ef40668a03140a 0x6ac3ef87ff14b2 0xa40ba8179034e 0x2da422d88731586) (w 0x7840fe870b103e 0x20fc41e83430592 0x1994437887f10fa 0x1974443866310ee)))) (q (q (q (w 0x1c064448473056a 0x5e40d98bed16e1 0x2be44d7470b8786 0x35c38588731586) (w 0x6ac157470b90de 0x116c01481751372 0x187413b870b103e 0x26cc0eb82e90b96)) (q (w 0x2224380887105a6 0x24fc2f285e908e6 0x14440887f107e 0x197444388770cca) (w 0x2f3415a866310f2 0x261c20d85cd0c76 0x221c33188770db2 0x1b660518bd70cba))) (q (q (w 0x18dc2ee83530469 0xdc41aa88708e03 0x1ebc349470b86be 0x15dc3a8c76b0eda) (w 0x148c296845908be 0x1c0431d85cf0e16 0x21ec534893f0bd2 0x15442a388890ffe)) (q (w 0x20fc29585231612 0x197433180030bbe 0x28e36c80a317ae 0x28a380c2a90781) (w 0xc0a051c6d9084a 0x13ac2c446d98e26 0xf842f3893e8e17 0x15ea051c87f0146)))))))) (q (q (q (q (q (q (q (w 0x5743ff487d93d2 0x5e41af80f9027e 0x261e06b8164827f 0x26ce227844b0b11) (w 0x191c39c87610f25 0x283c26b4a0587a6 0x1772584c7671457 0x1cd41e94b0b8836)) (q (w 0x2da65d884d68e6b 0x117c5e5c41b08b1 0x1d8c3ac85770a2a 0x1d2c3a787b30f3a) (w 0x21dc437874f96d2 0x21ea5b4ca690a66 0x12fc43c8b691636 0x22241f0849d097a))) (q (q (w 0x197449f85e50bce 0x28c24486650cc6 0x192434e40a390fe 0x20fc5428ba896d3) (w 0x2ea62108458950b 0x148a5e6c3e10dfa 0x14625ebc4230a92 0x28942bb4be1821a)) (q (w 0x1ce41e94bed89b2 0x2d5e0d68b568e73 0x2cda5fccac3075d 0x1d1c1e94bfb88d2) (w 0x21cc15687bc8e8f 0x1d6a5fec18d0316 0x4cc295475b8eda 0x25c64b8834c97ff)))) (q (q (q (w 0xbfa3aac9490ea9 0x2fe4439494981ae 0x30062398b3697f3 0x15e2601c54f0d39) (w 0x4fc3484bf797ee 0x1d643d68579172a 0xeba09fc5330ece 0x301e33a8c0592b2)) (q (w 0x192c604c5590d39 0x186415181e09817 0xd7c1e04c0d96fe 0x1634262858e981f) (w 0x21fc600893e9823 0xd5a600c65d0146 0x16dc30c4c1386fe 0xecc33a8277182b))) (q (q (w 0x305e4398ac30342 0x19d25d8cbb110dd 0x13642d58be397c6 0x1ecc3a5886f1762) (w 0x1dac3b6879f0ec6 0x21dc22f85330aee 0x24fc43f8b371102 0x300443d866314d2)) (q (w 0x28c332865d110e 0x2dfc2db8be28e97 0x305c1c9838f03c2 0x1dac3b6872d0f3e) (w 0x1a7c34e852d0aee 0x11dc3de874b1112 0x20fc49f8b3708be 0x199443780a310fe))))) (q (q (q (q (w 0x300443d8a69110e 0x21c23a5c6630cba 0x261c40f8b7d16de 0x1db4398871f0dc6) (w 0x3e40cb876b0ede 0x15dc3ff82230c6e 0x176c2ea852b0f7a 0x109423b852d0aa2)) (q (w 0x117c601888912f6 0x1d2c43c893f166e 0x21fc600887b14d2 0x1994437865d0146) (w 0x24fa371c66310ee 0x21fc37183e117f6 0x2222371c65d0146 0x192c26684cb027e))) (q (q (w 0x108421283e110f2 0x21fc4b4879b0f3a 0x2b0a3a5c41b0c7a 0x19bc33985b7181a) (w 0x21e409f879d0f36 0x13342658889084a 0x11041f0864f0c96 0x29a43a58883166e)) (q (w 0x175420d8c0110f6 0x20fc371863d0c5a 0x199444080a310fe 0x4fe331865d110e) (w 0x15f2327c5b70cdd 0x2b3c34846e388be 0x1dae5f283ae8e97 0x196216bc1cb05ad)))) (q (q (q (w 0x168c32d46598b46 0xb560e582d48cb7 0x7ea11ac1c90469 0x167c4d641fb838e) (w 0x195e2d186568f37 0x171a169c1cb05a5 0x167c2e445c78b3e 0x17de2d085f68b93)) (q (w 0xa022e5c59f0b95 0x7345784281874e 0x20fe0e68af28f67 0x8922c9c1cd0b25) (w 0x165c2df42258382 0x191e2cd86468b7f 0xb0220ec3cb0839 0x70c15f42c18386))) (q (q (w 0x178e2cc85e2857f 0x7b224ac3cd0929 0xf241f441bf837e 0xfa60e2859083db) (w 0x2c122c8cae711e1 0x72c54a4883957a 0x269e0e189a6935b 0x2e7a196c8670659)) (q (w 0xf345c24a958796 0x2b0e0c1894e957b 0x2358c6b10001 0x1aac00046b38d66) (w 0x635680008d57 0x73a356c6e5039d 0x1ba40e746e58dce 0x73e37681ce8dcf)))))) (q (q (q (q (q (w 0x82a374c6f70415 0x1cdc1e9420b8dea 0x10fe3a2843e87a7 0x1b4a2ffc7830bfd) (w 0x1e7436546d38f56 0x82e3ce820a8d97 0x1ba2360c7870d81 0x1e1c21f46e98f0e)) (q (w 0x1b363b686cc887f 0x1b0a36ac76d0da9 0x1cc436746c38e62 0x1b5e39886d68d9f) (w 0x1dc2376c7a30de1 0x1e9438146f18f4a 0x1b963d286e48deb 0x1aaa37bc7950e09))) (q (q (w 0x1e5437346ab8f2a 0x1c0e3ca87348dcf 0xf4a000c7850001 0x1d8439e43d38f0a) (w 0x1cc63b087488e0b 0x1ce2358c7610d61 0x1c8c37947358ec2 0x1bee39186fa8de7)) (q (w 0x1aca38bc7230e2d 0x71c00746b38e46 0x74e0e9800e838f 0x3a0e6c1cd001d) (w 0x72c00741c98392 0x7460e8800e8397 0x3a391c84d001d 0x21740074737903a)))) (q (q (q (w 0x1cf6432800e8e73 0x3a3a2c861001d 0x21a400747498ffa 0x3e3dd800e8ec3) (w 0x782003c00703c1 0x340f0400b8016 0x16541e783e8801b 0xfa6109879a83c3)) (q (w 0x2e4a3b6c17b16ed 0xf8c22b4771830e 0x1e1601581c68f07 0x2f6a3c3c71b0691) (w 0x2b3c34747958206 0x2c00381ca8f37 0x1e8e1b283ae8f3b 0x27d23d2c44f0c35))) (q (q (w 0xec23d5c5bb0b7a 0x1ac438447bb8e5e 0x19cc50b84d68e13 0x107e20f84588ffb) (w 0x19d23c3c7870db5 0x1c4c17f481d92ae 0x217607e8986909b 0x1ad2430c5f1166d)) (q (w 0x27bc28c486586ea 0x40c578c69310d3 0xf12579c3710a76 0xca41d74b058722) (w 0x6c42c64b6f86ce 0x19d25bbc55f08f6 0x16dc5bec3b312b2 0x2e1630d861704ee))))) (q (q (q (q (w 0x2c00680070e29 0x2e7e00281389727 0x1ffc5d8c0fd16d9 0x2f6e0bc81b30fbe) (w 0x186c3ae82770f75 0x13e45154bfb8bbe 0xe043514a2b8dba 0x303e1878c0e981b)) (q (w 0x1ffc1b3812510e1 0x1a3260ccb7b075e 0x27bc28b4c1b8bbe 0x145c52084d693df) (w 0x307624784f90196 0x21bc5f280c917a5 0x3f460e88770cce 0x2f4e0d6881f0fbe))) (q (q (w 0x21dc2478bcb0a29 0x1daa5e5cc01110a 0x21cc52c8bcb0cce 0x1c4c4f3895717a6) (w 0x1ec43d387ad0e5e 0x5e459b85df0d1a 0x1ffc262852d0b1e 0x18fc2a388790ab6)) (q (w 0x15644448c01110a 0x24fc440887f07c2 0x1ff23b5c88717e2 0xcec5c947fd819a) (w 0x145a5e5c87f0672 0x3f45b68bd38eae 0x5e40d6881f0fbe 0x14545fd86be983f)))) (q (q (q (w 0x21cc52c84590836 0x11cc6088179183e 0x14b432f8877091e 0x156c3ff85591112) (w 0xf8449f854710f2 0x3004442876b10fe 0x40c4f786908ed7 0x188c28b49ef86e2)) (q (w 0x186a610c6910f2a 0xaec5d64c238bd2 0xddc4f18690984b 0x1a824f1c63f0a76) (w 0x92c2fb4c278716 0x30ae2ea85dd1853 0x2f6c515c0cb1455 0x1f7c0d6881f091e))) (q (q (w 0x30b606684d697b7 0x19ca3fec31d0ff9 0x60c5dc46b78d6e 0x2c6a617c4f90196) (w 0x11cc6084c318ed6 0x30ce49f887f07c2 0x1dfa61ac0cb09ad 0x90c61bc5e30e6a)) (q (w 0x1b943bb85be9873 0x30f62d886249877 0x29dc4408c3f89a6 0x18fc3398797142a) (w 0xca45c28baf0652 0x1f7c2478bdb10e6 0x13ac281858710ee 0x24fc61981791862))))))) (q (q (q (q (q (q (w 0x2214443887f07c2 0x109429348819802 0x2b4a5edc0f9175f 0x148422c4c3187c6) (w 0xbfc31186729867 0x2fce3b58bf29883 0x25ea621c18316d9 0x21e45f98c45897a)) (q (w 0x1dac43f83e11102 0x220610c8bde8ed7 0x27ba623c4311529 0xd7c1e149ef8a76) (w 0x19cc301830f0d1e 0x31263cb87a70cde 0x312e151837d0789 0xf843b5850917e5))) (q (q (w 0x3e4293476b90fe 0x3136328869c97e7 0x3082615c4251855 0x145a610c53b0206) (w 0x1a8a627c0fd0a76 0xbcc32c4c5185e6 0x19c4076866e98a7 0x315e3c6875898ab)) (q (w 0x314e34e8c530d45 0x27f25c9c87f1725 0x1d1c24a4c598332 0x14b45e386a28e8f) (w 0x158c2b283e0978f 0x317620d851498b7 0x2d7a62fc24d0d45 0x31866298b5f898a)))) (q (q (q (w 0x2c4a3bec77d0bc5 0x318e337868d0b6e 0xe54632c2ad0789 0x64c43987bd0ffe) (w 0x319e0bc819f033a 0x31a620484050c2d 0x103e30d840f0c31 0x191a633cc670fbd)) (q (w 0x191e337867505c6 0x21fc1f0849d027d 0x31b60d783c498d7 0x31be2f384230ba9) (w 0x31c60d782ad078d 0x15e2639c5e518d1 0x31de3488c759392 0x31e61d789d30af1))) (q (q (w 0x15e263dc38106b1 0x4941ab4c7d9612 0x31661b28c5898ff 0xd64640c2e905a9) (w 0x592642c35d1907 0x104c4de4c8793be 0x104c30b4c89881a 0x323609083589917)) (q (w 0x323e29380ad094d 0xf6c2a4842317ae 0x324e23f858c9923 0x162a64ac5cf0c75) (w 0x318a64bcc930a06 0x1892631ca2712ae 0x32244ec4c9983c2 0x32762f28b849937))))) (q (q (q (q (w 0x15462aa855107c1 0x17542ee844f1851 0x30a637c82248aab 0x5cc40f4c9f8dce) (w 0x1d442bd4ca182f2 0x32962a083711947 0x1752653c5f10d39 0x17041f04ca98bce)) (q (w 0x17bc02882349957 0x24ea2f7c5d50bba 0x185a49dc4c50892 0x3ec1a54cad8bce) (w 0x323e6478522995f 0xec2658c367075d 0x108c5d04cb386ce 0x17b41c486a29743))) (q (q (w 0xd6405582d4996b 0x32c5c14cb786aa 0xbcc32d4cb9830e 0x17b41cc86a28cb7) (w 0x32f612382ae9977 0x32fe1eb83db0ed5 0x26f2660c41b0a35 0xe645c94cc388fe)) (q (w 0xd9c4fe4cc5872e 0x14d465d87fe998f 0x27a428c4cc98a5a 0x33361b186ac9997) (w 0x15da656c47f1959 0x117c30d4ccf8eca 0x187e152861e99a3 0xf82669c0c902c9)))) (q (q (q (w 0x14b45f94cd58892 0x1a3422f8b1297e7 0x14cc3b187a70aee 0x335e2f9869e9627) (w 0x1e0a66cc37d0781 0x32a449f47838836 0x308266dc421159a 0x68c0b94c2186e2)) (q (w 0x134c3c1851499bb 0x323a3c1ca1513ce 0x337e615855507b6 0x32845de8a8502e9) (w 0x2a160bc8187103e 0x64c40f8ba50ffd 0x2ef63ef8179030e 0x21dc275848f0e9d))) (q (q (w 0x24ec62283e08e9f 0x10362128459081a 0x1d3c43c893f18de 0x198432f87b310de) (w 0x1d3e442887b10fe 0x7b2650c93b0d39 0x1acc54a873f07a2 0x145c00e8049012a)) (q (w 0x7626b84d30a2a 0x8d2024ca850fbd 0x7fc4fa40958496 0xf46025834c83ff) (w 0xa3614686e50dfd 0x2144372c7410839 0x1d0656685d48dff 0x25ea4fac5ed0d3d)))))) (q (q (q (q (q (w 0x30b2542c4cb0982 0x31341f04c2d89ea 0x109466f4c4d9442 0x338661687de99bf) (w 0x106c28a8759141e 0x123c330886f08b2 0x3382671c65f10ee 0x2f042bd8763142a)) (q (w 0x197c43b866110de 0x117c49f84770f7a 0x197c43b848f19c6 0x338621284589783) (w 0x2964671c5510a4d 0x1dbc39783af1832 0x2f2c43981a10af6 0x22245428687061e))) (q (q (w 0x179430787bd07c2 0x112c49f847708de 0x17741258ce108be 0x21fc3d984250baa) (w 0x22143a78bc110f2 0x17ac629474f90f6 0x123c00e4bc187c2 0x193e3278b12803b)) (q (w 0x2c4e3b28c630ecd 0x193a5e5c42908b1 0x29dc61f464f8f2e 0x123c31f864f142a) (w 0x29dc3788c989833 0x18fc60c864f0bfe 0x1d022ffc48f0c02 0x1314622464f8836)))) (q (q (q (w 0x19d430583b29833 0x30fe2108ca88c17 0x10944bd8c330a4d 0x12244c684d29867) (w 0x15e2622c42512f6 0x2f8c443496392c6 0x2c4a5f1c66710de 0x16dc4de88890c7e)) (q (w 0x221c3b3895717c6 0x2c4c02485789627 0xe0411a404990f6 0x305c34f89b50852) (w 0x22242f285d70baa 0x2222589c63d0c7e 0x2c4c5ea4be39836 0x1dbc3b3872f12ae))) (q (q (w 0x117c23b85770f7a 0x24fc333886f0092 0x21ec442874f110e 0x1ad2024c87f0b26) (w 0x122142c2850512 0x1d3c443887b176a 0xa2606b81688093 0x185a3dec48f0f05)) (q (w 0x117c2db89bd17c6 0x1e5c3d385770cde 0x10943a04b138ec6 0x1a3443c85df0e83) (w 0x22143b28a270bfe 0x28845428ae48bff 0x742d28624976b 0xf845da8879091e))))) (q (q (q (q (w 0x22244de846908de 0x255c33785b70bfe 0x20f443a887f0ece 0x2c4c53b89e7142a) (w 0x2ef443c45ff910a 0x15dc22f87bd107b 0x221458985ff0af2 0x123c32785148bff)) (q (w 0x11bc22c464f93ce 0x193c43c84251442 0x1794442887f0ec6 0x193c63385788c9f) (w 0x18f431f888915ca 0x2214443893f0bfe 0x1d3c0248a6910ee 0x6bc1e1404990f6))) (q (q (w 0x193e19b83c28bff 0x21e23a7c4431661 0x10844a847bd8a2a 0x2b1e2348ac692a3) (w 0xf82589c46f1665 0x2cc62f28c8916be 0x5ca4a9c9530edd 0x2ef622e8b3380a6)) (q (w 0x1ef25eac1a50789 0x30fc2ea8c6b0836 0x4fc05184890c6a 0x28fc22f8cce8f7b) (w 0x21fc05187bd166e 0x24fc32e866314d2 0x12449f8b110147 0xf8c5e447bd90f6)))) (q (q (q (w 0x15e43b18a150f7a 0x21dc32e8a6910de 0x21ec02486650cc6 0x2ff44ca881e8f7b) (w 0xfb4214861d0e2a 0x5e422d84590812 0x24fc051846f0f7a 0x2fe2024c87b0092)) (q (w 0x72051c35f0702 0x15e43b18a1513ce 0x1c5639a8792803b 0x2a1a3c9c4f30af9) (w 0x17bc61547bd87c6 0x10942938125159a 0x21e42a087ff0a5a 0x21ec02488890a66))) (q (q (w 0x1d8c50a8c448bdf 0x30cc22f887b0afa 0x8d2534c0490a5a 0x2b342ea85dd0bd2) (w 0x109429381250246 0x21e42a087ff0a5a 0x17bc43d80490a66 0xaec57d45ef9112)) (q (w 0x198c2f74afb86ce 0x29a653488768bdf 0x222429988790bde 0x21dc5f4804910f6) (w 0x8d22f7c87b0bde 0x2f262ea85d70852 0x2f1e2f28cc9178e 0x21ec43c8acd127e))))))))) (q (q (q (q (q (q (q (q (w 0x1e3a5f1c0490bde 0x17c46294be997d6 0x15ac2ea4bf987b6 0x2b342f78be3084a) (w 0x2f8e22583e08ad7 0x4fc2e2846f1379 0x2b943518633198a 0x1ffc2968bc70bca)) (q (w 0x17bc2b5893f0a6a 0x4fe43d804910f2 0x124296849f12f5 0x29a42b5c13f0ad6) (w 0xfb422d413f827e 0x15ac5e7813e8bdf 0x14cc41e413f90f6 0x21ec024813f1112))) (q (q (w 0x15ae24784d68093 0x122319c48f09a5 0x21ec49f813f18ce 0x4fe203845a8093) (w 0x1daa41ec63f1405 0x116422d84070842 0x21fc0248cbf0dfa 0x32c2478bb890f7)) (q (w 0x1bf443d858894d3 0x21ee43f8049197e 0x163a5dcc0d902e1 0x21fc65f86fd027e) (w 0x12443d855f0ed6 0x145452084da978f 0x1744168835a979f 0x221449f86170852)))) (q (q (q (w 0x2dc44388bcf091e 0x10241f688770196 0x116c20d83e307d6 0x21fc65f86fd08b2) (w 0x207c3ef80490ed6 0x5e40a58155034e 0x157c2a68879178e 0x1dae024887b0a5a)) (q (w 0x1bf42838b37127d 0x21ee43f8049197e 0x16342b7844308b1 0x21fc0248cbf0dfa) (w 0x179c43d4bc78ed6 0x1242828b3b127e 0x2ea45a1487b90fe 0x1a4431f888717fb))) (q (q (w 0x1e0c43987a714b2 0x21ec43b848f183e 0x12465f86fd09d6 0x222443c853b10fe) (w 0x1e0e5e3876b0ffe 0x1dac2b7862119b5 0x32fc37e87830b12 0xd2a3c1c04910fe)) (q (w 0x1bf4670487b93d6 0x1e0c444c87f197e 0x4fc2c447838092 0x21fc65f86fd0ade) (w 0x221460083d50ed6 0x12444480490f06 0x141c2a48c8e8ed7 0x32fc5e647839686))))) (q (q (q (q (w 0x124285804910fe 0x32fc4fd8bc09113 0x2224024876b10fe 0x22263b5893f1912) (w 0x330c52cc40908b5 0x1bf4444858913f6 0x12443f876b197e 0x2b464a4889927e)) (q (w 0xd5c34f8233026e 0x28c15a863d06aa 0x255c39282ff0ce2 0x35c36e894113b6) (w 0x1ffc43c881f10ba 0xf5459840a390de 0x35c5b888708fff 0x21bc43c881f0146))) (q (q (w 0x21cc27c8c9c8147 0x2f9405181ad0fbe 0x14b42c781790cca 0x21dc2db85890ac2) (w 0x221c37e87ff0cc6 0x10245a6841b0b82 0x300443f8cbf1986 0x1dac0248889127e)) (q (w 0x28c2a58c328147 0x21fc65f86fd0ed6 0x142c4fd40498092 0x1c3a051c58f0b1a) (w 0x1934350476b8192 0x21c6326869e8fff 0x21fe1f0844f0c2d 0x2d0a444c0cd1501)))) (q (q (q (w 0x152c58d4a8188ce 0x2f1e34086169783 0x31da5f2c54118ed 0x1a32600c541032e) (w 0x111c0304c1798ea 0x307e08185169837 0x1f82619c4f50fc1 0x14cc6634c45833e)) (q (w 0x319e11885da98c7 0x254e19489530af9 0x2da635c22d06b1 0x3c425b82e10126) (w 0x51428b8205047e 0x279c1d783b1028e 0x1dbc3b1872f0dae 0x12dc377409386ca))) (q (q (w 0x514102823f0872 0x45442140b7828e 0x8fe0cd87e081e3 0x27f2170c54117ed) (w 0x1f8225bc3770a82 0x2282377c8a109f2 0x8bc1ae4bf78652 0x14cc4ea8cb2992b)) (q (w 0x32660c987e093ab 0x1a4a64ec1910fc1 0x88c1384ca986e2 0x3c608b80f0997f) (w 0xd725eccbd91965 0x13d44484cc58466 0x31e2663c0db0fc2 0x1aca63cc5010652)))))) (q (q (q (q (q (w 0xeba664c1050212 0x1a42667c32106e6 0xb8e1b983af05c6 0x336e1b38ac11965) (w 0x33962af855b07c1 0x14d462c4ce78b12 0xd8418f83ae99d3 0x9e413d81ce99d7)) (q (w 0xd64174835c84f7 0x33be309845a99db 0x2264006800b1085 0x33ce31f862499e3) (w 0x227467ac5f91135 0xf5c44c897e99ef 0x14d45cd497f880e 0x33c60038cf099f3))) (q (q (w 0xd2a67dc1870fc1 0xe2c3514cfd81f2 0x3406299801c99ff 0x9c2681c0cb0fc1) (w 0x8bc1ac4d05853e 0x2e5444580f91a0f 0xd7c35288a313aa 0x1d8c39789e70762)) (q (w 0x22340d0857d0ede 0x117c13b829d0c26 0x19f410985ca9a13 0x9cc13885d10c32) (w 0x13ac22e841b1a12 0x1efc23988951276 0x306444984c708ee 0x25fc22d846907c2)))) (q (q (q (w 0x17f444d4d099132 0x33dc684886f1a17 0x343656685dc9a13 0x21ba687c61304e1) (w 0xa4c1384d118bf6 0x37c06d88429a27 0x2c0c0fd82749a2b 0x1a8268cc2311a2f)) (q (w 0x14cc2bb4d1b85d2 0x19cc194888c8aef 0x22843f0863f1892 0x11cc2c38a81113a) (w 0x226422f8577112a 0x31263cb876309d6 0x22843f08b6f1119 0x14240d9817916df))) (q (q (w 0x1efa68ec4c50b1a 0x1bfc410846319ba 0x3e40868111085a 0x14cc2bb85170a2a) (w 0x12b46248d1d112a 0x1cbc2478897111e 0x30844008a150ec6 0x28fc51387530d7a)) (q (w 0xf8c27586330e9a 0x1ecc59b44639a12 0x227461f84690bce 0x312644c889b0bf2) (w 0x3476319848f1485 0x9d2624c97f1891 0x11454a4d1f8ba2 0x348626f8d08952b))))) (q (q (q (q (w 0x8bc45184631115 0x227443782751662 0xfc42fc85fd0056 0x30644498d091136) (w 0x22644bf8c4907c2 0x118e6908891113e 0x347a60cc99f1129 0x116459b83f10056)) (q (w 0x34245a18b3b08e6 0x17f443785f9113a 0x22644bf8c491136 0x348432e85109893) (w 0x118e4bf84631892 0x144629380ad0a45 0x2d0a4bfc0cb1499 0x9ca526c509195a))) (q (q (w 0x5e41e24c49853e 0x34260d38172995b 0x27a428a4d1f8232 0x290426949e98af2) (w 0xb241aa4d218a36 0x131e263850e9a47 0x349609581271085 0x1fa323c7150c8d)) (q (w 0x33c238ac3c5029a 0x11d42c64cf19132 0x34a60788cdc9a4f 0x33ee6948cfb1041) (w 0x33ee67d8c991001 0x2272582c2a11609 0x34a614d8d119a22 0x8422d871508ee)))) (q (q (q (w 0x200466e81750052 0x1f840c381931042 0x5e4622888d19f6 0x11d4231858e8e2b) (w 0x1c560bc8715112a 0x116422d84431689 0x31161c683c2968b 0x20404282170815)) (q (w 0x13d457588a08817 0xe346784cfb8a02 0x16e45be4d2b8722 0x139c0744d2d84fe) (w 0x84c0fd4d2f8052 0x34ce0d483c69a63 0x34d61be837b19e1 0x34de1ac80ab06a9))) (q (q (w 0x3a269cc24d0c35 0x94c0304d3b8012 0x59a69ec15b02ba 0x130432c4d3f81fa) (w 0xfbc22d4d418c5e 0x351623784569a87 0x29726a3c2eb05a9 0x1fb26a4c1d50526)) (q (w 0x2b041d84d4b8192 0x353e17483a49a9b 0x2162503ca070765 0x29c0e54d5181be) (w 0x149c25f8cd49aa7 0xa740de4cd58a56 0x28ee06d8a3a9aab 0x355e0e481c704e9))))))) (q (q (q (q (q (q (w 0x1f22503c317140d 0x1faa6acc8fd08ee 0x6541d84d5b833e 0x2b8c1a44d5d86ca) (w 0x177404a85d495c7 0x357e06d8170812b 0x35863f480db0fb9 0x33526b1c5571011)) (q (w 0x101622e8459080a 0x17726b2c12d02e5 0x113c2b44d67884a 0x18a26b4c6a10d3e) (w 0x1c641a44a7594ea 0x35b615d86289ad7 0x106c6b7c5df0bb5 0x35ce22484869ae3))) (q (q (w 0x1a7a6bac2bb05f9 0x165454b4d7785d6 0xa8c66c4d79879e 0x196e34c865a99b3) (w 0x5da6bdc63f0d19 0x27326bec1290152 0x34ea6bfc0dd01b2 0x88c6b74d3b8006)) (q (w 0x129c25f85269adf 0x12fc2534bff97fe 0x360e0f489089b03 0x2c42251c4a31399) (w 0x11bc1f84d8587da 0x18fc28086b69b0f 0x163c2ad86fc8d6f 0x362e3a7858c9b13)))) (q (q (q (w 0xfc26c6ca810145 0x101c1f84d8f8812 0x364e08b81729b23 0x16602c805b152d) (w 0x16e07f80b30289 0x1772059c5c10c2d 0x225207fc5d7088a 0x35c26b44459b06)) (q (w 0x36561bb880c9b07 0x230c412818b0f85 0x20d407d88129b2f 0x15042bc4d99916a) (w 0x36762f485d69b37 0x15ba6cfc0d70e1d 0x36862c4858f0296 0x1cf26d1c4f50fb5))) (q (q (w 0x369648e800b000e 0x369e14a828f000d 0x36a614a828f0f39 0x22c40058007108d) (w 0x36b6097835c9b57 0x1c0e481c704d9 0x123c5cd4daf8016 0x36ae0068daa9b63)) (q (w 0x14b429d86a31145 0x36be0068dae9b67 0x12a628e84bf0951 0x20c4003800b0e6d) (w 0x19626dac831001a 0x1a8c6dbc69f0996 0x2c006884a9b73 0x27ba6ddc8c7000e))))) (q (q (q (q (w 0x19ca4f7c48f0c7e 0x2bc2954dbd92c6 0x175c12a83549b7f 0x3706115883f060a) (w 0x9b26e1c2ed06a9 0x32d26e2c215041e 0x36de1c485ed1b6e 0x12926e3c389196d)) (q (w 0x2c5432c4dc9897e 0x2c5611482748cb3 0x175a6e5c5f31a91 0x373e1148dcd8bda) (w 0x37461138b0106b1 0x195a6e1c2e71b85 0x14d440c46598cb2 0x49c42c4dd38a66))) (q (q (w 0x16226eac8ad0256 0x14043ec4dd78a5a 0x14043f54dd9902e 0x11fc30e4ddb9202) (w 0x259623289649bbb 0x14d44014ddf833a 0x14d44004de1915a 0x37962f286189bc7)) (q (w 0x357a6f3c1151abd 0x37c0bb4d5f824e 0x15fe31f857e9bd3 0x6f26f5c5331735) (w 0xb541ab4ded82be 0x15044814def951a 0x23fa6e9cdd31016 0x192434f4df18c7e)))) (q (q (q (w 0x25864b0856a9be7 0xf0a6fac18f0f7d 0x8bc6e14df786f6 0x57422880609bf3) (w 0x8bc2ee4dfb82b2 0x37fe01389809bfb 0xf5c2b74e0182ea 0x374c5354e0387aa)) (q (w 0x38167018b5c94d7 0xf0a703c33b078d 0x37226fcc37b1bf2 0x147631d86630a3a) (w 0x382623d848107c1 0x36d2705c02704e5 0x15a2706c2990526 0x316c22489fb1442))) (q (q (w 0x17f440f4e0f8996 0x384e1148d9c9c23 0xb3c162800d159a 0x10ac0918526859f) (w 0x385e28087da9c2b 0x36d270cc2150c31 0xf0270dc2a50556 0x31445724e1d8702)) (q (w 0x383c3514c518bca 0xe1434f4e0f8d3e 0x38862f28e1f8ca6 0x384234ac6950c2d) (w 0x67c3ed4e119c1a 0x38962e18de49c47 0x3892713c47f0b11 0x38466da88331c22)))))) (q (q (q (q (q (w 0x383411a4e299c42 0x175c2ea8de500aa 0x75c41887b30bca 0x379211ace290b86) (w 0x1a7a715c687042a 0x1a1c1768e2d8bca 0xd7c7164e2f8ca6 0x307c3ae86bd0692)) (q (w 0x20ac3fd848f0206 0x20c42968a2118b6 0x20dc15d8ae5106e 0x197c32e88211052) (w 0x194c71785c10cc2 0x38a441182351b6a 0x20c44fd8ae4846b 0x38c63408ae49c5f))) (q (q (w 0x209415681b90785 0x13ac30d827718b2 0x33a2719c7fb105a 0x38cc1c78825153e) (w 0x20ac3fd83e10be2 0x288462d893b098a 0x38bc4168e310a5a 0x170434086851b6a)) (q (w 0x38a441188310b86 0x26f2342c23509d6 0x1a1411a88311276 0x38443298ae4846b) (w 0x11dc0dc4235846a 0x2a7e24183e08d0b 0x186c342c4730d09 0x3846299882a99d3)))) (q (q (q (w 0x38a63fd81930fb5 0x1ff20afc35f02bd 0x14b435147fd89f2 0x38c623a84589c5f) (w 0xe7e1cf81db0741 0xe8662d83990d49 0x2f3a719c1ad0b1d 0x13e43f14bcf891e)) (q (w 0x95452e4e359172 0x7d40164e3783ba 0x13cc4c24e3981ba 0x1fdc27a890e930b) (w 0x25e44724e3b930a 0xa5419a83c692f3 0x38ec4bc88f09c7b 0x1fd427a890c9c7f))) (q (q (w 0xa3c1c983c09c83 0xe441c68db49c87 0xcec19c8db49c8b 0x392606687da9c8f) (w 0x123c2b58be90c55 0x864109827297d3 0x393606d8d569c97 0x5da727c17b19a5)) (q (w 0x1bec3a14e5181b2 0x1ee40d0882c8e87 0xa9c678499d933a 0x60c3f04e538542) (w 0x163428186fc9cab 0x395e59d858e8a07 0xf82681cd031121 0x39544104e598caa))))) (q (q (q (q (w 0xd940cc89f09cab 0x1ece2ce87b29cb7 0x164a41fc59d107d 0x132c32d45938b3a) (w 0x12a605684a88cb7 0x35fa60dc04f1835 0x26746cb4d7f81c2 0x397601581fa9b2f)) (q (w 0x300a4bcc98512f1 0x36466349858c96 0x1e76006879c9807 0x372a059c46f0165) (w 0x8a46894cc783ba 0x2ec60bd8bb09a27 0x37026bcc1c51af1 0x76c6db4dc183ba))) (q (q (w 0x1d1e1e687469b6f 0x32e26e5c65f166d 0xf2c37f4cb989ea 0x2d162628b448dff) (w 0xe8225bc199096d 0x165c3d543a183ba 0x1e0e28487828f57 0x39e073800501d5)) (q (w 0x3522075c93b1689 0x67c63c4d4983ba 0x24e081809298f3 0x36aa72fc6371599) (w 0x1409a4dab9162 0x3243f14e618006 0x38c2732c88b1cc7 0xddc53f4e67884a)))) (q (q (q (w 0x39ae29d8aca9cd3 0x37ea736c02702e9 0x241c680bb022a 0x14d40818db08177) (w 0x2e7e0018b9e9b63 0xf026fdc4250809 0xac6984e6f8682 0xcc41c783c09ce3)) (q (w 0x39d60f182729ce7 0x361e22c8d8708b9 0x39de33280ab05ad 0x39e62cf85a10c31) (w 0x297273dc1d703f1 0x4545dc4e7d83de 0xf8c20d8d209cff 0x64c4024e8188b2))) (q (q (w 0x3a1602882709d07 0x1ee2743c0c10619 0x3002744c82d036a 0x6945e14e8b8c7e) (w 0xede1db869e9787 0x2af2746c1a51889 0x3746ab43e587ca 0x3a3e0ba8abd81b2)) (q (w 0xf0a748c19d0fb5 0xdc45654e939c8a 0x3a3e1188e8e9d2b 0x17de2eb80ff0bed) (w 0x2c74bc00d1aad 0x3a6614782951b4e 0x369c005800d0e71 0xc3274dc295051e)))))))) (q (q (q (q (q (q (q (w 0x3a6a74ec1f501ba 0x3a7e48a88c90662 0x1c005800d0ec1 0x10a43544ea19242) (w 0x2392752c0031d47 0x2434753c8f50ad6 0x23bc31f88f29d53 0x3ab662888d09d57)) (q (w 0x19d2757c6130ba9 0x29409b496392c6 0x3ace1af8a369d63 0x18a20bc4170071) (w 0xdec6d7445388a6 0x2941ab4eb586fa 0x2940fc830c9d6f 0x17946064eb9800a))) (q (q (w 0x2c361548b0c981b 0x1f6a75dc48f0c49 0x196466b4ebd89f2 0x157c59d4cd78be6) (w 0x307629d8c1c9d7f 0x2492072c02901c9 0x3b06490891d0c7e 0x1d844f9863f1b49)) (q (w 0x3b04003800b001a 0x2c00681cc9d83 0x1e72761c59d000e 0x18fc4974ec58586) (w 0x14ec4804ec79266 0x14ec47f4ec9902e 0x2b6c22e4ecb902a 0x3b3631f88a095b7)))) (q (q (q (w 0xa541e04ecf913e 0x14c09b4ed18676 0x2242769cd3706b2 0x161c22c46ef8dde) (w 0x3b562dc86708b0f 0x36fe0988dbf06ad 0xd5276bc02b08b5 0x8ac6db82cd859a)) (q (w 0x13e42b54db786fa 0x3b6e23289669db3 0x9b276ec51f1da5 0xb2c1aa4edf9c1a) (w 0x17dc12885d69dc3 0x1e263c48aca9dc7 0x27262bc89c91595 0x38a2772c4730c39))) (q (q (w 0x17e44194ee786fe 0x3b7a775c8351dd3 0x20cc2fe881f045e 0x117c6514edf8426) (w 0x3b7c30c861d0bbe 0xd7c7738eeb0552 0x15041be837b1b6a 0x1fec1c0883b105a)) (q (w 0x160c3434edf86fe 0x33455c465b8cb6 0xbfa55cc31d09f2 0x37147614ee78576) (w 0xe141ab4eed9b86 0x134406f8d609ddf 0x36406e87dc9ac3 0x2c00687dc9de3))))) (q (q (q (q (w 0x3bce3f780070fde 0xd325bccb790d41 0x148c07c848914ea 0x1c0e44a758a4e) (w 0x3ec4054ef5801a 0x3be60e48ad69def 0x3bee006800b000e 0x168c3298efd9d86)) (q (w 0xf0415187011c5a 0xe4c7618ef88e03 0x16042864ef9871e 0x168450686870c2e) (w 0xf642d183df0b3e 0xe3c32f80070a1b 0x2a77fc7010726 0xe3c32f8ef90a1a))) (q (q (w 0x3be677f87010726 0x197c77c850d0019 0x1436380838f0726 0x143628682a91c49) (w 0x1862380c10d1ded 0x19fc33d85e5076e 0xe041aa43b78a1a 0x19ee2fe87388a1b)) (q (w 0x36ba33fc3810d3d 0x3243f44e259cf2 0x17f44754ef781ae 0x3bfe2fe87f09df3) (w 0x24a2780c5fd11f5 0x17f44954f038bfa 0x3400388589e0b 0x64c3da4f078016)))) (q (q (q (w 0x1340304f09832e 0x334a785c16102ba 0x4343fd4cd3821a 0x3f44014f0d8206) (w 0x208c06588a89e1f 0x3bdc6814f118fc6 0x3c4e06487f09a07 0x61c3e54f1583d2)) (q (w 0x2c0074f178306 0x3c1e4838f069e33 0x3478dc0070e71 0xf0a78ec9150016) (w 0xc743f84f1f871e 0x36960068da49e43 0x3c8e45081e91255 0x393a792c4770c39))) (q (q (w 0x35c180495f92be 0x3ca607d8e4e9e4f 0x3732795c1a90789 0x250c4c34dcd8456) (w 0x3cbe0c287ec9e5b 0x3cc618b8185075d 0x2552799cf2f1185 0x35b279ac27d00d2)) (q (w 0x6144194d6d891e 0xa6c1e24f378fe2 0x3cee15083c49e73 0x146279ec6fd0bdd) (w 0x340c612487b90f6 0x38fc4a94f3f9122 0x254e3f488e511e2 0x1cbc62d8cb311e5)))))) (q (q (q (q (q (w 0x15ec72d876f1012 0x9ca7a0c8e90a5a 0x1a40b34f4383e2 0x6b40b94f45821a) (w 0x1dfe3bf85e29e8f 0x5ca432c37310c9 0x3d2e4148f498232 0x3d3629f853d0e75)) (q (w 0xd5a7a7c42b0bb9 0x340c4144f51858e 0x3d5629188e29ea7 0x2f827abc11d1399) (w 0x6143f44f598836 0x3d76111834c9eb7 0x6fa7afca9311c9 0x6c35686ed8dda))) (q (q (w 0x3d8611882708037 0x1fa27b1c4250a21 0x7d41394f6598f2 0x3da621384589ecf) (w 0x3dae08c81a502e5 0x10b41fd8241186d 0x15ec2bc8693095e 0x1d6c4e887a70a2e)) (q (w 0xd2c43d871f0e32 0xd9c299810d19b6 0x3cc43f44f6d831a 0x3dc638c8f6f8e4a) (w 0x234c7b68dfb11c5 0x22fc11188e911ce 0x3dce08486a69edb 0x2a2a7bac5f911d5)))) (q (q (q (w 0x3de63108f778bf2 0x197438c8a1f1521 0x3de47b680f90696 0x88c45f8367031a) (w 0x3db61b38f709523 0x434471854d17b5 0x88c1b38f6d0696 0x3de621287a897b7)) (q (w 0x20a445f8bdb1121 0x22a44148a9111ca 0xd1a1cfc689073e 0x22fc1b38f719ee2) (w 0xaec7b84f7b9122 0xd9c448839f11de 0x88c41488a9117e 0x3dc62fc88ec873f))) (q (q (w 0x34c180801902d1 0x280438c834b1992 0x13fc3928f4d1282 0x287c50183af14fe) (w 0x213c47388d311e2 0x22fc0c683671122 0x1df6373877c9993 0x3dee47782bb1ef5)) (q (w 0x2f6c7b68caf1011 0x238c2a68b1a97b7 0x2e444a784eb1012 0x2c44a086cb01ea) (w 0x3cc417a87250e52 0x1fa419e8d03030a 0xd9c50f88bf1122 0x174422c40b1917e))))) (q (q (q (q (w 0x11cc657c61b067b 0x23b405886eb0532 0x2a4447282290bf2 0x19743108a8b1052) (w 0xd9c5ed88908163 0x18f466488e5117e 0x20a432e80b10446 0x88c41488911ef6)) (q (w 0xa6414986ea8163 0x22a41cf80b09523 0x238c0868b948163 0x116a1cfc41b084a) (w 0x332659b8bdb98d2 0x3dee2f384210bb5 0x1a4c29685331ea9 0x17742ed86350bbe))) (q (q (w 0x1c9c4f38a27073e 0xd9c0c683af0e4a 0xfcc2e68b36873f 0x14dc24487470c76) (w 0x2f8428d82b90a72 0x188438c89e70692 0x18d6086841b0cba 0x2ce27aac3671edd)) (q (w 0x14dc3a38b1b07e6 0x146c15c852d0a72 0x279c31a834917c2 0x238c0868f550e32) (w 0x11cc3d4841b084a 0x23b47bd839f11ca 0xd9c47488e70bf2 0x197450f86211516)))) (q (q (q (w 0xe7e41488bf1122 0x238c0868f6d0691 0xd9c56685dd084a 0x224445f88ef0576) (w 0x3d5623a858e8c6b 0xe7e1cf86351051 0x163c2c5855b1c11 0x13ac2968b1a8c6b)) (q (w 0x1a24755883d14fe 0x2c41cf4f6d91de 0x177c66440b19152 0x14cc2bd869308be) (w 0x3e46848b60873f 0x3dee5818e5c9edf 0xd2c1118f7d84ea 0x2394239845b1ede))) (q (q (w 0x23b447488e3073e 0x25ea1cfc8eb0bf2 0x239424e82771e82 0x117c2398ac715b6) (w 0x10946708d87127a 0x1c6451389d1073e 0xebc39287270e5a 0x17e4476836711d2)) (q (w 0x3d7a1cfc65d11d6 0x2944e68ab308e6 0xe7c0bc817502e6 0x23ac2fc88ed1d4a) (w 0xe7c32e8a1e873f 0x3e40bb439f917e 0xd247afc0c11e83 0xaec50087191dce))))))) (q (q (q (q (q (q (w 0x382c05281c69eff 0x9dc0ba817304e6 0x1c941d789af02f2 0x3a9455383671efe) (w 0x22fc1cf889111de 0xe7e0cd87e8838f 0x1fa27c0c0511399 0x3e164048f838322)) (q (w 0x2c40e3c1c71151 0x9c47058f808163 0x3dfc3924f81814a 0x340c4a74f87875e) (w 0x3e2e38f86bb1f13 0x43413882230696 0x1aa27c6c29d1152 0x3e3e471842515b6))) (q (q (w 0x17e4476829d1f1a 0x17727c6c6211516 0x3e340584f918462 0x2dac5614f8d9052) (w 0x340c71f8f8f0a66 0x6bc47287c70fd2 0x23b414e83c50366 0x188432e8a8b0bf2)) (q (w 0xd7c1b888091f1f 0x20a405888a91f1a 0x3e4e1c886ea9f1b 0x25f27caccbf0695) (w 0x3ec404854d0366 0x1baa4bec8e901f2 0xbbc7854f97841e 0x3e6e233841e9f33)))) (q (q (q (w 0x1bfa7cec6bd1f29 0x12c216848d07f6 0x2e5428b85790af6 0x1c6c51f8763069a) (w 0x14cc7c486db1282 0x43444882bb11ce 0xaec7c583489f13 0x3e2e454810d1122)) (q (w 0x6cc1e1830f1e7d 0x3e2c1af83711012 0x22a40868f8911ca 0x3e2e7ba88ec9f13) (w 0x23a46fd4f9f853a 0x88c0f18a389f43 0x1fa4681827104e6 0x224415d8a399122))) (q (q (w 0x3e8e47788a91f3e 0xc3c79f80f91f41 0x3e7c45488ef0782 0x3e244718fa306be) (w 0x2ada7c4c82911de 0x9c4139822303c6 0x3e4e1c68f92956f 0x5761e182ef02b9)) (q (w 0x3e360588f8d1f11 0x9ca7d0c1870fd1 0x20247c98fa3841e 0xf141e387e902f6) (w 0x1fa27c9c1791f3e 0xa6c3e38fa58306 0x3e347c988289f4f 0x25f44714f8d8162))))) (q (q (q (q (w 0x38fc76d497d821a 0x3e7c0584edb91ca 0x3ea619c8e8c9f27 0x29747d5c5d108b9) (w 0x9c4139865d1cba 0x3dd447688e903ae 0x3ebe11486ea9f5b 0x75410783a3146d)) (q (w 0x69413882731f5e 0x9c27d8cf7511da 0x3ec41e38fa31f5e 0x3e3405886891f5a) (w 0x15e40768d749f5b 0x1c7c38e89d113b6 0x2adc11181e3068e 0x15041b8827104e6))) (q (q (w 0x69447288090fd2 0x3e5a55bc2bb035a 0xf1c5a782731602 0x23bc55b8f97878a) (w 0x2c444888a91f5a 0x3e5a55bcf931f1a 0x2adc0bc80b11f3e 0xc5c57c8f308163)) (q (w 0x2ade44887e91a06 0x2ada57cc1e31355 0x22fc1b380b1056a 0x1a9a7c6c8291152) (w 0x71c7c64f9381a6 0x5c1fd8732838f 0x10e401e84bb011a 0x5942bc857b0d22)))) (q (q (q (w 0x1e9c0a3814502ce 0x1c6436a86bb13a2 0x3ec2a083490e3e 0x3e7c51c403d86e2) (w 0x10e614d8c6c811b 0x2024046835f1f1d 0x239c4278fa1007a 0x2c415a882911a6)) (q (w 0x3e847c481c71152 0x592046c829038e 0x1baa51cc97d0f0e 0xf0c14a828f05ce) (w 0xd7c51c4c6d878a 0x22a40d98d0318da 0x20a40e380b1056a 0x28e27c4c08d11ca))) (q (q (w 0x23447281c71a06 0x3e2440483711052 0x28e605882b51152 0x276c4488d0305fd) (w 0xc3c4be83490e3a 0x3e9c63683c706be 0x2344728a3902f2 0x2c415a88a91052)) (q (w 0xb9c51b408d838e 0x2ac0b7497d85d2 0x25f41698fb1014e 0x1a247ba88ed053a) (w 0x23604681c70162 0x2c63e3819d0fd1 0xa640b7cf7711d9 0xe6437541c78c42)))))) (q (q (q (q (q (w 0x103c62d497d872e 0x28e647485e50d46 0x316c34e864b158d 0x23a42f2861b081e) (w 0x186a636c62102de 0x192c34b8f7788fe 0x3e360e3897c9f13 0x2a6c4784f8f91e6)) (q (w 0x3e3c350863d0c92 0x253c47185571f1f 0x1c94394894112ae 0xc5c47988e50766) (w 0x71c3754f9784ee 0x1a8c35082510c9a 0x15847c6cf8d038f 0x3e5e44888f31f2e))) (q (q (w 0xeac39289411c9d 0x3e5c404836501f6 0x224418b882904ee 0x23463688f28757) (w 0x20a468183ab18db 0x22a404688bf0fd2 0x25043928f309f2f 0x20241b280fb1c9e)) (q (w 0x224445487e91f2e 0x23b27cbc829117e 0x84c47585f91bca 0x25f43ff86ea9f4f) (w 0x3eb637e85888fff 0x1d1a7d7c535183d 0x16c60f8433016a 0x1b4c51f8147028a)))) (q (q (q (w 0xd7c35088f280b7 0x16b4101801a828b 0x287c33889ab1dce 0xaec42788e711e2) (w 0xd841b1889111de 0x16cc552401b917e 0x10c0b342038cd6 0x34c6bc8109069a)) (q (w 0x35d41818315019e 0x18f4313801b0406 0x1c6453b8957028a 0x1c9439489411402) (w 0xd8c44888ef0576 0x2a9200dc8bf06c2 0xa6447681458bf2 0x1a843298cbb0dd6))) (q (q (w 0x6c1d98a1f0632 0x9dc47982591122 0x186200dc8bf06be 0x28e44be86970b86) (w 0x9c472e8faa8407 0x23447982731f4e 0xaec7cb88ee8867 0x20a23a3c8911152)) (q (w 0xeac00d497d956e 0x20243f488291a06 0x6e45f897d06ca 0x14a41d5c5d104e1) (w 0x253c4718f3f01f2 0x18a424487110d76 0x3b9c386878b0c7a 0x1a8c45488911a06))))) (q (q (q (q (w 0x6c7cb88ef0d42 0x1fa418b897d06be 0x23447988911152 0x6e3a38829117e) (w 0x14a6257842d0e65 0x14a2314c5c11bb9 0x15ec06780d30086 0xd345f085170af2)) (q (w 0x279c4e8816502ce 0x1c9439689410e32 0x12bc0ff4529821a 0x145c17d857906c6) (w 0x3cc467583b3085a 0x321c51f89db0ec6 0x1b6c36e89410a52 0x2394086894f16e2))) (q (q (w 0x316c2b088e307e6 0x23a447388d30aae 0x7fe18b852d109e 0xd9407d87871e51) (w 0x1fa468181ff1012 0x224445487470036 0x20a445f808d11e6 0xa4414b87fe8037)) (q (w 0x20a47ad801a83ff 0x3e3c472401b917e 0x3e1c47742fb91e6 0x2344798f8d095f) (w 0x22443f483170036 0x12ba294c8a9117e 0x1fa418b852918da 0x6c45f88911152)))) (q (q (q (w 0x324c284858a8a53 0x1c947b78d6a8e8f 0xc5c0cf83ad11ca 0x7fc47782bb0fd2) (w 0xe7c3e38ba504ee 0x3e040b941ff82f2 0x67c47289a30f0f 0xe7c3e381790fd2)) (q (w 0x22fc00d852903fe 0x22a4448808d11e6 0x192c5ac83e083ff 0x1a840d38b5d0c92) (w 0x255c47988e905f6 0xc5c13b83b30e52 0x3e47ae42fb8fd2 0x78c0bb82750a53))) (q (q (w 0xaec7738d750182 0x280438c82fb11de 0xc5c13b83b30e4a 0x18f457242fb8fd2) (w 0x23b422f8b888fff 0x1c943cb89990afa 0x35d43888a0113a2 0x23c471f827303c6)) (q (w 0x25f647287e9062e 0xa2c476820315c9 0x35d450087250766 0x1f1c4be827303c6) (w 0x31b447781a70346 0xd7c17d87e9062e 0x23cc45f801b03fe 0x80e4548891011a)))))))))) (q (q (q (q (q (w 0x80c3c3c78702e9 0xd7c454808d05f6 0x224400d88bf03fe 0xbee26481608407) (w 0x162c2c68e0900f6 0x1fa40cf88e512fb 0xe7c3e3817911d2 0xd7c10181790f0e)) (q (w 0x7fe00d88bf03fe 0x75c1798ae50565 0x234479824d0736 0xa7c0b7420383fe) (w 0xd9400d8f870406 0x64444883171152 0x7fc40488bf0fd2 0x5bc0e384ae82df))) (q (q (w 0xc5c00d808d11e6 0xd943f481911122 0x22fc45481ff1012 0x23b4628839a82df) (w 0x2344798f751602 0x10cc35141c783fe 0x71c0b7808d11e6 0x71e32486a082df)) (q (w 0x5cc0528d3b0271 0x23cc2a581ab1346 0x7fe00d816f011a 0xebc58383191555) (w 0x15ec3b7872f0d7a 0x28844728b610332 0x186c207845f13f6 0x80e404852d11d2)))) (q (q (q (w 0xbce45f8f6511e1 0x26f20a2c66b0289 0x53c20544338b82 0x1f1c22d81a319ba) (w 0x117c21988ed08ca 0x27442bc857b1c7e 0x14b413b83b30e5a 0x23940cf88e918b6)) (q (w 0x103a0a7c7e90ac2 0x23a462d840b8bca 0x22443f48317029e 0x23cc45f801b02de) (w 0x2aa20a7cf8b011a 0x1fa471f83171efe 0x66462c83b10e4a 0x14b400d889111ca))) (q (q (w 0x53c404836502de 0x6e13b88bf1152 0xc40f385bd0415 0x287c61486e70d56) (w 0x8ec32e88eb11e2 0x23bc15b82b9007e 0x2c1c1a58349028e 0x1c9c39487190da6)) (q (w 0x1f1c0ca8d5d0e4a 0x6c2a581ff16c2 0x213c47388d304ee 0x23447982591122) (w 0x20241b2816f0a5a 0x6e45f88a9029e 0x5bc29682f311c9 0x22a40a7880906ca))))) (w 0x31917e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,64684615736876563443343446),(14,19109721485375914416294164928141738016),(24,614085967227518292526689017942),(25,693282995252667918627511648273),(27,954875282531164297),(30,20771215915279992755492794126762762269),(36,1425454),(44,16616688715103144019930474951534026758),(45,312046859891025578290722715202131698205476387782082585),(70,7896044233145682206806),(73,58654213782778251633642296189116481565),(74,1017924578943811722),(81,9335174022963675136160),(88,963849491604750369),(89,136905372827849),(91,212523165492200682788326650029407069528578917757329434),(93,477899565403894972799394144400),(114,963879732268687506),(115,117659959279767),(117,15302631641),(120,6715331001493094449206),(127,15168282794),(159,14564327625),(162,16711032918),(167,64684615736876563308978262),(174,66498041368793302982434970),(175,8117274542246028476477),(183,66498816150061547548696662),(190,702640708921843736),(223,10847144907794660253702),(227,1139547611231649980),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,95117554827398),(233,99515601338502),(240,23757373539),(246,1468229558448218118),(251,532377389982186944115485311111),(252,95668787273862),(253,100066833784966),(255,4564072057193742338194758622650454),(257,2821372339032544430152007630414880219867865143),(274,1342097980676988938),(282,9335174030106943537182),(287,819690869933482001),(317,122105197422654854925770786),(320,1080959577744744497),(322,123616834470152191827386402),(324,10551929453568162258958),(326,2271877479334687806636249575604240),(351,11289920813158069854226),(352,11289920815357093109778),(358,1094478076094898346),(359,72846193171336169176498323),(360,1094477525801844870),(361,837769598330101906),(362,1089971177462849682),(363,1089973376486105234),(368,37782510927659966457446429),(369,114859759342597481028821024),(381,66498926925102680015872140),(406,614054529363309102598229131288),(414,15906504875),(416,136351858475181),(463,963817603619627025),(464,9335151509361906786461),(469,130305752432815),(475,139104932995265),(488,11584893080700599877643),(489,14794739153262386675778),(498,17115838912022541379696567684838801414),(500,136355079839911),(514,125359024062618),(517,139104395796656),(518,125359024185548),(519,132506990485680),(523,128104380047494),(526,181424519471114),(527,14698545357),(540,869298093920854161),(543,128452353245149422426865676),(546,1008906378531954727),(553,1067447680156934282),(561,14564114486),(565,125358554357905),(568,3547423),(575,1085492869623087313),(586,12470512451469814947858),(593,73450324179379335143145558),(596,133055739748507),(603,4612122915974116933661),(611,1117027412326662344),(641,8412728728488557338784),(646,1139516821147631786),(648,120960977551507),(654,73753441132047226266411154),(660,1414224301640867890),(680,1026942225773822109),(682,1135039062661112010),(693,12618090910408166268950),(694,12987016787981636993041),(696,9298167940976341516444),(699,12987070831177367224400),(703,2535600816706162261665970299076633),(707,123709622403233),(712,1117010361103884343),(713,1859799),(735,13282160193960348811304),(739,136355549880488),(740,131957033337000),(741,136355079848104),(753,1639371844329504812),(759,13960290439),(763,1135039062660710570),(767,869298094524833937),(773,931027628072796158036596424736),(783,8892393620597372199057),(788,75264524628598618456662192),(793,12618090910408166268998),(794,8412728726285708402833),(803,511805285337479959051515661745160391819330),(807,1121502422705299616),(811,1135043461982863540),(812,9150688575525389566132),(813,616567288136508743590943850657),(829,80273610948655),(831,1139544861982597307),(834,1085482419967213724),(842,9335156015712461103312),(851,14351864145614343323654),(852,14362951814),(853,14647012050793696149510),(854,14315123789751604543522),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,309521584070576447955929595929),(860,3481903),(861,3514655),(862,3547451),(863,37782916774058281973399612),(864,3481873),(865,3547409),(869,3449113),(870,3514649),(871,3547417),(873,3416349),(874,3514653),(875,3547421),(876,1950088878576943126),(880,9150593972441799458873),(881,1585381974309797920),(882,213860112490506),(884,128452205509049651562856456),(885,963869287847886934),(886,14352026281799475060742),(887,1117010367546597430),(888,3219811),(889,3350823),(890,3219763),(891,3252531),(893,3350827),(894,125359426797777),(895,3689727158897085054986),(896,981870484633411611),(897,14647165200672710262850),(898,3318087),(900,11326598117525976858630),(901,123709823778905),(903,16926990841650492131688462),(905,3547447),(906,100065289355297),(907,3350841),(908,3383611),(909,3416379),(912,1711498158918041660),(913,80273610948675),(919,3547457),(920,3318099),(921,2028448957264014187361744988487686),(922,14942313105852063088706),(923,711649014735487006),(924,80273610948710),(925,15052993570294320398402),(926,1089951383434608754),(928,16242278619),(929,2711851),(930,1080944184179867760),(931,9187564041576979857568),(932,702641815480746012),(933,1418702609883824188),(935,1026942225639629000),(936,1589839395187032124),(938,2842945),(939,2842911),(941,3514715),(944,1116972981198831736),(949,16926990841650492131713038),(950,26296350451642499535708185),(952,3579060201952221806617),(958,277331515718200797126260490274),(959,1819515829424324652),(961,75264561522086766345658570),(962,109412615340170),(963,7895999193300111450198),(964,13688047119174080364604),(965,3416435),(966,3449203),(969,12987052816778589241376),(970,11585118278274758623261),(973,1418702609883955260),(974,1026919683100868776),(977,11806208973589243494429),(978,1085489020191482032),(980,16175079626),(981,2454431560583041301546289728946210),(985,2040035),(989,1950094376806252576),(990,663623),(1006,80273610948632),(1022,4464634531228745654297),(1023,139104395952245),(1038,1896081970556502072),(1054,309521584070535900715876286496),(1055,1859767),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,1950089428668399638),(1064,14315123807345938333762),(1066,981864992377716826),(1068,1008886590141939808),(1070,86441553801710807428620317),(1072,76473708761178723719946440),(1074,123617277192009961460531234),(1076,1715922041670549530),(1078,1135006073687965820),(1080,1139544312226742453),(1085,27808651491857247890653210),(1086,1562802403186180128),(1087,72846340947973834312122568),(1088,128106058031264),(1089,100067303571607),(1092,2332704912893443004169322554933273),(1181,125359158403281),(1182,1654985),(1183,1966254),(1184,3383583),(1185,2629919),(1186,1445673074652561430),(1187,136354475065433),(1188,11437373169657520209951),(1189,1292568831210160160),(1190,1117024664016519257),(1191,10551947470165694996502),(1192,1679505),(1193,614085967227040852684218695712),(1194,19647110820264355939139598),(1195,3449209),(1196,3088705),(1197,36574286156377732283760672),(1198,8264979067335235330075),(1199,2454458790729400644094515197722649),(1200,284755528881373903497283764246),(1201,36573843403009611417452576),(1202,299615645461932298936269348881),(1203,36574286124865180886564896),(1204,13872496542763753201752),(1205,981886980193509403),(1206,2892063),(1207,3088695),(1208,1589803107410591770),(1209,1589803657770385434),(1210,1080943082252017745),(1211,36574286084320138245832736),(1212,123159664599129),(1213,14765744338),(1214,564568668108900894724743995537),(1215,26599578080260235488075790),(1216,12550791334),(1217,66527299117113),(1218,1139544312226996437),(1219,10551929453568162258970),(1220,8855419025868775497821),(1221,87971601817747),(1222,1654855),(1223,86441553801713007995387935),(1224,708131022280062442320593084447),(1225,8855139778499468304443),(1226,10738720915),(1227,770202401591640094),(1228,12987016787981636935697),(1229,10551947470165694996494),(1230,1008893187613794337),(1231,12987471686730588627024),(1232,15101116561),(1233,123705729663121),(1234,3186995),(1235,282280554095039643588122443794),(1236,118209782210714),(1237,11437526296992653131814),(1238,7121280982050149761170),(1239,11806479192865622130736),(1240,10551974489564368805902),(1241,130307229155533),(1242,139104596893867),(1243,2629947),(1244,123708011438230),(1245,15101173920),(1246,139104396050640),(1247,132506990739681),(1248,12876277769596593307714),(1249,2028478672963555933725056765018140),(1250,139104396001482),(1251,19647258394216945615552526),(1252,309521584070576447957808676896),(1253,132506252411040),(1254,963850593868234838),(1255,14430060679),(1256,3514721),(1257,2892097),(1258,309514329630138468605683433504),(1259,1085473625417785504),(1260,1085491219751575712),(1261,3449143),(1262,1896046233139855382),(1263,1292586425543950368),(1264,3121473),(1265,309521584070549411513952895005),(1266,707150362641645626),(1267,3383643),(1268,29319845736440270149992480),(1269,2842939),(1270,2580767),(1271,37783396492986990186684445),(1272,29319845686888028388589600),(1273,1134987379708313724),(1274,139104597016749),(1275,1026944424931451089),(1276,1139536065151565984),(1277,1139536065151606984),(1278,29319845722916825407553568),(1279,1013426478418231360),(1280,3383607),(1281,36574286084320138514333728),(1282,2515308503280075497729613917339700),(1283,19647073926779507122053142),(1284,2810167),(1285,1292563883072208918),(1286,16980418780),(1287,3449175),(1288,2810143),(1289,26599578080260235488083990),(1290,3383639),(1291,3088727),(1292,1292563883072307222),(1293,869298093920985248),(1294,1139516820342284448),(1295,9150548936445525671993),(1296,1139536064883155144),(1297,9150593984536427307062),(1298,2892119),(1299,3416445),(1300,16980418748),(1301,10588976081698453446681),(1302,120960977158283),(1303,1139516821147631770),(1304,846779546229497995),(1305,102816149790886),(1306,102815008735371),(1307,1085473625686343855),(1309,986406526632845459),(1310,9335137994166656278737),(1311,3416411),(1312,2842967),(1313,1544785255830536218),(1314,1135030815182258288),(1315,9298028305192797995054),(1316,1085473625686253728),(1317,1139543209829310624),(1318,9187564043776204480729),(1319,981847947531182163),(1320,1089990963436904531),(1321,1134992872366907451),(1322,837755299443515453),(1323,8929061886975671803965),(1324,15638069449),(1325,8265123215508995563547),(1326,9150670557827808231592),(1327,106115154436265),(1328,837756402579324955),(1329,846779546565255338),(1330,869297544702107818),(1331,132505715417264),(1332,284753715345052483775252078606),(1333,1135030266030686301),(1334,1135039063399211180),(1335,1080987070167130256),(1336,1103485275215413408),(1337,11806208971939372072977),(1338,544759813427198308464242081834),(1339,3383667),(1340,7084382987553988771984),(1341,76171218835662161023672476),(1342,1715907196183052320),(1343,37783211921949166198521888),(1344,1121521666642092241),(1345,9298010295746184970396),(1346,16443465941),(1347,1622097),(1348,131949046661206),(1349,7651246166),(1350,102816753819802),(1351,37783396497499936804012088),(1352,8892294512816187367510),(1353,963823652343128097),(1354,2804242887868810387462),(1355,2028404384168011861222355525255174),(1356,13872496542212319518776),(1357,13872496542762679066649),(1358,9298275992726473170974),(1359,8892357580805304320145),(1360,1008872843427455033),(1361,1117015859333111863),(1362,8053899350),(1363,963817603619823671),(1366,7651115062),(1367,14698594443),(1368,15906234541),(1369,13959880839),(1370,13651153631026661179442),(1372,4464580488031405129753),(1373,963836846482661433),(1374,824254949747777674),(1375,136343804387383),(1376,1445688469694529562),(1377,86441553675596823252877329),(1378,711635265403674654),(1379,132506453704913),(1380,1135032465121534106),(1381,14020088512500852293692),(1382,1982691),(1383,3121467),(1384,15167873163),(1385,1794246),(1386,1589837195895308344),(1387,139104396001450),(1388,11744403495),(1389,111062486999175),(1390,76473265962754263198695580),(1391,12550799535),(1392,139102985822269),(1393,18136064262251954405949466),(1394,139104597450972),(1395,963836846482595895),(1396,7084261359569871495198),(1397,16710811702),(1398,13651108582383788974135),(1399,1008859097451667511),(1400,37782916774058281436413978),(1401,4612172457219889520669),(1402,9335079442422691348680),(1403,986406529451647123),(1404,11437733493362508881970),(1405,309519768837001462063827255318),(1406,9335079442423026958538),(1407,103915594293418),(1408,12685009069),(1409,11745444009),(1410,869289846577012881),(1411,11585073225236054728730),(1412,1589819052812550166),(1413,15167995979),(1414,1085473625686335657),(1415,7121204408759574691976),(1416,16174883014),(1417,132505581207753),(1418,11745468582),(1419,1013416029702013078),(1420,1026944424797208736),(1421,132506252443864),(1422,11745411121),(1423,1693481561116835896),(1424,1139544860908855483),(1425,9150449786876590481433),(1426,8707854100274663620672),(1427,91819892490375),(1428,986404330495271062),(1429,1094495120404332698),(1430,1026944424931451080),(1431,7084252354570109820987),(1432,1139543212178481356),(1433,111611168940171),(1434,8855301946026721869968),(1435,9150670557827808493768),(1436,1103507267595632840),(1437,1026944424662982860),(1438,7084401006900703273116),(1439,1013430876397363357),(1440,132506990682288),(1441,1121521666642092236),(1442,125359158403280),(1443,13872496542762007986201),(1444,113643639274792352479641625),(1445,11745411211),(1446,132506252296390),(1447,106115020226720),(1448,8855306449626147848336),(1449,1116994424628740273),(1450,9150454358654328406176),(1451,1013428677173059743),(1452,1117016417008984224),(1453,1013416029769162899),(1454,123709823721632),(1455,139104060383445),(1456,8043744272225300602907),(1457,963886330949066886),(1458,14698545350),(1459,1139544861244612796),(1460,1139547611231781084),(1461,1292586425544015904),(1462,10551929440923711389721),(1463,792356585627828931104357138464),(1464,27808651491856696322809878),(1465,1013430876196315281),(1466,1292566082363932698),(1467,123708816728209),(1468,139104597278893),(1469,11806479192865420607517),(1470,36573843362462369216593952),(1471,1085497268139204777),(1472,1544788004408262688),(1473,29319698144468883111936022),(1474,596758433233301074223644999712),(1475,132505110650929),(1476,7626978365443625745080110658355225),(1477,134702725243050),(1478,29319698112917294823981078),(1479,29319698112917294823981070),(1480,10551803340134145040406),(1481,810743601982406702),(1482,12765709902292852490266),(1483,13959913611),(1484,1562802403186245664),(1485,29319845736440270149648410),(1486,1562812850090295378),(1487,981886983818403975),(1488,139103389311181),(1489,16980394189),(1490,120407261962397),(1491,15167996043),(1492,1704141),(1493,1544765462205054998),(1494,16926990841650492131721238),(1495,14765744282),(1496,10551947485558790660121),(1497,11437445235497895346198),(1498,9335137994166253560008),(1499,14027178129),(1500,824246703410593939),(1501,26599578080272879938953242),(1502,108862389870731),(1503,97318457368710),(1504,1139543211977171160),(1505,1139516820946149533),(1506,16175079622),(1507,9187582063123053093072),(1508,1062973769357050028),(1509,1704075),(1510,125359426797768),(1511,34760011924705551143452694),(1512,11437454260289403281430),(1513,1292583676697788442),(1514,869298093987979421),(1515,123709756686541),(1516,309517654212968340240143351840),(1517,132506990543049),(1518,1589839395724034140),(1519,1049444827861950624),(1520,12765561280205473407007),(1521,1067478470241165512),(1522,37783211944479808718897181),(1523,13872496536165005320217),(1524,34760233285634986286137366),(1525,3514711),(1526,29319845722928921377816598),(1527,1418687215110324256),(1528,15101206702),(1529,120410079993883),(1530,15975443353523779272733),(1531,9150404751430072582169),(1532,9335169527061703000269),(1533,104883207119021259148984352),(1534,1121521666642092240),(1535,599229175598864247485581377675),(1536,37783211944479808718872593),(1537,5866744739803985289270),(1538,1697892797673570336),(1539,36573843362462369485094944),(1540,1139544861982859477),(1541,1139544312227045589),(1542,1139543211641413819),(1543,106114683740217),(1544,123709354016928),(1545,869297544366366874),(1546,132506990280809),(1547,37783211994024354570240032),(1548,871577495398832339961443385398),(1549,111611974123661),(1550,2535600816705940878192147867844633),(1551,12765561280206010277917),(1552,940939013525403965817992208413),(1553,132505111232685),(1554,284744042757759830836367278102),(1555,1139544860908806301),(1557,1135039062661095628),(1558,12618009843415447429145),(1559,36573216146123571549315086),(1560,1794119),(1561,819708464468779062),(1562,12617969311018800898073),(1563,277331515718236839119298248748),(1564,277331515718236839119298248765),(1565,2271889873848535090615370251567138),(1566,13651113095330674655303),(1567,16175087821),(1568,7626953570371634206016490371997718),(1569,10551929440373620023313),(1570,869295895300276381),(1571,4021727996733640753158),(1572,132502896558225),(1573,1085473625619144864),(1574,76473745632148873740386504),(1575,12765709898993713274909),(1576,139104395952309),(1577,9335169527061367455956),(1578,13872496542763148582935),(1579,3039579),(1580,29319845722916825340444701),(1581,1139536064882999453),(1582,1558357077675171922),(1583,1139540462862213293),(1584,9335169527061367455961),(1585,309514329630174497402702397472),(1586,1085473625686147217),(1587,129755929501835),(1588,132506990485703),(1589,846779546028163211),(1591,132506319544525),(1592,1085473625417687185),(1593,139104395796679),(1594,1715924790516842528),(1595,37783211944482009621430304),(1596,4464548965583463874585),(1597,1139516821147566234),(1598,29319845722928921511723030),(1599,986391685037965469),(1600,1089975025887764626),(1601,73146911988722182323912850),(1602,8929066404872709161106),(1603,29319845686869884500394006),(1604,139104395927753),(1605,1085497267132694729),(1606,846779545692643467),(1607,8929215044004330766538),(1608,1089994819580379341),(1609,8892357587952868163744),(1610,102816284008602),(1611,8892357587952868188320),(1612,819708462119526429),(1613,1139543211977023648),(1614,819690869933482013),(1615,247603725590029681966163705866),(1616,9335151509363786195153),(1617,37782916796576829731733536),(1618,37782916796570231252451357),(1619,1139544862318362829),(1620,14020088505352482938909),(1621,9187564044325960188108),(1622,106115489988641),(1623,132505111232683),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,139102986395821),(1627,8929070911221921120426),(1628,3579060207452397232153),(1630,7084346957107501006992),(1631,11812593707),(1632,1558357077607989274),(1633,9335137996365880893652),(1634,102816283836555),(1635,1139547061341249709),(1636,1117025214578589904),(1637,1589821252104175642),(1638,960671696029296940649682370594),(1639,11806479223652350337056),(1640,132506990280785),(1641,86441553675610017862246425),(1642,8412701700842472407194),(1643,76473708765689468830515373),(1644,1085473625619234989),(1645,37781330205425513064038426),(1646,87421711761553),(1647,9298249016216001405142),(1648,1794256),(1649,8412701696994047139994),(1650,1026944424931295389),(1651,8412728726288929980573),(1652,8892393589807892381852),(1653,11806208973589042167833),(1654,102816485294234),(1655,132507057569969),(1656,819754099772031030),(1657,13651153631026661310546),(1658,12214738998),(1659,16107618358),(1660,29319808829438021958082586),(1661,819708464468508697),(1662,1414215499172503594),(1663,1139540462862295197),(1664,20771520163812818279267756103218511904),(1665,117659958239255),(1666,132502896590993),(1667,103366643802266),(1668,123705729720474),(1669,12214255663),(1670,16242000042),(1671,1085497816351367338),(1672,131953610571830),(1673,16174669997),(1674,7932919694248597602358),(1675,100067303571590),(1676,100067303317638),(1677,1139544860908757171),(1678,34760011924706101771681818),(1679,123707608785053),(1680,27506309415048039130251290),(1681,1094478076094881962),(1682,6899902026121131114550),(1683,123709823385745),(1684,8855306450176104865846),(1685,7121294492848293650486),(1686,299615645461891771489036132384),(1687,109413622014098),(1688,128105319817350),(1689,869295894964723857),(1690,7121294495598012334134),(1691,103366643761299),(1692,1085497266528559277),(1693,117659959222411),(1694,544755278406032920444406988938),(1695,10551947455322220896270),(1696,136355885244596),(1697,14430109831),(1698,132504708784326),(1699,1103514961828012178),(1700,1117025214578155693),(1701,1008859096780365847),(1702,19647258443765338347929626),(1703,9298023808193931870364),(1704,67707778714526292569571424),(1705,98416425255046),(1706,72846045570359781772984464),(1707,96217066455174),(1708,981899625248800784),(1709,981838051121045537),(1710,11806208973588706598929),(1711,968376734960574611),(1712,968361341193633816),(1713,9335047917225567240220),(1714,120407261962379),(1715,15168397482),(1716,76473561110659443088392348),(1718,111829918476942290041921591),(1719,13556883499),(1720,11409399883),(1721,8855446083207178027152),(1722,11437499272096421175334),(1723,1139540460714762419),(1725,14020088512500852424796),(1726,120410684514451),(1727,824246153117778006),(1728,1089992620221554834),(1729,12617969311018801094687),(1730,16174882951),(1731,132505514098822),(1732,8412728729038245593245),(1733,68917073730262514229903520),(1734,9335174022963675209888),(1735,128107467563142),(1736,119311374540934),(1737,87971601817739),(1738,8264843975289668640829),(1739,1008911880251637793),(1740,8855274911783164182555),(1741,12987070831177165439005),(1742,132506319167658),(1743,26296202859679909463449614),(1744,623989789920938291659305222299),(1745,711622073411887134),(1746,8929251051358054056050),(1747,8412584591307564245127),(1748,68915892971992665942253714),(1749,837768498281513018),(1750,986391134678106271),(1751,8412526042313250930856),(1752,284755528844466903999347687453),(1753,71333560152741101678542877),(1754,810742502202261534),(1755,9335169500120043937965),(1756,9335169527061367193780),(1757,864790096045736000),(1758,36574286124867380446691360),(1759,986399381686542483),(1760,102816753836205),(1761,102816753819818),(1762,101716571013289),(1763,76473487157030168680571050),(1764,995415378779332754),(1765,8892393618398818992328),(1766,139103389049005),(1767,139103388950701),(1768,102816082665626),(1769,1135026963334570077),(1770,8264857502583775559738),(1771,123709555343453),(1772,1116978476005138460),(1773,1117012560865607769),(1775,36574175471427282584936465),(1776,8264979100320718872634),(1777,6715317457704702402614),(1778,139104396050608),(1779,968361891486474387),(1780,118208171556999),(1781,37782510941183411468107802),(1782,4543804502870635784723267415310476),(1783,73146948904731627220058258),(1784,8929205985121787617370),(1785,1139547611231781052),(1786,6715263390865646919705),(1787,869297544769216672),(1788,869297544567840928),(1789,15302615194),(1790,124258371461295),(1791,102816082485383),(1792,842269348324434055),(1793,1135028616763613340),(1794,9298172442926029996188),(1795,1121502421899878560),(1796,1026944424327389329),(1797,96768768532615),(1798,8892141388779454971934),(1799,9335115476167445512380),(1800,8043492053604476100638),(1801,132506319184045),(1802,120960977182859),(1803,711635268088307742),(1804,1085497268139139241),(1805,8892141388778314014750),(1806,1139516821147680944),(1807,1139547610761617589),(1808,1139547611097161909),(1809,711622071800832030),(1810,8892141388229699272872),(1811,8892357587952868196564),(1812,711654509541335070),(1813,76473745668184818457444521),(1814,139104597450940),(1815,139104060145757),(1816,15101149329),(1817,1013428677374386335),(1818,1116994968142667834),(1819,9150670531985795293352),(1820,7305734908138730094727),(1821,136354474958935),(1822,869295345141883040),(1823,136354475982937),(1824,1089994262777110615),(1825,1139516820946280621),(1826,7121294485151041167390),(1827,9187347845151808798750),(1828,711616573571579927),(1829,15637799081),(1830,7932888169051206008966),(1831,10551785325185745502233),(1832,100615985512595),(1833,7121262966551994310710),(1834,819741997224173585),(1835,8412728725739174199456),(1836,9335156008563756302517),(1837,29319845686888028321480733),(1838,109413622153383),(1839,1859763),(1840,837756402579759239),(1841,837701420219359255),(1842,837769590141607959),(1843,15101288593),(1844,37783211921949165929889821),(1845,114852565094406981922816029),(1846,91819959640199),(1847,9150454358654328373421),(1848,128106460790951),(1849,1139516820879220912),(1850,11812593703),(1851,837770148085915803),(1852,16175112368),(1853,99517480624262),(1854,614091105974070521880817033383),(1855,824246703410618515),(1856,62871484833978003927744538),(1857,7084252339176946802713),(1858,96768768565387),(1859,828762948696850455),(1860,7121168378859754864656),(1861,309521584070576445756906119185),(1862,869295895300268189),(1863,824254950553157791),(1864,711622069653323793),(1865,58337459954917691727519774),(1866,114852565094406981989916701),(1867,68915413334124902462079110),(1868,1026926829993599151),(1869,8412584591307564245094),(1870,6789226075725204021383),(1871,6826119563322866843712),(1872,1116991675178483832),(1873,14362435718),(1874,1753227),(1875,846818694760842776950768074774),(1876,846824135148410040490903928854),(1877,9298249001915302977622),(1878,8892321541011289374784),(1879,1085491769037635761),(1880,8043492070650799120522),(1881,1085473625417834557),(1882,68915893012529460567990440),(1883,846779546229465235),(1884,55617340012340322191499411),(1885,13651113095330339184727),(1886,711635267551420446),(1887,8412728729038313152669),(1888,76171477310752275358351477),(1889,124806650757288),(1890,8412557571359201657000),(1891,9298249016208954138736),(1892,9150566931049000927325),(1893,8929206002164486258781),(1894,9150404784419448447030),(1895,9150675031733708955702),(1896,1121502422705234089),(1897,65893947393870761792094364),(1898,13872496542763753201720),(1899,13960011911),(1900,103367622207080622914215958),(1901,41210611658958521134532662383605973009),(1902,547230857286301562250231775387),(1903,8265010643666361106462),(1904,846779546565165203),(1905,1135039062660751530),(1906,132506722246832),(1907,11437499272096421175318),(1908,10604126238),(1909,16107421726),(1910,8375664084311025746090),(1911,1139513522210095258),(1912,824246153117777944),(1913,98967590600728),(1914,8412526040113959207050),(1915,117651435413527),(1916,14362001455),(1917,76473450448213795239461032),(1918,9335137994163635978408),(1919,385048),(1920,14630469679),(1921,16241279023),(1922,16643981359),(1923,1008905284121591904),(1924,79171347030045),(1925,544755279439118145865691332752),(1926,711654509138894875),(1927,6862891406993494630427),(1928,963872585442344983),(1929,56078784258071),(1930,247723820646129687),(1931,1008885483583037465),(1932,564555065922452710034360025104),(1933,68915413320611903080317030),(1934,98967590600806),(1935,1139516820946329760),(1936,66527299051575),(1937,1116992771199459367),(1938,132506721845393),(1939,11437373169657520111647),(1940,10551803352778528759833),(1941,869298093987979409),(1942,11843201538727830872090),(1943,1008859097451470879),(1944,11806208974138932191257),(1945,1008911876089978911),(1946,19647110815760756311769105),(1947,86868264230945),(1948,869298093920878737),(1949,869298093786661009),(1950,1026944424327323783),(1951,4340886300115547768789208360280090),(1952,10671538203),(1953,96768768680071),(1954,86441553675605619815735313),(1955,123708011438234),(1956,102815075917981),(1957,7896048724649473392670),(1958,123315045737123898500644930),(1959,124259512172683),(1960,846779546430816403),(1961,963870386419318807),(1962,123709554950289),(1963,64684431138816591129526358),(1964,12766061180315008196639),(1965,963817603619627039),(1967,10670530583),(1968,11812593803),(1969,14765744275),(1971,100617126535303),(1972,14698545291),(1973,106115422740637),(1974,329433378736913490165054197695736468406304),(1976,131955757473878),(1977,963137300016918435382201303046),(1978,14362222678),(1979,8892393618399490113712),(1980,16175079643),(1981,896316393150300327),(1982,109413622210730),(1985,963817603619627037),(1986,963856087936147489),(1988,626471715551056927828372594864),(1989,16107880534),(1992,124258371362955),(1993,963137299869344482792256454666),(1994,11585348008035310067738),(1996,4462635249165735560861499163648144),(1997,15101288653),(1998,15975673097578183352346),(1999,963876435009069142),(2000,963823652342865951),(2001,101716638163113),(2002,963817601472126993),(2003,9335016368385656414294),(2004,1121502422235340957),(2005,15906422955),(2006,1026944424864317652),(2007,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546772,get4 s2546772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc39287191f29 0x7fc5b087c7032a 0x23cc50f80310a96 0x20241b2816f011a) (w 0x6c45f88a9029e 0x23b42f282028063 0x2344798891028a 0x6c454836502de)) (q (w 0x53c40488bf0062 0x1c9438c8b068037 0x1a8431e8eda8063 0x24f46b98458829f) (w 0x2d8428c841b02df 0x15ec3b189e711c6 0x11942968809032e 0x7fe47288ed0f8e))) (q (q (w 0x7fe0ff842502dd 0x1a82101cf9f0035 0x8746f2420b85e2 0xadc0a788ec856f) (w 0x1f1c10586eb029f 0xf040d7830f0682 0x2344798395078a 0x6c4728fa111e2)) (q (w 0xe3c10583c085e7 0x1bac7d382728867 0x6c10184330726 0x257a257c08d11e6) (w 0x1a8431e87e91c7e 0x202407d88f11122 0x22a404688f305e6 0x12bc00d83c1061e)))) (q (q (q (w 0x2b9447942f38406 0x33444b344af811a 0x38fc257863d0d2e 0xadc1e381790b22) (w 0xe4c37588f111ca 0x234479801b0866 0x7c425144af9122 0x10ac2e8826d0cd2)) (q (w 0x149c2928d410d3a 0x128e37580f916c2 0x2a2c3b786bd160d 0x1fa471f8ddf0ada) (w 0x23c40d485910f8e 0x2244251878711ca 0x23b41c9839506be 0x1fa40c988a9095e))) (q (q (w 0x80c17988290866 0x23447983951012 0xcfa251c8e50036 0x5e42c887c7029e) (w 0x128c1e283c11e56 0x224417988290866 0x23c400d808d11e6 0x3e24572414f8406)) (q (w 0x3cfc47788eb1ee2 0x5ec45480fb11d2 0x1fa418e83951012 0x53c101808d11e6) (w 0x20a444888f10036 0x23b431e8ed485e7 0xadc4ab86a111d6 0x10cc727833f0dba))))) (q (q (q (q (w 0x2b9c1e0808d11e6 0x3ec3f4889111e2 0xbcc1e281b31012 0x20a40a7801b0406) (w 0x3e8c37542f39152 0x2d3c1e383c50726 0x23cc0a782f3035a 0x53e101801b011a)) (q (w 0x253c7948d6311c5 0x38fc2bc876f08e2 0x14b444887e91a06 0x23cc4548fa111ca) (w 0xbce472814f011a 0x2dfc47685b911d5 0x1d9c4ab86750b6e 0x38fc18e81930af2))) (q (q (w 0x1a6c37588090fd2 0x14b41c78393072a 0x7fa219c8f111ca 0x255c33a85b71bca) (w 0x164471f85790ece 0xf147958179034a 0x239417988290866 0x23447988911152)) (q (w 0x14b410188f10036 0x3cfc02d41ff829e 0x340c0bd86db16e2 0x224447388291c9e) (w 0x1e1a02dc7e90a5a 0x1fa418e805b035a 0x23c400d889106be 0x27ec1f988090406)))) (q (q (q (w 0x152c5b088e311d2 0x23cc0ff85611152 0x1252179c14f011a 0x73c0a18731016a) (w 0xae40f581e700b2 0x307c17f830111d6 0x1b743698a3f13b6 0x3cfc1b4836d0db6)) (q (w 0x1fa43e38e4f1a06 0x6b40da882900b6 0xbcc1e28ae702f2 0x20241f988e316c2) (w 0x7fc2b089fb0a96 0x234c101814f0a5a 0x22a442788e911ce 0x6c04688f31122))) (q (q (w 0x514476405991e2 0x23cc00d8059076e 0xe4c375401b811a 0x16e77c887680b3) (w 0x113c1f0401b8036 0x3c92046c61b14ce 0x4147b940b5855a 0x3e4a0a7c6ad028b)) (q (w 0xa8c61140cf819e 0x2a6c4b78ee683ff 0xce41e14203863a 0xbce29986908573) (w 0x27621b4c3411505 0x2d0c2c7436d9686 0x156c2af86fd0867 0x163c2af8b42892b)))))) (q (q (q (q (q (w 0x194456344a38b1a 0x1661c78058895f 0x1ac22c8c5fb10ed 0x1a82035c06d00d6) (w 0x179430d406d8c96 0x6ac242858c8d2f 0x1cc60da8d268dcf 0x1472046c4c50119)) (q (w 0x224228ec63b015a 0x162a3c3c8bf154e 0x199400d495f93f6 0x38fc0cf883c92df) (w 0x23bc47888e50fd2 0x22a4479836712de 0x1774028840492df 0x23c455d896e943f))) (q (q (w 0x91c12885da92df 0x18742fa8caa9473 0x11f454f45f58c36 0x19844b7447d8bea) (w 0x254a2fac8bf0036 0x38fc5c2845f163a 0x6c478830f060e 0xd7c6bb830c860f)) (q (w 0x14b45b8887b0182 0xa6413586eb18a2 0x43411185e50036 0x39f413949539152) (w 0x238c183895312df 0x2b5c2ea841b084a 0x23a441f8cc70bca 0x1a7a183c8290036)))) (q (q (q (w 0xa6415b495385da 0x299e73e826c856f 0x254a54fc2930452 0x2a7c375895385e2) (w 0x23b254fc8e90bca 0xadc54f4307860e 0x2b3456b4a9f8036 0x52c28f8138954f)) (q (w 0x31441868177059e 0x3a3c14c8a9104d6 0x6c1188d7f11d2 0x37947258a5c859f) (w 0x179456b85d5059e 0x2a7c00d883f11d2 0x23b42fa88bf060e 0xc1e330801a859f))) (q (q (w 0x3be443b8f75059e 0xb3e45f88e51526 0x6c3328abb1ed9 0x22fc4548367059e) (w 0x23c44758f7111e6 0x2a4e10e86188beb 0x17d600d86610be9 0x23b42f284731991)) (q (w 0xb3c47588e90bf2 0x17141f042cf8bea 0xb3e18382ce8b8b 0xc1e2ad847f0945) (w 0x20222facf5b1051 0x35fc3f481170322 0x20a40bc817502e6 0x22fc167801b1eb6))))) (q (q (q (q (w 0xe7e1cf88be859f 0xcd437580591e75 0x2a7e00d82cf0662 0xf0c1e382a700b1) (w 0x206254fc2cf153e 0xb02554c8150c7e 0x14cc48047098e12 0x1a2c3394aab9272)) (q (w 0x323255bc797075e 0x1a2c2bc4abb845a 0xd7412483a48d17 0x1b440894ae786ae) (w 0x10dc34941138d56 0x1aae188827b0e6a 0x1b461e483cd09b5 0x9745b0c2730091))) (q (q (w 0x1c2212ec27703c6 0x187204dc1c30136 0xa1c1d947098b86 0x35c50c89869847) (w 0x271e03489c69433 0x271a614cdd10091 0x14cc4b049c784fa 0x170c155861c98db)) (q (w 0xa441384c8d88ee 0x32ae2fd87f28523 0x2fde55f8bf70fc1 0x2c8e55f8b230fc9) (w 0x39224b1c53312c5 0x367265dc4d11a06 0x7bc1394cc98456 0x3bd26a0c29719a3)))) (q (q (q (w 0x14d45b54d638016 0x2c09b485d90ba 0xe147834b6b801a 0x17944984d6b8712) (w 0x35de1f186329ae7 0x20ea6bcc91d1b49 0x3f447e4d9d9c22 0x2dac1ae4da59026)) (q (w 0x98c1a64b6b9ac6 0xd2c12d83b09bbb 0x1b6c4a0871b0e4a 0x9841328cda84b7) (w 0xd9c086825b1336 0x392634b88129c23 0x3a3e2cd85970cdd 0x3b5647180d71125))) (q (q (w 0x30e276dc5e50d45 0x30e63468691086e 0x7b236cc6d90ea5 0x97c4ee4ef587ee) (w 0x4847ab49dd8dba 0xc00281369e7f 0x2dae3ce8b6a9eaf 0x3c66003800d1e31)) (q (w 0x3d7600180050275 0x31427b2c10d1115 0x47442c4f6d8a5a 0x13cc33a4f6f8242) (w 0xe0c6da4f718632 0xe0c3754f73870e 0x33c418c8ea09eff 0x1c00687489f03))))))) (q (q (q (q (q (q (w 0x343a24f878016 0x18aa7c4c00b000e 0x1ac27c6c2bb091e 0x1362087c10f0222) (w 0x20121f2c4d707ca 0x91c6b14f8f8302 0x3e561c98cd69f27 0x3b0a2e4c1d70b91)) (q (w 0xaa47cbc393071e 0x14d44ef8d3e9f3f 0x75c0ed82b093bf 0x21760c0885c8563) (w 0x3cea7d0c5fb0e89 0xa8c1e04f3b86fa 0x1fcc0cf88ca9f4f 0x6340c387e49f63))) (q (q (w 0x388e0c68e229f67 0x34005800710a9 0x61c0c087d89f6b 0xab40dc4e299c52) (w 0x3e227dbc3c30782 0x23e47da4f899232 0x3c6e0058f1a9f6b 0x1a8a7dcc5011171)) (q (w 0xa847954fbb8296 0x3efe6b1850c9f7b 0x3c627e0ca291d8a 0x6743db4f198f9a) (w 0x3e1a784cf090fb2 0x21b27e1cef30326 0x117c299893303fe 0x1d8c2be85790bf6)))) (q (q (q (w 0x1a43e041ff9282 0x140449c4fc582d2 0x3ee43f14fc78ff2 0x3f262a088169f73) (w 0x4347a28b6d0f69 0x3d147888fc49e8b 0x13d44794f4589a2 0xab47c44fc58ff2)) (q (w 0x3f2449c4fcb8542 0x7fe0ff894e9f93 0x3f3615381af1c0d 0x1ed2748c18b1d21) (w 0x3f3e74887b9030e 0x1fc24ebc33513ad 0x64c4094fd189ea 0x64c4074fd38fe6))) (q (q (w 0x1a427e1cfc31de6 0x3aae47988f11d56 0xa860d782a1077d 0x2f2c1dfc4250129) (w 0x20ca7eac259107e 0x117c7ea4fd78bfa 0x135c244897a9fab 0x15f43b18a150196)) (q (w 0x14b47ea8fd71fb3 0x3f567ea8fd89fb7 0x3a4c1988b051b69 0x38a474881870f72) (w 0x13627eccfdb02f2 0x15e43b18a151862 0x3f667eb8fd90196 0x39143dc8c651dd5))))) (q (q (q (q (w 0x5e47148e91030e 0x17f44964e459fb2 0xe441c68fb49d23 0x3f6e0d78c649fb3) (w 0x3f7672285331e01 0x722ffc3950bfd 0x23f446d885f1fba 0x1f227efc933125e)) (q (w 0xf8c22d84771e8a 0x28540b484d900d2 0x3d163b7876308e2 0x240c3eb806914d1) (w 0x29ac7ee8c71126e 0x61c2b98f450af2 0x13d472286650196 0x19940c38fde9fc3))) (q (q (w 0x17ec2fe84f51c8a 0x22ec0ff89029fbf 0x3f842bc83311fba 0x61c7228fdf1e8a) (w 0x3e520ffc0cb09ea 0x17945e44e4583b6 0x3e567228acd1e8b 0x3f762b58a11129d)) (q (w 0x24fc7cac2591f29 0x198433281ff1fbf 0x31fc7db41ff84b2 0x3b146b1833106f6) (w 0x17542ee85a10bd2 0x7fc2b9883f084a 0x3f8641f8cde98ff 0x31fe33284d118fe)))) (q (q (q (w 0x216c46c8d011251 0x17f4680c8fb125a 0x23f4636892e9fc7 0x31fc7f14fe59266) (w 0x31fe27a81870cca 0x31441e1814b1f6d 0xd541ab8d630662 0x28a41db8e451d8a)) (q (w 0x31fc332893f0702 0x7fe2b9825903fe 0xf041d181551fa9 0x13d40c382a9078e) (w 0x7fc19a81d503ae 0x199441f84d119be 0x13d40c386651fc6 0x19941db8f9498ff))) (q (q (w 0x31fe12c893f18fe 0xdfc7cac68519c1 0xcd415483c70782 0x19947f184d11fc2) (w 0x31fc0ff84f5030e 0x3f56154893e9f6f 0xcd463f8fb71c3a 0x2dc20ffc25903fe)) (q (w 0xe441504c7f8836 0x22ec08689028543 0x6be0d78b049f6f 0x7fe0ff86671df1) (w 0x2c16333866111e1 0x17727f0c259127d 0xe4c7d34fe78466 0x27d61c989f49f4f)))))) (q (q (q (q (q (w 0x27d27f4c2eb05ad 0xe4e1c985ed0cb2 0x3f5a32ccde11155 0x25cc2bc41ff83fe) (w 0x7fe0ff8efe93eb 0x37865c8894f1015 0x3e1a7f5c1c90bb9 0x13cc6004f87901e)) (q (w 0x20443e788eb0c7e 0x14aa600c92d1252 0x323a2b8c5270ae2 0x3fb61ed84230aaa) (w 0x4dc2f2851f0ba9 0x358c75c805118a2 0x3364762850d06ae 0x238a75cc3811452))) (q (q (w 0x23bc40488f31842 0x1dbc35e8fe31152 0x1d94513876313ce 0x38fc2b98a6b0af2) (w 0x1c33d4fef8ae6 0xaa45e485a10016 0x3a341e183c70722 0x2b3412c81a51cfe)) (q (w 0x2abe55783be9793 0x3c2456682591fde 0x199c3308bc91fdf 0x23b25e4c66503fe) (w 0x24fa7f8c7f309ea 0x22a25e4c2591792 0x20227f9c7e309ea 0x5d27fac7d909ea)))) (q (q (q (w 0x17e439c4ff781ba 0x3fee2fd8fd29ff3 0x6a41e382ad127d 0x2f260ff82591792) (w 0xe27fec1a51b25 0x104603f80850822 0x19940ff81a51fdd 0x3ffe3338bc9066e)) (q (w 0x3c6a524c3911491 0x39fc52485fd122a 0x3ffc19a833103fe 0xcdc3328fef1792) (w 0x964333893f1792 0x39fc6c9867a9e37 0x38dc5414fef9fee 0xcdc63282ad1fde))) (q (q (w 0x3c6c0d48bc9066a 0x3640ba4a8383fe 0x38de0ff8f1b0352 0x13420885fb1f95) (w 0x3fdc71b8fa102e6 0xcd478d8a830352 0x2a0e5e481ff0662 0x114a20bc21f082d)) (q (w 0xbdc65d425784ae 0x2f2648a8e9a88a7 0xe4a65dc3b71c89 0x68c6c9439383b6) (w 0x39160538eb69c6f 0x297205dc1db0175 0x76c66b4a5d9cf2 0x3a6e0938e5099af))))) (q (q (q (q (w 0x1df261bc599186d 0xf5c314477d8b32 0x271e0c489c68c53 0xf275bc1891e69) (w 0x77423e403d8302 0x3b7676e835888fb 0x191a78dc3d71e79 0x6945d246479d1e)) (q (w 0x2d6e0d68b5a974b 0x23205dc1a50175 0xa9423e408d9cf2 0xb860cc82e088fb) (w 0x3fb20c0c18113bd 0x3a2c4f949df98de 0x1cf43a4800f0ec2 0xd5c1af82331d17))) (q (q (w 0x6a40d2830b06ba 0x15cc33286611c7e 0x7fc06c80dd02da 0x4bc0bb830b9506) (w 0x358a79aca8303fe 0xaa416185fd122a 0x33641e0835706b2 0xd7c7f18eaa8587)) (q (w 0x15e43b28a270586 0x5e40d28f3514d6 0x2a0c33286611c7e 0x1e72161c1ff0ae6) (w 0x29942eb83550b42 0x1e4077814294cb 0xde4195877d00ba 0x18fc5658b470d1a)))) (q (q (q (w 0x240c480880b05b2 0x1f243f588e31f6a 0x117c28c885311fe 0xac22e845b0836) (w 0x29941a9830d03f2 0x18041e082770552 0x336418581a9159a 0x279c3b786d70d86)) (q (w 0x255c3b28a270ec6 0x3cd453585790ece 0x198471f8179034a 0x3e42b982590cca) (w 0x1e654181ff0586 0xc3473c81f3000d 0xd3c1dd837b1d16 0x6a40d2807906be))) (q (q (w 0x15cc33286611c7e 0x49c0958cd90616 0x1e654181ff0586 0x3704077cd6306a9) (w 0xef41dc8e79060a 0x2a0c03c83350662 0x17f460040798cce 0xdec15482ad1d42)) (q (w 0xf0c1e3835f06fe 0x3f0c6cd41439896 0x1e7c4e88f491f0e 0x3a847608e3f0ce6) (w 0xc3c19a833110da 0x7fc33286610286 0x2a0c03c8c4b0ae6 0xd7203ccfe10cce)))))))) (q (q (q (q (q (q (q (w 0x64c3ee41438396 0x3f5476241f38e92 0x96463d8357048e 0xb0e03c83811452) (w 0xc2e3e485350f6d 0x1a7c22186550ad1 0x17946068d630baa 0x2b3449f8ad70552)) (q (w 0x964161812f1b6e 0x6941c08a290ae6 0x198403c8e1d03fe 0x92e1258d6283ff) (w 0x36e4125830506a9 0x7fc19a8331066e 0x7fe03c83811452 0x36dc161c79d1f7d))) (q (q (w 0xf0c32783350662 0x1e41c08a2903fe 0xc160818cf883ff 0x35e47c38db11b55) (w 0x2cda1bccfb50dd6 0x132c2b483d50892 0x193e0ef86a30d3e 0x7fc03c82591fbd)) (q (w 0x1f040ce87e283ff 0x7fc1db8fe08d87 0xcc478f407980f2 0x1e6332807883ff) (w 0x242a541c5f91211 0x17f44844c018bf6 0x336603c81ad1897 0x169e33785a70c49)))) (q (q (q (w 0x34743ac89570f1a 0x18ca67cc48f0a2e 0x285453b89570b4e 0x169e24787a70f5a) (w 0x1fc26d8c0791895 0x23ec4968811183a 0xf8c5b24a6194c2 0x1a4534897f11f6)) (q (w 0x20cc3e787f108e6 0x29a67818fe10bfa 0x3be453484f91dfd 0x5e46d881b51e0a) (w 0x29a6330866519b2 0x216260ec0cb1721 0x30442874cd99c6e 0x38d44544db18b1e))) (q (q (w 0x370661088fc9b6f 0x3ef271ac5fb125d 0x14ec4014e8b86fa 0x39ec1864eab9156) (w 0x3744dc4e7b85d2 0x3c7e2398db09d83 0x162a79ac4730b19 0x1faa17dc55b05f6)) (q (w 0x3cf641587c90306 0x1f6a7dec1830f6d 0x5ec409417d82fa 0xdec7504fbf906a) (w 0x5ec7de4fc386fa 0x4fc6d84fbd82fa 0x1e462589cb08e6 0x1e63308fe114d2))))) (q (q (q (q (w 0x17da368c6d111a5 0x40c47d4a6984aa 0xa540244fcb9022 0x24aa7efc0791fab) (w 0x3fbe4988fed8bf2 0x28ca7ffccd10091 0x1e47ff4a3383de 0xb2c0e54fdf9fbe)) (q (w 0x4006541890a9fff 0x3402532c22f14c9 0x3a5445a50038bf2 0x400c49789331026) (w 0x29ac2bc8765144e 0x1fcc0658fe4a00b 0x40140d29003106a 0x3f967c58e3f02f2))) (q (q (w 0x13cc4565007a002 0x40147c550099152 0x40142798f8aa00b 0x27be4f7880c9f17) (w 0x239448688f5115a 0x401a7c5cf8b1222 0x3fbc802cacd19be 0x2b341e0828f14ca)) (q (w 0x2b3466f8fe4a00f 0xef456f90049fcb 0x1e40248fdf200e 0x13e43f950059fde) (w 0x13e43f8500791da 0xa3c56f500b91d6 0x403e0248a65201b 0x28542b58cdf1155)))) (q (q (q (w 0x13e431f89690f2e 0x22dc45a88b31e22 0x22e43f188a91176 0x337c53048a9959a) (w 0x17e4494883311d6 0x337c6e04969959a 0x1b6c38d8a3f144e 0x366441a88131886)) (q (w 0x24cc47687d10fe6 0x22a45668969125e 0x25a62fc900a9153 0x403c454c8a91fdd) (w 0x6cc7ef8079159a 0x298680281b5035a 0x36661be822f0bed 0x5e46e0ccdf1f15))) (q (q (w 0x3f947834f8b959a 0x3fbc7c5838d0722 0x1e40248acd1b32 0x204a7c5ca611fbe) (w 0x3f963f98835183a 0xdec1be8d991725 0x6d41becacd1152 0x29847c581b3035a)) (q (w 0x36ba454c0791fbe 0xcc452e8e790bd2 0x2c340248a37053a 0x3ad2530c0791152) (w 0x1e40248e791466 0x2e4e53083bb1152 0x1a4c34785411551 0x9c42e886a89d6b)))))) (q (q (q (q (q (w 0x297413981f51f17 0x29ec03c80490776 0x22a453083b91726 0x2e4e52f8dae8773) (w 0x39e41dc838d0722 0x298403c80490776 0x14ec55443b99152 0x1a3c6f886930d1e)) (q (w 0x18fc288873c9153 0x2986349868f0a5a 0xa3c14a8acd14c9 0xf126f8cacd1b32) (w 0x1245668df11b32 0x3e226ccc0790772 0xe9c1988e9f0bf2 0x37026f8c28f052a))) (q (q (w 0x3fbc56690011e12 0x2b342eb4dc18536 0xf141d1824904aa 0x2f226e0cdc1169e) (w 0xe345e4cf890bf2 0x37046f883c31d3f 0x36ba7efc28f052a 0xcd47c485f9122a)) (q (w 0xf141e38391200b 0x36646e08fdf169e 0x37061dc80790092 0x3b045ad8ea51aad) (w 0x37066e080790092 0x3b06408817b1065 0xa5414d8dc106f9 0x1e40248df10786)))) (q (q (q (w 0x37c41e18e9f0772 0x1e4024828f052a 0x2c041d1437d8772 0x366402490050722) (w 0xf1c1e28b4f00f2 0x38921bec3b906fa 0x275c024829d169e 0x9541248a6693af)) (q (w 0x77415183c50092 0x1e41dc837d13ae 0xee614a8bc886fb 0x1fc44088c1d1065) (w 0x22d24ebc8eb1166 0x23ca533c8ed1fca 0x15e25e4c91109e6 0xe4450d4d998a66))) (q (q (w 0xdf6332837c9437 0x20326e0cfbf0fe5 0x199c1be4df182f6 0x22d42fc88b286fb) (w 0x3a7e2fc892c9c4b 0x17e478e4fbf9266 0x3f962fd80489fbf 0x1fda802c49f0a45)) (q (w 0x17f4443500f82f6 0x14ec74a48879256 0x110c0d685689d2b 0x175475c86550a3e) (w 0x30342f2814b0d3e 0x3b140ff8eef0662 0x28a45668cd71f82 0x24fc3328381161a))))) (q (q (q (q (w 0xa545194b0d86fa 0x2b341c0839314ca 0x28ce332837d161a 0x5f43fd818f0f71) (w 0x29bc647417d9f7a 0x29962128ce102de 0x24bc4c48cf911f9 0x2c362fc893111da)) (q (w 0x2944408830511f5 0xbd431e8b0d11d6 0x40047128379071e 0x3e409c80ab0142) (w 0x299455e817714be 0x6b40d48e3f1d4a 0x2f0c7218a3302f2 0xf1a050c37d127e))) (q (q (w 0x390c05081ff0772 0xd1a050c93f06fa 0xee61af83798446 0x1f32050c6650141) (w 0x36bc78e8f0712ca 0xe4c7798f891d42 0xcc4187893f06fa 0x6a40d68179066a)) (q (w 0x259633280a1077a 0x287452fcfdf1f11 0x284198833512ca 0x3e1a050c93f06fa) (w 0x88c6da8ef30eda 0x9c41af838f00b2 0x6e414d83c11a82 0xf8c56988fa80b3)))) (q (q (q (w 0x32c5c68cb9021a 0x1fc4419890912ea 0x23f24b2c5f911d6 0x2db456180f91bf6) (w 0x25ea532c0cb1232 0x2c362448ac38a5a 0x3b6426b857911fa 0x1b744a08a0f0ec6)) (q (w 0x1fcc3e880cb14ca 0x23b4497890b106a 0x1642ff89651262 0x5e40508a331c4a) (w 0x38fc1be893f0726 0xcc419a8a5e80b3 0x1661be839300b2 0x24c447684f31215))) (q (q (w 0x12242a5897a8663 0x3b6426b88fb066b 0x1b7450787f10196 0x24ac494883313ae) (w 0x3dd40d981790bf2 0x135c19a88fc8727 0x1b740658a0f1db2 0x24bc53388350fe6)) (q (w 0x5e41c9893111da 0xdf40508a330366 0x25a47f6405980b2 0x28480389308143) (w 0x402445c405980b2 0x16633280588143 0x24fc50e8e3d14bd 0x1661be805903fe))))))) (q (q (q (q (q (q (w 0x20aa0ffc5351201 0x16219acf0d0e02 0x199c03c40598cce 0x39cc5c940798092) (w 0x1e414e8cc71cf2 0xbca02cc37d00b2 0x32c3f940798b4e 0x169e2d5881c8727)) (q (w 0x17e44a645ff8dba 0x388c412481d928e 0x6743e149659f66 0x23242fc88ca92d3) (w 0x2876771827093af 0x24fc5668a33845e 0x23f41b3807894bf 0x24cc4938ec7125e))) (q (q (w 0x38944eb8cdf2006 0xb3c56685731c7e 0x1f8a03cca5f00b2 0x1fc252fc8a5033e) (w 0x275c0cf8a658bf2 0x1e602c80791f62 0x1e2533c1a31771 0x29b203cc6670cca)) (q (w 0x9c42ed845904a2 0x1d125c9c2310852 0x31d41794c0d9ff2 0x15542884cf98a66) (w 0x14043f24555884a 0xd5c16581c89c7b 0xca43fa4e4386b2 0x12242968c7c9ce7)))) (q (q (q (w 0x1f9263ec52b0a4e 0x5e40b94eb992d2 0x20140c987e49d8f 0x3e3c4124eef822e) (w 0x3ef633382ce9f1f 0x2943ee4fc189e6 0x145c25986fe9fbf 0x31e43f944b38a32)) (q (w 0x4544c44ff986ca 0x1ec24350038252 0x116449e80570bd6 0x8c421485db04e2) (w 0xb2c1ae40578ae6 0x1d8c3715007845e 0x146c1f189e708b6 0x1b8e354841b1a42))) (q (q (w 0x1d9c39789570c15 0x18245be460b8ede 0x182e305857d0c1a 0x20742fc88c91306) (w 0x1fea40ec57300b2 0x3e3c5bec199031a 0x5e40b989649a43 0x23240c688329f1f)) (q (w 0x404e1c58e42a023 0x20747c7c0591f1d 0x6640cf87d8a02b 0x2594777ceef022e) (w 0x66473f8810a02f 0x5e42fc88c90e72 0x16440e9015202e 0x207640e805912ca))))) (q (q (q (q (w 0x1e402b8e510e89 0x3fe280ac81d127e 0x4b445a88131312 0x3fe6465812b022e) (w 0x3e7613b8f9d0edd 0x204c62c857906ca 0x4548018fc1116a 0x232c7fc8745024e)) (q (w 0x24fc02c901501f2 0x401c49f4c59903a 0x1dc27fcc81d0e8a 0xca47de8b6d0bfe) (w 0x43402c88cb0fe6 0x24ba2ffc8b511fa 0x249a801c48f0cca 0x207462c88350bfe))) (q (q (w 0x3fe448c8dfb0bff 0x1e449f881d00ae 0x15e40e8573129a 0x3a8a62ccacd174d) (w 0x199c1984ea38cce 0x405633388ec9ff3 0x23f44c48b9b2006 0x17fc07c811d0262)) (q (w 0x3a8c3a285731ff2 0x2bd22ffc81d00ae 0x2b42ff8425127a 0x246403c8ea30e8a) (w 0x20747d88057103a 0x1d8202bcfef00b2 0x21e203cc1270256 0x71431545ff8bfa)))) (q (q (q (w 0x199c75241c38386 0x207619487ea838b 0x204243cca8d1cf5 0x340400e90130a6a) (w 0x2364475892909e6 0x12433385fd10b6 0x8bc0a14d01838a 0x7146808143a00e)) (q (w 0x17fc47d4d018cca 0x17fe0e281431a02 0x1762611c3271845 0x8c421484591a1e) (w 0x218643083e08bb3 0x3f8a680c5fd1165 0x92466b4d0f89e6 0x33e273dcf4515ae))) (q (q (w 0x24b4751c63f06ce 0x39ec6878fbc9f63 0x1642ff8049159a 0x27ca7dec66500ae) (w 0x212c423873d1d46 0x18cc2d5866e9d47 0x1d8c3b38a1512ae 0x22ec31f85330af2)) (q (w 0x3f8e27988b3116e 0x43453b8a9d0c49 0x18962bc8b9b0ec6 0x3fe66ce810d0dc5) (w 0x189624785b10c4a 0x28543b18ff90af1 0x3a8c72886250c66 0x123c0e28fe309e6)))))) (q (q (q (q (q (w 0x18962ff8059059e 0x13cc3128fb11191 0x17fc02c82cf1fc6 0x1a4c2188a948c4b) (w 0x253c06a899b17c2 0x20dc23889e7144e 0x39443b787630eca 0x24dc29983670af2)) (q (w 0x3f8c31288cd10c6 0xb3c2798ea30116 0x189602c85ff038a 0x36ac54ac29919a1) (w 0x123c4f4852d18a2 0x17942ea841b116e 0x2a540064cd1959a 0x20da006cc51141a))) (q (q (w 0x123c72889e717c2 0x14b42bc89e90ec6 0x106c0e48cd1001a 0x331c2f28ad70baa) (w 0x16416784f30c4a 0x15c7de81c50bfe 0x31e43fa4625959a 0x1896333862499a3)) (q (w 0x18927d8c36714fd 0x176442a46258cca 0x15c7808049159a 0xa640f7826c9f7b) (w 0x400e2f48d489ff3 0x240c1b3881d1079 0x13cc47f88ab1182 0xd7c6dc5013859e)))) (q (q (q (w 0xb1615a82c5068e 0x297413b881d0765 0x15e43b7872f152a 0x404c00685e50a5a) (w 0x3c040248fbd2006 0x230402b82cf09e6 0x17fe2ff862500b2 0x17fa312c5fd0091)) (q (w 0x3d122ffc6650cce 0x2ffa40ecad70492 0x390a7dec0550012 0x10ac5ff4c6b98d6) (w 0x401e80381432027 0x199c80385fd10e5 0x21ce02c88c90bfe 0x3ef67218fbd06b1))) (q (q (w 0x1862809c0092025 0xc340fc8213177e 0x149429380a90ba2 0x20f463b830f0a5a) (w 0x3c0c165835d0c7e 0x404c74880490cf6 0x401c0248fbd06be 0x199c43985ff00ae)) (q (w 0x199c2798ef883f3 0x3d3a0fcc1f90092 0x2b340fc8143045e 0x17f446441f98bfe) (w 0x179421285d48597 0x2b342ff805710e7 0xb2c02441f983f2 0x2abe5668aae977f))))) (q (q (q (q (w 0x149c250842b0cf5 0xd9c4e4442b8a4a 0x17f44598929125a 0x124557842b0a5a) (w 0x1642ff81f9177e 0x10ae02c81f91f82 0x149c2ef852d182d 0x2abe31f84250baa)) (q (w 0x2b344668e3d11a2 0x14b463a8a60982f 0x17642ea85270bbe 0x2abc45b8367084a) (w 0x37ea530cc17159a 0x7e42158a61124a 0x3f0402c80570bfe 0x346a0fcc1f900b2))) (q (q (w 0x21cc0fc442b85d6 0x7e62ff8057159a 0x14aa2ffc27d0f9d 0x19940fc4873884a) (w 0x2496751885483f3 0x298646885411009 0x2734557c48f1bd5 0x215642a873d13e6)) (q (w 0x23ec494801d11d5 0x305e2fe885b11b2 0xd7c28c8eb51205 0x175c69b841b0bbe) (w 0x305c024822f0bba 0x1d8c3b289e7144e 0x215408e8dd30af2 0x21565668ad101f2)))) (q (q (q (w 0x278c024827715bd 0x23ac47788090bfa 0x13cc4718f3f117e 0x16433388551792) (w 0x272242ac1f90ae6 0x27341bb854109e6 0x199c39e89f31096 0x215409281310e92)) (q (w 0x2b340fc805915a2 0x215668782ce8e93 0x2abe4668aaf11a1 0xd2c1938237134d) (w 0x1cbc35e83af0692 0x27242cd86450ede 0xd9c2998cf90af2 0x123c3714c1798c6))) (q (q (w 0x3f8c5578c17126e 0x1b8e167808b01f2 0x2abe1358f8b1cf9 0xd2c33782370f55) (w 0x1cbc35e89571966 0x177c34787b10f5a 0x14f41868aaf0bae 0x31dc18783210a7e)) (q (w 0x22ac31f83671406 0x23e447d88ff1206 0x1b8c46088d510a6 0x3e417b88550092) (w 0x2940558057159a 0x1643a481c5124a 0x1647e0866703f2 0x10947f541c58e92))))))))) (q (q (q (q (q (q (q (q (w 0xdc44e446e3959a 0x2334468880514c2 0xddc5f24855914a 0x294c5618c76924b) (w 0xd2a492c9251006 0xf435e89a7046e 0x20dc45b876f064e 0x12dc17088dd10c6)) (q (w 0x191431f83771b36 0xf6492859b1552 0x1774296822313e9 0x22ec529842512f6) (w 0x4a408f8855007a 0x3e4371808b015a 0x7147e08acd15a2 0x7e402c82f70e92))) (q (q (w 0x2b5c56881c8807b 0xd443278db8838b 0x47456685e515ae 0x15c2b98acd038a) (w 0xc32327c03d03f2 0x4c40e246e3861e 0xf456681f90c9e 0x1b8c1d941c580ae)) (q (w 0x3ed44a9830c8c9f 0x279c52e851904d6 0x14b42bc8763152a 0x2ac052800d09e6) (w 0x106c33381c9059e 0x39ec56885d51a92 0x3e402c85e515ae 0x15c01e8acd03f2)))) (q (q (q (w 0xbb41cd46e3838a 0x1a8c08f839a8e93 0x352428f81c918a2 0x2b5c73d8ad10baa) (w 0xf40e286e30bca 0x7e402b8059159a 0x67c3da403d8cca 0x3e3c01e41c58342)) (q (w 0x67c7ef817483f3 0x1b8e77781791096 0x5e437180a502e9 0x25940fc8059007a) (w 0x2f2a01ec03d00b2 0x19ec02441f988ee 0x1b8e01e88868cf7 0xf43b089a91d49))) (q (q (w 0x123c66048559ca2 0x1d82443c8f10d52 0x15c3718acd0bb2 0x221a492c665007a) (w 0xcb2443c10d0eb6 0x2e6c120820509ea 0x32cc1718693075e 0x4340c683670a66)) (q (w 0x254c743432d9072 0x106c75082c516e2 0x2a542968223155e 0x35cc0068ad70baa) (w 0x1ebc801832d1272 0x22e4443872d0e3e 0xbdc478848f0286 0x20e40c689210c02))))) (q (q (q (q (w 0x2402c88cf10aa 0x2b3402b86e3124a 0x199c01e8901126a 0x69c0ba400d8cca) (w 0xcb65608d5c858b 0x6d439880eb1ea9 0x21560a48b668dc7 0x2ffa443c475036d)) (q (w 0x28b2099c0090266 0x8bc1574925825a 0x167c2d0861693eb 0x298653e868e945b) (w 0x2f5a53ec0f9160d 0x4ca26ecb3b09ba 0x179c59d4133884e 0x2a5658d8505166e))) (q (q (w 0x358a229c4531ea5 0x3b4c2ee4aa98546 0x2b0e0ca87b4955f 0x1fba5e5c0df02e9) (w 0x66c3db4bd78322 0x2b0c3ec4be58322 0xddc31f8a7e9587 0x21c127806297ff)) (q (w 0x91c4fa424f8102 0x186c2eb86170432 0x305e0d6858a93eb 0x31d6093812b0e89) (w 0x345a63bcb3b13f1 0xda41e24cc1845a 0x24641f04369878e 0x346e18e87f29a1f)))) (q (q (q (w 0x21ea225c44b0ba9 0x2f945614d7386ce 0x2f965a7833e9587 0x1fe2591cb231119) (w 0x5fc3db4deb8192 0x43428b4e3d8312 0x3a8e4a787571d0f 0x3f3c3f68f171059)) (q (w 0x3b4e1c682b89d6b 0x20143f2817b1049 0x3c5e0c287d89ddf 0x3d3e081837110f5) (w 0x354a6adcd5b1181 0x69c4ec4f5381be 0x3244a24f8b99ca 0x66c3e54f319e62))) (q (q (w 0x381a0e2c1c50fda 0x17a46da4f8f8552 0x17a630e861b0b86 0x3ad23d2c4490f49) (w 0x3f6c3df4fbd98ca 0x113c59b4fc19a56 0x28e43d2444f8892 0x3b4c7834fcf8886)) (q (w 0x1ed27efcf8f1492 0x401e0c48fe3830a 0xc02809c4810b1d 0x1f3a80bc31b03ce) (w 0x114404250198516 0x6cc25144498892 0x3c5e0bf8f1688a3 0x2f8280dc2951c0d)))))) (q (q (q (q (q (w 0x21ea5ccc18d1732 0x20b280ec10306ca 0x3484461880d02fe 0x230c797882c9a43) (w 0x282c0b2496592ca 0x407e19086ac9e5f 0x230a810c1c51d71 0x404a75cc1c51d72)) (q (w 0x3ce475a5013836a 0x383c59b502382f2 0x264e4c988caa04b 0x1fea813cbf70765) (w 0x3bbc78b87db0322 0x393e07e8e4e9ddf 0x3d0a52fca5f1159 0x4740e64f178532))) (q (q (w 0x9dc13850298242 0xf0c5a88b52a057 0x61c3f14b51878a 0x12040d5858e96a7) (w 0x2f5e5eb880ea05b 0x40be3fd81950f71 0x2aa2818d02b0765 0x17948124aa98552)) (q (w 0x38f481750259452 0x3a5456787949c7b 0xd245678aca9d2b 0x40be3ab8518959f) (w 0x114e68184531041 0x39e4681c29d0091 0x3d3e29d8f4ea067 0x136a81ac10310f5)))) (q (q (q (w 0x367c44d4a119422 0x22ca6cfc8eb1066 0x204281bc81106e2 0x1fc445988330eda) (w 0x40e64f58c1e8edb 0x36ba526ca4d0d0d 0x3c3a81dc33b0672 0x31fa787c165129e)) (q (w 0x8bc557503d8a76 0x37c06d873ca07f 0x41060d28d9302ea 0x1fd2821c9d30af9) (w 0x2743995045833e 0x23c399409d8962 0x17cc69c44b18972 0x1cce8218a728973))) (q (q (w 0x30c07a808f02c9 0x1f4c0ce87f4811f 0x17e44944d399c6e 0x3194823c92f2087) (w 0x5345878d78a093 0x2212587c391071a 0x4122825c29b0bf6 0x1cf40b98021161e)) (q (w 0x1f4c82288cd02f2 0x8669c87f5033a 0x1f4c01080a519b9 0x1fd2010c7f5033a) (w 0x8601088150326 0x8441b81870fe9 0x61c0ba88368043 0x860bc80210fea))))) (q (q (q (q (w 0x2c3e2c5901319c9 0x163203dc07b02c1 0xab42428d39811a 0x2240ab83c4a08b) (w 0x36c42c684152096 0x2d0c59d9045125e 0x24345bb8179161e 0x243423a891d0042)) (q (w 0x4fc67240898042 0x24340bc891d0b1a 0xe3474c41578042 0x13240748f0b1c16) (w 0x1648208b5b1372 0x286c54084670dfa 0x24340bc85fb0092 0x1f4c0c188370042))) (q (q (w 0x55c49d87f50112 0x3cd44974157923a 0x5e4010890d02ae 0x3cd6154808c961f) (w 0x2ec6c28bbd0e79 0x33942038f351af2 0x24bc5248b0f0b02 0x24340bc891d02ae)) (q (w 0x1f4c0c188370042 0x162a044c7f50112 0x247404481579b12 0x226010890d02f2) (w 0x84486891d0dc5 0x22440a818f0fa6 0x4ac66240898fea 0x294705873c8b03)))) (q (q (q (w 0x24340bc89a302e6 0x1f4c0c288370042 0x233413b87f50336 0x2347c546e38112) (w 0x9fc49784850dce 0x247413b86e3110a 0x844868185106e 0x64440a819b0fa6)) (q (w 0x23604488cd0fea 0x4fe704813f2059 0x243448e855b19ca 0x1f4c0c288370042) (w 0x1fd40c888150336 0x38d213fc089119a 0x61441b827f0dce 0x66c3e98021121a))) (q (q (w 0x1b8e04488cd0fea 0x25f62b0839712f9 0x24dc1b38ac1135d 0xa5c1118d7912fa) (w 0x382c18b8275162a 0x3e439e889f004e 0x5cc0528abd116e 0x1b8c02489a31a3e)) (q (w 0x20540bc891d011a 0x20dc0cd87d30322 0x22446687f5030a 0x3392046c021121a) (w 0x56a14bc58b205a 0x1324046805f022e 0xa5c13f858d1c12 0x64441b87d3102a))))))) (q (q (q (q (q (q (w 0x23343fa81850336 0x5e4010890d0112 0x8bc5814021923a 0x33fa044c04900bf) (w 0x3243fa408d8bca 0x9fe0fa898082b7 0x1f92264c56b1181 0xc2413a46e38306)) (q (w 0xf44674309845a 0x18fc50b8b4692fb 0x2c0c00549af9db2 0x1452524c22d1ba2) (w 0xd72587c74d147e 0x161422d4cc59d8a 0x37c06d884a99ff 0xf6c23c88609b13))) (q (q (w 0x17146614e3587aa 0x3b66247851a8b8b 0x1227c5c2ed0d41 0x1d5c28d50418532) (w 0x41266be84a6a08b 0x7ec0118e5d0831 0x2c0038e968833 0x12274bcd130017)) (q (w 0x13c12b504b9892 0x1fca041c4590106 0x2ea41f04257862e 0x32da826c0b3158e) (w 0x183c707504f9b86 0x9c414050518d0e 0xaec45a428184ee 0x13dc4e08544a0a7)))) (q (q (q (w 0x151613a804889ef 0x270645584711e1d 0x41563f280cd1119 0x90e121823d0695) (w 0x2fe2591cbf71645 0xaec5714bf78aba 0x15840d8858a95c7 0x6ac816895e97f3)) (q (w 0x15840d3858aa0af 0x257e4ec895ea0b3 0x19dc23f86951c4d 0x194460446958ca2) (w 0x30260a486a293b3 0x11f282dc5c10c39 0xe862f983a10ca2 0x11f608690451335))) (q (q (w 0x1a8282ec48f0a2d 0x2f3c455505f9442 0x2dd46f04bcf916e 0x114c7778bcf0e02) (w 0xa45cf8177046a 0xb3c22d83e31b1e 0x2b5c1118d631c3e 0x14b462d835f0972)) (q (w 0x116434e869f0836 0x17042e186770c22 0x1ecc330865d145a 0x19de4de865f0d2e) (w 0x107c2f280b31899 0x3bea20fca2d0cee 0x36ec1d882771cf2 0x1cbc566835f0732))))) (q (q (q (q (w 0x31345b546778ede 0xe6c1d882771cf2 0x365c234846f1b76 0x1a761af847708e6) (w 0x1a745e7c24915ad 0x15ec3b7872f0cee 0x11dc6cb85e508be 0x19de32e8acd08e6)) (q (w 0x2b3433b8bcf1e0d 0x19de20f84730cba 0x230c45687a31019 0x7742f98e0e8d3b) (w 0x88c56b4bcf88de 0x36ac1b280fb0696 0x1e740774e1f9d86 0x1dbc35e8e1f1452))) (q (q (w 0x36ec7838f870af6 0x365c22f8bcf046a 0x1a82077c47708e6 0x11bc5638c5b0ca2) (w 0x19dc0778a29179f 0x194471540ef883e 0x3bc0ec85c3158e 0x2dc447a40ef883e)) (q (w 0x3c3c4554677915a 0x1dbc38089c09c3f 0x114c33b857b190e 0x183c62685d50836) (w 0x1a1c56686610cbe 0xbb41cb83850cba 0x365c234846f08be 0x194c0ef847708e6)))) (q (q (q (w 0x387a33bc1db046a 0x3e454689c19bc2 0x15ec3b78471190e 0x197c2294c4d88be) (w 0xd9471088ac9bc3 0x22543f68a5b1e62 0x378462688c3101a 0x2f3c82f90510666)) (q (w 0x77c32982350cee 0x365c23780ef03b6 0x3be20f847708e6 0x8d657285a3095d) (w 0x3be20f80ef0a5a 0xd7c0d0827713e1 0x28a43e68e790a5a 0xcce4638a0d120e))) (q (q (w 0x12be2e18e190d0d 0x9cc6988b9f164d 0x288430a8acd103a 0x11dc239833308de) (w 0xe1432e868708be 0xccc77e82ed072e 0x117c23b84730cc2 0x12be34d8699095e)) (q (w 0x12bc124865d154d 0x18562f28e0e895f 0x11cc199846f095e 0x8d611a845f08ee) (w 0x3c24199c1c51185 0x107c11a80ee895f 0x3240c28a0681df 0x107e0c28f30846b)))))) (q (q (q (q (q (w 0x171a329c22f2061 0x13e461a46778432 0x1a6e18e8b1e8d33 0x107620e87430449) (w 0x146c11c804b085e 0x1d6c1a683491d0e 0x18ac3c8878f0d7a 0x8a41484743821a)) (q (w 0x27c60c28b6c8523 0x9c252dc4770c35 0x2f3e1178aa7853a 0x15042758b1b11c9) (w 0x30d67348a030a5a 0x14ec4728f7911c5 0x1ba2471c8f30a82 0x30dc3d581e7006a))) (q (q (w 0x51c02e82450efa 0x30d432188e30d26 0x6543698a2711d6 0x202447987270e56) (w 0xd7c1c18385075a 0x8bc64a835501f2 0x9dc30088d3109e 0xa7c3e3829d117e)) (q (w 0xd64788a9105b2 0x3d2a0cac18f0fd1 0x3d421d6c1791eb6 0xdf2321c9cd1e7e) (w 0x2a7c15683c7066e 0xcde0bc82cf0036 0x12143738f350b1d 0x64c0bd88e51052)))) (q (q (q (w 0xdfc37588090fd2 0xab479d8c65169e 0x22fa1bec33702f2 0x3e1419b837d075a) (w 0x16219bc37d117e 0xdf600d82f715d6 0x23b45a7829b0b21 0x20a219bc179066e)) (q (w 0x64c472817b1e8e 0x1fa41e2837f1012 0x3cec19b86eb054e 0x1fa1d6c17906fa) (w 0x2d641d6812b00c6 0x64c0bd88e51052 0xdfc10d88090fd2 0xa9c70383c5078e))) (q (q (w 0xdf479d83370dd6 0x3e0c45f433782f2 0x3374404437d866e 0xcdc45f85f506fa) (w 0xeb408c85f4875b 0x202419b88bf059e 0x2c4472433786fa 0x35fc0ba40b1866e)) (q (w 0x20244148d1f0036 0xc3f4818f0306 0x2c419b87c702f2 0x39fc6c989cc8163) (w 0x1f1c3f4818f1012 0xdf60bc80b1066e 0x1f1c1be8fa51051 0x654404437d866e))))) (q (q (q (q (w 0x20a408c8358875b 0x3e4c0c781831012 0x1f1c47483390fd2 0x8541be801b066e) (w 0x16460bc83c50786 0x16440bc837d16a9 0x5c405d80e88b23 0x20240c18f3f1052)) (q (w 0x5e42c881950fd2 0x6c05883370f8e 0xdfc1d640b186fa 0x1f1c1be801b0162) (w 0xcdc3e3839f066e 0x2ee1c38f7e8163 0xf020cacbdd1b31 0xb6c35743378672))) (q (q (w 0x1a8432886fc85b7 0x1c94329437d8b12 0xe7e29a8518870f 0xeb61c28b8b0d3d) (w 0x30ea2c8c22f15ad 0x164400d45f5840e 0x190a374cf7511da 0x19a2321c0bb1576)) (q (w 0x3b5c13a46eb8cd6 0x13ac25b88090c86 0x1844526868711ca 0x175c6e18b8b0c26) (w 0xa64548827711d2 0x2b7c47888ed045e 0x23cc7ba801b117e 0x6c5e786eb0dd2)))) (q (q (q (w 0x190e5668f7511da 0x185c13b85b712b5 0xc746de46e98c36 0x16e321805a8dd7) (w 0x3e9a321c5e512a5 0x1f1e1db872b8682 0x16c31085fd1515 0x1e1c32e80348fd3)) (q (w 0x1e1e56a8d9a806b 0x2242404cadf0091 0x6c54882c9006a 0x3dd4476829d00b6) (w 0xd43f48876806b 0x6c3f4887715be 0x3b9c3368d6c8037 0x1d7438980d71b06))) (q (q (w 0x123c3ac878d141e 0x32a46b7834a806b 0x173422c405b86e2 0x19b63d9859d166e) (w 0x1fa627684f10e75 0x213e39287971711 0x260464a80271aa5 0xf0c10a8f9290ef)) (q (w 0x3eac34f4891878a 0x354c0148c7b0c62 0xac2471c38106ae 0x387434f88770bca) (w 0x238c6f782d51a8e 0xac61c08357014e 0xac402ac05508b9 0x31ec1ab80a71a5e)))))))) (q (q (q (q (q (q (q (w 0xd62158c1a90702 0x2284565835f0466 0x34ec268865f155a 0x224c244887291c7) (w 0x3d4c00d896109ae 0x289c4718a150182 0x33ec6cd87630eca 0x22542a081790fc2)) (q (w 0x228c0d28801035a 0x224a471c89f0562 0x2bac4b084d91862 0xd5c1af89c91142) (w 0x28542a080c111c6 0x1f8467d8d9b0ec6 0x20040d6889502f2 0xac4451889f034a))) (q (q (w 0xc8c3228b4691c7 0x17421f85e1039e 0x124408086b107ca 0x106c2128893172a) (w 0xf8c22d845d08be 0x135c26c83e70066 0x1974556889b1142 0x279c4ab88e30c42)) (q (w 0x1da43b386cf142a 0x15046cd876f0ec6 0x223c44b82b11146 0x1efc0bc80c11082) (w 0x33ec0d288010352 0xce3f081ad112a 0x106c44981030a31 0x13641f1845d15a6)))) (q (q (q (w 0x4064458a1513ce 0x210a158ccfb0af1 0x37c06d84e700aa 0x15606081010036) (w 0x36c2ee84291085 0x40400d859301be 0x69440080c100aa 0xac43b1803319f6)) (q (w 0x5e40d688950fc2 0x10945898ce28067 0x43407d88931002 0x1e6c1a540559132) (w 0x179445183671d9e 0x17742ea82230bbe 0x2bac00d85930cc6 0x345c2e88b368203))) (q (q (w 0x13a41f7845507d6 0x146c23180c10912 0x1c7c35d875b02ca 0x1094449841b1132) (w 0xc8e1f58b108563 0x2a4c52e43e5a04a 0xd9c446829d146e 0xd2c1af83e51146)) (q (w 0x6c57582230ba2 0xd9c553888c87cb 0x14b458d8894887f 0x279c28c8b9508c6) (w 0x3b3c21f868f0f4e 0x175c56b85df1146 0x2bac00d85930cc6 0x10fe21288930836))))) (q (q (q (q (w 0x272c3df818b1129 0xac40bc871508c6 0x2bac00d843f07ca 0xac659d8b1a8317) (w 0x3932273c5fd10dd 0x62c410817701be 0x6c44d842909ce 0x5540a984ce8bc3)) (q (w 0x195c1e383c114f6 0x137c72e81d7041e 0xa74331845d04e6 0xa7456d88430936) (w 0x4041f085e5111a 0x2bac44c8b130baa 0x6c2c985d9187e 0x5245e541018686))) (q (q (w 0x228c40086a301e2 0x2c6c44a8b950a6a 0x1d6c28c84630a5a 0x17441f288210e3e) (w 0x178421f818b1126 0x6c080841b084a 0x208468a81768203 0x176408080f900aa)) (q (w 0x220a02ac01b0b26 0x5dc43b8101845a 0x13d42be41539a4a 0xf9643b81768317) (w 0x22744e884731831 0x228481385f90e5a 0x10fe446845f02f2 0x13d42be8a250ad5)))) (q (q (q (w 0x27647a788a28937 0x22540d386fd1002 0x10fc32e889f0936 0x1f8400d81791132) (w 0x10fe449845f04ee 0xeec0198db31001 0x10fc44d44cf834a 0x2b4c2e88893099e)) (q (w 0x88c20d83e51116 0x382c559827508ba 0x2c9c06080df0052 0x10fe001817702e6) (w 0x336c4518c5b18a1 0x361423981c51d2e 0x17e444e904b0532 0x8bc44581391136))) (q (q (w 0x1400182591132 0x9dc21f8ab301f2 0x9c13a82231c16 0xa7467b44cf911a) (w 0x382c22e8425099e 0x121c22c44cf8052 0x17ac2e885e5127a 0x33ec63188a30d46)) (q (w 0x52444a888d0fc2 0x69c0a581a50346 0x1400188930272 0x133c0ba8179087e) (w 0x222c139827704ea 0xd9419644df9302 0xbd22ecc88d065b 0x412405f862f0c72)))))) (q (q (q (q (q (w 0xef40b78a6f0a46 0xa741dd81ad1b4e 0xfbc03e87bf0bb2 0x46c5698ce11002) (w 0x9dc44584df084a 0x9d413989810446 0x10fc07c80051132 0x3b8a05fc4cf02ea)) (q (w 0x2e2c72f85691642 0xa746d3835514de 0x4e41178adf1a6a 0x22640d281ad0352) (w 0xbd60f880050006 0x15ea1dec9e70a31 0x3e444a85351996 0x224c22f841b02f2))) (q (q (w 0x4644008ad308ba 0x2fc015845b087e 0xd5226fc4cf02ea 0x2c0465b8a330c6e) (w 0x11cc15981db196a 0x2b7c03e84df0b0a 0x108417a81f1045e 0xac22d8ad308ba)) (q (w 0x10fc2678175017e 0x361430a88a285eb 0x17e44f3889d172a 0x1f8467d857d0ec6) (w 0x4e40d38149112a 0x106c22f889305ea 0x226c22e845b15a6 0xc44c80bf0056)))) (q (q (q (w 0x5e421f80f9000a 0x345c05fc4cf02ea 0x14d40bc887c85eb 0x106c354443f9126) (w 0x134421f8519099f 0x33da21fc8930a6a 0x3e4445843f00aa 0x3c440081530252)) (q (w 0x8c442180a502ea 0xcb202ac0bf05ea 0x1efc44e888d0516 0x22540d584731372) (w 0x294400817500aa 0x54c44580f901e2 0xbd411888430446 0x2b0202ac45f017e))) (q (q (w 0xa2c1b28d5d0206 0x25ec44e888d1126 0x11cc7a387bf1002 0x222c0d581a70b0a) (w 0x2c8c2d5867481e3 0x19744ab889b1142 0x15f45c1889f0ece 0xca145c7e10936)) (q (w 0x224c14581a51bc6 0x37ec019c1790182 0x6c07888951806 0x5dc0b980db0152) (w 0x54c44c845f00aa 0xbd411888430446 0x40c1cf4055817e 0x228c6c789bc81e3))))) (q (q (q (q (w 0x1efc2328d99113a 0x1d8c078880119ba 0xcc3a68a15147e 0x36c601801b09b2) (w 0x210c44580c102da 0xce0bc889307c6 0x40d4451835f15b9 0x224c40085351e9e)) (q (w 0xcc0b9428b912a 0x2254145811502ee 0x210c11181531116 0x338422d80bf0462) (w 0x11642e884210836 0x262a019c2f500aa 0x118c6eb428b834e 0xa2c4008365206a))) (q (q (w 0x106c0198b5b111a 0x15467084591126 0xbd411182311086 0xce05f81531116) (w 0x1f8202ac4630b15 0xa1c80f40bf99f6 0xa1e1d883af0506 0x152c47e8da50a31)) (q (w 0x31643a242f58a5a 0x8bc0fa8d37059a 0xe141c48f88873f 0x17da1cfc1ef073e) (w 0x3b1441f8c9506a2 0xe7e1cf81ef1232 0x92412a883f0bad 0x7d4635439f873e)))) (q (q (q (w 0x2e9c3a2443f873e 0x2b340fa843f0156 0xd54113839f059a 0x3b82166c39f044e) (w 0x3b145188745045e 0xe7c0f78919059a 0xb364c081f5087e 0x1fca1cfc945075d)) (q (w 0x123c515443f830a 0x18cc2478b0e88cb 0x22e418c88a489bf 0x23f408688b48bb3) (w 0x17ae7d988c28bc3 0x320a317caa1121d 0x1622c0c5810466 0x17cc52e40598cc2))) (q (q (w 0x2824773463983aa 0x1c56066865789b2 0x18dc33f85cf0a19 0x2cc407745cf8c5a) (w 0x1da6066849a8cff 0x22ac45687e3116e 0x179e2f3904c90fb 0x3e42471c361039d)) (q (w 0x56c0b248e98852 0x23ce79487f482b7 0x24662378bb5158d 0x24ba4a2c425143d) (w 0x24a456685f915ae 0x1a5c10c89bc92a7 0x26e6212893c92b7 0x6945e18a8d1121))))))) (q (q (q (w 0x273608c838b06b2 0x276618b80c912a9 0x175a504c0ed0fe9 0x6143b54a1f8f66) (w 0x1f403d4a2b862e 0x28c6117804880f7 0x1fc2548c2930f39 0x20cc549c909030e)) (q (w 0xec44f082f2953f 0x2a8627a87b493c3 0x22fa56acd8d13f1 0x3fc448544c98992) (w 0x2c3e6ce882c95bb 0x1f3a588cd951185 0x271e4648833138e 0x175a48ac5f91229))) (q (w 0x258447e4ba7845e 0x2f760b28838976b 0x300e24785331d45 0xf1a60cc4f31b35) (w 0x6d60da8c358536 0x13d461dc0cd09b1 0x189b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682832433320),(6,9150566945894354174049),(7,657604719695413264),(13,14362787926),(14,19109721485375914416294164928141738016),(16,16241279009),(24,11843327642267988451354),(25,100067303481398),(26,859166961513258265664530341919),(27,954875282531164297),(30,1116993321895403617),(36,1425454),(42,1013430874652540982),(43,1117024661265236065),(44,1581239),(45,940929337986776363627123548186),(47,12550791337),(53,122406174417886809864421391),(54,1139544311153205436),(60,9150427321111833264248),(61,66498631664601462463430801),(65,8744693536428313944200),(68,12550742062),(70,1139543211641364637),(71,708186330525489717430808944659),(73,58654213782778251633642296189116481565),(74,1017924578943811722),(77,282270278373146871828672757766),(78,16617236416925606785221221818539524102),(80,9150593984536695742522),(81,9335174022963675136160),(88,14362001441),(89,136905372827849),(90,132506721984657),(91,212523165492200682788326650029407069528578917757329434),(93,7896057746692873887830),(95,100062068416566),(103,117570471175457090184601610),(114,963879732268687506),(115,117659959279767),(117,15302631641),(119,1139547611097399488),(120,12765583798203610259485),(127,15168282794),(128,842273197621698699),(135,122407096840672632358789126),(137,1825580289944514897476308764278790),(153,1089991520709730443),(159,8412728724089436627089),(161,6899906538516784431238),(162,117570471193471488694116358),(167,16616688732437931716369072554770653190),(169,6899902034917492572214),(171,1026944424595423389),(173,86447124840018257652211738),(174,66498041368793302982434970),(175,8117274542246028476477),(183,1080987070703943824),(190,86871888756769),(192,3579078221848289452046),(197,12986944724889504055321),(202,309520072655047512639608127520),(215,106114483200145),(218,1013416031379906705),(223,10847144907794660253702),(225,203417369329699),(226,123154966519841),(227,1139547611231649980),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,95117554827398),(233,99515601338502),(240,23757373539),(246,1468229558448218118),(249,5756041752418271895585),(251,532377389982186944115485311111),(252,16174424203),(253,100066833784966),(255,9150566911255912357917),(257,299616552599018869327990562838),(261,1139531664621772981),(274,1342097980676988938),(282,2398324453952576544793),(287,819690869933482001),(289,1414190210337841178),(293,1067478468093370536),(295,62871669612204502599942280),(299,1080925487582617655),(301,86742825904327641916506138),(302,3288653839),(317,122105197422654854925770786),(319,102816619552903),(320,1080957378721488945),(322,123616834470152191827386402),(323,7870367244415686452791706793541649),(324,10551929453568162258958),(325,123705729720467),(326,2271877479334687806636249575604240),(328,11745468561),(331,68917073725732523370324113),(336,869295894763380881),(344,8892357587952868188364),(347,1139543209292456105),(348,1121502422705283232),(351,11289920813158069854226),(352,11289920815357093109778),(353,76472970675220451356410024),(354,123705729720470),(357,12885426223),(358,1080966727188471920),(359,117660630597718),(360,1094477525801844870),(361,837769598330101906),(362,1089971177462849682),(363,1089973376486105234),(365,2312442301262406305528384630046738),(368,4612122915974116999197),(369,114859759342597481028821024),(377,14020088509750865256508),(378,7018340193067207576197054755061791),(381,8301994203254759858316),(386,29319808829438023770046493),(387,75264524628598619060306077),(388,6899906540717217079435),(389,8043483056850581823504),(401,16174997705),(406,19647221500734295620403217),(408,9150666047630171045977),(409,1008911879311720481),(410,981871590654828571),(411,1121502422705283248),(414,15906504875),(416,136351858475181),(436,623996740321928747607938826396),(438,75264524628598617919791264),(444,1414224295265525810),(446,76473745596118427521188028),(451,15200959386078618779680),(457,1080925489058799639),(463,19647258430245742634549270),(464,76473745654651475627057297),(469,130305752432815),(470,1139540460647653546),(475,139104932995265),(476,1414234198319259698),(478,1860037229746405402),(479,1017933924792647818),(488,11584893080700599877643),(489,14794739153262386675778),(498,842269348257284234),(500,136355079839911),(514,125359024062618),(517,139104395796656),(518,125359024185548),(519,132506990485680),(520,6494010606653822566534),(523,15637487750),(524,70125667467947570286100647),(526,2804242894467625213962),(527,2398346975798534291481),(533,139102986346675),(537,9187505493131415617696),(540,869298093920854161),(543,1080925487582421023),(546,1008906378531954727),(548,995408229403197585),(549,124258841370826),(551,9150670553429292196040),(552,9187505493131415527581),(553,117659959279639),(561,14564114486),(562,86744892187379471762055193),(565,125358554357905),(568,3547423),(574,27506087995559712257204238),(575,1085492869623087313),(586,9187505493132287672477),(589,284755528844462396549617623062),(593,9187505493131415257245),(596,133055739748507),(599,1008911880117420065),(600,16617236399593237087901235419493253126),(601,7018003431059210846814719629803530),(603,4612122915974116933661),(604,1139543210836074669),(611,1117027412326662344),(612,846816881224440323224990384150),(615,14362394699),(622,1026944424797216983),(623,34760011924706101771714630),(627,100067235913782),(635,168796671290074395025922142542957067337753),(641,8412728728488557338784),(646,1139516821147631786),(648,120960977551507),(654,9003105606939358675099),(660,1414224301640867890),(674,11409866798),(680,1026942225773822109),(682,1135039062661095571),(693,12618090910408166268950),(694,12987016787981636993041),(696,76170591763467142023053466),(699,12987070831177367224400),(703,2535600816706162261665970299076633),(704,73146911988711186133827723),(707,123709622403233),(712,1139543212044017839),(713,1859799),(723,15532703502249109282872),(735,13282160193960348811304),(738,76473450448213247631392937),(739,136355549880488),(740,131957033337013),(741,136355079848104),(743,1139544311622803643),(748,9150449853946866901047),(752,8855419042361449373723),(753,1639371844329504812),(755,1121528813668958413),(756,75264524538501884481355806),(757,1008911873942495263),(759,13960290439),(762,2271889873848535090615370587144226),(763,1135039062660710570),(767,648574425796845615),(773,36574175444400737622622240),(778,9335137994165582364860),(783,8892393620597372199057),(786,1425511),(788,9187564041576979701936),(791,1117015859333177401),(793,12618090910408166268998),(794,8412728726285708402833),(796,1139547061341257901),(801,139104395665589),(803,62476231120297846563851675032787419202),(807,792336940066679315466660741152),(809,11806758476516061282336),(811,284752808613717738307371589654),(812,8265123232005697019962),(813,616567288136508743590943850657),(822,132506386563272),(827,136355549880497),(829,95667310641286),(831,9335174030110702010560),(834,1085482419967213724),(837,106390084339080283384422432),(842,76473745672688417816453336),(843,139104395854000),(844,12618117929806504124441),(845,13873000948669119651865),(846,792349332072929274772731658272),(851,14351864145614343323654),(852,14362951814),(853,2329486767356351424437063343924869841002446768916767563810),(854,14315123789751604543522),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,309521584070576447955929595929),(860,3481903),(861,3514655),(862,3547451),(863,37782916774058281973399612),(864,3481873),(865,837748702038147105),(869,3449113),(870,3514649),(871,3547417),(872,188030850195478),(873,3416349),(874,3514653),(875,3547421),(876,1544764912113598486),(880,9150593972441799458873),(881,864726315042070545),(882,213860112490506),(883,1085491220019667089),(884,596758433233301089616807788576),(885,299616551934913580619228512281),(886,14352026281799475060742),(887,1117010367546597430),(888,3219811),(889,3350823),(890,3219763),(891,3252531),(893,3350827),(894,125359426797777),(895,3689727158897085054986),(896,981870484633411611),(897,14647165200672710262850),(898,3318087),(900,1121528812326486185),(901,123709823778905),(903,16926990841650492131688462),(905,3547447),(906,284752808613717738307371589657),(907,3350841),(908,3383611),(909,3416379),(912,1711498158918041660),(913,80273610948675),(917,9335169526508725649581),(919,3547457),(920,123709823656081),(921,240186966941167111731060932625),(922,14942313105852063088706),(923,711649014735487006),(924,80273610948710),(925,15052993570294320398402),(926,1089951383434608754),(928,16242278619),(929,284755831075894770665110487071),(930,1080944184179867760),(931,9187564041576979857568),(932,7084401006901038776476),(933,1418702609883824188),(935,1026942225639629000),(936,1589839395187032124),(938,2842945),(939,2842911),(941,3514715),(944,1116972981198831736),(948,284755528844462396551161184281),(949,16926990841650492131713038),(950,56220880485825171643924522),(952,3579060201952221806617),(958,33853944681719847509622818),(959,1819515829424324652),(961,75264561522086766345658570),(962,109412615340170),(963,309521583664748076135027572765),(964,13688047119174080364604),(965,3416435),(966,3449203),(969,12987052816778589241376),(970,11585118278274758623261),(973,1418702609883955260),(974,1026919683100868776),(977,11806208973589243494429),(978,132505983885488),(980,16175079626),(981,2454431560583041301546289728946210),(985,2040035),(989,1950094376806252576),(990,663623),(995,1139543209829384365),(1006,80273610948632),(1012,123314123386405015691821122),(1022,4464634531228745654297),(1023,139104395952245),(1028,12550799406),(1038,9335137993064728445102),(1054,309521584070535900715876286496),(1055,1859767),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,1950089428668399638),(1063,1020135437826175646525613670425),(1064,14315123807345938333762),(1066,76473561115163589048770715),(1068,1008886590141939808),(1070,29319808829440772280672285),(1072,76473708761178723988406472),(1074,123617277192009961460531234),(1076,1715922041670549530),(1078,1135006073687965820),(1080,1139544312226742453),(1081,14698561690),(1083,842269347921715338),(1084,467997858884264306003884032134),(1085,27808651491857247890653210),(1086,4908897787114623842608251532664864),(1087,72846340947973834312122568),(1088,128106058031264),(1089,100067303571607),(1091,8301976191055340748956),(1092,2332704912893443004169322554933273),(1096,8412584595705812050080),(1108,7707939644315490162489976549113916),(1137,1000285777286429109445917474850),(1140,15168037003),(1145,86447124840020458218971165),(1162,1876081),(1164,1139543212178497745),(1170,120960977199243),(1181,125359158403281),(1182,1654985),(1183,1966254),(1184,3383583),(1185,2629919),(1186,125359493963915),(1187,136354475065433),(1188,11437373169657520209951),(1189,1292568831210160160),(1190,1117024664016519257),(1191,10551947470165694996502),(1192,1679505),(1193,139104462651506),(1194,19647110820264355939139598),(1195,3449209),(1196,3088705),(1197,139104395853993),(1198,8264979067335235330075),(1199,9335137994166656237728),(1200,284755528881373903497283764246),(1201,309521583664748077786442694688),(1202,123158188507169),(1203,36574286124865180886564896),(1204,7084198295981418356761),(1205,981886980193509403),(1206,2892063),(1207,74962293209725405503029423),(1208,1589803107410591770),(1209,1589803657770385434),(1210,1080943082252017745),(1211,36574286084320138245832736),(1212,123159664599129),(1213,14765744338),(1214,9150449852302700060736),(1215,26599578080260235488075790),(1216,12550791334),(1217,66527299117113),(1218,1139544312226996437),(1219,10551929453568162258970),(1220,8855419025868775497821),(1221,87971601817747),(1222,1654855),(1223,86441553801713007995387935),(1224,708131022280062442320593084447),(1225,8855301932278463569979),(1226,10738720915),(1227,770202401591640094),(1228,12987016787981636935697),(1229,10551947470165694996494),(1230,1008893187613794337),(1231,12987471686730588627024),(1232,15101116561),(1233,123705729663121),(1234,3186995),(1235,282280554095039643588122443794),(1236,118209782210714),(1237,11437526296992653131814),(1238,7121280982050149761170),(1239,309521584070549423609117614102),(1240,10551974489564368805902),(1241,130307229155533),(1242,139104596893867),(1243,2629947),(1244,1794249),(1245,15101173920),(1246,139104396050640),(1247,132506990739681),(1248,86446239720617418101612566),(1249,2028478672963555933725056765018140),(1250,139104396001482),(1251,58034269161203918065491990),(1252,309521584070576447957808676896),(1253,132506252411040),(1254,9335079428127496331421),(1255,14430060679),(1256,3514721),(1257,2892097),(1258,309514329630138468605683433504),(1259,16107700288),(1260,19647073926776208520060942),(1261,3449143),(1262,10588683330128273858582),(1263,9298249008518950207693),(1264,309520072249192106574746091552),(1265,309521584070549411513952895005),(1266,707150362641645626),(1267,3383643),(1268,29319845736440270149992480),(1269,2842939),(1270,2580767),(1271,4543646026293627706599692049244219),(1272,10551929459065653248025),(1273,1134987379708313724),(1274,72846488512912076565864592),(1275,1026944424931451089),(1276,1139536065151565984),(1277,1139536065151606984),(1278,29319845722916825407553568),(1279,1013426478418231360),(1280,3383607),(1281,36574286084320138514333728),(1282,2515308503280075497729613917339700),(1283,19647073926779507122053142),(1284,1089933787959599127),(1285,1292563883072208918),(1286,16980418780),(1287,3449175),(1288,1292580927314640918),(1289,26599578080260235488083990),(1290,3383639),(1291,3088727),(1292,26296202859679909463449626),(1293,869290946961080477),(1294,1135039062660735146),(1295,16712040618),(1296,1139536064883155144),(1297,9150593984536427307062),(1298,2892119),(1299,3416445),(1300,16980418748),(1301,2398324455051618361358),(1302,16175112400),(1303,1139516821147631770),(1304,12550758446),(1305,1135039062660833455),(1306,102815008735371),(1307,1085473625686343855),(1308,13557440685),(1309,986406526632845459),(1310,9335137994166656278737),(1311,3416411),(1312,2842967),(1313,1544785255830536218),(1314,1135030815182258288),(1315,9298028305192797995054),(1316,8412557569709665632395),(1317,1139543209829310624),(1318,75264635367613705234423992),(1319,981847947531182163),(1320,1089990963436904531),(1321,1134992872366907451),(1322,837755299443515453),(1323,8929061886975671803965),(1324,15638069449),(1325,132506990280849),(1326,1117025214578163880),(1327,1008911882129981473),(1328,37783211994006760236449824),(1329,846779546565255338),(1330,925720),(1331,6752224489640446550161),(1332,9298240007367478976682),(1333,1135030266030686301),(1334,1135039063399211180),(1335,1080987070167130256),(1336,1103485275215413408),(1337,11806208971939372072977),(1338,544759813427198308464242081834),(1339,3383667),(1340,7084382987553988771984),(1341,76171218835662161023672476),(1342,11585253399457786454071),(1343,37783211921949166198521888),(1344,1121521666642092241),(1345,15033311328),(1346,16443465941),(1347,1622097),(1348,131949046661206),(1349,7651246166),(1350,102816753819802),(1351,37783396497499936804012088),(1352,72846193157825370428661928),(1353,123152147685407),(1354,74962293173694961699971280),(1355,2028404384168011861222355525255174),(1356,13872496542212319518776),(1357,13872496542762679066649),(1358,9298275992726473170974),(1359,123155906347041),(1360,648571678628700176),(1361,1117015859333111863),(1362,8053899350),(1363,132504104591530),(1364,8892357570357997478059),(1365,9298276025712023183453),(1366,7651115062),(1367,68312352435422231428055196),(1368,15906234541),(1369,13959880839),(1370,13651153631026661179442),(1371,8357145076113027251948350610014240),(1372,4464580488031405129753),(1373,846779546028187787),(1374,824254949747777674),(1375,136343804387383),(1376,1445688469694529562),(1377,85771571175457),(1378,711635265403674654),(1379,132506453704913),(1380,1135032465121534106),(1381,14020088512500852293692),(1382,1982691),(1383,309521584070553912365539541018),(1384,15167873163),(1385,1794246),(1386,1139547610225057952),(1387,139104396001450),(1388,11744403495),(1389,111062486999175),(1390,1080987070233444441),(1391,12550799535),(1392,139102985822269),(1393,34758831188952601950732314),(1394,139104597450972),(1395,76169411027718040785748122),(1396,7084261359569871495198),(1397,16710811702),(1398,13651108582383788974135),(1399,1008859097451667511),(1400,37782916774058281436413978),(1401,4612172457219889520669),(1402,9335079442422691348680),(1403,986406529451647123),(1404,11437733493362508881970),(1405,309519768837001462063827255318),(1406,9335079442423026958538),(1407,103915594293418),(1408,12685009069),(1409,11745444009),(1410,12281905238),(1411,11585073225236054728730),(1412,1589819052812550166),(1413,15167995979),(1414,14697603155),(1415,9298167939323516395550),(1416,8265006121920630620221),(1417,132505581207753),(1418,11745468582),(1419,1013416029702013078),(1420,1026944424797208736),(1421,132506252443864),(1422,11745411121),(1423,1693481561116835896),(1424,1139544860908855483),(1425,136352328237113),(1426,8707854100274663620672),(1427,91819892490375),(1428,986404330495271062),(1429,1094495120404332698),(1430,1026944424931451080),(1431,7084252354570109820987),(1432,1139543212178481356),(1433,111611168940171),(1434,8855301946026721869968),(1435,9150670557827808493768),(1436,1103507267595632840),(1437,1026944424662982860),(1438,7084401006900703273116),(1439,1013430876397363357),(1440,132506990682288),(1441,1121521666642092236),(1442,125359158403280),(1443,13872496542762007986201),(1444,113643639274792352479641625),(1445,11745411211),(1446,132506252296390),(1447,106115020226720),(1448,614090802156015483349516943504),(1449,837722860897443871),(1450,9150454358654328406176),(1451,1013428677173059743),(1452,1117016417008984224),(1453,123708011438227),(1454,123709823721632),(1455,139104060383445),(1456,11812519982),(1457,963886330949066886),(1458,14698545350),(1459,1139544861244612796),(1460,1139547611231781084),(1461,564566551271195428713596698780),(1462,10551929440923711389721),(1463,792356585627828931104357138464),(1464,27808651491856696322809878),(1465,1013430876196315281),(1466,1292566082363932698),(1467,123708816728209),(1468,139104597278893),(1469,11806479192865420607517),(1470,711654509541597217),(1471,1085497268139204777),(1472,1544788004408262688),(1473,29319698144468883111936022),(1474,596758433233301074223644999712),(1475,132505110650929),(1476,7626978365443625745080110658355225),(1477,134702725243050),(1478,29319698112917294823981078),(1479,29319698112917294823981070),(1480,10551803340134145040406),(1481,138554572660875),(1482,12765709902292852490266),(1483,13959913611),(1484,240188176272918688670088126495),(1485,29319845736440270149648410),(1486,1562812850090295378),(1487,981886983818403975),(1488,139103389311181),(1489,16980394189),(1490,120409476554909),(1491,129757540212911),(1492,1704141),(1493,1544765462205054998),(1494,16926990841650492131721238),(1495,14765744282),(1496,10551947485558790660121),(1497,11437445235497895346198),(1498,39881261723601134788936035002602487830),(1499,14027178129),(1500,824246703410593939),(1501,26599578080272879938953242),(1502,108862389870731),(1503,12886327360),(1504,1139543211977171160),(1505,1139516820946149533),(1506,16175079622),(1507,9187582063123053093072),(1508,9298167937122211668057),(1509,118208238706823),(1510,125359426797768),(1511,132504104689839),(1512,11437454260289403281430),(1513,1292583676697788442),(1514,869298093987979421),(1515,125904550895649),(1516,309517654212968340240143351840),(1517,132506990543049),(1518,86447346399141259898994710),(1519,1049444827861950624),(1520,12765561280205473407007),(1521,1067478470241165512),(1522,74960522092585459152912544),(1523,13872496536165005320217),(1524,34760233285634986286137366),(1525,3514711),(1526,29319845722928921377816598),(1527,1418687215110324256),(1528,15101206702),(1529,120410079993883),(1530,15975443353523779272733),(1531,9335169527061703041229),(1532,1139534415279661201),(1533,104883207119021259148984352),(1534,1121521666642092240),(1535,309521584070553915114117136413),(1536,131956428505135),(1537,2535585955985303265378411156332566),(1538,1697892797673570336),(1539,36573843362462369485094944),(1540,9335115471766177423515),(1541,1139544312227045589),(1542,131951194357894),(1543,106114683740217),(1544,123709354016928),(1545,869297544366366874),(1546,132506990280809),(1547,1013430876934512799),(1548,106390084357094681826557981),(1549,111611974123661),(1550,86441406101644783734988825),(1551,12765561280206010277917),(1552,940939013525403965817992208413),(1553,11806461178465904492561),(1554,284744042757759830836367278102),(1555,1139544860908806301),(1556,102815948292142),(1557,1135039062661095628),(1558,12618009843415447429145),(1559,36573216146123571549315086),(1560,1794119),(1561,819708464468779062),(1562,869295894897623185),(1563,33853944717761840547381292),(1564,63140865388219903148654454255768895554),(1565,12617969311017995788313),(1566,13651113095330674655303),(1567,16175087821),(1568,7626953570371634206016490371997718),(1569,10551929440373620023313),(1570,869295895300276381),(1571,4021727996733640753158),(1572,132502896558225),(1573,15033172015),(1574,12618009843414642122777),(1575,12765709898993713274909),(1576,139104395952309),(1577,9335169527061367455956),(1578,13872496542763148582935),(1579,3039579),(1581,1139536064882999453),(1582,1558357077675171922),(1583,1139540462862213293),(1584,9335169527061367455961),(1585,309514329630174497402702397472),(1586,1085473625686147217),(1587,129755929501835),(1588,132506990485703),(1590,309519770017737215563647942678),(1591,132506319544525),(1592,1085473625417687185),(1593,139104395796679),(1594,8855279415932480438384),(1595,9335079445721561792672),(1596,4464548965583463874585),(1597,1139516821147566234),(1598,542278793642921171429886263318),(1599,61356379956211997005307926),(1600,1089975025887764626),(1602,8929066404872709161106),(1603,29319845686869884500394006),(1604,139104395927753),(1605,1085497267132694729),(1606,136905372278929),(1607,8929215044004330766538),(1608,1089994819580379341),(1609,8892357587952868163744),(1610,102816284008602),(1611,8892357587952868188320),(1612,819708462119526429),(1613,1139543211977023648),(1614,819690869933482013),(1615,247603725590029681966163705866),(1616,9335151509363786195153),(1617,37782916796576829731733536),(1618,37782916796570231252451357),(1619,1139544862318362829),(1620,14020088505352482938909),(1621,16106512408),(1622,106115489988641),(1623,132505111232683),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,139102986395821),(1627,8929070911221921120426),(1628,3579060207452397232153),(1629,1139543762806513837),(1630,7084346957107501006992),(1631,11812593707),(1632,842273197621600390),(1633,9335137996365880893652),(1634,68915671624570731549229210),(1635,1139547061341249709),(1636,132506319282349),(1638,960671696029296940649682370594),(1639,11806479223652350337056),(1640,73144476712214592789946428),(1641,86441553675610017862246425),(1642,8412701700842472407194),(1643,9335169527061702738093),(1644,67705712670180088998838368),(1645,37781330205425513064038426),(1646,87421711761553),(1647,9298249016216001405142),(1648,1794256),(1649,8412701696994047139994),(1650,1026944424931295389),(1651,8412728726288929980573),(1652,8892393589807892381852),(1653,11806208973589042167833),(1654,102816485294234),(1655,132507057569969),(1656,819754099772031030),(1657,13651153631026661310546),(1658,12214738998),(1659,16107618358),(1660,37783211944481459865616416),(1662,1414215499172503594),(1663,123709890805921),(1664,12482723887),(1665,132504104607790),(1666,132502896590993),(1667,103366643802266),(1668,123705729720474),(1669,12214255663),(1670,16242000042),(1671,1080980472493310064),(1672,131953610571830),(1673,16174669997),(1675,100067303571590),(1676,100067303317638),(1677,1080930438539059255),(1678,34760011924706101771681818),(1679,123707608785053),(1680,1008911880251736097),(1681,1094478076094881962),(1683,123709823385745),(1684,8855306450176104865846),(1685,7121294492848293650486),(1686,299615645461891771489036132384),(1687,109413622014098),(1688,128105319817350),(1689,869295894964723857),(1691,103366643761299),(1692,8892344072755133939872),(1693,117659959222411),(1694,544755278406032920444406988938),(1695,10551947455322220896270),(1696,100617059377297),(1697,14430109831),(1698,132504708784326),(1699,1103514961828012178),(1700,1117025214578155693),(1701,1008859096780365847),(1702,19647258443765338347929626),(1703,9298023808193931870364),(1704,67707778714526292569571424),(1705,98416425255046),(1706,72846045570359781772984464),(1707,96217066455174),(1708,981899625248800784),(1709,981890278393331745),(1710,11806208973588706598929),(1711,968376734960574611),(1712,968361341193633816),(1713,1026919682631098536),(1714,120407261962379),(1715,15168397482),(1716,76473561110659443088392348),(1717,9335061411529963667552),(1718,111829918476942290041921591),(1720,11409399883),(1721,309512818472836928721450778650),(1722,11437499272096421175334),(1723,12618469225971206258775),(1724,1089970077414260850),(1725,14020088512500852424796),(1726,120410684514451),(1727,824246153117778006),(1728,1089992620221554834),(1729,12617969311018801094687),(1730,16174882951),(1731,132505514098822),(1732,7932964730244871307328),(1733,68917073730262514229903520),(1735,128107467563142),(1736,119311374540934),(1737,87971601817739),(1739,1008911880251637793),(1740,12987070831177367224352),(1741,12987070831177165439005),(1742,9298140884736309698590),(1743,529893348768565748528165683214),(1744,623989789920938291659305222299),(1745,711622073411887134),(1746,8855419025868774957083),(1747,8412584591307564245127),(1748,68915892971992665942253714),(1749,837768498281513018),(1750,986391134678106271),(1751,8412526042313250930856),(1752,9150598488137800417440),(1754,810742502202261534),(1755,1117010367815032890),(1756,9335169527061367193780),(1757,864790096045736000),(1758,36574286124867380446691360),(1759,986399381686542483),(1760,1080950782457413665),(1761,102816753819818),(1762,101716571013289),(1763,76473487157030168680571050),(1764,995415378779332754),(1765,8892393618398818992328),(1766,139103389049005),(1767,139103388950701),(1768,102816082665626),(1769,1135026963334570077),(1770,8264857502583775559738),(1772,1116978476005138460),(1773,1117012560865607769),(1774,11584821018158558404634),(1775,36574175471427282584936465),(1778,139104396050608),(1779,968361891486474387),(1780,118208171556999),(1781,1134975279509528599),(1782,4543804502870635784723267415310476),(1784,8264843959342521901081),(1785,1139547611231781052),(1786,6715263390865646919705),(1787,869297544769216672),(1788,869297544567840928),(1789,15302615194),(1790,124258371461295),(1791,102816082485383),(1792,842269348324434055),(1793,1135028616763613340),(1794,9298172442926029996188),(1796,1026944424327389329),(1797,96768768532615),(1798,8892141388779454971934),(1799,9335115476167445512380),(1800,37782289463144991374442527),(1801,132506319184045),(1802,120960977182859),(1803,711635268088307742),(1805,8892141388778314014750),(1806,1139516821147680944),(1809,86867928686625),(1810,16107651130),(1811,8892357587952868196564),(1812,86871888371745),(1814,139104597450940),(1815,139104060145757),(1816,15101149329),(1817,1013428677374386335),(1818,9335169526511074812109),(1819,87421711687819),(1820,7305734908138730094727),(1821,136354474958935),(1822,711654512695713825),(1823,136354475982937),(1824,1089994262777110615),(1825,6936818045460759527558),(1826,103366643605651),(1827,9187347845151808798750),(1828,9334989346787019325468),(1829,15637799081),(1831,10551947467966604615705),(1832,100615985512595),(1833,7121262966551994310710),(1834,819741997224173585),(1835,8412728725739174199456),(1836,9335156008563756302517),(1837,29319845686888028321480733),(1838,109413622153383),(1839,1859763),(1840,837756402579759239),(1841,837701420219359255),(1842,837769590141607959),(1843,15101288593),(1844,37783211921949165929889821),(1845,114852565094406981922816029),(1846,91819959640199),(1847,9150454358654328373421),(1848,128106460790951),(1849,1089937637928083513),(1850,11812593703),(1851,837770148085915803),(1852,16175112368),(1853,76473708765689471380701358),(1854,614091105974070521880817033383),(1855,824246703410618515),(1856,62871484833978003927744538),(1857,7084252339176946802713),(1858,96768768565387),(1859,12765561280206010277919),(1860,7121168378859754864656),(1861,869297544030838929),(1862,869295895300268189),(1863,206716307021912),(1864,16912449583),(1865,58337459954917691727519774),(1866,37783396492986988307562525),(1867,1085492866602885288),(1868,1026926829993599151),(1869,102816619421843),(1870,6789226075725204021383),(1871,16912449649),(1872,1116991675178483832),(1873,27808651527885493341773846),(1874,1753227),(1875,846818694760842776950768074774),(1876,846824135148410040490903928854),(1877,8043618171438351753274),(1878,8892321541011289374784),(1879,1085491769037635761),(1880,8043492070650799120522),(1881,1085473625417834557),(1882,123155906691105),(1883,2398328957001978265617),(1884,123158188392481),(1885,13651113095330339184727),(1886,711635267551420446),(1887,8412728729038313152669),(1888,711654509876879385),(1889,124806650757288),(1890,8412557571359201657000),(1891,10671570977),(1892,9150566931049000927325),(1893,8929206002164486258781),(1894,9150404784419448447030),(1896,1121502422705234089),(1897,1121502422235349149),(1898,8043744286519219970071),(1899,13960011911),(1900,12765664862997775466522),(1901,139104395952316),(1902,66800641758581733673123996),(1903,8265010643666361106462),(1906,132506722246832),(1907,11437499272096421175318),(1908,10604126238),(1909,16107421726),(1910,8375664084311025746090),(1911,105563720744993),(1912,824246153117777944),(1913,98967590600728),(1914,1468229559589068806),(1915,117651435413527),(1916,14362001455),(1919,385048),(1920,14630469679),(1921,16241279023),(1922,16643981359),(1923,1008905284121591904),(1924,85771571437601),(1925,544755279439118145865691332752),(1926,711654509138894875),(1928,963872585442344983),(1929,56078784258071),(1930,247723820646129687),(1931,132502896582791),(1932,810742502202146832),(1933,125359426707591),(1934,98967590600806),(1935,9150670551779554951328),(1936,66527299051575),(1937,1116992771199459367),(1938,132506721845393),(1939,11437373169657520111647),(1941,869298093987979409),(1942,11843201538727830872090),(1943,16926990787607296603275286),(1945,1008911876089978911),(1947,86868264230945),(1948,869298093920878737),(1949,869297544030847121),(1950,981871589849776161),(1952,10671538203),(1953,96768768680071),(1954,9335137993064527020204),(1955,123708011438234),(1956,102815075917981),(1958,123315045737123898500644930),(1959,4612095886679368613917),(1961,968372336846889098),(1962,123709554950289),(1963,981871590655615111),(1964,12766061180315008196639),(1966,981886983952621703),(1967,10670530583),(1968,11812593803),(1969,14765744275),(1970,6863008500583537827867),(1971,100617126535303),(1972,14698545291),(1973,106115422740637),(1974,139104395632733),(1975,8264983604474263158880),(1976,113643491624268673533354039),(1977,6973711525362110013470),(1979,8892393618399490113712),(1980,16175079643),(1981,896316393150300327),(1982,109413622210730),(1984,74960116241692341310070841),(1987,810742502202245148),(1989,1139544860908789941),(1990,111829881506892948957519927),(1991,1121528811319795872),(1993,1026919682966642856),(1994,1085487917525352604),(1995,1139535513248047272),(1996,4462635249165735560861499163648144),(1997,15101288653),(1998,13024189478963041935386),(1999,9335137993614752719025),(2000,1080944184179867695),(2001,101716638163113),(2004,1121502422235340957),(2005,15906422955),(2006,1026944424864317652),(2007,12765583798204147130397),(2008,37783211921949166131413024),(2009,105559626096671),(2010,981883686357368922),(2011,9298140900131283918875),(2012,1116994968679555130),(2013,9335115454173991379099),(2014,72846045642424522569400353),(2015,16913399932),(2016,72844901894741361357668368),(2017,9150454359204419666040),(2018,1135024762163830873),(2019,1135043453861503065),(2020,9298275991627162722397),(2021,981870487519322139),(2022,1121502421430018193),(2023,132505983885485),(2024,56081603305559),(2025,1080949679992872993),(2026,106114751733806),(2027,10603585566),(2028,8043649714780571410522),(2029,1085473625686122641),(2030,284753715345052498618726211606),(2031,75264524610566624271114336),(2032,1966127),(2033,648554082684100624),(2034,1425521),(2035,124258371461259),(2036,1103514962096447634),(2037,1017924576259162246),(2038,16643981425),(2039,16644964472),(2040,1080981565830078553),(2041,963872581348958266),(2042,963856088674541596),(2043,100616052662407),(2044,1085468127255675049),(2045,1080949678985830433),(2046,106113543676043),(2047,842273747645841542),(2048,16107962464),(2049,136355616514221),(2050,1094495670428688586),(2051,79169199546399),(2052,8265105217604838694970),(2053,117655865180249),(2054,106115422871725),(2055,1116958680500396061),(2056,864777996719628321),(2057,1013428676904624273),(2058,131953677172822),(2059,11437526317883373985814),(2060,648580475593957425),(2061,1121502421832769696),(2062,27808651491859996669722653),(2064,1008911879311728673),(2065,8265010643115799986209),(2066,1139547061341454524),(2067,11807033199941621514272),(2068,1022419930287661190),(2069,11745443889),(2070,1013428676904345745),(2071,1292583676697722906),(2072,11806704430571753766944),(2073,132506520657966),(2075,837755300987322429),(2076,11621863147636018077725),(2077,75264044855604722401665196),(2078,502641438239300500158173913110),(2079,68312352435422231763599516),(2080,132503030800430),(2081,16241279089),(2082,1292583126337929242),(2083,16242311282),(2085,132502292406318),(2087,8929070911222122463402),(2089,8855274888140710928435),(2090,864791189852258327),(2091,9335079445721628532881),(2092,1139534415279677597),(2093,1121528812326690992),(2094,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b262cce710c39 0x11a61ea8c3f08d2 0x17be37e85ef1799 0x31ae0708ea51579) (w 0x5ca641c6130565 0x332e0d4829b1d0a 0x31ec215814b1db9 0x116a67dc3810a1a)) (q (w 0x5d2220c45d0882 0x123c7514d158352 0x163464489fa9a4b 0x34d62398a2d13f2) (w 0x131e33384c70d41 0x35be743862305e5 0x1c6c51f8a270692 0x14cc4cd810d0db6))) (q (q (w 0x365624484d29b1b 0x365c0ce8ef102e9 0x36ce0bc80030f86 0x371a6ebcfb31e65) (w 0xe246bc4dc783b6 0x378627985788713 0x3ba125c5a10495 0xf6431440ef876e)) (q (w 0x30760bd8c1c8c53 0x2cfa533c11514cd 0x6144ec4de38ac2 0x37be5168b3693b3) (w 0x277a703ca291c1d 0x11cc54a49df9742 0x113e1ea844e952b 0x38d22e2c1d90b89)))) (q (q (q (w 0x70464f4e0f87ba 0x165e2cb85f48383 0x2722fac3b70cfd 0x68c14b409d879a) (w 0x19fe0958a48852f 0x12ca2c0c0090b01 0xea435544b38b36 0xf6335803c8d57)) (q (w 0x113a524c3d91e35 0x252c0b3444f87ba 0x1224a5c06904fa 0x386613b8c9f84e2) (w 0xd5c59085cf0a39 0x13cc6de45cf8702 0x2ba657488209c3f 0x378213cc2790b2d))) (q (q (w 0x16bc0f6459793a6 0x24f45f1845883db 0x2f8e0d9858a8b5f 0x212710c1031019) (w 0x28a4161425384a6 0x88c58542c38702 0x149c4f288029617 0x144e289852d0a82)) (q (w 0x13d47e285330fd5 0x38ae268857d0af6 0x37c67148df10fd9 0x224a71ac42b0f39) (w 0x228a726c7eb0192 0x244449c87f91536 0x1f8c19488b89d0b 0x3b862808dbc9d9f))))) (q (q (q (q (w 0x3cba771c22904e1 0x2ba441c4efb8192 0x17662ec888a95d3 0x227446583191261) (w 0x3c3e0d78eb49dfb 0x71e0e3825516d1 0x107a5b4c3191961 0xddc45d4f1b86ce)) (q (w 0x24ca794ca531006 0x2a42798c7f9109e 0x68c7fb4a918532 0x149c6c0852a9e67) (w 0x2f661b38bd88a57 0x116c2fa8409166d 0x231c4de85e5187e 0x8642e8826e9b03))) (q (q (w 0xfa420485cb166e 0x9be37887768433 0x17721f4cdfd0c49 0x212a125c5d50496) (w 0x3d52378ce7f1b26 0x381423a8e311b16 0x4b4094884a966f 0x11645598b289b17)) (q (w 0x25ce4b9857a9653 0x9d446183710446 0xac29689f711a2 0x25ec49e8af508be) (w 0x5e42128ce115a6 0x4bc45280f9118e 0x3cd6439811b100a 0x5d479fc02915a5)))) (q (q (q (w 0x362c4394f359e6a 0x3cfc0bb4f359e6a 0x35f679a8d7d1096 0x2b341cd8b671855) (w 0xacc24e84c103ae 0x231c7bc86fd08ce 0x9cc58a807d037a 0x1484594845d0056)) (q (w 0x4bc08d8d8b1e6a 0x35f421384049653 0x362a202c8c71652 0x10140b981751e7e) (w 0x146c4f5834c880b 0x2ae2594c48f0576 0x2e0c5b3c5ab0b6a 0x11cc3e188c3033a))) (q (q (w 0x13e42fc88cb08ee 0x2334464865d119e 0x22fc11188a51652 0x37c3f282751302) (w 0x106c22f884b004e 0x230422e845b177a 0x5cc07c8995080a 0x5d4635888d0182)) (q (w 0x212c0288d169afb 0x26546358d7d0052 0x23426bec17502e6 0x362e296853315ca) (w 0x365c0bc8db30de1 0x230c3e18197100a 0x106c1f184de832f 0x1e1226fc45908b6)))))) (q (q (q (q (q (w 0xaca378c981024e 0x1e1658185db04a2 0x75c10a8e770619 0x1e14114826b0566) (w 0x1640ba817700fa 0xd9c15d89368f0b 0x3aba6d9c34b069a 0x3b2c49b4e7788aa)) (q (w 0x131449d887e9d97 0xb3c02c801a898b 0x1c2614c8708859f 0x1a4c17182410d59) (w 0x21fe1d883af040a 0xd1c02382370381 0xca441c40478692 0xfec05b4f358fb6))) (q (q (w 0x270e21d89c2816f 0x3cfe56f829f1dd5 0x15845fc8b5d1671 0x2ddc23a8e569673) (w 0x3d4670685e89e97 0x20943fd8eef16f5 0x3d6e41287db0652 0x3d6a4f1c27d13c5)) (q (w 0xddc56587b10e5e 0x2c1a7adc059104a 0xdc47868c1f13d6 0x3a5615d8e949eeb) (w 0x2b1641c8ac51041 0x186c2db85df151d 0xa743124a8f8c3a 0x14b42c28a8f1eff)))) (q (q (q (w 0x2a7441c88331076 0x2a3e41b883113f6 0x2d3c19f821d1dc9 0x20cc5478f7f078e) (w 0x208441c87db063a 0x20947778e68951f 0x17e441a4e698ff6 0xc747348a8f1f07)) (q (w 0x20ec672852d0fb6 0x27ec54e88391066 0x3d6c41088371062 0x27ec41d852d1072) (w 0x20dc4188ce50ff6 0x24ec3a78458951f 0x1984547474f9062 0xfa61f488329cd3))) (q (q (w 0x3dd4247865f0035 0x1d3c4e54f5b9046 0x196a7baceeb0e9f 0x3d446e182710c22) (w 0x1244cb903f174e 0x20c46728b2d0bfa 0x3bac5478833159a 0x3d6c1a18f750b0a)) (q (w 0x20dc5478e691042 0x20ec596882b0a5a 0x20c467287fb13f6 0xfa2547c65d132f) (w 0xd7c3368aaf0ba2 0x14b465486931046 0x33943fd883b165a 0x27ec5478def0bbe))))) (q (q (q (q (w 0x9c21f4c5851062 0x19b455788250776 0x2cb4562822f16f6 0x5e467287fb1076) (w 0x12433287b10e5e 0x2a3c41983e90bfa 0x265c2c2883113f6 0xd2c3368b0a932f)) (q (w 0x208c1b88f0d15e6 0xfa43d886bd132e 0x2cb44158def0bbe 0x27ec67287fb1076) (w 0x1d3c2c28a8f1062 0x136a336ceeb07d3 0x3b6247863301da 0x9dc52a85f91c91))) (q (q (w 0x1d3e1d983af0f46 0x204a4cbc5f92031 0x38941b28a550bf2 0x27ec48a8d0e951f) (w 0x40ba557c55d0ab2 0x23ac3f88bb101fa 0x2b1641988fb1022 0x1fcc17a87571761)) (q (w 0x20d440988ed11fa 0xfac8168ac50bf2 0x38c422d8b450836 0xf642a585610a5a) (w 0x1fca585caaf08da 0xbd43ae847116da 0x5e42a585611b4a 0x23b41ec840713f2)))) (q (q (q (w 0x137a17acaaf07d6 0x1994498892f09f2 0x1d3c71244df8cc2 0x345c44e822f062e) (w 0x63c71989d709be 0x11541f684070fa2 0x2c2c40988fd106a 0x1584296893f155e)) (q (w 0x10244de474f8a96 0x2dee2398a2d13f6 0x1d3e3ae872f0e9e 0x1fcc3f78c7313f5) (w 0x40c11788b49763 0x1d3c26f85191a2e 0x23f417a845507da 0x2dec49f8aaf1026))) (q (q (w 0x106c2a585610a5a 0x29945d842f59762 0xc5c74d815289bf 0x24fc1d883b3151e) (w 0x5dc43b8e2482a7 0x279c28c80f90206 0x275c4cb81530e4a 0x23ec4088ac5035a)) (q (w 0x5e4606893f0bf2 0x54c17a88ec82a7 0xfb420389f909be 0x2c2c21483d907d6) (w 0x14b420d8b7b155e 0x2aba0a9c54b0ac2 0x54e5bd8153127a 0x11b422d42f5978a))))))) (q (q (q (q (q (q (w 0x54e17a8153155e 0xbd6407817b0fdd 0x200a203c3190dd1 0x27ea26fc0fd1e1a) (w 0x137c455474f918e 0xdc04344df8e02 0x2f4c0b24037854e 0x203e27c884e8e03)) (q (w 0x1c6c7738c0f160d 0x21de36e89db0db6 0x1c6c5838ae11ad9 0xe545aa4a8f8f16) (w 0x1712562c059155f 0x23022e2c5e51816 0x2b12570c7eb062e 0x3d944494b0b85e2))) (q (q (w 0x204c2fc881096f7 0x20d40bf88129763 0x2f4e0a98cb482ff 0x2012607cebd1071) (w 0xc74194880100b2 0x38ce1788f8a98e7 0xebc2bd80b70af1 0x1b4c39287630762)) (q (w 0x2de1b286db1282 0x123c2b58a41183d 0x243c0d087d49483 0x31ce63987d8983f) (w 0x2f326fbc3391bed 0x179a284c5090a16 0x2b1c82d450b87b6 0x158c03645e787c2)))) (q (q (q (w 0x1fb40cc87e480db 0x6444064bcd8fb2 0x225450c882c9c93 0x3a6e1ff84b09cd3) (w 0xd2a75ec5930bb9 0x339459f474b8e96 0x1a5c4ad82ae967f 0xb461688c949e1b)) (q (w 0x1f0a691c37b1a45 0x3a1a371d0070dc6 0x117201ac48f006a 0x37ec4604f518852) (w 0x5944a780f91eb7 0x35b27b2c0d7118e 0x3d944524d6d8c7e 0x116c23b89d69ecb))) (q (q (w 0x17f48254f7580b2 0x3dd401588c913ae 0x25927bac0591096 0x3e1602c81791fee) (w 0x1274730855112f5 0x30427c4c3d71bf6 0x146a7c5c4750362 0x3e962478f91821a)) (q (w 0x3740bb4fa78836 0x3e408688251f67 0x2e54592500780b2 0x232c22f8d80964b) (w 0x36642b6857d11a2 0x13d459289e70ec6 0x69c0a587e51186 0x5dc0bc81390292))))) (q (q (q (q (w 0x106c3e180dd1fee 0x7d413a85d10ba6 0x229421288c1200e 0x1f92592c0591096) (w 0x360602c84711886 0x146c24786651199 0x2c944128d810eba 0x106c21288c1200e)) (q (w 0x16442588a50f86 0x14b42998eac964b 0x233c32e88cc9d5b 0x3ab47438de1091e) (w 0xacc3d488c3032e 0x65e02c88c71f26 0x1dbc0cb829913ad 0x9cc45287c31b02))) (q (q (w 0x212c0fa82750452 0x23320cbcb2500b2 0x199427a8ead1a3a 0xa643f288c31f26) (w 0xf8c09c8785034e 0x3fdc22e845902ee 0x9cc13a88c701ba 0x164460884b03ea)) (q (w 0x36043ae81968f0b 0x1f0c4608785104a 0x39da0cbcb2500b2 0x338456989d7107e) (w 0x212c0fa8273032e 0x401c7ad419780b2 0x65c02c88c701f2 0x65e02c88a51096)))) (q (q (q (w 0x65e0cb8059177d 0x65c425827f177d 0x65e02c88bf1eea 0x24b23c2c12f1f65) (w 0x204448c894b06ee 0x1242fe893f0f9e 0x49471e80f908b2 0x2b342ea85a10a56)) (q (w 0x9fc0248fd7084a 0x1e163c28665032e 0xd445108a850d41 0x177466f85a10b5e) (w 0x14ac56684770baa 0x19942128ce11372 0x24b41bb8810907f 0x2c965068e34917f))) (q (q (w 0xc3c28005107d 0x104c4e54785800a 0x370a41fc5c70b96 0x33244fa80070ba2) (w 0x1e1f6846f1a8a 0x172a1f6cf670091 0x2b3402c80070cc2 0x1e10e859f0cca)) (q (w 0x87400386610b8d 0x19dc7a1893e800f 0x239a2e3c6610b8e 0x165447b891b1d76) (w 0x30bc3f846778b36 0x27d65e285c691cf 0x14cc408808d1259 0x13cc00e852d0a6a)))))) (q (q (q (q (q (w 0x216c494892b1212 0x17f4046c8fb11b2 0x19943c285c70cc2 0x65c4ce827f0092) (w 0x3be44fa8003000a 0xb24fac27f0092 0x36142e58213043e 0x171c33089f501ba)) (q (w 0x20444f1892c805b 0x1f3c47d89291256 0x4641a98ad70bfa 0x65c7fb8fb302f2) (w 0x2b343c28003000a 0xd4e13f80490cca 0x24ac528806911cd 0x3be42fe88330f9e))) (q (q (w 0xa418683530b97 0x9fc024802d0056 0x19943c285c70cc2 0x3fdc6cb4007800e) (w 0x162a016c05902f2 0x24fa2e3c4951502 0x23447548e784fe 0xb4330808d8bfa)) (q (w 0x1e14014845b08e6 0x2324f1c8e70cca 0x1e4c484408d8cca 0x2324fac8eb1256) (w 0x239c239802d0f0a 0x19942e5402d8cc2 0x1984106830d06a6 0x185c1288a79055e)))) (q (q (q (w 0x1244f1802d0c3a 0x239c003878500b2 0xb65db800784fe 0x20e2046c1ab1fed) (w 0x116a106c7f7030a 0xd4e31982af87c6 0x3c0c1a98a15109d 0x3e1471f8f011df2)) (q (w 0x140cb8eff0f0a 0xaac66243538006 0x3d5c0418cc90ba2 0x37bc6d880250362) (w 0x2346c2845b145a 0x1e00387850f52 0x24fc00383531e09 0x19945668049005a))) (q (q (w 0x1fca003c66104fe 0xb641a85e113e2 0x2366588943129d 0x1fe441d8fb716d9) (w 0x20cc70888fa84ff 0x1f3a1a9ce910557 0x13d477f45cb8bfa 0x2b4c5cf4785859e)) (q (w 0xc3433282d691cf 0x1a845bc839a85af 0x278e2148c669287 0x28b605480a510e5) (w 0x341a528c0031981 0x2cd253ccc951a9e 0xf40fd4b3583ae 0x2ada011c0230422))))) (q (q (q (q (w 0x8463a98a150e5e 0x328a534ca690bad 0x1d82303c6070c1a 0x32c255bc0df01b6) (w 0x6740074bb793a6 0x2efe06d80df1ac2 0x39fa5e2cfd11211 0x6ac0b94c2f834e)) (q (w 0x328e330876098cf 0x5d40bb81a5173d 0x6946f34cc181be 0x28746918acc998b) (w 0x8bc56f829d1d32 0x258e2808962943b 0x22543f68ab9121d 0x594033814499bf))) (q (q (w 0x3144555406782d2 0x6c47a54d1d8a5a 0x53e675814e9a8b 0x23fa442cf031109) (w 0x117c6704d4f9bf6 0xae615c88909ac3 0x15f2448c37f1fb5 0xdb45964d819c82)) (q (w 0xefa1b6c7470a92 0x1d407b43bf928a 0xca428087328a93 0x2c4c5964733833e) (w 0x34e44e54db1884a 0x2cce5998e309a73 0x179434b8c5f1e19 0x3c3425c8cd698bf)))) (q (q (q (w 0x38f620d8b949c6b 0x341c0938e010e79 0x33ec6fc4e01910a 0x1641178dfd196e) (w 0x9cc6248d549d5b 0x32541848c849aab 0x8b6442822d0012 0x2332184cacd15a1)) (q (w 0x29464a4ebb8762 0x22146ff873d1aa6 0x354c184822d1aa7 0xc2618e8300845b) (w 0x23ca6a9c5410af5 0x88c1a5871f0d76 0xdc407d888504e2 0x20dc40a88b7126e))) (q (q (w 0x1aa42e88e7c91e7 0x227c0fa86670cc2 0x9cc2fc892f11e6 0x24a4442891d04e2) (w 0x23fc7658f5891e7 0x1c94670845913ce 0x23340dd83b108e6 0x17e4497829d053e)) (q (w 0x9dc1b888851252 0x24dc40a883702f2 0x1e020ddc8b711e6 0x178e11285e30df6) (w 0x1a4c11d803f00ba 0x3de448646fb828e 0x205449b8ecb0a82 0x1b4c51386fa8f03)))))))) (q (q (q (q (q (q (q (w 0x9dc1d8872711e7 0x39f612c822304e2 0x177c2bd8b411219 0x1e9c0a3869300e6) (w 0x1c6413b86d513a2 0x39f41a5832d0e3e 0x1ce497888506e2 0x11dc22c85d114b5)) (q (w 0xcb64428d05053e 0x2d0607c81031a9d 0x1e0419687d300e6 0x22dc40a8179123a) (w 0x2c9a039c92f126e 0x18641a58d3101f2 0x32943b785df0d7a 0x116a196c3710af6))) (q (q (w 0x1e04196845f18b2 0x9c4139890d0446 0x233402c829d035a 0x24dc0bc88b700e6) (w 0x24bc0dd8885102a 0x9dc14e8eba80e7 0xcb648e8b408377 0x8ec01f805d0839)) (q (w 0x28fc0a3834b0a32 0x1ca01fc6d30e36 0x13e461d405da086 0x334c07c8d4e80e7) (w 0x2eba11dc91d083e 0x3e408688ff0a9a 0x1bdc37c441d916e 0x10c1128097057e)))) (q (q (q (w 0xd24121816702ca 0x20dc11d841d0696 0x334448681a70fea 0x32c439289410e32) (w 0x221412c86451ce6 0x17449b8179116e 0x24d4330889e812f 0x24dc3488693012e)) (q (w 0x8963a08f5c812f 0x8ee08f81230e79 0x254a20ec22f1715 0x7541cd83a5045e) (w 0x1a460a4888503ae 0x2bc21c4c3850711 0x24dc21288ff1d96 0x37f420d8ba70bbe))) (q (q (w 0xd7c07c8885159a 0x1a4634883890292 0x3eea37bc5f9125d 0x140434546f98292) (w 0x1fd40d9890d1536 0x227c81d83c5126a 0x233440a8059146e 0xd2c1af836706e2)) (q (w 0x250438d89570ec6 0x221448e86db0dba 0x1d060d9805c8d17 0x16343c0c473208d) (w 0x2d065a2858e95e3 0x2bc648e8af10f02 0x1d0634483430e82 0x5c03280c3152d))))) (q (q (q (q (w 0x59c0b28ceb0506 0x6c441b87f50fa6 0x2374431805d034e 0x81457883431236) (w 0x1c6435d8725075e 0x336c1b3834b0e3e 0x1d063448741119a 0x1cf408d8a6d0449)) (q (w 0x3854288852719c2 0x14b429988ff084a 0xa7482342258d12 0x9c248dc88511bb) (w 0xf145a783a30492 0x221254bc88500ba 0x3bec3fa4af19dc6 0x28dc5ea830f106e))) (q (q (w 0x2e2e02c889f110a 0xf1c0d2815b106d 0x2e2c1c68d79041e 0x2bc4345827303c6) (w 0x22143448343152e 0x1bdc48d8059113e 0x8a4112415b9252 0x24bc3038541102a)) (q (w 0x8a44424225910a 0x2b4c015823a8d17 0x1df211dc91d1bf6 0x1a4c21682418482) (w 0x2e5429982e30af6 0x354a171c3af040a 0x8ec670881508be 0x89430082e311fe)))) (q (q (q (w 0x1c943d3827304e2 0x1c7c38c875b13a2 0x336c1b382770696 0x1d04486815b119a) (w 0x56e1a1888510c6 0x117c6bc8f6d0af5 0x1a2c6f286970426 0x2744442827304e2)) (q (w 0x6ee0dd88848427 0x11cc112ccaf04e1 0x1c940dd8213121a 0x24dc1a5871f0e32) (w 0x1852109c88502b6 0x185211dc91d08de 0x8ec34b42e38816 0xb8e17186968477))) (q (q (w 0x1a9211dc35f0475 0x11bc5638c5b0caa 0xa4c6bc891d0c26 0x316a30ac8850532) (w 0x35e448e8c5117b6 0x195644282990526 0x233452b86150bca 0x84c1af823b053a)) (q (w 0x56c49b8343110a 0x84e194893482b7 0x37f211dc15b208d 0x32c445b468b959a) (w 0x1d0601088850ca6 0x7d401e48638632 0x9cc738845a9237 0x2bc621289ce952f)))))) (q (q (q (q (q (w 0x2e2e65987551729 0x845c58953126d 0x254c46e88cc92a7 0x343420d842511fe) (w 0x8ec1118277110a 0x185432a48dd8042 0xa4c6bc85e5072e 0x341a30ac8850532)) (q (w 0x380232ac3830232 0x8b451a8573037a 0x5d24a9c8850caa 0x254c1c48a790d22) (w 0xa4c14f8d790caa 0x8b4442829d0532 0x15b4497422da08e 0x24dc396861513a2))) (q (q (w 0x233418b8c630766 0x205466e81a50fa6 0x21cc0b9832d11fe 0x237407c82770042) (w 0x23bc720822d116e 0x2a406d889f0fea 0x3e40bb857301b2 0xe2611688b711ba)) (q (w 0x37a422f8d8111dd 0x2d2c4e8873d1566 0x281c1d981e30e5a 0x20540d288cd062e) (w 0x1fd4635832d113e 0xe240bb81730182 0x8b445b88dd01f2 0x15cc010888504ee)))) (q (q (q (w 0x3dc03a857c845b 0x390438886cd13a2 0x281c18b88ef0602 0x31ac39e889f01b6) (w 0x15cc01080c11c16 0x8c413981e30fea 0x1d6442822d04e2 0x88c01080f90475)) (q (w 0x2214138822f116e 0x1f4c03a88cc8713 0x5dc0b98cdd034a 0x8ea03ac22d0712) (w 0x22dc03a8815065a 0x9c41118021045e 0x187203ac22d110a 0x43411d422d952e))) (q (q (w 0x9c46fd822311fe 0x20dc0108885123a 0x221456f88b700ea 0x22dc65f815a8477) (w 0x3e4010888515be 0x24a42fc892f0476 0x1a7c20e8a568477 0xa7446686150bca)) (q (w 0x221414982991af2 0x33ba1c4c35f0476 0x1cf456685d70056 0x341c55d811d1302) (w 0xddc45b8815045e 0xd7c1c489371966 0x233413b80210376 0x185611d8885053a))))) (q (q (q (q (w 0x1c944a08a0902c9 0x1d441b80210c2a 0x39040648aac8cab 0x25040b285730fea) (w 0x233432a83b30e4a 0x8ec13b8885053a 0x195603a88370042 0x366422f8ce111fd)) (q (w 0x1852348c0210afa 0x1856348876f0e5e 0x31441c4852d13f9 0x35e432a8615126e) (w 0xa7414c8293119a 0x8ec13b8021110a 0x109451c4389a08e 0x341c45b810d11fe))) (q (q (w 0x1d441b8885049a 0x8ee1c480f90476 0x35e230ac10d1a9d 0x341c1ae82e900be) (w 0xe2407c8885045e 0x185445b423b8476 0x1d441b891d0476 0x15f203ac38901f2)) (q (w 0x283c3b184d90f7a 0x56a11dc6dd1282 0x22dc0108223065a 0x12c21885e282b7) (w 0x279c5ec8519047a 0x3ab211eccb30e4a 0x26f2174c1ad0702 0x52c683432d94b2)))) (q (q (q (w 0x221414e822c8713 0x1d4486847305ee 0x178e49485f9125e 0x17e449784730679) (w 0x185603a890d1252 0x31a410c867d19cd 0x11640ad845b102a 0x221448e86150c2e)) (q (w 0x24bc03a890d08e6 0x9c20adc9290bf2 0x3dec22d42198c22 0xbdc442815b04ea) (w 0x24bc03a890d08e6 0xef20adc9290bf2 0x218c54a87250a5a 0x293407c89350cd2))) (q (q (w 0x35e420e8dc319da 0x109456f88ff0532 0x37f466482190836 0x24dc0ad822f174e) (w 0xbdc5668885123a 0x243449485f9125e 0x56e2f188cd00ea 0x373c628895b1af1)) (q (w 0x24bc239815b02a6 0x1d448688850bf2 0x37ba0adcacd1252 0xcb62f2832d0cc2) (w 0x84275884f0fe9 0x56c44f8059119a 0x178e239832c877b 0x56c44f8075121a))))))) (q (q (q (q (q (q (w 0x2ff2308c9290dee 0x185603a890d123a 0x185449a83bd208d 0x5dc378805c877b) (w 0x32c41b845b034e 0x19d42d584d90182 0xca43a0872912ae 0x2a544778ea50fea)) (q (w 0x185449a83bd142a 0x221448e858d208e 0x23344948075121a 0x24dc0ad889f00b2) (w 0x2d021dec4eb0c22 0x1d44868583123a 0x1d44868781077a 0x20541c488b6877b))) (q (q (w 0x22141af837706ce 0x56c44f8059119a 0x272c58d8611126e 0xdde03a890d077a) (w 0x156c3fa85e70425 0x24dc4668741123a 0xddc0dd87a50c22 0x840ad889f00b2)) (q (w 0x1d448683bd1636 0x84c56f805c8427 0x221430880210376 0x1d448683bd1396) (w 0x2e9c04b402186ee 0x1c9c51386930bbe 0x272c29683770042 0x1d448688851636)))) (q (q (q (w 0x227c02c88cd159a 0xef4308893702b6 0x2012010c9290dee 0x113c54a405d8206) (w 0x25e2fc87f280eb 0x2cec28387f100ea 0x2fec28c40758fde 0xd9c29d8af30206)) (q (w 0x1ec4397902682b7 0x9dc14e868d0fca 0x2e9c56f863f0bbe 0x164c29681790042) (w 0x12458d89cb0cc6 0x1fc403a86670bfa 0x3ec20ddc7f90fee 0x1f640d987e51646))) (q (q (w 0x14b40bc87eb1d2a 0x1fbc58d89cb1b62 0x843f087f700ea 0x6ec3f187f90cc6) (w 0x84e33180208377 0x1fdc3fc81bb0c7e 0x389a0ddc65f0cce 0x1d43f781bb02a6)) (q (w 0xddc2ac8b1a86ef 0x1fca03ac0750376 0x1d603a81bb94ca 0x5e477785610b15) (w 0xe266ff804886ef 0x17946448b5f0a1d 0x143e77f87de877b 0x1f74705829f0375))))) (q (q (q (q (w 0x364c0b98175014a 0x4540e4450f8a1e 0x14cc6b94117822e 0x14bc29888508b07) (w 0xe9c2878bcc8c23 0x5e40e287ed1c46 0x2f2c6f387dc8a1f 0xfac22d46159c6e)) (q (w 0x6ea1f5c46b07c2 0x143c3f2817918ca 0x299479287f28cab 0xe4477982a7043a) (w 0x3bcc15383c7071a 0x5e432a8391071a 0x3ad232ac50f0fca 0x143c3f28655174a))) (q (q (w 0x2f2c51d87dc8cab 0x5e432a8e291aca 0x7e43f946558fda 0xa6c13846638bf6) (w 0x5cc02886630fbe 0x5d2028cbcb0fba 0x5e4714805101b6 0x1463f6850f0fca)) (q (w 0x3f340d78ed31de5 0xb0c1178d22835f 0x198e56f8295051e 0x35a453786f108b5) (w 0xba46fe8ead0a3e 0xe04683814b15a2 0xd5472f82e99642 0xa6c3318381045e)))) (q (q (q (w 0xa7414a82c31bf2 0x147e14a82c3083a 0xf0402c822f209d 0x147e1c086630a3e) (w 0x198c28f82271b8d 0x8ac6e3422780b2 0x1924737422b80b2 0xe0402c89b5048e)) (q (w 0x944318869e8a3f 0x8ac28f83551c3a 0x197419f451f8702 0x8ac28f81d503b6) (w 0xedc49f41d580b2 0x1645a8422b844e 0x89e113893e8a3f 0x173a321c64316a9))) (q (q (w 0x337a2e7c64d0592 0x1114484890b0b72 0x33444e4445921e 0xaa417145b98fe6) (w 0x16433485cf0586 0x89c0ea83811452 0x109463e41d58456 0xb0e2fd889c844f)) (q (w 0x173e0978dbf0a55 0xc2e2b6830b0af1 0x19263f680cd1d51 0x242c2dc89891769) (w 0x2ac3188d468cc7 0x18c606480748157 0x1645aa469188a6 0x1cf62398d388def)))))) (q (q (q (q (q (w 0x1caa1b4c05906d1 0x592395c3b700b2 0x103c703474190ee 0x1974010440f8c36) (w 0x1e0654786da8cbb 0x1e965ad81391e8d 0x296a3dec2e70781 0x18c477b47d3855a)) (q (w 0x141c2b5801a8c63 0x18b401047dd89d6 0x1f7e50581688c5b 0x1cc41ee83df0add) (w 0x17e449847f5966e 0x164c5d38613102b 0x116c495822f04e2 0x944641483787de))) (q (q (w 0x33042c9807d0bae 0x9c455b81751606 0x140018ad30276 0x24e2128c3ef08b6) (w 0x233c351890f0b06 0x33040a481a70296 0x88c2e88ab702ea 0x9444808b9f0276)) (q (w 0xc07c88b915a6 0xfbc22e841b000a 0x3b2428c413b906e 0x2b5c6fe89390836) (w 0x2b341d887551202 0x1643328277119e 0xd7c40a8d1704e2 0x47407c80051a6e)))) (q (q (q (w 0x403c40b42518262 0x474093883904a2 0x347448742519256 0x14644988e9708e6) (w 0x1b6c20d85f9147e 0xac4c3845d08b6 0x1c13a88a11606 0x24842688ea50ec2)) (q (w 0x160e480892b01f2 0x14c52886650d15 0x23c456985828d17 0x1d8413a802b0276) (w 0x3f0c59145838d16 0xec43928a010602 0x9c413a827703c6 0x22847e188cf06be))) (q (q (w 0x3e403c8bdc8d17 0xec43928941192a 0x2c0413b81f51d8a 0x233c345827104ea) (w 0x1a2e490835f1f86 0x17e44988a631d2d 0x1d56345892b1242 0x24c240ac68b1a0d)) (q (w 0x842fc82c91d2e 0x1c443ad89211db2 0xd5448082b50606 0x1a2c22e8ad30836) (w 0x78c07c87551142 0x4ec478892b0056 0x9d43aa8d17102a 0x33b457f8ea08d17))))) (q (q (q (q (w 0x94658182511a6e 0x33b41ac8b011d41 0x9442c147559606 0x233c14d87d484a3) (w 0x9443fb820d0306 0x8363aa816304e2 0x5e434580cd0fed 0x7d447881751142)) (q (w 0x1e413a813b004e 0x2c0c3aa820d1072 0x4ee64a804880f3 0x37c2106c7090091) (w 0x58c0bc85eb1436 0x334287905484a3 0x17ae28787e48b07 0x6bc0c38e471d25))) (q (q (w 0x38a475a8f0f1f9a 0x135a0d7c57302f2 0xb4465468b89d6 0x5842268f0a805b) (w 0x1ee2226c2ef05da 0x6243ed47559fc6 0xd220c4c7550336 0x1fc21a4c10d06ce)) (q (w 0xc4402347559456 0x20e2102c2050576 0x127c01048159c2e 0x19963328020893f) (w 0x82164c2c90041 0x18ec010464d8c9a 0x18de31b80208c77 0x8216ac62105a9)))) (q (q (q (w 0x1264010464b8c96 0x127624e80208933 0x12aa253c621094d 0x188433444ab8c42) (w 0x20de59580208cd3 0x82431c6211599 0x188462948779816 0x227e4c28020910b)) (q (w 0x324245bc621191d 0x188463048cd8c42 0x1e0e310878291bb 0x82254c6210951) (w 0x188466b451d8a3a 0x23c66f9802091df 0x196a47fc6211b71 0x188465b465b8c42))) (q (q (w 0x22a631088a8921b 0x277a48ec6211975 0x188473d49218c42 0x4ce31081329253) (w 0x3202497d0050041 0x18845fb49358c42 0x21f6310887c926f 0x32122c0c6210b01)) (q (w 0x188429549538c42 0x71e0e380208a57 0x36ca2e2c5c50041 0x1b401049858c42) (w 0x26d6691802080db 0x19da4efc6211c69 0xb4401046778c42 0x28263108fe885a3))))))))) (q (q (q (q (q (q (q (q (w 0x3432505cf890041 0x18841744a298c42 0x173e31085ce85d3 0x82310c6210c91) (w 0x264c45a402190e2 0x343c48a83e08c93 0x25a2438c24b0842 0x5e40ba4915833e)) (q (w 0x7fe0ff890e92d3 0x116c558807d1905 0xac0f88adf174e 0x37c0ba85931302) (w 0x28cc05582e883e3 0xa741aa82130b26 0x6a41178adf0776 0x37c0ba866703e2))) (q (q (w 0x143451940ab9bd2 0x9c40e581cd053a 0x7c611781270256 0x167433f886305a1) (w 0xba611781f119da 0x31ec1748aa71465 0x7c6055822f03e2 0x355a174c0db02ed)) (q (w 0x19fe09380ab0256 0x2ffa055c0ab1aad 0xba40554a2b8632 0x40451a40ab8cfe) (w 0x2ae33f80ab1352 0x3462080d0390f29 0x3e742bc467f8006 0x280477349a993fa)))) (q (q (q (w 0x17c472c49fd8e4a 0x17c60ef86a30d42 0x28d647a84f31201 0x3aca3cdc79b068d) (w 0x14d44b94a39861e 0x114a4b9c10306ca 0x67c2874a4d80b2 0x295e5e58cd894a3)) (q (w 0x84a232c46516d9 0x22da254c4e90952 0xf6e1ed84230aa6 0x2232211cdf50fc1) (w 0x12f445b4553993a 0x6b459145238a46 0x2b2c4e1868e916f 0x2f1c35249c38c7e))) (q (q (w 0x3f346958f2a94b3 0x61c0cf8821111a 0x20040c9889494c7 0x29e644c8c5b13f6) (w 0xe5463284391a21 0x64c44687bf1002 0x10e60bc819f033a 0x1efc41084632059)) (q (w 0x1584400818f02f6 0x1f8453c8439112a 0x225423190568873 0x20040bd81931042) (w 0x394a53cc7e11132 0xe545e18f2b0416 0x22542318bf88417 0x10e4105888d033e))))) (q (q (q (q (w 0x1a82105ca790fc2 0x22345bb83951672 0x20840c38185112a 0x22643f08a790416) (w 0x1efa105c43902f2 0x2c2a53cc20b1caa 0xe545f186a10d06 0x5e43f0819d112a)) (q (w 0x2f0c10587bf0872 0x8fc446443994f2 0x8fe10587bf0872 0x8fc400818f0fc1) (w 0x1f82105c20b0f7e 0x3c211fc82102f6 0x326444a44398836 0x22540bc80548d07))) (q (q (w 0x15640087e10326 0x2d5a341c6831001 0x10ca53cc68308c6 0x29e4341889908ea) (w 0x120401b4a8f82f2 0xcfc3fa8b2d0a8e 0x22641e38b4f151e 0x1a0c02a820b02f2)) (q (w 0xab4161403794f2 0x108c01b829b10de 0x154c400823f1002 0x22640ab40379002) (w 0x156231803702f2 0x87467a80b51139 0x298c5aa83c71a56 0x67444687bf1ca6)))) (q (q (q (w 0x5e402a8895033e 0x2f5205ac7e1006e 0x61c4468821071a 0x2d43f08037033e) (w 0x208414b87be847f 0x2d3c44681850336 0x226411f889508c6 0x2d43f0803702f2)) (q (w 0x22542318296847f 0x66c0cf88210f7e 0x1f8401b8899030a 0x1efc7e08d28852f) (w 0x223402a8895033a 0x1f8401b823f052e 0x2d3a01bc0b503ae 0xa7c82d405582f2))) (q (q (w 0x8fe0d88634816b 0x2f8a14bc03716dd 0x395a161c1b30a06 0xb0c672855f08da) (w 0x341c27342c38366 0x3d6449e44239136 0x222c14b872513ce 0x69c0aa88210846)) (q (w 0x11b46d088930b1e 0x157c2a6855b1146 0x2264296856119ca 0x2c6c67b429788c6) (w 0x6cc2c7442388c6 0x108c672829708da 0x2c6a14bc89908c6 0x177c5ec44238ac2)))))) (q (q (q (q (q (w 0x2cc44584e784ee 0x21bc14b8d070c52 0x33940a581550bfa 0x108c4518b1b0a5a) (w 0xdc44c81b3111a 0x272c67b889b08c6 0x114214bc46319ee 0x2aba211c1b30b8e)) (q (w 0x176470f44518366 0x2d92281c8b9115a 0x17cc44f8ac718d2 0x12e22a3c1dd1442) (w 0x7742a386a3158e 0x187a2a3c5f3113e 0x24ec07744838906 0x28842e086170aa7))) (q (q (w 0x3ba2afc5f303ba 0x9342e3c6190d02 0x17cc2af86a316f2 0x23bc48c84b88abf) (w 0x151e0ee85470abe 0x17cc152c2a514b5 0xa9615284ae8abf 0x23bc257c24d0c71)) (q (w 0x18d660f88ce8c3f 0x312c2e581a10595 0x103c15182930092 0xf82151c55f0be6) (w 0x11fc2c78c890aba 0x1a8c34f864b0546 0x187c0bc85f303ba 0x28f405142a3895e)))) (q (q (q (w 0xa92207c1790e8e 0xa962f982a3076e 0x17cc1d085c10905 0xedc15290210743) (w 0xa941d083330546 0xa8c20782a3076e 0x2b1c52c42a383ba 0x17cc352865103ba)) (q (w 0x316a152c39901de 0x17cc0ee82a50166 0xa941cc88ee854b 0xe8614980488667) (w 0x2b1c2fe84071191 0xb8c14980491e0a 0x1b415282a303ba 0xe64199869f0c7a))) (q (q (w 0x208a152c72b0be6 0x22ac456900910ba 0xcce17b801b1006 0x1e8a1ccc2f70f8d) (w 0x373445944078062 0x17f47098048881f 0x3ba207c863081e 0x3be2e3861b1942)) (q (w 0x17f402482931a92 0x24aa149c5f303ba 0xec418c827701de 0x2c1c38c87250f46) (w 0x3f2c40888c906ca 0xa8c2f981dd0526 0x103c2a38399054a 0xa4e370869c81df))))) (q (q (q (q (w 0x23d202ec05d1181 0x40c48042a39c42 0xc6460286708733 0xe661cc8816881f) (w 0x154c2f984b911e1 0x3bc0ee8639038e 0x132c7e78568838f 0x93435185470d3e)) (q (w 0x71e15285f3038e 0x9347bb42a582a6 0x21dc0ee82a50d46 0x3be07781c70be6) (w 0x7520e3c29d05c5 0x3e7c7a241f183e2 0x20b2126cde51c5a 0x3ef2152cdf11c52))) (q (q (w 0x25940bc82a5072a 0xe54811881e8907 0x12be24188350bf6 0x242c1ca90231fc9) (w 0x58c2b0848312ca 0x200c01a88168973 0x29043f540359016 0x13ac01a817b0fc6)) (q (w 0x5e424090130146 0x164105863102fa 0x3bbc0ea80b11be2 0x152c29689fb02c6) (w 0x395a01ac1631be2 0x157417a80351c12 0x5e40be8df10ab2 0x61c25c403582c6)))) (q (q (q (w 0x1242418cab006a 0x15844b283952046 0x38b201ac163006a 0x6ec5258ef305e2) (w 0xe545e183c5042a 0x28e0bc87db0bd6 0x120c1db86431785 0x158402c839502f2)) (q (w 0x15ac1878baa85e3 0x23f456e8bc30576 0xbd60ea8835116a 0x3a9c2b589990f91) (w 0x22b2241cbeb13a2 0xce478344b98d86 0x1c4424184f51c7e 0x85418784b91dce))) (q (q (w 0x286c79c83c50786 0x5e417a85fb0092 0x82c06681d5072a 0x28c17880b100b2) (w 0x82e01a85610aae 0x3cc5f485b31191 0x3b9c181831715c2 0x67c75340f38576)) (q (w 0x16c448442f18992 0x23d42478f8d09b6 0x2fac3c582f109ea 0x160c07987110e1a) (w 0x3372079c0b105ee 0x38fa17ac51701f2 0x28c07980370cc2 0x15841058557006a))))))) (q (q (q (q (q (q (w 0x123c17a81c481e7 0x28fc4b288f51186 0x123c17a44838e9a 0x28fc24189151ab6) (w 0x28c07982f10e9a 0x14b42ab80350162 0x28e2b0820b12ca 0x297c05180c102e9)) (q (w 0x1584105896502f2 0x5e410589651e92 0x2f2c42540a38ac2 0x2454079cde71c6e) (w 0x5e44b285eb1186 0x122105c0a30ac2 0x38dc5e58c651f42 0xbc666283951e72))) (q (q (w 0x33040ba8bbf10b1 0x33142b089cd02f2 0x5e405182f10aae 0x1fbc0ce87cc85eb) (w 0x364c17a4483920e 0x15840bc82f10906 0x158401a84af0146 0xbc606d8d50806b)) (q (w 0x7140cf890707d5 0x28c01a85eb0416 0xd62b085630aca 0x230a051c19f1c91) (w 0x28e2f580a31d06 0x1d3c0c7813f0f85 0x3bbc46388050fca 0x4fe01a80a30ab2)))) (q (q (q (w 0x93c040804d02e5 0x415c20a8e0902f2 0x2b0c0518eef17ae 0x157409f8bd713f6) (w 0xd601a80a30ab2 0x1fe03f821b1a65 0x15aa09fc2f11a29 0x210a105c48f1486)) (q (w 0x2a091c11f0246 0x18fc3fe421b9c96 0xbd60668ee6849f 0x204a1f5c7891ad9) (w 0x1b62182c8b5060a 0x13ac231856b0576 0x120e55087ca882b 0x2fac4e885790c41))) (q (q (w 0x12e62478c2c895f 0xeba264caab121d 0x123c12745478632 0x4a409688468aa7) (w 0x3ca459788d0825b 0x16744df88708ab3 0x16842cf83df07b2 0x20c22afc1df03b2)) (q (w 0x17f4819456582e6 0xf7c1ec859d10e2 0x77c0ec81dd1e3a 0x21ec08685648b07) (w 0x92c2eb841b0446 0xd7c0ec859d03be 0x14b42d085a30d3e 0x155c47c88b1141a))))) (q (q (q (q (w 0x160c1cd815102aa 0x168c34f81dd03be 0x151a0a8ca0d0b42 0x109412541558b2e) (w 0x28340a8838b0ad2 0x7642ce81df0d3e 0x16841ef83dd0b46 0x275445841518abe)) (q (w 0x117c13b8ba711f2 0x39e4024824b084a 0x167443885fd0c2e 0x16842cf83df07b2) (w 0x544436855f120e 0x77c0ec81dd1e3a 0x5442c188c682a3 0x68423b8f1882a3))) (q (q (w 0x160c4388dbb0c2e 0x7641ec859d03be 0x16842cf83df03ba 0x5460a8855f120e) (w 0x35d20eccba70091 0x13cc30541dd9402 0x4cc25541df8632 0x285c33a41338cca)) (q (w 0x434822424b89ae 0x17f4214873887b3 0xf661ec894e87bb 0x2a41efc4ab0cc9) (w 0x232a2abc4e515a6 0x138c072455f831a 0x24e2072c0a90aae 0x3ca445245579792)))) (q (q (q (w 0x17e447d45598ab2 0x394073456591fa 0x2d4c41140e589ca 0x138c7a88d5681cf) (w 0x139607280a901be 0x12f42c5816d1bf5 0x12ac07286fd097e 0x13960a880a909ca)) (q (w 0x285418085b509b5 0x35343928fcb1402 0x22dc71289d7075e 0x250c32e85590066) (w 0x9dc59a8223045e 0x3a4013827304ea 0x162c0bc81ad034e 0x139424c849d0036))) (q (q (w 0x11d405484890182 0x39425e84c108e6 0x2fc40a886fd097e 0x13062718bbc8933) (w 0x139624c84e308b5 0x12642728ab316c5 0x129e25386648933 0x3840548589097e)) (q (w 0x129a272c0e50932 0x38405484e5097a 0x35fa253c0e50932 0x38405482cf0266) (w 0x37ec25544e581ca 0x162c0b681510cca 0x129c37e84bd097e 0x394054849901c2)))))) (q (q (q (q (q (w 0x31ac072416d82a2 0x3940708ea48933 0x3740548fa0894f 0x129c24c804901ca) (w 0x15f451284d48933 0x12f61948ca2894f 0x3746ab83dd0091 0x135622c80a901ca)) (q (w 0x3c3b7872f14e5 0x135422f84770afa 0x12427a819f097a 0x2a46ab8ef1032e) (w 0x139407280e101ba 0x1e142be44bd8932 0xf7a26ac1a108be 0x274426a85699ed2))) (q (q (w 0x37b2099c1330e5a 0x37240b9804f0986 0x3da45cb8459094a 0x199449284aa809f) (w 0xd7c0278ac7097e 0x68413e81330762 0x13e0a8805900de 0x3ae42418b090af9)) (q (w 0x15a4244845f08ee 0x1640b680a90182 0x12f424c84e501c2 0x31ac024413381ca) (w 0x12640b6804f0907 0x2a407280e1097a 0x109c1ef404f8266 0x117c1f184a687bf)))) (q (q (q (w 0x13d41ef845908ba 0x1bc0278eb90fca 0x122406084bd0266 0x38402c816d0152) (w 0x1aa2027c4e501ca 0x1be07280e101ba 0x2a4027842910b1 0x1bc0b680e501ba)) (q (w 0x135c22f8b80809f 0x6c0748e3f1566 0x5b405484890182 0x78c2a2406f809e) (w 0x3a66ab867a81c3 0x92c3a9871317a1 0x242448784d7063a 0x1bc71f88950fda))) (q (q (w 0x30421284ab0cba 0x13c00d816d0912 0x10a4074406f8152 0x394054806f01be) (w 0xa42718b6280df 0x1be037845d009e 0x1ce40548d570c49 0x197471f41338152)) (q (w 0x92e07280df02da 0x23ec0ce85f91ab1 0x3e428d88f50fd6 0x135c3a68a3f02e6) (w 0x5b424480c10496 0x13c037801b02f2 0x2a407280df0956 0x14840b9416d8836))))) (q (q (q (q (w 0xa4559845d02da 0x1bc0bc80e50266 0x13c2608d3a8267 0x394099806f02f2) (w 0x3960a88d4480df 0x27e2099c15107c1 0x5444fd416d82a2 0xf7e0a88b188497)) (q (w 0x28821f0c1511591 0x54457e442782a2 0x12960a886fc8933 0x11fa253c1511675) (w 0x5445a1447f82a2 0x12f60a88dca8957 0x325a260c1511661 0x54466144d582a2))) (q (q (w 0x13960a88c9289c7 0x339a290c1510aa1 0x5443c1455182a2 0x160e0a88a808ad3) (w 0x3aa2cbc15118b5 0x54466a40eb82a2 0x167e0a8879c8b3b 0x36a22d0c15115e9)) (q (w 0x5446d345a382a2 0x172e0a88e268b8f 0x2b1a2f9c15113ed 0x5446d7461f82a2) (w 0x18e60a88e988c43 0x128a24ac1510929 0x5445b544a382a2 0x19ee0a88d628c87)))) (q (q (q (w 0x2182340c15119c5 0x54426e468382a2 0x1a760a88a9489bb 0x2aa2352c1511d7d) (w 0x54463b46c382a2 0x1bf60a88ce48db3 0x40ea005c1510015 0x54482b472b82a2)) (q (w 0x1e0e0a8895e8e9f 0x2d1234ac1510d29 0x54472b478582a2 0xdf60a8837c8f13) (w 0x11aa3cec1511f25 0x54448c446b82a2 0x1f260a889448f8f 0x2b522fac1510be9))) (q (q (w 0x5442f747cd82a2 0x16be0a885ae8bdf 0x13122f3c1510bcd 0x54459b44c582a2) (w 0x14260a885088fdf 0x142a3fec1511521 0x5446fd450b82a2 0x20c60a88b40903f)) (q (w 0x25ba421c1511f59 0x54459f486182a2 0x21be0a88a1c90db 0x282a1dfc151077d) (w 0x5441b6487182a2 0x10360a8840c86db 0x1d1a15cc1510571 0x544219474782a2)))))))) (q (q (q (q (q (q (q (w 0xb8e0a882e28867 0x8fa183c151060d 0x544161423f82a2 0x55e0a881568587) (w 0x71a211c1510845 0x54415841c782a2 0x5460a8821a8563 0x2c0a10dc0cd0611)) (q (w 0x3da184ced10772 0xee621a80f51d36 0x126a21acfd70091 0x20a63ed882908a6) (w 0x40347238a371dd5 0x267243dc8231dbe 0xf3c67948999e7e 0xd144a4489f879a))) (q (q (w 0x22c614f8d38868b 0x151c13b835f05c5 0x103a45bc3190766 0x16dc1af85970ffe) (w 0x179430c82e30816 0xf341e78aec8c33 0xf341e58f90879f 0x231e27c87e68fff)) (q (w 0x10944bd8b130a41 0xa7475c449f893e 0x2acc705847708e6 0x5e44ca81750e46) (w 0x13e45c188d68a43 0x2acc3f3845f08e6 0x26540ba87230182 0x22f2477c5210792)))) (q (q (q (w 0x187413b829d0766 0x15f433a845f0b6e 0x285439787630f2e 0xf2427984d30ea6) (w 0x285440748f1879a 0x6b43f388bd00e6 0x23bc47888d708e6 0x19fc32e88df0a42)) (q (w 0x187a290c2f70792 0x109467086a910e2 0x229c3ff88d511df 0x3c9c0f188271302) (w 0x1d4c3a68713147e 0x148441380d70da2 0x209a290c21311a6 0x1b463ff851b1e82))) (q (q (w 0x3b9c0608ce111aa 0x1e443c787130eb6 0x14841e683cb079e 0x116c72e89808fff) (w 0x2e9c10c861d0532 0x229c117852110c6 0x2b7a3ffc2f70ffe 0x23e64318ba70c26)) (q (w 0x10942ce85290bb9 0xf341e586d08a53 0x1b4429488d48da3 0x1d6c77380c108de) (w 0x1e443c787130d7a 0x23e445382bb079e 0xf3e29088630ffe 0xf3c290c5fd10e9))))) (q (q (q (q (w 0xc5c3f343cf91b2 0x1b4656f829d117a 0xf3c368852111b1 0xcf619e82708da3) (w 0x2b4a3ffc29d0449 0x3d3c46a82731cba 0x8a4310838d100e 0xf2e1e582710446)) (q (w 0x197c4138cb911a5 0x235c1e58a7b034a 0x229c1e4845f08e6 0xf1c4708a370fce) (w 0x22f42fa87ff053a 0x1f9c18e831711be 0x1b441e7830f05ee 0xf2e46c852108d2))) (q (q (w 0x23621e7c9b90b41 0xf2e1e588db0bf2 0x223a290c3290fcd 0x223a368c3cb0cca) (w 0x1c8a403c3cb0cce 0x3e1473f87c51c6e 0x16445e81790342 0x6861e5888f11ae)) (q (w 0x39fc6c98ff70e45 0x22f2391c3cb111e 0xf2c44780591712 0x235633088de914f) (w 0x15b422f88db114e 0x1cbc3b187970afa 0x13d42698753142a 0x1c8c0d187c50fce)))) (q (q (q (w 0x223c1e683c90342 0x235c40388d30796 0x355448d88d48343 0x17e446d81a111ae) (w 0x17f443a8c6b02ea 0x68646c83cb111e 0x234c46f852111e1 0x209c0c686670cc2)) (q (w 0x223c02c88bd0342 0x17e446d88d70796 0x68646c85fd10ea 0x13c0b280f910e5) (w 0x2c741d9404f8182 0xcb444745218e5e 0x17e446d84730796 0x134a0d0c1a111b2))) (q (q (w 0x227c3c78beb118e 0x201c46981a111c2 0x1b4446f83cd0792 0x6861e5888f0cc2) (w 0xcb648881d51185 0x1c941a383b11149 0xf2636d89410e36 0x33821e5c3290ff1)) (q (w 0xf3661584250896 0x112e06f80db13e5 0x134e6f28e4b14b9 0x109422e84e10931) (w 0x149c28881348933 0x260402f81fa826b 0x4cc24b85a089c3 0x3744676800a892f)))))) (q (q (q (q (q (w 0x36f202fc22f00be 0x109441b422f929a 0x1b4623b8d428adb 0x592124c2490cf5) (w 0x60c412472396ea 0x1f160c487e50f86 0x6523f3c10d0e45 0x14bc50241958a66)) (q (w 0x129a297c1a10a62 0x6443d1480796e6 0x24c45b488b48323 0x209e49988cb113a) (w 0x20de0b489dd12a9 0x23aa43ac1f110dd 0x3e402f488f978a 0x1ac43bf489f930e))) (q (q (w 0x5c2188045048a 0x14640a386930132 0x1b4c5138165189e 0x1c94393894113ce) (w 0x107a00bc1a10a76 0x175204cc8cb0c92 0x10944bd854f0b5e 0x199443185558aaa)) (q (w 0x2b42aa46d3815a 0x23cc36d455590c6 0x23b406b89870e46 0x24cc3e8821306e2) (w 0x20d407c854b1cce 0x22744098131116a 0x14b449385fd0da6 0x15546e080ad12f6)))) (q (q (q (w 0xcc23bfc129023e 0x1d8c2bc865d0426 0x2a22453c90b1282 0x14b43bf88a7130e) (w 0x22742aa8dc112f6 0x20d405680f90da6 0x242a056c11f0252 0x3782117c931045e)) (q (w 0x1dec2df455592da 0x2b6056881e8da7 0xc5c064818515f5 0x1dfe4fe87a28ef7) (w 0xa02453c48f0201 0x3fc45c142818446 0x2b043d148bd91da 0x88c45a86490206))) (q (q (w 0xca43328d1709c2 0x197440988cb1262 0x23f400281a7035a 0x26540bc87f3015a) (w 0x234e10986a8918f 0x1d8c4f380f10836 0x22d432e894d0af2 0x204c485817909c2)) (q (w 0x235648588fd1312 0x8bc501852d02bd 0x18ec32e863d1262 0x3fc435485d31836) (w 0x27c05380db062e 0x68c0bb88cb0152 0x8a446a8115034a 0x242c332889d1a2e))))) (q (q (q (q (w 0x144ca8179118e 0x15e204fc7f3015a 0x1f42053c9891fa6 0x24fa054c19d19ba) (w 0x2a43f9409f813e 0x1b3c2a483b28153 0x232c3a983170e5e 0x22740d2856b0936)) (q (w 0x5dc72881730182 0x4543f980ad11fa 0x2a44768ff10fa2 0x45466e809f022a) (w 0x2a4145890a8153 0x319c05289a28153 0x3040938176814b 0x26247e98961060a))) (q (q (w 0x123c052890b15ba 0x2b447e809f11da 0x6f45dc40a58152 0xc14331812700b2) (w 0x23b4247890b15ba 0x1f440c780ad11fa 0x24fa0afc8130fe6 0xc5c3bf4229859a)) (q (w 0x2fac345858a845f 0x3b9c44487110a5a 0x14b460b428b891e 0x2fac3ad87dd0a2e) (w 0x24c41af8b070e3e 0xa2c187831d0786 0x40c11788cb035a 0x123c44e87d1031e)))) (q (q (q (w 0x22d41f2893e845f 0x2472885b9045e 0x2b447e88ed0fe6 0x2a4052815f1026) (w 0x334117428b813e 0xa041a5422f85ee 0xa0639786bd0762 0xa043ae84cf0a35)) (q (w 0x227402c88cb0c92 0x3e463a88b5045e 0x1f440c7815f0516 0x123c0548813014a) (w 0x2b447e800511da 0x199c052c09f0fe6 0xc5c08184068153 0x69c46588130c92))) (q (q (w 0x57e45a8179035a 0x644409811502ed 0x227418b80a501b6 0x2c1a0c8c7f30152) (w 0x5dc07c81150c92 0x232c0c887250e32 0x27c1a180a501b6 0x29a06dc0a9113a)) (q (w 0xd344a6871f13a2 0x242c68b82230cbe 0x24fc47e88130206 0x57c06d8cc5014f) (w 0x23f400283430576 0x29404f87f3015a 0x24fa04fc0a9113a 0x2652052c0a50156))))))) (q (q (q (w 0x27e05288b5013e 0xeca052c1e90435 0x3cbc4a0872504ba 0x23f445a85e119a6) (w 0x2a63f983170c62 0x18ea06dc4e1127d 0x12241e1815f94e2 0xd341ec835f056a)) (q (w 0x88c20d85d30fce 0x1c6c0c8cd170d52 0x334c46586db0586 0x22d449f88fd0152) (w 0x1417b80db0bc2 0x20d431887f3015a 0x1e1439840a9813e 0x232c3e8823f08ea))) (w 0xf4c1850306 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,117660295028871),(5,98967791960232),(6,9150566945894354174049),(7,657604719695413264),(11,436943330585774325228765961568513371095055),(13,14362787926),(14,19109721485375914416294164928141738016),(16,1139540460714762354),(17,91818415824993),(22,708174246064059604523786567767),(24,11843327642267988451354),(25,100067303481398),(26,1139532214645448737),(27,12214255649),(30,100614307520609),(31,69287875487295499042946359508211023889),(35,6368924221690545833409223779008552),(36,1425454),(39,10552523999095705305119),(40,8265109704713401802776),(42,106115020226593),(43,1117024661265236065),(44,1581239),(45,940929337986776363627123548186),(46,8043645193032022056987),(47,12550791322),(51,7890565457472423925014783756255249),(53,122406174417886809864421391),(54,1139527816330846322),(55,1728663),(57,12618117929805699014681),(58,15101255704),(60,1116995523670524024),(61,66498631664601462463430801),(63,58337164811516112069075084),(65,8744693536428313944200),(68,12550742062),(70,309512515282083774287235506198),(71,708186330525489717430808944659),(73,58654213782778251633642296189116481565),(74,1017924578943811722),(75,16106971160),(76,4868253730072292988437552492134425),(77,282270278373146871828672757766),(78,2028471242300489109506482273075206),(79,131952066846832),(80,9150593984536695742522),(81,123158188490785),(82,93696215596118192817561625),(83,39881383673105537767836740213799346226),(84,39881403811896566146557391707247476751),(85,118210050777247),(86,131956093378672),(88,14362001441),(89,136905372827849),(90,9187564030580252598417),(91,390660774542806199975480254115423709274138),(93,7896057746692873887830),(95,100062068416566),(103,117570471175457090184601610),(109,131953946181766),(112,11408883751),(114,123709487816849),(115,837756398619541537),(116,9799024774),(117,1810649),(118,103367400738063147178860569),(119,139104395567159),(120,12765583798203610259485),(121,64986847074673984699244608),(127,15168282794),(128,37782326473739374294351901),(135,122407096840672632358789126),(137,1825580289944514897476308764278790),(139,770202957992124550),(145,8080493645739030790198),(150,8080511661237051899962),(153,14228750536),(154,66499000662538279307149450),(157,102816283836462),(159,67707778867653077879570528),(161,6899906538516784431238),(162,117570471193471488694116358),(167,29231147873723330936595397665455919958160799113222),(168,128105185665196),(169,16980386013),(170,299610809352780439751368302624),(171,123709554950301),(173,4888575735318684794046332956573725),(174,66498041368793302982434970),(175,559612373299330689999435989106),(182,139103322177696),(183,1080987070703943824),(190,86871888756769),(191,8855148809891133005857),(192,3579078221848289452046),(196,86871082803233),(197,12986944724889504055321),(200,234982244967083567481732478964374377766903069454581782),(202,37783211994024354503131168),(203,963870935370252352),(208,67),(215,1121502420691329057),(218,1013416031379906705),(221,1966104),(223,10847144907794660253702),(224,30225064158939170161885194),(225,203417369329699),(226,123154966519841),(227,1139543209829433519),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,95117554827398),(233,99515601338502),(234,139102583791803),(236,129757540212782),(238,15237528551280588808230),(239,36574175444400187866800160),(240,23757373539),(244,72543850918837636143767577),(246,12027750053606685204486),(248,1139516821147607199),(249,5756041752418271895585),(251,532377389982186944115485311111),(252,16174424203),(253,100066833784966),(255,9150593986731289845789),(257,299616552599018869327990562838),(258,52174531559270023069093006316749070382),(261,34760011924706101771321366),(262,1121528812326428718),(264,849264650346164774728439889952),(265,1761394),(268,1085497817961980074),(269,11437526309087280939033),(274,132505111232687),(275,66194370657973198062354454),(276,131953946189936),(277,139104932602043),(278,1085481871620833455),(282,2398324453952576544793),(285,10588867995857487921174),(286,170159794518617228824233075964402372706330),(288,33853944681719847845167138),(289,1414190210337841178),(292,103915929821352),(293,139103322218696),(294,626471413245774496235523522732),(295,37783396492984790827851801),(296,8264929570068720001055),(297,7674696811761380884625),(299,1080925487582617655),(301,86742825904327641916506138),(311,2957667),(316,2271889873847502041422045460684834),(317,122105197422654854925770786),(319,708177872841491411418101768224),(322,123616834470152191827386402),(323,7870367244415686452791706793541649),(324,10551929453568162258958),(326,2271877479334687806636249575604240),(328,11745468561),(329,6490985159134950370192605347315744),(331,123707273224246),(336,869295894763380881),(337,8265123215508995792923),(338,123155906789409),(341,539789614310445999035886460960),(343,1704007),(344,1085491220020125900),(347,1139543209292456105),(348,1121502422705201312),(351,11289920813158069854226),(352,11289920815357093109778),(353,123709488111773),(354,123705729720470),(356,102816485367922),(357,12885426223),(359,14362820694),(360,6899870498173819601010),(361,837769598330101906),(362,819754100241612915),(363,56221839838157080735432850),(365,2312442301262406305528384630046738),(368,4612122915974116999197),(369,139104395690160),(372,118208171557011),(376,8265109706363072757856),(377,14020088509750865256508),(378,93695994163116321169399833),(381,8301994203254759858316),(386,4868238865723254535751849076211744),(387,9187564039927443488925),(388,94909864187588044262957106),(389,871575679870109442291643645984),(401,16174997705),(406,8265105218154795892800),(408,9150666047630171045977),(409,4543799557759496850596632258363447),(410,981871590654828571),(411,1121502422705283248),(414,130306087977135),(416,136351858475181),(418,767549120744280908782603853851),(420,94905288935630121780789279),(425,623987672086631186031477907488),(436,76171477090079192420450460),(438,1121528813467689120),(443,9335065929973333475361),(444,1414224295265525810),(446,9335174021314072215740),(451,15200959386078618779680),(452,102814471741486),(457,1080925489058799639),(460,9150566931048664883227),(463,19647258430245742634549270),(464,132503030833198),(469,130305752432815),(470,1139540460647653546),(475,139104932995265),(476,209530010150096005081521412084636491548285924710367238),(478,1139547061341593814),(479,124259512303790),(484,710635617851608818881090895904),(485,1134975283938992185),(486,138554573078747),(487,139102919475402),(488,11584893080700599877643),(489,14794739153262386675778),(492,27506087995559712257204246),(493,1139531116610953331),(494,111610229211183),(495,123709756735648),(496,138553163702426),(500,8892344074953620176926),(501,2535600816705977789725482202652727),(502,100617126207534),(514,986393883255758912),(517,139104395796656),(518,14698619084),(519,36574286156377732552253472),(520,6494010606653822566534),(522,537320987417808517285672173590),(523,15637487750),(524,70125667467947570286100647),(526,134702725243055),(527,2398346975798534291481),(529,136904298733725),(531,139103053766856),(533,139102986346675),(537,1121520016233693344),(538,11678236702),(540,12766061183063787266077),(543,1080925487582421023),(544,1679558),(546,74962256262168767948841007),(548,995408229403197585),(549,9298127374490807648380),(550,544756790485752738703819907216),(551,136355616891085),(552,76473708689101886483497117),(553,117659959279639),(561,14564114486),(562,299616249482075199291347124249),(564,1974477),(565,14228791441),(568,3547423),(574,27506087995559712257204238),(575,132506252378321),(577,100615985487918),(586,1121520017105748125),(587,9335038907826619105480),(588,16980336855),(589,284755528844462396549617623062),(590,120410819158130),(591,1085487921149223026),(593,1121520016233332893),(594,15101231313),(595,123709622509772),(596,8154433776309922652310),(597,136904298930380),(599,71284395073523870561582316811951988768),(600,16617236399593237087901235419493253126),(601,856689871660317657048476237834),(603,4612122915974116933661),(604,103367400765086945107173401),(606,1085497266998477000),(608,139104395927756),(610,1085495068377948360),(611,76473708666597083694203063),(612,9298276029017134923869),(617,9335169526511611281583),(618,1085491220020125856),(622,123709756743895),(623,8043618172539943247899),(624,102816552444038),(625,1139543212446982356),(626,1085491220020101280),(627,71635385522569407101362208),(635,168796671290074395025922142542957067337753),(641,41210611604508806885528399841291878432),(644,16711950553),(645,16712081613),(646,1139516821147631786),(647,123149664657432),(648,120960977551507),(649,542278794823679445675146977338),(654,9003029042994028437618),(655,74962256122560483270328464),(656,15975668589031089176608),(657,8117553800061971415155),(660,94909015754472937713262642),(661,8080637785666051260531),(663,2515308503280075556285756197109812),(674,11409866798),(675,11806461178467179749408),(680,1013428677374443677),(681,37783396492986990186651673),(682,10588976087196683132960),(683,9298276029016866521177),(684,1135012671697158205),(687,8855301908088200896543),(690,16107913306),(692,9187491979034602586227),(693,12618090910408166268950),(694,120410952908914),(696,76170591763467142023053466),(699,12987070831177367224400),(703,2535600816706162261665970299076633),(704,6899902026121064046707),(705,136904298930385),(707,123709622403233),(712,1139543212044017839),(713,1859799),(715,139103053611165),(718,986403230916870298),(719,98968060395688),(720,1139531116342493384),(721,7121253958802984001682),(723,15532703502249109282872),(727,15906537674),(732,1080963973643952151),(735,13282160193960348811304),(738,9335137992515979124850),(739,869293696008708231),(740,131957033337013),(741,1085491220020134100),(743,66196584740194986375766131),(748,9150449853955188408377),(752,8855419042361449373723),(753,139104395993271),(755,1121528812595151024),(756,75264524538501884481355806),(757,123158187483160),(759,15101231239),(760,9335137989766931775669),(761,123709890978001),(762,139104932995276),(763,1135039062660710570),(767,648574425796845615),(771,37783101264017565484982304),(773,36574175444400737622622240),(776,117269494288334069109948482),(778,7932820615057198161944),(780,626470504152995246118808248352),(783,16174973137),(784,810744701695393960),(786,1425511),(788,1121528813467541680),(790,16443531378),(791,1117015859333177401),(792,123698749366295),(793,12618090910408166268998),(794,9150593972439249518625),(795,15235178610),(796,106114953126063),(797,1099002567986659442),(801,65893357062023359596052636),(803,62476231120297846563851675032787419202),(805,139104664330354),(806,139104664068210),(807,792336940066679315466660741152),(809,11806758476516061282336),(810,1008926727482908696),(811,284752808613717738307371589654),(812,8265123232005697019962),(813,616564265563687257995042103411),(814,2039922),(817,39881383673095563170409568009250856992),(818,1499250),(820,136353804632179),(822,1013431425616298014),(827,1666451723256750181),(829,98967590625448),(831,12215246987),(832,986399382491603098),(833,9335169526510000931016),(834,1085482419967213724),(840,8301854575166589493271),(842,9335174032310597853400),(843,139104395854000),(844,12618117929806504124441),(845,13873000948669119651865),(846,1117025213840326871),(850,1013431426757615773),(851,14351864145614343323654),(852,14362951814),(853,284361177655804617240852458975203837999482091549876258),(854,14315123789751604543522),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,309521584070576447955929595929),(860,3481903),(861,3514655),(862,3547451),(863,37782916774058281973399612),(864,3481873),(865,1085473625149415595),(869,3449113),(870,3514649),(871,3547417),(872,132505580740743),(873,15053047625036465766440),(874,3514653),(875,3547421),(876,1139534415212937376),(880,9150593972441799458873),(881,105562780213279),(882,213860112490506),(883,1085491220019667089),(884,596758433233301089616807788576),(885,299616551934913580619228512281),(886,14352026281799475060742),(887,1117010367546597430),(888,7342646410684658835594),(889,3350823),(890,3219763),(891,1116998823077904544),(892,1139540458902626459),(893,4237528169261099874800303179665015762296455185),(894,123709890822301),(895,3689727158897085054986),(896,27808651527870649867649046),(897,14647165200672710262850),(898,3318087),(900,1121528812326477993),(901,123709823778905),(903,16926990841650492131688462),(905,3547447),(906,284752808613717738307371589657),(907,3350841),(908,3383611),(909,3416379),(912,1711498158918041660),(913,18136064199188913963876374),(917,9187347845152077373612),(919,3547457),(920,123709823656081),(921,36573585072016539659739153),(922,14942313105852063088706),(923,711649014735487006),(924,80273610948710),(925,15052993570294320398402),(926,132506252083360),(928,3914940843157395123115444261830678),(929,284755831075894770665110487071),(930,1080944184179867760),(931,1121528813467697312),(932,7084401006901038776476),(933,37783211921946417352228890),(935,1139534415279677585),(936,1589839395187032124),(938,3763428555252453072910),(939,2842911),(941,3514715),(944,1116972981198831736),(948,284755528844462396551161184281),(949,16926990841650492131713038),(950,56220880485825171643924522),(952,3579060201952221806617),(957,37783174906860529969782809),(958,33853944681719847509622818),(959,284745856257174233466464870422),(960,5821678020403071053908916688052250),(961,1139543211977146528),(962,14832836816),(963,309521583664748076135027572765),(964,1013428127618662560),(965,3416435),(966,3449203),(969,12987052816778589241376),(970,11585118278274758623261),(973,37783211994004011390222378),(974,98967926169768),(977,11806208973589243494429),(978,68010121003036021777203338),(980,16175079626),(981,2454431560583041301546289728946210),(985,2040035),(989,1950094376806252576),(990,869298094323687600),(994,105563720646689),(995,139104395944145),(996,15168397451),(998,139104932864160),(1001,132506990420113),(1006,846826250805483333048840445974),(1007,16926990787607296603242510),(1011,27505276271257128777539606),(1012,123314123386405015691821122),(1015,9298172442923278499985),(1018,76170628652445639682261137),(1022,1085466478256726191),(1023,132505111371951),(1027,8302025744398761336977),(1028,12550799406),(1031,1020135437826175645975857856537),(1034,1116979575516766238),(1038,9335137993064728445102),(1039,1794202),(1043,6490995069910590485377454237941792),(1044,4340886313112570411958777657163806),(1048,123709890887840),(1051,160949132097927575430135726094),(1054,309521584070535900715876286496),(1055,1117020815793389728),(1057,123709823844564),(1059,837749804301860922),(1061,864771402066083904),(1062,1950089428668399638),(1063,1020135437826175646525613670425),(1064,14315123807345938333762),(1066,76473561115163589048770715),(1068,1008886590141939808),(1070,29319808829440772280672285),(1072,9150670557824788332719),(1073,1859699),(1074,123617277192009961460531234),(1076,1715922041670549530),(1078,1013424278790725789),(1079,138551418642607),(1080,8080633273270599213170),(1081,14698561690),(1082,106115422871711),(1083,1139540463198052466),(1084,467997858884264306003884032134),(1085,75263897281646633958195230),(1086,4543799549294396355838402066047008),(1087,64475265903537215234865257122017591328),(1088,128106058031264),(1089,100067303571607),(1090,9335169523761758765171),(1091,8301976191055340748956),(1095,123159664443481),(1096,1085473625619013777),(1100,67706745768919601726627870),(1103,86445095972907320600690719),(1107,309519769833269774274917711901),(1108,7707939637059647708923273642082364),(1112,8892344067805116891281),(1115,96723400707105666021908512),(1118,594275900520839480272383901718),(1119,1134992874849968189),(1126,1013430327044579443),(1129,13557088370),(1134,9335169523761758806131),(1137,1000285777286429109445917474850),(1139,891814991270994055),(1140,15168037003),(1143,8892317049506625732722),(1151,9335169523759611019379),(1158,6936818044912748806259),(1165,824254950284402785),(1166,1139543209829310579),(1168,1017933926671949939),(1172,76473708761177622731669619),(1175,990912328974811250),(1178,851280397144834163),(1179,9335169526510873321587),(1183,1966254),(1184,3383583),(1187,136354475065433),(1188,11437373169657520209951),(1189,19647258389713345988214801),(1190,1117024664016519257),(1191,10551947470165694996502),(1192,1679505),(1193,6899902032168378056819),(1194,19647110820264355939139598),(1195,3449209),(1196,3088705),(1197,139104395853993),(1198,8264979067335235330075),(1200,284755528881373903497283764246),(1201,309521583664748077784295014425),(1202,123158188507169),(1203,36574286124865180886564896),(1204,10671538209),(1205,981886980193509403),(1206,2892063),(1208,1589803107410591770),(1209,240187873635531824351873859613),(1210,1080943082252017745),(1211,36574286084320138245832736),(1212,123159664599129),(1213,14765744338),(1214,9150449852302700060736),(1215,26599578080260235488075790),(1216,12550791334),(1217,66527299117113),(1218,777502511240898437642916806682),(1219,10551929453568162258970),(1221,87971601817747),(1222,1654855),(1223,86441553801713007995387935),(1224,708131022280062442320593084447),(1225,8855301932278463569979),(1226,10738720915),(1227,79172421034033),(1229,10551947470165694996494),(1231,12987471686730588627024),(1232,15101116561),(1233,123705729663121),(1234,3186995),(1235,282280554095039643588122443794),(1236,3549661868815204458824508392079386),(1237,11437526296992653131814),(1238,7121280982050149761170),(1239,309521584070549423609117614102),(1240,10551974489564368805902),(1241,130307229155533),(1242,869297544567799922),(1243,2629947),(1244,1794249),(1245,15101173920),(1246,139104396050640),(1248,86446239720617418101612566),(1249,4237311749011185027091816076414821594164592668),(1250,139104396001482),(1251,58034269161203918065491990),(1252,309521584070576447957808676896),(1253,132506252411040),(1255,14430060679),(1256,3514721),(1257,2892097),(1258,309514329630138468605683433504),(1259,16107700288),(1260,2398324453952106733582),(1261,3449143),(1263,626472622171486023923079970931),(1264,309520072249192106574746091552),(1265,15839125643),(1266,707150362641645626),(1267,3383643),(1268,29319845736440270149992480),(1269,2842939),(1270,2580767),(1271,4543646026293627706599692049244219),(1272,10551929459065653248025),(1274,106394622720071898432667680),(1279,1013426478418231360),(1280,3383607),(1283,19647073926779507122053142),(1284,1103484175300837491),(1287,3449175),(1288,1292580927314640918),(1289,26599578080260235488083990),(1290,3383639),(1292,26296202859679909463449626),(1295,16712040618),(1297,9150593984536427307062),(1299,3416445),(1300,13557383283),(1301,309521584070553915114050027549),(1302,14698078355),(1303,1139516821147631770),(1304,12550758446),(1305,1135039062660833455),(1306,9150593986729276547159),(1307,1085473625686343855),(1308,1085473624812920889),(1309,986406526632845459),(1311,3416411),(1314,1135030815182258288),(1315,9298028305192797995054),(1316,15101141127),(1318,117660697477143),(1319,981847947531182163),(1320,123151812403233),(1321,1134992872366907451),(1322,837755299443515453),(1323,554662123266328911722218397792),(1325,132506990280849),(1326,1117025214578163880),(1328,37783211994006760236449824),(1330,925720),(1331,824246153520504977),(1332,1135039062660849834),(1333,1135030266030686301),(1334,1135039063399211180),(1335,1080987070167130256),(1336,1103485275215413408),(1337,11806208971939372072977),(1338,544759813427198308464242081834),(1339,3383667),(1341,76171218835662161023672476),(1342,11585253399457786454071),(1343,37783211921949166198521888),(1345,15033311328),(1346,16443465941),(1347,1622097),(1348,131949046661206),(1349,7651246166),(1350,102816753819802),(1353,123152147685407),(1356,13872496542212319518776),(1357,13872496542762679066649),(1358,9298275992726473170974),(1359,123155906347041),(1361,1117015859333111863),(1362,8053899350),(1363,132504104591530),(1365,9298276025712023183453),(1368,15906234541),(1369,13959880839),(1370,13651153631026661179442),(1371,9150553421901131235448),(1372,4464580488031405129753),(1374,824254949747777674),(1375,136343804387383),(1377,85771571175457),(1378,9335169500119573987485),(1381,14020088512500852293692),(1383,309521584070553912365539541018),(1384,15167873163),(1385,1794246),(1387,139104396001450),(1388,11744403495),(1389,111062486999175),(1390,1080987070233444441),(1391,12550799535),(1392,981890277923299383),(1393,34758831188952601950732314),(1394,139104597450972),(1395,76169411027718040785748122),(1396,9150449851754554531870),(1397,16710811702),(1399,1008859097451667511),(1400,14698602631),(1401,4612172457219889520669),(1403,986406529451647123),(1404,11437733493362508881970),(1405,309519768837001462063827255318),(1408,12685009069),(1409,11745444009),(1410,12281905238),(1411,11585073225236054728730),(1414,14697603155),(1415,9298167939323516395550),(1416,8265006121920630620221),(1417,132505581207753),(1418,11745468582),(1419,1013416029702013078),(1421,132506252443864),(1423,1693481561116835896),(1425,136352328237113),(1426,1139531664017686696),(1427,91819892490375),(1428,284753715308100463677694885914),(1433,1013397887760081035),(1434,1080969475833340048),(1438,7084401006900703273116),(1443,13872496542762007986201),(1444,113643639274792352479641625),(1446,132506252296390),(1447,106115020226720),(1449,837722860897443871),(1451,1013428677173059743),(1452,1117016417008984224),(1454,123709823721632),(1455,139104060383445),(1456,11812519982),(1458,14698545350),(1459,4464575984432851640345),(1460,96718677800160054364004384),(1464,27808651491856696322809878),(1469,8043618185727237677083),(1470,711654509541597217),(1471,1085497268139204777),(1473,29319698144468883111936022),(1474,596758433233301074223644999712),(1475,132505110650929),(1478,29319698112917294823981078),(1479,29319698112917294823981070),(1480,10551803340134145040406),(1481,138554572660875),(1482,12765709902292852490266),(1484,240188176272918688670088126495),(1485,29319845736440270149648410),(1486,1562812850090295378),(1487,981886983818403975),(1488,139103389311181),(1489,16980394189),(1492,1704141),(1494,16926990841650492131721238),(1496,16107405340),(1497,11437445235497895346198),(1499,13023964301730452537376),(1501,26599578080272879938953242),(1504,1139543211977171160),(1505,1139516820946149533),(1506,123152148144215),(1509,118208238706823),(1511,132504104689839),(1513,139103321940141),(1516,37782916774043986778521632),(1519,1049444827861950624),(1520,12765561280205473407007),(1522,74960522092585459152912544),(1523,13872496536165005320217),(1524,34760233285634986286137366),(1525,3514711),(1526,29319845722928921377816598),(1527,1418687215110324256),(1529,120410079993883),(1530,15975443353523779272733),(1536,131956428505135),(1537,2535585955985303265378411156332566),(1539,36573843362462369485094944),(1540,9335115471766177423515),(1542,131951194357894),(1543,1116979574979878942),(1544,123709354016928),(1545,869297544366366874),(1546,132506990280809),(1548,106390084357094681826557981),(1549,111611974123661),(1550,10551929455767118389273),(1552,940939013525403965817992208413),(1553,11806461178465904492561),(1554,284744042757759830836367278102),(1555,1139544860908806301),(1556,102815948292142),(1557,1135039062661095628),(1558,12618009843415447429145),(1559,1013410532143898771),(1560,1794119),(1561,819708464468779062),(1562,869295894897623185),(1563,33853944717761840547381292),(1564,63140865388219903148654454255768895554),(1566,13651113095330674655303),(1567,16175087821),(1568,7626953570371634206016490371997718),(1569,10551929440373620023313),(1570,869295895300276381),(1571,4021727996733640753158),(1572,132502896558225),(1573,15033172015),(1574,12618009843414642122777),(1575,12765709898993713274909),(1576,139104395952309),(1578,13872496542763148582935),(1579,3039579),(1582,1558357077675171922),(1583,76473450412175103421169808),(1585,309514329630174497402702397472),(1586,1085473625686147217),(1587,123705729695889),(1588,132506990485703),(1590,309519770017737215563647942678),(1591,132506319544525),(1592,1085473625417687185),(1593,85770027606044),(1596,4464548965583463874585),(1597,1139516821147566234),(1598,542278793642921171429886263318),(1599,61356379956211997005307926),(1603,29319845686869884500394006),(1605,1085497267132694729),(1606,136905372278929),(1613,1139543211977023648),(1615,11812552750),(1619,1139544862318362829),(1620,14020088505352482938909),(1622,106115489988641),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,139102986395821),(1628,3579060207452397232153),(1630,7084346957107501006992),(1632,8043748796172604792967),(1634,968380033428332691),(1635,1139547061341249709),(1636,132506319282349),(1637,869290946021433483),(1638,960671696029296940649682370594),(1639,11806479223652350337056),(1641,86441553675610017862246425),(1645,37781330205425513064038426),(1646,87421711761553),(1647,74961665777164343940145190),(1648,1794256),(1652,8892393589807892381852),(1654,102816485294234),(1656,819754099772031030),(1659,16107618358),(1660,37783211944481459865616416),(1661,626459019985033346628990541982),(1662,1414215499172503594),(1663,123709890805921),(1664,12482723887),(1665,132504104607790),(1666,132502896590993),(1667,103366643802266),(1668,123705729720474),(1669,12214255663),(1673,16174669997),(1674,106113543618705),(1675,100067303571590),(1677,1080930438539059255),(1679,123707608785053),(1680,1008911880251736097),(1682,284754017687187866718277197846),(1683,123709823385745),(1686,299615645461891771489036132384),(1687,109413622014098),(1690,139104395993248),(1691,103366643761299),(1692,1085491219214500000),(1694,544755278406032920444406988938),(1695,10551947455322220896270),(1696,100617059377297),(1697,14430109831),(1701,1008859096780365847),(1702,19647258443765338347929626),(1706,8892339546062943690908),(1707,96217066455174),(1710,11806208973588706598929),(1711,968376734960574611),(1712,1794129),(1715,15168397482),(1717,9335061411529963667552),(1719,517286689366230118061172669833153459150879),(1720,11409399883),(1722,11437499272096421175334),(1723,12618469225971206258775),(1725,14020088512500852424796),(1726,864787346461286464),(1729,12617969311018801094687),(1730,16174882951),(1731,132505514098822),(1732,7932964730244871307328),(1733,73753367191880368671907904),(1734,2535585955985303143781221217329166),(1735,128107467563142),(1736,119311374540934),(1737,87971601817739),(1738,1540347076943732806),(1739,1008911880251637793),(1740,12987070831177367224352),(1741,12987070831177165439005),(1742,9298140884736309698590),(1743,529893348768565748528165683214),(1744,623989789920938291659305222299),(1745,711622073411887134),(1746,8855419025868774957083),(1749,837768498281513018),(1750,986391134678106271),(1754,810742502202261534),(1755,1117010367815032890),(1758,36574286124867380446691360),(1759,986399381686542483),(1760,1080950782457413665),(1762,101716571013289),(1766,139103389049005),(1767,139103388950701),(1769,1135026963334570077),(1770,8264857502583775559738),(1771,123158187483167),(1772,1116978476005138460),(1773,1117012560865607769),(1774,11584821018158558404634),(1775,36574175471427282584936465),(1776,12987052816778924843040),(1777,1139534414742806685),(1778,139104396050608),(1779,968361891486474387),(1780,118208171556999),(1781,1134975279509528599),(1783,1117025214578426056),(1787,1121502422638174368),(1788,869297544567840928),(1790,124258371461295),(1793,1135028616763613340),(1794,9298172442926029996188),(1795,1139540462124204220),(1797,96768768532615),(1798,8892141388779454971934),(1799,1139547061341659341),(1800,37782289463144991374442527),(1801,132506319184045),(1804,11408908334),(1805,8892141388778314014750),(1807,36574286124867380379582496),(1810,16107651130),(1812,86871888371745),(1813,106394770266938567907999776),(1814,139104597450940),(1815,139104060145757),(1816,15101149329),(1817,139102986379445),(1819,87421711687819),(1820,7305734908138730094727),(1821,136354474958935),(1822,12766061198457352970266),(1823,136354475982937),(1825,6936818045460759527558),(1826,103366643605651),(1829,15637799081),(1830,981884780364947479),(1831,10551947467966604615705),(1837,29319845686888028321480733),(1838,109413622153383),(1839,1859763),(1840,837756402579759239),(1841,837701420219359255),(1842,837769590141607959),(1843,15101288593),(1844,4543710409148386094868209466605594),(1845,114852565094406981922816029),(1846,91819959640199),(1850,11812593703),(1851,1085491769037611185),(1855,824246703410618515),(1856,62871484833978003927744538),(1858,113648325319804157141418100),(1859,12765561280206010277919),(1860,7121168378859754864656),(1861,869297544030838929),(1862,869295895300268189),(1863,206716307021912),(1864,16912449583),(1866,37783396492986988307603485),(1870,6789226075725204021383),(1871,16912449649),(1872,1116991675178483832),(1873,27808651527885493341773846),(1874,1753227),(1875,846818694760842776950768074774),(1877,8043618171438351753274),(1879,1085491769037635761),(1880,8043492070650799120522),(1882,123155906691105),(1883,2398328957001978265617),(1884,123158188392481),(1886,14430060714),(1888,711654509876879385),(1889,124806650757288),(1891,10671570977),(1894,9150404784419448447030),(1895,1116994966531817529),(1898,8043744286519219970071),(1899,13960011911),(1900,12765664862997775466522),(1901,139104395952316),(1902,66800641758581733673123996),(1904,36574286124867378299011097),(1905,11812593837),(1906,132506722246832),(1907,11437499272096421175318),(1908,10604126238),(1909,16107421726),(1910,8375664084311025746090),(1911,105563720744993),(1913,98967590600728),(1914,1468229559589068806),(1918,9150666030035837517881),(1919,385048),(1922,16643981359),(1924,85771571437601),(1928,963872585442344983),(1929,56078784258071),(1930,247723820646129687),(1931,132502896582791),(1932,810742502202146832),(1933,37781330205429360616488985),(1934,98967590600806),(1935,9150670551779554951328),(1936,66527299051575),(1937,1116992771199459367),(1938,132506721845393),(1940,1135009371148263485),(1941,869298093987979409),(1942,11843201538727830872090),(1943,16926990787607296603275286),(1944,8356976741353006003812947211067424),(1945,824246153520488583),(1946,1116979573369020446),(1947,86868264230945),(1948,869298093920878737),(1949,869297544030847121),(1950,981871589849776161),(1951,842269348190101534),(1954,9335137993064527020204),(1955,123708011438234),(1958,123315045737123898500644930),(1959,4612095886679368613917),(1961,968372336846889098),(1962,123709554950289),(1963,981871590655615111),(1967,10670530583),(1968,11812593803),(1969,14765744275),(1970,708159737773159663218282725407),(1971,100617126535303),(1973,106115422740637),(1975,8264983604474263158880),(1976,113643491624268673533354039),(1977,6973711525362110013470),(1980,16175079643),(1982,109413622210730),(1983,132504104607847),(1984,74960116241692341310070841),(1985,131951999377438),(1986,123157584338977),(1987,810742502202245148),(1989,123709353599121),(1991,1121528811319795872),(1994,1085487917525352604),(1995,1139535513248047272),(1996,4462635249165735560861499163648144),(1997,15101288653),(2001,101716638163113),(2002,104576326557677776622018591),(2003,104579573292723340455665695),(2004,1121502422235340957),(2005,15906422955),(2007,12765583798204147130397),(2010,981883686357368922),(2011,9298140900131283918875),(2012,1116994968679555130),(2015,16913399932),(2018,1135024762163830873),(2019,1135043453861503065),(2020,9298275991627162722397),(2021,981870487519322139),(2022,1121502421430018193),(2025,1080949679992872993),(2026,106114751733806),(2027,10603585566),(2028,8043649714780571410522),(2029,1085473625686122641),(2030,284753715345052498618726211606),(2031,75264524610566624271114336),(2032,1966127),(2034,1425521),(2035,124258371461259),(2037,1017924576259162246),(2038,16643981425),(2039,16644964472),(2040,1080981565830078553),(2041,963872581348958266),(2042,963856088674541596),(2043,100616052662407),(2044,1085468127255675049),(2045,1080949678985830433),(2046,106113543676043),(2047,842273747645841542),(2048,16107962464),(2049,136355616514221),(2052,8265105217604838694970),(2053,117655865180249),(2056,864777996719628321),(2058,131953677172822),(2059,11437526317883373985814),(2061,1121502421832769696),(2062,27808651491859996669722653),(2066,1139547061341454524),(2067,11807033199941621514272),(2068,1022419930287661190),(2069,11745443889),(2072,11806704430571753766944),(2075,837755300987322429),(2078,502641438239300500158173913110),(2080,132503030800430),(2085,132502292406318),(2089,8855274888140710928435),(2090,864791189852258327),(2092,1139534415279677597),(2094,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546772 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178449f82c30321 0x334c36d871b0c62 0x36c45a87f303d2 0x2b447e800505ee) (w 0x39d20c8c09f106a 0xc5c4aa8f2f04ee 0x7a405481911196 0x178449f87f30c62)) (q (w 0x20d400282f701b6 0x2272054c0ad013e 0x3c6a054c0a90cca 0xb420c8c8b50bc2) (w 0x1240048005023a 0x232c3f983171d6e 0x18c40d887d10366 0x20d40548665113a))) (q (q (w 0x13ac42141e9813e 0x1a84117c63d0ce6 0x158403689571262 0x24cc36e835f0cba) (w 0x17840c88cd3083e 0x227418b81e9116a 0x6cc3f988cb0cca 0x2b447e80a902f2)) (q (w 0x1fca054c09f106a 0x2a4330893108ca 0x20d42f0866711da 0x8a405688fd013e) (w 0x135c27784f683d3 0x3a8c1ec8a0f085e 0x123c01680cb0dba 0x22d441a88fd122e)))) (q (q (q (w 0x7a2065c1a10fe6 0x20d402c88cb087e 0x17c02441e9813e 0x1a94233858c8453) (w 0x24c211fc157094e 0x1584499824f092a 0x123c3f981e9113a 0x23f4054823f11da)) (q (w 0x2f469e424f815a 0x310c23384a501f2 0x15ac3a984710b1a 0x23b4127858b09d6) (w 0x23f400487d1047e 0x18c43f980a9015a 0x7a444e809f106a 0x2f644f80488013))) (q (q (w 0x2423a87851a4d 0x28ca004c0091eaa 0x2b4344819110c6 0x227418b8eb70092) (w 0x341a0c8c09f106a 0x309211fc11d0716 0x24ca127c8b50bc2 0x3adc024823f0322)) (q (w 0xc5c12781b10fa2 0x5e43f981b31196 0x7a444e86310012 0x2b404f88350152) (w 0x2a64a083868013 0x3b6426d841b1319 0x1b6c51f88fd091e 0x36940b286dd141e))))) (q (q (q (q (w 0x27c41a80ad0012 0xbdc00280da8323 0x36c68d824e81b7 0x36e056809f106a) (w 0x23b406d865f1261 0x27c0048dc10322 0x36e04f88350c62 0x5fc41a83930e01)) (q (w 0x64624780591196 0x7a604f83931069 0x13ac2c488870b15 0x59436e8a0f0ad6) (w 0x23f40c8852d03d2 0x5fc05688351b4a 0x36c44e80591196 0x16320bfc09f0012))) (q (q (w 0x40520c8c7890aba 0x36e06d889d02fe 0x1cc0bfc5b50435 0x249c32e893103d3) (w 0x283c4ed821311da 0x16444e8e4f0dba 0x194a11fc7f311fa 0x199444e8099062e)) (q (w 0x2664658da5127e 0x26212ec0db0cc9 0x227472789410e4a 0x8fc3f988fd04ba) (w 0x2b441a88131b82 0x2604f800901b6 0x15e46cc82dd0a5d 0xfd44ab87630ce6)))) (q (q (q (w 0x2e3450c86dd1282 0x26606b89871776 0x245c4658efd031a 0x14ba0c6c931113a) (w 0x15e46cc82dd07fa 0x255c3b186730cea 0x2e345d686dd1282 0x684000423f82ca)) (q (w 0x9760d086b08003 0x1c0a140c1a10d65 0x6841e9428b8342 0xb460d08734859b) (w 0x1cea1c3c1a110a1 0x68435343938342 0x760d0801c87a7 0x1eaa1f2c1a10c8d))) (q (q (w 0x68461b44078342 0x119e0d08f4c887f 0x33a035c1a100d5 0x6840a240cf8342) (w 0x133e0d086aa828b 0x30e2089c1a10225 0x68404d44ef8342 0x43e0d0810e8137)) (q (w 0x1fa2258c1a10961 0x68405b44f78342 0x53e0d0814e816f 0x1842033c1a100cd) (w 0x6844e145498342 0x6860d083b88abb 0x137a05dc0bb059d 0x15cc52843b982c6)))))) (q (q (q (q (q (w 0x178602c89ac89bf 0x1132308c1630d21 0xc1c3a341db83b6 0x113634488a8860f) (w 0x1fd202fc6f100bd 0x19842634647835a 0x12be26884ae898f 0x192606b8a11130d)) (q (w 0x3a92345c54d02f9 0x3faa348c7c90b26 0x1a440e686911ec6 0xc740d045118a22) (w 0xe1e1e983868d4b 0xaf617f8a99057a 0x1632353c3191881 0x1ac652286ab9062))) (q (q (w 0x9cc16b82150015 0x8547338b34842b 0x1640028981162a 0xb216bc1f504e6) (w 0x15641e4876d0bf2 0x88c2f78f8b1dde 0x2cd44d1827704ea 0x1640028b15042a)) (q (w 0xb3c18682b504e6 0xb5c0fa89810cce 0xb40a98b24805b 0x2c5410a81d7061a) (w 0xb60fa8981000a 0x35321e4c1531c65 0x3e2c794833502f2 0x17bc0cb8e251822)))) (q (q (q (w 0xb433383c908ea 0x16459a89a305ae 0x9cc13b82750446 0x26040018b15042a) (w 0x37ba016c00503ea 0x11cc3d48d850ba2 0x7d4016866104ea 0x17446458dee805b)) (q (w 0x2d2216bc5890a46 0x3b3c45c85210f42 0x7d43f188bb0cc2 0x13c48043c9859e) (w 0x12242a685248a47 0x2d2434c827f1032 0x13e02787ea8a4b 0x2e4407c85230a4a))) (q (q (w 0xb3c060894f02ca 0x20e45a4883a8a4b 0x198416785250fb6 0x1ca44a08a1512ae) (w 0x9dc1e483b30e4a 0xb406e80e304e6 0x13a292c1f51302 0x1c944a085230652)) (q (w 0x88c1b38cb30fce 0xca449c404f8182 0x198479a804f0ff2 0x38c13a83c90a4a) (w 0x9cc13b802d01ba 0xc0cb81f51302 0x13e01680e3000a 0xf260028003032d))))) (q (q (q (q (w 0x13c291c9a10f89 0xb401480dd00b2 0x2c1cb84c6809f 0x3bbc1bb8d4116ba) (w 0x1640bc87c5006a 0x2cd459e86a2806b 0x11744d084730ba2 0x434419437788b6)) (q (w 0xd7c2fc8d4d11f6 0x4f471286a30196 0x2b4c1bb84730ba2 0x54c1e4845b08ba) (w 0x1640278689006a 0x9d41118b150ae6 0xa406e827304ee 0x260401680e3059e))) (q (q (w 0x1fca016c66503ea 0xd8435683d3018a 0xd642f8917116a 0x93a018c0310761) (w 0x13e3f983170192 0x3161b782430d25 0x3dc04780130225 0x14c4258408f8082)) (q (w 0x15e42be83ff0026 0x1b344e880f701ea 0xbfc5d680410e22 0x10606481870ed6) (w 0x15f4009810b0341 0x3dc0b289b10af2 0x61c36686bb13a2 0x188c5cd40138192)))) (q (q (q (w 0xb34160810b0a62 0x1b1436389a507a6 0x5404884bb0172 0x61c07b80f50806) (w 0xaf404d409185ba 0x42c00c853107fa 0x5944d885790afa 0x1b2436789410ede)) (q (w 0x19d418082dd0122 0x4c3cf87111536 0x14040c380c90082 0x1f3c0ce87f08027) (w 0x14742e6816e8083 0x2466c9806102b2 0x2d3c30e821d067d 0x109428840b9878e))) (q (q (w 0x2e614e80b88197 0x355a02ac0550bd5 0x3c244ca8d931cda 0x9c6ab40e382f2) (w 0x265466581139a2a 0x67c0c98179100a 0x26546c9811282b3 0x5e407181591afa)) (q (w 0xa6c6be40e3833e 0x102089c17904e6 0x9cc14e87d10bf2 0x38c0898eb9033a) (w 0x2e2071c573033e 0x20d423b8b4f0bd2 0x16414d8a9f0bf2 0x5e407189651d6a))))))) (q (q (q (q (q (q (w 0x2a7a071c1870ae6 0x212089c0490bfa 0x3f6c66e8477029a 0x18a0acc93f055a) (w 0x7e44a8808504a6 0x3f4c23b82ad18ca 0x1242fd817902b2 0x23242b980e30226)) (q (w 0x38c02485fd033e 0x38c02485fd0082 0x1242fe87f100c7 0x382c14e81ba81c7) (w 0x38c4ca81751aae 0x3ad403181791b26 0xe3478c40e38ae6 0x38c78441598722))) (q (q (w 0x64e6be804881c7 0x18c2b980e30bd5 0x67e2af8834833b 0x6861a589eb20b9) (w 0x189a0fcd0531139 0x3245d6424f8b52 0x2b641a64253863a 0xd7c6a642759356)) (q (w 0xb3615d8252857b 0xb7658389b70a8d 0x9b418781e305f9 0xd341af82230782) (w 0xaec388871f160e 0x3ee437587e284db 0x314445d42fd9172 0x17c219fc52d0a66)))) (q (q (q (w 0x22921bbc3970b2e 0x21ca1c8c8c1021a 0x12208fc4a1023e 0xd0415043c9986a) (w 0x14cc56742a180b2 0x1f8c3fc810d0576 0xd061af837f072a 0x1f6c3fb8213195a)) (q (w 0x16401b86550fd6 0x6bc1508ef3054e 0x15cc75a80631c52 0x12414d80548543) (w 0x15cc1508eb50bf6 0x3f6c3f9405580c6 0x1f6c1a08eb500aa 0x84c02c80371c52))) (q (q (w 0x19543f581af0fee 0x3c2202ac0630ae6 0x2b12028c57300a2 0x38a0d7cbc31c66) (w 0x18c02a80510c2a 0x1d43f6405182f2 0x38e6f38a5680ab 0x5e47fe82f102e9)) (q (w 0xa6c7b042a180a2 0xff61568c0085e3 0x1241fe807f0821 0x2f2c0b9804d05e2) (w 0xa84406818f0f96 0x4fc0bc805100aa 0xa84406818f0f96 0xefa026c05100aa))))) (q (q (q (q (w 0x9640bc8a3b039a 0x1fc07287a480ff 0x1fe0bc8bcb009a 0x4bc6d68f53162d) (w 0x4fc28687ee827f 0x5cc08c8d5f0392 0xb9c2cf413f9796 0xd3c79583c3054e)) (q (w 0x1fc7458173027e 0x5e4599804d02f2 0x63c3e7407f809a 0x4fe2fe82c31022) (w 0x141c26282a9107d 0x272c26a8d390a0a 0x4fc02a41cd88e6 0x1fe03f804d00a2))) (q (q (w 0x33044ca8b931aad 0x2d5c0e686d907be 0x124055804d02f2 0x26ec253407f80fe) (w 0x136026817900fe 0xa6c1b485071ea9 0x3e8c7c3407f81ca 0x1fc79f8f3b02f6)) (q (w 0xa6c026805100aa 0x6d40bc8f3905da 0x92c2c5407f81ca 0x64423d8481094e) (w 0xf1a03fc17900fe 0x56414a813f9f46 0x1fc161817c82b3 0x9bc2df407f809a)))) (q (q (q (w 0x2a0c2d281e10802 0x1e5c31386710ce6 0x3b9c3868a010f16 0x2444109863f0576) (w 0x3f344878ac5063a 0x22b402a81d703fa 0x31c20bdc29b15be 0x400402c8fdf17ca)) (q (w 0x20b414d80c902f6 0x5e403f8eb5054a 0x14402a8059006e 0x1446254055809a) (w 0x14607280550092 0x3f9203fc8070b15 0x11243c4405580aa 0x1546e082ad090a))) (q (q (w 0x5e402882a500fe 0xb0c75a4051809a 0x136026805102fa 0x14628b8c571569) (w 0x201202ac0df12d1 0x1fe56187c3031e 0x39677780e50f89 0x1344b28055009a)) (q (w 0x4044484405580aa 0x134072896482f7 0x63e02680a281cb 0x38e0c7817901c5) (w 0x1340bc8a5101e5 0xe2071c0e3031e 0xe60408085042e 0x20602680e31d71)))))) (q (q (q (q (q (w 0x38e026807f00e9 0x212c007819b00e9 0x5e46f38055009a 0x20407181791b26) (w 0x1366828048801f 0x141425384470071 0x38c42c7805502f2 0x3c040847502f2)) (q (w 0xa7c024400f81ca 0x38dc5e580e88073 0xd2a02ac1a31bce 0x1bc0ba40818df6) (w 0x116c1f1865680df 0x15f2071c45f0aea 0x119c27b84d907ea 0x6418140e58a7e))) (q (q (w 0x35c4a08a010512 0x2e0c2d58ab88033 0x1bb2079c45f03c6 0x5410485490b5a) (w 0x86c6f0867507fe 0x1c4c3b1879701ee 0x2e0c3a98a150d9e 0x63e18e80cd00e6)) (q (w 0x2c6a0c8c3e300e5 0x12dc47a419b82a6 0x6d640588c11206 0x2a602480a9113d) (w 0x85e32485b10e85 0x2e12137c2d10ee5 0xd9c41e429588be 0xb8c1c78cf08543)))) (q (q (q (w 0x2edc6cc42a5923a 0x208c09e8012854f 0x222c42288af0666 0x18242d585be85cf) (w 0x14c416883e50ef2 0x135c2bc8d990916 0x255c507876307ea 0x1b744a08771171a)) (q (w 0x222c410894f021a 0xc7419588971126 0x1dc42d3889a85a3 0x20844a7810d0dba) (w 0xbc616888931116 0x1b7411f89571d1d 0x63a195c94f021a 0x10d4419825916ce))) (q (q (w 0xb44173832b105e 0x1a920c7c01b05e2 0x3dc1808579002a 0x42436787130ec6) (w 0x2eec65c8753142a 0xffc2974015989a 0x36647478b4705ca 0x1e5c07a80f70af2)) (q (w 0x1d4c50a86cf0ec6 0xb460668c4d1706 0x3baa172d0310091 0x5042bc418d831a) (w 0x1b3c3b180f5011e 0x543a98a1508e2 0xc746268bbb12fe 0x15ac5a48902802b))))) (q (q (q (q (w 0x22aa047c7530f42 0x194c41140f5935e 0x3d607a827e8283 0x18fc00e8c3d0c65) (w 0x29dc50a8533091e 0x135a173cd990ec6 0x255c4ed8a0f0d4e 0xcce329804885e3)) (q (w 0xd3e4558c6d1175 0xa3c7714369915a 0xf966fe8048851f 0x8121fec95d11e9) (w 0xd9c42442058752 0x13cc31f82e719f2 0x13cc7f683308753 0x104606b8fdc87ff))) (q (q (w 0x240c451898f1175 0x5065b48140888f 0x263a224cd131c49 0xc6404c447b8aaa) (w 0xfd400f809c8903 0x13646c183010afa 0x14fc0848a0113a2 0xe7c392872d0422)) (q (w 0xc641b38b6902aa 0x19341cb8e2c813b 0x122e3a88de0872f 0x2c1a04ec4f30139) (w 0x233c450893906ce 0x12c61b382dc894f 0x12de44682cd0fc9 0x8fa25dc0130fc5)))) (q (q (q (w 0x248c7e387f90192 0x131e318808c847f 0x1fac6ed83291079 0x35dc22b44d59202) (w 0x1b7420d845f141e 0x4344cd847d171e 0xc647344457891e 0x11f651184f30576)) (q (w 0x238a27bce8108b5 0x9741438c2306c6 0x194397828787a6 0x11dc3c987bf0ede) (w 0x35422b84f708be 0x225444b884101a2 0x58c23e84111fba 0x1f8a22bc48f021a))) (q (q (w 0x2846cc447d901e 0x81c3574501915a 0xdd41d989491ee2 0x1914397871312ae) (w 0x1dbc3b38155020e 0x140429980991c3e 0x22bc16788ad0142 0x228a04cc8b9108a)) (q (w 0x248c2ab89110902 0x35c04642079272 0x250440787f88903 0x19ba223c939088e) (w 0x9dc2db8cb312b2 0x141631f861b0c2e 0x255c6598b870cdd 0x1a3c3d887ad0e5e)))))))) (q (q (q (q (q (q (q (w 0x18fc1b385050bbe 0x141e027889c8a0b 0x145e2b081b11a4d 0x1fca140c28108cd) (w 0x1f1c6704467859a 0xbc606b82f08a3b 0x2152292c5e51109 0x210c2938135150a)) (q (w 0x1a44212854b02da 0x37840718792826b 0x228c06b82f10ece 0x1fda0b6c4f30542) (w 0x107e1b282f1883e 0x1222a5c213059d 0x349c3e2455590c2 0x38cc186455f82f2))) (q (q (w 0x123c19f89e88aeb 0x3c5c16780a10016 0x24a4709803d0cce 0x271421288ab0836) (w 0x169e45688b910c6 0x22ac1dc86590a31 0x16a409e84ba8b53 0x176445b872513ce)) (q (w 0x22e445685a71116 0x106c45588af108a 0x12ee43189c5084a 0xad413b826b0c9d) (w 0x1af4060834d10c2 0x123c3ae83d90e5e 0x9ae111810d1f4a 0xd7c29683b91351)))) (q (q (q (w 0x2c8128c5106ee 0x28d401e8f171b0a 0xb3c135890111ea 0x24a47098ad70cce) (w 0x2714212841b0bca 0x14d480e426b90c6 0x17c60a88de48bd7 0x384c6288cf10532)) (q (w 0xc8c2cb460990c6 0x115c16743238c12 0x224c2f588010646 0x88c49488951142) (w 0x2714212841b15ae 0x205a191c26b10c6 0x22dc14989010bd6 0xee41a687190e4a))) (q (q (w 0xf5c22a8dee8527 0x14b4244852509d2 0x5945f0851b0182 0xb3c38f86bb0eb6) (w 0x88c0868b29069a 0x1794260841b15ae 0xaec43189c5187e 0x7ac0a28ccc88ab)) (q (w 0xd341a382d903ce 0x280438c800b1356 0x22dc30c87250532 0x214c47b890111f6) (w 0xc8c15d829308aa 0x106c21284bb04d6 0x2b5c70989c50446 0x125a0a2c8631252))))) (q (q (q (q (w 0x514712426b9626 0x85421585748527 0x3f745cd80c10a5a 0x1416784f3091e) (w 0x43401e891b0cce 0x159408684668647 0x280438c82748857 0x15ec298839284eb)) (q (w 0x1d8c1d9860d050a 0x13ec27f82750e4a 0x17e4305891310b6 0xc6416e83610856) (w 0x373c1918cf70576 0x218c2b2810d127e 0x5141498fef2002 0xb3c1988d94850b))) (q (q (w 0x2b4c4e785a107c6 0x1a4405687451372 0x3e440f40ad884a 0x35341af807a8527) (w 0x109c2d084870986 0x16bc13b80f91cc2 0x33847b3852b1372 0x2e8401e8667000a)) (q (w 0x10942ee82230baa 0x1af4294407b90c6 0x2b44dc8ce10ea6 0x109e4a3860a8727) (w 0xc641c9842b8bf2 0x24fc03d8cf70576 0x40044318fef1c4a 0x1ee0a28163050a)))) (q (q (q (w 0xb3a0a2c987059d 0x88c0d082858cce 0xd9c659827704e2 0x289c6b783488727) (w 0x1c94393871913ce 0x10b4259445786ce 0x15ec179804507f6 0x27443d38be11b32)) (q (w 0x129c38f87190eb6 0x4346c684570726 0x24e41b389011556 0x199c35443939172) (w 0x109465982771ece 0xd2c5f9869288cf 0x1c943938719144e 0x2bc407c8144892f))) (q (q (w 0x1a4c29685110a4e 0x1c7c38c86bb0f4e 0x32cc23388a1040a 0x177c11184971962) (w 0xe4c21285d50bba 0x24e42fe83670092 0x218c48f892b1172 0xb3c05082e6828b)) (q (w 0x30543384205908a 0x177c2bd876712ae 0x13ec300868d09de 0xe4e2998dbd09fe) (w 0x16f420384610519 0x27444ab857b0ce2 0x9dc1c987af0f5a 0x36f427d85fd0c02)))))) (q (q (q (q (q (w 0x13bc2bd43938a66 0x1c9c3968a2713a2 0x13ec27f83930766 0x29fc6de837306ea) (w 0x14cc10286670bb2 0x18fc42288af0c02 0x184c7b343939166 0x211a259c03d19c2)) (q (w 0x12ee348811f15e2 0x140c1088b0d09ad 0x222c16780a101ae 0x28ac40142118bb2) (w 0x84457884bb0a26 0x10942ea84b31116 0x17f402483931156 0x218c45d88b30c7e))) (q (q (w 0x1fe2108c07b028a 0x240c33382cf08ca 0xb343fc44bb9f6e 0x5147db84bb1146) (w 0x135225dc21100f6 0xd9c33382cf0752 0x333c19381c08987 0x29fc44b8043046e)) (q (w 0x2784258874b08ae 0x18fc08685331b1a 0x16b40ee44d586ce 0xc645b4840f0e4a) (w 0xd9c31f88fb1126 0x103e70884d483bb 0x51425d84c303ba 0xb720eec21100f6)))) (q (q (q (w 0x47c439855901f2 0xb3c57881c90942 0x5b6348831902da 0x1a042458b13059d) (w 0x3e429385710a5a 0x1a3c3d886bd0696 0x5b44518ecd06ce 0x17742ef84b30446)) (q (w 0x31bc1df84250baa 0x218c0a2821103ba 0x40ac11e414580f6 0xd9c31f874b0446) (w 0x3e9c2ee416d8092 0x336c392822313ce 0x51431741dd9966 0x90c2dd843e8423))) (q (q (w 0x289c4ab868f0ce2 0x1c9439387290e32 0x14e429b82111962 0x180447a83fd02da) (w 0x24441b3890f0c7e 0x24242fe88ad00f6 0x119c3704211828a 0x177c11184971962)) (q (w 0x84421285d50bba 0x24442fe83670092 0x218c0a288ad1212 0x33e42b2414580f6) (w 0x199c20785648423 0xd9c10884f3059e 0x3efc1e68fef0c7e 0x51403d88631c4a))))) (q (q (q (q (w 0x66a03dc1452002 0x51603d89370982 0x59a108cfef1272 0x30c0a7825d00ca) (w 0x1ab41468067018e 0xb5c6b34067839e 0x199c167827f0a9a 0x3b9a061c47310c6)) (q (w 0x30c45140c78c62 0x58c4a08a01018e 0xeac58940c39176 0x13ac13b85510c36) (w 0x203c79883b3059e 0x1fe419480c30e4a 0x6da061c4730c02 0xd2c11186b11a0a))) (q (q (w 0xf2c1d787250e32 0x30c2ac881901f6 0x22ec49685fd0092 0x18041088163028a) (w 0x103409a40c380f6 0x30340168506828b 0x51449f88e90012 0x260b188631746)) (q (w 0xb34167866719ed 0x53e712810d08ca 0x36a004ca650011 0x2212ecc0d14ca) (w 0x2e8c0a28565029e 0x30c7df886302c6 0x2c12004c21100f6 0x20a061c941183a)))) (q (q (q (w 0x3b9430d81b7082e 0x1c9465982770e7a 0x11cc0b188170186 0x2c12061c02d0fee) (w 0x32a0a7c10d03ba 0x12c28d40cb8a9a 0xd2c34781c10c46 0x1c6c51f8a27008e)) (q (w 0x1c9c36d806683bb 0x177c3ea828303ba 0x9dc39e861b0362 0x32c480810d029e) (w 0x180418f83250186 0x11cc1b38867123e 0x1fdc3bd88a1005a 0x338448040678092))) (q (q (w 0x1c944f387191842 0x2c12061c727144e 0x32c480810d13e2 0x1c944a080c3102e) (w 0x228401680671962 0x2443187f70ef6 0x12403d84731172 0xb3a033c92b0bfa)) (q (w 0x1a345a3852d0d3a 0x1c9c3948a2712ae 0xb3c78880f48187 0x1a34296869d19c2) (w 0x1e843cc8471144e 0x9dc77285b70ce2 0x1ba42ef80c30766 0x18fc3448ecf0fc6))))))) (q (q (q (q (q (q (w 0x19c03d816308e6 0x14b40b640c38012 0x13ac3f58b1b021a 0x17f423985051ef2) (w 0x3d630083290fe2 0x4f4121810d0ab9 0x121420081b7087e 0x289c4ab85890ce2)) (q (w 0x166421d858b0e32 0x1c9c394852d096a 0x29fc53084eb0e4a 0x58c07a82a11962) (w 0xd9c31f86010ae6 0x4f6385850481eb 0x1ec03380f50185 0x2e4c12e40678012))) (q (q (w 0xc641948cf7005a 0x30e49f8fef0d12 0x1d7c08680fb0a85 0x100421f828b0486) (w 0x1c644ab86710c06 0x1c9439485990876 0x32c453f8a61096a 0x38941b380c30542)) (q (w 0x240338fef0c7e 0x230a004c07b0ae6 0x115444683230336 0x400c21284c11182) (w 0x218c4e28ba31252 0x2446888cf114a 0x101a033c00913ae 0x207c1c8407b8a7a)))) (q (q (q (w 0x311a061c00901f2 0x2e5434680d30086 0x1e9c0b28167069a 0x29dc23886bd0eb6) (w 0x10e29987910f1e 0x3d6025831b0381 0x255c1a68b950ce2 0x1b6c36e871b147e)) (q (w 0xd341118d1681f7 0x1ec427486bd07de 0x14cc0ca868d09d6 0x15e41fd84ee829f) (w 0x3d45ca416d8af6 0x1af44f38d75069a 0xdac3b787630e26 0x14cc15d8acf06de))) (q (q (w 0x6561fd843e81eb 0x3d42bd8579086e 0x3ec0b280c1029e 0x10c31385b30b4a) (w 0xdbc2448493091a 0xaec567805106d6 0xea41678667111a 0x229446288490a66)) (q (w 0x17f402485f90c7e 0x1e9c34640439192 0x29d41a6852d0e32 0x177c259888d0576) (w 0x10942ee85d50446 0x218c06180431182 0x233c033863f114a 0x23242fe804913ae))))) (q (q (q (q (w 0x3de41c840438012 0x30e247828480a3 0x106c0618b9d0a35 0x233c033863f0f52) (w 0x275c02188c300a2 0x10c421f40f58012 0x13f43468be1018a 0x15443f2852d07e6)) (q (w 0x19bc40284eb1636 0x28fc51389571842 0x18fc36d86dd0e36 0x31543f240c588e6) (w 0x30c28d875912ae 0x3140b287a90836 0x18fc45280f50b4a 0x23242fc88cf00ce))) (q (q (w 0x275c02188c300a2 0x233c45284b70012 0x275c02188c300a2 0x88c3a540518012) (w 0x14467088c080cf 0x275c02188c308e6 0x383c2e240098012 0x1460f389aa8087)) (q (w 0x592061c0d70a95 0x22dc39289411cc6 0x117c6f740c59116 0x3d601e87931b0a) (w 0xa1a07dc4091bdd 0x3ec4de414f80ca 0x35843c940fb8bca 0x5167cd81448337)))) (q (q (q (w 0xbfa0d8c47308f9 0x1ab20eed01705b6 0x34c067809b00a2 0x146085810703ba) (w 0x36aa04dc27b0761 0x222c1cb86190532 0x14741dc40cf8cca 0x331c33280c5019e)) (q (w 0x12471288b90012 0x142062c8b30bfa 0x1c441d78ccf06ea 0x64422d40518e5a) (w 0x140423987e3019f 0x2fac4e88213059e 0x211445788ab00a2 0x389445986651116))) (q (q (w 0x14607c881f1172 0x2644c389410361 0x1444458213059e 0x22e471286650bb2) (w 0x26600480c51176 0xb3c4c3896d0335 0x1ea445640d38426 0x264455842501a6)) (q (w 0x199444585d900a2 0x22e471280c51176 0x192c57240518012 0x256c205861f0b2e) (w 0xe5c75080998532 0x43420f88a0818b 0x21dc2e540d39202 0x147406941b182a6)))))) (q (q (q (q (q (w 0x199480180c5102e 0x24e47f785fd0092 0x38bc6f040d39256 0x250412d876306be) (w 0x3574038857a83bb 0x2dc39387651a7e 0x1c61b28535007e 0xe5c30c82991f69)) (q (w 0x2de08683b916f6 0x21043df80711001 0x241094071912e 0x90e14f8a5a8423) (w 0x1c41cb80991f01 0x96418c86e11126 0x1efa038c5e50486 0x3543978841029e))) (q (q (w 0x1dbc2cd80d701a2 0x1e4c4b38b8d171e 0x2662798b8508be 0x26444a8f2d116d) (w 0x179405b824300e2 0x331c00480510cca 0x772038c211059e 0x24245458991021a)) (q (w 0x17f42f2889b11f6 0x14433280710092 0x104c34140718012 0x21dc0d8847f09c6) (w 0x2403880998bca 0x264c2fc8a5480e3 0xffc0ef818c816f 0x58c8008213059e)))) (q (q (q (w 0x43467b800901a6 0x1b4117414f80a2 0xd7c05b89570d42 0x35c4c3839f0dba) (w 0x53c0a98213059e 0x159467b810d0632 0x144069866500e2 0x8fc488406d8012)) (q (w 0x228c18c89031f6e 0x152a038c0d30cca 0x19940388a45088e 0x1b449685f91266) (w 0x1474036c00900a2 0x77c3328cf680e3 0x66c3b18a15015a 0x84c16781452002))) (q (q (w 0x144069816300e2 0x261a038c00900da 0x228c18c8547068a 0x1cbc23887130cca) (w 0x2442056c19b0ede 0x84c16780ad0f52 0x24b42fc84251266 0x24069806d00e2)) (q (w 0x1df4349406d80a2 0xc4411e8237085a 0x321c5b88a27062a 0x35c36d808d0fce) (w 0xb3c33288a1131e 0x13242fe810d0422 0x219c4958901121e 0x1b41b386890012))))) (q (q (q (q (w 0xaaa038c60100a2 0x10c412040ad8bfa 0x14cc631848b1732 0xc6419088931082) (w 0x34e2798367064e 0x23dc4498ed50139 0x13cc06982a710a6 0x22543708480813b)) (q (w 0x1c4332809d11ea 0x1804028806d0012 0xbc2038c211059e 0xd9c48088a1021a) (w 0x2c8c229808c813b 0x2854067408d82c6 0x224c5b487250fd6 0x27410982cf011a))) (q (q (w 0x14403680090cca 0x152a038c07108e6 0x14cc3328cf702aa 0x14403683672002) (w 0x240388fef0aca 0x33dc18c84c6811b 0x15947f7808d0cca 0x1b4028800900e2)) (q (w 0x1a4c35a80e480e3 0x176c65985df046e 0x289c50787250ec6 0x250418a83110446) (w 0xe7c39186db0dba 0x84c16780d7130e 0x207c07c86651142 0x247c433890f084a)))) (q (q (q (w 0x3e463e408d86ce 0x4241a5409d82ca 0x269c38382370002 0x27406880d5057e) (w 0x11c435e8cb3008e 0x288c0cd876f0e5e 0xc8437088971082 0x10941b383270632)) (q (w 0x11e14989868003 0x25044e8819b112a 0x465887250e5a 0x9643328213059e) (w 0x1440368071011a 0x3e44a540018012 0x11dc23787cf0b3a 0x1242fe842519c2))) (q (q (w 0x1b403883670002 0x3de4038400180a2 0x11c16740018002 0x2da439289410426) (w 0x47f7866519ee 0x24028806d00e2 0x3784297866e8003 0x1d8c18983f50b56)) (q (w 0xcac5dd8b8d12ae 0x13cc06b86dd1282 0x223410882cf131e 0x229446280090cca) (w 0xe4446088c9119e 0x26446140518002 0x400488d100a2 0x84c23d82ce80a3))))))))) (q (q (q (q (q (q (q (q (w 0x22942998665111a 0x5fc3f2406d9182 0x14b458d84eb1776 0x276c3d4841b0a32) (w 0x263c36d86dd147e 0x84c33282cf111a 0x2294028806d1186 0xe4446088c9119e)) (q (w 0x44eb80090002 0x109443888d280a3 0x1224324888c80db 0x3d8c4bd82cf032e) (w 0x187c235816f125e 0x338407c83e300da 0x1a44212881f15a6 0x144000800902c6))) (q (q (w 0x338403689fe80e3 0x4004816300e2 0x266eb800180a2 0x22c2028c1631e6d) (w 0x5e43e287f308ea 0x1442fc85fd0092 0x14646b8869280db 0x58c036800880e3)) (q (w 0x230a004c001030a 0x312469c80870046 0x1b8c23b8049053e 0x233c46489d70bfa) (w 0x600081790012 0xb8a004c7650af5 0x207456b8f45048e 0x1b62a088108047)))) (q (q (q (w 0x2932046c96d0139 0x13cc04640cf82c6 0x1f8a046c4250336 0x18fc10140d3831e) (w 0x39648087eb1206 0xbf20a7c2650699 0x1c4c047416f8c7e 0x1fac27c831d1dce)) (q (w 0x574228408f81ae 0xee40d983950ac2 0x23c3f582cd01f2 0x57602c890111ea) (w 0x78421784b504dd 0xf6475183f70b2a 0x123c20886490e86 0xaec06b815d021a))) (q (q (w 0x23e69a808e830b 0x228a0c6cff306d1 0x6c644a88931806 0x5e4466840d07bd) (w 0x14ec08041dd801e 0xf1c14d8eb48407 0x11d4418421182f2 0x8e40e0422f8e62)) (q (w 0x3e94022820105be 0x5ac7738b07069a 0x11c438986bd147e 0x2fa43a9874d0b2a) (w 0x35c27584150ad6 0xdc15d800f0162 0x60c3f14045821a 0x108c1dc41c18f82))))) (q (q (q (q (w 0x1c6c0a7816a8403 0x53e388870d0d76 0x14b479e810d0415 0x1cf42c684eb055a) (w 0x5e40b184731396 0xdc00780b101ae 0xab439e416b80b2 0x7060bc81c1046f)) (q (w 0x3bca11ccf7d08b9 0xe9c19d833904a2 0x25a108c1630422 0x159211eca93030e) (w 0x8fe07c810d103e 0x2bc4536854f0a21 0x261c1678ce10b5e 0x88c1a6871f0d76))) (q (q (w 0x218c15d85d50bba 0x35c0464241884a 0x19747f78213059e 0x16467b828f0482) (w 0x3fbc1668a648483 0x1fcc02c8cf70cbe 0x33dc32f8fef059a 0xf4437f424780b2)) (q (w 0x3a8c38d8595085e 0x13b4278874307b2 0x261c208848f0db6 0xaec12382cf01ae) (w 0x159402c8cf704b2 0x90611f90010482 0xffc06b823b130d 0x90432e8213059e)))) (q (q (q (w 0x16411f900119ee 0x38f422e423b927e 0x2fb43b183e313ce 0x8ea11fc5330aee) (w 0xfc211dd001047a 0x26e4569813310e2 0x90623b822c847b 0x31bc212826b07c1)) (q (w 0x35c1678e4d048f 0x179a128c0f900b2 0x21cc3348527097e 0x1646378247084a) (w 0x3e411d825b853a 0xe540e3425d90c6 0x1dbc35e830884cb 0x13d4384845f0afa))) (q (q (w 0x197c51b82cf1fb2 0x1fac13280e50e56 0xaec147829d0772 0x974086886304a2) (w 0x2d9c00a40e58476 0x23dc4808a350fd6 0xb3c40f896b10a6 0x394061865d0426)) (q (w 0x7ea00ac0f9021a 0x2bc424c814914f6 0x9cc4318059048e 0x39614e83c7146e) (w 0x29ac55583411c99 0x134a128c0c900b2 0x15ec32f82510bca 0x28dc072822d08be)))))) (q (q (q (q (q (w 0x1c744ed8d75061e 0x9cc11181e3069a 0x35c4e882cf04e2 0x16415d874104da) (w 0x39600a823b053a 0x946109816311dd 0x38ac112c45f0449 0x25043b18251059e)) (q (w 0x39410982cf130e 0x94611d829d002a 0xd7c13882230e45 0xb3c06b8251038e) (w 0xa7400a80e50426 0x207c5bd40158476 0x39600a805901f2 0x14b476683710e95))) (q (q (w 0x144411188011146 0x2bc46b38123138a 0x197c02c8247084a 0x91e2688aea8247) (w 0x9464e48a391b79 0x228c2998ecd017e 0x2fe02c82471142 0x1641528e4b1bc9)) (q (w 0x48c44980bf053a 0x218c07280150476 0xedc33440bf80b2 0xd7c391412380b2) (w 0x359c3958223146e 0x48c06781b10cd2 0xa7443180bf059e 0x16400a828f0476)))) (q (q (q (w 0x8945c640bf81ca 0x19741098a23019e 0xa7400a80e5017e 0x25aa00ac23b00b2) (w 0x2fe02485fd077e 0x32477f40e590c6 0x3772091c0150092 0x53c36d83030e36)) (q (w 0xaec072812302ca 0x3662072c0150092 0x3941094123928e 0x23432e892a829f) (w 0x24b41ca8eda844b 0x14b429a85331022 0x23ec32e892b08f6 0x17f40a782cf044a))) (q (q (w 0x12411d80e50186 0x540248d0b002a 0x218c12d401580b2 0x218c07c83fd017e) (w 0x1d0205fc23b002a 0x16444a829d1a96 0x189405f823b002a 0xff205fc0151212)) (q (w 0x39600a80f9103e 0x38ec3f6817f1775 0x261c36e89db121e 0x84c1678059112a) (w 0x39400a89090cba 0x90475a4015817e 0x44c02c8163053a 0x5411d8163017f))))) (q (q (q (q (w 0x3962f287d2802b 0x54089c0591cc9 0x5fe00a8e24829f 0x5402c80c31115) (w 0x23406988aa8187 0x84c45c82cf0142 0x1640b180c30cba 0x22b45a98015115a)) (q (w 0x1cac45c40a1802a 0x1a341af863f146e 0x22ec28980c38d26 0x17544e28adb0bbe) (w 0x16a2069c29d084a 0x5413289c50836 0x8960bf80a110c6 0x117c30d85df0185))) (q (q (w 0x89445d85330af6 0x289c3b180d31156 0x22b436d8941147e 0x5fc14e80a110c6) (w 0x22cc2fe80490892 0x197c45c40c3802a 0x1dbc3898301063a 0x21f429982cf0af6)) (q (w 0x270413288bb0fc6 0x207c22f81e31156 0x59407c822d04e6 0x12414e814f0186) (w 0x16444588b30bfa 0x5fc0508015115a 0x54456816301ce 0x30aa050c631002b)))) (q (q (q (w 0x10942ea81351366 0x15a426e86688187 0x58c02c84250186 0x33da061c863002a) (w 0x3fba050c0590142 0xb0c1dc40e784a6 0x197c0734135802a 0xaec00a8075026a)) (q (w 0x25a03ace250186 0x6140ae810d01ce 0x25e15d80150ae6 0x12c25a83f70dfd) (w 0x19241a68677085e 0x1c6c3c583d91d46 0x159436d8411091e 0xb3c04b820102ca))) (q (q (w 0x389400a82bb00ea 0x33dc05080c304b2 0x8f2025c93f00b2 0x12c10981631f36) (w 0x7a43f94075802a 0x1bcc39f40978bf2 0x100c10481ed037e 0x1cc07b8675003e)) (q (w 0x1fc4805821b063a 0x1b2c4ed8a0f012e 0x3fbc4c786dd12ae 0x33c67b82cf0aca) (w 0x964109865d00ea 0x24fc0258e2500b2 0x12e2e6863a803f 0x1d600f8f790029))))))) (q (q (q (q (q (q (w 0x197c2ef8d7b1171 0x54c45d8e03097a 0x14b44e086db144e 0x5423982b10586) (w 0x154c7db40a18226 0x6cc2118d351172 0x16444580150772 0x1f7458d40c39156)) (q (w 0x1b7445c852d141e 0x30c0b284650e02 0x1f8c05082cf091e 0x7c00a8059187e) (w 0x1d4455811310c6 0x3b3403382708143 0x228c14e824706e2 0x14b42fe81530092))) (q (q (w 0xb0c158889b1002 0x58c2298631026a 0x7c050805900ea 0x23c1674067802a) (w 0x80409a89010366 0x16408683b916f6 0x28dc024408f802a 0xc0c1af830f04c6)) (q (w 0xaec58380c7069a 0x200461088a28187 0x16416182b102a6 0x2c6c296905c818f) (w 0x224c0638463059e 0x28fc51389db0186 0x59436d86dd0e36 0x23c02c801500ce)))) (q (q (q (w 0x30fc00f80750142 0x1892033c01f10c6 0x1640d984230172 0x36dc34d408f88e6) (w 0x84c32e8ee51172 0x255c2fe8049053a 0x1f8c04789c10dba 0x164459888b0226)) (q (w 0x14b463f40a1802a 0x163447d80b988b2 0x18c423981b3011e 0x5423987fe8187) (w 0x161c81e8e90818f 0x11cc58d858d0982 0x17f447d88110172 0x18c406180c70092))) (q (q (w 0x11cc03384690142 0x19e00f8075002a 0x19c44d80c70c49 0x19a200fc01f00b2) (w 0x3c0bc80590f9a 0x14b41af81a080cf 0x19a42c582230572 0xa3c08680450bee)) (q (w 0x19c49f856504b2 0x774712886302f2 0x7c02c800f0162 0x5ac0e04045802a) (w 0x11400f801503ba 0x2d640758f98808b 0x5e40ab8c45071a 0x60c0dd4067801e))))) (q (q (q (q (w 0x1bda03ac17902b2 0x54117807500ce 0x8bc32e817d02f2 0x1140b1893f051e) (w 0x11600a801f02f2 0x114033c4730d55 0x5600f8179002a 0xf245a7820f0015)) (q (w 0x96414d82730522 0x11610d87ea803f 0x1d6212806f079d 0x2860948a2d02e1) (w 0x2840ba8d2f15a5 0x110404840a180b2 0x29c40d7802105de 0xa45e1839504ca))) (q (q (w 0x355c09c8e0b0b8e 0xa3c33f81750bc2 0x197402c8173132a 0x24609188fa8043) (w 0x2e64ca867f1aad 0x38b412688811f2d 0x30e01080230c5a 0x3baa063c0151dd5)) (q (w 0x33e05080150a3a 0xe8c39b811f0cd1 0x2d3c1e28adb0e56 0xefc147829d078e) (w 0x1a4400a805910c6 0x8f2073c0c7084a 0x31c07384690426 0x1882067c0a1019e)))) (q (q (q (w 0xa741e38b4f056e 0x218c1db892901cf 0x3bc073843481d7 0x1f6a073c015018e) (w 0x1cac1af88390d6e 0xa741e383c5061e 0x20cc2fe8049051e 0x3de00a8eeb1076)) (q (w 0x87424585df16fd 0xb3c41c8db506be 0x19741e38b4f078a 0x10d4147829d0426) (w 0x20ec5878eeb01ee 0x5441680cf01ce 0x2622f800881cf 0x220c1ca82b90cd1))) (q (q (w 0x2e40ba81391982 0x24fc4748173132a 0x8207bc05910c6 0x33c07b893f003e) (w 0x3ac061402181ce 0x33c01080ef01ca 0x76c746402181ce 0x29bc22086390ace)) (q (w 0x4e455980291c16 0x7c33f80b902ea 0x16449f8173132a 0xa7470581748187) (w 0x1ce2075c0590172 0x652089cd93198a 0x15ec654843d048a 0x27443d381470af2)))))) (q (q (q (q (q (w 0x1c7c38c848d0daa 0x40dc7e587950202 0x23ec29988b31022 0x44e66081128203) (w 0x44c167888f0039 0x22cc42d82bb0202 0x44e47d89090a66 0x47e6c9898b0e71)) (q (w 0x3f2c1a5822300e1 0x48e47d88b3206e 0x5cc22f80f9047d 0x47c0ba8ab30182) (w 0x1af44f38a270246 0x37843b787630eca 0x1974545892b09e6 0x242447d85330226))) (q (q (w 0x3ac02485fd125a 0x39c06780c30c02 0x16467b40218042 0x39e0758624819f) (w 0x226c06780151042 0x5b2010c02100b2 0x9241e240cf89f6 0x44e14e8aa7169e)) (q (w 0x121a08fc4990cd1 0xf6c09ac4591372 0x4d20a3c4250cbe 0x51c08f4135884a) (w 0x218c1e6414780b2 0x8406381a9028e 0x88c4b8830a828f 0x330468b89471f96)))) (q (q (q (w 0xc7417a414f80b2 0x1f620acc9010fd6 0x5642478c2d1f5e 0x1d8c3898a1513ce) (w 0xb3c71f830b0ede 0x12471282bb029e 0x6940d485fb0bf2 0x3304053414f8042)) (q (w 0x7e44a68663059e 0x69402c814f116a 0x25d43b440a78042 0x3fc4182414f8fe2) (w 0xb3c247814f0bf2 0x6a4053865f0aca 0x1faa053c021034a 0x3fd427a8fc5114e))) (q (q (w 0x51c053414f9ba6 0x18aa053d001018e 0x31cc6ef414783c2 0x1edc3ec8811102e) (w 0x5766188c4c82b3 0x57422e84390ac9 0x2e0c50a89e707c6 0x1fc44fa80cd0ec6)) (q (w 0x38fc2fc815912ea 0x16d4389821a82b3 0x1fcc2be88bd0ede 0x338409c817682c7) (w 0x1d140b1845f1566 0x56404f89270b72 0x3fbc71282cf1c7e 0x694109865d1d4a))))) (q (q (q (q (w 0x5402c8eeb0352 0x29e80080a70042 0x1a5c29a803f0011 0xa743fd833506be) (w 0x1ee40248265038e 0x147407285fd1056 0x5441180a71066 0x259c6b08b0e8013)) (q (w 0x2a7440a831d04a2 0x3963ed883b1072 0x114c41584f5044d 0x117c32f8829059e) (w 0x28dc1c681490bd2 0x843ed80e50e56 0x29c14e800900b2 0x20cc2fe8049051e))) (q (q (w 0x90401081b9002a 0x17f40538049053a 0x2602c80151066 0x114c11e818f1055) (w 0x13cc00a80590fb6 0x11a432e8839059e 0x5405380090426 0xa741c785f08013)) (q (w 0x24aa072c023038e 0x1242fe87f117ce 0x1d9c2db895702a2 0xeec1c785791bca) (w 0x2b947168e3f0a5a 0x394431862d0b26 0x8405380ef076e 0xd1c22f8bee8273)))) (q (q (q (w 0xa741388223045a 0x17f42a083710092 0x251c7e38dd90576 0x69405380591f72) (w 0x15040b741598042 0x58e45d88031172 0x359c57881290391 0x35d20b5c69107c2)) (q (w 0x24e418e86750b5a 0x1dbc38987f9125a 0xba20b6c76712ae 0x9c413681c901f2) (w 0x17f4024829d0cfe 0x1644e8816d0202 0x33040b182bb0c02 0x15e20b1c86302d6))) (q (q (w 0x218c0b581631ba6 0x29c02c81590cd2 0x8400481a50272 0x16ac50a8c4c82b3) (w 0xc7460c87870ec6 0x1f8c40188b91166 0x3cc11641639176 0x17f40248a471aaa)) (q (w 0x1fe44968939019a 0x3ce0d2860100b2 0xdc42fe80f90101 0x1ed43ec87f10ae2) (w 0x1af436b815d084a 0x289c3b18a150ede 0xfa040c5790eca 0x1f643f583710206)))))))) (q (q (q (q (q (w 0xe6411f41038f6a 0x40c066821b1202 0x355411681e308be 0x48c2fe8049053a) (w 0x1af44f38a270102 0x1dbc3b187650e26 0x6a430080590af2 0x3cc23481a502c6)) (q (w 0x56410982cf1c7e 0x8405380090272 0x25ec24e861e8103 0x2042968a6b19c2) (w 0x8400481a5014e 0x1faa040c1590272 0x3fca079c7d91842 0xac6aa41038cbe))) (q (q (w 0x10941df845d1b0e 0x197c167814f02b3 0x69405381030576 0x20409c80210012) (w 0x197c040410390c6 0x289c14780d2829f 0x17f41a787650092 0x200c45980cd1b36)) (q (w 0x34e43188bb0fc6 0x5763fc84b91205 0x3cc0668bb31899 0x28544f3815d0202) (w 0x1d8c388871f0f5e 0x5646e98579095e 0x53c16780d30576 0x69405386010206)))) (q (q (q (w 0x218c09c80210012 0x1892004c0810cba 0xeec1c78de502a2 0x394431862d1c5a) (w 0x562040c90901de 0x218c74a88f502d6 0x34e488880d115a 0x1c442d58beb00e5)) (q (w 0x84c167821b19be 0x1246aa81e301a6 0x24243f6890f0bfa 0x2c9c01588e681a7) (w 0x35543958a7b03f6 0x17f4024829d051e 0x204484805901a6 0x20600a882d034a))) (q (q (w 0x18fc6ba824f0ce1 0x2404040d38576 0x5ca004c021014e 0x282010c0b9173e) (w 0x20600480c7035a 0x184099838d05f5 0x29240ba8e0b0b8e 0xa3c33f89bb0042)) (q (w 0x6b402c801f0172 0x29e0d6822e80c3 0x240638061127d 0x3dfc34b40818102) (w 0x39600a883308e6 0x326c26084791bdd 0x179407281ad0f06 0x3ce004808101cb))))) (q (q (q (w 0x16345d4808f0add 0x2c7a047c4731822 0xfc7728c0f0f32 0x84c2fe829d059e) (w 0x3a5429d8371086a 0x1f6c3fd8335063a 0x20ac04781b31d12 0x20400485731ef2)) (q (w 0x20e441d88331046 0x19a079c01501e6 0x4fc0894101835a 0x40e31281ad053a) (w 0x204004810101e5 0xdb4702866c81e7 0x33a2089c3070e8e 0x17f4024829d067a))) (q (q (w 0x44c0d9883308e6 0x10ca089c015076e 0x6b409cc4730a16 0x20407981138226) (w 0x7bc02440818012 0x4fe118804881e7 0x1220a7c1f50091 0x9640fb41519106)) (w 0x58e558804882b3 0xb7cb010091 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(3,117660295028871),(4,1008912431885770784),(5,98967791960232),(6,9150566945894354174049),(7,1761313),(9,164713282907300581937537245383196120678425),(10,12953534495),(11,436943330585774325228765961568513371095055),(12,124824800856404757194203143),(13,14362787926),(14,2332729673507802052770283804442656),(15,106114617442449),(16,65893320177544060162269340),(17,1139543212044009646),(22,123707340480647),(24,284745856294081232413839851546),(25,100067303481398),(26,326701979066793750471126912718056376582150),(27,12214255649),(28,132503030603822),(30,100614307520609),(31,69287875487295499042946359508211023889),(32,79171683098657),(33,9335169526510873026674),(34,93699794345534937178234918),(35,10552523946312704720927),(36,1425454),(37,9003078576544293470322),(38,132502560841774),(39,4868318102952823195203302232162335),(40,56079455363103),(42,118208171581585),(43,1117024661265236065),(44,1581239),(45,940929337986776363627123548186),(46,8043645193032022056987),(47,896319141929279626),(48,8302016724003420758175),(49,6509830169),(51,16175079584),(53,14942074387581001416719),(54,702630268192432221),(55,14161281183),(56,940939008212741659945257631770),(57,12618117929805699014681),(58,139102919065759),(60,1116995523670524024),(61,20771641865699894035115444214281109538),(63,864776900026048537),(64,106115354779680),(65,8744693536428313944200),(68,12550742062),(70,66193153172863779785138198),(71,76171218979794941889478759),(72,871584749322847019004783763488),(73,58654213782778251633642296189116481565),(74,1017924578943811722),(75,103374595639306932294705207),(76,1139547061341659250),(77,8194885791725961331990504667365408),(78,5801311425435917693062990772035606),(79,131952066846832),(80,120409476563103),(81,123158188490785),(82,93696215596118192817561625),(83,123708011438225),(84,463015871227637802397853810719),(85,118210050777247),(86,65892286903110273748820000),(88,14362001441),(89,136905372827849),(90,9187564030580252598417),(91,72542633564357351910645819),(92,819751350187581574),(93,963874235381686358),(94,86445095576572960602062879),(95,8892339555958010421279),(97,623994323614131772155642511519),(98,626472622171337394139119419506),(99,131954348867742),(101,123709756252294),(103,517287686287241817771684325736924247171104),(105,62481221061005004897964556338986418231),(109,1080987615492989040),(112,11408883751),(113,2332717292898298866860227270467606),(114,9335169526510873223354),(115,1085473623807090791),(116,9799024774),(117,1085473624813731999),(118,103367400738063147178860569),(119,139104395567159),(120,12765583798203610259485),(121,100616656707630),(122,7140022271591361857055239875256352),(123,626470203471229009980206342259),(125,1139547061341520071),(127,15168282794),(128,132506252222623),(129,1085491218207727719),(135,14942272559708702466054),(137,1121528813467476154),(139,770202957992124550),(143,1139547059864911987),(145,7708172398803540702170014248910940),(150,8080511661237051899962),(153,14228750536),(154,1080987070569742480),(156,136905372737696),(157,102816283836462),(158,40047557459937898337490874703765004320),(159,11476754478),(160,53172669644304109768924427813529059358),(161,6899906538516784431238),(162,1139534415481225374),(163,13652184952041921724466),(167,100616522227758),(168,100066967871534),(169,16980386013),(170,299610809352780439751368302624),(171,123709554950301),(172,532377389982159912621713711151),(173,4888575735318684794046332956573725),(174,846827157241174755388594774071),(175,559612373299330689999435989106),(177,15906218030),(181,1135031365609906335),(182,874061839212257765858344394807),(183,12684992558),(189,1008911880251293729),(192,3579078221848289452046),(196,86871082803233),(197,12986944724889504055321),(198,343041848662283136967695006181274136346646),(200,12618469229269472436249),(201,864779100056191022),(203,963870935370252352),(205,12987494182736882229280),(206,9664471073),(207,8855301933377975492641),(208,284754017687187867269845041178),(216,343041848662203887345714254860955479695382),(218,623989487689375270816709279792),(225,203417369329699),(226,123154966519841),(228,94018043199622),(229,98416089710726),(230,1085491219684401312),(231,14905419600110310195234),(232,95117554827398),(233,99515601338502),(234,139102583791803),(236,129757540212782),(239,36574175444400187866800160),(248,1139516821147607199),(249,5756041752418271895585),(255,9150593986731289845789),(257,4612095891077415190557),(258,337597330710349140059577042347265154826272),(259,23021416385294900060731287759221440807959687061530),(261,34760011924706101771321366),(262,1121528812326428718),(264,75263897281646625569366040),(265,1761394),(266,460569009612024922586586726546),(267,1282433060372415482014186588631965640765464602),(268,1085497817961980074),(269,11437526309087280939033),(276,12550619182),(277,139104932602043),(278,1085481871620833455),(282,2398324453952576544793),(283,1085491218207735953),(284,111062889652394),(288,1085467577567010961),(289,132506990272657),(293,139103322218696),(294,626471413245774496235523522732),(297,36572035410388216220696601),(299,1080925487582617655),(314,1022591367418737079345844994074),(316,2271889873847502041422045460684834),(320,2535548817784198423378719775211526),(324,10551929453568162258958),(327,12953444525),(328,11745468561),(329,1794075),(330,596758430023418982762189094944),(331,123707273224246),(337,8265123215508995792923),(339,309514329630174497402702463008),(343,1704007),(344,1085491220020125900),(348,1121502422705201312),(350,57124143319259579859337242),(352,11289920815357093109778),(353,123709488111773),(354,123705729720470),(356,102816485367922),(357,12885426223),(359,14362820694),(360,164715609056293214608402239853931062886425),(361,837769598330101906),(362,819754100241612915),(366,299616248522722925113529073690),(368,4612122915974116999197),(369,139104395690160),(370,11806681854848652394528),(371,2535600816706162257166770865717280),(372,118208171557011),(377,14020088509750865256508),(406,8265105218154795892800),(408,9150666047630171045977),(409,11806758416042317692960),(410,981871590654828571),(411,1121502422705283248),(415,72844643635781692839125050),(420,94905288935630121780789279),(425,623987672086631186031477907488),(436,41875225666774144392830268248814780438),(443,1139543210299138205),(444,1414224295265525810),(446,9335174021314072215740),(451,247613398103517339262421909510),(452,102814471741486),(457,22655962923350324178143079068568855862134719332384),(459,1139543209023873138),(464,132503030833198),(470,1139540460647653546),(475,139104932995265),(476,981886983817388059),(478,1139547061341593814),(479,124259512303790),(486,138554573078747),(489,1751918947952836614),(494,111610229211183),(496,138553163702426),(498,124258371461166),(500,8892344074953620176926),(501,2535600816705977789725482202652727),(502,100617126207534),(510,8265123232001669980187),(514,986393883255758912),(515,299613227610234533879222730786),(518,14698619084),(524,70125667467947570286100647),(526,134702725243055),(529,136904298733725),(531,5030592215417389582425756688384032),(533,614085963796068061510030000160),(537,1121520016233693344),(546,74962256262168767948841007),(549,9298127374490807648380),(550,940900322070005173692329197628),(551,136355616891085),(553,117659959279639),(555,6510963002542203947807878729392159),(562,299616249482075199291347124249),(564,1974477),(568,3547423),(577,100615985487918),(586,1121520017105748125),(589,284755528844462396549617623062),(591,1085487921149223026),(593,1121520016233332893),(594,15101231313),(595,6369300612286909530330409959120922),(596,8154433776309922652310),(597,136904298930380),(600,309521584070432314625576140826),(608,139104395927756),(610,1085495068377948360),(615,34712057819312087065533747433459632737751801389090),(623,6510092321),(624,102816552444038),(626,1085491220020101280),(627,71635385522569407101362208),(635,7674255410613614952474),(644,16711950553),(645,16712081613),(646,1139516821147631786),(647,123149664657432),(649,542278794823679445675146977338),(651,139103321694353),(654,16980517083),(655,74962256122560483270328464),(656,15975668589031089176608),(657,1013418780695707681),(660,94909015754472937713262642),(661,8080637785666051260531),(674,11409866798),(675,11806461178467179749408),(676,14315123814493904920648),(681,37783396492986990186651673),(682,9150670557824788332590),(683,9298276029016866521177),(684,1135012671697158205),(687,1013430875323613217),(690,16107913306),(693,12618090910408166268950),(694,120410952908914),(696,76170591763467142023053466),(703,2535600816706162261665970299076633),(704,6899902026121064046707),(705,136904298930385),(712,1139543212044017839),(713,1859799),(719,98968060395688),(720,1139531116342493384),(721,7121253958802984001682),(723,5132063720829403776771577918996512),(732,1080963973643952151),(735,13282160193960348811304),(740,131957033337013),(743,66196584740194986375766131),(752,869296994677686418),(753,139104395993271),(755,1121528812595151024),(757,29319808766378283138105373),(759,15101231239),(761,123709890978001),(762,139104932995276),(767,648574425796845615),(771,37783101264017565484982304),(776,1013409975407730711),(780,626470504152995246118808248352),(783,16174973137),(788,1121528813467541680),(790,16443531378),(792,123698749366295),(794,9150593972439249518625),(795,15235178610),(796,106114953126063),(797,1099002567986659442),(801,65893357062023359596052636),(803,76170628652445639615152273),(804,26297162157928485549760538),(805,139104664330354),(813,616564265563687257995042103411),(814,2039922),(818,1499250),(820,136353804632179),(827,1666451723256750181),(829,98967590625448),(831,12215246987),(834,1085482419967213724),(837,8302030249094074728481),(840,1794187),(842,9335174032310597853400),(844,12618117929806504124441),(852,14362951814),(853,15101198496),(860,3481903),(861,3514655),(862,3547451),(863,37782916774058281973399612),(864,3481873),(865,1085473625149415595),(872,132505580740743),(873,15053047625036465766440),(880,9150593972441799458873),(882,213860112490506),(883,1085491220019667089),(885,299616551934913580619228512281),(887,1117010367546597430),(890,3219763),(892,1139540458902626459),(894,123709890822301),(895,3689727158897085054986),(896,27808651527870649867649046),(898,3318087),(903,16926990841650492131688462),(905,3547447),(906,284752808613717738307371589657),(907,3350841),(908,3383611),(909,3416379),(912,1711498158918041660),(919,3547457),(921,36573585072016539659739153),(924,80273610948710),(926,132506252083360),(932,7084401006901038776476),(935,1139534415279677585),(938,3763428555252453072910),(939,2842911),(941,3514715),(944,1116972981198831736),(957,37783174906860529969782809),(959,284745856257174233466464870422),(960,5821678020403071053908916688052250),(961,1139543211977146528),(963,309521583664748076135027572765),(965,3416435),(966,3449203),(969,12987052816778589241376),(973,37783211994004011390222378),(974,98967926169768),(977,11806208973589243494429),(980,16175079626),(985,2040035),(989,1950094376806252576),(990,869298094323687600),(994,105563720646689),(998,139104932864160),(1007,16926990787607296603242510),(1015,9298172442923278499985),(1022,1085466478256726191),(1028,12550799406),(1031,1020135437826175645975857856537),(1039,1794202),(1043,6490995069910590485377454237941792),(1051,160949132097927575430135726094),(1057,123709823844564),(1062,1950089428668399638),(1063,1020135437826175646525613670425),(1068,1008886590141939808),(1070,29319808829440772280672285),(1073,1859699),(1074,123617277192009961460531234),(1076,1715922041670549530),(1078,1013424278790725789),(1079,138551418642607),(1081,14698561690),(1082,106115422871711),(1083,1139540463198052466),(1084,467997858884264306003884032134),(1085,75263897281646633958195230),(1087,64475265903537215234865257122017591328),(1095,123159664443481),(1096,1085473625619013777),(1100,67706745768919601726627870),(1115,96723400707105666021908512),(1119,1134992874849968189),(1134,9335169523761758806131),(1140,15168037003),(1151,9335169523759611019379),(1158,6936818044912748806259),(1165,824254950284402785),(1168,1017933926671949939),(1172,76473708761177622731669619),(1175,990912328974811250),(1178,851280397144834163),(1184,3383583),(1187,136354475065433),(1190,1117024664016519257),(1193,6899902032168378056819),(1194,19647110820264355939139598),(1195,3449209),(1197,139104395853993),(1200,284755528881373903497283764246),(1201,309521583664748077784295014425),(1202,123158188507169),(1204,10671538209),(1205,981886980193509403),(1209,240187873635531824351873859613),(1211,36574286084320138245832736),(1212,123159664599129),(1214,9150449852302700060736),(1217,66527299117113),(1218,777502511240898437642916806682),(1219,10551929453568162258970),(1223,86441553801713007995387935),(1225,8855301932278463569979),(1226,10738720915),(1227,79172421034033),(1231,12987471686730588627024),(1232,15101116561),(1233,123705729663121),(1236,3549661868815204458824508392079386),(1237,11437526296992653131814),(1242,869297544567799922),(1244,1794249),(1245,15101173920),(1248,86446239720617418101612566),(1250,139104396001482),(1251,58034269161203918065491990),(1253,132506252411040),(1255,14430060679),(1256,3514721),(1257,2892097),(1258,309514329630138468605683433504),(1259,16107700288),(1260,2398324453952106733582),(1261,3449143),(1263,626472622171486023923079970931),(1265,15839125643),(1266,707150362641645626),(1267,3383643),(1268,29319845736440270149992480),(1270,2580767),(1271,4543646026293627706599692049244219),(1274,106394622720071898432667680),(1280,3383607),(1283,19647073926779507122053142),(1284,1103484175300837491),(1287,3449175),(1289,26599578080260235488083990),(1290,3383639),(1295,16712040618),(1299,3416445),(1300,13557383283),(1301,309521584070553915114050027549),(1302,14698078355),(1303,1139516821147631770),(1304,12550758446),(1305,1135039062660833455),(1311,3416411),(1319,981847947531182163),(1320,123151812403233),(1321,1134992872366907451),(1322,837755299443515453),(1325,132506990280849),(1326,1117025214578163880),(1328,37783211994006760236449824),(1331,824246153520504977),(1332,1135039062660849834),(1333,1135030266030686301),(1337,11806208971939372072977),(1339,3383667),(1342,11585253399457786454071),(1343,37783211921949166198521888),(1346,16443465941),(1347,1622097),(1348,131949046661206),(1349,7651246166),(1350,102816753819802),(1357,13872496542762679066649),(1358,9298275992726473170974),(1361,1117015859333111863),(1362,8053899350),(1369,13959880839),(1371,9150553421901131235448),(1374,824254949747777674),(1375,136343804387383),(1377,85771571175457),(1381,14020088512500852293692),(1384,15167873163),(1385,1794246),(1387,139104396001450),(1389,111062486999175),(1390,1080987070233444441),(1392,981890277923299383),(1393,34758831188952601950732314),(1394,139104597450972),(1395,76169411027718040785748122),(1396,9150449851754554531870),(1399,1008859097451667511),(1401,4612172457219889520669),(1403,986406529451647123),(1404,11437733493362508881970),(1405,309519768837001462063827255318),(1409,11745444009),(1411,11585073225236054728730),(1415,9298167939323516395550),(1416,8265006121920630620221),(1418,11745468582),(1421,132506252443864),(1425,136352328237113),(1428,284753715308100463677694885914),(1434,1080969475833340048),(1446,132506252296390),(1447,106115020226720),(1455,139104060383445),(1456,11812519982),(1458,14698545350),(1459,4464575984432851640345),(1460,96718677800160054364004384),(1470,711654509541597217),(1471,1085497268139204777),(1474,596758433233301074223644999712),(1481,138554572660875),(1482,12765709902292852490266),(1487,981886983818403975),(1489,16980394189),(1496,16107405340),(1504,1139543211977171160),(1506,123152148144215),(1509,118208238706823),(1511,132504104689839),(1513,139103321940141),(1516,37782916774043986778521632),(1519,1049444827861950624),(1524,34760233285634986286137366),(1525,3514711),(1530,15975443353523779272733),(1537,2535585955985303265378411156332566),(1539,36573843362462369485094944),(1540,9335115471766177423515),(1542,131951194357894),(1543,1116979574979878942),(1544,123709354016928),(1545,869297544366366874),(1549,111611974123661),(1555,1139544860908806301),(1556,102815948292142),(1558,12618009843415447429145),(1559,1013410532143898771),(1561,819708464468779062),(1567,16175087821),(1573,15033172015),(1574,12618009843414642122777),(1575,12765709898993713274909),(1576,139104395952309),(1582,1558357077675171922),(1583,76473450412175103421169808),(1585,309514329630174497402702397472),(1586,1085473625686147217),(1587,123705729695889),(1588,132506990485703),(1596,4464548965583463874585),(1597,1139516821147566234),(1606,136905372278929),(1613,1139543211977023648),(1615,11812552750),(1619,1139544862318362829),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,139102986395821),(1630,7084346957107501006992),(1635,1139547061341249709),(1636,132506319282349),(1645,37781330205425513064038426),(1648,1794256),(1654,102816485294234),(1659,16107618358),(1661,626459019985033346628990541982),(1662,1414215499172503594),(1663,123709890805921),(1664,12482723887),(1665,132504104607790),(1668,123705729720474),(1669,12214255663),(1675,100067303571590),(1679,123707608785053),(1680,1008911880251736097),(1682,284754017687187866718277197846),(1686,299615645461891771489036132384),(1690,139104395993248),(1691,103366643761299),(1692,1085491219214500000),(1697,14430109831),(1701,1008859096780365847),(1707,96217066455174),(1712,1794129),(1715,15168397482),(1717,9335061411529963667552),(1722,11437499272096421175334),(1730,16174882951),(1731,132505514098822),(1732,7932964730244871307328),(1733,73753367191880368671907904),(1734,2535585955985303143781221217329166),(1735,128107467563142),(1736,119311374540934),(1738,1540347076943732806),(1739,1008911880251637793),(1740,12987070831177367224352),(1742,9298140884736309698590),(1743,529893348768565748528165683214),(1744,623989789920938291659305222299),(1745,711622073411887134),(1758,36574286124867380446691360),(1759,986399381686542483),(1762,101716571013289),(1766,139103389049005),(1767,139103388950701),(1770,8264857502583775559738),(1776,12987052816778924843040),(1777,1139534414742806685),(1780,118208171556999),(1781,1134975279509528599),(1783,1117025214578426056),(1787,1121502422638174368),(1788,869297544567840928),(1793,1135028616763613340),(1794,9298172442926029996188),(1795,1139540462124204220),(1797,96768768532615),(1798,8892141388779454971934),(1804,11408908334),(1805,8892141388778314014750),(1807,36574286124867380379582496),(1810,16107651130),(1814,139104597450940),(1817,139102986379445),(1820,7305734908138730094727),(1821,136354474958935),(1823,136354475982937),(1825,6936818045460759527558),(1826,103366643605651),(1830,981884780364947479),(1837,29319845686888028321480733),(1838,109413622153383),(1839,1859763),(1843,15101288593),(1845,114852565094406981922816029),(1851,1085491769037611185),(1855,824246703410618515),(1858,113648325319804157141418100),(1859,12765561280206010277919),(1862,869295895300268189),(1864,16912449583),(1870,6789226075725204021383),(1871,16912449649),(1874,1753227),(1875,846818694760842776950768074774),(1877,8043618171438351753274),(1879,1085491769037635761),(1880,8043492070650799120522),(1884,123158188392481),(1886,14430060714),(1888,711654509876879385),(1889,124806650757288),(1891,10671570977),(1899,13960011911),(1900,12765664862997775466522),(1902,66800641758581733673123996),(1904,36574286124867378299011097),(1905,11812593837),(1906,132506722246832),(1907,11437499272096421175318),(1908,10604126238),(1909,16107421726),(1910,8375664084311025746090),(1911,105563720744993),(1913,98967590600728),(1914,1468229559589068806),(1918,9150666030035837517881),(1919,385048),(1922,16643981359),(1924,85771571437601),(1929,56078784258071),(1930,247723820646129687),(1931,132502896582791),(1934,98967590600806),(1935,9150670551779554951328),(1936,66527299051575),(1937,1116992771199459367),(1938,132506721845393),(1940,1135009371148263485),(1945,824246153520488583),(1946,1116979573369020446),(1947,86868264230945),(1950,981871589849776161),(1955,123708011438234),(1959,4612095886679368613917),(1963,981871590655615111),(1967,10670530583),(1969,14765744275),(1970,708159737773159663218282725407),(1973,106115422740637),(1975,8264983604474263158880),(1976,113643491624268673533354039),(1977,6973711525362110013470),(1980,16175079643),(1985,131951999377438),(1986,123157584338977),(1991,1121528811319795872),(1994,1085487917525352604),(1995,1139535513248047272),(2004,1121502422235340957),(2005,15906422955),(2011,9298140900131283918875),(2012,1116994968679555130),(2015,16913399932),(2019,1135043453861503065),(2020,9298275991627162722397),(2021,981870487519322139),(2026,106114751733806),(2027,10603585566),(2032,1966127),(2035,124258371461259),(2039,16644964472),(2041,963872581348958266),(2043,100616052662407),(2044,1085468127255675049),(2045,1080949678985830433),(2047,842273747645841542),(2048,16107962464),(2052,8265105217604838694970),(2053,117655865180249),(2061,1121502421832769696),(2066,1139547061341454524),(2067,11807033199941621514272),(2068,1022419930287661190),(2080,132503030800430),(2085,132502292406318),(2090,864791189852258327),(2092,1139534415279677597),(2094,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546772 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1220becb030091 0x96404a417f9a2e 0x6166ab8048812b 0x1220c7c5a30091) (w 0x331c02441959bf2 0x6be7068048834b 0x1220dccb150091 0x38e402441bb9b8a)) (q (w 0x70631c8048837f 0x1220e3cabd0091 0x382c02441db9d3a 0x78656d804883bb) (w 0x24a20f4ceed0091 0x9641df41ed84b2 0x7d67fc804883df 0x8a0fbcb930091))) (q (q (w 0x96443c402384b2 0x50e0a1804883f3 0x1220fdc2591979 0x2f3c024400b8016) (w 0xce01980488403 0x122104cdcf0091 0x23a4024420f8b22 0x89678b8048843b)) (q (w 0x122113c4050091 0x17c024422f8ffa 0x8c612c8c5e80bf 0x12211dc41d0091) (w 0x9644ef423d93c6 0x9165198048847f 0x147a123c86f0091 0x864024424984b2)))) (q (q (q (w 0x1e603c80488433 0x122116c22d0091 0x26a4024424f9236 0x93612c824c84a3) (w 0x12205ac0b50091 0x2ac02442598cfe 0x7c60f880488157 0x12212dc87b0091)) (q (w 0x1484024425d9132 0x996270804884c7 0x122135cee30091 0x504024426d90ea) (w 0x85610a80488283 0x122016c02d0091 0x904024426f851e 0x2e605c80488483))) (q (q (w 0x12211cc2390091 0x84402442718522 0x7e00f80488423 0x122075c0eb0091) (w 0x90c02440c5818a 0x9ce13a80488487 0x122010c0210091 0x406c024406180c2)) (q (w 0x2c600780b08093 0x5e42fe801f0339 0x5441680091066 0x21c0128d8e803f) (w 0x3a34334815e804b 0x3c0bc80590bc2 0x117401085d3071a 0xa42a281c115a6))))) (q (q (q (q (w 0x2e40ba802703ba 0x5e402c899500de 0x21e7f0801f0012 0x2f7a020c0411211) (w 0x38b41268f970552 0x19a407580230c5a 0x3c0bc805901de 0x3ae043801f0012)) (q (w 0x186c12a814d0745 0xab46328b4f010a 0x21a042c17308ee 0x7c004817901ce) (w 0x240bc80850082 0x21e0758087003e 0x1240108fa90015 0x126050805904de))) (q (q (w 0x5e405080f70cb9 0x21c1db801f0012 0x240bc80a081cf 0x5e402440eb803e) (w 0x126043801f0012 0x39c0bc80850185 0x7e00f800901d6 0x2400f85fd0081)) (q (w 0x342c01940098092 0x16400a8821003f 0x16400f40098012 0x2407280c6803f) (w 0x3f8405080608083 0x1260638009035a 0x1047bc8179011d 0x2400a80811066)))) (q (q (q (w 0x40400440418092 0x12408980410092 0x40c41040418012 0x10444d8009002a) (w 0x3baa004c04900b2 0x10600480158002 0x79c1b1810f039d 0xd1c1a682d903d6)) (q (w 0x280438c81af1aea 0x22dc3fd87250c32 0x90c4158d970bd6 0x20b4417881b0a3a) (w 0x88c15d85e5104a 0x7b44e285d70836 0x20cc41c882310c6 0xbdc004800115d2))) (q (q (w 0x296a024c0410bca 0x2df46cb83971c36 0x1862f28825105a 0x2061cb81af0c31) (w 0xcd429a8365007d 0x90c3dc80810ff6 0x18445b87270bfa 0x20b4411851d1056)) (q (w 0x1242f28009104a 0x441988390082 0x177c3cd40498012 0x10942ee85d50446) (w 0x29fc1f580b080c3 0x20ec1b3882b161e 0xaec4318a9d00c2 0x2094411883b06ce)))))) (q (q (q (q (q (w 0x20e417b8ae90092 0x6a040c0090002 0x1cb44e882130336 0x208c57488391962) (w 0x2160048001104a 0x2146cb847719c1 0x2160048001105a 0x2145878c790fb5)) (q (w 0x20ec1b38839105a 0x441a88251046 0x1242fc80810012 0x2400082f71066) (w 0x2060158b608093 0x6a042c00913ad 0x37a45008a15012e 0xb741d780f90e4a))) (q (q (w 0x15f2043c31905ee 0x2d840158a87129a 0x1c943b183b304ee 0x4440f38034811f) (w 0x280413989ab1dce 0x440438363011e 0xc642fc809f181a 0xd67f090010576)) (q (w 0x96401a8427124d 0x38947f090010aca 0xd618c804905ee 0xd4047c4df2001) (w 0x3fbc17b811f010a 0x20142968c088143 0x1c7c3ad80f10a32 0xaec0bb80f9069a)))) (q (q (q (w 0x230c6c481931182 0x14742f28009114a 0x1e7419f85788187 0x274430c90411f72) (w 0x147445588b70e5a 0x31c0de8020818f 0x17941218009115a 0x2b5c11180c30a3a)) (q (w 0x3c12c89c50836 0x28443181ed0cd2 0x9ca063c2f70092 0x31c15d8ee71ebe) (w 0xc6445b87251402 0x88c33480c3001e 0x9644e2841b15ae 0x28443181ed05ee))) (q (q (w 0x1be440b40c78092 0x24040ba81770bd6 0x31c45c890f156e 0x9642f2851d0186) (w 0x2b5c11189c50836 0x28443181ed0cd2 0x6a050c2f70092 0xbdc0ef80c38426)) (q (w 0xf8c50a8d94818f 0x26e456987630b42 0x39627984250336 0x1c4c073ca15012d) (w 0x3ae7b887a10f2e 0x3ac2d582d10fe5 0x6c19880e511fa 0x400406389270426))))) (q (q (q (q (w 0xbdc04283190142 0x31e7f78085011e 0xfa075c0fb08b5 0x1d946c5880500ba) (w 0x230c46087c30f26 0xfa02ec009114a 0x23d43e5880d0546 0x14b43938155115a)) (q (w 0x2b942b1805d0a8e 0x11bc703864b06be 0x90c075845f0c3e 0x84c00d85e50a3a) (w 0x17617b80a1018e 0x3c627982950f25 0x5e412181c50325 0x31c2f2800900ba))) (q (q (w 0x88c70c405d8092 0x117c4b981ff1cb6 0x3140758901102e 0x2446788b90a3a) (w 0x233c4878a51121e 0x3bc050800900ba 0x24165405d818e 0x312a07bc05d018b)) (q (w 0xbdc109801b01e2 0xc6402e85e50142 0x3dc45b872d13a2 0x17602e8f05018e) (w 0x714050c47701d5 0x17607b80c700ba 0x21443183cd0069 0x27440cd403580ba)))) (q (q (q (w 0xa9c3968565018f 0x77c27988271266 0x6c71280850632 0x17400480350426) (w 0x21201ad00105ee 0x3fbc01a808f811e 0x1f945918ee0806b 0x3de29982f70c7e)) (q (w 0x19d42d6821b0fc9 0x1c4c4ab8b230012 0x13cc6f0876f0ece 0x14cc07b82130036) (w 0xbdc2fe82271182 0x234446188c90092 0x101a07bc00900ba 0x19042be867508c2))) (q (q (w 0x1547428fc70fae 0xd8c1b087630f2e 0x3e416e82730ab2 0xbdc004844b02ee) (w 0x22ec15d886b0632 0x1dfc7af82dc80ab 0x40618c881914a6 0x3340c580e31bc1)) (q (w 0x6c2ab87f902da 0x22ec18c82f700aa 0x31c5354055925a 0x294c3d181550e5a) (w 0x207a063c3191032 0x2d9c16840e38236 0x31c3fc80e31206 0x154109801b0aae))))))) (q (q (q (q (q (q (w 0xc6402e88bb125a 0xbdc024825901ee 0x4b473b808080ab 0x22ac40f8ce115a6) (w 0x20600488630726 0x22ac4b185ab05a1 0xb8440180e30fc6 0x204109801b2012)) (q (w 0x3dc18c80351166 0x20602a82f70092 0x34c03082f311f5 0x18643182bb0c7e) (w 0xa9c47d85ad0089 0x6c2798f710336 0x255c4e880610426 0x1cb45008a77144e))) (q (q (w 0xd9c39287270e52 0xbdc02a808116d2 0x16a022c0f70632 0x24bc40880f90a5a) (w 0x244212849f0ada 0xa9c47d40558036 0x18402a84f30336 0x289c4ab89d10bfa)) (q (w 0x1cb4500871914ee 0xd9c39287270e52 0x1147488d0116d2 0xc6401a805d05ee) (w 0x88c67e404581ee 0x156212881f0472 0x16e10d85ad180d 0x84c00d87ed12f2)))) (q (q (q (w 0x280453b895701a6 0x2da41b387250e52 0x11445689091222 0x17417b80f70632) (w 0x17f40bc8192808b 0x11402480091192 0x3b5a030c04514a2 0x5cc5b0811708ee)) (q (w 0x714051804d0072 0x24242fe88c302f2 0x124004804500c2 0x3e42534035806a) (w 0x1c9438c81770426 0x233c49c8367075e 0x6c55f8259156e 0x243c528805d1172))) (q (q (w 0xbdc0248035119e 0x38ec6cc40458012 0x1c644e880551202 0x243c1d787250e5a) (w 0x11455f893906ce 0x22e448782f714a2 0x2401a88cf00ba 0xd601a892b0bfa)) (q (w 0x2640a988dd1635 0x20cc7c180458bca 0x1f6c607805a8093 0x255c06982130036) (w 0x1c943948a0114ee 0x12441d836716d2 0x20944198823006a 0xbdc004800115d2))))) (q (q (q (q (w 0x1cf401c81888093 0x2094774883500b7 0x401a804902f2 0x441985fd0012) (w 0x11471240498012 0x3eac5af405d806a 0xb14252802902a2 0x39a030d0591bc6)) (q (w 0x21c3928a891402 0x18440989930f46 0x9642fc809f181a 0x2064eb831905ee) (w 0x1860d380610171 0x2a2c11180e10435 0x1547e582dd0696 0x151c3928a010e32))) (q (q (w 0x2043f8806114aa 0x11417b800913ae 0x176024803500ba 0x3f8437384730461) (w 0xd4004805d02a6 0x133431d405d8092 0xe741698b2902c2 0x88c20d8c1b0ba6)) (q (w 0x11744d0855b166a 0x77400d85450372 0x37c01380290bde 0x2e4037856501f2) (w 0x38c68482c5132a 0xbdc7128009034e 0x14ec01f40279fc2 0x24b43e788111f96)))) (q (q (q (w 0x6c069821280df 0x1bc2fc80971266 0x1542b280210356 0x1c6450a8a7712ae) (w 0x1c9439387291402 0xc640138f290a8e 0x247f08e2513ae 0x31a46f7406f85ee)) (q (w 0x106c4028af30bbe 0x1ea422d81a71182 0x23442398193044e 0x30a040c009114a) (w 0x3ca475580731596 0x289c35581a70fc6 0xecc3928727142a 0x338411683e304ee))) (q (q (w 0xbdc45d847308b6 0x69c03340878632 0x116c0c8801a8123 0x4043fc84730426) (w 0x3d3c3f5409785ee 0x151403982230fb2 0xbdc1098e5d0036 0x34c7e5409987c6)) (q (w 0x106c82080990962 0x1ea402a845b045a 0x280418c82f708e6 0x1c9453b8a150e32) (w 0x25c2a3872912ae 0x3ca42a38725142a 0x1bc04080870122 0x15601a804900ba)))))) (q (q (q (q (q (w 0x13ac29687211709 0x11cc0d381570b1a 0x113c206856e8103 0x11cc4e5858d1822) (w 0x23ec29d8122810f 0x289c040881119c2 0x1c94393871913ce 0x11cc18c836716d2)) (q (w 0x17f445988c9125a 0x2402e806f00aa 0x8202ac049006a 0x5e417b807500c2) (w 0x17602a8049006a 0x21dc272406f9fc2 0x8c64d88630496 0xd402e806f0bca))) (q (q (w 0x82011c05502f2 0x5e401a82f7004e 0x8e024802300aa 0xd40718e671585) (w 0x8c042804900aa 0x1260bc80668047 0x3f8401a80550046 0x8c02480548047)) (q (w 0x1567f78023806a 0x17602a80450069 0x106c480815b102d 0x19c22c8ce1034e) (w 0x24e402488cf08e6 0x20e445c803500ba 0x15401180090002 0xd60048f648047)))) (q (q (q (w 0x30b2024cfcb0061 0x1c445698beb149e 0x33438a8ee707c6 0x17e43f88bc5062e) (w 0x8c32f801b0cba 0x275c712900105ee 0x2fa42b240558012 0x1c541f185b115a6)) (q (w 0x1fcc56e85b9062e 0x275c15d8055124e 0x6c32e80091c4a 0x15617b80230cbe) (w 0xd600480351049 0x1762cd85950c4d 0x15944c7810d0f01 0x1540a981451dd6))) (q (q (w 0x1be17b801b1c4a 0x1d241cd85c90d0d 0x11b4328806f00c2 0x12ac2c4837d1086) (w 0x240a9865f1746 0x82402a802305ee 0x5e43e6406190c6 0x197402a802300c2)) (q (w 0xc202acfe10046 0x15944b585330c0e 0x244eb83670bf2 0x3bac1e6804f1d3e) (w 0x154004900113ae 0x2752030ce2510c6 0x14cc3038bd90c0a 0x1be2fc892d06ce))))) (q (q (q (q (w 0x30438c8a7d02ed 0xd9c6588afb0e4a 0x1bc499825700eb 0x40044eb83cd0aca) (w 0x1540048e2500c2 0x24b2030c08f10c6 0x13c38d85f90692 0xaec02a81650db6)) (q (w 0x3bac3188565021a 0x1844318055079a 0x122027ce25010a 0x204a024c5f9132e) (w 0x6ac02489330406 0x15942ac8021091e 0xf3432f801b004e 0x18443180550012))) (q (q (w 0x13c17b80850046 0x157a013ce250576 0x13e0bc8049892a 0x18400480491ddd) (w 0x12601381790046 0x26ec01084ab02ad 0x9c0bc8049079a 0x218c02a802305ee)) (q (w 0x160c251402180c2 0x82013c1a702ae 0x6ac3f740219fc2 0x13e0278eee8093) (w 0x8601180210cb9 0x98a02acba30be9 0x197c0114061862e 0x15ec0f0851280df)))) (q (q (q (w 0x1d8c670845f0c26 0x109402385d51282 0x8c01080551176 0x22b40c682f70036) (w 0x8c010886300aa 0x6c06b88b30bfa 0x206411806f05ee 0x1b6c07c871b1309)) (q (w 0x234441d8047103e 0xc3c6588034808f 0x1c6434386bb0e4a 0x3384294860f0e3e) (w 0xbdc00d83d7150a 0x17540118469081a 0x4ca01ac021084a 0x88c02380351372))) (q (q (w 0x218c02a80091ace 0x8c23480810576 0x8417b806f0036 0x3edc2478216806b) (w 0xaec41d892d1206 0x230c60188c0808f 0x23e3bd87ea810b 0x23c4c789ed0691)) (q (w 0x6c15d80d7010a 0x177c35f408f85ee 0x2462ee85d70836 0x15ec21684f10dfd) (w 0x1d6c4e885151b32 0xd1c0d0871f0222 0xd9c24780910446 0x20944168d9d1056)))))))) (q (q (q (q (q (q (q (w 0x154256808f105e 0xbdc00d82bb10c6 0x209406b8084811f 0x214c47b8280810b) (w 0x43408283fd0032 0xc43928b0f0212 0x2141b38cb317b2 0xfcc05982770bbe)) (q (w 0x11c04781330bce 0x218c02a8009006a 0x8423480810576 0xbdc037801b0046) (w 0xd61d0826a8033 0x17f40f783531191 0x15400480810032 0x66011802110c6))) (q (q (w 0x361c2ea861303c1 0x10940b5806f99c2 0x3fcc06683688103 0x22b417b801b0fc6) (w 0x218c02a80190102 0x216011865f0042 0x1d4c18b80cd1099 0x2344488815d0ff2)) (q (w 0x1d2047c2bb0012 0x23c00488c115c2 0xbdc32f801b010a 0x218c02a80190102) (w 0x258204bc0230042 0x2663f2905509ea 0x70c43f842d0dc9 0x1e9c28a857b00ba)))) (q (q (q (w 0x1d6c4e8878d0e4a 0x1c7c38e87190222 0x24411183470342 0x123c299809906ce) (w 0x230c577807480bb 0xaec047809700ba 0x2432f801b010a 0x15400c808105ee)) (q (w 0x66010802310c6 0x177c35e8379143d 0x106c28a86bf0eba 0x2a947528a4f012a) (w 0x23ec431866b0cbe 0x22cc00488c906ce 0x24b447d82bb0a66 0x17f40f788b31212))) (q (q (w 0x8443180550032 0x66011865d0046 0x3ae402ec0390481 0x18c28788c880eb) (w 0xbdc01080750bfa 0x1d462580190012 0x2417b80210032 0x16d43a984da8033)) (q (w 0x9dc20c8a0700c2 0x1bf43f186290b82 0x35c24787010772 0x22cc45288231156) (w 0x6c296820d0012 0x3492030c2f70cbe 0x18e41288c101ae 0x1c7c06b86bb1381))))) (q (q (q (q (w 0xcd47018b0707d2 0x2cc273862880eb 0x11c1b380750dfa 0x197c00d806100c6) (w 0x10cc0bc85f505ee 0x12ac58d852d08e6 0x8400c8f7908d2 0x5da023c0090046)) (q (w 0xfc2030cab3173e 0x116c70180610cbe 0x11cc7bc8047004e 0x11a42558b1b0bea) (w 0x197401080190046 0x2b446440478046 0x246808e910bfa 0x7bc011802100aa))) (q (q (w 0x4e2031c04710c6 0x97c571407582f2 0x3f2c3f88031062e 0x156468085fd1192) (w 0x1540f78063004e 0x1d4023800910c6 0x197401180210032 0x89c41240198046)) (q (w 0x14c09f8a288043 0x22dc4e980f08047 0xc6212852a804f 0x11dc22d40478236) (w 0x18e267857a80a7 0x11cc69a81ab047d 0x1e9c03183b0810b 0x5da031c7250ec6)))) (q (q (q (w 0x454e408f8252 0x9422d40958012 0x329a012cf2508ee 0x34e204bc3d5098a) (w 0x1b4a01cc4850072 0x38cc10a409990ca 0x614504814f03b6 0x5240a581150d42)) (q (w 0x25f2056c17702ea 0x44618021173e 0x1f41f640218012 0x109409a8ce10d52) (w 0x4002059c48302ea 0x2cc02bcb9f00ae 0x2e8c1048667015a 0x120c0bb8863043a))) (q (q (w 0x2ce02080190066 0x852061c01919ed 0x53c1f681b9166a 0x240d18115030a) (w 0x5dc02b817702ea 0x3bac0fb80c30906 0x2400080b3079a 0x1994410405790c6)) (q (w 0x15c00480010032 0x2cc33280328167 0x30c33080570032 0x71c047818480af) (w 0x120c0ba408f8d22 0x102063c9650167 0x1d72020c0c30cc2 0x36c76c89970f76)))))) (q (q (q (q (q (w 0x3a9435481850836 0x159405b8667059e 0x23c0048e2513ae 0x15c4d182c5005a) (w 0x30c241817701f2 0x10606186650082 0xdc059804f0029 0x64004804102f2)) (q (w 0x6dc2c7401580ae 0x208432f80008083 0x1ba027c0190012 0x21fa02bc863084a) (w 0x115c1e989e70f4e 0x34406a80651d0e 0x6c46c6848f0a66 0x13c16780571126))) (q (q (w 0x1743df88971082 0x11a42fa88a306ce 0x222c00a88210002 0x6444a8009111a) (w 0x2441080010cba 0x12ac020404f8032 0x1740278473052e 0x24410800108d2)) (q (w 0x640198019002a 0x1fec19a803e8083 0x20ac1af852d0eca 0x409462880f506ee) (w 0x6bc6c285e501ca 0xf482587b907da 0x20aa01fc839049e 0x20ec1738cdb0526)))) (q (q (q (w 0x13cc13b8223007e 0x93c16783ed0a8a 0x10400a8667007a 0x206c41188251072) (w 0x29fa01fc0090002 0xd9c09e852d1e6a 0x11cc2f1883b012a 0x2094411803f105a)) (q (w 0x5400480011072 0x1984020403f8082 0xaf4010403f807e 0x88c07c8277204a) (w 0x15542d3846f015a 0x3ac56b8177047a 0x10424185e5008a 0x540d2803f10c6))) (q (q (w 0x13e0408014808b 0x22b445582051175 0x24c40b40579172 0x15ec48f88671202) (w 0x23d2032c03d04a2 0x1be487891113de 0x240440b845f02b5 0x1bc01e80651272)) (q (w 0x106c2ac8a6b0042 0x240c286a9022a 0x5dc01180f9002a 0x13c02b82cf0906) (w 0x1040228863007e 0x39dc24784f68043 0xec66d81bf1206 0x151413b82231c7e))))) (q (q (q (q (w 0x36148258225032e 0x84002814f07da 0x3e400a82cf00ae 0x8c4318045009e) (w 0x10401f848302ee 0x3682010c0410cce 0x199c6c883f107ae 0xb43d4845b0842)) (q (w 0x5dc027802108e6 0x218c02080150906 0x1043308045007e 0x20b2010c0410cca) (w 0x209402d8f85007a 0x540bc80b31072 0x400c8021006e 0x1d406340238012))) (q (q (w 0x8c00a800902f2 0x5600c8021006e 0x3f5c00a40219fc2 0x342a000c0090002) (w 0x52011c0150032 0x260c53f403b818a 0xd9c31f813d0a5a 0x11cc3328085125a)) (q (w 0x22cc495803d1212 0x8400a80090bfa 0xee01d80010046 0x2e7a01fcd010029) (w 0x3614239886d1ef2 0x1f3c39987f08083 0x199c0cb845f08ee 0x242449580050006)))) (q (q (q (w 0x5dc02080150bfa 0x401d802301ba 0x17fc63140458042 0x18447d892d1e66) (w 0x11422d8ce101f6 0x17f4495890909e6 0x65c1678015007e 0x10400280030cce)) (q (w 0xec01180dd02ee 0x205a001c0210002 0x66431a876114ce 0xee2b9897d007a) (w 0x3fdc42c80d912d1 0x39fc1ee403f82f2 0x11cc69a8459010e 0x3a947fb803b007e))) (q (q (w 0x8400a80090002 0xc01b800f02f2 0x145c77740018032 0x142c2fa40038f8a) (w 0x433080228013 0x2b0c03f87e48003 0x6601c87c4802b 0x752010c3430001)) (q (w 0x8e2011c0010426 0xe60008a31084a 0x20d477e80a911d9 0x41d3889d0426) (w 0x218c33280388077 0xe6000842507ca 0x201fc1870421 0xb1c00040418456))))))) (q (q (q (q (q (q (w 0x13e1648000808b 0x202bc37b0001 0xe0c000405b870a 0x196119800080c3) (w 0x2037ca310001 0x49400040758262 0x206097800080ff 0x2047c12b0001)) (q (w 0x46400040938242 0x2b60938000812b 0x2059c37f0001 0xd5400040b7823a) (w 0x3161ac80008187 0x2063c35b0001 0xe2c00040d186ae 0x3561ae800081a7))) (q (q (w 0x206dc0210581 0xd4400040dd8702 0x38e01089e481c3 0x2072ccb50001) (w 0x31ec00040e79a6e 0x3c60ca800081d7 0x207ac0211ba9 0x2a3400040f79852)) (q (w 0x406722800081f7 0x2081cdbf0001 0x1434000410583d2 0x4366b580008213) (w 0x2087cf6f0001 0x3b7400041119ee6 0x4560fc80008227 0x208bc1430001)))) (q (q (q (w 0x40a400041199c86 0x47668f80008237 0x208fcae70001 0x3f9c00041219ed6) (w 0x49632180008247 0x2093c90d0001 0xeb400041298276 0x4b660980008257)) (q (w 0x2097c2010001 0x83c000413183b2 0x4ee4048000826b 0x2044c0890001) (w 0x1604000413d8666 0x50e6e68000827f 0x20a2c9530001 0x33ec000414b9992))) (q (q (w 0x17e02f8000829b 0x20a7cc270001 0x26d400041519122 0x55611d800082a7) (w 0x20abca2f0001 0x91c000415b848a 0x1e003800082bb 0x20afc3890001)) (q (w 0x2f4c000416183aa 0x5b66fb800082d7 0x20c3cced0001 0x1e400041898b9e) (w 0x2ae055800080f3 0x96a0c5c1f10001 0x974000418d8042 0x64e7ff80008323))))) (q (q (q (q (w 0x20cac32d0001 0x994000419795ee 0x66e11480008333 0x20cec26d0001) (w 0x8400940bd817a 0x605480008027 0x3dc005c17d0015 0x2a620d82388043)) (q (w 0x8207bc667000d 0x5340784021830e 0x53a078c0dd024e 0x6640058f5702aa) (w 0x1c944f385190a5a 0x15944eb8319027a 0x177420d80f119ee 0x1e407c815b0412))) (q (q (w 0xe40cd806f10c6 0x54c137800a829b 0xc64215803a82ab 0x55403c8cf713ae) (w 0x50a01dc06f029a 0x30c027859f0c6e 0x6640448f5701a6 0x536027800a8287)) (q (w 0x5560bd85f9033d 0x218c0aa816102b5 0x534061417b801e 0x34846cb80d304e2) (w 0x5740aa414d8046 0x1bc01d817b029a 0x5362c9815a8077 0x3b6201dc03b2001)))) (q (q (q (w 0x33dc2b280bd0eae 0x66c07c8eeb0036 0x218c03785dd0836 0xe401d865d0cbe) (w 0x5ee431815a82ab 0x5940cfc0f90335 0xfe01f89648343 0xfc0c8818d1049)) (q (w 0xee800803b02aa 0xfe32e804102f5 0x1bc2f2812b0015 0x19c429f807a8083) (w 0xdcc51389570d1a 0x2984393872906ea 0x230431f8319027a 0x224c42988fb1206))) (q (q (w 0x106c0cf851880f7 0x25046f581a082ab 0x234418c813d0e4a 0x1e9c4f3815482f7) (w 0x55631f85330d1a 0x1ec0aa817b1145 0x175c2ee85df02ba 0x1e401a804110c6)) (q (w 0x39340d0407b80de 0xc6409e87251282 0x104449815d1182 0x81c4684155806a) (w 0x2f44a087631b32 0x574109801b09e6 0x8407c80350082 0x1bc03c807b02aa)))))) (q (q (q (q (q (w 0x2e520bdc0390076 0x37843b189e70152 0x228c29982130036 0x8407c815502f6) (w 0xec01a804100f6 0x1ee03780790072 0x378420d8ebd0035 0x1cb44f389d1172a)) (q (w 0x2ba441281410e4a 0x20ec01080f9025e 0x1ec410882b1b3a 0xd4020806f00f2) (w 0x2010c0390076 0xf4a000c8c115c2 0x14cc2a4892d07ce 0x1454083810b09e2))) (q (q (w 0x3b642b581c309b6 0x283c33b8001091e 0x1b6c36e8a3f0f16 0x106c32f80d7017a) (w 0x603787b30bba 0x123c2998c3313d1 0x6c32e88931146 0x1ecc2ee841b0cbe)) (q (w 0x368c4f4407b80de 0x44158d9d091e 0x6c20d815d00f6 0x19743d9865f0bba) (w 0xd4020806f0042 0x682000c0390076 0x4f439289411a96 0x22540ae86e11186)))) (q (q (q (w 0xe1a010c0350082 0x14e429b83f707ce 0x3a9c26d81070216 0x28fc5078ed90a2a) (w 0x2f424786db0dba 0x177400d841b01ae 0x8432e87b30cbe 0x241442b88f51222)) (q (w 0x444a882d1212 0xec01a804100de 0x1346cb40018072 0x1bc01d8001025e) (w 0x15145008af88003 0xb940618725056a 0xf403c40218632 0x239201dc06f01ee))) (q (q (w 0x29ac3338091091e 0xd7c80081351222 0x45c0c9810f0186 0x1bc00080f7043a) (w 0xec01c88f510c6 0x1ee00086650002 0x24604980b703a5 0x6000866100f5)) (q (w 0x1ee00080810335 0x102049c3190279 0x2a60c589d7006a 0x29ac0ae85190369) (w 0x1bc11c841b0152 0x1d8c397809313ce 0x6c279899f0ede 0x3e4019807b0156))))) (q (q (q (q (w 0x66c64f8277012a 0x5fc0af817500f2 0x17c22d845f00de 0x652054c00104b2) (w 0x2de344810d0042 0xed4397875d0a31 0x29ac0ae8b111186 0x23d455180b71222)) (q (w 0x8e40be841b0152 0xcc03d80ab00f2 0x327c13b809501f2 0xce03780010336) (w 0x1ee0ba815f0171 0xce000803302f2 0x3dc01d80f50335 0xaca019c0330002))) (q (q (w 0x175c0b18613033a 0x4ec044806f10c6 0x4ec22d807d0cba 0x23c019807b00be) (w 0xcc33080010336 0x24d43de82d48003 0x3d5c28b82b28067 0xee0cc817d0276)) (q (w 0x17740ad80f102d6 0x350c0bf407d90c6 0x403e84730cd2 0x1f601c806f0336) (w 0x24e67b809313ad 0xe403e81430335 0x53422940a980de 0x2ec2055c0a90342)))) (q (q (q (w 0x24c03880b30a76 0xd7c03785651f7e 0x250451f8a270e4a 0x66c07c80ab0db6) (w 0x2a403780790072 0x63c01087e480e3 0xad4027829704a6 0x4ec07380c3026e)) (q (w 0x1f407c800100e2 0x9640cd806f00f2 0x21a010ceeb0072 0x30c0308071836e) (w 0x327c681800b009e 0x8401a804100ba 0x2e03e800100de 0xe00781610005))) (q (q (w 0x2c02e812f0f89 0x3b0c7ea83c68043 0x1bc1378153020a 0x151401585228083) (w 0x56c0208eef0236 0x5e400080030042 0x66c03e806f0016 0x2e0bc80188007)) (q (w 0x1bc01f8d03193d 0xec0cd40198006 0x1bc098815b0bda 0xe400c88630002) (w 0x19f433c80968043 0x12140db402b8956 0x6da01dc589029e 0x15841258585016a))))))))) (q (q (q (q (q (q (q (w 0xac3c186950076 0x8400c80010006 0x327c0c3822e8033 0x492015c06f0252) (w 0x132c343811305da 0x368410c8b1b0ab6 0x3fc09885090056 0x11cc106806f0bba)) (q (w 0xe443180010006 0x197400c8021006a 0x397c06140038006 0xacc072816f02b6) (w 0x4ec22d8cff08e6 0x6b4037805f0112 0xc12c807b0356 0x6ec18640038002))) (q (q (w 0x16c758812501e6 0x6603780c301a6 0x44405d84651de5 0x1c407c806101c6) (w 0x7d40058667009a 0x30c12a801902b6 0x87403c8193022e 0x199443186610262)) (q (w 0x401680590072 0x1ce2005c06f0006 0x61200cc0750d22 0x66c056808f005a) (w 0x600580030002 0x2b5c2f2812b1d85 0x2e7f080008007 0xb8a010c9d90fe1)))) (q (q (q (w 0xae07580dd0d86 0x24243e780690301 0x11dc419881111f6 0x117c2fe851d08e6) (w 0x19ec47f895b01a6 0x218c0a58ad70bca 0x218c02a80010016 0x87c041402d8016)) (q (w 0x3c9423b8a5b024a 0x1a43e7881f02a2 0xd678e82a90002 0x344408835f1cd5) (w 0x1b6c15a8a27025a 0x23ec78a81690e1e 0x1f7a01ccf21125a 0x3c843f8803b8192))) (q (q (w 0xf8449580350072 0x218c0a580010bfa 0x19a401680011a16 0xd60008fd70016) (w 0x19c433984010131 0xc6439287970a8e 0x250478981688073 0x244c496863f0072)) (q (w 0x180400085fd10b6 0x10611a87f0807f 0x7f401f826704c2 0x17f449588c91e3a) (w 0x218c0a5802d0002 0x47eb80350016 0x201ac0011a16 0x32343e7403f8bfa))))) (q (q (q (q (w 0xbc03b404d80d2 0xaa430e822108be 0xbc3aa88c8805f 0x1f3c2e182ff061e) (w 0x1b7c36086dd13b6 0x13e000804d02d2 0x2554464833b005d 0x1b7c360804f05f2)) (q (w 0x78c12f8f1502d2 0x13464687cf0b86 0x1504349402f8002 0x177c408835f1212) (w 0x2dfc09680d11dca 0x88c063404f8552 0x271c13e835f04d2 0xc0c15a804f1192))) (q (q (w 0x1b7c51389db0d72 0x3c4c0b486db0dba 0x13464687cf005e 0xfc4968f1d0b86) (w 0xd40a5802d0002 0x47eb88630016 0x2322016c0011a16 0x3e3c334402f80a2)) (q (w 0x52c01f8f1d005e 0x3c0bc800b10c6 0xb60008fd7005a 0x4a01ac2530fe1) (w 0xb0c48487f1063a 0x23ec01a80fd1022 0xad4495866907c2 0xd6489885b01a2)))) (q (q (q (w 0x1c5c1978ef501d9 0x51c3b987750e0a 0xc447d8a4f0ad6 0x276c507830303ca) (w 0x35c36d86dd0f16 0x197c5528d9f0512 0x1f3c03480350cd6 0xab400885fd1066)) (q (w 0xbac01981cb1c5a 0x34403282b5008a 0x41d38057018a 0x46005802d05b2) (w 0x402082670041 0x8600888c91066 0x9843f883170075 0x20cc010800104be))) (q (q (w 0x42fe80111192 0x8602b83368023 0x4600080111a15 0xc602b80fb0785) (w 0xbe00085fd005d 0x5e401880011fae 0x3382008c02d0022 0x2422016c4251d5e)) (q (w 0x417440885330846 0xb447d8a4f189e 0x19a436d8021147e 0x3e443184d1130e) (w 0x33843428b4e8043 0x3662016c07f005a 0x1b6c5138533019e 0x37ba018c9410ec6)))))) (q (q (q (q (q (w 0x14b4701868d0bbe 0x242415881b308e6 0x180436d8a270062 0x23ec32f892d1226) (w 0xce78981648063 0x251c6de40318062 0xf0c484830f0a66 0xb447d8031039a)) (q (w 0x6c552865f0c7e 0x20cc4968c3f0042 0x15c00880f910c6 0x468580010bfa) (w 0x289c03686928043 0xd7c0a485df1212 0xf045bf8ee50db6 0x3e3c19d85c302ce))) (q (q (w 0xb615480f9009a 0xf14018807f1f29 0xb449582a901f2 0xc60008833125a) (w 0x23ec226853b10d1 0x359c40885df0836 0x38405985d70bba 0x24ac31f803106be)) (q (w 0x3c74496802d0cd2 0x3e4000889b1066 0x8461f814b0022 0x8600085fd10c6) (w 0x3f82016ca69024d 0xc02010c0010042 0x32418b89d904be 0x59c36e89db0fe2)))) (q (q (q (w 0x401080319192 0x192201ac01101f2 0x5c04d403b949e 0x22c40888bf00d6) (w 0x6c36887390122 0x116c47d83e30076 0x1a43e7847719c2 0x2b4430082d9006a)) (q (w 0x24b4489885b10c6 0x3e400080211192 0x18fc01c40178022 0x3e40188000806b) (w 0xd44a080328063 0x7f4018804d1256 0x24b446480171e3a 0x1804010885b1226))) (q (q (w 0x3e400088630296 0x3f5c00085fd0022 0x3f840008d0b0002 0x2acc1ee40178002) (w 0x19a463484a90202 0x17d426081330c3e 0x1a8c34f84430996 0x2b5c2f289c501c2)) (q (w 0x3f84010c8630002 0x5e00b80110002 0x2347e48d610af5 0xce33080168063) (w 0x5a01ac4290245 0x45408f40398cce 0x28b40658bc10206 0x42128019081a))))) (q (q (q (q (w 0x285434c401980b2 0x6452787f1101e 0x64c39c890908e6 0x3a944758c3f007a) (w 0x164431892b1192 0x2c00085fd0066 0x5e00b8039000e 0x5c00ccfd70001)) (q (w 0x42017c02f002f 0x1a2c79e820b01f2 0x163406b84eb0a5a 0xdc23989cb046e) (w 0x2c0178059017e 0x3f5c00b80b102f2 0x7240a240118002 0xbe04a80a2802f))) (q (q (w 0x5e008813f002d 0x19a2019c01105d2 0x2f1400e40378012 0xdc49685330073) (w 0x207c47d885b1212 0x6c00085fd0016 0x3448440338066 0x42fe8661103e)) (q (w 0x126c3f8400d8066 0x6f402388fb1212 0x2acc00d805308be 0x1c0b980c10052) (w 0x3400281771bd2 0x42fe800b0022 0x2b40478738800b 0x28ac496400d8022)))) (q (q (q (w 0x199c010889b154a 0x4404a881109a2 0x279c0318bf48053 0x24b445f84f10eba) (w 0xdc44d801d20ba 0x12b4014800711d6 0x204461f85350266 0x244c42d88c91212)) (q (w 0x20407c886311f6 0x140068d85012a 0x2c00880010bfa 0x360178ec6800b) (w 0x2f2a002c011000a 0xac7f040298352 0x65a015c157008a 0x18fc375402f884a))) (q (q (w 0x24b449589470fe2 0x29ac2fe801f1212 0x48432f802b005e 0x1402c8001002e) (w 0x3a2015c0111bd2 0xbe00880ad011e 0x37408485d111fd 0x24ac2bf87f08067)) (q (w 0x17f400f8909125a 0x75c16a803314d6 0x273c22d845f02b2 0xbc06f83ef0052) (w 0x1402c80010cbe 0xac04080ad012a 0x218c490401f8022 0xa60b084250ae2))))))) (q (q (q (q (q (q (w 0x23ec42d80391211 0x40148a6b0bfa 0x16400f801b02c2 0xa600880050242) (w 0x223c47d885b0039 0x17f448480590036 0x20404a816114d6 0x44000801f0052)) (q (w 0x5cc008401d800a 0x3d200fc01d02f2 0x2b404a808f03e6 0x3c2423b8ffa8053) (w 0x82c2fe888e8057 0x304559802b11ea 0x2c40bc802902ea 0x20404a8a6b01f2))) (q (q (w 0x7400f800f02c2 0x160008011000a 0x760c981c901a9 0x196a00fc2e90021) (w 0x19a45b280fb1b1e 0x6242f98171023e 0x10947b18a2d015e 0x5c002801110e6)) (q (w 0x4004823e8053 0x3172015c00508e6 0x14ec392845913ce 0x1fc4496831714e6) (w 0x23ec4088a4f0f9e 0x6c000889b1192 0xbe015800508e6 0x17ec04f802b0052)))) (q (q (q (w 0x319c000801f0bfa 0x47400b8011000a 0xd200bc011000a 0x2147f0401f90c6) (w 0x36408a811f0053 0x64c08c801d185e 0x400b8661003e 0x3f8200bc0050022)) (q (w 0x40bb8ab308e6 0x5e0028011002e 0x760028f470021 0x4400e8ec7002d) (w 0x74c1d280c2802f 0x23c0e581d10392 0x4400b80ad012a 0x40048fe0803b))) (q (q (w 0x4400280010052 0x843e682488013 0x1640d680a701ba 0x4400b80010012) (w 0x17f40174009800a 0x54000865f0cc2 0x1404080090092 0x2c0088017012a)) (q (w 0x7e07082b8802b 0x5b402c87b30059 0x5c00281ad003e 0x540d681390022) (w 0x560048011000a 0x116c1f780070cd1 0x11cc00a8009003a 0x2272003c0050016))))) (q (q (q (q (w 0x23f43f989330aa6 0x164c00d85fb1262 0x412480e114d2 0x2432381ad002a) (w 0x5c02c80950102 0x7600280070022 0x381400a81cd1e3d 0x140038009035a)) (q (w 0x4400b80950102 0x1e1098005803a 0xc52e874f03f5 0x179402183bd01de) (w 0x1972001c0050002 0xb2c0004009800a 0x9841338a068023 0x38fc5094015906e))) (q (q (w 0x2b4c3d480f907c6 0x14332801b103e 0x32400a4017884a 0x42fe889b0fe2) (w 0x199400480111646 0x3cda00ac019000a 0x4400a80010bfa 0x1f5413e8a06802b)) (q (w 0x2944fa40199e46 0x1cb422f8a0113a2 0x6445b8b850e4a 0x6600d85e5019a) (w 0x643fb80270fd9 0xc2f2801b1c7e 0x5400082130142 0x1433280091646)))) (q (q (q (w 0xe0008fe10022 0x117c23987331129 0x2842f287bf170a 0x84c3778d2d113a) (w 0xc3f0889b1142 0x19940048b230002 0x207a001c011000a 0x3c1400040198102)) (q (w 0x1cbc13c9026803b 0x387c3b783f90c8a 0x14cc4b18d9905a2 0x442d892d11f6) (w 0x12a00fc4f9000a 0x12244bb8b4d0c7a 0x135c12f82b507c6 0x285410d82ff00e6))) (q (q (w 0x11cc5c2884f1402 0x13e42fe801f1212 0x2c3008001019a 0x5400380190036) (w 0x2c8c0088003003a 0x3bfc00286650012 0x19940008d0b0002 0x19c0054003800a)) (q (w 0x54001800d02f2 0xc00280228007 0x25043b18030801b 0x109440f809d00fe) (w 0x4400b84448023 0x114c00d800d0002 0x2471f800300b2 0xc7442e8012801b)))))) (q (q (q (q (w 0x216c495890911f6 0x342fe87f11226 0x4003801b1c7e 0x3600180590012) (w 0x6c3a982af09b1 0x11cc02c80050426 0x5a4133821a8023 0x3f8400884710e26)) (q (w 0x43f8892b2016 0x84c00d86110012 0xc02c8005001a 0x342c0008fd7007e) (w 0x3600180590002 0x1bd43bb40118032 0x19141fc85bf01b6 0x1e1c24882ff03ca))) (q (q (w 0x313418e821b1536 0x28544ab80cd185a 0x204449688fb0e26 0x1d8c3b387f11256) (w 0x15e42fe85fb0ede 0x38fc625801114d6 0x2400381610036 0x3409080590002)) (q (w 0x3f82002c003000a 0x5840908001010e 0x240038003035a 0x160068005000f) (w 0x1640028d0b0001 0x3b043f840058006 0x3f82004c005007e 0x1fc40c187cf02a2)))) (q (w 0x4004803f1066 0x92004c003000a 0x140078179055a 0x312a005c0030016) (w 0x484000800b1e12 0x1c00180050012 0x12 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h71 h76 h95 h97 h103 h111 h115 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546772 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u34 Z1813 34),Z2859⟩,⟨⟨(R Z401 u71 71),(R Z4028 u115 115),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1192,Z2055,Z3111⟩,⟨⟨Z627,Z4131,Z627,Z627⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3553⟩,⟨Z781,Z1530,Z2472,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3964,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u117 (R u103 Z1881 103) 117),Z2912⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2103,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z652,Z4150,Z652,Z652⟩,Z1407,Z2320,Z3596⟩,⟨Z797,Z1550,(R u98 (R u82 Z2586 82) 98),Z3864⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2968⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,Z1260,(R u98 Z2151 98),Z3395⟩,⟨Z678,(R Z1445 u76 76),Z2345,Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1654 u95 95) u128 128),Z2690,Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4010,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 Z1139 55),Z2026,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z557,Z4101,Z557,Z557⟩,(R u18 Z1302 18),(R u123 Z2210 123),Z3465⟩,⟨Z723,Z1501,Z2371,Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2773,(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z986 18),(R u98 Z1828 98),(R u55 Z2865 55)⟩,⟨⟨Z405,Z4033,Z405,Z405⟩,Z1200,Z2064,Z3177⟩,⟨⟨Z632,(R Z4135 u115 115),Z632,Z632⟩,Z1381,Z2261,Z3560⟩,⟨Z785,Z1535,(R (R Z2482 u111 111) u128 128),Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u117 Z1053 117),(R u117 (R u103 Z1894 103) 117),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4054,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1226,(R Z2115 u97 97),Z3318⟩,⟨⟨Z657,(R Z4155 u115 115),Z657,Z657⟩,Z1413,(R Z2327 u125 125),Z3616⟩,⟨Z811,Z1617,Z2598,Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3987,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z2992⟩,⟨⟨Z518,(R Z4073 u115 115),Z518,Z518⟩,Z1268,(R u98 Z2158 98),Z3432⟩,⟨Z700,(R (R Z1470 u31 31) u61 61),Z2357,Z3704⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),(R Z2696 u115 115),Z3908⟩⟩,⟨⟨⟨Z308,Z4014,Z308,Z308⟩,(R Z1150 u31 31),(R u103 Z2040 103),(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨(R Z562 u76 76),Z4117,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u82 Z1319 82),(R Z2218 u111 111),Z3491⟩,⟨(R (R Z749 u31 31) u47 47),Z1506,Z2377,Z3761⟩,⟨Z935,(R Z1769 u39 39),(R u117 Z2783 117),(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3955 u115 115),Z88,Z88⟩,(R u82 Z999 82),(R u98 Z1838 98),Z2898⟩,⟨⟨(R u1 Z414 1),Z4039,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1211,Z2077,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z638,Z4140,Z638,Z638⟩,Z1395,(R Z2274 u76 76),Z3578⟩,⟨Z789,Z1540,(R Z2511 u53 53),Z3841⟩⟩,⟨⟨⟨Z147,Z3974,Z147,Z147⟩,(R u117 Z1065 117),(R u34 Z1911 34),(R u123 Z2942 123)⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,Z1231,(R u34 Z2122 34),Z3325⟩,⟨⟨Z663,Z4163,Z663,Z663⟩,Z1421,Z2331,Z3620⟩,⟨Z818,(R (R Z1630 u31 31) u64 64),(R u55 Z2606 55),Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3996,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R u98 Z1949 98),Z3003⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,Z1280,Z2170,Z3445⟩,⟨Z707,Z1481,Z2362,Z3722⟩,⟨(R u82 Z902 82),(R u34 Z1719 34),(R u117 Z2736 117),Z3914⟩⟩,⟨⟨⟨Z363,Z4018,Z363,Z363⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u103 Z2044 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z581,Z4122,Z581,Z581⟩,(R u82 Z1329 82),Z2228,Z3498⟩,⟨(R (R Z773 u95 95) u111 111),Z1510,Z2381,Z3767⟩,⟨Z949,(R (R Z1796 u97 97) u115 115),Z2793,(R (R Z3934 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3960,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),Z1850,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4043,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2093,Z3222⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,Z1401,(R (R Z2300 u47 47) u61 61),Z3589⟩,⟨Z793,Z1546,(R u34 (R u18 Z2560 18) 34),Z3859⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3979,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R u123 Z2954 123)⟩,⟨⟨(R Z484 u2 2),Z4063,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1247,(R u34 Z2135 34),Z3335⟩,⟨⟨Z669,Z4167,Z669,Z669⟩,Z1433,Z2337,Z3639⟩,⟨(R Z825 u76 76),Z1644,Z2652,Z3897⟩⟩,⟨⟨⟨Z249,Z4000,Z249,Z249⟩,Z1129,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3015⟩,⟨⟨Z550,(R Z4091 u115 115),Z550,Z550⟩,Z1288,(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),Z2367,Z3737⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),(R (R u117 Z2749 117) u119 119),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z379,Z4024,Z379,Z379⟩,Z1184,Z2051,(R u123 Z3100 123)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1343,Z2233,Z3521⟩,⟨Z777,Z1520,(R (R Z2458 u47 47) u64 64),Z3799⟩,⟨(R Z966 u115 115),(R u34 Z1802 34),(R u63 (R u55 Z2811 55) 63),(R Z3939 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R u34 Z1815 34),(R u55 Z2860 55)⟩,⟨⟨(R Z402 u71 71),Z4030,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1196,Z2056,Z3113⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,(R (R Z1367 u31 31) u59 59),Z2250,Z3555⟩,⟨Z782,Z1532,Z2474,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3965,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u117 Z1886 117),Z2922⟩,⟨⟨(R u65 Z440 65),Z4049,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z653,Z4151,Z653,Z653⟩,Z1410,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z805,Z1551,(R u98 (R u82 Z2587 82) 98),Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z2977⟩,⟨⟨Z513,Z4070,Z513,Z513⟩,Z1262,(R u98 Z2152 98),Z3399⟩,⟨Z693,Z1447,Z2351,Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1655 u95 95) u128 128),Z2691,Z3903⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 Z1142 55),Z2029,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z558,Z4114,Z558,Z558⟩,(R u18 Z1303 18),Z2211,Z3467⟩,⟨Z724,Z1502,Z2374,Z3758⟩,⟨Z917,Z1746,(R Z2776 u53 53),(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,Z995,(R u98 Z1829 98),(R u55 Z2866 55)⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,Z1202,Z2065,Z3196⟩,⟨⟨Z633,Z4137,Z633,Z633⟩,(R u123 Z1383 123),Z2266,Z3572⟩,⟨Z786,Z1536,(R (R Z2484 u111 111) u128 128),Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u117 Z1058 117),(R u117 Z1898 117),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4055,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1227,(R Z2116 u97 97),Z3321⟩,⟨⟨Z658,(R Z4156 u115 115),Z658,Z658⟩,Z1414,(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨Z812,(R Z1627 u31 31),(R u55 Z2600 55),Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3988,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u98 Z1943 98),Z2997⟩,⟨⟨Z519,Z4075,Z519,Z519⟩,Z1273,(R u98 Z2160 98),Z3434⟩,⟨Z701,(R (R Z1471 u31 31) u61 61),Z2358,Z3716⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),(R Z2697 u115 115),Z3909⟩⟩,⟨⟨⟨Z314,Z4015,Z314,Z314⟩,Z1156,(R u103 Z2041 103),Z3071⟩,⟨⟨(R Z563 u76 76),(R Z4118 u115 115),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u82 Z1323 82),Z2223,Z3493⟩,⟨(R (R Z750 u31 31) u47 47),Z1507,Z2378,Z3762⟩,⟨Z937,(R u103 Z1777 103),(R u117 Z2787 117),(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3957,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R u98 Z1839 98),Z2901⟩,⟨⟨(R u1 Z415 1),Z4040,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1212,Z2083,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z643,(R Z4141 u115 115),Z643,Z643⟩,Z1398,Z2276,Z3579⟩,⟨Z790,Z1541,(R (R Z2538 u97 97) u115 115),Z3848⟩⟩,⟨⟨⟨Z158,(R Z3975 u115 115),Z158,Z158⟩,(R u117 Z1069 117),(R u34 Z1912 34),Z2946⟩,⟨⟨Z460,(R Z4059 u115 115),Z460,Z460⟩,Z1234,(R u34 Z2125 34),Z3327⟩,⟨⟨Z664,Z4164,Z664,Z664⟩,Z1424,Z2332,Z3632⟩,⟨Z819,(R (R Z1631 u31 31) u64 64),(R u55 Z2607 55),Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),(R u98 Z1950 98),Z3004⟩,⟨⟨Z529,Z4081,Z529,Z529⟩,Z1282,(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨Z709,Z1490,Z2363,Z3724⟩,⟨(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),(R u117 Z2745 117),Z3915⟩⟩,⟨⟨⟨Z369,Z4019,Z369,Z369⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u103 Z2045 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z584,Z4123,Z584,Z584⟩,(R u82 Z1332 82),Z2229,Z3506⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1513,Z2435,Z3773⟩,⟨Z951,Z1799,Z2794,(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),Z1852,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4044 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1216,Z2094,Z3223⟩,⟨⟨Z648,Z4147,Z648,Z648⟩,Z1403,(R (R Z2302 u47 47) u61 61),Z3591⟩,⟨Z794,Z1547,(R u34 (R u18 Z2561 18) 34),Z3860⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3980,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u18 Z1082 18),(R u34 Z1922 34),(R Z2963 u125 125)⟩,⟨⟨Z491,Z4064,Z491,Z491⟩,Z1248,(R u34 Z2137 34),Z3337⟩,⟨Z670,Z1438,Z2339,Z3641⟩,⟨Z827,Z1646,Z2655,Z3899⟩⟩,⟨⟨⟨Z261,(R Z4005 u115 115),Z261,Z261⟩,(R u55 Z1133 55),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z3016⟩,⟨⟨Z551,Z4095,Z551,Z551⟩,(R u18 Z1293 18),(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨Z719,(R Z1498 u125 125),Z2368,Z3739⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z395,Z4025,Z395,Z395⟩,Z1187,Z2052,(R u123 Z3101 123)⟩,⟨⟨Z621,(R Z4127 u115 115),Z621,Z621⟩,(R Z1362 u31 31),Z2235,Z3525⟩,⟨Z778,Z1527,(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨(R Z967 u115 115),(R u34 Z1810 34),(R u63 (R u55 Z2815 55) 63),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u98 Z1826 98),(R u55 Z2862 55)⟩,⟨⟨(R Z403 u71 71),Z4031,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1197,Z2057,Z3117⟩,⟨⟨Z630,Z4133,Z630,Z630⟩,(R u123 Z1371 123),Z2254,Z3557⟩,⟨Z783,Z1533,Z2476,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3966,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1046 u53 53),(R u117 (R u103 Z1892 103) 117),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,(R Z2112 u97 97),(R Z3229 u128 128)⟩,⟨⟨Z654,Z4152,Z654,Z654⟩,Z1411,(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z806,Z1552,(R u55 Z2595 55),Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z2978⟩,⟨⟨Z515,Z4071,Z515,Z515⟩,Z1264,(R u98 Z2154 98),Z3412⟩,⟨Z694,Z1453,Z2355,Z3675⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1656 u95 95) u128 128),Z2692,Z3904⟩⟩,⟨⟨⟨Z302,Z4012,Z302,Z302⟩,(R u55 Z1145 55),Z2031,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R Z560 u76 76),Z4115,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u18 Z1308 18),(R u123 Z2212 123),Z3488⟩,⟨(R (R Z747 u31 31) u47 47),Z1503,Z2375,Z3759⟩,⟨Z922,Z1754,(R u117 Z2781 117),(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u98 Z1836 98),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z408 1),Z4035,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1205,Z2070,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z634,Z4138,Z634,Z634⟩,(R Z1388 u95 95),(R Z2271 u76 76),Z3574⟩,⟨Z787,Z1538,(R (R Z2485 u111 111) u128 128),Z3837⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3972,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1063,(R u34 Z1906 34),(R u123 Z2940 123)⟩,⟨⟨(R u65 Z450 65),Z4056,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1228,Z2117,Z3323⟩,⟨⟨Z659,(R Z4157 u115 115),Z659,Z659⟩,Z1418,Z2329,Z3618⟩,⟨Z813,(R (R Z1628 u31 31) u64 64),(R u55 Z2601 55),Z3876⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3991,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1113 82),(R u98 Z1944 98),Z2998⟩,⟨⟨Z522,Z4076,Z522,Z522⟩,Z1274,(R u98 Z2163 98),Z3437⟩,⟨Z705,(R (R Z1473 u31 31) u61 61),Z2359,Z3718⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),(R u117 Z2732 117),Z3911⟩⟩,⟨⟨⟨Z317,Z4016,Z317,Z317⟩,(R (R Z1177 u95 95) u119 119),(R u103 Z2042 103),Z3087⟩,⟨⟨Z575,Z4120,Z575,Z575⟩,(R u82 Z1325 82),Z2224,Z3495⟩,⟨Z751,Z1508,Z2379,Z3763⟩,⟨Z940,(R u103 Z1779 103),(R u117 Z2788 117),(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),(R u98 Z1840 98),Z2904⟩,⟨⟨(R u1 Z417 1),Z4041,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,Z2088,Z3220⟩,⟨⟨Z645,(R Z4142 u115 115),Z645,Z645⟩,Z1399,(R (R Z2297 u47 47) u61 61),Z3582⟩,⟨Z791,Z1542,(R u34 (R u18 Z2551 18) 34),Z3854⟩⟩,⟨⟨⟨Z160,Z3977,Z160,Z160⟩,Z1070,(R u34 Z1916 34),(R u123 Z2952 123)⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,Z1235,(R u34 Z2128 34),Z3328⟩,⟨⟨Z665,Z4165,Z665,Z665⟩,Z1425,Z2333,Z3635⟩,⟨Z823,(R Z1632 u64 64),(R u55 Z2613 55),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R u103 Z1985 103),Z3010⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,Z1285,(R Z2192 u47 47),Z3456⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),Z2364,Z3733⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨Z372,Z4020,Z372,Z372⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u103 Z2046 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z588,Z4124,Z588,Z588⟩,Z1337,Z2230,Z3510⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1515,Z2446,Z3774⟩,⟨Z960,(R u34 Z1800 34),Z2795,(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3962,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),(R (R Z1875 u39 39) u53 53),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1217,Z2096,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,Z1404,Z2309,Z3593⟩,⟨Z795,Z1548,(R u98 (R u82 Z2577 82) 98),Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3981,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1083 18),(R u34 Z1924 34),Z2965⟩,⟨⟨Z492,Z4065,Z492,Z492⟩,Z1251,(R u98 Z2145 98),Z3339⟩,⟨Z671,(R Z1443 u76 76),Z2341,Z3649⟩,⟨(R Z829 u76 76),Z1649,Z2656,Z3900⟩⟩,⟨⟨⟨Z262,(R Z4006 u115 115),Z262,Z262⟩,Z1135,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z555,Z4097,Z555,Z555⟩,(R u18 Z1297 18),(R u123 Z2199 123),Z3463⟩,⟨Z720,(R (R Z1499 u95 95) u125 125),Z2369,Z3741⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z399,Z4026,Z399,Z399⟩,Z1190,Z2053,(R u123 Z3105 123)⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,(R (R Z1363 u31 31) u59 59),Z2239,Z3540⟩,⟨Z779,Z1528,(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨Z970,(R u34 Z1811 34),(R u63 (R u55 Z2824 55) 63),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u98 Z1827 98),(R u55 Z2863 55)⟩,⟨⟨(R Z404 u71 71),Z4032,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1199,Z2063,(R Z3123 u128 128)⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,(R u123 Z1376 123),Z2255,Z3559⟩,⟨Z784,Z1534,Z2479,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,(R u103 Z1893 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R Z2114 u97 97),Z3317⟩,⟨⟨Z656,(R Z4154 u115 115),Z656,Z656⟩,Z1412,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z807,Z1606,Z2597,Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z2990⟩,⟨⟨Z517,Z4072,Z517,Z517⟩,Z1267,(R u98 Z2157 98),Z3417⟩,⟨Z695,(R (R Z1469 u31 31) u61 61),Z2356,Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1657 u95 95) u128 128),(R Z2695 u115 115),Z3907⟩⟩,⟨⟨⟨Z305,Z4013,Z305,Z305⟩,(R u55 Z1148 55),(R u103 Z2039 103),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z561 u76 76),Z4116,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u82 Z1316 82),(R u123 Z2216 123),Z3489⟩,⟨(R (R Z748 u31 31) u47 47),Z1504,Z2376,Z3760⟩,⟨Z926,Z1766,(R u117 Z2782 117),(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3954,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),(R u98 Z1837 98),Z2897⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,Z2076,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z637,Z4139,Z637,Z637⟩,Z1394,(R Z2273 u76 76),Z3575⟩,⟨Z788,Z1539,(R (R Z2486 u111 111) u128 128),Z3840⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u117 Z1064 117),(R u34 Z1910 34),(R u123 Z2941 123)⟩,⟨⟨(R u65 Z452 65),Z4057,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1229,(R u34 Z2119 34),Z3324⟩,⟨⟨Z660,Z4162,Z660,Z660⟩,Z1420,Z2330,Z3619⟩,⟨Z817,(R (R Z1629 u31 31) u64 64),Z2604,Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3995,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),(R u98 Z1948 98),Z3001⟩,⟨⟨Z524,Z4077,Z524,Z524⟩,Z1277,Z2166,Z3439⟩,⟨Z706,Z1479,Z2361,Z3719⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),(R u117 Z2733 117),(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z353,Z4017,Z353,Z353⟩,(R (R Z1178 u71 71) u119 119),(R u103 Z2043 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z579,Z4121,Z579,Z579⟩,(R u82 Z1328 82),Z2227,Z3496⟩,⟨(R (R Z771 u71 71) u95 95),Z1509,Z2380,Z3764⟩,⟨Z948,(R u103 Z1790 103),(R u117 Z2789 117),(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,Z2091,Z3221⟩,⟨⟨Z646,Z4145,Z646,Z646⟩,Z1400,(R (R Z2299 u47 47) u61 61),Z3587⟩,⟨Z792,Z1545,(R u34 (R u18 Z2557 18) 34),Z3858⟩⟩,⟨⟨⟨Z186,Z3978,Z186,Z186⟩,(R u18 Z1077 18),(R u34 Z1917 34),(R u123 Z2953 123)⟩,⟨⟨(R Z483 u2 2),Z4062,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1236,(R u34 Z2132 34),Z3333⟩,⟨⟨Z666,Z4166,Z666,Z666⟩,Z1427,Z2335,Z3637⟩,⟨(R Z824 u76 76),Z1643,Z2647,Z3896⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3999,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1121 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3013⟩,⟨⟨Z531,Z4085,Z531,Z531⟩,Z1286,(R (R Z2193 u47 47) u59 59),Z3458⟩,⟨Z717,(R (R Z1496 u95 95) u125 125),Z2365,Z3735⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨Z378,Z4023,Z378,Z378⟩,Z1182,(R u103 Z2047 103),(R u123 Z3099 123)⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,Z1341,Z2232,Z3512⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1516,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨(R Z965 u115 115),(R u34 Z1801 34),Z2805,(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),(R u103 Z1880 103),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2102,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,Z1406,Z2311,Z3595⟩,⟨Z796,Z1549,(R u98 (R u82 Z2583 82) 98),Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3982,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1088 18),Z1929,Z2966⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4068,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1259,(R u98 Z2148 98),Z3341⟩,⟨Z674,(R Z1444 u76 76),Z2343,Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1653 u95 95),Z2670,Z3901⟩⟩,⟨⟨⟨Z275,Z4009,Z275,Z275⟩,(R u55 Z1136 55),Z2011,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z556,Z4099,Z556,Z556⟩,(R u18 Z1299 18),(R u123 Z2204 123),Z3464⟩,⟨Z722,Z1500,Z2370,Z3745⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),Z2753,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4027,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1191,Z2054,(R u123 Z3106 123)⟩,⟨⟨Z625,Z4130,Z625,Z625⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3546⟩,⟨Z780,Z1529,(R Z2461 u64 64),Z3816⟩,⟨(R u18 Z971 18),(R u34 Z1812 34),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
