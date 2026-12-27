import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2538985 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288702993) (lf 133604958691475) (lf 3285391)) (node (lf 3422740499) (lf 100617327796375) (lf 51133398278219) (lf 3162439)) (node (lf 10738720918) (lf 47834058006599) (lf 194620672491619) (lf 3449251)) (node (lf 1400875) (lf 6241787981) (lf 202317388120144) (lf 100067235512366))) (node (node (lf 11208417415) (lf 63225878470707) (lf 7852499029) (lf 3473695)) (node (lf 47832446984211) (lf 136901614297257) (lf 6510321755) (lf 3424599)) (node (lf 123705863938193) (lf 127008023044231) (lf 128108608413863) (lf 1179664)) (node (lf 129204227498123) (lf 43435743043599) (lf 134156727894226) (lf 117660227125306))) (node (node (lf 111062084059275) (lf 1089971177462849682) (lf 48934106488855) (lf 3359023)) (node (lf 963870386419851398) (lf 1548349) (lf 123709890928797) (lf 3514795)) (node (lf 56628540137479) (lf 15638077641) (lf 136904835915945) (lf 1425454)) (node (lf 11879686315) (lf 6510223439) (lf 134706416484532) (lf 136353804124246))) (node (node (lf 43433863536651) (lf 16443187381) (lf 53332287348821) (lf 3391803)) (node (lf 121508719763613) (lf 103915929829532) (lf 6375989279) (lf 3375473)) (node (lf 1384489) (lf 113813212455051) (lf 129758144512170) (lf 123155772080156)) (node (lf 1360113478899384334) (lf 1728595) (lf 7852630109) (lf 1360113478899384334)))) (node (node (node (lf 1204363) (lf 401425) (lf 133605361344659) (lf 3449251)) (node (lf 10134659219) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3162443)) (node (lf 1302678) (lf 47834057990151) (lf 15705358563) (lf 3375485)) (node (lf 32438747488267) (lf 14027432139) (lf 1990771) (lf 128654538260526))) (node (node (lf 109960827576454) (lf 11289920815357093109778) (lf 16443416787) (lf 3195173)) (node (lf 47832446984199) (lf 33539064422427) (lf 6241869853) (lf 3359067)) (node (lf 368681) (lf 1646665) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 129205167022219) (lf 12322848423038629232654) (lf 2007157) (lf 128655343566906))) (node (node (lf 95118293049483) (lf 3825639475) (lf 12617996333166656798742) (lf 3162419)) (node (lf 32437673615379) (lf 499771) (lf 1008927827197264028) (lf 3342691)) (node (lf 96218610196615) (lf 1663051) (lf 128108541313192) (lf 1753174)) (node (lf 12685025453) (lf 6510223433) (lf 66528306077753) (lf 133055537627226))) (node (node (lf 43433863667727) (lf 9002857885867424759956) (lf 66526426882121) (lf 3375425)) (node (lf 990895282853224596) (lf 3825606689) (lf 12986944728738600517664) (lf 3482023)) (node (lf 7046897705) (lf 129207314800843) (lf 129207784521898) (lf 136349911810076)) (node (lf 96768768688294) (lf 63228026216531) (lf 208914994790492) (lf 96768768688294)))) (node (node (node (lf 2617368583) (lf 97318457409680) (lf 1089990970954113170) (lf 3383707)) (node (lf 14161207443) (lf 3825655861) (lf 120960977617098) (lf 3359055)) (node (lf 53328528793617) (lf 118211393167559) (lf 57731273482279) (lf 3539325)) (node (lf 10994520702001000833034) (lf 14832771277) (lf 1666395641519816786) (lf 113261912113206))) (node (node (lf 2885804043) (lf 102816485367955) (lf 14564368533) (lf 3326245)) (node (lf 100615985488007) (lf 1414162721943142426) (lf 53332555702301) (lf 3539291)) (node (lf 1482925) (lf 5973352521) (lf 1908841) (lf 119856431841296)) (node (lf 1417261) (lf 13960339658) (lf 7852679253) (lf 123159127523406))) (node (node (lf 918828892453707914) (lf 3825639445) (lf 119311441649815) (lf 3359031)) (node (lf 50031738740763) (lf 499765) (lf 6510338135) (lf 3211625)) (node (lf 127004935774343) (lf 58829979639883) (lf 58830516477995) (lf 1917034)) (node (lf 15906349229) (lf 114912858316945) (lf 1693419988130267192) (lf 133055940280416))) (node (node (lf 114910844690577) (lf 31339772698647) (lf 123709622509781) (lf 3506497)) (node (lf 18144022454295) (lf 175925618933792) (lf 15101305041) (lf 3391859)) (node (lf 15637749927) (lf 1053962173398221003) (lf 7315742765) (lf 113260301500446)) (node (lf 1450033) (lf 12470404365078758055954) (lf 3129438) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 32439284441139) (lf 7852433491) (lf 3490077)) (node (lf 116560313417877) (lf 8120639541) (lf 14698561738) (lf 3162451)) (node (lf 6509830161) (lf 118210990497927) (lf 1612345848116068390) (lf 3441023)) (node (lf 96218878664843) (lf 1695823) (lf 134706483716307) (lf 126456051843126))) (node (node (lf 5033517067) (lf 133603213631667) (lf 9003002018649834406036) (lf 3162411)) (node (lf 819742003734659206) (lf 12617998514) (lf 123709890977997) (lf 3375457)) (node (lf 56628003282983) (lf 14564270279) (lf 8121032777) (lf 133050571571216)) (node (lf 4094042157) (lf 53331750412365) (lf 13724918087124272185396) (lf 136353267253326))) (node (node (lf 43432789811215) (lf 12685058227) (lf 118761685926038) (lf 3522871)) (node (lf 1286173) (lf 103916399599773) (lf 6376087631) (lf 3391851)) (node (lf 127005875298439) (lf 12175328513094859710474) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 26941189316623) (lf 123709085556881) (lf 16712114361) (lf 136354877866086))) (node (node (lf 936845490254913676) (lf 1396146674501730326) (lf 136903762043081) (lf 3195205)) (node (lf 10551960966121102983190) (lf 1745097) (lf 15101206689) (lf 3252619)) (node (lf 12416524425) (lf 1053962173398212746) (lf 15906472108) (lf 126454441230366)) (node (lf 3288719401) (lf 133605092925651) (lf 3187075) (lf 3288719401))))) (node (node (node (node (lf 141838208024582) (lf 401453) (lf 133605361377491) (lf 3293443)) (node (lf 5570224147) (lf 828762948696850582) (lf 51133398212635) (lf 3211591)) (node (lf 10738720918) (lf 56630151028807) (lf 194621209362531) (lf 3539321)) (node (lf 32438747504683) (lf 7315529805) (lf 202317388120112) (lf 113261375242286))) (node (node (lf 13355901063) (lf 63225610002451) (lf 7852433429) (lf 3490079)) (node (lf 30238650327047) (lf 136351858458792) (lf 53332555816989) (lf 3490135)) (node (lf 123156108132508) (lf 963883583378350214) (lf 127008828350631) (lf 85771570872336)) (node (lf 102816082649227) (lf 12322848423588720623686) (lf 134156727894194) (lf 119859250413626))) (node (node (lf 86321394720907) (lf 1089973376486105234) (lf 47834326425623) (lf 3457327)) (node (lf 32437673631771) (lf 4094124085) (lf 123709890863261) (lf 3539297)) (node (lf 10847144907794660253702) (lf 14027399305) (lf 136904835670185) (lf 1490998)) (node (lf 12684992683) (lf 53331750412305) (lf 136355885252788) (lf 123159932829786))) (node (node (lf 25840603750407) (lf 12685058197) (lf 66526426882133) (lf 3506491)) (node (lf 121508719730829) (lf 4094107697) (lf 1843297) (lf 3408241)) (node (lf 3288670247) (lf 129207314784459) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 1360112928808026126) (lf 50033618231379) (lf 7852630077) (lf 1360112928808026126)))) (node (node (node (lf 9799024774) (lf 97318524526737) (lf 981902380739747986) (lf 3482023)) (node (lf 12013707411) (lf 101167352037526) (lf 12765570287955624935450) (lf 3195211)) (node (lf 1318945) (lf 56630151012359) (lf 16242229475) (lf 3391869)) (node (lf 58827831894059) (lf 14832738507) (lf 64329148555315) (lf 133052584837166))) (node (node (lf 109962438189190) (lf 102816619602099) (lf 14295916693) (lf 3227941)) (node (lf 100615985488019) (lf 1414163272303001642) (lf 6510321749) (lf 3391835)) (node (lf 160532187676712) (lf 5436416071) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 837765199746654346) (lf 114912858300615) (lf 8121131123) (lf 136351925076026))) (node (node (lf 112710479093899) (lf 4094074931) (lf 12617996332616565440534) (lf 3277107)) (node (lf 50029859659795) (lf 4094124085) (lf 995415378645057692) (lf 3359079)) (node (lf 127005338443943) (lf 50033081294923) (lf 136355079848104) (lf 1785946)) (node (lf 11879686285) (lf 6510223377) (lf 66528305946681) (lf 136354072559706))) (node (node (lf 81605370723237347941498886) (lf 1499191) (lf 66526963769429) (lf 3408193)) (node (lf 990895282853224588) (lf 175925887434800) (lf 12986944728738600452128) (lf 3506545)) (node (lf 11879653543) (lf 120410416439435) (lf 1941613) (lf 95668115193886)) (node (lf 11812593834) (lf 50033618214931) (lf 208914994790460) (lf 11812593834)))) (node (node (node (lf 4764852231) (lf 97318457376912) (lf 1744981) (lf 3244303)) (node (lf 14161436819) (lf 3825655849) (lf 120960977617098) (lf 3457359)) (node (lf 6509830175) (lf 127007486189767) (lf 56631493189671) (lf 3359103)) (node (lf 10994736874783114616842) (lf 15906513101) (lf 1666395641519816754) (lf 117659958689846))) (node (node (lf 5033287691) (lf 133603213615283) (lf 16443482325) (lf 3162407)) (node (lf 118208171532423) (lf 103916399648939) (lf 6510321693) (lf 3244381)) (node (lf 12081004712) (lf 7047094345) (lf 8121032807) (lf 123154966773776)) (node (lf 3288703019) (lf 13960339654) (lf 7852679221) (lf 126457662455886))) (node (node (lf 17043571204107) (lf 7852204085) (lf 118211661586583) (lf 3424567)) (node (lf 50031738707987) (lf 499757) (lf 6510338127) (lf 3309929)) (node (lf 100617059360903) (lf 50033081278475) (lf 1630362445917470794) (lf 1982578)) (node (lf 1433647) (lf 123709085573321) (lf 1693419988130136120) (lf 136354475212896))) (node (node (lf 792721505079361672) (lf 30239992635415) (lf 136903762043093) (lf 3522881)) (node (lf 18144022454287) (lf 1441184869865881632) (lf 15101304993) (lf 3424627)) (node (lf 12416589993) (lf 981897982156300426) (lf 893005) (lf 117658348077086)) (node (lf 3288719405) (lf 12470512451469814947858) (lf 2040033) (lf 3288719405)))) (node (node (node (lf 10134560903) (lf 63225610018867) (lf 6241853525) (lf 3359007)) (node (lf 1237015) (lf 8120639529) (lf 1810525) (lf 3277139)) (node (lf 88521357631633) (lf 127008023109831) (lf 1612345298024710182) (lf 3473791)) (node (lf 129204361732267) (lf 44535523139655) (lf 134706483716275) (lf 128655075131446))) (node (node (lf 11476770955) (lf 133602945163411) (lf 1761367) (lf 3244331)) (node (lf 963857191810515078) (lf 12617998506) (lf 123709890977949) (lf 3408225)) (node (lf 30239724199943) (lf 15638012103) (lf 8121032745) (lf 136349106503696)) (node (lf 3288702989) (lf 5436465229) (lf 136905641320661) (lf 119861129461846))) (node (node (lf 43433863553039) (lf 12148170901) (lf 118761685827734) (lf 3211577)) (node (lf 85837127663781805736280084) (lf 103916332548268) (lf 6376087583) (lf 3457387)) (node (lf 819750800968704134) (lf 12175328519691929477130) (lf 130307900137643) (lf 102265050841116)) (node (lf 25841409253391) (lf 123709085524113) (lf 16712016089) (lf 133056611369066))) (node (node (lf 936845490254913672) (lf 1396146124410372118) (lf 1117012018962530504) (lf 3227973)) (node (lf 10551960966121102983182) (lf 1745101) (lf 1013430876934635680) (lf 3375481)) (node (lf 15637881001) (lf 1679437) (lf 7315726385) (lf 128653464518686)) (node (lf 3288719377) (lf 118211795902611) (lf 3195139) (lf 3288719377))))) (node (node (node (node (lf 1138823) (lf 3288670225) (lf 120410953375891) (lf 3326211)) (node (lf 3422773267) (lf 101167352135846) (lf 50033349713947) (lf 3293511)) (node (lf 1310879) (lf 56630687899719) (lf 194621209395299) (lf 3187075)) (node (lf 58827026571307) (lf 5436448781) (lf 202317387923504) (lf 117659421818926))) (node (node (lf 13356032135) (lf 11289668611578937106450) (lf 14564368595) (lf 3522847)) (node (lf 47830836371463) (lf 1531963) (lf 6241869909) (lf 3539287)) (node (lf 123156108132496) (lf 1035941177416278150) (lf 127558852821190) (lf 86871082516496)) (node (lf 129205167055019) (lf 12322848423588720623630) (lf 134156727763122) (lf 123157785346106))) (node (node (lf 95117487743115) (lf 1089973376620322962) (lf 12617996333166656897094) (lf 3506479)) (node (lf 50029859676187) (lf 4094124077) (lf 1008927827197329612) (lf 3162467)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 136355080093896) (lf 1523770)) (node (lf 11611234445) (lf 5436465169) (lf 2039929) (lf 126458467762266))) (node (node (lf 43432789794823) (lf 16443220149) (lf 53332287348809) (lf 3522875)) (node (lf 846764701413179532) (lf 4094107681) (lf 53332555800657) (lf 3441009)) (node (lf 3825541159) (lf 120410282221707) (lf 129758144315562) (lf 128653330300956)) (node (lf 97318524510375) (lf 63227757764691) (lf 7852499005) (lf 97318524510375)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 1089988771796639890) (lf 3514795)) (node (lf 14161191059) (lf 100617260679318) (lf 12765570287405265141786) (lf 3244363)) (node (lf 2214846493) (lf 12027664488512367419398) (lf 16242262243) (lf 3416479)) (node (lf 58827026554891) (lf 15906480331) (lf 64329148424243) (lf 136351119769646))) (node (node (lf 1138699) (lf 100617462112403) (lf 14832836821) (lf 3260709)) (node (lf 118208171532435) (lf 1414163272303001626) (lf 53332555767837) (lf 3473755)) (node (lf 1417385) (lf 5973286983) (lf 127558852591782) (lf 113259361976336)) (node (lf 1053937981860438154) (lf 114363102478534) (lf 66528306159701) (lf 117661569302606))) (node (node (lf 112710479126669) (lf 7852171315) (lf 119311441748167) (lf 3309875)) (node (lf 32437673615371) (lf 4094124077) (lf 1008927826794610844) (lf 3424615)) (node (lf 100616656707719) (lf 58829174317131) (lf 1925227) (lf 1835104)) (node (lf 15906250925) (lf 101553310987325458780586000) (lf 66527500640313) (lf 126458870415456))) (node (node (lf 1187857) (lf 31339772796967) (lf 66526963769417) (lf 3440961)) (node (lf 990895282651824268) (lf 175925887434784) (lf 12986944728738332016672) (lf 3539313)) (node (lf 12416524455) (lf 129206509461643) (lf 893035) (lf 100066161770526)) (node (lf 11812593830) (lf 63227757748243) (lf 208914994659388) (lf 11812593830)))) (node (node (node (lf 2617434119) (lf 97318323159184) (lf 5973385299) (lf 3244315)) (node (lf 945853788350218387) (lf 8120639543) (lf 14765744338) (lf 3490127)) (node (lf 2214830097) (lf 113812943986823) (lf 1612345848116297798) (lf 3383707)) (node (lf 10994736881380184383498) (lf 15906611405) (lf 1666395641519685682) (lf 119858981978166))) (node (node (lf 2885902347) (lf 133602810945683) (lf 14832803989) (lf 3211559)) (node (lf 118209782210711) (lf 103366643826858) (lf 105180088500219139439820828) (lf 3342685)) (node (lf 1368103) (lf 7047159881) (lf 7047274569) (lf 126453501706256)) (node (lf 4094009387) (lf 13893189830) (lf 8121131093) (lf 128656685744206))) (node (node (lf 17043571204103) (lf 7852236853) (lf 118761685926086) (lf 3473719)) (node (lf 50031738707979) (lf 499741) (lf 6510338079) (lf 3342697)) (node (lf 127005875364007) (lf 58829174300683) (lf 1630362445917470762) (lf 2031736)) (node (lf 26941189349415) (lf 114912858284177) (lf 1693419987324829752) (lf 128658296356966))) (node (node (lf 936836693155217544) (lf 1396146674501828646) (lf 123709622509769) (lf 3547567)) (node (lf 18144022421519) (lf 178126521466952) (lf 15101272273) (lf 3309941)) (node (lf 11879653513) (lf 1053955576194228362) (lf 892973) (lf 119857371365406)) (node (lf 3288719405) (lf 12470512453668838203410) (lf 2031840) (lf 3288719405)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 7852466261) (lf 3408159)) (node (lf 30238650327059) (lf 11511308765289750364200) (lf 53332555817045) (lf 3342675)) (node (lf 123705863954589) (lf 118211393151111) (lf 128108608643271) (lf 3506559)) (node (lf 102815948431499) (lf 44535523139599) (lf 134706483585203) (lf 136351656640566))) (node (node (lf 13624254603) (lf 133603213598867) (lf 48934106587207) (lf 3309867)) (node (lf 963870386419851410) (lf 103366643826858) (lf 121510733455517) (lf 3440993)) (node (lf 56628540203047) (lf 13490512009) (lf 13282196222757367775272) (lf 1277980)) (node (lf 7315267629) (lf 53331750412361) (lf 136905641320629) (lf 123159664394326))) (node (node (lf 25840603750411) (lf 16443154611) (lf 118211594469526) (lf 3326265)) (node (lf 85837127663781805736280076) (lf 103916332548252) (lf 6376054863) (lf 3506539)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 129207851638955) (lf 113260167282716)) (node (lf 1360113478899417126) (lf 1008921229322191048) (lf 16712016057) (lf 136355146301546))) (node (node (lf 1204243) (lf 101717107957911) (lf 1117015867454554312) (lf 3293509)) (node (lf 10551960966121102950414) (lf 14228750536) (lf 1859683) (lf 3408249)) (node (lf 15637749897) (lf 5436448843) (lf 7315529777) (lf 133051511095326)) (node (lf 401455) (lf 133605361361107) (lf 3227907) (lf 401455))))) (node (node (node (node (lf 1204359) (lf 401449) (lf 133605092909203) (lf 3350935)) (node (lf 5570256915) (lf 101167352135830) (lf 12765570287955625001034) (lf 3342663)) (node (lf 10738720918) (lf 56630687948871) (lf 133606435250403) (lf 3219847)) (node (lf 58827831877675) (lf 7315628109) (lf 202317119488048) (lf 126455514972206))) (node (node (lf 891803995751907463) (lf 11289920813158069854226) (lf 14832804051) (lf 3178789)) (node (lf 47832447049751) (lf 33539064487963) (lf 6241869901) (lf 3211609)) (node (lf 123156108116112) (lf 1035945575462789254) (lf 127558852821158) (lf 95667175669776)) (node (lf 129204361715851) (lf 12322848423588720590862) (lf 133605831098546) (lf 126456320278586))) (node (node (lf 112709673787531) (lf 1482805) (lf 12617996333166656897046) (lf 3522863)) (node (lf 50031738724379) (lf 4094124061) (lf 1008927827197329564) (lf 3309923)) (node (lf 100617059377319) (lf 15638012041) (lf 136355080093864) (lf 1687630)) (node (lf 15906218155) (lf 6510223437) (lf 66528306077785) (lf 128657491050586))) (node (node (lf 43433863536647) (lf 16443154581) (lf 66526963769431) (lf 3350935)) (node (lf 990879889489035404) (lf 4094042145) (lf 12986944728738600517712) (lf 3457393)) (node (lf 3825606697) (lf 129206375243915) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 96768768688294) (lf 63228026200147) (lf 7315628093) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 97318457409704) (lf 1089990970819895442) (lf 3547567)) (node (lf 12013723795) (lf 1515577) (lf 121510733439179) (lf 3342667)) (node (lf 2214846481) (lf 12027736546106405347334) (lf 1892455) (lf 3473789)) (node (lf 58827831861259) (lf 13758980237) (lf 63228563054643) (lf 102266795671606))) (node (node (lf 1812062219) (lf 133602945179827) (lf 16443449557) (lf 3309861)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 6510321741) (lf 3490139)) (node (lf 1482921) (lf 7047028807) (lf 127008761233574) (lf 117657408552976)) (node (lf 1053944578930204810) (lf 114363102478534) (lf 66528306159669) (lf 119860592590926))) (node (node (lf 918828891648401546) (lf 4094107701) (lf 119311441748119) (lf 3326259)) (node (lf 50029859659787) (lf 4094124061) (lf 6510338139) (lf 3457383)) (node (lf 127005875314855) (lf 58829979623499) (lf 59930564976683) (lf 1884262)) (node (lf 12684992653) (lf 123709085573325) (lf 1693419988130267224) (lf 128657893703776))) (node (node (lf 114910844559501) (lf 31339772796951) (lf 12691900403601495457864) (lf 3473729)) (node (lf 1302559) (lf 175925887369248) (lf 15101305049) (lf 3359091)) (node (lf 11342766217) (lf 129207314768011) (lf 7315742797) (lf 102265185058846)) (node (lf 11745444006) (lf 63228026183699) (lf 208914457788476) (lf 11745444006)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 6241820755) (lf 3375389)) (node (lf 116560313360530) (lf 66524279136297) (lf 14765744330) (lf 3244369)) (node (lf 6509830173) (lf 127008023060679) (lf 1612345848116297766) (lf 3408255)) (node (lf 102816082665643) (lf 14832738445) (lf 1666395090623021106) (lf 123157516910646))) (node (node (lf 5033385995) (lf 102816619585683) (lf 16443416725) (lf 3309863)) (node (lf 118209782145159) (lf 103366643826858) (lf 123709890978005) (lf 3318163)) (node (lf 30239724216359) (lf 14027399367) (lf 7047274537) (lf 128652524994576)) (node (lf 7315234859) (lf 1712209) (lf 8121131061) (lf 133054732320846))) (node (node (lf 25840603766799) (lf 12416622771) (lf 972895731106496662) (lf 3506487)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 6376087639) (lf 3359083)) (node (lf 127005338427527) (lf 58829979607051) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 26941189349391) (lf 123709085573265) (lf 16712114393) (lf 133056342933606))) (node (node (lf 936845489248239752) (lf 1396146674501828630) (lf 136904298930391) (lf 3178821)) (node (lf 17044242358287) (lf 1679561) (lf 15101272225) (lf 3342709)) (node (lf 15637815465) (lf 1053962173263995018) (lf 130307900154029) (lf 123155906297886)) (node (lf 3288719401) (lf 120410953392339) (lf 3162371) (lf 3288719401)))) (node (node (node (lf 13355786375) (lf 32439284424723) (lf 5973385237) (lf 3440927)) (node (lf 47830836371475) (lf 136901614297269) (lf 53332555817037) (lf 3359063)) (node (lf 123705863954577) (lf 127007486173319) (lf 128108608643239) (lf 3539327)) (node (lf 129205167038635) (lf 44535523106831) (lf 133605898215603) (lf 113262180548666))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 48934106587159) (lf 3326251)) (node (lf 963870385950048390) (lf 12550815914) (lf 121510733389981) (lf 3490145)) (node (lf 56628003266567) (lf 14564335817) (lf 136904835915977) (lf 1294366)) (node (lf 7315365933) (lf 5436465225) (lf 136905641074869) (lf 128657222615126))) (node (node (lf 43432789794827) (lf 12685090997) (lf 1777753) (lf 3359035)) (node (lf 103914654638229) (lf 103916332482716) (lf 6376054815) (lf 3285391)) (node (lf 1035927981128999046) (lf 129206509478091) (lf 129758144512202) (lf 119857237147676)) (node (lf 1360113478899417102) (lf 1008921229187940496) (lf 1121530463204868280) (lf 136355683172466))) (node (node (lf 1812127763) (lf 101717107859607) (lf 1794139) (lf 3342661)) (node (lf 10551960965571011592206) (lf 1630279) (lf 63229100089443) (lf 3424633)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 7047094321) (lf 136350046027806)) (node (lf 3288719377) (lf 120410819158163) (lf 3260675) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9e10481fd0e4d 0x1f861e084d30745 0xec219fc33f05f9 0x1b2a3f1c3b5066e) (w 0x1f9633486cb8e2a 0x19a430dc7150c35 0x1fa638a86688fcf 0x19ca3f5c3d10761)) (q (w 0x183433846738c1e 0x1bfa3f6c62305e2 0x1c0437247ef8e02 0x82417846ff8dfe) (w 0x1fce06887a48fe3 0x19023fac5070a49 0x135427647f78e2a 0x14cc2e747f98226))) (q (q (w 0x1f1406887a68ff7 0x1ffe30d86b88ffb 0x1834400c71d0be1 0x17c2401c0fd0c46) (w 0x1ae2402c6110e26 0x1c5438948078e2a 0x17c4405c6b91013 0x197a407c4ed101b)) (q (w 0x182c367465f8e2a 0x1bea409c51b1023 0x1fec404c5f11012 0x19063f48640902b) (w 0xa1a40bc3690921 0xd042a54819851e 0x20760b8854a9037 0xecc40fc389067d)))) (q (q (q (w 0x208e38a86e09043 0xf5417e48258e26 0x1f8c193482787a2 0x183c3124829876a) (w 0x20ae0d281ee8c4b 0x4f40ee482d82a6 0x20c611c8286905f 0xbc2419c7f70dc1)) (q (w 0x20242e9483583fa 0x190c37486209013 0x7bc0b5815e906f 0x26c143415f83d6) (w 0x20ee06880fa9073 0xa12410c8210769 0x20f60a7852d02f6 0x1cca41fc18b03bd))) (q (q (w 0x161a420c113021e 0x55c29645cd8b9a 0x211611e800a9087 0x211e3dd831b0f89) (w 0x41a424c3d70765 0x1c14324484b823e 0x4ac11386270c93 0x213e05a8108909b)) (q (w 0xbaa428c29504e9 0x9842e148538592 0x16dc16585ea90ab 0x7e429d858290af) (w 0x7600e802a90b3 0x8fa42dc2c10571 0x197c334485d84ae 0x207e212881e90bf))))) (q (q (q (q (w 0x1acc33dc6f90cf5 0x149a359c4b505ea 0x1f9c07e486182aa 0x68c005486385de) (w 0xae415d823710cb 0x21a636086be90cf 0x1ba4349486b8ce2 0x1a5636086948d27)) (q (w 0x182432946458c8a 0x194e3ff84ea8c13 0x1ffe385870d0cd5 0x135c3ba486d85de) (w 0x21c638a86a890df 0x1c3433048738d72 0x19fa43ac61d0cc3 0x21de31882f50c0e))) (q (q (w 0xeb243cc3d305f9 0x12e443c487b8636 0x21f6202800a90f3 0x115238cc7190be1) (w 0x182c321487f8806 0x220e14782789103 0x1942442c3cf05f9 0x222633488878e2a)) (q (w 0x85c156488b84f2 0x9e43068656911b 0x1c0435046578c46 0x1a7e38a869e8d43) (w 0x1c6a447c6090c3d 0x190e2f886430dd2 0x183c323489183c2 0x224e0cc81ea8c8f)))) (q (q (q (w 0x1e7244ac1550519 0x1e4e3cb879308ce 0x188a44bc70d0e15 0xa543e946238c1a) (w 0x1c1c31448998f2e 0x13aa32dc12b0cb6 0x192a306c60d0d7e 0x180631682290c02)) (q (w 0x18c2316c67705e9 0x19fc303c12b0c0e 0x125a128c2f504a2 0x18a4095463186d6) (w 0x226e22983b48c53 0x1fdc35c489d8932 0x228643582ee913f 0x1592451c40508b1))) (q (q (w 0x8e43a948a5834a 0x22a61b5800a914f 0x2a455c4d30e8d 0x141c2b048ad846e) (w 0x1a4638a8690915f 0x1c3435548b18d72 0x22d628385a69167 0x188245bc58f0a35)) (q (w 0x137c3c248b98d26 0x13843b547858ed6 0x21bc3b9476b8f06 0x137c26d87ba90df) (w 0xdac248486f90de 0x22f60aa852c9177 0xfc45fc15503dd 0x23061d983b1064e)))))) (q (q (q (q (q (w 0x230e3eb83e90f89 0x17c417787e90e25 0x1462462c2d50fd3 0x13843dc48c78a66) (w 0x1fb407e48c98efe 0x196e32d829c8fdb 0x1df4465c4ff0ef5 0x233e27f87ce919b)) (q (w 0x158a468c1a303d5 0x158e1af819b0aee 0x1d8a469c3fb08b1 0x23563d387790186) (w 0x1b9a38ec6c10e39 0x12a43e148d78c16 0xe4c2bc48d98ec2 0xbe417d83de91b7))) (q (q (w 0x237e38a86d691bb 0x1bca470c31f0765 0xe241bb46f38e02 0x208e41186d691c7) (w 0x19a4377c7150ddd 0x12641c583748e2b 0x8dc15c48e5892a 0x23a63ff82ec91cf)) (q (w 0x4f43e248eb8bda 0x135439f48ed8f2a 0x23c646f870891df 0x1752477c8ef0e99) (w 0x2b400548f38df6 0xae247bc0b311eb 0x1bf247cc25704be 0x17442f486fd912e)))) (q (q (q (w 0x23f60e0813291f7 0x23fe176885f0559 0x7bc0cb81730265 0x70c0d6490183da) (w 0x17da481c2b9057e 0xc31389058e0a 0x6140c689078256 0x6362d5877e830b)) (q (w 0x1f72378c70d0de1 0x19041774909852a 0x17dc001464183be 0x2ac00545f78bf2) (w 0x1b5c2aa45f98162 0x225c37146d78c22 0x243601183b29217 0x6ba487c5ab0b29))) (q (q (w 0x24460f781ed0382 0x1e32489c2950ea9 0x1d3248ac7ab0316 0x133c3a548ab9156) (w 0x246612c8240922f 0x115a48bc9170e99 0x183c332445785fe 0x19962d585ec8c1f)) (q (w 0x146a48dc09b0211 0x182c32a451b827a 0x24761b483b48cab 0x175248fc29505e1) (w 0x182c33749218a66 0x1ba436d460b8dce 0x70c0e481ea8dcf 0x24960b581ea9247))))) (q (q (q (q (w 0xab232ac6550d9d 0x1c3436c46cf8442 0x249e12c823e8db3 0xaaa494c4ff0ab1) (w 0x20cc0ef492b8c1e 0x19dc38286989067 0x1a2638286888d33 0x21e2496c4df0e7d)) (q (w 0x15b42f74879896e 0x24c62e185a2925f 0xbf2499c0210211 0x117422c831108e2) (w 0x116419c8324926b 0xc4422d493788ba 0x100c24c493988ea 0x24f62b685849277))) (q (q (w 0xa1a366c7010d99 0xc6c1da47018486 0x250625c82fc927f 0xbf24a1c42d05f9) (w 0x4c410a494586ba 0x207e40f845a928f 0x2526238847505f9 0xbf24a5c31d08b9)) (q (w 0x12dc4a0494d884e 0x84c0968210929f 0x84e27981048423 0x9e24a8c3ab08a9) (w 0x7ba32ac5190caa 0x1b9c2ab4953834e 0x22161e9888492ab 0x572419c8330b09)))) (q (q (q (w 0xa344abc28702da 0x1d1c26c874a92b3 0x184438485ee92b7 0xc482867692bb) (w 0x87c483467785ea 0x9942e149058432 0x258611c828c92bf 0x1d2a4b1c28f0509)) (q (w 0xf6c17e496589ae 0x1d1c26e874892cf 0x25ae11c82be92d3 0x1e2a43bc8770255) (w 0x9e411087d7027a 0x19a4308865104ee 0x25943a4461185e2 0x25b609e874e8ca3))) (q (q (w 0x17ba4b7c27b0e82 0x4124b8c56d0952 0x24405f4973823e 0x25de19c832292eb) (w 0x1322450c8a109d1 0x13b2263c4c705f6 0x1b0437544c98796 0x25e60b681328dd7)) (q (w 0x16824bdc40308b1 0xff424a897d8866 0x1e0402b872892ff 0x1806300812a8f03) (w 0x2bc4c0c0b70015 0x261621785c29307 0x261e0f881eb0e4d 0x262624c838b0929))))))) (q (q (q (q (q (q (w 0x142a4c5c2390b4d 0x1c3430e498d8a46 0x26462d58808931f 0x1c5a406c80d09d1) (w 0x17c424389939166 0x265e26784a1132b 0x26661a583530ced 0x266e1a083370a59)) (q (w 0x1aa24cec2d505d9 0x154a354c48712ba 0xcf4015495d8ada 0x34407c433d803e) (w 0x1aae4c786aa933f 0xf3417a867b0d2d 0xfac1f18676879b 0xd44062848a8cf7))) (q (q (w 0x1b6c37486ac8d2f 0x1b6e1a88559090e 0x52c00581990265 0x99415b46e982ae) (w 0x30c07c498f84ba 0x268e08d81049343 0x269617e83f706e5 0x7ba4d3c31b08b9)) (q (w 0x199c3474925924a 0x26a600183590c0a 0x160a35fc6eb0d7d 0x8e42d146eb840e) (w 0x1c1c353846e9357 0x16024d6c2f50cf2 0x1baa4d7c5350792 0x85c2d246eb8a76)))) (q (q (q (w 0x26ce44782769363 0x1a8a4dac1a912d5 0x112438ec5f10e3a 0x26e638b85f0936f) (w 0x20324ddc1c70355 0x128440649bd8966 0x1c2c3868716937f 0x1c362f4870b8be2)) (q (w 0x17aa33fc67f05e9 0x1ffc2f747178e12 0x15e40e385689383 0x1c4c40384e69387) (w 0x1a8e36086a28e27 0x2112403c0a7136d 0x240d549b78352 0x183c38f49c5847e))) (q (q (w 0x27262f882b1138f 0x19624e5c10b0209 0x9dc38f86598cea 0x8c22c46758be2) (w 0x4c42bc49cd88aa 0x27341928454939f 0x274e1e0858493a3 0xa14143802102b9)) (q (w 0x275e05380f893ab 0x4ca412c8250be1 0x14cc28a49d98542 0x2776048828693b7) (w 0x149a4efc0230519 0x278e2a089e1829e 0x27962de822f0b45 0x279e29380250645))))) (q (q (q (q (w 0xc7c29749e98a4a 0x149440e852e93d7 0xac606882b0903b 0x12424f6c35f0761) (w 0x15224f7c3630972 0x8bc2d249f182e2 0xcc1ad49f38b7a 0x19f633e82f493eb)) (q (w 0x170a4fbc4db0be1 0x27e62d085a704ba 0x17c237ac6f50b71 0xf8c4cc47138e26) (w 0x1a6417a49fb87d6 0x1abe36086ae8d33 0xdca4e3c9c70be1 0x29c13b49fd800a))) (q (q (w 0x280623889d093ff 0xdca501c5f9020d 0x28162b0855f007e 0x13aa4e3c9c70559) (w 0x202e25089f71016 0x264e2f889930911 0x1f8240bc4b7102d 0x23c00547e1860e)) (q (w 0x281e18d845493ef 0x72504c9f708b1 0x10cc4af401d82de 0x267e26d899e9417) (w 0x202a4dfc4cf137d 0x180c001480b89aa 0x181630280028c07 0xa2fdc5fb0005)))) (q (q (q (w 0x17fc00145fd8bfa 0x17fe313812a8007 0x4aa313c62b0255 0x19e417a412b8c5e) (w 0x18ae38f85f085eb 0x18622f8c71b0be1 0x1c1436246198d82 0x19e638286808c5f)) (q (w 0x18e2319c7050c65 0x1c1c34546398e0a 0x17ee38385fa8d03 0xbd2314c7070c51) (w 0x1be42fe42f58e0e 0x189e37c86268bfb 0x1a12001c6df0005 0x1adc30146858d6e))) (q (q (w 0x19f635b867c8c07 0x193a31fc6670c7d 0x199c32e464f8cce 0x181633386048cbb) (w 0x2302333c4df13ad 0x137c403468b800a 0x11a4231867c8d6f 0x1b1617f83ac8d83)) (q (w 0x123422580f70751 0x17c445986a10d26 0x4ca36fc9b90e32 0x9f442e46f98b7a) (w 0x17ac17185d08e0b 0x235c44b86fb0b06 0x1c1e2f889b9100a 0x256238dc2c705d9)))))) (q (q (q (q (q (w 0x240a38fc0070122 0x201433448078012 0x2306412858490bb 0x19324ebc60b0b09) (w 0xd9424b464d8c06 0x28361ae83b086cb 0x169a4bec42712f9 0x1812507c5a30852)) (q (w 0x284e0528a11813e 0xb4c3034a1581fa 0xc241808676942f 0x286e27e881c9433) (w 0x257250ec0910815 0x24c2054a1f89fa 0x275e4eb82ee9443 0x1a72511c85d05e1))) (q (q (w 0xf842d24a258c0a 0x28a60c38876944f 0x230240cc2171031 0xc8422e48c18ada) (w 0x200431180f89457 0xfbe1f78998945b 0x1aa2517c7090bd9 0xbb2354c56d06a2)) (q (w 0x19cc179485d90ba 0x71c2bc42f38e22 0x28ce04d845a9463 0x266241cc2171071) (w 0x207251ac3090602 0x15cc43b4a37863e 0x20942c04a398aea 0x28f62b685809477)))) (q (q (q (w 0x1a1e3028687061d 0x25c251fc3e108b1 0x1c7a436c2d510da 0x85c15c471f8126) (w 0x290634c83f292e3 0x1c4a4cac3511329 0x15b42f44a438782 0x1154048840e948b)) (q (w 0x13f42c94a4788b6 0x292e18b85249493 0x157a526c50713f1 0xdfc1d14a4f8a0e) (w 0x3c3024a518702 0x294e1d383a30066 0x2a524c2171491 0x27d41d14a558122))) (q (q (w 0x2dc51549f5874e 0x295e17f845a9457 0x115236ac6070da9 0xdbc24b4a59862e) (w 0x297631b814294b7 0x149a52fca5b0015 0x2972530c52f0676 0xe2c5024a5d8c06)) (q (w 0x116a531c507149e 0x246415d4a658642 0xbf2533c2bf1233 0x194c07c4a698632) (w 0x29ae33482f08ca7 0x214a536c1a90575 0x1fa2537c2070536 0x2944cc4a718592))))) (q (q (q (q (w 0x29d6183844494e7 0x103453bc093100d 0xa6c10382ea94f3 0x17b42db85b51472) (w 0x67c2bc4a7b8bde 0x160253ec5690abe 0x291a53fc3bb0ae6 0x28fa540c2f9062e)) (q (w 0xd2424b4a3f8136 0x2a1628085909507 0x25e2543c375092d 0x8e41424a8984be) (w 0x2a36059800a9517 0x12fe25f84bd05f9 0x157c2b483951461 0x189c31d81929463))) (q (q (w 0x299231dc1b30327 0x1a243164a8f8166 0xc6422d4a9193ea 0x183630688008633) (w 0x149c292802502b5 0xa2c12b82429527 0x27c2254a95851a 0x11cc17e4a9787da)) (q (w 0x14fc2924a9988f2 0x292e29f8a4a9537 0x139a54ec0b714c9 0x27a254fc4ab08c2) (w 0xcfa4f4c5250672 0xbb219fc42d0722 0x101424a4aa18592 0x2a9616482ee9547)))) (q (q (q (w 0x17ba553c6030c6d 0x18143474aa98afa 0x27d402f80651557 0x2ab61838a97074e) (w 0x2abe2ff86390321 0x2ac638c86f30b21 0x2a559c5310a49 0x8dc14648e791ce)) (q (w 0x2ade13285c0956b 0xfba55cc8df12b9 0x8ac09943ef87ce 0x1c741f48a749577) (w 0x29d620485a68e3b 0xbf255ec44f050d 0x8e415c4abf8722 0x2b0e1e08a3c9583))) (q (q (w 0x2b162de82330b49 0xd6a563c8110a29 0x28842d14aab9556 0x141c5254a218b42) (w 0x2b2e00280b89593 0x1492566ca31092d 0xd7c17e4acf8636 0x2b4e18e83b295a3)) (q (w 0x1a26316868906b1 0x16a456ac28f0bbd 0x2b661b48acc95af 0x125a56dc2650571) (w 0x5c1874add897e 0x291a00bc447088a 0xec256fc2f90622 0xc4c1d64ae186da)))))))) (q (q (q (q (q (q (q (w 0x2b961b4849695c7 0xbd400c86830619 0x81c30340198a2e 0x29c07e430d8406) (w 0x2b9e124884c8d07 0xec2574c44f0bbd 0x19f437a4aeb8692 0x2bb61c589428deb)) (q (w 0x2bbe12a841d0de9 0x2bc620380af08b1 0xfe4579c5bb0b41 0x17bc57785e895eb) (w 0x2bde1af87ea95df 0x116257cc35f0759 0xc6c1d94afb880e 0x2bfe053899e95fb))) (q (q (w 0x2532580c23d057d 0x192c112494d8716 0x2c1610b85969607 0x27aa583c3ff0929) (w 0x102424a4b0982b2 0x56418f852c9617 0x116c0488a06961b 0xd1440e4b0f8636)) (q (w 0xc4c54d4b118a4a 0x2c4e1c982fc9537 0x13b42ea857f05e1 0x201443487ef0cd2) (w 0xeca2bfc8010e32 0xfa42234b15862a 0x2c661f48444962f 0x2c6e188840708a9)))) (q (q (q (w 0xa1258ec8450571 0x193c33f4b1f842e 0x2c8630782ae8c9f 0x28e2591c3291471) (w 0x13a592c5b70b6a 0x141c40e4b27871e 0x273e4e785c29653 0x1422595c02114a9)) (q (w 0x2cb60d281ed02ae 0x116a597c0b30211 0x18e40ca4b31863a 0x107c1284b338bfe) (w 0x36c0b381bb070a 0x12cc45040dd81ba 0x69415f41bb85aa 0xe16283856884a3))) (q (q (w 0x107e1da83d106ed 0xc7422d84251041 0x14ec51c48a19296 0x27045524b358a72) (w 0x2cde0d482be9383 0x4ca59cc60b1279 0x2cf616c8b3b85ae 0x2cfe06480cd0c09)) (q (w 0x2d0614c82d105d9 0xb4417682530bd9 0x7cc0fb85fe9687 0x32c0678602968b) (w 0x130c26082fc968f 0x7cc0fb812a9693 0x2d3612c82be9697 0xb543ac4b4f8576))))) (q (q (q (q (w 0x13f45594b518986 0x10bc21285a09567 0x102a5a9c507085f 0xcc4d44b55884a) (w 0x2d6601281ee96af 0x25024c6c5891319 0x52c2934941885a 0x2d7608e810496b7)) (q (w 0xdca50ec4251439 0xae25afc561071a 0x5d419e4b61847a 0x270a19ec07500f2) (w 0xbf24e1ca4f0a0e 0x141c5a989e9068a 0x8cc2de85a296c7 0x2d9e2e385e896cb))) (q (q (w 0x39c07481cf009d 0x2da618982fc809f 0x145a5b5c1350a5d 0x8842c94b6d8d9a) (w 0x2dc62d485de96df 0x116a313c6270d19 0x77a346c4551656 0x9641704b738c8e)) (q (w 0xbc25bbc1c916eb 0x109c55f488b9116 0x8fa55fc499092e 0x2de62d385a104ba) (w 0xed4471c8e30765 0x71e0e3813296f7 0x40a40fc81f0765 0x101449b4b7d815a)))) (q (q (q (w 0x2e0620185a696ff 0x100c2d0825d0b4d 0x2e0e0da890684bb 0x100c12e823f0b4d) (w 0x2e1e0d18a66970b 0x2e261048b391549 0x2afa5c5c1550515 0x114c24c4b8d866e)) (q (w 0xc6c01f815e971f 0x56a5c8c3b30762 0x2e4e292852f02e2 0x116a5cac0b3020d) (w 0x2e5e18e894b084a 0x26ee2b489bb0abd 0x14ba5ccc3450a59 0x2e341d84b9b8636))) (q (q (w 0xc5c17e4b8d876a 0x4bc0b68700973b 0x17fa380ca9502ba 0x15ac2b34b9f8c72) (w 0x2e861c883de8acf 0x22725d1c6f10b29 0x191c0ee489d86d6 0x2c44e8916974b)) (q (w 0x227647780ad0166 0x42248bc22104e9 0x269a44ec8ef113a 0x207e18d893f103e) (w 0x22aa477c31b0a59 0x7442bc489d913a 0x295e22f8a569157 0x1d225d3c31708b5)))))) (q (q (q (q (q (w 0x42244ec4d1113a 0x8c2974ba98122 0x1400480be9757 0x10342138496975b) (w 0x22743a64baf8932 0x2ec61db8aea913b 0xa2c14280b113ed 0x1bf637e85ea9767)) (q (w 0x16925dac13d0f99 0xb2c1554bb78122 0xc4c5cc42cb8432 0x2eee19d83269773) (w 0xc9a5dec56d0bd5 0x13fc2c94bbf8672 0x15841c685689783 0x16c03487249787))) (q (q (w 0x1dc402b872c978b 0x26fc3d74bc5978a 0xc1c1d34bc78f62 0x2f2e1e285869793) (w 0x200a5e6c64303c5 0x4f44484bcf80d2 0x2ed65da87969123 0x125a5e8c0a7088d)) (q (w 0x1d2a5e9c3630972 0xf2c3904bd58942 0x2f661e083a497af 0x2f0c2b088ab0575) (w 0x24ae495862a9157 0x180c31e4bdb8592 0x24ba5efc19117bb 0xb5408a84a905e6)))) (q (q (q (w 0x1bf637e85d085e7 0x21525f0c1970265 0xc8a42ac5a3141e 0x141c2974be394c2) (w 0x2f9e283852697cb 0x102a5f4c2ff0a5d 0x66c4884beb884e 0x248c15d4bed83de)) (q (w 0x7b43a04bef832e 0x2fce5f6813297e3 0x2fd630386c90a05 0x24da5fbc3510745) (w 0x5b40f64bf9880e 0x54c1464bfb82e6 0x23d647a810897fb 0xbf25ffc15303dd))) (q (q (w 0x12cc3af43fb87f6 0x16ac3db4c018942 0x30162d587389807 0x23f2603c42f13f1) (w 0xc1c3c84c0982e6 0x303627f87989817 0x15a24bcc8f912f1 0x16a45134c0f834a)) (q (w 0xbdc17c84ca944f 0x236660088d89823 0x2e2609c56d0ef5 0x7b260ac459139a) (w 0x5240f64c1782ae 0x259e1ec89669833 0x157a60dc02103d9 0x13aa60ec561007e))))) (q (q (q (q (w 0x14cc2c14c1f8782 0x122a611c1fd1843 0x1c1924c2586a2 0x28ea613c40f148e) (w 0x62c2aa4a3b8ada 0x30ae25087749853 0x30b61a283390fe9 0x2a4a617c5410a4d)) (q (w 0x4b40cd8c318a96 0xc8c003840a9867 0x30d632281e08647 0xb7a61bc3d70761) (w 0x17c216ec2dd0262 0x1d3216fc4ff1026 0x204e3a4875508ce 0x30e622a833b13a1))) (q (q (w 0x90a1acc62706b1 0x90e1458285011e 0x7b2313c1a703d5 0x1f8a61dc17702e2) (w 0x27da61ec2f706ee 0x30fe15c82bb0346 0x310624d849511b1 0x210439281190eed)) (q (w 0x310e1e087909083 0x142622c38f01d5 0x1a43c84c47807a 0x19fc02e86049893) (w 0x250623a89409897 0x2ada50ec44f1439 0xf45934ab78866 0x2f4626f8bd0964f)))) (q (q (q (w 0x2ff258bc4d7162d 0x136434b4bfd816e 0x13462688a9e8d2f 0x2a5a41dc4db1075) (w 0x137c3414a9789be 0x1c7626c871c8d07 0x6ea54fc0051721 0x136436d41bb822e)) (q (w 0x285626f8a148db7 0x2ab236fc4e10dbd 0x1c0604aad89c2 0x135c58c40bd817a) (w 0x2c662698bd88183 0x2e1a5c8c4d3183d 0x134c5214b878012 0x265626c89949487))) (q (q (w 0x1aa179c20905e5 0x24c25ecc5fd0c26 0x54c54a4931941e 0x313624d8494983f) (w 0x279e3fa850713cd 0x4ca627c1bf10ed 0x13fc28b4c519876 0x31561b48b8c98a7)) (q (w 0x146243bc56f10ed 0x1b242824c57860e 0x276614f89d898b3 0x316e055823b0519) (w 0xc9a62ec56d0aa9 0x20a261ecb7b187a 0x29842a54c5f807e 0x2ac0844c618a4e))))))) (q (q (q (q (q (q (w 0xfc0d54c638016 0x14f2632c5610abe 0x54c00546d58daa 0x17e40844bb39766) (w 0x1ccc1e287b098cf 0x15845e1857898d3 0x1f5429987dc98d7 0x2f8e5f1852e98db)) (q (w 0x31be002836d1051 0x15941d881cd11b5 0x31c61b58b8c91b7 0x1f443e18b170f79) (w 0x31ce1a885588f7b 0x21521a3c3470055 0x130c4a44c758472 0x31e601180ba98ef))) (q (q (w 0x2aba63dc4290b81 0x16ac3ce4c7d836a 0x320629985d098ff 0x15ac2b688a50f35) (w 0x32160d281ea9907 0x2732643c4030b41 0xdbc24c4c898806 0x24bc485893c9917)) (q (w 0xaec16c8aba9217 0x8c1454c8d857e 0x2a2c0108286991f 0x2aec1434c918472) (w 0x19fa649c021029a 0xce44a14c95861a 0x14b24a1c45908ba 0xeba64bc5090642)))) (q (q (q (w 0x8ac2e04c99862a 0x248c15b45c18472 0x326e11b82b69247 0x158264ec6f10b25) (w 0x1c920e6cc6b039a 0x2bc1434c9f83fe 0x328e0aa82849943 0x1992652c3e11899)) (q (w 0x289c2f64ca78e16 0x1abc3848a278912 0x1dc2654c801100a 0x20145174cab860e) (w 0x2cd423485ce945f 0x2d45c54cad9472 0x32c61108276995f 0xea256dcadb1355))) (q (q (w 0x2a659c8010d2a 0x17cc3aa4b0f961e 0x32de2f9889c996b 0x1cfc65cc2131139) (w 0x32f63a484df1977 0xeb265fc56d0ea1 0xc444a48455091e 0x227425c84b705fa)) (q (w 0x136c65d4cbd997a 0x22742788cbd0e96 0x1384109873e9977 0x32ee44e8cbb0e8e) (w 0x32f63d9813d0f21 0x1d7a660c22d0509 0x3ec41d8cc38186 0x331e0538742998b))))) (q (q (q (q (w 0x1f0a664c4ff0f89 0x330a665c7b106a2 0x29c3a44cc381a2 0x195609e8654999b) (w 0x333e06380d10ead 0x155a666cccd0e85 0x227c0ef4cd18db2 0x334e02b8720913f)) (q (w 0x19160ef86450749 0x1f625d2cba50c55 0x125266ac79d027a 0x335e20189891286) (w 0xd1619d834510fd 0x23c005836b1871 0x322443f85a50a3a 0xbf4576843312fa))) (q (q (w 0x262466b893b068a 0x9e21a2c403092a 0xc45c14c39814e 0x26aa66cc1e103ba) (w 0xbba66dcc750bb2 0x2c40844cdd83fa 0x3386649828a99bf 0xa1a671c21f04f5)) (q (w 0x2eda672c23b176e 0x94c0954bb793ee 0x1a43d84ce782ca 0x39402684c499d3) (w 0x1a8c3de4ceb81d2 0xc1c1a887d499db 0x30a2677c3a7074a 0x5d41074c298ada)))) (q (q (q (w 0x288a678c07900ea 0x8e42d24a23852a 0x33d6047845899e7 0xf144604cf78126) (w 0x33ee24d80ea99f3 0x1dca67ec9250e81 0x12ac33e4cff80ae 0x285e1688a169a03)) (q (w 0x29d2681c30d0ded 0xc40ca4d05847a 0x2aa6554860c9a0f 0x3426105820d0265) (w 0x342e25784ab0cfd 0x340e1298d030b71 0x782686c36f0ad1 0x263a683c1dd1a0e))) (q (q (w 0x2a2c4988b2b0352 0x26ac11c898b1062 0x12bc680498f98ea 0x343e2c482429a03) (w 0x2fd2688c6c70a05 0x27aa5fac5ab0b6e 0x5540f649eb82ae 0x1b560b486d49a27)) (q (w 0x7740ef80110289 0x345e11882b89a2b 0x55463081771a25 0x6c40994d1990c2) (w 0x347600a81429a37 0x347e2938c3b18c1 0x248a5b3cb6709cd 0x17242f549238346)))))) (q (q (q (q (q (w 0x178c2c14d218b06 0x18cc68a4d238ba2 0x4f428b4d158bfe 0x1b9c2aa4d258a66) (w 0x34a625084ea9a4f 0x14bc5f1817b191d 0x7b2695c52718c2 0xdac5954d2d82a6)) (q (w 0x34c61b583b09a5f 0x30ba699c0cd0bed 0x34d62838c2f8296 0x2f2a590cb210c55) (w 0x283c2054d378412 0x22cc5134d398b4e 0xf3c5064a27912e 0x3406680812a941b))) (q (q (w 0x17da694c3cb1a51 0x6040f44d3b8146 0x344250865283d3 0xf1c64a44d589aa) (w 0x325631985fe8ca7 0x2e863f18ba10761 0xa5e14b813704e9 0x34f6064821f1391)) (q (w 0x34fe0f180f704f5 0x4ec6a0c137120d 0xaac06682cd1a7e 0x191c1658d3d1392) (w 0x34f6315860f0cb2 0x160a699c0c91a65 0x34cc2ff4d3f8ada 0x34ee04e8d3a9a87)))) (q (q (q (w 0x17b26a2c46d09cd 0x62c4954d478942 0x14042d785929257 0x180a6a4c6c70256) (w 0x7726a5c06300ba 0xccc29e4d4d8306 0x6e40df85850b06 0x353e41b81de8373)) (q (w 0x289e25080d1144d 0xa1a6a8c065167d 0x141c5f1485590aa 0x3444468a269aa7) (w 0x289e19489ac911b 0xabc155808515cd 0xc0c1de83a29aab 0xd6e347867f06b6))) (q (q (w 0x2782347c4ff0b2d 0xd241d749e182f6 0x26e436c85589aaf 0x97c1424d5989fe) (w 0xc0c28a425984b2 0x356e0fe8a7084bf 0x90a6aec0691075 0x16ac3b34d5f828e)) (q (w 0x35861f4890e8ecf 0x4aa326c64d0451 0x68c15d4d63968e 0xafc0e182e09acb) (w 0x185406b4d678572 0x7645f840d78bfa 0x193230ac1f1026a 0x814178464d810a))))) (q (q (q (q (w 0x29c4d986669ad3 0x35ae01d80ec9367 0x1d722bbc5770ac9 0xc1c28d4d6d85aa) (w 0x35c614885fe9adf 0x35a6b9c293142d 0x15da6bac05f00ca 0xf043964577833e)) (q (w 0x15042964d778796 0x35ee21985c09af3 0x28ba6bec0591005 0x82c0f54a2f8942) (w 0x1db26c0c1971aff 0x244c3a14c499892 0x3336666873e9b07 0x7b26c2c06901f9))) (q (q (w 0x1fa26c3c20d028e 0x10fc2444d8983fa 0x20942c34d8b8d5e 0x312e0318c4a904b) (w 0x28b26c6c15114c1 0x362e40688011b16 0x363e0fd805b0c81 0x364639d82950e51)) (q (w 0x2e424e9c1fd13a5 0x1cc26c9c9d30d7e 0x21ac41a4d958942 0x12b433f4d979722) (w 0x3446c544ad8962 0x362e0688a2c8963 0x30d609e8c351791 0x271a6cccbdd0329)))) (q (q (q (w 0x53c1214d9b842e 0x188c0eb883a8487 0xb244008a711642 0x29c3ca41d781a2) (w 0x32c33b4d9d8f76 0x3686196830e9b3f 0x1834459837d0915 0x3ea6d1c49f1372)) (q (w 0x67c2b04da5968e 0x36a650b8d0a9b4f 0x1e3a6d5c2d50ed1 0x24543ee4dad81a2) (w 0x36be19986f4922b 0x19326d8c1fd1445 0x13f45f44db38496 0x36d60b6852697d3))) (q (q (w 0x35126dbc221138d 0xfbc2444d45877a 0x4f462b43ef8916 0x36e62b687b498af) (w 0x36ee3c882950f71 0x36f611083e90b2d 0x180a6dfc4a10f8d 0x14ba6e0c0d301aa)) (q (w 0xf9433b415182a2 0xac60c582b09b87 0x371606783570919 0x31826e3c13d18a5) (w 0x1a43b7415b82b6 0x4d40bf4dc98f3e 0x6042b588329b97 0x3736089873e9067))))))))) (q (q (q (q (q (q (q (q (w 0x1d1a6e7c4b30eb9 0xf043a34dd180d2 0x17ba6eac4eb1ba7 0x10d404b4dd79b72) (w 0x263a21ac0e501d6 0xf04407498f8a0e 0x376e588845a9bb3 0x15c39880d10e55)) (q (w 0x376a6eec0fd01f2 0x206c1d94ddb8636 0x2a04697887a9bbf 0x2c4440e881b140e) (w 0x34be630831b159e 0x1c7c54a80250e01 0x4bc121470188b6 0x378618d845a8487))) (q (q (w 0x23ca6f1c1a90ad1 0x379629988f3900a 0x1e8a6f3c31b1041 0x5726f4c75b018a) (w 0x14cc412415d804a 0x1f542d58bbc904b 0xf2c49e47d78fae 0x37ae2b6870c977b)) (q (w 0xaea6f6c4ff0ea1 0x5dc2934def833e 0xd8c5664df1829e 0xedc1d98d769be7) (w 0x37de05a81069beb 0xaa6fcc0b1020d 0xd0e03980790686 0x1c9a1a3c17d068d)))) (q (q (q (w 0xb5c68b4dfb83a6 0x137626e8bc89a2f 0x37125e4c4d917ed 0x23c15c4bf789b6) (w 0x2b6e1158ada9b8b 0x34a25dbc007176d 0x135c6774d29899e 0x4a609481b889af)) (q (w 0x32ca0dcc4e1179d 0x133c4464bcf89b2 0x32ce28385a0911b 0x3092677c4d31a89) (w 0x133c5174c2589b2 0xfbe26c83ee899f 0x2a1a1adc4d306b5 0x2394206842705f6))) (q (q (w 0x136609a828289a7 0x1c4a0e0c1c10359 0x15b43e747139aee 0x2a1e6558778945f) (w 0x112458b83070f89 0x7460e88c6a9957 0x1bfe61086ff0ff5 0x1e92635c15518c1)) (q (w 0x2c0a3d0c7a108ce 0xb3c3eb4b038006 0x351663587408faf 0x19fa689cd130e81) (w 0x93c63e4dfd8b6a 0x17ac2e881650072 0x1fbc28b85530aaa 0x1b9436588df112e))))) (q (q (q (q (w 0x16ac2c186e10dc6 0x1e24299856d09fe 0x1b8e3c687870f16 0x28ca372cca10015) (w 0x1f5c3b1478785fe 0xfe44e847898f4e 0x27bc4a489d08f17 0x4bc6af47d78806)) (q (w 0x376c0b88d2e9467 0x1242697cacf1736 0x30c1564d5f8806 0x296417e4ddb859e) (w 0x37fe4be89f894b3 0x40a24e01892a 0x516314884d0c6a 0x1eaa701cd870265))) (q (q (w 0x5fc09947a18f42 0x381e09a89109c0b 0x1322704c2371941 0x27dc14544c98222) (w 0xfc0f54e0b850a 0x2a8c0054e0d8762 0x228e05788a29547 0x26d42848adb1261)) (q (w 0x255c4b04e0f8472 0x138c2fa49578472 0x8dc05789589c23 0xdb446d81ea92b3) (w 0x24c54a48db834e 0xb043204a95851a 0x384e15f82b90302 0x313e14d8299189d)))) (q (q (q (w 0x1d2a492c9250265 0x69c6864e15933e 0x385e1fc85a49a1b 0xafa70cc0af1569) (w 0x44c3ab4e1b846e 0x44c3b84e1d822e 0x388608987789c3f 0x29c416484a11551)) (q (w 0x3b2554c8050e12 0xb143034e2384b6 0x116c51383249c4b 0x8ec53a4a278136) (w 0x389e21b80ec94eb 0x1a3a714c03f0761 0xa6c6b4468f87d2 0x38ae4ca87509ad3))) (q (q (w 0x7343134e2d8e8e 0x27c4834e2f834e 0x38ce031805d1c63 0xfc71ac009175d) (w 0x4ca473c2bb11ce 0x24c4ee4e3797de 0x383e707800a93bb 0x124271cc1b31099)) (q (w 0x4643904e3b8936 0x38fe4be84c49c7b 0x370a26cc28f09b1 0x2bc66b4dc387da) (w 0xbb440c82ac9c83 0x1efa331c6710cc6 0x1d2240cc77b09be 0x390e66f892d925a)))))) (q (q (q (q (q (w 0x3242722c4250819 0x11c42e14c7598ea 0x2274644825d190e 0xeba12ece43196e) (w 0x252444e4c8786ba 0x391c1e78c869c8f 0x2dc18e845b113a 0x54c4884c879c86)) (q (w 0x116c1fb8a689c93 0x29a644e8949139a 0x300c2b681fd0dfd 0x1bfe39f84e10f6a) (w 0x392e3bc84e10f65 0x2732726c45f0dfd 0x232405b8e4d0e02 0x1c063b58e4b196e))) (q (q (w 0x1c02726c4e10e8d 0x2dc0038c87183e 0x1c06284825d1c86 0x392c46486ff0ed5) (w 0x1dec0c68bc08dff 0x300c5e04e4f8efa 0x393c27087b50f6e 0xa3c49086fb0dde)) (q (w 0x54c5fe828b042e 0x232405b845f0dfe 0x300a37fce4b196e 0x1fbc72785d109c2) (w 0x20d4334866d0dde 0x2afa270c8c90a66 0xbdc08584fb0712 0x1daa377c89d0972)))) (q (q (q (w 0x1bbc4808e4b09c2 0xa2c10b822b051e 0x1bfc22d8025051a 0x32dc3808c8714d2) (w 0x142412e8e43016e 0x13864278e4284bb 0x972377c02508b5 0x97672180b70212)) (q (w 0x14ba37fce4d0e7d 0x28ac19084030a1a 0x976721825d02b2 0x97444e8bd314d1) (w 0xec212ece43016e 0x136c3a54701910a 0x138412e84db8e7e 0x2e5c207894a84bb))) (q (q (w 0x974005440f800e 0x1dae0d182be89c3 0x24d2464c1ef0e81 0x12421fdc93907f6) (w 0x24d644283f712a2 0x391a4a5c35d07f5 0x24dc4a584970972 0x138405784051146)) (q (w 0x136c496825d113a 0x22ec1fb870089c3 0x13841b5892d113a 0x13c45c783ac8e03) (w 0x13841b5892d113a 0x24e417e44e18e02 0x1c0425c84b709c2 0x136c37f892d113a))))) (q (q (q (q (w 0x13c623a8ade89c3 0x1602380c1eb0e81 0x125a411c5531046 0x9746314937871a) (w 0x32ec270894b8c62 0x1944270884f12d2 0x2482270c4e1109e 0x1b2c299851914ae)) (q (w 0x1b2e33687ef0cd2 0x782490c0af16fd 0x252c496495183fa 0x25a4328892d1972) (w 0x194457e84e08ca3 0x143440e494b8dfe 0x7f42c14a2b889a 0x252c427865094af))) (q (q (w 0x327c26f872e9297 0xdb449f44df83fe 0x17cc6978b7f8a1a 0xf3c12e8949161e) (w 0x138437f889d1296 0xfe45034b0f925a 0xf3c27088851292 0x2c3c44e894b0dfe)) (q (w 0x1e1426f893c971f 0x14c446f88bd0dc2 0x29d427e88230aa6 0x2c1a483ab0ada) (w 0x205c45d84911032 0x21bc442887907fa 0x1bfc1eb8b0f171e 0xedc270825d113a)))) (q (q (q (w 0x24f43a8425d9296 0x976427825c89bf 0x1942121c9e10485 0x23a42f5425d84ba) (w 0x194638a859089c3 0x252238ac1a50e81 0xa543a1478586ba 0xa5409e888a902f)) (q (w 0x18c45698aa29033 0x2fc2411c92d0dfe 0x391c49a486f83e2 0x227437f8823079e) (w 0xdac71a46ff925a 0x32ec37f84da9047 0x27e44a68a3089b7 0xf145c446ff92fa))) (q (q (w 0x1e443cd87290f1e 0x23a608a87209177 0x24b626d88f7020d 0x24b249acb950015) (w 0x227427b894906ca 0x360a1b2ccbb12b6 0x16ac270492d84ba 0x1d4c270c56d05aa)) (q (w 0x2ce24a5c10b0ea2 0x100c24a494d878a 0x47439e894b13c3 0x24b426d889d09f6) (w 0x252e44e894f06ca 0x1cec4ce82091299 0x42c08e811f0ed2 0x253c26d889d09f6))))))) (q (q (q (q (q (q (w 0x252c3dc87dd125a 0xbf21b2c365113a 0x227424a83f717a6 0x256c44e894f06ca) (w 0x24b61fe849486cb 0x1cd21b2c36512d1 0x26c365494b85e6 0x360c4ce46cb9032)) (q (w 0x1f224a6c25d0216 0x16ac60287db05e6 0x14cc47d47678ece 0xb543b287630ada) (w 0x1d8a3e4c76711d6 0x2a3edc7c51296 0x23ae12e8741153e 0x4f46fd86cb1069))) (q (q (w 0x2bea365c25d0e86 0x1f5247dc4db015a 0x47408586cb0fb6 0x136c3a18913023e) (w 0x1b2e44e8afd04ba 0x1f2c3ee886d0ed1 0x23ec4758dfb0d96 0x136c08f811d0216)) (q (w 0xd9444e84f715a6 0x1f2625487c88d97 0xb5433987f10e45 0x1d9c2e886fd0e06) (w 0x1bf63ed85330ada 0x1bf43b287c90f8d 0x1da4179873a8dfb 0x1b2c37e87cb0fba)))) (q (q (q (w 0x47408f891315fa 0x136c3a183650216 0x13ea179c89d04ba 0x227417986cb9976) (w 0x1c0e474873c8dfb 0x136c08384511041 0xd9437e889d08e2 0x2b41fd410785e6)) (q (w 0x2c4f684db113a 0xd940838ae115a6 0xfdc4a28496820f 0x2274083894f092a) (w 0x2384005410786ca 0xfee011810885e7 0xbf4583800b0766 0x253c31883b106ba))) (q (q (w 0x41c3a48965113a 0xeca083c4db06ca 0x259408387490622 0x3354445436592b6) (w 0x1bf612e879d0f1a 0x1b8c15f88190f11 0x25bc37e8611042e 0x221c44b8a6103de)) (q (w 0x222c334866b026a 0xdd401f898705e2 0x42c17b809b092e 0x1d0c6c1811f023a) (w 0x2274279825d09b6 0x100c26d81090a1a 0x184644e84f3092a 0x1b8e26d80b314bd))))) (q (q (q (q (w 0x18443718a6914bd 0xbdc2798495080a 0x1b2c44e810706ca 0x25a4083889d08ea) (w 0x1ec0e580508c23 0xb54497405180ea 0x2c2c58a800a80f7 0x41c1b284f30c62)) (q (w 0xeca0e5c611113a 0x1b2e30881070626 0x1d443a984e10e79 0x227426d811d0216) (w 0x13fc55c866889c3 0x1da43ec87dd129a 0x72c36584e10fbe 0xd941d8834906d2))) (q (q (w 0x136c6c1811d0c22 0x20820e5c25d113a 0x227465d84fb0672 0x72c308810705f2) (w 0x72e0a08906820f 0x155a12ecb9d10fd 0x13fc4ae43658ada 0x1d6c03d87a889c3)) (q (w 0x1b2e16487448c23 0x57a083ccb7020d 0xcdc22a46e38346 0x182e30582ea866f) (w 0x227427cc4f90209 0x25a083c10709b6 0xc7c48e408d811a 0x1bf645f874089b7)))) (q (q (q (w 0x1c8a1b8c38b06e1 0xbb2391c10f021a 0x1d9e16488bb1226 0x122608380d10911) (w 0x1e26083810b09d5 0x1f3a3c6ce1f0f61 0x37343a647c98226 0x1ec408c872c8fb7)) (q (w 0x46608c87308fbf 0x1dea3f8c1130ee9 0x21c461247c98f92 0x3094154892e9033) (w 0x1b9c35787090aae 0x15b42f88801100a 0x16c322486d820e 0x41c6cd8ca88c8b))) (q (q (w 0xe544be84ca9117 0x29c244eca630a0e 0xbe426248bb820e 0x38f43a648e985ee) (w 0x23ee164888a91d7 0x4f45e6494581a2 0x1fc43e1494b820e 0x141c1ca8e3e8fe3)) (q (w 0x2d0c37a494d94c6 0x225c20e83b9077a 0x133c4df860d0ce6 0x256e083862b1372) (w 0x375a4b2c4fd1bfd 0xd4443649698592 0x1c9c657876690db 0x19cc550828f14e2)))))) (q (q (q (q (q (w 0x1d9e08382a50c56 0x1d9c08f8df71b05 0x41c31586731542 0x1d9e4368764823f) (w 0x1dea08fc9cb023d 0x225c4b4811f10da 0x47e083849b1372 0x1c82354c1070d51)) (q (w 0x251408f486d821e 0xca453d411f8936 0x1f74164896f9692 0x121c4b4876706a2) (w 0x19cc4598897018e 0x126c31589b911f6 0x25f44fc83e1020e 0x47e3a5811f0a12))) (q (q (w 0x1f3c3ee8cef14f5 0x25a416485ef0ada 0x2004339889710d2 0x1d9e083862b1372) (w 0x115434882ff1791 0x1aa449783e10e12 0x126c3b348fb8782 0x31c445411f823e)) (q (w 0xf8471540c7859e 0x225c4b7875c859f 0x18ac4dc80c70ce6 0x1ee408382c90936) (w 0x14640e587588ecf 0x15d42db8303109e 0x14cc06a80d3199e 0x222c2f785ed14f6)))) (q (q (q (w 0x22741648a6f0ec6 0x126c063811f0ece 0x26e444b862b0ce6 0x31e08387190d9a) (w 0x16d45378b231691 0x126c2f785ed0b6e 0x26e444b862b0ce6 0x31e06382c9020e)) (q (w 0x222c06882130efd 0x31e24d80c70592 0x1f34069ccef1649 0x1e5c0a088c68397) (w 0x4ac67783031b82 0x121c1ac81cb164a 0x35442789d107c2 0x41c2b985750b6e))) (q (q (w 0x1dc4069877681ab 0x17b453780d101aa 0x18ac339888b0bde 0x21a44dc88971166) (w 0x41c38c86cd1002 0x23a44a687550592 0x47c2a6849b018e 0x32fc2f740c78e96)) (q (w 0x41c4dc88970592 0x2d244a640d38936 0x31c0698ac9113a 0x47e4a2877081ab) (w 0x1ec455489a30fbd 0x256c3a641cb820e 0x171408281cb0216 0x131c2c4849b0592))))) (q (q (q (q (w 0x97a0e5c0c70be6 0xaac12686f5066a 0x157c2b284fd0302 0xb2452184cf083a) (w 0x1ddc1a4834b072a 0x122424384c50ef2 0x171424d83e1084e 0x72c08f89d1020e)) (q (w 0x1b3406985f311d2 0x26e438c860f1166 0x162424d80d50c56 0x2aca063c107018e) (w 0x2f242a98ac305fe 0x1c3c34888df11ae 0x24bc2b683c10e12 0x23c38240d386a2))) (q (q (w 0x47e083880481ab 0x1d2a0e5c6611119 0x2ff43a040c7818e 0x97e086873c8427) (w 0x290a1acc4ef018d 0x1d1c3a6845f0936 0x31e0638359083b 0x25721acc3c10f5d)) (q (w 0x43c39644cf86a2 0x41c6ea46918ee2 0x1d8408687768deb 0x195c07c47059c3a) (w 0xf043b84657820e 0x1d9e14c85fe8e1f 0x1d0218cc0b70631 0x45c3af47df834e)))) (q (q (q (w 0x222e0fe82ea822f 0x298422d80211725 0x2516283888d862e 0x1dfa4adcd8305e1) (w 0x1ee43b487dd0d2e 0x2d443348a2310e2 0x41c24d8d8305e2 0x25a612f873e8d2f)) (q (w 0x27e44b7c4fd099d 0x1c241f0898791be 0x1d6c16a86110d52 0x2172308c79f0f52) (w 0x36aa42ec1071b06 0x26760838b511b62 0x17bc60980691c25 0xbbc33588971bae))) (q (q (w 0x25cc39049ed83fa 0x26e2521c73d022a 0x1d941a8856d19a2 0x7ac0c08d6d05aa) (w 0x1a5c4ce81f10e82 0xb8234bc10710ba 0xae40aa892304b2 0x1d944f687408ecb)) (q (w 0x8e400582b90582 0x41434b8af1153a 0x126c06386110996 0x1d9626384ef09e6) (w 0x41434b8c751c1d 0x1d9428489d1080e 0x31c30884cb1822 0x131c27784f30936)))))))) (q (q (q (q (q (q (q (w 0x184452189688c23 0x1c2c6eb4611898e 0x23c403d4697820e 0x1e7c3d4875b099e) (w 0x1d9627984c68e17 0x33cc3b281051829 0x169427e808f0e16 0x10cc4be84711286)) (q (w 0x126c30882fb084e 0x1d12219c4c7018e 0x109c5004611818e 0x258437789568e17) (w 0x15940d489348ddf 0x132c1ca838b16fa 0x37ec32181de9247 0x15dc0c08cf1178a))) (q (q (w 0x1d041cb83910aca 0xe2c30888a50eca 0x227438584cb072a 0x41c2198c11098e) (w 0x227438586111246 0x1d9460884c70866 0x34943a744338e96 0x1cd409e87288997)) (q (w 0x131c2f984328aef 0x131e1198be08867 0x2992321ccf51829 0x359458e470b9836) (w 0xaec26382b88ecb 0x22764228902898f 0x2fd222bc3e108ad 0x1c2426785e90dd6)))) (q (q (q (w 0x1ab443888d70dce 0xd44354848705a6 0x2962356c1070ada 0x1bae26084c318ee) (w 0x1b843848b671585 0x15b436e88df10d2 0x133a491c1070782 0x1bac3d2892312ca)) (q (w 0x1ea43d586ad07c2 0x1ab6287849b0f3e 0x29ea34bc85b0d2d 0x201444b866910b6) (w 0x1a5c4ca87dd1372 0x126c2cf8b490652 0x359234bc10707c2 0x2984346814b167a))) (q (q (w 0x1a5c2778b49062e 0x130c26084ef14b2 0x1a5e34b86ea8983 0x130463b888d1691) (w 0x282c56044c18d2e 0x17d434b84c11356 0x130606384330d5a 0x1b845c882e71279)) (q (w 0xf0436e88df10d2 0xd440c86e08d2f 0x18fc1868191127a 0x25742ab85030d92) (w 0xf0416982d10d2e 0x1e941a880d30ada 0x74c287879f0f52 0x414070876481a7))))) (q (q (q (q (w 0x33c55746ad951e 0x3e42aa82910406 0x189446f82ed05de 0x1c4438481610ce6) (w 0xb0416c8dd70266 0x11644e6809b0eca 0x1ed427e81d3158a 0x1b5a36ec1071b72)) (q (w 0x375c15f87090302 0x1b742cf82b90582 0x36e43c8878d0ee2 0x34c35684fd0f6a) (w 0x1b5e24d85890be6 0x1f3c26788f1125d 0x16a448085de8dbb 0x2e4435d88971a8e))) (q (q (w 0x147416086dd1b9a 0x273422a87650a46 0x13f42f9849b158a 0x167c15c46ad8d5a) (w 0x150464b800a8d77 0xafc09981a30dd2 0x167c35d82d705b2 0x1ab436b46bb880e)) (q (w 0x16242f980d30d76 0xc8442146ad8936 0x2c15980408daf 0x169411e86d70eca) (w 0x2a642eb85db072e 0x17cc06986bb0d5a 0x2a2a356c49b0b12 0x1ab467981550bb2)))) (q (q (q (w 0x16242f980d30d76 0x36e42aa46ad8936 0x1b6c3a846bb8f6a 0x1b6e0a58d788daf) (w 0x1ba619081570a5d 0x1d9416c8c2f0265 0x34c3568b650dd2 0xdc406385890936)) (q (w 0x34e21984c10be6 0x7f41e086971215 0x1ea43d28741099e 0x67458e43718f3e) (w 0x16c6cb87328d2f 0xbc433487f703be 0x10d44d1810b1bf6 0x166c2ef828f182a))) (q (q (w 0x37140d682b90076 0x6043a08459158a 0x273456082bb0d2e 0xdc422a851d0e8e) (w 0x10cc2f980d309fa 0x1a5e260849b018e 0x1ae446f8c730ea1 0x604085874d09d2)) (q (w 0x117c27e82bb086a 0x364a356cb61020e 0x1ab43a346eb9826 0xe5c56285f30936) (w 0x13f41b886971532 0x10cc26085f301a6 0x1d1a34bc49b018e 0x13f415e81810dae)))))) (q (q (q (q (q (w 0xdc434b83e10b3e 0x13042f980d309fa 0x1e3215ec49b018e 0x19cc6bb8cdd1346) (w 0x375c0fe87111216 0x1a5e3d887b50f06 0x1ab660a8643100d 0x33c46fd8bc50c81)) (q (w 0x131415f83910302 0xdc435684270b3e 0x1b746e68741018e 0x1a5c082849b09fa) (w 0x53c14246418936 0xdc4320823913b2 0x190624d80c709fa 0x1a5e08389a30e25))) (q (q (w 0x13a4361867319b9 0x41c16086971b9a 0x190422f87470dba 0x1d0407080e30582) (w 0xaf416c82d70266 0x10cc2f984fd06e2 0x34c260849b018e 0xd446348644857b)) (q (w 0xdc608387cf0e66 0xbc40ee828f1b95 0x1e2436186730c8e 0x4cc2a083711aee) (w 0xa44228181033a 0xaec08582111bf6 0x1d04082811b0572 0x16746da85de86e3)))) (q (q (q (w 0x4cc2cec541182a 0xae415d8845033a 0x2d941b88b6516c2 0x126c2f987450e8e) (w 0xc84346852e86e3 0x1d145608371000a 0x1aa41f086ac86e3 0x23ec39b46418f9e)) (q (w 0x19160c08d8f19e2 0x1676004859d057d 0x167467888410c89 0x2d94320889d0266) (w 0xb6416081050e82 0x16744f181328b3b 0x14aa2cec2d916ca 0xc84099868d0a82))) (q (q (w 0xb64070859d000a 0xe5c1c8874706e2 0x126c2f9874516ca 0xdc42f9841c86e3) (w 0x34c15e897d098a 0x31c26085f311d2 0x7aa063c74b0866 0x126c71640d38302)) (q (w 0x14244be89f907c2 0x17cc15ec74b018e 0x107616789d086e3 0x10742eb82cf0b41) (w 0xaf424d87470a12 0x31e063837111d2 0x2ff415ec865057d 0x31c3a542cf8472))))) (q (q (q (q (w 0xb3c2cf8642818f 0x4144558b01057e 0x10cc261894909e6 0x2292167c0c7034a) (w 0x27421b8c3950716 0x131420ec427085a 0xb3c474894d06e2 0x2512167c611018e)) (q (w 0x10b628386ff18ee 0x7f4260c5331a45 0x225c3d98dbb14f6 0x1bec37086691372) (w 0x2542295c107100a 0x1ee43bf8cd500d2 0x28c427e84ca8b3b 0xbac1608a6d06e6))) (q (q (w 0x201433480c7052a 0x41c0fe87190d9a 0x4fc6d2812a8997 0x348c0f0829b05ca) (w 0xb4c168853300d2 0x132c3cc876d14f6 0x184424d852b03fa 0x1d045a483290986)) (q (w 0x200431189b9112e 0x201437d86e10cd2 0xb3c21685f11102 0x16740838433018e) (w 0x10b42f888810e82 0x41c21980c7059e 0x383a216c4f3020a 0x31dc5a48af10632)))) (q (q (q (w 0x31c219842d131e 0x1e442043198c22 0x360c17582ed03e2 0xae459782c101c2) (w 0x2744203859f0016 0x11f408388050cd2 0x15942af81a9083a 0xe441ca83970716)) (q (w 0x1844219841d098a 0x31c18c894d11d2 0x260c23e86ee872f 0xe541c585650352) (w 0x2534474841d098a 0xb3c18c8397018e 0x1fa2167c5f30c22 0xb044d1872711d6))) (q (q (w 0x371218cc1070576 0x414084800b01c2 0xc6618c81a9165e 0x1cfc5c88069113d) (w 0xc643a681fd1b9a 0x6043a0849b0e8e 0x10cc30883710aca 0x1074262838b072a)) (q (w 0xb3c47480c7129a 0xb3e5fe800a818f 0x1c62063c0c70e95 0x41c6d84319820e) (w 0x1d5c08a872486e3 0x1f4c089877e8717 0x10b60838992872f 0x309a1c5c7230715))))))) (q (q (q (q (q (q (w 0x107606389d1083a 0x2a02219cc030f71 0x23fa23ecb4918ee 0x2e2c146828f042e) (w 0x41c07c44c382aa 0x3f608380fc81f3 0x13b2222c1070889 0x41c27444c5820e)) (q (w 0x3ee08380fa8997 0x122a07fc10701fd 0x41c243448b820e 0x13a608384ea890f) (w 0x1122273c10709cd 0x41c2254449820e 0x111e08384468897 0xe92246c1070919))) (q (q (w 0x41c1d343a5820e 0xe8e08383a2874f 0x218a1d4c1070751 0x41c40144eb820e) (w 0x13ce08387ec89db 0x2032295c1071189 0x41c4c8459d820e 0x190608389a08c23)) (q (w 0x2022322c1070ce9 0x41c3834675820e 0x18ae083862a8d2f 0x2002356c1071371) (w 0x41c2f846c3820e 0x1b5e08389f48be3 0x272236ec10714a5 0x41c51646ef820e)))) (q (q (q (w 0x1c1e0838a508dff 0x5a389c1071521 0x41c4074017820e 0x1c8e0838bda8e33) (w 0x28ea0ddc1070375 0x41c16f4783820e 0x1e260838ab085bf 0x2052306c1070c19)) (q (w 0x41c38647ed820e 0x1fde0838cc48e1b 0x271a400c107194d 0x41c6544803820e) (w 0x201e0838a22900b 0x24aa404c10719f1 0x41c460480d820e 0x20560838d5a901f))) (q (q (w 0x34f23f4c1070fd1 0x41c6ac4819820e 0x22360838ba490c7 0x2242258c1070961) (w 0x41c61a4891820e 0x227e0838da2913b 0x35f2452c1071641 0x41c0eb48c1820e)) (q (w 0x23160838d8883af 0x3792474c1071b6d 0x41c6f548f1820e 0x23fe0838caa91f7) (w 0x23ca485c1071bb9 0x41c4de48f3820e 0x24ae0838dd89247 0x20922bfc1070afd))))) (q (q (q (q (w 0x41c6c54825820e 0x250e0838d84926b 0x1072083c1070991 0x1a8c224441d929e) (w 0x2516183874e8993 0xecc4a6c025191d 0x1be637c8a2092af 0x1d2a4b2c13517e1)) (q (w 0x1efa4bec44b07d2 0x1eea26bc35109ae 0xe9426b87c509ba 0x1eee1a4848689af) (w 0x3f24c7ccff0e5d 0x1e1c1d3499180b2 0x39e02180e68f0f 0xe9a23ec4bb08f9))) (q (q (w 0x7c4689499385fe 0x32824cec2ef19ba 0x2bc469422d845a 0x13a41c3858491a7) (w 0x26861e386b90dc2 0x13a24d5c0b71661 0x24ba4dcc3b9093e 0x5cc51949bd8936)) (q (w 0x271e6a780fc82e7 0x272600280090175 0x27b620b80870ced 0x2e0a4fac16503b9) (w 0x1fc01a801502ca 0x3f407d81e103be 0x5612786250c8e 0x3452458c8b109d1)))) (q (q (q (w 0x541774a0193ea 0xbaa00ac67305e2 0x180c09582910586 0x4dc09d81830312) (w 0x19cc32381e103be 0x282e312862a8313 0x1c2453d4a2381fe 0xb24315811f0ce6)) (q (w 0x28ee44b86ac945b 0x12d2521c12f0a95 0x62c37744b58d6a 0x294616a8cdc8d6b) (w 0x134a529c8b30919 0x2444724a59846e 0x26f616089bc94bf 0xa2c14381531159))) (q (q (w 0x68c5f7892494c7 0x29a60aa852e924b 0x2b0414381c31511 0x29c611c896112d6) (w 0x10b2540c07107bd 0xedc1d14a8987d2 0x2a7e1f4848c9523 0x317a355c6ab0919)) (q (w 0x1d020d7c1af000a 0x38a40204aa383ce 0x6fc0db82ae9553 0x2ace6f6874e9563) (w 0x29aa55cc82b0e81 0x21d41574a6b823e 0x2bf61f4844a9593 0x1d863d2871b0ec1)))))) (q (q (q (q (q (w 0xbb4587c11f0cd1 0x2c8610b89fe963b 0x2cd2591c8d70be1 0x8242c24b3185a2) (w 0x29ac46b85cc9673 0x82440345cd8be2 0x2d9e0cd8d7e96a3 0xea25c1c6a30895)) (q (w 0x110e34a80ff0886 0x1ab25c4c1fd14d5 0x2fdc6cf4b8f9746 0x22cc25384a5091a) (w 0x1ab44ca83090602 0xc061f483510dbe 0x112a5cac06901fd 0x2e5e24680ff0742))) (q (q (w 0x17c25d1c3690931 0x1284265495592aa 0x4bc098820e974b 0x2f3637385f0841f) (w 0x1c5e2b6811f0e2d 0x13a25edc0930481 0x2043004be18796 0x9d413c824b17eb)) (q (w 0x80c339865905da 0x300e535862b040e 0x1312125c24b0c01 0x55c0f74c118782) (w 0x2ef61048bbc984f 0x255261ac6950d85 0xd44246495586a2 0x1e443cd83e918bf)))) (q (q (q (w 0x28ec2f74c778f2a 0x3c0c38906990f 0x1bfc07d82af0062 0x1ab433086c30c46) (w 0x1184232867e991f 0x94401089f6992f 0x12cc3064ca19056 0x45416387e8994f)) (q (w 0x132626486c2822b 0xb246434ca9860e 0x32ae2d5870c990f 0xbb410082050ecd) (w 0xce4576420185de 0x1c6a102c3b10766 0x14244c5471b821a 0x69454581551656))) (q (q (w 0x2f342ac47678346 0x11246ce8774979b 0xa543d54caf8182 0x32e60868768996f) (w 0x246659b81a91231 0x772377c2210ddd 0x3f464f41dd83fa 0x327e323862503be)) (q (w 0x2a8243ac8751bb5 0xfd2444ccb11112 0x32ee224844b082a 0x321c2f584210b71) (w 0x16e608f87090592 0x3ea65fc2c30255 0xa4414982c51a86 0x29ac3f486250146))))) (q (q (q (q (w 0x17fa662c62b09da 0x3dc69d82ad0586 0x33be6998d7099a3 0x241466886ff0c8a) (w 0x15a2668c62b0c1e 0x334267ac36d034e 0xa4c67cc05f00ca 0xbbc1788cc5058a)) (q (w 0x116a662c11f0cd2 0x29dc47249939326 0x5ac4154cff8012 0x258a68ac1a503d6) (w 0x14cc32a49639576 0x348e03483a88cab 0x34960f881fd17e1 0x203a5b6cb6d0631))) (q (q (w 0x2f2c3924d3d8782 0x29f62858a7c9797 0x1ed43d9868f0f59 0x1f323d6c7af0f6e) (w 0x1ffc6a347b7919e 0x22cc35647ff85de 0x1dec5618770919f 0x167465284469a9f)) (q (w 0x24f2652c3190d42 0x1d441db8d5983fa 0x1d1c1da83b306d2 0x1cfc0dc85f111ae) (w 0x2c4011809b1b9a 0x137a6adc74d115a 0x17c448688d7076e 0x20ac69681f114b2)))) (q (q (q (w 0xa0411c8d5b0e82 0x36fa26fc8ad016e 0x2e442c28a598ada 0x17c446b8dcd0782) (w 0x1f3a6adc6c310d2 0x1ddc3e887c30602 0xc6437987ad1ab6 0x34b428681f10a5e)) (q (w 0x356e3a4882b16f6 0x32c5d28605192d 0x1bfc3a5880b078e 0x13b402e86c310d2) (w 0x1d043a6873f1b9a 0x26c10b87491ab6 0x8c05b800d0502 0x22b4058823909be))) (q (q (w 0x356e609858289bf 0x311a57ec30715f9 0x7140d6438f871e 0x2f2c3b841c580ee) (w 0x2c8e59185869797 0x2ea26fc5f309bd 0x2f043e34c479532 0x35ec71385c09783)) (q (w 0x32a446184469acb 0x1a8437987ad0e92 0x68c0f74d718632 0xbfc22487489af3) (w 0x1c642f987bc9afb 0x1a846be83b3076e 0x2d4082810b0632 0x295a3dec2390136)))))))))) (q (q (q (q (q (q (w 0x13fc4614d7d945e 0x1d4c2cac5930b2a 0x1d4418c86f30e92 0xecc1db87829187) (w 0x16a42ef85311776 0x117c00287511186 0x2d426f827d042e 0x49a3dec7bd0472)) (q (w 0xaea022c049008a 0x414093807716ee 0x3232024c005068e 0x1041d58049033a) (w 0x4cc0ce85f3008a 0x1ef4297852713c6 0x137c140822b020a 0x35f2022c2390a1a))) (q (q (w 0x1652024c7511586 0x12429885df0b52 0x1d4422f87490ea6 0x47c37986e10f5a) (w 0x2f8c6b887410632 0x2d4002809b0a1a 0x9f414084df008a 0xa046bc82170472)) (q (w 0x2312022c5f309be 0x29b416087411396 0x137c140804512a6 0x12616088c4808b) (w 0x414085800511ce 0x137c05a8239008a 0x11447382b31192 0x141408239016a)))) (q (q (q (w 0x113c24c404589be 0xbba1a3c00511ce 0x30ac3bb45958ce6 0x250c45c8d228f7b) (w 0x1ffe0fe87fe9173 0x1eba461c7770eea 0x6e43ffc7b10ffe 0x11404d82c11186)) (q (w 0x31ec24a85f30b52 0x239e11c8d7b0456 0x1d5e3ab82d51185 0x35b415d803b1ac9) (w 0x230e2d487ff0582 0x1d5a473c8e70575 0xacc01d8d650372 0x11404d88c311ce))) (q (q (w 0x31ec24a85f30b52 0x8e46bd84df0456 0x1c1407388408eaf 0xa046bc40e78216) (w 0x12415d48c389be 0x10dc23985de91cf 0x8ac11b80bb012e 0x11426f800504fa)) (q (w 0x38c576804092a7 0x1eba071c70501ce 0x38c4624b778942 0x1de2071c2bb0582) (w 0x25c0714d7f80d2 0x2ec2f9847908e6 0x39a071c741000a 0x35ec2e08757086e))))) (q (q (q (q (w 0x230c3a085f309be 0x5dc0394437808a 0x2104646804302fa 0x1fa22e0c10b0e0a) (w 0x239c3a047579bf6 0x35ee2f985c111cf 0x35ea634cd7718d1 0x35de26f80451186)) (q (w 0x8dc6bb80e30bbd 0x11426f827d0456 0x3812071c4371186 0x1baa014c2110052) (w 0x1bae3b887770f7a 0x1bae37581b9178d 0x1bac0858ceb0e09 0x11e423980970052))) (q (q (w 0x149c22f83471ae2 0x1d04002809b0bbe 0x1cc42040298a1a 0x291c05d40738216) (w 0x1dc55f83dd05f6 0x14192803f0076 0x271c3768bca864b 0xc946fd8bc5193e)) (q (w 0x15040be817700e6 0x14c42ed81330a86 0x6a401d803f0052 0x38c0c082b3033a) (w 0x17cc4618741086e 0x8ac11b8239042e 0x137c140827d0136 0x18343a64029808a)))) (q (q (q (w 0x14640ec858680e7 0x38c250884681c7 0x13b437086cd1afa 0x1cc17f811f0632) (w 0x1ddc3de860c81c7 0x2eec21d80e3064b 0x4cc1da83b70a82 0x6a401f8e29171a)) (q (w 0x1404d822b033a 0x1d042f9802909be 0x38e29880451186 0x239a0ceca3b125d) (w 0x2ea071c8c301c6 0x378c285852d0636 0xa0411b823906da 0x11401484df000a))) (q (q (w 0x10c1ef434781c6 0x1f8c1d880410096 0x73c020404b8be6 0xa426f804b16ea) (w 0x38d463d8ae88083 0x2964517404b8932 0x16a451d85ed0bd6 0xdac1b08c470bbe)) (q (w 0x9f411b82c10082 0x38c2f984df000a 0x1060228029068e 0x177c6b288d900e5) (w 0x20a402583b708a2 0xec01f8e29076a 0x1413e822b0576 0xd1c071850d0a4e)))))) (q (q (q (q (q (w 0xa0426f80290be6 0xacc02040298472 0xcfc2ef40298052 0x33c44a980e7156e) (w 0x8e415982d90b82 0x10c08588c304fa 0x17cc01487051082 0x10c21a84df008a)) (q (w 0xa408587051082 0x137c11582370be6 0x2dfc5cd4029808a 0x233464e86ac8083) (w 0x1032022c77d0ef2 0x282c41d404b8856 0x39e0fe858681c7 0x1b520e7c20b0e81))) (q (q (w 0x2874144420b8666 0x9f62cc859f0bbe 0x2fb2144c34912b9 0xd1e0aa8be3000a) (w 0x17e463781a7117d 0x5543a043df816a 0xed41c483b2886f 0x114643a86408713)) (q (w 0x351a0aec15d0765 0x200a244c4890b1a 0x27c226fc6ff1072 0xa414545438a42) (w 0x101c057845c8b33 0x25e414645c18636 0x70c11c8bb719ca 0x2102320cac112d6)))) (q (q (q (w 0x1bae08580051406 0x20ee012802312c1 0x14b44cd85dd0a95 0x142466d483d907a) (w 0x157415f48479922 0x211c48e8d3910eb 0x2dc1d983b5107a 0x324400382390042)) (q (w 0x8e443a483d9076 0x5641da884719b6 0x324411c883d051a 0x2c3c175483b9076) (w 0x20ee41d8746907b 0x211e70d81c31b89 0xb8243acdc50015 0x24fc4e485f516ba))) (q (q (w 0x2b0412c8cdb0a12 0x6a401f8a8b13b2 0x8e415f8ac10386 0x1424229898a9187) (w 0x4ca466c3b51052 0x23340a7852315b6 0x26d40e1803f076a 0x230e56088c312d6)) (q (w 0xa1c4b581c312f1 0x8e456088c3051a 0x9842ec82a29187 0x230c005864104c3) (w 0x8e4146828702da 0x336c5958a8a82db 0x44c3a645d99316 0x239e2ae8828919b))))) (q (q (q (q (w 0x2a2c3b3814f035a 0x211c0998e1b1306 0x1764005864104ca 0x1d9e461816d10ea) (w 0x24040d6850711cd 0x211c132876704fe 0x260c00586411c36 0x230c0b688750bb2)) (q (w 0xed20b6c83b0e8e 0x132a2ecc31d06ba 0x1664142464188ce 0x1d9e0a682a10b33) (w 0x20ee4b383f70929 0x2ea423cdc50211 0x2eda43ac4090806 0x1c4ac48c38012))) (q (q (w 0x2486003892092a7 0x297a1cac395126d 0x10ec65749378012 0x2466004891892b3) (w 0x22aa501c5c51c21 0x6c0bf4a1d834a 0x5fe0f887008037 0x210c60b81771bbd)) (q (w 0xa543b64843863e 0x296630a8c38948f 0x297e0998c3b16b5 0xec219fc33f10f5) (w 0x2a423f1c7e31626 0x33ec2434a918692 0x2afe0a38740956f 0x1cf219dc33b0a85)))) (q (q (q (w 0x30d426b4543994e 0x1f443db8b6c89af 0x3542d24adb8f9a 0x2ba65ea84e881ab) (w 0x1d02587c5791409 0x3443cf4b139b02 0x317a5adc7710f5e 0x1d9c0994b6d81a2)) (q (w 0x1fdc6f480fa96eb 0x101c11e85a68fef 0x282e50580fa96ff 0x1ec43e78a2f12a9) (w 0x9243264bb78f86 0x42c07587048c9b 0x2eee523877e81d7 0x1dfa5e3ccb70f1d))) (q (q (w 0xc325e5c7791902 0xa545504bd58522 0x317e1048724988f 0x1dda63dc2090fd1) (w 0xc1c2224c8199d2 0x270616489c0993b 0x71e2af81c70ad1 0x327e3cc80a70ef1)) (w 0x327a389c37f0e25 0x111c2228bd11816 0x222c445150e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,15975096566455256473614),(11,846849518089030855946956030024),(12,59485062437019035034756677438475403335),(13,70124486732194071539015815),(14,13423141001),(20,1121499123834839191),(32,8929264581400738447499),(34,73148646198826344638726174),(36,12683960352),(37,1089988771729023122),(39,66498447071048940081250442),(40,62871669612204502599942280),(57,123151476981792),(61,208914390679581),(70,116562393989269),(94,117659959279767),(96,12618090910408166268998),(99,1094496220117393614),(105,11812593707),(106,9003105598140916899991),(107,27202970889757340920266758),(110,386576056749472643801173466243810168381466),(113,409860003831472142),(115,202317119488047),(117,8265132240304597991457),(124,1288047087694594070),(125,1288047087694594062),(126,1288047087694561294),(127,1288046537603203086),(131,1585320401054195729),(138,32438814482449),(139,981870487184031777),(140,981863890114265121),(143,413),(148,13578425000093626638381),(149,222104838832168),(162,282281158557949450902709796903),(168,1040455772025462919),(173,74961924229782645666807942),(174,8486439136440018600103),(175,1035927981598785670),(182,133603213631566),(185,8929061901823307538601),(191,11408908334),(194,32340684347767820887670790),(196,130868396936808676827742222),(198,1116979576859156510),(201,32038452888361113923944458),(206,7181402172),(215,70730646913613845308473515),(220,355810211233259542),(221,53332219920413),(224,1053939631262097546),(226,579418809022215563668775583880),(227,1058470170803470504),(229,126039482249344109966221343),(230,129207784317098),(231,97318390079534),(232,1067482319471222954),(235,409860004838113311),(238,166029410254886),(244,96768768655403),(256,14316114619603850887185),(258,121510599196879),(261,36271648864106050285371436),(263,12148154542),(264,11879694480),(265,968374537145081902),(278,968375087236817043),(289,8929264587446643253417),(293,34456636623030742931537938),(296,129205167079599),(300,103916131229862),(302,73450766923757856256327884),(303,10469253151),(304,16443187368),(318,5050921700294431971735152407011494),(324,199025228603490),(331,11437526291494759424041),(344,94904624852840169098043423),(350,842270998598402182),(357,1414162722278776874),(359,7932924208295196115082),(366,12685099164),(367,517972787932479526),(377,1040445877024604298),(378,216059672625224),(384,4243233072146943696927),(390,27447951409),(396,420),(401,65894353330339971014918343),(402,8265123216607433457694),(411,972895731106586825),(413,15637995687),(414,936858134638633100),(415,8523391176882903441610),(417,6494010606653822566534),(418,133606300934359),(419,571996610354788220889556443309),(428,981897974974726225),(429,67797402372312750923445173886997069834),(434,199018785882154),(440,66524144853024),(450,1094503917571096746),(452,13893214406),(453,86871888756769),(455,111611974221965),(458,15906595021),(459,1117015863494377505),(465,1504246261309063238),(466,1504246261309063182),(467,1504246261309030414),(468,1504245711217672206),(486,29017319088589939268976656),(495,8670902060383414247575),(503,856689267197407851383156326406),(509,13355966599),(519,8929206034605582499975),(526,69521536658088626178605256),(527,70730204169238078947467402),(534,50583642456090),(535,133605831155925),(537,1117025762320228430),(538,6936786507619185606796),(539,127005875298350),(545,8701861847966236941350088009269262),(546,846820507706706249576388157522),(547,1540279456911474710),(548,1540279456911376406),(549,1540278906820018198),(552,2176940998273362272278),(555,972895727079022663),(574,8929264586899236511901),(579,1558296054712647754),(580,63145347798261896322271409214503411743),(581,1558296054712582170),(582,1558295504352788506),(598,1837521980522823709),(600,29319845736439718850330655),(602,123313975794438577060413468),(607,121510733349021),(608,113652604392405576507129904),(609,571983612963129055019895357466),(610,1585320401054597152),(611,1094478076094832808),(612,48384350666774),(613,1585320401323098144),(615,1630361895557619791),(616,1585320400987529296),(617,73148646149317541103812746),(618,29319808793396580555415574),(619,70730646931632084994351118),(620,824256598410469415),(621,1058472920723611783),(622,12322888959833724805134),(623,55617339480852335115362330),(624,1630366294208208970),(627,1585320401323098192),(628,1585320401323032608),(629,2213825479221526577166),(630,17594266599438),(632,8929237561452778873033),(633,2066251526631850164238),(636,15101206687),(653,13208332681418425950255),(661,3221487645),(673,85768417181728),(689,8670987641972487217325),(691,1058470170803388525),(699,8486322008206566809616),(703,544988887131815968),(714,238048294338592),(716,1121499123901980838),(718,53332488683552),(732,13724918085474601885748),(736,8966158069548157690003),(742,544984488548368416),(748,986406529787338887),(760,424),(763,213856219643910),(764,100615985488010),(765,216055242899462),(766,218254266155014),(767,213308745809960),(768,34456525915544702910005266),(769,222652312666118),(770,224851335921670),(771,224853617901608),(772,3449143),(773,202863922315312),(774,53332488618016),(775,3547451),(776,66528171720760),(778,3288653839),(780,3514653),(781,3383583),(785,3514655),(786,3547423),(787,129204428857483),(788,216057524879400),(789,432),(790,213310893555784),(791,3187043),(792,120960977592459),(793,3186983),(796,3186987),(797,32038452901873012317683722),(799,3350827),(800,12987052816778924843040),(801,7969961829223347151006),(802,30790016974870),(803,3547439),(804,3186995),(806,34456525938062699905761286),(807,168780672630856),(808,1445719259778662482),(809,3579046697203405324337),(810,36573806387904480635379734),(811,16926990787607296603275286),(812,3547447),(813,4427475312559356477480),(814,3350841),(815,3383611),(816,3416379),(817,129361814882669232803545114),(818,1711434386572542012),(819,10551929453568162258970),(825,3547457),(826,66528238829624),(827,3099395317538511470598),(828,3187015),(829,27506272503542194532073478),(830,222656742391880),(831,224306009833544),(832,3219787),(833,10551929453568162258958),(834,3318087),(835,30830486416546749686562822),(836,32039633624114613744893962),(837,64685206127272410331078795),(838,972895730300936330),(839,111829881547431942942285874),(840,927828394321231905),(841,3481935),(842,3514703),(843,66528238993512),(844,186372858675272),(847,3383639),(848,3449175),(849,3514711),(852,3948017612972844769340),(853,1292583126337929242),(854,416),(855,3514715),(857,29017651170518961222123548),(858,481917599077490714),(859,396364600662482975),(861,13356496664934795034666),(863,3023201),(864,1824024375511933004),(865,428),(866,114363102478407),(869,1523773),(870,3449191),(871,11585073225236054728730),(874,36271648864101102483046444),(875,827043686533867342118183862342),(876,3416427),(877,1121523314097250473),(878,123624987840968476690931730),(879,27506272499040244306853919),(881,8486344547104015343750),(882,7932928714643803816070),(883,3481963),(884,1040455773166362759),(885,1008906931509714977),(887,517946396431958042),(888,3416435),(889,3449203),(890,1585380325042389024),(892,616567590146571189319584022696),(894,127005875322926),(895,17594266632214),(896,11812552750),(897,10470162465),(898,123155906789409),(899,1504253408134668358),(901,8523368657782637453447),(902,7785513052),(903,927828391167139870),(905,55497418989722276008234279252146061382),(906,129205167022126),(907,7785504828),(908,53332220182560),(909,1441184320109928477),(910,4243215057748501389391),(911,1035943925054292115),(913,3959832618),(915,11678122033),(939,79168864116768),(944,96722330548270654896406560),(946,1094478076094832774),(947,1121499123834757255),(949,102816284008587),(960,6715398548333900587023),(961,7181500496),(962,8302021240799134081227),(963,100953275899579284265820174),(964,63779392733266),(965,73450730016758360065032392),(966,1008919576832491553),(969,9150593984536427307062),(976,9150593984536695742522),(982,7505090787060779112545627602010162),(987,8634112177563386011744),(989,1558357077675171922),(990,1008926173902381086),(996,1053965468711075873),(1003,601709891971112877298493800648),(1005,15033679905),(1007,129204093018158),(1008,12322888965331752706122),(1009,130306356666570),(1010,2941249),(1011,2629919),(1012,4026925088),(1013,113813212446865),(1014,66528238952536),(1015,3449209),(1016,1008926173902356513),(1017,8264979067335235330075),(1018,1094503917638443206),(1019,86446239720617418101612558),(1020,1585320401054597151),(1021,1693419988130259032),(1022,8486484160886587252763),(1023,554663031657600379254919782432),(1024,66528171753532),(1025,32989308665882),(1026,8965919311140156309530),(1027,66524144861216),(1028,58829174079505),(1029,436899197002973215),(1030,481918149437308975),(1031,7181303856),(1032,3481959),(1033,136354475982937),(1034,3959808032),(1035,12214804537),(1036,2176963526168177623071),(1037,136355079921832),(1038,1117019716349132998),(1039,127008023109782),(1040,119311240388806),(1041,1089991520709894283),(1042,66527366348848),(1043,116562259992721),(1044,1035945575932575878),(1045,129205167055014),(1046,1058448729051619463),(1047,11142297321521979711530),(1048,1094477526137757846),(1049,8744526850458294542350),(1050,175925618925600),(1051,2482463),(1052,101167351095319),(1053,8302025745498273095825),(1054,4026990640),(1055,11142315338119512449038),(1056,123155906691105),(1057,1117019715073859719),(1058,1094477525801844870),(1059,103366643671187),(1060,123708951281809),(1061,123705729663121),(1062,34456378341592113233592338),(1063,14429905055),(1064,1396182408629731366),(1065,175925820325936),(1066,9150679559526484951190),(1067,1711434386102509621),(1068,1657391190573965353),(1069,12550815805),(1070,136351656149024),(1071,2629947),(1072,1044962122311065775),(1073,517972787932512298),(1074,842269349062525062),(1075,846779546565206150),(1076,3514721),(1077,2892097),(1078,9663946783),(1079,11140472878),(1080,3383643),(1081,2892123),(1082,8966104024150317392006),(1083,32947176566072373462532136),(1084,1013431426891784399),(1085,1040449725382910154),(1086,986406530055225478),(1087,1094495120471548102),(1088,3481903),(1089,1396217593001721878),(1090,123709286916303),(1091,3383607),(1092,4243016880121228558358),(1093,175925887434799),(1094,26391433527334),(1095,2547999),(1096,463901001410535438),(1097,96768768712843),(1098,1040432131183337622),(1099,3416445),(1100,1117015865104793657),(1101,968389932254576791),(1102,255041945181199821217651351566),(1103,436899196801646618),(1104,118211392749703),(1105,986407080079843475),(1106,32989308600346),(1107,102816619585650),(1108,986402131471908998),(1109,129207784399018),(1110,842273747645841542),(1111,1094504467595583658),(1112,1508759207657734176),(1113,3416411),(1114,1094503917571162290),(1115,108203104070562660382826534),(1116,23879015370789649801011222),(1117,3959816224),(1118,1044962120432017583),(1119,127005875364010),(1120,355801964828868625),(1121,134156727279763),(1122,4026916896),(1123,1612355193964904486),(1124,11409866798),(1125,8633787858466026315806),(1126,15032655903),(1127,347),(1128,102816149790859),(1129,972895731307700371),(1130,8486340030308973068315),(1131,3481969),(1132,123159933321309),(1133,129206509232267),(1134,123159598211216),(1135,3383659),(1136,127007553347719),(1137,8634058125027915120778),(1138,1053962723422486666),(1139,71032878427068147457941638),(1140,517946946456313882),(1141,15033565217),(1142,8486484158686758821927),(1143,1044962121573064870),(1144,66527366414392),(1145,66527433523256),(1146,118208171425926),(1147,118208171532426),(1148,12550873269),(1149,7785504860),(1150,98967926169768),(1151,846820508149126327687409426454),(1152,842274847224881318),(1153,1053945129088696458),(1154,17833685210871661313736710),(1155,1918659564040838266886),(1156,1117021357562339383),(1157,708167595791243854139286085654),(1158,114363102060679),(1159,1666398390298755122),(1160,1053944579131490442),(1161,16643465271),(1162,9150639005139001606187),(1163,11437499272096421175334),(1164,1090000314990772363),(1165,1302551),(1166,129207314800838),(1167,1441218404903419936),(1168,8486488680436113793171),(1169,53332219789341),(1170,102816418226315),(1171,851282596369686674),(1172,13355960682153647882282),(1173,53332220174368),(1174,133605428519125),(1175,208914390679612),(1176,1117026313418735794),(1177,11208482951),(1178,409860003831472150),(1179,1053962723153600659),(1180,1013428127551529110),(1181,133605361377482),(1182,202317320814640),(1183,127008023109834),(1184,1013431426891849943),(1185,10551893420373096783894),(1186,126449676312647),(1187,99517681959056),(1188,123709622509772),(1189,463901001343385614),(1190,109413756493959),(1191,123709890977992),(1192,166029410222094),(1193,8486470650642897944723),(1194,486447589735653418),(1195,936862534296068231),(1196,846816880043695580120248672326),(1197,1441288232414609440),(1198,199018786078794),(1199,136355885252797),(1200,1094477526070509718),(1201,6899906536868456742969),(1202,11811536935),(1203,123709286916241),(1204,10604478497),(1205,133603213631658),(1206,126447528566823),(1207,1630427866859266127),(1208,12617998387),(1209,15100797073),(1210,963886330949066886),(1211,977398780709625990),(1212,102816753746087),(1213,1094495120471548054),(1214,12618554794363857715222),(1215,133605831172309),(1216,968374535333232778),(1217,118209782145162),(1218,136355885293748),(1219,1022613434816612712475255332943),(1220,14698561741),(1221,1094498968359362743),(1222,124807925784691),(1223,7895918111459421577231),(1224,10551893412126692392977),(1225,100953275899617767240359950),(1226,481935743771099215),(1227,53332421525578),(1228,27506161805062804009533446),(1229,127007620407462),(1230,1441278886632980512),(1231,10551947470165694996502),(1232,1855536377958367264),(1233,10671595665),(1234,64987548258139110620332170),(1235,1040449725517127830),(1236,32039412254177976394006534),(1237,972895730905047175),(1238,4427619445341766123592),(1239,1657384043413250121),(1240,134156727762995),(1241,26296202859679909463449626),(1242,1094503914618151051),(1243,8966176068551625236614),(1244,12986944727088460570656),(1245,8670987639222433071242),(1246,208922041884779),(1247,53332421574688),(1248,486439341250707488),(1249,1094503917571113162),(1250,56221766037669437796352171),(1251,14508844018487257410486286),(1252,117658348609675),(1253,1302561),(1254,118761685926023),(1255,1117027413668823244),(1256,8486475169637500305608),(1257,1657384043010449455),(1258,8486331036855090659496),(1259,486432744248049696),(1260,136901614297260),(1261,1612355193965133894),(1262,116010826260627),(1263,896316943107408007),(1264,133605428519127),(1265,1121523315976364201),(1266,1121529913046130869),(1267,73450914556265487358607560),(1268,8560329705974532849870),(1269,1040455772629491847),(1270,28110587807869520008265734),(1271,1058469622188753101),(1272,128108541313191),(1273,1121529911972389045),(1274,11142090152090762821673),(1275,98416425255046),(1276,1117026313418997970),(1277,27506272503543844001349638),(1278,981897982156300423),(1279,11437373169657520209951),(1280,6125540257300004097690147737665578),(1281,991329),(1282,8707921672962785788108),(1283,1040450275608510671),(1284,7969961829223145488518),(1285,17594266632206),(1286,123709756661965),(1287,133605831123122),(1288,15089828482505968271366),(1289,1842020078430904330),(1290,123623216985036756824997898),(1291,27448025128),(1292,26297235985448724523532298),(1293,1117019714604286051),(1294,129207784399023),(1295,199026839216202),(1296,9003105606939157643476),(1297,17044175241230),(1298,186368428949510),(1299,313095671084377715699610335985190908297239),(1300,264944558653512676857186967592),(1301,614091408131751978736469827784),(1302,66526628085819),(1303,128657893728352),(1304,129207784677578),(1305,8929061902373466005673),(1306,27506272508047443628711954),(1307,9150625516332567298183),(1308,490938543704014888),(1309,381),(1310,202317321011280),(1311,118761684885527),(1312,34457559077345613054541842),(1313,136355079848117),(1314,208914994782300),(1315,819742001720664094),(1316,1666456668710273139),(1317,1121523315976626377),(1318,9150679564477508780242),(1319,1094504467595583690),(1320,175925014822941),(1321,1878051077896093722),(1322,116008611299462),(1323,202317388120111),(1324,93694961005834405492809743),(1325,129207382007947),(1326,30829305680793252013359110),(1327,1040455770817552556),(1328,127008761258150),(1329,6899911046515867697290),(1330,1040450275608019079),(1331,1089973926376063122),(1332,1040455772025577647),(1333,3758489632),(1334,129205234262155),(1335,175929981100073),(1336,133603213631638),(1337,1845914700889494800027447644577810),(1338,1094498968963309715),(1339,1053958323832209555),(1340,73148646126798443791212718),(1341,14020966714426645872700),(1342,8929282604045384106171),(1343,202317119479885),(1344,8265082709507608813729),(1345,14765744203),(1346,111838699131638170830815314),(1347,8486430102296889712670),(1348,517964540790104090),(1349,1094477526137757862),(1350,968361341193699466),(1351,1040450275608092807),(1352,1504317188130594886),(1353,8560329705972183711912),(1354,8929174493463661822102),(1355,12618090908207934595091),(1356,136903762043084),(1357,1121523315976560841),(1358,1040450275608289415),(1359,12765664862997775466522),(1360,175925820325920),(1361,96768433111086),(1362,175925820260384),(1363,162179173138438),(1364,936862535503675531),(1365,32039854976035745423245318),(1366,465561775549407417097021457150760446427167),(1367,17531343052985563827470346),(1368,1414190210337841178),(1369,128658296430691),(1370,842273746773524627),(1371,856711332602670283501880361034),(1372,129205166981166),(1373,842273747646120104),(1374,8006855317920656318642),(1375,100616656707630),(1376,133603280773303),(1377,1657383493724545103),(1378,1121529911972421813),(1379,1914087023150121030),(1380,1292566082363932698),(1381,819742003734659211),(1382,129207784661194),(1383,1044962122311327951),(1384,1058462474557808840),(1385,118211460325511),(1386,1121530463204868153),(1387,1121523865060548665),(1388,129207784661199),(1389,73148646198862627717513254),(1390,120410080870557),(1391,8929206035155875651785),(1392,129206576603275),(1393,1040445877025063113),(1394,129207382008015),(1395,34456489031063754745643026),(1396,1585386922112057376),(1397,13960339531),(1398,121510599155912),(1399,940870701837821535947617566792),(1400,1094493471136735379),(1401,1121529913046376658),(1402,1121529913046393045),(1403,129206509478033),(1404,1058460275534569670),(1405,1094493471136465043),(1406,103367400792108542871592982),(1407,86441553801713007995387935),(1408,133603213525139),(1409,17531416866987303042629638),(1410,1666430276136091730),(1411,120960977641619),(1412,1040455772629557383),(1413,133605428519059),(1414,1044962121035997319),(1415,8670987648019868516524),(1416,1117019716349272262),(1417,102815948218414),(1418,114363102470279),(1419,12618090910408166268950),(1420,1504255607157899278),(1421,8966090515553747280019),(1422,4026990624),(1423,101167352037427),(1424,11437787517865735675935),(1425,6979977264),(1426,544999883657510952),(1427,111611974123661),(1428,9150679564477508681926),(1429,116009685147786),(1430,8375664079363223412871),(1431,14429708423),(1432,544995485342662717),(1433,32038674276311596202786826),(1434,544995485342662708),(1435,129205167079563),(1436,202317387923473),(1437,851283145454321821),(1438,103916399558813),(1439,1842004685268148230),(1440,175929981050912),(1441,1711543786435682336),(1442,213308745850927),(1443,1824007878944710662),(1444,123709890822301),(1445,222104838873135),(1446,103916399665322),(1447,12550840490),(1448,66524144730129),(1449,1094503917571219669),(1450,981904030141407378),(1451,32039412254177976394047494),(1452,109413152407687),(1453,8043708259925788049435),(1454,15100797085),(1455,71032730812578762820239498),(1456,133603280773267),(1457,73450914551754191149842636),(1458,1121529913046163637),(1459,129204361732241),(1460,1040448076048335047),(1461,127008761233447),(1462,104576031409769848825667615),(1463,13651113095330338922551),(1464,1121523865061097589),(1465,1950085030084952078),(1466,9187320822455069933703),(1467,981897974974750798),(1468,8966135548799832473746),(1469,1053962173465280650),(1470,118208238706835),(1471,1094498968694907027),(1472,1094498968963571890),(1473,1932092074401251350),(1474,73450582456316567458594962),(1475,1089973926376104075),(1476,3758481440),(1477,1040432681274695830),(1478,14698537162),(1479,63779392602162),(1480,1585320401323024416),(1481,8523413684433464967302),(1482,10551893420373029634070),(1483,57496048109911269118111202800784588822),(1484,1040450824424702118),(1485,1040455773166624934),(1486,1040449725651321031),(1487,164380478373928),(1488,1008927826459050128),(1489,129207314825423),(1490,1585320401255989280),(1491,1040450275608436886),(1492,14161272979),(1493,1040455769877831815),(1494,117659959222411),(1495,1089991520709853330),(1496,13892198475),(1497,6789226074074862731402),(1498,8486511180284925698087),(1499,8634085152673193787434),(1500,1040450824827379878),(1501,1116992773749678110),(1502,202317320953873),(1503,1035947225669755014),(1504,916146359274931756155043266610),(1505,129207784546474),(1506,927828394320977935),(1507,1116994974383554617),(1508,12322906976431257542726),(1509,113648177664750485858877470),(1510,58830449360938),(1511,409871001766641678),(1512,12617969311018801094687),(1513,129207717552333),(1514,224853953536049),(1515,9664471121),(1516,23575750664013640577925126),(1517,1089987120515678387),(1518,164378196393990),(1519,17531121683048928624328710),(1520,1585320401322639377),(1521,8523413693231168536710),(1522,1094503917571063974),(1523,1094503917638443174),(1524,127004733890631),(1525,995415378779332754),(1526,837765749569536138),(1527,12550791341),(1528,11812519982),(1529,6862999539571422969994),(1530,34456525915544702910005271),(1531,12765628834200420605963),(1532,73450730012249808406995078),(1533,12416573609),(1534,968374537145409671),(1535,100617059385479),(1536,119857237205085),(1537,4206118888374182133792),(1538,1089950282781990928),(1539,1117026313419038930),(1540,101716906614955),(1542,8486321992267675230262),(1543,1058470170803527855),(1544,1585320401054588960),(1545,128653464543262),(1546,7969961829223346978962),(1547,127005405601927),(1548,96768768680071),(1549,96768768532615),(1550,129758144512139),(1551,73146875099735434166681735),(1552,1657391190574424112),(1553,1657391190574424111),(1554,12765628834750780792858),(1555,127005338452103),(1556,1630361895557357615),(1557,981871586695684126),(1558,1094503917571219657),(1559,1121523315976298665),(1560,74961924229792541808378024),(1561,614089292400864661346956189867),(1562,335),(1563,123708951314577),(1564,11437373169657520111647),(1565,15637799081),(1566,70730646931632093517660294),(1567,846779546028138630),(1568,123159396450397),(1569,927841585306673206),(1570,8117490741968861659293),(1571,1441218405171912736),(1572,7600878300365559554063),(1573,25390246441291430295126031),(1574,14698561629),(1575,36574027811894756190429241),(1576,128105185665196),(1577,13208386729564038815782),(1578,15772377295),(1579,108202698242195238399959087),(1580,224308023345251),(1581,1094475325906346131),(1582,199018786078762),(1583,86871082672158),(1584,1117019716348870822),(1585,100615985381510),(1586,8707921672960638042284),(1587,12282224778),(1588,123159127916625),(1589,9150625516330956480680),(1590,1117021365884239977),(1591,1058472370632253579),(1592,14698537099),(1593,13355924648408021327914),(1594,9150679559526753427591),(1595,7018293144695921571928420030791706),(1596,963879732268687506),(1597,4026794001),(1598,18438258805648117498970122),(1599,1116992770998689846),(1600,8265069173412978876431),(1601,7453326878976280207414),(1602,129205167063215),(1603,7248511035),(1604,1094495120471548039),(1605,129207314825355),(1606,842273747042107549),(1607,2170366398229017461856369264246802),(1608,1094477526137757831),(1609,6899911046515666509959),(1610,162181455118376),(1611,1837521980254511180),(1612,936862535504175239),(1613,846779546565165203),(1614,12618036865563303231567),(1615,8486322015906839584791),(1616,1058448728514551946),(1617,1040432681274720431),(1618,8080110801832988901398),(1619,53331682918429),(1620,463919145969901590),(1621,66528171884636),(1622,930967483828784874551069016104),(1624,11437499272096421175318),(1625,1099011915513651410),(1626,1843320),(1628,1116978477548183583),(1629,846853145309220564801958363154),(1630,8486430115490425069607),(1631,1819487788522111016),(1632,828762948898177171),(1633,981870484633411611),(1634,2914851306263915266079),(1635,100061396852759),(1636,8486484121854260568154),(1637,8265123242997524987979),(1638,117659959279639),(1639,711654509138894875),(1640,1196798353319429846262175928238086),(1641,79167991570447),(1642,9150620988537844391975),(1643,133605361377430),(1644,6125438744705404038538038238920710),(1646,175925887361056),(1647,12282224775),(1648,6899911046515666370695),(1649,11437247068317056942099),(1651,1819518574713471015),(1654,1062225701984066208323351543830),(1655,146094153857944409387804352518),(1657,1099011913835569335),(1658,1058470171138973835),(1659,118761685672083),(1660,195612359892269427698423816207),(1662,11409891374),(1663,8634062628076712738963),(1664,3579087224650907090984),(1665,4427745561524495130673),(1666,1094498968963342483),(1667,747805852612901954708832616486),(1668,98967926202513),(1669,224306882388040),(1670,1058470171944280203),(1671,6863017558368784269427),(1672,222109000056931),(1673,127005875372078),(1674,129205167055017),(1675,102816485187731),(1676,1117019716348993711),(1677,12080971821),(1678,10847144907794660253719),(1679,1117019716348928166),(1680,114861530212022954393804848),(1681,12322780866295170981919),(1682,1359921),(1683,1914089222441812010),(1684,1585320401255530513),(1685,74961924229800240000458918),(1686,100617126535303),(1687,9150675058678522634447),(1688,120410483581067),(1689,1751932692720738310),(1690,9187573052624927580329),(1691,202317119479825),(1692,8966135553199758000274),(1693,1751930493697449994),(1694,58830382293040),(1695,202317321011248),(1696,136189122091238943172161781766),(1697,17833574498879822037737478),(1698,9150625516330956423214),(1700,8195009592078595304595239553302568),(1701,1823983689688825871),(1702,11142099159290017587238),(1703,111229809408600771780157470),(1704,15089792469102649106447),(1705,73450914551752541345202310),(1706,6368958884011645846577117779017768),(1707,114363102445643),(1708,202317320814639),(1709,13577857567431432994846),(1710,86441553765684210439553055),(1711,1094495670428688586),(1712,13651135613328006242354),(1713,27504981055796855435386886),(1715,102816418250908),(1716,1441218403963764753),(1717,8117414163180929843339),(1718,113260167282749),(1719,108202661326189092844003375),(1721,224854221987895),(1722,222853085496267777941774155791),(1724,102816082608267),(1726,13577857603715317104687),(1727,8486213898727913283599),(1728,102816082665617),(1729,16644489273),(1731,100617059377297),(1734,1040455772226789511),(1736,1116992772810154000),(1737,3984933619667954950176),(1738,981863890114289680),(1739,3579082724899838877728),(1740,32038674240282247750041606),(1742,8043744286519219970071),(1744,12027736552154121953286),(1747,1062978719843836077),(1748,436900295977967656),(1750,6863008500583537827867),(1751,297140974715045566830726447156),(1753,34456636623030741790441478),(1756,128656685768782),(1757,1117005969499996217),(1758,111829881506892948957519927),(1759,1053962166686457949),(1761,34759827421229969580310534),(1762,103366643605651),(1763,108203104088588605979025455),(1764,7600896314764337471503),(1766,10603995169),(1767,927827291655610446),(1768,113252852031503),(1769,13825220689),(1771,14020579451587936239676),(1776,1040450275608486038),(1777,1058470170803527819),(1779,1040450825364340943),(1783,129205234262189),(1784,1040455771018895529),(1785,129207784661197),(1786,108861315620945),(1787,118209782218911),(1788,100616052662407),(1789,9664077871),(1790,1837535176273002568),(1792,1117026313419055314),(1793,824257699600760977),(1795,1053944579131260967),(1796,968376736571383955),(1797,828762947891314822),(1798,936862533759131787),(1800,2031713),(1802,10552519427318371049494),(1803,1099011914171326642),(1804,968376736504135827),(1808,1035914782559707169),(1809,8117414168679964450956),(1810,1842005786659029032),(1812,114363102224523),(1815,129207784300683),(1816,215417284494804797527227973638),(1817,215417284605503281316334067727),(1819,102816418226344),(1820,282266651374322594358569009170),(1821,120410617757789),(1824,1094495120404177043),(1826,1089990421198299282),(1828,8633913996643820191879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538985,get4 s2538985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fa605c7270fd1 0x59c2f78b43037a 0x18ea657c2ef05da 0x18ee15682ab006a) (w 0x1aca06ec33101b9 0x23c1224cb7870e 0x170428485a6848b 0x22722e0c23b080e)) (q (w 0x2dea44ec05b03fe 0x247c3ee4cdb800a 0x21dc3ee491f8f36 0x161429985370a6a) (w 0xd441d248778b0e 0x314667875a99cb 0x1d72661ccc30f46 0x62c3da475d858e))) (q (q (w 0x110e3118442999f 0x1e52674c18b1149 0x30ec3a04ceb9b5a 0x33c664287409877) (w 0x53c545817b0a59 0x351e1848cba99f7 0x294a305c60b0b09 0xd4435686c30886)) (q (w 0xf1459c444380d2 0x35960fe858494a7 0x12b200cc0190a29 0x1fe627487f908ca) (w 0x40a6b8c93b018d 0x1c5fc41038216 0x2d146a685fe97f3 0x338a6a6c2910526)))) (q (q (q (w 0xe0c2a94ce38142 0x59428b4d7786fa 0x1a345304d7b82d2 0x36162838317185a) (w 0xfe4507842f1411 0x19a41368852885f 0x62c08f880d111a 0x13fc3d34a098592)) (q (w 0x30343cd4d898f52 0x362e2338718981b 0x7bc0af802519b5 0x363e34a83a899b7) (w 0xc642a886cd1add 0xc1c61a83a91296 0x366e42282508aa3 0x2aae01b837d1555))) (q (q (w 0x15a26cfcabb0519 0x2c422b4c55f1066 0xbf2419c5250bb6 0x12525a9cb53185a) (w 0x1f6a616c3ff097e 0x12326d1c10b1bf2 0x24026d2c3e901a2 0x5b45d74dab91f2)) (q (w 0x218c3a74dad8732 0x24341db858718da 0x60408f86e119c2 0x7b40f881ef032e) (w 0x5b4416850d1612 0x1d4c0a985990732 0x54c6d58dad0692 0x526d5c39902da))))) (q (q (q (q (w 0x1df439c8dad80ae 0xadc1f68b048e73 0x218c6bd8181030a 0x1bc42f8881109fe) (w 0x263c50087390d5a 0x6040d681df0362 0x1fa412782c10576 0x191c3a0826b14d6)) (q (w 0x12c02741858c56 0x21041c584bb092a 0xd241ae81850216 0x36ac0068baf19be) (w 0x2842025c39902da 0x7f4025404f80ba 0x36b2025cdab0e82 0x1dec087818583f6))) (q (q (w 0x337c315804b0e6e 0x2b62025cdab0e82 0x5b402584db0a16 0xda45d7404b8732) (w 0xa8a0d6c39902da 0xa3414581790456 0x13843a94179804e 0x1d3c2f886e70ea2)) (q (w 0x143458484970692 0x2ffa151c39902da 0x35942aa87410302 0x28bc3e887cf0f6e) (w 0x18321c5c50d1612 0xa8c24d84bf0e0a 0x17c437086e70716 0xedc1ea83d7023e)))) (q (q (q (w 0xe640b681ad19be 0x1f3c3db895c8547 0x13ec72284948717 0x5b40858da30976) (w 0xa8c66f89690732 0x7040e244db8096 0xb040f682bb0383 0xa3c5358b1d03e2)) (q (w 0x9400f80230516 0x12c15181ad0766 0x48c028401f89b6 0x14616a87628097) (w 0x7e0038005003d 0x14c41db8dfb1645 0x1434416874111c2 0xe640b68b0d1612))) (q (q (w 0x5ec2ee8546835b 0x1d9c2a441c5835a 0x358439d42a38a8a 0xd0415144db8e62) (w 0x6b40e2894d0766 0xa8e2b58d64838b 0xedc2858abb1b4e 0x47c37087410766)) (q (w 0x20b44ea839902da 0xed400f838906ee 0x13860d68005129a 0x4b40a6801b19c1) (w 0x20b40e2821109c2 0xed400f838906ee 0x277a00dc005129a 0x20b44808b7b0456)))))) (q (q (q (q (q (w 0x2f2a0a6c00502a6 0x130439a41c5831a 0x37e40e2810f0e76 0x1bec085875305d6) (w 0x47c53586730dc2 0x1baa0e2cdfb0c56 0x1c9c0e28a6b0be6 0x6c147814d0e82)) (q (w 0x6b400f839902da 0x1b0c38c8cec8037 0x6b6436873e829b 0x5b20e2c72714d5) (w 0xf2462742118732 0x12744628c230afe 0x16741c0874b0eaa 0x47c370874d0e32))) (q (q (w 0x1d3c4098da3003e 0xe0c2d683cc8983 0x209461187fb060a 0x1d243a980c103fa) (w 0x1a8c03687550e96 0x47c37d86e10d86 0x1d3c00d84c109c6 0xf32270c399003e)) (q (w 0x7f44128c230706 0x1d543a4846908c6 0x1b84036874f09c2 0x13042718399023e) (w 0x84610887410036 0x368c4098cfb0299 0x7c1db83d71036 0x5640bc809b161a)))) (q (q (q (w 0x238400d8211063e 0x258c53541798422 0x7b40f88d811b46 0x6c0bc81531b0e) (w 0xf5c4868d9e8423 0x8446c081531b0e 0xa8a0bcc1790036 0xddc08f8da70dc2)) (q (w 0x5741c483b5076e 0x16644a6850b1926 0x1d9c00f80051922 0x368a00fc74102f2) (w 0xa3c5c4415d8be6 0x5743a0801f0423 0x8442cc401f82f2 0x5e40ae801f02b2))) (q (q (w 0xa7c684401f8e82 0x7c0a981ed0b32 0x2fcc00dc01b02f2 0x31ea00fc153000a) (w 0x7c6c387210d96 0x39200fcda30036 0x854486807100de 0xa2c12c812f03da)) (q (w 0x54c14f828504b6 0x1400f815317da 0x114439f406f8036 0x368c037873d0e8a) (w 0xa2c04d80071766 0x7c14f8285042e 0x7e00281530036 0x1e92037c1850c55))))) (q (q (q (q (w 0x2e243a040e5902a 0x1d120bcc28f02bb 0xb2415642118036 0x1bfc027801484b3) (w 0x11944d0873f0cfe 0x13e08f862b08c2 0xa8e38c83b712ad 0x268439f8b3f192d)) (q (w 0xb8c151811f009e 0x7c3a08749001a 0x5743a688c519be 0x5e400f87410422) (w 0x1f9c4cf401f803e 0x1c60f404f9542 0x5e6104811482bb 0x228200fc5f3003d))) (q (q (w 0x368c00f8211816e 0x14724401f8be6 0x34e40488a708547 0x2e8a1c1c2391316) (w 0x1437144518122 0xd840238aa88983 0x18342be8c86808f 0x35cc64b44e19176)) (q (w 0x126c24b8c008a8b 0x7c40fe87008a8f 0x17764618afa8a93 0x1c62371c12f128d) (w 0x38022e6c1fd0b9a 0x301c4e646eb8812 0x1ce60108baa8e4f 0x31823b1c1571a3d)))) (q (q (q (w 0x1a0a0bdc52702f6 0x189432c82f114b2 0x106c2f447678ce6 0x285c33f85b50cea) (w 0x47c384866905d6 0x47c37085830a72 0xbac2bd85ea8bd3 0x20d44358c108efb)) (q (w 0x20b61248d488fa3 0x34420e8c1d10ac1 0x62c41f882f1a96 0x352c4a5850290d7) (w 0x7e42ff812b0c5e 0x62c614886b03ea 0x2e4c2298b7883eb 0x24940d18b4c83f3))) (q (q (w 0x175c659486b987e 0x240610487368baf 0x1e2a4a3c38905f9 0x2742239c2f908e6) (w 0x249c7114337866e 0xc6c4a3478b847e 0x21ce4398486924f 0x249e50383f9124d)) (q (w 0x177a4a3c2090e41 0x14043c440d581aa 0x180c4cc86c70b62 0x2f8a4a6c35306a2) (w 0x255e0aa8a6907f6 0x26c053881f0e91 0x262e250860c92c7 0x162c2dcc6f70b71))))))) (q (q (q (q (q (q (w 0xb2c2aa8723061a 0x183c2f886e70ada 0x1bde16487170c56 0x9da2dcc30d0b71) (w 0x864550880301e2 0x18ac32c86730522 0x36bc2c1498f8592 0x155439186f70b16)) (q (w 0x17c437388d70596 0x1c5c210862b0c1e 0x15b464383810592 0xb2c1998a288597) (w 0x203c2c182930702 0x19cc2f888d710a6 0xb2438b84210c56 0x1d02165c56d190e))) (q (q (w 0x7c40fe86f701a6 0xb2e3d587dd0596 0x1dfc081c09b0205 0x8644c78aa104ee) (w 0x196433982cb0522 0x2652165c7ab0c56 0x12321f1c4a507c6 0x1abc06586ff0106)) (q (w 0x22c41d2458b8d86 0x126424a83490936 0x2c7430c80dc8def 0x12cc3618923194e) (w 0x12ce1e08ca681bb 0x18661f5809f172d 0xe9a458c707192d 0x248e49583c10882)))) (q (q (q (w 0x2dea12bc2571129 0x2c724c7c3b5007e 0xc3450b871704a6 0x27560aa8ab493a3) (w 0x14b2228c4510015 0x2be24efc17702d6 0x28aa1e7c949079e 0x11dc23a849517a6)) (q (w 0x2c7415386449423 0x172458e42a78dfe 0x98613085a48b93 0x60424b89bd0575) (w 0x15b44ae85550692 0x28a62d587ec937b 0x13f45634a2b8eaa 0x28ac3a989f90be2))) (q (q (w 0xbfc226874f0a66 0x117c1af8af910f6 0x11dc3aa84711292 0xa8c005435f8e8e) (w 0x7540b685c10e82 0x19f419588c71b06 0x16d40b381b30256 0x1e0c2c1855704a6)) (q (w 0x14cc2b687ed11e2 0x47c370837b08be 0x1d442f886e71022 0xd841a484770eaa) (w 0xd863a789490e8e 0x11dc238844d13f1 0x1d1c4428361075a 0x276a1b0c50908e2))))) (q (q (q (q (w 0x22142f888110d8a 0x11dc3aa84710e8e 0x7c40ea8aa2875b 0x6dc09a832b10ee) (w 0x145c4ed85530302 0x20443738019179a 0x16bc2d683490dc2 0x1fb41d6811f0be2)) (q (w 0xd843a984ff0a66 0x1d5422f843b0e9e 0x1d444a4837b08ee 0x1b9c50f8b1086c3) (w 0xc6c3a884770be2 0x22141b0887b0692 0x22141af874708e2 0x1d4a1afc4710e8e))) (q (q (w 0x33ca1b0c7551452 0x16921d6c831089e 0xb241568217157a 0x1cfc1d6874501a2) (w 0x16a41478d831bee 0x18ac3f688f10c1e 0xd843eb874b09ee 0xd7c1cc847508be)) (q (w 0xd8623b87550e9e 0x17fc1f3862f1509 0xeb62d581bf166a 0x32ac2528a170cfd) (w 0xc64379824f075a 0x20b21d6c53902d2 0x12942ba8b350cfa 0x16ac1d685ed0bd6)))) (q (q (q (w 0xc64379811f0e12 0x2c421d6c53902d2 0xf84226859109fa 0x173c1d6874b13de) (w 0x47c18c86fb0de6 0x117c3a985ab0c22 0x143c2a6894906f6 0x16b623b875506c2)) (q (w 0x16b4594844d1499 0xd84238847508ee 0xbfc3498bc886c3 0x11361e2881d0be2) (w 0x17c422686e712dd 0x13f419e8832889b 0x1342f886e7099e 0xf844c387528b5b))) (q (q (w 0x1ec3548cab0e12 0x1ee2b684a905aa 0x1cf42d6844d0e41 0x11c44a4847500f6) (w 0x13d41af84770eaa 0x1ee1b0875109ee 0x113624a84031421 0x1c5a23ac9110e81)) (q (w 0x11344a444a98b56 0x1ee03d874b09de 0x16d433f830d1841 0x1fb41df86e104a6) (w 0x15b43c1811f11e6 0x1d444a4837b08be 0x1d54299836106be 0x1ee03d874f08ee)))))) (q (q (q (q (q (w 0x2f22129c2171945 0x2cc435435f986a 0x32d21b0c10911ee 0x213c0fe8743100e) (w 0xd843a081050216 0x1c840bc873c889b 0x11343a2897316ba 0x1136457875282f3)) (q (w 0x11de104810f1175 0x189c10b8d2d0dc9 0x7c431d828f1b06 0x23143f48b1d0e82) (w 0x29bc3a882c91682 0xba42c344ef8eaa 0xeb435944f58ba2 0x13d429985390efa))) (q (q (w 0x13ec1db89670826 0x15cc277810b021a 0x1c24330849b0bd6 0x235c39086690df6) (w 0x11dc08f86ad1002 0xb2425485ab0be2 0x138c3a985f30eaa 0x1d140bc873f00f6)) (q (w 0x4d42cf8284875b 0x14cc17f851708aa 0x1584282874f13b6 0x181c0c086c9115e) (w 0xa3c3a885891aaa 0xa64690856b0aea 0x1d541748d831226 0x17c440888d70592)))) (q (q (q (w 0x14144ed874e89df 0xcb400586c90e16 0x16dc59285dd061a 0x15ec2e885d50b52) (w 0x259a27bc1f10b12 0x18ec27d82171c2e 0x17ac42b849b0b52 0x1d0431384f7190e)) (q (w 0x13bc42981f103fa 0x204416483ad0ea2 0x1ab444b86610be2 0x19cc537811f0df6) (w 0x17cc3aa87450c56 0x1cfc08787210216 0x200a277c17900f6 0x259c06883f91362))) (q (q (w 0x126c4f084fb0e96 0x13bc38b892f0b52 0x42c1d686ad112e 0x1cfc08787210592) (w 0x13be3a2817900f6 0x29943a5809b1269 0x141c3a844f79912 0x5dc2c18c6b0ada)) (q (w 0x19bc0f688d703e2 0xb2442e899d02aa 0xeb427781778a62 0x1d2a29cc5f30e8a) (w 0x257426783491abe 0x13f446f87510e8e 0x21843348be711de 0xb2442e899d02aa))))) (q (q (q (q (w 0xeb427787450a72 0x253c06345398be6 0x55445e88ef062e 0x13bc164817710ba) (w 0x14e42f98745075a 0x1d2c04d897a82ef 0x385229ccd5d1286 0x3784503809b10ea)) (q (w 0x19a430d85390e8e 0x5dc3a081fd154a 0x1d140bc873f09ee 0x5de03d83ad09de) (w 0x13bc27bc8150e89 0xf5c706800a8a73 0x7c43908af11356 0xb2445d847710ba))) (q (q (w 0x13bc3a281790e7e 0x14e43a0807b075a 0xc346fe45398be6 0xb245a083bf0e2e) (w 0x14cc45d8a3d14fe 0x13bc3a285f30eaa 0x1b8433481770e9e 0xefe08f85390e8e)) (q (w 0x80c02f8193055d 0xb245a08a6f0cc2 0x205435688bb01c6 0x1d1c33484ef0eaa) (w 0x1d2c068811f0a72 0x1cfc1d683bf13c2 0x64e2f9874502f2 0x36c53d84231a05)))) (q (q (q (w 0x2a9455085ed0186 0xca425d873d0d96 0x64c24d841d018e 0x19a430b87090a72) (w 0x16242778177023e 0x1cfc03d8745075a 0x7c464240db82f2 0x337417787510e82)) (q (w 0x186c44b8669125e 0x26c4b480f90c3a 0x1cfc03d897b0976 0x5de24d80db02f2) (w 0x10b440283e10c85 0x1d2c063839902da 0x36c0bc807b02ee 0x200465a41778936))) (q (q (w 0x5dc0c9c7530936 0x1abc3dd8c9882ef 0x115405c83e10d86 0xf4c58d893902da) (w 0x1d2c06383990622 0x5e403d84bb1692 0xaf2063c49b01b6 0xaf66448af10472)) (q (w 0x30543218251126d 0x1d1c45c8741057a 0xbfc188809b0692 0x100c4bd894f1276) (w 0x25a4062874b10fe 0x36c0bc873f0e7a 0x5dc0c980c700f6 0xb54063873c82ef)))))))) (q (q (q (q (q (q (q (w 0x13fc26740c782ee 0x4ac5a383ee8327 0x1a40f08139027e 0x1d4450e874103fa) (w 0x1abc32386d90326 0x1d1c361862b0d5a 0x11f456f874f0a16 0x1d2c19480c70ea6)) (q (w 0xb4439e84bb1692 0x1ec0bb82d505a6 0x126c06d81790e7e 0x1d3c346852c818f) (w 0xd7c298853305fe 0x7f43a088d10f06 0x20ec3a5880f03e2 0x31c06d83d70e8e))) (q (q (w 0x4e62f9875500f6 0x8e409fc8d1059d 0x7f43a9874115e2 0x275c42e84a903e2) (w 0x42c090873d05aa 0x36c2b6813909f6 0x17cc3aa807b018e 0x7c40fe8cf08273)) (q (w 0x64e16a87e902ef 0x36c08581210e7a 0x29f215ec1390ea2 0x273454e83f9134a) (w 0x1df2167c8d30016 0x29b459a82c10532 0x1b8438485850b0e 0x16ac315811f0ce6)))) (q (q (q (w 0xfe445a83368623 0xb3c18887530472 0x2cc42c342cf8826 0x19cc37082eb0b0a) (w 0xb3c6c1862b023e 0xf640bb84130eaa 0x13ec1eb896707b6 0x1ec09c8751057a)) (q (w 0x4e62f980c701b6 0x17ac46b85c90b05 0x5de1778a3b0cde 0x7c40fe813f0e81) (w 0x1d4c578823902ee 0x64c3a8856d0952 0x48439e82d510ba 0x4e41db84fb0216))) (q (q (w 0x1d5403d80c701b6 0x2604531407b8be6 0x1bc14787411c12 0x201c3a18a6d14d6) (w 0x31e08787550412 0x1d042998d190e9d 0x18ac2d581850d2e 0x201c3a187530a1a)) (q (w 0x15b408787550412 0x20240b641398ea2 0x1d0c06387510272 0x43c3f482c1100e) (w 0x1ec39087550412 0x5e439f80db0be6 0x1643c3899080f7 0x36e5f28752818f))))) (q (q (q (q (w 0xb9c446413985fe 0x127c316413f914a 0x4146e64179893a 0x24120c2c10b0e9a) (w 0xcf20c9c137058a 0x1361e88389009a 0x88448b81d50555 0x8e60c5881883ab)) (q (w 0x88410c821f03e9 0x17c411c86470dce 0x2e043a941f58c56 0xaf60af87408473) (w 0x1d020e5c1cb0ea5 0x1643c842cf97f6 0x374c30642e78e52 0xcde03d87488623))) (q (q (w 0x1d4a19ec2ff1aad 0x13f42c783ad8b4e 0x26cc19b43bf87c2 0xfbe053833687b3) (w 0x1e22209c3c51139 0x1b9c2a989950bc2 0x38da20ec3510be2 0x108e0d28b4f1a2a)) (q (w 0x1d4a23ecb010ea5 0x257c5b044ef97f2 0x14e611e85a3141e 0xa6414d8a391a41) (w 0xbae33f830d05d6 0x1d022c7c0011a8d 0x1a4505425184a2 0xfa42d587888b4f)))) (q (q (q (w 0x96606882588b5b 0x16d625385730e19 0xe922e0c0cb0c31 0xa4431d45c9946a) (w 0x32f22e7c1670442 0x1d4a2eac57700b6 0x8bc3a944038806 0x8ce1198752845f)) (q (w 0x1d4a11ac2350ea5 0x168c3a945bd8b7a 0x16862d087528b47 0x1d4a2d2c5a50ea5) (w 0x21143a945078a0e 0x14362c4850c8bbb 0x1d4a2cdc59b0ea5 0x1624120459f8b3e))) (q (q (w 0xfe61fc87528483 0x1d4a1fec3fd0ea5 0x162420644018802 0x10462c48410881b) (w 0x1d4a204c4090ea5 0x16ec3a94407880e 0x8f611e87528b77 0x1d4a11dc23b0ea5)) (q (w 0x162428546179276 0x18664bf87528a17 0x1d4a313c9f90ea5 0x26d43a94643936e) (w 0x1aa64b087528d2f 0x1d4a359c9f30ea5 0x1fd43a946c5949a 0x1c2e50787528dcb)))))) (q (q (q (q (q (w 0x1d4a3c3caf50ea5 0x28843a947bb949e 0x1fb659487528faf 0x1d4a3facb0b0ea5) (w 0x270c3a94805970a 0x20665b287529013 0x1d4a416c589170d 0x2d843a9483196c6)) (q (w 0x21162c48c049077 0x1d4a42bc9310ea5 0x2a2c3a9486193ce 0x21de562875290eb) (w 0x1d4a43dcb790ea5 0x335c3a94345868a 0x2276682875290ff 0x1d4a457c8c30ea5))) (q (q (w 0x34e43a948b593ca 0xe161c287529173 0x1d4a42ac8550ea5 0x162469748bd9a6a) (w 0x234e2c48a329187 0x1d4a278c58909e1 0x162454a48df94ea 0x103e2c4840e91df)) (q (w 0x1d4a482cc750ea5 0x162412149319c82 0x208e2c488228487 0x1d4a3b2c7650ea5) (w 0x357c3a9492d925a 0x131e26387529273 0x10ca12ec25d0ea5 0x162453c44338b12)))) (q (q (q (w 0x25264b587529277 0x134a0b9c58902e5 0x1be43a944d38b12 0x25865f387528df3) (w 0x24624b5cac10ea5 0x5b43a949198b12 0x9f613e875282db 0x1d4a3d6c5890f59)) (q (w 0x1624533496f94e2 0x25fe2c48ada92f7 0x102022c5890089 0x2bcc3a940418b12) (w 0x261e2c48bae9303 0x1d4a122c5890489 0x35c43a9499593c2 0x26d65bf87529363))) (q (q (w 0x1d4a4dbcd850ea5 0x7e43a949c396a6 0x5762c4815c83f3 0x1d4a06ac0d50ea5) (w 0x366c3a94927924e 0x10be217875293af 0x1d4a4f0c58917b5 0x11cc3a947278e4e)) (q (w 0xe0e1c1875288e7 0x1d4a0a6c5890299 0x175c3a945898dd6 0x1bae62d87528baf) (w 0x1d4a4f2cd530ea5 0x14e43a9426184c2 0x1f1c0c581dc8a73 0xb2430547538f46))))) (q (q (q (q (w 0x332c1c5460b945e 0x27be20188e493cf 0x10c406f82630131 0x174204ac459012a) (w 0x101c04a40998b56 0x2b45be823d1076 0x140d3815e812b 0x98e6c18a6a81bf)) (q (w 0x10c62f884ff1a4d 0x155241dc7b30f6a 0x17c437389551992 0x1f0c23387ca93e7) (w 0x1e6c4aa879093f3 0x26c44a8d9c9417 0x1ea416f87a6941f 0x287e41f87509423))) (q (q (w 0x14cc6294a218c8e 0x5543a987409453 0x82c2c14753826a 0xf24329420b8b0a) (w 0x1e94495879e8ca7 0x28ce11086449457 0x1fa251ac2210d69 0x32dc2f54a3b8582)) (q (w 0xc62332c5ab0cca 0x293e58b8a4d8d42 0x1d0252cc033153d 0x8340f64a679906) (w 0x72416d4a698296 0xecc1fc888485b7 0x12ec5414a7188aa 0x29e60c0854894eb)))) (q (q (q (w 0x125a53dca1d1525 0x141c50e4a7d86c6 0x2a2e1368592950b 0x224254ac5a90ba1) (w 0x245c3b74a9d80ae 0x347413a4aa99872 0xce45cc4abd84ee 0x19bc46b85828673)) (q (w 0x21fa560ccdd03fa 0x23e4028239011e 0xf961f284210f11 0xcce19983050a29) (w 0x5e433c83e9002d 0x96c0458240802f 0x325a045c2b901d2 0x69428640e9861a))) (q (q (w 0x96e415850c8483 0x2eda402cbe90b2d 0x422188c8d90622 0x2d3c0994ac593ee) (w 0x2b6e14a82ec958f 0x42c0f8885b0fd1 0x2c62881050462 0x27ac6bc81ed0a4e)) (q (w 0x117c264485b8a1a 0x359c47c82650bbe 0x27dc0a58847167a 0x27ac00481090136) (w 0x2b7e29082ff0a1a 0x2bc60058bad0211 0x14344f5875515be 0x1c4371485b90b6))))))) (q (q (q (q (q (q (w 0x2b7e1d988d1020a 0x30b408585430e99 0x4145d48495096e 0xbf456f800b16f6) (w 0xe246288341076e 0x27ac42d85250766 0x3454563485b8a1a 0x216e42d81a5834a)) (q (w 0x35e42fc89d510c9 0x27560aa801b117e 0x2b6a563c50d1a3d 0x9e416088870cd2) (w 0x2b1c09a8743108e 0x41408585c51b06 0x4240048ca10136 0x216e4ea874910b6))) (q (q (w 0x2bc4613824113d5 0x2e3a120c9d510b6 0x42c42e485b87d2 0x1fa24eac2c1020a) (w 0x211c0054ac783e2 0x1d0c4b8864495bf 0xd443e549719b06 0x42404d897095e7)) (q (w 0xfec297497193aa 0x2756286824117c6 0x6042f982d70621 0x23940858b4f15be) (w 0x4245d68b2b020a 0x30bc09989d502ae 0x25c40d282410a1a 0x55412d8956834b)))) (q (q (q (w 0x6963a08241034a 0x23a454485e5171d 0xe8a120c22107d2 0x15b4218425b8692) (w 0x27560db81948623 0x13ea56fc4bb0929 0x119c2bf4af5876e 0x2dc0ae4af9852a)) (q (w 0x103e05b840e82bb 0x2bee250856d1b25 0x2a72580c3cb1671 0x208c20841ff83fe) (w 0x13a2411c39902da 0xedc2c2487390e6 0x2c1602b84ec953b 0x1c82355c0d10d55))) (q (q (w 0x1ec4204b0b960a 0x26c39f8b0b161b 0x1044cd89269617 0x1aae355899e8083) (w 0x3b4092842b1109 0x121c661849b156e 0x1d2c46783e1091a 0x1fa2092c2c1056a)) (q (w 0xecc01e8125161a 0x7ac0f881ef0502 0x26ac005836b007e 0x2c2c3a08091089e) (w 0x49639f83b50692 0xad622789ab14a9 0x2e22215c1f114d5 0x7bc1eb87410fb6))))) (q (q (q (q (w 0x49413f828f0766 0x9fe1da82b5007e 0x38442ef853101cd 0x1b8437985970f6e) (w 0x1d0410b811f0632 0xf840f78041050a 0x10a41fc83b7089e 0x1f34299897e8083)) (q (w 0x27c42ef8e110fa6 0x12843d242b5826a 0x21c43a986ab090e 0x39c37686e10c8e) (w 0x2b3c3a08531057e 0x10414082b5117e 0xedc22783e10136 0x1f6c1fc850d0852))) (q (q (w 0xecc1eb882707aa 0x49413f83490e7e 0xed401f836d06d6 0x24422789ab0016) (w 0x334c1eb88128083 0x13b418c86a1088e 0x1d2448e82a30e82 0x2ec00f801b121a)) (q (w 0x1cfc04883e10136 0x212440940e78082 0x1a8431184471216 0x1d043a483190d86) (w 0x7c436587e8824b 0x7c00d812503da 0x1cfc1f0809b0176 0x10407380911656)))) (q (q (q (w 0x1f6c42481ac8177 0x10602089c90176 0x31e205dcb830d85 0x106048804108a6) (w 0x1ca439a8dc70e6d 0xedc1a4887281cf 0x496011890d076a 0x49205ec0410179)) (q (w 0x30ac092427f8942 0x1d2a092c7770eea 0x202c3a6427f84fe 0xf84092874b076e) (w 0x24402080b915a6 0x114c48e87db017a 0x226c05e4125817a 0x1e245b8873a856b))) (q (q (w 0x39c27f8a290a62 0xc6436681ff0e6e 0x196409e8883027a 0x44458240e78c56) (w 0x13b2088c7350f9a 0x44407388410f02 0x113c1f0809b0e82 0x154c0db8bde81cf)) (q (w 0x6de0e985590223 0x35c30284ad17c1 0x8840db87370f9e 0x47c35c85970446) (w 0x1ab436c83190de6 0x13b437f802f1566 0x2e6c04d800d1082 0x39c3a1800b0a1a)))))) (q (q (q (q (q (w 0xd2423f809107c2 0xfdc1ae82fd0652 0xad41b58b2b1736 0x100c02081250a1a) (w 0x209c1d940e7817a 0x2f41fb845301ce 0x6044bd876e81cf 0x1b642cb85590442)) (q (w 0xc6435688cb0de6 0x39c3b6877b0ef2 0xd241b58b2b1736 0xf84201850d056a) (w 0x49405e80410122 0x1040488aca81cf 0x1cac0fa87368083 0x39c2298b7a836f))) (q (q (w 0x10605e8041024a 0x106020807b0179 0xbfc05d40bd89f2 0xecc22980be81cf) (w 0x2f605e8091121a 0x42c365868b1815 0x102c082897305f2 0x2440058d311046)) (q (w 0x10405e80b50162 0x10405a8748817b 0x224c0aa81ae824b 0x13e405e41af83da) (w 0x6bc0f540bd8082 0x7d6638840a835f 0xbe417d8a810d15 0x208c08281af03ea)))) (q (q (q (w 0x2f4048800b07be 0x6be02080b50162 0x7fe14085230b45 0x235c4348ae91af9) (w 0x14c466e866f0ce2 0x1b2c0c283b70a4e 0x1e940fe860a856b 0x3374338886915d2)) (q (w 0xad428e827d051e 0x20a436585f503fe 0xedc3a080b1076a 0x10a404880b51046) (w 0xff40d780bd030a 0x1f0a0ffc041104e 0x21c4434848715d2 0x236466e86690ce2))) (q (q (w 0xd240c283b70d96 0x208c3a083e103fe 0x2f44d18091016a 0x209c1fe81af0082) (w 0x6bc3188410835f 0x209c2138091016a 0x104440441af8082 0x6bc62a836d18de)) (q (w 0x1041e88091016a 0x6bc46e81f4835f 0x10405a80bd0122 0x2d42fc8040816b) (w 0x26c07383b2816b 0x2d605a812507c2 0x4961c789a3164d 0x1d320d7c48f17d5))))) (q (q (q (q (w 0x2cc52a41f5817a 0x265c3a540b38082 0x1afc69441ff87c2 0xdac0ff427d927a) (w 0x2ce0fa83490166 0x209c6fd880f0ea1 0x150a0ffc3b707fa 0x7fc20688dd1346)) (q (w 0x28ec07641ff876e 0x49446e8127011a 0x2fbc0f880710dc6 0x1d04488810503da) (w 0x7d405e83b303fe 0x8c0208021035e 0x2eb41bb8091017e 0x102a046c0b50166))) (q (q (w 0x9fa05ec2fb06ba 0x2fc05e808d06d2 0x2441f081f50166 0x114c4ba408d816a) (w 0x2341da80b50046 0x9f2011c0411396 0x257c2d240418796 0x18ac2ea8b72811b)) (q (w 0x28941fa4091911a 0x32a405d8415010e 0x1bfc0178065060e 0x2c8415c40b389da) (w 0x340a05ac2c105ca 0x67458e87e90842 0x17241d340bd8e2e 0x7d662f82ee824b)))) (q (q (q (w 0x4c414f8c930b31 0x9f61388a6a83ff 0x9fe50380231bc1 0x14c454a42b59532) (w 0xe9e0da8b3286d7 0x20821e8c50715b1 0x269424a43d5863a 0xcfc13f43f586c6)) (q (w 0x9fc2388820867f 0x7fc5ba44118636 0xbe420586c483ff 0x17cc41987ed0d1a) (w 0x1c00280db0a0e 0x20241d983728843 0x38bc2a5881b05ee 0x36c37281710be6))) (q (q (w 0x109e21085071726 0x17cc3f682f90d89 0xbe42f987ec8853 0xa044e785a2889f) (w 0x102c17e845b0a7e 0x2f0c4e18429089e 0x1b9406d8507089a 0x2022214c009084e)) (q (w 0x22d42a5844f85ee 0x141c214803f038e 0x109c06d86e502e2 0x8ec098885682e3) (w 0x1a341c1800b0356 0x55421085071622 0x17cc0b880db084e 0x10a611d800a8263))))))))) (q (q (q (q (q (q (q (q (w 0x273c3eb44718e16 0x2f0c1b989c314e2 0x17cc098844d070a 0x1084213817108e2) (w 0x17cc36241318a0e 0xc5c1b980090816 0x2f0c1c282fd0626 0x21820b8c1310a0e)) (q (w 0x152c012800b06da 0x141c2bc812d18c2 0x113420083f9062f 0xbe40988bc3070a) (w 0xdce2f9850702e2 0x152c1408a7b10f5 0xc5c096845918c2 0x270c1c2844d0af2))) (q (q (w 0x1c2c17c81311786 0xdcc2f9850702e2 0x7ac0968c3086e7 0xdcc11d8579039a) (w 0x1c2c17c8bc3089a 0x5c62f9850702e2 0x8fa0f5c31315a1 0x101c00543738516)) (q (w 0x1b1419183210817 0x7ac50282f70be6 0x1eec01f81310a0e 0x297c4e241eb82e2) (w 0x17cc11d82351866 0x281418f86430016 0x7ac17c82fb0e16 0x4c428387bb007e)))) (q (q (q (w 0xbec40441eb82e2 0x8d60b881eb0ab6 0x141c097822f1525 0x71c0a7823e8843) (w 0x71e28389610842 0x152c0bd812f06e5 0x5ee28381c70676 0x215c42a812f1861)) (q (w 0x2c71781a902f6 0xc8c2298321080e 0x4c428385f30d8a 0x8d40b881eb0ab6) (w 0x7ac2ad844e8263 0x1f8c098417b82e2 0x5c40f5855b02f6 0x15042e14131846a))) (q (q (w 0x133424a4171825e 0x17c06780fa82f7 0x8d659d84c683d7 0xc8e07c87e705d9) (w 0xcee104810f14d5 0xdce28a84570b2d 0x13ea210c4bb09f5 0x35fc65e442792ce)) (q (w 0x114e08d8df6889f 0x3e222bc0d10e95 0x22f43a044719592 0x14564f68446891f) (w 0x9ec61c802f0c99 0x189432c86670d06 0x156e2a089608ab3 0x1ddc39984770f49))))) (q (q (q (q (w 0x83610687408b87 0x47c35c8bd715d1 0x17564df87968b93 0xbfc18d86b70e91) (w 0xdae1b585a28c17 0x18c617e89c3174d 0x102e22c8a650815 0x26dc37285db0fd9)) (q (w 0x176e0028a650642 0x167438c84a306b1 0x101c21786c48c87 0x71a217c5070012) (w 0x56a11fc23f1486 0x69c11f8857025e 0x18c417b8bc3071a 0x2c283887b07f2))) (q (q (w 0x11620adc5db085e 0x8fe4e1863107f2 0x2c1c68de302b5 0x176c217823f0a0e) (w 0x37ec5e2856882b7 0x5f41c6c07718d2 0x215c09981c71be2 0x5f63a085070262)) (q (w 0x1a40f188370fed 0x3ac6b586cb0ffe 0x4d42d4895f04ce 0x4bc1178c610b46) (w 0x56c427873f02fa 0x2b8401d89b10e82 0x6840d487bb0726 0x10bc005803f034e)))) (q (q (q (w 0x2f0c0c082fb0bb6 0x3ae0988507047e 0x141c4f188b50265 0x5bc084838c82b7) (w 0x4c4099855b02d6 0x1b2c560416b8a0e 0x14c4084878b12d2 0x4bc2de8a930b46)) (q (w 0x15ac1c9815b02d6 0x207c4d8855f0e82 0xd9c0d381a10352 0x8fc5e180090076) (w 0x175a0adc0eb0a0e 0x56c005840b080e 0x3ae43f85db01d6 0xc84419859f08b9))) (q (q (w 0x36ec5c4415b94ca 0x5be6c18b8882d7 0x18603380610bed 0x1562033c09b103d) (w 0x18ac535806303b2 0x1a1a0bec0a709da 0x119401780cb0026 0x293c27686ff0176)) (q (w 0xd843a041a187d2 0xbc3838676838f 0x26645e78487091a 0x8fe1f4846908c6) (w 0x5e2133c89715dd 0x188c1de81eb1a76 0xd8636187190b3a 0x13940bc832d06bd)))))) (q (q (q (q (q (w 0xe366608d0e86cf 0xe4e13b888f01f1 0x176c010832101b5 0x101e471893e8043) (w 0x2c42205c415090d 0xb646f744158636 0x6a428388aa885f 0xbb40b38d5488bb)) (q (w 0x1396339860f05de 0x1c622adc7650e81 0x180a2b4c4c9073e 0x27fc13d8ce70282) (w 0x1c1c30645d7814e 0x325c0a183b9060e 0x15a430186050c6e 0x1bfc27680cd00ca))) (q (q (w 0x15a636186950372 0x49636186950249 0x3aa2edc1550dd5 0xedc09240ad815a) (w 0x18c600480b8824b 0x77a337c00510d5 0x3ec338c2ef0552 0x18ac31186730c8e)) (q (w 0x5cc10a46778d86 0x856474874282e7 0x13b2343c3b70c19 0x333437f468b814e) (w 0x1aae1cf84488d1b 0x4461a8811118e5 0x7ee0fd805b03bd 0x1afe195838113d9)))) (q (q (q (w 0xa542e9858d04ed 0x174e0d98ae68b1b 0x29ac169829b0bfd 0x47c3348b410fd2) (w 0xc1c54b8d748dcb 0xa3c58f46eb95fa 0x19a43a288530e46 0x7c40f78181023e)) (q (w 0x1bb60a9882b03da 0x1c2e15580350559 0x1ca6401826f0dfd 0xb361668ab10bdd) (w 0x1dba39ac50710f5 0xb9415547538226 0x18ac304860f1962 0x2a223b2c2210632))) (q (q (w 0xf0437b47818936 0x1e262b689548def 0x37616a80dd0fd1 0x1b0a3c5c13505bd) (w 0x1b523ddc3071b1e 0x304412786d5866a 0x19a435c82ef05e2 0x144628885928faf)) (q (w 0x2b6a12bc2571715 0x1832367c6cf10be 0x1a541dc83a506fe 0x19458147e38d86) (w 0x188c0f584ed126a 0x6fc3eb47e78d86 0xea23f6c5870b0a 0x5e23fbc0650616))))) (q (q (q (q (w 0xe94009832d0bee 0x7ac06584830746 0x120e4d18d948747 0x1d023ffc6090631) (w 0x1ec3a648099086 0x206e09a827a9017 0x126c46c83f70871 0x208603d81848873)) (q (w 0x1f32411c5090c4d 0x1d4c3d2482b9c42 0x7b460481ee8ea7 0x20de41383b083db) (w 0xaa42ac45f04fd 0x1d603a807902ea 0x1e647482e51465 0x174242fc2070bfd))) (q (q (w 0x43c5dd477d8efa 0x83c1a1486b9b22 0x543154873825e 0xa8a43dc1fd002b) (w 0xc7c20f48838036 0xaaa20fc00511c2 0x17fc6a6818304da 0xa44172818900c2)) (q (w 0x18632382e90526 0x223e37f8a3f0859 0x325c224832b0989 0xc3a449c4af1a16) (w 0x9ea187c62d0cf2 0x19e631586591c0e 0xb7a44dc0cb0dfd 0x2f3245ec0110026)))) (q (q (q (w 0x9ea467c035006e 0x6ec3e148e38442 0x59c4fa41bb8ebe 0x27c22086dc8ebf) (w 0x3240b285688883 0x15a63338cb104f6 0x2c720cbc1970e81 0x2fbc3a0490b851e)) (q (w 0x1b6e36d8740923b 0xefa493c0b30f89 0x4f46b7827b042e 0x24f658b87ca877f) (w 0x1d02177c2c505dd 0x108c3a047638ec6 0x13b435186aa8847 0x4e2355c7190d86))) (q (q (w 0xb642634139826a 0xc043dc4235846a 0x25d63e587dd0efe 0x27ec3028c590665) (w 0x1a842c684468667 0x1d022c6c7ef0c12 0x233c07d497f950a 0xbc1c085149333)) (q (w 0x1674351832b0026 0x1b0c26486ff09da 0x536527814d0f86 0x4c2ce86bf0e31) (w 0x111c37f84ed005e 0x13241c0c6c30d46 0x1afe164899c8a2b 0x11224cdc3fd1301))))))) (q (q (q (q (q (q (w 0x32a435187b10702 0x1aac3e643818d86 0x2f621c0c3810f66 0xcac00b49a58026) (w 0x167438c86a30182 0x2a1c26440178d86 0xedc38c432b8702 0x3ec01b87ba8993)) (q (w 0xef464e8dc300be 0x189435086930e0e 0x17c42ce8719014a 0xc1c654862b0632) (w 0x26ae6078740877b 0x1f0a215c28f0855 0xb8c2e747f38fe6 0x1a842c6893c85c7))) (q (q (w 0x90e1218c6a8b1b 0x2ab22e7c0a711c5 0x2e441e083070e0e 0x1184232871291c7) (w 0x1f841838b910782 0x1dfc5dd857e8e27 0x227c5098c968fc3 0x1e4200bc0170342)) (q (w 0x68249ec0a7077a 0x26c63bc87c5193e 0x2e424dbc92b0f65 0xcaa458c4411162) (w 0x26846e1432b927a 0x1cc423b87a2927b 0xfa420e49c58eea 0x1dcc46587750ef6)))) (q (q (q (w 0x22ec1718aa0883b 0x1ab4330811f0cd2 0x1e6c180879485c7 0x273e40a82e28ee7) (w 0x117c078878109f5 0x1a8c08580c10176 0x38a3c0c3e90d86 0x1e3c675801714b2)) (q (w 0x5e36186af0f2e 0x29c33381a10fe5 0x1d243618623002e 0x6863338c76802f) (w 0x2f24f1c1ed1715 0x1ef427049ed8592 0x1f6405987b893e3 0x2af24fac38108ce))) (q (q (w 0x110464b49fb992a 0x7cc27244418d2a 0x55412b89e283e7 0x18341ce848a84af) (w 0x28162d3874093c7 0x281e37f809b04ad 0xd9a509c0d10e89 0x1e743ee83611a76)) (q (w 0xd86361862303d6 0x188c07d84a113c5 0x117c06349e38d86 0x28962c585f6818f) (w 0x24d451fc3ef0e85 0x130e04d84c29487 0xc34d8cc707e5 0x2db4612858b082e))))) (q (q (q (q (w 0xa3c12943f386a2 0x1874330804f04b2 0x58c4fd404f933e 0xb24261804e82c7) (w 0x8841ec404f81a2 0x3ac3a442538e86 0x1d32261c09b014e 0x21543a4469b8e32)) (q (w 0x1ee4623879090ab 0x19c49a4a558f3e 0x35a41628cbe80cf 0x8062fb86030402) (w 0x75e0eb804f0e81 0x191402980551b65 0x15658e84ed0dfe 0x296618d898f117d))) (q (q (w 0x1a543a083a3140d 0x1b0c2e6860d0c46 0x1eac3d283c11256 0x281252fc7a30f3e) (w 0x1d1c502c0d1009e 0x29c606885a694cb 0x29ee2d38a070e81 0x1d2a540cb7709c1)) (q (w 0x262a52fca5f14ca 0x1e7c542c7a50782 0x1b0c35789e2950f 0x278e543874701a2) (w 0x201c02f820719a1 0xe4c16280a301c6 0x22643e982210d9e 0x3444f187b10f2e)))) (q (q (q (w 0xe4e3a58a5f150e 0x1d042c984fd0485 0x32c13581b90fce 0x292444a46cf94f6) (w 0x3dc43d87410486 0x16ac5a086cf0136 0x1ab433986f114f6 0x29943cf87ab0c56)) (q (w 0x1b3c52187448d9f 0x1afc3d143938726 0x1d2a367c62b0ce6 0x9fc3d043938726) (w 0x157445f47e788be 0x30dc121850d112b 0x24fc1b6898293c7 0x75c3a2493f903e))) (q (q (w 0x15fc3d249838e96 0x19c521c7ab178e 0x143c00b827f08be 0x5e4c183930732) (w 0x15fa033c7e71485 0x1e5457c829510aa 0xe4c00b87cb0f86 0x360c1ec40179306)) (q (w 0x1eac3ce80d10442 0x9fc18d83ce87b3 0x112c3b386a4879f 0xbfc3a483e9014e) (w 0x1cac1eb83b30822 0x5c3c78bc70676 0xf621c9c3931306 0xe4c0688253102e)))))) (q (q (q (q (q (w 0x5e3a580171306 0x181436485010b59 0x90c27e85ac84a7 0x4c231830e8727) (w 0x2ec52780ff065a 0xdfc3158625172a 0xfa436186af091a 0xe4129430f9512)) (q (w 0x29404f81df107e 0x1d040fe830f01ea 0x1abc24687550726 0xfa431586c30c8e) (w 0x20843a4874501a2 0xe63a5850f002e 0x29c3a280d100f1 0x28ca03cc8210e92))) (q (q (w 0x1e8c3e58253852a 0xe43a180a700f2 0x5e00b88210e92 0x24d405384110e91) (w 0xf043eb85868073 0xe4e2838d1880f3 0xf663dc8a050f55 0xd822c3c3930e81)) (q (w 0x1d421b0c79d0986 0x3ac22c83e116da 0x117c1b08d8b0e92 0x26c1e0892b1722) (w 0x1abc08f86b9126a 0xb0c42f43618d86 0x2c745358d3b058a 0x17c1b088990f2e)))) (q (q (q (w 0x297c54280e3126a 0x2fdc5ec4361802e 0x27452086af0f6a 0x1b0c19d800f0986) (w 0x1e7c0718935113e 0x2be42bf846d08d6 0x1ec43c8816b1b76 0x3bc1b08b5b0f72)) (q (w 0x2c721b0c01714be 0xa543d1846b8592 0xd84236c7cb0f2a 0xc34372436194be) (w 0x2d0428186c90c5e 0x3443d4835112ba 0x18ac339850f14f6 0x75c3cf46a58262))) (q (q (w 0x1ab41ec86d90d4a 0xf66367801706c2 0x191455e80a3154d 0x80c103858b0496) (w 0x201c56d837106a2 0x1eac3c78bc70f52 0x18940f586590ce6 0xfbc3cd46a58c56)) (q (w 0x38c49a806507e6 0x18940f586a501a2 0xfce36186af0c56 0x1d1a236c3d908d9) (w 0x4c41ec846d07e6 0xd8600b850f06c2 0x24421ecc41504fd 0x24521f9c2571392))))) (q (q (q (q (w 0x267c157809b04ae 0x2674334861b0cbe 0x2892157c0d10592 0xf2424e81790d12) (w 0x1674031805d078e 0xe4c3a0887b0b9a 0xe643d587a50fce 0x20543a041798a9a)) (q (w 0x26fa0bcc1790726 0x51220ac7a50fce 0x22343af82c50586 0x267441a82b103fa) (w 0x191c3078741122a 0x1f743158a070ce6 0xac6068826b0a1e 0x26c40f8e310e91))) (q (q (w 0x24d414c829b058a 0x7f433b806300ba 0x281c3a08b89118a 0x5e420a80d10562) (w 0x1d220bcc361002e 0xa6c16284111c66 0x7f433b89350532 0x281c3a08b89118a)) (q (w 0x4c43a280d1055e 0x1d2c1b0801702f2 0x207c318840682f3 0x19c1b042af883e) (w 0xac600b813102f2 0x24d2203c1791b05 0x5c0bc879d0986 0x1e4c2bf44158562)))) (q (q (q (w 0x1fbc1b5441f8f2e 0x4d430f821712c2 0x130c32b8aff1366 0x1d240688507083e) (w 0xac420a83d9080e 0xd8400b81310a0e 0x92c4ff42b182f2 0xd24208858b0e92)) (q (w 0x80c103872b186e 0x201c58e833b0cb2 0x1e3c5e380670c56 0x5e41b080170f56) (w 0x1e744b1893480cf 0xabc19d87328497 0xc6c22f8d830afe 0x323a157c0ef04fe))) (q (q (w 0xf2404f867f1c4a 0x362c49a889f093a 0xa6414d879b0962 0xa6e06882951132) (w 0xa6c20f80a71269 0xd8412582af0e92 0x92e03382b102f2 0x19c12580390e85)) (q (w 0x367201cc17906c2 0xa54153809b103e 0xe43d187cb0f2a 0x27f201cc36102f2) (w 0x6044f283851786 0x191c0f081df026a 0x1d040fe80690c56 0x4c428383930f1a)))))))) (q (q (q (q (q (q (q (w 0xfca033c82101de 0x92e410817982aa 0xe400b80ef00ce 0x1d4422187468537) (w 0x344033829b0e82 0x5c41087490e8a 0x2792033c74b0072 0x30e445c8135000e)) (q (w 0x18ac3228659042e 0x5c09885071132 0x20843a48743014e 0x7c40f4429b8072) (w 0x19cc1648853114a 0x28220f4c0d10c56 0x4d40f4874103fa 0x1d4416582951872))) (q (q (w 0x19643a487430e8a 0x19c14d88210c56 0x19e3a580390226 0x5c07781310fb5) (w 0x118c1e641e98072 0x23cc591856f08d2 0xb0c0a2853b10b2 0x33a409f82e5058a)) (q (w 0x1d040fe818b0d6a 0x1f2408f86e102f2 0x143c3a983970fe6 0x5c07788210e92) (w 0xe6401c810f0226 0x5e0f4806704d6 0xc4c03a803d06ed 0x2384424804d0762)))) (q (q (q (w 0x5c01ec86d07ae 0x3bc4b4810b03d2 0x244200bc0670072 0x1360e98bd9005a) (w 0x1d04445805d0325 0x30e409a8011009a 0x19143398659043e 0x1fcc44c8a230c56)) (q (w 0x43c08980ef0ea6 0x20843a48743014e 0x25a4085803c809b 0x5c0f4804d01de) (w 0x5e01c80670732 0xe61dc84af09d1 0x1c643128695018d 0x2b7201ec62b0d86))) (q (q (w 0x90a026ca5b07ea 0x19e0348741112a 0x1e7203cc6e100f1 0x90c3a040c7939e) (w 0x47c33486be828b 0xb0c10389fa82f3 0xe464b4193858a 0x1bfc03286b9167e)) (q (w 0x7a627686ab023e 0x13b4101820719f1 0xbbc03c429b998a 0xa6c3ce40798cd2) (w 0x34cc14c8b44855f 0x169c33b8b1d014a 0x2582158c0690372 0x3ac11c8281068a))))) (q (q (q (q (w 0x23bc5d142398a0e 0x210c22842ef82aa 0x2002177cc7105de 0x125c1b0c49b0d96) (w 0xfce03d85f486d7 0xdac0bcc1790f55 0x23bc24a436b802e 0x13b43a0809b02aa)) (q (w 0x1e7c033836110f6 0x5e61b5801702f2 0x2c0f3842b0719 0x90c0aa86ed0aba) (w 0xd860fe867683cf 0xdbc03381e70e82 0x1d1c0bc801706d6 0x31e06387aa82f3))) (q (q (w 0x79e3ac82c710b9 0x94a1b5c2231ae9 0x1d243a28743014e 0x15340bc80c707e6) (w 0x28c40d786c4818f 0x31920bcc507096e 0x29846308317025a 0x2c1b1815901b6)) (q (w 0x141c46f82391376 0x5e452d80db8726 0x5c2fa823911be 0x1862096c0c70a0e) (w 0xa5415341598a0e 0x331c3a282af0e86 0x4b4283808f0e92 0x112a0bcc017018e)))) (q (q (q (w 0x221c34f8c390272 0x1e446dd8a550cd2 0x56436283e102f2 0x4b40478749198e) (w 0x23e00b80c70a0e 0x2b944a7887915c5 0x5c2fa808f06d2 0x31e07787db011f)) (q (w 0x164c1f2821d1959 0x1bcc08f86fb0b56 0x7f40ef412d8632 0x15843a080670302) (w 0x4b427e82430abe 0x191c53785eb0ad6 0x47c31586690e12 0x1d5416485ab1002))) (q (q (w 0x1d1c04788210e92 0x360c51940678e8a 0x19c3a180a70e8a 0x2b9404788210e92) (w 0x31c07789690976 0x30e2033c017011e 0x2ec30482ff16d6 0x1d0c283886b0632)) (q (w 0xf844108749198e 0x1fd452d80db0e6a 0x23c06389690976 0x36e033801701de) (w 0x259c27d8bd31061 0x2084085815901b6 0x23c06389690976 0x2b94033801701de)))))) (q (q (q (q (q (w 0x3bc06389690976 0x2442033c08f002e 0xf2047c8bf007e 0x1a41b0403d8786) (w 0x36e0c98ada818f 0x4b60aa838d0015 0x30c16387290e35 0x265209cc11f0cd2)) (q (w 0x28c07e41558936 0x26c43f874882b3 0x1e3c5e381b902fa 0x222c0a141798f3e) (w 0x17fc34e86330b1e 0x20f41018207061a 0x1b0c351811f0cd2 0x354437f41938592))) (q (q (w 0x1a443d41af89da 0x3bc6e4887a843b 0x19c46998b448473 0x250412e425381f6) (w 0x2672157c4b70972 0x47c33482c78d96 0xd866e48950862f 0x3cc0348ccf027d)) (q (w 0x191c077836112a2 0xb94690413f8c56 0x356442c83bb0bd2 0x1eac3d4856d03fa) (w 0x47c38486e10f3e 0x7f4510862a86c3 0x1a40ed86ba871b 0xd8435686d9071a)))) (q (q (q (w 0x3bc1258741027e 0x34aa1b0c067062e 0x4fc09a836109fa 0xc5c410824b0e82) (w 0x11ea09fc06701de 0x125c4548313185a 0xf6458484fb1066 0x13dc3a043618976)) (q (w 0xe36033850d0486 0x1cda1b0c10b06c1 0xedc1eb8d650ada 0x97c08783610727) (w 0x1d0408f86e10a1a 0x19c286838d0486 0x90e09f80170bea 0x1b843a0839305e5))) (q (q (w 0x12ec3fa811f0496 0xc5c12f810f18e2 0x5c077813f0486 0x217409fc5f500ce) (w 0x1bfc1b5879e8487 0x364519864509da 0x79c1f7829a81b3 0x4fc12187450eba)) (q (w 0xfbc06c41e78bea 0x11fc0f387431b06 0x36609f85f5002e 0x8a20f3c3ef054d) (w 0x192455e81430002 0xb4c10385ff0c66 0x201c56d8c031682 0x1eac3c78bc702f2))))) (q (q (q (q (w 0x182406c80170a1e 0x4fc08f86690632 0xb2c14a81e68003 0x17d403380010e86) (w 0x26543a44001827e 0x125c281828881b3 0x24e20bcc1af0d92 0xfbc44441e78f0a)) (q (w 0x17d43a187451b06 0x4fc3a14229827e 0x92e14a82ca8487 0x79e13f82af03cd) (w 0x44017808517b1 0x13b437f80550c8a 0x29c1cc8c0302fa 0x1d24053824b054e))) (q (q (w 0x5c114824303ce 0x600085f500ce 0x29c1258a330e89 0x4fc3a188210e92) (w 0x1a4202ac0670002 0x5f641087490326 0x14b42d281710a95 0x1adc5e882ff07c2)) (q (w 0x259c210845f0672 0x4d43a2821902fa 0x1a8c30482171872 0x24b436183190c8a) (w 0x92c053847f0a1e 0x15407789690976 0x42c41087490e86 0x4fc00b85f50002)))) (q (q (q (w 0x2024005417180ce 0x1fd427d83d7036e 0x15407789690976 0x17d409f810b0e86) (w 0x31c4000810f00ce 0x261200bc01702e2 0xf842a585a5025e 0x2ee43058bd10a5a)) (q (w 0x182410b8c39026a 0x1b0c18c86450d46 0x5c0bec45f014e 0x1d0c02a824b02e2) (w 0x4fc00088210e92 0xc1c11f400180ce 0x5e04f83e9193a 0x369404f837f16ad))) (q (q (w 0x3ea02ac00f1512 0x162c5ec413f80be 0x2dec1da802d0692 0xdca016c39903a6) (w 0xdc406d417189fe 0x1e641108807052a 0xc64304811f0cd2 0x225c244825881b7)) (q (w 0x19a4335865f10e2 0x38443a641938592 0x61c2b88554836f 0x8664d78d0a83cf) (w 0x1d22114c9d10ada 0x1ec3fd812b0d82 0x17ac1c381bd0e9e 0x1bec38481670532))))))) (q (q (w 0x47c45d8b1d1002 0x1d543a282c90b56 0x2e420dec001036e 0xa261e082438746) (w 0x2ca157c4570e89 0x7b2179c7bb01ee 0x54c5fe828b045e 0x80c6684339816e)) (w 0xd86662805f040e 0x137a100c0530401 0x3c1b0436b851e 0x6ff)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,220453289410566),(10,216198622784774158),(11,3858494481121468927643318936678193527114620934),(12,7261360160768925175141195976376392),(13,963884132261617799),(14,13423141001),(15,136903090692231),(16,1058472920454586482),(17,14161666199),(20,1121499123834839191),(22,318540521099832605864570109338141866450950),(28,1585320400450592800),(30,7932536844291819167761),(32,3948040130968699535377),(34,70730646661362233630933022),(35,936862535705043083),(36,12683960352),(37,554660009269453560458152853640),(38,71032509456158425936887965),(39,69822218379255779063758879),(40,126454307012669),(42,470969905621178990970224987483604441554959),(48,8783060808604306422306838868664338),(51,1117021915707818015),(55,25840670990353),(57,123151476981792),(58,7674746342559309725830),(60,1020098863909314469027392127008),(61,1843415),(69,66497856896849516015362163),(70,9150539939142346096754),(71,70730683757550851753107622),(72,69520835506133846121111594),(74,968376734893367410),(76,1693419988063158328),(86,8671010164365583343730),(89,282281462117727569246406565910),(90,93698650494264034789171231),(93,47834259308566),(94,540494634628382752),(96,12618090910408166268998),(99,355816809309667359),(105,11812593707),(106,616567892599378012461369319538),(107,27202970889757340920266758),(108,120960976830550),(109,69519949787682791498407968),(110,53328461668378),(111,1058472368484507787),(113,409860003831472142),(114,1008908577555210272),(115,109407246106646),(116,3579069218500345495601),(117,1058472920454709362),(124,1288047087694594070),(125,1288047087694594062),(126,1288047087694561294),(127,1288046537603203086),(129,10670579735),(131,1585320401054195729),(136,60149737269758787654810196241998233606),(138,32438814482449),(139,981870487184031777),(140,981863890114265121),(143,413),(146,63169731774145141888139278),(148,13578425000093626638381),(149,222104838832168),(150,571984519989683841333472575603),(152,1058472921126355058),(156,265742616732360733),(159,10551893412126692425739),(162,74961924229784845293609006),(166,4543799557756877097648252462030870),(168,1040455772025462919),(170,120410952581213),(172,10551785325735635435527),(173,8523364134390055624818),(174,7932937721842857205875),(175,1035927981598785670),(177,51509653781110971594074648733632790567),(181,9150512902143968927776),(182,102816619053134),(183,136351656042528),(184,61484056442545548688442609629353795634),(185,56221802917644587175641203),(187,544994932566655008),(188,492765425513532966152673342101658586570774),(189,8265127749902600339612),(190,5030609575595627290424260231094303),(191,11408908334),(194,1835041),(196,130868396936808676827742222),(198,1116979576859156510),(201,97020540212110691964248095),(203,102815948431406),(206,7181402172),(208,470998320466051795553780915749505871372314),(210,69823362131476081516896302),(214,10604380193),(215,15089792469102716248086),(219,2031840),(220,355810211233259542),(221,8265123215508593377328),(222,1116994969887047711),(224,70729835076710823032340616),(226,95667175751712),(227,118210050646062),(229,126034722989373092901904415),(230,129207784317098),(231,97318390079534),(232,129207784415402),(234,6369444173129812637842476311650351),(235,8523219970817360396319),(238,166029410254886),(243,1630361895557357613),(244,29319661214940391251632150),(245,10551947481160811274251),(246,101716906598566),(249,8782565626846194613513293222199328),(250,11806627855084101566494),(252,38386042735230309766337391595998986354),(253,1360130521329647633),(255,1121499123834781831),(256,6490670672490878168247628931915782),(258,121510599196879),(261,911160140673584439623822999596),(262,97318121644078),(263,12148154542),(264,118211393020039),(265,968374537145081902),(266,819718358127042586),(268,15054200548190407368797),(270,43433863675935),(276,911156211480180753134780743712),(278,968375087236817043),(279,100617462112370),(281,102816485367922),(282,842269348861288562),(284,7600896259788017762335),(285,100617327632498),(286,102816350888050),(287,471006293541859169428238257925715126272006),(288,4243161012352003268634),(289,479173073694514711312470563240277715443739),(290,837769598262763635),(293,1117021362931048503),(296,129205167079470),(297,53175245827216473766370217946274447366),(299,127005875363990),(300,1414180314733232159),(301,1504313881341321286),(302,69823546729544850863652978),(303,10469253151),(304,945857638520127602),(305,136351656050720),(307,1032478264744939676290152759368),(318,247724370401951767),(319,127008090284239),(324,58492806847474940345760566248881774619),(331,11437526291494759424041),(333,2914851306262841516054),(337,1053944579668435079),(339,2176968032515577339926),(343,119859249930267),(344,299607786558494456772636704799),(346,1121523315238363340),(350,1035927981262946350),(355,1441278886835314720),(357,1117021362931564599),(358,14020939676883748233242),(359,12416524334),(365,103916332548273),(366,12685099164),(367,517972787932479526),(369,4243228550952982528032),(371,7600878292668978028559),(373,7708226869975078860562607905407028),(375,5030619483347625082864630259638387),(377,2312449737668424247289652399300635),(378,216059672625224),(384,4243233072146943696927),(390,27447951409),(391,2454456319081853858194311482654742),(392,63229100089386),(395,127006076756000),(396,420),(401,2213861508018545573910),(402,8265123216607433457694),(405,2564890625063095503373131948253274828727123999),(409,32702370422052108271164855555639993704510256136198),(411,1843286),(412,968374536943755378),(413,3758350353),(414,114363101438023),(415,1040453024387555530),(417,6494010606653822566534),(418,128107803238514),(419,571996610354788220889556443309),(428,981897974974726225),(429,67797402372312750923445173886997069834),(431,481935193277063238),(432,23878461900905197699457030),(434,199018785882154),(435,117269752542751101043810383),(437,55310570122401846132989978),(440,66524144853024),(441,61484056442545548688442607980019204146),(447,23878461900905197699522575),(448,569520125517628268653828104214),(449,8338910223695779127410),(450,1058472919582457970),(452,13893214406),(453,109416420787301503696896074),(455,111611974221965),(458,15906595021),(459,1117015863494377505),(466,1504246261309063182),(467,32038784983802034270830602),(468,1504245711217672206),(470,124258908258418),(478,284757342454557254828966543391),(479,7261870192064704909931283600498710),(486,29017319088589939268976656),(487,1058472921126330575),(488,1058472920723611762),(490,977399330868158599),(495,8670902060383414247575),(497,481935193746874447),(503,123698749366295),(508,118211795902578),(509,13355966599),(510,120410819158130),(512,117112149532786),(513,120410953375858),(516,120410684416114),(517,12765561280206480253002),(518,963886882650996851),(519,8043748803868984664179),(521,3800421135786149535761),(526,579421832738645061460455710750),(528,8302021240248908120221),(529,15772114990),(531,8302025743848803926161),(532,824257147361607794),(534,50583642456090),(535,129205167038621),(536,517973337956999210),(537,1117005965138223182),(538,6936786507619185606796),(539,127005875298350),(540,604182446987125824255425675357),(544,8701393907235997555872431830458391),(546,846820507706706249576388157522),(547,1540279456911474710),(548,1540279456911376406),(549,1540278906820018198),(550,1062978720179241074),(551,569514684466311547505743290383),(553,968374535870193809),(558,1058472918575571058),(565,3959881760),(568,18136064199188913963876374),(569,9187514494833447780466),(570,1053944578527281198),(571,3959676945),(574,102815746908274),(577,8043496574796289515536),(579,1558296054712647754),(581,1558296054712582170),(582,1558295504352788506),(583,9187537021624724111406),(596,66528171876412),(598,1837521980522823709),(600,29319845736439718850330655),(601,53331615809565),(602,123313975794438577060413468),(607,121510733349021),(608,1035930730847658123),(609,8671010108833265868823),(610,1585320401054597152),(611,846779546028277874),(612,114905475383328),(613,1585320401323098144),(615,1630361895557619791),(616,1585320400987529296),(617,70730241085243671257890931),(618,29319808793396580555415574),(619,70730646931632084994351118),(620,824256598410469415),(621,916150590515426508145647042576),(622,12322888959833724805134),(624,53332488445984),(626,1072090530620873365907048841248),(627,1585320401323098192),(629,2213825479221526577166),(630,17594266599438),(631,8486470661086043594866),(632,8302016736099458162803),(633,2066251526631850164238),(634,113652604392412726218588193),(635,12482633760),(636,15101206687),(643,129208120270962),(645,15436898419),(646,15705333875),(648,111829918476949987696984103),(650,3579064714897765163030),(653,13208332681418425950255),(661,3221487645),(668,1117016964952383602),(673,85768417181728),(674,29319735037954830904008759),(675,111061144182877),(676,1392689),(680,32342566095827116572925966),(684,71946777681972486200700469567958466566),(685,846779543276372014),(689,8670987641972487217325),(691,1058470170803388525),(692,3457004807909624189105403615391830276984528918),(699,8486322008206566809616),(707,9150643533478244532270),(708,1117016967099867250),(709,409868250168680467),(710,1042420474522404676952757035030),(714,238048294338592),(716,1121499123901980838),(717,134705409581170),(718,53332488683552),(719,124808731189362),(720,134155586912370),(721,134155586650226),(726,544998783407841367),(730,7785373773),(732,4427732047425400373297),(733,136905641074802),(734,136905640812658),(736,856757880895007686586643243027),(737,1008908581716754528),(740,119856431898656),(742,544988886594871328),(743,93695994163116321102151711),(745,282267558142474281625288245266),(746,8264961050187745640480),(747,51509958133631061579194132508788801546),(748,986406529787338887),(749,8523220017003560591474),(750,842271545871089778),(756,4464598496382667849768),(760,424),(763,213856219643910),(764,100615985488010),(765,216055242899462),(766,218254266155014),(767,213308745809960),(768,34456525915544702910005266),(769,222652312666118),(770,224851335921670),(771,224853617901608),(772,3449143),(774,53332488618016),(775,3547451),(776,66528171720760),(778,3288653839),(779,120410953302130),(780,124259512524914),(781,3383583),(785,3514655),(786,3547423),(787,1117016966630621298),(788,216057524879400),(789,432),(790,213310893555784),(791,3187043),(796,3186987),(797,6368939076971017257972522568499240),(799,3350827),(800,12987052816778924843040),(801,8043708210992822616093),(802,30790016974870),(803,3547439),(806,34456525938062699905761286),(807,168780672630856),(808,1445719259778662482),(809,436895348779548721),(810,36573806387904480635379734),(812,3547447),(813,4427475312559356477480),(814,3350841),(816,3416379),(817,129361814882669232803545114),(818,7707615265637301317279372867502108),(819,10551929453568162258970),(823,102816082485387),(825,3547457),(826,66528238829624),(828,70729023424457031457062934),(829,27506272503542194532073478),(830,222656742391880),(831,224306009833544),(832,3219787),(833,10551929453568162258958),(834,3318087),(835,114905475416096),(837,391843406298734606),(838,7896026205543435853850),(839,111829881547431942942285874),(840,927828394321231905),(841,3481935),(842,3514703),(843,1058448729051324530),(844,186372858675272),(845,123151208546336),(848,3449175),(849,3514711),(852,842273746773524594),(854,416),(855,3514715),(857,1121511768218574962),(859,396364600662482975),(861,13356496664934795034666),(865,428),(869,1523773),(870,3449191),(871,8523377649039442657312),(874,36271648864110448331882540),(875,827043686533867342118183862342),(876,3416427),(877,1121523314097201198),(878,123624987840968476690931730),(879,27506272499040244306853919),(881,12148154512),(882,213313376354336),(883,3481963),(884,1040455773166362759),(885,465525387689586840804952064356009705127951),(887,517946396431958042),(888,3416435),(889,3449203),(890,1585380325042389024),(891,8080619713538147221518),(892,616562451916671906465533198450),(894,127005875322926),(895,17594266632214),(896,11812552750),(897,10470162465),(898,123155906789409),(899,1504253408134668358),(901,1414163272303001611),(902,7785513052),(903,927828391167139870),(905,58492806401818339813118527214350622752),(906,129205167022126),(907,7785504828),(908,53332220182560),(910,4243215057748501389391),(911,1035943925054292115),(913,3959832618),(915,9150602992287317287026),(916,18136064266755552825303066),(924,127008760848519),(937,1008908581716049953),(939,79168864116768),(944,96722330548270654896406560),(945,1117019716348600366),(946,4243016879570600337430),(949,102816284008587),(953,579421831557859770564293869599),(958,114861826256151610177060920),(960,557135886064202096774431907871),(961,7181500496),(963,1121520566459342962),(964,58829979639850),(965,752164366870962246),(966,1008919576832491553),(969,9150593984536427307062),(976,9150593984536695742522),(982,7505070978810781986970028349177906),(987,8634112177563386011744),(989,463918595677175822),(990,1008926173902381086),(996,1053965468711075873),(1000,3579064710501329395744),(1005,15033679905),(1007,129204093018158),(1008,74960116142571912452898846),(1009,436892599731879950),(1010,2941249),(1012,4026925088),(1013,113813212446865),(1014,68462706006793751885182196917301805088),(1016,1008926173902356513),(1017,8265123232001669980187),(1018,120960977100914),(1019,12322888955435275247623),(1020,1010265461108056599134906605597),(1021,1693419988130259032),(1022,8486484160886587252763),(1023,311),(1024,66528171753532),(1025,32989308665882),(1026,111834161457776018038775858),(1027,66524144861216),(1028,1117019715073531950),(1029,1761376),(1030,481918149437308975),(1031,7181303856),(1032,3481959),(1033,136354475982937),(1034,3959808032),(1036,1121520564580032626),(1037,1396207697397170198),(1038,1117019716349132998),(1040,1761313),(1041,9150639029330808291442),(1042,66527366348848),(1043,116562259992721),(1044,1035945575932575878),(1045,1035951070201561121),(1046,842273197621600371),(1047,11142297321521979711530),(1049,127008761389254),(1050,175925618925600),(1051,116562125734033),(1052,101167351095319),(1053,70730646877534465519370282),(1054,4026990640),(1056,123155906691105),(1058,648584874647511056),(1059,103366643671187),(1060,123708951281809),(1061,123705729663121),(1062,34456378341592113233592338),(1063,14429905055),(1064,1396182408629731366),(1065,175925820325936),(1067,1117016964482875506),(1069,522480784801194034),(1070,136351656149024),(1072,71032952232058840738758770),(1073,517972787932512298),(1074,842269349062525062),(1075,846779546565206150),(1076,3514721),(1077,9150404802563201769505),(1079,11140472878),(1081,6678505068988682305670),(1082,842274297670320242),(1083,1121511768487010418),(1085,25840670990350),(1086,986406530055225478),(1087,120410952876146),(1088,3481903),(1089,8634040110628063273095),(1090,123709286916303),(1094,26391433527334),(1095,65289926773522866186215450),(1096,463901001410535438),(1097,1010265470147006238399377178646),(1099,3416445),(1100,1117015865104793657),(1101,409845160357314579),(1102,1017933924859535474),(1103,436899196801646618),(1104,118211392749703),(1105,986407080079843475),(1106,32989308600346),(1107,102816619585650),(1109,129207784399018),(1110,842273747645841542),(1111,134150553231474),(1112,479173069861119487972418421513345460068375),(1113,3416411),(1114,1121520564311597170),(1115,108203104070562660382826534),(1116,8338910223695174844530),(1117,3959816224),(1118,517972787932028935),(1120,355801964828868625),(1121,9150625516333104226419),(1122,4026916896),(1123,1612355193964904486),(1124,11409866798),(1125,8633787858466026315806),(1126,15032655903),(1127,58830448975883),(1128,102816149790859),(1129,6863017558368448749683),(1130,8486340030308973068315),(1131,3481969),(1132,123159933321309),(1133,129206509232267),(1134,123159598211216),(1135,1017933924591100018),(1137,3925396716716939080327383695711194064605151263),(1138,1053962723422486666),(1139,71032878427068147457941638),(1140,517946946456313882),(1141,15033565217),(1142,8486484158686758821927),(1144,66527366414392),(1145,66527433523256),(1146,118208171425926),(1147,118208171532426),(1148,12550873269),(1149,7785504860),(1150,98967926169768),(1151,846820508149126327687409426454),(1152,128652524994609),(1153,1053945129088696458),(1154,9150602976892342558834),(1155,1918659564040838266886),(1156,1117021357562339383),(1157,12415631392),(1158,114363102060679),(1159,1666398390298755122),(1160,1053944579131490442),(1161,16643465271),(1162,9150639005139001606187),(1163,11437499272096421175334),(1164,1058448728984215667),(1165,1302551),(1166,12550774830),(1167,96723216208173269390852128),(1168,8486488680436113793171),(1169,100948884998028436179181582),(1170,102816418226315),(1171,4665493985154719288114523450630166),(1172,13355960682153647882282),(1173,53332220174368),(1174,120960977641586),(1175,208914390679612),(1176,986406528176250994),(1177,11208482951),(1178,409860003831472150),(1179,1053962723153600659),(1181,70730056608798486438461555),(1182,68457574500214252217069010852698472454),(1183,1058472920455176375),(1184,1013431426891849943),(1185,10551893420373096783894),(1186,126449676312647),(1187,1179697),(1188,102816619511922),(1189,463901001343385614),(1190,2332729671694044334416522490560518),(1192,166029410222094),(1193,8486470650642897944723),(1194,486447589735653418),(1195,69823804974949733793915039),(1196,846816880043695580120248672326),(1197,1441288232414609440),(1198,199018786078794),(1199,136355885252797),(1202,11811536935),(1203,123709286916241),(1204,10604478497),(1205,103366643867762),(1206,126447528566823),(1207,102816619348082),(1208,136351992692895),(1209,15100797073),(1210,614088989689704316686761353303),(1211,977398780709625990),(1212,102816753746087),(1213,842273197286113395),(1214,12618554794363857715222),(1215,1058472918575366190),(1216,1121520566325100658),(1219,986405979695497331),(1220,14698561741),(1221,53332421509152),(1222,124807925784691),(1223,1053962173465280683),(1224,10551893412126692392977),(1225,100953275899617767240359950),(1226,120960977657970),(1227,53332421525578),(1228,86442144147048117584379915),(1229,1121520566727778418),(1230,1441278886632980512),(1231,10551947470165694996502),(1232,1855536377958367264),(1233,10671595665),(1234,23576673127319215200657418),(1235,1040449725517127830),(1236,32039412254177976394006534),(1237,1058470170803527726),(1238,4427619445341766123592),(1239,1657384043413250121),(1240,38219726894767858523100628846864089120),(1242,1017931725836279922),(1243,8486430071511235362848),(1244,12986944727088460570656),(1246,14021155919493440823394),(1247,53332421574688),(1248,486439341250707488),(1249,1058472920589369458),(1250,981886983952531546),(1251,14508844018487257410486286),(1252,117658348609675),(1253,1302561),(1254,118761685926023),(1255,517972235223752736),(1256,1842031074755280928),(1257,1657384043010449455),(1258,10994750418568285085706),(1259,8670811983990337093746),(1260,136901614297260),(1261,1612355193965133894),(1262,116010826260627),(1263,127006882013353),(1264,950359589014364275),(1265,5030609578013479253965476296007795),(1267,7342811701981790002521733363228768),(1268,8560329705974532849870),(1269,1040455772629491847),(1270,540494634628374560),(1271,8634062633025789837426),(1272,67707889390457442546221086),(1273,69521277926230652866912298),(1274,337598327834219589059138279401768351948822),(1275,98416425255046),(1276,9150593986729276547159),(1279,11437373169657520209951),(1280,6125540257300004097690147737665578),(1281,991329),(1282,69822218000946813294870559),(1285,70729761325728686972256298),(1286,123709756661965),(1287,571994192503022884788084400151),(1288,70730646787462470421659686),(1289,102260688543771),(1290,123623216985036756824997898),(1291,27448025128),(1292,26297235985448724523532298),(1293,1117019714604286051),(1294,129207784399023),(1295,11142887295272188502030),(1297,17044175241230),(1299,313095671084377715699610335985190908297239),(1300,13208413755560050876454),(1301,8265069188805604884512),(1302,66526628085819),(1303,128657893728352),(1306,4243233054552609906714),(1307,9150625516332567298183),(1308,490938543704014888),(1309,12683968544),(1310,202317321011280),(1311,123707272192023),(1314,208914994782300),(1315,819742001720664094),(1317,1121523315976626377),(1318,343),(1320,175925014822941),(1321,202317387915281),(1323,202317388120111),(1324,70730683825120790692946095),(1325,129207382007947),(1326,30829305680793252013359110),(1328,127008761258150),(1329,6899911046515867697290),(1331,7453326878971850571822),(1332,127005338443921),(1333,3758489632),(1334,129205234262155),(1335,175929981100073),(1336,3357663238224448061471),(1337,1845914700889494800027447644577810),(1338,123709756252235),(1339,1053958323832209555),(1340,401451),(1342,129207382008013),(1343,202317119479885),(1344,8043708210992151748640),(1345,14765744203),(1348,517964540790104090),(1349,111829918476946136319320103),(1350,968361341193699466),(1351,1040450275608092807),(1352,1504317188130594886),(1355,12618090908207934595091),(1356,136903762043084),(1357,1121523315976560841),(1358,202324166148144),(1359,12765664862997775466522),(1360,175925820325920),(1361,96768433111086),(1362,175925820260384),(1364,767579045237236939775961128998),(1365,32039854998553744164143110),(1367,17531343052985563827470346),(1370,842273746773524627),(1372,129205166981166),(1373,842273747646120104),(1374,767611684168065468537604784168),(1375,100616656707630),(1377,1657383493724545103),(1378,98416962125958),(1379,11878760480),(1382,129207784661194),(1385,118211460325511),(1386,1121530463204868153),(1387,1121523865060548665),(1388,129207784661199),(1389,1441218405239021600),(1390,120410080870557),(1391,123709756686493),(1392,129206576603275),(1394,129207382008015),(1395,34456489031063754745643026),(1396,1585386922112057376),(1397,13960339531),(1398,121510599155912),(1399,940870701837821535947617566792),(1400,963870386486919302),(1401,9150566911256583331915),(1402,1013430876934242385),(1403,129206509478033),(1405,3948040130970780033056),(1406,103367400792108542871592982),(1408,202317388062737),(1409,17531416866987303042629638),(1411,120960977641619),(1412,1040455772629557383),(1415,8670987648019868516524),(1417,102815948218414),(1418,114363102470279),(1420,1504255607157899278),(1422,4026990624),(1425,6979977264),(1430,8375664079363223412871),(1431,14429708423),(1434,544995485342662708),(1435,129205167079563),(1438,103916399558813),(1439,1842004685268148230),(1440,175929981050912),(1441,1711543786435682336),(1443,1824007878944710662),(1444,123709890822301),(1445,222104838873135),(1447,12550840490),(1448,66524144730129),(1450,981904030141407378),(1452,109413152407687),(1453,8043708259925788049435),(1454,15100797085),(1455,71032730812578762820239498),(1459,129204361732241),(1460,1040448076048335047),(1463,13651113095330338922551),(1467,981897974974750798),(1469,1053962173465280650),(1476,3758481440),(1478,14698537162),(1479,63779392602162),(1480,1585320401323024416),(1481,8523413684433464967302),(1482,10551893420373029634070),(1485,1040455773166624934),(1486,1040449725651321031),(1487,164380478373928),(1488,1008927826459050128),(1489,129207314825423),(1490,1585320401255989280),(1496,13892198475),(1498,8486511180284925698087),(1499,8634085152673193787434),(1501,1116992773749678110),(1502,202317320953873),(1503,1035947225669755014),(1504,916146359274931756155043266610),(1505,129207784546474),(1510,58830449360938),(1512,12617969311018801094687),(1513,129207717552333),(1514,224853953536049),(1516,23575750664013640577925126),(1518,164378196393990),(1519,17531121683048928624328710),(1520,1585320401322639377),(1521,8523413693231168536710),(1528,11812519982),(1530,34456525915544702910005271),(1542,8634112154473641828406),(1545,128653464543262),(1547,127005405601927),(1548,96768768680071),(1549,96768768532615),(1550,129758144512139),(1552,1657391190574424112),(1554,12765628834750780792858),(1555,127005338452103),(1558,986405429805555859),(1559,1121523315976298665),(1563,123708951314577),(1564,11437373169657520111647),(1565,15637749806),(1566,70730646931632093517660294),(1568,123159396450397),(1569,927841585306673206),(1570,8117490741968861659293),(1572,7600878300365559554063),(1573,25390246441291430295126031),(1574,14698561629),(1576,128105185665196),(1577,13208386729564038815782),(1578,15772377295),(1579,108202698242195238399959087),(1582,199018786078762),(1583,86871082672158),(1585,100615985381510),(1586,8707921672960638042284),(1587,12282224778),(1588,123159127916625),(1590,1117021365884239977),(1592,14698537099),(1597,4026794001),(1598,18438258805648117498970122),(1599,1116992770998689846),(1600,8265069173412978876431),(1603,7248511035),(1605,129207314825355),(1606,842273747042107549),(1611,1837521980254511180),(1613,846779546565165203),(1614,12618036865563303231567),(1615,8486322015906839584791),(1617,1040432681274720431),(1618,8080110801832988901398),(1620,463919145969901590),(1623,14316384944985047793696),(1624,11437499272096421175318),(1627,32946770778245046251094044),(1628,1116978477548183583),(1629,846853145309220564801958363154),(1630,8486430115490425069607),(1632,828762948898177171),(1634,2914851306263915266079),(1635,100061396852759),(1637,8265123242997524987979),(1638,117659959279639),(1640,1196798353319429846262175928238086),(1642,9150620988537844391975),(1644,6125438744705404038538038238920710),(1645,70730646931628243549544618),(1647,12282224775),(1649,11437373171306787553299),(1650,12322906976431257542670),(1655,146094153857944409387804352518),(1658,1058470171138973835),(1659,118761685672083),(1662,11409891374),(1663,8634062628076712738963),(1664,3579087224650907090984),(1667,747805852612901954708832616486),(1669,224306882388040),(1670,1058470171944280203),(1673,127005875372078),(1675,102816485187731),(1677,12080971821),(1679,1117019716348928166),(1681,12322780866295170981919),(1682,1359921),(1684,1585320401255530513),(1686,100617126535303),(1689,1751932692720738310),(1691,202317119479825),(1694,58830382293040),(1695,202317321011248),(1696,136189122091238943172161781766),(1697,17833574498879822037737478),(1698,9150625516330956423214),(1701,1823983689688825871),(1702,117276946601783268303298598),(1703,111229809408600771780157470),(1707,114363102445643),(1708,202317320814639),(1709,13577857567431432994846),(1710,86441553765684210439553055),(1713,27504981055796855435386886),(1714,202317387923503),(1715,102816418250908),(1718,113260167282749),(1722,222853085496267777941774155791),(1723,1630361895557537869),(1725,1612345298024603689),(1729,16644489273),(1732,8634112156672665083962),(1734,1040455772226789511),(1736,1116992772810154000),(1738,981863890114289680),(1739,3579082724899838877728),(1740,32038674240282247750041606),(1742,8043744286519219970071),(1744,12027736552154121953286),(1746,104576326557677776622018591),(1748,436900295977967656),(1756,128656685768782),(1757,1117005969499996217),(1758,111829881506892948957519927),(1759,1053962166686457949),(1761,34759827421229969580310534),(1762,103366643605651),(1767,927827291655610446),(1768,113252852031503),(1771,14020579451587936239676),(1777,1058470170803527819),(1779,1040450825364340943),(1784,1040455771018895529),(1785,129207784661197),(1786,108861315620945),(1789,9664077871),(1793,824257699600760977),(1796,968376736571383955),(1797,828762947891314822),(1800,2031713),(1804,968376736504135827),(1812,114363102224523),(1815,129207784300683),(1820,282266651374322594358569009170),(1821,120410617757789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d021c3cb671c05 0x343400542a38546 0x5560aa8b90871b 0x2c740b3809f0ba5) (w 0x22ec37f88a51006 0xdae1b58b1c8727 0xdaa1d1c08115cd 0xabc3a283bb8592)) (q (w 0x26fc22f888e8787 0x360c55043d98942 0xf9608f86690e8a 0xb5465743c38786) (w 0x125c2fb80d70936 0xd2401b807f014a 0x19a423f82f30166 0x1b9203fc11f0e12))) (q (q (w 0x1746a585f71696 0xb5608f86691682 0xfce26e8aab0751 0x2c25e836f1045) (w 0x280c405436f8ed2 0x185c4ca80b706de 0xdbe201893110fe 0xc1c07b80a507e5)) (q (w 0x1b0c34a87b913ea 0x153462a87d30fb2 0x325a1f9c0c908fe 0xe464e80f7142a) (w 0x47c35c87b913ea 0x1f6436186a30c46 0x24540f943f58fa6 0x7ce00588830e82)))) (q (q (q (w 0x189c1f083f518e2 0xfcc28488df0c32 0x1d24066826b08fe 0x30c1b7862b1176) (w 0xda40f943f38592 0xd2417987b918e2 0xfcc25d87f5092e 0x9ac23f87d90ed2)) (q (w 0xdbc31588bb0e92 0x1f320f9c2c90186 0x4aa179c0b313ea 0x192c11387230366) (w 0xbcc05280030c06 0x2c7414c88bb02ce 0xe13587470592 0x324066847f18aa))) (q (q (w 0x80416a8bd8844f 0x19a427680bb0026 0x220c3a04201823e 0x3dc052800b04a6) (w 0xc1cc8c710402 0x237c30c862707c2 0x33423f82270a12 0x47c33487490192)) (q (w 0x18ac32386c30c46 0xdbc58e81f30532 0x1d3a001c2c90186 0x20e431d42018166) (w 0x18ac30781670402 0x5e2100cb1d051e 0x3bc05988d50976 0x346c2ff417988fe))))) (q (q (q (q (w 0xa1c6998147045e 0x5e404d80a50516 0x11fc15887410402 0x1ab436c88bb02ce) (w 0xb2458e8299051e 0x17ac65b85ec828f 0x111c19684630b96 0x186431383e10176)) (q (w 0x1a8c23f8c550a12 0x5e608f87090d86 0x1d046968429050d 0x26c07b80a504a6) (w 0x51c3a38c7102f2 0x7cc14c800309c6 0x19a43118647051e 0x1b0c3158b1d03e2))) (q (q (w 0xdbc3a488bb023e 0xf0c0de80010186 0x196a001c7450592 0x2a9412481670366) (w 0x186c3308669055a 0x3e419184710c3a 0x26c43f40c38592 0x38e2061c26b0186)) (q (w 0x22940b382990102 0x22ec58e86ff1006 0x30e164826b0186 0xc06183930e91) (w 0x6f413587450592 0x2146ba40038786 0xf92061c64509da 0x72c33540038006)))) (q (q (q (w 0x2bf4052823e828f 0x188c38e83070b82 0x1b0c35786a30d2a 0x6f6466800282f3) (w 0x7ce3ec8afd0f95 0x2bf43d182c90cc9 0x7cc23484630ffa 0x3bc0788b5b11fe)) (q (w 0x1c24089810d0e92 0x208436186a3023e 0x106c07a812483e7 0x2bf42e0871d0f02) (w 0x1f2c3dc83071512 0x1a8c31187490fb2 0x49641086c30d5e 0x1d2a100c0010e9d))) (q (q (w 0x20843a4820102f2 0xc0de81f3024a 0x6b2092c7470002 0x2a7c1a480ef186e) (w 0x1b0c35788210e92 0xc09282af0e96 0x11a433d4125837a 0x3d4032805f1952)) (q (w 0x20843a4848d0f76 0x2ec2348a7282f3 0x12940bc8481193a 0x188c35185c1094e) (w 0x1d2418386c30d5e 0x1c1c0bc41f39042 0x1d241838c2506a2 0x4446341799042)))))) (q (q (q (q (q (w 0x11a421e80ff0cf6 0xba461040ff887e 0x89e3fd88f10bc2 0x8fe14c85b70ef9) (w 0x3d4052833309b9 0x1a540bc8ca906a6 0xc6436686c30d5e 0x3fc410874907d6)) (q (w 0x20843a48a7f06a6 0x14cc311811f0dc2 0x122c21683190d9a 0x284c3a386c30d5e) (w 0xc09282010eaa 0xb2411f82ea81ff 0x7cc113879f08d2 0x1d2407f84a7094a))) (q (q (w 0x1c2437d86e10cd2 0x8043aa8a13023e 0x213207fc0031042 0x8fc18284690d6e) (w 0x29bc12c8a2d059a 0x10b41f587450592 0x47c38486fb0cd2 0x13d20bcc62b0c1e)) (q (w 0x11a41e685810bc2 0x5e425384a5044e 0x1b84089810f0e92 0xe64410811f0df6) (w 0x1d5450980ff0a66 0x1d2c0018201024a 0x259c22f842081ff 0x12541f083fd088e)))) (q (q (q (w 0x20843a4810b01e2 0x2a4424840f18976 0x112c22f83e10842 0x3272087c4bb0892) (w 0x1084248845f07c2 0x13743dd83b70692 0x42c183810f01ea 0x1a8c34a88210e92)) (q (w 0x8043a384bb0d86 0xc0de80ef12d2 0x89c497410f81fe 0x117c3a287510592) (w 0x6b41eb842115ca 0x12ec087874f0eaa 0x1bec38481bd12d2 0x42c077811f0dc2))) (q (q (w 0xe07f80030002 0x26b207fc45f0d35 0xdfc071410f8836 0xd82092c7970536) (w 0x4943e1417980ca 0x2672092c7a50f62 0x1e7c5bb82c90326 0x1ec450287c28327)) (q (w 0x81c17841bd8f4a 0x357430d807883e7 0x1714027874103fa 0x13e3a2874b0a1e) (w 0x6f402781930f5d 0x1e7c1108258809f 0xd6431583c10c1e 0x262c3d141939886))))) (q (q (q (q (w 0x85606882148403 0x81c10180a319dd 0x23a4662829b163a 0x80416482150f2a) (w 0x1ebc1648214844f 0x4940c98201044e 0x1e7a027c003009e 0xd640eb81258782)) (q (w 0xcd451e86d68327 0x75e34082f5065a 0x6f40c9898b0d9d 0x4941e08a808327) (w 0x7ce14981f2837b 0x262a0acc06502b1 0x1f3a0dec74b037a 0x1e5c49a84c313da))) (q (q (w 0x64c0de87a50f86 0x13e00185c5009e 0x198a0c9c29f0459 0x13ba0dec09b10d2) (w 0x4944c540af815e 0x117c24e8a26842b 0x1c643068935113e 0x10ec2e2815d0782)) (q (w 0x6f426a422781a2 0x1d020dec3c11722 0x1d1c10a8a71044e 0x162c0f585f6844f) (w 0xd4431183670616 0x1b0c38c835f0c1a 0x1e9c3cf81250f52 0xc02782268493)))) (q (q (q (w 0x181464b80c0844f 0x3c04f80551432 0x38c44f849d0066 0x3442588da5126a) (w 0x1abc351854d042a 0xc1406040558d86 0x181433f8c97136e 0x1274019800f013e)) (q (w 0x369449a80e3113e 0x15412480d10962 0x1d2436186a30d5e 0x6ba007c04f044e) (w 0x11bc1ad832d0dba 0xdac35380cd0192 0x1714164803903ae 0x1a5438c860d0836))) (q (q (w 0x1534471854d0d86 0x1a5408f86e10d72 0x2b5a02ac6c30d46 0x1e0c38b8aa10a62) (w 0x1543e380c18592 0x47c38c866908be 0x1e8c3e283590f5e 0x3e001804f001e)) (q (w 0x2a9400581a70a91 0xb240e5866b0672 0x51c5524055815e 0x1543a081fd0592) (w 0x24d4220892a80ab 0x12c424f83c10d86 0x85402a87490e8e 0x6f2027c00f009e))))))) (q (q (q (q (q (q (w 0x85406882c90942 0x267c1d1825880ab 0x19cc312860f1542 0x270438882070406) (w 0x2ddc1648db9125e 0x85413580550f6a 0x1d343a5800f009e 0x13e0928200801f)) (q (w 0x24d202ac0d107b1 0x13c02a8749198e 0x36741b0899280ab 0x28c22f86950136) (w 0x1e5438c86c30536 0x13c02a83590f5e 0x4ca007c74d001e 0x15645a8741068e))) (q (q (w 0xbdc17c847904b9 0x7a407b836a81c7 0x325c1de41478592 0x6be15088d2834f) (w 0x24ac22f80c10ea1 0xe3408f86690782 0x1d14490850b02ba 0x576001800f062e)) (q (w 0x1d140ae80c70e81 0x1a5449184ec818f 0x2cfc0d3415d8d86 0x1f8c27680fb014a) (w 0x69a0dec6c30c46 0x19402f86050072 0x1ae41838a97037a 0x1d3c36186a3023e)))) (q (q (q (w 0xc5c3a280c70e92 0x3c0aa80c78e8e 0x24aa0dec11f0d72 0x49418380b31162) (w 0x1a5408f86b90f4e 0x51c0ae40b38d86 0x11fc0de87490166 0x51e00780c7062e)) (q (w 0x80c3a080d309c9 0xb2445d881503e2 0x51c3cf80d38c56 0x31e3a6826b018e) (w 0x1fe2061c0c30dfd 0x1bac3028dc30772 0x119454b80bb00be 0x29c341866702b2))) (q (q (w 0x1e7c3c7832b060e 0x47c35c80ef0f4e 0x51e36186a30c46 0x188c11080a70ad1) (w 0x57618c86090d86 0x29459f813f0c09 0xe40f48c97152e 0x5743cc832b060e)) (q (w 0x188c08f86b901de 0x1fa209fc6c30d46 0x6f608f86e10fda 0x5641b08b3f01f5) (w 0x12620e5c6c30c46 0x11544c681ef0aba 0xf7402541e98a1a 0x12544c4802b097e))))) (q (q (q (q (w 0x3bc686800b080a 0x3be06387428097 0x296c0f48c1710f9 0x6f43a0849b03e2) (w 0x49411c845f1722 0x1ae428785c51456 0xa9a0f4c50d023e 0x115404d851d15aa)) (q (w 0xd8c71d41ef88b2 0x7bc22f8a990996 0x164c2cb85a907c2 0x1bcc08f86b90442) (w 0x7be28684fd0632 0x7a60f781e90f3d 0x1ea43c183350a79 0x75c52586d10096))) (q (q (w 0x1d042558c2f0dd2 0x1cac01c81f31722 0x171451581250472 0x1ae4334850f08fe) (w 0x1b0c34a811f0dc2 0xc01e800f03d2 0x304171403d81de 0xf0408f8669043a)) (q (w 0x3bc01e892b08be 0x325a01ec7470006 0xe40de80c317aa 0x47c35c81250966) (w 0x14540ae804b814e 0x445ec40c3814e 0x205406482c918f6 0xbc061879f0b9e)))) (q (q (q (w 0x18243a186830cce 0x1d2436183190c46 0xc2e2850f007a 0xf6063800f08fe) (w 0x14d43c1804d0f51 0x1d6c24d810f0652 0x49425980391722 0x1ae42e287a71456)) (q (w 0x273a026c43b023e 0x117c08f86690182 0x1341e080ef9256 0x274410c404d8e86) (w 0x22ec0f9822882bb 0x1ecc3cf89cf09c2 0x1b843348743009a 0x31ec5ec404d823e))) (q (q (w 0xbc06482c903af 0x1a0c3338011197a 0x51c3a1813f0b9e 0x188c304804d0e92) (w 0xc01e86c30632 0x1bda01ec0c7001e 0x1b0c311815906c2 0x1d0c3a287470806)) (q (w 0x4fe01e80c7001e 0x13b403283610095 0x2f54449404b814e 0x1e7c15388bb09c2) (w 0x1b0c35c86a30096 0x1d0c0538ca5023e 0x1714287813f0e92 0xc063800f08fe)))))) (q (q (q (q (q (w 0x1960b28a5c8097 0x4fe2628ba506b1 0x117c3a589bf0e99 0x116c1fb8b9c828f) (w 0x19413d416588b2 0x1961108cb10192 0x2e8a0f4c2ff1091 0x27dc1d641ef87c2)) (q (w 0x7bc2cb42018046 0x57a0f7c3190de6 0x241a0afc3b516b2 0xdcc04182550a6e) (w 0x1b3415685970b26 0x18ac30783190de6 0x12bc34c42158136 0x10642eb892f07e2))) (q (q (w 0x2f042cb81e70552 0x1c2411084ff0622 0x1b6418c86f30c12 0x34406480cd0d5a) (w 0x47c370856d135e 0x8661ec87c48193 0x6d40c781470429 0x23a411086ef09fe)) (q (w 0x1aa0a3c6ff0146 0x184c6858b9117c2 0x12b2035c5fd0c0a 0x28446298be1065e) (w 0x4d45ec860501ae 0x31c433c89110446 0x1b3408f86b908fe 0x362446781d30632)))) (q (q (q (w 0x1e9c3d484ed117a 0x2cc06c418f8732 0x2e44144849b0f46 0x47c35c879f1256) (w 0x2ce36186950c46 0x18c13d864d04f1 0x366206cc02f027a 0x252c44880350366)) (q (w 0x85604e80a301ee 0x17c07d80371631 0x3e406c80fc806f 0x262a02fc6250cb2) (w 0xfa44cb40d99762 0x89e694857681fb 0x8a63d18d290e55 0x24aa11cc7130e9d))) (q (q (w 0xc92124c7471026 0x9763bb82538e1e 0x21a43a584a10de9 0x1c4c3a442898d86) (w 0x120c46c428b82aa 0xa9e4c587c48533 0x1d3a154c7131255 0x165a156c45f04fe)) (q (w 0xab440942af8a02 0x245c28885d0855b 0xdca158c2210b56 0x232c1108cb10136) (w 0x1bcc366862b0cb2 0x6345b742cd8632 0xba63b787791196 0x1d02175c3e10925))))) (q (q (q (q (w 0x54c3a0419b8336 0x55e0ab874082a7 0x6aa0a4c1490e81 0x68c3a041ab83a6) (w 0x52e0a587408347 0x1d020f2c1e50e81 0x23443a041998332 0xbce2b1874085e3)) (q (w 0x1c7a17ac1d314ed 0x2cb43a0430583a6 0xc8e41687408617 0x1d02195c1d31725) (w 0x30643a0432f9836 0xcd60e98c648667 0x1d0219cc1d312a5 0x219c3a0434791b6))) (q (q (w 0xd6e717874086a7 0x1d021b0c4c70e81 0x74c481436b985e 0xdce374874086df) (w 0x24ea1bfcc170e81 0x298c3a0438d83a6 0xe8e50e87408727 0x1d021dcc9250e81)) (q (w 0x74c67f43bd99ea 0x83e0e9820e8787 0x1d021e6cc270e81 0x328c3a043dd8ed6) (w 0xf7e1ef874087cb 0x7e20e2c1d30389 0x336c3a041f983a6 0xfc64ab874087d7)))) (q (q (q (w 0x1d021f9c9d70e81 0x19bc3a043f58982 0x7060e981c087ef 0x1d02203cd1f0e81) (w 0x283c3a0441190ca 0x10666288740882b 0x1d0220dc9eb0e81 0x37c3a0441f94d2)) (q (w 0x8d611a874081bf 0x1d02214c5db0e81 0x7b43a0417382e6 0x74e0e9887283db) (w 0x1d020c7c18f0e81 0x6bc3a04387870e 0xb60168740835f 0x1d02047c08f0e81))) (q (q (w 0x4b43a0425784ae 0x57e0af8740825b 0x1d02215c9e30e81 0xbbc3a0442d94b2) (w 0x10f6410874885df 0x110627e8dbd0a0d 0x5fa221c0030e7d 0x25cc395417f8302)) (q (w 0xa5440382091542 0x110c08f86690bea 0x11263aa84431396 0x114610489730e75) (w 0x22444178031074d 0x446a143a78f4e 0x115e34185cf0cce 0x23140f98291074d)))))))) (q (q (q (q (q (q (q (w 0x47c3348b8903fa 0xb8a1d3c62b0c8e 0x11a63a2845b8a9a 0x15341d3c815074d) (w 0x159a237c46908db 0x265c64381810692 0x3443bb87bd0e46 0x10f43f883e90482)) (q (w 0x61423740d18442 0x1b241f682ae8483 0xabe30385ff0bee 0x90622485f30481) (w 0x338c054870b0bed 0x9ea237cd4d04f6 0xd24205447192da 0x2d0c1d88aef1472))) (q (q (w 0x12841db83c9078e 0x31543d1898b137e 0x1b0c35782410b8a 0x47c33481f30e12) (w 0x5543a4440b8892 0x1e7c059804f0cce 0x1b0c31188690816 0x2ce12087a50ede)) (q (w 0x15ec205c0130a31 0x1ff463d85b917b2 0x1b342768729005e 0xa4416488bb0632) (w 0x11e608f86691542 0x11e423dc9f10eed 0x18ec136826f043e 0x22ec55081670522)))) (q (q (q (w 0x15341cc8c550592 0x19a405982410b8a 0x1124315860f023e 0xa2e145892a88f3) (w 0x2f642bd840b0f65 0x1b3423b85b90536 0x13b414888bb0632 0x19a45508729019a)) (q (w 0x9bc13682c9023e 0x183c148863b043e 0x2a8445d81670c56 0x87e164811f0cd2) (w 0x13840aa88930e91 0x87c3bb8771061a 0x59c148863b04de 0x153416488bb1542))) (q (q (w 0x183c08f86b90cd2 0x59e36186a30c56 0x59c007c00f04b9 0x90422485c508f2) (w 0x11242f9846d0166 0x1e9c145879e8167 0x47c35c854d0f4a 0x59e23f86c30d2a)) (q (w 0x1b2428285170e9d 0x15342dc830d0af6 0x18ec13683190d9a 0x22ec55082930522) (w 0x153462a81670592 0x47c33482410b8a 0x59e224862b0c1e 0x24cc47b88e70401))))) (q (q (q (q (w 0x7c43808bf10212 0x37c12087451176 0x1e92059c0b304d6 0xa9c3e6404f809e) (w 0x15ec36485050a2e 0x1b342dc830d0afa 0x18ec13688bb0632 0x22ec55082930522)) (q (w 0x59c059804f0592 0x47c31586690c1e 0x90422485c50a9a 0x11242f9854d074e) (w 0x2ce22485f3030a 0x1dfc3bb84670fc1 0x59e3f0877681bf 0x87e05980670e7d))) (q (q (w 0x245c16282c302c5 0x18ac32c8b1d14d6 0xb1438541638442 0x50c31a85fb0c52) (w 0x28429d85af1552 0x19d433086590152 0x1ab4315864511e6 0x10fc48741438442)) (q (w 0x1ab432281430de2 0x8841358a47087a 0x61423441438ede 0x26c42587028483) (w 0x1d5411082950c8a 0x90410f846916ba 0xbc377421f8e8a 0x62409581db0c06)))) (q (q (q (w 0xb141618917052e 0x20f432c80a90142 0x8843158645087a 0x291c3b78b8903fa) (w 0x1eaa0c4c26b0efe 0x87a12ec21f06e2 0x191212ec25d102a 0x214a136c2210206)) (q (w 0x19cc32c860f03aa 0x9b43a241d58592 0x19c10f8189052a 0x165a137c25d0166) (w 0x4ec280860307da 0x4ac2ff827b0c5e 0xaac38581830206 0xa4432c860f0de6))) (q (q (w 0x18ac18c82e50526 0x9bc3d5822104da 0x15340c4825d087a 0x87c05980670a1e) (w 0x2a409d827a8313 0x1c2c0c182ae8153 0x87e0ea862a8307 0x8407580ad03f1)) (q (w 0x2d7c1c241f98a0e 0x2c2c4813084bb 0x141c1ad87630bea 0x2cc0c4837104db) (w 0x9bc40a87aa84df 0x272c059818904da 0x19e05980670e7e 0x19a435c8b910ec1)))))) (q (q (q (q (q (w 0xb74134811f051e 0x22461687470872 0x59400585bf048a 0x292c54c837305fa) (w 0x1e7a044cad91042 0x143c3b787a50186 0x30e03385c50166 0x4940de803901d1)) (q (w 0x1ae43d28a2b0f3e 0x1b2c15540e9823e 0x153417180e88313 0x91c56c85c50a1e) (w 0x1d24059836b0266 0x4cc044818500ce 0x15e419a8c1d06d6 0x37cc13580b300ce))) (q (q (w 0x165c1f084988113 0x3a618c86f30442 0x91627e855d0e8a 0x9a63d2803d0edd) (w 0xf842ef851d08a9 0x164c2cb828f0b52 0x196427e82211962 0x9b618c86f30c56)) (q (w 0x1e7c09285490379 0x143c122826d0f4a 0xad441080890b8a 0x19c54c81650136) (w 0x7f40de41658166 0x30a122c79f024a 0x157407440c38ea6 0x6ac2b240e989fa)))) (q (q (q (w 0x7520d5cc7106d2 0xfb440a878d00c2 0x11fc06182210b2e 0x1bcc315860f09fa) (w 0x272c40a40618632 0x9040d580610e8a 0x594030c7490112 0x1d4c13440c38af2)) (q (w 0x2b9419f806082cb 0x6ae05980c306c6 0x1e7c2598add0eb5 0x18441080e90f4a) (w 0xbdc04485650356 0x30c1ca80c306c6 0x1e9407e87a280c3 0x42c08280d08113))) (q (q (w 0x11044e587f08187 0x1bcc059845b0186 0x1d2403087450632 0x30e03380b3056a) (w 0x184074c45b009d 0x11043f840c38186 0x414068c43d01a2 0x18405983190de6)) (q (w 0x30e06187450216 0x30c57b88eb08d1 0xc6437980d081fb 0x4620d5c0b301a3) (w 0x45e3e181171346 0x110439181811785 0x10f418c86f3022e 0x3a43a281ab0442))))) (q (q (q (q (w 0x18405980c301fa 0x2cc06887528187 0xed404d80e681a3 0xfa404483490202) (w 0x39e21e810b0f46 0xa4414981830555 0x1bcc054821f05ca 0x18ac18c86590c1e)) (q (w 0x39c074c221087a 0x143c2a684f701a2 0x205402740d18166 0x4dc29e404f81a2) (w 0x19f431f86d31a0e 0xd2c2ba8465192e 0x274c26884e71646 0x49404481fd0942))) (q (q (w 0x3a43d287a30f3e 0x1b84323804f087a 0x34408f862b0d72 0x2cc287854d0186) (w 0x13e03080670b8a 0x82c68385e31515 0x1b8432386f30c72 0x47c31583190bfe)) (q (w 0x7f446282910526 0x2cc287854d1712 0x7ba030c0670b8a 0x1841108ad909fa) (w 0x11a40688ad909fa 0x1caa027c04f0362 0x6f43ad82091346 0x1e7c09284b304d2)))) (q (q (q (w 0x205422d40618f4a 0x13c28785c500c2 0x13e0c280b300ce 0x13a030c56b0415) (w 0x2602027c0670be6 0xbcc17e40898802 0x80407580890df2 0x123c20d83bd0016)) (q (w 0x30e2838a9b15b2 0x13c0338745102a 0x12c3d240d18166 0x13b40bc87b081cf) (w 0x39c261804b01d3 0x2cc027873f01a2 0x118451c820a8097 0xb4c14983c90dc2))) (q (q (w 0x262c08f89bf05a2 0x1e8c0fe88c51712 0x2cc03385c50a1e 0x7e43a480e5102a) (w 0x19c2838ad90186 0x12c027826b0166 0x39e20483ac81a3 0xdfc31d800b042e)) (q (w 0x2a840f882910526 0xd6c2a682c91176 0x183c08f86690a0e 0x66c22640fd8c56) (w 0x2242dc86f90ad6 0xa441bf800b015a 0x3f445d8aa103e2 0x123c2e2811f0cd2))))))) (q (q (q (q (q (q (w 0x19c3a2850706b6 0x12e025804f0166 0x12c07288150489 0x19c2e2850f01a2) (w 0x12e03385f30166 0x12c08581050fb6 0xb32025c0670be6 0x59c3a4845f0a66)) (q (w 0x1de43b78bbb01be 0x12c13580030efe 0x29c0c78666809f 0x18ac31287a50ede) (w 0x1152033c7490096 0xc742ec80231532 0x60415e40899142 0x9ac3d387a90622))) (q (q (w 0x1d32044c0890096 0x22ec643874f02ba 0x19a417181f30ada 0x13c044811f0dc2) (w 0x24a2033c0670113 0x33440328349030e 0x173c06680111052 0x189405386830cce)) (q (w 0x1ab436c862b0cb2 0x26bc68040118e92 0x13842d981e7015b 0x1ddc46580451826) (w 0x7cc00880458ef2 0x47c370866905c6 0x2ce11086ad0db2 0x19466884ff03cd)))) (q (q (q (w 0x29c3418667019a 0x1b6431586590c4a 0x19a40f980450d5a 0x1ab436c811f0dc2) (w 0x2ca022c2e30442 0x1d240338045001a 0x12d2032c04b0112 0x72c2cb834d082e)) (q (w 0x1ec43db838b190e 0x9ac0268139145e 0x88423f86ad0db2 0x13602583190de6) (w 0x24ac01c8535021d 0x1ddc3b88d4f09c2 0x1ae421d804d0ef2 0x13c2e2811f0dc2))) (q (q (w 0x3a2026c04b02ca 0x3ba01ec03d014e 0xf43bb87710e1e 0x594171804d0e92) (w 0x51a01ec04f00ca 0x862026c04b0192 0x136026804f8ffa 0x112032c2590f85)) (q (w 0x1343a48011001a 0x19a417181f300ca 0x12c315860f023e 0x11ec3a28221007a) (w 0xf4007803d0e8a 0x36c3ec400f8fb6 0x11d404d881a8023 0xf60258c710212))))) (q (q (q (q (w 0x165c1a4849b05d5 0x4415882ca808b 0x47c37d826b0496 0xc64379862b0cb2) (w 0x16cc05640118096 0x164c0f3856d09c2 0x1ab436c86e109fe 0x7cc18c86f30442)) (q (w 0x1b52026c11f0cd2 0x1e41488ac30406 0x1340b189b70f66 0x1714171811f0dc2) (w 0x18ac32c803d0022 0x463a28221001e 0x1edc1c58045190d 0xc643798011145e))) (q (q (w 0x88402586ad0db2 0x6040c440118e8a 0x18ac307826b07d6 0x443a282210096) (w 0x2ef414c84e0807b 0xb8c007811f0dc2 0xb8c4f387450022 0x1b643a28011007a)) (q (w 0x3e0c2804b0d5a 0x1d22008c2d118f9 0x16cc39f807b08ae 0x18ac32c862503ce) (w 0x1bcc2c986ad0db2 0x63201ec2210632 0x7cc01e40458006 0x1d3c27f811f0cd2)))) (q (q (q (w 0xf63a282e3001e 0x22ea026c2c903e9 0xf40078973128e 0x40c658403d8e8a) (w 0x1964001824b05d2 0x1d1418c86f30c56 0x3c2f9804b007a 0xedc1d7879e801f)) (q (w 0x254417f83490742 0x4f428d895d1ab2 0x1b843d38d890f52 0x1b343158647023e) (w 0x12c35686d90632 0x2054007403d801e 0x62c3914065807a 0x11bc21e40678442))) (q (q (w 0x1940ea82c9027a 0xf411080670faa 0x191c32c860f001e 0x1c82007c04b0c56) (w 0x50c3bf403d9a6e 0x5fc39140018002 0x1963a282211176 0x143c00040798fb6)) (q (w 0x1e42f98065001e 0x82a000c0651396 0x247a007c56d05a6 0x19c4e7406583fa) (w 0x3502033c0010e8a 0x77416182c50142 0x28d4406802f0eca 0x191c3a88a1f0316)))))) (q (q (q (q (q (w 0x18ac32c82210152 0x1d140fe843d0096 0x82a000c0670002 0x47c14882d30dc2) (w 0xdc40fe8b89118a 0x36a4577859c80cf 0xf241e382930e12 0x203c5c488c5023e)) (q (w 0x1e62b6837103fa 0xad413f82fb1bcd 0xf142a783a48113 0x16e0fd8a5300b6) (w 0x47c334824b1541 0x2860c2804b0e8a 0x42e289ed0ea1 0x6143a280a10096))) (q (q (w 0x12e24d8a2c8003 0x600085f30891 0x18ac31280531331 0xb440fb8bf480a7) (w 0xbb4535827504f2 0x18ac32c811f0cd2 0x2a623d876e8143 0x1e5c3ca84a109c1)) (q (w 0x1d0a056c0010f1e 0xf7c12b40b38002 0x142c56c80ac8193 0x66c0e68700815b) (w 0x7c00581930266 0x2ba2066c3470a16 0xe1c25582470ca6 0x36944e288bb09c2)))) (q (q (q (w 0x3343a488290692 0x2a445986b90e8a 0x6bc00f86ad023e 0x2b42fa850b15b2) (w 0x1ddc3f983ba8153 0x2b456c80a90f4a 0xd1c63340a98a16 0x2a605480b3015b)) (q (w 0x22ec2708d7b02b9 0x7c454e40cd8ada 0x6041a487010762 0x36242b6831112ba) (w 0x47c37087a90f4e 0x170a068c6ad0db2 0xd743f583b10992 0x2c451845f1532))) (q (q (w 0x2cc2fa801f18e2 0x37e6df84e081b7 0x3961888a791175 0x13e02780df81be) (w 0x13c3e680e50f9d 0x13e05480d101b6 0x126c14789dd0929 0x47c33484e11542)) (q (w 0x36e00f8c710016 0x369406d80df0f89 0x7c41483490716 0x1ab436c86c30d5e) (w 0x17d405480b301a2 0x11aa027c04f0e92 0x1ddc3bd88cb019a 0x1b34068804f0ef2))))) (q (q (q (q (w 0x2a408f83190dc2 0x3366388c62809f 0xfc38081f11175 0x3444278829187a) (w 0x7c02780cd0152 0x34a027c0b30bea 0x13e02787450002 0x2a63e38bbd0e61)) (q (w 0x1f7c47e829f0259 0x10dc0d786fd17e2 0x13c059801f01a3 0x272423a40d38bea) (w 0x14345cd80db84ae 0x13c05980d3086e 0x38a4038817281a7 0x2fc423a8199020a))) (q (q (w 0x7c21b86fd01a2 0x17d402780d30166 0xf94167826081a3 0x31c4005823b0812) (w 0x10b406d40d3803e 0x2cc21b80c301a6 0x34e2fa80d1009e 0x49c04b82db01d9)) (q (w 0x1c446e86e31742 0x23c0828e290076 0x10a44648bf108ea 0x2cc21b80c301a6) (w 0x6142fa804f01a2 0x1c622185f3009f 0x1c02047c0b3015a 0x20a461e803f158e)))) (q (q (q (w 0x1c406686cb109e 0x25e04780b30546 0x2b62998c5f1ab5 0x2efc194804b09f5) (w 0x2b41eb8849064e 0x1dfc3bc811f0dc2 0xa8c3a285f30006 0x42c41087431396)) (q (w 0x13c000808f012e 0x1341f486508097 0x1dbc21584fd0eea 0x161c0a282ef008a) (w 0x13c1e787490006 0x13c2f9804b0166 0x116059804b0192 0x304c164886f02ed))) (q (q (w 0x10dc001877f0ede 0x17cc022804b0166 0x13e47144003809e 0x11400188c908ea) (w 0x12c02780b3086e 0x42c08280708007 0x294439e40038006 0x12e1db833c808b)) (q (w 0x1365c484d903b9 0xeca001c4f70005 0x110a027c81d07a6 0x3a038c0031396) (w 0x11c5b4400f849e 0x612023c8270766 0x1c4001808f8be6 0xc063873e8007))))))))) (q (q (q (q (q (q (q (q (w 0xc3a340718166 0x2cc4278070812f 0x1d1c4c58238815b 0x1a5408f86b90e32) (w 0x268c6e740c38d86 0xf040928c6909c2 0x30a063c0710006 0x47c33480c7058e)) (q (w 0x153405687490006 0x81c4e840c98166 0x11940618d3d1a16 0x25c1e0892b1722) (w 0x1d241f8811f0d72 0xc064850d015a 0x3263a680b300e2 0x93c3d082c50cb5))) (q (q (w 0x24ac2e68b2302d2 0x25c1e08b89118a 0x3240fe80ad0002 0x14dc32e829c819b) (w 0x24ac59181bd192e 0x231412789a10782 0x3460fe811f1712 0x1d2406685c5012e)) (q (w 0x1d340648001015a 0x236422982288193 0x3243cf8b9102aa 0xc08f86b900e2) (w 0xc0568248819b 0x117c060874481a7 0x31c33487190186 0x34c0018749023e)))) (q (q (q (w 0x123c02a40c1815a 0x1b6a02ac0030a0e 0x23f420c80d512ee 0xf94117859f0b36) (w 0x2fc437e819913b2 0x95c0588be308ea 0x34c060843700aa 0x1c400180ad0166)) (q (w 0x1f443a340558192 0x2cc40a80cc80e3 0x406840ad80aa 0x1d2406980970b8a) (w 0x63a68055015a 0x1da201ec5330079 0x156228873b022a 0x1543a7803d0e8d))) (q (q (w 0x47c370800116ba 0x25cc00184430e8a 0x1d1a001c4430002 0x1564be803d928a) (w 0x17cc00140978136 0x605983170002 0xe22189730be9 0x2b62b583b71ac9)) (q (w 0x42218b5d0e05 0x404780030bea 0x126418289868003 0x23e35180968007) (w 0xe8a058c2a50001 0x57a059c0010a16 0x5b4000871506d2 0xe641b489ab0a16))))) (q (q (q (q (w 0x108c00040c18002 0x31e24d8a828187 0x262064c3110fb1 0x1e6c3ee8c6d1212) (w 0x10c204cc11f0df6 0xaea066c7cd145e 0x43aa84a90582 0xc8c4f088e481a3)) (q (w 0x34e0008b4f057e 0x2c0206ac3491719 0x1cdc3f48be10bce 0x47c37086b91202) (w 0x15b406a855681b7 0x60406ac5f10dce 0x1f3a06fc0c30ea2 0xc4441540cd819a))) (q (q (w 0x8ac00040e58ea2 0x3b6118800081d3 0x2077c2330001 0x67c00040fd85ae) (w 0x40e0d480008203 0x208ac7150001 0xadc00041178bba 0x49615d80008233)) (q (w 0x2096c2b90001 0x2c40ca4139857e 0x51605882248287 0x20a3c0b10321) (w 0x65c0004155914e 0x58e0d1800082bb 0x20b2c23d0001 0xacc0004167846e)))) (q (q (q (w 0x5ce16c800082d3 0x20bbc2f10001 0x1aa400041798d2e 0x60e17a800082ff) (w 0x20c3ca6d0001 0x11f400041898616 0x63645580008317 0x20c7c8190001)) (q (w 0x2c45ef41918646 0x65655a80008327 0x20cbcab90001 0x23e40004199923a) (w 0x67e55d80008337 0x2aba0d1ca670001 0x21d400041a98162 0x6be0588d068357))) (q (q (w 0x20d8c8770001 0x345c00041cb9936 0x75644e8000839b 0x206bc0b101ad) (w 0x2cf400041e79626 0x7d619c800083df 0x20fbce090001 0xd4c00041f9920a)) (q (w 0x8062ad800083f7 0x2103c3610001 0xdbc000421f9ace 0x8961c680008443) (w 0x2114cde30001 0x2524000422b9c32 0x8c61c98000845f 0x2119cb370001)))))) (q (q (q (q (q (w 0xe8c000423784a2 0x8ee1dc80008473 0x211ecc8d0001 0xf0c000424192d6) (w 0x91e6e28000848b 0x2124c9190001 0xf74000416d82da 0x9462cc80008497)) (q (w 0x2014c0290001 0x211c000425792f2 0x9864b7800084b3 0x1802134c97b0001) (w 0x26d4000426d8162 0x9d61f9800084df 0x213fc3f50001 0x2c4581428b87ee))) (q (q (w 0xa661c18000852f 0x200dc01b0001 0x14e4000429b937a 0xa8e5a78000853b) (w 0x2152c4110001 0x2c44ea408b8116 0x25604a8000854f 0x20e3c1c70001)) (q (w 0x69400042ab92e2 0x2d605a8000834b 0x2157c97f0001 0x7fc00042b1915a) (w 0x8d611a800083ff 0x2159c0b10ab1 0x117400042b5885e 0x44605881108003)))) (q (q (q (w 0x85203fc0b100fd 0x2c402f42158162 0x46058801080bf 0x96a050c0b10141) (w 0xe408784970606 0x24ac5c883c10936 0x1dec3da87d511c6 0x47c35c847f0f9e)) (q (w 0x1b0c35185f10d26 0x37c2fa85c50186 0x155c0638b908163 0x47c35c856d1076) (w 0x2c406685f10dce 0x39406f81810186 0x4ca058c0c30302 0x31e151819919fa))) (q (q (w 0xd240af40b18162 0xa9408b80e681bf 0x39e1b287dc81cb 0x37d40118c4d0c19) (w 0xd7417e8315004e 0x28bc2ab4027971a 0x2e3401383490f9e 0x266c0c085f10dce)) (q (w 0xccc0a48175041a 0x63c09981d50016 0x2c406185090bea 0xcca013c16302ba) (w 0x1fc3334149841a 0x1fe3bb87cd0f62 0x57e3ea87130f69 0x155c28983a10f65))))) (q (q (q (q (w 0xacc0af856d0536 0x23941f080bb0026 0x11fc05386830702 0x189408f87090d72) (w 0x17c437386930c56 0x2e4429a8da882bf 0x1de43bd8d4f017a 0x1ae43a1815f0ee2)) (q (w 0x1e5a0afc11f0dc2 0x18ac312815f00fe 0x58c4f787490302 0x63c09981610b8a) (w 0x9c2fa850902ba 0x9e06380b10186 0x1d6203fc0bd0ef5 0x1f6c01340b181ba))) (q (q (w 0x2f6108801a804f 0x57e1508abf04a1 0xe3c1e583430e41 0x48c0f284990a86) (w 0x73466089dd019a 0xa9446f8133053e 0x14240c0815d03fe 0x9c0db815f0186)) (q (w 0x8c20bac1390247 0x72458e828f02ee 0x67c01481250582 0x6dc0ba812302be) (w 0x2172013c7db004e 0x48e09680298582 0x5d66068c7f0b21 0x1f7206ec0dd0e79)))) (q (q (q (w 0x95c0fb41c990c6 0x945bd41e58456 0x21443cc402597e2 0xc443cc41f79452) (w 0x8ae2b689f28423 0x96e152826f1879 0xade621898b0f29 0x39c3dc8af30fb9)) (q (w 0x60408a8bb68573 0x9bc45082a48577 0xb0e403876c857f 0x1bfc3578a9f1b39) (w 0x2ea162c7490d86 0x9417f81f1127a 0x119461e8b7b001a 0x29c341814d005e))) (q (q (w 0xb1e3158625023e 0x181444f8c97020d 0x367404f80a517b2 0xb1407c80fb0066) (w 0x1ae431586250e92 0x90c4954033823e 0x1ae431586250782 0x3e63618695023e)) (q (w 0xc444ae818101bd 0x1b9c3e287c709fe 0x37e28582390be2 0xc440ce81b50325) (w 0x11641f089971352 0x26fc25083c708be 0x13b404d80a31316 0x41e06780cb0732))))))) (q (q (q (q (q (q (w 0x5044cb88b704f5 0xf241d8806b0692 0x2dec17f898b076e 0x196413f810701ee) (w 0x204408f86b90c56 0x32c28582390be2 0x4b2035c0df019e 0xb04569800b19ee)) (q (w 0x12842f783b708be 0x1f542b6898b137e 0x2572083c11f0e12 0x1ac3cd8c0d01b2) (w 0x17c4373827f020e 0xf6406f850b0472 0xd3c327406b81be 0x1194230824d028a))) (q (q (w 0x1754347895d0b22 0xb1c065879b181a 0x1d2401989b107d2 0x9fc1cc80df00d6) (w 0xc6437985f10dce 0x154a019c50b0472 0x304c46583b715d6 0x1b9c3bc83250ef6)) (q (w 0xcc28582390be2 0xf544e64033804e 0x9bc15f800b0046 0x52461e406b8f0e) (w 0x47c370827f0152 0x2ec1bd867a8153 0xec400682ff06ee 0x3660538c3d16f6)))) (q (q (q (w 0x1e6c1e3856d15dd 0x199c06780d881bf 0x12841db846501be 0x1894054898b137e) (w 0x9fc356862b112e 0x574099806b0e92 0x14240c7827f0b8a 0xf1c1e4826680d7)) (q (w 0xc9460986ad0b3a 0x30c063806b0f7a 0x17d42e280270066 0x18b431c81468067) (w 0x34f425589af0366 0x2e4401b83110ada 0x1ebc3e287c70072 0x1b8435c862b0c4a))) (q (q (w 0x1ae3618695023e 0xf04054cdb91075 0x6a429b801881b3 0x660da82550b62) (w 0x1ed46eb870d09fe 0x3e41e387b31b72 0x47c384850b0472 0x12844c585f11022)) (q (w 0x10ec1ec80df819e 0x112c1ce89a4820f 0x1a0c06580cf090e 0x1d240d083e9014e) (w 0xf2c19880d9020e 0x4fc035898b0942 0x189435c86a30d5e 0x18ac08f86c3056e))))) (q (q (q (q (w 0x32e28582530472 0xe42b689af021d 0x1f143e3892b1722 0x10ec35c85c50f5e) (w 0x2bba01cc11f0dc2 0xf0406cc3c71b72 0x2e944c584a10662 0x1c2435c85c50072)) (q (w 0x249c3d74039823e 0x262c25080d8820f 0x41c08f870901f2 0x199c053838108ca) (w 0x18ac31280390e92 0x94c06185c5056e 0x17d401380330196 0x3ea019c74d0fb6))) (q (q (w 0x18dc0518615168e 0xa5455e827710a2 0x1e2a01cc6590c4a 0x36fc5c840cb85fe) (w 0x32c46440d98f6a 0xc441a48181076a 0x1f143e384ff12ba 0x14dc50b87e88197)) (q (w 0xf9c28c867f0ca6 0xbfc1288997026a 0xec41d9829f0692 0xedc1e383c90266) (w 0x36c3068b4303ce 0x19cc0af87d51b7e 0x32c40887090c56 0x8e408f85f10dce)))) (q (q (q (w 0x22f401640db8a16 0x26c16f84ed05fe 0xa7c1288287026a 0x1b40f38133033e) (w 0xf2400c402d82be 0x6745228357069e 0x12844ae898b0622 0x1b9c408811f0e12)) (q (w 0x92a00cc4ff0be2 0x57c0f38c3d033e 0xb0408c401f803e 0x67410b806d8302) (w 0x6434784a10622 0x32c18c86f30732 0x142c11c85f10dce 0x82c535401981b6))) (q (q (w 0x2d0c16985b10ca6 0x262c2b6819d148a 0x32c06d80190942 0x19cc37087090dce) (w 0x1714315811f0be2 0x210200cc50b0472 0x6400fc821003e 0xcc0db850b0472)) (q (w 0x35ec0084019804e 0x2044104833b0fd2 0x8e401640118be2 0x44066402d8a16) (w 0x1f343e787b700a6 0x1f0c3e7802d0e66 0x7c00c87770f9a 0x6dc2858239004e)))))) (q (q (q (q (q (w 0x7fc15240118066 0x170436e401982ba 0x26e41838afd034e 0x1f1c3da87bf0782) (w 0x1ae431586250faa 0x1b0c35786a30d2a 0x26bc06f401f823e 0x10ec6dc80a907b2)) (q (w 0x13fc267811f0dc2 0x36403585f10dce 0x862016c11f0d72 0x1ac01687b301f2) (w 0x1b46eb402d84a6 0x1eb45bb80a9042e 0x162c00985f680a7 0x7ac5c88ce506ce))) (q (q (w 0xf04495835106be 0x1c2434a86f300a6 0x7c03586250d72 0x47c3618319005a) (w 0x4401382530c56 0x44200fc50b0472 0xb61a884ff0fee 0xc1c1f483510dbd)) (q (w 0x20ac3f8878d0e7e 0xb2029c43d0ea2 0x188c34a86e703d6 0x1ec4361858b0be2) (w 0x1f343e187cf1996 0x44029801f0eee 0x46013850b0472 0x8ba00fc155046d)))) (q (q (q (w 0x142414c80af0032 0x5b41cc8027003e 0x4601981b70022 0x2a2200cc1c90fb1) (w 0xfec61e401f8946 0x30c13f8b7b038e 0x1d44494874e804f 0x6041d685f10dce)) (q (w 0x142463882bd13ee 0x8c5c683490182 0x2432016c0110212 0x125424d802d0d0e) (w 0xb600881090046 0x71c0848937017d 0xce01680c30022 0x26c3a4803d0175))) (q (q (w 0x14472810907c2 0x71c01680c30066 0xa22016c74d0022 0x1d340168011004e) (w 0x42c0828010804f 0x58c6334027804e 0x42414585f8805b 0x262008c011004e)) (q (w 0x304013c18101aa 0x9c1344033857a 0x9e0608033000e 0x454152840511c9) (w 0x26456d80c88067 0x1bcc09682c102ea 0xc641f080930cd2 0x45415288e5023e))))) (q (q (q (q (w 0xf601381910302 0x142c01e823901a5 0x1ec008403d804e 0x9a408a84d300a7) (w 0xf400380270322 0x221458a82fc804f 0x1ae25b892c807b 0x14240728a0d0079)) (q (w 0x1ac63880c1018e 0x322c13a403d8022 0x25044e686270a12 0x440358403132a) (w 0x24e0b180e480db 0x1d0c6c18ccd0c89 0x24c09c821700da 0x24e01380c30a12))) (q (q (w 0x126c57785c71489 0xd241be8331092e 0x15b42ab85850b06 0x1a8c373891f088a) (w 0x17c433486e10e12 0xccc0f8811f0d86 0xf8409180ef0266 0x140ae818111ca)) (q (w 0x1b43a480c30126 0x27fa013c027007a 0xa4092406d9226 0xc443bd4027804e) (w 0x12a406440298ef2 0x60409682c10132 0xc443e340938166 0x14cc0b840af8f8a)))) (q (q (q (w 0xa54308803908be 0x2640648211100e 0x3b44fb813302c2 0x2bc61e8093042e) (w 0x5740c082a50052 0x17c4408862b02c6 0x9c05983190de6 0x1d24666897c8073)) (q (w 0x263c17f831d0127 0x2cc36186a30072 0x29c02a4039804e 0x14c3a483e902ea) (w 0xc6437986c30d46 0x60405780290072 0x256a01cc0270166 0x2b6c3a140af83e2))) (q (q (w 0x4d40578aa2817f 0xb0408c821703ee 0x19a43aa80990952 0x20443158659023e) (w 0xe605980390be2 0x282a059c3ef0c89 0x1a0c3a140c18346 0x1d2436186230197)) (q (w 0x58c01c825a81a7 0x35601381150a12 0x1a7465d848506c9 0x2ec01780870c0a) (w 0x188c05386670d06 0x17c437386c30d46 0x36608f8669123e 0x1d0c06c82c30efd)))))))) (q (q (q (q (q (q (w 0x7c417f831d0e92 0x3540068025131e 0x9c0b181810072 0x5646dd400d822a) (w 0x29c32c8c390566 0x3043ca40d592ca 0x9bc3a480d50183 0x4541bc8181054a)) (q (w 0x257c2d140d982c6 0x360c05940db82d2 0x4b410b80c10022 0x60439383f901b6) (w 0x3406c816306f2 0x142431586c30c46 0x2ce0138039022a 0x18ac361862301a9))) (q (q (w 0xe405980c10e92 0x9c00683790302 0x255201cc163022a 0x1dec3b887751826) (w 0x2cc05780388167 0x9c08f8669001a 0x3606381150302 0x241a013c2110f35)) (q (w 0x12a43cd403986aa 0x8340d640af8f3a 0x2d425440c18266 0x32621e80290192) (w 0x1964064818101a1 0x30c3a180990c56 0x30401240c9801a 0xa7445c800b01de)))) (q (q (q (w 0x2084063803d02ba 0x3413f80c30a12 0x31141ba40258192 0x125c063816301b6) (w 0x42c008806b0976 0x30c01289690a12 0x4ca012c00d0192 0xf60ae82a50292)) (q (w 0xa7445c821700d9 0x9431586590e7e 0x343a1843d1042 0x3606480c30a12) (w 0x963bc841d0ee1 0xb04036c1810249 0x442f9800c8183 0x1c82064c105001b))) (q (q (w 0x25cc3a1875516a2 0x322006c00d0022 0x442f9800d0216 0x23e04786c2801b) (w 0x2afc011890b0505 0xb0400881ef15be 0x2f463882b103f6 0x200400c40c9801a)) (q (w 0x126424a83490936 0xb0410f819b13ba 0x4e4152818103f6 0x5b405e8c710562) (w 0x30c064800d0732 0x2afc01181948033 0xa412f81ef15be 0x60415285f30032))))) (q (q (q (q (w 0x31c40fd82b10272 0x5b405e80c30022 0x382a00cc00d0732 0x7c40998177157e) (w 0x5cc58e87e9051e 0x7ec05e82c101fa 0x30f2014c00d017a 0x4e410f82a5045a)) (q (w 0xa3c0f881770562 0x7ec1608b1d0fd2 0x3400c80c3017a 0x58c61e40298052) (w 0xa40638821017a 0x6600680c30032 0x24dc4ee82570519 0x57400682a50562))) (q (q (w 0x64061816311ca 0x1c26981f88053 0x142400681630052 0x31c061801900a6) (w 0x3a40f682308053 0x340a98213016e 0x14c0f282a480a7 0x14e006816302ba)) (q (w 0x135a05bc4db0e5d 0x1d4202cc059078a 0x142400682990456 0x14c14c80a90186) (w 0x30c00c85090302 0x67a029c029001a 0xac2064c20d039e 0x3240bb8aa302a6)))) (q (q (q (w 0x85c3d68059016e 0x1bcc40580250272 0xa4029822f0632 0x30c00c801109c6) (w 0x4600885f3001a 0x66008802d0019 0xa0446440258272 0x3400c80250212)) (q (w 0x2b6c073400d8022 0x1b9c5c68349015e 0x4631585f10ce6 0x664c782ff0125) (w 0x1e4c1f480a70175 0x1a8c3a4895913f2 0x12a43bd40258d86 0x4b416080108053))) (q (q (w 0x230c00c4011846e 0x1b0c351850d001a 0x460c08011046e 0x66099814b080d) (w 0x14340ae800d039a 0x46008823712d2 0x14a41a08c3b0a95 0xa940ab831f0766)) (q (w 0x8dc006850d0022 0x1ac204808c8023 0x7c462e891e805b 0x17c433986e717e2) (w 0x148c4c740538c56 0x8dc27e818100a6 0x21ac41e4053853a 0x52c5f88d25041a)))))) (q (q (q (w 0xb40298969046a 0x202416082a50bea 0x460068011025a 0x143400687630549) (w 0x56401c402d846e 0x2424148820301ce 0x2c743f48adb1b76 0xb0439f80af03e6)) (q (w 0x19cc36186230302 0x442f886e70c56 0xe6016807d046e 0x240439687890e61) (w 0xe601c812c80a7 0xa5461c813517c5 0x1434006802900b3 0x32e2014c43d1042))) (q (w 0xa43bf80e714ea 0x16415c4029846e 0x3416080290166 0x18ac32c850d0302) (w 0x208411b85f10dce 0x1d0c3ed812d087a 0x4401680070072 0x53))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129208119550066),(1,69521315265626845542768687),(6,1884206),(7,111225603105064813681123376),(8,74961038587906524779364398),(10,216198622784774158),(11,3858494481121468927643318936678193527114620934),(12,9150625516330755129390),(13,117661637206151),(14,13423141001),(15,4243188036150669582362),(16,1058472920454586482),(17,14161666199),(18,5030592244737567310704912154279967),(19,8634112154473641459754),(20,74960116232684591628836910),(25,66196621651688183166976046),(27,100955857912324294663462923),(30,810741950969946158),(32,3948040130968699535377),(34,175932329812000),(35,1040448076047851659),(36,12683960352),(37,113804889907271),(38,91280651690958680584699936),(39,9150625516333775315142),(40,126454307012669),(41,70730204155692635449016336),(42,103371644061222677013782550),(45,111233499189733038693408785),(47,1072090532207275337998464704534),(48,911195502196530025296212394028),(50,96723216208173269390843936),(51,486444838540402720),(53,123709756711026),(54,1540139),(55,25840670990353),(56,7600495455914460307488),(57,123151476981792),(58,7674746342559309725830),(60,4206339587295911731232),(61,1843415),(63,70727990159077730412658718),(68,136904701567183),(69,8117414169228445196403),(71,8486484171884992553047),(72,69520835506133846121111594),(74,118208171499634),(75,103371644061222679429931095),(76,9150639029328794247274),(80,34456452142077007930638368),(84,8634112167667781189674),(86,202326046023727),(88,6715317457702084673562),(89,8634058124475138129950),(90,11437373172406299140127),(91,916150590515741776064360628240),(93,47834259308566),(94,13893034119),(95,1441251944437350432),(96,499755),(99,1392686),(101,10552357313124948500494),(102,8634112177563385987114),(105,963870377963151374),(107,3320540048901900681222),(110,85768416788506),(113,9187519000632232583282),(117,1058472920454709362),(118,12148170899),(119,12148170866),(120,6937141223661031260738377006440475),(124,3579078221298600763419),(125,1288047087694594062),(126,12685058205),(127,123159865589792),(128,15772000427),(129,15771984011),(138,15771983918),(139,98415552807026),(140,12617924778),(143,413),(146,1540266),(148,13578425000093626638381),(149,222104838832168),(150,1540274),(152,1058472921126355058),(156,1458346),(161,1342130966025822218),(164,92918464438318),(165,127004935774254),(166,4543799557756877097648252462030870),(168,1040455772025462919),(170,12282388594),(171,127004801294382),(173,8523364134390055624818),(174,11611234350),(177,11476754478),(178,12013690994),(179,12282388627),(180,12685041835),(181,9150512902143968927776),(182,12281856078),(183,136351656042528),(185,12684992669),(188,129204898324594),(189,8265127749902600339612),(190,5030609575595627290424260231094303),(191,100616455241842),(193,128657021624367),(194,1835041),(195,15772123275),(196,1022413883913068590),(197,11409711218),(198,15772434602),(199,136904365744242),(203,15771942958),(204,1417262),(205,1515701),(210,8523359626942741372974),(213,101167352037490),(214,10604380193),(215,91284894117780385517895718),(216,136903292002418),(219,2031840),(220,355810211233259542),(221,8265123215508593377328),(222,36271538161123061611757600),(224,70729835063185730029289519),(226,79168595681312),(227,14429708334),(229,103366375325843),(230,12147990675),(232,129207784415402),(233,6678442010347226316847),(234,124259511984242),(235,193136781713058122187849940998),(238,166029410254886),(244,123708950847559),(246,101716906524718),(249,175925551767584),(250,1035946124077326383),(256,103363086532654),(258,121510599196879),(259,103365368234030),(261,911160140673584439623822999596),(263,12148154415),(266,32040334496790677406572567),(270,43433863675935),(272,128654806958127),(274,8634040113378720899119),(275,7139977687914897155813936638255136),(276,129207784521867),(279,12282314866),(281,15772041355),(282,92369513758766),(283,15772041262),(285,12080734254),(286,100616723824797),(287,14021219025409131642933),(288,12617965682),(290,1053962723153567791),(291,12617703571),(292,129204831215731),(296,136901547188390),(300,12617769107),(302,581901642269121693334019063922),(304,12282151026),(305,136351656050720),(308,100066967830643),(310,4206091864026900660242),(311,124259243548786),(318,247724370401951767),(325,10134577198),(331,1992482575180009390086),(332,1017933376915955826),(333,1711566884703133794),(334,136354609651826),(337,1482922),(338,94018043166766),(339,1342132619454013450),(340,7140235156471965309218570082312224),(341,16644489375),(342,1117015866782564441),(343,129208119345198),(344,100617327558790),(346,15772000413),(347,8043708257722670956576),(348,109416937314146673646043178),(349,8265123243001819955246),(362,36571740181417692946882566),(367,517972787932479526),(371,7600878292668978028559),(384,4243233072146943696927),(386,1035943925054070831),(391,2454456319081853858194311482654742),(392,63229100089386),(396,420),(405,8523413684433464639535),(407,96767157788718),(411,1843286),(418,128107803238514),(428,981897974974726225),(437,1121523315976249390),(440,66524144853024),(441,1040455773166034990),(447,127005405274158),(452,13893214406),(459,1117015863494377505),(466,1504246261309063182),(468,1504245711217672206),(479,7261870192064704909931283600498710),(486,127005002620974),(488,1058472920723611762),(497,481935193746874447),(509,13355966599),(510,120410819158130),(512,117112149532786),(513,120410953375858),(516,120410684416114),(518,963886882650996851),(519,8043748803868984664179),(521,3800421135786149535761),(522,571994192503022838055887429655),(525,1040455772629164078),(527,127004935594030),(528,8302021240248908120221),(531,8302025743848803926161),(532,8523220008206661992494),(537,1117005965138223182),(538,6936786507619185606796),(539,127005875298350),(542,704545),(547,1540279456911474710),(549,1540278906820018198),(550,1062978720179241074),(551,569514684466311547505743290383),(568,11438017183854142808086),(569,9187514494833447780466),(579,1558296054712647754),(601,53331615809565),(617,70730241085243671257890931),(629,2213825479221526577166),(630,17594266599438),(632,8302016736099458162803),(633,2066251526631850164238),(643,129208120270962),(645,15436898419),(646,15705333875),(661,3221487645),(674,29319735037954830904008759),(675,111061144182877),(680,32342566095827116572925966),(710,1042420474522404676952757035030),(714,238048294338592),(718,53332488683552),(719,124808731189362),(720,134155586912370),(726,544998783407841367),(730,7785373773),(733,136905641074802),(734,136905640812658),(736,856757880895007686586643243027),(740,119856431898656),(756,4464598496382667849768),(760,424),(764,100615985488010),(767,213308745809960),(769,222652312666118),(770,224851335921670),(772,3449143),(774,53332488618016),(779,120410953302130),(780,124259512524914),(785,3514655),(789,432),(796,3186987),(799,3350827),(800,12987052816778924843040),(801,8043708210992822616093),(802,30790016974870),(803,3547439),(810,36573806387904480635379734),(812,3547447),(825,3547457),(833,10551929453568162258958),(834,3318087),(837,391843406298734606),(838,7896026205543435853850),(840,927828394321231905),(842,3514703),(848,3449175),(849,3514711),(854,416),(855,3514715),(857,1121511768218574962),(861,13356496664934795034666),(865,428),(870,3449191),(876,3416427),(877,1121523314097201198),(883,3481963),(889,3449203),(895,17594266632214),(898,123155906789409),(924,127008760848519),(939,79168864116768),(945,1117019716348600366),(953,579421831557859770564293869599),(960,557135886064202096774431907871),(966,1008919576832491553),(987,8634112177563386011744),(989,463918595677175822),(996,1053965468711075873),(1005,15033679905),(1010,2941249),(1012,4026925088),(1016,1008926173902356513),(1023,311),(1026,111834161457776018038775858),(1028,1117019715073531950),(1029,1761376),(1032,3481959),(1033,136354475982937),(1038,1117019716349132998),(1040,1761313),(1042,66527366348848),(1045,1035951070201561121),(1047,11142297321521979711530),(1049,127008761389254),(1050,175925618925600),(1051,116562125734033),(1054,4026990640),(1056,123155906691105),(1058,648584874647511056),(1063,14429905055),(1067,1117016964482875506),(1069,522480784801194034),(1072,71032952232058840738758770),(1076,3514721),(1077,9150404802563201769505),(1085,25840670990350),(1087,120410952876146),(1088,3481903),(1094,26391433527334),(1095,65289926773522866186215450),(1100,1117015865104793657),(1101,409845160357314579),(1111,134150553231474),(1120,355801964828868625),(1121,9150625516333104226419),(1122,4026916896),(1124,11409866798),(1125,8633787858466026315806),(1131,3481969),(1132,123159933321309),(1138,1053962723422486666),(1141,15033565217),(1142,8486484158686758821927),(1146,118208171425926),(1147,118208171532426),(1149,7785504860),(1159,1666398390298755122),(1161,16643465271),(1165,1302551),(1177,11208482951),(1183,1058472920455176375),(1185,10551893420373096783894),(1190,2332729671694044334416522490560518),(1196,846816880043695580120248672326),(1198,199018786078794),(1204,10604478497),(1206,126447528566823),(1209,15100797073),(1210,614088989689704316686761353303),(1219,986405979695497331),(1220,14698561741),(1221,53332421509152),(1223,1053962173465280683),(1224,10551893412126692392977),(1226,120960977657970),(1233,10671595665),(1235,1040449725517127830),(1247,53332421574688),(1249,1058472920589369458),(1251,14508844018487257410486286),(1252,117658348609675),(1253,1302561),(1260,136901614297260),(1261,1612355193965133894),(1263,127006882013353),(1264,950359589014364275),(1268,8560329705974532849870),(1271,8634062633025789837426),(1279,11437373169657520209951),(1280,6125540257300004097690147737665578),(1292,26297235985448724523532298),(1293,1117019714604286051),(1297,17044175241230),(1300,13208413755560050876454),(1303,128657893728352),(1307,9150625516332567298183),(1309,12683968544),(1311,123707272192023),(1318,343),(1320,175925014822941),(1323,202317388120111),(1328,127008761258150),(1333,3758489632),(1342,129207382008013),(1348,517964540790104090),(1350,968361341193699466),(1351,1040450275608092807),(1355,12618090908207934595091),(1357,1121523315976560841),(1378,98416962125958),(1379,11878760480),(1382,129207784661194),(1386,1121530463204868153),(1388,129207784661199),(1391,123709756686493),(1392,129206576603275),(1396,1585386922112057376),(1398,121510599155912),(1400,963870386486919302),(1402,1013430876934242385),(1405,3948040130970780033056),(1411,120960977641619),(1412,1040455772629557383),(1415,8670987648019868516524),(1422,4026990624),(1431,14429708423),(1434,544995485342662708),(1443,1824007878944710662),(1444,123709890822301),(1450,981904030141407378),(1467,981897974974750798),(1476,3758481440),(1478,14698537162),(1479,63779392602162),(1480,1585320401323024416),(1482,10551893420373029634070),(1487,164380478373928),(1498,8486511180284925698087),(1499,8634085152673193787434),(1510,58830449360938),(1512,12617969311018801094687),(1513,129207717552333),(1518,164378196393990),(1528,11812519982),(1542,8634112154473641828406),(1552,1657391190574424112),(1564,11437373169657520111647),(1568,123159396450397),(1572,7600878300365559554063),(1573,25390246441291430295126031),(1578,15772377295),(1579,108202698242195238399959087),(1583,86871082672158),(1587,12282224778),(1588,123159127916625),(1592,14698537099),(1600,8265069173412978876431),(1605,129207314825355),(1611,1837521980254511180),(1615,8486322015906839584791),(1638,117659959279639),(1642,9150620988537844391975),(1644,6125438744705404038538038238920710),(1647,12282224775),(1650,12322906976431257542670),(1673,127005875372078),(1681,12322780866295170981919),(1695,202317321011248),(1698,9150625516330956423214),(1701,1823983689688825871),(1703,111229809408600771780157470),(1707,114363102445643),(1708,202317320814639),(1713,27504981055796855435386886),(1714,202317387923503),(1718,113260167282749),(1723,1630361895557537869),(1729,16644489273),(1734,1040455772226789511),(1736,1116992772810154000),(1738,981863890114289680),(1739,3579082724899838877728),(1744,12027736552154121953286),(1748,436900295977967656),(1756,128656685768782),(1757,1117005969499996217),(1768,113252852031503),(1784,1040455771018895529),(1789,9664077871),(1800,2031713),(1812,114363102224523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538985 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xdfa016c5471721 0x239201cc7e903e2 0x2fc15c40598812 0x1b9c01c82a500b2) (w 0x60431585f10ce6 0x4b4160823702c6 0xe60088029001a 0x14e39b829b00a5)) (q (w 0x27fc03e823f04d9 0x824029873f007a 0x1d5414a883d0406 0x1d0c21e82c10302) (w 0x1bec31586590ce6 0x17c4373811f0e12 0x58442b84fd046e 0x4b44b480fd0266))) (q (q (w 0x44014803902ba 0x3b400c40118272 0x5740088763054a 0x6608a850d001a) (w 0x56c19089df065d 0x1aec4608d908053 0x1b9c17380f713fe 0x18ac2f880d30cb2)) (q (w 0xe63a480b30d1a 0x2cc43580a70c89 0xa43a480390e86 0xf427e859f11ca) (w 0x59410388090ec6 0x5a400c811701de 0x340c0811502c6 0x460638011042e)))) (q (q (q (w 0x4545f88521131d 0xa941b984d28033 0x4542868163001a 0xe63b987908053) (w 0x10543ac801f0f2d 0x7e3a486ff014e 0x14e6a28df11a25 0x14c21b81970a19)) (q (w 0x7b2029c00d0022 0x14c21b81ab0336 0x1ca008c00d0022 0xedc17e83ff1882) (w 0x149400c83b30712 0xdac09981cd0be6 0x340088a9b02ba 0x2c1a029c1150a1a))) (q (q (w 0xd742ef82fd040a 0x2fc45c685210756 0x4b4132819b001a 0xdac09982a501da) (w 0x340088a9b02ba 0x117c526895880b3 0x642ef40738e92 0xbfc18d805900e6)) (q (w 0x4b4132819b00a6 0xdac09982a501da 0x3400881150a1a 0x2c43cb401982ba) (w 0x28ba029c0f7014e 0xe7c2c04059992e 0xbc302805903ae 0x2ec22386ff0026))))) (q (q (q (q (w 0x1a8c31180cb00a6 0x4e08f86e10d86 0xdec0098d4f0eed 0x34298853f05fa) (w 0x4e08f86e10022 0x1d2400989e90bbd 0x239401983e107fe 0x66c2f9807d02c6)) (q (w 0x4b413282c1039a 0xdac09982a501da 0x57400680110a1a 0x223a009c1150032) (w 0x190c1ac845f018a 0x60405982bb0c1a 0x3141ac402f822a 0xbc00f80338c1a))) (q (q (w 0x4c46c80b30576 0x17cc0e6873d0032 0x4cc15280ed0302 0x4408a850d06d6) (w 0x4b2009c15d001a 0x4cc15280ed1476 0x4c0f8815d06d6 0x3408a850d0022)) (q (w 0xfa469f87c68027 0x1b8401c80a70176 0x14c417f811f0166 0x14bc014874903e2) (w 0x106c1b9837f0a4e 0x604006800702ae 0x1c1200cc1150a1a 0xdac09985f3039a)))) (q (q (q (w 0x57400681150a1a 0x6415280130022 0x1043924013818e 0x317c3bb877b0eea) (w 0xb045638bf08033 0x52c0098201003f 0xa6006815d0266 0xbe2cf801f0259)) (q (w 0x29c5bb89911b29 0x1b0c15b860d0c46 0x666348019176e 0x1d2400c802f11c9) (w 0xa418f81490642 0x4cc1b586db0296 0x17cc0c0815d02c6 0x3400982af0022))) (q (q (w 0x5cc1004019818e 0x155427e836a8053 0x31c01481810266 0xf44644029801a) (w 0xa4006800702ae 0x1d442b685f10dce 0x17cc00c89691082 0x3400982af0022)) (q (w 0x121c2ca86b08033 0x177c0f8845f0376 0x148c28e834917e2 0xabc2de898f106e) (w 0xb040cd82a307c2 0x102446c8401040e 0x4bc11a85f30362 0x440098019031e)))))) (q (q (q (q (q (w 0x17243a64029801a 0xaec01980dc805f 0x2364017807f0052 0x17cc2e2800b0812) (w 0xa8c0b181b1055e 0x8d439e82070582 0x4c0088019025e 0x28ec1034029801a)) (q (w 0xcc0f881888067 0x63c09782a30052 0x1f6c00980110032 0x7b2009c0110be6) (w 0x10dc0088251053e 0xaac008c00d0026 0x62c11d800a8027 0x71c0cc81a48033))) (q (q (w 0x7a014c00d0022 0x52c1fd820111d6 0x17cc09986db083e 0x4400680290026) (w 0x22bc005401f82ba 0x34008837f0212 0x272c3f4403383e2 0x16f410382c10066)) (q (w 0x4c0b1801f025e 0x62009c0110052 0x3400983cd0546 0xa2c00540138052) (w 0xa4214817f19be 0x340088013086e 0x23b41138bb4801b 0x4e285818c8023)))) (q (q (q (w 0x7740ef882f089d 0x22043a1801983fa 0x342858ad90be2 0x327c079830e803f) (w 0x20bc66a88ed0ef2 0x22040fe81dd03be 0x343a1843d0be2 0x604006801f02de)) (q (w 0x264188874e803f 0x3ea00fc181003e 0x5bc0064029842a 0xa601484ec8067) (w 0x1d5201cc1d10231 0x15b40fe874f1842 0x26408f86e1001a 0x6ba009c01f0026))) (q (q (w 0x20ba00fc1b5173e 0x358c3e2403d80da 0x9f456c86ff05a6 0x2314446882f0032) (w 0x2e24148866903e6 0x47c0fe887b00c6 0xb0403685f11102 0x663a1850b118a)) (q (w 0x17fc01886390285 0x7740f082d305a2 0x4f40fe88c503e6 0x220400c87790eda) (w 0x153408f85f10cd2 0xf400787d48033 0x7f44628b890582 0x17c4440811f0dc2))))) (q (q (q (q (w 0xb7c0258c488063 0x21ec6ac895d03b6 0x1e6460680270f36 0x1b8435686d90062) (w 0xebc3b84027823e 0xbfc1db839b0692 0x232c16f8d5912ba 0x1de43b6877b027a)) (q (w 0x47c36c86e1004e 0x342e280190d5a 0x60409c40198026 0x342f98bb4804f) (w 0x9e10b80268063 0x44c018827b03ba 0x22043a1843d014e 0x3418c86090be2))) (q (q (w 0x17cc3e440318e7e 0x4c0188018807b 0x1b0c31180288027 0xa4c00f81dc8033) (w 0x7e0fe88c5106a 0xbfc1db8d571799 0x28a44ed882503b6 0x2232014c5f11022)) (q (w 0x22040ef4031827a 0xc43a740418be2 0xd45ee81428063 0x15c16a873a8097) (w 0x1661df844a80a7 0x7cc148827119b1 0x2740fe8835118a 0x47c33480630dfe)))) (q (q (q (w 0x230a039c62b0c8e 0x4a4095407d8112 0x76413c407f8da6 0x24e3458748811b) (w 0xfb454b8da117a1 0x1b8403f86851a96 0x47c14982910d46 0x18c5c488c50d86)) (q (w 0x1964046407f86e2 0x236489862b04c6 0x7840f181b30095 0x3e401b80d68097) (w 0x1b0c34a86230966 0x13b4051809d1016 0x1d24361862301f6 0x1d1c36186230d06))) (q (q (w 0xde39f800d1ba2 0xf842cb82730095 0x1d2403e89a709fa 0x27405380a301f6) (w 0x188c32386f30136 0x1b0c315831909da 0x24a025c54d001a 0x12e025850d00fa)) (q (w 0xdc00680890119 0xe6403f407d8026 0x3dc03e8749001a 0x12c287800d00e6) (w 0x1d0c39f8013006e 0x14ec6d48640806f 0x231452b83c9001e 0x21a40fe8d59106a))))))) (q (q (q (q (q (q (w 0x1b8431586730d86 0x942025c56d023e 0x1d1a039c2a1029e 0x1b84007407d843a) (w 0x1fe08f8b89118a 0x1f4006408d8f6a 0x243a049c73f00fb 0x18c16a8087010a)) (q (w 0xc6437986ff09da 0x2040418b8e810f 0x126401f81388103 0x27c44d408391ca) (w 0x167431f8c968133 0x15cc2f382a7145e 0x1efc1058a010be6 0x7f4127800f05a6))) (q (q (w 0x191c2e28b89118a 0x3408f86e10c56 0x4d403681dc801f 0x231414782c104a2) (w 0x18ac323800d1712 0x3204fc03700db 0x91c14340a390f6 0x1592057c00b0562)) (q (w 0xdb40818ae1015a 0x231414782c1015e 0x47c370800d1712 0x24c01b893f0036) (w 0x31c41588220815b 0x6fc6b240af801a 0x6047148a01076e 0xb52058c24f03fa)))) (q (q (q (w 0x1f042d580870102 0x26c0a6408780c6 0x143c1588287055a 0x1f1c02587c28167) (w 0x3dc2f28a888097 0xbe440e82ff0176 0x1bcc05b885b008e 0x11e1f488c30632)) (q (w 0x12c0238099052d 0x2314147824f0166 0x18c02e826b1712 0x28c0578057010e) (w 0x1434461850f1612 0x740e04047801a 0x2c15881cb050a 0x2c4092401d801a))) (q (q (w 0xa5c05b83d7003a 0x2314147824f0582 0x47c370826b1712 0x2a5c189806300ba) (w 0x1a8c023804f05fe 0x2bc02b80870d86 0x2c2405183190de6 0x230c31586470a1e)) (q (w 0x24c056800d0a1a 0x8a200ec09f006e 0x91c026404786da 0xb0408c81810016) (w 0x12e158800d118a 0x142c023862b0c8e 0x6c56c840e808f 0xa2023c50b008e))))) (q (q (q (q (w 0x1f4c3db887b03fa 0x1d2014c7cd0f9e 0x1361eb81210086 0x1cc442280811135) (w 0x1cf402680530e76 0x21ec031800b14a2 0x13c403781f50ce6 0x2bc0068e110052)) (q (w 0x10d2026c62b008e 0x34090804303a6 0x26439840438012 0x12a027c06300a6) (w 0x294439e804f0086 0x21ec46280870582 0x3844014806f0ce6 0x18ac32380af009a))) (q (q (w 0x27c00e800d008e 0x24c05e80370126 0x2a5a00ec73f006e 0x35c11183ed100a) (w 0x78401a81350276 0x1e346408b950082 0x1b0c3518623014e 0xc64379862b0c8e)) (q (w 0x44c23f85f3087a 0x3400e81fd021a 0x14c415385828053 0xbfc301852d0c7a) (w 0x33c05d81350276 0xfa42e0804103c2 0x1e343f88c81172a 0x1abc3518623014e)))) (q (q (q (w 0x1b8431586470d86 0xa42f9843d023e 0x743a1811303fa 0x2862014c54d001a) (w 0xc3c3dc40358b6a 0x2d441e40378f5e 0x1d0c44c81fd0087 0x10f431586590226)) (q (w 0x4cc0a8832a808f 0xbfc4f081390aba 0x22c05d82b501fa 0x2b7c25d83e1092e) (w 0x29c085873d008e 0xa4006843d0e86 0xd2025c01d021a 0x118c5ca85c1019e))) (q (q (w 0x943c687f10b56 0x1a8c3118821072e 0xc642c686c30d5e 0x9621e8743014e) (w 0x1f2c0fe82950085 0x18ac32c843d001a 0xe9424d8af4806b 0xcb4184894d090e)) (q (w 0xd41f485c10176 0x1a54311810b00d2 0x3436186af0d46 0x29c18c858d08be) (w 0x2cd42f44035887a 0x1744231821b026e 0x1ee43228c390b6a 0x36ec0fe84330f5e)))))) (q (q (q (q (q (w 0x1bec2c68025006a 0x18ac08f83190cb2 0x1d0c05380290096 0x34287801d087a) (w 0x60412282688053 0x7f42f98c810082 0x3400e80290226 0x134c01f82688087)) (q (w 0x2b7c25d8183092e 0x34021873d008e 0x7408680291042 0x1e3418087f08087) (w 0x7421e803d0be6 0x36e42da85e8807b 0x4dc01a81fd0f5e 0x25d414a85ab1872))) (q (q (w 0x1964021803d004a 0x1d0c00680290c56 0x4c287801d087a 0x8f403985f4804b) (w 0x32040fe80410302 0x1642014c1130e0a 0x1a4421983db1436 0xf603483a4806b)) (q (w 0x117c21083b7006a 0x42c05d844705fe 0x125c1a48adf07c2 0x1b0c35186950976) (w 0xd621e83190de6 0x157420681670271 0x13ec41984250a1a 0x348c1d282ff076e)))) (q (q (q (w 0x10e1a488210216 0x10cc0208027171d 0xd407a804303fa 0xf8424b86c30d2a) (w 0x25a42f98adf0976 0x34012801d0052 0x742f987da804f 0xd64b4801c8053)) (q (w 0x10f43a583010ea1 0x85c0c080388087 0x10c42d804109fa 0x1d2c2d581fd0b5a) (w 0x9c014843d0eaa 0xe63a3801d001a 0x1a407a80f3006d 0x3401380290072))) (q (q (w 0x9e287801d087a 0x1a43dd83490005 0x10f4410882b0f1a 0xedc01e87468053) (w 0x10341a484250842 0xd456f8003060a 0x42c01486c30d2a 0x9c012801d1042)) (q (w 0x5c3a54003801a 0x1d5402a80a50e9e 0x1b0c35786a30d2a 0xc3ed85f3087a) (w 0xe3a3801d004e 0x2a00bc7db0039 0x8940c182f9146e 0x12ec24b83690a1a))))) (q (q (q (q (w 0x3401a85f315be 0xc638801d1042 0x6c0574025802e 0x942858ad90026) (w 0x4e001801d1042 0x10f41eb81e90f01 0xc00b874b035a 0xe39f8013003a)) (q (w 0x1a8c00180970211 0xb0412c40138d86 0x9a40c08090802f 0x760fe852a8037) (w 0x3400e89a30e79 0x92447a401d8006 0x3fc54740258006 0x4b2012c003004a))) (q (q (w 0xc0068ac50092 0x15744c3802e804f 0x1c13481090e72 0xc1248025004e) (w 0x36e2012c01d18d2 0x1d343708585037a 0x17146348dfb023e 0x34012801d0a1e)) (q (w 0x5e00b88c4803b 0x35b402882a91769 0x21a434a88c503ba 0x11fc31586470d86) (w 0x4143a4811b0026 0x2c1348b2f0302 0x342a68249002e 0x332009c01d0006)))) (q (q (q (w 0x60401f80a9005a 0x5c00582691346 0x1b0c434800d0006 0x23a012c01d0026) (w 0x424597874909a6 0x4c0128005000e 0x2b12009c01d0006 0x60413481390012)) (q (w 0x37ec00e80030122 0x6a004c00d0026 0x4c00480071bf6 0x26036800d003a) (w 0xc004808915e1 0x6e03f87ce8027 0xc00680170025 0x14342ae82688027))) (q (q (w 0xc7c49983b50a5e 0x240018013000e 0x37ec008888c8027 0x31c40c080450236) (w 0x340058269020a 0x19cc36188690006 0x2600980090c56 0xc00480170019)) (q (w 0x46c6fd80308013 0x9a40c08743008a 0x1c082862b0ce6 0xc00680130012) (w 0x7740c08118800f 0x94408481350502 0x23145c482c1051e 0xc3158647001a)))))))) (q (q (q (q (q (q (w 0x1e0db8185000e 0x1cf2004c30700b1 0x41408e8dfb0a56 0x34001800712e6) (w 0x4e0fe8040800f 0xe00189cb000d 0x5ac535805b1b21 0x1b0c34a8dfb00ca)) (q (w 0x1b8431586470ce6 0x9bc05c4007823e 0x5e010850701d6 0x33340fe8dd109e5) (w 0x235c030844c803b 0x18840c081b5049e 0x1a44a189c709d6 0x340fe850f0006))) (q (q (w 0x1cfc006801d0e8e 0x1f6c0018017199a 0x1f6c00e40218b8a 0x1cfc00680211b06) (w 0x3200ec003002e 0x340b580218372 0x270c21340258e7e 0x6b425d8a7d0c32)) (q (w 0x4c4283810b12d2 0x742f980250006 0x5e0018017199a 0x1d0c00680190e9d) (w 0x1d1c2a6800d00d2 0x6600b87db0e7e 0x182400680090e9d 0xcdc004c6cd0d42)))) (q (q (q (w 0x344a1861f0e86 0x6400b8747147e 0xc1c32a401d8e7e 0x17cc6c187550e9e) (w 0x10f43a18747199a 0x5c00c801d1042 0x1a40094017801a 0x8bc0c0800d02da)) (q (w 0x4e00b873f0006 0x5e66680210e8d 0x6639f87db00f9 0x5e00b801d80f6) (w 0x1b1c50c85031aed 0x2d1c67280cf0752 0x1d2c09d83e306a2 0x1b6404280f11872))) (q (q (w 0x191434a86a30cb2 0x18ac35685511446 0x1a46c187510d86 0x6b43a38ccd0be6) (w 0x208421e89690e86 0x340098003002e 0x88200bc73f0032 0x55400682611392)) (q (w 0x4c00b801d0006 0x21fc6458a8c8027 0x61a00bc403012a 0x6641088f70092) (w 0x6400ec1090025 0x4ca00cc013001a 0x40400582fd1b1a 0x63c0ea861906c6))))) (q (q (q (q (w 0x141c0008acd031a 0x19b402240218006 0x104c390811b0012 0x1d2400687430e9e) (w 0x26c00989cb020a 0x1d1c012c0130212 0x2182010c0190042 0x2c3c09982f70a82)) (q (w 0x974283818f0202 0x1af2013c5070002 0xf0415b8ae90012 0x4c48d874d030a) (w 0x1d2401080270e8e 0x5ba004c0030032 0x2400cc00d1042 0x1d340c280708043))) (q (q (w 0x360c01080279026 0x365a004c00d0012 0x126c57685bb15aa 0x26541a2898905fa) (w 0x34201861701c6 0x1d2a010c8210006 0x34010875115f6 0x1d1c004874d1042)) (q (w 0x49407081048043 0x27bc4c4803f02f6 0xa62018617132a 0x20841e0898b0e95) (w 0x11cc014874d0e8e 0xc00480130042 0x7f41e081bc8043 0x6e0fe801a8053)))) (q (q (q (w 0x7f400d80290119 0x6c28780248037 0x3400485c5030a 0x1e43da401b8042) (w 0x6143a1801b0f62 0x26004800d0006 0x246c180270032 0x4f40504009801a)) (q (w 0x6658e874f05a6 0x1d1c3a784130e41 0x1ec004401b801a 0x962f980088043) (w 0xa7453089330015 0x2f4c17e85070002 0x6a000c00300d6 0xc00b874912e6))) (q (q (w 0x4c00480250002 0x20d43f28c568003 0x1d1c3aa874f0a66 0x4c40108749001a) (w 0x360c00480030002 0x1d0c00989cb004a 0x244b980068003 0x4c00680011396)) (q (w 0xac03b4001804a 0xbdc1c8812f041e 0x38409384cd05c2 0x20c24b810507fa) (w 0x5e40e1803f0076 0x319c09c812d000a 0x40aa8013001a 0x2d542ef40058006)))))) (q (q (q (q (q (w 0x4cc28f85bd0d66 0xa644ec80730356 0x8bc28481c30bea 0x2ac12085f90466) (w 0x4c4278299003a 0x14001800102aa 0xb044b98756800b 0x4c00680030482)) (q (w 0x4c4e580050002 0x1602f862a8003 0x1fa003c0890001 0x143c004c75103fa) (w 0x1714006800307a2 0x15b4033400b8002 0x312a009c00d0ea2 0x226c19884610ae6))) (q (q (w 0x26fc03384ed1316 0x1d0c006874d0e96 0x1d24287873f0262 0x5b4003800b199a) (w 0x2e00180010732 0x13b4009805d001d 0x1c666800b0e7e 0x41cc816d001a)) (q (w 0x1d3a003c50f0006 0x1d0c001800d000a 0x2741498cd8800b 0x18c3a1824f12da) (w 0x2e2446280150c8e 0xe640b680050c56 0x340fe80030002 0x5b401980070e7e)))) (q (q (q (w 0x1600180010732 0x13ec1d983131691 0x25a421e810b02fa 0x360c0d683d70e86) (w 0xe640b687db0be6 0x1e00280030002 0x1d3c09e87ff1871 0x1d0c21e800d000e)) (q (w 0x143ed85f31b06 0xc000839902da 0x15cc2a240058e7e 0x19c5c488c5137e) (w 0x341e8874d0e96 0x2400187490a1e 0x2242f985c50a1e 0xe640b68743001a))) (q (q (w 0xca003c0030002 0x1c001839902da 0xa4400f40078002 0x1144d181c50022) (w 0x18ac33486b90c8e 0x5b43a1854d023e 0x1c00680030732 0x17cc000800518aa)) (q (w 0x11c447d879a8013 0x16a424d862b0cb2 0x26c01185a1092a 0x31c41108109042e) (w 0x1424006839902da 0x1400380090006 0x30444640098002 0x17cc0088dfb0eae))))) (q (q (w 0xe640b680451346 0x47c35c86690006 0x3400080050012 0x640064009800e) (w 0x5b400380091b06 0x1d0c00180010732 0xc000839902da 0x51396)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h12 h31 h32 h55 h56 h59 h61 h71 h76 h77 h95 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2538985 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1196 32),Z2100,Z3324⟩,⟨(R u1 Z420 1),Z1381,Z2281,Z3642⟩,⟨(R (R (R Z772 u71 71) u77 77) u111 111),Z1751,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3861⟩,⟨Z1023,(R u34 Z1916 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4017⟩⟩,⟨⟨(R u65 Z128 65),Z1248,(R u34 Z2134 34),Z3464⟩,⟨Z528,Z1429,(R u62 Z2332 62),Z3719⟩,⟨Z818,Z1792,Z2630,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1059,Z1971,(R (R Z2959 u123 123) u125 125),Z4054⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),(R Z1285 u81 81),Z2179,Z3536⟩,⟨(R Z563 u76 76),Z1500,Z2368,Z3763⟩,⟨Z937,(R u98 Z1837 98),Z2682,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u82 Z1103 82),(R u56 Z2019 56),(R (R Z3016 u114 114) u126 126),Z4122⟩⟩,⟨⟨Z316,(R u82 Z1329 82),Z2224,Z3591⟩,⟨Z713,(R (R Z1552 u96 96) u126 126),(R u63 Z2402 63),Z3826⟩,⟨Z970,Z1882,(R (R Z2748 u119 119) u125 125),Z3952⟩,⟨(R (R Z1154 u31 31) u55 55),Z2064,(R u62 Z3194 62),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 (R u32 Z1202 32) 56),Z2109,Z3333⟩,⟨(R u65 Z434 65),(R Z1391 u123 123),(R Z2299 u61 61),Z3661⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),Z1764,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3873⟩,⟨Z1037,(R u98 Z1932 98),Z2912,Z4029⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R Z1260 u17 17),(R u98 Z2151 98),Z3489⟩,⟨Z532,Z1455,(R u62 Z2339 62),Z3733⟩,⟨(R u18 Z890 18),Z1799,(R Z2643 u119 119),Z3901⟩,⟨Z1069,(R Z1984 u55 55),Z2965,Z4060⟩⟩,⟨⟨Z281,(R u18 Z1290 18),(R Z2195 u59 59),Z3553⟩,⟨Z630,(R u62 (R u32 Z1504 32) 62),(R Z2379 u126 126),Z3774⟩,⟨Z949,Z1852,(R (R Z2696 u114 114) u120 120),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u82 Z1113 82),(R u56 Z2028 56),Z3086,Z4130⟩⟩,⟨⟨Z320,Z1337,Z2231,Z3614⟩,⟨(R Z720 u77 77),(R u32 Z1623 32),(R Z2458 u64 64),Z3830⟩,⟨(R u18 Z985 18),Z1892,(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨(R (R Z1178 u71 71) u119 119),Z2076,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R Z1178 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1232 u96 96) u120 120),(R Z2116 u97 97),Z3341⟩,⟨(R u65 Z447 65),(R u32 Z1395 32),(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨Z786,Z1777,Z2598,Z3879⟩,⟨(R Z1044 u17 17),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z4038⟩⟩,⟨⟨(R u1 Z206 1),Z1267,(R u98 Z2158 98),Z3496⟩,⟨Z555,(R (R Z1473 u31 31) u61 61),Z2344,Z3741⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2647,Z3908⟩,⟨Z1076,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u62 Z2971 62),Z4105⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1302 18),Z2205,Z3572⟩,⟨Z634,(R u62 (R u32 Z1513 32) 62),(R u63 Z2388 63),Z3794⟩,⟨Z953,Z1866,Z2719,(R (R Z3935 u12 12) u76 76)⟩,⟨(R u82 Z1120 82),Z2041,(R (R Z3093 u59 59) u64 64),Z4138⟩⟩,⟨⟨Z399,Z1349,Z2250,Z3618⟩,⟨Z725,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u128 Z2475 128),Z3835⟩,⟨(R u82 Z1000 82),(R Z1899 u97 97),(R u62 Z2762 62),Z3969⟩,⟨Z1182,(R Z2086 u33 33),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1236,(R u34 Z2125 34),Z3456⟩,⟨(R (R Z511 u66 66) u76 76),(R u32 Z1407 32),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3697⟩,⟨(R u32 Z797 32),Z1781,(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨Z1052,Z1958,Z2946,Z4044⟩⟩,⟨⟨(R u1 Z213 1),Z1274,Z2166,Z3517⟩,⟨(R Z559 u76 76),(R (R (R Z1496 u77 77) u95 95) u125 125),Z2357,Z3758⟩,⟨Z924,(R u98 Z1827 98),(R u56 Z2664 56),Z3915⟩,⟨(R u18 Z1087 18),Z2013,(R Z2989 u50 50),Z4112⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z671,Z1534,(R u63 Z2396 63),Z3803⟩,⟨Z963,(R Z1875 u33 33),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨Z1135,Z2052,(R u128 Z3110 128),Z4156⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1366 u31 31) u59 59),Z2257,Z3633⟩,⟨(R Z747 u31 31),(R u98 Z1736 98),(R u128 Z2481 128),Z3854⟩,⟨(R u82 Z1010 82),(R Z1904 u97 97),(R (R (R Z2805 u114 114) u120 120) u126 126),Z3975⟩,⟨(R u56 Z1189 56),Z2093,Z3318,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 (R u32 Z1197 32) 56),Z2102,Z3325⟩,⟨(R u1 Z421 1),(R Z1388 u95 95),Z2285,Z3644⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1752,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3864⟩,⟨Z1025,(R u34 Z1917 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4022⟩⟩,⟨⟨(R u65 Z129 65),Z1251,(R u34 Z2137 34),Z3465⟩,⟨Z529,(R (R Z1446 u76 76) u96 96),Z2333,Z3722⟩,⟨(R (R Z826 u76 76) u96 96),(R Z1794 u97 97),Z2636,Z3896⟩,⟨Z1063,(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),Z4055⟩⟩,⟨⟨Z275,(R Z1286 u81 81),Z2185,Z3540⟩,⟨Z621,(R u32 Z1501 32),Z2370,Z3764⟩,⟨(R Z940 u17 17),(R u98 Z1838 98),Z2693,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u82 Z1107 82),Z2020,(R (R Z3017 u114 114) u126 126),Z4124⟩⟩,⟨⟨Z317,(R u82 Z1331 82),Z2226,Z3595⟩,⟨Z717,(R u32 Z1617 32),Z2435,Z3827⟩,⟨(R u18 Z971 18),Z1886,(R Z2749 u119 119),Z3955⟩,⟨(R (R Z1155 u31 31) u55 55),Z2065,(R u62 Z3195 62),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1211,(R Z2112 u97 97),Z3335⟩,⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3663⟩,⟨Z777,Z1765,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3874⟩,⟨Z1038,(R u98 Z1936 98),Z2921,Z4031⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1262,(R u98 Z2152 98),Z3491⟩,⟨Z550,(R (R Z1469 u31 31) u61 61),(R u62 Z2341 62),Z3735⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),(R Z2644 u123 123),Z3902⟩,⟨(R Z1070 u81 81),Z1985,(R u62 Z2966 62),Z4063⟩⟩,⟨⟨Z282,(R u18 Z1293 18),(R Z2196 u59 59),Z3559⟩,⟨Z631,(R u62 Z1507 62),(R Z2380 u126 126),Z3784⟩,⟨Z950,Z1854,(R (R Z2699 u114 114) u120 120),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u82 Z1114 82),(R u56 Z2031 56),Z3087,Z4131⟩⟩,⟨⟨Z323,Z1341,Z2235,Z3615⟩,⟨(R Z721 u77 77),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2459 u64 64),Z3831⟩,⟨(R u82 Z997 82),Z1893,Z2753,Z3963⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2077,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1233 u96 96) u120 120),Z2117,Z3385⟩,⟨(R u65 Z452 65),(R u32 Z1399 32),(R (R Z2324 u77 77) u111 111),Z3684⟩,⟨(R u32 Z787 32),Z1778,Z2610,Z3880⟩,⟨(R Z1046 u17 17),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z4039⟩⟩,⟨⟨(R u1 Z207 1),Z1268,(R u98 Z2160 98),Z3498⟩,⟨Z556,Z1478,(R u62 Z2345 62),Z3745⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1811 34),(R u56 Z2652 56),Z3909⟩,⟨(R u18 Z1077 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u62 Z2972 62),Z4108⟩⟩,⟨⟨Z302,(R u18 Z1303 18),Z2211,Z3575⟩,⟨Z637,(R u62 (R u32 Z1515 32) 62),(R u63 Z2390 63),Z3799⟩,⟨Z960,Z1867,(R (R Z2721 u55 55) u61 61),(R (R Z3937 u12 12) u76 76)⟩,⟨Z1129,Z2042,(R (R Z3094 u59 59) u64 64),Z4139⟩⟩,⟨⟨(R Z400 u71 71),Z1355,Z2252,Z3619⟩,⟨Z726,(R (R u32 Z1632 32) u64 64),(R u128 Z2477 128),Z3837⟩,⟨(R u82 Z1007 82),(R Z1900 u97 97),(R u62 (R u56 Z2767 56) 62),Z3970⟩,⟨(R u32 Z1184 32),(R Z2088 u33 33),(R u128 (R u127 Z3296 127) 128),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1239,(R u34 Z2128 34),Z3460⟩,⟨Z512,(R u32 Z1412 32),Z2329,Z3703⟩,⟨Z805,Z1789,(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨Z1053,Z1959,Z2947,Z4045⟩⟩,⟨⟨(R u65 Z226 65),Z1277,Z2170,Z3521⟩,⟨(R Z560 u76 76),(R (R (R Z1497 u77 77) u95 95) u125 125),Z2359,Z3759⟩,⟨Z934,(R u98 Z1828 98),(R u56 Z2665 56),Z3916⟩,⟨(R u18 Z1088 18),(R u56 Z2014 56),Z2994,Z4114⟩⟩,⟨⟨Z310,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨Z694,(R (R Z1548 u96 96) u126 126),(R u63 Z2398 63),Z3806⟩,⟨(R Z964 u81 81),(R Z1877 u33 33),Z2736,Z3945⟩,⟨Z1141,Z2055,(R u128 Z3114 128),Z4159⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1367 u31 31) u59 59),(R Z2273 u76 76),Z3635⟩,⟨(R Z748 u31 31),(R u98 Z1739 98),(R Z2483 u111 111),Z3858⟩,⟨(R u82 Z1011 82),Z1905,(R u56 Z2872 56),Z3976⟩,⟨(R u32 Z1190 32),Z2094,Z3319,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),Z2103,Z3327⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2294,Z3649⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),Z1754,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3866⟩,⟨Z1027,(R u34 Z1918 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4023⟩⟩,⟨⟨(R u65 Z130 65),(R Z1256 u17 17),(R u98 Z2145 98),Z3467⟩,⟨Z530,Z1447,(R u62 Z2335 62),Z3724⟩,⟨(R (R Z828 u76 76) u96 96),(R Z1795 u97 97),(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z1064,(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125),Z4056⟩⟩,⟨⟨Z276,(R Z1287 u81 81),(R Z2191 u59 59),Z3542⟩,⟨Z622,(R u32 Z1502 32),(R Z2376 u126 126),Z3765⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),(R (R Z2694 u114 114) u120 120),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u82 Z1108 82),(R u56 Z2021 56),Z3071,Z4127⟩⟩,⟨⟨Z318,(R u82 Z1332 82),Z2228,Z3596⟩,⟨(R Z718 u77 77),(R u32 Z1618 32),Z2446,Z3828⟩,⟨(R u18 Z972 18),Z1887,(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨Z1156,Z2067,(R u62 Z3196 62),Z1156⟩⟩⟩,⟨⟨⟨Z88,Z1214,(R Z2114 u97 97),Z3337⟩,⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3665⟩,⟨(R u32 Z780 32),(R Z1768 u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3875⟩,⟨Z1039,(R u98 Z1937 98),Z2922,Z4032⟩⟩,⟨⟨Z194,Z1264,(R u98 Z2154 98),Z3493⟩,⟨Z551,(R (R Z1470 u31 31) u61 61),Z2342,Z3738⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),Z3906⟩,⟨(R Z1072 u81 81),(R (R Z2005 u111 111) u119 119),Z2968,Z4103⟩⟩,⟨⟨Z288,(R u18 Z1297 18),Z2198,Z3560⟩,⟨Z632,(R u62 Z1509 62),(R Z2381 u126 126),Z3787⟩,⟨Z951,Z1855,Z2700,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u82 Z1115 82),Z2033,Z3091,Z4135⟩⟩,⟨⟨Z353,Z1343,Z2240,Z3616⟩,⟨(R Z722 u77 77),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2460 u64 64),Z3832⟩,⟨(R u82 Z998 82),Z1894,(R u62 (R u56 Z2755 56) 62),Z3964⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2080,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1234 u96 96) u120 120),(R u34 Z2119 34),Z3445⟩,⟨(R Z455 u77 77),(R u32 Z1401 32),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3686⟩,⟨(R u32 Z791 32),Z1779,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨(R Z1048 u17 17),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z4040⟩⟩,⟨⟨(R u1 Z211 1),Z1271,(R u98 Z2161 98),Z3500⟩,⟨Z557,(R (R Z1494 u77 77) u95 95),Z2351,Z3749⟩,⟨Z917,(R u34 Z1813 34),(R u56 Z2653 56),Z3912⟩,⟨(R u18 Z1081 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u62 Z2977 62),Z4109⟩⟩,⟨⟨Z305,(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨Z638,(R u62 (R u32 Z1516 32) 62),(R u63 Z2392 63),Z3800⟩,⟨Z961,Z1868,(R (R Z2722 u55 55) u61 61),(R (R Z3938 u12 12) u76 76)⟩,⟨Z1130,Z2044,(R (R Z3096 u59 59) u64 64),Z4153⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1363 u31 31) u59 59),Z2254,Z3620⟩,⟨Z729,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u128 Z2478 128),Z3848⟩,⟨(R u82 Z1008 82),(R Z1901 u97 97),(R u62 (R u56 Z2768 56) 62),Z3971⟩,⟨(R u56 Z1186 56),(R Z2089 u33 33),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,(R u34 Z2131 34),Z3462⟩,⟨Z524,(R Z1418 u12 12),Z2330,Z3706⟩,⟨Z807,Z1790,Z2623,Z3885⟩,⟨Z1057,Z1962,Z2948,Z4048⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2172,Z3524⟩,⟨(R Z561 u76 76),(R (R Z1498 u77 77) u125 125),Z2362,Z3760⟩,⟨Z935,(R u98 Z1829 98),(R Z2671 u50 50),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u18 Z1089 18),Z2016,Z2995,Z4115⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3587⟩,⟨Z695,(R (R Z1549 u96 96) u126 126),(R u63 Z2399 63),Z3808⟩,⟨(R Z966 u81 81),Z1880,Z2745,Z3949⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2058 u120 120),(R u128 Z3115 128),Z4160⟩⟩,⟨⟨Z406,Z1370,(R Z2275 u76 76),Z3639⟩,⟨(R Z749 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3859⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R u56 Z2875 56),Z3978⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2096,Z3321,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 (R u32 Z1200 32) 56),Z2106,Z3328⟩,⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3651⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1763,Z2525,Z3868⟩,⟨Z1032,(R u34 Z1922 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4028⟩⟩,⟨⟨(R Z139 u71 71),(R Z1259 u17 17),(R u98 Z2148 98),Z3488⟩,⟨Z531,Z1453,(R u62 Z2337 62),Z3726⟩,⟨(R (R Z829 u76 76) u96 96),(R Z1796 u97 97),(R (R Z2642 u119 119) u123 123),Z3900⟩,⟨Z1065,(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),Z4059⟩⟩,⟨⟨Z277,Z1288,(R Z2193 u59 59),Z3543⟩,⟨Z628,(R u32 Z1503 32),(R Z2378 u126 126),Z3773⟩,⟨Z948,(R u98 Z1841 98),(R (R Z2695 u114 114) u120 120),(R (R Z3928 u12 12) u76 76)⟩,⟨(R u82 Z1109 82),(R u56 Z2025 56),Z3085,Z4128⟩⟩,⟨⟨Z319,(R u82 Z1334 82),Z2229,Z3613⟩,⟨(R Z719 u77 77),(R u32 Z1620 32),(R Z2456 u64 64),Z3829⟩,⟨(R u18 Z981 18),Z1888,(R Z2751 u125 125),Z3958⟩,⟨(R (R Z1177 u95 95) u119 119),Z2070,(R u62 Z3197 62),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1230 u96 96) u120 120),(R Z2115 u97 97),Z3339⟩,⟨(R u65 Z446 65),Z1394,Z2307,Z3670⟩,⟨(R u32 Z785 32),(R Z1769 u33 33),Z2594,Z3877⟩,⟨Z1043,(R u98 Z1938 98),Z2932,Z4034⟩⟩,⟨⟨(R u1 Z205 1),Z1265,(R u98 Z2157 98),Z3495⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R u62 Z2343 62),Z3739⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3907⟩,⟨(R Z1074 u81 81),(R (R Z2006 u71 71) u111 111),Z2969,Z4104⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1299 18),Z2200,Z3561⟩,⟨Z633,(R u62 Z1510 62),(R u63 Z2385 63),Z3789⟩,⟨Z952,Z1860,Z2710,(R (R Z3934 u12 12) u76 76)⟩,⟨(R u82 Z1119 82),Z2039,(R (R Z3092 u59 59) u64 64),Z4136⟩⟩,⟨⟨Z395,Z1344,(R Z2247 u12 12),Z3617⟩,⟨Z724,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u128 Z2473 128),Z3833⟩,⟨(R u82 Z999 82),Z1898,(R u56 Z2756 56),Z3965⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2083,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,(R u34 Z2122 34),Z3451⟩,⟨(R (R Z509 u66 66) u76 76),Z1403,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3691⟩,⟨(R u32 Z793 32),Z1780,(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z1051,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z4041⟩⟩,⟨⟨(R u1 Z212 1),Z1273,(R u98 Z2163 98),Z3505⟩,⟨Z558,(R (R Z1495 u95 95) u125 125),Z2356,Z3756⟩,⟨Z922,(R u98 Z1826 98),(R u56 Z2654 56),Z3913⟩,⟨(R u18 Z1083 18),Z2011,(R u62 Z2978 62),Z4111⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R Z2218 u111 111),Z3578⟩,⟨Z643,Z1532,(R u63 Z2394 63),Z3801⟩,⟨Z962,Z1872,(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨Z1132,Z2046,(R u128 Z3109 128),Z4155⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1364 u31 31) u59 59),Z2255,Z3632⟩,⟨Z735,(R u98 Z1735 98),(R u128 Z2480 128),Z3849⟩,⟨(R u82 Z1009 82),(R Z1903 u97 97),Z2789,Z3972⟩,⟨(R u32 Z1187 32),Z2091,Z3317,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1247,(R u34 Z2132 34),Z3463⟩,⟨Z525,Z1424,Z2331,Z3716⟩,⟨Z812,Z1791,Z2624,Z3886⟩,⟨Z1058,Z1965,Z2958,Z4053⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),Z2174,Z3525⟩,⟨(R Z562 u76 76),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2364,Z3762⟩,⟨Z936,(R u98 Z1836 98),Z2681,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u18 Z1094 18),(R u56 Z2017 56),Z3007,Z4119⟩⟩,⟨⟨Z315,(R u82 Z1325 82),Z2223,Z3589⟩,⟨Z709,(R (R Z1550 u96 96) u126 126),(R u63 Z2401 63),Z3823⟩,⟨(R Z967 u81 81),Z1881,(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2063 u120 120),(R Z3121 u123 123),Z4165⟩⟩,⟨⟨(R u1 Z417 1),Z1375,Z2276,Z3641⟩,⟨(R Z750 u31 31),Z1746,Z2499,Z3860⟩,⟨Z1021,(R u34 Z1910 34),(R u56 Z2878 56),Z3979⟩,⟨(R u56 Z1192 56),Z2097,Z3323,(R u56 Z1192 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
