import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 155655) (lf 133603213598867) (lf 9150593986187843240136) (lf 102264782405656)) (node (lf 114910844690577) (lf 35738221912093) (lf 15638257865) (lf 128656685744206)) (node (lf 85772310036618) (lf 5973286921) (lf 8121147507) (lf 85772310036618)) (node (lf 3825541129) (lf 15101206673) (lf 3350935) (lf 3825541129))) (node (node (lf 7305658333200028598407) (lf 4353710855362368126998) (lf 139103053652125) (lf 1277980)) (node (lf 14161240211) (lf 4362592303) (lf 68726792233005) (lf 2064508)) (node (lf 8117414155484147122316) (lf 128656552321162) (lf 136905641238745) (lf 8117414155484147122316)) (node (lf 4094009387) (lf 16443416787) (lf 3277117) (lf 4094009387))) (node (node (lf 11476885643) (lf 66524816023577) (lf 15101304993) (lf 113261912113206)) (node (lf 5838921751) (lf 106115288670369) (lf 15906513073) (lf 5838921751)) (node (lf 88521223381137) (lf 15906480269) (lf 4722929499901061333052) (lf 88521223381137)) (node (lf 96768768688294) (lf 119311441649815) (lf 3309923) (lf 96768768688294))) (node (node (lf 96216999387275) (lf 2287666513556575436826) (lf 61029808136231) (lf 133053390143546)) (node (lf 119307817394327) (lf 12027736546106405347334) (lf 134156727763122) (lf 119307817394327)) (node (lf 56628540203047) (lf 53331750395921) (lf 1007679) (lf 56628540203047)) (node (lf 105564995960976) (lf 66526963769369) (lf 83572547584016) (lf 105564995960976)))) (node (node (node (lf 1204363) (lf 2007219) (lf 68725987057749) (lf 1245208)) (node (lf 7674638256168252850312) (lf 12953559227) (lf 1925227) (lf 1753174)) (node (lf 1286173) (lf 14564335817) (lf 7986896999) (lf 1286173)) (node (lf 58827026571307) (lf 1522279351851835410) (lf 3293453) (lf 58827026571307))) (node (node (lf 110511187435657) (lf 828762948696850582) (lf 1135030266232406172) (lf 133051376877596)) (node (lf 10268876947) (lf 4228309039) (lf 15906726093) (lf 138553498501216)) (node (lf 2214830097) (lf 6241787981) (lf 136904768684216) (lf 2214830097)) (node (lf 7315267629) (lf 16443482325) (lf 3227973) (lf 7315267629))) (node (node (lf 9887797121270329483274) (lf 12416639129) (lf 1013430876934635680) (lf 126456051843126)) (node (lf 118207768879239) (lf 106115221553312) (lf 15839396016) (lf 118207768879239)) (node (lf 123708011454621) (lf 495439944778072078) (lf 139104664527069) (lf 123708011454621)) (node (lf 1450033) (lf 14430036119) (lf 3342697) (lf 1450033))) (node (node (lf 113811198713999) (lf 4501284809600976371738) (lf 128108608643271) (lf 117660629778496)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 1675405039932162132) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 114912858316945) (lf 576527830432464958) (lf 127005875364007)) (node (lf 63225610002451) (lf 136904298930391) (lf 102264245534736) (lf 63225610002451)))) (node (node (node (lf 9597689991) (lf 1548437) (lf 68725987057693) (lf 133051108442136)) (node (lf 3025491222364862709779) (lf 16980091067) (lf 130307900334251) (lf 133055269191766)) (node (lf 121506840682651) (lf 14564270217) (lf 7986798647) (lf 121506840682651)) (node (lf 102816082649227) (lf 117661972979858) (lf 3260709) (lf 102816082649227))) (node (node (lf 1138699) (lf 100617260679318) (lf 15034138830) (lf 102266258800686)) (node (lf 14295474325) (lf 35738222010417) (lf 7449960551) (lf 138553901154406)) (node (lf 4362346521) (lf 14832738507) (lf 8255332459) (lf 4362346521)) (node (lf 61026184060967) (lf 531473140380483654) (lf 3162439) (lf 61026184060967))) (node (node (lf 112159850864778) (lf 136901614297241) (lf 194621209395299) (lf 138550679928886)) (node (lf 963853893275631750) (lf 1745097) (lf 67627817787443) (lf 963853893275631750)) (node (lf 123708011454609) (lf 14027448463) (lf 139104597278908) (lf 123708011454609)) (node (lf 26941189333009) (lf 66526426882133) (lf 3178869) (lf 26941189333009))) (node (node (lf 927837190414786698) (lf 103366643761306) (lf 127558852821190) (lf 128655746220096)) (node (lf 7969822190145161576584) (lf 1035941177416278150) (lf 16712114419) (lf 7969822190145161576584)) (node (lf 126456052433063) (lf 123709085573265) (lf 8658034785) (lf 126456052433063)) (node (lf 12282388627) (lf 136903762043033) (lf 123154966773776) (lf 12282388627)))) (node (node (node (lf 13355835527) (lf 1499191) (lf 139103322218701) (lf 102265050841116)) (node (lf 10403111059) (lf 139101174472861) (lf 129758144512170) (lf 1884262)) (node (lf 6936696433977169445004) (lf 129206375243915) (lf 4722911483303528562776) (lf 6936696433977169445004)) (node (lf 102266259726474) (lf 6241853525) (lf 3162419) (lf 102266259726474))) (node (node (lf 13624254603) (lf 66524816023607) (lf 576514084792041504) (lf 136351119769646)) (node (lf 47832447000599) (lf 4722659250934043246624) (lf 7449927727) (lf 136355683172466)) (node (lf 6510092321) (lf 15906513101) (lf 68727732084797) (lf 6510092321)) (node (lf 4058562945234340462606) (lf 14564384979) (lf 3277139) (lf 4058562945234340462606))) (node (node (lf 3154255887) (lf 136902151184537) (lf 16242262243) (lf 1523770)) (node (lf 1253401) (lf 47834058006599) (lf 134706483716307) (lf 1253401)) (node (lf 19596148776) (lf 1712209) (lf 1056879) (lf 19596148776)) (node (lf 106114751783057) (lf 66526426882121) (lf 3252619) (lf 106114751783057))) (node (node (lf 2951695242168969052168) (lf 68723839311931) (lf 1908841) (lf 117661569302606)) (node (lf 3959644179) (lf 7047028807) (lf 16980582645) (lf 3959644179)) (node (lf 3825541159) (lf 14027432081) (lf 3162371) (lf 3825541159)) (node (lf 16308920467) (lf 136904298930377) (lf 136349106503696) (lf 16308920467))))) (node (node (node (node (lf 141838208024582) (lf 1515699) (lf 8265118743802991411352) (lf 105563317338136)) (node (lf 7674566190327676371080) (lf 68723839311917) (lf 136904835915977) (lf 133054732320846)) (node (lf 102265051635858) (lf 14027399367) (lf 8121147495) (lf 102265051635858)) (node (lf 7046897705) (lf 8265082710607389065360) (lf 3227913) (lf 7046897705))) (node (node (lf 13745036271623) (lf 4353710855362368028694) (lf 1135030266232471756) (lf 123155772080156)) (node (lf 14161436819) (lf 532543) (lf 1639370194860736556) (lf 126458870415456)) (node (lf 8117414157133615890572) (lf 1679437) (lf 136905574121688) (lf 8117414157133615890572)) (node (lf 3020251149) (lf 14295916693) (lf 3350935) (lf 3020251149))) (node (node (lf 13624369291) (lf 11511308765289750265880) (lf 15101272273) (lf 117659958689846)) (node (lf 100615582834835) (lf 106115490054320) (lf 15638077617) (lf 100615582834835)) (node (lf 106113677893785) (lf 8707854109071898132620) (lf 4722929499901061201980) (lf 106113677893785)) (node (lf 96768768688270) (lf 14430134471) (lf 3342691) (lf 96768768688270))) (node (node (lf 113809185431691) (lf 4501284810151336230954) (lf 4353927054535982596166) (lf 136351925076026)) (node (lf 119307280507017) (lf 127007486189767) (lf 133605831098546) (lf 119307280507017)) (node (lf 56628540137479) (lf 53331750363153) (lf 974959) (lf 56628540137479)) (node (lf 1466419) (lf 136903762043093) (lf 85771570872336) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 1548473) (lf 53332555767837) (lf 123155503644696)) (node (lf 7674638256168252833928) (lf 106115557187741) (lf 4501501009324950700074) (lf 123159664394326)) (node (lf 3394471143134332141580) (lf 15638077641) (lf 7986896983) (lf 3394471143134332141580)) (node (lf 32438747488267) (lf 133605092925651) (lf 3326229) (lf 32438747488267))) (node (node (lf 109960827576454) (lf 101167352135846) (lf 1843415) (lf 136349911810076)) (node (lf 14295408787) (lf 516151) (lf 139104127639757) (lf 128658296356966)) (node (lf 4362346525) (lf 7315529805) (lf 8389615731) (lf 4362346525)) (node (lf 4094009357) (lf 16443416725) (lf 3260741) (lf 4094009357))) (node (node (lf 9887797121271134789642) (lf 16711622839) (lf 1859683) (lf 128655075131446)) (node (lf 118209782161559) (lf 696393) (lf 15570960560) (lf 118209782161559)) (node (lf 106113677861009) (lf 495439944778039310) (lf 139104127525053) (lf 106113677861009)) (node (lf 35737416622125) (lf 972895731106496662) (lf 3309933) (lf 35737416622125))) (node (node (lf 113811198697611) (lf 102816351084699) (lf 128108608643239) (lf 1572928)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 1675407238955417684) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 14027448521) (lf 8658067577) (lf 127005338427527)) (node (lf 1378164161762451474) (lf 123709622509721) (lf 105562780467216) (lf 1378164161762451474)))) (node (node (node (lf 11208302727) (lf 2007229) (lf 12839492372788570325020) (lf 136349643374616)) (node (lf 10134659219) (lf 139100906021021) (lf 130307900137643) (lf 136353804124246)) (node (lf 86322065875085) (lf 15638012041) (lf 7986667575) (lf 86322065875085)) (node (lf 129205167055019) (lf 133055135768722) (lf 3309861) (lf 129205167055019))) (node (node (lf 9597722763) (lf 1515577) (lf 1843297) (lf 105564793733166)) (node (lf 1237015) (lf 4722659250934311747632) (lf 7449960527) (lf 133056611369066)) (node (lf 6509830169) (lf 15906480331) (lf 8255332411) (lf 6509830169)) (node (lf 4058562945784431853606) (lf 531473140380483606) (lf 3211591) (lf 4058562945784431853606))) (node (node (lf 112160656171146) (lf 12953526425) (lf 133606435250403) (lf 105565599039546)) (node (lf 963870386017198226) (lf 1745101) (lf 64329148424243) (lf 963870386017198226)) (node (lf 1008894837687255184) (lf 13893197967) (lf 139104060407996) (lf 1008894837687255184)) (node (lf 35737416622097) (lf 53332287348809) (lf 3277173) (lf 35737416622097))) (node (node (lf 927837190414786694) (lf 102816283967642) (lf 127558852821158) (lf 133053792796736)) (node (lf 7969822190145161560200) (lf 1035945575462789254) (lf 139104664576213) (lf 7969822190145161560200)) (node (lf 126455515504774) (lf 14027448465) (lf 8658034753) (lf 126455515504774)) (node (lf 16308953267) (lf 136904298930389) (lf 126453501706256) (lf 16308953267)))) (node (node (node (lf 11208417415) (lf 31339772796967) (lf 123709890863261) (lf 105563585773596)) (node (lf 12013723795) (lf 16980091037) (lf 129758144315562) (lf 1917034)) (node (lf 8117288054694580748428) (lf 129206509461643) (lf 4722911483303528562744) (lf 8117288054694580748428)) (node (lf 128655344124075) (lf 7852466261) (lf 3277107) (lf 128655344124075))) (node (node (lf 10403045515) (lf 31339772715033) (lf 576514084523606048) (lf 138550143057966)) (node (lf 3691175955) (lf 106115557171377) (lf 7449731119) (lf 138554706460786)) (node (lf 35736342732817) (lf 14027432077) (lf 68727731888189) (lf 35736342732817)) (node (lf 97318524510375) (lf 119311441748119) (lf 3244381) (lf 97318524510375))) (node (node (lf 5301739535) (lf 1116998273120780440) (lf 1892455) (lf 123157785346106)) (node (lf 3246771085906328846344) (lf 56630687899719) (lf 133605898215603) (lf 3246771085906328846344)) (node (lf 1368103) (lf 53331750412365) (lf 1056831) (lf 1368103)) (node (lf 12953460911) (lf 66526426882073) (lf 3187075) (lf 12953460911))) (node (node (lf 88520417992841) (lf 33539064438813) (lf 1621353597059530792) (lf 1687630)) (node (lf 3959644171) (lf 4899528713) (lf 16712114389) (lf 3959644171)) (node (lf 2751782921) (lf 15101206729) (lf 3187075) (lf 2751782921)) (node (lf 102816619585683) (lf 123709622395033) (lf 138548129792016) (lf 102816619585683))))) (node (node (node (node (lf 1138823) (lf 1548467) (lf 9150593986187708924056) (lf 113259898847256)) (node (lf 7674638247921714299016) (lf 68723839311901) (lf 16712016073) (lf 136353267253326)) (node (lf 102265051635850) (lf 14564270279) (lf 8121147479) (lf 102265051635850)) (node (lf 1400875) (lf 1728595) (lf 3293449) (lf 1400875))) (node (node (lf 9740205152083657170950) (lf 4353710854812276670486) (lf 1008927826794610844) (lf 126454307012636)) (node (lf 15944596496403) (lf 4228341807) (lf 1639378441399271468) (lf 128657893703776)) (node (lf 1318945) (lf 6241755211) (lf 136905574121656) (lf 1318945)) (node (lf 7315234859) (lf 14832836821) (lf 3178821) (lf 7315234859))) (node (node (lf 13624500363) (lf 11511308769138242289688) (lf 15101272225) (lf 1490998)) (node (lf 118207768879251) (lf 106115490054304) (lf 15839592656) (lf 118207768879251)) (node (lf 123705863938201) (lf 1695823) (lf 4722929499900524331068) (lf 123705863938201)) (node (lf 96768768655502) (lf 14430134423) (lf 3211625) (lf 96768768655502))) (node (node (lf 96216999387271) (lf 4501284810151336230938) (lf 4353927054535982596134) (lf 138550948364346)) (node (lf 119307280490633) (lf 113812943986823) (lf 2007157) (lf 119307280490633)) (node (lf 10847144907794660253702) (lf 12396576851988690042896) (lf 974911) (lf 10847144907794660253702)) (node (lf 32439284424723) (lf 119311441764505) (lf 95667175669776) (lf 32439284424723)))) (node (node (node (lf 2617319431) (lf 1515669) (lf 68725987057741) (lf 126454038577176)) (node (lf 3422773267) (lf 139101174472891) (lf 4501501008774590709802) (lf 126458199326806)) (node (lf 88521223397525) (lf 14027399305) (lf 7986896951) (lf 88521223397525)) (node (lf 58827831894059) (lf 133604958691475) (lf 3178789) (lf 58827831894059))) (node (node (lf 109961364447366) (lf 101167352135830) (lf 1843407) (lf 138548935098396)) (node (lf 10537345173) (lf 516143) (lf 16980484301) (lf 133056342933606)) (node (lf 6509830173) (lf 6241755149) (lf 8389615723) (lf 6509830173)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3293509) (lf 1433647))) (node (node (lf 86321394720907) (lf 106115288719513) (lf 63229100089443) (lf 133053121708086)) (node (lf 118209782145171) (lf 178126521466952) (lf 129757943038128) (lf 118209782145171)) (node (lf 123705863905425) (lf 14027448523) (lf 139104597410012) (lf 123705863905425)) (node (lf 26941189365777) (lf 1777753) (lf 3342701) (lf 26941189365777))) (node (node (lf 113811198697607) (lf 103366643826858) (lf 128108608413863) (lf 123158187999296)) (node (lf 7969822190145161576596) (lf 1035945575865450695) (lf 139104933028083) (lf 7969822190145161576596)) (node (lf 127005875298439) (lf 114912858284177) (lf 8658067553) (lf 127005875298439)) (node (lf 1378164162030886930) (lf 136903762043081) (lf 113259361976336) (lf 1378164162030886930)))) (node (node (node (lf 10134610055) (lf 2007189) (lf 139103322218709) (lf 138548666662936)) (node (lf 10403094675) (lf 12953559197) (lf 129207851638955) (lf 138552827412566)) (node (lf 103914654638221) (lf 58829174317131) (lf 2039929) (lf 103914654638221)) (node (lf 129204361715851) (lf 133055269986450) (lf 3326245) (lf 129204361715851))) (node (node (lf 10403029131) (lf 35737953558569) (lf 436899747296051232) (lf 1425454)) (node (lf 3691192343) (lf 4722659250934311747616) (lf 7449960495) (lf 136355146301546)) (node (lf 4362346513) (lf 13758980237) (lf 8255266875) (lf 4362346513)) (node (lf 4058562945784431853582) (lf 531473140380385302) (lf 3293511) (lf 4058562945784431853582))) (node (node (lf 112160656195725) (lf 16711688377) (lf 15705358563) (lf 113262180548666)) (node (lf 963870386017198214) (lf 14228750536) (lf 4501537042520553046098) (lf 963870386017198214)) (node (lf 1008911880453062800) (lf 13893165199) (lf 1056891) (lf 1008911880453062800)) (node (lf 35737416605713) (lf 66526963769431) (lf 3309941) (lf 35737416605713))) (node (node (lf 1187857) (lf 1548349) (lf 127558852591782) (lf 136352327729216)) (node (lf 1946378259) (lf 5436416071) (lf 16980549875) (lf 1946378259)) (node (lf 126456052375686) (lf 15101206733) (lf 8657838145) (lf 126456052375686)) (node (lf 12550824083) (lf 123709622493337) (lf 128652524994576) (lf 12550824083)))) (node (node (node (lf 13355901063) (lf 65424767508519) (lf 139103322218653) (lf 113260167282716)) (node (lf 14161207443) (lf 4362592315) (lf 129207784521898) (lf 1982578)) (node (lf 8117414157133615939732) (lf 128656686547147) (lf 4722911483303528431672) (lf 8117414157133615939732)) (node (lf 128654538793098) (lf 14564368595) (lf 3211577) (lf 128654538793098))) (node (node (lf 11476787339) (lf 66524279136281) (lf 15101305049) (lf 102266795671606)) (node (lf 3691175943) (lf 106115557171361) (lf 15906709713) (lf 138555109113976)) (node (lf 53330676293661) (lf 15906611405) (lf 68727329235005) (lf 53330676293661)) (node (lf 97318524510351) (lf 14564384967) (lf 3318163) (lf 97318524510351))) (node (node (lf 43433863553039) (lf 1531963) (lf 61029942616135) (lf 126456320278586)) (node (lf 88520954929301) (lf 56630687948871) (lf 134156727894226) (lf 88520954929301)) (node (lf 30239724216359) (lf 53331750412361) (lf 1007735) (lf 30239724216359)) (node (lf 11879702673) (lf 66526963769429) (lf 3219847) (lf 11879702673))) (node (node (lf 97317584773257) (lf 68723570860077) (lf 1621361843598065704) (lf 123159127523406)) (node (lf 102814874558611) (lf 7047094345) (lf 16980549845) (lf 102814874558611)) (node (lf 3825606697) (lf 123709085524113) (lf 3285391) (lf 3825606697)) (node (lf 133603213631667) (lf 136904298930329) (lf 85772107743256) (lf 133603213631667))))) (node (node (node (node (lf 1204359) (lf 1466517) (lf 1810525) (lf 117657945423896)) (node (lf 7674638256168252850316) (lf 11658900734477227884572) (lf 136355080093896) (lf 138552290541646)) (node (lf 102264984453258) (lf 15638012103) (lf 8121147447) (lf 102264984453258)) (node (lf 32438747504683) (lf 63227757748243) (lf 3244301) (lf 32438747504683))) (node (node (lf 84122371432583) (lf 100617327796375) (lf 1135030266232471708) (lf 128653330300956)) (node (lf 1243039678521843730) (lf 516155) (lf 16980484331) (lf 136354475212896)) (node (lf 2214830105) (lf 7315497035) (lf 136905573990584) (lf 2214830105)) (node (lf 4094042157) (lf 16443449557) (lf 3195205) (lf 4094042157))) (node (node (lf 7453250302387237781643) (lf 12953526455) (lf 15101206689) (lf 123157516910646)) (node (lf 100615582834823) (lf 106115489988768) (lf 15839592624) (lf 100615582834823)) (node (lf 106113677893777) (lf 61028331806791) (lf 4722929496601989447740) (lf 106113677893777)) (node (lf 96218677297294) (lf 118211661586583) (lf 3309929) (lf 96218677297294))) (node (node (lf 113809185431687) (lf 4501284810151336165402) (lf 4353927053985891008550) (lf 113262583201856)) (node (lf 119307817394313) (lf 127008023060679) (lf 68727597867123) (lf 119307817394313)) (node (lf 100617059360903) (lf 14027448525) (lf 909375) (lf 100617059360903)) (node (lf 63225878470707) (lf 123709622509769) (lf 100065222246416) (lf 63225878470707)))) (node (node (node (lf 4765048839) (lf 2007225) (lf 53332555702301) (lf 128653061865496)) (node (lf 5570453523) (lf 12685107357) (lf 130307900334283) (lf 128657222615126)) (node (lf 103914654638235) (lf 15638143177) (lf 7986798679) (lf 103914654638235)) (node (lf 58827026554891) (lf 133605092909203) (lf 3195173) (lf 58827026554891))) (node (node (lf 109961364504713) (lf 101167352037526) (lf 1761487) (lf 100067235512366)) (node (lf 117108525703317) (lf 1581121) (lf 138554371817676) (lf 136354877866086)) (node (lf 2214797329) (lf 14027432139) (lf 8389615675) (lf 2214797329)) (node (lf 61026184060971) (lf 1761367) (lf 3342661) (lf 61026184060971))) (node (node (lf 112710479126669) (lf 136902151184567) (lf 194621209362531) (lf 136351656640566)) (node (lf 118209782145159) (lf 1679561) (lf 1990771) (lf 118209782145159)) (node (lf 123708011454617) (lf 14027448519) (lf 139104597409980) (lf 123708011454617)) (node (lf 35737416622121) (lf 53332287348821) (lf 3285391) (lf 35737416622121))) (node (node (lf 927820697673220230) (lf 103366643826842) (lf 127008828350631) (lf 126456722931776)) (node (lf 7969822186296669536392) (lf 963883583378350214) (lf 136905641320661) (lf 7969822186296669536392)) (node (lf 100067236438150) (lf 15101206735) (lf 8658067521) (lf 100067236438150)) (node (lf 12550856883) (lf 119311441666201) (lf 1179664) (lf 12550856883)))) (node (node (node (lf 11208351879) (lf 1098981675520901268) (lf 123709890928797) (lf 100066027552796)) (node (lf 14161191059) (lf 16980123837) (lf 129758144512202) (lf 1835104)) (node (lf 121508719763613) (lf 129206509478091) (lf 66528305946681) (lf 121508719763613)) (node (lf 129205167022219) (lf 6241820755) (lf 3211559) (lf 129205167022219))) (node (node (lf 11476770955) (lf 35737953558553) (lf 576514084792107040) (lf 123156980039726)) (node (lf 5838675991) (lf 4722659250934311682080) (lf 7449927759) (lf 138554169589866)) (node (lf 6509830161) (lf 14832771277) (lf 2072701) (lf 6509830161)) (node (lf 4058562945784431820814) (lf 531472590289027094) (lf 3244369) (lf 4058562945784431820814))) (node (node (lf 1171471) (lf 16711622809) (lf 16242229475) (lf 117660227125306)) (node (lf 963870385950048390) (lf 1630279) (lf 4501537042520553046066) (lf 963870385950048390)) (node (lf 1008911880453030032) (lf 936862535504150670) (lf 1056887) (lf 1008911880453030032)) (node (lf 35737416572945) (lf 53332287348761) (lf 3342709) (lf 35737416572945))) (node (node (lf 2951695242168969052172) (lf 35738222026781) (lf 127008761233574) (lf 138551351017536)) (node (lf 3959660571) (lf 5973286983) (lf 16443662549) (lf 3959660571)) (node (lf 3288670247) (lf 123709085556881) (lf 14167680481138641207360) (lf 3288670247)) (node (lf 16308986035) (lf 136903762026649) (lf 133050571571216) (lf 16308986035)))) (node (node (node (lf 13356032135) (lf 4353710855362368127014) (lf 139103053717661) (lf 117658213859356)) (node (lf 12013756563) (lf 4362592311) (lf 1941613) (lf 2031736)) (node (lf 8117414157133615939724) (lf 113263389532298) (lf 4722911483302723125304) (lf 8117414157133615939724)) (node (lf 128655344099466) (lf 14832804051) (lf 3277113) (lf 128655344099466))) (node (node (lf 13624270987) (lf 66524816023593) (lf 15101305041) (lf 105565330604086)) (node (lf 5838659591) (lf 106115557105825) (lf 15906709681) (lf 5838659591)) (node (lf 53330676293657) (lf 14832738445) (lf 4722929499901061333084) (lf 53330676293657)) (node (lf 96218744414351) (lf 14564384919) (lf 3162467) (lf 96218744414351))) (node (node (lf 5301985295) (lf 67624059232299) (lf 57731273252903) (lf 128655343566906)) (node (lf 101715631349911) (lf 56630687883271) (lf 134156727894194) (lf 101715631349911)) (node (lf 30239724199943) (lf 53331750412305) (lf 1007727) (lf 30239724199943)) (node (lf 12953460881) (lf 66526963769417) (lf 3277185) (lf 12953460881))) (node (node (lf 114910844559497) (lf 68723570860061) (lf 16712016103) (lf 126457662455886)) (node (lf 102814874558603) (lf 7047159881) (lf 1135043461982863572) (lf 102814874558603)) (node (lf 7046832169) (lf 14027399313) (lf 3326211) (lf 7046832169)) (node (lf 133602945163411) (lf 136903761928345) (lf 100065759117336) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d235fc30905a9 0x74c15c46c180b2 0x1b1613b82b68d87 0xb52363c45308e1) (w 0xa7c31743ef87de 0x4e421d46c98542 0xa7c11c821e8d97 0x1b3e119822c8d9b)) (q (w 0xdb61b4836d05a9 0x6ca368c193038d 0x59c11746d382c2 0x7f413646d5818e) (w 0x1b6613b86208daf 0x30c11646db856a 0xa9615286328dbb 0x196236fc2ab0c7d))) (q (q (w 0x141434646e18a6a 0x143c34946e38a06 0x193a371c6e30d5e 0x190a372c5050a26) (w 0x1b9e37286930a0e 0x1ba628185070c91 0x1ba432785110d5d 0x1bae0c681b48dd3)) (q (w 0x1bb609c81350be1 0x1bbe150829d0c61 0x2a378c3d50875 0x114c34c46f38402) (w 0x1bd628085030d3a 0x16342ccc5db0b31 0x121a0f5c15903d6 0x6e237bc30708da)))) (q (q (q (w 0x9e415a46f984be 0x1bf62b681390df7 0x131a37fc4a70989 0x5a4239470188fe) (w 0x1c161f885288e07 0xada383c4ed09c1 0x121429147098546 0x1c3614e82b68e17)) (q (w 0x1c3e07e80ff0015 0x1c4632985750cb5 0x19aa389c56f0d51 0x196238ac6970aea) (w 0x105416a47178e1e 0xf941f747198832 0x1c6e0b481c087df 0x40e08280090205))) (q (q (w 0x41634a85050d79 0x35a38ec1e70449 0x5a4118471f8132 0x190c1ea864e8e43) (w 0xfc429347238c8e 0x19b411c86a68e4b 0x17742c747278c8e 0x1a9a2cec1590b3a)) (q (w 0x166a394c68b0a0a 0x15f62c881ed0afa 0x198a2d2c5a50599 0x1b9a395c6570a0a) (w 0x16521f5c3eb07fa 0x16bc2c0c1590b02 0x13b42934595859a 0x1cbe27885268e5b))))) (q (q (q (q (w 0x9b2398c28d04dd 0x18ca399c26f0082 0x64c24d47358552 0x19b414f86468e6f) (w 0x19d428086728e73 0x18fc28386748e77 0x1cfe0ed82c28e7b 0x12623a0c4ed09bd)) (q (w 0x11fc358474388a6 0x18ee0ed863a8e8b 0x1a323a3c4ed0a45 0x15ac353474988fe) (w 0x15c433a474b8ada 0x15cc353474d8cda 0x193a3a6c74d0aea 0x8aa3a7c6470ae2))) (q (q (w 0x1b8434d4751840a 0xab415386308ea7 0x1d560b484748c63 0x18b23abc169038d) (w 0x19823acc27904ee 0x71a314c62904ee 0x12ec333475b8322 0xab4319475d8c66)) (q (w 0xa8c15c46338546 0x90e2ce82428ebf 0x1d8633c84b70d19 0x1d8e35185710d5d) (w 0x1d9603581910385 0x121a3b3c2ad036d 0x1da626484c70616 0x1dae28785090d21)))) (q (q (q (w 0x1db614481ef04d9 0x1dbe06181fb0459 0x1dc6184830f0995 0x1dce31b84b50d49) (w 0x88a3bac4e70a39 0xa1415a47778172 0x1dee1ed851c8ef3 0x1a623bec1e704c9)) (q (w 0x135a3bfc64502c2 0x82c137478183ce 0x176c2bc47838406 0x1e160ac80030b1a) (w 0x13220c7c189031e 0x56c23347878392 0x1e2e188802a8f13 0xa3c6c1d3036d))) (q (q (w 0x8922bcc57b0af2 0x139c2a1457b83c6 0x1e460e482b68f1f 0xad23c9c1e30441) (w 0x1e5e137879584ea 0xae23ccc15b0445 0x8e4309479b8392 0x63431c479d846e)) (q (w 0x8f428e46398cc6 0x1e861b582d48f3f 0x1e8e02080430939 0xfe01e803f0939) (w 0x12623d2c2390571 0x9dc15a47a7894e 0x1eae1d484248f53 0x6da3d6c4a70a99)))))) (q (q (q (q (q (w 0x2d411047af82c2 0x15323d9c23d0f63 0x15423dac5530426 0x120426247b7852e) (w 0x1eee13a82b68f73 0x15423dec4e70d0d 0x8f433a47bf851a 0x1f0e17184708f83)) (q (w 0xb523e2c27f0c35 0x121c26247c7874a 0x1f2e1fc82d48f93 0x1f36291820f0a51) (w 0x11923e7c05d0369 0x82c16347d182c2 0x7943c247d38592 0x1f561bd82d483cb))) (q (q (w 0x9ca3ebc1fd0461 0x9d42a947d983fa 0x1f761d3854c8fb7 0x19da3efc4ed0a99) (w 0xbba3f0c56d0aea 0xb4c21447e3860a 0xea426e4427884e 0x1f9613b870c8853)) (q (w 0x1f9e2aa83d7086d 0x1fa631780590bcd 0x13442bec57d02b1 0x1fae2ae83b289a3) (w 0x138a3f6c407086d 0x7c411647ef83fa 0x1fce28085688fe3 0x13723fac56d0ad1)))) (q (q (q (w 0x3dc13347f788a6 0x1fee10585268ff3 0xad23bcc56f0ef1 0xcf425747fd8ae6) (w 0x200623f84ca8fff 0xb52401c1430589 0x132a1fac3fb07ea 0xae428f81c908f2)) (q (w 0xfcc3e548058482 0x1f561ba87d48f97 0x9b23ffc7ff0989 0x10ea403c2090426) (w 0xf5c1da480986be 0x4a42fe480b816e 0x44016480d8bc2 0x15a2407c08b010e))) (q (q (w 0x140c2b448118976 0x20560fe84de9027 0x205e26e820909c5 0xed240cc1df0591) (w 0x2cc1da481b8172 0x207e13a8270903b 0xed2410c2030a4d 0x65c3ec48238182)) (q (w 0xd761ae843a904b 0x118a413c3e1086d 0x104421b482988f2 0x20b625b85689057) (w 0xb32417c28b1005 0x14bc2b445af8b5e 0x20ce14c88029063 0x1ec2317c2ab0c5d))))) (q (q (q (q (w 0xd6421c47b18556 0x20de25e8522906b 0x149a41cc44b08c5 0xf6c3cf483b84a2) (w 0x20fe0a782c4907b 0xbce21782f306ad 0x5ca420c3cd086d 0x210e115822d0036)) (q (w 0xb52422c0b70769 0x95429348478952 0x212e04e822c9093 0x213623b801d0461) (w 0x1542427c1990939 0x16a416648518ff6 0x11cc00f82ee8b53 0x11da42ac47110a7))) (q (q (w 0x11fc291485785d2 0x216e0b7847690b3 0x138242ec01f0795 0xb3242fc4f103e6) (w 0x13c427045ad8b5a 0x218e1bc84c890c3 0x153a432c133086d 0x16c1a54867840a)) (q (w 0x21ae16e846290d3 0xc7a436c0af0759 0x21be24c8497008a 0x205a438c2750585) (w 0x11fc262487388a6 0x21de11b82b890eb 0x21e6116801b0455 0x1b2a43dc24f0a4d)))) (q (q (q (w 0xa8c37e46cb8aea 0x1ece15587b28dfb 0x1fe243ec2ab0441 0x15d421b47f9854e) (w 0x2206289882290ff 0x206a37cc2a70df1 0x144c2b4488387ae 0xe2bf8002910b)) (q (w 0x5622bfc58d02b1 0x16440ac458d8b1e 0x5662c981588b1f 0xb322c8c5a70599) (w 0x177c2bb42cd8b56 0x164e2ed85be8aef 0x16322d3c5db0b61 0x17742c8458d8bba))) (q (q (w 0x160e2ec85828b23 0x163a2d4c5d90b51 0x173c166458f8b9e 0x16162de8584859b) (w 0x16d22c4c5bd0b11 0x16f42d645ab8b7a 0x162e2d1858a8b5b 0x1b32001c5a30005)) (q (w 0x4dc40445a38a0e 0x16d62af86f88b63 0xeda2dec5131105 0x28c26f45bf8182) (w 0x13222e7c4dd0722 0x1040ce45d9867a 0x1776080826e8bb7 0xeca2efc2790e19))))))) (q (q (q (q (q (q (w 0xe7c21446cd8172 0x137c1d084e28853 0x2026060887c8df3 0xad2441c4af0989) (w 0xdc08d48878482 0x222e29685689113 0x2162446c2830b01 0x2741c8488f89de)) (q (w 0x224e0f088009123 0xb1244ac16d045d 0x13c429248978512 0x226e3cd84c89133) (w 0xa5444ec2530589 0x22860c28806913f 0x228e13785db04d9 0x1b3a3ffc47f0ffd))) (q (q (w 0x1e4426546cf83c6 0xa342a9479188fe 0x21c61198870914b 0x229e06680cf0015) (w 0x1fae05b87eb0ad1 0x1322454c3f3111d 0x2dc1d948ab893e 0x5c00548ad87b6)) (q (w 0x1dd62808774915f 0x172a44ec2891139 0x11ea251c4a30b5a 0x15a22e5c58d0b8a) (w 0x14cc2b448b18a62 0x22d627d85269167 0x15a245bc20b0aa1 0x139429348b98a16)))) (q (q (q (w 0x22f619884969177 0x1ed245fc13d10fd 0x60c23d48c1894e 0x129c20387b488f7) (w 0x107c21082d49187 0x21b2463c553118b 0x1732436c4f30716 0xa6c2a745cd8b02)) (q (w 0x1f761d287dc9193 0xb1a465c2531005 0xc0c26248cd83be 0xc2c26348cf860e) (w 0x92411648d18992 0x2356229849691a7 0x235e279838b09b9 0x7cc46cc4f509bd))) (q (q (w 0x146423d851c91b7 0x16a42dd841288f7 0x15040d482b68827 0x4e415a45bb8506) (w 0x11dc183847291bb 0x2386146827091bf 0x210a471c2330569 0xcc443748e5841e)) (q (w 0x10c2473c45311aa 0x81413848e9868a 0xc3c37f48eb84e6 0x7dc26f48ed8612) (w 0x3fc13848ef89ea 0x153a479c19711e3 0x23de25388f589ea 0x113a28bc5170a85))))) (q (q (q (q (w 0x1204441444f8b26 0x12b43da4883859e 0x21bc240845691f3 0x8aa47dc4a70dfe) (w 0x20d43c848fd83fa 0x23fe12782c28f23 0x1532480c01f02dd 0x24042384903895a)) (q (w 0x80c117490188e6 0xf3429349058462 0x24262548496920f 0xf8e1f683e305a9) (w 0xc16238830510a9 0x242e1ff83f705a9 0x1f32486c2590591 0xcdc35f490f88fe))) (q (q (w 0x12a426246bf874a 0x244e12c85289223 0x13e448ac2910aa1 0xc2e18587cc922f) (w 0x9ba48cc24b0a4d 0x36a48dc28f03de 0xf3443f40a7814e 0x24760f7822c81b7)) (q (w 0x2442453c197114e 0x13c448c49118faa 0x247e27885229233 0x22523c8c2790f21) (w 0x7f41374895818e 0x248e0fb84e09243 0x13c442c492589e2 0x24a6105854e924f)))) (q (q (q (w 0x247a495c1fd1085 0xc5c16a491f890a 0x24be1d082d4925b 0x149a498c47f02e5) (w 0x944480493384ae 0x84c13749358a52 0x1f7420049378412 0x242249cc4a711da)) (q (w 0xb442124909862e 0x24f6146826c9277 0x13a249fc24f0589 0x1f1a2eac5ad0baa) (w 0x11e423a47c78662 0x1e861b387a09283 0x129c47687dd05a9 0x250e009802a8fbb))) (q (q (w 0x1f0a4a2c2130589 0x7e427047c38902 0x252616b83b4928f 0x114c49ac47f1269) (w 0x5b417484749297 0x253e3718568929b 0x8aa4a8c6f304dd 0x13e4293495383c6)) (q (w 0x255e12a852492ab 0x13124acc4f50aa1 0x14a24adc2d5067a 0x1484262495d8582) (w 0xb124afc4ad0a9a 0x149a4b0c551041e 0x7241614945928a 0x2596109852492c7)))))) (q (q (q (q (q (w 0x150a19ac33500a1 0x27400548bb9176 0x12cc32049678036 0x65424d49698c96) (w 0x25b60c281b492d7 0x193a4b7c41110fd 0x64c13949718482 0x25d6229849c92e7)) (q (w 0x16524bbc3d70875 0x3ec001497987ba 0x73c2bf400381f2 0x105c16a497b8396) (w 0x73c0ac497d8836 0x123c262497f8396 0xccc1ab498186ae 0xe9c1ce84dc9307))) (q (q (w 0x261e03281c4930b 0x70a4c4c195008d 0x74c2ef498b83ba 0x1cdc26081c2931b) (w 0xe741c8498f8326 0x264e0ba81c69323 0x71a4cac2050aa1 0xa6c2a84997833e)) (q (w 0xfcc48887ca9333 0x266e0ee81c49223 0x9b24cec39d1121 0xccc18f499f83ee) (w 0x9ba4d0c49d0932 0x15d42b449a38402 0x48a4d3c2a3134b 0x203a4d4c11f012a)))) (q (q (q (w 0x137a407c08b0626 0x9b24d5c1f709e2 0x1f224d6c271013e 0x14408d49af867a) (w 0x26ce23f84749363 0x11da4dac18d0915 0x56c0db49b782b6 0x1e663cc84769373)) (q (w 0x23aa4ddc09b0015 0x5a411749bd8322 0x1c7638e869c937f 0x27060e983730bdd) (w 0x11da09dc13b0fc9 0xc3c23a47e585d6 0x271619e84249387 0x153a4e3c5510a9e))) (q (q (w 0x6423b49c98412 0x25b424d49cb802e 0x254e0ad8952939b 0x270a4e7c1e304c5) (w 0xa0c2ca49c385c6 0x211e3b8884693a3 0x219a4e9c4850989 0xf8c2e749d58956)) (q (w 0x261427684df13aa 0x275627684df1042 0xcce24c83330939 0x275e02f80590bd9) (w 0x1b2636487350c7d 0x1cd606085130765 0x276633681370bd5 0x18724edc1330c11))))) (q (q (q (q (w 0x1a224eec65501ee 0x137a4efc6450a26 0xec45748219042 0x18f2457c1c30382) (w 0x18ba4f0c2ab054e 0x26b4457462f855a 0xa8c36f49e384e2 0x59c06382308dbf)) (q (w 0x132c19c84ae93cb 0xd7c21c49e7898e 0x194a4f5c41113d3 0x237c17742a5854a) (w 0x27be229847693db 0x27c633782dd0cd1 0x9b2239c45308e5 0xe7c1c849f38416))) (q (q (w 0x27ca4fbc4e113eb 0xf8430449f38406 0x1bbc15249f98d3e 0x1bbe3ea84ca854b) (w 0x8c24fdc4a7098d 0x104435049fd82ce 0xd7c2fc49ff8c42 0x1ef43414a018d0a)) (q (w 0x280e4ff84368f7b 0x2682502c4ed0a9d 0x27cc1624a078326 0x17aa505c2891413) (w 0x1a5a506c5e7053e 0x2842704a0f93fe 0x10ac1c849a39346 0x284e0b581c49423)))) (q (q (q (w 0xdf416a4a159396 0x6c0e2437786ee 0x285e4dd837d802a 0x109250cc22f0456) (w 0xea446283370e32 0xc0400680249437 0x16162c28158943b 0x9ba1c1c2d30705)) (q (w 0x82410988070082 0x71401e819e943f 0x288e14682c29443 0x289616887d51105) (w 0x286e2a78a1b0aa5 0x289e27c82910a9d 0x28a63e5837512bd 0x153a3c6c1610f19))) (q (q (w 0x275c0da4a2b894e 0x1f9e09f87e6945b 0x9bc02089a30201 0x1cfc3174a2f84da) (w 0xb52518c1ef0406 0x1c1c84a3386fe 0x14bc4424a3585de 0x12a424082d4946f)) (q (w 0x28ee20385529473 0x1af251ec043020d 0x1d2e3a586a90ae2 0x1c4e3f087130cd9) (w 0x182a3f0c24f0a51 0x1a9a51fc3d507b6 0x28fe51f861307ae 0x1a4c34583e10c0d)))))))) (q (q (q (q (q (q (q (w 0x824115468b947e 0x71401e81c0947f 0xd41a080509483 0x290e08e81230aa6) (w 0x279c29283a7108d 0x91c16148478a52 0x7d60fa826e948b 0xb52523c193100d)) (q (w 0x1b9c2b44a4989f6 0x9fc07b82649497 0x293e05680f2949b 0x293a375c4b50dd5) (w 0x3ca528c90b04ae 0x294e243830f0626 0x295616782d30805 0xcd21ddc3bb1339))) (q (q (w 0x1bb44ec40398072 0x1bb60a1889e866b 0x177a44fc17b1439 0xdac4e945df8ade) (w 0x274e06789fc933b 0x26d21f2c3e510d9 0x15ac3ba486d8a6a 0x4f609e896e8eeb)) (q (w 0x1fca41ec5131079 0x15bc2a147f38ad6 0x221e2b8888692df 0x21da4dac2a10369) (w 0x15c421d4877853e 0x27f62b9889a93b3 0x1e62402c5731009 0xa743c847998a0e)))) (q (q (q (w 0x1c40028072853b 0x34c00380d480e3 0x34e20f83e480e7 0x21b206ac2011345) (w 0x81451843e5896a 0x1fce29587f28f23 0x23ea436c5051159 0x4fc44348ad859e)) (q (w 0xa762ba829c827f 0x15a2443c1671209 0xa144b748fb8546 0x1b1c229885292df) (w 0x7c236817490a7 0x287614b82c29347 0xd7c2fd4a31848e 0xd7c30e4a578d0e))) (q (q (w 0x1140cf4a598bc6 0x28840e04a5b8926 0x1d463a882c29443 0xc7a52ec2cf095d) (w 0x8141164a5f865e 0x1ac2530c2470586 0x8ba531c68705ba 0x29742434a65802a)) (q (w 0x299e05084e294bb 0x662534c4290b9d 0x126424b8a6b808a 0x1d0c53588d494db) (w 0x29be12382c494d7 0x113e2bf844f0915 0x1492538c45908e1 0x7c41154a7388fe))))) (q (q (q (q (w 0x1494104822c94eb 0x29e60f9822a94ef 0x1cfa4f6c9ed08ed 0x29f61238a7b8512) (w 0x40253fc4470991 0x29f432c4a818132 0x91c3a84a83854e 0x4440a9475183b6)) (q (w 0x2a1e1558644950b 0x2a261b9836f02a5 0x212545c34100a5 0x76c530408580d2) (w 0x2a0e5418a8694c3 0x1db2546c09904dd 0x18bc1238631114e 0x1db42ed826e914f))) (q (q (w 0x3444538a8f8512 0x8b4546822b0036 0x1e44144862f048e 0x85a453ca830c62) (w 0x2c45380dd143e 0x8b41158a8d0036 0x18c414482c50f22 0x376541862f048e)) (q (w 0x8b23c8c4a71149 0x1c08048a58196 0x16862c785a0914f 0x26b413880430201) (w 0x2a460c989e29507 0x9ca547c1ef151d 0x6c1164a9383de 0x247254ac1fd11fa)))) (q (q (q (w 0x1a2c21b491d8036 0x7bc125822a952f 0x2a6e25f854e9533 0x2a7622a82eb08e9) (w 0x14a254fc47f0a51 0x5c5324aa1890a 0xb96172835694cb 0x8aa550caa105a9)) (q (w 0x201c2924aa383de 0x7bc48e822a954b 0x2aa604c8272954f 0x20a2555c0990459) (w 0x59c551482985ba 0x297652e89e69547 0x8b23bac3db0ee9 0x5a41154aad819a))) (q (q (w 0x2ac61ea8436955f 0x1dda559c8410a51 0x83c42c4777847a 0x2ad623f83bf0a52) (w 0x240255bc29104dd 0x139c4b74ab988fe 0xc041e785949577 0x10e419681ab0302)) (q (w 0x1e415b82b90d96 0x19ea0c0c57500ee 0xa9c13341ab885e 0x113428887d08603) (w 0x12fc2924595896a 0x12d43554abd8a9e 0x3dc3104abf8972 0x13e455e82c29583)))))) (q (q (q (q (q (w 0x13b42924abd852e 0x2b1629a82669587 0x2b1e15382a90c79 0x2af23bec5330ef9) (w 0xa342a74ac984aa 0x14cc298865e9597 0x2b3e28886ac959b 0x181e06080b50c0d)) (q (w 0x2b460f3850d0441 0x18f631e818d0c95 0x142569c5710ad1 0x2b56091811d006a) (w 0x1400b819f0385 0x17fc05b864295af 0x4cc2f84ad98c0e 0xa9c0da4adb825e))) (q (q (w 0x2b7e14b82c495bb 0x2b72570c1610ecd 0xa9c5694ae380b2 0x12d40c68ae295cb) (w 0x2ba61b984ca95cf 0x992575c0c10445 0x6140d94aed854e 0x2bc60e4870895df)) (q (w 0x2bce11b81310569 0x2a57ac91d045d 0x2a57bc0c50192 0x6c1098a1f151a) (w 0x824107822b045a 0x12ec02f876695f3 0x228645081b495f7 0x242a57ec4b90ad1)))) (q (q (q (w 0x1d7a57fc8750952 0x1e8437f4b0183a6 0x139448344ff89fe 0x2bb2581c543086e) (w 0x12d43404b0581ee 0x7f42704b078976 0xb7425b834a9613 0xd3e1a784ca9617)) (q (w 0x16ba586c4090b59 0xd72587c40d0812 0x1034586435d87be 0x2c46063822e961b) (w 0x2a589c16b10ad 0x31c0764b1581fa 0x2c660ca81c2962f 0x27b258dc06b0385))) (q (q (w 0x1b44cb4b1d9396 0x2c861b184a2963f 0x2c8e15a8517086d 0x177a07dc0fb0af1) (w 0xa9c41845798392 0x2c9e1fe8526964b 0x9e42b782a70569 0x2cae51c84c89653)) (q (w 0x126a596c2a70ad1 0x29ca597c4a9062e 0xa416a4b3189e2 0x138c37c83909667) (w 0x2cde11c8b28966b 0x5d259cc46b13cd 0x14445924b3b802e 0x111410987fa964b))))) (q (q (q (q (w 0xb223fdc73f0592 0x12cc3474b3d8416 0x2d060ed87d2967f 0xb525a1c4f11091) (w 0xde41bf890b111e 0xa9c5264b459002 0x1cfa5a3c52f149b 0x11da5a4c2050406)) (q (w 0x132a5a5c1c506aa 0x1e2a186c313061a 0x84407680e90026 0x15d415b478b8416) (w 0x2d3e4838436969b 0x2c125a8c29b12b1 0x1bba582c1e70a66 0x13943d64b53890a))) (q (q (w 0x1df6153877c96ab 0x1542347c5350d1d 0x94c41f4b5789da 0x2d6612982c2907f) (w 0x2d6e153851115f9 0x11f2592c56f1649 0xbe6232846705f2 0x1dc423ec33d05a9)) (q (w 0x13943c04b5d8992 0x29ac25f89008f03 0xa9c1314b5f88a6 0x3ea5b1c1e716c3) (w 0x9fc58240f981f2 0x1196228846481f7 0x170c2e4845105f1 0x57c0ae81e4960b)))) (q (q (q (w 0x1f4a0f2c1870316 0x9541624b6582a2 0x2da602f81b896cf 0x27525b5c4ad05a9) (w 0x11a41ab49d588a6 0x132201ec199007a 0xe945ae4469894e 0x2db614b883e96bb)) (q (w 0x23725b7c36f0995 0x114c4f64b718aea 0x28ce1bc8a3296e7 0x99c131808d03d5) (w 0x290450b408d854e 0x7ae0b489bf0456 0x2242494c20f1251 0x13d4270822d073e))) (q (q (w 0x290450c489183e6 0x1a462808690942f 0x2b0c5ab830f1189 0xdfc3dc4a198e5a) (w 0x147c1cd84ea96eb 0x17342524b778a36 0x12041bf84ca894b 0x17363f6855286ff)) (q (w 0x8aa463cb75118d 0x1c2a5bac2050416 0x13e42a68719087a 0x8143c582288a9b) (w 0x1e2e42384c68453 0x93c23f81db1085 0x2de611c82b4908f 0x2dee35984b30d05))))))) (q (q (q (q (q (q (w 0x1a125bec52d0d35 0x2dfe21b83d513d2 0x1ae25c0c52b0d39 0x2baa5c1c5050a16) (w 0x1b7c33586450472 0x7140ad86e50d3e 0x20240f18796970b 0x1c4c33586450472)) (q (w 0x1b40054b878dbe 0x2e1c07f80fd0862 0x2e1e37283af0d3e 0xadc11a81d502b1) (w 0x75c0c04b89856a 0x2c345c482830b02 0x1a7a5c5c439161e 0x2e1c5c24b8d87aa))) (q (q (w 0x1e925c2c155024a 0x19143358b8783a6 0x1d7a5c7c6df0e26 0x2e4e0e98b918472) (w 0x27425c7cb8f0d3d 0x1d7c3848361046a 0x2e3c31a49d19716 0x19aa5c2c125170a)) (q (w 0x72432286df0f4a 0x1c4c0928b850d3e 0x1d94551800a970b 0x14f438447658ede) (w 0xd6426584790a32 0x18d40e984370876 0xebc21885050eca 0x285a3b2c69f0cd6)))) (q (q (q (w 0x1d943504a1782ce 0x6ec54947658e26 0x7bc4f2822b0e2e 0x6444784aa384ba) (w 0x1d9455181e091e3 0x5545c28b8d0ecb 0x14f421b4aa3824a 0x10da29ec51d056a)) (q (w 0x8e429e4b8b941e 0x1c4c09285e7141a 0xf5428285eb0bf6 0x283655185ee8a7b) (w 0x9245c2853d0bf1 0x1a4218453d941a 0x151c29584e8941b 0x16b42eb832b0a8a))) (q (q (w 0x72c11a897f0b02 0xf543898b8a89d3 0x14f40a081250d3e 0x1e4c15187968a7b) (w 0xebc39480c10546 0x2a8e03681c48f2f 0xae40ad86350392 0x2c2188aeb170e)) (q (w 0x1c9c3cb80ff01fa 0xebc39487130c8e 0x1e5e33682a30d4e 0x27b25c2c28f04dd) (w 0x14f434b4b8b82d2 0x1ce439387788a7b 0x1ce6354866d0c46 0x1754455c8ab0a81))))) (q (q (q (q (w 0x10ec1da835905ea 0x304204840d0392 0x6a458681588bab 0xf4c29384e50a82) (w 0x19142ea8b8f879a 0x145415b817d1606 0x3c23082e08bab 0x134c2d282250b4e)) (q (w 0xd641a382f51156 0x103421d8735076a 0x2e3c06081c90812 0x269c15b864502fa) (w 0x3e46e85d51606 0x26d21a3c1930c69 0x64c31a87e903a6 0x17560c285e70c96))) (q (q (w 0x17d23f4c0590bdd 0x2e244bf8347868e 0xed421d82f5161a 0x22ae15b80c1086e) (w 0x10e40d4832b0945 0x7541a341a98a8e 0x6a458785810396 0xf4c1e7852709ca)) (q (w 0xad40be88ab079a 0x157c29685d5056e 0x9cc1378275001e 0x74c384417d8546) (w 0x7560fb869c8353 0x1fa431a81930d35 0x5f429581d4868f 0x128c151800e8947)))) (q (q (q (w 0x284a007c1250282 0x3c29e44a380da 0x27442f7400f8e26 0x10dc21d82f50812) (w 0xd5a2a3c0c1076a 0x1e1c2a380571292 0xf341a0833b0862 0x149c01c803700a2)) (q (w 0xebc05682090242 0x50429e8713024a 0x30413a82710546 0x1c4c29e814102fa) (w 0x149a007c00f024a 0x3c32240398412 0x1a643c68634801f 0x9b422983470326))) (q (q (w 0x17bc34d82a3166a 0x10ec1b18b0e80a3 0x70431a4121886e 0x5f60ad81c90362) (w 0x16bc21c832b0a7d 0x6c61e983cf161e 0xb5c02b80210e2d 0x38407383b50a8e)) (q (w 0x149c0ad817d079a 0x78c1358209044a 0x304151814104ba 0x75c15c4057824a) (w 0x6c409040e7846a 0x39e2f780e70b02 0x15c10b84e50b76 0x43415181410ad2)))))) (q (q (q (q (q (w 0x14202bc125021e 0x14b4295869d03ee 0x5041d780570abe 0x3c322810f01fa) (w 0x18d2007c53d0e26 0x95c0074051896a 0xebc4ef400f8a7a 0xa1a007c00f00af)) (q (w 0x3c350410d8b42 0x5b457e8698801f 0x1b54295822f0c6a 0xa8c005869d018e) (w 0x5f612881fd0ede 0x142c35688950015 0x1dbc0fe817d0a1e 0x2a0bec71304a2))) (q (q (w 0x5f411681b1818e 0x246c128876f01fe 0x3e350800f0a7a 0x19320bec97f056d) (w 0x2c0a0ebc5130a16 0x2e045814287850a 0xd1e142861c8677 0xcee19d82850c41)) (q (w 0x1cba274c3cf09d1 0x1c4c29fc437079a 0xa1c3104547941e 0x283c2a3833a850f) (w 0x14f400781250e26 0xcee2898808801f 0x3e29e8257001d 0x1a8229ec47f0cfd)))) (q (q (q (w 0x283c143400f801e 0x14fc34e428784a2 0x151e1e680388a7f 0x71a007c00f0cd5) (w 0x3c34b45a180da 0x8b407f81b0801f 0x9440f7876f170a 0x17561048a728b77)) (q (w 0x210448947178d32 0x151c21b478788fe 0x1e362b686a08a8f 0x1d2c44acab10d3d) (w 0x1c8c21b48ab941e 0x1d2c09288948e47 0x17e24a4ca0f11bb 0x26d65bf843707aa))) (q (q (w 0x27463158a590de1 0x104435e8a570de1 0x1a62378c9b513a2 0x18d42b484b90f0e) (w 0x1e1e1d78a0f13be 0x50c3c3825914f5 0x22523c3c78d024a 0x1e1c4a449b5941e)) (q (w 0x14ac29f47878286 0x1a8412c8555024a 0x14fe0a18787141e 0x14fc2aa81251369) (w 0x14fe54381430f0e 0x9ba3c3c47f13cd 0x21ec50f81010512 0x1dbc0a1822d01c2))))) (q (q (q (q (w 0x14fc4a4c1ef049a 0x26d65c086a08a7f 0x19fa29fc53f001d 0x22aa4e8c4bb0972) (w 0x3c0a181250a7e 0x101c2a3400f8d2e 0x14fe0078713024a 0x19ac40482390d3d)) (q (w 0x4941d787230dca 0x3c0f18713080e 0x444137453f8a7e 0x1c8e2138547822e) (w 0x1c8a29fc00f0a7e 0x7bc007853f0406 0x109a29fc00f0e46 0x3c29f8a138286))) (q (q (w 0x29ee2ea86a28a7f 0x78c31b822502c2 0x29ea31bc0c10a26 0x1a9429688850962) (w 0x44413886370326 0xa8c38986a9022e 0x45e007853f0cda 0x45a31bc427001d)) (q (w 0x3c31b81110f06 0x45c0f78646822f 0x5042f841178a7e 0x14fc09287390f2e) (w 0x3c391811703de 0x1922007c00f1426 0x19ea08bc5130a1e 0x100a29fc43b06be)))) (q (q (q (w 0x149c29283a5061e 0x18de5398698861f 0x17fe3ce89710bfd 0x1c8e3ce87c10c05) (w 0x15a23cbc3af15b1 0x1f0631a879d960e 0x24ca442c35f0bdd 0x13b442c493389f2)) (q (w 0x284e411864492e3 0x24cc1ff88c5122d 0x245c4e28a2694f7 0x3c4e2c93307ee) (w 0x15a253dc00f14f6 0x22c434d4afd957e 0x2dfe25c87ae9163 0x29ec5c2c42f0d11))) (q (q (w 0x19ac11c880894f7 0x2026372869f0c8a 0x20224e4c4a71391 0x1a6a404c1e314f6) (w 0x2e3e25a8b89894e 0x1a745c784a71161 0x1ad2458cb830c6a 0xc6c24d4b95894e)) (q (w 0x20260f78808972f 0x25025ccc37313f9 0x1a641da851f05ae 0x8e4575815b02c2) (w 0x191433580c107aa 0x250631a86e50d3e 0x18ce53d874d0c66 0x2c53dc2910e65))))))))) (q (q (q (q (q (q (q (q (w 0x3c124876f10f2 0x2e5e0cb8b969737 0x2e6a5cec8790015 0x153a319c6331012) (w 0x1a5a404c29115f2 0x25b413646338c66 0x2c8e1428b2292db 0x18ce21786330d11)) (q (w 0x2e7e1d78b9b8862 0x17b25d0c4a7160d 0x19045d1c685170e 0x17e411c85e6974b) (w 0x9440638af4974f 0x1c26142870895eb 0x17b40e98b7f0a79 0x14f64eb86410cce))) (q (q (w 0x22825d4c8850871 0x149c4eb85ef03a6 0x1c1429e84bb07e2 0x95c33586c90c6a) (w 0xf2a29ec6330862 0x1c06280a105e2 0x287c49b82f18202 0x1c14293848508fe)) (q (w 0x504218825707e2 0x199a450c6330a7a 0x25fa49bc6411746 0x2e1c3224ba38b5a) (w 0x49433585ef0d3e 0x8e43bc4bab8e26 0x199c342861d175b 0x18825d7c6870c82)))) (q (q (q (w 0x2eb6322869f175a 0x72c0e7835b12f1 0xae41ae8439086e 0x2eb435e86510472) (w 0x1c4c5078baf0cd6 0x22845d581410e72 0x1b2431a8633024a 0x25e61f889328e73)) (q (w 0x1b2431a8ba9126d 0xe6417b84129757 0xd241a5843b064a 0x17bc25d853706be) (w 0x275c08489371756 0x1b2431a812502aa 0xbde39c86331142 0x1d342ba89790cd1))) (q (q (w 0xbde39c8b9f05ee 0x14f43a68b870d4d 0xbdc33686470be2 0xbde3648635024a) (w 0x16ba192c9790861 0x1eaa1ccc40f0816 0x11a42a9854f06f2 0x26b4080440b894e)) (q (w 0x1e12138c19d04e2 0x2ec05e82710062 0x102c45181e310fa 0xae40e481cb039e) (w 0x18d434f82390a0e 0x1b243a6866b0c8a 0x50419280318522 0x18cc092873905ee))))) (q (q (q (q (w 0x9c60f788a4817b 0xe4c1e542f78862 0x924138432588da 0x188459186a084e3) (w 0x102e0f788d28727 0x2f605e82711735 0x103e2f7898d0d41 0x14f631a846d8cb2)) (q (w 0x18d4092871308d9 0xd640c0446d817a 0x2e3c34c81d310ea 0x18ce25c85ef0fd2) (w 0x6d2364c2a50c6a 0x15a40d4825f84be 0x19642f787e903a6 0x18d4364873993be))) (q (q (w 0x1a5c364c689054a 0x1e1605e846d024a 0x126c351834d10e9 0x1a940c28161094e) (w 0x1645738ae30ece 0x15d432385f103a6 0x11b43c285590e22 0x1a62236c0bd0c6a)) (q (w 0x12e432c86a1053a 0x6bc386429d8c6a 0x1a82388c55f04ce 0xa7432c89df1062) (w 0xa943898a0f0d2e 0x1a641b98874853b 0x11a23c2c4b9171e 0x1d4c38681c91382)))) (q (q (q (w 0x277c31082770ad2 0x18d42ba87850cb2 0x1e16152829d0d2e 0x2f4092846d0282) (w 0x1eae297881088db 0x17ba236c46d0861 0x1fa6322869f1726 0x1d3434b82a51281)) (q (w 0x23c26848a18d12 0x2f423688a089a3 0x2286485893288db 0x1962236c46d0cd5) (w 0xf3c2d74937817a 0xa040bc824292f3 0x263615b82b9036e 0x12e44d6c47f0d31))) (q (q (w 0x14a40708a769647 0x2e1e31a82511646 0x22ca5c9c40f0c69 0x129c2a948b38a16) (w 0x22cc50c869c9737 0x2866128870d04ea 0x28645cfc1d30bdd 0x4940aa8b871726)) (q (w 0x2f434482a50c6a 0x2c0a50cc93708da 0x283c3ac86a10a5e 0x1d4c0f18aec970f) (w 0x270440084691086 0x3dc38686350392 0x2e1c5c9c62104ee 0x2f40928a190282)))))) (q (q (q (q (q (w 0x10c449b846d04a2 0x230c21b4a198d2e 0x2eb629786a09757 0x5044ff869f0726) (w 0x27ea5d7c125081e 0x29b40f0822b08d6 0x92414d854f0412 0x12e45c786990d36)) (q (w 0x11b40aa89fb896a 0xa9450c8937175e 0x17325d8c0bd0c6a 0x18ac31383d5094e) (w 0x173615b827504ee 0x13225d9c635096a 0x2ed60e48b8f1382 0x4945d881411766))) (q (q (w 0x1a2450c8937175e 0x2ec605e8635054a 0x129c5d9c7530ad1 0x22542038553176f) (w 0xadc34f850504ea 0x1b143104b9f973e 0x14145db84c88d8b 0x27060e4869f1382)) (q (w 0x2ec45cf81410d8a 0x18d40928937175e 0x286405e8689054a 0xe6421b49378d2e) (w 0xae4140823f0b02 0x97c4d3423f856e 0x24de49b843084bf 0x242c42184ad10cd)))) (q (q (q (w 0x94427c893314e6 0x14a2433c74d0e26 0x8ac43c80e11262 0x24da50cc251045a) (w 0x11b6335846d10ce 0x1a82433c9b9045d 0x24cc0e989378bbe 0x22925d7c3f10bde)) (q (w 0x18d201cc2510072 0x10bc5d24baf975e 0x160c2c34ba58aea 0x10e4196804b113e) (w 0x61c03c8077036e 0xd7c56e85b10316 0x12e25d857503a6 0x17ba0c3c507134d))) (q (q (w 0x10bc4eb8ba50096 0xcb625d81aa8097 0x160e0ad8233045d 0x15d40e981b70d86) (w 0x6dc2c182b88b0f 0xcb42c385ee8b07 0x19645d7804b0196 0x275c152812501b2)) (q (w 0x42405e8635085e 0x161e34b846d02aa 0x14bc34e872d0d41 0x16c62ba8b5b0efa) (w 0x81c498802701dd 0x191406588a5045e 0x1c1423f86990b62 0x9dc07b82b50466))))) (q (q (q (q (w 0x18d42ba83f10c42 0x62c1ad80488b63 0xe6413084390216 0x25fc2c081e30b12) (w 0x72c0e78233114a 0x2de438682b50c8a 0x18841ae827701ee 0x1262ba869f0356)) (q (w 0x42e30b85070c55 0x49432c85b10091 0x11b405e82a50c6a 0x1a5c2c3814100ea) (w 0x139407340bd8cd6 0x1d7c141823314e6 0x191431986a10352 0x1a642af81390aea))) (q (q (w 0x18d42f781d30972 0xd6457f40e78546 0x94429483cd0d96 0x2c8c34c869b01ce) (w 0x18d425a84b90d12 0x11fc12b852881cf 0x986399800a8317 0x482152c1fd152a)) (q (w 0x4341b0836312f2 0xadc34481810b02 0x68415181390aea 0x6d436182b702f2) (w 0x4e42ba82a3036e 0x68602c81d30212 0xd7634480c10c89 0x18d42f7825d0341)))) (q (q (q (w 0x15d43f441a181ce 0x8cc580446d8272 0x15d434f83d50eca 0x22c451d45878272) (w 0x4e41518575112a 0xae4119876f054a 0x4e42ba85870526 0xa8c31a81d308da)) (q (w 0x6860d085ef0d12 0x15d431087090d41 0xf3c21b446d8272 0xd841b183990b5a) (w 0x8d40c0858102b2 0x6060d48b010502 0x15d415186210c8a 0x18d402c81d30272))) (q (q (w 0x6a65c285ef0342 0x187432081d30301 0xa8c33c89d70bda 0x18d40d481390aea) (w 0x39c4c641818342 0x4e42ba80d90c42 0x18d402c81d30432 0x8fa073c5150546)) (q (w 0x1a7c1ea86cb06c6 0x74c09c85750c42 0x39c34482a30c6a 0x1cb44c88b0881cf) (w 0x39c2f741a989da 0x8fe57c8a7281cf 0x39e0d080e70301 0xa3c12b871704d9))))))) (q (q (q (q (q (q (w 0xdcc48084c50922 0x12e459186990d36 0x11920c0c635096a 0xc8c16a41a18b82) (w 0x14ac27781a10b5a 0x15d415185691702 0x12141e783d302c2 0x686294852708f2)) (q (w 0x14b40d0823315d5 0x6861518161134e 0x10dc0d0818b0d31 0x15d409c86450c6a) (w 0x10dc1e689330d42 0x277c0c081390aea 0x14ec586817c8317 0x24cc350417d8aea))) (q (q (w 0xf341e9817d0343 0x5f448b86a086c3 0x269c1b0882305b6 0x191420381390546) (w 0x48c027890a82fb 0xa3c12b80ad0a52 0x101c0be869908fe 0x60431a89df0316)) (q (w 0x6060fb88a282fb 0x1a220c5c04f0105 0xf4c274417d82fa 0x10dc21c82850ef2) (w 0xa8c4ff846d0d42 0x271431081390aea 0x2f40be85150c6a 0x5f6344864501ce)))) (q (q (q (w 0xb6e09c85750ebd 0xbf41cb83291745 0x1cd421b86cb0ebe 0x1a7c1ea82390a3e) (w 0x191431a81390aea 0x5f6344817d0dce 0xbf62ba82a31281 0x1a221b0c4a71731)) (q (w 0x58417c42fd85fa 0x5f60be84308733 0x11b60318a650015 0x2692274ca950015) (w 0x1d145594587936a 0x94409c8575050e 0x162625c855f13fe 0x20c20580e31265))) (q (q (w 0x2f4080803506e6 0x38e128876f08da 0x162407181ef156d 0x39c0be85bb0c6a) (w 0xa8c3dd82a481c7 0x1a82152c1390aea 0xa1e09c8575050e 0xa940e48835010d)) (q (w 0xd414389b5054b 0x4e42ba810100c6 0xa1e4ff82510ede 0x115457c846b0a49) (w 0x23f459a84e9104a 0x142c4d2446d83fa 0xa1c23689b50d3a 0x38c128876f0546))))) (q (q (q (q (w 0x2f4073817d0b76 0x22e434e42878d12 0x1626285869c88db 0x14c434e45b1934e) (w 0x12ac45045c18d36 0x9443b78101172e 0x12ac2e085b08957 0x2c0cb8a928957)) (q (w 0x170457a82510ede 0x6a434484ab0b62 0x1dbc2dd80e3050e 0x20a071c17d04a2) (w 0xf34089843b06b2 0x15a2089c0f101d2 0x6a62ba82a31706 0x9c06380670225))) (q (q (w 0x4e42ba82490e1e 0x1445341139236 0x4040f78a7a850f 0x4e42ba82a48957) (w 0x15d43ca86d6854b 0xe4c34f45b18466 0xa8c4da89ff0aea 0xd415243938272)) (q (w 0xa963b7810100c6 0x2c222d8c0410b61 0x16c408080a1041e 0xa8c4ff8393054a) (w 0x1dbc25542a58272 0x38c0898249054a 0xa9605e80e702fa 0x3a2255c76f0015)))) (q (q (q (w 0x9c0638879040e 0x11bc41a83568b63 0x20941398455008a 0x15d40fe88fd166a) (w 0x12ac031876f13fe 0x9241c981390b62 0x39c0be80e30226 0x2ada089c2a5017a)) (q (w 0x2e3c5cb439383fa 0x12ae25a84ab0d36 0x2e5a0d4c5c10351 0xe4c34481a9094e) (w 0x1dbc2d884ab0016 0xa9408982490c6a 0x5f407380bd01c6 0x14e428e40e38862))) (q (q (w 0x38a073c5750562 0x15d429e40e391d2 0x1c08341138272 0x16a42db417d800a) (w 0xc8c1cb82f506ca 0x242c41187350d96 0x3b41e686451082 0x2f40be871f015a)) (q (w 0x1d42b181390aea 0x95c07186890226 0xa8c39c86348353 0x1162152c1390aea) (w 0x2cbc5398ab909e2 0x41c51e804105e6 0x21840eb432382fa 0x66459787530ad2)))))) (q (q (q (q (q (w 0xc8c004809f0142 0x15a2191c3690d12 0x84c27081d7136a 0x28421b84071352) (w 0xc8c0318107013e 0xf341ff890b009e 0x15d415180ad01da 0xa940be871f0272)) (q (w 0x2f421882570d12 0x29420d4c1a901c6 0x62e00580270316 0x46c076840701b5) (w 0x62c002804d01ae 0x149a06dc0ad0272 0x294448580291492 0x18c033800a8317))) (q (q (w 0x1ffc55f406381b6 0x62c0278b2f0236 0x2b403180090332 0x10c412b863506e6) (w 0x6a407180bd0226 0x464027818a80c7 0x15a206dc0ad04ae 0x664597411393be)) (q (w 0xe4422a82d50012 0x29cc2c384e10b9e 0x84c29383ff07ee 0x277c12b80db040a) (w 0x38c15180bd054a 0x190451b86868233 0x6a403181190caa 0x38c34485750546)))) (q (q (q (w 0x62c210895e80c7 0x1b241b982571266 0x2f421881390aea 0x1542031c06301c6) (w 0x13e414d818b0842 0x84c091411984ae 0xc8e4858aa08353 0x18a1b2c0ad0235)) (q (w 0xac079406391d2 0xc8c16880af0727 0x14e612884ab9216 0xbca29ec09f0db9) (w 0x14e416783671126 0x41c01d8a3d02fa 0x29ca29cc2510a7a 0xbcc59787ff0352))) (q (q (w 0x20c01480ad0316 0xd401d853906e6 0x14f40838a3d0082 0x94407180bd02fa) (w 0x2bc58b408380c6 0x94448583230956 0x12ae0f084c88353 0x12ac19e834106c9)) (q (w 0x62a0d4c1a906ce 0x81406d418b84a2 0xd9419e88751086 0x6a40c58369009e) (w 0x18c12880bd0106 0xa6c52140638862 0x4644508421015a 0xa72031c0bd00c6))))) (q (q (q (q (w 0x18cc15240838272 0x4e415186350f0a 0x38c03180830d12 0x2e1c32c40838862) (w 0x36e12881390aea 0x4e42ba8b930cb1 0x20c06d843104a2 0x269a031c0e300c6)) (q (w 0x4e449b4083975a 0x234269826281b7 0x147c28c83b30562 0x158c2af85750546) (w 0xa8c388408d87aa 0x25ea08cc1390aea 0x1a8413c811901f2 0x2ba423c808d017e))) (q (q (w 0x7240e581cf035e 0x1964207869f01b6 0x86409c85750c6a 0x197c1ea8baa811b) (w 0xa6c46340bf8cc6 0x3e64fd863481b7 0x12e45c780db0d31 0x2fc2e6863501f2)) (q (w 0xa8c31a84b5011a 0x38c344806305fa 0x2345da85750272 0x18c17e86890c6a) (w 0x1414041408d81c6 0x1d4a041c6590d3e 0xa8c2b4887f1186 0x198c1ea81390aea)))) (q (q (q (w 0x1ad205fc0830e56 0x2b452940db8c72 0x1a745cc8a6b0466 0x1d4c29984a70dfe) (w 0x2e7c3628373134e 0x4e415186350aea 0x18d42ba89c10a0a 0x20c05f869f0546)) (q (w 0x18c34480bd011a 0xa8c12f406381c6 0x15d415188108107 0x18e0318430811b) (w 0x18c05fc32d0c69 0x3e60d5806281c7 0xa8c15c821d15f5 0x2bea08cc1390aea))) (q (q (w 0xa0c15c824302f2 0x4e42ba82a301b2 0xa8c15b89a70232 0xe620c5c1390aea) (w 0x170c2e4869908a2 0xae411a888d1296 0xa8c31a81390aea 0x1a6c5c0852b0aba)) (q (w 0x62c32282b70a5a 0xa8c31a81390aea 0x19443d787448317 0xae411987051266) (w 0xfc409c85750546 0x18d41f8818b00be 0x1a645a2869c8317 0x269c0d4c5110a1a)))))))) (q (q (q (q (q (q (q (w 0x72407186450bde 0x38c07c818b03a6 0x2c120d7c63500c6 0x119210ec161111a) (w 0x1c144bd84790b26 0x8d60b082b50466 0x1a6c4a58699043a 0x15d4295852d1702)) (q (w 0x15740e783f10272 0x3e40c58645035e 0xa8c31a806301c6 0x3e603183f10342) (w 0x7f41d5832502e5 0x149c07880ed0026 0x8bc116876f0e0a 0xfc407c80cb04a2))) (q (q (w 0xb5205ec063017a 0x2f434f40f981a6 0x62e1518582817b 0x10e20d0c23905b5) (w 0xf7c1ee85ad06b6 0x15d429d80e712fe 0x39e0d085070272 0x6be1bf8b6b118d)) (q (w 0x1a8401881090219 0x72c12e813901ce 0x73c0e985ef134e 0x6ac32285070342) (w 0x38c05e85150c6a 0x15d43228b7900c6 0xc615180bd0272 0x2de205ec4530fc9)))) (q (q (q (w 0x38e09c85750546 0xc603182710061 0x269c08c81c90351 0x196409c8635175e) (w 0x8d415940e78356 0x1a6411981610b6a 0x1a7435089d50e5a 0x1b843a985330a5e)) (q (w 0x15d432280e70aba 0x6ac02f86590272 0xe41f882a30c6a 0xe605f869f07e2) (w 0x2fe12481f31149 0xe6018803900c5 0x6ac32284bb030d 0x1a6406981ae81cf))) (q (q (w 0x58402586210392 0x9d42da82770106 0x157c09c82a301b2 0x6ac02f86450aba) (w 0x14bc35085330d3a 0x15d432c864516f2 0x18d407385150272 0x2fc34e404b8546)) (q (w 0x18d40d5808d0a02 0x18c01880390096 0x2362af818a8107 0x17bc024837901f1) (w 0x7240e9846911a2 0x1a8402f84a7011a 0x14cc29781ab0d3a 0x32c04187530cb2))))) (q (q (q (q (w 0xc401c85150096 0x18d42ba813900c6 0x2e72018c6970546 0x156438840398e66) (w 0x98c4a981b88093 0x18e17583ca8097 0x1ac2041c3051269 0x1a44349408d9616)) (q (w 0x5b400540d39706 0x95c39740e788aa 0x466254886281f3 0x228a0c3cb7d0d41) (w 0x8e4342418b83de 0x144432141a18c82 0x1ab208bc1170d1a 0x6a63b5868d0a16))) (q (q (w 0x2b120d7c4a910e9 0x80c26f41cf831a 0x20e23f8082843b 0x9ba11ac9090645) (w 0x90e2718b350142 0x912018c0310cd5 0xfc449a425f8b3a 0x9c62bd826c84c7)) (q (w 0xc8a041c2630105 0x4b430d4263916a 0xa761dd885e8507 0xfdc48587a1035d) (w 0x14342848648854b 0xac4567864c8563 0x1aca159c7c10563 0xb6e56686610a6a)))) (q (q (q (w 0x1a7a17ec5c10565 0xc9656483058ae2 0xbf634b82fd0062 0xacc29585310d6d) (w 0x222c35d42b385fa 0x18d458382b30d66 0x1a5a158c2fd0562 0xbf415882b38f1a)) (q (w 0x15a428686448563 0x18d4583869b0a62 0xcb614588ca85fb 0x6e217ec2fd0d39) (w 0x1ad21adc2d7136e 0x1a7a1b2c6b71592 0xc9417e43699592 0x20c3a543258062))) (q (q (w 0xbf41588459064a 0x2c1c5d940838d2e 0xc456486e90c6a 0xbf61ea83b48563) (w 0x1ad4342863916d1 0x1d8c2b8874f02c2 0x2c1c0188ac90562 0x94c56f42b18c6a)) (q (w 0xde60c687f8864b 0x18a1ccc2970061 0x13840fc800b0192 0xc741f780470716) (w 0x153c19e8055084a 0x50c0cd84f50aa2 0x40c1cc83250296 0x52c038879d0dce)))))) (q (q (q (q (q (w 0xc456483250286 0x18e15880830c6a 0x32634f85070c89 0x4dc2f143998f3a) (w 0x1d4c03143ab825a 0xd7c1ad886880c7 0x15c434286390bf2 0x2c1c564863513ae)) (q (w 0x14dc2b883650c6a 0xc540e884a486b7 0xf9424681b504f6 0x18e42fc80f7158a) (w 0x155433186850c56 0x112c564863513ae 0xc940a1814b06b6 0xac4031857106ca))) (q (q (w 0x14dc31a8b070062 0x20c146818080c7 0x137a031c03100c6 0x115213dc4f1040a) (w 0x964162827b1662 0x81410984de84f7 0xc563738bb28563 0xd6e1e283b901d9)) (q (w 0xd6c34483ab0de1 0x814109821109c2 0xb1416481df0dda 0xc4041827b00c6) (w 0x115213dc03104a6 0x20ac52c43dd88fe 0x149c1e6843b14ae 0x52c0a1812509e2)))) (q (q (q (w 0x9ec031808304b2 0x1d4c1cc427b8062 0x18c3c6863504f6 0x14d4296866480c7) (w 0xe66144818084f7 0x61c2b443df8062 0x194428386bc87cb 0x18c1ef8082881f)) (q (w 0x1bac39540638d2e 0xf7e06985688107 0xc4031824d1439 0x13d4448855088a3) (w 0x2a246c0d308cb 0x11c1d2839f10ba 0xcf402a831d084a 0x7c410485510a9e))) (q (q (w 0x32c4528103045e 0x15c43758662808f 0x15a423282da80ab 0x66c02a8047091a) (w 0x1a6c22881c9057e 0x9344198b071592 0xc940a5807113ae 0x11e018863500c6)) (q (w 0x206202ac0cb10cd 0x81450c419b8296 0x18c12682c90586 0x11ac158431d8062) (w 0x253c1ef89e716ea 0xf7e13d8635160e 0xc741ef82051149 0x93416180470d36))))) (q (q (q (q (w 0x273a18ec03100c6 0xd943328a19031a 0x15542b8856d0e96 0xb241618275063a) (w 0x18c12680470c6a 0x32c218431d8062 0xc740cd82bf0452 0x8a60188063049a)) (q (w 0x7cc3928a730351 0x20a1efca190412 0x9ec2b483df00aa 0x18d44eb8b070d36) (w 0xd94375866480ab 0x275c02a85710ada 0xc740e48229058a 0x18c12686350336))) (q (q (w 0x12a023c0470062 0xa340c5404b831a 0x20e14482c280ab 0x11c0188a8f00c5) (w 0x9d44b186ea808f 0x17c402e85350096 0x196a025c24d0336 0xc431a804b151e)) (q (w 0x18c023867d0d4a 0xc406e8635160e 0x1b945398116808f 0x1d2c539808c8097) (w 0x20c42fd405d8ada 0x2c2c5af86b080c7 0x15a429785330d76 0x1992031c06306be)))) (q (q (q (w 0x2362f4861913d6 0xeac1d7804b00c6 0x12e16282c90426 0x26d4031c0c90ad1) (w 0x1a24392835b09c2 0x84410282130096 0x18d40cd89d70dda 0xb1402383250c5e)) (q (w 0x174344404b8062 0x15b43a58a570e4a 0x66c4eb82130096 0xc416283250c6a) (w 0x1a0c5af867e8097 0x18745a381e716fe 0x18d432a86410d0e 0x12ec025405d8392))) (q (q (w 0x275c16486ed00ba 0xc9431786350336 0x6da025c031008e 0x3dc133826503ca) (w 0x12ec29786ed0c46 0x19f4323865b0d52 0x66c4eb83250096 0xb1413a862f0c6a)) (q (w 0x12e01882c90392 0x75c08b84530561 0x75e5d686588317 0xcc44e641e58ad2) (w 0x154c2a784fd084a 0x129c50e81c9057e 0x298a114c63513ae 0x1aec158886908a6))))))) (q (q (q (q (q (q (w 0x14cc34385fb14ae 0x23432a42658a5e 0x1a240c5856904ca 0x1c940eb8062811b) (w 0x50c0928213011a 0x18bc2b4408d8296 0x179c28385f88317 0x295c1af827f1606)) (q (w 0x15a432c843914b2 0xb0c02e81d7141e 0x18d44eb8125011a 0x12c0a1814b0452) (w 0x17601880470c5e 0x84c53187250d11 0x236161878b08fe 0x5ec17d85850049))) (q (q (w 0x6d40db81a3001a 0x2340e4807700f2 0x1a1c2fd8a5710d2 0x8a402e856d0e96) (w 0x50c092804701b2 0x18d4025814b13ae 0x153a006c0310c5e 0x114c14b86830f02)) (q (w 0x19542538a6d0896 0xcac0d28b20804b 0x99c21c84370736 0x9fc20885430a8a) (w 0x17b433f80250d0e 0x1954320861d13ba 0x157c2b184bb0972 0x11c244800d0ab2)))) (q (q (q (w 0x12c0a58143024a 0x1a5c018862f0c6a 0x14cc29786ba801b 0x19942958660804b) (w 0x94c0064025804a 0x52c44e400d8062 0x17612980828097 0x11fc24282f104dd)) (q (w 0xfc41448209143e 0x20bc21887250e0a 0x10d42b88a0080ef 0xac07783cd086e) (w 0x109408082cf151a 0x824092826f050e 0x1a5c50f84fd042a 0x154c2a782c5080e))) (q (q (w 0x20bc025828d094e 0xc4023800d00ee 0x6ac25d806280f3 0x26d40fb896c8107) (w 0x10c44eb80830abe 0x1dc03c82890e96 0x34025805d0392 0x94c018862f0c6a)) (q (w 0x2294218400d8062 0xc4006824d040a 0x1a1c5a3861c80bb 0x275c0db84bb0caa) (w 0x8bc0f1815b1392 0x18d421880cb114a 0x52c40180470c62 0x17416181c9058a))))) (q (q (q (q (w 0xbdc018800d049a 0x36018800d049a 0x149c1e6878d086d 0x1a244558213024a) (w 0x50c5078125085e 0x18b2023c00d0062 0x17633286b706f2 0x94c01880470591)) (q (w 0x11e34b8031052e 0x15b41098b4f1155 0x1bb450783ab00ba 0xa5c13a87530d12) (w 0xaec006842f0c6a 0x1a5c018804703be 0x1762178314808f 0x198c35a8ae70bf1))) (q (q (w 0x12d434d40778ae2 0x77c03b805d00f3 0x18bc31a8b590392 0x340188ac9008e) (w 0x96446e405d8d2e 0x10bc34482c3058e 0x20e217811280ef 0xd943328ae70bf5)) (q (w 0x77c04185710ada 0x283c3a980770392 0x17434b80790dda 0x34018862f0c6a) (w 0xf45974047808e 0x13d42128457062e 0x1e8437f8a6d0dda 0xa5c2a9854f0752)))) (q (q (q (w 0x75c041403d894e 0x1bb4018405d8f1a 0xc8c0d7845680ef 0x13ec27882350f42) (w 0x66c1d588ab0c6e 0x17425c842f0d12 0x34023803d00ee 0x94c018862f0c6a)) (q (w 0x2252023c6970062 0x62a02ec5ef026e 0x170203bcac90dce 0x17203bc0770732) (w 0x1dc0258791080e 0x11c006842f1592 0xc456483050062 0x1a5c006842f0d12))) (q (q (w 0xaa02ec63500f2 0x1c7c21280ef059e 0x9bc27e8215050e 0x24e44e4854f04a6) (w 0x10bc0258791094e 0x1741968ac9051a 0x12e0238031001a 0x10bc44e800f0d11)) (q (w 0xc4023804b001a 0x37401e8bb2801f 0x2b242178297091a 0xc4006800f049a) (w 0x7bc0638260808f 0xa5c023876f0816 0xc14018800f049a 0x402023c0311592)))))) (q (q (q (q (q (w 0x1dbc025c26f0e66 0x20cc14b803d1392 0x11c25a869b049a 0xc4007800d0c6a) (w 0x9fc581403d8d2e 0x75c32c86210d42 0x11e126819b0756 0x1bb402389491139)) (q (w 0xeac44a8688808f 0x283c126819b008e 0xc4217800f0dda 0xf43c6800d007a) (w 0x4cc301400d8d2e 0x14cc34e400f8272 0x93c55e40318cb2 0x11e0a38a6e807b))) (q (q (w 0x17619483970825 0x21b421d843706c6 0x42434f80470bde 0x1a2c14c85370d12) (w 0x182421981ad001a 0x10cc0d6800d007a 0x494537403d885e 0xf614c803d00ef)) (q (w 0x1e634f85050d11 0x9bc3998a810459 0x4b42fe408383de 0x77c0a9408d8266) (w 0x91c089c2c50586 0x10cc0d6800d052e 0xf6335803d02f7 0x62e30283e10d09)))) (q (q (q (w 0x210c22c83c908e1 0x12fc10484f5045a 0x66e2a985511182 0xd7c2fc83e10bc1) (w 0x68e21b84390316 0x12342b4805505b5 0x1544460819b09ea 0x3456481a3080e)) (q (w 0xb140a38433035a 0xab412382990586 0x101c0d1405582f6 0x19fc4608ac9118e) (w 0x12e425d8b071742 0x10cc0d6800d00aa 0xa6403b817b0532 0x101c413405582f6))) (q (q (w 0x83c12585510cea 0x15400786030416 0x10cc0d6800d007a 0xb6c39d856880ef) (w 0x230427c84f515f2 0x5ee21b84070aa2 0xf341f089550ce9 0x180c156829b02f6)) (q (w 0xf402a800f0eba 0x1dc21981ad001a 0x19c407b81ce80ef 0x9d414888c10ca6) (w 0x1d7421b817b080e 0x3400780770c36 0xf402a8433035a 0x92c4aa4077855a))))) (q (q (q (q (w 0xf341f0867502f7 0xf402a860300ee 0xf621981ad001a 0x1af202ac5050d3d) (w 0x19e203bc61507c2 0x11c2fc419b8356 0x1f841048846808f 0x66a0d2c3cd10f6)) (q (w 0x14143d5419b910a 0x11e1af80470bd2 0xb8427380010711 0x15a42dc84b908f6) (w 0x14bc1da85c70b66 0x2c342c880b7059a 0x195443683630a0a 0x11c2f686850c0a))) (q (q (w 0x10cc0d6800d13f2 0x51c0cd84090652 0x68c21d8a57058a 0x10cc0d6800d13f2) (w 0x11e1628147024a 0x66e0cd81a50875 0x143c2788a730be5 0x14bc45985690bee)) (q (w 0x68e25d835f0bd2 0x1d9c341815b14f1 0x8c05341af9166 0xed417080238002) (w 0x169c0d785630972 0xd8c2d280b70b16 0x17b430286550242 0xca452b84090346)))) (q (q (q (w 0x340e4843b086e 0x66c0d28433035a 0x51c08489d7008e 0x91c16182c5024a) (w 0x143c2788636808f 0x29e45985690d3a 0x158c25c82e10769 0x15a405380548337)) (q (w 0x16942d380230336 0x162c19483630812 0x2dc090843b086e 0x19642f7868907ae) (w 0x10bc35081d70c12 0x4240a38047068a 0x49421981ad001a 0x91c0898247058a))) (q (q (w 0x8e21981ad001a 0x7bc48d80fd0071 0xf5c34a40478106 0x11c01140558c2a) (w 0x11e0a388cc8047 0x10c2011c2470045 0x84c116887b077e 0x20e0118433040a)) (q (w 0x6b400689f91405 0x20c01182950866 0x283c420887a8107 0x84c5078a970866) (w 0x10cc0d6800d052a 0x20e041842f0046 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854087524358),(6,15033811097),(7,105563317608481),(17,623980117407428065228692635695),(18,138554706968699),(24,16241868923),(28,6936818046012461826194),(30,9334876730404096180271),(31,129207784038539),(35,106115489833105),(36,274842336053589672308068581402),(37,846779546229506194),(40,11677851755),(42,9298122867041077305433),(43,12214788183),(46,4575211410680483217436),(49,9150404786069051392062),(56,113261375783055),(57,117659959230615),(59,9298275989428407902297),(60,16644751479),(65,5111645120592724890738820896907296),(66,62871780364736984255660168),(70,85772108308513),(94,8966176092743296925831),(95,133605092679833),(100,16644489335),(105,136355683942519),(106,1099011912359174291),(109,9150639005139001606187),(110,1581119),(113,544988885588344887),(115,8634098644228005576842),(124,136905506881689),(125,563013179299782685),(129,12483526811),(130,1135043459901522039),(133,1116992773615968284),(134,4575067281746028724252),(137,8265010643116403949720),(139,126458199982199),(140,129206375022737),(157,4722659249284238778385),(158,563003285641371677),(159,4464548950739855573017),(172,27112341544),(189,139104932790455),(190,12483518599),(192,1094503364929478830),(195,16913350779),(197,9150512885652569923662),(199,3947814924598514958342),(208,9150512902143969075257),(212,133056343752823),(213,1761358),(216,824242854582960266),(234,12550824050),(235,16912957563),(242,9297996753056968851518),(245,1040432681274704047),(250,103366643630227),(270,134156727894201),(287,1121523313359126711),(289,8966135550998989988018),(303,4427506839405478608920),(305,1121515068162769049),(312,465521978325794411181817249814),(321,864776896872185889),(323,10470252679),(334,1121529912442151063),(338,9187537021627946098841),(344,16309305533),(345,16913268865),(358,220457719136328),(370,7674777890850203615367),(377,69520909405732027682111622),(380,891353100413989290788501389350),(382,4464643543925894201366),(384,549472143847800858),(386,16644055137),(389,136903694885065),(390,13490323593),(391,75264635291046463315312792),(409,129207784546474),(410,123158188392481),(413,47832514355250),(419,7600761188634916823101),(423,127557241987248),(429,7933050312382290796692),(430,14362787863),(432,5132031524109598011797585925701664),(436,16980123768),(438,116562259992721),(443,123709286916241),(446,96768768532615),(447,127007083331729),(449,8265100726655300206736),(457,534850550051387489403224064134),(469,85771571437601),(477,14564352151),(494,136904903041251),(497,136903762043084),(498,9298212925839082635326),(501,1013429225385042039),(503,119311441690777),(506,123709622419609),(517,102816619372694),(519,1135043457754038391),(531,138553499295900),(532,133605831188693),(551,2474736255223905876487703399579688),(564,139103993200816),(566,8928800659505318387774),(569,1094503917638443174),(574,130306960687304),(593,1040445325188653191),(594,558506282278289448),(616,37178785865093753489162280),(628,8965959894120512241802),(639,74962440810703444522991823),(651,316950433490470847659435851833),(671,7600635072452858478609),(675,995398333932773533),(678,139104932954337),(699,14757976291497346859072),(700,797205857883873312),(702,4206118885624664883218),(703,26038599720),(704,27447885864),(708,16241320023),(710,26374144040),(711,26911014952),(714,4243233079294842822703),(716,3186995),(720,932341341542989959),(721,544971292731129894),(725,3318087),(727,224306009833544),(734,436896997308817433),(735,531472590289027127),(736,16242262139),(741,472934040799117352),(743,1099011914909532372),(746,136904701313203),(748,121509995192496),(749,128654538793115),(750,6936818042712114741386),(751,562985691509030944),(767,1116992773347090489),(771,117657945169943),(788,8929061886975671803965),(797,1135013220848730158),(798,8633913996085943459883),(837,1117015867252736089),(839,1053959968803962939),(863,14832836817),(864,4058562945784431853585),(867,1094503917638443206),(870,4353827965996921970713),(871,100615380738099),(872,1058448728514674830),(873,33249260347934903160397866),(874,828762948495417479),(875,1094478076094898346),(876,85766269542459),(877,47152829624221472058179616),(879,12886392895),(881,136354878636151),(882,136351656632407),(883,136353804632183),(884,136354878374007),(886,12953297049),(887,127558450053296),(889,1094477525801844870),(890,129207850967159),(891,136355079839911),(892,133605831123122),(893,38690238206454625577926688),(894,563003284097818680),(895,139103993397456),(896,136905037242544),(897,1044962122311065775),(899,1139547611231568050),(901,136905573990601),(902,4722659249834732945440),(903,102814874558598),(905,138553499058305),(906,15033958529),(908,139103322218696),(909,1040432131049119914),(910,73144365797542076705194006),(912,1040432131183337622),(913,1116998270905163831),(914,1121530462063755417),(915,9150593972441799458873),(916,1117015867252465760),(917,1117010367815278650),(918,1139547611231617208),(919,136905506881720),(920,1139516821147631770),(921,103366643826827),(922,48384350765111),(923,1062978718233223343),(926,1116998272918937664),(927,106115490054319),(928,1139547611231699122),(929,1094504467595583658),(930,1135044010932404326),(931,1139547611231748312),(932,1121524414682021974),(933,138555109933185),(934,136354475802753),(935,1117015865105063990),(936,106115154436262),(937,15704998011),(938,1044962120432017583),(939,1040432130981970062),(940,1134992872366907451),(941,842269348726947979),(942,927847088032440384),(943,576496490189815840),(944,1035945575864721494),(945,1117019166458519654),(947,495422350444249102),(948,136355281420464),(950,106115422937258),(952,14564270256),(953,1053965469784858720),(954,4612231017210057261081),(955,36574359866791184122036249),(956,4611978786491785805853),(957,38690090871222504845148185),(958,517946946456313882),(959,126456051392551),(961,12550873242),(963,1135044011000389808),(964,6161744005855072501830),(965,1135044010865787056),(966,16912490593),(967,38690238463192243689455676),(968,1139539913106530491),(969,6604465837232668205078),(971,100065759387671),(972,571996609764109536384279568406),(973,6530723898583773806624),(975,38690090871222504912248857),(976,14228791503),(977,129207784136843),(978,38690090632502035633012768),(979,139103993348266),(980,38688024583653332080656413),(982,139104597401820),(984,531455546046693401),(985,545000429789265945),(986,16980476124),(987,139104597278913),(988,129757875929289),(990,9298248997517256466510),(991,1139544860908855483),(993,127008761307337),(994,7084252354570109820987),(995,121510599155912),(996,1117022465396703432),(997,136904298930380),(998,16712007896),(999,33248374904215516744073233),(1000,35667370430758769427669039),(1001,12953452704),(1002,15101231313),(1003,1094477526070509718),(1004,1094477526070542490),(1005,139104060407869),(1006,139103993274572),(1007,1139547611231781084),(1008,1121523865061171383),(1009,977398780709625990),(1011,4538335941879778517017),(1013,316948317427416042752398835737),(1014,995365892903338016),(1015,1094498968359362743),(1016,101167351906451),(1017,563016481593212990),(1018,4612235522460495913022),(1019,1099011915513651410),(1020,549472143847800861),(1021,9187491964738736619695),(1022,4464404833902378024992),(1023,9298280538115193675984),(1024,136904701509808),(1026,515019630702589490791522238489),(1027,16443203754),(1028,139104060137655),(1029,531478088182710297),(1030,702645114417455128),(1031,70427603630808318149271692),(1032,4722915986900672561199),(1033,4722915988552020713534),(1034,1099011914909311159),(1035,16309305554),(1036,106115221422225),(1037,4353827965996116664345),(1038,680108420825276486),(1039,102815746965565),(1040,1121530463943147736),(1042,8966176068551893532811),(1044,70424282919606135317782607),(1045,4722929486155286315037),(1046,4722915986902283313214),(1050,941322697374924832),(1051,1121530463540412625),(1052,8375353294700285845574),(1053,1121530462130856089),(1054,4722911482202070376473),(1055,123708011675801),(1057,1035929081647349934),(1058,531473140380385305),(1059,9187527993535688491185),(1060,136905573990593),(1061,950360688727310483),(1062,8523413676186859257991),(1063,8670987639222433071242),(1064,1139547611298758872),(1065,73450914556265487358607560),(1066,8560329705974331457736),(1067,1040455772629418119),(1068,136905574113496),(1069,8523413684433464967302),(1071,136905506832567),(1074,576514084792107033),(1075,455617248347785962607578832910),(1077,35667370430758769427931215),(1078,66526292623385),(1079,1062978719843991756),(1080,106114683740217),(1081,133606435250386),(1082,136905037242576),(1083,4722659247085215547417),(1084,101167352135815),(1085,1121530462130938039),(1086,531455546046693398),(1087,436899747295928352),(1088,48384350666807),(1089,1135035764461666505),(1091,100617059221639),(1092,66497229585940075653529739),(1095,1121529913381945557),(1099,106115422945440),(1100,136905507012792),(1101,71334297779294275073671200),(1102,106115422748825),(1105,1053945679448522926),(1108,1121529913382019285),(1110,9335142501613433372873),(1111,792729753094414482),(1114,136903694917816),(1115,139104597278905),(1117,616559428347356915480281186364),(1118,1062978719844114637),(1119,436899747295928349),(1120,16980467932),(1122,139103053611165),(1124,139104597409949),(1127,15839338695),(1128,15839338672),(1129,100617260572822),(1130,1094504467595583690),(1131,1139544311555875029),(1132,139104530219186),(1133,139104530219191),(1135,127008761258150),(1136,1139516821147566234),(1137,6825871803763126665248),(1138,1103508364825346222),(1139,8966180598543021744334),(1141,12550750362),(1142,139103993274569),(1143,139104530219195),(1144,846779546028187787),(1145,1058449279075721355),(1146,139104530301116),(1147,139104530292924),(1148,16980345037),(1149,576527830432464961),(1150,1094477526137757862),(1151,1121502422705299632),(1152,1044962122311057582),(1153,139104597278925),(1154,12282282134),(1155,136905573728345),(1156,129207784562893),(1157,136903761952921),(1158,1121502421899804825),(1159,16711999704),(1160,1121525515402617049),(1161,1121523865061171353),(1162,139104597278907),(1163,139104932823227),(1164,136905506881719),(1166,842274297670328455),(1167,136905506881737),(1168,1094478076094898330),(1169,134156727763131),(1170,136905506832571),(1171,136905507004632),(1172,16980476089),(1173,8966153550553824026798),(1174,1058462474557808840),(1175,134704336044232),(1179,1134942844185083936),(1181,1008927826257715356),(1182,1139516821147631786),(1183,1121502422705299616),(1185,109962371137673),(1186,1121515067424571552),(1187,134156727763091),(1190,1044962121035997319),(1192,8965964399367460831366),(1194,139104932790456),(1195,136905574121665),(1196,139104530170044),(1197,1044956623813607624),(1198,9187523502581115920545),(1200,1139531664957341856),(1202,136904768463032),(1203,116009685147786),(1204,1053955574717079606),(1205,1062978718233125003),(1206,465521978620906287563681423374),(1207,4612235521359776063517),(1208,1139547611231740120),(1209,1058448728716075162),(1210,1094503917571096746),(1211,4722803379867624931353),(1214,123709890822301),(1216,71032952214041143761485966),(1217,8744693553474032943246),(1218,133605831155925),(1219,792729752825897095),(1220,71031845175179849388621963),(1221,96218677125262),(1223,8670911078028834889870),(1224,119311374639250),(1225,8486322025257252274310),(1226,139104597278899),(1227,8633913992245169733770),(1228,139104597278877),(1229,96218408689806),(1230,136905037045961),(1231,133603280773290),(1232,1058470171071824010),(1233,128106460790951),(1237,136905506963643),(1238,16712015974),(1239,9150621009984228008136),(1240,544755278406032920444406988938),(1241,136904701427878),(1242,16913416315),(1244,6161707950666083065870),(1245,98416425255046),(1246,102816082509963),(1247,1040432681274695830),(1249,1040450824827379878),(1251,9335151502765642449052),(1252,139103993036979),(1253,127008760782983),(1256,126457662529583),(1257,968374537145409671),(1259,113259361722383),(1260,544988887132012576),(1261,10201341985),(1263,14362787959),(1264,12483739711),(1265,846779546095444138),(1266,824256600088977543),(1267,138554170474672),(1268,4722803382616336891921),(1270,8523413693231168536710),(1271,1094503917571063974),(1272,8486466149785069477952),(1273,12550873258),(1274,121510397894802),(1275,9003105604190109843602),(1276,136349643186265),(1278,71334297747769077682077728),(1279,138548934877277),(1282,1139547611231781052),(1283,8670987641421523443850),(1284,869298094726267040),(1285,106115422830752),(1286,1008923976020402319),(1287,138553498763357),(1288,123709286932626),(1289,819720009273761862),(1290,1040455770549117063),(1291,828762948562706567),(1293,1139540462124204220),(1295,16443203723),(1296,1053944579198673062),(1297,1139516821147680944),(1298,1135035764461805769),(1299,139104932954299),(1300,1139547610023690457),(1301,139104597401788),(1302,62264992867876677941059626),(1303,9003105586046356045980),(1304,139101174423728),(1305,14228791441),(1306,7896161342680993431751),(1308,1067482319941329108),(1311,134702523932838),(1312,96768768655499),(1313,76472675504782428916056208),(1314,106115490046128),(1315,134705946517679),(1317,74961296842296065633665086),(1318,563017027590438941),(1319,7969822190145430036616),(1321,74961998034774437586477204),(1322,1008925627905581208),(1325,130305752514731),(1326,9298276036165035147440),(1327,114912791191690),(1328,106115154436246),(1329,9298194954321929101383),(1330,101167351849095),(1331,1094498966211616915),(1332,1099011914909589718),(1334,1062978719843827886),(1335,106115490046112),(1336,1089999768255258822),(1337,136905574113464),(1338,101167352037523),(1339,1121523862913605782),(1342,106115422937263),(1343,129757473013921),(1344,85772310077578),(1345,914334090999971996),(1346,8265136729060617158800),(1347,1491007),(1348,941366132379713688),(1349,130302598029450),(1350,846779546229465235),(1351,1053948428227633326),(1352,1058449279075877039),(1354,1094477526137757831),(1356,136901748514982),(1357,1139544861781229745),(1358,8634121186418619629703),(1359,136904701575352),(1361,932341891634348167),(1362,1121523863114940586),(1363,102816686727303),(1364,842270998262898835),(1365,828762948696760467),(1366,968375087236792467),(1367,1040432681274720431),(1368,4722911471757045719072),(1370,136904701567127),(1372,1121523315976356014),(1373,37783433413509929845137437),(1376,10469466139),(1377,1139547611231748280),(1379,102266795712559),(1380,16980582593),(1381,1139544861982597307),(1384,4243030392569445408790),(1385,4501550554418611232830),(1386,66498447197151379519078544),(1387,8633913992795529732231),(1388,117659959230487),(1389,123154966257689),(1391,139101174431904),(1392,4058747597217511890958),(1393,4058549434985549742097),(1394,4501550554418611232827),(1395,481917598943272977),(1396,127557241798801),(1397,4353823448651654422566),(1398,549472143847866394),(1399,6309281903255759478822),(1400,797207507151323168),(1401,4722659250934311739417),(1403,118207768879242),(1405,43433930907686),(1406,70730646526257543546126383),(1408,4722659247634904252433),(1409,5050775591933961418683076454088736),(1411,128656685785135),(1412,1099011913835569335),(1413,463918595744325646),(1415,1837537373954220104),(1416,828762947891437703),(1417,1040455772629491847),(1418,842259452384067718),(1420,1058442681200525451),(1421,932341891634380939),(1422,8523413693231168536719),(1423,70729798237268071574225031),(1426,4612181471015610048567),(1427,1121530462734844057),(1428,562985691509096480),(1429,8671019180364488376496),(1430,576527830432464955),(1431,129206509478058),(1432,136905507004600),(1433,954875281457422473),(1434,1094498968627724434),(1435,4612230989720387510304),(1436,9298212982471246872743),(1437,126456052375695),(1438,106115557097632),(1439,1053959967998656591),(1440,12953444512),(1441,136905506881729),(1443,68723436568605),(1444,12953477295),(1445,8523413689380864647334),(1446,3578961118364319481888),(1448,139104530170013),(1449,1121520016502104240),(1450,139103993299061),(1451,1139547611231649980),(1454,121510599196848),(1456,549472143847866410),(1457,4501523500931586908202),(1458,123708011577489),(1459,136902151209120),(1460,4058639514674678546470),(1461,139104127451336),(1462,139103321989273),(1463,127558450012336),(1464,436884902144081976),(1465,73450914551752541345202310),(1466,12685074598),(1467,921066079429888123372256952376),(1469,1089999766509469807),(1476,16980484202),(1477,69823804974949733793915014),(1478,136345952133207),(1480,4722911454162376327200),(1482,1139547061072363626),(1485,139103993299132),(1488,1139541011677962287),(1491,9150404794861318774800),(1492,5313238807313142898720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a053ca890991 0xa540464083848e 0x10cc0d6800d0106 0x4cc2f040238046) (w 0x143c34c4083826e 0x141430f41218d12 0xab4011419b8c56 0x100a011c03d0cd6)) (q (w 0x129c536403d89f6 0x69600a87d68347 0x14fa0d7c2af0045 0x108a0e7c5ef13f2) (w 0x140c3314229866e 0x6345b442358cba 0x140428186ac849b 0x99628486b884c3))) (q (q (w 0x198c35e8b470c55 0x19940c686b684cf 0x98413286ae84f7 0x996347865684c3) (w 0x17e2126c15b0499 0x11fc3f042bb95c6 0x741e087e2857f 0xbc606187f085b7)) (q (w 0xbde30083d70cad 0xbee2fe83d70c3d 0x9a210cc2190f2d 0x92c53b4269854e) (w 0xc7604d8a8c862b 0x1dea191c51315d5 0xa7c57943258a0a 0xca62838776853f)))) (q (q (q (w 0x2c02195c2d116a5 0x15c428e432d826a 0xd8e25d81b486bf 0x147a1b2c56b0a35) (w 0x15b458143798a06 0xc8e15583228713 0xc2a1cbc2a715a1 0x15cc5c843098612)) (q (w 0xe661518b708617 0x1221e0c2ad1021 0xb441c140498ace 0xf7e1238ade8707) (w 0x102630a8a631089 0x104630785350c01 0xafa209c3db0fd5 0x4bc30444359222))) (q (q (w 0x4bc2f144398bde 0x1492228c80d024e 0x93c1028213108e 0x11ee16e869888cb) (w 0x1da204dc09b01a1 0x12dc33e448994ba 0x12dc343448d8d46 0xae186802a8957)) (q (w 0xf6c186c4090d29 0x12d65a086348813 0x149635483d50d29 0x14ae34c84b10d35) (w 0x135a296c1270c45 0x7244dc44e789ce 0x14c6259867e8a5f 0x1a92255c4ab0d61))))) (q (q (q (q (w 0x2ab2299c65b0a6a 0x18458c453983fe 0x5ce0b987d680c3 0x194a29dc2410df9) (w 0x2cd229ec2a70546 0xe2c270453f83fa 0x64c0fd82728a87 0xa0e09c82828af7)) (q (w 0xec22c1c1390cd5 0x2a2c2c66713e2 0x55c08e457b8af6 0x197425b86548b0f) (w 0x28e051884a8b17 0x199a2c8c2091329 0x14c4355459393e2 0x12c425b86808a63))) (q (q (w 0x55c56a44b18a62 0x14f629e85688a63 0x126a04fc09f14cd 0x10a4211459d894e) (w 0x169e0eb8b2c8b4b 0x16a615a86cf15d9 0x2c7a2d6c16d10ad 0x6744f945b182ce)) (q (w 0x16d614286188b67 0x13cc2a145b784f2 0x150e2ef865489e7 0x264a2dcc5ff0571) (w 0x8dc37d45bb8322 0x171e253886e8b87 0x178a2e4c7230c7d 0x8a22e6c1350256)))) (q (q (q (w 0x2b6c30543838706 0x4c430540838106 0x17a609586208bc7 0x17de30d81270c05) (w 0x108a2fec1310bf9 0x19c230bc2cf05a2 0x19ea30fc6670966 0x1a5a317c69b0966)) (q (w 0x2882318c1ab1752 0x18de0ee863382d2 0x145e21b85170731 0x1a5a31cc1dd0019) (w 0xcf42d246578b06 0x22ea2d2c8e708a6 0x17621ccc3990466 0xe6434f45d9866e))) (q (q (w 0x19ac2c182790a2e 0x9740eb84070d2e 0x19ba1ccc42b0e26 0x1a6233fc667096e) (w 0x76c3194681896e 0x8a2319c1af0c6a 0x26ba114c7ff111e 0xb04397468d866e)) (q (w 0x1382348c5d90d1f 0x108c1cf83a91692 0x18d40ed86938bb2 0x1aaa356cb070d57) (w 0x1aae35685a513a2 0x18cc064825d0b4d 0x108a2d3c69704ba 0x115421486338d1a)))))) (q (q (q (q (q (w 0x203a214c6170b4e 0x77c0a384cd121a 0x51e19f833d066e 0x15a419fc5110c89) (w 0x10a411486991232 0x10a612e81d7054e 0x75c15388130d3d 0x15b421485a50d32)) (q (w 0x10ac1cc86ab0d2e 0x14443fa44cd84ba 0x1a6426689190c8a 0x1a5c2b684290b4a) (w 0x75c15383990d56 0xe66350842b04ba 0x10da214c12b0bf9 0xcd431844cd801e))) (q (q (w 0x1afc2038b5d03ba 0x185c202800d0e96 0x1bb41cc83a5087a 0x10f430b8427080a) (w 0x1372288c399074a 0x1ffc26284550a42 0x108c19e83b90d7e 0x14441cc83a5087a)) (q (w 0x1a8c59286468b4f 0x7cc266866d091a 0x101c262852109c2 0x1c4c35f843d079a) (w 0x169c2d2851107e2 0x10f4211833d0772 0x28b21f8c399074a 0x7240ed863513a2)))) (q (q (q (w 0x51e153814716ba 0xfc219fc33f0d31 0x169424d8185028e 0x1f1c19e85110b4e) (w 0x109c30b84230d7e 0x1a841cc83a5087a 0x199c09a85ec828f 0x1a7c2b9866a8733)) (q (w 0xc2e185864487e3 0x123634b89f9086d 0xa0c336812b0c45 0x133647189be8507) (w 0x2342288c1dd06fd 0x2fc064452183ba 0x9dc09f8609165a 0x9743a982a70c42))) (q (q (w 0x12cc21586970d3e 0x1d4c572413f8d36 0x10ac34b869f04ba 0x18d22d3c69b0966) (w 0xa9c3aa8475049a 0x1a6417384810966 0x23142d380c90a06 0x1a7c335869b027e)) (q (w 0x51c215874d0cf6 0x93625388d0827f 0x114c19e88d70849 0x2bc412645fd91ce) (w 0x1c6420e862104ee 0x51c335869707e2 0xb3c49d43f1827e 0x129c41a87c88c63))))) (q (q (q (q (w 0x17f42198631080e 0x10cc3a681470866 0x129c27a88c88d57 0x51c09f83f10d56) (w 0x1486253852087e3 0x32355c42b0d2d 0xb54355800f0a42 0xcd41418421083e)) (q (w 0x51c09f83f10856 0x148c2428718827f 0x25c422a821c87e3 0x51c09f84ed0e5a) (w 0x1cb42538928843b 0x4fe0a3813f043a 0xa9c34f80c915a5 0x107e1828696843b))) (q (q (w 0x148633e85710d09 0x63406d85710d49 0x13ca356c25d0c6a 0x76c2ec84251692) (w 0x87434b46b38856 0x10ac3598635160e 0x51c09f825d0ea6 0x1f2414b8a1a843b)) (q (w 0x4fc10e85fd094e 0x8762158631028e 0x23dc33d80c90b4d 0x4fc0a3821d0532) (w 0x169e0ed8a30843b 0x18d434b841f035d 0x4fc21581470b4e 0xa6447b421d843a)))) (q (q (q (w 0x87427688488d67 0x1c6209fc147027e 0x17f4346421d87ce 0x4b421b43e78c62) (w 0x1a5c2b883cd080e 0x4fc10e86210d3e 0x4cc246412d828e 0x1a7c34b85710267)) (q (w 0x4b421083ef0c12 0x51c09f821d080e 0x8141dc84e0825b 0x13b41d289c709da) (w 0x4fc09683e9028e 0x4fc09683ed118a 0x10a42fb412d828e 0x51e1a38686827f))) (q (q (w 0x19aa10ec2410c11 0x109a1a3c6a10ade 0x5842f344278856 0x289416a44298be6) (w 0x151a20bc4170836 0x23c44a8441b83ee 0x179e0fb826e8a8f 0x27ca2fbc1c90b71)) (q (w 0x23f4066800b0322 0x7f40b489d30462 0x1ae60b589868bfb 0x1ae4387828f0a8d) (w 0x17f403146bb83ba 0x1c4c0c383830ffe 0x1a6c259812d0cb2 0x19ac15186bb0cf6))))))) (q (q (q (q (q (q (w 0x109c096842b0cb2 0x1ffc35f82288707 0x5b406787d68453 0x24840208b14819f) (w 0xa8403145fd8dae 0x17f413a851680c7 0x196434f8063019e 0x8a431a869b0966)) (q (w 0x19ac1a384170d2e 0x4b4203867b0d42 0x18e1c18187084e 0x18e031842b0cad) (w 0xf92114c6170c65 0x23ec33542a18962 0x1a7c28183470707 0x115432c89ab0d32))) (q (q (w 0x61c09680630962 0x76c215869280c7 0x105e1458180868f 0x140e33e856d0d0d) (w 0x105c0ed841b058d 0x18c09686590516 0x6141b14063884e 0xbac0b5847686c7)) (q (w 0x23c458a8546882f 0x162c11a853c8837 0x75c031842b0b4a 0x4b433286630ad6) (w 0x15a21a3c3470a7b 0x196c11a81af158e 0x12ec29e842b0b4a 0x198c2b583470c6a)))) (q (q (q (w 0x4b432a866503ae 0x9d44f1423580c6 0x1cda1a3c2b50392 0x248a29ec33d0662) (w 0x1a34211839f0752 0x10ac2d28617046a 0xea4584423580c6 0x16941148547873e)) (q (w 0x724577422980c6 0xcc419e85d90936 0x19f61cf89248c67 0xee4492468d8846) (w 0x1a343488b668d27 0x24aa348c28b0d26 0x17ba349c53d0496 0x58431946bb865a))) (q (q (w 0x12dc32c853d0c6a 0x10ac2d286990d1a 0x196433d80630dbe 0x14f611a8645025a) (w 0x8d429e842b0d21 0x8d60968659084e 0x108c2d286930451 0x196411a85470856)) (q (w 0x1962031c063025a 0xf9c031412d825a 0x13cc1028a2a8453 0x18c11484250752) (w 0x4dc4f442298856 0x1c2a11ac571026f 0xf9e21088c507c6 0xcde19b833d13f9))))) (q (q (q (q (w 0x108e21281f709e5 0x19ac2118239066d 0x4b403182830d3e 0xcde36f86450856) (w 0x2a721a3c3470571 0x106c0b584170902 0xdfc2f744278526 0x17fc15c81c903a6)) (q (w 0x1d342138635001a 0x14f622a88ee86ff 0x18c20e88c506fe 0x14f21bfc12d066e) (w 0x4e42f14427884e 0xdfc213800d0273 0xcdc09688c5083a 0x129c39b437f80c6))) (q (q (w 0x4e42fb824c8a7b 0x23cc18f853d001a 0x10743a6842106fe 0xcdc0968293118a) (w 0x4e636f866b00c6 0x44c16085d90845 0x76c0c04113851a 0x10ac1468113058e)) (q (w 0x44e031812d0272 0xa34160c2530e7d 0x4b409c8113001a 0x2312089c42b00c6) (w 0x18c0968113084e 0x4b409c828d0302 0x606114811380c6 0x8a647784911251)))) (q (q (q (w 0x4e408986b30301 0xa444e3411380c6 0x4b421584ed0cfa 0x1c1a09cc0630226) (w 0xf9c09c41818772 0x44e031811309da 0x4e649080410dad 0xcde212833d1011)) (q (w 0x4b42a380630856 0x274c0ce437f8226 0xa4c2fe86d70272 0x18c09681fd06fe) (w 0x151c19b437f8226 0xcde21580630226 0x17f436b82291529 0xdfc09683370526))) (q (q (w 0x1a12031c11300c6 0x12cc35a41138f7a 0x12cc35b412d8d0a 0x33400542298d0e) (w 0x8b2066c23113a6 0x71a19bc1ef13e6 0x7ec113800b002a 0xf9e12a88b486ff)) (q (w 0x29ca211cb6b0fbd 0x109625484550406 0x155c2c984630cdd 0x15bc18644278ab2) (w 0xfa41e68557084e 0x112c1fc842307fa 0xd0c01b849a861b 0x1cc010800b0632)))))) (q (q (q (q (q (w 0x7cc0fc817100e2 0xc340ef81db005e 0x115423c842d05da 0x10942648875098a) (w 0x138426e87d50f96 0x861fe83f907d2 0x1d22017c5570765 0x2b64017864315c2)) (q (w 0x76c423863513ae 0xfa41e6855903be 0x19a2017c1c907fa 0xec201bc6950ade) (w 0x1612038c55714c6 0xbc01b80710ade 0x244421684a90992 0xfa41e6855708aa))) (q (q (w 0x18fa017c7cb0faa 0x1c62ab86030d9a 0x15bc30a86cd0ca1 0x92c01b855700e2) (w 0xbc23f8a7312ae 0xff41f483cd09b6 0x841c283f90846 0x19442b7863e8043)) (q (w 0x180c2b78614805f 0x1ac42b7866e80e3 0xfa401085ce82e3 0xbb60ed86348043) (w 0x82186c3850765 0x13c42e7402189e2 0xd0e3ea84488633 0xcae195848512b9)))) (q (q (q (w 0xb54254868f0991 0xcae1a184470656 0x10ac18c892708a9 0x108a195c0210656) (w 0x199a1a1c4ed0e16 0xeda1d8c6870ade 0x95c2708ad9070a 0x21aa1fcc24b0406)) (q (w 0x173c0b884790896 0x155c27888590a46 0xec421580370ab2 0x84216832b0686) (w 0x15642ab88388043 0x944038432b85ba 0xedc06080b7005e 0xb7419584dd070a))) (q (q (w 0x155c01b83b102e2 0x1c61058b56805f 0x22a403883e7005d 0x13bc293852308f2) (w 0x841f9842d0856 0xfe429340218d3a 0x5c416e84f10aae 0x11f2017c0370762)) (q (w 0xde29184c509de 0x247c01b847f005d 0x10ac216843f087a 0x247a017c0210d3a) (w 0xde20c87190f96 0x8401b8b43005d 0x86010843d0d3a 0xafc43d82091085))))) (q (q (q (q (w 0x1bc0e2402f849e 0x21ba038c1751482 0xc020b8c375097a 0x1114293432b9582) (w 0x70a1d8c2130687 0x1fea1f3c1c11676 0x115c0b843f384aa 0x132438084c706de)) (q (w 0xbc1d8873e87f3 0x1df43228445049e 0x2b2431086a104fe 0x19640a480211582) (w 0x108e2158688805f 0x18d42ac89d712d9 0xb0c0e4842d0ab6 0xd0a212c151005e))) (q (q (w 0xbc14484250412 0x76c1f9402f84aa 0x2a0c24e402f805e 0x56c3b343f38326) (w 0x92c51f8526884b 0x149c242892e884f 0x91c0f544638a52 0x136e2ea822a88fb)) (q (w 0x241229ec2030461 0x92c26d454782d2 0x1400480d089b7 0x164e0f782308b0b) (w 0x22a2d2c3390935 0x396027811b01ca 0x112208dc3110059 0x2012188c14d07ea)))) (q (q (q (w 0x17661ed85d58546 0x2aa22f1c1670da1 0x8c33641fb83f6 0x281c47883f28047) (w 0x5b442643f3885a 0x18ce0f3833a8bef 0x149a321c4f910a1 0x1a7a337c4f91252)) (q (w 0x1f2c32145738ae6 0x15cc256854b0cfb 0x19ba346c7150cd6 0x15342b9468f887a) (w 0x153634687150cd6 0xfc2346c68f0aa5 0x12b43e5867d0a92 0x1c542b9854d0d1a))) (q (q (w 0x19ac2b786a10cd6 0x17c457386a487e3 0x15be00489b08a9b 0xe5a2b9c5ff0b91) (w 0xa8c33545c9846e 0x1a361f885688cfb 0x2bf2347c4a71435 0xcbc437469187e2)) (q (w 0x4c443b4497892e 0x1a964f985268d27 0x11c21a3c193068d 0x173a181c8550606) (w 0x10b447384150a92 0x199a359c4530856 0xac41f946c38342 0x2aac27443f388a6)))))))) (q (q (q (q (q (q (q (w 0xfc41c144e983fa 0x1b26156868c8d8b 0x1b2e109820509c1 0x1322366c1c90381) (w 0xa244f146cf86e6 0x22236ec19303b6 0x10da032c065004e 0x82c4b246df87e2)) (q (w 0x1bae12a88988dc3 0x90a378c0a10721 0x153a121c1f70562 0x1efa37dc291100e) (w 0x1bdc1a746fd8fda 0x105424086ee869f 0x5fc2e546f78e32 0x1c164038a728b97))) (q (q (w 0x54a384c4a70df5 0x8f41af470b801a 0x1c4e11c87fc8e23 0x27cc3c184a70bb5) (w 0x3544fa45db9252 0x27da38ac7bf09c2 0x154438bc0d503ee 0x1bc61cf86f08e3f)) (q (w 0x1cbe136819308a9 0x15a2369c4b90da5 0x1b6c33547398c5e 0xf4c2d746db87e2) (w 0x2b2432845af879e 0x1d2622989a08e77 0x1d36151812b0f51 0xdfa193c3270949)))) (q (q (q (w 0xdfe11381c70076 0x5a44b384550fdd 0x12960c8819311fa 0x1b6c3aac5e90cd5) (w 0x20fa36dc67d0cb2 0x3c33647658512 0x178411e85f88ed7 0x147426983b28edf)) (q (w 0xf6c05a85070676 0x1dde1ed881a8a0f 0x1dee18d81950939 0x17ba019c03300a5) (w 0x157c2b087818d82 0x1e561048aca8f0b 0x1a3e234824d0d1d 0x17040c987091369))) (q (q (w 0xa3450447098062 0x26d414880308f2f 0x1e5625387948f3b 0x176a3d4c2030585) (w 0x1eae01889b50e12 0x1ee077807b01d9 0x1ebe2af856112d9 0x17c0d585070d11)) (q (w 0x157c2aa823d036a 0x158438486350d3a 0x1eac51181c9030a 0x1e120dac9b50062) (w 0x18d40da86090296 0x288c0e481850e12 0xc414687ab058a 0x26d41b48645136a))))) (q (q (q (q (w 0x1a5c0a88780836b 0xb140e481b5035e 0x15540c287ab1446 0x158438486350abe) (w 0x6d64da8031051a 0x6d413687950b81 0x6d601889b5051a 0xda64da89c90b81)) (q (w 0x289c34f82391135 0x17c2f7867b06e6 0xc42aa87af00b2 0x19ac2b087090c6a) (w 0x170425381c9036a 0x107434b4507936a 0x154c28387550b06 0x6d42e089b5094e))) (q (q (w 0xada1b4c64506d2 0xda413a82930bd2 0x26d401885550392 0x6d60da866b0ac2) (w 0x286a1b4c42d0019 0x129c234824d0f3a 0x6d60da85c1136a 0x129c0da88090061)) (q (w 0xd5a018c9b50b82 0xf0431a41b58926 0x182c098876a8a0f 0xc4362400f801e) (w 0xc42b445e98b12 0xcbc2d2470987e2 0x27b41e48476865f 0x3421780d08793)))) (q (q (q (w 0x19a421580228b4b 0xc74005466987e2 0xa2454781970ed7 0x8b443c8a7d0eda) (w 0x18a3c0c24703de 0x7cc4694785885e 0x38454484308f2b 0x12d40ed84c9077e)) (q (w 0x18823cec1ad10f6 0x1a2435083d51056 0x1a5c34f874b024a 0x76c51882c3052a) (w 0x12f404247ab848e 0xb4c029879d0862 0x46c20181530b0a 0x1b8443d848501c2))) (q (q (w 0xa5450b8a610f56 0x91c0ed82c30426 0x1a843c7869c80a7 0x1b2c43d869f0e96) (w 0xf141df89ff03ae 0x9d414a821300a6 0x1e040ed8a310586 0x12d453082470d2e)) (q (w 0x36c15d4053835a 0x6bc2b885590cc6 0x153432d40e18c6a 0x2b240e481df01c2) (w 0x6ba070c6351462 0x38434b811b8f1a 0x3863c080530c6a 0x11ac27f89d70ecd)))))) (q (q (q (q (q (w 0x115c115855902b6 0x13d410484fd035e 0x28ac0e481df0d2e 0xa5c5188ac90346) (w 0x1e0402982470c6a 0xaee22b8a6c835f 0x3840d7811b0c69 0x196a029c69700a6)) (q (w 0x38606d86ad0ae2 0x46e2908ac90a05 0x1fbc59a820f0145 0x2cc20d7c1fd102a) (w 0x1c0435a45038496 0x1f5420145218e86 0x2a7c40083a70ee2 0xaac2b443a794e6))) (q (q (w 0x1ab606e867c8a9b 0x91c11547818ad2 0x198c3158a4d03c6 0x1e363a581490ad6) (w 0x1e3e1238b750589 0x1e762f885710bf1 0x23023d5c56b0d09 0xf7e02983df0882)) (q (w 0x14c3d7c42d0cf5 0x1ef64b7862a8f77 0x1f0600f801d0fad 0x19aa0d2c0170349) (w 0x1f861f887c7856a 0x7f4116820b1241 0x1e963d286b48fc7 0x2c067871f030d)))) (q (q (q (w 0x83c40a80d508aa 0x8b2067c5c10272 0x1b5c45180cf094a 0xa440c340cf8b82) (w 0x4e43b540cf819e 0x19ac3aa82b48273 0x19c2252c5610aaa 0x172a29ac6530a6a)) (q (w 0x1c7e15a82b9034e 0x17aa067c0cf0ea5 0x4a62e6861b0252 0x1d54149841d12b1) (w 0x1d4c2e085830d2e 0x1040ed819c8c37 0xa3449e82c704de 0x61c3a981250c36))) (q (q (w 0x186e02983f08083 0x29a2017c02f07e1 0x46c1f8476b8f0a 0xbc612482f08237) (w 0x8a154c2a90da5 0x144c2df40238c36 0x169621685a48b7f 0x88a369c2ad0371)) (q (w 0xab436042ab8556 0x143e287882c855b 0x392135c26b06fd 0x15d428b40e58282) (w 0x145e15385a886ff 0xada153c2a70999 0xa8c266c2af07e2 0x15d60c981c28547))))) (q (q (q (q (w 0x1dda2d4c28907e1 0xdbc0b847e58a02 0xdbe2858a1282e3 0x15541d984d10a39) (w 0x72415144d18aba 0x1fa623f878a8547 0x1e7e2ae85550f3d 0x1c523f6c1610651)) (q (w 0x17041d784f5051a 0x1d1a38ac753030e 0x61c2e0874107ba 0x193a1eec3cd0d3e) (w 0xf741c280cf0e6a 0x154419e8a0487bb 0x13b4241829105aa 0x1544378826e867b))) (q (q (w 0x61c3a984ed075e 0x61c1ee82910b82 0x1c1c34f43dd8ea6 0xf762e083dd030e) (w 0x146c28e82ff0b95 0xb820e5c75f0396 0x23c1db42e188be 0x2ddc0f6800105c2)) (q (w 0x15fc2d585d70b32 0x5dc14081590b02 0xc8c19d82b50572 0x13420acc2390182) (w 0x5dc08642e182ee 0xaac15a82b9034e 0x15842aa810d8182 0x61c29b80410aba)))) (q (q (q (w 0x19ac11c875304ba 0x33c32283dd0e2a 0xb740e58164834f 0x7b4000808f076e) (w 0x166c2cb83d109d6 0x163c2c684d10bae 0xa0415c81770b02 0x1574252833b0556)) (q (w 0x158411c81090182 0x1042e084cf0aaa 0x1d4c12e81870a6e 0x1c5433580cf0c8a) (w 0x15842aa810d07ba 0x61c29b80410aba 0x19ac11c875304ba 0x33c32283dd0e2a))) (q (q (w 0xf6417082b88003 0xcec155828102b2 0x40d38109094a 0x191433582390182) (w 0x1c543a9825d07ba 0x33c2ae85610aaa 0x14dc02085c1099e 0xb2c2e54001830e)) (q (w 0x175c22a84eb08b6 0x5fc272858109be 0x133c2ae851f0a3a 0xae42e081870a6e) (w 0xa042aa80410ac2 0x1042b08555056a 0xbfc14085ca811f 0x43628d82b50572))))))) (q (q (q (q (q (q (w 0x138c272845508b6 0x15742b0855509c2 0x56604785c10082 0xaac2d180bb03d9) (w 0x174c2cc858f02ee 0x4341cd84eb0ba2 0x116c15a82b90502 0x133c2ae85610aaa)) (q (w 0x61c29b80410b82 0x1d4c12e80cf0c8a 0x29042ee408f811e 0x4360ad81610c6a) (w 0x7240bf857d0b46 0xae428d82750502 0x15742b08555056a 0x19140848041099e))) (q (q (w 0x5641c7875304ba 0x115426f84e50d32 0x33c0008689011e 0x33c32280bb0b82) (w 0x9d40e4810c8177 0x2ec15582b50572 0x5641c7808f0d32 0x15842aa87530c8a)) (q (w 0x434480410aba 0x23e08485c1019e 0x23c06782390c89 0xa4c4ac85c0811f) (w 0x23c31081870ea6 0x170400086890f0a 0x13c1f780ea811f 0x18c27a87be8177)))) (q (q (q (w 0x17043a9866b085e 0x23c0008689030e 0x9d414687c680c7 0x8cc3a985610aaa) (w 0x2d5c21089c6811f 0x2b0c1f183e9011e 0x13b422a833d0e8e 0x18c3a9869f0e82)) (q (w 0x1a240c384f30082 0x1a52000c5c10002 0x15ac30a85570812 0x1e42b44041829e) (w 0x14c06e842b00c7 0x18d40c286d2811f 0x3440ad8a7d03f6 0x91c43c822d0456))) (q (q (w 0x75c2f781fd00b6 0x53c3dd808f0062 0x23e029842b02a2 0x12dc34c81690ea1) (w 0x1eec04784bb0c6a 0x106020869e811f 0x14c21587bb068a 0x4360ed847d011e)) (q (w 0x2684350856b01b5 0x11ac2c286d30332 0x8145ba822d02b6 0x132c1238a450b52) (w 0x10ac2ac814f068a 0x18d402f8053088e 0x5663dd808f021a 0x6140ad876d0f19))))) (q (q (q (q (w 0x15ac2fc82ad15f6 0x15642aa81510f76 0x23c086863500a6 0x102086c1c90d42) (w 0x10ac1a2810d02b2 0x1063dd808f00a6 0x23e34f856b0d41 0x4362fd856b0bf1)) (q (w 0x18d20acc3df0081 0x1cfc0e4822b084a 0x91c14b8a310b22 0x10402984410ab2) (w 0xd2c23d868882cb 0x33c0fe875282ef 0x5fe14b8958819f 0x69e02984410082))) (q (q (w 0x91c14b873f0a0d 0x69c2e080d30f76 0x14c0b2842b02b2 0x169c2f241598082) (w 0x1040ac805f00b6 0x10602987bb02a2 0x17c31a41599682 0x19920acc7bb02b2)) (q (w 0x1e3a0b2c6630ad6 0x56410582c90a5e 0x1eec02084b50976 0x1060208a6f01ba) (w 0x196206ec1050ad1 0x7240f541059582 0x140c16d8a7082b3 0x8b44218847057e)))) (q (q (q (w 0x10412787bb068a 0x72e0a88818834f 0x93c49f84650591 0x10d40d341ed8082) (w 0x1041278843108e 0xf020d3c1db00a6 0x109c01283e90352 0x1eec0f7822709b6)) (q (w 0x18d4020802f1592 0x7cc02981ed03b6 0x12ec4eb8867034e 0xd140e481db0c6a) (w 0x10412781cb0f76 0x7b2012c0530d5a 0x9447f80530762 0x297a012c041049e))) (q (q (w 0x63434d40418086 0x1d6456087530602 0x18d41d786690cb2 0x9043074043804a) (w 0x634119872d0d6a 0x145c18082b5077e 0x33c33e842b0c36 0x1b6401283af0cd2)) (q (w 0x10ac14186591582 0x10c01283af0cd2 0x87434f40438c6a 0x234296860a80a7) (w 0x11da046c42b086e 0x28e43a141a782d2 0x72e363800b032a 0xe3c1e1838b082e)))))) (q (q (q (q (q (w 0x1a640f6c7f708a6 0x7ee25d8635096e 0x21cc1c783c30395 0x72e229841709ee) (w 0x12ec31a81fb0d02 0x10bc33d842f0c5e 0x49408e813e83f7 0x103c5968664843b)) (q (w 0xdfc3ac85b4848f 0xd4091424f848e 0x196201ac1070206 0x8c35086090a76) (w 0x40e09986088047 0x10e215800d0085 0x41e1c7820109c5 0xaaa099c67d036d))) (q (q (w 0x2403741b7816a 0xdfc34f4201800e 0x241c0464281850a 0x19f401289e0811b) (w 0x1a1c2a186668527 0x38e071869e857f 0xb2e1f882930ad1 0x196430485c30cd5)) (q (w 0x1aa216dc3f10c8a 0x8c31a42e18bbe 0x19ac14f86088047 0x12441f342ff8c8a) (w 0x9c05d43238992 0x1e14147841b0246 0x504056842b001a 0x83c1e284e08177)))) (q (q (q (w 0x5060f98aaf0e42 0x1e142c881810c85 0x112c3e8863a8303 0x1d1436584dd0586) (w 0x1bac32883b908f2 0x155c0fd81811686 0x1af219dc6ab0ada 0x95419d433d8f6e)) (q (w 0x15c42b68785067a 0x13d435e433b8d56 0x15c419d833d89e2 0x1a8219dc6ab0ada) (w 0x17ea1a5c7850f6e 0x1bb40a58a0f046a 0x185403b87108297 0x1a1c20782c50296))) (q (q (w 0x13d4109833d0ca2 0xd2c27284f1041e 0x1de355842b085e 0x83c10981df0585) (w 0xb1409284f1039e 0x61a0a5c20f0426 0x3211ac1d7148e 0x10ac217814b0e7e)) (q (w 0x83c109833b0d56 0xa5450781028297 0x21940238a0e8207 0x182429b83e10206) (w 0x20c0e741038d3e 0x29cc19f40838206 0x1dc0a5808304aa 0x10bc21586ab0676))))) (q (q (q (q (w 0xee449281d70ad2 0x10ac21780831686 0x14dc19d86ab03f6 0x1962041c077150e) (w 0x40e0f181f7168e 0xe3c0f282890095 0x7ec310810309c2 0xcec06485370dda)) (q (w 0x94c3928077150e 0xd6a03bc14b0106 0x1544270820b0422 0x3ba041c7850b22) (w 0x18e2081c3b9078a 0xefc079414b8856 0xf1407840e981d2 0x85410384e10772))) (q (q (w 0xa0408540e981d2 0x75c346840f0e7a 0xa0c33e86ab03f6 0x3c62158a0f00ee) (w 0xe3c1ad82110095 0x1c9407881f709c2 0x10ac0a581550106 0xa145a6428180ee)) (q (w 0x1a34207873d0216 0xa0427884f5046a 0xa0c33e86ab03f6 0x1dc21581c9001a) (w 0x3c41c7804a8217 0x80c12b808309c2 0x554085820f0416 0x20e21580770296)))) (q (q (q (w 0x7dc107820b145d 0x4c00881c481e3 0x3407480118056 0x1dc21581550106) (w 0xf1400880ea8027 0x80c10684e10772 0x20c0068013041e 0x4603b842b02aa)) (q (w 0x40c014890305a9 0x13cc270820b0422 0x443c285910aa2 0x2c59c8a408027) (w 0x792015c4550d72 0x7b437483e70326 0x1dc33e83f103f6 0x10ac0098083001a))) (q (q (w 0x42e1c789468207 0x10ac00681030055 0x42c00980110106 0x19ac2db837e8057) (w 0x7dc13381d7048e 0x7ec01584df03c6 0x1dc14183f10d56 0x4e2158013141e)) (q (w 0x1c92015c1d7049d 0x1ef2009c01304ae 0xfc433582470056 0x1ec23781c48057) (w 0x41c06284550796 0x20c015804b071e 0x85410782090022 0x283c36f83cd0426))))))))) (q (q (q (q (q (q (q (q (w 0x1394006823509e2 0x10ac141801309ea 0xae0fd86ab00ee 0x1ec01381750389) (w 0x72c0308af701de 0x283c36f83cd0056 0x4c107821509ea 0x1aac00680830022)) (q (w 0x4621580770506 0x1dc14183f10919 0x4e2158a0f0022 0x154413a83f105fd) (w 0x1dc3c2801309ea 0x238c29340138022 0x19f41f884e10772 0x4c27880770506))) (q (q (w 0x80c04640278856 0x1dc1f886ab004e 0x60450784f10022 0x1992008c42b0026) (w 0x9e3ac8619050a 0x9d401381f70095 0x13c408581810022 0x4603b866b0026)) (q (w 0x6e40ad80bd0efd 0x64c005863500be 0x9bc13680fd030a 0x75c0d5828f0e66) (w 0x4403b867d03f6 0x2d440eb81f70002 0x1a82009c7850022 0x4c1c1402b85b6)))) (q (q (q (w 0x1ee0fd807707e2 0xaa041c0e30c89 0x196413c80830e4a 0x19f4355866b0d42) (w 0x1e140088b5100ee 0xae10181f70412 0xaa01ac0350239 0x8140fc8035024a)) (q (w 0x1e1400881f7040e 0x1ee064807a8057 0xee42b48927067d 0x19f41f8807b124a) (w 0x4e0fd80770026 0x8cc27887250c11 0x9e45948083053e 0x191433586a10cb2))) (q (q (w 0x443c28b5107e2 0x4e00986ab00ee 0x83c0278b3301d1 0x1b2c270812309ee) (w 0x2b419a81250056 0x10ac03b8013001e 0xd2015c7850022 0xe3c1ad80bb0416)) (q (w 0x3c056802b078a 0x440098125066a 0x463c2842b00ee 0x18d40dc805f0cf5) (w 0xcdc2fe818502ce 0x9433e81fb085e 0x8b4105823102b6 0x4e00881f3078a))))) (q (q (q (q (w 0x15a4015c6f508a9 0x15440eb84df0d3e 0xf14116820f0416 0xee448c878503e6) (w 0x4430d80250cfa 0x4ca03bc1fb0856 0x132c0e482bf00be 0x50423586351466)) (q (w 0x3c0fd842f00ee 0xe2c2158025017e 0x82c2a8823102b6 0x8b410784df0f0a) (w 0x4c00881f3078a 0x10ac009803502ae 0x8341c780bf004a 0x7cc1e2822d0416))) (q (q (w 0x10a009c7850022 0x83c26f814108a6 0x8b410580130096 0xe3c00881f3078a) (w 0x82c009804b00ee 0x7cc1e2838f045a 0x50401140138022 0x75c2b4869f0056)) (q (w 0x83c27a85390072 0x1b2c270885f09c6 0x7cc05f867d0026 0x1aac00880250c36) (w 0x1aba008c42b03f6 0x2a009c685096e 0x8e12482f10daa 0x14cc20887e704c9)))) (q (q (q (w 0x1f741ff83ed0a6a 0xc456480370e8e 0xae24282cf080e 0x256a01cc90b1225) (w 0x2312021c3a50d7e 0x22fc335402b8056 0x18841e68407052e 0x13b41d2802b138e)) (q (w 0x1cb2015c6970062 0x28ac018802b0416 0xae01884ed0ea6 0x10f433d88290e8d) (w 0x114c34c802b085a 0x1a242ae855f0ea6 0x13b43b5844b0022 0x1d4a015c1d70062))) (q (q (w 0xac0eb87df094e 0x1de34f802b8062 0x2c9a03dc1f3155d 0x173415b408384a2) (w 0x153c13a85670ab2 0x7740ed867f09ea 0x115c3ea84690392 0x12c431a84a70b8e)) (q (w 0x106420a841d13a2 0x1e94325408d885a 0x18cc32240bb8ce2 0x81c054804a817b) (w 0xc439c40a981e6 0x14a42a480790e2e 0x2a418986ff098a 0xadc32c823304ea)))))) (q (q (q (q (q (w 0x1d540e4813b0572 0xfc433e86210cd6 0x15a42e78030817f 0x23409084550a92) (w 0x2fc37b824d0992 0x110421f84150856 0x10b433e83f1087a 0x22a05fc719083a)) (q (w 0x1962019c0890066 0x8cc13a82770152 0xcc0e482b9056e 0x10f4220843f0832) (w 0x19ac310867d07e2 0x17bc014841d0eaa 0x12a019c719017e 0x2db40194089863a))) (q (q (w 0x13841c2886c8067 0x76c2ed408b8d12 0x22c34e80bd0cb2 0x80c107869f0c12) (w 0xa5c162823304aa 0xcc01286890fa6 0x1c7a045c42b0882 0x147c16e89f105b2)) (q (w 0x2a61f883db076a 0x28ac27a88ad0e31 0x2f6148843f085a 0x10b4344862f0bd1) (w 0x2f605e808b0856 0xa4405e84f50e2d 0xfc403140bd8856 0x2fe58387530cfa)))) (q (q (q (w 0x85c12d87210c6a 0x13841c8809d012e 0x25e27a85cf08aa 0x15cc1f882b90cd5) (w 0x1bdc0e4809703e6 0x4fc33e842d006e 0x2f420e80330116 0x10ac27a85cf08aa)) (q (w 0x152c3dc4037882a 0x173c21f8455006e 0x13d438c84150856 0x1dc0548608806f) (w 0xfc456c85730ad2 0x1b8c344813f0cfa 0x1dc2098608812f 0x7cc27083850d8a))) (q (q (w 0x13d4344867d07e2 0x2a404b867a8153 0x129c33740978dc6 0xdc359808d012e) (w 0x10f420e842b085a 0xde05e808b0066 0x1a7432286330cb1 0x10f40bd89550466)) (q (w 0xdc21580bd0d12 0x107404586da806f 0x14c335408d817a 0xdc0458033011a) (w 0xde120869e8067 0x1984029ca290e59 0x14c326408b8066 0xa7428b40538066))))) (q (q (q (q (w 0x188434e82770e5a 0x1dc01b80530116 0xfc411982370482 0x198a01bc13f020a) (w 0x1394192862b0e9a 0x9d4314855116ae 0xfc40198037056a 0xa4c09f842b0d12)) (q (w 0xadc0ac8644806f 0x8cc11b86350d32 0x1b6c1e084b704ee 0x15a433d86210cb2) (w 0xdc267850b0062 0x10ac34483f1085a 0x18243358293027e 0x1ebc2598b88806f))) (q (q (w 0xa4c2b480330aa6 0x1a242c4803107e2 0xc416540538856 0x22e21586890b12) (w 0x2a7a046c8c10961 0x7ac0d0809787fa 0x8cc0e480490c6a 0x4ac3a6808d056e)) (q (w 0xa4c019842d0c3a 0x31c4f64049820a 0x4ac3258169054e 0x11645bd86270efa) (w 0x9d41f8808d1182 0x12425d84b30c6a 0xfc42158033085a 0x14c13a8037020a)))) (q (q (q (w 0x230432f40498116 0x22c02486550966 0x1263358033085a 0xc42029c3770621) (w 0x12cc325408b8702 0x187c15a86c30472 0x2abc3738569025a 0x22c09480bf0c6a)) (q (w 0x9d410583f508c6 0x23642a884e108aa 0x12b43a9859109ea 0x10ac019842d094e) (w 0x12401b83f10526 0x5fa01bc0330f6a 0x1a12024c0370066 0x18145648633047a))) (q (q (w 0x10b432a86830c82 0xdc012842b0d12 0x21c43be40a98092 0x2db401b40bd872e) (w 0x1a7c1e68642817f 0xb7430487e5076a 0x1a2402485890066 0x10ac01b802515b2)) (q (w 0x12434e80bf0152 0x9a40f3869c8153 0x144cb8635031a 0x2a434c8b1d13da) (w 0x10ac0188105085a 0x191434d804908b2 0x2e6a054c037004a 0xdc01980a9052e))))))) (q (q (q (q (q (q (w 0xa4c38e40a98cb2 0x2b6434480490b12 0x10ac01b8025017e 0x191432c80a902b6) (w 0x1ce201bc037004a 0x10b4322802507e2 0x1a242c480310526 0xcc46040498856)) (q (w 0x5244b040498092 0x9434640a98532 0xcc5a88048817f 0xcc5a84049806e) (w 0xe5c30840c5806e 0x129c3ed829e8193 0x10b4319867316f6 0x1c2406483f10066))) (q (q (w 0x144c10c80c50e46 0xa4c024842b0d12 0x12601b80330152 0x2a630482370cd5) (w 0xcc4cc84f90091 0x14a024c659006e 0xcc0918a43009e 0x14e01b8049028a)) (q (w 0x31633581350bdd 0x2b42a884fd00a5 0xdc02480330536 0xdc0198916806f) (w 0x12040dd84ca8093 0x13f43ea82d511be 0x1644148855104da 0x2e84253863508b2)))) (q (q (q (w 0xcc04688f9006e 0x14e01987b5085a 0x236451820f0e7d 0xdc04680330b21) (w 0xc434680330aa2 0x14c215804901a6 0xa34346408d8d5a 0x34c0188037011a)) (q (w 0x12435680530856 0x2343c8868c811b 0xc406980530d5a 0x12401b80330856) (w 0x256414880368093 0x22da019c0330092 0x58c2334037841e 0x1262ac855705be))) (q (q (w 0x14e13080110dc5 0x2046c2ed1001 0x2002064c5c103ee 0x1af2071c7010672) (w 0x155c24f8b950a82 0x61429040e98aba 0x114c26f84e501d2 0x2bb40c680db03c6)) (q (w 0x3dc15b81c90602 0x34c371855d0aae 0x18d437380250cea 0x197206dc72b0aca) (w 0x32074c65f089a 0x22f42e3410387ce 0x440184107894e 0x48e144899e8217))))) (q (q (q (q (w 0x2532094c2511621 0x59c4cd412b88fe 0x8ac18785908267 0x506012800e827f) (w 0x178a0a5c0250cd5 0xb4c298415780da 0xe7c1d180f116ea 0x2c244f2842d0722)) (q (w 0x59c0128a9503fa 0x1a420acca95041e 0x9419a4163804a 0x60625c869882f7) (w 0x2a8c31a8b010bdd 0x1ab411782330f36 0x5ec0a5802507e2 0x58c31a417b885a))) (q (q (w 0x33e067803082c7 0x14fc0d4416382c6 0x59c0b680e702c6 0x1400386ad02f6) (w 0x39c00d8a9881cf 0x11642d98a9481cf 0x2bf20b1c0050b5a 0x1ab431a81630dc6)) (q (w 0x39c067802507e2 0x33c29580be82f7 0x56422c40bf8dc6 0x39c0bd80bf0b5a) (w 0x1aea05fc0070d5a 0x52c01283f10466 0x2a9c05f81570c6a 0x2a64125891c817f)))) (q (q (q (w 0xdac24a82e481cf 0x55e22a848713e6 0xdcc3e080671301 0x7f459a845502ae) (w 0x2fc0338007152a 0x5661b980be82af 0x60401886e30d91 0x55e0ab8635004a)) (q (w 0x12540f789f30455 0x16b40ac835702c6 0x19c0ab816d05d2 0x2fc0338133017e) (w 0x21fc34b406781ce 0xc3c2c340bf941e 0x8245ba80251336 0x59c0be822b040e))) (q (q (w 0x4ce033824b00da 0x15417d8b4705ed 0x52c09980bf0d2e 0x92c11581e30282) (w 0x82409f816700ce 0x4a40b3824b0456 0xb8432d405582ce 0x4a60f98878817f)) (q (w 0x4a40d481810f01 0xac095802507e2 0x10b402a863500ce 0x16c202ac42f0496) (w 0x24a4094412b800a 0x4403381d7094e 0x1f8a094c0cf0062 0x1b2a099c0a1013a)))))) (q (q (q (q (q (w 0x125413986d70142 0x6bc094831b0016 0x4fe0fe80010022 0x506004820f09d1) (w 0x2c240a086cb1241 0x263c17941338266 0x1694365839105a2 0x65c412803b066e)) (q (w 0x4fc099800b0e66 0x4400081af08a6 0xee018812903fa 0x13d410584910a9d) (w 0x7fc000822d11b6 0x2c018803b03ae 0x16740eb41338252 0x4cc00581ff0002))) (q (q (w 0x8b2099c03b0252 0x123c01d81d71252 0x2c09981ff0002 0xec0eb88db0252) (w 0xd8435d40018062 0x18d400686090482 0x1dc21681d70d5a 0x4cc0ca859c8267)) (q (w 0xc6c21686970b06 0x4067866b03ae 0x601d802507e2 0x138209fc31b12d5) (w 0x2c4dd809d09ea 0xfc409984a7027e 0x75c33580010252 0x1a5c2c180cf0062)))) (q (q (q (w 0x6012803b085a 0xee002806b0b75 0x5dc3338b010bd9 0x4a61f884b113ae) (w 0x16f2099c4bb0d91 0x84315414185ae 0x55e2b6856b0c46 0x2cd20acc0110d39)) (q (w 0x76c2ba416383e6 0x5ee14482c082ef 0x65e0b080590da5 0x1b42023c28b008d) (w 0xcba0dcc01b002a 0x12a407188750376 0x64c4f98aa48397 0x70c1a9849c83db))) (q (q (w 0x5a421780d683ef 0x7ee25180091482 0x7fe15783f1053d 0x11fc4008b6f0605) (w 0x8660ed89e68423 0x184a11ac9ef0d39 0x15b430a85711592 0xb60168084848f)) (q (w 0xb2042c0330861 0x2a2c0a982871512 0x1e0c01b81110c62 0xa341618253058e) (w 0xb0c4f981911252 0x214216828d03b6 0xde123860a805b 0x216019802d0019))))) (q (q (q (q (w 0x12e4369818504e1 0x1fb431a419182c2 0x94322424f8d5a 0xd7c27286fc84a7) (w 0x1824182869f047a 0x94c01286e70d2e 0xcc564868b024a 0x96e1ed869e84a7)) (q (w 0xb42ed42618c12 0x2141468253058a 0x21656480e0805b 0x17c42b88ac90bf1) (w 0x38631a8085055a 0x21432d856d04f5 0x1a6c0c681ad07e2 0x94e50583f0810b))) (q (q (w 0x94a132c79304d9 0x1eac3434253830a 0x9be12a83f084cf 0x225a138c94507e1) (w 0x63a139c3f104de 0x8840ae815f03d2 0x5762ad85570446 0x8ec0f48049031d)) (q (w 0x155c05c8223044a 0x9c2024c1610ab6 0x124300825907fa 0x19740b2802107e2) (w 0x2ae40748423031a 0x59401084cf08b2 0x9401982530c7a 0x1a6c0c681ad07e2)))) (q (q (q (w 0x9cc3cb874a8093 0x614024808507e2 0xbc01981648093 0x12434d818d010a) (w 0x78c2d4826c81d3 0x3a40c285570f62 0x3a40c2812283d3 0xe1c211412387e2)) (q (w 0x63c05280f50122 0x7243b3815f0436 0x48c34e85a90586 0x15643a581490c56) (w 0x8cc11e804900b2 0x8ec34d83f101d2 0x2a142c8409183d2 0x24f447085770866))) (q (q (w 0x61415780910a6e 0x8f406c80750092 0x6242c783f101d2 0x2460f4823b0d36) (w 0x296351856d0d61 0x7243b381610e0a 0xbc0a9828b0586 0x7a411980911592)) (q (w 0x3a402481850ab2 0x36402c807507e2 0x2462c685c480eb 0x6b407ac00d0c15) (w 0xbe2091c049005e 0x165422681830122 0x57455c86b102c2 0x15642ab869d08b2)))))))) (q (q (q (q (q (q (w 0x1a6c0c481ad004a 0x2461f88ac90a2a 0xbc091800d048d 0x48e1f88049035a) (w 0x54e30a856b0c25 0x5761f8874b029e 0x12fc21589010ec5 0x288c00886fb08b2)) (q (w 0x6440f1887d0466 0x574146802d127a 0x155c02c80750246 0x6140d680250ab6) (w 0x1d61f880e90092 0x17e40a785710be1 0x8cc51181df0ede 0x24f456481e30442))) (q (q (w 0x48e1f8855b0aae 0x2ae422c84d91249 0xfc43a5802514e6 0x77c2b685f082bf) (w 0xa244d582c30122 0x6b40af845507e2 0x3a403a81230e96 0x992048c1850092)) (q (w 0x155c0488233057a 0x61407483f10ab6 0xbc08640918092 0x1d4091809102a2) (w 0x1240c283f101d2 0x15ac019865080eb 0xfc4012802f0c9e 0x1d3c2b6873a8123)))) (q (q (q (w 0xfc401280910c8e 0x3a600686148123 0x3a6074856d01e9 0x77c2c881110e15) (w 0xfc4470893d1446 0x2d421580e913e6 0x24403a80c10d12 0x3a60d681850092)) (q (w 0x3a4042814f0c01 0x2441f88075016a 0x12634d818d0092 0x194201bc03707e1) (w 0xfc401286470ada 0x29cc05282a900eb 0x7243a582550412 0x15640d9408587e2))) (q (q (w 0x2402048c1c90ab6 0x3a600884591536 0x6b404881610ec6 0x1240428ac90e9e) (w 0x24610483f1004a 0xfc401280c10e9d 0x21456480910d12 0x892048c3f10092)) (q (w 0x38207ac55b0aae 0xb41f881ad0ab2 0x12404281df0392 0x9407440e187e2) (w 0x1d8c07083f10412 0x1d3c04880f502c2 0x6b401280851592 0x2161f881e30092))))) (q (q (q (q (w 0x15ac32740918066 0xab408640e18ca2 0xb14074c559005e 0x77c04280910406) (w 0x2160e4804907e2 0x21604287a907e1 0x155c0ae87b101c1 0x24601783f1004a)) (q (w 0x3861f8802501c1 0x198a042c2050109 0x199207ac65b0ae2 0x2d8a091c65b0ada) (w 0x1bac22c415d8aaa 0x57e012847f1572 0x8cc12c81b7006d 0x1d40b085570586))) (q (q (w 0x18b20b0c3f10e96 0x15b4311415782ae 0x72415441838c5a 0x1d402481610313) (w 0x6360af83f082c3 0xa5409187f90305 0x9d41f885550512 0x1d2c0c680a502c2)) (q (w 0x432052c1ad0092 0x156401780e1032e 0x58459e83f082c3 0x19220c6c049014a) (w 0x116455c865d16c6 0x942aa8021099e 0x16a413a804907e2 0x23c0d680a5031a)))) (q (q (q (w 0x6345b283f0831b 0x113c35b418d814a 0x59434f81e70ad6 0x38402485590aaa) (w 0x6b424f88a3031f 0x65e0e881cd010a 0x1a7c0c7856b064d 0x99c1ac83491146)) (q (w 0x1640cb80a70992 0x5840e681d10122 0xbc0748233021a 0xb0c0a7814902a2) (w 0x6b41f88559058e 0x63405280850092 0x156c2ac86c080b3 0x12402c80858392))) (q (q (w 0x133c22c8ab90852 0x6b401280a50042 0x6cc1f8805903be 0x1640e4855b0ab2) (w 0x15ac35a40918092 0x15643e740a78d6e 0x43402481c90ab6 0x2441f8805903be)) (q (w 0x16621682668093 0x12605280910092 0xa5c1f840918066 0xfc4564841e814b) (w 0xaea024c0910092 0xa24370847f097e 0x6b412a87d3058a 0x8426783f10092)))))) (q (q (q (q (q (w 0xcc0474091805e 0xd8c24c408f8122 0x3a65a386a08123 0xfc4564808f0565) (w 0x23b40068404821b 0x154c51583a9035a 0x1d2c02480a5094e 0x1e720b0c08f021a)) (q (w 0x61434781df010a 0xea416a83310936 0xfc405285531456 0x23c086874b094e) (w 0x44454040858092 0x1cc450f82c50796 0x79c1c280f5005a 0x155c2aa84d709aa))) (q (q (w 0x13942a980250e9e 0x1a74515820f0412 0x5841f880a511ea 0x1d2c2538085119e) (w 0x3d6047810d0092 0x17c07a844b0121 0x21424084ff0236 0x28ac0e483a911ea)) (q (w 0x156c05285530d1e 0x434024874b094e 0x6243474085811e 0x1d8c1f880250e9e) (w 0x1d2c3d38185010a 0x246024808f021a 0xfc4048828d0345 0x4343a58049035a)))) (q (q (q (w 0xa5c3a54091811e 0x23d41f8808f021a 0x129c042809108ae 0x124047810d0e96) (w 0x216019841e8093 0x212047c42b0c0d 0xbb2042c3f11592 0x12d2048c3f10092)) (q (w 0x1d2a052c3f10092 0x55a02cc08500b2 0xc045b080f703ce 0x1d2c1f881490aaa) (w 0x3d6052808501c2 0x56c111823d0d3d 0x59407a81850382 0x76c2ab82750512))) (q (q (w 0xfc40a980490c6a 0x214070874b011e 0x137c34e40f58ab6 0x59451083970922) (w 0x56c0e0820f1692 0x3d439f82330446 0x155c070874b011e 0x12431a808503b6)) (q (w 0x11da086c3f10ab6 0x1224053848b0896 0x1bc00c810d0326 0x7040e28a41030a) (w 0x1cfc119822302b6 0x155c2aa849f01ea 0x12431a81db0ab2 0x1d2c04783f102a2))))) (q (q (q (q (w 0x2942ad808501c2 0x76c53f8059068a 0x1d2c1f880490c6a 0x1a7200cc0a5010a) (w 0x53c3e940598df2 0xfc40ed874b0032 0x660248635010a 0xf9a037c2550591)) (q (w 0x12431a81db004a 0x8cc3f4408f87e2 0xe401b80b50446 0x155c047847f01c6) (w 0x76c0e0815b0032 0xfc42ad80490c6a 0x1ba01bc08500ea 0x18d40ed8037005e))) (q (q (w 0xde00c83f10092 0x1a7201cc3190d39 0x2d0c1f8406f9042 0x6140ae408f8032) (w 0x2940178075006e 0x48a053c0850032 0x23c34e80a70b52 0x21413782c304ea)) (q (w 0x12431a83f103b6 0x23e00c80a5005e 0xe7413786cb0585 0xfc43b880210806) (w 0x23e00c84cf011e 0x9d42d487f90245 0x9bc0a182c30306 0x15540528021011e)))) (q (q (w 0xdc0c28019010a 0x4404883f1099e 0x16a45b181228043 0x9bc03a82c304ea) (w 0xfc42aa80a5005e 0xdc0c28019010a 0x18d40ed80210d3a 0x292c00cc3f10092)) (w 0x43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13893034107),(1,224854087524358),(6,15033811097),(7,123158188458017),(8,1990871),(9,1117019165250486383),(12,129),(16,9150548930943941197886),(17,100617059246218),(18,1581239),(19,1135009371148263485),(21,16711630971),(22,139102583791803),(24,1982587),(25,2072801),(26,66497856892333821558685842),(28,1121520566392225906),(29,8486434621845811880075),(30,75264672184532411711291544),(31,129207784038539),(32,114912791191707),(33,127558181658824),(35,106115422724241),(37,846779546229506194),(40,11677851755),(41,16644882551),(42,136903090692231),(43,12214788183),(44,124259109585010),(46,4575211410680483217436),(48,1058442681200550027),(49,9150548901257127247934),(50,62870636662092568835793031),(51,963884132261617799),(55,1121530462802215026),(56,69520835506151446830776454),(57,117659959230615),(59,12483256440),(60,16644751479),(61,1094501715393568943),(65,1121530462734835865),(68,846779546229506199),(69,1013430876128878737),(70,1121523314768486446),(75,1121523315909263513),(77,963868736749756550),(79,133605830647955),(81,116010826260627),(84,105563317280823),(93,5030616995679154355971632352591904),(94,58337164568266199873568790),(95,76170591614788971497127968),(98,12886081569),(100,15705006203),(102,7932924208295196278922),(103,15704973435),(105,136355683942519),(106,1099011912359174291),(109,5030567476263899027411862945005597),(110,623996741096430758035891011646),(114,4462667441652123926058495919726737),(115,136901748514951),(116,138542424932381),(120,133603213648028),(124,136905506881689),(125,563013179299782685),(129,8486511180290295414937),(130,12483526683),(131,1139539913509413070),(133,1761403),(137,9298276038911934242894),(139,126458199982199),(140,129206375022737),(144,15436791927),(148,38884584360818232744685062075351162912),(149,8634008573885799587975),(150,1117021364273741935),(153,864758206583922735),(155,576514084792033297),(156,8965964399369407094918),(157,4722659249284238778385),(158,563003285641371677),(159,1062978718568669323),(160,896269657999597593),(163,9298086840439994327101),(165,1499200),(172,1761394),(175,1121524965579432110),(177,1094498968627765394),(184,1058474020705149137),(185,73450729886136376067539078),(187,1058452027854938254),(189,106115422871705),(190,12483518599),(191,139104530170049),(192,15435948079),(195,16913350779),(197,9150512885652569923662),(200,3813556030728318759089056956727310),(205,1117010365802012700),(208,9150512902143969075257),(210,1094477526070321287),(211,1040455772025577647),(212,133056343752823),(213,1761358),(215,1094498968627798199),(216,824242854582960266),(218,71637525718743957326094478),(220,1058448728514551943),(229,9187537021627140530343),(231,74961001559291693955293216),(234,12550824050),(235,16912957563),(242,9297996753056968851518),(245,1040432681274704047),(246,1121525515402305711),(250,103366643630227),(251,8670987641970541060266),(253,8523328103945447071883),(255,35738154885145),(256,113259563843727),(264,9187519004481194475696),(268,1135035764528652463),(270,66498004475290311619412001),(276,1135035762783256687),(282,1058472919313989746),(287,1121523313359126711),(289,133605831131323),(294,139103993143472),(295,6420011929836523544601),(301,136345415245849),(303,4427506839405478608920),(304,136349643120727),(305,1121515068162769049),(308,549471593488007194),(309,6899906540717217112215),(321,123158188490785),(323,10470252679),(335,576496490458308633),(336,76170960747889306660421694),(337,97311141625888),(338,9187537021627946098841),(341,531455546046595094),(344,16309305533),(352,106115489980569),(358,220457719136328),(376,12282175635),(382,4464643543925894201366),(384,549472143847800858),(388,16711819465),(389,819721656997380128),(390,950324398467506198),(391,75264635291046463315312792),(394,136904768413846),(401,71032878427064847245377711),(404,4464503913093844484121),(405,702628616106106922),(406,576496490189807633),(409,129207784546474),(410,123158188392481),(417,1121530462734844065),(419,581888342203132635405441499168),(423,1117006520397463719),(430,14362787863),(434,4612231018861271253048),(436,13892960409),(438,116562259992721),(439,819718360006320198),(444,4722911475606074622008),(446,96768768532615),(452,616549754764057160756215906336),(457,534850550051387489403224064134),(459,517946396499173398),(460,927847086018904097),(467,9187518997881372934296),(469,85771571437601),(477,14564352151),(480,576527830432210991),(484,8523413688830437548166),(497,136903762043084),(498,9298212925839082635326),(499,1035927981665935530),(501,1013429225385042039),(505,8966176092743968186543),(506,123709622419609),(508,9187568549575324868784),(517,102816619372694),(523,1040455773166362759),(525,8965964399368870273158),(531,136903694672038),(540,10201727009),(552,85772108693537),(564,139103993200816),(566,8928800659505318387774),(569,1094503917638443174),(580,1135043461244567728),(587,1062978719844016334),(593,1040445325188653191),(594,864776898616983608),(597,1135033563760001135),(600,128658297176175),(602,12953321518),(614,292768064666468384),(621,136904701304998),(627,37783433413511580656353330),(647,4722915978654872363070),(648,127007083323537),(658,9298167937122211668057),(661,15705358447),(664,4543804506497560939118584090755216),(670,101717107851414),(675,127005875363990),(678,576527830432464951),(695,544755278406032920444407013520),(697,1116998272919207993),(700,797205857883873312),(701,71031291808897980798419078),(705,12885696545),(706,117657945956491),(709,1035941176476033082),(713,102816619479190),(720,932341341542989959),(727,1837521980254511180),(732,614073271218727776875710906400),(734,436896997308817433),(735,47834259308599),(736,16242262139),(740,4243043903368260165654),(743,1099011914909532372),(746,62868607263499693699891225),(748,62868607263499143944077337),(751,562985691509030944),(755,133603280773274),(763,1040455771018903687),(766,8965964399369407144070),(767,1116992773347090489),(779,138553499295945),(783,1053955575388168256),(791,15705161839),(795,8634116660276856479889),(811,15033958433),(830,1572927),(831,1035941176878686272),(837,1117015867252736089),(839,139103993036976),(841,576496490122706969),(850,1121530462130888874),(853,1761376),(854,63),(863,14832836817),(865,9150512907648506642489),(867,1094503917638443206),(868,864758206584176687),(869,16309174461),(870,96218677297201),(871,129756265054353),(872,1058448728514674830),(874,828762948495417479),(875,1094478076094898346),(878,129205569806511),(880,16712007869),(881,136354878636151),(882,136351656632407),(883,136353804632183),(886,12953297049),(887,127558450053296),(889,1094477525801844870),(892,133605831123122),(895,139103993397456),(897,1044962122311065775),(902,4722659249834732945440),(903,102814874558598),(905,4464404833902378016800),(907,9003105604190109925563),(909,1040432131049119914),(915,9150593972441799458873),(916,1117015867252465760),(919,8486524694388450672815),(922,48384350765111),(923,1062978718233223343),(924,8634004038396240904254),(927,106115490054319),(932,8966176092742692978826),(934,576496490391207965),(937,15704998011),(938,12886179873),(939,1040432130981970062),(941,842269348726947979),(942,927847088032440384),(943,576496490189815840),(944,1035945575864721494),(946,123708011667609),(948,136355281420464),(949,134156727894237),(953,1053965469784858720),(954,4612231017210057261081),(955,4464643538427195088921),(956,4611978786491785805853),(957,1058470171138973835),(958,517946946456313882),(961,12550873242),(963,1135044011000389808),(964,6161744005855072501830),(965,1135044010865787056),(970,133602944950422),(972,571996609764109536384279568406),(975,4538444041465041969177),(976,14228791503),(977,129207784136843),(982,139104597401820),(983,1843278),(985,545000429789265945),(993,127008761307337),(994,7084252354570109820987),(996,1117022465396703432),(997,136904298930380),(998,16712007896),(1001,12953452704),(1002,15101231313),(1003,1094477526070509718),(1004,1094477526070542490),(1008,864725217342586912),(1009,1094477526070411414),(1012,1135044010798678192),(1013,316948317427416042752398835737),(1017,563016481593212990),(1022,4464404833902378024992),(1023,9298280538115193675984),(1027,16443203754),(1029,531478088182710297),(1032,4722915986900672561199),(1035,16309305554),(1038,680108420825276486),(1039,102815746965565),(1051,1121530463540412625),(1053,1121530462130856089),(1054,4722911482202070376473),(1058,531473140380385305),(1063,8670987639222433071242),(1065,73450914556265487358607560),(1066,8560329705974331457736),(1068,136905574113496),(1069,8523413684433464967302),(1071,136905506832567),(1079,1062978719843991756),(1081,133606435250386),(1082,136905037242576),(1084,101167352135815),(1086,531455546046693398),(1088,48384350666807),(1089,1135035764461666505),(1091,100617059221639),(1092,66497229585940075653529739),(1102,106115422748825),(1108,1121529913382019285),(1111,792729753094414482),(1120,16980467932),(1122,139103053611165),(1130,1094504467595583690),(1135,127008761258150),(1138,1103508364825346222),(1141,12550750362),(1144,846779546028187787),(1150,1094477526137757862),(1152,1044962122311057582),(1154,12282282134),(1156,129207784562893),(1157,136903761952921),(1159,16711999704),(1160,1121525515402617049),(1162,139104597278907),(1164,136905506881719),(1170,136905506832571),(1171,136905507004632),(1173,8966153550553824026798),(1174,1058462474557808840),(1179,1134942844185083936),(1185,109962371137673),(1203,116009685147786),(1204,1053955574717079606),(1209,1058448728716075162),(1210,1094503917571096746),(1211,4722803379867624931353),(1214,123709890822301),(1217,8744693553474032943246),(1218,133605831155925),(1220,71031845175179849388621963),(1221,96218677125262),(1223,8670911078028834889870),(1224,119311374639250),(1229,96218408689806),(1230,136905037045961),(1232,1058470171071824010),(1233,128106460790951),(1238,16712015974),(1241,136904701427878),(1246,102816082509963),(1249,1040450824827379878),(1253,127008760782983),(1256,126457662529583),(1260,544988887132012576),(1261,10201341985),(1263,14362787959),(1274,121510397894802),(1278,71334297747769077682077728),(1283,8670987641421523443850),(1286,1008923976020402319),(1287,138553498763357),(1288,123709286932626),(1290,1040455770549117063),(1296,1053944579198673062),(1298,1135035764461805769),(1301,139104597401788),(1306,7896161342680993431751),(1311,134702523932838),(1312,96768768655499),(1315,134705946517679),(1319,7969822190145430036616),(1321,74961998034774437586477204),(1322,1008925627905581208),(1325,130305752514731),(1329,9298194954321929101383),(1330,101167351849095),(1334,1062978719843827886),(1337,136905574113464),(1338,101167352037523),(1352,1058449279075877039),(1359,136904701575352),(1367,1040432681274720431),(1368,4722911471757045719072),(1370,136904701567127),(1372,1121523315976356014),(1373,37783433413509929845137437),(1376,10469466139),(1380,16980582593),(1386,66498447197151379519078544),(1387,8633913992795529732231),(1388,117659959230487),(1396,127557241798801),(1411,128656685785135),(1413,463918595744325646),(1415,1837537373954220104),(1417,1040455772629491847),(1421,932341891634380939),(1423,70729798237268071574225031),(1427,1121530462734844057),(1429,8671019180364488376496),(1431,129206509478058),(1434,1094498968627724434),(1435,4612230989720387510304),(1436,9298212982471246872743),(1439,1053959967998656591),(1440,12953444512),(1441,136905506881729),(1443,68723436568605),(1445,8523413689380864647334),(1450,139103993299061),(1456,549472143847866410),(1465,73450914551752541345202310),(1466,12685074598),(1477,69823804974949733793915014),(1478,136345952133207),(1491,9150404794861318774800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a42017c0190ad1 0x2841d640378512 0x12605588eb100e 0x1d7203ac3fd01f1) (w 0x10b430f867f07e6 0x23e1e680f8810b 0x6433e803307c9 0x29659f86788123)) (q (w 0x246216862f0121 0x8cc0e48097074d 0x641428779056e 0x19f409080790d42) (w 0x4401980910cd6 0x23f2048c6210eaa 0x8cc3f040a78f12 0x19f40d7844b014e))) (q (q (w 0x1a2416e84b70eaa 0x2ae216867b0022 0x191411c84a50ad1 0x79205ac0190cfa) (w 0x19ac33e80b50156 0x10b433d84b70066 0x1e0c49540b58032 0x1a7a070c7d90326)) (q (w 0x19ac1428699016a 0x12dc0f240b58c42 0xa1433d86990156 0x10b4335867d0c42) (w 0x1822055c0190066 0x19ac14f8881011e 0x1a2434c82dd0c8a 0x19ac14280190022)))) (q (q (q (w 0x18840088117016a 0x1812047c0330d42 0x190405a829f00ea 0x45c04781470d0e) (w 0x10b4019866b0022 0x9d43f040758032 0x19f40c986d7011f 0x8cc03a80910eaa)) (q (w 0x5cc0478138816b 0x112c0538233016a 0x19f407081af050e 0x1ac425580910eaa) (w 0x2ac34a842d14c6 0x794008803300ea 0x10b433e80ab0956 0x48400c80750066))) (q (q (w 0x36c0cd40758022 0x72411981eb0422 0x19f428282b7056a 0x19ac01386890eaa) (w 0x1d422981af0066 0x23e00c80110122 0x75c33d80191021 0x2dcc0f985f6814f)) (q (w 0x23c053863502d2 0xcc008867d035e 0x24403a8453085a 0xb4c25f886e811f) (w 0x5ac40b84730722 0x114c0088007142a 0x21bc25f81c28157 0x2c1698195007e))))) (q (q (q (q (w 0x114c10481f90b9e 0x8242e7403f8022 0x114c01f885305a2 0x5c459540b58022) (w 0x243a481bb0dde 0x2dcc05a86f9166a 0x4405386350156 0x2ae229842d0066)) (q (w 0x2d622980110485 0x114c00882430155 0x24403a808f13be 0xaa008c0110cfa) (w 0x283400640758192 0x95c27d8b26811f 0x1ab421682a08123 0x4a2055c0190066))) (q (q (w 0x10ac2168457092e 0x2443ea40c986b2 0x195407d861c8123 0x18d206dc6870c82) (w 0xe54064800700e2 0x2b541d684510022 0x216441b87d50986 0x92c291838106ea)) (q (w 0x954107820d0416 0x10fc215842d0466 0x1c604884470886 0x2b52048c3f90155) (w 0x111c21f82150426 0xe0422180710a4e 0x4404840ab86ea 0xb2425e8a9f0156)))) (q (q (q (w 0x1c422385290986 0x13bc0d440918886 0x10ac54f87d50122 0x1c622180710a4e) (w 0x24609a81310bc1 0xeb41ca80a10add 0xb4c0588ad50426 0x114c0b888528157)) (q (w 0x79c5a386208163 0x1a64058869d0156 0x19ec322862f096e 0x111c221843f0856) (w 0x1a8421687d505a2 0x61436640c98066 0x2ac310832b0276 0x1a6413c81690162))) (q (q (w 0x18d42f7862f0cd6 0x10fc21584bb096e 0xcc0eb84470886 0x9421687d505a2) (w 0x19ec00c86590192 0x9241c940ab885a 0xcc05586a08193 0x640eb80dc8157)) (q (w 0x18e00c806281bb 0x38607589430461 0x1c40eb80ab00c5 0x18e21580330d5a) (w 0x22bc26080410e6d 0x10fc216804911d6 0x1063ea81930886 0xdec01880b10d31)))))) (q (q (q (q (q (w 0x10b40c387388093 0x2ae00c80330d5a 0x18d2058c0190a99 0x122020c4bb0082) (w 0x16c34483591616 0x2ac02080b1085a 0x10ac37385ef0c8a 0x1263d7806300e2)) (q (w 0x2c38788890fb1 0x2bc07080c70186 0x110c21f837b0faa 0x7f40128011088e) (w 0x18ba02dc04900c6 0x1ab4216802f0082 0x34c01887af00c6 0x106215807100b6))) (q (q (w 0x1240b4859300c5 0x18e00c83c080b7 0x7141be82010015 0x1a640b4805b1482) (w 0x1d7c16e86350392 0xf6c1208845065a 0x1e434f85ef0c12 0x1040a580910d12)) (q (w 0x124038842b085a 0x34a020c0190f5e 0x102024c6e308a6 0x7cc34e40418702) (w 0x1c60fc869c80b7 0x1a72055c4f10d39 0x13d434e40af89ee 0x30e270869c8163)))) (q (q (q (w 0x1a72070c4530d39 0x133c22c40e38de6 0x3d600c82b881d7 0x10da07dc0190875) (w 0x6428e410d8032 0x46e00c851e8223 0x146a091c0190a31 0xe2c34e41298032)) (q (w 0x4ee1c6869c8273 0x1a720a1c4cf0729 0x642a24147871e 0x54e0fe869c82a3) (w 0x1d7a0abc0190e19 0x133c22b415d8032 0x5963eb869c82c3 0x1a720b8c85f0d39))) (q (q (w 0x22a434e417390e6 0x626363869c8307 0x1faa0c6c0191079 0x235434e418f8032) (w 0x66e2e7869c832f 0x1a720d1c9190d39 0x35434e41ad930a 0x6ce429869c81ab)) (q (w 0x1a720dbc6d70d39 0x249434e41c391fa 0x74659a869c839b 0x34a0efc9750d39) (w 0x133c0d440d3899e 0x79600c83788353 0x73a0f4c2b10d39 0x27c34e41cf8032))))) (q (q (q (q (w 0x4de00c8136813f 0x16e20f9c41b0d39 0x17f434e41f98032 0x8062f3869c83fb) (w 0x44a102c9270d39 0x643494113899e 0x8465a1869c841b 0x1a72109c0190e99)) (q (w 0x644bb42158486 0x88600c850e8437 0x1a72111c7170d39 0x641a342318d96) (w 0x90e00c8ab08477 0x91e267801908d9 0xc2129c76b0d39 0x1f8c34e4031899e))) (q (q (w 0x99e26785c084cb 0x1a720d2c1a50d39 0x3c434e417f82fe 0x6600c80ba81e3) (w 0x1a7205dc1630d39 0x1ec34e4163835e 0x3e607c869c80f7 0x1a720d7c7950d39)) (q (w 0xfc34e4085810a 0x2d605a869c807f 0x17aa008c0110d39 0x83c51f426d974e) (w 0x2b240ed87e884df 0x9ce356802e84e3 0x197a13bc47f0961 0x1a5a13dc6550966)))) (q (q (q (w 0x142c07c4281971a 0xa1634483eb0dce 0x2842143c3fd01f1 0x4943e9428b8142) (w 0xa4e03281f2851b 0x1b3c4d18983095d 0x1a40e2837315d2 0xa6e23c811a8533)) (q (w 0x46e017811b0259 0x542094c2390251 0xa5c51541518942 0x34047899a853b) (w 0xa860ea80c2853f 0x10c48886ff0c2d 0xd6407d40438d7e 0x21c026800a854f))) (q (q (w 0x1a7a026c1dd00ca 0x632032c6a10fe6 0x19425d86850226 0x11c40f680ea80cb) (w 0x9c3e286768227 0x2c1c046812c831b 0x1a2434583b2811b 0x34402a86e3085a)) (q (w 0x10bc04e83850166 0x3ea0f6c09d0362 0x10b41ac87730d16 0x4ac190835704e6) (w 0xe440a182d3046a 0x2c03380550002 0x1a2c07d872880cf 0xc841ab842d06b2))))))) (q (q (q (q (q (q (w 0x50c03382d3046a 0x15400a80c70722 0x10bc04e81ed0016 0x10b4007406792ce) (w 0x9404e80670362 0x1fc12480f280cf 0x7ec22a80ba80ff 0x1614006807f00c2)) (q (w 0x264400280c9085a 0x50c1c883a305a2 0x19c2178585013a 0x454087898880ff) (w 0x16c05d821708aa 0x31e012815500f6 0x326113845503a1 0x204520806103d6))) (q (q (w 0xd5c03f80df018e 0x50c1c883a10746 0x1614006806b013a 0x1fe033842d085e) (w 0x1143ab80c9038d 0x34035807f0636 0x50c0338585085a 0x1a7a033c09d085e)) (q (w 0x534224407f9076 0xe8403f408186e2 0xb5c4c883b70a0a 0x1fe1c88689070a) (w 0x1fa03dc24900f5 0x27400e80d10166 0x1af2033c067078e 0x9c329407f8a4a)))) (q (q (q (w 0x1bc3e44027831a 0x541ab849514b6 0x1be00e801b046a 0x19b2063cb8d0765) (w 0x130c29180c7017e 0x7240ed833500de 0x6c059837d0b42 0x10b43d6800d0372)) (q (w 0xe4416883a113ea 0x45c1c286891322 0x740a1801b046a 0x274033807301ae) (w 0x11d422a821480df 0x341be8b1f0986 0x6c002832106ae 0x10b40378015003a))) (q (q (w 0x50c03380d700e6 0x1be04e839105a6 0x1bc040801b053d 0x35c039899113ea) (w 0xba033c067013a 0x10bc033402f83ae 0x1be169839080cf 0x5d2039c3970cb1)) (q (w 0x2060128ac90f0e 0x9c204ec28f1521 0x9d434740bf84aa 0x8e407a87130392) (w 0x23145aa8128818f 0x129c263824d08f2 0x35e0d6819a8193 0xb4c18f80b5109d))))) (q (q (q (q (w 0x5640e882090336 0x8d40b580e1085a 0x74206fc005000e 0x2caa01fc0e1007e) (w 0x26840dd807100b2 0x104216803f0012 0x624070885b02b2 0x29b201fc0df046a)) (q (w 0x58c42789a10926 0x2405d407182b2 0x3840ac842d00e2 0xfe11a803f02d2) (w 0xc7c004839102e5 0x77c16a82e305ce 0x1c601f80e10666 0x10b418f800505dd))) (q (q (w 0xfc19981df0272 0x5cc070807105a2 0x2d84266865280e3 0x3ce171892c81bf) (w 0x28d417581470015 0x3cc43782cf02e6 0x65c022803f01c2 0x10b4437404580e2)) (q (w 0x116070804505a6 0x12fc05a81c5109d 0x6cc00289cb003e 0xb4401f815905de) (w 0x1c40228493085a 0x56451a404581c2 0x3ce022803f02e6 0x7440b180090331)))) (q (q (q (w 0x66c0dd82091202 0x237c18382e70dde 0x114038803f01c2 0xfc21680f2807f) (w 0x11614781f4807f 0x4038c1590861 0x239406140f38062 0x1043e482d10722)) (q (w 0xfc08581630922 0x2c073815301e6 0x33e06781930062 0x33c079c28f036d) (w 0x33e07f80fd0062 0x8bc266826b103d 0x72407a82330456 0x5a40a581930382))) (q (q (w 0x3fe148868e81eb 0x9fc180818507cd 0x2fc2af802501ee 0xdc2c540f783b6) (w 0x12dc255862501ee 0x76c05f8ac9068a 0x78c02c803881ef 0x2d1c21580410646)) (q (w 0x36c25586550c3a 0x76c07b86dd085a 0x5240128ac9017e 0x16609d82d48073) (w 0x8c429384851322 0x2fe055820b0dc2 0x36e33581310c11 0x244301812f0bd5)))))) (q (q (q (q (q (w 0x35e0ac80d68123 0x61a07bc1590429 0x41c460410f807e 0x4563568220820f) (w 0x7f2094c02b04e5 0x1e8c4de412b851e 0x1ab4123412f940e 0x4ee01882728273)) (q (w 0x7fa0a1c6ad0e25 0x3ac23b414784f2 0x536356821e8293 0x1ff20bac6ad0449) (w 0x1ab44fe418d8d5a 0x63e356818e832f 0xca20ccc6ad0f31 0x1ab40fc419b8d5a))) (q (q (w 0x6c6356823a835b 0x29a00cc6ad0031 0x1ab406e40a78d5a 0x646356819081bb) (w 0x192010c6ad0041 0x1ab408d40658d5a 0x31e35680c68237 0x3d206fc6ad01bd)) (q (w 0x1ab401740f58d5a 0x7c00b8356805f 0x6ce2828776803f 0x11520dbcad71441) (w 0x14142ec41d18646 0x7b60b6890483bf 0xa0a0fac1a904e5 0xf5409141f9885a)))) (q (q (q (w 0xd6414d84ca8247 0x92c051899083f7 0x28e0ac81a302e2 0x1dec035875702c1) (w 0x5a426d4159832a 0x444269887c82e3 0x48413941fd8472 0x5429e8a6483ff)) (q (w 0xcc0174015802e 0x19ec0eb8132802f 0x4ce0198025085a 0x266c0e280c50545) (w 0x1e413c81330c6a 0x5b435086590cd6 0x542158033004a 0x82e4e886c88267))) (q (q (w 0x75c0998053004a 0x37210ac033085a 0x24433585df0956 0x7144cd81c90046) (w 0x9410a863502ce 0x10ac019842d000a 0x9ca048c133002a 0x4cc02980910b16)) (q (w 0x14e01981d7085a 0x944041820910f1 0x82c31a408380a6 0xcc0eb842d004a) (w 0x37644381ed0123 0x37400d801d1365 0x9c06f413380a6 0x78c1038035043a))))) (q (q (q (q (w 0x109c1a18879087a 0x945ba826f0496 0x5f401981d7000e 0x6140e4808300a6) (w 0x6c00a81c706fa 0x10f4103811c802b 0x92c213834310f2 0x14c0be8b7504de)) (q (w 0x4cc00a8090806b 0x5b401a401581ba 0x5428580110242 0x562158689004a) (w 0x10b401ac0630cf5 0x39c06940538062 0x14e00a842b00a6 0x5b400e81b90291))) (q (q (w 0x5402986350b26 0x4940ae401d82da 0x30c11183bb0892 0xdf40e48b7504de) (w 0x5940a9814b0082 0x10ac0b681c30466 0x3cc0ce801d002a 0x9400e8011007e)) (q (w 0x58a00ec015000a 0x61c029c45503ea 0xc40fa406393a2 0x30a048c9d10107) (w 0x1f2413782d11422 0x3cc24880e70082 0x2440a981630022 0x1c012801b00c6)))) (q (q (q (w 0x7400a842b0066 0x1241394007885a 0x4422a80cf01ce 0x10ac012816304ca) (w 0x10b400e89d1002a 0x10b44e88083000e 0x52003c01d0856 0x10b4258842b00a6)) (q (w 0x6e0198187003a 0x281c36881610349 0x1c31a81670036 0x142168015003a) (w 0x1e2ef84aa800b 0x33200ac0d913b5 0x5a40f581950406 0x72c23a401b8e36))) (q (q (w 0x243c23f83bd07c6 0x12ec25b86350d32 0x76217862f0cf6 0x7421780cb039d) (w 0x1942024c5470d56 0x101c34f88c10472 0x5740d0826d026e 0x1a029c66b0bbe)) (q (w 0x1240b0867f020e 0x10ac217807100a6 0x151a003c6ab003a 0x682024c1690792) (w 0x1240ae80190966 0x3ac258861f082e 0x1c40ed81dd000e 0x72400e842b085e)))))))) (q (q (q (q (q (q (q (w 0x66120815c800f 0x52c32081e70f65 0x12ec30286850032 0x7240038635001a) (w 0x158c215842f00e2 0xa9c2344007803a 0x12ec583818b014e 0x9742b18635001a)) (q (w 0x1261ac85d48033 0x6c34c405381f6 0x6433d862f096e 0x10ac00e86ab000e) (w 0x1ecc304401b885e 0x18e322869f0ac6 0x32435082790319 0x18c376866b0472))) (q (q (w 0x18bc34f864503ce 0x1a82041c5631582 0x1df413a82790d1e 0xa5c07486208123) (w 0x24433582c10dda 0x18bc32281e700c6 0x1c00c801b0106 0x10ac038801d0d56)) (q (w 0x56c0a64007885e 0x61416181c10466 0x79c3be826904ea 0x19ac55d86a08033) (w 0xa241488a0f0c42 0x18d4548869f013a 0x74085862f0976 0x10bc21580710356)))) (q (q (q (w 0xc2a00dc0070cb2 0x1a640ed866b01ea 0x1a7c25d84b70c6a 0x19640e4862f0cf6) (w 0x10bc00e80070036 0xc52003c10b04e6 0x1a6434f847f156a 0x140428685090c8a)) (q (w 0x10ac2178071000e 0x76437683aa800f 0x160c00dc00d051a 0x76003842b0d56) (w 0x7435589db000d 0x83c10180c2800f 0x18e3a98272803b 0x61a041c1350be9))) (q (q (w 0x2463a98007005a 0xb3204ecb070c69 0x97c2cf827d02a2 0x5e41e783d3048a) (w 0xe5c0ba8243021a 0xbd407d40c983ce 0x103458785af076a 0x24604882728197)) (q (w 0x2152066c2750285 0x1c07584b1144a 0x1a5a067c42d0066 0x188433586a1027a) (w 0x37e003868881bb 0x39e34b860907ae 0x34e00380d30275 0x3a6003825b0d11))))) (q (q (q (q (w 0x3ce00382610d11 0x3d6018813901bd 0x26b2067c277019d 0x1f34216867b096e) (w 0x64c52386a4820f 0x3cc08380f48217 0x812079c3cd01ce 0xac00381ff079a)) (q (w 0x8c2015c0e901e6 0x17c2df8191070a 0x18d2083c0df05ba 0x43c34c81070216) (w 0x19ec4ef827300ea 0xcc00380b70c8a 0xac0d180df085a 0x3cc07383cd01d2))) (q (q (w 0xfc009402b8c12 0xfc3b04075825a 0x51c32240a5814a 0x68c085867f0b16) (w 0x274425886350422 0xf6c03a82050956 0x10b40528033079a 0xfc30740e9800e)) (q (w 0x181425b84b30c1a 0x3cc073842d01d2 0xd640ef402b8056 0x37c34f814b0436) (w 0xdcc4c781e081cf 0x129c0cb8351069a 0x1dd435040e981fe 0x1a5a07fc24101e7)))) (q (q (q (w 0xb5c1b740e781ce 0x3ac2958199020f 0x19141cb865901d2 0x3fc15780070d12) (w 0x2b64344802b0bfe 0x8f432240e9800e 0x1ce039864481ff 0x1cc335802d01e5)) (q (w 0x10c456c80e901fe 0x1c073868901a6 0x5434b40738d3e 0x1c03c407380e6) (w 0x4069c27300f3 0x86a000c07300e2 0xac2b180498092 0x1a7c0a580070d12))) (q (q (w 0x622000c6970002 0x2dc1da82d70536 0x94007800081cf 0x3e03b82728003) (w 0x8600080070041 0x840eb80c70c89 0x1c34486e5001e 0x139414e400f8002)) (q (w 0x1de0eb802b0f3e 0x1912063c0e10331 0x1a7c010866b00ee 0x1b940318001001e) (w 0x3e00380010d12 0x56c23082350d5d 0x8644082ab05ae 0x6b40ad81c91441)))))) (q (q (q (q (q (w 0x8435a80510556 0x1cc015864f0172 0x3c00386890dca 0x1b9402480010bfe) (w 0x401580070d12 0x192422e81e48043 0x12607f80e71016 0x31c34c84610335)) (q (w 0x3fc02485bd05ae 0x1c344802b15b2 0x1a2437280730d3e 0x12600780070002) (w 0x14407d81db03f5 0x2882031c63f0c96 0x6640bf821908d6 0x16f402882d703b6))) (q (q (w 0x101c335869b0a56 0x1a7c07f8063021a 0x1b94039802b15b2 0x3c00380010d12) (w 0x14a007c0490042 0x1a7c00386890dca 0x1e7a010c0010056 0x38c1c280c309ca)) (q (w 0xec0bb806d0766 0x1a6412780070d12 0x19143358273016a 0xac0388ad90d3e) (w 0x434486e500e6 0x126010800f000e 0x8f405c8141018d 0x124048866a80a7)))) (q (q (q (w 0x1c00086890dca 0x1b7431a40498042 0x1cc02986990972 0x4322869f0d12) (w 0x128c3874001800e 0x283c0ed82890402 0x1a6c295810d00a2 0x19ac01680010c5e)) (q (w 0xac00780210092 0x5434b800700e6 0x52c2b940018d2e 0x1a7c01980f30482) (w 0x1914012800101be 0x942ea866a801f 0x1a7c020802b0c8a 0x1c007803f0dc6))) (q (q (w 0x8f4079400f8002 0x37c00780330d3e 0xb740d940158002 0x1a7c21686990cf6) (w 0x37c0078015007e 0x9406d400f8002 0x18d45a080da802b 0xcc00a864500ca)) (q (w 0x1a240928001085a 0x11c3104015800e 0xcc0eb8439024e 0x274425a402181b6) (w 0x1b8c06d802104e6 0x3c0928015007e 0x3e000842d000e 0x10413985d50c3d))))) (q (q (q (q (w 0x14140198187085a 0x401580df0d3e 0x4c430f4015801e 0x61c216801504e6) (w 0x37c34f85050066 0x9ca00ac001001e 0x11e408d402192d2 0x9cc58386350432)) (q (w 0x61c2168021047a 0x37c34f85050066 0x54012802b001e 0xeca000c6090002) (w 0x1c218400f83fa 0x860518000802b 0xb606f805701ea 0x4a40e68385031d))) (q (q (w 0x37c07a80010056 0xc3c460402d805a 0x11e000800709f2 0x1262a3809b155d) (w 0x43f481c9126d 0x1262029c0010496 0xa02bc4bf0376 0xe241da80cb05be)) (q (w 0x61418080010056 0x158c2af805703ee 0x1c34480b7005a 0x435082790496) (w 0x10c29880dc8007 0x24c3e686e103ba 0x7c411680030f16 0x242434c800b14ea)))) (q (q (q (w 0x4125814b00aa 0x5640b0802b0cb2 0x196402980070862 0x52c000824b008e) (w 0x10e0c086348007 0x11c32c80530006 0x4125802d0296 0x124028869a8007)) (q (w 0xb412580030a56 0x4003843100aa 0x29c31a40038d2e 0x45434c40478ac6) (w 0x92c02380490cf6 0xc019842d000a 0x1a24016855f0002 0xe00080a3000e))) (q (q (w 0x19ac32285c90cb1 0x8dc43e4047816e 0xe1406181e30c8a 0x2ac2b1802b0766) (w 0x11c05b866b0002 0xb400386890006 0x4125823e8007 0x2642bd852a808f)) (q (w 0x7bc116858501a2 0x1c21880550496 0xb402380430002 0x161411640498006) (w 0x274431a824b140e 0x7bc02381610962 0x1242168001000e 0x6c2023c003005a))))))) (q (q (q (q (q (q (w 0xc322866b0152 0xf454f4049808e 0x11fc089403d94e6 0x401583b505ae) (w 0x2b64344802d0ac6 0x1460038003008e 0x7240e98ae90bdd 0x11fc322866b041a)) (q (w 0x1c21880470002 0x14aa023c0510c6a 0x10c023802d0092 0x33a023c02d008e) (w 0x12ec3d74049885a 0x11c01680510c6a 0x2744097863480a3 0x10b4024805102c2))) (q (q (w 0xc0168001008e 0xac18681cc808f 0x1c56c86890002 0xc01685630042) (w 0xa2c0e64003808e 0x1f2c1a086e1023e 0x1ffc0c1847f088a 0x10401f820510ea)) (q (w 0x1c0fa40218066 0xe06d80028057 0x5ba023c9df04e5 0x26744e1848f003e) (w 0x2a7c55c815f0612 0x940038271007a 0x1c218800104aa 0x64322401f8006)))) (q (q (q (w 0xa5414486591582 0x158c2af873f03b6 0x18d4012800104aa 0xb400186990972) (w 0x1cfc0214019803e 0x84412a8a55017e 0xb400f8001000e 0x2a7a00cc0190006)) (q (w 0xb4024847f1222 0x412a80010032 0xe45a0401f8006 0x7c01cc9d10c6a) (w 0xb400180010092 0x23200fc019085a 0xe4258403d807e 0x104216801f007a))) (q (q (w 0x428a802d0032 0x43c13940018006 0x600086088007 0x3400cc1590045) (w 0x1d6c32c401f8002 0x3ac0d383550046 0x40068169003e 0xb61408688803f)) (q (w 0x7c3224039800e 0x3c34f401f802a 0x7c007c0c10cd6 0x158c00386890072) (w 0x64000401f81ea 0x153c2ef807e8033 0x12fc0e4826f16ea 0x6407587031696))))) (q (q (q (q (w 0x400681690296 0x20742a34039800e 0x6407581a705ae 0x3401c80070d12) (w 0x1a2200cc5630002 0xb4007c645001e 0x7c00c80070ac6 0x243a00cc0f5002a)) (q (w 0x5400c8001054a 0x11c41e68106803f 0x7c075847f121e 0x1c00c81710d12) (w 0x11200cc001001a 0x195c00c401f81fa 0x262c1a781b48033 0x7741b9829f0d9e))) (q (q (w 0x40068069000e 0x8e01180008073 0xf6485825704c5 0x58400a877b0045) (w 0x10e000800d0032 0x1c0d48281001d 0xf4021801901be 0x640b080151212)) (q (w 0x99c015400f8002 0x642958019001e 0x240cf400f801e 0x44c58373009a) (w 0x4644be808a8013 0x5600081dd0a22 0x10b400380051715 0x1a7c0f184e68033)))) (q (q (q (w 0x640b88aaf0896 0x158c01880010492 0x12dc34c80330d42 0x3d433d84bb0c6a) (w 0x196200cc00f085a 0x1a7a015c3970362 0xac1198239012e 0x18d400c864506ba)) (q (w 0x19ec25b84bb0d32 0x4003866b0c5e 0x6607a800f085a 0x12ec34c80150c69) (w 0x314317867b096e 0x3c21680190eaa 0x2f432c400f81ea 0xdc082864506ba))) (q (q (w 0x400386ed03b6 0x2d0200ac00f004a 0x1a8200cc001029e 0x19141ae86590192) (w 0x3641608297141e 0x94344850b055e 0x5434b8267000e 0x5ec00780010dda)) (q (w 0x1a5c00d800f0002 0x3c00c800f0002 0x1a242858034801f 0xc41b48635000e) (w 0x1222007c001001e 0xa5c0db8a210102 0x400681db0582 0x3c03d8000802b)))))) (q (q (q (q (q (w 0x95c0558a728037 0x84a015c00f0002 0x1914310869f0472 0x6c32c802b0063) (w 0xd63358001001a 0x65401382a31635 0x30c22a800b0162 0x16c05d86d500ce)) (q (w 0x1c12482f1035e 0x4006800f0002 0xd5c0de84c8804f 0x1e8459784a9062e) (w 0x35c440845505ae 0xf3432283f71216 0xc401bc0f90156 0x1a24000800d0cb2))) (q (q (w 0x1c43358035004e 0x32013c007001e 0x1fa018c0010036 0x1c0ab83b504f2) (w 0x19b417e8674806b 0xd60038689006a 0xd416b84c106ad 0x30c0e480b10cb2)) (q (w 0x1ac18d81951636 0x2cc0338455027e 0x16c05d86d50016 0x3c12482f1035e) (w 0x1c3718001001a 0x28c00780710062 0x1640054031801e 0x1dec4848b130f86)))) (q (q (q (w 0x2e00780e102e6 0x276412182f500b9 0xa0459b83b50e6a 0x19141ae86590d3e) (w 0x1a24372866b0d2e 0xc40138109000e 0x3201ac02b004f 0x1c3448001006e)) (q (w 0xc40138035001e 0x22013c00f00e2 0x1c4000800d0072 0x23c0078755024a) (w 0x9c0008007066a 0x742018c02b0013 0xfdc06b836d03ba 0x405180f90156))) (q (q (w 0xcd40048031001e 0x1c4000800d004e 0xa5c59c4009801e 0xb040058a2103d2) (w 0x34007800103b6 0x2400780710002 0x1da424881e8804f 0x76c16080150206)) (q (w 0x94000800d001e 0x74200ac009004e 0x1cfc05f81e906ce 0x5412c81db04e2) (w 0x1c0388009004a 0x26000800d001e 0xa4405882231229 0xa6200ac00f000e))))) (q (q (q (q (w 0x3b4077815500fa 0x2bc3d088830802 0x12c044809501aa 0x75400d80070402) (w 0x2400a800b01e2 0x4006800f00e2 0x1c016810c8017 0x2400a8a0f0eaa)) (q (w 0x1394091869e802b 0xd5c190806f0186 0x5ac23a84c308f2 0x7cc174806d0946) (w 0x7c14780e111e2 0x1a2437280f703aa 0x5400380090036 0x4006800f00e2))) (q (q (w 0x264407c40158056 0x400381cd003e 0x102c01d4027801e 0x30c05080670202) (w 0x75422a8a4712e6 0x1c4007800101ee 0x24000800d001e 0x1cba018c015005b)) (q (w 0x3c07b81d5051e 0x2400a8031006b 0x1a9a00ac001001a 0x19b4015800b019a) (w 0x1c40fc801b0c8e 0x54000800d001e 0x77419a815c8017 0x7cc39384a30392)))) (q (q (q (w 0x6c336828f004e 0x34004800f00e2 0x2e00580150002 0xd40044015805a) (w 0x2c00a8001001a 0x40bd800c8017 0x8a004c00b0012 0x5a005c1dd00c2)) (q (w 0x2400386890dca 0x4b459b8228801b 0x1914006827b0c3e 0xfc21680330036) (w 0x1b22006c00f0012 0x3c01f8b0700f2 0x24216803303ae 0x812006c00d0c6a))) (q (q (w 0x4007800d07fa 0x484017400d8012 0x240198007001a 0x294c2bc84ca802b) (w 0x162c2558249015a 0x10b402080150cfe 0x340008011028a 0x8e00780090066)) (q (w 0x162c0098b370955 0x8c32280150cfe 0x34004842d0066 0x341438000801b) (w 0xa12006c009001e 0x240008025000e 0x5600b80088027 0x2742009c00d0026))))))))) (q (q (q (q (q (w 0x6431a8b07007e 0x5e004842d001e 0x4aa006c00d0026 0x16004800f000a) (w 0x440068007008e 0x3c0048033021e 0x2401a80108027 0x66009800d001e)) (q (w 0x9d433581430d3d 0x304006805f0322 0x1a2421686990cf6 0x4400281170c8a) (w 0x1c006800f0012 0x9c00c86350026 0x34004800f0022 0x3400480010eca))) (q (q (w 0xe1427282a08027 0x11241e683b30222 0x84096897d0472 0xcc020803f1106) (w 0x40a280850ac6 0x4400286450182 0x4c0528017001a 0x1c0078009085a)) (q (w 0x274401a86348033 0x4c00b80110032 0x34004842d001e 0xcc0eb80d2801b) (w 0x12a43e440138012 0x241fd83f50082 0x3c14340198002 0x4e00980010012)))) (q (q (q (w 0x12c409a800b0be5 0x12dc31a801b0cfe 0x10b4009800d0976 0x18dc04e401b8012) (w 0x24216800f007e 0x12c400586348043 0x6c1cc802113a2 0x242168013001a)) (q (w 0x6fc04f88ae8017 0x2884072808708d6 0x22c0ee804f0996 0x25f4041801b8892) (w 0x401f88830c3e 0x3409280330082 0x24216800f0022 0x8625d86350966))) (q (q (w 0x11e412984e506c9 0x11240ee84cb03a2 0x8e400c85f30047 0x19fc25884ab026a) (w 0x12ec25b86350042 0xcc00681250082 0x1d400586450ac6 0x24009842d001e)) (q (w 0x25f400d86348043 0x401f8883160e 0x3409280330082 0x6e004842d001e) (w 0x12c431a80190045 0x1b0c1cc801b13a2 0x10403a80210d0e 0xcc008800d024a))))) (q (q (q (q (w 0x2421680130ac6 0x4143800f0016 0xa005c009001e 0x1432285130066) (w 0x2400780110016 0x32001c0070d12 0x27d400e4005818a 0x25f4014801f149e)) (q (w 0x400380190892 0x2400681250082 0x440058013801e 0xc0028009001e) (w 0x6600780f6800b 0xc00c800508a9 0x9c00540038016 0x24001800f0022))) (q (q (w 0x77414782928007 0x401f8083000b 0x3c00681250082 0x12ec31a84b30012) (w 0x6625d8635006a 0x458380050c69 0x3c00681250082 0x4a002c009085a)) (q (w 0x240078005007e 0x21400c8399004e 0x34216800b0006 0xe00780090022) (w 0x191428980170029 0x1c3448003004a 0x340928001113a 0x6)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h45 h79 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1280,Z2270,Z3924⟩,⟨Z399,Z1514,(R u120 Z2679 120),Z4109⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1814 34),(R u63 Z3019 63),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z984 18),(R u120 Z2057 120),Z3328,(R u18 Z984 18)⟩⟩,⟨⟨Z139,(R Z1364 u155 155),Z2375,(R (R Z3951 u45 45) u109 109)⟩,⟨(R u65 Z450 65),(R u63 Z1562 63),Z2773,(R (R Z4132 u45 45) u109 109)⟩,⟨Z722,(R (R Z1903 u97 97) u109 109),Z3111,Z722⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3602,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1413,(R u111 Z2465 111),Z4038⟩,⟨(R u15 Z531 15),Z1649,(R u120 Z2901 120),(R u15 Z531 15)⟩,⟨Z814,(R u98 Z1950 98),(R Z3199 u190 190),Z814⟩,⟨(R (R Z1177 u95 95) u119 119),Z2205,Z3773,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R Z1468 u157 157),Z2613,Z4062⟩,⟨Z598,(R Z1769 u33 33),(R (R Z2961 u123 123) u125 125),Z598⟩,⟨Z935,Z2026,(R u63 Z3240 63),Z935⟩,⟨(R (R Z1229 u84 84) u86 86),Z2242,Z3895,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 (R u82 Z1323 82) 90),Z2341,(R (R Z3930 u45 45) u109 109)⟩,⟨Z404,(R u90 Z1527 90),Z2700,(R (R Z4114 u45 45) u109 109)⟩,⟨Z671,(R u98 Z1836 98),(R u63 Z3029 63),Z671⟩,⟨Z1027,(R (R Z2089 u33 33) u45 45),Z3378,Z1027⟩⟩,⟨⟨Z185,(R Z1388 u95 95),(R Z2379 u109 109),Z3958⟩,⟨(R u90 Z488 90),(R u63 Z1571 63),(R u120 Z2782 120),Z4140⟩,⟨(R u15 Z779 15),(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128),(R u15 Z779 15)⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3635,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u90 Z1423 90),(R Z2487 u128 128),Z4044⟩,⟨Z547,(R (R Z1657 u95 95) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z547⟩,⟨Z819,(R (R Z1982 u47 47) u167 167),Z3220,Z819⟩,⟨Z1182,(R u111 Z2214 111),Z3800,Z1182⟩⟩,⟨⟨Z336,(R Z1473 u157 157),Z2623,Z4068⟩,⟨Z612,Z1791,(R (R Z2989 u26 26) u50 50),Z612⟩,⟨Z961,Z2041,(R (R u63 (R Z3247 u47 47) 63) u191 191),Z961⟩,⟨Z1251,Z2255,Z3902,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 (R u82 Z1331 82) 90),Z2345,Z3937⟩,⟨(R Z429 u137 137),(R u90 Z1533 90),Z2733,Z4121⟩,⟨Z701,(R u98 Z1840 98),(R u63 Z3036 63),Z701⟩,⟨Z1063,(R (R Z2112 u97 97) u109 109),Z3493,Z1063⟩⟩,⟨⟨Z194,(R (R Z1393 u95 95) u123 123),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4018⟩,⟨(R u90 Z504 90),Z1617,(R u63 Z2817 63),Z4157⟩,⟨(R u15 Z783 15),(R u98 Z1936 98),(R u63 Z3135 63),(R u15 Z783 15)⟩,⟨Z1136,(R (R Z2191 u47 47) u171 171),Z3642,Z1136⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1430,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4049⟩,⟨(R Z560 u79 79),(R u98 Z1736 98),Z2919,(R Z560 u79 79)⟩,⟨Z823,(R u111 Z1993 111),(R (R Z3226 u125 125) u128 128),Z823⟩,⟨Z1188,Z2226,Z3842,Z1188⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z4074⟩,⟨Z616,(R Z1795 u97 97),(R u90 Z2995 90),Z616⟩,⟨(R (R Z965 u81 81) u84 84),Z2046,(R u63 Z3270 63),(R (R Z965 u81 81) u84 84)⟩,⟨(R u90 Z1264 90),Z2259,Z3909,(R u90 Z1264 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1341,Z2369,Z3945⟩,⟨(R u65 Z443 65),Z1542,(R (R Z2748 u119 119) u125 125),(R (R Z4127 u45 45) u109 109)⟩,⟨Z718,Z1888,(R Z3092 u188 188),Z718⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2128 34),Z3553,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z1401,(R (R Z2459 u47 47) u176 176),Z4032⟩,⟨Z522,(R Z1631 u160 160),(R u63 Z2824 63),Z4165⟩,⟨(R u15 Z787 15),(R u98 Z1943 98),Z3184,(R u15 Z787 15)⟩,⟨(R Z1155 u151 151),(R u111 Z2197 111),Z3703,(R Z1155 u151 151)⟩⟩,⟨⟨(R u15 Z308 15),Z1439,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4055 u45 45) u109 109)⟩,⟨Z565,Z1751,Z2946,Z565⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2011,(R u63 Z3234 63),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1216,Z2231,Z3854,Z1216⟩⟩,⟨⟨(R Z378 u136 136),Z1504,Z2647,Z4103⟩,⟨(R u15 Z630 15),(R u34 Z1802 34),(R u90 Z3004 90),(R u15 Z630 15)⟩,⟨(R u18 Z972 18),(R u120 Z2053 120),Z3317,(R u18 Z972 18)⟩,⟨(R u90 Z1271 90),Z2266,Z3916,(R u90 Z1271 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u90 (R u82 Z1316 82) 90),Z2271,Z3925⟩,⟨Z401,Z1515,Z2681,Z4111⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1826 98),(R u63 Z3023 63),(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z985 18),Z2059,Z3353,(R u18 Z985 18)⟩⟩,⟨⟨Z146,(R Z1366 u155 155),(R Z2376 u109 109),Z3952⟩,⟨(R u65 Z452 65),(R u63 (R u15 Z1563 15) 63),(R (R Z2776 u50 50) u56 56),Z4135⟩,⟨Z723,Z1905,(R (R Z3118 u123 123) u128 128),Z723⟩,⟨(R u18 Z1082 18),(R u98 Z2152 98),Z3613,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1418 u26 26),(R u111 Z2466 111),Z4039⟩,⟨Z541,(R (R Z1654 u95 95) u128 128),(R u120 Z2904 120),Z541⟩,⟨Z815,Z1955,(R Z3200 u190 190),Z815⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 Z2207 111),Z3774,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z330,(R Z1469 u157 157),(R Z2615 u179 179),Z4063⟩,⟨Z600,Z1778,(R (R Z2964 u123 123) u125 125),Z600⟩,⟨Z937,Z2029,(R u63 Z3241 63),Z937⟩,⟨Z1235,Z2252,Z3896,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 (R u82 Z1325 82) 90),Z2342,Z3931⟩,⟨Z405,Z1529,(R Z2722 u181 181),Z4115⟩,⟨(R Z695 u142 142),(R u98 Z1837 98),(R u63 Z3030 63),(R Z695 u142 142)⟩,⟨Z1037,Z2093,Z3420,Z1037⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1389 u95 95) u123 123),(R u127 (R u111 Z2414 111) 127),Z3959⟩,⟨(R u90 Z495 90),(R u63 (R u15 Z1572 15) 63),Z2787,Z4153⟩,⟨(R u15 Z780 15),(R u34 Z1917 34),(R u63 Z3125 63),(R u15 Z780 15)⟩,⟨(R u18 Z1093 18),(R u98 Z2163 98),Z3637,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z272 u2 2),(R u90 Z1424 90),Z2488,Z4045⟩,⟨Z548,(R u34 Z1720 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z548⟩,⟨Z820,(R (R Z1983 u47 47) u167 167),Z3223,Z820⟩,⟨Z1184,(R Z2220 u123 123),Z3816,Z1184⟩⟩,⟨⟨Z342,Z1490,Z2624,(R (R Z4069 u45 45) u109 109)⟩,⟨Z613,Z1792,(R (R Z2990 u26 26) u50 50),Z613⟩,⟨Z962,(R u120 Z2043 120),(R u63 Z3265 63),Z962⟩,⟨(R (R Z1259 u17 17) u26 26),Z2256,Z3903,(R (R Z1259 u17 17) u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u90 (R u82 Z1332 82) 90),(R Z2354 u45 45),Z3938⟩,⟨(R u65 Z434 65),Z1536,Z2736,Z4122⟩,⟨Z702,(R u98 Z1841 98),(R u63 Z3037 63),Z702⟩,⟨Z1064,(R (R Z2115 u97 97) u109 109),Z3495,Z1064⟩⟩,⟨⟨(R u65 Z221 65),Z1394,Z2435,Z4019⟩,⟨Z512,(R Z1628 u160 160),(R u63 Z2820 63),Z4159⟩,⟨(R u15 Z784 15),(R u98 Z1937 98),(R u63 Z3137 63),(R u15 Z784 15)⟩,⟨(R Z1151 u151 151),(R (R Z2193 u47 47) u171 171),Z3644,(R Z1151 u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 Z1432 90),Z2525,Z4050⟩,⟨(R Z561 u79 79),(R u98 Z1739 98),Z2922,(R Z561 u79 79)⟩,⟨(R Z825 u79 79),(R u111 Z1999 111),(R (R Z3227 u125 125) u128 128),(R Z825 u79 79)⟩,⟨Z1190,Z2228,Z3847,Z1190⟩⟩,⟨⟨(R Z351 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4076⟩,⟨Z617,(R Z1796 u97 97),Z2997,Z617⟩,⟨(R (R Z966 u81 81) u84 84),(R u120 Z2047 120),(R u63 Z3271 63),(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1265 90),Z2261,Z3912,(R u90 Z1265 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1343,Z2370,Z3946⟩,⟨(R u65 Z446 65),(R u90 Z1545 90),(R (R Z2750 u119 119) u125 125),(R (R Z4128 u45 45) u109 109)⟩,⟨Z719,Z1894,(R Z3093 u188 188),Z719⟩,⟨(R (R Z1071 u81 81) u86 86),(R u34 Z2131 34),Z3559,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1402,(R (R Z2460 u47 47) u176 176),Z4033⟩,⟨(R u15 Z524 15),Z1643,(R u63 Z2826 63),Z4166⟩,⟨Z791,(R u98 Z1944 98),Z3187,Z791⟩,⟨Z1156,Z2200,Z3745,Z1156⟩⟩,⟨⟨(R u15 Z309 15),(R Z1445 u84 84),Z2594,Z4056⟩,⟨(R Z587 u140 140),Z1754,Z2958,(R Z587 u140 140)⟩,⟨Z917,Z2013,(R u63 Z3236 63),Z917⟩,⟨(R u120 Z1217 120),Z2233,Z3866,(R u120 Z1217 120)⟩⟩,⟨⟨Z384,Z1508,(R (R Z2670 u50 50) u56 56),(R (R Z4104 u45 45) u109 109)⟩,⟨(R u15 Z632 15),(R u34 Z1803 34),(R u90 Z3007 90),(R u15 Z632 15)⟩,⟨(R u18 Z973 18),(R u120 Z2054 120),Z3318,(R u18 Z973 18)⟩,⟨Z1273,Z2267,Z3917,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 (R u82 Z1319 82) 90),Z2275,Z3928⟩,⟨Z402,Z1516,(R u120 Z2690 120),Z4112⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1827 98),(R u63 Z3024 63),(R (R Z668 u79 79) u109 109)⟩,⟨Z1023,Z2064,Z3357,Z1023⟩⟩,⟨⟨(R Z165 u2 2),(R Z1367 u155 155),(R Z2377 u109 109),Z3955⟩,⟨Z460,(R u63 Z1568 63),(R (R Z2779 u50 50) u56 56),Z4136⟩,⟨Z777,(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),Z777⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3632,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1420 u26 26),(R u111 Z2468 111),(R (R Z4040 u45 45) u109 109)⟩,⟨Z542,(R (R Z1655 u95 95) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z542⟩,⟨Z816,Z1958,(R Z3201 u190 190),Z816⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 Z2209 111),Z3794,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R Z1470 u157 157),(R Z2616 u179 179),Z4064⟩,⟨Z606,Z1779,Z2965,Z606⟩,⟨(R Z940 u17 17),(R Z2034 u56 56),(R u63 Z3243 63),(R Z940 u17 17)⟩,⟨Z1247,Z2253,Z3900,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 (R u82 Z1328 82) 90),Z2343,Z3934⟩,⟨(R u1 Z423 1),Z1530,(R Z2726 u181 181),Z4118⟩,⟨Z698,(R u98 Z1838 98),(R u63 Z3031 63),Z698⟩,⟨Z1038,Z2100,Z3488,Z1038⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1390 u95 95) u123 123),(R u127 (R u111 Z2416 111) 127),Z3960⟩,⟨(R u90 Z497 90),(R u63 (R u15 Z1573 15) 63),(R u120 Z2793 120),Z4155⟩,⟨(R u15 Z781 15),(R u34 Z1923 34),(R u63 Z3126 63),(R u15 Z781 15)⟩,⟨Z1129,Z2166,Z3639,Z1129⟩⟩,⟨⟨Z275,Z1426,Z2499,Z4047⟩,⟨Z554,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u120 Z2911 120) u128 128),Z554⟩,⟨Z821,(R u111 Z1986 111),(R (R Z3224 u125 125) u128 128),Z821⟩,⟨Z1185,Z2223,Z3817,Z1185⟩⟩,⟨⟨Z345,(R (R Z1495 u95 95) u125 125),Z2630,Z4070⟩,⟨Z614,(R Z1793 u97 97),Z2992,Z614⟩,⟨Z963,Z2044,(R u63 Z3267 63),Z963⟩,⟨(R (R Z1260 u17 17) u26 26),Z2257,Z3906,(R (R Z1260 u17 17) u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 (R u82 Z1334 82) 90),Z2367,Z3939⟩,⟨(R u65 Z437 65),(R u90 Z1538 90),Z2745,Z4123⟩,⟨Z711,Z1855,Z3071,Z711⟩,⟨Z1065,(R (R Z2116 u97 97) u109 109),Z3496,Z1065⟩⟩,⟨⟨(R u65 Z225 65),Z1399,(R (R Z2457 u47 47) u176 176),(R (R Z4024 u45 45) u109 109)⟩,⟨(R u15 Z518 15),(R Z1629 u160 160),(R u63 Z2821 63),Z4160⟩,⟨(R u15 Z785 15),(R u98 Z1938 98),(R u63 Z3139 63),(R u15 Z785 15)⟩,⟨(R Z1153 u151 151),(R (R Z2195 u47 47) u171 171),Z3649,(R Z1153 u151 151)⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R u90 Z1433 90),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4053⟩,⟨(R Z563 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2933 u185 185),(R Z563 u79 79)⟩,⟨(R Z827 u79 79),(R u111 Z2002 111),(R u63 Z3232 63),(R Z827 u79 79)⟩,⟨Z1196,Z2229,Z3848,Z1196⟩⟩,⟨⟨Z353,Z1500,(R (R Z2645 u119 119) u123 123),Z4077⟩,⟨(R u15 Z619 15),(R u34 Z1800 34),(R u90 Z2998 90),(R u15 Z619 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R u120 Z2051 120),(R u63 Z3274 63),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1267 90),Z2262,Z3913,(R u90 Z1267 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1350,Z2371,Z3949⟩,⟨(R u65 Z447 65),(R u63 Z1557 63),(R (R Z2752 u119 119) u125 125),(R (R Z4130 u45 45) u109 109)⟩,⟨Z720,(R (R Z1899 u97 97) u109 109),(R Z3094 u188 188),Z720⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2145 98),Z3582,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1404,(R u111 Z2462 111),Z4034⟩,⟨(R u15 Z529 15),Z1644,(R u120 Z2897 120),Z4167⟩,⟨Z793,(R u98 Z1948 98),Z3196,Z793⟩,⟨Z1158,(R u111 Z2201 111),Z3756,Z1158⟩⟩,⟨⟨Z310,Z1447,Z2600,Z4059⟩,⟨Z592,Z1763,(R (R Z2959 u123 123) u125 125),Z592⟩,⟨Z922,Z2016,(R u63 Z3237 63),Z922⟩,⟨(R u120 Z1218 120),Z2235,Z3868,(R u120 Z1218 120)⟩⟩,⟨⟨Z396,Z1509,(R (R Z2673 u50 50) u56 56),Z4105⟩,⟨Z650,(R u34 Z1811 34),(R u90 Z3010 90),Z650⟩,⟨(R u18 Z981 18),Z2055,Z3324,(R u18 Z981 18)⟩,⟨Z1274,Z2268,Z3918,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 (R u82 Z1322 82) 90),Z2329,Z3929⟩,⟨Z403,(R Z1525 u26 26),(R (R Z2697 u84 84) u114 114),Z4113⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1828 98),(R u63 Z3025 63),(R (R Z670 u79 79) u109 109)⟩,⟨Z1025,Z2080,Z3375,Z1025⟩⟩,⟨⟨Z172,Z1381,(R Z2378 u109 109),Z3956⟩,⟨(R (R Z484 u2 2) u26 26),(R u63 (R u15 Z1569 15) 63),(R u120 Z2781 120),Z4139⟩,⟨(R u15 Z778 15),(R u34 Z1911 34),(R (R Z3120 u123 123) u128 128),(R u15 Z778 15)⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3633,(R u18 Z1087 18)⟩⟩,⟨⟨Z244,(R u90 Z1421 90),(R u111 Z2470 111),Z4041⟩,⟨Z546,(R (R Z1656 u95 95) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z546⟩,⟨Z817,Z1964,(R Z3203 u190 190),Z817⟩,⟨(R (R Z1181 u95 95) u119 119),Z2211,Z3799,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z333,(R Z1471 u157 157),(R Z2620 u179 179),Z4067⟩,⟨Z609,Z1780,Z2966,Z609⟩,⟨Z960,(R u120 Z2040 120),(R u63 Z3245 63),Z960⟩,⟨Z1248,Z2254,Z3901,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 (R u82 Z1329 82) 90),Z2344,Z3935⟩,⟨(R u1 Z426 1),(R u90 Z1532 90),Z2732,Z4119⟩,⟨Z700,(R u98 Z1839 98),(R u63 Z3035 63),Z700⟩,⟨Z1039,Z2106,Z3489,Z1039⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z1392 u95 95) u123 123),(R u127 (R u111 Z2425 111) 127),Z4017⟩,⟨Z498,Z1606,(R (R Z2804 u86 86) u114 114),Z4156⟩,⟨(R u15 Z782 15),(R u98 Z1932 98),(R u63 Z3128 63),(R u15 Z782 15)⟩,⟨Z1133,Z2170,Z3641,Z1133⟩⟩,⟨⟨Z288,Z1427,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4048⟩,⟨Z558,(R u98 Z1735 98),Z2912,Z558⟩,⟨Z822,(R u111 Z1989 111),(R (R Z3225 u125 125) u128 128),Z822⟩,⟨Z1187,Z2224,Z3823,Z1187⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1496 u95 95) u125 125),Z2636,Z4073⟩,⟨Z615,(R Z1794 u97 97),Z2994,Z615⟩,⟨(R (R Z964 u81 81) u84 84),(R u120 Z2045 120),(R u63 Z3268 63),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 Z1262 90),Z2258,(R (R Z3908 u45 45) u109 109),(R u90 Z1262 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u90 Z1337 90),Z2368,Z3944⟩,⟨(R u65 Z441 65),(R u90 Z1539 90),(R (R Z2747 u119 119) u125 125),(R (R Z4124 u45 45) u109 109)⟩,⟨Z713,Z1881,Z3087,Z713⟩,⟨Z1069,(R u34 Z2122 34),Z3500,Z1069⟩⟩,⟨⟨(R u65 Z226 65),Z1400,(R (R Z2458 u47 47) u176 176),Z4025⟩,⟨(R u15 Z519 15),(R Z1630 u160 160),(R u63 Z2823 63),Z4161⟩,⟨(R u15 Z786 15),(R u98 Z1942 98),Z3177,(R u15 Z786 15)⟩,⟨(R Z1154 u151 151),(R (R Z2196 u47 47) u171 171),Z3691,(R Z1154 u151 151)⟩⟩,⟨⟨Z300,(R u90 Z1436 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4054⟩,⟨(R Z564 u79 79),Z1746,(R Z2934 u185 185),(R Z564 u79 79)⟩,⟨(R Z828 u79 79),(R Z2007 u119 119),(R u63 Z3233 63),(R Z828 u79 79)⟩,⟨Z1199,Z2230,Z3849,Z1199⟩⟩,⟨⟨(R Z377 u136 136),Z1503,(R (R Z2646 u119 119) u123 123),Z4078⟩,⟨(R u15 Z621 15),(R u34 Z1801 34),(R u90 Z3001 90),(R u15 Z621 15)⟩,⟨(R u18 Z971 18),Z2052,(R Z3290 u56 56),(R u18 Z971 18)⟩,⟨(R u90 Z1268 90),Z2265,Z3915,(R u90 Z1268 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1363 u155 155),Z2374,Z3950⟩,⟨(R u65 Z449 65),(R u63 Z1560 63),Z2753,(R (R Z4131 u45 45) u109 109)⟩,⟨Z721,(R (R Z1900 u97 97) u109 109),(R Z3096 u188 188),Z721⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2148 98),Z3585,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z1412,(R u111 Z2463 111),Z4035⟩,⟨(R u15 Z530 15),Z1646,(R u120 Z2898 120),(R u15 Z530 15)⟩,⟨Z796,(R u98 Z1949 98),(R Z3198 u190 190),Z796⟩,⟨Z1167,(R u111 Z2203 111),Z3765,Z1167⟩⟩,⟨⟨(R u15 Z320 15),Z1456,Z2604,Z4060⟩,⟨Z597,Z1766,(R (R Z2960 u123 123) u125 125),Z597⟩,⟨Z934,Z2020,(R u63 Z3238 63),Z934⟩,⟨(R u120 Z1228 120),Z2240,Z3890,(R u120 Z1228 120)⟩⟩,⟨⟨Z398,Z1510,(R u120 Z2678 120),Z4108⟩,⟨Z652,(R u34 Z1813 34),(R Z3012 u114 114),Z652⟩,⟨(R u18 Z983 18),(R u120 Z2056 120),Z3327,(R u18 Z983 18)⟩,⟨Z1277,Z2269,Z3923,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
