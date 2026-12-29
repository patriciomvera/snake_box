import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2076017 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16912449603) (lf 548871) (lf 548871)) (lf 3288719403) (lf 1540279456911474758) (lf 3506497)) (node (lf 5436219409) (lf 35737953558581) (lf 860261) (lf 3424633)) (node (lf 7969822190145161560200) (lf 35738222010417) (lf 15906513073) (lf 10469720092)) (node (lf 811043) (lf 5436448843) (lf 3162371) (lf 11677728814))) (node (node (node (lf 4764803079) (lf 16241279066) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 66526963769417) (lf 3293521)) (node (lf 12013707411) (lf 101717107875993) (lf 128108608413863) (lf 9663963152)) (node (lf 85772310036618) (lf 614467) (lf 134156727894194) (lf 1597470)) (node (lf 100617059377319) (lf 14027415751) (lf 3244303) (lf 15369420854))) (node (node (node (lf 92919001325703) (lf 16643981413) (lf 92919001325703) (lf 92919001325703)) (lf 92484965266054652776169490) (lf 53332555817045) (lf 3375457)) (node (lf 47830433718291) (lf 1414163272302936090) (lf 136904835670185) (lf 136349106503696)) (node (lf 8117414157133615890572) (lf 1876169) (lf 9298276040563618513108) (lf 12483584058)) (node (lf 3825606697) (lf 1728595) (lf 3522847) (lf 133053390143546))) (node (node (lf 13624369291) (lf 4094074901) (lf 121510263619740) (lf 3309933)) (node (lf 100065692762246) (lf 68723570860077) (lf 129758144512170) (lf 15369175064)) (node (lf 53328528777233) (lf 7047028745) (lf 136905573990584) (lf 15436374118)) (node (lf 58827831894059) (lf 7852466261) (lf 3359031) (lf 1597526)))) (node (node (node (node (lf 1204359) (lf 827478) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 1777753) (lf 3195205)) (node (lf 936845490254913676) (lf 66524816023607) (lf 1908965) (lf 3187075)) (node (lf 32437673631771) (lf 1441187618913452064) (lf 15839396016) (lf 126454307012636)) (node (lf 1859747) (lf 7315529805) (lf 3260675) (lf 128654538260526))) (node (node (node (lf 2617434119) (lf 1876064) (lf 2617434119) (lf 2617434119)) (lf 11879702697) (lf 136903761928345) (lf 3424599)) (node (lf 12013756563) (lf 136902151184553) (lf 127558852591782) (lf 102264245534736)) (node (lf 85837127663781805736280084) (lf 1663171) (lf 68727597867123) (lf 827422)) (node (lf 127005875314855) (lf 13960298694) (lf 3375385) (lf 136351656640566))) (node (node (node (lf 900812294652502150) (lf 128658296356966) (lf 900812294652502150) (lf 900812294652502150)) (lf 133603213631667) (lf 68725718605909) (lf 3514795)) (node (lf 47830433718279) (lf 103916399583387) (lf 7315742795) (lf 10200834072)) (node (lf 18144022470681) (lf 1026937276964864194) (lf 2039929) (lf 1597475)) (node (lf 7046766601) (lf 50033618214931) (lf 3260709) (lf 13087801408))) (node (node (lf 112710479093899) (lf 1396146674501828646) (lf 1585320401323098192) (lf 3482023)) (node (lf 84628054252200188107194376) (lf 68723839311901) (lf 13429720636300764741676) (lf 136349643374616)) (node (lf 53330676293649) (lf 14564335817) (lf 68727329235005) (lf 16241680498)) (node (lf 129204361715851) (lf 7852433429) (lf 3522871) (lf 1597536)))) (node (node (node (node (lf 1335435) (lf 16241279062) (lf 1335435) (lf 1335435)) (lf 96768768688294) (lf 53332287348809) (lf 3342661)) (node (lf 3422724115) (lf 66524816023605) (lf 7047274595) (lf 3416479)) (node (lf 50029859659795) (lf 106115557105825) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 1384611) (lf 15906480331) (lf 3350935) (lf 102266795671606))) (node (node (node (lf 11208302727) (lf 16643981408) (lf 11208302727) (lf 11208302727)) (lf 106114751733905) (lf 51133398278171) (lf 3359067)) (node (lf 10182981059645284720658) (lf 1116998273120780440) (lf 16712016103) (lf 9664380944)) (node (lf 121506840682651) (lf 630851) (lf 68727597867093) (lf 16241279006)) (node (lf 127005338427527) (lf 1513254010118275088) (lf 3244315) (lf 13087752250))) (node (node (node (lf 352267) (lf 133056611369066) (lf 352267) (lf 352267)) (lf 1089971177395601554) (lf 68725987057741) (lf 3309923)) (node (lf 30238650327047) (lf 103366643761306) (lf 7181459499) (lf 102264782405656)) (node (lf 18144022437905) (lf 15503777927) (lf 1693419988130136120) (lf 1335382)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 3309863) (lf 12885729344))) (node (node (lf 2080514059) (lf 101717107957927) (lf 1859683) (lf 3506547)) (node (lf 119307817394327) (lf 106115557187741) (lf 16980484301) (lf 10940022812)) (node (lf 106113677861009) (lf 1663051) (lf 1711436585126035516) (lf 16912769148)) (node (lf 1053944578863022218) (lf 14295916693) (lf 3473723) (lf 15435874371)))) (node (node (node (node (lf 873787397950750854) (lf 827482) (lf 873787397950750854) (lf 873787397950750854)) (lf 1450033) (lf 48934106505241) (lf 3162443)) (node (lf 3422773267) (lf 66524279021593) (lf 6912794663) (lf 3383707)) (node (lf 50031738707979) (lf 106115489988768) (lf 134706483716307) (lf 12214255646)) (node (lf 30239724216359) (lf 14027432077) (lf 3547567) (lf 12214517814))) (node (node (node (lf 891803995751907463) (lf 15704342629) (lf 891803995751907463) (lf 891803995751907463)) (lf 864788446912512144) (lf 1558296054712647706) (lf 3539291)) (node (lf 116558434312338) (lf 33539064487963) (lf 136904835915945) (lf 15369109520)) (node (lf 8117288054694580748428) (lf 1646787) (lf 139104933028083) (lf 11678277678)) (node (lf 8486322021408760414342) (lf 14027399313) (lf 3359007) (lf 12483076154))) (node (node (node (lf 10403029131) (lf 138554706460786) (lf 10403029131) (lf 10403029131)) (lf 7852171315) (lf 105181121531399715324264476) (lf 3309929)) (node (lf 100615582834823) (lf 35738222026797) (lf 130307900334251) (lf 10201251864)) (node (lf 53328528793617) (lf 5973352521) (lf 136905641107641) (lf 1335392)) (node (lf 15637881001) (lf 5973385299) (lf 3162419) (lf 133053792796736))) (node (node (lf 3154370567) (lf 101167352135830) (lf 8634112179769926238370) (lf 3342709)) (node (lf 6789122479188201341064) (lf 138551351550138) (lf 843823) (lf 105563585773596)) (node (lf 1335331) (lf 129206375243915) (lf 139104597410012) (lf 11677491246)) (node (lf 3288702989) (lf 16443482325) (lf 3350935) (lf 16241279043))))) (node (node (node (node (node (lf 548875) (lf 16913031292) (lf 548875) (lf 548875)) (lf 3288719399) (lf 1540279456911474710) (lf 3522881)) (node (lf 114910844559497) (lf 66524279136309) (lf 893029) (lf 3449251)) (node (lf 1269787) (lf 35738221944865) (lf 15638077617) (lf 10469769244)) (node (lf 1368227) (lf 6241755211) (lf 3187075) (lf 11677769774))) (node (node (node (lf 188423) (lf 16643981402) (lf 188423) (lf 188423)) (lf 35737416572945) (lf 53332287234073) (lf 3342675)) (node (lf 10403111059) (lf 136901614297257) (lf 127008828350631) (lf 10939924496)) (node (lf 102264984453258) (lf 680003) (lf 134156727763122) (lf 704542)) (node (lf 96218610196615) (lf 1712331) (lf 3178773) (lf 126456051843126))) (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3408225)) (node (lf 17044108140551) (lf 1414162721943142426) (lf 9150634525732254580904) (lf 138548129792016)) (node (lf 2080595991) (lf 1745101) (lf 1117027414004498644) (lf 12885426211)) (node (lf 3288670217) (lf 50033618231379) (lf 3178789) (lf 136351925076026))) (node (node (lf 13624500363) (lf 7852236853) (lf 138553297895580) (lf 3211631)) (node (lf 1253401) (lf 68723570860061) (lf 129758144315562) (lf 126454038577176)) (node (lf 53330676293661) (lf 14027399367) (lf 136904768684216) (lf 15704342563)) (node (lf 90068884478223274941366282) (lf 5973385237) (lf 3408183) (lf 737347)))) (node (node (node (node (lf 1335431) (lf 1876054) (lf 1335431) (lf 1335431)) (lf 385067) (lf 53332287348821) (lf 3227973)) (node (lf 936845490254913672) (lf 66524279136297) (lf 1941733) (lf 3219847)) (node (lf 50029859676187) (lf 1441187618913386528) (lf 15570960560) (lf 128653330300956)) (node (lf 434217) (lf 5436448781) (lf 3285391) (lf 133052584837166))) (node (node (node (lf 4764917767) (lf 15435874400) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 136354006204616) (lf 3473751)) (node (lf 14161240211) (lf 136902151184537) (lf 127008761233574) (lf 105562780467216)) (node (lf 85837127663781805736280076) (lf 1728707) (lf 66528306159701) (lf 1875998)) (node (lf 127004935774343) (lf 1712209) (lf 3424537) (lf 138550679928886))) (node (node (node (lf 1138699) (lf 133056342933606) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 68725718605853) (lf 3539297)) (node (lf 47832447000599) (lf 102816351084699) (lf 7315742763) (lf 10939990040)) (node (lf 18144022470673) (lf 1630279) (lf 66528305946681) (lf 1335363)) (node (lf 11879653543) (lf 63227757748243) (lf 3309861) (lf 12885606464))) (node (node (lf 112710479126669) (lf 1396146674501828630) (lf 1585320401323098144) (lf 3359091)) (node (lf 119307280507029) (lf 68723570810909) (lf 16980484331) (lf 138548666662936)) (node (lf 88521223381137) (lf 15638077641) (lf 1711436585663037532) (lf 16643981347)) (node (lf 129205167022219) (lf 14564368595) (lf 3359035) (lf 827459)))) (node (node (node (node (lf 1597579) (lf 16643981398) (lf 1597579) (lf 1597579)) (lf 11812593834) (lf 66526963769431) (lf 3162439)) (node (lf 5570207763) (lf 35737953443865) (lf 7047274567) (lf 3441021)) (node (lf 32437673615371) (lf 869298094524989600) (lf 1666395641519816754) (lf 286750)) (node (lf 1876137) (lf 13758980237) (lf 3449251) (lf 105565330604086))) (node (node (node (lf 11208417415) (lf 16912449632) (lf 11208417415) (lf 11208417415)) (lf 12953460905) (lf 51133398212635) (lf 3391835)) (node (lf 10182981059645553156114) (lf 1116994424628641944) (lf 15638257865) (lf 9664413712)) (node (lf 121508719763613) (lf 696387) (lf 68727597867061) (lf 16643981342)) (node (lf 127005875298439) (lf 1712333) (lf 3326235) (lf 12482953274))) (node (node (node (lf 614411) (lf 136355146301546) (lf 614411) (lf 614411)) (lf 1089973376418857106) (lf 53332555702301) (lf 3342691)) (node (lf 47830836371463) (lf 102816283967642) (lf 7181262891) (lf 105563317338136)) (node (lf 35736342749209) (lf 1035937878814244998) (lf 1693419987324829752) (lf 737315)) (node (lf 12416589993) (lf 133055135768770) (lf 3244331) (lf 15369502784))) (node (node (lf 2080514055) (lf 101717107957911) (lf 63229100089443) (lf 3539315)) (node (lf 101715631349909) (lf 139101174472891) (lf 1135037413930598604) (lf 95667980976156)) (node (lf 88521156264080) (lf 58829979607051) (lf 139104664527069) (lf 100067235512366)) (node (lf 3288703019) (lf 14832836821) (lf 3506491) (lf 15436636262)))) (node (node (node (node (lf 1105927) (lf 1876058) (lf 1105927) (lf 1105927)) (lf 35737416622125) (lf 66526426882073) (lf 3342667)) (node (lf 5570256915) (lf 106115288719529) (lf 13208337187768711561254) (lf 83572547584016)) (node (lf 85232590957988797898440714) (lf 106115221553312) (lf 134706483716275) (lf 12482723870)) (node (lf 56628540203047) (lf 15906611405) (lf 3383707) (lf 12214550582))) (node (node (node (lf 22541666230281) (lf 15705350250) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 1558296054712582170) (lf 3244381)) (node (lf 116558702747794) (lf 11584825526706189451290) (lf 16712016073) (lf 126453501706256)) (node (lf 8117414157133615939732) (lf 1745091) (lf 136905641320661) (lf 12214255651)) (node (lf 1384489) (lf 1712273) (lf 3408159) (lf 15369453626))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 4094107701) (lf 139103053717661) (lf 3342697)) (node (lf 83573018345606) (lf 35738222026781) (lf 130307900137643) (lf 10201284632)) (node (lf 53330676293663) (lf 7047094345) (lf 136904835801273) (lf 1335397)) (node (lf 15637749897) (lf 6241820755) (lf 3277107) (lf 136352327729216))) (node (node (lf 1215997189231296518) (lf 101167352037526) (lf 8929260084949279064226) (lf 3252619)) (node (lf 7969822190145161576596) (lf 138551150198940) (lf 201217742258222) (lf 10469531676)) (node (lf 319523) (lf 15772246155) (lf 139104597409980) (lf 13087653934)) (node (lf 7315267629) (lf 14832803989) (lf 3375425) (lf 16241942642))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 737366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719399) (lf 1540279456911376406) (lf 3547567)) (node (lf 936836693155217544) (lf 35737953558569) (lf 958565) (lf 3506553)) (node (lf 17044376608787) (lf 35737953509409) (lf 15839592656) (lf 10469810204)) (node (lf 1400995) (lf 7315497035) (lf 3195139) (lf 15369355310))) (node (node (node (lf 319495) (lf 16912449626) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 66526963769369) (lf 3359063)) (node (lf 12013723795) (lf 136901614297241) (lf 127558852821190) (lf 95667175669776)) (node (lf 1286173) (lf 811075) (lf 133605831098546) (lf 737310)) (node (lf 127005338443943) (lf 1712327) (lf 3277077) (lf 128655075131446))) (node (node (node (lf 110512261177481) (lf 16912449637) (lf 110512261177481) (lf 110512261177481)) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3440993)) (node (lf 30238650343447) (lf 103916399648939) (lf 1925227) (lf 85772107743256)) (node (lf 1288047087694594070) (lf 1876173) (lf 1135041812513980628) (lf 12886237248)) (node (lf 7046832169) (lf 63228026200147) (lf 3195173) (lf 138550948364346))) (node (node (lf 909820593553113227) (lf 7852171285) (lf 138553297830044) (lf 3285391)) (node (lf 84628054252200188107210772) (lf 68723839311925) (lf 129207784521898) (lf 128653061865496)) (node (lf 53328528744465) (lf 14564270279) (lf 1121530463204868280) (lf 15704809578)) (node (lf 102816082649227) (lf 7852499029) (lf 3424567) (lf 1597530)))) (node (node (node (node (lf 1597575) (lf 15435874390) (lf 1597575) (lf 1597575)) (lf 385063) (lf 66526426882133) (lf 3260741)) (node (lf 1543675923) (lf 66524279136281) (lf 2007269) (lf 3375485)) (node (lf 50031738724379) (lf 1441187618644951072) (lf 1990771) (lf 133051376877596)) (node (lf 434221) (lf 7315628109) (lf 3293443) (lf 136351119769646))) (node (node (node (lf 4765048839) (lf 15704342624) (lf 4765048839) (lf 4765048839)) (lf 12953460911) (lf 119311240331416) (lf 3490135)) (node (lf 14161436819) (lf 136901614182553) (lf 1908841) (lf 9664225296)) (node (lf 88521223397525) (lf 1859779) (lf 68727329415253) (lf 15435874334)) (node (lf 100617059360903) (lf 53331750395921) (lf 3490073) (lf 105565599039546))) (node (node (node (lf 106507) (lf 136354877866086) (lf 106507) (lf 106507)) (lf 133603213598867) (lf 68725987057749) (lf 3162467)) (node (lf 30238650327059) (lf 103366643826858) (lf 59930565173323) (lf 95667712540696)) (node (lf 35736342749213) (lf 12027736542807803314182) (lf 1693419988130267224) (lf 1597603)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 3326245) (lf 12885639232))) (node (node (lf 112159850864778) (lf 1396146674501730326) (lf 1585320401323032608) (lf 3391859)) (node (lf 88520954929289) (lf 68723570745373) (lf 15906726093) (lf 10469228572)) (node (lf 106113677893785) (lf 15638143177) (lf 1711436585663037500) (lf 16644333688)) (node (lf 837765199679471754) (lf 14832804051) (lf 3391803) (lf 1597541)))) (node (node (node (node (lf 1335443) (lf 16912449622) (lf 1335443) (lf 1335443)) (lf 11812593830) (lf 53332287348761) (lf 3211591)) (node (lf 1812127763) (lf 66524816023593) (lf 7047274535) (lf 3506557)) (node (lf 50029859659787) (lf 106115490054320) (lf 1666395641519685682) (lf 1335326)) (node (lf 15302197410) (lf 14832771277) (lf 3482023) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 15435874405) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 1558296054712647754) (lf 3440987)) (node (lf 86321931657363) (lf 1116998273120665752) (lf 15638257833) (lf 9664462864)) (node (lf 121508719730837) (lf 630857) (lf 112434528969722038816768052) (lf 16912449566)) (node (lf 6715398561535624495238) (lf 14027432081) (lf 3391773) (lf 12482986042))) (node (node (node (lf 5033385995) (lf 138554169589866) (lf 5033385995) (lf 5033385995)) (lf 3825639475) (lf 68725987057693) (lf 3457383)) (node (lf 47832447049751) (lf 1548349) (lf 13355929156955920744490) (lf 10201096216)) (node (lf 53328528793625) (lf 5436416071) (lf 13872496542763149099064) (lf 1335386)) (node (lf 11879653513) (lf 116562394103954) (lf 3309867) (lf 126456722931776))) (node (node (lf 3154370577) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3178869)) (node (lf 119307817394325) (lf 139100906021021) (lf 876647) (lf 100066027552796)) (node (lf 105563922071696) (lf 12175328511995280900106) (lf 139104664527037) (lf 102266258800686)) (node (lf 4094009387) (lf 16443449557) (lf 3522875) (lf 15704342595)))) (node (node (node (node (lf 73735) (lf 15435874394) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 66526963769429) (lf 3211601)) (node (lf 5570453523) (lf 106115288719513) (lf 128108608643271) (lf 85771570872336)) (node (lf 102814874558611) (lf 1597507) (lf 133605898215603) (lf 12885426206)) (node (lf 88858040197222780681601030) (lf 14832738445) (lf 3260681) (lf 12214599734))) (node (node (node (lf 9740205152083120300038) (lf 16241279077) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 63225878470707) (lf 1558295504352788506) (lf 3342685)) (node (lf 1237015) (lf 1414163272303001642) (lf 16712016041) (lf 128652524994576)) (node (lf 8117414157133615939724) (lf 1679561) (lf 139104664576213) (lf 12215148598)) (node (lf 3288670247) (lf 14027432081) (lf 3440927) (lf 126456320278586))) (node (node (lf 13624254603) (lf 3825639445) (lf 139103053652125) (lf 3457387)) (node (lf 100065759912082) (lf 68723839311931) (lf 129207851638955) (lf 10201333784)) (node (lf 35736342732825) (lf 5436416009) (lf 136905574121688) (lf 1876131)) (node (lf 8560118009301034123400) (lf 7852433491) (lf 3309875) (lf 138551351017536))) (node (node (lf 1187857) (lf 100617260679318) (lf 8929278099347788546210) (lf 3375481)) (node (lf 7969822186296669536392) (lf 138551351550108) (lf 15906709713) (lf 13087506460)) (node (lf 352291) (lf 1053954476615417994) (lf 139104597278908) (lf 11677646894)) (node (lf 7315365933) (lf 16443416725) (lf 3408193) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 786518) (lf 1138823) (lf 1138823)) (lf 401455) (lf 1540278906820018198) (lf 3178821)) (node (lf 936845489248239752) (lf 35737953558553) (lf 1876195) (lf 3539321)) (node (lf 17044376608779) (lf 1441187618913452080) (lf 15839592624) (lf 15369207836)) (node (lf 1466531) (lf 6241787981) (lf 3227907) (lf 126455514972206))) (node (node (node (lf 581639) (lf 827488) (lf 581639) (lf 581639)) (lf 97318524493969) (lf 136903762026649) (lf 3408215)) (node (lf 14161207443) (lf 106115288604825) (lf 127558852821158) (lf 100065222246416)) (node (lf 51131384569883) (lf 1630403) (lf 2007157) (lf 786462)) (node (lf 100616656707719) (lf 1663175) (lf 3326229) (lf 133053121708086))) (node (node (node (lf 900812294115631238) (lf 16913309820) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816619585683) (lf 53332555816989) (lf 3490145)) (node (lf 47830836387863) (lf 103916399648923) (lf 7315742819) (lf 10200793112)) (node (lf 1318945) (lf 1876181) (lf 1135043461982748884) (lf 548899)) (node (lf 7046897705) (lf 63228026216531) (lf 3227941) (lf 12885450816))) (node (node (lf 86321394720907) (lf 1499191) (lf 53332555800609) (lf 3309935)) (node (lf 84628054252200188107210760) (lf 68723839311917) (lf 1941613) (lf 133051108442136)) (node (lf 53330676293657) (lf 15638012103) (lf 2072701) (lf 16241279011)) (node (lf 129205167055019) (lf 6241820693) (lf 3506487) (lf 786499)))) (node (node (node (node (lf 1204363) (lf 15704342614) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 48934106603545) (lf 3293509)) (node (lf 1812111379) (lf 35737953542169) (lf 1892455) (lf 3391869)) (node (lf 32437673615379) (lf 106115557171377) (lf 64329148424243) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 3326211) (lf 138550143057966))) (node (node (node (lf 10134560903) (lf 16241279072) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 51133398278219) (lf 3539287)) (node (lf 7748434236364146507923) (lf 1116998273120780456) (lf 13282128667113555558440) (lf 13087408144)) (node (lf 103914654638235) (lf 598083) (lf 68727329415221) (lf 15704342558)) (node (lf 127005875364007) (lf 53331750363153) (lf 3522841) (lf 12482797626))) (node (node (node (lf 221195) (lf 138553901154406) (lf 221195) (lf 221195)) (lf 837769598262853778) (lf 53332555767837) (lf 3195235)) (node (lf 47830836371475) (lf 103366643826842) (lf 7181459531) (lf 100065759117336)) (node (lf 53328528793629) (lf 15503794375) (lf 1693419988130267192) (lf 704547)) (node (lf 11342766217) (lf 102158438002440724053245970) (lf 3162407) (lf 12885688384))) (node (node (lf 112160656171146) (lf 1396146124410372118) (lf 1585320401054597152) (lf 3424627)) (node (lf 101715631349911) (lf 95509714816837451367415836) (lf 139104127639757) (lf 10469269532)) (node (lf 106113677893777) (lf 15638012041) (lf 1711436585662906428) (lf 16912449571)) (node (lf 1053937981793255562) (lf 16443416787) (lf 3440955) (lf 1876163)))) (node (node (node (node (lf 1597587) (lf 786522) (lf 1597587) (lf 1597587)) (lf 11745444006) (lf 66526426882121) (lf 3342663)) (node (lf 5570224147) (lf 66524816023577) (lf 6913024071) (lf 3539325)) (node (lf 50031738740763) (lf 106115490054304) (lf 1666395090623021106) (lf 11677319198)) (node (lf 1368103) (lf 15906513101) (lf 3514795) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 15436914790) (lf 13356032135) (lf 13356032135)) (lf 12953460881) (lf 12765561280206010400794) (lf 3490139)) (node (lf 117108525703317) (lf 1531963) (lf 136904835915977) (lf 9664503824)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 112434676543674628493180980) (lf 11677319203)) (node (lf 8486285992611741450374) (lf 1712329) (lf 3490077) (lf 12483035194))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 4094074931) (lf 105181121517887267174711324) (lf 3211625)) (node (lf 100615582834835) (lf 35738222026805) (lf 130307900334283) (lf 13087473688)) (node (lf 35736342749201) (lf 7047028807) (lf 136905641238745) (lf 786467)) (node (lf 15637815465) (lf 133055068520594) (lf 3326251) (lf 128655746220096))) (node (node (lf 3154370571) (lf 101167352135846) (lf 133606435250403) (lf 3309941)) (node (lf 119309428072601) (lf 139101174472861) (lf 876591) (lf 102265050841116)) (node (lf 105563922038928) (lf 15772262603) (lf 139104127525053) (lf 105564793733166)) (node (lf 4094042157) (lf 14564368533) (lf 3277117) (lf 15705071722)))) (node (node (node (node (lf 2617319431) (lf 15704342618) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 53332287332377) (lf 3244369)) (node (lf 10403094675) (lf 136902151184567) (lf 128108608643239) (lf 9663922192)) (node (lf 102814874558603) (lf 581699) (lf 134156727894226) (lf 548894)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 3211535) (lf 12214640694))) (node (node (node (lf 84122371432583) (lf 16242221170) (lf 84122371432583) (lf 84122371432583)) (lf 63225610002451) (lf 1810525) (lf 3318163)) (node (lf 17044108140563) (lf 1414163272303001626) (lf 15638012073) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 1745097) (lf 139104933028053) (lf 12482723875)) (node (lf 3825541159) (lf 14027399313) (lf 3490079) (lf 128655343566906))) (node (node (lf 11476885643) (lf 7852204085) (lf 138553297895628) (lf 3244397)) (node (lf 100065759912070) (lf 68723570860085) (lf 129758144512202) (lf 10201374744)) (node (lf 53328528777241) (lf 7047159881) (lf 136905574121656) (lf 15435874339)) (node (lf 1400875) (lf 6241853525) (lf 3326259) (lf 704579))) (node (node (lf 5435957257) (lf 1515577) (lf 827491) (lf 3408249)) (node (lf 7969822190145161576584) (lf 1581121) (lf 15906709681) (lf 10469687324)) (node (lf 417827) (lf 1679437) (lf 139104060407996) (lf 11677679662)) (node (lf 1433647) (lf 48934106587159) (lf 3440961) (lf 16644595832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea42ec3690691 0x1a642dc485f80ea 0x514431c5fb10c3 0x219e08b814490cb) (w 0x208c39987c302b6 0x180e2cc860290d3 0x40c167486b861a 0x21be341868090db)) (q (w 0xc342a788718bfe 0x21d608b87b690e7 0x191243bc4770949 0x21ee34088798d06) (w 0x11ba43ec55108de 0x2184320487f82b6 0x220e34c867c9103 0x17aa442c6990c81))) (q (q (w 0x221e32085eb8d32 0x63c307863f0b95 0x11ba445c3371113 0x165432a488d82d2) (w 0x9f40e682788b2b 0x223e42f872c8cab 0x137a441c8830bc1 0x224e1948891865a)) (q (w 0xee61da83b90691 0x1a1244ac87b0aa1 0x16642e048978b2e 0x226e0f382169133) (w 0x9ea44ec24904f1 0x137a44fc0d9035a 0x35443348a18a32 0x1c6a452c15b1147)))) (q (q (q (w 0x9e2453c71703ce 0x2f413c48a981ae 0x56c0ab86b49157 0x61c1268018915b) (w 0x176634485d8915f 0x22c60c782430b86 0x130a459c28904d1 0xc1a45ac3670942)) (q (w 0xb7c2b648b785ba 0xecc1a448b98a66 0x21b616a886c9177 0xaf445ec5eb0bf5) (w 0x23062758504917f 0x137a461c1af094d 0x1a4432148c589d6 0xbd416748c78d1e))) (q (q (w 0x1f843a880189193 0x23362cd868c9197 0x1804467c6490c8d 0xc6a469c46d11a3) (w 0x164c2f248d58466 0x235e440846c8bcb 0x236634786910bf9 0x236e08e811f0031)) (q (w 0x1904318c6990c61 0x237e2cb85f291bb 0x16ec2f6c6910bd9 0x237e46f863691c3) (w 0x1d563f287550031 0x238e3da811d023e 0x62472c6310d19 0x62473c7711006))))) (q (q (q (q (w 0x623a2c7c90e8a 0x623acc7590fd2 0xc5a3a0c7b10e82 0xa9c0ca48e985f6) (w 0x23b6468830a91d7 0x1d761a4875d0031 0x1542477c6990bc1 0x21c42a84897912e)) (q (w 0x23ce47785fa91e3 0x179a47ac23b057d 0x16fc13688f78b2e 0x122c246857891f3) (w 0x23f6341862891f7 0x240620288ff8b7a 0x19f4481c6990c49 0x241e2f285bc920b))) (q (q (w 0x1cf63cb873d0031 0x204a44bc8970c59 0x24263e587990512 0x1e743cc84130f51) (w 0x243648186409217 0x16fa487c6910d1d 0xa2441845978b2e 0x176a2dfc79d0f9e)) (q (w 0x162e2e482450b16 0x1d4640587510329 0x15ea488c607066d 0x652489c48b091a) (w 0x12ba3b8c8470ee2 0x16442e6491589f2 0x9744444591831e 0x79410b425d866e)))) (q (q (q (w 0x222631284048b9b 0x148248bc5390ac1 0x17c1664919891a 0x7943ac491b859e) (w 0x79c108491d8f02 0x24860f384e2923f 0x178a491c22d0629 0x11dc27049258bda)) (q (w 0x24a60d78214924f 0x189c495c6910c65 0x1492497c439125b 0x12c4427493188ee) (w 0x24d61e384389267 0x157249bc22d0f1d 0x12c440649398a72 0x69425a84a89277))) (q (q (w 0xfec09a80ba927b 0xfee1938352826b 0x1c4249fc1af042d 0x1c224a0c2dd05b6) (w 0x1f024a1c7bd05b6 0x624a2c70d05b6 0x251e390871b0b9a 0x2526193832d0955)) (q (w 0x252e39c877b0031 0x205a4a6c4731059 0x147a4a7c7030216 0x84a4a8c487091a) (w 0x60c0db495383ca 0x25560e8850a836f 0x1424283836b0985 0x684112821492af)))))) (q (q (q (q (q (w 0x1224246855e92b3 0x35c123827892b7 0xda41b6850a92bb 0x1df4209878c92bf) (w 0x1e0427b882c92c3 0x20cc225881692c7 0x87c18649658e06 0x25a610c821492cf)) (q (w 0x19ba4b5c0750f01 0x25b62f7866f8d06 0x13ca4b7c6990cd5 0x7642858507072e) (w 0x74c11c49718326 0x15bc46c830892e7 0x178e34885e292eb 0x1a4a335c8cd0cd5))) (q (q (w 0x164e340856f0b26 0x19fa340c48b09e5 0x17ec1844693921e 0x25de3448580919b) (w 0x25e60c780050b86 0x15424bdc4ad0a9d 0x10942a8452b8a56 0x25fe294873292fb)) (q (w 0x19b24c0c2d5059d 0x864284466d8d22 0x25fe4bf87349307 0x160e2c185810009) (w 0x166e2cd85e104d5 0x261615e892504dd 0x261e13688830aa5 0x85a4c4c1f1042d)))) (q (q (q (w 0x26264c48183030a 0x262e14382890dd1 0xc5245ec8bd0581 0x1dda4c6c23305f6) (w 0x1e024c7c7730512 0xedc1a449919246 0x265611e82c29327 0x15ba2ccc5990be9)) (q (w 0xa344be45f58a52 0x624243847a92fb 0x265e2f5868c88f7 0xc324ccc4550ad5) (w 0x13ac270499b8512 0x267e0f38212933b 0x268629382d50af9 0x1c724d1c4eb0af1))) (q (q (w 0xa243ff49a58512 0x1d435a49a78f92 0x15f24d5c7271353 0xaf24d6c43f0a4e) (w 0x19a432e4925924a 0x19a60e582128cbb 0xc524d7c23d057d 0x12cc28249b18536)) (q (w 0x26d627385049367 0x18624dbc5270aa1 0x12b42a946198d12 0x26ee0cb826c9373) (w 0x12924dec28d0fb5 0x17c10949bf869e 0x14240eb84c29383 0xd941a449c38a0a))))) (q (q (q (q (w 0x178e2f18632938b 0xd224c1c4e71305 0x106c2a849c787da 0x272e0eb85629393) (w 0x1b2e36b86cb0031 0xcdc00289770c0d 0x6460c8801892ef 0xc6418b81d30565)) (q (w 0x273e124827c939b 0x15e24e8c24905a5 0x121c23c49d387ea 0x64c022834888f3) (w 0x2756476846a808b 0x118e231834308c9 0x9e413e81cd0329 0xfe428f44658492))) (q (q (w 0x15740ec856093af 0x276e03a86a693b3 0x15f43c749dd8ee6 0x162e2c5818e93bf) (w 0x5144f0c88108d5 0x2796063814493c7 0x14924f3c2e30581 0x128c23d49e98492)) (q (w 0x27ae34885ba8947 0x27b601d829901cd 0xb024f7c4770a3d 0xba418449f191c2) (w 0x23c6478830893e7 0x141a279c39b09e5 0x12c428549f58466 0x1014486846e93ef)))) (q (q (q (w 0x27ee0b6831693f3 0x219c319c9eb0c65 0xec24f5c1170876 0x160430e800500e6) (w 0x181c30486890d16 0x16061c08053066e 0x181e1e483c312ed 0x8644fec4ad0a15)) (q (w 0xa5c4ffc30d0aa6 0x280e440846e9403 0x2402502c1090289 0x281e4f280c7082a) (w 0x85a504c4450875 0x237423546698cd2 0x17e430d4a0b8872 0x283600283750b1e))) (q (q (w 0x1482507c2490ee9 0xdec2724a118492 0x7ac1274a1388ee 0x1ce423b8a130a4a) (w 0x8dc18d4a13801e 0x23de47b862c942b 0xb3c3ba4a1784d6 0x286e11d826a9433)) (q (w 0x514483c90704d5 0x287e275878e943b 0x11aa510c9d90329 0xea2314c62910f2) (w 0x1df44fc88798756 0x12641374a238f02 0x191c32485e7144b 0x111450f4a2781aa))))))) (q (q (q (q (q (q (w 0x288c5138a1f88d6 0x102421386cd02aa 0x14ec291823b1442 0x1dfc3c387850e72) (w 0x1df438b80d50f02 0x148c293897c9453 0x289c324823b0d0a 0x288c43c846f0c8e)) (q (w 0x1c5c06a878102aa 0xb4c3ba4a2b8efa 0x1704292886709b2 0x192c51386050476) (w 0x1e1c511887908de 0x1c5c06a87810efe 0x20c07c4a238efa 0x23ac18d80b70752))) (q (q (w 0x53c35287770de6 0x288c0a3815902b6 0x1e344b08a2b0d9a 0x1e1c3c287391452) (w 0xd4c07087810e2e 0x284c3b9800f0ef6 0x281c513846e8107 0x102421386cd02aa)) (q (w 0x14ec291823b1442 0x288e3c387850e72 0x1a92501ca030289 0x280c514c1590776) (w 0x3543c08a2312c2 0xea41d5877d0e2e 0x284c3b9877b06a6 0x512041c0830206)))) (q (q (q (w 0x284e06a89019202 0x2742515c1550e2d 0x12d42534a2d83d6 0x654518c1a9145f) (w 0x28ce3c2873908ee 0x55451ac8791405 0x102421386cd018e 0x1e1439c853b1442)) (q (w 0xb0a51bc7810e2e 0x15c412182e103c6 0x19242f986951172 0x1e3c222846b0c8e) (w 0x18fc2ea85dd09d6 0x34c06780050b1a 0x139c26287370ef2 0x1e040258a35022e))) (q (q (w 0x28d63bf8717022e 0x1a943bb829d1429 0x5540ac815b0d9a 0x258451a8a39828e) (w 0x1e0408b8a370f1a 0x99c286877f0e2e 0x28de51687750efa 0x28da51dc1cb036d)) (q (w 0x20c519877b06a6 0x28ac0638a02946f 0x288420484270d9a 0x40c3c287390a76) (w 0x28d43ba4a2b8e2e 0x15ac29385230492 0x19243c78695088a 0x1434237864709d6))))) (q (q (q (q (w 0x1e043bf826709ce 0x1e344b08a290756 0x1c5c3c083ab1456 0xd4c51b877d0752) (w 0xdec0418a330ef6 0x45c43c8a228107 0x147c23b87810e2e 0x1dd43bf877d0a76)) (q (w 0x148c23b88af06a6 0x1dec041853b0a3e 0x149426c82d290f3 0x190450f4a23915e) (w 0x16e643385b90d32 0x1a943bb88eb1429 0x5540ac815b0d9a 0x25842dc8a1f828e))) (q (q (w 0x1dfc38b878101aa 0x28a63be87850e72 0x288e3bd8a230eea 0x53c348864308d5) (w 0x236c2b586f30d1e 0x1e043ba8961088a 0x1ce4514877f0e2e 0x14f43c784e70ef6)) (q (w 0x288c05485230a4e 0x1ce43bd80830032 0x22bc0f6487990f2 0x142a46dc52509ca) (w 0x12b41d582771476 0x15442a6846904fe 0x1a3c348867f0c86 0x25843bf84450ad6)))) (q (q (q (w 0x14f43c787810f1a 0x92c29185270a76 0x236c23b88790ee6 0x1dec041801909ce) (w 0x239450448798e72 0x1e0422281170ad6 0x1e3c3ba877f0e2e 0x1494293853d115e)) (q (w 0x21e41b884d70a3e 0x20e273877b0106 0x16e638b85b90ee9 0x1e3c43cc2f50de5) (w 0x222246dc445088e 0x22263208a270d32 0x277e22288db13bd 0x9243b9888908d6))) (q (q (w 0x1c5c06381550b72 0x1b343c3823b0efe 0x102421383f30f02 0x14ec291877d1442) (w 0x23c2511c7850e72 0x9dc0ad8a2784fe 0x65417881a70eee 0xb4c29382d50242)) (q (w 0x92426c8523059a 0x1c3c2873913d2 0x3ea515c7170012 0x55420286cd017a) (w 0x11ac13f8493028e 0x190c313854d0aa2 0x15ac34786910cfe 0x14f41fe878f088a)))))) (q (q (q (q (q (w 0x9ea33fc52707ea 0x28ce0d3868f8542 0x2f406386cd032a 0x1c5c3c287390b72) (w 0x1c5c3bf8a2b1472 0x277e21f89de8b73 0x222606a888908d5 0x23ac515c2f113f5)) (q (w 0x53c36687770de6 0x277c444815502b6 0x1dd433f85230476 0x25842dc87731452) (w 0x1df43bf87170f02 0x1e1c27387850e72 0x184419b45b98f1a 0x19fe17b89fa8c23))) (q (q (w 0x16e60418a230b71 0x6ae0ca81ab145d 0x1ce404185b908ee 0x22142f040838f0a) (w 0x5542dcc26b08d6 0x23642b845e1818a 0x263c0ad85b8910b 0x11b22dcc7730eee)) (q (w 0x13f42ae48d98756 0x277e0ac888891d7 0x288e065816713f1 0x22ba316c6490c59) (w 0x180c4f94a2983d6 0x18142f44a2f8c96 0x28d615285608bd3 0x15c251bc2e3057d)))) (q (q (q (w 0x28e632386490d2a 0x9ba51dc2330629 0xd413d4a3d8bd2 0xd4c1d44a3f806e) (w 0x9e401981b686a7 0x13b41a44a4184ee 0x1e143bd80831487 0x291646e846c8107)) (q (w 0x1dca523c0d50289 0xc643bb446588ca 0x19da524c14702b6 0xcdc29b860f0c7e) (w 0x29360e9827a9497 0x287e3c28739143d 0x2882527c8fd0805 0xd241f783eb0e72))) (q (q (w 0x20c3c2877b09da 0x2f406a846494a3 0x1dd434c86250806 0x282c23581170c82) (w 0x287c2228a5112c2 0xf0439c87170f02 0x1df4275878f0efe 0x158a041c0830f0a)) (q (w 0x119625c84a7039a 0x189625c81a9094d 0x12aa305c60b066d 0x12c42ae469986a2) (w 0x294e29c857894a3 0x29563ba81170585 0x15ba52bc1690d49 0x45c21d4a598a4e))))) (q (q (q (q (w 0x183e307833694b7 0x1dca52ec5470a3d 0xb142bd4a5f84f6 0x12f40ca4a618a46) (w 0x1dec1a483b30a0a 0x298e39c87850106 0x1dd2532c2a51139 0x21e608b810b10f2)) (q (w 0x20c53183b31385 0x298e3c2877b0692 0x18da533c30b0eed 0x219c3ba46378c92) (w 0x181412485c114d3 0x11ac444864b0ee6 0x109c36680c702aa 0x1c5c510823b0812))) (q (q (w 0x1e1c3c28739088a 0x1df4531853b0a46 0xfcc51045c18f02 0x1ce42e0878f14a6) (w 0x298c29d80830f0a 0x288606a826a8b83 0xafa2e0c5c10efd 0x28bc2354887910e)) (q (w 0x1dcc1248a54945f 0x277e11d844513be 0xb5443c82bb0ee9 0x277c3c7857b14c2) (w 0x11bc32386490be6 0x138c35281df02b2 0x270c1d583a30776 0x1dfc38b878112c2)))) (q (q (q (w 0x1e1c3c285230476 0xaee3be80830b82 0x27d40e58277131d 0x9fc2568507032a) (w 0x192434285510a9a 0x11a426f86470a36 0x11144e183ab0746 0x1e3c3c089610efe)) (q (w 0x1ce415d85270a7a 0x298c2e0878d0f0a 0x12b428342bb8106 0x191e256854c8b83) (w 0x6524efc3ab08dd 0x1ce41d384a5096a 0x20c23b84df0f0a 0x12c428242bb8576))) (q (q (w 0x9e401982768e73 0x11ee196847a94ab 0x128a050c0a10175 0x62423c40bb864e) (w 0x94e0c3825288f3 0x15020dac1830369 0xcac1ea44a3891a 0x1506246854287ab)) (q (w 0x11f22a1c48d0a89 0x61c128447d8312 0x7b60c281ec84a3 0x7ba0f8c18503e1) (w 0xcac1e941ef830a 0xf5e19583d687a7 0x22d20dcc1830371 0x61c12745458912)))))))) (q (q (q (q (q (q (q (w 0x151e2468546849f 0x130a1bec32906f9 0x5f40f144c38912 0x78e24084ae82fb) (w 0xdd2257c4850a6d 0x121429a43758642 0x9160bf82448a6b 0x902121c17f0485)) (q (w 0x5ec0ce424182fe 0x13a624184e8833b 0xf321e8c32307a1 0xc8c1e743cd8646) (w 0x67e0bd819e879f 0x11d21a6c31f0699 0x120448a41818302 0x14de06c8a3288eb))) (q (q (w 0x2832458c17f1161 0x1c544a348b58642 0x181e1918606922b 0x6aa4a3c4151445) (w 0x54443341ab8016 0x16362c68004941b 0x122c7c58f0009 0x161c00245858b0a)) (q (w 0x162c480048b0f 0x63a2c4c5c3031d 0x171c0c745c38b8a 0x171e2e4818e8b8b) (w 0xcda0c7c5cb031d 0x183419b45c98c12 0x172e33184fa866f 0x16d227dc66709f5)))) (q (q (q (w 0x1a0c2d545b58d22 0x16b632485ac8b57 0x16ba2dbc6490b6d 0x1a2432645af8c0a) (w 0x182634486128c0b 0x193a2e7c6890b9d 0x1a2c2c2460d8d16 0x170e34585c28b0b)) (q (w 0x161a2e4c68b0b91 0x19ec2e245878cf6 0x182e33d860a8b8b 0x122cec6650b39) (w 0x19942e340058cca 0xcde33283368b8f 0x1632309c63f0c41 0x18fc307458d8c7e))) (q (q (w 0x169e2fc85a68c1f 0x175a2d9c5f90b65 0x17e42ef45d78bf2 0x163e2fc858e8bbf) (w 0x620c1c1830031 0x5e400c41898312 0x6160c2801882f3 0x620c3c1870031)) (q (w 0x1d6c00c45f98e96 0x18fe38a80188c43 0x62324c7610031 0x1bc400c464d8ed2) (w 0x198e3b680188c9f 0x62332c7650031 0x2c0ca40198d46 0x4600881948017))))) (q (q (q (q (w 0x65200ac0150329 0xc940c041958e9a 0xcb423c418188fe 0x11f6243847c88ff) (w 0x6222a2c1d10a89 0x1d240bc4189865a 0x17e618e85f882f3 0x652310c7ed0c41)) (q (w 0x1c8431f41958fde 0x19263f986488c7f 0x193a326c7fb0c99 0x1ffc331464f8dfa) (w 0x19963fb86648cc7 0x281a00cc6af0031 0x122c0d5466782aa 0x105c206860e8357))) (q (q (w 0x105e27a8788881b 0x1e1a33dc10d146d 0x2c0c3468389ea 0x45c4f246898022) (w 0x1a4616d83088d17 0x1772351c05f03dd 0x241420146af8b1a 0x10340c746f18aa2)) (q (w 0x1bf64378552881b 0x1c5c38ac10b148d 0xfb44eb47498de6 0x14841f785248e97) (w 0x1d6e34085048e9b 0x16423b0c0cf0b1d 0x14ec528476585ce 0x1db6442830a8ed3)))) (q (q (q (w 0x9ea3f6c0ad07a9 0xb542b849d78366 0xc344388552940f 0x14242828219095a) (w 0x54005894a9447 0xf042914a338022 0x298614a8978946f 0x1db2531c10b13c9)) (q (w 0x141428584e70432 0x106c527476d8962 0xbcc2bf4a4f8b7a 0x29b6301830894d7) (w 0x100a537c8e50871 0x106c0638439125a 0x32c3784a71878e 0x29ce31984388de3))) (q (q (w 0x15c453ac4e70a11 0x29be537856e94ef 0x10d428884cd0ad5 0x143c21c44cd921e) (w 0xc2233dc56f0cf6 0xbd42be4a7990c6 0x293e0638a4e94f7 0x22aa53ec0cb0805)) (q (w 0xa3437848ab8476 0x164e2c985508de3 0x196253fc5270a21 0x31c2014a818c1e) (w 0xc244d085509507 0x18bc48186030cfa 0x13a43078660950b 0x78a544c1fd150f)))))) (q (q (q (q (q (w 0x14422e1c5c30cae 0x2a362008a8b892e 0x2a3e135850f0aa1 0x218443785fb1401) (w 0xb542b74a918b7a 0x2a5608181449527 0x158254bc103148d 0x15bc13f8a998a4e)) (q (w 0x112c086867a9537 0x42c22584388cf7 0x40c11d82ce953b 0x2a862a08578953f) (w 0xc2a1c7c38f09bd 0x141410c83bd14ae 0x233c4464a578a0e 0x295c1de86010d4a))) (q (q (w 0x1e1451943bd8a0a 0x14141d583bc911b 0xbdc3bb888d096a 0x10fc278857f05aa) (w 0x27521dec4470de6 0x12d44464a3382c6 0x15e41ca850514af 0xe544d14aa389e2)) (q (w 0x2a9623b85191386 0x236e21f88db0afd 0xd22553c1c703c5 0x15fc554c45b08ba) (w 0x42c43c86f31557 0x10d2556c7850ef6 0x11dc1e084df06e2 0x6a43474aaf8576)))) (q (q (q (w 0x274e1f989d28d1f 0x2ac625381cb0a15 0xa5c559c1670611 0x2ade487856a956b) (w 0x15ac2b781fd09d1 0x197e32f84e89573 0x15ac55dc4ad1369 0xf0421c4abd8a9a)) (q (w 0x8dc18c4abf8206 0x2b0e25a85049583 0x141a562c2f70eed 0x1dda563c50906d6) (w 0x11dc26f4ac9861a 0x154c12f84ae9597 0x31c38b4acd8a9a 0x63a567c9fb0d9a))) (q (q (w 0x2a9c2a84ad1852a 0x5bc18c4aa78a9a 0x172432b8aa695a7 0x182c31d8456954f) (w 0x2b3e17b8ace95ab 0xb9c2b681fb0615 0x2b660b78a1495af 0x15bc56dc8c708d5)) (q (w 0x2b7e468846a95bb 0x29b43254ae18612 0x183c3308ab895c7 0x2b9615082789573) (w 0x268a519c2db1465 0x26e2450c4eb1142 0x173c0ce4ae784fe 0x2ba612882d2833b))))) (q (q (q (q (w 0x230246bc8d70289 0x9aa575c36906da 0x8ec1248773051a 0x2bbe08f82d095db) (w 0xd2c2524af183d6 0xcf4259875a95e7 0x243c4378abc95eb 0x2bde0c08510957b)) (q (w 0x227257cc24904ed 0x149c2af489d84fe 0xc242b7827f15f7 0x192c3218603121e) (w 0x1db63b683ab08da 0x1db22e9c5d302f9 0xa7c18a476d8962 0x28e651c846c95fb))) (q (q (w 0x15e257fc0370369 0x2bfc2524b0189e2 0x94c13e4aff894e 0x2c1620485609607) (w 0xd22583c4ed09bd 0x12dc2524b098976 0x10a421383489617 0x2c3e155831a961b)) (q (w 0x21761f9839510b9 0x158a588c1d31119 0xb741844b138556 0x2c5e16e830a962b) (w 0xb3416880a904a1 0x55406389f89633 0x2c76123827c9637 0x158a53fc18114fd)))) (q (q (q (w 0x13ac25e850703a6 0x2c8625688c0963f 0x10d2591c2dd13a9 0x2bfa592c3710c62) (w 0xb743b64b2788ca 0x2bd61b48af49653 0x512595c8d108dd 0x3644eb4b2d818a)) (q (w 0x2cbe12482ce93af 0x11a42b583ab1369 0x26d622286410d1a 0x1482588cb110a15) (w 0x19ea3f6c51f0fda 0x12c43c3467b85c6 0xd32598c78909ea 0x163c45a8617066a))) (q (q (w 0x10e40158055012a 0xcd62018401086a 0x2ade32184e7156d 0x1866488861906e9) (w 0x6da599c47b09bd 0xd220dbc4bd0962 0xaac5644b358a7e 0x183453f4ac984fe)) (q (w 0x29fe24785cb14a2 0x2cde1e3864112de 0xc3417382230b21 0x9fc15587770612) (w 0x14bc30e85610762 0x2ae430885c90a4e 0x2ae639b87790f06 0x149c59cc9d91119))))))) (q (q (q (q (q (q (w 0x2ae41c48b3b8ad6 0x29f255cc4c508da 0xa945934a7d882a 0x27ec3a44b3d8ac6) (w 0x1004015834c8e93 0xf1c19a4b3f8806 0x191e32389b4866b 0x26d63218abd0c89)) (q (w 0x274c2154abd88d6 0x191a5a0c4eb15d6 0x25bc54646478cfa 0xf1c29486471206) (w 0x25bc3068af6951b 0x14a454686470b96 0x123c59945cb878e 0xddc583460d86e2))) (q (q (w 0x21ee43d846a951b 0x9aa30ac5c90c29 0xdc45994af78a1e 0xcd43068434960f) (w 0x18c448184c5078e 0x2cce56286f28c1b 0x22c2557c083155d 0x19dc29a4b4384aa)) (q (w 0x283c2914b458c1e 0x12b42544b4790ce 0x98c1f08b449693 0x12a2131c5710ad6) (w 0x157c1a5827f1376 0x10b4065853b080a 0x2a4a5a5c77d0d9a 0xecc4c94a938a4e)))) (q (q (q (w 0xedc25d875a9327 0x2c442b14b4d8692 0xd225a8c4b1169f 0x2d4e2758aeb13a6) (w 0xaea5aac1d30a15 0x1d2a5abc9a307da 0xd245298b5708f2 0x1e143bd83b311d6)) (q (w 0x14e42ae84bb14a2 0xcf41a1842a88f3 0xb0c45c824296af 0x1426984c90bb6) (w 0x45c06980710876 0x2d6652387729173 0x219c45c80971415 0x27d204bc8a3022e))) (q (q (w 0x283c3b948b9896a 0x11dc25989be941f 0x2d6e1a58404937f 0x190448186310669) (w 0x176c120433588d6 0x35429780050a2e 0x139c2b5802b092e 0x183448784010806)) (q (w 0x1904321890312de 0xcd40888115022e 0x13141e38a0b08d6 0x137c2738b3a8483) (w 0x18c4487843506e2 0x22d2297c6410c86 0x1a3455c4b3b8702 0x4442c04ab98bf6))))) (q (q (q (q (w 0x160631884350872 0x11ec297846d1572 0x1054366878316a2 0x90420484110816) (w 0x1df41e387790e6e 0x1c5c3bf878f0f16 0x2cdc23d852e9573 0x102455c83ab08da)) (q (w 0x1cdc3bc84c50482 0xf1c3c787170f02 0x2ae63be877f0f16 0x240c3c38af30801) (w 0x11ac32084f51662 0x2cf2579c789078e 0x1b343418b378962 0x2bcc2048b3d882a))) (q (q (w 0x1dec55c878908fa 0x1df43bf878b0f02 0x10d426785109573 0x191c2e5863112de) (w 0x2ae43c689610a52 0x1e2c1e3878f0f02 0x1e0450f877d0efe 0x26fc55745cb8e2e)) (q (w 0x149c588855e8c8f 0x12ec28284e70ad6 0x190c48782bb076e 0x1dcc53286cc937f) (w 0x2f406a80c70eea 0xf045058403022e 0x11ac3208903137e 0x11dc59b4a658f1e)))) (q (q (q (w 0xb3c1c28a06955f 0x45c28e86190eea 0x10e42978103022a 0x18c448783c1086a) (w 0x1e0c3208643137e 0xd2228ec4c50ef2 0x14ec28c852f951a 0x16042fd8ac90ac2)) (q (w 0x20c1e085090432 0xeac5a784bb0576 0x1054366851d08da 0x299420484110816) (w 0x1de43c187850ef6 0x1dca041c78f0e6e 0x2d2c063853b168e 0x14763be86cd085a))) (q (q (w 0x139c5648afb0ad5 0xecc4fb85050432 0x1e143bd8427169a 0xfac28e45818f1e) (w 0x180c57a8581085a 0x240c32585e91132 0x11ac321890f0c82 0x1e2427a87871662)) (q (w 0x1c5c3bf85cb0106 0x2d3228ec7810efa 0x1da42c0cb510766 0x1dec27a87870a3a) (w 0x172c04187890f0a 0x1e043be87170efe 0x1e1c29d85808a3b 0x1dec59884f50aba)))))) (q (q (q (q (q (w 0x147420487890f0a 0x1dfc38b877d0106 0x174a041c7810b96 0x34c02981f50b0e) (w 0x219c21d82c3057e 0x1dcc1248775022e 0x149c291823b1112 0xf2415d83b7136a)) (q (w 0x226439b87790782 0x1e1c262864b0b32 0x11ac32086310c8e 0x1dcc44e85528a3b) (w 0x2f406a84930eea 0x282c2018401022e 0x240c32387870a3a 0x191443786410c62))) (q (q (w 0xbc43a4451d88d6 0x35413585b904fe 0x1dd437982490ee6 0x160611d81170216) (w 0x16e61678a930a45 0x160436680c715d9 0x40c08b87750b72 0x92404b87748b73)) (q (w 0x149c2d0852300f6 0x1dcc069856b0b0e 0x291c0a283730992 0xf041e485b90876) (w 0x226428687370ef2 0x18c432585990bd2 0x11ac321890f0c82 0x15c41248980812f)))) (q (q (q (w 0x35426487750ee6 0x100c21a8103022e 0x14743c480971416 0x190c4818631121e) (w 0x1e344b0846b0c82 0x1c5c3be87810106 0x20e2e5877f0f1e 0x1a9452482311119)) (q (w 0x25e0ad877702b2 0x1c5c3c08a1f0105 0x11ac30686408107 0x10d453f8b0686e7) (w 0x13143c5863112de 0x2a3459a85608a3b 0x12ec10c847b1592 0xeac46085090962))) (q (q (w 0x14742fd864108da 0x258427587850ef6 0xdcc20484150d9a 0xf1c39b877909d6) (w 0x145a1b9c77d0f16 0x10d416784cf0476 0x45c318896f0eea 0x282c320810310f2)) (q (w 0x183c33b451d88d6 0x102459e89608b73 0xdcc3c4847d0a3a 0x1df43bd878b078e) (w 0xaea1b9c77f0e2e 0x2bac4e9824b07aa 0x2f4152856104f2 0x27940a287730d9a))))) (q (q (q (q (w 0x14e42bd8879148e 0x1476275877f0efa 0xedc46084bf1119 0x228455289c68b97) (w 0xf0421b837109be 0x14742e582bb155a 0x192c32088990c62 0x1c5c3c2877b08d6)) (q (w 0x1e041b984eb0efe 0x17ec56444378106 0x14242b088610432 0x11e429c851d0d9a) (w 0x10dc2048961082a 0xdcc38b877d09d6 0x283a21bc7810106 0x8ec06385e110ce))) (q (q (w 0x11e451b840288f3 0x9fc58686cd018e 0x1e1c2ae855f1546 0x13d459888991206) (w 0x1dec235864b0c82 0x11e629c87890f0a 0x11e42048b310ab9 0x2bb453444798a72)) (q (w 0xb0c3ba451d818e 0x10ec3b984d30492 0x14743668581148e 0x45c50c451d8476) (w 0x26da2c0c10310f2 0xf0413c852304fe 0x51421c8773017a 0x21bc28e8581148e)))) (q (q (q (w 0x22642f485990c62 0x11ac32586410c8a 0x1e2423c878d12c2 0x1df43c08373086e) (w 0xdce041877f0e2e 0x56c0a78b33012d 0x1e0438b808306e6 0xdce0f684e48107)) (q (w 0x11bc2a6835b154d 0x1a6221bc6410cfa 0xd4425444798366 0x1dfa2c0c1b30a3b) (w 0x20c3c0878f088a 0x174e0e584a88b97 0x137c270837b03d9 0x183627588db0bc3))) (q (q (w 0x182459f464788f6 0xbdc53347379222 0x18b4338474985aa 0x1dd629385148ed3) (w 0x141c30182190e91 0x223428884b50ce6 0x268c238857f0a4e 0x1bcc21f860d09d6)) (q (w 0xf1c3c08083088e 0x172c3bf878b0efa 0x1e0404185cb0c8e 0x72c44646478efe) (w 0x11bc1d5850b1113 0xd2c20088fd0c8a 0x228625884a5094e 0x236e1a184f11541))))))))) (q (q (q (q (q (q (q (q (w 0x263c25581a91119 0xd5c2a9827f159e 0x100c20087370696 0x1904322890310de) (w 0x1de43c183ab08de 0xd5e450878d091e 0x295c2858889094d 0x110422185cb06ae)) (q (w 0x1e0404184470de6 0x1dfc3c5877d078e 0x1a0c3bd864708fa 0x158a1abc6470f12) (w 0x191e44684b9055a 0x20c3c0860d0b95 0x191c3c3847b082e 0x10244b084150d9a))) (q (q (w 0x1e043bf877d06ae 0x105e1a78b0a86af 0xaec25f83b71181 0x18344d18519111a) (w 0x1dfc2e58357087e 0x160a15dc7810106 0x294c4e1451980e2 0x297a306c34909e2)) (q (w 0x74c0a28a47017a 0x15f444688790396 0xd3c2e94647887e 0x191c29e8349111a) (w 0x295c3c2877b0a16 0x21e40d48b588c8f 0x12a429e857d111a 0x191c1db83a50692)))) (q (q (q (w 0x1df421f87850ef6 0x1e32323ca570e2e 0x15f42938539086e 0xeac28582190e92) (w 0x21842fd864108de 0x123c1de8a570c8e 0xd5c21f87790f06 0x1bcc22084430b96)) (q (w 0x1a0c3c08083088e 0xaee3bf82bb0f12 0x10244b085391671 0x1e0415d85cb06ae) (w 0xd5e1d58a028577 0x100a1dec4c70ad9 0x2b1404b4437878e 0x100204bc71702b6))) (q (q (w 0x25c3794647878e 0x20c2e5877f088e 0x23c2041c7810576 0x22bc16740978a52) (w 0x10d449684068577 0xc2c4c185708b97 0x1b3646f82c08d07 0x1cde2bc885d0ab9)) (q (w 0x291a3a4c2a90ac5 0xfd42a1478394e6 0x2b723c4c55f0f0f 0x1b23c6c45502c2) (w 0x29c0c143938726 0x7ac16848798066 0x22862228b229113 0x97246fc21913a9))))) (q (q (q (q (w 0x7040fc838b07c6 0x28ba0fcc12b0252 0x148c3d3425d88aa 0xba422a89d49307) (w 0x26d614b87a8931f 0x26fe22288d3162d 0x84a4e1c47709c9 0x2c24e3c2c103be)) (q (w 0x260a058c5830b46 0x2b824c1c5270a52 0x163a503c425052e 0xc22507c10f0226) (w 0x15ba50cc29105ca 0x97e172830904be 0x287e10d821d0b11 0x22f616e88bd162d))) (q (q (w 0x28be08881150b19 0xc22524c4471465 0x63a147c2d7051e 0x1cf2529c21b043a) (w 0x295e3d080150022 0x295a52fc4450f35 0x8a4532c4a90362 0x13dc27a87730f46)) (q (w 0xdb446087a512be 0x1eac533c36906ca 0x135c2824a5f94be 0x12941b48a698752) (w 0x29fe3d1836506da 0xdb419e8a670eb5 0xea2533ca7f06d2 0xb440818a0906e2)))) (q (q (q (w 0x19043c8863103ce 0x275423582d505ba 0x864116879302b6 0x1eac28587190f36) (w 0x13e43d287731182 0x102452f8a6709ea 0x1e741b4836506da 0x299e116821094bf)) (q (w 0x12c428283910751 0x1e9427a87a316ae 0x18c334801094ff 0x1dcc3d083a906fa) (w 0x2af2549c7a509ee 0x282a550c529088a 0x29fc5494aa3888e 0x2a4e0058a5694ff))) (q (q (w 0x1e4c11b831b054e 0x5640ad86cf0d4e 0x2a960a387a102aa 0x902550caa10e32) (w 0x111438c8799154a 0x102439d87950f3a 0x2a9e3cd87a714fe 0x155c23d838f1345)) (q (w 0x2d4c5a0838f8962 0x2a9c3d588c109d6 0x155e53f87a10f2e 0x2304275838f16a5) (w 0xfd41f5851e871f 0x85c00581b8954f 0xfac28f84dd0cd2 0x1e5c1bb834907ea)))))) (q (q (q (q (q (w 0x13e43b98a5f0f42 0x155c53f83a90f46 0x11dc553852e89bb 0x1e5c2ab84dd155b) (w 0x137653f8a5f0f42 0xb422abc22f0425 0x11ec2724a7f83ce 0x248428082129573)) (q (w 0x5f41614abd83ce 0x15c429182e10476 0x16341c287a70baa 0x1cc06788b5078e) (w 0x219c52d843900e2 0x243c55e8791022e 0x190c44c85990c62 0x1114237864b0c82))) (q (q (w 0x268c35387ab02b2 0x1e5427c87730776 0x175626283ab0e76 0x10e2562c477154d) (w 0x1eaa564c46911ba 0x2b242228acf96a6 0xf1c1a183ab022e 0x17543d18ac50f4e)) (q (w 0x1e741fa83eb0746 0x1e5c3d0885d0e32 0x17563cc840909ba 0xe8c2ea8abd0f21) (w 0xeec4ee45d589ba 0x175638c84dd0baa 0x297c3d087971175 0x17563cd85d509ba)))) (q (q (q (w 0x274c27e893d14c9 0x13d43d184f70ee6 0x1e8452f83b30692 0x17543d284dd0f2e) (w 0x1ea4294854c9177 0x11f425284ad0962 0x13d43d187970f4e 0x140c10a4ac98f4a)) (q (w 0x24f45328503893e 0x13dc3b98ac9154e 0xecc1a484f50f46 0x1eac3cb87a114be) (w 0x11bc322886f1176 0xeec35381590756 0x17543d284dd0f3a 0x12a226ec7190812))) (q (q (w 0x6e410b45038a06 0x19a452b41b98cd2 0x1e4c45e87aa8bab 0x141410c822d09e2) (w 0xd2421584b113ee 0x22ee52f87a10f2e 0x2a8424e8aa70f4d 0x137420487ab0eb6)) (q (w 0x11c426a4a658686 0x11ac3d3842f154e 0x18b446784010c8e 0xb042f885f30cba) (w 0x274c2be84e705aa 0xfd421387a914ca 0x199c36788bb07e6 0x7943d28791022e))))) (q (q (q (q (w 0x2a942ea81df03d2 0xd4c3cd834b0812 0x1e5c0038a5f074a 0x1e7438c84dd0f32) (w 0x236a217c4dd074e 0x11143d58b53071e 0x1e5c3d38335087e 0x102439d87950f42)) (q (w 0x1e745528aad0f4a 0x1e843cb879b0e32 0x1e6427b87a514be 0x10bc3b984f90f46) (w 0x11bc0ac8718871f 0x1e9c32389030c82 0x13741a58409158a 0x1a9c1a4879b0f46))) (q (q (w 0xeac1dd83b30f3a 0x13e43d28799071e 0x1e5c217877309ee 0x11a21c7ca5f0f42) (w 0x1174306442f888a 0x292445e86f50f56 0x1e74456879b022e 0x864116822f0f26)) (q (w 0x142438c879103be 0x13b423d892109c6 0x13e43b98a8d0766 0xd0c3d087970f46) (w 0x1274282446986ee 0x11c654683b309da 0x135632383c7125d 0x102452f847108d1)))) (q (q (q (w 0x243443f446989ba 0x2a94222824088e3 0x102439d87950f3a 0x2b3c3cc87a70f36) (w 0x1c643cb87a108d2 0x1114552846a8483 0x7ec04e88b08bab 0x282c2b883090382)) (q (w 0x45c16e8b17057e 0x1ea22f8c44504be 0xc5413f855b0aa6 0x12b4273857105aa) (w 0x1024116850b0a12 0x22bc01b82168ab7 0x1e4416a81e7059a 0x156c3c985f10d06))) (q (q (w 0x13743cf8797154a 0x166430184450a1a 0x21bc321890f0c96 0xe9420485d50c8a) (w 0x2d4c3d5838f09ba 0x2b143d184f90ee6 0x297c1a4879b0482 0x1c6423487970f42)) (q (w 0x1ce421542418f3a 0xfcc42e83490736 0x1e8c52f87a10f2e 0xfce12087a509ea) (w 0x142c215c4b514ad 0x1e8c1a8830b0432 0x137412087a509ea 0x93415f879088d3))))))) (q (q (q (q (q (q (w 0x1e9c21885230476 0x233c323840108d6 0x17ec30085eb1206 0xd2c204879d08d2) (w 0x1e8c1a8873d0f32 0x137412087a509ea 0xfac1fa879b071e 0x1e5c3d08a5f0692)) (q (w 0x142c2508214871f 0x15f43404469845a 0x297c1a483f507e6 0xfce12087970f42) (w 0xb541f9842b0a09 0x11a43c98351071e 0x13dc3b984f50f46 0xe3e26e82410f4a))) (q (q (w 0x1e4c1c7815b0f39 0x13745ab871908d2 0x13d43d184f70ee6 0x13721c7c2410f4a) (w 0x8a452b43f3874a 0x12c428584dd06a2 0xfcc1c784f50f46 0x9043d284f70ee6)) (q (w 0xe3e11782148483 0x11aa1f9c4450ad5 0x237421a442b887e 0x24b4200446988d6) (w 0x16e456644a1887a 0x156e3d08a9289bb 0x8c42dcc2a70635 0x17c612682ce8bab)))) (q (q (q (w 0xb32306c1a50421 0x1bb232ec2d10152 0x8f4289468382c2 0x12b40cb89868ee7) (w 0x61a458c4a50956 0x93c29248bb814a 0x23760f28ae891b7 0x9ea497c1ad1311)) (q (w 0x60c10b4989835e 0x7440da49d3830a 0x1b6a52bc4a50956 0xeec35a4a5f82ce) (w 0xe6c2304a65843e 0x1484163857d0af6 0x2a8611e85149527 0x9a2552c95b1085))) (q (q (w 0x2c5a556c5fb11de 0x1a4c2b64ac9843e 0x2b3e25884a68d27 0x164e29484250b25) (w 0x734574c3f50abd 0x2bae2538aff164e 0x142a521c95f1485 0x12ec2824aed92e6)) (q (w 0x2bd629c87ec95e7 0x12243444afb954e 0x2b457d89d90aba 0x14e4290851f0656) (w 0x2c1e55387ec95f7 0x1aaa585c0d50805 0x2c463e7871d02b2 0x1a22591c45508d5))))) (q (q (q (q (w 0xcac29080ad13b2 0x147c583855d0912 0x1afc11587d8960f 0x44005864c9663) (w 0x8940054b33907e 0x440058740966f 0x60c1084b398f76 0x440058b3d830a)) (q (w 0xf1c5054b3f832a 0x2ce600a8b38968f 0x2cfa5a5c1950309 0x2d363958b3f802a) (w 0x18fa5a7c1ad042d 0x54395800b0022 0xfe42a04b518e56 0x153a5abc57f0af6))) (q (q (w 0x543a246938d26 0x1f4c0f2800b16b3 0x2c0088b5896bb 0x36413e4b598fa6) (w 0x1d342a34b5f835a 0xe5c3404b618a42 0x15425b1c5070a16 0x9c41574b6590f6)) (q (w 0xd4401c4b67839a 0x2dae23b84aa96d3 0x8425b6c477094d 0xf525b7c1d3039a) (w 0x73410a43ed87da 0x1c425b9c1d316e3 0x1bda5bac445088e 0x141a5bbc7b7088e)))) (q (q (q (w 0x11143d54b7989d6 0x1c0422a882496f7 0x14a435f4b7596ea 0x18a421b4b7d8d86) (w 0x2dfe0d182148c53 0xe740364b8196a2 0x139209bc1370276 0x149c51b439d83ce)) (q (w 0x25965ba8964946f 0xc6a5b7c1e716dd 0x22bc5b04b838552 0x2e1600780170012) (w 0x2e1e2f880ab0a45 0x2e2610881e716c5 0x6125c5c1b10429 0x84c39081e51702))) (q (q (w 0x2ab655683069703 0x22ec5c6c0330429 0x2d425c7c27b04ee 0xe542304b918452) (w 0x1cb21cac3f91552 0x13dc27a8083035e 0x2e560e985069727 0xc525cbc23516a1)) (q (w 0x72c5a84b9985e6 0x1d341a44b9b8a16 0x15ec1ca857e973b 0x2e7e2588506872b) (w 0x2e525d0c4f50e59 0x12f44ec85630ae6 0x2e8e25e8b54972b 0x2e96390872b10ba)))))) (q (q (q (q (q (w 0x2e942af85730a09 0x1cac3908b9510ba 0x13d43974573897a 0x2e9629f8992972b) (w 0x2e625d3cb791729 0x264c2854ba98466 0x2e862538ba09757 0x158c397847d039a)) (q (w 0x14e425e8721163e 0x2ebe1518562975b 0x159439681d3174d 0x159625e8bad14a2) (w 0x2d425d3c4eb0af5 0x12f45a845658aca 0x15ce2b98b50975b 0x2e825d8cb550abd))) (q (q (w 0x2ec429c847d1736 0x2e6e39088c10e5e 0x1c9c0b488ed08dd 0x1cac390839505aa) (w 0x23b61b483ab0812 0x1c725d0c4f70e5d 0x8cc280869f11da 0x14065cd8219172e)) (q (w 0x180c184827f0abd 0x23b60b3846f0c96 0x23b438e82a90abd 0x1c9c29f857d05aa) (w 0x13c458683490d8e 0x1cac39085010a0e 0x2e6c1b483ab0812 0x15cc5d6856516a2)))) (q (q (q (w 0x1596258872c8a03 0x21da2b9c4450e49 0xdca1b2c36d06ca 0x6a40d2824f001e) (w 0x1c84562852e86db 0x14be1a784770e56 0x14bc23b846516a1 0x23b625c84a68a5f)) (q (w 0x2b2c27785470fd9 0x151e23b834306ee 0x2d4425a836d094d 0x11dc39084e51452) (w 0x2d4425a8ab086db 0xd243a6836d0742 0xd441a7852f0a8e 0xdb623b872b0e42))) (q (q (w 0x2d42297c41b0de1 0x21dc23b84ab03a2 0x10fc2bf436d86da 0x1bc603081228a8f) (w 0x102420985630e65 0x2e6e14f82769563 0x1e025d9c3c70b95 0xa7c2b1496192c2)) (q (w 0x20a42098aa4976b 0x104c20d86dc976f 0x1ba420a88309773 0x109436c4bbb9772) (w 0xa6c18d4bbd900e 0x204a5e0c225177f 0x15b25e1cbbb177a 0x1054417466b8cd6))))) (q (q (q (q (w 0x2941294bc58dce 0x84a5e3c27b04ee 0x8cc5a84bc983d2 0x2f361548b509797) (w 0x1cb45e7c36d0e61 0x157c1fa8a4297a3 0x145a521c56316c6 0x1da61e384370ed2)) (q (w 0x75c5e9c1d10429 0x2f5e25e8b6297ab 0x2f0a596c1491659 0x2cfa5ecc4090ac6) (w 0x2f6e243847f034a 0xd1c244842d0ab9 0x186a1a0c341091a 0xbc418b45d78bae))) (q (q (w 0x5a4393461b8556 0x154a456c8ad0d3e 0x8cc2ad428b8516 0x2f7e4ee871897bb) (w 0x2f8619e83430859 0x21e223ec32d08f9 0x1741c948798656 0x13ce24584f28727)) (q (w 0x1752588c8ad1621 0x2ee45de4be382e2 0x186e0b6861a9773 0x298a344c0150d11) (w 0x254452e4a638292 0x2d162428b4494bb 0x186258dc4151635 0x58c4c746198642)))) (q (q (q (w 0x37400480de931f 0x37e0ca868881bb 0x2372344c24d170d 0x59c50348dd801e) (w 0x161c2d0807a940f 0x2ce63dd8b38970f 0x225a5dec1ad1605 0x2cfa44bc6470a52)) (q (w 0x233c2354be597aa 0x2fa619e868097cf 0x2fae00980170e89 0x8525f6c1f10425) (w 0xa6c4464bef832e 0x1224245850697e3 0x6bc0d0895697e7 0x130a5fbc21517eb))) (q (q (w 0x1d2c3f644c397d2 0x2b2c03181ec8e97 0x72c5e34063924e 0x4400a89d2924f) (w 0x8940ca8b3717d3 0x4400a8662966f 0x2fee4218bf98016 0x2ff640b8437100d)) (q (w 0x14a440a4bff905e 0x1d6a601c8111803 0x267a602c505073e 0x21ec2a94c07845a) (w 0x3026051812090f7 0x15ba605c2d51245 0x1ba472ca9d11ca 0xf040574c0d873e)))))))) (q (q (q (q (q (q (q (w 0x304605182ce981f 0x29aa351c6a3059d 0x8cc4d84a6b89d6 0x304e1248b609363) (w 0x2be45b081a908fd 0x2cdc18c4c158492 0x20fc2948846982f 0x14a45994c199086)) (q (w 0x4400a866311ce 0x62260dcc190016 0x121c0058011002a 0x307e00a8182983b) (w 0xc522fbc5c70bed 0x1840904c21844a 0x10da32ec65d05a2 0xc441094c23818e))) (q (q (w 0x41c082858e984b 0xc6c1188b50820f 0x1c740a381610d3e 0x227c31f416182c6) (w 0x29642b04c2792ba 0x37c1694c29921e 0x30b611880de9857 0x9e2617c2490599)) (q (w 0x30c61248af90066 0xcc0d380df04f1 0x30d60d682149867 0x10da61bc2d50599) (w 0x79449f4c398836 0x30f606c80fc9877 0xdae1b583690ac5 0x84261fc2490a85)))) (q (q (q (w 0x68410a4c419722 0x130e2618b629887 0x10da622c1af04ed 0x6a406f4c479206) (w 0xc52624c27904f6 0x11543934c4b858a 0x10e451b856e989b 0x11ac46385f4946f)) (q (w 0x31463c48bb4989f 0xa9c3634c53897a 0xbc4376815f02c2 0x79c620416196a2) (w 0x13e427a87170e5e 0x31060e884b50e5a 0x142c27383ab1471 0x5841198c410a0e))) (q (q (w 0x1c9c22a8b5105aa 0xbc437682f30e6a 0x1cc41b6872e82c3 0x31063c385629473) (w 0xaa425c8c558abe 0x106c065898698af 0x8f41354987851a 0x19ae335851298b3)) (q (w 0x12c45938aeb1389 0x4400a86ca938b 0x2bae370800b0dc2 0x54008800b0cc9) (w 0x68413d4b279076 0x2c0c24c5b8542 0x7340ca8c5d802a 0x2d8262fc27d04f2))))) (q (q (q (q (w 0x13fc2af4c61983a 0x13dc4244c638af6 0x319e0418c6589f2 0x2c9a634c1090e01) (w 0x318c18a4c6b89ee 0x31b62588afe98c7 0x22340c2899d18d5 0x65400a80110016)) (q (w 0x248c631848d183a 0x299c4464a3b9476 0x6144ce8b2709ee 0x440058183183a) (w 0x6542a48aa5002a 0x157c2ba89f494cf 0x27d65338a3b097a 0x31a251dc5390abd))) (q (q (w 0x13d43de4a67822e 0x31a617982cc98c7 0x15ea637c4f90c91 0x13e441b4c7185e6) (w 0xaa4637800b18e7 0x31cc0084c7593ea 0x31d64fa82a918ea 0xaa463a8c730029)) (q (w 0xa7c0ff8c6d13ea 0x31ce4fa82a9183a 0x8b463acbf3167d 0x31cc63cc88d18ef) (w 0x203a639c9f50552 0x31436c4c7b89ea 0x13e44064c7d81aa 0x320627c86e298ff)))) (q (q (q (w 0x212a641c4f91039 0x13e44264c8589f2 0x1d642238754990f 0x540058c898c9e) (w 0x13dc40f4c8b8022 0x540058758991b 0x1640364c8f8022 0x2fb2648c1410276)) (q (w 0x45c3764bed800e 0x42c37b4c93821a 0x1c6c06387b2992b 0x31c3cc4c978da2) (w 0x1ad263ecc7d0d9e 0x6264cc15102aa 0x20a46474c9b8022 0x540058648991f))) (q (q (w 0x2cca64ec8370022 0x1d438d4c9f802a 0x1d43994ca18d52 0x32961dd850a9947) (w 0x329e00980170245 0x1ad4588821f0615 0x3541364ca98f9e 0x32b60e582169957)) (q (w 0x226a657c1e70cd1 0x54c1844cb1835a 0x30cc13d4cb3850e 0x5143198a9c996b) (w 0x27ec0a38703129e 0x9b265bc817062e 0x17b42f282c10412 0x20aa65cc5bb0b7a)))))) (q (q (q (q (q (w 0x5ac4d44cbb89f2 0x2a861e38aa0997b 0x258a4c8c4f91321 0x264c4604cbf9246) (w 0x177c33c44a38946 0x177e12c82430a6a 0x15bc23585271609 0x1234244855c960b)) (q (w 0x221644288b69983 0x2972661c22b0631 0x2976196832b0676 0x2396174844b11c9) (w 0x10ea662c2490a45 0x844bc46cd8d9a 0x39c2028553038a 0x16bc481886f061a))) (q (q (w 0x192c32086450c06 0x331e503846b05b2 0x39423785ab0c89 0x168c22b80b3070e) (w 0x45c50785830c7a 0x9c0848113021e 0x2a14201840507b6 0x31c663843f104a)) (q (w 0x45c40c87e30ea6 0x115e0a9810f0226 0x9c1e88a0f0c45 0x17ec4818403080a) (w 0x113416e80970612 0x43c0a98cc708ae 0x1d4c3f188190226 0x392087c0c7022e)))) (q (q (q (w 0x23c42ff82650b56 0x31c08782d7051e 0x54c08b8805102e 0x9f2087c0e31772) (w 0x17ac0a280bd11ea 0xad42fd81cd10c2 0xac40a982d7051e 0x3a2158c2ff01c6)) (q (w 0x18442d1835d0166 0x11bc028858f0b06 0x17ac2d588cf0582 0x180422384430882) (w 0xc2450385fb0bfe 0xb5e06180bf02a6 0xad41ad81bb1115 0x11042be85270aaa))) (q (q (w 0x11ac237843f0886 0x17fc300886f119e 0x115e17f854904fe 0x9fc21f89b70af9) (w 0x167c111807a8aab 0x160c2c28589143e 0x296c05f80c300a6 0x190444c8631028a)) (q (w 0x16160a9846b0c96 0x8542c180770ef9 0x73405f80c30b12 0x226415a81450376) (w 0x8642c285550d0e 0xb6440a8457061a 0x152413f82d505ba 0x1f7c0a980e305fe))))) (q (q (q (q (w 0x2192061c74f1012 0x2014061830905ae 0x1f7c404874f100e 0xac40718bb902a6) (w 0x30e2a4827f021e 0xf43ab83ad1405 0x16942ce85c7066e 0xc8c16d82d90166)) (q (w 0xfa41b080210126 0xc241868481038a 0x39c0728403080a 0x23f42fd85530aa2) (w 0x16f4430886f0b56 0xac406180c713ca 0x152413f8bb9021e 0x1df201ec15301c6))) (q (q (w 0x1d4391409389ee 0x113430740c38d62 0xac61728764821f 0xb5e2a98871060d) (w 0x115e228844d0c21 0x2f1a087c451021d 0x6c434c45558a1a 0x167608e88ca8b0b)) (q (w 0x167e4088c030ee5 0x3ea31ec0df04ed 0x173c0cf40fb81b2 0xc0c18286928b9f) (w 0xc165bf88ca8607 0x1a4e289896d0579 0xe041ac81fb150d 0x11b4235857107b2)))) (q (q (q (w 0x18dc467868d0872 0xb0436685f30bd6 0xb742228117117a 0x1a6640283d982b6) (w 0x1f2c0ef88090fbe 0x20123b2c723100e 0x1dce2f582c1022e 0x2332438c4b10abd)) (q (w 0x1f2c0ad89090ee6 0x344012826c919b 0x23bc2f582c1141e 0x25d421085fb08ae) (w 0x204c48488f10612 0x1e643a788090fbe 0x25b63e5815b05ba 0x197a476c1a511d9))) (q (q (w 0xb74466465f8b8a 0x2d8a466c7cb03be 0x1d424dbc48f1276 0x331e4db8a5b8452) (w 0x201c2628567119a 0x1484262847f0e46 0x2032466c7b30eca 0x25b46638cc989ea)) (q (w 0x149c26281df0ace 0x1c8c3b288cd100e 0x300c1de48cd8f66 0xb742b388130b3e) (w 0x129a1dec7990f96 0x203449d89b7041e 0xef4262856709ea 0x17bc2f5866f0d1a))))))) (q (q (q (q (q (q (w 0x204423e823d057a 0x77c3b284c5119a 0x1ecc3e582dd0f32 0x201408b8a08877b) (w 0x1114402476586e2 0x139c4b6c571119b 0x18c4487876509c6 0x56c18485fb0bfa)) (q (w 0x1c8c4dbc80705ba 0x138a663c7cb1212 0x33362768ccb86ee 0x15842b1853b1611) (w 0xa1c36c8ccd161a 0x1f8440589b704fe 0x1e64663880f0e46 0x84a4dbc80f0f96))) (q (q (w 0x1d944034b098432 0x45c15f85f30c6e 0xb7423d84e5100a 0x194a663c811047a) (w 0x167c0148181141e 0x25bc4598c59057e 0x1d3c3ef88ef0bd6 0x204411e82dd0ace)) (q (w 0xd7c1c68a868053 0x17d42b681fb07be 0x1a3445b85510a9e 0x300c01485fb0cfa) (w 0x20243ef88131212 0x20443e582dd0ace 0x23343b640298f32 0x201c16e815b06bf)))) (q (q (q (w 0x1f2c663848f0052 0x26dc3918799101e 0xb74265877287bf 0x17f448782dd12da) (w 0x1f2c16e815b0612 0x56c40344cb900e 0x22de16e835e8ee7 0xb7418484cb0bf5)) (q (w 0x142a265c7cb0ee6 0x24ec29d899314b6 0x132c13f890910e2 0x1f8440584f5101a) (w 0xf32265c3df0e46 0x144c28b86230a5a 0x3442688117141e 0x316415e82bf019a))) (q (q (w 0x17ec47785eb12de 0xf3611e82dd0612 0xf34484835f100d 0xb743a787df0ee6) (w 0x33243cc88110f96 0x1ecc1de83df0996 0x11241e7435f8e46 0x163c21d843d0c46)) (q (w 0x334068805109a6 0x17ac31888670582 0x1db2028c11710c2 0xf521dec15b088a) (w 0x9ba1e6c5250e9a 0x332440743cf832e 0x3440298b3a87bf 0x233c433846d019a))))) (q (q (q (q (w 0xb0436685f30b2e 0x8b4222821303be 0x1d3c40684f5100e 0x149c5374449822e) (w 0x132e29285210782 0x8541d5849f0a15 0x144320822d08da 0x11142658477101e)) (q (w 0x45c286874f0fbe 0x1c8c4028449100e 0x7a60f484e480a3 0xd7c3cc80510f65) (w 0x11144f08a0c80a3 0x243c54382628893 0x2ee4211841f075a 0x283422488d70b76))) (q (q (w 0x5b435886d918fa 0x8b4222831902de 0x1f7c40684f5100e 0x2d82211c1171012) (w 0x219c63e89fb0556 0xf0421c86391132 0x132e08b85670a4a 0x8b410a849f16c5)) (q (w 0x201c22284cb08ee 0x143440284230ace 0xb8c17086ff0e46 0xd7c3d9805105aa) (w 0x31f40b68c1680a3 0x243c4958a368997 0x202c265886689a3 0xc6c15387508997)))) (q (q (q (w 0x69410a452d82da 0x26de2cc89c692db 0x14c1c084c91169 0x11b42b880cd01a2) (w 0x233c34688671412 0x17cc2f585970c6e 0x14e2228117057e 0xe041e283590c31)) (q (w 0x11ac236805709a6 0x19041618a090872 0x16ec43085ed1256 0xb5417186ff0996) (w 0x1d3c404844500a6 0x201c08b8799047a 0xf1640888050f66 0x134e29682250ea1))) (q (q (w 0x26121e2c3c50e45 0x84c10a81df032e 0xd7c02883c48a5b 0x1bfc26986d880a3) (w 0x201c45ac14f02aa 0x1461af80510e46 0x1e643a780531009 0x1f2c16e80510476)) (q (w 0x1f2a029c8070f66 0x14e39180530ee6 0x25da1afc0d10b05 0xfa4046802306b2) (w 0x11b42b7838b009a 0x4ac094814508d6 0x16dc2cb88cf0d1a 0x115415f85f30bd6)))))) (q (q (q (q (q (w 0x14b23b9c2e30212 0x134c63e8799045a 0x1d3c45a87730dfe 0x13ea296c7df1012) (w 0x243c131860f0992 0xd6420f8bb9091e 0x108c2dd88d70702 0x132c22289eb0892)) (q (w 0x20243ef8805022e 0x31f436c88b503fe 0x2b4a20fc72309a6 0xb8420f86b10456) (w 0x1dcc37f852d05aa 0x1f7c404874f116a 0x14411d850d0e46 0x22d41e280530f66))) (q (q (w 0x146403872300a6 0x9fc48484bd1475 0xf1625a8b7880a7 0x192a20fc4471009) (w 0x2de463d4423936e 0x8540d281d1101a 0x14602888150ea2 0x13c425e8b0d0ac5)) (q (w 0x296c0284449855a 0x344026858280a3 0x268a068ca05019a 0xeac50044cb8a4e) (w 0x13ee29c857c89a7 0x1422296c8d90a11 0x244245acac7072a 0xf8c068838b06b2)))) (q (q (q (w 0x4a4095846b08da 0x4242db8597119e 0x13940ef869881a3 0x2034014876508ee) (w 0x13dc27c8631101e 0x1f7c48483090bf6 0x1f2c0ad82dd1012 0x13e445b880c8053)) (q (w 0x1df4403815b0052 0x1ecc39188150f96 0x2a344e2402980a2 0x32921c5c47710ee) (w 0x3442f943e3895a 0x34608484550582 0x5bc2dbc0750d61 0x23664928268916f))) (q (q (w 0x2044492c47716c1 0x1e6446c823b047a 0x13e440684f7101e 0x25ee437897a930b) (w 0x2612210c42108e9 0x1443be87b3041a 0x1d942f18268930b 0x205449289c30476)) (q (w 0x1df410589848bc7 0x34437f498580a2 0x20243ef814702da 0x222068c8070e9e) (w 0x1ac402d82370776 0x1d9403a89c306e6 0x8ec15e85f30c6e 0x1ecc40a8477124a))))) (q (q (w 0x13e440684f7101e 0x3342c647658efa 0x1794137807700f2 0xaf40c085ef0ca2) (w 0x2044601823d0d26 0x1e643a787df0eca 0x13e427b80290f66 0x83440980510efa)) (q (w 0xa43d9881501a2 0x1b64028877d100e 0x204c3918985051a 0x1443be820b0f32) (w 0x1a3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(20,1135012671697371222),(30,6825840278565533507609),(34,7822338328240803946633),(40,102266796630102),(41,76473524073036313497616441),(49,8966180598543021457582),(65,1425454),(73,11677818966),(75,309521584070535900715876286496),(80,116560246309013),(88,1703885830509216127492984450138118),(93,133056142303399),(97,9664380975),(104,9298276008123997798460),(110,12215058583),(111,15302287528),(125,65288783485255803557019783),(131,123615100178952994481725446),(135,122408351372412926619615298),(154,121508719665298),(155,56825417187140972093505674),(176,106115557187614),(188,80273610948643),(190,10994736874783114616842),(192,194620672491619),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(202,1597608),(206,14351810109017361276934),(207,10847144907794660253702),(213,130307631890567),(218,819750800968704134),(219,1121524411998199942),(220,1035927981598785670),(241,1621353597059530792),(244,1058470170803429515),(246,102266259726474),(247,128654538793098),(248,128655344099466),(252,212523165492200682788326650029407069528578917757329434),(288,14564114486),(289,11289920813158069854226),(290,11289920815357093109778),(295,102266796662930),(296,133053122240658),(297,133053390676114),(302,37782510927659966457446429),(303,114859759342597481028821024),(305,517249969341432039186687935647780430217282),(325,13872496536165005320233),(327,11806208973589042167833),(344,123617277192009961460531234),(349,73449401725068866288173190),(363,36573843362462369485094960),(385,309521584107519482296655028257),(386,6494042136799083577430),(410,156547503123621811077211596800598703620128),(411,14794739153262386675778),(416,16711983256),(422,1468229558448218118),(425,8486439133692984574086),(427,63169953139549035506647062),(431,963137299869344482792256454666),(434,1094503917571219657),(437,136903225057464),(438,133606435250206),(441,8670987639222433071242),(442,1486246156249423882),(446,128656552321162),(453,5050921701201310862443003059290286),(455,11745411217),(457,13624279181),(458,76473265980763713637466300),(462,1058470170803527855),(476,1026937277300359313),(478,616563959642325039357987618847),(482,1139539913844588713),(486,133605830836370),(487,1396207697397170198),(488,12470512453668838203410),(489,16242082003),(490,14228807826),(491,16242073746),(492,20771337617174625256993328191460687903),(495,15705358422),(497,11812348009),(502,14832787602),(505,14020088509751603503195),(509,126457260597382),(518,20106601897586841678289148997976522786),(523,136904701657289),(527,53332555776029),(528,108807788350313756595970088),(529,13024194045784655093786),(533,1585388571379564576),(535,12987070831177367224400),(539,12618090910408166268950),(548,76473745636652471689748633),(555,123315045737123898500644930),(561,16913244316),(562,1121523315976634537),(564,29319845736440270149992480),(568,12654903332112488210463),(570,1621353595046060072),(572,127008761110663),(573,16242229475),(574,16242262243),(575,15705358563),(592,27506309415048039130251290),(593,614092315121282617533422796994),(599,13724936101522781667380),(609,76171477288263967927828648),(613,139103993299061),(614,69293514628534381390676508779802746962),(616,1032515441575152628765896966170),(617,931027628072683564197621268505),(618,34760011924706101771681818),(622,511805285337479959051515661745160391819330),(628,1639370194860736556),(633,138554371817693),(637,1139547611231649980),(640,16980582430),(641,8523418194081480040614),(652,117570471080879847869915142),(654,127558852329607),(661,13872496542212319518776),(662,12987570774167117332512),(663,4464634531228745654297),(666,13724918087124272185396),(667,100616656593031),(672,136355885498580),(673,138554908754132),(674,136355079839911),(675,139104060145757),(682,837770698042949747),(683,11745443985),(685,12215189558),(690,136904834859038),(697,68725987057694),(704,127558852468871),(705,14351864145614343323654),(706,127008761045127),(707,14647012050793696149510),(708,14315123789751604543522),(709,2312442300355490579888528234397714),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,309521584070576447955929595929),(714,3481959),(715,3514655),(716,3547451),(717,1860017436120989718),(718,6899789433930282745942),(719,916151800326586246175534833719),(723,3350805),(725,3449113),(726,3514649),(727,3547417),(729,3350811),(730,3416349),(731,79170608947231),(732,869291496448458905),(735,1116998272918749241),(736,15839133801),(737,259998239548003133278107533346),(738,14647165183078376472610),(739,14794739135668052885538),(740,14499591248083033849922),(741,27808651550416138681237526),(742,102816082608267),(743,14352026281799475060742),(745,1044962120431968425),(746,869287647553724561),(747,2711851),(748,3186995),(751,36272091640008663909163026),(752,1062978719843827886),(753,23021416411159850164163502311031062316366426325023),(754,3449143),(756,3547447),(757,3383611),(758,3416379),(760,1094478076094660755),(762,14020088512500852293692),(763,11695686131284848214050),(764,80273610948675),(769,3547457),(770,3187043),(771,2028466291749516060052333485178886),(772,3187015),(773,14647165200672710262850),(774,1040428282691272873),(775,14942313105852063088706),(776,15052993570294320398402),(777,3318097),(778,12064621030353373036610),(780,32040223946946570214768650),(781,1121502422637977753),(784,80273610948709),(786,1121523315976364201),(788,284755528881373903497283764246),(790,3514711),(792,3383643),(793,2842911),(795,3514715),(798,1026921882392527014),(799,80273610948638),(803,12618090910408166268998),(804,1035908187906162790),(806,1089951383434608754),(807,702641815480746012),(810,100617260703894),(814,914334090999971996),(815,269902968788123804504984715298),(817,1116972981198831736),(818,1053922586415644778),(819,3579060201952221806617),(820,11745444009),(821,37783212025555599678210098),(822,3416435),(823,3449203),(829,940939013525403965817992208413),(831,1139516820946133145),(832,138554371817676),(833,702614870398582801),(836,1099011912359174291),(837,86441553801713006451875865),(839,1040432130579177622),(840,11806208973589243494429),(844,20771337617174625072525887454365171743),(849,8633923006042299809963),(855,11326598117525976858630),(869,684627416971264024),(870,27808651491857247890653210),(888,111612913737874),(894,1896081970556502072),(906,86441553801710807428620317),(923,626472924513747514806054297794),(924,136905037242576),(926,819735405792378934),(928,837749804301860922),(930,864771402066083904),(932,1121523865061171369),(933,134156727894237),(934,133605831123122),(936,1376342),(938,80273610948698),(940,80273610948704),(941,1135035764528775372),(942,64080595611984007657504902),(944,1012661248707141040212998701062),(948,34760233285634986286137366),(950,616563959642325039907743432736),(952,16912810108),(953,20771215915279992755492794126762762269),(954,1666466560019677234),(961,227808473501008997628787286042),(963,138554908754137),(964,9298280542513307263160),(966,37783211944479808718872593),(1014,134156727894228),(1070,1026942225639678146),(1071,1035907085977903135),(1072,3383583),(1073,2629919),(1074,1445673074652561430),(1075,10551947470165694996502),(1076,86447346525242053827764246),(1077,1950094376537817120),(1078,102816283074587),(1079,3449209),(1080,136905574113464),(1081,36574286156377732283760672),(1082,837722313356206107),(1083,1094503917638443206),(1084,116009685147786),(1085,36573843403009611417452576),(1086,36574286124865180886564896),(1087,12986944725439260139551),(1088,2892063),(1089,3088695),(1090,309517654212968340240143417392),(1091,1589803657770450970),(1092,1058449279075696779),(1093,2028448957264014187371642338213922),(1094,11678318638),(1095,126453501706287),(1096,129758144315587),(1097,15839617219),(1098,1589837196700614712),(1099,309521584070549424160954171448),(1100,3547423),(1101,129205167055014),(1102,1094477526070378553),(1103,828762948495417479),(1104,309514329630174497402702397472),(1105,86441553801713007995387935),(1106,708131022280062442320593084447),(1107,1058439924568932382),(1108,828762948696744083),(1109,101167351095319),(1110,9664208929),(1111,8965991420966902775942),(1112,571996609764109550677930729494),(1113,11437526296992653131814),(1114,9335115476166438781104),(1115,7121168378309328101407),(1116,129757875806377),(1117,873796744135131270),(1118,37781330205425513064038426),(1119,1445688469694595114),(1120,139103993397456),(1121,1044962122311065775),(1122,139103993348298),(1123,3121505),(1124,1139513522008596634),(1125,80273610948694),(1126,68725987057750),(1127,3514721),(1128,2892097),(1129,1445708812874547232),(1130,106115221495968),(1131,29319845686869884500394006),(1132,18136064262251954405982246),(1133,8966135548799832473746),(1134,8929066404873044705419),(1135,53498546600677189226037280),(1136,2580767),(1137,707150362641645626),(1138,37783211917454912755327005),(1139,1134987379708313724),(1140,9298028310144627245212),(1141,1121530463540412625),(1142,1121523315976298665),(1143,3383607),(1144,36574286084320138514333728),(1145,2629943),(1146,1414228693312036890),(1147,2810167),(1148,1292563883072208918),(1149,16980418780),(1150,3449175),(1151,2810143),(1152,26599578080260235488083990),(1153,3383639),(1154,3088727),(1155,1292563883072307222),(1156,1116998272918667321),(1157,136351656386614),(1158,2892119),(1159,3416445),(1160,14315123807345938333762),(1161,16980418748),(1162,6457108103609828458526),(1163,1139547611231617208),(1164,133606032556210),(1165,103366643826827),(1166,6899852479376994861102),(1167,1058448728581857446),(1168,1062978718233223343),(1169,106115490054319),(1170,9298276039463637147826),(1171,8929061902373466022057),(1172,127005875372207),(1173,3416411),(1174,2842967),(1175,8633913996643820191879),(1176,1094503917571162290),(1177,1135044010932404326),(1178,12765664863547799822362),(1179,1135013220848730158),(1180,1139547611231748312),(1181,136904834859094),(1182,127006881996969),(1183,127005875364010),(1184,1134992872366907451),(1185,8486340029205837258813),(1186,8929061886975671803965),(1187,29319661219450040407744537),(1188,15503745190),(1189,783706608773414958),(1190,1053905541636317280),(1191,85768349671451),(1192,16309330130),(1193,102816149790859),(1194,114361021833383),(1195,9150648036531136495784),(1196,106115154436265),(1197,16711983288),(1198,842274297670213779),(1199,14564270256),(1200,136351119515694),(1201,15704899680),(1202,16912711773),(1203,11806208971939372072977),(1204,11745411121),(1205,95663954321425),(1206,127005405601961),(1207,3383667),(1208,1135035761374396585),(1209,864792845160398992),(1210,37783211921949166198521888),(1211,2028448957264014187361744988487686),(1212,2028404384168011861222355525255174),(1213,1896143544348737592),(1214,13872496542762679066649),(1215,1135043453391888414),(1216,102816283836477),(1217,63475320946320323218677814),(1219,4464580488031405129753),(1220,1040432681274695830),(1221,1116976274834137143),(1222,9298028310144627318940),(1223,4612122915974116933661),(1224,869298094524391520),(1225,125358554357954),(1226,11585073224686030372890),(1227,3121467),(1228,14020088509751603503133),(1229,11806461178466844147744),(1230,139103993348266),(1231,129205167063215),(1232,139102985822269),(1233,139104597401820),(1234,864757652734271518),(1235,1116999922856960055),(1236,79171280035871),(1237,9664462895),(1238,139100838338653),(1239,11585073225236054728730),(1240,106115490046121),(1241,129757875929289),(1242,9150404751430072582169),(1244,1693481561116835896),(1245,1396207697464320022),(1246,9150449786876590481433),(1247,309514329630138468605683433504),(1248,96768768565387),(1249,1094503917571096746),(1252,13872496542762007986201),(1253,1121515066820534441),(1254,9150454358654328242328),(1255,1094477526070509718),(1256,1094477526070542490),(1257,873794544776331398),(1258,29319845722916825407553568),(1259,1040432681274515591),(1260,136905573990569),(1261,819734300642893855),(1262,819750799357165599),(1263,1585381974309797920),(1264,1292586425544015904),(1265,29319845722898681519357974),(1266,10551929440923711389721),(1267,11585118260681431556122),(1268,1094498968359362743),(1269,27808651491856696322809878),(1270,693282995252667918627511648273),(1271,1099011915513651410),(1272,1292566082363932698),(1273,11806479192865420607517),(1274,139104932602040),(1275,136904701509808),(1276,29319698144468883111936022),(1278,13960085609),(1279,931027631282565655659077369888),(1280,931027631282565655659077173273),(1281,29319698112917294823981078),(1282,10551803340134145040406),(1283,4464548965583463874585),(1284,12765709902292852490266),(1285,29319845736440270149648410),(1288,1099011914909311159),(1289,26599578080272879938953242),(1290,106115221422225),(1291,1544765462205054998),(1292,11806479223652350337056),(1293,1396214294534086678),(1294,16926990841650492131721238),(1295,117269494144196338226946082),(1296,11437373169657520209951),(1297,71334297747781722267123744),(1298,11437445235497895346198),(1299,55917283791708376690819104),(1300,73450914385104509913620614),(1301,869297544769020057),(1302,8966176068551893532811),(1303,122407096840658888262115334),(1304,127008761110697),(1305,29319845722916825340444701),(1306,1121530462130856089),(1308,127001244287006),(1309,1139547611231748280),(1310,1950088878576943126),(1311,109413756493959),(1312,8486331036855090659496),(1313,623997044176904320624507682992),(1314,1562802403186180128),(1315,10551929453568162258970),(1316,29319808829428677921341469),(1317,2515308503280075497729613917339700),(1318,824256049930616982),(1319,10588976081698453446681),(1320,136905574113496),(1321,122105197422654854925770786),(1322,101167352135815),(1323,8523413684433464967302),(1324,1711502556964552764),(1325,11879702614),(1326,138555110088899),(1327,684600475714592801),(1328,164713282278481511039913544070692832624646),(1329,10551947485558790660121),(1330,941305103041044527),(1331,85765866643483),(1332,1058473471016304838),(1333,1139539913106530491),(1334,1950094376806318112),(1336,299616249518986732073845473305),(1337,1292583676697788442),(1338,13960085613),(1339,14020462341507164897340),(1340,1292568831210225696),(1341,1139544860908806301),(1342,12618009843415447429145),(1343,1058449279075868826),(1344,13318999627365622546498),(1345,12617969311018800898073),(1346,849303339624973870246088081440),(1347,269902968788159846498022473772),(1348,269902968788159846498022473789),(1349,13651113095330674655303),(1350,15772434637),(1351,7626953570371634206016490371997718),(1352,86748101947868244244430873),(1353,626471413319534461378024931483),(1354,1288114707726852118),(1355,10552235715936553009183),(1356,136903694680181),(1357,114857140314784724117061689),(1358,12765709898993713274909),(1359,103366642786331),(1360,111829918476942290041921591),(1361,29319808829438021958082586),(1362,15369437304),(1363,133605831155925),(1364,9335079443521531822237),(1365,76473265980758765432438941),(1366,19647258430258388293517350),(1367,75264598447103409489559705),(1368,8560117965864955469854),(1369,11806353092076122865689),(1370,11806461196059701379097),(1371,1589900968979234908),(1372,1090000317876617386),(1373,13959536745),(1374,1058460824954691759),(1375,1558361479949549659),(1376,106115489857681),(1377,129757875929257),(1378,1094503917571219669),(1379,15839338672),(1380,96718677547955175890878481),(1381,1094504467595583690),(1382,931043344219167655751412547668),(1383,136904701657254),(1384,1000292125438272184708288053282),(1386,2515266406971510306941989988876316),(1387,114859759342610675168288800),(1388,106115221397649),(1389,1715924790516842528),(1390,37783211944482009621430304),(1391,1445708812874612768),(1392,29319845722916825407619104),(1393,1589806406616678432),(1394,824256599686324374),(1395,1693481565412073560),(1396,1121523865128444088),(1397,11275534360),(1398,8560226104489257844880),(1399,846779545692643467),(1400,1058449279075721355),(1401,136905037054153),(1402,1139547611231699156),(1403,93696068076206599713513494),(1404,1094477526137757862),(1405,139104933011682),(1406,1121502422705299632),(1407,8560329705972183711912),(1408,139104597278925),(1409,8929061901822569136274),(1410,7708187234437712904646561622360096),(1411,136905574211810),(1412,11745443889),(1413,12617969311018801094687),(1414,9187505488733100589209),(1415,1121502421899804825),(1416,12886081569),(1417,1121523865061171353),(1418,11806479192865622130720),(1419,11806479192865622065184),(1420,1089974476467519658),(1421,3579060207452397232153),(1422,842273746773524627),(1423,1139547610694746281),(1424,139103993200745),(1425,12987070831177165439005),(1426,1860098252708995154),(1427,15704850538),(1428,616563959642325039907743424544),(1429,1445708812606111776),(1430,10551785325185745502233),(1431,1094478076094898330),(1432,8929021365024385925136),(1433,133052182446194),(1434,76473745672681269380055234),(1435,125357279027375),(1436,12483625018),(1437,32039522930116279035576326),(1438,7158129430350789689478),(1439,125356138160296),(1440,139104865837273),(1441,282280554205729115229634494482),(1442,297140974714950986839901093940),(1443,284755528881373903497283764250),(1444,127006881923177),(1445,770207905056112774),(1446,96768768671774),(1447,100617059385479),(1448,1376286),(1449,9335110972568355045570),(1450,127557308981417),(1451,1139547061408858300),(1452,12886278208),(1453,1540340479873966102),(1454,7084391993653530525760),(1455,824256600088977543),(1456,1135043461848514738),(1457,138554170474672),(1458,36574286124867380446691360),(1459,1116998273120755879),(1460,1040422783455133831),(1461,1094503917571063974),(1462,1094503917638443174),(1463,1058448729185837225),(1464,101716638163113),(1465,12416573609),(1466,138548934877277),(1467,837755298839748666),(1468,139103993397424),(1469,9297978721614351261750),(1470,9298248963432396005392),(1471,96768768680071),(1472,842269899086774302),(1473,1121502421899878560),(1474,9298276039463032807571),(1475,19948973277228446670471174),(1476,9298203951079313760422),(1477,127005405601927),(1478,96768768532615),(1479,58639691477384140665700490),(1480,11879702558),(1481,100616521998366),(1482,15704317982),(1483,11879456798),(1484,1139516821147680944),(1485,1121502422369714342),(1486,73450656274812013314064562),(1487,136905037242544),(1488,15703859230),(1489,136903157817513),(1490,9335174032309725307074),(1491,139104597401788),(1492,1139516821147680937),(1493,1044960472104190128),(1494,16712015902),(1495,1121523865061089449),(1496,1121530463204802729),(1497,34760011924705551143452694),(1498,1121523865061171383),(1499,125906430140503),(1501,136349643120727),(1502,73146875099735434166681735),(1503,869295345208991904),(1504,869295345141883040),(1505,16644243545),(1506,1089954680358510679),(1507,1089973376754573478),(1508,129204428857483),(1509,12953460766),(1510,136902151184414),(1511,129208119345182),(1512,129200267509790),(1513,128104917229737),(1514,15637799081),(1515,1135044010999939241),(1516,127555698098265),(1517,1053967119187042471),(1518,106115087343670),(1519,100067236249654),(1520,14564303000),(1521,106114214731921),(1522,128108406898863),(1523,1932097572630626336),(1524,1026927379413794950),(1525,107215269707840),(1526,1053944579198673031),(1527,11812593703),(1528,869296445190422574),(1529,1876144),(1530,74962108706231131907154087),(1531,9150648035428604969135),(1532,136354744041592),(1533,16644374648),(1534,1540294300922478614),(1535,1540364119910842390),(1536,1134973634403524694),(1537,1135040155125456982),(1538,1135035764528775309),(1539,129205569806511),(1540,85772310077578),(1541,106115221545021),(1542,130302598029450),(1543,6567734527056520831059),(1544,846779546229465235),(1545,9298276039463032807607),(1546,623996742166819330510323900585),(1548,1135043461781430389),(1549,1135043461780930677),(1550,1859752),(1551,8412589088309450457222),(1552,869298094524981417),(1553,103367400738063698075312153),(1554,869298643676774561),(1555,56524071293057988377526302),(1556,126039704146252481790967868),(1557,1026923530787553434),(1558,1026926829926490257),(1559,1094478076094898346),(1560,1094477526137757831),(1561,1026921882392518791),(1562,100617126535303),(1563,102816283967549),(1564,103367622207080622914215958),(1565,1040434330542137483),(1566,65288783485251954930679943),(1567,9298262511619103187123),(1568,9298280544163245916344),(1569,100617126535337),(1570,1040432681274720431),(1571,15237528568874922598422),(1572,1040456870597681302),(1573,7121285486749288890539),(1574,68725718106141),(1575,309521584070576447957808676896),(1576,76171514204269011489194167),(1577,76171514204247570408464553),(1578,1135044011537268920),(1579,9298280542513239957673),(1580,11437499272096421175318),(1581,824254950418882710),(1582,1026927379145359498),(1583,8412539554211376054410),(1584,1135043461848121512),(1585,126456320319546),(1586,15705358383),(1587,15705358510),(1588,1139516821147631786),(1589,15704850479),(1590,9187519004478308466856),(1591,1035908187906162735),(1592,1139544861982597307),(1593,16980582593),(1594,11812593832),(1595,12953444520),(1596,12953387054),(1598,100065758928919),(1599,15435743279),(1600,126454038126616),(1601,15435776047),(1602,133056342933551),(1603,136354877866031),(1604,702641815480746077),(1605,125355601133661),(1606,15704211503),(1607,1376352),(1608,66498447197151379519078544),(1609,85768014356507),(1610,6862891406993494630427),(1611,102264782405655),(1612,79167052046361),(1613,8412471982622967382032),(1614,15436415078),(1615,133056209158258),(1616,102264245534767),(1617,136347495292945),(1618,15570698385),(1619,13087752347),(1620,11806780977473848311855),(1621,11437373169657520111647),(1622,97318524502185),(1623,129205167055017),(1624,1058448729051619463),(1625,11806208974138932191257),(1626,1026921882392379527),(1627,3914970574575776663767414210813974),(1628,710595718614070529746301829142),(1629,15435825199),(1630,5940558740995055149087),(1631,1053948428294750304),(1632,16711983320),(1633,869298093920878737),(1634,1099011913835569335),(1637,129758144340138),(1638,15772262570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076017,get4 s2076017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec044805b03d9 0x83435885e3046e 0x203c403879900ea 0x22dc27c880d09ee) (w 0x205406882e30dfe 0x1443be80290e46 0x10842a745e38f66 0x167c4b7867d0aa2)) (q (w 0x1644329865b0302 0x13e427b874f1012 0x300c40a82df05c2 0x153c11b83e285bf) (w 0x23bc03a867d0d62 0x8f416f819904d2 0x1ecc2f188111806 0x201c39180290f32))) (q (q (w 0x34440980510efa 0xc4c11b85b68333 0x22dc16a819904fe 0x205406882e30dfe) (w 0x1443be80290e46 0x8dc65240d18f66 0x34449d85b70333 0xa4028877d09f2)) (q (w 0x24ec65240298e46 0x336066835e81a3 0x6062c486050301 0x144134c4f90ef9) (w 0x18e275806285bf 0x1443be84f7101e 0x80446c42e18052 0x204411e8313955a)))) (q (q (q (w 0x1df43cc87b305c2 0xb84406435f80a2 0x82445f830685c3 0x204411e8307840a) (w 0x1e643d9835f05c2 0x242440680510efa 0x1cda1afc2df0f96 0x24ec2758739174a)) (q (w 0x203c40687e11016 0x1443be842189ee 0x11dc57d459f8052 0xb7c2cf835e8bc7) (w 0x1df427c82e085bf 0x12cc25142e180a2 0x15fc2bd845b1552 0x202c27b880f09d6))) (q (q (w 0x13e440682e10fc2 0xb5401480510efa 0x1ecc16f82db0dfe 0x13dc40742df8f96) (w 0xd7e27c842085c3 0xa4028877d05be 0x13ac45c875085bf 0x1443be84f7101e)) (q (w 0x13e440682df0052 0x1632014c0510efa 0x93a028c07900ee 0x14f42be40ad815a) (w 0xb7e2758508849f 0x1342210cc7d0e45 0x22f2251c445022e 0x24fc10a821903be))))) (q (q (q (q (w 0x19a43a844b3835e 0x20243ef83d903be 0x167e26288070f66 0x203c27a84b31019) (w 0x1ecc40281170b3e 0xa4403872302b6 0x13dc10586988967 0x1df43d988090fbe)) (q (w 0x205440387230966 0x167e273866a8967 0x128e08b88f50945 0x14b22f7c2a30ea1) (w 0x78415e452d89ce 0x2d140c68259150e 0x15c42b7838907c2 0x17f41ac85eb121e))) (q (q (w 0xc2c4df88a10bf6 0x15c20c6c44505ba 0x243c46783e18a5a 0x1d42296c5fd0c02) (w 0x2645a14605846a 0x1f2a328c2c1057a 0x56c39144b38966 0x196e15087508ca7)) (q (w 0x1ecc32d803d0db1 0xf639188130052 0x17ac43388ab057d 0x45c18585fb10c2) (w 0x2fd45e48b8e8cb7 0x1f8440584eb14b6 0x296c494466b8052 0x1a4e40784f5101a)))) (q (q (q (w 0xf6014803d0cd6 0x1f2a335cad10619 0xa201ec4b3007a 0x5446546998bde) (w 0x2f2425e8b8f035a 0x1f844058a5b16f2 0xa434986990052 0x232a01ec4b3007a)) (q (w 0xf43be469381ae 0x1a660e98750807b 0x11b4293843f1345 0x180443788cf0a9e) (w 0xe5416a83090bfe 0x2de456383ab095a 0x202c275869905be 0x201c13f88130fc2))) (q (q (w 0x1a6663f803c8a9f 0x1d4239bc3bf1365 0x153c4934765878a 0x1d440ff80630052) (w 0x12cc01e86990eca 0xd7c01e82e10f96 0x2aaa01ec4b3007a 0x10a42b144b38e6e)) (q (w 0xf225bc2a5096e 0xf63e588070ca6 0x141a2a7c1a1178d 0xa6c3a846999486) (w 0x1d4239bc029007a 0xf439b831b0462 0x1f6445987a68e6f 0x228614483088ecb)))))) (q (q (q (q (q (w 0x2d8a455c2890de9 0x79c459cbf317ca 0x1abc12248b78426 0x13c08880730d5f) (w 0x291c141826f086e 0x1f343c98cab01aa 0x22643a187c70e3a 0x1904481864b0bd2)) (q (w 0x216c22288228507 0xc242b48550917f 0xc407e48d98cfa 0x69427a884c91eb) (w 0x79c429821517f2 0x267c5b149278426 0xa242a984ad1277 0xa14110818e930b))) (q (q (w 0x26de184830b0502 0x1c624cdc21f1335 0x2b7c4cd49bf80ea 0x1d4392871d088a) (w 0x1cd24dfc9bf138b 0x328c4df89c780ea 0x27ec2098ca293f7 0x28360a388b70106)) (q (w 0x156a507c3c70a29 0x26c08d4a378452 0x1c45238b0b0b66 0xebc3f187250c22) (w 0x12041f28451088a 0x154c2a8846b08de 0x2184481886f119e 0xc342fd85ff0c02)))) (q (q (q (w 0x12b41454a438512 0x1f542e884a9033e 0x4441a584990b1a 0x291c202807100e6) (w 0x2264481886f032e 0x192c32086450506 0x1f3406a844508d6 0x290c3a187c70e3a)) (q (w 0x86409282b7146e 0x10c4412419f83fe 0x233c5238b0b08d6 0x17ec30088611206) (w 0x1eac39a8289061a 0x26fc04142838fba 0x67e10c8283033e 0xa14141ca2f031d))) (q (q (w 0x2264186828b948e 0x192c17382e50c06 0x208c222846b13aa 0x216c3d4873300e6) (w 0x1ff4420876b0fb6 0xa0a0cfc219033e 0x291c12f828505ce 0x2264487830d0616)) (q (w 0x174632586430c06 0x181c2c781110f05 0x174423683ad0c22 0x1c40398823088a) (w 0x1dac3ed885b0e66 0x102c48587fd1082 0x8640cf84130822 0x1e0e0ba8147141a))))) (q (q (q (q (w 0x2f424dfc953184d 0x13dc27c872f066a 0x11144df8083141b 0x28de389871f0e4a) (w 0x290e32484f50cc9 0x84c0d681af03ce 0x1d40418953042a 0x30aa51bc95d146e)) (q (w 0x79408f82150342 0x211c61a88e714df 0x2ab603a80829557 0x257451b87351556) (w 0x238c1078c2a946f 0x8a406f8b5f04ee 0xadc23584451036 0x2b460f28aee9557))) (q (q (w 0x2f406c84370c99 0xb44124820f04f6 0x1932569c95d059e 0x9e413d8249035a) (w 0x51421c80bd078e 0x25742228ad30206 0x25745688c270eaa 0x72c2e64ad3913e)) (q (w 0xb541858b590e8a 0x2264481863115a6 0x2aac32586410c06 0x2aae44f821912ba) (w 0x79408f8cad1855 0x2aac473884715a7 0x2f3a555c95d113e 0x11145064adf866a)))) (q (q (q (w 0x283638f87130e4a 0x28dc5558083155a 0x28dc5558083138e 0x28de03a871c938f) (w 0x794555c11f1855 0x30d410a86630342 0x13dc02a861895df 0x98c1e384350872)) (q (w 0xeac1d6850909ce 0x1044411844508da 0x104c42087fd0816 0x2bee34b864b0c72) (w 0x1ccc5db8aef1559 0x2b4c3314aef8826 0x2bbc556895d113e 0x271c2098bb70e66))) (q (q (w 0x51c0ba878312ba 0x2bbe2b4846a8f07 0x19045a1c5510612 0x16f4430886f0bf6) (w 0x17ec33e8b42971f 0x2d0e2f388ef119e 0x9125d2cbef1955 0x176c04b88f10a66)) (q (w 0x264167800505aa 0x40c02780250476 0x3545238cab04d6 0xa245c78b430d3e) (w 0x1ab40a382b70d4e 0x104c35586c30d42 0x30d45378018800b 0x11dc1e645db8d72))))))) (q (q (q (q (q (q (w 0x1aec19a86bf0492 0x111427b84f90d7a 0x29be35086ad0d66 0x176e2ed86a58d4a) (w 0x1ae444f8ad30031 0x5d42ed86a512ba 0x142edc95d028e 0x1e0c36186c10826)) (q (w 0x27ec45b80828d4b 0x210c4934783833e 0x2b4e0e982ae924f 0x2b4c03a892712c1) (w 0x5d43c184130e66 0x1b023c1c6a5028e 0x1e0e3c18005800a 0x30744e98b85107d))) (q (q (w 0xb5462f8097032a 0x9c40d682cf05a6 0x249e13f8953042a 0x8540d6819513a5) (w 0x249e493811f023a 0x2e1658e89cf1665 0x6b410788e305a5 0x14a42228b8504e2)) (q (w 0x21bc467855108d6 0x86418685ff0c02 0x51c493827f056e 0x12b41d58aec924f) (w 0x21bc467855308de 0x87c18685ff0c02 0x9fc0a389270106 0x60c13e492782ea)))) (q (q (q (w 0x65400a800b0022 0x249c4238aed81be 0x2d645fd89278826 0x1a943c182a101de) (w 0x2e1435c8aec970b 0x1a9407787830542 0x1e0e25a8ca48d4b 0x2e163d284f50f46)) (q (w 0x17c417480970e61 0x2d0c5d28b810dda 0xb440f38b850512 0x2e125c0c2270826) (w 0x1bb25c2c227133e 0xa245c78a4704ba 0x104c5c08103170a 0x11ac09383089703))) (q (q (w 0x165c46785fb148e 0x2e94093c5e711de 0x1eac38887350512 0x104c11382fd1702) (w 0x291c54f826a9703 0x3541448b8f1686 0x104c17e8b510ab6 0x2e1617e82ce953f)) (q (w 0xeac43785fb13fd 0x51450185bd10c2 0x2e3e085882493ff 0x1cd414480d513fe) (w 0x2a7c5dcc7ab0e22 0x208a54fc4131702 0x19041f04b818e2a 0x2e042dd8861121e))))) (q (q (q (q (w 0x1c3c22a8733028e 0x216c174885b02d6 0x5ac54f870f0f52 0x1a9411781470d4a) (w 0x226438a87cc87c3 0x104c22a846b0c96 0x1f743ed86f90f26 0x30340434a9f8e3a)) (q (w 0x29da5e8c3bb0a12 0x864321890f0776 0x1154174898f08d6 0x46a53bc4130dea) (w 0x32aa5fac5870b62 0x29dc1448b43041a 0xa2412e4a778826 0x104c53b87190dda))) (q (q (w 0x2ee62098bb914ef 0x2264523810500a1 0x11ac140864b14a6 0x303622a898f04ba) (w 0x294c30783890ae1 0xc2c23689f30502 0x218448785fb0c82 0x10442058b810b76)) (q (w 0x1ccc22a82e9181a 0x1dac42d870f0f52 0x20c5dc87fd1082 0x5ac0a38a9f07c2) (w 0x7942ab43e18d4a 0x2cca60bc64f181b 0x84a613cb850492 0x51405e82790596)))) (q (q (q (w 0x68461389bf0206 0x226448785f5042a 0x11ac10c864b0c86 0x305c22a82e9131e) (w 0x27524dfc89f12ba 0x37c16682d512ca 0x85c10981a10432 0x26fc42388e703ca)) (q (w 0x26fe44f895d0826 0x218454ac0bd1529 0x37c2fd827905a6 0x84c0d082190616) (w 0x198c17481e5042e 0x210c42d870f0e66 0x26fe4ae889f137e 0xb440f584f70e15))) (q (q (w 0x305e29b82fd0c9e 0x1c34613c2491709 0x37c1674c7b8bea 0x243c63d82d51947) (w 0x2594383846b0c86 0x305e041895d182e 0x9243808b470e19 0x22640a280bd04f2)) (q (w 0x40c4b2846b0c96 0x26fc3768c170826 0x22243264c178826 0x214406f853705fa) (w 0x2e144ae8249107e 0x1fe42c68a529113 0x9e41248767107a 0x1dc03c80bd019e)))))) (q (q (q (q (q (w 0x22240818a0d028a 0x226448785f509ee 0x11ac148864b0c86 0x1154174898f04ba) (w 0x104c4df8083182e 0x22261e08cc48b1b 0x7ac60bc2fd05a1 0x239c29b80de98f7)) (q (w 0x2e1427b885518f6 0x26fc423808312ba 0x2d1c42c4cad8b1a 0x2f413c8249104a) (w 0x11ac3258899028a 0x1cd4656810312ca 0x214a2c6c4130b1a 0x6cc6434cad89ee))) (q (q (w 0x32b2663c0d904f6 0x2574663866318f6 0x5ac2c689bf0106 0x13442dd4cad828e) (w 0x9e405e81451046 0x214a663c1030492 0x81c1854cc989ea 0x2a7431c8ccf8c06)) (q (w 0x331c42b8823078e 0x1ccc22a82e9195a 0x20c2c6885b0e1e 0x26fe0b58147137e) (w 0x131c0e384910301 0x144c2a682ed05d6 0x14a42fa89990aa2 0x1f4411d82490fb2)))) (q (q (q (w 0x243c320896f0e86 0x11ac322886f0c86 0x2a545c2418188aa 0x192c44c818104f2) (w 0x1be422a841308d6 0x1c740c0c7db0fba 0x5ac0a383e1137e 0x2b4c5d243e18d4a)) (q (w 0x2d0c53b86f50de6 0x9fc209825d0dda 0x1bce1508aec8923 0x9fc12e87070922) (w 0x2a743e644918826 0x14a43ec8cc50782 0x18c443785510a4e 0x115423586410c8a))) (q (q (w 0x124438e86f9153e 0x2e12248c41304fe 0x9ac08189998476 0x35409389ff14ef) (w 0x1c443ee841304fe 0x2a5437987aa952b 0x124624888470e6a 0x2fea54acb810f51)) (q (w 0x17ec4308a950542 0x216c387873313e6 0x9fc07784910fb6 0x51c352816b07c2) (w 0x148c1e08b0a87c3 0x20bc2fd85271206 0xb5404b830911e2 0x25e2352c727059e))))) (q (q (q (q (w 0x286404d82e70446 0x291c5858309061a 0x1cc2cb862d0bf6 0x9ac2f388ef00e2) (w 0x1d5c41386a50476 0x1a9639380d50fce 0x258454ac2290429 0x23bc6558075032e)) (q (w 0xb541848c8f0bf6 0xa0c40b4961859e 0xc3450c82e70446 0x165c2fd8a470612) (w 0x9ac2f388ef00e6 0x3543f38757104e 0x258435242838e4e 0x20cc141823b0e4e))) (q (q (w 0x25a404142839062 0x32ac4cd830d032e 0x16f443085e50bf6 0x16fc1418103148e) (w 0x1f3c39388310f3a 0x257403a891c8507 0xb4c64782a10a6e 0x14541e388168d4b)) (q (w 0x227c48e496192de 0xb5416880750106 0x20c10c8bf6953f 0x15b4654830b09ce) (w 0x1a342fd87cf1052 0x91c11d8961153e 0x1a94124882f0a52 0x2a7e41886b50e4e)))) (q (q (q (w 0x1032569c2a1191d 0x15b4185838d03f6 0xe362fd8a190d1a 0x51c206cad3153d) (w 0x1d6429b8c8e953f 0xa0c54f811f023a 0xf8435a8833028e 0x29dc5234a9f82ea)) (q (w 0x27cc2fd886111de 0x1c9c3ce85bf01aa 0x29de41987cf0e06 0x139c1c685c10a99) (w 0x15bc2b682950432 0x19f434689f30616 0x20bc29489610bf6 0x2e141c6c23b0492))) (q (q (w 0xba43f38757104e 0x170641987cf0e06 0x205c2fa84d1105d 0x5142dd890f12ca) (w 0x40c4198279017a 0x1f9c3ab8827071a 0xe36419870305d2 0x14cc298804d0161)) (q (w 0xba44ba812b0252 0x25944f985fd0b6a 0x40c3f3875701c6 0x34c06787031066) (w 0x27cc2fd8861028a 0x1704081838d04fe 0x5ac381872714ee 0x1f3c4188833153e)))))))) (q (q (q (q (q (q (q (w 0x20a026c14707c2 0x864058c20717ca 0x157c20489d50253 0x158a095c95b0ac2) (w 0x2c610c84090162 0x180c467830b08d6 0x149c2b786970d2a 0x188a095c95b0256)) (q (w 0x26c1e8811b0b66 0xd3404c8a24871b 0x24442d986090236 0x243c2b684830c22) (w 0x2d14094830b0bfa 0x104418f80270ac6 0xe3458584070812 0x3541408a47009e))) (q (q (w 0x114422684450f36 0x152447789030256 0x20435943e192b6 0x1114058853388de) (w 0x17ec320830b0256 0x2c12058c95b07c2 0x218432085bb121e 0x16ce53a856c87c3)) (q (w 0xeac1918355168a 0x8642378b0b080a 0x170606a844d08a2 0x258618f8323080d) (w 0x13d40c784b10ebd 0x7ec4b08a87021e 0x158c293856d0906 0x170420484110ac2)))) (q (q (q (w 0x11143cd80d50502 0x7041f08451089a 0x23f42fd86410616 0x16ec2de8861121e) (w 0x9ba058c5490162 0x16c42c3817f02f6 0x13c01383cb0236 0x291c5858961080a)) (q (w 0x23bc481879b01aa 0x1904299830a821f 0x1452087c10f0bf6 0x16c408d83cb0132) (w 0x243c2b684830c16 0x13c094830b0bfa 0x1e6c06a8a4712c2 0x46e4ad890312de))) (q (q (w 0x46c2fd81290615 0x10442b085630a4e 0x1134222810f0812 0x2c44ad812b08a2) (w 0xb424c834c821f 0x143c488826f0c12 0xeac1aa85b3090a 0x11442378b0b080a)) (q (w 0x3544b08219089a 0x131c0bf85128237 0x7ec22b8a870b22 0x1584293856d0906) (w 0x258408d84090822 0x1e6c0e080d50502 0x114422684450616 0x179447e85fb0c82))))) (q (q (q (q (w 0x21841f0866d121e 0x2c408785bb0b7a 0x9404c8bf48163 0x9ac4b0804f02f6) (w 0x1e6c06a8a471956 0x23bc481812b088a 0x2c418485fb10c2 0x80c10a80828163)) (q (w 0x1aba087c219032e 0x1aca08dc17f0132 0xb54058420380ea 0xf2e09282b7059e) (w 0x20a263c4bd0a15 0xadc05845338406 0x51c0b581250163 0x16c65ad83a88adb))) (q (q (w 0x16ce18585fb1206 0xe322b6c56d0099 0x11ac2868431089a 0x10243c3804f0806) (w 0x233c2af8563148e 0x179c09485970c5a 0x3544ad830104d6 0xc0625e85628253)) (q (w 0x1b41cf83990a09 0x2f542b180f5027e 0x5ac101808303ca 0xe364ad80df05a2) (w 0x1b448183990b61 0x4fc320839300b6 0xc0420480f508d6 0x51c06f838d088a)))) (q (q (q (w 0xb44026895b02d6 0x5ac1e582d501aa 0xe362b68147009a 0x37c226c2410601) (w 0x51c1e5838d0adb 0xe36026895b02d6 0x11ac23783af08ad 0xc042c884090797)) (q (w 0x20643a9800b0376 0x256c15b88e30d66 0x2ccc60e83cc8b63 0x10e420483c70602) (w 0x40c2d8844508d6 0x2c417382e5023a 0x19042dd892b024a 0x16f447e896110c2))) (q (q (w 0x2c606a8103148e 0x86410282110105 0xe242b545b1832e 0x102c22b861108da) (w 0x102c29a84578822 0x20642c886790796 0x120c44545358d66 0x10442058b450ad6)) (q (w 0x2824235846d0702 0xc2c1738535088a 0x5ec0df82810b62 0x944137826b0a1a) (w 0x1524058823b0596 0x16ec487892b023a 0x218432085fb0bca 0x291c2de88fd12c2)))))) (q (q (q (q (q (w 0xc32058c0d50206 0xf2a111c2850446 0x1d4c111859108ae 0x2a1a29ac6b31032) (w 0x102c24185c18992 0x11b42b583810822 0x14d42228a0908d6 0x1826293853595ae)) (q (w 0x2c60b581470161 0x10e42b583c30b81 0xebc495890f1412 0x51446b85bb075a) (w 0xb9c1f04679888a 0x19e622281450cf2 0x2f407e80410ab5 0x9042b085270cf2))) (q (q (w 0x1e54353873d0f36 0x47409680b10f3e 0x51c1c68103023e 0x20a020c04d02d6) (w 0x2e8404140b189f2 0x20c5c88b7e871b 0x2d441808409141a 0x47c08e863f0d5f)) (q (w 0x13dc0414a25828e 0x28a4568838c94eb 0x1c8416886af0c7e 0x2ac446f8698871b) (w 0xe3416a8b51097a 0x1114390895b04a2 0x12f42af438d8e4a 0x2d441a185430d5f)))) (q (q (q (w 0x3f246fc13f00da 0x2a1e2048ab103b6 0x86410881d10d31 0x2a1c50689d50106) (w 0x237c16a82c516a2 0x3c05a80a5049a 0x256c3928445071a 0x8645eb438d8e42)) (q (w 0x283422288a713aa 0x237e18084090e4a 0xb4c16782d516a2 0x51c51282b7071a) (w 0x106020816b009a 0xe3606a8907148d 0x149c2ae8489167d 0x86410285350106))) (q (q (w 0x2584184830d05ca 0x23f42fd86411956 0x2184495890f0bca 0x35452385bb0b7a) (w 0x51c08185358ab6 0x17ec06a859a944b 0x166e16a83090ab6 0x16c06f834500d9)) (q (w 0x8ec2cd82d1027e 0xeb42428610950f 0x11b44ba84110816 0x1684222807b08d6) (w 0x8342c7858717ea 0xadc29a8099009e 0xc2430088cf02fe 0x240c6558961004a))))) (q (q (q (q (w 0x156c2fd80d511de 0xb3c16a859b0612 0x4940a38a25150e 0xab407b80f316a2) (w 0x5ac026804104fe 0x1ee2fb82ee8083 0x110424c86150699 0x11ac202837f075e)) (q (w 0x2662048b0d1406 0x912079c30101bd 0xf24140860f0bba 0x32ac13783af0882) (w 0x280c2358b0b06fe 0x10245868099086e 0x200415b800b0602 0x3406a8847108a))) (q (q (w 0x16f447e85e50036 0x40c52388610c82 0x95c03d40998f56 0xe3418683090442) (w 0x17ec111809904fe 0x291c473882510c2 0xadc081811f023a 0x1dbc4228125028e)) (q (w 0x1eac39a816b0d86 0x9bc2d8830a8133 0x16f443085e50bf6 0x1d4334878e8443) (w 0x3012111c84701be 0x1d43c781e717aa 0x4fc02d806d0732 0x211c06f830101ea)))) (q (q (q (w 0xb1439a816b0d86 0x1cd40b586c30446 0xd541d6860e81eb 0x10144db846f0786) (w 0x23f42fd86411616 0x88e06a85bd10c2 0x233c585843108d5 0x26dc2fd86011206)) (q (w 0x88c5238073145e 0xbbe20483008447 0xb3c16a87710446 0x20040a3882501ea) (w 0x5ac361876f108a 0x10404c87ab0e6a 0xab43b84099809a 0x10602680410132))) (q (q (w 0x25743aa889f0a65 0x20f45a286788133 0xf1c1ff8411075a 0x11ac23683210786) (w 0x19041728a090872 0x16ec43083e11256 0x37a07ac4450a92 0x2f4041827b0342)) (q (w 0x40c4ad814500ea 0xa9407a80988447 0xa9411182490206 0x102447a827a8133) (w 0x26400c85db01b2 0x266152895d028e 0x17e431085270cf1 0x3642b0801911c6))))))) (q (q (q (q (q (q (w 0x26413c80bd01e2 0xadc081811f025a 0xa944ae816b028e 0x3d629b800a8133) (w 0x9ec096c1d101bd 0x256c2b0855f01e2 0x16c09f437f854a 0x11142b7405b85a2)) (q (w 0x161e25e80de8a6b 0x9241bf878701e5 0x2d2a079c2a512b6 0x3642b181d10022) (w 0xb4c13c827701e2 0x25744ad809901e6 0x266020804d054a 0xdfc3c38bad0ac5))) (q (q (w 0x158a079c2a50492 0x3c45a8859b83a2 0x264079827904ee 0x2660268041054a) (w 0x6cc079c4f9109d 0x36444f827b0106 0xa944ae811f11ce 0x75c1088aac8b43)) (q (w 0x16c16280df03a2 0x2dc2b180f511ce 0x9241bf8c3f0f0e 0x1b0c152895d12b6) (w 0x1dc22d8c73502d6 0x9e413b80f10b36 0xa9404c85a10b62 0x282020c04d0082)))) (q (q (q (w 0x2662b080fd0a76 0x37a2cdc0a90241 0x16864ad80990086 0x192c1208899148d) (w 0x16842d8c40908d6 0x3844b28251028e 0x40c054859b000e 0x166e026804102ea)) (q (w 0x3f217ec2fd0599 0x256c00a80430b62 0x259409080a3013e 0x1a622d0c05f0206) (w 0x168417e45b1897a 0x5d402681470b36 0x18741d8459b8082 0xffc54e45a18b92))) (q (q (w 0x17ec4308631028a 0x1bd43cd825d13e6 0x6f4264865e8bbb 0x32ac4b086ef04c6) (w 0xb942088a090702 0x11ac382870105ce 0x19044f9830d0612 0x243c2f288fd0bf6)) (q (w 0x16ec2de88611256 0x177406a8a4711ae 0x24d438045f792ca 0x218449585fb13e6) (w 0x17742fb8a470b76 0x40c2a485dd92ca 0x166c13f82ad0ee2 0x166e020804d028e))))) (q (q (q (q (w 0x20c39788a70aad 0x1db439684f909ea 0x1bb415b8c4d05d2 0x166c30ac7350bef) (w 0x104026814702ea 0x120c2c884568b37 0x243c1f0856b05ce 0x10242b085270b76)) (q (w 0x1876430864108d6 0x2e1411d826f02f6 0xa042f288fd12c2 0x291c2ee85bd050a) (w 0x17764b280d50a92 0x20c310c1e50c9d 0x63c2c180510036 0x1bbc38286fb0b12))) (q (q (w 0x4ac0dd82e705ca 0x93460b895b01be 0x2e1438081150222 0x1e3e174812a8cf3) (w 0x17762ee89650cf2 0x19e627c876d0e11 0x15bc22b82850561 0x17a4467868d04d6)) (q (w 0x1454339867112de 0x158429389990563 0x1c041e386290812 0x1bec38286ef0e1a) (w 0x25942ee80d50f1e 0x134020859b028e 0x1a541ff8be688af 0x1584293856f11ca)))) (q (q (q (w 0x1e6c08581450482 0x1bd422a82e907c2 0x104026814708ae 0x27cc38380de87ff) (w 0x35413588ef0bf6 0xab45c2855b0476 0x1340a383ff04fe 0x1e321ffc59b0082)) (q (w 0x157c2b185270812 0x13e43b6872c88af 0x2d4446f86688bbb 0xba42ee8083056e) (w 0x10402681470dda 0xab45a8470587fe 0x1c161ff804d0e0a 0x1c143c6c4550dd9))) (q (q (w 0x11aa1ffc04107fe 0x2184320877105de 0x1c440a388250e2a 0xe32382c9650e6a) (w 0x2e1411d8735171e 0x1c440a3870504fe 0x1342cd83ff0f56 0x19bc3ba43ff8082)) (q (w 0x10e420486350ac2 0x1c342cdc3c71416 0xb3461787010476 0x2e1a382c2d505d2) (w 0x19e637d86ef0cf2 0xc2c2048c290bf9 0x20c33c8207131e 0x51406980cf0aae)))))) (q (q (q (q (q (w 0x12c02f870507c2 0x1f408189650242 0x5d42fb82a512ba 0x227c31045f7828e) (w 0xbbc19a462192ba 0x256c27c84f701be 0x92438686ef0df6 0x1c0415286210106)) (q (w 0xb5417482d1059e 0x316c078830085df 0xa944ad808301be 0x61c01f8c3c8c43) (w 0x158461f833b07fa 0x275233cc2a512ba 0x51c33c8409040e 0x31ec3b688488cf3))) (q (q (w 0x188427c84f70cf2 0x2e140a3896502ea 0x17dc0a3896505de 0x158c27c893285df) (w 0x303450580830812 0x40c4128121078e 0xa944ae824910b2 0x36402f88e68bef)) (q (w 0x18864ae8279059a 0xbf22fbc9650bed 0xbbc15286210592 0xbbc0a381750bee) (w 0xbf6085859a8593 0x166e11d8711104a 0xa940a3873512ca 0xb246138859170a)))) (q (q (q (w 0x13402083ff05de 0x248427c888c8083 0x14143eb87d503ae 0x139c26487390a12) (w 0xeac1d783c704c6 0x10e423583710702 0x243c320843b11ae 0x16ec43084451256)) (q (w 0x152408181450f9a 0x2dfa164c7c70fa2 0x2ab45ae83ff8452 0x29d43eb45f78d56) (w 0x1d145f58a2915a2 0x1aac16482d10bee 0x17de126879301aa 0x2d6403a86690eed))) (q (q (w 0x17de35585f7058a 0x29407e81db008d 0x94419f80b70012 0x10242b085630a86) (w 0x1f342fb87d90c52 0x1e4c38e80d50fba 0x17dc1568b588bef 0x188622287cc8bef)) (q (w 0xf2a2fbc7dd0bee 0x149c204856f118e 0x4442af85630b1e 0x1cc3bb87cd17aa) (w 0xf84523807500e2 0x1e4c3e387430fa2 0xb545ac8621055a 0x35416485f7059e))))) (q (q (q (q (w 0x1f7438e86ab0f26 0x5d4164c14702d6 0x6fc208888a8797 0xbb417583c30702) (w 0x2a7421d826f08d6 0x24ac2f2864107c2 0x16ec2de886104fe 0x42c38a88d7071a)) (q (w 0x8ec3e680d508aa 0x1f1c3a187d1028e 0x17020dfc7dd0df2 0x98e13184d103fa) (w 0xf1c1c084110fb2 0x2a7421d846b0786 0x2184495890f0c82 0x42c38a88d70b76))) (q (q (w 0x35422a87c70fa2 0x15240a381bf0f9a 0xb2438e87dd0df2 0x6fe020804d0f26) (w 0x88e0818a730445 0x1d142b782d500b5 0x2dc4b780f50d1a 0xdfc2938c3f0a2a)) (q (w 0x9243ec83c70446 0x1f743e981470476 0x2d6202dc2a512ba 0x9dc078856303a2) (w 0x16a07ac2a504f2 0x1f3407a87dd088a 0x6fc02681750e3a 0x1f3202dc0410d56)))) (q (q (q (w 0x8ec12487d905fa 0x115438e82a5028e 0x3d63ee816b0df2 0x51402f8c3707c1) (w 0x2f406c81030e8a 0x51c07a8279170a 0x115438e82a512ba 0x3d63ee816b0df2)) (q (w 0x13402081bf00b6 0x10e41e485188083 0xd445b5405b8b12 0x1e044b184f91056) (w 0x6fc507882e837f 0x65c02d8569042e 0x19b42f282e704de 0xa04110801b1256))) (q (q (w 0x205c2dd85bd050a 0xb2c0a2838d0eb2 0x209c081811f023a 0x1c9c06a87e70eae) (w 0x17941e7405b8476 0x88e3348c8e837f 0x323a142c96b03ca 0xa143ac896b07fe)) (q (w 0x1ce44154285849a 0x1b41cc84f5073e 0xb140f3813f105a 0x237412880b50446) (w 0x1ad414280750106 0x1ad40a3805b0e4e 0x6c428e405b8f3a 0x20b427a882b0962))))))))) (q (q (q (q (q (q (q (q (w 0xb3403a808303ce 0x47c08e812f0eb2 0x12c41148b62825f 0x79c41684f51056) (w 0x88e64780750106 0x16c393812f05a6 0x20cc3e7804d02ea 0x21c202dc0410d6a)) (q (w 0x9fc487882b14b2 0x1c541c685bb09f2 0x20cc4b28817129e 0xf1c417412f8e06) (w 0x16ec49584d1153a 0x4bc38a823b050b 0x20cc4b28817129e 0x1324416412f8e06))) (q (q (w 0x243c0f3843b0ae2 0x1c542dd82211256 0xba44b28817129e 0x20c06a88330e06) (w 0x20cc38182e9025e 0xa1438a4221828e 0x20cc4b28817129e 0x88411d82858e06)) (q (w 0x20cc38182e9028e 0x16c0b587270443 0x1043e7804d0f3a 0x149c438882a80b7) (w 0x20bc1e3851509f2 0xb26339823b0492 0x47c175c0d90eb1 0xbb64ae86a504f2)))) (q (q (q (w 0x6843c389cb0429 0x247408f8c2b06fe 0x1d4041889f0eb2 0x20a439382ed0492) (w 0x134152895d0082 0x10435a817500b6 0xba466782c885db 0x30343ac42c9902e)) (q (w 0x20cc1648083113e 0x15ba164c2a512ba 0x16ec293890f12ca 0x3c408181450ac2) (w 0xb2413c8b85017a 0xba439382a5028e 0x20cc3e7816b0e06 0x13402082ed0593))) (q (q (w 0xd9c023404180b6 0x1024589809903ae 0xeac32083a908d6 0xaac0a288d710c2) (w 0x13406a8bdc809b 0x197400380e104a2 0x2a41638121062a 0x13615581030596)) (q (w 0x1d4101810b0d39 0xb4416a83e1028a 0x8cc06f405b8556 0xaac4ad82c5062a) (w 0x37c06a844c8133 0xaac4ad809900b6 0x1b0a026c083009a 0x20c4b2804d00ea))))) (q (q (q (q (w 0x17340df85bc809b 0x40c0548121028a 0x3094168405b8476 0x26416289228133) (w 0x16e0a380d500b6 0xaac4ad816d0ada 0x51c0b68171009a 0x2665e58314809b)) (q (w 0x2620dfc9230105 0xaac026809982c2 0x104c4f08714809b 0x104c5db8bf885db) (w 0xbf6430864108d6 0xd9e38a80750d39 0x226457d823305f9 0x216c430864108d6))) (q (q (w 0x190423584130d82 0x2594101836710c2 0xd9c13f890685fb 0x277406a820305fa) (w 0x11aa17ec23b0106 0x233c5fd83998826 0x9fc153826b0bce 0x8ec0a380d500b6)) (q (w 0x156a02dc16d12ca 0x254c10a873d0346 0xf1c3d3824d166e 0x1bd43cd810b1416) (w 0xbf402d87a11216 0x5c40b6814712ca 0x104c360405b809a 0x8b41538b4c8347)))) (q (q (q (w 0x283438b43cf9246 0x5843998413079e 0x51c026805b0e6a 0x2400b8352809b) (w 0x48425884bb06e2 0xb34081805f1412 0xaac1f082d5059e 0x11b41d585bb1256)) (q (w 0x190423584091626 0x1024589893310c2 0x2184320846b09f2 0x2774041820306ce) (w 0x302c1f0405b92ca 0x2f5c59f43cf8556 0xb4c16781e70622 0x51c1e78a470206))) (q (q (w 0xf3e1558549154a 0x24dc28584bd167d 0x209408588d70756 0x51c06a83cf0e22) (w 0xaac2a48aa502da 0x2f542ad43cf83fe 0x25941e782411626 0x5b40b8804d00b6)) (q (w 0x12c43d1405b828e 0x113611985b0879f 0x75c07e836f008d 0x2ac400480a3013e) (w 0x6fc50681210812 0xb3c166831500be 0xaac02d873502c2 0x1340b8816d028e)))))) (q (q (q (q (q (w 0xf1c498885680b7 0x216c3878a9d0782 0x13e42098853109a 0x24ac320846b09ee) (w 0x80c1b385bb10c2 0x27e041896513ba 0x17d42b7853107a1 0x41c167862305aa)) (q (w 0x100c0398103020a 0x2264481890f148e 0x11ac32586410c86 0x1acc3a987e30826) (w 0x41606a88230e02 0x28241e3826310ad 0x1b040858a9d075a 0x104420588410e1e))) (q (q (w 0x2584236846b0826 0x24ac48788fd0c82 0x6fe2dd85bd10c2 0x1c3410a8bdb16c1) (w 0xb3c31481e70622 0x1c3c081841305a6 0x4140df8715148e 0x197a082c14701aa)) (q (w 0x71c0fe84c9070a 0x15342b5856f04b6 0xf0450489830aa2 0x282c318890f10de) (w 0x42c32086430c8a 0x1bd43d4879b08d6 0x4143cf873b1216 0x2092082c965028e)))) (q (q (q (w 0x216c38887ab05da 0x27c0a38965020a 0x2b9c5b14105828e 0x20c4538923045a) (w 0x11ac322886f141a 0x1ccc3c682cd0826 0x16c082873502c2 0x5b40a382b7009a)) (q (w 0x8cc263404d82e2 0x256c2c38b1280b7 0x4b42af4105853a 0x414078878704f6) (w 0x41614e895b0492 0x74400881950305 0x3c406c8b13025b 0x256c4ae827904ee))) (q (q (w 0x1040268105053a 0x8c0388760820b 0x2a7431c8899028a 0x208c308810b078e) (w 0x21043b5870f10ae 0xebc209840b0ffa 0x8e236846b075a 0x25640e3cb37167d)) (q (w 0x2d1a0fec0750106 0x1acc35f84130216 0x2a72131c6c10d3a 0x1c1c41f8631078e) (w 0x8c0fe86411036 0x8e124896504c6 0x8c42381fd0d85 0x42c0df81448047))))) (q (q (q (q (w 0x6fe209870f1046 0x60c5168c151839 0xaae13b8a5d079a 0xaac60c81fd04c5) (w 0x40c16782d50ade 0x190c44c890f028a 0x2f40df846b0c96 0x8c4b281bf84f2)) (q (w 0xe1608589e285db 0x1c4442d88250826 0x2f406c896505da 0x51c082802304f2) (w 0xa744ae817102da 0xa7404c8041009a 0x842026c041009a 0x323c4b582251896))) (q (q (w 0x16f42f2826f032e 0x35438188170e2a 0x1ad411d87270f3a 0x4161538c8e8133) (w 0x12e464740998132 0xf04498882a85db 0xb5465f8cb71322 0xf4606a8833050a)) (q (w 0xa141e382d5196d 0x20bc41980d5102e 0x264393879d07a2 0x1040b68171009a) (w 0x1040268105028e 0x26441481fc8133 0x5c402686b50e4e 0x17445fa40418082)))) (q (q (q (w 0x9bc4b0809b02f6 0x3545238b0b0252 0x192c2f488990482 0x102423586411206) (w 0x15bc2b58483009b 0x149c2358643121e 0x2f542b1855f0812 0x12a2038c07300e2)) (q (w 0x1c404140738972 0x8ec15b80df00ea 0xfe42a1407192b6 0x10fc03840998ac2) (w 0x6c0264071824a 0x7945ea80190ac6 0x6e09586b7056e 0x20c1018079145d))) (q (q (w 0x1874523804f0036 0x6ec17382e5031e 0x8ec12680df0256 0x1adc35086ad12b6) (w 0x2a64158401b8d4e 0x1acc31483c70812 0x49411d801b0d7e 0x35435b86a10d5a)) (q (w 0x6e038843f0d4e 0x20c0f283ff11cd 0x256c12680df00ea 0x18a42048098809b) (w 0x2094026843f10b2 0x6c3d586c301aa 0x4c416881470796 0x6e02081750266))))))) (q (q (q (q (q (q (w 0x104c5db822917f1 0x5d404188b7033e 0x13603a801b028e 0x1f6420986290f99) (w 0x13400240718fb6 0x5ac23140058036 0x1602080050037 0x13d43968b91173d)) (q (w 0x20c453872f09e6 0x12c45588a0c809b 0xadc02684f90e5a 0x4cc09882d10e6a) (w 0x2660a38175009b 0x51c04c816b0c29 0x266002871d0082 0x271410c89850105))) (q (q (w 0x21bc0b5830d0d3e 0x192c32286ed0c06 0x104c144846b04ba 0x1c7438c80990e66) (w 0x10fc0a380050e6a 0x4c416740058082 0x41623180998266 0x37a002c041000a)) (q (w 0x11b418680810d72 0x179c47788cf0bf6 0x156c11d80d504d6 0x10421f81470796) (w 0x6c00282ad04fe 0x6e02081050082 0x11ac040c0750345 0x179c10a88cf0106)))) (q (q (q (w 0x20a094c0d504d6 0x1a9c48589fb1712 0x10fc0a3816b0252 0x2d9c11d827f0082) (w 0x6c15781d903a6 0x6e0208463000a 0x20c322886f1309 0x1ccc20989c508d6)) (q (w 0x1a7c5a882ad03a6 0x1cd421f814702d6 0x6c38c84630e3a 0x160208005020a) (w 0xdfc00dc3f9187d 0x271a094c041000a 0x64331812b8826 0x176a0bdc89f15a2))) (q (q (w 0x5ac0028147138e 0x5ec0418081033f 0x104002813302d6 0x4ac42d4081828e) (w 0x140a380810d86 0x2df444a408182d6 0x2fec209892708d6 0x1040b5843f028e)) (q (w 0x20415080ef04fe 0x1412381290492 0x4a404082a116b2 0x3d2040c005048e) (w 0x3d60ba800505de 0x51c07a859b10b1 0x141528249087e 0x60207ac0410102))))) (q (q (q (q (w 0x5d40028147137e 0x2fea094c0f50102 0x3bc150812b8922 0x5d400281470252) (w 0x10408280f50102 0xa9402682ee8103 0x1438e8735028e 0x1bb2026c0810082)) (q (w 0x1544174827f033e 0x1914487886f0bea 0x25fc209846b0c86 0x924398804d0e66) (w 0x1cd4002843f028e 0x41402080810e3a 0x5b423140058082 0x160208005009b))) (q (q (w 0x4c416882230d69 0x14393813302d6 0x8843e740818082 0x20604080050e4e) (w 0xb4404181ad1239 0x4cc098807504f6 0x15840ba86b501e2 0x91c00d82a50592)) (q (w 0x1439380810f3a 0x5ac35a401b8082 0x140a38a770506 0x5ac098840c8103) (w 0x6c0408463028e 0x41402080051066 0x16020804d0082 0x142a00dc4450c51)))) (q (q (q (w 0x1061dd84bd046a 0x6d44a4404d81be 0x26d43674081801a 0x26f436940ef9316) (w 0x111443d40f59316 0x192c103886a820b 0x32c363412988d6 0x81c186413398fa)) (q (w 0x6061138c4282f7 0x67e0d08a4d0429 0x1f620d1c4b10715 0x31720fec7cd0036) (w 0x942110c1950022 0xbd408e813109f6 0x88e15683008263 0x1d435f428381be))) (q (q (w 0x14e44ec80de850b 0xb1c054891304a2 0x13bc03642af800a 0x3c05a81ef027e) (w 0x4fe27d857f04a2 0xa0e17a89130505 0x29407e42b18812 0x245c29f82510142)) (q (w 0xb2602182ad13b2 0x37a177c0750d55 0xac40ba82c98592 0xac62048cc1000a) (w 0x14e451d849d1525 0x1c9422384d50e62 0xd2c1208a130dda 0x2c341da83530752)))))) (q (q (q (q (q (w 0x109c07b80070026 0x244c0ba865d0852 0x2a409882af0242 0x51c08182cb058e) (w 0x2bd41284131800a 0x4fc554832d002e 0x7be27581ee827f 0xa0c2148427027d)) (q (w 0xbd40b5891305a2 0xa0e66082c8827f 0x11fc58684ef1995 0x28ec3f684b9065a) (w 0xabe4ad84270a72 0xa0c07b895b0099 0x4c4002813f02ea 0x111c4f0404d8562))) (q (q (w 0xbb451d41318e2a 0x20ac141840917fe 0x179447e826f0336 0x1c541c685bd04fe) (w 0x32f40ba8703129e 0x1c9c40b879d01aa 0x20c0a3823b009a 0x7bc2bf404d800a)) (q (w 0xbd404c82cd1236 0x540088120827f 0x3304141c04103df 0xb4c11182208563) (w 0x4fc0ba8cc10562 0x882158c005009a 0x256c14182d30082 0x4fc0ba82b101ee)))) (q (q (q (w 0x161a026c005009a 0x3de152856312b6 0x3192141c4f90ac9 0x31240e881cb16f2) (w 0x3dc078827b01be 0x14152895b0106 0xa0c2b140f7809a 0xac6278857e8507)) (q (w 0x2954078812d0ac5 0x257407b827904ee 0x13602682a512b6 0x3de55482b10691) (w 0x4b6041816b0b6d 0x201c27c83bd1019 0x1c8c40a86ff05d2 0x4b41af87cb100a))) (q (q (w 0x13602687230106 0x80c093816b0e01 0x104c14480d504d6 0x1c94411879b0f9a) (w 0xe8c511412d828e 0xa242758acb0563 0x1d436086bd0826 0xb1e27c84f710be)) (q (w 0x104c31484eb0a8d 0x1d436086bf0d7a 0xbd406a84f7058e 0xbbc041814713ba) (w 0x26b423542c98106 0x180443788cf0aa2 0xa244cd82ed8bfe 0x1c64399869f0826))))) (q (q (q (q (w 0x5ac17a82c90e3a 0x8ec0968005028e 0x1c3a164c083009a 0x17ec38a830d0512) (w 0x9bc2f388ef0b2e 0xd7e06a8207041a 0xf1c1b88acb10ad 0xd7a1bfc4390876)) (q (w 0x13ac565438b8476 0xdc43d187a50eca 0x13e427b820d078e 0x192c2f484390876) (w 0x42c23586410c62 0x242c3d486f5088e 0x4c21c5c23b0716 0x1be43c983bd8826))) (q (q (w 0xf8a1c5c38b0fb6 0x21bc18685530432 0x11ac32586450c06 0x1bb42098289088e) (w 0xe2c38e87190e66 0x51c09682c902ea 0x8ec002804d0106 0x13dc275881e825b)) (q (w 0xf2e27588528593 0x13ac35e43d189ee 0x103627b807507c7 0x10a617a8b570106) (w 0x118e27b84eb0fad 0x124627b84eb0e5d 0x5ac17a8b570852 0x12d406f44298106)))) (q (q (q (w 0x20741dd8505093b 0x134640d84f90592 0x20a26ac37b09c5 0x111c19a44d189a2) (w 0x1c2c3fa876309df 0x104c27584f390a2 0xeec56144fb8796 0x1456421884d17f2)) (q (w 0x30741bd8537030d 0x13cc27084e3065a 0x2d5c16285150826 0x92427c84f709f6) (w 0x20c0a384d1048e 0x9242148175000a 0x4b60268005025a 0xa24214c3bb1445))) (q (q (w 0x1f34164841309a3 0xdfa28cc8230f36 0x111c08585bb1256 0xf2c42688531702) (w 0xdfe3d487330e1e 0x1c2c14484470251 0x13ac28ec4130f4a 0x13443d1454789ee)) (q (w 0xe9c0048a5689a3 0x159623b8acb079a 0x1e543d384ef0de9 0x134414485650e76) (w 0x104c2a3851d1446 0xeec27c84f706fe 0x1594038437f8106 0x1f543eb80d5088e)))))))) (q (q (q (q (w 0x1c7437c879308c6 0x13e427b851906fe 0x43c18640718106 0xd2c5a444d18c06) (w 0x18bc34384050aa6 0x65c0cd881d09a2 0x104c14481271956 0x1e6c3e6870101aa)) (q (w 0x5d2093c7251046 0x1340a3813f00e2 0x14ca09fc12d000a 0x1382268c72502d6) (w 0x295424f875503d6 0x10a413f895d04ee 0x207440f83bb1182 0x127e27c84f70592))) (q (q (w 0x5d226ac1eb09a9 0x1f3420984d1093e 0x13404181471046 0x127e09f812d000a) (w 0xbd42bf840d0921 0x266041816b0132 0x1452206c3d10105 0x1036041840d09f2)) (q (w 0x51460e80bd15c9 0x192c1e088990a4a 0x111c085846b1416 0x13ec27584d18e16) (w 0x20c27c84f70922 0x1476379827889df 0x13ba1c2c4470709 0x134427944ef8826)))) (q (q (q (w 0x134604184f709f2 0x147406c80d70c9d 0x254441f45338e0e 0x2f41e083c70a3a) (w 0x111c08583851416 0x134626884d50a66 0x15fc293843f16c9 0x104c26845338af6)) (q (w 0xeec5cb82de89a3 0x13442a3c4f70e5e 0x20c0a3840d09de 0x4fc24f809902ea) (w 0x266002804d025a 0x4b665582050619 0x16f443085e50bf6 0x1ad40b587030e2a))) (w 0x51c3ce85bf00ea 0x13f8f9e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1135009921240342615),(5,15302197383),(8,15302197387),(10,15302197395),(12,657604719695413264),(13,309519770017737215563647942678),(17,2810231487194262748836394031047547273594798111),(20,12483739734),(30,12886425686),(32,16711491729),(34,7822338328240803946633),(38,9187343342651827298457),(40,14942159963120948469778),(41,76473524073036313497616441),(45,136903157883049),(49,9335147005214604083374),(56,344406965286532365296034862987665820278816),(57,1121523314097201318),(61,2515266397298923014271456770277404),(64,1040438728521531560),(65,1425454),(73,11677818966),(75,309521584070535900715876286496),(76,58035339207500623875154007),(79,343045835616014610675760420805399843962911),(80,116560246309013),(86,116010960470195),(88,1425511),(93,133056142303399),(97,9664380975),(102,117570471175457090184601610),(104,1121493073970118742),(110,12215058583),(111,15302287528),(119,1116992773347090489),(121,138553901154351),(122,1116998270905163831),(123,76472970760795992041685149),(125,65288783485255803557019783),(130,309521583664748077786442694688),(131,123615100178952994481725446),(135,401447),(141,282270278373146871828672757766),(147,5030513005692580464679752128913440),(148,29319845722916825139109920),(149,23021416341734271011321570575259351433405457424416),(150,6491138622289426377013143517003807),(151,41875732573482468949118597175949131807),(152,240187873930778806523334483997),(153,819738700904062999),(154,121508719665298),(155,56825417187140972093505674),(159,41209962542635132389993407781469020191),(176,106115557187614),(188,80273610948643),(189,1441187618644942880),(190,10994736874783114616842),(192,100617059377297),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(198,1393959929387813417891734286796725465397977120),(199,14905419600110310195234),(200,873791246241448070),(202,1597608),(204,15570837649),(206,14351810109017361276934),(207,100617059377302),(209,616567590478671137136885285038),(213,130307631890567),(218,819750800968704134),(219,1121524411998199942),(220,1035927981598785670),(223,103679242064305492200938907126990390958931492151916091903630901279),(227,125357279010984),(241,1621353597059530792),(244,1058470170803429515),(246,102266259726474),(247,125355601133723),(248,128655344099466),(252,212523165492200682788326650029407069528578917757329434),(254,4908818530841300756292857697140758),(257,79170877382687),(272,15302221992),(273,136903694557337),(288,14564114486),(289,11289920813158069854226),(290,11289920815357093109778),(295,1139544311153205436),(296,133053122240658),(297,133053390676114),(302,37782510927659966457446429),(303,114859759342597481028821024),(305,41210976598737292929888115818592722960),(308,11677786198),(321,1121515066819469342),(322,1089950282311655455),(325,214019743157674430025922052971258104918595119113035782),(327,11806208973589042167833),(341,41875712506501938774722934555836301446),(343,626472924476768431873543446681),(344,71334113280340985171607584),(349,73449401725068866288173190),(355,344406966320841147155326375165969582784543),(356,139104126451759),(363,36573843362462369485094960),(367,139103993200816),(368,15704178735),(373,6752197464743610499168),(374,794833976715825522382461141024),(375,864770297587687455),(382,2810231487194161326883344301137867051676991519),(384,136903694680233),(385,309521584107519482296655028257),(386,6494042136799083577430),(387,19647258443769736931434535),(393,160950341171361687691292172326),(410,156547503123621811077211596800598703620128),(411,14794739153262386675778),(416,16711983256),(422,1468229558448218118),(425,8486439133692984574086),(427,63169953139549035506647062),(431,41209232150561945405444437908773928991),(434,1094503917571219657),(435,5801155427461321985286155127750687),(437,136903225057464),(438,133606435250206),(441,8670987639222433071242),(442,1486246156249423882),(446,128656552321162),(447,2821381857965657002226597263267650052630781984),(450,29319808829410534100279318),(453,2821381859627273138975555333018452540388540447),(454,26296202859679909463449626),(455,11745411217),(457,13624279181),(458,76473265980763713637466300),(460,12987052816778924843040),(462,1058470170803527855),(476,1026937277300359313),(478,299610809315886946104511815709),(482,1139539913844588713),(485,1139547061072363626),(486,133605830836370),(487,1121524412534538294),(488,1139547061072363567),(489,16242082003),(490,14228807826),(491,16242073746),(492,20771337617174625256993328191460687903),(495,15705358422),(496,710652844971044110869247524896),(497,1139541007517171728),(502,14832787602),(505,14020088509751603503195),(509,126457260597382),(511,11745435783),(523,136904701657289),(527,53332555776029),(528,100065759379479),(529,13024194045784655093786),(532,71331973458028434863620128),(533,1585388571379564576),(535,12987070831177367224400),(539,12618090910408166268950),(548,76473745636652471689748633),(550,76171514141197725985079465),(555,616564264050621847800773845009),(561,1139541010738053167),(562,1121523315976634537),(564,29319845736440270149992480),(568,12654903332112488210463),(570,1621353595046060072),(572,127008761110663),(573,16242229475),(574,16242262243),(575,15705358563),(584,139104126099486),(590,128108608651443),(592,27506309415048039130251290),(593,8458542304514273450104985848602655),(599,13724936101522781667380),(601,626468995025182371654363488401),(603,1121523314298642585),(609,76171477288263967927828648),(611,136903157743785),(613,139103993299061),(614,69293514628534381390676508779802746962),(617,931027628072683564197621268505),(618,129758144192651),(622,511805285337479959051515661745160391819330),(628,1639370194860736556),(633,40213893342610292201050490906226647072),(637,344406966300789012231338767720013768613920),(640,16980582430),(641,8523418194081480040614),(650,1117022459691728998),(652,42041865879703656655219208411884675104),(654,1026921332301045910),(661,13872496542212319518776),(662,97022790840991222942105632),(663,4464634531228745654297),(665,626468993438280442822187745312),(666,14020088509750865256508),(667,100616656593031),(672,136355885498580),(673,138554908754132),(674,136355079839911),(675,139097952083998),(679,8929061902373466005673),(682,837770698042949747),(683,11745443985),(685,12215189558),(697,68725987057694),(704,127558852468871),(705,14351864145614343323654),(706,127008761045127),(707,136904835891379),(708,14315123789751604543522),(709,2312442300355490579888528234397714),(710,188591442671487147958897042823464713310313705302925344),(711,15089733908562725388294),(712,15089887040847405711394),(713,309521584070576447955929595929),(714,3481959),(715,3514655),(716,3547451),(718,6899789433930282745942),(719,71633467020665991259979826),(720,30226244908203468663570448),(723,3350805),(725,3449113),(726,3514649),(727,3547417),(729,4219241351934996799569719168598038),(730,3416349),(731,79170608947231),(732,869291496448458905),(735,1116998272918749241),(737,259998239548003133278107533346),(738,14647165183078376472610),(739,14794739135668052885538),(740,14499591248083033849922),(741,27808651550416138681237526),(743,14352026281799475060742),(744,264157379021342216462800895761574168494240968395186182),(745,1044962120431968425),(746,869287647553724561),(747,2711851),(748,3186995),(750,5050629505638932899962874677690398),(751,36272091640008663909163026),(752,1062978719843827886),(753,1139547611231772903),(754,3449143),(756,3547447),(757,3383611),(758,3416379),(759,136901614297174),(760,1094478076094660755),(762,14020088512500852293692),(764,80273610948675),(769,3547457),(770,11879456854),(771,2028466291749516060052333485178886),(772,2329656651395778749365406550006301441376052151490982445082),(773,14647165200672710262850),(774,1040428282691272873),(775,14942313105852063088706),(776,15052993570294320398402),(777,3318097),(780,32040223946946570214768650),(781,1121502422637977753),(786,1121523315976364201),(788,284755528881373903497283764246),(790,3514711),(792,3383643),(793,2842911),(795,3514715),(798,1026921882392527014),(799,80273610948638),(803,12618090910408166268998),(804,1035908187906162790),(806,1089951383434608754),(808,52174511276858908223245567086349860904),(809,53332085841953),(810,100617260703894),(813,3732416480631746550397719739105311),(815,269902968788123804504984715298),(817,1116972981198831736),(818,1053922586415644778),(819,3579060201952221806617),(820,11745444009),(821,67132504457823135167041255073621753888),(822,3416435),(823,3449203),(829,940939013525403965817992208413),(831,1139516820946133145),(832,138554371817676),(833,702614870398582801),(836,1099011912359174291),(837,86441553801713006451875865),(839,1040432130579177622),(840,11806208973589243494429),(841,6752197464743073595478),(844,76171514159230816259342512),(849,8633923006042299809963),(855,136905573728425),(869,684627416971264024),(870,27808651491857247890653210),(888,111612913737874),(894,1896081970556502072),(906,86441553801710807428620317),(923,102265319989334),(924,136905037242576),(928,837749804301860922),(930,864771402066083904),(932,1121523865061171369),(933,134156727894237),(934,133605831123122),(936,1376342),(938,80273610948698),(940,80273610948704),(941,1135035764528775372),(942,64080595611984007657504902),(948,34760233285634986286137366),(950,616563959642325039907743432736),(952,16912810108),(953,20771215915279992755492794126762762269),(961,127005405552785),(963,138554908754137),(964,9298280542513307263160),(1014,134156727894228),(1070,1026942225639678146),(1072,3383583),(1073,2629919),(1074,1445673074652561430),(1075,10551947470165694996502),(1076,86447346525242053827764246),(1078,102816283074587),(1079,3449209),(1080,136905574113464),(1081,36574286156377732283760672),(1082,837722313356206107),(1083,1094503917638443206),(1084,116009685147786),(1086,36574286124865180886564896),(1087,12986944725439260139551),(1088,2892063),(1089,3088695),(1090,309517654212968340240143417392),(1091,1589803657770450970),(1092,1099011912292032595),(1094,11678318638),(1095,126453501706287),(1096,129758144315587),(1097,15839617219),(1099,309521584070549424160954171448),(1100,3547423),(1101,129205167055014),(1102,1094477526070378553),(1103,828762948495417479),(1104,11806461178467179749408),(1105,86441553801713007995387935),(1106,708131022280062442320593084447),(1108,828762948696744083),(1109,6715317470896962609180),(1110,9664208929),(1111,8965991420966902775942),(1112,571996609764109550677930729494),(1113,138554170015919),(1114,9335115476166438781104),(1115,138551015899311),(1116,129757875806377),(1117,873796744135131270),(1118,37781330205425513064038426),(1119,1135043453593067613),(1120,139103993397456),(1121,1044962122311065775),(1122,139103993348298),(1124,1139513522008596634),(1125,80273610948694),(1126,68725987057750),(1127,3514721),(1128,2892097),(1129,1445708812874547232),(1130,106115221495968),(1131,29319845686869884500394006),(1132,8357145076113027251948350610014240),(1133,8966135548799832473746),(1136,2580767),(1137,707150362641645626),(1139,1134987379708313724),(1140,9298028310144627245212),(1141,1121530463540412625),(1142,1121523315976298665),(1143,3383607),(1144,36574286084320138514333728),(1145,2629943),(1147,2810167),(1148,1292563883072208918),(1149,16980418780),(1150,3449175),(1151,2810143),(1152,26599578080260235488083990),(1153,3383639),(1154,3088727),(1156,1116998272918667321),(1157,136351656386614),(1158,2892119),(1159,3416445),(1160,14315123807345938333762),(1161,16980418748),(1162,6457108103609828458526),(1163,1139547611231617208),(1164,133606032556210),(1165,103366643826827),(1167,1058448728581857446),(1169,106115490054319),(1170,9298276039463637147826),(1172,127005875372207),(1173,3416411),(1174,2842967),(1175,8633913996643820191879),(1177,1135044010932404326),(1178,12765664863547799822362),(1180,1139547611231748312),(1181,1135034661996986543),(1182,127006881996969),(1183,127005875364010),(1184,1134992872366907451),(1185,8486340029205837258813),(1186,8929061886975671803965),(1187,29319661219450040407744537),(1188,15503745190),(1189,783706608773414958),(1190,1053905541636317280),(1191,85768349671451),(1194,114361021833383),(1195,9150648036531136495784),(1196,106115154436265),(1197,16711983288),(1198,842274297670213779),(1199,14564270256),(1200,188022327369750),(1201,15704899680),(1202,16912711773),(1203,11806208971939372072977),(1204,11745411121),(1206,127005405601961),(1207,3383667),(1208,1135035761374396585),(1209,864792845160398992),(1210,37783211921949166198521888),(1211,2028448957264014187361744988487686),(1212,2028404384168011861222355525255174),(1213,1896143544348737592),(1214,13872496542762679066649),(1215,1135043453391888414),(1216,102816283836477),(1219,4464580488031405129753),(1220,1040432681274695830),(1222,9298028310144627318940),(1223,4612122915974116933661),(1225,125358554357954),(1226,11585073224686030372890),(1227,3121467),(1229,96718529974000387191210001),(1230,139103993348266),(1231,129205167063215),(1232,139102985822269),(1233,139104597401820),(1234,864757652734271518),(1235,1116999922856960055),(1236,79171280035871),(1237,9664462895),(1239,11585073225236054728730),(1240,106115490046121),(1241,129757875929289),(1244,1693481561116835896),(1245,1396207697464320022),(1248,96768768565387),(1249,1094503917571096746),(1250,3894532165484527174506436148592657),(1252,13872496542762007986201),(1253,1121515066820534441),(1254,9150454358654328242328),(1255,1094477526070509718),(1256,1094477526070542490),(1257,873794544776331398),(1258,29319845722916825407553568),(1259,1040432681274515591),(1260,136905573990569),(1261,819734300642893855),(1262,819750799357165599),(1263,1585381974309797920),(1266,10551929440923711389721),(1267,11585118260681431556122),(1268,1094498968359362743),(1269,27808651491856696322809878),(1270,693282995252667918627511648273),(1271,1099011915513651410),(1272,1292566082363932698),(1273,11806479192865420607517),(1274,139104932602040),(1275,136904701509808),(1276,29319698144468883111936022),(1278,13960085609),(1279,2454411749008239845541545320333334),(1280,931027631282565655659077173273),(1281,29319698112917294823981078),(1282,10551803340134145040406),(1283,4464548965583463874585),(1284,12765709902292852490266),(1285,29319845736440270149648410),(1286,37782510927672060481372190),(1287,13651113095329869389874),(1288,1099011914909311159),(1289,26599578080272879938953242),(1290,106115221422225),(1291,1544765462205054998),(1292,11806479223652350337056),(1293,1396214294534086678),(1294,16926990841650492131721238),(1295,117269494144196338226946082),(1296,11437373169657520209951),(1297,71334297747781722267123744),(1299,55917283791708376690819104),(1300,73450914385104509913620614),(1301,869297544769020057),(1302,8966176068551893532811),(1303,122407096840658888262115334),(1304,127008761110697),(1305,29319845722916825340444701),(1306,1121530462130856089),(1307,105557411618833),(1308,127001244287006),(1309,1139547611231748280),(1310,1950088878576943126),(1311,109413756493959),(1312,8486331036855090659496),(1313,1053968766440915078),(1314,1562802403186180128),(1315,10551929453568162258970),(1316,29319808829428677921341469),(1317,2515308503280075497729613917339700),(1318,824256049930616982),(1319,10588976081698453446681),(1320,136905574113496),(1321,122105197422654854925770786),(1322,101167352135815),(1325,11879702614),(1326,138555110088899),(1327,684600475714592801),(1328,164713282278481511039913544070692832624646),(1329,10551947485558790660121),(1330,941305103041044527),(1331,85765866643483),(1332,1058473471016304838),(1333,1139539913106530491),(1334,1950094376806318112),(1335,254561619508853917268165880032996651958288),(1336,299616249518986732073845473305),(1337,1292583676697788442),(1338,1425515),(1340,1292568831210225696),(1341,1139544860908806301),(1342,12618009843415447429145),(1343,1058449279075868826),(1344,13318999627365622546498),(1345,12617969311018800898073),(1346,849303339624973870246088081440),(1348,269902968788159846498022473789),(1349,13651113095330674655303),(1350,15772434637),(1351,7626953570371634206016490371997718),(1352,86748101947868244244430873),(1354,11745435814),(1355,10552235715936553009183),(1356,136903694680181),(1357,114857140314784724117061689),(1360,111829918476942290041921591),(1361,29319808829438021958082586),(1362,15369437304),(1363,133605831155925),(1364,9335079443521531822237),(1365,8412557564211637756043),(1366,11677196305),(1367,75264598447103409489559705),(1369,11806353092076122865689),(1370,11806461196059701379097),(1371,1589900968979234908),(1372,1090000317876617386),(1373,13959536745),(1374,1058460824954691759),(1375,1558361479949549659),(1376,106115489857681),(1378,1094503917571219669),(1379,15839338672),(1380,96718677547955175890878481),(1382,931043344219167655751412547668),(1383,136904701657254),(1384,846779546028187787),(1386,2515266406971510306941989988876316),(1388,106115221397649),(1389,1715924790516842528),(1390,37783211944482009621430304),(1391,21468381178664740097135174569581210960743912177694),(1392,29319845722916825407619104),(1393,1589806406616678432),(1396,1121523865128444088),(1397,11275534360),(1398,125356607864982),(1399,106390084339080283384422432),(1400,1058449279075721355),(1401,136905037054153),(1402,1139547611231699156),(1403,93696068076206599713513494),(1404,1094477526137757862),(1406,1121502422705299632),(1407,8560329705972183711912),(1408,139104597278925),(1409,8929061901822569136274),(1411,136905574211810),(1412,11745443889),(1413,12617969311018801094687),(1414,9187505488733100589209),(1415,1121502421899804825),(1416,12886081569),(1418,11806479192865622130720),(1419,11806479192865622065184),(1420,1089974476467519658),(1421,3579060207452397232153),(1422,842273746773524627),(1423,1139547610694746281),(1424,139103993200745),(1425,12987070831177165439005),(1426,1860098252708995154),(1427,15704850538),(1428,616563959642325039907743424544),(1429,1445708812606111776),(1430,10551785325185745502233),(1431,1094478076094898330),(1432,8929021365024385925136),(1434,76473745672681269380055234),(1436,12483625018),(1437,32039522930116279035576326),(1438,7158129430350789689478),(1439,125356138160296),(1440,139104865837273),(1441,770036487831918451533405421600),(1447,100617059385479),(1448,1376286),(1449,9335110972568355045570),(1450,127557308981417),(1451,1139547061408858300),(1452,12886278208),(1455,824256600088977543),(1456,1135043461848514738),(1457,138554170474672),(1458,36574286124867380446691360),(1460,1040422783455133831),(1461,1094503917571063974),(1462,1094503917638443174),(1463,1058448729185837225),(1464,101716638163113),(1465,12416573609),(1466,138548934877277),(1467,837755298839748666),(1468,139103993397424),(1469,9297978721614351261750),(1471,96768768680071),(1473,1121502421899878560),(1474,9298023807094353002650),(1477,127005405601927),(1478,96768768532615),(1481,100616521998366),(1482,15704317982),(1483,11879456798),(1484,1139516821147680944),(1485,1121502422369714342),(1486,73450656274812013314064562),(1487,136905037242544),(1488,15703859230),(1489,136903157817513),(1491,139104597401788),(1492,1139516821147680937),(1493,1044960472104190128),(1494,16712015902),(1495,1121523865061089449),(1496,1121530463204802729),(1497,34760011924705551143452694),(1498,1121523865061171383),(1500,41874373652053834883035719709359464480),(1501,136349643120727),(1502,73146875099735434166681735),(1503,869295345208991904),(1504,869295345141883040),(1505,16644243545),(1506,1089954680358510679),(1507,1089973376754573478),(1508,129204428857483),(1509,12953460766),(1510,136902151184414),(1511,129208119345182),(1512,792719306056089736),(1513,128104917229737),(1514,15637799081),(1515,1135044010999939241),(1516,127555698098265),(1519,100067236249654),(1520,14564303000),(1521,106114214731921),(1524,1026927379413794950),(1526,1053944579198673031),(1527,11812593703),(1528,869296445190422574),(1529,1876144),(1530,1825580289944514897476308764278790),(1532,136354744041592),(1533,16644374648),(1534,1540294300922478614),(1535,1540364119910842390),(1536,1134973634403524694),(1537,1135040155125456982),(1539,129205569806511),(1540,85772310077578),(1543,6567734527056520831059),(1544,846779546229465235),(1545,9298276039463032807607),(1548,1135043461781430389),(1549,1135043461780930677),(1550,1859752),(1551,8412589088309450457222),(1552,869298094524981417),(1553,103367400738063698075312153),(1557,1026923530787553434),(1558,1026926829926490257),(1559,1094478076094898346),(1560,1094477526137757831),(1561,1026921882392518791),(1562,100617126535303),(1564,103367622207080622914215958),(1565,1040434330542137483),(1567,9298262511619103187123),(1568,9298280544163245916344),(1569,100617126535337),(1570,1040432681274720431),(1571,15237528568874922598422),(1572,1040456870597681302),(1575,309521584070576447957808676896),(1576,76171514204269011489194167),(1577,76171514204247570408464553),(1578,1135044011537268920),(1579,9298280542513239957673),(1580,11437499272096421175318),(1581,824254950418882710),(1583,8412539554211376054410),(1584,1135043461848121512),(1585,126456320319546),(1586,15705358383),(1587,15705358510),(1588,1139516821147631786),(1589,15704850479),(1590,9187519004478308466856),(1591,1035908187906162735),(1592,1139544861982597307),(1593,16980582593),(1594,11812593832),(1595,12953444520),(1596,12953387054),(1597,76170997470230224758325387),(1598,100065758928919),(1599,15435743279),(1600,126454038126616),(1601,15435776047),(1602,133056342933551),(1603,136354877866031),(1604,702641815480746077),(1605,125355601133661),(1606,15704211503),(1607,1376352),(1608,66498447197151379519078544),(1609,85768014356507),(1610,6862891406993494630427),(1611,102264782405655),(1612,79167052046361),(1613,8412471982622967382032),(1614,15436415078),(1615,133056209158258),(1616,102264245534767),(1617,1026924081684218010),(1618,15570698385),(1619,13087752347),(1621,11437373169657520111647),(1623,129205167055017),(1624,1058448729051619463),(1625,11806208974138932191257),(1626,1026921882392379527),(1628,710595718614070529746301829142),(1629,15435825199),(1630,5940558740995055149087),(1632,16711983320),(1633,869298093920878737),(1634,1099011913835569335),(1636,136355146301543),(1638,15772262570),(1639,1950094376806244384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a206c4eb12c5 0x8d416f449f997a 0x5d44b18c8f0776 0x1404c8727093e) (w 0x27cc302852c8133 0x1ac40b586ff05d2 0x1f2c0a3890900ea 0x28420bac815088a)) (q (w 0x127e2938c0308ee 0x127c2b78ccf0d2d 0x13dc406880f093f 0x5ac37f82e909f2) (w 0x11140ba80750d62 0x204c3e58147102a 0xeec30282de82eb 0x30c268c4f7101e))) (q (q (w 0x201c402872302ea 0x136041804d0132 0x327a04cc6a30599 0x8842704175907e) (w 0x60c13b44ef983a 0x159600580110a5b 0xa944ad80d91969 0x15b64898ca28ad3)) (q (w 0xd141a3846111f5 0x150419d8190868b 0x9ec12480df1866 0x1114359446184f2) (w 0x15cc39a45418d86 0x20a42248c8e8ae7 0x7bc16944498fd2 0x113c308459b8442)))) (q (q (q (w 0x924492444f88a6 0x8d44aa827a88a7 0x37c28e45b18542 0x1aa41ec86c28b83) (w 0x80c10586ad0d6e 0x20c2e6c4f700ea 0x13404189a90bb7 0x1afc2f689948bef)) (q (w 0x219c08b85e30b76 0x35435486bb0d7a 0x13e44ee80750416 0x824161461589ee) (w 0x82606a823d04de 0xf404186150405 0x1342fb81470c2b 0x15cc16e85dc8bef))) (q (q (w 0x1c6c30ec5010e6a 0x20c0a385f70e4e 0x2ca440e45f7809a 0x20c27c87b5104a) (w 0x188e174876c8c43 0x193e3e286f70f7a 0x17ec16082010615 0x19762dd88610bda)) (q (w 0x1e543d5820b07b1 0x45c32e8a470f3e 0x13dc310864f1282 0x4ba33cc08309f2) (w 0x20cc3ce870305d2 0xf404189650cf2 0x19e62758738825f 0x1ef43df86a38776))))) (q (q (q (q (w 0x20741dd87388d4b 0x2512379c4f90592 0x250c104870b0bc6 0x19742f685e505b6) (w 0x13e445185bb0b7a 0x1e922f1c11709ee 0x178c382c7a30d46 0x13e427b86a50de6)) (q (w 0x4be01e812f0106 0x111c2ee85010e69 0x1c94376871b05b6 0x17dc0b5812f0e4e) (w 0x4be0268083028e 0x1aa43e284131389 0x216a2eec7910f86 0x197416e86c31336))) (q (q (w 0x219c08b88610bf6 0x28322f1c0d50406 0x17de39987350826 0x17742fb85e313b5) (w 0x1aa22eec9ab007a 0xb1c42b45e380ea 0xb1c144812c858f 0x16ec2f681170412)) (q (w 0x21842fd85bd0bca 0x288a096c2031146 0x233c23782c78756 0xa244cd86010922) (w 0x4b4399869f0826 0x4b44ed8718825b 0x1c9c09f88168d4b 0x51c2ee8ca10d4a)))) (q (q (q (w 0x13401e812f0106 0x1f0c1de86f6827f 0xd7c11d80708e23 0x45c451865d1282) (w 0x1c604181270e22 0x253c45182db1971 0x16fc3db8703102e 0x1c604180d500e2)) (q (w 0x1bd43cd82071491 0x1c43ce87911216 0x2b82038c03d0106 0x111c388c4130512) (w 0x1c6438d872505b6 0x1c437687330e4e 0x4fc0b58071807a 0x4be0268147025e))) (q (q (w 0x4bc3558a370105 0x1f5c55787d8827f 0x13dc10484090faa 0x16ec2f6813109f2) (w 0x42452385bd0bca 0x82638e87930f9a 0x1f6c20981310f99 0x1c743c986f90412)) (q (w 0x1f3c3d6813f02d6 0xf40418147025e 0x22444c9412f809a 0x4fe460853f0746) (w 0x1efc258887109d6 0x256c27c84f70f7a 0x13465080828413 0x193e27c864e8e2f)))))) (q (q (q (q (q (w 0x51c3da8b770412 0x20c38b816b054a 0x207238bc12f009a 0x4fa39ec4f90962) (w 0x1af41f188710962 0x1d409fc95b0d76 0x13e427b85db0ec3 0x4bc02682a50106)) (q (w 0x1dd6103865a8ecb 0x20c4b289410c42 0x250c351870a8c43 0x1884379877505b6) (w 0x1a8e04184f909ee 0x1340a3876502d6 0x1d9638b812f054a 0x1cb23bac1470c39))) (q (q (w 0x1d943ba47819472 0x32ea38bc0830e2e 0x196c10c8a6513ee 0xa940a3883305ba) (w 0x11242844765902e 0xb6c32d821914ca 0x1d944d4816b0e06 0xa940418147102e)) (q (w 0x13438b87b7025e 0x263a224c7170e4e 0x1aa40b586f7040e 0x2f1a38bc41300ea) (w 0x18c59c81a90542 0x1efc38b87c50ecb 0x20c27c84f70f7a 0x1dd60eb82388e2f)))) (q (q (q (w 0x13401e87170f85 0x19ea38bc449025e 0x1c3c2f58631121e 0x2104411885b031a) (w 0x104c2fd85fd0ffa 0x25045ba89d50616 0x17340b58207031b 0x6a45e3467b828e)) (q (w 0x18c3c7c4ef0f1b 0x1ae41f186bd0d76 0x20c27b84f900ea 0x288c1d5887e90bf) (w 0x1d436083e30826 0x9fc1868601119e 0x217e04184f710be 0x19ec0978147040e))) (q (q (w 0x20c01e84490e2e 0x12d4645486b809a 0x104c1dd88c11466 0x208c380881d103e) (w 0x21ee1a284f709f2 0x25142bf843f0669 0x1c2c031841309d6 0x250c37d86ef0e1e)) (q (w 0xb02377c2d505b6 0xc2c2fd85eb0416 0x21ec08b86ef10ff 0x81c04184f709f2) (w 0x19ec0a3886b02d6 0x20c01e84490e2e 0x82c45e467b809a 0x20a377c117040e))))) (q (q (q (q (w 0x75c64747179352 0x1c5c1dd85091182 0x1bbc4198963081a 0x51c33d87b7102e) (w 0x1532206c04d0106 0x1e3a242c4850902 0x15fc29382d5144e 0x1cc419a843f1346)) (q (w 0x1244396872f06da 0x1c4c39284f909ee 0x1ccc209872b0e3e 0x20c0a385f70a9b) (w 0x1124097804d007a 0x10362068727081a 0x295407881b70ac5 0x1126152827904ee))) (q (q (w 0x1f7233dc3a70955 0x12c411d88c10ee6 0x1f543eb84490776 0x5ac37c84f909ee) (w 0x1d0c3e8814705de 0x1f3c09780830f8e 0x4be026840d0f5a 0x18c10589e70fb9)) (q (w 0x1f543eb85990fb2 0x13e427b864b078e 0x1be4223846b1416 0x1f3408b82ef02d6) (w 0x104c3d68083028e 0x13401e812f0fb6 0x103438e840d0f9e 0x21c430486c2809b)))) (q (q (q (w 0xc2c13f825b027e 0x17942fd86411956 0x16f4430892b121e 0x1ab40ad8a470b76) (w 0x8ec4c0412f8d76 0x17942fd826f0616 0x68a177c5bd10c2 0x2d41288019001a)) (q (w 0x1ae457882cf026e 0x1b0c2a0876c826f 0x40c09b82d505ea 0x1ac435d86bd025e) (w 0x277403a8207041a 0x20c27b84f902b6 0x4de2588562825f 0x1b0c2b1840914dd))) (q (q (w 0x1ac435d813f0962 0xf3448d8188827f 0x19220d1c2491862 0x4fa206c84915e2) (w 0x4bc152895d00ea 0x20c02684f909ee 0x3543cd412f82b6 0xf8c2bf4449900a)) (q (w 0x4a421f854105ea 0x1a9c36084130512 0x13dc0ad80750d62 0xcd422986be8c13) (w 0x1a8435686b30a82 0x1b0420986bd0d76 0x25740d186be88a7 0x14cc21f827f066a))))))) (q (q (q (q (q (q (w 0x114c17a83e30afe 0x1ab435086c10826 0x182455686b10d66 0x56c04184f909ee) (w 0x2abc35f412f825e 0x10e435d86bd078e 0x102449584f909ee 0x42c22381310b76)) (q (w 0x1acc353869d06ce 0x4bc0ad8083155a 0x1a720d1c0830b6e 0x1ac41b3c6c1077a) (w 0x68c10189dd00ea 0x68e097815b0106 0x257427c84f7027d 0x2274186413f854a))) (q (q (w 0x111c0ad820704c6 0x2f430186b30d3a 0x104c23583850c96 0x1a74223813f0d82) (w 0x20c55686b10d66 0x4be09781a302b6 0x20740208c1d15fd 0x198209fc4f90e7a)) (q (w 0xe2427483b10c26 0xf8448782e70ad6 0xe2454441a38b76 0x46a1c4c56b0ade) (w 0xc2c1378bb305ca 0x180c2f4834d0702 0x163c34b86170c22 0xc8c2e543bd8712)))) (q (q (q (w 0x28f21f1c31f0642 0xe241de869702fe 0x12c441a438987c6 0x35452381110712) (w 0x24cc29381a3079e 0x102423685630ac2 0x56c235840b0822 0x23bc655855a8347)) (q (w 0x68c13f830d0bf6 0x56c23584090446 0x1e427b84f900fa 0x20c106820700ee) (w 0x5fc241828a8347 0x354137856b07c6 0x24cc1e7852705ce 0x9fc0ad85630ac2))) (q (q (w 0xf1c08d43bd84b6 0x354523826f0646 0x114e20482411616 0xc2c186825b077a) (w 0x22642f48903121e 0x192c32086430c06 0x1e427c815b0346 0x20c106820700ee)) (q (w 0x5fc1c086068347 0x40c13784390876 0x16f4177892b0bca 0x88416642ef8b76) (w 0x328c08e8251077b 0x94617a8913122e 0x32ac3d186790f49 0x9fc18685fb11de))))) (q (q (q (q (w 0x10241d5822304a2 0x13e40ad846b08da 0x20c106820709ee 0x328c54b83ce84a3) (w 0x244c27c82230ac6 0xc3413f825b08a6 0x22642f489030616 0x94432586410c06)) (q (w 0xadc0ad81a305ea 0x834103807700f2 0x1043b842518106 0xef606f83bc84b7) (w 0xc9c25243cf9226 0xf3a229c32d0877 0x111412d82f50082 0x4fe041813f04a2))) (q (q (w 0x13ba128c8f31955 0x1043a8425b89d6 0x13e430280d0879f 0x4fe09f83ce81a3) (w 0x20745ba86231049 0x20c27c86f30e02 0x235c20882ee879f 0x42c22387150262)) (q (w 0x3540ad8709106a 0x31b423b8b2689d3 0x182604184f70082 0x11f44608b750345) (w 0xeec0208c6d0962 0x8341e784e90c12 0xadc0ad84f9040e 0xf3e041807700f2)))) (q (q (q (w 0x13e427b87050345 0x1bd4223879b0106 0x4fc15b83cf0f36 0x4bc04180d1025e) (w 0x20945a18caa81a3 0x208c28c84130512 0x215a09fc15b0106 0x172c5d983c113de)) (q (w 0x244430b8381069a 0xe242c1858f0a4e 0x11b41778a470222 0x1dac42688530ba2) (w 0x104c208840b1082 0x11141f182b702b6 0x226414541a381aa 0x192c17388410ed6))) (q (q (w 0x11ac4ea82890502 0x11141f181a30252 0x1dc03c80d502b6 0x56c128830c8347) (w 0x13ac17a84b284a3 0x2a94426885310b6 0x94413f8289134e 0x81c106813f0346)) (q (w 0xa0604184f909ee 0x22640c78a2f0289 0xa54148864b05ce 0x1114094846b13aa) (w 0x8d4040418f82b6 0xbd427582df0966 0x144301866a8103 0x33c32582e505ce)))))) (q (q (q (q (q (w 0x11140c7846b13aa 0x1e941dd80810f56 0x13e427b82070f46 0x1cec3cf87a102b6) (w 0x20c03c879b0f2a 0x4bc140890b0f52 0xe04488405181a2 0x50c066841d1412)) (q (w 0x11b4136846b06b2 0x11144778631119e 0xc3440a85fb0c02 0x56c103820d09a2) (w 0x1dc3a788090fbe 0x1e644098909100a 0x4bc04180510103 0xdfc42d405181a2))) (q (q (w 0x9440d1823b0512 0x13dc103820d06be 0x49c0ad808309f2 0xdfa066c15b0106) (w 0x3343d48bb90716 0x2040ad8083024e 0x4bc04180d100a2 0x60c0db843a80a3)) (q (w 0x15a413b8a410312 0x257408f804101be 0x192040c2a512b6 0x19603381eb06f6) (w 0x104066c2211855 0x206152895b0102 0x92461881890799 0x68e06f859a81a3)))) (q (q (q (w 0x204152895b0082 0x2a040c12f00a2 0x34424381890542 0x92408f811d079a) (w 0x14dc4ae82aa836f 0x6dc5b08c1d0542 0x275c40e42818492 0x104c19a428b91c6)) (q (w 0x212c3af87f10557 0x5e415542ef909a 0x5e6331864d0bf2 0x239a155c2ef13ae) (w 0xaac222884f13ae 0x238a1afc28b069b 0x2da21bfc81b0016 0xe2601f80d90366))) (q (q (w 0x239a0bcc2ef02f2 0x5e4222884f0712 0xd7c150837f02f3 0x13e415b811f023a) (w 0x1943aa42ef89ee 0x257440f881d13ae 0xd7e06f8a4080cb 0x122c26a437f906e)) (q (w 0x10c1c5c011164e 0xd3403383bb010a 0x332032c95d00ca 0xe2c0bc40cd9036) (w 0x19603282a1019a 0xb4c1e9834718bd 0x91c05a80d7015e 0x13e41778065001e))))) (q (q (q (q (w 0x1672032c28109ee 0x12d43a840af823e 0x5e63028ca5019b 0x19627c8065101a) (w 0x118427580d90cc9 0xaac21f857d0afe 0xbd448982b70516 0xef2140c11d023e)) (q (w 0x13e40db82810542 0x6de17a891309ee 0x1034275847d1461 0x924123853716ae) (w 0x13440db82cf0ada 0x13e427b806505ea 0x18f2032c15b0106 0xea404280bb0086))) (q (q (w 0x1841dd89c309ca 0x2134429805f00b2 0x25742c681211086 0x2c9c60e84e48177) (w 0x2ec150805f00c2 0x56c04184f909ee 0x35c09541b7809a 0x2ec15081b70242)) (q (w 0x13dc27c815b009a 0xba424f40bb8106 0x1bfc40a880d101e 0x56c5ba80bb1026) (w 0x4bc028808100ca 0x20c27b84f9009a 0x10c1dd80848177 0x166090805903de)))) (q (q (q (w 0x16412380d70a39 0x20403280bb068a 0x166026812f00a2 0x13dc63283890cc9) (w 0x198c2c688ca8177 0xe241bf41b792ba 0x1940ad81b70a6e 0x13e4026812f0102)) (q (w 0x214a0dbc0510106 0x6dc63d880f0b1a 0x144040806502b6 0x13dc02c804d025e) (w 0x4ac3a841b78106 0x6dc1508b8504e6 0x144040806502b6 0x4ae02c804d025e))) (q (q (w 0x3fc07c83f70141 0xfc06c8a550143 0x3224155875481ff 0x882068c95d01a2) (w 0x28b4169847f0352 0x6de1248af9079a 0x214c40f841309e5 0x135427d82c883df)) (q (w 0x134406881b703de 0x25741a284f909ee 0x1940ad808301fe 0x34415081a281a3) (w 0x19402c812b068a 0x144097804d0102 0x2c00a8c9a80a3 0x9ec01880a080b3)))))))) (q (q (q (q (q (q (q (w 0x48a018c0d914aa 0x48a032c0070012 0x206a040c0150022 0x56c3dd88470dde) (w 0x4463686488143 0x3460058015183a 0x20c27c80a10082 0x239a050c0510bb6)) (q (w 0x56c3aa87410dde 0x121c636883681ff 0x185402080d10257 0x14404184f902b6) (w 0x12ec2b140a18142 0x4f2097cb0d0692 0x2c34080413d85f2 0x5409c804300d6))) (q (q (w 0x11c08041b7816a 0x2c34097833f016e 0x2c34180804792b6 0x2f1a080c2a512b6) (w 0x72c31282770a36 0x7be43889f70472 0xd4a140c0a91151 0x40419e83b303de)) (q (w 0xa043788065194e 0x10404041ef854a 0x256c028804d03de 0x3ea0f7c0a1054a) (w 0x2c340978047016e 0x3fa023c2a512b6 0x3ee0068013002e 0x11e0808537008d)))) (q (q (q (w 0x3fe28487750a09 0x3fc1cd839f0279 0x20c07d80470766 0x12dc260835e808f) (w 0x4ea07fc2a512b6 0x3fc1a480b707f2 0x2c3417c85630ac2 0xd7a05bc2a512b6)) (q (w 0x4f41cd80410e72 0x11c05b83b500d6 0x20c02681ef01f6 0x284152895b00a2) (w 0x5c03a8018808f 0x2cd200cc00d0026 0x2c342b1856101fe 0x2f1a05bc2a512b6))) (q (q (w 0x3ee2b1891703a2 0x9e41a980bd06ad 0xabc5e382530352 0x256c04080fb0812) (w 0x17c37880650206 0x20615282810246 0x2f1c008800b0305 0x3ee4ad891701f6)) (q (w 0x28ea07fc0df0ac9 0x9e413d825303a2 0x644034813901d6 0x256c07d80ff0a6e) (w 0x3e2034c45d054a 0x35c00a827b039e 0xcf40408069016a 0x256c0ad8019016e))))) (q (q (q (q (w 0xdcc05d4019854a 0xcb400980170652 0x2040db80688177 0x256c05b833d08ba) (w 0x20c00c80bb054a 0x144026804702b6 0x61c29640198142 0x2dd40ad864e808f)) (q (w 0xa940ad80830c42 0x13e427b876080d3 0x822040c2a50106 0x2040ad80830d46) (w 0x640508069054a 0xa24094401980a2 0x1ed43e184450826 0x1a60ad87910f8a))) (q (q (w 0xa24040c6ef10b5 0x56c0418251027e 0x1eac1ec879a8143 0x82c050879f0f2a) (w 0x81c04184f7041a 0x20c2ee808300d2 0x10a2034c03d02b6 0xa2427b87bf09d6)) (q (w 0x32843c887c30826 0x12cc42640a182b6 0xa244d38aa507a2 0xb540bd84f904fe) (w 0x228c430865d0bf6 0x156a05bc11702b6 0x1e941dd88c1096a 0x13dc28c80b70f46)))) (q (q (q (w 0xf405086a509f2 0x1a60ad808300d2 0x49c4ee807506cd 0xf40ad808300e2) (w 0xb9c530406980d2 0x275450c830d019e 0x1dc1038603031e 0x104c235864b00f2)) (q (w 0x1f143da87c3088a 0x56c39f87af0f72 0x56c040882280e3 0x2d406b8c0e80ef) (w 0x1d5420181030476 0x17ac48188bd057a 0x16cc2fd820b06f6 0x207c16e8b170712))) (q (q (w 0x13e40ad8825103a 0x110c1d8407989ee 0x1014235861f06aa 0x23f432082d90b8a) (w 0x218432e8291052a 0x1dbc42289ff0b7a 0x45c37788671406 0x104c03e815b00f2)) (q (w 0x82c0a188bc80f3 0x1dc2040c15b104a 0x2f42d880810dde 0xeec0ad818d00f2) (w 0x1c42e6820700ee 0x1d943df40718106 0x145442f40778f7a 0x20c27c83d102b6)))))) (q (q (q (q (q (w 0x2060ad885e80f3 0x28616f823504b5 0x13dc40d881f0776 0x2de176830c816b) (w 0x168205dc15b10fd 0x11ac1ed83550886 0x12144b08403080a 0x218443788fd0c82)) (q (w 0x104c4338a030b7a 0x23ec06f40eb822e 0x233c235843f01f3 0x8ec10582c30be6) (w 0x3ac05e82790b62 0xb5405b827f0776 0x1f405a81170176 0x104c041815b0102))) (q (q (w 0x13dc038807700f2 0x64034808309f2 0x20c1038051007a 0x12c462088708033) (w 0x1a611a878280a3 0x20c27c882b191e 0x47c08e875880e3 0x9e406b83cc80ef)) (q (w 0x20c03889a880f3 0x1c639280198032 0x2834204822301a1 0x13e439a872b1622) (w 0x329203ec0190106 0x12c403e8081972e 0x6404184f90e5a 0x19f459283a880fb)))) (q (q (q (w 0x14a444b85510696 0xeec1b68731078e 0x13e427b872d0e5e 0x17dc14488ad0826) (w 0x1cd42b9807d0e66 0x6404187230e32 0x13e4396407180e2 0x1244259872c816b)) (q (w 0x1bb405dc72109f2 0x2dc068c163115a 0x140439984130512 0x6404189130e46) (w 0x15f426c874a816f 0x2dc38c40eb8af6 0x18fa05bc0710032 0x263c376856915e2))) (q (q (w 0xa944ae82830812 0x170207dcba10e6a 0x1a41c4863f01ae 0x283445684f90e5a) (w 0x1ccc20987350e56 0x1bb45d08af10e46 0x1cd43998413131e 0x18fa07dc0fb0e46)) (q (w 0x1474080c0d901ae 0x48e617824903d6 0x1404091849116ad 0x3ec091c9131742) (w 0x2dc38d80190106 0x1045a840b78032 0x6403e872281f7 0x139c4bf830280fb))))) (q (q (q (q (w 0xdb428484ad0e62 0x1cb42fb83bb194a 0x87c34f821909f2 0x1f4093c7330e6a) (w 0x640418ba10e46 0x13ac1df839480fb 0x1a7c5d0807d05be 0x87c10c87210e56)) (q (w 0x1f600c8083016e 0x49a094c445109d 0x87c34f872301f6 0x6404180b71742) (w 0x2dc091871a816f 0x1f600c808300fa 0x275205bc8ab0e1d 0x58c22387330826))) (q (q (w 0x1c9439186ed0a02 0x3ee17a82d50032 0x3ec10f85470d3d 0x6438d80190106) (w 0x9da038c07100fa 0x157c21381cb187e 0x256c25e82230d32 0x1c43908b51054a)) (q (w 0x1a439640718032 0x1cd450684f9115a 0x2d4439187330826 0x1c600c808300e2) (w 0x58c4ea84470e49 0xeec04540fb8dda 0x86410f869f0086 0x1404399841301f6)))) (q (q (q (w 0xbd416a872316a2 0x13400c808300e2 0x13600c871b00fa 0x187425880811159) (w 0x2aea038c4f90e5a 0x22b416b88850776 0x1cbc2fb8445024e 0x1cd416e84f70e4a)) (q (w 0x1ccc14487330826 0x1c6415b803d00e2 0x2ec588812c80fb 0xadc01e87190e56) (w 0x233c215857c8103 0xc2447886010a4e 0x204376816305b6 0x140439982890826))) (q (q (w 0x64041871900fa 0x1f602682b7007a 0x20a040c4ed0e71 0x1c6026801900e2) (w 0xac04a81191675 0x10dc21c8435085e 0x240c31888cf0c8e 0x17d41e3868d0d2a)) (q (w 0x1cbc222836d0e62 0x13e427b87250e5a 0x1ccc16e84130e26 0x6404180710e6a) (w 0xae02682b7007a 0x1cac28080d10a99 0xadc01e80190106 0x1c6015807d009a))))))) (q (q (q (q (q (q (w 0xa2411e83070625 0x15342a388ac80fb 0xdb4398807d0e32 0x1404396872f0e66) (w 0xb5415b84f909ee 0x2561dd850880fb 0xf400c807d0105 0xac038804d056e)) (q (w 0x147c05685208057 0x4c1948372809b 0xac3934071865a 0x13e43bb40198032) (w 0x2d62015c0190faa 0x1c7403a86ab00d2 0x6601580190eee 0x202015c14f0df1))) (q (q (w 0x158c2138b0d1326 0xb4a03ec2a50962 0x122411040818442 0xc5c1538aff1632) (w 0x214a056c2f102da 0x129a05dc85518e6 0x56434e40d18396 0x37c04c40fb829e)) (q (w 0x37c1e641198466 0x49e06f8c608247 0x3fe0ca801501fd 0x1a3c25a80ed03b9) (w 0x5c450a40ed8352 0x3ec341869e825b 0x4be0a78a0481f7 0xc645f982f10345)))) (q (q (q (w 0x4ee0b882370baa 0x4f6178816d0631 0x60a09fc14b0e05 0x9e413b8a5501ae) (w 0x52e63580828287 0x1c2a0c6cbf317f1 0x207c39787a50262 0x5b40c6841309ee)) (q (w 0x6366398319028e 0x13940da867b0c91 0x884008800b002a 0x13e460e85e10916) (w 0x4c20a5c14b0106 0x4b44d44131829e 0x20c08c818c831f 0x52c00c82f31226))) (q (q (w 0x46604184f7101e 0x636179891304b5 0x13dc0c681191059 0x4660a580190106) (w 0x30a0c6c4130261 0x27a0dac171000a 0x6404185f705fa 0x2b204fc0fb0232)) (q (w 0x186c35c86bb024e 0x4f45e58075183a 0x4ac0d140ad8106 0x46404184f9015a) (w 0x49e00c814b0276 0x2b4093809f0185 0x64041813b09f2 0x27e64781190296))))) (q (q (q (q (w 0x2b639284470dd9 0x3c09a80e101f9 0x14f40f689a3000e 0xe8c4c9847b09c6) (w 0x2de416f85e103b6 0x1c42758b41078a 0x1d8428040fd8326 0x13dc27c8be3054e)) (q (w 0x6343d241198106 0x2ec397870b103e 0x2e6407e83148177 0x159c05d82a70466) (w 0x20c27b82a70cfe 0x2ee00c809f0232 0xa9c05d8ba90051 0x20c4d58019013e))) (q (q (w 0x2ee00c809f17c6 0xbec00285b702c1 0x8cc18d831502da 0x27c0418be3054e) (w 0xbea04fc0bb0032 0xc6c18a816d000a 0x19fc1a280fe8177 0x3f600c809f053a)) (q (w 0x3b408cc4f9111d 0xa7411980830636 0x6407e8be3013e 0x3f62fb872281db) (w 0x307424585e118d5 0x49e14e8a2b01fe 0x1aec35e807100f9 0x4b427c84f700ea)))) (q (q (q (w 0x256c0d1829d12b6 0x1e2038c127053a 0x1af43b984770476 0x1a8413186a90d76) (w 0x1a7436186ad0d6e 0x16dc27b84f900ea 0xc40df407981f6 0x68c0028023108e)) (q (w 0x257409680fb12ca 0x1c403c85b7053a 0x25945a8829d025a 0x3b400c809f024e) (w 0xa740b688d4800b 0xb5407883168063 0x72c22b8bb504f6 0x3f437680bb03ae))) (q (q (w 0xa7439187350d3e 0x23a2038cbe301f6 0x9ec3c380f115f2 0x75c0e58bb50abe) (w 0x6d417d407d853a 0xa7403e8afd0636 0x9dc011807880fb 0x259414e80bb0396)) (q (w 0x1f40388be301f6 0x2f8c01880710b6e 0x3b400c809f000a 0x1c9c14e818e800b) (w 0x640418005013e 0x56c0aa86d2800b 0x56c0b386c68033 0x1c8c5e18ade8047)))))) (q (q (q (q (q (w 0x1404392872d0e5e 0x13e4389871f015a 0x74c5e3403189ee 0x2d6403181a9078a) (w 0x26ca031c57f05ea 0x1f5c0318aa9076e 0x13e427b84630faa 0x31c20a83850df2)) (q (w 0x1f2c3e987c90032 0x143e6871d0da6 0x3074091406383fe 0x2c3aa4071802a) (w 0x2baa03cc0150022 0x28ec5e3407d82aa 0x9e204fc1a90972 0x30b4167891b1812))) (q (q (w 0x2b618a831702e6 0x2ee0aa814f0d89 0x2ec363815f0dd9 0x1c2c27588b88177) (w 0x22e440e40ed8e12 0x2032078c4f90592 0x2f462486e3018e 0x3fc07680f1070a)) (q (w 0x13dc27c81ff000a 0x267459340ed868a 0x3b414d8c1d0442 0x5ca076c34509ee) (w 0x3c618b8315046e 0x140188bc301d9 0xa7c4fa403183fe 0x1405d803101db)))) (q (q (q (w 0x244c07f403183fe 0x48e17b83150466 0x2fec59384eb0a65 0xa6c0028bc305ee) (w 0x13dc0ff812304fe 0x2f2a076c0ed0062 0xc5c18c829b00fa 0xbdc0768123828e)) (q (w 0x7fc00280630062 0x18e40d80788063 0x283a03cc22118d1 0x16dc07e40ed8a4e) (w 0x45c4f28aea824f 0x4b622287708257 0x4d6430864108d6 0x4ae09a812b1671))) (q (q (w 0x7fc002875101fa 0x1bac212885a826b 0x145e181348277 0x4d6031829f03fe) (w 0x4d409ec07d16a1 0x1a6a09ac1ff000a 0x178c08b807513ca 0x27b432b84748297)) (q (w 0x31c2e48c3909ba 0x2004422885b075e 0x110422285410dd6 0x1904237846b070e) (w 0x218443785ab11fa 0x49c07e814b0b7a 0x49a0c6c1ff000a 0x7fc002818d1776))))) (q (q (q (q (w 0x1b1c20a8a0c824f 0x52e061814b0e6a 0x49c0c6c95b01fd 0x68e1018724831f) (w 0xc5c0a3816f031e 0x1409a80f1026a 0x2f0a078c9b103fe 0x1dc4222846b031a)) (q (w 0x1bac20a8814826b 0x1409a8062831f 0x4b4031413583fe 0x4d414f8bc308d6) (w 0x80a096c1ff000a 0x1c9440d80ad02de 0x4d618b81ff000a 0x3fc5e580750d71))) (q (q (w 0x1c1c531880a836b 0x5bc056872b0dc2 0xc5c18a8135036a 0x2b644c81ff000a) (w 0x1d446098c1b1391 0x9fc5758c1d17f6 0x191443780ad053e 0x7fc002812d0c96)) (q (w 0x1409189b101e2 0x4ac3a840ad83fe 0x3c607e80631786 0x48e0ff8005031a) (w 0x11542128c4f107d 0x12343838aa51422 0x3fc3b88aeb183a 0x7fc002812305e2)))) (q (q (q (w 0x3c2091c0ad05aa 0x164a078c1ff000a 0x2fec609817512ca 0xbc43b88aeb183a) (w 0x48c13f829f01e2 0x2b416a81ff000a 0x3c60ff8005027a 0x48e118816f1705)) (q (w 0x16e23783ab00b5 0x4ae118816f0635 0x16c0c7844507c1 0x68c0a588610c82) (w 0x80a02dc1ff000a 0x4ac02d80fd024e 0xa6c05682d505e2 0x2be4628405b81e2))) (q (q (w 0x2b614d81cb03ae 0x29406d800717a1 0x7440ed827b04ee 0x8cc18d81730332) (w 0x7fc002805b0536 0x594363405b81e2 0x55434d40fd82b2 0x4ac07ec0fd0d3e)) (q (w 0x3c414d805b0176 0x235202dc1ff000a 0x16c5ac40f18536 0x11dc51841278062) (w 0x13dc27c87d70faa 0x1f7420a80c703fa 0x1c7400c81270da6 0x7fc002803100b6))))))))) (q (q (q (q (q (q (q (q (w 0xc6018805b0f96 0x2b0202dcaa501bd 0x1304216412782de 0x4b651d8917154e) (w 0x178209ac2ff0061 0x23fc433413d89d6 0x1e3423d414b886e 0x5be0b7873682cb)) (q (w 0x68e3e281171049 0x1d435981170d51 0x1dcc38741b5828a 0x1ff43b5884110b6) (w 0xa6c62941b78f86 0x73e0f584e4837f 0x440ca800b183d 0x29040e5831483b7))) (q (q (w 0x12d45b141ed84ee 0x1ae402c41ef8466 0x53c0db405982b2 0x219c38041fd8e1e) (w 0xdec0234209940a 0x99c09940478652 0x5be0b7803c8267 0x6fa052c0a51821)) (q (w 0x2fcc4ab41bf98e6 0x87e241865e8417 0x113204fc2a3013d 0x2fcc34c423598e6) (w 0x96e24284dc84a3 0x972131c14f0709 0x64c11a425d82c6 0x1fe432387de846b)))) (q (q (q (w 0x37c03c4281863e 0xa0e0868aa280f3 0x1332145c231177d 0x2812155c92b0cda) (w 0x1d439642af818e 0xb26195851e857b 0x1c9435981510db5 0x540c18b9a82a3)) (q (w 0x65402d800b0022 0xa7c4ad8549015a 0x2b64b087de80b7 0x1eda16bc1a1123d) (w 0x1cba176c7b30826 0x13d442542ef9726 0x130c10542fd90a2 0x1ad409f87268603))) (q (q (w 0x3c463c413f81f6 0x20cc209881481e3 0xc1e63187be8607 0xc4e38484f50e15) (w 0xc5e40e84f5103d 0x20c20a4c1490e05 0x42415f41b7836e 0xd3609a8726868f)) (q (w 0x1f0a1a9c4f91939 0x89418d435785da 0xd9e24986fc86bf 0x8c38e436d8b7a) (w 0x111450343738032 0x111456d853486ff 0xe262238628870b 0xb4416782470309))))) (q (q (q (q (w 0xae015871c859f 0xb4a1c5c275042d 0x1bb21cdc1e7048e 0xae015816302b6) (w 0x58e3ea815b0e59 0x18fa1cfc2f5059d 0x108a1d8c74502b6 0x13d43eb43b58432)) (q (w 0xefe27c877e877b 0xc021dec3bd0fa9 0xefc40e420f841e 0x21bc2fd84d28603) (w 0xefe2de88611406 0x310a1e7c867022e 0x68410843d18452 0x2e5439643d38452))) (q (q (w 0xf860bb8c9087b3 0x2a605480ab0a49 0x85410b81d30441 0xfde10c8bee87c7) (w 0x102e244848b0a09 0x6e2099c1330841 0x5c46d440d83ca 0x1e4a208c32d0656)) (q (w 0x45c21c40f581ea 0x10864338633083b 0x1c9a214c2dd140d 0x3f607e86dd1932) (w 0x10ae416815b0fad 0x10be392815b0f99 0x1b3221cc42b0e5d 0x1f3221dc10d05c6)))) (q (q (q (w 0x314432444d94be 0x2eb428544579966 0x118625e8bae88bb 0x2e0a231c5ed0945) (w 0x2e0a24fc2a91396 0xa9c1af4225844a 0x1c0c0a6872686bf 0x512015c02b0f9e)) (q (w 0x13ac56344a391f2 0xb6c53c8a048967 0x51c66180fc896f 0x130e64982be8983) (w 0x3f2266c0ef0619 0x2b4415d44d19582 0x47c08e8b3c8577 0x17c08e818489a7))) (q (q (w 0x2fa226acc2f165e 0x4740c444dd8016 0x1ce0d2807289d3 0x22bc08e81850599) (w 0x13a20d2cad10576 0x7940c2411f823e 0x13a6584830c8577 0x13ce3ce815b0e31)) (q (w 0x30ba27dc4bd0a09 0x17d228acb2f00be 0x1cca28cc2bf132e 0x12f43a441b7836e) (w 0x12f415487890a37 0xcb4164451d98e6 0x31f409987188593 0x10ee225843a8267)))))) (q (q (q (q (q (w 0x2cfa225c8ff080d 0x219c64a452d8552 0x5406d4533828a 0x37c13c8b9b1866) (w 0x6fe14f81bf12b6 0x164229ac0670271 0x74c2a745418526 0x1c00780da8a8f)) (q (w 0xf6c04d89768a9b 0xf9c04789768137 0x163629f8a508acb 0x5122c7cb2b12cd) (w 0x23e05f80e5011e 0xc6c05fc2a702e9 0x166e65780828b27 0x105c0e68ae90691))) (q (q (w 0x10d22cec4b9094e 0x10dc3e64435888a 0x91c05182d28b43 0x60a2d8c24704f2) (w 0x9ec13c81ad048e 0x14a448289c88b67 0x243420245b79872 0x172629388888b8b)) (q (w 0x1f3a2e6c1af0955 0x14a44e440318062 0x158c1b5842c8ba3 0x141c11481d3000a) (w 0x12f45d8436b897a 0x176e58682228bab 0x10f22eec5010e65 0x3bc07a45e18c66)))) (q (q (q (w 0x178e44987f681eb 0x24e42328b1f08f9 0x105c3ae45f5897a 0x54008800b09e2) (w 0x12344c98739183a 0x163425884530bea 0x2c521441794a2 0x158c5d180150022)) (q (w 0x290a2c6c40b1182 0x440058221133a 0x12f42058c1d002a 0x178a2c6c4170b1a) (w 0x13ac52145e389ea 0x5c2f1c7f30bc6 0x323a2fbc00d0026 0xc2430088cf08da))) (q (q (w 0x2c445ac82d50756 0xe542bc843f0776 0x27642b088eb04fe 0xedc66089930a7e) (w 0x20ac27a882c8a7f 0x82429987b48af3 0x105c2fb853e8413 0x224c1ca44178b1a)) (q (w 0x54c22b439589d6 0x13a60f384e888af 0x5f2299c41b1505 0x15c1c183750bae) (w 0xafc20e843d03ea 0x19c42cc86370586 0x15e08b85170ce6 0x21b40bec15313c9))))) (q (q (q (q (w 0x54c30188990612 0xb0e14d8c2083eb 0xdd61d5846d100d 0x1d42061c1790185) (w 0x5e60f38a5b0c1a 0x30e0bc80c30ef9 0x2cfa01fc03f0115 0x57c40341798b72)) (q (w 0xc6c14e815f8db2 0xa40b782370dfe 0x57a0b7c147007a 0xbc43a886ff054e) (w 0x51c11b8ac10636 0x194c403415f82de 0x1c8a0afc15f0f96 0x57c358880702b2))) (q (q (w 0x5be222846a82bf 0x142a29fc1e707bd 0x10244ef458d896a 0x14e43a889390baa) (w 0x143455c45b982be 0x1d4452d896c8baf 0x18160f3899c8bef 0x15162a283a50a15)) (q (w 0x84a0e2c1c50b85 0x11145b244ff89fe 0x201c1f988048b87 0x14fc10943f3921e) (w 0x14fe2fb802914b6 0x141410c84ad10e5 0x21742fa45f78a12 0x2304275857f16ae)))) (q (q (q (w 0x17d623e847b096a 0xa220fc41f08d9 0x30e23d847d0186 0x17fa028c97300a1) (w 0x16742ae460992f6 0x149c294881315fe 0x1f8427384fd0ad6 0xecc06188111016)) (q (w 0x14fc3be84f9101a 0x11b4321890f102a 0x13f640383ab02be 0x13ac27e88cd1029) (w 0x13dc40783a309be 0x30c29f877d100e 0xace0ec82b289fb 0x30c29f823315fd))) (q (q (w 0xfcc2fe455d8a16 0x204c6018909061a 0xfce3e5881502be 0xfcc636859d08c9) (w 0x203c54688c10aba 0x86427c84f7101a 0x1f84282850b09ce 0x30c29f877d1016)) (q (w 0x13ac17040c389fa 0x30a232c77d07e7 0x14fc3be8c7f019a 0x8cc5b883148187) (w 0x2de4407809305e6 0x1d44119831503b2 0xc12066c02905e6 0x1d4452d821303ca))))))) (q (q (q (q (q (q (w 0x12fc5d543058d12 0x14f440584f10692 0x296c45a87e114b6 0x202c3f083050ea2) (w 0x16e2182c0290186 0x28ec13f880715c6 0x13c63e5815f097a 0x1d3220fc15f083d)) (q (w 0x84c23f8349058a 0x12fe285858d097e 0x12fc1d5841f100d 0x1bfc061880b0fc2) (w 0x233c0148a5b05ea 0xb5448483090c02 0x2c0406687cb02be 0xb5406184f11346))) (q (q (w 0xdd4284441f819a 0x233c20f843f0aee 0x13c448483090c02 0x3343e580c302be) (w 0xc221baca5b05aa 0x204c48485070c12 0xdd429385390aea 0xc1416a875114b6)) (q (w 0x3343e580c302be 0x15d44c985f6860b 0x149c405815f0fc2 0x201c469899a86eb) (w 0x10fc1d583b90d62 0x57c3f0857f0bee 0x24241ba84651016 0x149c29c853d1026)))) (q (q (q (w 0x3343e580c30f32 0x15ea1bac3050efa 0x1b621f9c77d07e6 0x10fc4038005140e) (w 0x268c170441f85aa 0x1f2c1f9877d083e 0x16e440342e1819a 0x233c1708813097a)) (q (w 0xb540af83090c02 0x30c06687cb07e6 0x30c3a8837500a6 0x1d42029c305019a) (w 0x12d4406826917aa 0x296c04940cd8ea2 0x11dc57f4093901e 0x296c06680c3101a))) (q (q (w 0x11dc06842698126 0x334061880d04d2 0x296c3be84f90126 0x11dc1b18b9c8127) (w 0x202c3f08b6310ee 0x3462858507072e 0x6ac1d08a2909c9 0x3445b1887708ee)) (q (w 0x142c28380290fc2 0x33404984f9101a 0x24ea061c0c300a6 0x1df40498053019a) (w 0x2a82014c0290186 0x3545858c590a96 0x19bc47e86390bd2 0x2802029c3c70c6a))))) (q (q (q (q (w 0x1e92049c5fb0cfa 0x243421b40c389ea 0x25e2066c41508de 0x70c00e81f704c2) (w 0x39c186808f01ca 0x6ae303840081a3 0x293a068c0d10611 0x112439241c3878e)) (q (w 0x1eb2130c647080a 0x1f3a134c7c30512 0x16c18d40198032 0x8a4306405b853e) (w 0xc1647b8c5885c3 0x2d4c20b4363880a 0x1141b4808686eb 0x2c3409b40458692))) (q (q (w 0xa1c14486e710ae 0x21e3fd883f04fe 0x23020f4c37b03d1 0x1a4a1bdc2df03ae) (w 0xa8403143a181b2 0x107e4818a7c87e7 0x37a232c4db0751 0x226c3bd44bf87a6)) (q (w 0x25243248a4309f2 0x61e123818704ea 0x2d3c26dc2290441 0x9cc4ad8187186a) (w 0x20ac0aa86e289e3 0x54c00c44fd8e5a 0x661b986dd0e4e 0x213a1b9c94d1055)))) (q (q (q (w 0x13e40df8a8d06ea 0x9cc4ad80d9001a 0x61c632824908f6 0x315425e800a837f) (w 0x9cc4ad81bf0ace 0x13c40418249030e 0x201c3b48816837f 0x12c425444f1905e)) (q (w 0x61c01a8275037e 0x6fe20a869a830f 0x12fa29fc5a10f95 0x9cc4ad8c6703ca) (w 0x92423e8acf030e 0x2d4c09b427584ea 0x13ac271847b06f2 0x92413a81eb133a))) (q (q (w 0x9cc4ad81870026 0x61c2c38c54830f 0x61e139895b0492 0x9d6417837309e1) (w 0x31521b9c5730e4d 0x92406f82a3097a 0x256c152834086f3 0x244c4d880de897f)) (q (w 0x4d444644e385e6 0xc544d8822d191e 0x253c538880689e3 0x20bc418881712ca) (w 0x92409a86dd0e4e 0x1404182f109c6 0x8b41e98c748a97 0x13c627882c50a96)))))) (q (q (q (q (q (w 0x20ec2a5c1e709c1 0x19f44b7851308e6 0x109441b8bf10aa2 0x122424584a7026a) (w 0x323c5fd8c1b15d6 0xa6c06f8175183a 0x13c413f8271053a 0x9c627182490476)) (q (w 0x152414f8aa506f1 0x3fa138c4e304e2 0xa7c0c643798342 0xcf40378044831b) (w 0x10b42a681730672 0x157c0f6853b05e2 0x6a40e58c55175e 0x9e402d818d03a2))) (q (q (w 0x15245528379000a 0x11614f82711736 0x2943ac81351295 0xde402282f31236) (w 0x2e6c552827914aa 0x1161388549053e 0x6a404181351975 0x9c413b837901fe)) (q (w 0x16c41cd820e80b7 0x2702037c1930146 0x60c0f282d3045a 0x295413c827700de) (w 0x12342458c710fde 0x20a409a8785188a 0x116022827100b6 0x2fc402dc22d17e5)))) (q (q (q (w 0x1be0228829026a 0x2cfc110830f0599 0x4d45f840a38536 0x28c0f6c29b191e) (w 0x116022827100de 0x3fc13f852716c9 0x3fc14e8bc30982 0xb0c2bd857f087e)) (q (w 0xc3c07f406f9226 0x25641a280a3967e 0x28a037c06f05ee 0x71a051c48b12b2) (w 0x1bc051848b0586 0x1ccc345882280df 0x28e235864b1132 0x1be037895917f5))) (q (q (w 0x28a0e3cbc117f5 0x5b437488131786 0x208c22281c7028e 0x1bc42d80450f86) (w 0xeb41e186188147 0x108413184f506b2 0x2f442688d713d6 0x9e4622804b1026)) (q (w 0x5cc11d829d0286 0x11143ff884103fa 0x208c051870f021a 0x1143e1806f10b6) (w 0x50e39986c1028e 0x2741ee850f0bbd 0xb8c222828315ba 0x5c40db8bc3013b))))) (q (q (q (q (w 0x1c3c13381470286 0x1bc42d88230146 0x23a20a1c0450f86 0x5c60228bc3053a) (w 0x5c4591809d110d 0x43442d82e304ce 0x27602287c30e1e 0x50c04e814f0e65)) (q (w 0x1bc41180a30e1e 0x28e0a380f0813b 0x2d4408b89e50ea1 0x1094235864b1132) (w 0x16c07f40f195d6 0x1dc422280f1053a 0x27405189591672 0x16e022808300de))) (q (q (w 0x1082037c959191d 0x2c8a04ec3c7088a 0x256403140a38826 0x16e03781ff00b6) (w 0x16e02d89590319 0x205c15788e10985 0x1b7440387030e4e 0x31c403406f8f6e)) (q (w 0xa2c07e40f190ce 0x16c0028c8f028e 0x20b40e88b78821b 0xb0411d81e104ee) (w 0xc544c682d5057e 0x8dc0f68c8f15b2 0x3c42dd85ed022e 0x1b74086834d102e)))) (q (q (q (w 0x16c04187b7000a 0x20c1a689a9008a 0x16c041813500b6 0x16e0e68220808b) (w 0x1012078c95f0859 0x4d620a810d8196 0x273a0a1c18704f5 0x246201bc037006a)) (q (w 0x274402d814f983a 0x27a20b8c1cd0492 0x2940c281890656 0x5c413e40a5985e) (w 0x25b20b8c24904f2 0x50c13b41738452 0x61e0d382a30287 0x8820c6c48b0441))) (q (q (w 0x31cc20b414f829e 0x71e00685e2836f 0x176a052c5150149 0xaa411a41e18326) (w 0x6560ca84dc83db 0xe2a0e2c4810389 0x31cc1ba41fd8596 0x26e191809a841f)) (q (w 0x71a11ac4870be9 0x13c5fa41c78026 0xa2e25c847e84e3 0x2d9214dca850805) (w 0x269438c429d8826 0x7dc0de807a853f 0x2442c5407b84ae 0xbcc4898078837b)))))))) (q (q (q (q (q (q (w 0x87412f85c680f3 0x63c22286da83ef 0x876237846d082a 0x52605d81490db9) (w 0x1eaa12bcbd516f1 0x20cc42d86eb12fa 0xb0e17a81a4855f 0x46a165c1cb1499)) (q (w 0xad407f425584aa 0xa7c39942cd808a 0x9a61348790853f 0x2e605c81770281) (w 0x115a0a0c2891629 0x74c57c42e385ba 0x141216bc1a105ae 0x11fa187c50903ae))) (q (q (w 0xb8c3e7433992da 0x1bdc17487c485c7 0x24c37542e99282 0xd1611480de867b) (w 0x63626f818d09c9 0xd362498499130d 0x10fc22289a30fb9 0x1e8c06a872c86eb)) (q (w 0xf4022802886f3 0x51c1af8b10807b 0xe6e11484c68717 0x8221eec4ed09f5) (w 0x162220bc40311fe 0x7042b8825f03f6 0x1cca239c30b0612 0x7e2260c6c7052e)))) (q (q (q (w 0xe2c07e41f986b2 0xe2e1e3852e86b3 0x1ed40858c930ded 0x29cc0a244c394ce) (w 0x137e29c89d8898f 0x2a82271c41b0125 0x19b42f689af1342 0x1b6c14387cc89e3)) (q (w 0x144e0ec84a889f7 0x2be228ac1a90285 0x1b1a289c1a90a26 0x17022aec7330836) (w 0x2bdc201457798b6 0x27da2bdc90311de 0x93a2c3cb9f072e 0xe34393424f88b6))) (q (q (w 0xd742b2458b8f3a 0xf1c029841c8b3b 0x2b141b2834880a7 0x16860d6838e86cb) (w 0x94e0a1825304ed 0x10f22dcc0450031 0x114018443d822e 0x1143e982208b83)) (q (w 0x6b410b82150452 0x20a2e3c0450e8a 0x30c22e3c5c70b82 0x1b921f1c1ad07c6) (w 0x176e407872f02fa 0xa722efc4130801 0x210c60c8169088a 0x1ae440d8829108e))))) (q (q (q (q (w 0x178e0228b1082d3 0x12fc2fac1870015 0x11f428982cc8bef 0xd442c084790912) (w 0x17dc0418c65000a 0x11142b68846859b 0xf7c1e883450c52 0xb1413a82fd062e)) (q (w 0x30c452a823b03fa 0x17ea0fec0bd1786 0xbf418b83df188e 0x9fc139830d079a) (w 0x86400480bd03fa 0x16ca0fecbc308fe 0x1140fe819f056a 0x6b410a800d000e))) (q (q (w 0x1d444898168833f 0x273c2bb82c504fe 0x3645af889f0a6e 0x11f20b4c1ad033e) (w 0x160423c848907c6 0xb340d6821702d2 0x1c00485c70bee 0x76406f41698bc6)) (q (w 0x67e244827b04fa 0x7f63988a03105d 0x114139c1d90569 0x5a465880050b02) (w 0x9d424e8a5484eb 0x160425885810912 0x5a465880830232 0xeec01b8a688233)))) (q (q (q (w 0x141e6847f04e6 0x240228c310492 0xeec08c40378232 0x1ba4611873282d3) (w 0x9ce40988571046 0x2d61e385330169 0x321405a89030125 0x16e45e18c8318fe)) (q (w 0x1c00485c71902 0xdc0418169190e 0x1a40054037800a 0x46401b85810912) (w 0x17d401bc1190b42 0x2d625885808127 0x24c243847906a5 0x168401b81870106))) (q (q (w 0x12fc00540378232 0xba44ea806e8127 0x8a4049406f92ca 0x1ef2049c1ad042a) (w 0x219a08cc4f9016a 0x2ef20b4cb1510c6 0x68c4f241878012 0x2a13ac6eb0e6a)) (q (w 0x1bbc40e427d8816 0x69e0d3827c858b 0x1ba129c00904a5 0x86417c845f0172) (w 0x77451d853b0722 0x175418783930812 0x9f40208461097a 0x69c13d802f04a6)))))) (q (q (q (q (q (w 0x295451f823b0752 0x242e38037008a 0xbe2b485b9000e 0x2a037c2c50e59) (w 0xbe017840b0546 0x32ec01e84151901 0x83c564884e8173 0x46427c8c650d76)) (q (w 0x192c30183bb0766 0xd0405c8cbb08de 0x24c04185b9001a 0x1c00485c70ad2) (w 0xbc1d580b5006e 0x24e003892e805f 0xf3405580a702e1 0x1032055c24913d2))) (q (q (w 0x291c3764007800e 0x2e61b784a8816b 0x18bc481860311b1 0x61e06c81868233) (w 0x2b3a0d3c8d11629 0x158a0eec1db183a 0x2cfa129c4bd16aa 0x159c459427d8622)) (q (w 0x4162128104858b 0x2fcc18d81d9167d 0xba6211846c859b 0x82e5bc8bd50415) (w 0x49a17cc4f710a1 0x12d40ba431185e2 0x1e2c27c81991096 0xa163c58731050a)))) (q (q (q (w 0x2ca1a0cbc51021 0x14c407380e9011a 0x16944f981c506c2 0x7dc14b81050aa2) (w 0x27dc42c885704be 0x1d9c10c821b05be 0x123c410878b107a 0x243c32585af0c06)) (q (w 0x11ac322886f0c86 0x71614287d902ce 0x139c293856b10b1 0x12c439c88711182) (w 0xc3413f829710ae 0x190c301890f038a 0x1f640b3846b0c96 0x28442c41c5850a))) (q (q (w 0x208441f81c5088a 0xeec642878b05f2 0x28637383410f16 0x21c409b88c10f0d) (w 0x9fc14b88570962 0x13dc42882850fb2 0x7163c584f91096 0x27dc25888c100a1)) (q (w 0xf94540847480a3 0x14442b85510aa6 0x180443788cf08d6 0xd040e289670bfe) (w 0x1fe41d583ad075e 0x1f643738167107a 0x214405086bf050a 0x1e2c27c884b09ee))))) (q (q (q (w 0xa5c212858e838b 0x111441041f782ce 0x4da10dc85908da 0x259c13f887107ea) (w 0x83c10d864b0c06 0x215c02889930766 0x214442581c503ee 0x1fec41f84f709f2)) (q (w 0x1f6437381670f16 0x71605086bf050a 0x19dc059825d095d 0x1544308860f0b4e) (w 0x3a442b83e7011a 0xd04028846b01ce 0x1fe41d583ad075e 0x21bc01d818b107a))) (q (w 0x180446785ff0b56 0x13e4425896705f2 0x71414981670d7e 0x1f643c586e70142) (w 0x3b850a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1425561),(3,1035930730847658123),(5,15302197383),(8,15302197387),(10,15302197395),(12,12886147105),(13,309519770017737215563647942678),(17,83569393803297),(20,1491030),(21,12886179873),(23,16711606407),(24,105565397712943),(27,12550856839),(29,8929007841581120364625),(30,1523798),(31,7674638256168789745799),(32,16711491729),(34,1581239),(35,8670884046535197343878),(38,1099011914909302966),(41,299616249518986732075724759071),(43,2332739577330310856679650824142879),(44,756683908745273375),(45,125356742107303),(49,1376346),(50,12483518599),(52,15503532177),(55,69517846773262505013010464),(56,16309321896),(57,1121523314097250473),(59,842259452384034912),(60,139101174456488),(61,2515266397298923009770605854867484),(62,756688306791784479),(64,1026923531324424346),(65,1425454),(67,73148535401244119391477815),(71,708186330525489717430808944659),(73,1053944579668435079),(74,15839133841),(75,309521584070535900715876286496),(76,1053945679448522926),(77,2028471242300489109506482273075206),(78,2535585955985303265378411156332566),(79,9335174024610325127337),(80,8929007841583200878689),(81,106390084357094681826557981),(82,8965964399369407094918),(84,133605830647955),(85,133605830910135),(86,22951780374),(87,842259452384034902),(88,1425511),(90,86443951878440389670305818),(91,9150404801458388541468),(92,1040442028130091145),(93,85772108308513),(95,1089977225112133746),(97,128655075106870),(102,284755528844462396549617623062),(104,239478555724302879372056982676053456799775627191435274),(110,12215058583),(111,15302287528),(117,9335151513212546416811),(118,13651694059681800183858),(119,1116992773347090489),(120,119311240134808),(121,138553901154351),(122,1116998272919207993),(123,76472970760795992041685149),(124,139102986330280),(125,85771571437601),(126,10201727009),(127,125356675096744),(128,824242854582894622),(130,309521583664748077784295014425),(131,123615100178952994481725446),(134,12617969311017995788313),(135,401447),(140,849264650346164774728439889952),(141,282270278373146871828672757766),(143,1022419930287661190),(145,1121502421430018193),(147,106115489833105),(148,9298194897145512566875),(149,869295894494945425),(150,76473745663672969271255192),(151,10551974491763392094230),(152,29319808829440772280672285),(153,12215058455),(154,12618009843414642122777),(155,136904701575352),(157,9298275989428407902297),(158,1139539913509126318),(159,10470162465),(160,96718677800160054364004384),(161,1121499123901980838),(164,85772107784223),(165,284753715345052498618726211606),(167,133602609553576),(168,83572548124705),(175,704545),(176,106115557187614),(177,1035933474257379361),(178,8929246551057766998185),(180,309512515282083774287235506198),(183,12987070831177367224352),(184,1094477526070411414),(185,15503581353),(186,16241721458),(188,8412584589108406648985),(189,1441187618644942880),(190,10551929459065653248025),(192,100617059377297),(193,873790146729820294),(194,873792345753075846),(195,8929061901823173140615),(196,124804368777350),(198,129207784521896),(199,1134990677303369817),(200,873791246241448070),(202,15302254760),(204,15570837649),(206,14351810109017361276934),(207,128105386918038),(209,1135009369000501275),(210,73449401725068867697614982),(211,13023964301730452537376),(213,465522895143708307142464802077541291606022),(218,86445058939785592957034518),(219,16980582616),(220,1035927981598785670),(222,2312442300355490579888528234397717),(223,5608458770086332391440),(225,86744892187379471762055193),(226,8929007841581120364584),(227,139103657549970),(231,1058470170803527819),(237,15302197415),(238,136904701673640),(240,1121508470421790873),(241,1621353597059530792),(244,129207784300683),(246,136902218358953),(247,1135035764461543593),(248,128655344099466),(250,1072112597870639041122626953241),(251,36573585072016539659739153),(252,25942769225122153660669548427196984680334556897306),(254,73144218340694620668903446),(257,79170877382687),(260,10552375365456609140758),(261,76473708738664575349948591),(263,9335174026812167127234),(269,106394770375034305484816416),(270,106394769969700992501547040),(271,32947139636544433371283490),(272,15302221992),(273,136903694557337),(274,1121502421832769696),(282,9335142497214447190185),(288,14564114486),(289,11289920813158069854226),(290,11289920815357093109778),(295,1139544310683238557),(296,9298280537013198717104),(297,136903694876841),(298,282270278373169389826809610246),(299,1139539910153593001),(301,62476231120297846563851675032787419202),(302,4612122915974116999197),(303,114859759342597481028821024),(304,12618392664777339625542),(305,3579078226246335963158),(308,9150449853955188408377),(312,222849156487367541195838472198),(313,12618689972176029679704),(314,86447494099212237502341152),(318,8412584596255232295073),(320,1540364119575298115),(321,29319808829438023770046493),(322,133053860397170),(325,1121524965713928361),(327,11806208973589042167833),(333,42041297796418856933272514776873041942),(334,36574286124867380379582496),(335,1116998272918429726),(341,1032479775976032704315389599826),(343,113648325319781065383968884),(344,71334113280340985171607584),(345,1117020813109149848),(349,7158178969948368552070),(350,126450682683409),(353,76473524082046261934661766),(354,128654673043581),(355,71331087865690260811218976),(356,16376553667),(357,100617193595030),(358,1049444827861999776),(359,58639839069354975732777094),(363,8966176068551893704873),(367,139103993200816),(368,127005338452137),(369,475406757559489587491872391193),(372,3570137398576289564596210462097434),(373,6752197464743610499168),(374,102262702284858),(375,128655142739998),(382,133056612319346),(384,15436464218),(385,138546787590233),(386,12654984380961251581974),(387,128658297012282),(391,15839396009),(392,106115422724241),(393,128658296766492),(395,15705358426),(410,156547503123621811077211596800598703620128),(411,14794739153262386675778),(412,1053967119187042473),(414,8356976741354039034996821630394400),(418,125356339503279),(419,11584825526706189361181),(422,4464575984432851640345),(427,136351924822074),(428,96218610008097),(431,869290946692645017),(433,284752808613717738307371589654),(434,73450914551760238665105602),(435,15532703502249109282872),(437,1121526063816122537),(438,10588976090494949449784),(441,16912195614),(442,73753145830951484157288512),(444,1035927976699158551),(445,139103993200809),(446,128656552321162),(447,37783396411922195417628697),(450,37783211944481459865616416),(452,284755528844466903997535723542),(453,36574286205931623916429337),(454,26296202859679909463449626),(455,11745411217),(458,9335110972567818141884),(460,12987052816778924843040),(461,136903157735593),(462,1058470170803527855),(463,626456299680560257235109888134),(464,824242854582894678),(472,7084207325725359611937),(474,13024189478963041935386),(476,1026937277300359313),(478,128658297061440),(479,47688508760532865180161532891729436694),(482,1139539913844588713),(485,1139547061072363626),(486,133605830836370),(487,20106541055310092706014396098122293270),(488,12282355881),(489,100617059385513),(490,14228807826),(491,16242073746),(492,15705358366),(494,1121525513791840425),(495,15705358422),(496,544755279586764154399802687632),(502,14832787602),(505,101717107744858),(507,11744452647),(509,126457260597382),(511,11745435783),(520,133603750527158),(523,460560845968145248022874546198),(526,12765561280206010277919),(527,15237447501882203758617),(528,27808651527885493341773846),(532,37783396411922745173434393),(533,1053947873034772511),(535,105559626563617),(538,12765709902292852555850),(539,12618090910408166268950),(540,128655746220065),(541,4612095886679368613917),(542,12765556771658043711519),(548,100061598179351),(549,1292580927314640918),(550,864774697849143329),(551,123314123386407213708361757),(553,15571148995),(555,2398346975798534291481),(558,136903157743646),(560,136903694672041),(561,1032515439619671655611281924127),(562,1067482318263337131),(564,29319845736440270149992480),(568,12654903332112488210463),(569,64475265903537215234865257122017591328),(573,16242229475),(574,16242262243),(575,15705358563),(578,206716307021912),(584,139104126099486),(591,1121515067424448672),(592,27506309415048039130251290),(593,16926990787607296603275286),(601,139103993143472),(603,19647221536757595215470614),(608,1116976274834137118),(609,102265050619931),(611,27808651527870649867649046),(613,139103993299061),(614,96723215973969593341706272),(616,869298092914180129),(617,58639802126322834567553158),(618,73449401725068868234485894),(621,125356205269163),(622,125357346119848),(623,1139547611231617193),(625,124527033810824856198184985),(628,96722736381154319414001696),(631,129758144528552),(632,8458391268877788209022059355234330),(633,100059920646177),(637,864774697379110967),(638,126454038577185),(639,130307765690538),(640,16980582430),(641,8523418194081480040614),(650,9187518983037966016681),(652,309521584070553912365539541018),(653,136903694753961),(654,136905439584425),(661,13872496542212319518776),(662,9187505475537685840047),(663,4464634531228745654297),(665,12618117929806504124441),(666,66496823744058005491163275),(671,12618437700773613142038),(672,1012665177679264893948108488729),(673,138554908754132),(674,136352797950119),(675,8929061901823307538601),(677,1062978719843836079),(678,10201784459),(679,8929061902373466005673),(682,837770698042949747),(683,11745443985),(685,12215189558),(686,1116976276444995614),(690,16617236399593237087901235419493253126),(697,138544975421470),(699,1026921332099719318),(700,15705358432),(701,1022573837773095336522956595222),(705,14351864145614343323654),(706,127008761045127),(707,136904701485232),(708,14315123789751604543522),(709,55009666959171736945557530),(710,127007553093801),(712,15089887040847405711394),(713,8929093423171267403890),(714,3481959),(715,3514655),(716,3547451),(717,129205167005742),(718,136128400686889749762659555718424179056646),(719,71633467020665991259979826),(725,3449113),(726,3514649),(727,3547417),(728,842274297670353043),(730,3416349),(731,309521584070549423609117614102),(732,12282167329),(735,1116998272918749241),(736,12281446447),(737,309521584107469935555471933472),(738,1589819052812451862),(739,100615112966208),(740,1094477526070108243),(741,27808651550416138681237526),(742,1040455772025577647),(743,14352026281799475060742),(744,113643639274792352479641625),(745,1044962120431968425),(746,136905573925033),(747,1058472369826644083),(748,3186995),(749,10552591536044666003482),(750,16979525662),(751,12618117935304398225478),(752,1292583126337929242),(754,3449143),(756,3547447),(757,3383611),(758,3416379),(759,136901614297174),(760,1094478076094660755),(764,80273610948675),(769,3547457),(770,1139539913509134511),(773,14647165200672710262850),(775,14942313105852063088706),(776,15052993570294320398402),(788,284755528881373903497283764246),(790,3514711),(792,3383643),(795,3514715),(799,80273610948638),(803,12618090910408166268998),(808,52174511276858908223245567086349860904),(810,100617260703894),(813,3732416480631746550397719739105311),(817,1116972981198831736),(819,3579060201952221806617),(820,11745444009),(822,3416435),(828,1139547610694869200),(831,1139516820946133145),(832,138554371817676),(840,11806208973589243494429),(855,136905573728425),(869,684627416971264024),(904,299610809352780439751368302624),(906,86441553801710807428620317),(924,136905037242576),(928,837749804301860922),(934,133605831123122),(936,1376342),(938,80273610948698),(940,80273610948704),(941,1135035764528775372),(952,16912810108),(960,62679277158430),(1014,134156727894228),(1072,3383583),(1075,10551947470165694996502),(1076,86447346525242053827764246),(1079,3449209),(1080,136905574113464),(1082,837722313356206107),(1083,1094503917638443206),(1084,116009685147786),(1086,36574286124865180886564896),(1088,2892063),(1089,3088695),(1097,15839617219),(1100,3547423),(1101,129205167055014),(1104,11806461178467179749408),(1105,86441553801713007995387935),(1106,708131022280062442320593084447),(1111,8965991420966902775942),(1112,571996609764109550677930729494),(1115,138551015899311),(1117,873796744135131270),(1118,37781330205425513064038426),(1119,1135043453593067613),(1120,139103993397456),(1121,1044962122311065775),(1122,139103993348298),(1124,1139513522008596634),(1125,80273610948694),(1127,3514721),(1130,106115221495968),(1131,29319845686869884500394006),(1136,2580767),(1139,1134987379708313724),(1142,1121523315976298665),(1143,3383607),(1150,3449175),(1152,26599578080260235488083990),(1153,3383639),(1154,3088727),(1157,136351656386614),(1158,2892119),(1159,3416445),(1160,14315123807345938333762),(1161,16980418748),(1162,6457108103609828458526),(1169,106115490054319),(1172,127005875372207),(1173,3416411),(1174,2842967),(1177,1135044010932404326),(1178,12765664863547799822362),(1180,1139547611231748312),(1182,127006881996969),(1183,127005875364010),(1187,29319661219450040407744537),(1191,85768349671451),(1199,14564270256),(1200,188022327369750),(1201,15704899680),(1202,16912711773),(1203,11806208971939372072977),(1204,11745411121),(1206,127005405601961),(1207,3383667),(1208,1135035761374396585),(1210,37783211921949166198521888),(1214,13872496542762679066649),(1215,1135043453391888414),(1220,1040432681274695830),(1222,9298028310144627318940),(1225,125358554357954),(1230,139103993348266),(1231,129205167063215),(1233,139104597401820),(1237,9664462895),(1244,1693481561116835896),(1245,1396207697464320022),(1249,1094503917571096746),(1252,13872496542762007986201),(1254,9150454358654328242328),(1256,1094477526070542490),(1257,873794544776331398),(1258,29319845722916825407553568),(1260,136905573990569),(1262,819750799357165599),(1266,10551929440923711389721),(1272,1292566082363932698),(1275,136904701509808),(1276,29319698144468883111936022),(1278,13960085609),(1280,931027631282565655659077173273),(1281,29319698112917294823981078),(1283,4464548965583463874585),(1284,12765709902292852490266),(1285,29319845736440270149648410),(1289,26599578080272879938953242),(1291,1544765462205054998),(1292,11806479223652350337056),(1293,1396214294534086678),(1294,16926990841650492131721238),(1295,117269494144196338226946082),(1296,11437373169657520209951),(1297,71334297747781722267123744),(1303,122407096840658888262115334),(1304,127008761110697),(1306,1121530462130856089),(1309,1139547611231748280),(1313,1053968766440915078),(1314,1562802403186180128),(1315,10551929453568162258970),(1317,2515308503280075497729613917339700),(1321,122105197422654854925770786),(1326,138555110088899),(1333,1139539913106530491),(1334,1950094376806318112),(1338,1425515),(1340,1292568831210225696),(1341,1139544860908806301),(1342,12618009843415447429145),(1343,1058449279075868826),(1346,849303339624973870246088081440),(1349,13651113095330674655303),(1350,15772434637),(1351,7626953570371634206016490371997718),(1352,86748101947868244244430873),(1354,11745435814),(1356,136903694680181),(1357,114857140314784724117061689),(1360,111829918476942290041921591),(1363,133605831155925),(1365,8412557564211637756043),(1369,11806353092076122865689),(1370,11806461196059701379097),(1371,1589900968979234908),(1374,1058460824954691759),(1375,1558361479949549659),(1382,931043344219167655751412547668),(1386,2515266406971510306941989988876316),(1390,37783211944482009621430304),(1397,11275534360),(1398,125356607864982),(1399,106390084339080283384422432),(1400,1058449279075721355),(1401,136905037054153),(1402,1139547611231699156),(1409,8929061901822569136274),(1411,136905574211810),(1413,12617969311018801094687),(1414,9187505488733100589209),(1415,1121502421899804825),(1416,12886081569),(1418,11806479192865622130720),(1419,11806479192865622065184),(1421,3579060207452397232153),(1422,842273746773524627),(1424,139103993200745),(1427,15704850538),(1430,10551785325185745502233),(1431,1094478076094898330),(1432,8929021365024385925136),(1436,12483625018),(1448,1376286),(1449,9335110972568355045570),(1452,12886278208),(1456,1135043461848514738),(1457,138554170474672),(1458,36574286124867380446691360),(1461,1094503917571063974),(1462,1094503917638443174),(1463,1058448729185837225),(1465,12416573609),(1468,139103993397424),(1469,9297978721614351261750),(1471,96768768680071),(1477,127005405601927),(1478,96768768532615),(1489,136903157817513),(1491,139104597401788),(1495,1121523865061089449),(1497,34760011924705551143452694),(1505,16644243545),(1506,1089954680358510679),(1508,129204428857483),(1510,136902151184414),(1511,129208119345182),(1513,128104917229737),(1514,15637799081),(1515,1135044010999939241),(1516,127555698098265),(1519,100067236249654),(1520,14564303000),(1521,106114214731921),(1526,1053944579198673031),(1530,1825580289944514897476308764278790),(1533,16644374648),(1534,1540294300922478614),(1535,1540364119910842390),(1536,1134973634403524694),(1539,129205569806511),(1550,1859752),(1560,1094477526137757831),(1561,1026921882392518791),(1565,1040434330542137483),(1569,100617126535337),(1570,1040432681274720431),(1572,1040456870597681302),(1578,1135044011537268920),(1579,9298280542513239957673),(1580,11437499272096421175318),(1581,824254950418882710),(1586,15705358383),(1591,1035908187906162735),(1593,16980582593),(1594,11812593832),(1595,12953444520),(1596,12953387054),(1598,100065758928919),(1600,126454038126616),(1606,15704211503),(1607,1376352),(1611,102264782405655),(1614,15436415078),(1617,1026924081684218010),(1618,15570698385),(1621,11437373169657520111647),(1623,129205167055017),(1625,11806208974138932191257),(1629,15435825199),(1634,1099011913835569335),(1636,136355146301543),(1638,15772262570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076017 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c20481b70435 0x233c01d81f708de 0x71414989670c02 0x1e2c0b380a10d7e) (w 0x20bc37382850fb2 0xc2c3ec403b800a 0x23611682c480a3 0x5d2050c28d04d9)) (q (w 0x2042074c03b02e6 0x8b40284167948e 0x106c08640518432 0x25f42128aee821b) (w 0x2fc42b86e7105e 0x11449187a70a5a 0xb0416a82dd0fb2 0x21842f6886f0c82))) (q (q (w 0xec41f85bb0b7a 0xa242c38856817f 0x62e49487a7010e 0x1cc20e2c22d0075) (w 0x1e9c05f816782ce 0x87a05fc1c5008a 0x15c41c081fb0992 0x2824222825f08da)) (q (w 0x1a3441083090382 0x17ac31b88cf0bf6 0x22f416e82c10be6 0x1d9c41780bf0fb2) (w 0x7160e88174817f 0x62c17e41f796f2 0xec184821503ee 0x1e9c2cb81668317)))) (q (q (q (w 0x104c40841f7808a 0x62c0fb87d88437 0x62c028803a8317 0xb042f985eb0bf6) (w 0x1e9a028c0bf10b2 0x85417e81af02ce 0x62e01d82df02cf 0x10240db821b10ad)) (q (w 0x86e259839483ef 0x59a0fbc1f708dd 0xec41f818b0436 0xeac0fb882e82cf) (w 0x142c0e282148317 0x59c43086410316 0x5d20b3c2d50076 0x59c0bac03b0452))) (q (q (w 0x14605f885900a2 0xec0438c450f4d 0xa9413c408784fe 0x1f645988592817f) (w 0x5540ad81590dce 0xbf20b3c03b028e 0x84c01d81e701d2 0x208408b87c10076)) (q (w 0x1443e040e982ea 0x5d410981df03ce 0xec17e882f02ce 0xd5412d405181d2) (w 0x280c0b784410886 0x12b420983991202 0x1fe44fb850b10ae 0x19fc386418b82ce))))) (q (q (q (q (w 0x111c5e287d910b2 0x235c0fe8087088a 0x8ec0c583ab0766 0x21bc2f2864104de) (w 0x128c2de886104fe 0x6bc3d380d5148e 0x20440b38215032e 0x3a401d882f1042)) (q (w 0xee398817500a2 0xb7a028c16d06bd 0x75c2e940878436 0x6bc0cf88c281d3) (w 0x31141a2892882cf 0x1140e98b5882eb 0x6bc10a87d302ea 0x5120c5c0450eee))) (q (q (w 0x2f4c285419f84e2 0xb7454d8b14838b 0x7de5b5803a83af 0x7f622084431221) (w 0x329210dc0230db9 0x87e575823103b2 0xea12fc12315d5 0x244c02d427188c6)) (q (w 0xc54109821505e6 0x273202dc22d05e6 0xa1663982f3008a 0x16c160cc810105) (w 0xbe627c87a2858b 0xa404182c50196 0x20a162c04500b6 0x2c217ec05b1976)))) (q (q (q (w 0x76403c434180b6 0xbcc11b8199062a 0x6641a086ba8333 0x39c03f846e8683) (w 0x9b42f385ad119e 0x66c03a85dd051a 0x20c0a38341057a 0x16c6398bc3050a)) (q (w 0x1a6a03fc2fd058a 0x1fc36380750332 0x20c17c805b0106 0x2f7a03fc04500b6) (w 0x6660cc804500b6 0x18b4202834b0951 0x26411d826b0bce 0x9fc0e681d9078a))) (q (q (w 0xa403c8233062a 0x664022805b05e6 0x4cc6398bc300fe 0x106c4114079808a) (w 0x101420383c70db6 0x1b740658bfe80ff 0x16c00280788133 0x1e624680de80b7)) (q (w 0x13c20ccc5250075 0xb345b1419b887e 0xaf6664884c850b 0x1f32162c66917f5) (w 0x1372166c6f90262 0x1420482f98446 0x104c20a87db0da6 0x1f4c3e48793059a)))))) (q (q (q (q (q (w 0x1b4a166c7cf0f96 0x104c20a87db05f2 0x1f2c3e987c90812 0x1b4c62d84dc85f3) (w 0xbe413180bd018e 0xb3401880830f9a 0x1f2c3e987c90df2 0x20a166c71d0f9e)) (q (w 0x86c36942f98736 0x97c0aa8b5085fb 0x97e05d80fd0246 0x27221a0c05916a1) (w 0x18bc34385330b92 0xd1601d824903ea 0xea1a9c5210075 0x148c01d436f8a3e))) (q (q (w 0xe4623b803a8703 0xea1c9c50d0a85 0x143423e43ad915e 0xf8e29c803a875f) (w 0xf5a1f2c53d0075 0x92401d43d78a1a 0xf9e29d803a8493 0xea126c24d0075)) (q (w 0x143423d424b8496 0x103643b803a8817 0xea20dc74d0075 0x2a9c01d44238fda) (w 0x118e2868b0288bf 0xea236cb070075 0x2d8401d44758be2 0x11e6618803a88ef)))) (q (q (q (w 0x315a23dca5d0075 0x331401d447d8a1a 0x127651d803a891b 0xea1e6c3cd0075) (w 0x13401d44af9386 0x3ae075803a809b 0xea140c50d0501 0x14340b2412d825a)) (q (w 0x12ce286854e82cb 0xea054c0a90075 0x135401d41a5834a 0x1046208803a896b) (w 0xea25fc50d0a39 0x14342a344d593a2 0x1c6038803a89e3 0xea27bcaf50075))) (q (q (w 0x24e401d42c98592 0x14765b6803a8a27 0x8d228fcb2f0075 0x143462a42358a1a) (w 0x53e0a7803a8a43 0xea0b8c1710075 0xb0c01d40a5814a 0x137e26f803a8587)) (q (w 0xea16bc2d70075 0xd9401d424f849e 0x9ce286827286cb 0xea0c3c50d030d) (w 0x143404c403b8156 0x2ae0f9830a8133 0x37c60e8489094d 0x7ce116828481bf))))) (q (q (q (q (w 0x11aa09dc13b1065 0x208a142c9d5076a 0x191a1dac8170826 0x111c2098399121a) (w 0x70e0e189e4894f 0x1e72286c05b0f55 0x148e367871902aa 0x13cc3c9835f0ab5)) (q (w 0x13ce2918147000a 0x1edc17681310e35 0x99c01486f70f6a 0xf1c209828285db) (w 0x58e0b1882a8a47 0x3400983b10fd1 0xec61c780048027 0x1af2268c2f709a1))) (q (q (w 0xd7c5a8452594ea 0x2ee05d87268a5b 0xfc04480670305 0x14ba01fc22f071e) (w 0x32c62c40678a52 0x145a0c1c79d0f6e 0x180c4b783090572 0x11a43258641099e)) (q (w 0xf1c1cc8a0b066a 0x2a64550438f8826 0xc6018818a899f 0xa6a0c5c1bf0d69) (w 0x60a0dfc629087e 0x11ac04c41838bd2 0x20c2297c62d119e 0x1a340eb4531917e)))) (q (q (q (w 0xe8c0c641d78c06 0x12242828193090e 0xe94252418d8916 0x63441d84f5106e) (w 0x122c2448505090e 0x3400b80da831b 0x404017855c8327 0xdcc21441018c7e)) (q (w 0x1c6c14d84298e6a 0xbc01b87330982 0x36c36380230202 0x1c741e080bd0a9a) (w 0xfb43938723008a 0xf440384101814e 0x14244c18d090f 0x40605383d70202))) (q (q (w 0x122e20189050aa5 0x1492260c1170bc1 0x1304433450580ea 0x149663780828983) (w 0x1ef403789a301e5 0x1be04184f918ca 0x5dc5e18139082d 0x2a036c06d007a)) (q (w 0x194037806d0302 0x2f406d802f006e 0x171c08080450782 0xfbc1f8834307da) (w 0x1960c680a707aa 0x3640c488bb0799 0x29c19583d700ca 0x1efc08b8a0280cb))))))) (q (q (q (q (q (q (w 0x29d44b18bc3103e 0x24c1be83a90756 0xf541eb834303ee 0x12ac0c48037005e) (w 0x194255818901b2 0x21e408080a7017a 0x56c175801880cb 0x11405385c700ca)) (q (w 0x18409c40658202 0xf5c243405d80ba 0x1942a68005014e 0x14140414061831a) (w 0x1b60b5853480cb 0x82426a82bb0009 0x1be0a2810300da 0xf406ccc3b0009))) (q (q (w 0x24fc53a842a81e7 0x174036805f095e 0x226403781470056 0xfc402284070c5e) (w 0xfec07983c10696 0xfb41eb83d5067e 0x112c0da405d8656 0x88202fc03d0106)) (q (w 0xf0402f893f07a2 0x6340228b110696 0xcfc1fd805d01b2 0x36c08080bd07aa) (w 0x17603080a7006a 0x1740c883d700e1 0x29c03080350656 0xc0c42d4035831a)))) (q (q (q (w 0x17e43487da80bb 0x145c684db042d 0x38406e818d0066 0x100a019c0a7006a) (w 0x13043c8403588e2 0xa9c46a40618f36 0x1be0c6834880db 0x4200ac18d0029)) (q (w 0x6340054011831a 0x29e0c68b528017 0x264a06cc18d1619 0x63461940e1831a) (w 0x4060c68c4881e7 0x13ba09cc18d15d9 0x634110416b831a 0x3fe0c680fe82ef))) (q (q (w 0x328a040c18d0101 0x63426e4181831a 0x6d60c683b88323 0x1c20cac18d0329) (w 0x6341ca4071831a 0x83e0c6820e8413 0x76a10bc18d1555 0x6342bb41db831a)) (q (w 0x3de0c680f68443 0x5e215dc18d06c9 0x6340ee4179831a 0x9f60c6827c83bb) (w 0x5d2043c18d010d 0x32c0504175831a 0xc6417981f28143 0x25b4647418d845a))))) (q (q (q (q (w 0xe020f9c22d0af2 0x2a540a742eb8a4e 0x32ac11d819705a6 0x2e2c0d2414f9442) (w 0xc2418682d50432 0x53e0a788ef0bf6 0x5360a680d5096d 0xe1c072859d01cd)) (q (w 0x29d427c8780834b 0x5b429642d38106 0x5845e6892285e7 0x7fc53a41618e36) (w 0xc0c63b87788607 0xc0e262805b03de 0x13042e584670941 0x1f8c3ef80d5022e))) (q (q (w 0xc8418f871f0fce 0xc0e18187af0646 0x32cc0be82b91441 0xffc161417d850e) (w 0x149c08185110302 0x19b417a8a7b148e 0x1ebc40086fb1132 0x111c317862714ea)) (q (w 0x2584260843f088a 0x1f7c06a85cb02b6 0x1f1c38f87e30fce 0xc74190831f0606) (w 0x76a181c323064a 0x5ea18cc89b195e 0x1f1a0bdc083050e 0x5ec400843f14d6)))) (q (q (q (w 0x1b5420a816f08d6 0x228c3d78319000a 0x180c3f183030fea 0x240c320862f1132) (w 0x5ee3ef80d512c2 0x8dc0348c750009 0x5543e386ad0daa 0x5660bd815b02b2)) (q (w 0x146116805118e9 0x21a0acc1590fcd 0xc34450821905aa 0xc8421e40878512) (w 0x56438f417b8646 0xc8c190843482b3 0xc0e48184e2846f 0x226c3d7817b0fc5))) (q (q (w 0x24ac65581970e3e 0x2b431786270bd2 0xcfe3ef871f01aa 0x1de21a4c17b0e3d) (w 0x1fc419f836589f2 0x13e43f8433f82b2 0x3642b1437d82b2 0xe560f38ccd063a)) (q (w 0x1bc20583e70ac1 0x79c27f84bb0a96 0x1ff436a80d9072a 0x8b43e38289050e) (w 0x1de40f38ccd133e 0x9fc0ac831d06fa 0x167c270437d867e 0x149c1f3840b047a)))))) (q (q (q (q (q (w 0x12ec03781770ac2 0x56419282dd0ac6 0xdf43d7833f04fe 0x31da1cac31d01b2) (w 0xe543e343b98736 0xe6c10788010772 0x10ec3f143b9863a 0x20040b681df0df6)) (q (w 0x8b416f831b0426 0xee43fe82890f8e 0x1ebc19f827f0642 0x95c4c6421386fa) (w 0x8b418d816d18ee 0x9fc3fe82890f8e 0xba212bc37d067e 0x1c7c37d810908aa))) (q (q (w 0x248c0a3816d05aa 0x20043d7822d161e 0x158c25e83948213 0x36440081090f8e) (w 0xeac3f38257041e 0xcfc13f831d0426 0x12f4128410986fa 0x83c116831d18ea)) (q (w 0xa3414387fd0f8e 0x9fc18e81090daa 0x3542604109867e 0x1ab40ab87e30fbe) (w 0x8b4117871f0f8e 0x4241d984ed0a12 0xdf43d783230642 0x4260ac87f106ca)))) (q (q (q (w 0x4240abc4f50fe9 0x177a084c1590fe2 0x1fd20acc323063e 0xf4c60e416d94ea) (w 0xf440bb421389ca 0x84e08487950426 0x5400580110bf1 0x1fd454a8a748017)) (q (w 0x2c51881a90722 0x5620d4c1090f2a 0x267212bc237125a 0x5de1c88a3102ee) (w 0x154c33a82950339 0x165433e849b159a 0x104c0ac862b1206 0xccc0008325063e))) (q (q (w 0x4243ca80450f8e 0x105451a86d4833b 0xb7e08487950812 0x6743fe84bd0015) (w 0x159c0d487f1095a 0x67622f84228017 0x144c1f180a708fe 0x55e0ab87f085d3)) (q (w 0x2de4275822902d5 0x1f7c0d4800b02ae 0x1ba005c7e703fe 0x384273837715e6) (w 0x1a341f3856b0426 0x111412b86310ffa 0x1f8c18e87e7046e 0xb7c0d541578a4e))))) (q (q (q (q (w 0x95c31a87fd11fa 0x1fd40ab87e7046e 0xc7c005880109ea 0x43a387eb0662) (w 0x1f7c3f1832f0006 0x1fc41b281a90fe2 0xa9409b40018352 0x102420a87fd0daa)) (q (w 0xc7c3ef840102b2 0xe08487950646 0x2fa005c2db068d 0x1b5416f846100f2) (w 0x56406384090ffa 0x1f8c3ef80ad0502 0x1e54000871f0fce 0x13a43d740ad8212))) (q (q (w 0x9e43f1827f0692 0x1143e3871f02b6 0x8ec08487950fce 0x180c495866d0a2e) (w 0xc94056862f0c4e 0x13d43fa80010646 0x2b63f884f90ef2 0x11143d786051001)) (q (w 0x1f8c3ef84c11766 0x1fd43bc80ad017a 0xc8418f84f509f2 0x1f1c38f815b0646) (w 0x1f9c0848795008a 0x2b6000840b0fe2 0x2fe31a88fd0005 0x2b43f3871f02f6)))) (q (q (q (w 0x19e209bc7af0fc6 0x1436a8b1b0756 0x2b438f87e7063e 0x2bc4167415783fe) (w 0x128417a810302b3 0x1ff425384130df6 0xc74190831f02ae 0x1f1c38f815b0646)) (q (w 0xdc3f187e7008a 0x4dc3ef81090f2a 0x2fc11b41378002 0x1f9c3f181371002) (w 0x2fe0ff816d015a 0x145c338862d0005 0x419183250476 0xc32000c0ad0fce))) (q (q (w 0xa09bc60312d2 0x311413f81370c5e 0x1f1c38f815b0002 0x1e540d787e7008a) (w 0x2b405f87790212 0x20cc02d87ce8003 0x2a605481208007 0x1f7412d83e30fb5)) (q (w 0x124c1e1844306ea 0x100c235816f06aa 0x1054480853f1406 0x21bc47e86410f96) (w 0x219c1de85bd10c2 0x43ea87cd022e 0x12e41518520815b 0x42653c8144817f)))))))) (q (q (q (q (q (q (q (w 0x92408e811f0799 0xf140b5411d806e 0x3cc0c2412189d6 0x27c40a240f383d6) (w 0x56e5ea849c82af 0x9bc655804f04a9 0x444c85e9148e 0x72c1d2858c82db)) (q (w 0x323425e851d081a 0x6f20bdc77f0602 0x209416e82e505ce 0xba455980e504d6) (w 0x1cc30185af0bd2 0x32c237834b0c96 0x1b6c27d8415128e 0xeac1cb881703c2))) (q (q (w 0x310c1cd85070f36 0x12f43e6817b0452 0x1f943a981bb03da 0x10ba039c8051032) (w 0x5ee40b814706be 0x5ec0d4c44d102d 0x5ee0398147044a 0xaa418d823102a1)) (q (w 0x51c0bd80050352 0x8c407e407380e6 0x640a382a90636 0x4a0bdc22302a3) (w 0x22c0da8013802e 0x51c1ac82270086 0x109c0028225000a 0x10e0a3815102f6)))) (q (q (q (w 0x2f5a045c2ad02b5 0x22e002808b0452 0x12740d0841104a1 0xab45ea8215195e) (w 0x1411480050116 0x2f413d81328117 0x7b419d842c82a3 0x56e119851b12be)) (q (w 0x45c0ab417b8116 0x4b4145849c82af 0x12a41d285d4825b 0x4b40e681d907c6) (w 0x117c27b412d8116 0x6a4096847e8353 0x2f8416480a709be 0x29e04584df07c6))) (q (q (w 0x90427c8a210e59 0x8441c080830476 0x141c21684d907d6 0x2f8423682bb12be) (w 0x76413f80290116 0x156416481d3039a 0x4cc202412d91de 0x12a41a589030052)) (q (w 0x1024045812d08fe 0x15640ce81cd03b2 0x29c0e98970825b 0x11bc1d585d4833b) (w 0x2dbc05841a99066 0x1f3c4158b150f6e 0x10c03981a902de 0xaec13f817b014e))))) (q (q (q (q (w 0x4b42fd8641033a 0x2f8420485590592 0xda4579412d8116 0x15ac21684e702f7) (w 0x243c357852707ce 0x1024222816f0c86 0x1cc021808b025a 0x12f41148250833b)) (q (w 0x1fa40d4c4f90106 0x5ec21641ab9056 0xaec2af868107ce 0x1fa40d5817b8972) (w 0x29c0968be1033a 0x2f840bd419d8116 0x29c096819d1006 0x200c0d4417b8116))) (q (q (w 0x4b40ce817b109e 0xf9c078412d814e 0xb2c13d81d10abe 0x22c151824b01b6) (w 0x942078c12d005e 0x19540e881cb0326 0xa8c05380f104ee 0x1184078c08b025a)) (q (w 0x5ee0708252825b 0x3c440189d907ce 0x2adc10e4193814e 0x111412983ab06d6) (w 0xa44ec83e70a4e 0x22c05380f1025a 0x10e03981930086 0xf9c02187e902f5)))) (q (q (q (w 0x292a021c0f113b2 0x1ce00084430882 0x1c2045c39108ed 0x99403940a7995e) (w 0x11bc2a980e506b6 0x20cc09d82af08d6 0x3c62a480e3108a 0xa2096c15d0d21)) (q (w 0xc342fd88ef1956 0x176a09dc20d040e 0x22640818a090992 0x57632086310c96) (w 0x6bc0ba827f026d 0x12320bdc7bf14ea 0x149c0bd851f157e 0x15c42b582d505ba))) (q (q (w 0x243c32086310c96 0xcc24641938c86 0xb542b780338a4e 0x243c0ae851f02e2) (w 0xc401181930c86 0x20a0aec445008a 0x7ec49486510402 0x2c5458b82190382)) (q (w 0x120c0ae817b05ba 0x8c22282670326 0x166430180450062 0x10c0ee415d8c96) (w 0x8c0ae846b1786 0x8e22280450062 0x2f0c0aec04300e1 0x64e20a846e82f7)))))) (q (q (q (q (q (w 0xa8c5d781d10285 0x13a45298082833b 0xb7423941a9861a 0x6d644083988357) (w 0x2a0ddc8830aa1 0x1ca005c12f11c2 0x1544235816f04b2 0x21841aa886f0c82)) (q (w 0x284c501838d0b7a 0x1ca097c0d5148e 0x11ac0b7825906b6 0x21bc32085510aa6) (w 0x280c50e85bd10c2 0x456a41bd828a 0x736000860a8383 0x183a0ecc001066d))) (q (q (w 0x448841eb8002 0x806000861083f7 0x28ba103c0010b05 0x419a42118002) (w 0x876000825a8427 0x113a083c001020d 0x45fa42258002 0x46e000811a844f)) (q (w 0x342118c0010ac9 0x40fc40d18002 0x67e000819e83f3 0xe3a0fec00103f9) (w 0x40d242338002 0x69608e84d48003 0xf211bc2b70079 0x11401840af815e)))) (q (q (q (w 0x2ee0a480ba8063 0x201a06fc1db01bd 0x112c52340998132 0xa34000414981aa) (w 0x8fc10381fa8483 0x9e20fdc26b0a56 0x8fe1248479014a 0x1d6a128c289151d)) (q (w 0x2e8c3b842559266 0xd3c03783f510e2 0x94c3b842579006 0x135c1d4425384ae) (w 0x24cc39c8253094a 0x67a129c48f04aa 0x39c04784050042 0x179c2d685970c5a))) (q (q (w 0x89a010c0c51442 0x13c073808f003a 0x742218230811f 0x394235846f06ba) (w 0x179c2d688cf01ce 0x5541358a1d009e 0x454000419f818a 0x514235846f003a)) (q (w 0x16b42cb88cf01ce 0x282a00ec0c502aa 0x91408a84430a1e 0x16942ec820703b2) (w 0x2441f480b30b46 0x39c0728361003e 0x46a048c25902aa 0x94221835b03f6))))) (q (q (q (q (w 0x514235846f022a 0x16a42d788610c96 0x154c13682590122 0x7434285e712fa) (w 0x10940aa80c5033e 0xc6c159850a804b 0xeec22e8091845a 0x6407e80450456)) (q (w 0x3160aa80e3028e 0x3f427e806916a1 0x31404184f901c6 0x1b41a040c582aa) (w 0x1b658880fd028e 0x76a071c5cd14e9 0xc9c22984ab03a2 0x149408dc1850312))) (q (q (w 0x11ec021807882ab 0x6240e3819906de 0x1e60c2811b0656 0x45c2228a451269) (w 0xeec3aa88cb00da 0x1d043ac83a90756 0x71c52188e703ce 0x18fc08d8329064e)) (q (w 0x1e603c8155030a 0x46e21f857f06e5 0x2d440e981cb0aa9 0x1bb41b9811b05ea) (w 0x46e3938725088e 0x14520aac3ab1521 0x27e05f809f0546 0x8ac07d805905e5)))) (q (q (q (w 0x1640a3817880b3 0x166002814706be 0x45c11e84450a31 0xbc417b86d10dd6) (w 0x49c07e40bf85aa 0x83404140fb817e 0x2240ea8048824f 0xdc0494049810a)) (q (w 0xd54013809a810b 0x3541b18b0b08de 0x233c316838d009e 0x13e11e8a210bce) (w 0x149c2f48a1b0701 0x226235829d0c96 0x7240fe84950b9d 0xe642a9835d003e))) (q (q (w 0x190433e80e70142 0x18bc48185af0bd2 0xa34065810d13f2 0x15f416a88a08127) (w 0x21f432585270c06 0x6dc5e140a188de 0x5e636e818f0812 0x2baa0c2c9d915d5)) (q (w 0x6265e1840908c2 0x6165e184090309 0x2f6416a827f12e9 0x2f0c02084bd07c2) (w 0xff41a185270da6 0x1b140c2839307f2 0x4cc2b384c70216 0x1b641e38179088a))))))) (q (q (q (q (q (q (w 0x62436e86c70db6 0x2f0c57581ed15d6 0x97c17e41798dae 0x1b745e18179030b) (w 0x61436e417982f6 0x2bc008839e830b 0x463f0803d0052 0x1d420c4c49f191d)) (q (w 0x2f0c014803d033a 0x63e0bc84150812 0xa4c58a812d08b1 0x73414785910c76) (w 0x21841c185fb0402 0x31c26088670842 0x17ec0558156825b 0x219c096886105b2))) (q (q (w 0x209c3ab87cf0032 0x133a055c727018e 0x162c2dd827f0cda 0x1c9c08b880710ce) (w 0x622096c79d047a 0x2ac022812d028e 0x103c20c8bc30812 0x1c9c0638817078e)) (q (w 0x2ae0c7880702f2 0x74c4b880750b35 0x12f40208bd90316 0x1c9c5e18409036e) (w 0x2ac3db8c8f100e 0x15a020c17b031e 0x70202bc149092e 0x10dc41140ab870e)))) (q (q (q (w 0x56451883de825b 0x1f8417a8011046a 0x170a008c03d015e 0x1bfa057c8151802) (w 0x1c8c01b82630022 0x5264028807007a 0xebc407816714e9 0xb542938ba707be)) (q (w 0x1bfc2238a0716ca 0x52401b80bd0022 0xa5c01e8805015e 0x204c40380450f96) (w 0x29ec11d80ec8023 0x10fc298870f1192 0x18a41c4805f0206 0x31c44c89e50cda))) (q (q (w 0x9cc399862f0c4e 0x4402288311046 0xf1c0df40af8082 0x22642d780d081db) (w 0x192c08981498c06 0x38a0b3c1931406 0x10141d7881f0696 0x138c511890309d6)) (q (w 0x1c943da81670756 0xa5c07687531032 0x2b43d640e38062 0xb1a0bcc71d015b) (w 0x1ed418b816709d6 0x3b43a988190e4a 0x1140718179052e 0x240c1d5833c81c7))))) (q (q (q (q (w 0x10421b80cd0b6e 0xb7404b417b852e 0x5ec3da8825012f 0x2b20c4c041052e) (w 0x38c0c4871d0062 0x2d42056c0450082 0x38e275811b078a 0x38c1d782ef0955)) (q (w 0x10fc54284010696 0x1c74389848f0466 0x38e39283c7008a 0xf6446284eb0561) (w 0x11438e80e30816 0x38c04b873481c7 0x11464b871d052e 0x4405780ad018e))) (q (q (w 0x2af411c40978082 0xe941d183bb01d2 0x2b609084eb1446 0x4dc1a5862f00fd) (w 0x207c53a81af0b9a 0x11402080ad075e 0x207430280b080ff 0x3b403f840b062e)) (q (w 0x181203fc041052e 0xc41de80830816 0x44022807f0b82 0x1fe04b80af0082) (w 0x22642d7808f13c9 0x20942e8825d0d0e 0xa5c0bd87530e4a 0x6c3ee40b18082)))) (q (q (q (w 0x11403f80b10f9a 0xadc05780410022 0x2c7448a407f812e 0xadc39782ef14ea) (w 0xe8c46240e3806e 0x13ac0568a230816 0x25fc1b98b64815b 0x1c7414b80e3015a)) (q (w 0x11403f80bd018e 0x25c05780410022 0x4540a4862e80ff 0x31c0e182970806) (w 0x205c39387cf078e 0x2bc03f8757104e 0x460208011008a 0x16c11d80f5033d))) (q (q (w 0x219c08187c31192 0x22643878531148e 0x32c31781310c52 0x1dac3d482730e66) (w 0xa402088231082 0xeac271407f8022 0x25e62c816711de 0xd2c1d2830304c1)) (q (w 0x2b41d783171162 0x1c943cd80970f6a 0xa407687531032 0xadc058409785fe) (w 0x10407780970312 0x1e4204bc1330052 0x18a408b84450a1a 0x3d438c879b0386)))))) (q (q (q (q (q (w 0x2be0998029051a 0x1204030873f0049 0x70c2458433022e 0x1861e386290712) (w 0x14bc0c98387009d 0x1ed462c85e7119e 0x1843a988190f36 0x1c6c1828436809f)) (q (w 0x13e02787190e4a 0x1e4c3e883890049 0x18638e87cd0e86 0x2c63b788450049) (w 0x3a61c485b70f56 0x16bc22a808f148d 0x14a43438b651132 0x1d4c3cd88250ba2))) (q (q (w 0x25fc1c5408f81d2 0x16c04787190e4a 0x2bc02782b700c2 0xa40208133012e) (w 0xa027c07f0022 0x17ec2d4889901a2 0x4542bd862f0f6e 0xa3404c8067022e)) (q (w 0xf1c0e1838b0266 0x205c39388310f3a 0x1040278757104e 0x60a008c0110052) (w 0x2ff42db862f0006 0x114279828d102e 0x20c400c8153018e 0x440af80c50e4e)))) (q (q (q (w 0xbd425a40038082 0x13e0d3816e8023 0x2cc16c854101c9 0x80412185a5057e) (w 0xf241c385d903b2 0xa3c23581fd0786 0x17ec32083550806 0x280c2f685ab11fa)) (q (w 0x16ec2de88610cce 0x99c3e1805f022e 0x1143ed876b1082 0x1ccc41180c704c6) (w 0xb540198adc80bf 0x12d442d88bf02e2 0xec01b8011023e 0x31c131870f00be))) (q (q (w 0x208c3ff88130e66 0x1c7406381788067 0x17e01e80450062 0x20e4433815502cd) (w 0xa5c53a82d30ec6 0x5d45b982b480c3 0x31c0304067808a 0x19c53a82d30f7e)) (q (w 0x5dc03fc03d0082 0x207c0338a74811f 0x2ad2047c08f02ee 0x64c16a864b0c06) (w 0x288c1d583b70412 0xf3a04bc29709d6 0x25c1ec8307018e 0x25c18b4099807a))))) (q (q (q (q (w 0x10401e808f0132 0x21bc1d28a00811f 0x192c322840d0c06 0xa5c082816f095a) (w 0x68c1df82748133 0x1045e780c70132 0x124c2e240af807a 0x1f14082816f0167)) (q (w 0xf3c21440e98f7a 0x3a614b803d01d2 0xf40638429192d 0x3a4057807e8237) (w 0xcc02f808f0236 0x203fc0410006 0x16ac0898405004e 0x17fc50381091206))) (q (q (w 0x59c58a82dd0bf6 0x206439287b5104a 0x23c08d807f0ea6 0xcc01e805f052e) (w 0x1232000c0030082 0x2d9450585270782 0xdfa02fc4470216 0x4425a881505aa)) (q (w 0x1c8c14b805f0dfe 0xcb402287cb100a 0xa5c1a2405f8076 0x281c16a80a480ff) (w 0x1bb404b844701c6 0x23e03f80370022 0x97416a84b50dd9 0x23c1b98735140e)))) (q (q (q (w 0xcb414b807f0e4a 0x17e01b805f0076 0x20c0d281e70779 0x17c2e082cd0062) (w 0xc01980450002 0x26e420640018082 0x24042de834b10de 0xc6063811710ce)) (q (w 0xa5c40380338e4e 0x205c02287cf1062 0x219c1b6890080bf 0x20ac39380c7022e) (w 0x19c4b1408f900e 0x1043db808f00be 0x1f3c41882970006 0x17e0008817008a))) (q (q (w 0xc02f807f0e4d 0x43e78831100e 0x22c2000c5b9008a 0x7dc426405f8722) (w 0x128c1a581970932 0x208c39981171426 0x128c1fb84cc80ff 0x1ccc00e81170c02)) (q (w 0x32c03f885314ea 0x21043b587a90f86 0xa400180411046 0x9203fc00101de) (w 0xbb438d80a5824a 0x2be3c8873f0f72 0x13c04b83cf0e69 0x902071c029015e))))))))) (q (q (q (q (q (q (q (q (w 0x9b409a85ab005a 0x240c2ff8a070226 0x2c5416e8a4711de 0xeac4128a9109c6) (w 0x1e6c3da8167012e 0x38c3a988190e4a 0x104014807f0266 0x1c2071c00101de)) (q (w 0x24c074c34b127a 0x1c6439483d903fe 0x1fc05783cf00c2 0x38c07780410052) (w 0x18600081330006 0xae42d58241140d 0x9ac09a85ff005a 0x240c089817d04da))) (q (q (w 0x2a442718a4711de 0x1e6c3da81670756 0x1843a988190e4a 0x3bc01480410266) (w 0x107a030c07f0002 0x11ac04486410782 0xbdc1e5857e80ff 0x1904235843f0a62)) (q (w 0x219c13188610e1e 0x32c3998823098a 0xa43d487db0f86 0x196424981e28113) (w 0xf0c22181eb043a 0xd54201846b02de 0x280c43788fd0c82 0x45c2de88610cce)))) (q (q (q (w 0x1e6c3c8871910ce 0x38e14682990f3e 0x16f433383670f45 0x1c6443381170062) (w 0xc6071879b0f22 0x16f40de886f0909 0x82a085c867022e 0xd34049411b89d6)) (q (w 0x2f3c169872d03fe 0x38c057810b0e52 0x902049c0290062 0x39c136846b003e) (w 0x44c2d785e90c82 0x284c58d862f1206 0xd3440e401f826a 0x1ed400f834b00be))) (q (q (w 0x24c3a988190e4a 0x10409980e30062 0xd7403940318052 0x5bc24289c904ca) (w 0x19f407280e708d6 0x18bc48185af0c82 0x1ce065813513f2 0xc02080310111)) (q (w 0x31d2018c0610002 0x8b4509834b127a 0x13d453a8117109a 0x1f6c3e188530e66) (w 0x22601488230f52 0x21bc1d589fd0aa5 0x29d42de8a03045a 0x1c643d28867022e))))) (q (q (q (q (w 0x24e3cd87910f26 0xf64458893d1839 0x1cc085834b05a6 0xa40718093015e) (w 0x7c0748a74815f 0x1c943da881f062e 0x24c05787531032 0x104099808901c6)) (q (w 0x18400080290006 0x814041401f8062 0x179c26684e904da 0x1ea4399801d0c02) (w 0x3bc41188410ed6 0x5bc05987a28063 0x25c3d58099020a 0x3c2030c0290f36))) (q (q (w 0x21bc2d588cf02de 0x92044c5ff0c02 0x13e413188350ebe 0x222012c08305a6) (w 0x17c01284e9012e 0xadc01480730696 0x25f41e082ea8127 0x7d4317868714fa)) (q (w 0x209412e80210476 0x24c3a98725012e 0x104099803100c2 0x7c15b80290006) (w 0x20a010c00101de 0xfdc1364031814e 0x7430085e7099a 0x1ea4429873314ea)))) (q (q (q (w 0x10441188410ed6 0x3da00ec13301de 0x6c41a880390172 0xe617a82c3049e) (w 0x1334256821916c5 0xe43d58089020a 0x13d453a86f50f46 0x1e6c38c87a504c6)) (q (w 0xc07780410f2e 0x8400e80dd0266 0x2d2030c001003e 0x20a044ca910072) (w 0x288c0448a470922 0xa6c1d584311522 0xcb4223843f0142 0xa4039834b1162))) (q (q (w 0x24e05887348113 0x10c41ec8a91148d 0x28414d80890756 0xadc22284470126) (w 0x226014807f087e 0x2cb41128027020d 0x4d43808a9106aa 0x28454280390756)) (q (w 0x1f9440c8753087e 0x280c0aa8a46812f 0x25c4b2814f0206 0x1c9440f831714ea) (w 0x18403f80890fca 0x10409980dd003a 0x3bc00f80290006 0xeb200ec0210002)))))) (q (q (q (q (q (w 0xd441d3808b039e 0x1e4a010c39100be 0x285c09a40618a1a 0x17c23b834b0476) (w 0x22614680cb0722 0x20c013820d02d9 0x19044818319026a 0x216c399816f0c96)) (q (w 0x1ea43ed80cb00b6 0x2772045c2b70052 0xbc4188810314fe 0x98c44c86f513ca) (w 0x5bc09987190c96 0xa4020879300c2 0x25e00e801f0002 0x1f4416680a50e39))) (q (q (w 0x301c04cc28d0e86 0x32c15b8041004a 0x20a012c28d0052 0x17c01240a1980e) (w 0x32c14680730696 0xc020808b012e 0x7400f80010052 0x1ce0468a74804b)) (q (w 0x1863c987a500c2 0x16c53a808d10b5 0x24a045c7db10a6 0x1114223809900b6) (w 0x32c045828d00fe 0xc020802500c2 0x7c15b80010052 0x13e40504025803a)))) (q (q (q (w 0x104044881d00c3 0x1e6c41180290006 0x134a044c05b0002 0x8b413e81811716) (w 0x29d40f78965031a 0x22440f831700fe 0x1f3414680cb00b6 0x943f288230f36)) (q (w 0xc020801f003a 0x23a00ec0010052 0xa440b87b70066 0x20ca00fc79d051a) (w 0x1c0c16a80e1049e 0x53422b8a9105c6 0x1f3c3938867022e 0x1edc00f896303e6))) (q (q (w 0xa3406588170fd2 0xc200fc0290f3a 0x963ce87270276 0x16c01080611055) (w 0x1e743f480250f9e 0x22c2010c0411062 0x2a441a581970a06 0x253c38a8a130946)) (q (w 0x32c14688170e06 0x140c54840258e4e 0x291c2c283510362 0x940a7810300ee) (w 0x15e40f987cf0e4e 0x32c00f802112c6 0x1fa4418879d051a 0xa40018041003a))))) (q (q (q (q (w 0x7e062801d8002 0x13e404183bb0121 0x9ac11d841a8043 0x18bc03585e900de) (w 0xd3c1d2810d0092 0xe4402f834b06a2 0x2ec07e80211056 0x32c3f481470032)) (q (w 0x13cc00f8831051a 0xc0008029003a 0x7cc00c40018082 0x7400f800112c6) (w 0xbd401b81588003 0x51443381030da2 0x10dc077862f1132 0x1b6437486d701da))) (q (q (w 0x402082630d8a 0x110c590821c8007 0xeac201846b0786 0x21bc47e864106aa) (w 0x16f443089011406 0x762b38867022e 0x6ea008c0370021 0x8ec075826b0a4e)) (q (w 0x6f408188c905a2 0xbd400886cf01ea 0x1b7c001801d0da2 0x1b4c36c86e90dae) (w 0x10436d82630d8a 0x8fc07740038002 0x11cc0d482d504fe 0x9c36882070422)))) (q (q (q (w 0x219c20281150222 0x240c4878a19028a 0x190432186031132 0x11140b786290c96) (w 0x1b7c02080030dd6 0x1b4c36c86e90d92 0x4f2001c0010db6 0x10fc07c81650966)) (q (w 0x10436881171416 0x4600086d9078e 0x40402380f30bad 0x9e40088037048e) (w 0x2f436b827f02a2 0x4609980010d8e 0x1b1443e845b0995 0x288c14183ab01c2))) (q (q (w 0x4405684eb0da2 0x1ba436b8041078e 0x4600086d30db2 0x196c0d08a1f0105) (w 0x1b7c2c482d915d6 0x7e12486d10d92 0x1b2c0d981ad0581 0x92c00f82070096)) (q (w 0xa54148815104f2 0x2f437486c904fe 0x1b1c06980cf0266 0x29b200fc0010db2) (w 0x11bc104864b05aa 0x13ac51183ab076e 0x1ba40208011003e 0x191a008c0010da6))))))) (q (q (q (q (q (q (w 0xf1c29482131516 0x19044b78903088a 0x4740b8402182de 0x13c12e86d10d8a) (w 0x443758021003e 0x86c00180bd0266 0x1b6436480410dba 0x1b1c36984c50dd2)) (q (w 0x100a001c0010db6 0x21bc2f288fd04a2 0x14c0cd85ba8023 0x4cc4518117003a) (w 0x1b6402086db0d8e 0x1b7402286cf0dd2 0x4001805b0da2 0x51c26880ba803b))) (q (q (w 0x8200ec003003a 0x131437486c901f6 0x4c4362801d0dd6 0x1b6436380410dba) (w 0xc02286cf0db6 0xc64093401f8002 0x101401386d102da 0x190444c890310ce)) (q (w 0x1f2012c16f0c96 0x3f410f86dd0256 0x4c4362801f004a 0x1b7436d86c70266) (w 0x114367801d0dd6 0x436c80410006 0xf4407c8c448007 0x10fc27a8a750dc6)))) (q (q (q (w 0x3b4314827f01de 0x1b9436c86e90082 0x1b6c10d86dd0006 0xad44c4401d8002) (w 0x13d453a86e302e6 0x1b9400e80bd0266 0x7600080030da6 0x11140b782ab0c85)) (q (w 0x1b6402086db078e 0x1ba429480030dca 0x1bac36e821b0002 0x7600086d3003a) (w 0x37408580390da1 0x1b1403386cf01ea 0x1ba436b804104c6 0x1b4c10d86dd003a))) (q (q (w 0x1b8c53a86c70db6 0x400186e509ea 0x7c0338132803f 0x1b9427a8a750dc6) (w 0x32aa00fc0010006 0x1b3c07a84cd021e 0x180c2f486e30046 0x1b1c0b7864b09ea)) (q (w 0x1b9436c80410db6 0x1bac00e86d30006 0x436e8001003e 0x248a00ec00105fa) (w 0x22c4362827f017e 0x1b6c36e85450262 0x29d4371822d042a 0x1ba436c804109ea))))) (q (q (q (q (w 0xc1d786cf0dca 0x11400081330d8e 0x9fc085401f803a 0x16c17b86d1062a) (w 0x29d4116801f0dd2 0x1b7409886c50266 0x1b6c36c86c70082 0x11436780030dca)) (q (w 0x1baa00fc001003a 0x1b9453a801f011a 0x7e00e80010006 0x29d404883bb01f9) (w 0x11400080030dca 0x600f8147003a 0x76c00a80db08c5 0x1ed400d87c48007))) (q (q (w 0x401780028037 0x319409e85208007 0x12cc04f8083097a 0x400182a302ca) (w 0x760ae80008007 0x45406840038006 0x22642d7828713ca 0x1eb439f87b90c06)) (q (w 0x10dc0a5862f0f22 0x17ec068401f818e 0x23bc08985ad0b2e 0x8f462c8a1d0bce) (w 0x1f343cd87b5050e 0x31c00f87531032 0x8e4dd8136803f 0xf4001801f02b9)))) (q (q (q (w 0x4e2001c0010082 0x27c00ac01501b6 0x232a00fc001005e 0x20c0f381e90b62) (w 0xf7c2f7880d09f2 0x68407f4027805e 0xa8c00a40318286 0x56000802f0062)) (q (w 0x83c017c1290c51 0x2a343f9882b103a 0xce0418c6509f2 0x10401380c7002a) (w 0xc00f840b0002 0x79c17081dc802b 0xebc4768194803f 0x7e0018001003e))) (q (q (w 0x19446083dd04a5 0x33431483ab088a 0x77403489ab0406 0x10400f80830962) (w 0x5463e80290002 0xeac1cd8194803f 0xc6418b8579019a 0x31f401480030002)) (q (w 0x102c019801f002a 0xa40008041003e 0x40ae801518fa 0x404f8b508007) (w 0x9ac03d826c802b 0x17a4184830d18b2 0xe2431784450c06 0x4cc1438a7d0c52)))))) (q (q (q (q (q (w 0x1c9c1e380150e32 0x1ca4389871d0e4a 0x5600180410e46 0xe7410381ab0e35) (w 0xdc402a8603121e 0x192c32180c10192 0x5bc31484691416 0x20c280873506e6)) (q (w 0x1cb41e383d909f2 0x1c8c39487130e3a 0x5420587250e4e 0x7400180010082) (w 0x31cc00040038032 0x6600d87b6802b 0x40c00c80df0101 0x5423e814b13ca))) (q (q (w 0x10dc31788990002 0x11401481330082 0x15cc314401b8006 0xa4020801b0e4e) (w 0xc00a80450266 0x400a847d00c6 0x6e000815d0006 0x7e415802f1039)) (q (w 0x56c00f84f918f1 0xa4000804118e6 0x6c00180450266 0x48c647401b803a) (w 0x412f80bb01fa 0xbe2001c01b0006 0x1a6c01a80750756 0x10404f80690266)))) (q (q (q (w 0xc36386d90002 0x1b6c1e3800315d6 0xc36c86d30dba 0x45c1ce86d08037) (w 0x762348a0b06e2 0x2a34222820f0dd5 0x13d404186e5003a 0x1b7436b800109f2)) (q (w 0x1b6436d83c70d8e 0x6c371840b0082 0x2baa00dc00305fa 0x400d80430006) (w 0x1b4402d86ea8037 0x1b64314814b088a 0x1b1c12f81330db6 0xc36e80010082))) (q (q (w 0x1b9200ec01b008a 0x54375802500e6 0x1b7402086c70266 0x1b6400d80450d9e) (w 0x61400186db003a 0x205a000c0030002 0x17ec043400390ea 0x41d08220802b)) (q (w 0x15541508b388037 0x3b400c401d8002 0x1eb4134879101aa 0xa43da83570f86) (w 0x23f4008812c8033 0x652008c8fd0a7e 0x7e000800502e6 0x17fc0a080871049))))) (q (q (q (q (w 0x52c00888230f9a 0x1192008c23701aa 0xec404a85570a8a 0x4002822f0776) (w 0x6e00d8028804b 0x7659c81a10039 0x274c0c880d718b5 0x1e427240278002)) (q (w 0x31d2017c0170652 0x78459c403387a2 0x31d201bc0010f62 0xe6000800503c2) (w 0x2fea006c00d005d 0x5aa017c03309e2 0x224c013404189d6 0x1d0a013c1e909d6))) (q (q (w 0x14a4010838505ba 0x13c401940478826 0x3fa025c7710093 0x41f980538966) (w 0xbc152805280ab 0x15400e8001008e 0x13c4647401d8036 0x9c025801d0066)) (q (w 0x102c0f484c5030e 0x760008005003e 0x23141d1837b0081 0x1c6a013c01f0816) (w 0x35404e40198032 0x242c209805d0e66 0x445bd8a0a805f 0x8439a4033822e)))) (q (q (q (w 0xbc01987130e66 0x1e6a017c4c5078e 0xbc39283b50022 0x102c0f4801b0032) (w 0x740008005003e 0x8f402b4011804e 0xf1c42787ab0033 0x75c3c9402f822e)) (q (w 0x107406a86390c62 0x7fc0178445013a 0x131400f8001000a 0x6c1118b51078e) (w 0x1400f840b03d2 0xc6400e402f8002 0x18a00ec001000a 0xdc0f080d9005e))) (q (q (w 0x7a400680270022 0x1400f840b151a 0x62008c01d0002 0x20ac3db879d078e) (w 0x4440b87270006 0x7a400d84c503fe 0x4002801f0816 0x40028319003a)) (q (w 0x327427a8b268007 0x124001801f0023 0xb1200cc001000a 0xc200dc66303ca) (w 0x35c209801b054a 0xc4a00dc0010442 0xe240f28669042e 0x35c00d83171486)))))))) (q (q (q (q (q (w 0xf7c0428221017a 0x642bc8001000a 0x71200cc003003e 0x354061401b8452) (w 0x4200ec3d906f2 0x102420982bd0446 0x7c00185790002 0x652008c0190052)) (q (w 0x4401a83ab0036 0xc5c1ec801d078e 0x640148579077a 0xc00f8001000a) (w 0xfc00781f08007 0x3e00085570776 0x2a3411780390049 0x4c008c001000a))) (q (q (w 0xc00f840b00da 0x10e427a81628033 0x66001801f0032 0x1fa458880110af1) (w 0x7c20580030032 0x1eac45187c48007 0x31dc0014011904a 0x66000800502e6)) (q (w 0xbec63a82a71245 0x2a3400680390236 0x14400c840b1792 0x40028003045a) (w 0x463b8004801b 0xc5c0ef8156804f 0xb540dc8307003a 0x9c1538bed1246)))) (q (q (q (w 0x640228029001a 0x40028003045a 0x45f18026801b 0x6409f800c8033) (w 0x4002800300a2 0x16c11688b6801b 0x3400080050006 0x1bb42918732801b)) (q (w 0x12fc39387250e36 0xc0228029004e 0x3400182f3001a 0x1c9a00cc001000a) (w 0x4006800300b2 0x8200cc019003b 0x28c20986430556 0xdcc1e3873312fe))) (q (q (w 0xbcc37681610e6a 0xa439387130e4a 0x4002800d008a 0xc00c805b056e) (w 0x111c1424003803a 0x1437a890b05b6 0x42a006c4c30002 0x35405b870f0826)) (q (w 0x5fc42081f88033 0x2c144830b11ae 0x53416d84470262 0x21842da85fb0032) (w 0x3406a8a470b76 0x2e261803d0006 0x1c0441182890299 0x534381400d8f36))))) (q (q (q (q (w 0x34005879d0b7e 0xbb43e1400b807a 0x1222005c00b0f22 0x4002800d8006) (w 0x574166800b0033 0x17a4011400b8006 0x8616e8270803b 0x216c29882dd0509)) (q (w 0x8e08b8001000a 0x190c44c80210021 0x4601e80030c96 0x211406a82890379) (w 0x228a010c16f0f56 0x1e4c3ed8445036a 0x9c42dd40298fba 0x242c02e88a505ba))) (q (q (w 0x84011402f8006 0xf40018011005e 0x4601e8029022e 0x11bc1aa802d0135) (w 0x233c2028b0b04da 0x464228811311de 0x1c4408485fb0c02 0x8614482dd0282)) (q (w 0x192c58584310731 0x354097801d0c5e 0x1ee43e1826906ae 0xc3db87910f5a) (w 0x8e01e8001000a 0x6c02683e501c1 0x1c4114811b0672 0x4400dc0030822)))) (q (q (q (w 0x8c00f8001000a 0x5441940118032 0x354451816910c2 0x1e742df88310af2) (w 0xf401180110f9e 0x2aa008c01f0032 0x11bc1cc835507b6 0x18bc32584051616)) (q (w 0xed41448021003a 0x1e6c22487b51046 0x1f343a98819102e 0xf400080050022) (w 0x2e00c800b024a 0x2c008c00302b9 0x14012800e8017 0xac0a3800f8002))) (q (q (w 0x440058b110026 0x13c00d87348017 0x1400f800d053e 0x1c6c392871d0002) (w 0x1c9c01e87330826 0x3c588400d8016 0x1c8400681470056 0x31d2005c0110016)) (w 0x4002822d02e6 0xd8016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,115),(2,1425561),(3,1035930730847658123),(5,1573050),(6,1892538),(8,249),(13,9335169520460941934767),(15,231),(19,1581224),(29,124257364795506),(33,16711491698),(34,1581239),(40,106114617417881),(56,1376370),(83,129205167054962),(84,1017899288095703154),(112,14228791490),(174,2039922),(294,102816350888050),(353,76471716269595242729095282),(363,8670811988390866919538),(391,15839396009),(425,134155586650226),(511,11745435783),(525,124259109585010),(570,846779544618819698),(571,1135043460707270770),(575,15705358563),(1222,9298028310144627318940),(1313,1053968766440915078),(1471,96768768680071),(1623,129205167055017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076017 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x9c00d82a71319 0x114000800500a2 0x2e008800b001a 0x11fa006c00300e1) (w 0x3e001803b05ae 0x34008ccaf08fd 0xc3c2ba84768027 0x11d420d835301c2)) (q (w 0x2dfc5218017049a 0x29c00780070452 0x1c00980a90006 0x14001800d001e) (w 0x57400f800b0002 0xffc52140138006 0x340078007014e 0x14001800b003e))) (q (w 0xb0c23b40078002 0x1c0048017049a 0xc00680430022 0x14005801f0026) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h55 h59 h61 h86 h90 h95 h103 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2076017 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4101,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u55 Z1133 55),(R (R Z2191 u47 47) u59 59),Z3618⟩,⟨(R u7 Z363 7),Z1395,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z617,Z1617,(R u120 Z2901 120),(R Z3951 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z3317,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4130 u109 109),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,Z2240,Z3694⟩,⟨(R u65 Z440 65),Z1428,Z2630,Z3898⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3968 u79 79)⟩,⟨Z948,(R u103 Z1985 103),Z3385,Z4043⟩⟩,⟨⟨⟨Z175,Z4149,Z175,Z175⟩,Z1256,Z2330,Z3758⟩,⟨Z516,(R (R Z1471 u31 31) u61 61),Z2693,Z3916⟩,⟨Z723,(R u98 Z1737 98),Z3012,Z3986⟩,⟨(R u18 Z981 18),Z2064,Z3467,Z4062⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1305 18),(R (R Z2377 u109 109) u112 112),Z3816⟩,⟨(R (R Z564 u79 79) u107 107),Z1509,(R (R Z2748 u119 119) u125 125),Z3933⟩,⟨Z792,(R u34 Z1815 34),(R (R Z3120 u123 123) u128 128),Z4006⟩,⟨Z1038,(R u34 Z2131 34),Z3572,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4116 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u55 Z1142 55),Z2223,Z3633⟩,⟨(R Z403 u71 71),Z1401,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨Z621,(R (R Z1629 u31 31) u64 64),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z3323,Z4029⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4134 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1215 120),Z2269,Z3719⟩,⟨(R u65 Z449 65),Z1438,(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨Z694,(R u98 (R u65 Z1692 65) 98),Z2966,(R Z3973 u79 79)⟩,⟨Z952,(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3432,Z4048⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4153,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1274,Z2335,Z3763⟩,⟨Z521,Z1481,(R u55 Z2703 55),Z3920⟩,⟨Z778,(R u98 (R Z1745 u66 66) 98),Z3071,Z3990⟩,⟨(R u18 Z986 18),Z2077,Z3493,Z4066⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3830⟩,⟨Z591,Z1516,(R Z2776 u56 56),Z3938⟩,⟨Z797,(R u98 Z1836 98),Z3196,Z4012⟩,⟨Z1065,(R u34 Z2137 34),Z3579,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4121 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1177 u95 95) u119 119),Z2228,Z3641⟩,⟨(R u1 Z414 1),Z1407,(R u55 Z2595 55),Z3875⟩,⟨Z631,Z1646,(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3328,Z4034⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4139 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1225,Z2283,Z3733⟩,⟨(R Z483 u2 2),(R Z1443 u90 90),(R u120 Z2678 120),(R Z3907 u107 107)⟩,⟨Z701,(R u34 Z1715 34),Z2977,(R Z3978 u79 79)⟩,⟨Z962,(R (R Z2034 u39 39) u56 56),Z3445,Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4159,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1285 u90 90),Z2343,Z3773⟩,⟨Z529,(R (R Z1497 u95 95) u125 125),(R u55 Z2713 55),Z3924⟩,⟨Z782,(R u103 Z1791 103),(R (R Z3094 u59 59) u64 64),(R Z3996 u107 107)⟩,⟨(R u82 Z1000 82),Z2089,Z3505,Z4071⟩⟩,⟨⟨(R u7 Z302 7),Z1369,Z2488,Z3840⟩,⟨Z598,Z1529,(R u120 Z2793 120),Z3942⟩,⟨Z820,Z1852,(R (R Z3201 u61 61) u64 64),Z4016⟩,⟨(R Z1074 u86 86),(R u98 Z2152 98),Z3594,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4125 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1182,Z2232,Z3661⟩,⟨(R u1 Z423 1),Z1414,(R u55 Z2613 55),Z3881⟩,⟨Z638,(R (R Z1656 u95 95) u128 128),Z2946,(R Z3964 u79 79)⟩,⟨Z922,(R u98 Z1944 98),Z3339,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4143,(R Z139 u71 71),(R Z139 u71 71)⟩,(R Z1229 u86 86),(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨(R (R Z509 u66 66) u90 90),Z1453,Z2682,Z3911⟩,⟨Z719,(R u98 Z1730 98),Z2992,Z3982⟩,⟨Z967,(R u103 Z2044 103),Z3460,Z4057⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1297 18),Z2355,Z3799⟩,⟨Z546,Z1502,Z2733,(R Z3929 u107 107)⟩,⟨Z786,(R u34 Z1810 34),Z3113,(R Z4000 u112 112)⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3553,Z4076⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1390 u95 95) u123 123),Z2537,Z3849⟩,⟨Z612,(R (R Z1548 u86 86) u90 90),(R u63 (R u55 Z2824 55) 63),Z3946⟩,⟨Z830,Z1888,(R (R Z3224 u125 125) u128 128),Z4020⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3613,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4102,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1135 7),(R (R Z2193 u47 47) u59 59),Z3619⟩,⟨Z398,Z1398,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z618,Z1620,(R u120 Z2904 120),(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z3318,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4131 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1199,Z2241,Z3706⟩,⟨(R u65 Z443 65),Z1429,Z2636,Z3899⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R (R Z3970 u79 79) u107 107)⟩,⟨Z949,(R u111 (R u103 Z1986 103) 111),Z3412,Z4044⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,Z1259,Z2331,Z3759⟩,⟨Z517,(R (R Z1473 u31 31) u61 61),Z2697,Z3917⟩,⟨(R u7 Z735 7),(R u98 Z1739 98),(R Z3015 u90 90),Z3987⟩,⟨(R u18 Z982 18),Z2065,Z3488,Z4063⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R (R Z2378 u109 109) u112 112),Z3820⟩,⟨Z565,Z1510,(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨Z793,(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),Z4007⟩,⟨Z1046,(R u34 Z2132 34),Z3574,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4117 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u55 (R u7 Z1145 7) 55),Z2224,Z3635⟩,⟨(R Z404 u71 71),Z1403,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z622,(R (R Z1630 u31 31) u64 64),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3956⟩,⟨(R u18 Z891 18),(R u34 Z1918 34),Z3324,Z4031⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4135 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,(R (R Z2270 u107 107) u112 112),Z3721⟩,⟨(R u65 Z450 65),Z1439,(R (R Z2646 u119 119) u123 123),Z3903⟩,⟨Z695,(R u98 (R u65 Z1694 65) 98),Z2968,(R Z3974 u79 79)⟩,⟨Z953,Z2011,Z3434,Z4049⟩⟩,⟨⟨⟨Z194,Z4155,Z194,Z194⟩,Z1277,Z2339,Z3764⟩,⟨Z522,Z1490,(R u55 Z2704 55),Z3921⟩,⟨Z779,Z1746,Z3087,Z3991⟩,⟨(R u82 Z997 82),Z2080,Z3495,(R Z4068 u107 107)⟩⟩,⟨⟨Z288,(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3833⟩,⟨Z595,Z1519,(R u120 Z2781 120),Z3939⟩,⟨Z814,(R u98 Z1837 98),(R (R Z3198 u61 61) u64 64),Z4013⟩,⟨Z1069,(R u98 Z2145 98),Z3589,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4122 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2229,Z3642⟩,⟨(R u1 Z415 1),Z1411,(R u55 Z2600 55),Z3876⟩,⟨Z632,(R Z1653 u95 95),(R (R Z2934 u59 59) u61 61),(R Z3961 u79 79)⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z3333,Z4035⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4140 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1226 120),Z2285,Z3735⟩,⟨(R Z484 u2 2),(R Z1444 u90 90),(R u120 Z2679 120),(R Z3908 u109 109)⟩,⟨Z713,(R u34 Z1716 34),Z2978,(R Z3979 u79 79)⟩,⟨Z963,(R u120 (R u103 Z2040 103) 120),Z3449,(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4160,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1286 u90 90),Z2344,Z3774⟩,⟨Z530,(R (R Z1499 u95 95) u125 125),(R u55 Z2716 55),Z3925⟩,⟨Z783,(R Z1796 u107 107),(R (R Z3096 u59 59) u64 64),(R Z3997 u109 109)⟩,⟨(R u82 Z1007 82),(R (R Z2111 u107 107) u109 109),Z3521,Z4072⟩⟩,⟨⟨(R u7 Z305 7),Z1370,Z2499,Z3841⟩,⟨Z603,Z1530,(R Z2804 u86 86),Z3943⟩,⟨(R (R Z825 u79 79) u112 112),Z1872,Z3220,Z4017⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),Z3595,Z4092⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4126 u109 109),Z88,Z88⟩,Z1184,Z2233,Z3670⟩,⟨(R u1 Z424 1),Z1425,(R Z2618 u59 59),Z3895⟩,⟨Z643,(R (R Z1657 u95 95) u128 128),Z2947,(R Z3965 u79 79)⟩,⟨Z935,(R u98 Z1948 98),Z3341,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z158,Z4144,Z158,Z158⟩,Z1235,(R (R Z2300 u47 47) u61 61),Z3745⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1468 u31 31),(R u120 Z2690 120),Z3912⟩,⟨Z720,(R u98 Z1732 98),Z2994,Z3983⟩,⟨Z970,(R u120 (R u103 Z2047 103) 120),Z3462,Z4058⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1299 18),Z2374,Z3800⟩,⟨(R (R Z560 u79 79) u107 107),Z1503,Z2736,(R Z3930 u109 109)⟩,⟨Z787,(R u34 Z1811 34),Z3117,Z4003⟩,⟨(R u82 Z1012 82),(R u34 Z2122 34),Z3559,Z4077⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R (R Z1392 u95 95) u123 123),Z2538,Z3854⟩,⟨Z614,(R (R Z1551 u86 86) u90 90),(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1894 103),(R (R Z3225 u125 125) u128 128),Z4021⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3614,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4114 u107 107) u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u55 Z1136 55),(R (R Z2195 u47 47) u59 59),Z3620⟩,⟨(R Z401 u71 71),Z1399,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨Z619,Z1623,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z3319,Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4132 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,Z2242,Z3716⟩,⟨(R u65 Z446 65),Z1430,(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),(R (R Z3971 u79 79) u109 109)⟩,⟨Z950,(R u111 (R u103 Z1989 103) 111),Z3417,Z4045⟩⟩,⟨⟨⟨Z186,Z4151,Z186,Z186⟩,Z1260,Z2332,Z3760⟩,⟨Z518,Z1478,Z2700,Z3918⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1740 98),(R Z3016 u90 90),Z3988⟩,⟨(R u18 Z983 18),Z2070,Z3489,Z4064⟩⟩,⟨⟨(R Z244 u71 71),(R u18 Z1308 18),(R (R Z2379 u109 109) u112 112),Z3823⟩,⟨Z588,Z1513,(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z795,(R u98 Z1827 98),(R Z3123 u128 128),Z4008⟩,⟨Z1063,(R u34 Z2134 34),Z3575,(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4118 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u55 (R u7 Z1148 7) 55),Z2226,Z3637⟩,⟨(R u1 Z408 1),Z1404,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨Z628,(R (R Z1631 u31 31) u64 64),Z2912,Z3958⟩,⟨(R u18 Z894 18),(R u34 Z1922 34),Z3325,Z4032⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4136 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1217 120),(R (R Z2271 u107 107) u112 112),Z3722⟩,⟨(R u65 Z452 65),Z1440,Z2647,Z3904⟩,⟨Z698,(R u98 (R u65 Z1695 65) 98),Z2971,(R Z3975 u79 79)⟩,⟨Z960,Z2026,Z3437,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4156,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1280,Z2341,Z3765⟩,⟨Z524,(R (R Z1495 u95 95) u125 125),Z2706,Z3922⟩,⟨Z780,(R Z1769 u39 39),(R (R Z3092 u59 59) u64 64),Z3992⟩,⟨(R u82 Z998 82),Z2086,Z3496,(R Z4069 u109 109)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1366 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3835⟩,⟨Z596,Z1520,(R u120 Z2782 120),(R Z3940 u79 79)⟩,⟨Z815,(R u98 Z1839 98),(R (R Z3199 u61 61) u64 64),Z4014⟩,⟨(R Z1070 u86 86),(R u98 Z2148 98),Z3591,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4123 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2230,Z3644⟩,⟨(R u1 Z417 1),Z1412,(R u55 Z2601 55),Z3878⟩,⟨Z633,(R (R Z1654 u95 95) u128 128),(R (R Z2935 u59 59) u61 61),(R Z3962 u79 79)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u98 Z1942 98),Z3335,Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1227 120),(R (R Z2297 u47 47) u61 61),Z3737⟩,⟨Z486,(R Z1446 u90 90),(R u120 Z2680 120),(R Z3909 u112 112)⟩,⟨Z716,(R u34 Z1719 34),Z2989,(R Z3980 u79 79)⟩,⟨Z964,(R u103 Z2041 103),Z3452,(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4161,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1290 18),Z2345,Z3789⟩,⟨Z531,Z1500,(R Z2725 u61 61),Z3926⟩,⟨Z784,(R u34 Z1800 34),(R Z3097 u64 64),(R Z3998 u109 109)⟩,⟨(R u82 Z1008 82),(R (R Z2112 u107 107) u109 109),Z3524,Z4073⟩⟩,⟨⟨(R u7 Z308 7),Z1381,Z2511,Z3842⟩,⟨Z604,Z1536,(R u63 (R u55 Z2817 55) 63),Z3944⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1875 u39 39),Z3221,Z4018⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3596,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4127 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,Z2235,Z3690⟩,⟨(R u1 Z426 1),Z1426,Z2623,Z3896⟩,⟨Z650,Z1659,Z2958,(R Z3966 u79 79)⟩,⟨Z938,(R u98 Z1949 98),Z3355,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4147,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1248,(R (R Z2302 u47 47) u61 61),Z3749⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),(R u120 Z2691 120),Z3913⟩,⟨Z721,(R u98 Z1735 98),Z2997,Z3984⟩,⟨(R u18 Z971 18),(R u120 Z2053 120),Z3463,Z4059⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1302 18),Z2375,Z3806⟩,⟨(R (R Z561 u79 79) u107 107),Z1504,Z2745,(R Z3931 u112 112)⟩,⟨Z789,(R u34 Z1812 34),(R (R Z3118 u123 123) u128 128),Z4004⟩,⟨Z1021,(R u34 Z2125 34),Z3560,Z4078⟩⟩,⟨⟨Z353,(R (R Z1393 u95 95) u123 123),Z2539,Z3858⟩,⟨Z615,(R (R Z1552 u86 86) u90 90),(R u120 Z2897 120),Z3948⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1903 u109 109),(R (R Z3226 u125 125) u128 128),(R Z4023 u107 107)⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3615,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4115 u107 107) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u55 (R u7 Z1139 7) 55),(R (R Z2196 u47 47) u59 59),Z3632⟩,⟨(R Z402 u71 71),Z1400,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨Z620,(R (R Z1628 u31 31) u64 64),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z3321,Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4133 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1214,Z2265,Z3718⟩,⟨(R u65 Z447 65),Z1437,(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z681,(R u98 (R u65 Z1689 65) 98),Z2965,(R (R Z3972 u79 79) u112 112)⟩,⟨Z951,(R u111 (R u103 Z1995 103) 111),Z3420,Z4047⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4152,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1273,Z2333,Z3762⟩,⟨Z519,Z1479,(R u55 Z2701 55),(R Z3919 u79 79)⟩,⟨Z777,(R u98 Z1742 98),(R Z3017 u90 90),Z3989⟩,⟨(R u18 Z985 18),Z2076,Z3491,Z4065⟩⟩,⟨⟨Z275,Z1341,Z2448,Z3824⟩,⟨Z590,Z1515,Z2753,Z3937⟩,⟨Z796,(R u98 Z1828 98),Z3177,Z4011⟩,⟨Z1064,(R u34 Z2135 34),Z3578,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4119 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,Z2227,Z3639⟩,⟨(R u1 Z411 1),Z1406,Z2594,Z3874⟩,⟨Z630,Z1643,Z2922,Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3327,Z4033⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4138 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1218 120),Z2281,Z3724⟩,⟨Z455,(R Z1442 u90 90),(R Z2670 u56 56),Z3905⟩,⟨Z700,(R u34 Z1714 34),Z2972,(R Z3976 u79 79)⟩,⟨Z961,Z2029,Z3439,Z4051⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4157,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1282 u90 90),Z2342,Z3767⟩,⟨Z525,(R (R Z1496 u95 95) u125 125),(R u55 Z2712 55),Z3923⟩,⟨Z781,(R u103 Z1778 103),(R (R Z3093 u59 59) u64 64),(R Z3995 u107 107)⟩,⟨(R u82 Z999 82),Z2088,Z3498,(R Z4070 u112 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1367 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3837⟩,⟨Z597,Z1525,Z2787,Z3941⟩,⟨Z817,(R u98 Z1841 98),(R (R Z3200 u61 61) u64 64),Z4015⟩,⟨(R Z1072 u86 86),(R u98 Z2151 98),Z3593,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4124 u109 109) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2231,Z3651⟩,⟨(R u1 Z421 1),Z1413,(R u55 Z2606 55),Z3879⟩,⟨Z634,(R (R Z1655 u95 95) u128 128),(R (R Z2938 u59 59) u61 61),(R Z3963 u79 79)⟩,⟨Z917,(R u98 Z1943 98),Z3337,Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1228 120),(R Z2298 u47 47),Z3739⟩,⟨Z498,Z1447,Z2681,Z3910⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),Z2990,Z3981⟩,⟨Z966,(R u120 (R u103 Z2043 103) 120),Z3456,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1293 18),Z2354,Z3794⟩,⟨Z541,Z1501,Z2732,Z3927⟩,⟨Z785,(R u34 Z1802 34),Z3111,(R Z3999 u112 112)⟩,⟨(R u82 Z1009 82),(R (R Z2116 u107 107) u109 109),Z3525,Z4074⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1389 u95 95) u123 123),Z2525,Z3848⟩,⟨Z610,Z1542,(R u63 (R u55 Z2821 55) 63),Z3945⟩,⟨(R (R Z828 u79 79) u112 112),(R u103 Z1881 103),Z3223,Z4019⟩,⟨(R u18 Z1087 18),(R u98 Z2158 98),Z3602,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4128 u109 109),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,Z2236,Z3691⟩,⟨(R u65 Z437 65),Z1427,Z2624,(R Z3897 u79 79)⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3967 u79 79)⟩,⟨Z940,(R u98 Z1950 98),Z3384,Z4042⟩⟩,⟨⟨⟨Z172,Z4148,Z172,Z172⟩,Z1251,Z2329,Z3756⟩,⟨Z513,(R (R Z1470 u31 31) u61 61),(R u120 Z2692 120),Z3915⟩,⟨Z722,(R u98 Z1736 98),Z3003,Z3985⟩,⟨(R u18 Z972 18),(R u120 Z2056 120),Z3465,Z4060⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R (R Z2376 u109 109) u112 112),Z3813⟩,⟨(R (R Z563 u79 79) u107 107),Z1507,(R (R Z2747 u119 119) u125 125),Z3932⟩,⟨Z790,(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),Z4005⟩,⟨Z1023,(R u34 Z2128 34),Z3561,(R Z4081 u107 107)⟩⟩,⟨⟨(R u7 Z360 7),Z1394,(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨Z616,Z1606,(R u120 Z2898 120),(R Z3950 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R (R Z3227 u125 125) u128 128),(R Z4024 u109 109)⟩,⟨Z1129,Z2174,Z3616,Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
