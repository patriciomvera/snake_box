import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 126458467762266) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 90673421238059478307651596) (lf 6241853525) (lf 3309867)) (node (lf 1466523) (lf 4094107701) (lf 53332555817045) (lf 3162467)) (node (lf 12550643867) (lf 1548349) (lf 15638257833) (lf 100065759117336)) (node (lf 1417385) (lf 1663051) (lf 68727597867093) (lf 11677728814))) (node (node (node (lf 109961364504713) (lf 16241279077) (lf 109961364504713) (lf 109961364504713)) (lf 3154468903) (lf 1761367) (lf 3211577)) (node (lf 30238650343447) (lf 31339772698647) (lf 121510666272924) (lf 3244399)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 129758144512202) (lf 100066027552796)) (node (lf 127005875364007) (lf 6241755149) (lf 1711436585662906428) (lf 126456051843126))) (node (node (lf 112161729937549) (lf 35737416605713) (lf 118211594469526) (lf 3195205)) (node (lf 14429905047) (lf 35737953558553) (lf 827491) (lf 3506553)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 876591) (lf 102265185058846)) (node (lf 15637749927) (lf 13557612686) (lf 3211529) (lf 12483264570))) (node (node (lf 44533509398537) (lf 11289920813158069854242) (lf 119311374647496) (lf 3424599)) (node (lf 7969714099905612644488) (lf 1531963) (lf 6912794663) (lf 100065222246416)) (node (lf 53330676293657) (lf 5973352521) (lf 1666395641519816786) (lf 524323)) (node (lf 129205167038635) (lf 12470512453668838203458) (lf 3490077) (lf 15704342595)))) (node (node (node (node (lf 1543626759) (lf 14630748250) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 6241820693) (lf 3522863)) (node (lf 1220629) (lf 7852171285) (lf 68725718605909) (lf 3359079)) (node (lf 14698143899) (lf 68723839311931) (lf 7315742795) (lf 117657945423896)) (node (lf 1876141) (lf 15772262603) (lf 134706483601589) (lf 128654538260526))) (node (node (node (lf 2885787659) (lf 1015909) (lf 2885787659) (lf 2885787659)) (lf 97318524510375) (lf 1540279456911474758) (lf 3440955)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 1585320401323098144) (lf 3359091)) (node (lf 8117414157133615890572) (lf 35738222010401) (lf 129207784521898) (lf 117658213859356)) (node (lf 126456052433063) (lf 15906480331) (lf 3195139) (lf 12214829110))) (node (node (lf 17043571204103) (lf 11879702701) (lf 53332287348809) (lf 3342661)) (node (lf 48932092846103) (lf 35737953542169) (lf 1876195) (lf 3375485)) (node (lf 35736342749209) (lf 125358554317000) (lf 1941713) (lf 119857371365406)) (node (lf 15637881001) (lf 1513254010118275088) (lf 3522833) (lf 786496))) (node (node (lf 97316511015049) (lf 133602945179827) (lf 1558296054712647754) (lf 3391835)) (node (lf 32437673631771) (lf 1414163272303001642) (lf 128108608413863) (lf 117657408552976)) (node (lf 88521357598865) (lf 5973286921) (lf 134706483716307) (lf 786467)) (node (lf 128654538801323) (lf 133605361361107) (lf 3440927) (lf 119861129461846)))) (node (node (node (node (lf 4764917767) (lf 15704342624) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 16443416787) (lf 3277107)) (node (lf 12147957909) (lf 16443154611) (lf 53332555767837) (lf 3342697)) (node (lf 1286173) (lf 68723570860061) (lf 7181459531) (lf 126454038577176)) (node (lf 30239724216359) (lf 1679437) (lf 1693419988130267192) (lf 102266795671606))) (node (node (node (lf 2885902347) (lf 15436021862) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 1540278906820018198) (lf 3350935)) (node (lf 10671562903) (lf 101167352135830) (lf 1859683) (lf 3539315)) (node (lf 1288047087694561294) (lf 1441187618644951072) (lf 68726792233005) (lf 126454307012636)) (node (lf 7046766631) (lf 15906480269) (lf 3293443) (lf 119859250413626))) (node (node (lf 9961448974183116652550) (lf 11879686289) (lf 66526426882073) (lf 3342667)) (node (lf 84628054252200188107194376) (lf 66524816023577) (lf 1892455) (lf 3473789)) (node (lf 53330676293663) (lf 15503794375) (lf 1908913) (lf 126454441230366)) (node (lf 32438747504683) (lf 14027399313) (lf 3211543) (lf 15704342592))) (node (node (lf 7674638256168252850312) (lf 12550856883) (lf 121510733439179) (lf 3244381)) (node (lf 50029859659787) (lf 103916399648939) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 88521156264080) (lf 15638012103) (lf 134156727894194) (lf 983075)) (node (lf 4094009387) (lf 14698602707) (lf 3178789) (lf 126458199326806)))) (node (node (node (node (lf 9740205152083120300038) (lf 15435874405) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288719403) (lf 16443482325) (lf 3408183)) (node (lf 117108525703317) (lf 12685058197) (lf 105180088500219139439820828) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 68723570810909) (lf 130307900334283) (lf 10201563160)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 68727329235005) (lf 119858981978166))) (node (node (node (lf 24740957921293) (lf 15704490090) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 972895731106496662) (lf 3506497)) (node (lf 118208171548823) (lf 1515577) (lf 133606435250403) (lf 3375481)) (node (lf 87971601793166) (lf 811075) (lf 130307900154029) (lf 10469998620)) (node (lf 7046897705) (lf 13624729743) (lf 3514795) (lf 126456320278586))) (node (node (lf 11745353871) (lf 63225610018867) (lf 66526963769369) (lf 3293523)) (node (lf 119309428007061) (lf 101717107974297) (lf 7047274535) (lf 83572547584016)) (node (lf 53328528777233) (lf 1646665) (lf 1990771) (lf 10604216350)) (node (lf 90068884478223274941366282) (lf 63228026200147) (lf 3522841) (lf 14362001475))) (node (node (lf 1728661) (lf 1482805) (lf 120960977617050) (lf 3440993)) (node (lf 10404369013426366930954) (lf 103366643826858) (lf 66527500755017) (lf 9664692240)) (node (lf 811043) (lf 15638143177) (lf 2007157) (lf 11677466670)) (node (lf 7315267629) (lf 1744981) (lf 3309861) (lf 14362312790))))) (node (node (node (node (node (lf 1006706695) (lf 128657491050586) (lf 1006706695) (lf 1006706695)) (lf 11879686315) (lf 7852466261) (lf 3326251)) (node (lf 1728667) (lf 3825639445) (lf 53332555817037) (lf 3228003)) (node (lf 14698127515) (lf 35738222026805) (lf 1049465172316979368) (lf 102264782405656)) (node (lf 1482921) (lf 58829979607051) (lf 68727597867061) (lf 11677769774))) (node (node (node (lf 109962438246537) (lf 16242221170) (lf 109962438246537) (lf 109962438246537)) (lf 3154468879) (lf 48934106587159) (lf 3277113)) (node (lf 47830836387863) (lf 30239992635415) (lf 121510263619740) (lf 3285391)) (node (lf 8117414157133615939732) (lf 103916332548268) (lf 129758144512170) (lf 102265050841116)) (node (lf 100067236446375) (lf 7315496973) (lf 1711436585126035516) (lf 128655075131446))) (node (node (lf 112161730035853) (lf 35737416572945) (lf 1777753) (lf 3227973)) (node (lf 118209782210711) (lf 66524816023607) (lf 860261) (lf 3539321)) (node (lf 35736342749213) (lf 1679561) (lf 843823) (lf 10603724830)) (node (lf 12416589993) (lf 1712209) (lf 3293449) (lf 548928))) (node (node (lf 82209907429036952849072140) (lf 11289920815357093109794) (lf 119311374549144) (lf 3490135)) (node (lf 7969822190145161576596) (lf 33539064487963) (lf 13208337187768711561254) (lf 102264245534736)) (node (lf 53330676293649) (lf 7047094345) (lf 1666395641519816754) (lf 548899)) (node (lf 129205167055019) (lf 120410953392339) (lf 3522845) (lf 16241279043)))) (node (node (node (node (lf 2617368583) (lf 827488) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 7852433429) (lf 3211569)) (node (lf 1243039680132481045) (lf 12416622771) (lf 68725718605901) (lf 3178857)) (node (lf 120409073901723) (lf 68723570860085) (lf 7315742763) (lf 119856968712216)) (node (lf 1876149) (lf 129207314784459) (lf 134705476960436) (lf 133052584837166))) (node (node (node (lf 1812062219) (lf 1876092) (lf 1812062219) (lf 1812062219)) (lf 97318524510351) (lf 12617969311018801217558) (lf 3506491)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 1585320401323032608) (lf 3391859)) (node (lf 1302559) (lf 1441187618913452080) (lf 1941613) (lf 119857237147676)) (node (lf 1384489) (lf 14832771277) (lf 3227907) (lf 12482773050))) (node (node (lf 25840603766799) (lf 97318524493969) (lf 66526963769431) (lf 3162439)) (node (lf 48932092846101) (lf 66524816023605) (lf 1908965) (lf 3391869)) (node (lf 53328528793625) (lf 1630279) (lf 1941681) (lf 10603986974)) (node (lf 15637749897) (lf 1712333) (lf 3178773) (lf 827456))) (node (node (lf 114909770817673) (lf 12550840499) (lf 1558296054712647706) (lf 3440987)) (node (lf 50029859676187) (lf 1414163272303001626) (lf 127008828350631) (lf 119856431841296)) (node (lf 88521223381137) (lf 7047028745) (lf 134706483716275) (lf 15435874339)) (node (lf 128655344107691) (lf 14698586323) (lf 3473695) (lf 14362083414)))) (node (node (node (node (lf 4765048839) (lf 16241279072) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488486540) (lf 14832836821) (lf 3309875)) (node (lf 14295441557) (lf 12685090997) (lf 68725987057741) (lf 3359083)) (node (lf 33537319477275) (lf 68723839311925) (lf 7181459499) (lf 128653061865496)) (node (lf 56628540153895) (lf 5436448843) (lf 1693419988130136120) (lf 12214337590))) (node (node (node (lf 5033385995) (lf 15436054630) (lf 5033385995) (lf 5033385995)) (lf 96768768688270) (lf 119311441748167) (lf 3375425)) (node (lf 12282175639) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 1288046537603203086) (lf 581699) (lf 13429720636300764741676) (lf 128653330300956)) (node (lf 3825606697) (lf 14027415751) (lf 3326211) (lf 12483035194))) (node (node (lf 96217938927759) (lf 11879653521) (lf 66526963769429) (lf 3244369)) (node (lf 88520954929289) (lf 94298575369917379513745432) (lf 7047274595) (lf 3506557)) (node (lf 35736342732825) (lf 127008023060679) (lf 15638077617) (lf 128653464518686)) (node (lf 58827831877675) (lf 1712273) (lf 3375385) (lf 16241279040))) (node (node (lf 1237141) (lf 133603213631667) (lf 121510733373595) (lf 3318163)) (node (lf 50031738740763) (lf 103916399583387) (lf 127558852591782) (lf 128652524994576)) (node (lf 319523) (lf 13490512009) (lf 134156727763122) (lf 1015843)) (node (lf 3020251149) (lf 16309215443) (lf 3195173) (lf 128657222615126)))) (node (node (node (node (lf 9740205152083657228297) (lf 15436914790) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 26941189316623) (lf 14832803989) (lf 3424567)) (node (lf 954862087519273109) (lf 16443220149) (lf 121510733455517) (lf 3342701)) (node (lf 103914654638229) (lf 68723570745373) (lf 130307900334251) (lf 86871887822876)) (node (lf 100617059377319) (lf 7315529805) (lf 68726792364093) (lf 12214599734))) (node (node (node (lf 42333143965709) (lf 16241328242) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622125) (lf 118761685926038) (lf 3522881)) (node (lf 118209782161559) (lf 35737953558581) (lf 128658297356515) (lf 3408249)) (node (lf 87971601760398) (lf 598083) (lf 15906480301) (lf 10603487262)) (node (lf 11879653543) (lf 13960298694) (lf 3547567) (lf 128655343566906))) (node (node (lf 95668115996815) (lf 63225878454323) (lf 66526426767385) (lf 3342675)) (node (lf 119309428072601) (lf 101717107875993) (lf 57731273252903) (lf 85771570872336)) (node (lf 53330676293661) (lf 5436416071) (lf 64329148555315) (lf 11677319203)) (node (lf 90068884532266470469812234) (lf 63228026216531) (lf 3244315) (lf 14630469699))) (node (node (lf 1269911) (lf 3825639475) (lf 120960977551514) (lf 3490145)) (node (lf 10671595675) (lf 103366643826842) (lf 66527500754985) (lf 85772107743256)) (node (lf 368681) (lf 14564270217) (lf 68727597867123) (lf 11677491246)) (node (lf 4094009357) (lf 5973385299) (lf 3326245) (lf 14630518874))))) (node (node (node (node (node (lf 1543577607) (lf 133055537627226) (lf 1543577607) (lf 1543577607)) (lf 12684992683) (lf 5973385237) (lf 3457325)) (node (lf 1728691) (lf 7852204085) (lf 68725987057755) (lf 3309923)) (node (lf 120409073885339) (lf 35738222026797) (lf 1925227) (lf 10201071640)) (node (lf 1876137) (lf 12175328511995280900106) (lf 112434528969722038816768052) (lf 15369355310))) (node (node (node (lf 109962438312073) (lf 983141) (lf 109962438312073) (lf 109962438312073)) (lf 3154436111) (lf 48934106488855) (lf 3359035)) (node (lf 47832447000599) (lf 1396146674501828646) (lf 53332555800657) (lf 3342703)) (node (lf 8117414157133615939724) (lf 103915929829532) (lf 1062978719843958954) (lf 10469507100)) (node (lf 126455515512999) (lf 14027432139) (lf 3162371) (lf 133053121708086))) (node (node (lf 1171471) (lf 11215841098488869093392) (lf 53332287348821) (lf 3260741)) (node (lf 1253401) (lf 66524279136297) (lf 893029) (lf 3187075)) (node (lf 53328528793629) (lf 1745097) (lf 201217742258222) (lf 10603749406)) (node (lf 11879653513) (lf 53331750395921) (lf 3244303) (lf 14362001472))) (node (node (lf 82209907429036952849072136) (lf 102816619602099) (lf 119311240331416) (lf 3539287)) (node (lf 7969822186296669536392) (lf 33539064422427) (lf 128108608643271) (lf 9664200720)) (node (lf 88521357631641) (lf 5436416009) (lf 1666395641519685682) (lf 14362001443)) (node (lf 102266259734699) (lf 133605092925651) (lf 3359007) (lf 983107)))) (node (node (node (node (lf 4764852231) (lf 1876064) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 14564368595) (lf 3162419)) (node (lf 1243039680132513813) (lf 12685058227) (lf 68725718605853) (lf 3211625)) (node (lf 14698373275) (lf 33539064438813) (lf 59930565173323) (lf 10201333784)) (node (lf 125356406571176) (lf 15772377291) (lf 66528305946681) (lf 11677925422))) (node (node (node (lf 2885804043) (lf 128658296356966) (lf 2885804043) (lf 2885804043)) (lf 97318524477583) (lf 1540279456911474710) (lf 3522875)) (node (lf 47832446984199) (lf 828762948696850582) (lf 1585320401054597152) (lf 3424627)) (node (lf 1288047087694594070) (lf 1441187618913452064) (lf 68726792478797) (lf 10469769244)) (node (lf 3288670247) (lf 15906513101) (lf 3260675) (lf 12482797626))) (node (node (lf 25840603750411) (lf 11879702697) (lf 53332287348761) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 35737953443865) (lf 1941733) (lf 3416479)) (node (lf 35736342749201) (lf 12027736542807803314182) (lf 15906513073) (lf 10604027934)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 3277077) (lf 1876032))) (node (node (lf 7674638247921714299016) (lf 133603213615283) (lf 1558296054712582170) (lf 3490139)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 127558852821190) (lf 9664462864)) (node (lf 88521290514576) (lf 14027399367) (lf 133605898215603) (lf 15704342563)) (node (lf 1417261) (lf 16309199059) (lf 3490079) (lf 14362124374)))) (node (node (node (node (lf 79187223900077411688054791) (lf 983136) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433647) (lf 16443449557) (lf 3326259)) (node (lf 12147990677) (lf 12416622741) (lf 53332555702301) (lf 3178861)) (node (lf 51131384569877) (lf 68723839311917) (lf 7181262891) (lf 133051108442136)) (node (lf 30239724199943) (lf 6241755211) (lf 1693419987324829752) (lf 12214362166))) (node (node (node (lf 5033517067) (lf 133056611369066) (lf 5033517067) (lf 5033517067)) (lf 96768768655502) (lf 119311441649815) (lf 3408193)) (node (lf 14429659287) (lf 101167352037526) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 88521357615247) (lf 614467) (lf 15906726093) (lf 133051376877596)) (node (lf 7046832169) (lf 14027415695) (lf 3350935) (lf 12483076154))) (node (node (lf 10671497359) (lf 1466419) (lf 66526426865689) (lf 3162451)) (node (lf 119307817394327) (lf 94300641405253634983526424) (lf 57731273482279) (lf 3539325)) (node (lf 53328528777241) (lf 15503909063) (lf 1712305) (lf 133051511095326)) (node (lf 58827831894059) (lf 1728595) (lf 3424537) (lf 983104))) (node (node (lf 1269909) (lf 16308953267) (lf 120960977617098) (lf 3375457)) (node (lf 50031738707979) (lf 102816351084699) (lf 127008761233574) (lf 133050571571216)) (node (lf 352291) (lf 14564335817) (lf 1099011914909499570) (lf 100067235512366)) (node (lf 7315234859) (lf 16309248211) (lf 3227941) (lf 133055269191766)))) (node (node (node (node (lf 92919001391241) (lf 15704342629) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 16443416725) (lf 3506487)) (node (lf 1237015) (lf 1499191) (lf 121510733389981) (lf 3162479)) (node (lf 121508719763613) (lf 95509714830349899516968988) (lf 130307900137643) (lf 10469269532)) (node (lf 127005338443943) (lf 5436448781) (lf 1711436585663037532) (lf 12214640694))) (node (node (node (lf 95118293082253) (lf 16241361010) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 972895731106496662) (lf 3547567)) (node (lf 12282224791) (lf 66524279136309) (lf 133056343867619) (lf 3424633)) (node (lf 87421510402190) (lf 630857) (lf 1067481769849749676) (lf 95668115193886)) (node (lf 12416524455) (lf 13960298638) (lf 3383707) (lf 133053390143546))) (node (node (lf 1187857) (lf 63225878470707) (lf 119311441764505) (lf 3359063)) (node (lf 119309428007049) (lf 101717040857256) (lf 6913024071) (lf 86871082516496)) (node (lf 35736342700049) (lf 5973286983) (lf 64329148424243) (lf 12214255651)) (node (lf 102816082665643) (lf 12470404365078758056002) (lf 3375389) (lf 786499))) (node (node (lf 1466519) (lf 4094074931) (lf 120410617757850) (lf 3514795)) (node (lf 102815008792731) (lf 103366643761306) (lf 13282128667113555558440) (lf 86871619387416)) (node (lf 434217) (lf 15638012041) (lf 66528306159701) (lf 117659421818926)) (node (lf 7315365933) (lf 6241820755) (lf 3309863) (lf 14630559834))))) (node (node (node (node (node (lf 2617319431) (lf 14630715482) (lf 2617319431) (lf 2617319431)) (lf 11611234445) (lf 7852499029) (lf 3359023)) (node (lf 945853788618670228) (lf 7852236853) (lf 53332555816989) (lf 3342691)) (node (lf 12550660251) (lf 35738222026781) (lf 7315742819) (lf 10201096216)) (node (lf 1482925) (lf 14698520779) (lf 112434676543674628493180980) (lf 126455514972206))) (node (node (node (lf 1006739467) (lf 1876088) (lf 1006739467) (lf 1006739467)) (lf 11142049619144025096206) (lf 47834326425623) (lf 3391803)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 1585320401323098192) (lf 3482023)) (node (lf 8117414155484147122316) (lf 35738222010417) (lf 129758144315562) (lf 10469531676)) (node (lf 126456052383911) (lf 14832738507) (lf 3187075) (lf 12214796342))) (node (node (lf 17043571204107) (lf 97318524526737) (lf 66526426882133) (lf 3293509)) (node (lf 31338296188951) (lf 66524279136281) (lf 958565) (lf 3219847)) (node (lf 18144022437905) (lf 1745101) (lf 1941737) (lf 117658348077086)) (node (lf 12416524425) (lf 53331750363153) (lf 3457297) (lf 14630469696))) (node (node (lf 79724190736521) (lf 12282405043) (lf 1794139) (lf 3359067)) (node (lf 1269787) (lf 32439015923739) (lf 128108608643239) (lf 9664225296)) (node (lf 88521357631633) (lf 7047159881) (lf 1666395090623021106) (lf 14630469667)) (node (lf 1053944579064430763) (lf 14430150867) (lf 3408159) (lf 1015875)))) (node (node (node (node (lf 2617434119) (lf 15435874400) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 14832804051) (lf 3195187)) (node (lf 10537345173) (lf 12148170901) (lf 68725987057749) (lf 3309929)) (node (lf 981886983952629915) (lf 68723570860077) (lf 59930564976683) (lf 15369175064)) (node (lf 1368103) (lf 128657491853515) (lf 1693419988130267224) (lf 11677958190))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 96218744414351) (lf 1540279456911376406) (lf 3309885)) (node (lf 10256777044238889312262) (lf 101167352135846) (lf 12986944727638820388896) (lf 3506547)) (node (lf 1288047087694594062) (lf 1441187618913386528) (lf 68726792478765) (lf 15369207836)) (node (lf 3825541159) (lf 15906611405) (lf 3285391) (lf 117660227125306))) (node (node (lf 25840603750407) (lf 11879702673) (lf 66526426882121) (lf 3162443)) (node (lf 84628054252200188107210760) (lf 66524816023593) (lf 2007269) (lf 3441021)) (node (lf 53328528793617) (lf 14430052551) (lf 1908945) (lf 15369224222)) (node (lf 1400875) (lf 1712329) (lf 3326229) (lf 15435874368))) (node (node (lf 7674638256168252850316) (lf 16308936883) (lf 1558295504352788506) (lf 3539291)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 127558852821158) (lf 15369109520)) (node (lf 88521290481808) (lf 14564270279) (lf 134156727894226) (lf 16241279011)) (node (lf 3288703019) (lf 133605361377491) (lf 3522847) (lf 15369683030)))) (node (node (node (node (lf 22541666230281) (lf 1015904) (lf 22541666230281) (lf 22541666230281)) (lf 26941189349415) (lf 14564368533) (lf 3359031)) (node (lf 99516339658901) (lf 16443187381) (lf 68725987057693) (lf 3244397)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 13355929156955920744490) (lf 10201530392)) (node (lf 56628540137479) (lf 7315497035) (lf 68727329366109) (lf 117659958689846))) (node (node (node (lf 15944059559947) (lf 15704457322) (lf 15944059559947) (lf 15944059559947)) (lf 96218677297294) (lf 118761685926086) (lf 3440961)) (node (lf 100615985504407) (lf 100617260679318) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 87971601793174) (lf 680003) (lf 15906726061) (lf 10469965852)) (node (lf 3825541129) (lf 14027382927) (lf 3449251) (lf 15369453626))) (node (node (lf 11745239183) (lf 32439284441139) (lf 66526963769417) (lf 3277139)) (node (lf 119307817394325) (lf 94300641436780481642561560) (lf 7047274567) (lf 3383707)) (node (lf 35736342732817) (lf 126458200129735) (lf 129757943038128) (lf 10604183582)) (node (lf 58827831861259) (lf 63227757764691) (lf 3490073) (lf 1015872))) (node (node (lf 1466517) (lf 16308986035) (lf 990912328639266970) (lf 3408225)) (node (lf 10404224882845128286218) (lf 846779546229620890) (lf 1908841) (lf 9664659472)) (node (lf 417827) (lf 14027399305) (lf 133605831098546) (lf 102266258800686)) (node (lf 3288702989) (lf 1089990970954121427) (lf 3260709) (lf 14362280022)))) (node (node (node (node (lf 110511187435657) (lf 15705350250) (lf 110511187435657) (lf 110511187435657)) (lf 3288719375) (lf 9003002018649834406036) (lf 3522871)) (node (lf 17044108140551) (lf 31339772796951) (lf 121510666338508) (lf 3211631)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 129207851638955) (lf 95667980976156)) (node (lf 127005875314855) (lf 7315628109) (lf 1711436585663037500) (lf 15369420854))) (node (node (node (lf 112710479126669) (lf 1015928) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 118761685827734) (lf 3178821)) (node (lf 14429708439) (lf 35737953558569) (lf 133056612303075) (lf 3449251)) (node (lf 1318945) (lf 696393) (lf 876647) (lf 100066161770526)) (node (lf 11342766217) (lf 13960265870) (lf 3522823) (lf 12483231802))) (node (node (lf 44533509398543) (lf 11289668611578937106466) (lf 119311441666201) (lf 3408215)) (node (lf 6789122479188201341064) (lf 101716906541208) (lf 6913024039) (lf 95667175669776)) (node (lf 53328528744465) (lf 7047028807) (lf 63228563054643) (lf 12482723875)) (node (lf 129204361732267) (lf 12470512451469814947906) (lf 3391773) (lf 15435874371))) (node (node (lf 1728663) (lf 7852171315) (lf 1810525) (lf 3539297)) (node (lf 120407194837147) (lf 102816283967642) (lf 15638257865) (lf 95667712540696)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 66528306159669) (lf 119858445107246)) (node (lf 7315234829) (lf 7852433491) (lf 3244331) (lf 15369715802))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef2420c3750691 0x1a22421c3c106da 0x1b5c2f246898dae 0x4b4422c6330bcb) (w 0x212622c8710908f 0xcba425c6d70c65 0x3cc096484d908a 0x21461e683bc909f)) (q (w 0x16ec31d485380ae 0x20c4424880e8c77 0xcc42dc86389093 0x1afc35e48558bda) (w 0x164442cc63710af 0x3cc3d9485b8662 0x217e25c84ec90bb 0x181a430c45f0691))) (q (q (w 0x1afc33c46078dae 0x12b4432c6bd10c7 0x12b2434c59310cf 0x179433a486b82a2) (w 0x21be36b86b890db 0x19d2438c2d10b25 0x1b5c31248738dae 0xbb443ac6750c4b)) (q (w 0x191c33985f890ef 0x21ee1a0887982fe 0x21f62c988590661 0x11d2437c86f0c2d) (w 0xae4158487f871a 0x220e1d288409103 0xf441a44885877e 0x9d415843cd879a)))) (q (q (q (w 0x16e436048878166 0x222e33a84ac9113 0x22361e0884306ad 0x4bc447c5bb0bdd) (w 0x73c291489181e6 0x22560f182369127 0x4e244bc2730561 0x2ac427489981f6)) (q (w 0x4ec03d81389137 0x227e04e82b0913b 0x4ba450c10908f1 0x22960a888a381e6) (w 0xaba442c8850781 0x229e0cf84f30392 0x22a60a8814d0dd9 0x17c4306c6c50c19))) (q (q (w 0x4f2455c17f04c2 0xb0c15248ad8186 0xdc42748502915f 0x22ce184832a9163) (w 0xd2245ac2970b15 0x22e61b688b78796 0x22ee0a580a10261 0x1cca45ec6250c65)) (q (w 0x220a45fc72b071a 0x1adc3214883881a 0x126624c83410ce2 0x4c2338c1a109dd) (w 0x19da460c32f108a 0x4da461c6cb0d9a 0x231639e877d0172 0x1dd2463c0590271))))) (q (q (q (q (w 0x16f436448c980b2 0x233633e867a9197 0x234625588cf8c72 0xaa42dbc5b70c35) (w 0x234e43684aa8c37 0x235636586cd0c69 0x1b5c33348d7865e 0x18aa46dc67511b3)) (q (w 0x1b3431348dd8b72 0x19b246fc5e70c4f 0x40c3d848dd91ba 0x236436448e18202) (w 0x2396468832e91c7 0x5fc2e686a30bed 0xd541dd408b8116 0x218622e886091cf))) (q (q (w 0x1e02474c8cf065d 0x1b5c30b48eb80b2 0x2226444859291db 0x18ca477c8590b25) (w 0x23ce15488f191da 0x187247ac25505d5 0x17b415488f78b72 0x23ee35f866091f3)) (q (w 0x23fe21788fd8bd2 0x1ae4480c6d70cb9 0x24162db85e89207 0x198a304c5bb0c11) (w 0xb0c3fb48899112 0xada483c7c50f2e 0x112c3d349098342 0x19d2485c79b0f2e)))) (q (q (q (w 0x1b34365490d9202 0x16e62dc85ec921f 0x1e6c3e482c31029 0x188436385f28bdb) (w 0x164119491182fe 0x98c2d786109227 0x1fbc0c645af8bee 0x245e31f8340922b)) (q (w 0x13f248cc82b0319 0x16d42fd491b8a86 0xa0c43c45b582fe 0x20417c45fb8682) (w 0x24760ee887985fa 0x4da48fc65d085d 0x248e08389218162 0x249626484cf0ae1))) (q (q (w 0x149a493c3f10875 0x16409e492983c6 0x24b625c85229257 0x197c497c6cd0cd1) (w 0x24ce25c85769263 0x11aa49ac34f077d 0x1404279493787b6 0x16c1df4939833a)) (q (w 0x24f647f81309277 0x8da49fc1a109e5 0xc1c39c49418342 0xc1c3de49438612) (w 0xc5c3c749458e6a 0xc5c41c49478e3e 0x215409849498e66 0x209448882d49297)))))) (q (q (q (q (q (w 0x1cb407587fa929b 0x1324267856e929f 0x77c29c852492a3 0x14ec2ab45258712) (w 0xf9c21d45398796 0x9c4158453b88ba 0x1e324aac0b312a7 0x20424abc77d0896)) (q (w 0x256e3c089598a82 0x1cb440b848d0ff5 0xf3c27f837e92bb 0x814108852686ff) (w 0x1a4e36b869292bf 0x1ab24b0c23f0661 0x258e31486ad8d7e 0x1aa24b2c3a5071d))) (q (q (w 0x25a631989678dae 0x2e44b5c165026d 0x25be46a832c92db 0x23542d049718b42) (w 0x1aac366861892e7 0x1aa24bbc2a512eb 0x219425746a99196 0x232e07d8136895f)) (q (w 0xefa4bcc6250d71 0x133429e497b8786 0xa2c14982fa8a7b 0x25fe48786ba92fb) (w 0xbaa4c0c6330659 0x16924c1c32d117a 0x42f889858d8a 0x13dc2c8498782fe)))) (q (q (q (w 0x262e2be85929313 0x1d5a4c6c4590b25 0x1b34355498f8af6 0x26461bd80228d57) (w 0x264e41b82c30fa1 0xab24c7c98f0eb1 0x1694000499584aa 0xdb41ab45a58b4e)) (q (w 0x265e2bd85648b4f 0x2666154886f0b29 0x8d44cdc20303d5 0x103c251499d846e) (w 0xb041618716933f 0x268e45e82ec9343 0x7563df81d50f19 0x26963ba82c30ef1))) (q (q (w 0x18b24d3c3cf0691 0x15ec2d045bb8b76 0x2636163898c8c5b 0x12f2257c459095e) (w 0x189436444bd8992 0x26ae24b859c9353 0xcc24d6c3170f91 0x21942ca49af8586)) (q (w 0x63c0e782369363 0x26d60f182329367 0x159a4dbc2c30e85 0xfc423e49b984ba) (w 0x23c415349bb821a 0x2d421c49bd865a 0x43423c443990c2 0x8141058232937f))))) (q (q (q (q (w 0x270e0dd82329383 0xefa4e2c25d05d5 0x1b1432a49c7879e 0x164a4e4c63f0cab) (w 0x1b1432749cb8af2 0x273608488068c9f 0x13c24e7c4f70b29 0x63c15449d189ee)) (q (w 0x275612a82b093a7 0x13b24ebc2c70fa9 0xd3c21f49d986a2 0x277614b82de93b7) (w 0xf024efc3ef08f9 0xd3c1a449e186aa 0x2796188872493c7 0xef24f3c4130691))) (q (q (w 0xd3c1dd49e980b2 0x27b61c3834893d7 0xb7a441c883087d 0x1b3432f49ef8302) (w 0x27ce228859293e3 0x6924fac0590781 0xadc0d2c2b1037a 0x16f436485a293ef)) (q (w 0x44c2863e8b7b 0x95c4c3463f8682 0x27e614d858a930b 0xbfa4fdc273056d) (w 0x3b439449fd84e6 0x132425d49ff8fd2 0x23a647484a88977 0xa4c0f081bd0319)))) (q (q (q (w 0xbec17f82b1056e 0xfbc21d4a0184e6 0x281620c856e9407 0xeea503c3e908f2) (w 0x16bc0bf4a09871a 0x282e47e842c8b5f 0x15cc21d84150b15 0xe8c0ff887a941b)) (q (w 0x168c16582cf0816 0xcb408b81190b42 0xe8e31985dd0d92 0x4b4507c86d0951) (w 0x11f41d384789423 0x2856051812c9427 0x12f250bc2730aed 0x99c1584a1989d6))) (q (q (w 0x287636685e69437 0x50c18b80eb0745 0x287e25c856e8747 0x4c2510c8df05d9) (w 0xcb2511c2a7120a 0x23bc1964a25862e 0x289e08582fa91df 0x16f623485bd0ccd)) (q (w 0x12b2514c3730049 0x19a2515c42f121a 0x11b44278669943a 0xca42c94a1d81e6) (w 0x21b425643298952 0x4b2517c12f145b 0x59c44e4a3181d2 0x28c22688fe9467))))))) (q (q (q (q (q (q (w 0xd542204a35942a 0x28e6242846c946f 0x155a4e1c9c3046d 0x28ee29b85230406) (w 0xca62bd83290b41 0x11ac51ec8db0951 0x29060e38022947f 0xe142d986310ca1)) (q (w 0x9cc3bb4a438002 0x291e0b4813a948b 0x15c2524c0b100aa 0x3fc09c4a4b84e6) (w 0x162429b818c949b 0x23de47b8662949f 0x29463bb830105f9 0xa9a529c255054d))) (q (q (w 0x295e0968a55920a 0x218e33088630951 0x19f430e84e10555 0x4c252cc0ab0cf6) (w 0x4b252dc42d11fa 0x23fc0964a2d945a 0x14042774a5d8156 0x1b5c48f4a5f833e)) (q (w 0x1de248fc67514b2 0x247c2544a5982c2 0x19241a0491f8156 0x4fc07186fe8c93) (w 0x12a421782b9018e 0x1aec33b865f0b26 0x12142ce86cb0d9a 0x15e420a841d0f1e)))) (q (q (q (w 0x1b2c4f8842e818f 0x1214063859d013a 0x164a4f8c5790f1e 0x6045274a61934a) (w 0x298e060843a949f 0x2ec37f4a65882a 0x299413a857294cf 0x164426c82a894cb)) (q (w 0x1b3435d8619134a 0x14ac242859d0d96 0x2742bc87870eea 0x105421d87810f1e) (w 0x12a4439861694d3 0x23542d14617854e 0xc240b0832d10e7 0x121413b87770ef2))) (q (q (w 0x1bfc163852b0f1e 0x29a42b9877508ba 0x29b61e184aa94d7 0x29ac537c07d0875) (w 0x29943c68a690ae6 0x1672532c7810efe 0x12142538a699186 0x1dda535c5790f1e)) (q (w 0x168c13b87790612 0x129c33d867d0da6 0xf0c295878f090a 0x255c535857312ae) (w 0xd5c1dd852b0786 0x29963bf8a650f02 0x29ae05281611455 0x198a538c13f026d))))) (q (q (q (q (w 0x21d425546638cfa 0x1064040857294e7 0x2996532847d08ea 0x31c26d84270555) (w 0x1f42c784690eea 0x1aec30c866704ea 0x1b2c36486cd0dae 0xe0429584850b3a)) (q (w 0x1e342bb82550af2 0x1e0428c856f0f1e 0x1e02063c77f0f0e 0x31e3be80c712ae) (w 0x31c213c08108f1 0x15dc20a841914de 0x31e53285190ade 0x136e33f863b1449))) (q (q (w 0x12a43bc89a50e3e 0x1b2e09b813f02ca 0xeea30fc63d0c3d 0x1b4c2d14a658786) (w 0xbaa53ac67b0cfa 0x13644574a778622 0x135c2174a798b2a 0x29f6431842e94f7)) (q (w 0x105453fc355086d 0x2a0606384b90ade 0xd2c3c0895713e1 0x293c0c6850109da) (w 0x14ac3bf8a810efa 0x15bc3c685890f0a 0x281a4f8c0c70972 0x12e42bb89f10102)))) (q (q (q (w 0x15439e40c7818e 0xd5c1dd49f18dbe 0x31c29a8348949f 0x48c38f40c78f0a) (w 0x4fc18080e70226 0x2a061f683488227 0x1aca541c0ab0259 0xd042c386470ce6)) (q (w 0x2a1e0e182b4950b 0x2a2633c88fb0859 0x13ba545c07f0561 0x190c1a04a8d833e) (w 0x2a3e14d82fa8c87 0x31c3c285351501 0xf0c1c08a4e818f 0x19ac25384691523))) (q (q (w 0x198436b86bf0cea 0x3cc236465d8cba 0x110405d84648daf 0x191c1a04a93886e) (w 0x15dc148858a8c8f 0x21942c74a958ade 0x5440b189f0952f 0x2a6605a86fe93e3)) (q (w 0x2a6e22184590876 0x21c38f80951419 0x39c075809d04ee 0x229409781310eee) (w 0x28043654a9d8f0a 0x155a500c785020e 0x7940c082030a06 0x2fc21d84651402)))))) (q (q (q (q (q (w 0x18f42f78a9d0e7a 0x27c454d84a90cfe 0x293c1de80450ef2 0x31c1c483cb0a4e) (w 0x12143c687850692 0x3ec38f45ef8f02 0x5440ad88c50e7a 0x1e3a462c421027e)) (q (w 0x61c50645ef8bde 0x434040807b03ca 0xe2c06385271426 0x17bc3bf87850692) (w 0x27264e483409403 0x28045274a0d87c2 0x1dfc1c584750756 0x17be3c283490bde))) (q (q (w 0xbba336c67d0cd9 0x199a500c4ab10ea 0x2ac15346679096 0xa9c21285949097) (w 0x4da212c775134a 0x247a54ec0fd00fa 0xf0c527491f82a2 0x1bfc17e8a6b0a3e)) (q (w 0x3f454e8165023a 0x9cc3ba891f0e7a 0x29ae12a877d0f0e 0x3cc254887505d5) (w 0x21d42534a9d82a2 0x293c0e783c305d2 0x3ec3654a9f8a4e 0x58453e46cb8162)))) (q (q (q (w 0x1b2c37f4aa1814a 0x9d43ba8aa10d97 0x1ddc1848a9d0e7a 0x1df423384a114d6) (w 0x29ae3c0848504aa 0x9cc3bb83091539 0x121412a891f0eea 0x136e26d84a8923f)) (q (w 0xd1c5358077083d 0x1e044ab87790bde 0x29ae2b9878d0ade 0x1b2c05281610c2d) (w 0x9d43bc8775134a 0x1e0412a877d0942 0x9cc07687768943 0x18742f18425022e))) (q (q (w 0x19fc33e863d0d82 0x56c25484d70cf6 0x121412a871f128e 0x135c4d844258ef2) (w 0x1bfc16881610952 0x107c04484250132 0x247c39e8a6b0942 0x1e0424289570ef2)) (q (w 0x1e1c3c685ef068e 0x1e3c2b9877d08ce 0x28e408985a0883f 0x19e433586cf0952) (w 0x9d44d24113890a 0x44c35f86bd0b26 0x15ac2908381084b 0x2a4425344a18af2))))) (q (q (q (q (w 0x15ae24286790226 0x2694158809d14f5 0x1af42c785930572 0x12842b586bf0cc2) (w 0x10643c7878112ae 0x31c20f8579083a 0x1df43c3878d0bde 0x1dd44d28a78883f)) (q (w 0x187413a84a18ef2 0x12a433d867d0d82 0x1cf452486df02c6 0x118c2428779123e) (w 0x1df43c3878d0f02 0x15cc3c782550886 0x107e2f7841f082a 0x2912231ca6f0ae5))) (q (q (w 0x187419684a10612 0x19ec33e86390d82 0x1de416881610952 0x118c22188610dfe) (w 0xd1c3c2857304aa 0x12143c3878d0bde 0x299a250c41f0f02 0x15ae3bc89a505a2)) (q (w 0xe041e189f10779 0x19e408984a70952 0x15ac2c986bd0d7e 0x106421d87791536) (w 0x12842bc8415083a 0x1e342f78781090a 0xcb2089c78f083e 0x12862ca841f90b2)))) (q (q (q (w 0x251c17a8a9f0eed 0x11fc24d852708fa 0x255c3bc887f071a 0x31c2b982550f02) (w 0x185e089877f0bde 0x185c330c41910fd 0x185e089877f0bde 0x185c43f841308c5)) (q (w 0x19842f781130efe 0x44e2f781130efe 0x118e178820503c9 0x12b22f7c3890691) (w 0x255c21246178786 0x1e342b785790aee 0x1e3c1c6877f14fe 0x15bc20a841d0832))) (q (q (w 0x31c25c85210702 0x1682212c7810226 0x10942f746619352 0x44c25c85210f0a) (w 0xb444774113818e 0x17be0df8024884b 0x22d233dc4cb1161 0x133c2c546bd899e)) (q (w 0x140e26585028b17 0x762365c41913f1 0x130c27e41d982ea 0x161e263858689fb) (w 0x76a1c2c3350709 0x131c2c241db82ea 0x98e0bb82628b0b 0x97a130c17704c1)))))))) (q (q (q (q (q (q (q (w 0x1314299425f82ee 0xf8619b83e08a67 0xf7a1eec33707b9 0x5cc0cc43df866e) (w 0xd36199834c8333 0x12ca25ac1790969 0x5e425b44b382f2 0x22c6261891a896f)) (q (w 0xdfa29dc0b50a75 0x5dc455437f86a2 0x22d63b8894c9157 0x248dc3351485) (w 0x16cc00045b18b62 0x16a62d480008b67 0x22d5c5ab0001 0x16fc00a40018b5a))) (q (q (w 0x16b62f8817e802b 0x5fa2dfc5f302fd 0x17dc0bf45f18bea 0x5fe2fc817e8be7) (w 0xd02100c6050401 0x19141a045f58c82 0x17de35085448683 0x15122fcc69f0a89)) (q (w 0x1a742a246058d4a 0x177e36685de8a8b 0x171a2eac6bf0ba9 0x1a9c10045c78d4e) (w 0x175e33e85d68403 0x17222f0c67d0bc1 0x18f42ec45c98c7a 0x178e31e85e28bb3)))) (q (q (q (w 0x1a0200ac63d0029 0x1b14325463d8d8a 0x151636285448c83 0x16a2307c6c70c1d) (w 0x1b1c2df45a98d8e 0x17d636385f48b7f 0x16aa322c6b70d05 0x1adc2f845ab8d6e)) (q (w 0x190e35b86428be3 0x17ca000c6a30001 0x1a8c1a045f38d46 0x170e33985c28683) (w 0x16c2325c6730cb1 0x19cc32345b18ce6 0x173e31885ce8c8f 0x1852301c6310c05))) (q (q (w 0x18c42d946158c62 0x12d619c84b48b67 0x12da259c3390965 0x130425a44b78672) (w 0x12ce26084b2896b 0x12fa25bc4c1096d 0x70433d44bf8992 0x196626786ca8c63)) (q (w 0xeea339c14b1469 0x14fc3c4467b8696 0x1a060768a768cfb 0xcb2341c9a90b3d) (w 0x13ec43d469d860e 0x1fc4fb469f89f2 0x1a8e10283248d43 0xbfc17d820503d1))))) (q (q (q (q (w 0x4ba353c0830d4b 0x16c430946b78cd2 0x164c481842c8c27 0x1b1629f87868d7f) (w 0xa9a363c8570b29 0x3ac54146cb8c3e 0x247e2078a048d9b 0x25362b884110aed)) (q (w 0xeea4d8c12f0e79 0x19a423749f9871e 0x28d618a85b4940b 0x1a1a521c3d5146d) (w 0xe044734a678b66 0x29de1ea857294d7 0x63c2794a7984aa 0x2a461a58a7b89ee))) (q (q (w 0xac254dc045025d 0x220254ec275017a 0x4143bb4a9f84aa 0x238c2354aa18612) (w 0x11ac498842c9547 0x2a961ed84510146 0x11aa35fc0a50d7d 0x2a8c2d046698cd2)) (q (w 0x1672551c31101da 0x243c23485610a1a 0x2a9e422832c8a1b 0xc5c46bc8d70b41) (w 0x55c554c57b091a 0x2ab6052842c9557 0x1afa44fc255113d 0x191c34746bf858e)))) (q (q (q (w 0x28c0a38a5a955f 0x191c34c4ab188a2 0x2ad60fe8ab38a66 0x16fc55bc68d09f9) (w 0x299e53384b29573 0x25ce512848d12e5 0x10a455dc4dd0ac1 0x2afe1c6847a957b)) (q (w 0x392560c07b0875 0xe5c48d4ac38046 0x2a8e2468aa2958b 0x167a563c2550ac5) (w 0xc244774ac9921e 0x2b36073847a9597 0x10ea567c0e71505 0x12342354ad187aa))) (q (q (w 0x2143504ad381d6 0x2b56356866a8d43 0xf7a56bc15b11d1 0x7bc17643df9392) (w 0x2b6e0dc84fc95b3 0x159a56ec0b90875 0xf542344adf8962 0x14841c0846895c3)) (q (w 0x2b8e08984b907aa 0x1bfa572c1610659 0x1fc21b48c5918a 0x14ca574c43f15cf) (w 0x2bae2ce85a103fa 0x13b234bc6970a65 0x1e3a1a9c35309fe 0x2312194c7790652)))))) (q (q (q (q (q (w 0x12fc27648c582c2 0x2bbe25c835295db 0x23143bc40c7818e 0x2bc625c8a94918b) (w 0x10a2579c4b90a41 0x2b6c2c94af587c2 0x17d43468adb8b1e 0x11e403f81368d1b)) (q (w 0x158425884ec95ef 0xf761ee856095f3 0x2bee29a838b0a41 0x2bac57ec33d15b5) (w 0x2bfe46184a895d7 0x233c2544b018b42 0x44a582c32d1607 0x2c1e3c28af1068a))) (q (q (w 0x25521eec9c907b9 0x7324e4c5930572 0x17f40cc41cd803a 0x13d41b884ee9613) (w 0x2c3654484a89617 0x162a587c30715ad 0x234c0964b118536 0x1dd416382a691a7)) (q (w 0x2c5604780869627 0xac258bc08308f5 0xf542144b198102 0xe8e24683a29637) (w 0x168258ec0850d4d 0x240458d4b1f8602 0x2c8613982ae9637 0xd22591c2b90659)))) (q (q (q (w 0x762592c49d0936 0x2bda2ffc5f10bfe 0x12aa57bc0ff02ce 0x2c9e24b831114ea) (w 0x251a594c1a309dd 0x1482550c32f1542 0xeac4204b2b8a6a 0x2c5c23a48418826)) (q (w 0x2cbe184832c965b 0xcba598c10308f1 0x28c5154b338612 0x9c415b4b358296) (w 0x2ce61c0846e966f 0x12b259dc30911d1 0x2840964b3d919e 0x2d061d58348967f))) (q (q (w 0xbea566c47f1599 0x9541524b4384e6 0x15bc0428570968b 0x12dc31e85ac968f) (w 0x19ee1c0867a9693 0x2d2e02a81670271 0x2364214867b08d1 0xd54276467b9202)) (q (w 0xeec1b78a4e969b 0x2d46206887e969f 0xd325a9c3871659 0x16cc48d864d067a) (w 0x11a423580110066 0x26c219ec42d0852 0xf5423e80e70212 0xef41a580450852))))) (q (q (q (q (w 0x2fc39e49b18776 0x9142df860a96ab 0x245c3278384848b 0x193e12185b48c17) (w 0x2d5e20c841110fd 0x182a556c44d1559 0x28cc36f4b598066 0x5440b1871f0e7a)) (q (w 0x1e3a519c9f102b6 0x2c9423d4aa19542 0x2740988b5496b7 0x11a41ea844116ab) (w 0x19d444788d916bb 0x1bfc52c84a90cfe 0xe041c4804510c2 0x1e141aa88e7077e))) (q (q (w 0x441a64b5f8886 0x10fa008c42d0852 0x2d8653f835500fe 0x2baa19ec3db0679) (w 0xd3c5744aeb8af6 0x24044b38abc95d3 0x2d462098b50957b 0x10fa5afcb5f16c1)) (q (w 0x2a6622184591532 0x1a5453f844315d5 0x15842a283d50d16 0x12c44b3890f10ae) (w 0x2d3433a86770cf2 0x2d7c1e1854f0956 0x15ec462850509a2 0x27542b145458f1e)))) (q (q (q (w 0xae42b589a50d2b 0x215c2c7859309a6 0x12a433a867912ce 0x27561c48b2a8ad7) (w 0x1bfc4ea853b0691 0x15ac221845915d2 0x15ec2a28787097a 0x1e143bf88c50f1e)) (q (w 0x15163c6878b0f02 0xd241f18b5114fd 0x1e1447383cb079e 0x7922b5c545071a) (w 0x148429482091376 0x15142b584bd071a 0x15ae51987788a8b 0xf6c33d86750952))) (q (q (w 0xe3458b887e918b 0x230e46185a095d7 0x1de44f889471601 0x2bac592878f0af6) (w 0xe341dd83bd06a2 0x1e2c3c288c50efe 0xb0c12f48c58efa 0x158c30783090626)) (q (w 0x12c42fc85a10b26 0x1e3c3bc85210af6 0xcf43bf838d0a92 0x23644b3890f10ae) (w 0x19d433b86791202 0x134446283c3094e 0x14143c5875b0ef6 0x1b24194460f8efa))))))) (q (q (q (q (q (q (w 0x2af4194c6750d72 0x1e1c1ed878f0af6 0x11f458d83288eb7 0xeec0f2834b021a) (w 0x14a4104877d0f16 0x14842a4838d0a42 0x12f43ad877f071a 0x15143be89570c1e)) (q (w 0x15163c6878b0f02 0xf8c307c0c1146d 0xde41c383490346 0x7043c28b6111ce) (w 0x1d6e049808687c7 0x2c943c789470c59 0x236457048c58f0a 0x68c19483471526))) (q (q (w 0x239c5358379071e 0x2d340e08a9916c2 0x1e043c6835509ea 0x13d42a783e30efe) (w 0x2be2535c355169a 0x10a42a78a938696 0x24044b3867b0af6 0x2af61ed83290f1e)) (q (w 0x163c432c8650951 0x13b41df84f713e2 0x251c470847895c3 0x243c2d088c50612) (w 0xf5451984a90cee 0x2b841a583510852 0x1e3c3bc89010af6 0xca655e877f0652)))) (q (q (q (w 0x16842c983271541 0x15ec1d9816308f6 0x1de427686df118a 0x153c1e983cf0f1e) (w 0x19e431d890f10ae 0xf0c253867f0cee 0x255c55e877f0652 0x1e343c08a6b0efa)) (q (w 0x1b143c58545097e 0xa9a194c5450f12 0x2ac09845458aba 0x251e1ed867a918b) (w 0x22aa519ca930851 0xe041de4a6b84f6 0x2a861a781129527 0x2af632386b30b09))) (q (q (w 0x128a570c3a713cd 0x11f41a183450206 0xfbc1c6811310fe 0x29862bc8a6095f3) (w 0x165258bc10d08f9 0x1dd44d288af14f6 0x29ee3bc825504e6 0x269416889c90dfd)) (q (w 0x1de42b985790b26 0x2c6e21385729393 0x2cae14384031579 0x1672531c3f314c5) (w 0x10da595c5a31656 0xfd458b4aa19542 0x21461c48850962f 0xe2408984330775))))) (q (q (q (q (w 0x2c7e2bc8b1e96bf 0xd245b1c40d0225 0x12e442f89d506a2 0xe241dd4b658f0a) (w 0x269a5b4c3cb16cf 0xf3c4f549a78796 0x2dae1f9843a93d7 0x19d41df89f10951)) (q (w 0x1974214867b0696 0x19763bf87790efa 0x28da4f8c38f11cd 0x1b145b6c0b507e6) (w 0xd1c5af84650f12 0x1dfa5afc3290686 0x2be40638aef15c6 0xfbc5aa8a36818f))) (q (q (w 0xefc02280c713e2 0xf9408940c786aa 0x2d72571c7850692 0x22141dd80450702) (w 0x1dfc571834506de 0x218437f8a5915f2 0x1e1c33e87810f0a 0x19d444788d9018e)) (q (w 0x1bfc52c84a90cfe 0x1e043c28b5f10c2 0x2c4a063c4430652 0x95451b809d0182) (w 0x187c2b785730976 0x19fc37f83e5082a 0x129c430834915c6 0x31c1e183cb079e)))) (q (q (q (w 0x1e3419487810f0a 0xd1c23040c78886 0x14ac2ab4a598686 0xc2411c8ae38b46) (w 0x9dc577c7771666 0x119c4fc84e50ef2 0x109c3bf4af98f1e 0x15bc2b98b0715f2)) (q (w 0x109e20a8413081a 0x2bbc1fa82771391 0xdbc5b289f90ef2 0xca4213846109fe) (w 0x1e340638a590f1e 0x19dc487867f0c76 0x1e04254867910ae 0x294419744278886))) (q (q (w 0x155c11c87791666 0xde454a85190a3e 0xf540738113068a 0xe343bf867b08da) (w 0x2364221878f0f0a 0x1e1c5a7867d0702 0x19fc33a863b084e 0x110c19487810952)) (q (w 0x1e02213c0c70efa 0x2d8c2304a518ad6 0x109e528842695f3 0xc242d1850b05d1) (w 0x294413b877694a3 0x15cc12a8779160f 0x10343c485bb121e 0x2be433f8677082a)))))) (q (q (q (q (q (w 0xf0c1e784a708c2 0x1e0422180c7084e 0x2a82063c78f0652 0x2d843c3867d07e6) (w 0x12e44ea8a80884f 0x1972550c1130f0a 0x255c5508a4f071a 0x2a0232ec11307aa)) (q (w 0x1e14089865d0796 0x197618485a08227 0x15cc4e485790eee 0x29443bb49c98ef2) (w 0x27264e4825514f6 0x187c3c787890ef2 0x19dc487867f0b76 0x293e254867910ae))) (q (q (w 0x29862b982b714c1 0x2745308255160d 0x285c3ba4a7b8ef2 0x95452888af0eee) (w 0x29ec0c784eb0aee 0x293c1a5842f0ef2 0x16ec30f878f0f12 0x243c33a89010cfe)) (q (w 0x12a433c88570cee 0xfa44f689b0949f 0x293c1ea867b0efe 0x19fc33a888f1202) (w 0x1df42b587850952 0x1e24362811312ae 0xe041e049ed8226 0x14fc4e487869503)))) (q (q (q (w 0x1dd24e4c3ed0ef2 0x9544578a51148a 0x29ec0c784eb129a 0xd2c217842907aa) (w 0xf2c1a487791392 0x19fc2dd861f0f0a 0x215c33b890f1202 0x19d429f87870cf2)) (q (w 0x1e244f683c3094e 0x255c3be878f0226 0x272627f89d88227 0x27f43ba49d98972) (w 0x4c445180ab0eee 0x291613b82fe93db 0xcb415c8a9d1349 0x1cf452287770612))) (q (q (w 0x39c54a851f13da 0x1dfc33d846d07aa 0xeec0228381071a 0x23643c78785077e) (w 0x1af4158467b8ef2 0x29824d2c2730ae6 0x2bbc4d281a904ee 0x10bc214809d07aa)) (q (w 0x276433d834b06e2 0x24041e783450f1e 0xfd44fc41a98ef2 0x14fc3c38351149e) (w 0x243c42b81a90f12 0x19dc33c863b111e 0x1df4254867f0cea 0x44c1e7834312ae))))) (q (q (q (q (w 0x1e04063856b084e 0xcf2063c78d0652 0x12a433a890111b2 0x6a635b846a8227) (w 0x15ca12fc61104bd 0x12b2194c2fb163e 0xf0c433433d8896 0xd5454c44278b1e)) (q (w 0x19ee1a5897a8ad7 0x79235bc47f15d5 0x219e29085290a6e 0x31c24286b70efd) (w 0x15ec213497b8f02 0x13d427b878d07c6 0x1dfc3628355169a 0x1e3c3c080c7090a))) (q (q (w 0x1e321f1c77d0f12 0x1df41f186c50ad6 0x1a321f1c7890f02 0x1ae4256858f06c6) (w 0xf5459844278cea 0x163c27b8a330ad7 0x39c1f584788d1b 0x13fc0228349025e)) (q (w 0x1e163c284ed077e 0x1e141a5856b0851 0x12b41e189b1070e 0x11fc34686c1119a) (w 0x12143bf84970e3e 0x109c4b389010bca 0x123c24984d10af6 0x1e0c3bd8781018e)))) (q (q (q (w 0x25ec25f83e30f1a 0x1e24362878b0f1e 0x10844ab878f12f6 0x1e044bd84bf07c6) (w 0x26f21f1c78f0f16 0x11e22b5c30904ba 0xf8c39e80ff07e2 0x1dfc23f84970e3e)) (q (w 0x1e04063878f090a 0xb4456587768d1b 0x5943bc86ff0d4e 0x159404e8255026e) (w 0x109c4808967085a 0x1e0c268878d0af6 0xf54346877d0ef6 0x3fc23d838d08f2))) (q (q (w 0xf8c39e877f08fe 0x124c24b871f0f16 0x1e3c0638485091e 0xe3433e44278f02) (w 0x125c38f80ff08f6 0x31c242877f08fe 0x255c213467d8f02 0x1cf4346867d0f0e)) (q (w 0xf8e3c0878f07c6 0xf8c213c3f51661 0x12143bf84970e3e 0x31c23f87810f1e) (w 0x19f6180832e87c7 0x1a36041807b146d 0x12b2353c1e50a45 0x190400846c5952e))))))))) (q (q (q (q (q (q (q (q (w 0x6ec0d146ff922e 0x1b7c57b873c8eef 0x11fc3bc816302a2 0x1dfc1f184970e3e) (w 0x1e04063878f090a 0xf8e1ed842c818f 0x23ba36fc3db0851 0xd2c36f473d8af6)) (q (w 0x9dc17d47818776 0x1e1605e81368f07 0x1e1e23489310861 0x288a3c4c8dd05d9) (w 0x19a4541478f8142 0x25ee24b8b0092af 0x269624b81591601 0x11aa4d8caff0b39))) (q (q (w 0x15ec46b49bd81da 0x1cfc058870091af 0x1e424ecc15102c2 0x1ea24f6c30105fa) (w 0xbf418088e9090a 0x293e2428b3a9467 0x32c20282830115 0x46408b81b303ee)) (q (w 0x18ec2f1832d065e 0x242a045c3070cfe 0x236423583d515ba 0x10142fd40cb8886) (w 0x45c0d981f7073a 0xcb419781f78232 0x3b406586330bba 0xd843ce875d0f2a)))) (q (q (q (w 0x1cfc4ec88ca8197 0x4fc0ad81510e42 0xcbc59989ec8507 0x177607d8920880b) (w 0x8fc3c945fb82ca 0x121423d879893b3 0x125c26d49ed88fe 0x195e32b83e089b7)) (q (w 0x124c2428a0d0dfd 0x12b42c0857b06c6 0x23342c985950952 0x18dc31c890110ae) (w 0x23a237fc3310c66 0x1c84506c317092e 0x1bfc16887010bf6 0x1e9c48589d90506))) (q (q (w 0x154370879b0f52 0x10843ce87950a86 0x1e4237fc7931192 0x2986180830905f6) (w 0xfc43cc848511d2 0x276451b8443010a 0x1b8405f8b610d1a 0x23242a187a100aa)) (q (w 0x1e6c3c987a90506 0x1e9a37fc6ff0f2e 0x2e43804a7b85a2 0x2a660f182fe952f) (w 0x2a8624288d11665 0x1e9c4858459152d 0x2b2e1278234952f 0x168a577c4870f35))))) (q (q (q (q (w 0x73c1194af78622 0x2c1e3ba8af985da 0x4fc31d8a7b0659 0x1e4418381690e02) (w 0x4ec3c981670e42 0x2c4e37086ff00f6 0x1e9a58fc3d3077d 0x2c4c33f84a908b2)) (q (w 0x4243cc8aef020e 0x5a4380879b027e 0x1ec09d81670e42 0x2c1a589c6e10dfe) (w 0x19fc11c89d90b76 0x276618384a9161e 0x2764065808b0955 0x1e643c88aef060e))) (q (q (w 0x424083872102e2 0x1bfc3ce875d01f6 0x2274589805d01ce 0x32e3cd87930dfe) (w 0x2cca4ecc2f50ae5 0x55c3c9487390e6 0x2c4c06580fb0e42 0x121445087988197)) (q (w 0x4f403f879b08fe 0x29f4577c6ff0196 0x113409c813f013a 0x1c043cd80bf0f2e) (w 0x1bfc065813d0162 0x1bfc1df834b0f52 0x15e432e879094fb 0x1e4c06585730652)))) (q (q (q (w 0x1e4c0658a608653 0x29862bd87a68cbb 0xca43d2865d0b42 0x1f45778677121e) (w 0x4fc09e84ad00fe 0x1e6c37f80cb0272 0x4f454b8a7d0786 0x32e3cd86ff0196)) (q (w 0x1ea2194c38d0f31 0x14f42ab40cb8196 0x11641688b048cbb 0x29f62a187a08dff) (w 0x16ca54bc5410f45 0xc4c1964aef81de 0xa142d04b078596 0x16b2142c313065a))) (q (q (w 0x2cca589c23b047a 0x27b259dc3091346 0x89a194c4850652 0x16940278131001e) (w 0xc5416780f10b5a 0xcbc198828508da 0x182444788d9121e 0x19fc33a86770c76)) (q (w 0x14ec4f1843e8c13 0x242c22c8701016a 0x278e3d3879f0886 0x73c30481e30ee9) (w 0x1cfc3ce875d0f2a 0xc243c88a330196 0x1e9c4f188e90952 0x1e641c483810652)))))) (q (q (q (q (q (w 0x1e92194c283071a 0xc042d0857b04ee 0x19dc48782fd05fe 0x1c04430843a8c13) (w 0x274054809f0f2e 0x2c4c2d2804f0262 0xa1430481e30eea 0x1d743ca879f0652)) (q (w 0x223c31d83890f3a 0x39c33b890f0cfe 0x1e4423483d501e2 0x23641c08a3901e6) (w 0x1cfc1c687990cea 0x1e9c3d487930196 0xca64f184a8813f 0xcb24f1c0f10b61))) (q (q (w 0x5fa164c3030592 0x214a4f6c23b047a 0xa3417f4a338712 0x1e825aac2fd169f) (w 0x6325aec7a30a7e 0x15ec2b04b5f8f3e 0x1e842138aec96c7 0xeec1c687a30a7e)) (q (w 0x121424b87990e42 0x11fc1ba836f06f2 0x8b43bb4aed8f52 0x155c28c83ba8eef) (w 0x1e8427984ed0eee 0xdbc1bc8375077e 0x9dc172879096cb 0x15cc09785170b46)))) (q (q (q (w 0x162c4478693121e 0x61c33f86750cee 0xfd43d4853d0952 0x1cfc370852b029e) (w 0x232402b83810aae 0xeec4fc80450eee 0x12fc2a08775110a 0x13cc2588b650f46)) (q (w 0xd0c221879f09da 0xdd41b78379068a 0x12a25b2c7a115da 0x1cfc370814f013e) (w 0x22141dd88c900ae 0xdbc1a284430f3e 0x14fc3d18aed06ea 0x1e6c5b285430eea))) (q (q (w 0x10542068b1a95db 0xd244fcc9f90826 0x12fc3bb85570752 0x2bb43cf84ed09e6) (w 0xefc1dd853f0f42 0x2db42304b658f46 0xd1c4fc4b6d88ca 0x90432749f996da)) (q (w 0x123c1e384050c92 0x12a443580e70926 0x223c4668b07025e 0x8bc36186c10c76) (w 0x12fc2bd84f50b1e 0x1e6c14189f90f4a 0x1d743ca87a90f26 0x11457684430f3a))))) (q (q (q (q (w 0x15c37088c90e7e 0x13dc2a08775077e 0x14fc3d08b650f4e 0x5b406f44058f46) (w 0x23262438a3e8c9f 0xbb23bbc777077d 0x2d9623c89f981ce 0x2db620a840d0add)) (q (w 0xca25b7c4850225 0x1e6c2428283013e 0xeec3cc87a90f26 0x2dc61a384051412) (w 0x10145b88b670691 0x18b2202caed0f3e 0x93c1194b718612 0x2dd60f182fc96e7))) (q (q (w 0x78c494854d0465 0x2dde25c8b6c8a9b 0x24a433f88910f21 0x1b840a78549095a) (w 0x1143cd83c300ae 0x24a41e9805a9253 0x21aa494c73f0782 0x1e4c0a78485013e)) (q (w 0xf0c1e986e10f52 0x1014221879b1252 0x22da435c0cb0e7e 0x1e7c2028aed16a2) (w 0xf6c505884e916f 0x22dc43587989253 0x1e9c2bd858e90d7 0x1e9425f84ed09ee)))) (q (q (q (w 0x22de3d1853f0f42 0x3cc36b851505dd 0x282e12482328a2b 0x95428a82770f21) (w 0x103420a88b70ae6 0x1e7c57683cb0692 0x215c3d484850b76 0x19fc33a88d90cf2)) (q (w 0x1b840a783c3095a 0x1e8c202879b07a6 0x27d228ac44310d6 0x119c28a873f071e) (w 0x1e8c1e585410eea 0x4f228ac40510d6 0x1ea25bcc1090162 0x19e442b8b1b116e))) (q (q (w 0x32c39f814f095a 0x1e6c22183d30dc2 0x103428a87990786 0x2bb41e58349082a) (w 0x1e7c202884110d6 0x270c0d38236880b 0x21ae24284a68a2b 0x22aa45bc02f1235)) (q (w 0xcb458dc1b303f2 0xc2459982eb0b46 0x2dee242828501e6 0x2dec5bec5591431) (w 0x15543c88521046a 0x1e741de854d0a92 0x18ec04f80cb0e7e 0x19dc487867f0b76))))))) (q (q (q (q (q (q (w 0x12143c982830952 0x78c304409f8f52 0x2294097879101ce 0x32c39f809f008a) (w 0x12a433f888f0f4e 0x1ea424287930506 0x1b7c5bb87a4813f 0x1e841aa879708c2)) (q (w 0x240404f87750a86 0x121414184a90cea 0x2bb422187a90f26 0x118204fc4050696) (w 0x2bb404f879916a2 0xd5425e8afa8a9b 0x2d441a484050a9a 0x1e7c576809f0f32))) (q (q (w 0x214c4d286e08a9b 0x15cc3ba83110af2 0x150c3d487210f22 0x1e84081810d0102) (w 0xe341aa83ef13be 0x2d441a4854d08c2 0x110c3cf809f0f32 0x27e3cd840515da)) (q (w 0x230a2a6c50b0b3d 0x1e9419486098af6 0xc243908573092e 0x1e4c08180810506) (w 0x1e4423c87a70f52 0xd2420a840d137e 0x1e6c576879f070e 0x104c2304329965a)))) (q (q (q (w 0x1e841aa8aed0652 0x101404f87a30a7e 0x1e4413b85728653 0x223c4a388a50f4a) (w 0x12a4022867f0cea 0x10341c78485077a 0x1ea43c98283082a 0x1cfc3cd846114b2)) (q (w 0x1e5c57684430196 0x1e8c29f87a106aa 0xca43cc8405013e 0x1e9448086de8507) (w 0x13ac435856f0cea 0xd2c2aa82350f52 0x1e6c20a840d0786 0x1e7c1db83cb0692))) (q (q (w 0x15043ba8aed0886 0x14fc3d083550f2e 0x1e64202809f0f46 0x28c49e409f8652) (w 0x27e04f82828653 0x1cf2141c19d09dd 0x39c59d44058612 0x1dd602c83be88c3)) (q (w 0x214e25488db08d1 0x230e23789310851 0x4a246dc0570469 0x69a092c12500ea) (w 0x67411841298382 0x48c1078040927b 0x3ac09749a58242 0x2dee1a8834895db))))) (q (q (q (q (w 0xeea5bfc3170e35 0x63c4cc4b81879e 0x2e0e27684f509ee 0x2e1605f81090279) (w 0xcc24d1c9a3065d 0x103c5a048f391e6 0xefa5a0c47d08f6 0x2e1e4fa896592ca)) (q (w 0x15da441c883077d 0x68415a4b8987de 0x23ce16088f29717 0x13b427a81c10345) (w 0x2e3e27d8986971b 0x13d25c8c0bf026d 0xdb45a04b9386aa 0x2e321b6c3c1077a))) (q (q (w 0x258c2b24b9586aa 0x159612e8564972f 0x206a5ccc25d0549 0x2e6e26484cb169a) (w 0xd544f08883146d 0x103421988849107 0x27861aa84f28867 0x2e7631988ed0549)) (q (w 0x2e7e1ea8255132d 0x4f25d0c23f1665 0x21c25d1c10900fe 0x2a4a438c57908a2) (w 0x25fc2cf4ba58786 0x2e9e0b486ec92ff 0xba25d4c07f0ae5 0xd5a5d5c2570616)))) (q (q (q (w 0x15e4477437186e2 0xdc01c8986975b 0x148c1d48528806f 0x261e055842c8073) (w 0x1f243a1814f0dc9 0x2ec624b84a8975f 0x7845d9c5370a45 0x288e0558a22976b)) (q (w 0x24825dbc5b10c01 0x1d3c0c649218212 0x25fe4bf85909773 0x1f345ddc1dd0319) (w 0x2efe3e6818c977b 0x2f062b8894d0d79 0x2f0e05881070279 0x2b7656e80db0275))) (q (q (w 0x11f25e2c8650b25 0xdcc2794bc7810a 0x12e427a4bc986fa 0x2f3625c84ee9797) (w 0x8c25e7c29305f1 0x13d25e8c1c3037a 0x270417e4bd38696 0xa2c5e74bd583ba)) (q (w 0x12142438738979f 0x2f6608387b297af 0x1bea56ec0b715b9 0x1c2a5edc73708b2) (w 0x1c8a5eec80708b2 0x2e425efc7b3090e 0x41c5c84be181f6 0x2f8e2bd8bc49723)))))) (q (q (q (q (q (w 0x20225f2c485147d 0x2f9e5eb872b092e 0x15fc3b9869f1065 0xbea5f4c4c30af6) (w 0x218c1f14beb80fa 0x2fb60f1852890c7 0x25725f7c57914ed 0x20c2b9495d97ce)) (q (w 0x2e741954bf18f06 0x9341248bb8973b 0x2fd60ef8bb297e7 0x9d4133818d097a) (w 0x6040f58bd097ef 0x2fee00f80e097f3 0x1d4a5fec94d0691 0x15043a94bff8a7e))) (q (q (w 0x300e08284789803 0x217a602c4850e91 0x219a1bcc37906de 0x113c5ac4c07833a) (w 0x10a4234846b088e 0x1674364890111b2 0x1d24093871b091a 0x1d343a283f50106)) (q (w 0x162c14d83d50e8e 0x2a5403c8b470af2 0x14ac1d783b10eb2 0xd1c1c8838915e6) (w 0x1d5c25c85050e9e 0x140460384ee8763 0x14a410482771772 0x163a5acc4b915e6)))) (q (q (q (w 0x1c6c27b868112f2 0x60410381271652 0x1d0412a81e508c6 0x2ee4280855688c7) (w 0x14742318bf517e6 0x63c457874288c7 0x140436a84ef0c3e 0x2ecc2958bb90b3a)) (q (w 0x121422584630a46 0x20439f82550e96 0x2d641d9827704ea 0x162420e87490eb2) (w 0xfb42b7887f0af2 0xec41a4891f129a 0xd541a887470eae 0xec61a584b90e9e))) (q (q (w 0xd22231c4510d7d 0xd2235fc53509fe 0x217c3a784ff16d2 0x12e41d88b470b12) (w 0x15c44a6858a92f3 0x12e44bc80851653 0x2fce13a8b8c96b3 0x77c5f98b590aed)) (q (w 0x13d40e089791772 0x25e61d8885f0972 0x1afc5dc826f1299 0x13d40e0874f1766) (w 0x25e429183b110be 0xe341de41c18972 0x1afe1ed87868763 0x25e622584510e19))))) (q (q (q (q (w 0x25e438b844d1029 0x1fac22c870896b3 0x301e22c86fc97e7 0x30265ac8bf30fed) (w 0x204a605c6a90b3d 0xaba606c715089a 0x304615a8c0f80fa 0x210a609c1c10ea9)) (q (w 0x2cfa60ac343071e 0x11e44ae4b3f8282 0x180c3284c1788fe 0x30661b980228ca3) (w 0x22a436e81630e95 0xe941d685268dbb 0xc1c0ad88e4875b 0x1b7636e8bae9153))) (q (q (w 0x2a52472c97917e5 0xcdc1ef497992a2 0x2a562638abc87bf 0x182a55ec44d1669) (w 0x56c506460b866a 0x1a7e261869e941b 0x2fc259ac57d17d1 0x58437f4baf84ee)) (q (w 0x2e1e02c8b868dff 0x142045c0ed0115 0x632028c5ab0b8a 0xc5c4b845c58f6e) (w 0x1b7c2bd888897d3 0x2fc623f84789113 0x4a25f9c38d06d9 0x169c4fa44e989d2)))) (q (q (q (w 0xa3415845a793d2 0x15e41ea85749837 0x307607d87848aeb 0x2f460fc275056d) (w 0xd2c1c088c29843 0x5543924c23877a 0x13dc1a5893e984b 0x16fc31082d2984f)) (q (w 0x2f458c878485a7 0x188605b81368b7f 0x632614c3110c59 0x2f458c4c2b904e) (w 0x30be05e892b185b 0x30c63fa857b0ff1 0x1652619c1e310f1 0x77c118486590ca))) (q (q (w 0x14f61d4853c986b 0x238e56988e30b41 0xefa036c05700d9 0xbea569c2350c62) (w 0x2ec1584c3780f6 0x30ee1398bc09873 0x20aa61ec3db0ac1 0x63441388230af6)) (q (w 0x3106264818c987f 0x201a621c2650319 0xbea622c737091a 0x15ba5e3c10d178e) (w 0x9cc17c4c4787de 0xbde08082f69893 0x10ec220836f13cd 0x313622883e29897)))))))) (q (q (q (q (q (q (q (w 0xac24e8c34b13a1 0x6841574c4f8182 0x2fc61ea8bf098a3 0xac415a819f1885) (w 0x1aa6354862c98a7 0x2fbe2358bef0b41 0x1d4a304c6090951 0x26620e0c7550382)) (q (w 0x26661638451014a 0x158a62ac25d054d 0x2f446204c0b9816 0x2a3c5254c57979e) (w 0x2c7658e8572951f 0x39c1ea8b9705dd 0x21ea5cbc47b08ea 0x1504416487b836e))) (q (q (w 0x3a43954c598a86 0x317635685e898b7 0x8c262dc0f318b5 0x1c2262fc18f039e) (w 0x1c6a630c0ab0142 0x1c8a631c0ed01e6 0x28c3cb4c6581d6 0x129a630cc610e02)) (q (w 0x20340c64c6788b2 0x31ae40d818c98d3 0xfbc5098c4b08f1 0x31be05582a898db) (w 0xfd417f851f142d 0x1af2638c10d162e 0x155a639c573082a 0x5241964c7587a6)))) (q (q (q (w 0x152c2914c778582 0xbac01881d898f3 0x2ea41584c7b85d2 0x1f45d44c7d84ea) (w 0x31fe2a1880e9753 0x320611f804b1295 0x14ca2b2c3db0ac9 0x180e0ec86030d36)) (q (w 0x88401881f5073e 0x1b2417582e90b42 0x302c35889670b76 0x1ad2605c3090ac6) (w 0x9fc13085850c2a 0xc5c24688e28b0b 0x320e139857291c7 0x27ba642c08514dd))) (q (q (w 0x1e2423649ef830e 0x321e04680d08f13 0x1df2644c9c3018d 0x5944634c8b8a82) (w 0x1a6634c8532991b 0xef4569851d18e9 0x2b4e1e980570466 0x9542bc85711861)) (q (w 0x90c56986e8991f 0x4ea648c2390f8a 0x160c5a44c9380b2 0x30cc3d74b498af6) (w 0x1fe464ac3010612 0xf142554c978f8a 0x1b4c0bf88cd0c8e 0x114c4b885a10596))))) (q (q (q (q (w 0x2c1a64cc16308ae 0x2acc0bf859f11aa 0x2d2464c84930c8e 0x2b4c37481630482) (w 0x1fe43b287ed0fb2 0x1fcc11c8c970f8a 0x1fdc3f5845708a6 0x168c0fc8b489933)) (q (w 0x324464c4c9b8b42 0x32663f985430efa 0x326c64ec48f0c8d 0xf141e3890f02fe) (w 0x23bc36286bb0596 0x58c1208b490b1e 0x1f642698ad30dd2 0x1fac3fb87650fda))) (q (q (w 0x8e464b87c50ff2 0x1fcc2a1877d1922 0x326e1688ae49923 0x1e5a648cc991921) (w 0x15c412a8269173a 0x137c2c885791862 0x634195863710ae 0x1fbc0d584fb059e)) (q (w 0x168a64cc7f70962 0x1a1432384930a62 0x114c2bd8b49096e 0xe343f444b788ae) (w 0x14ac2428521193f 0x328e2cf85a11943 0xcbc31a890f096e 0x1f6456986e902c6)))) (q (q (q (w 0x1fac3fb87650fda 0x1fcc64b87c50ff2 0x1f1464b8c990962 0x1fcc2588bf51922) (w 0x1b5c64687469933 0xec43f489ff090a 0x2cec31980e711b2 0x1ebc0b183811666)) (q (w 0x8ac0f186e90a42 0x93c2a58555039e 0x12c46048c9918f2 0x1f143fc87eb0fe6) (w 0x40c23d4c999922 0x11fc24287e9071a 0x2b4c374816311d2 0x1fac3e28a0d0e52))) (q (q (w 0x327a652cc970ff2 0x14843d78163149e 0x93c2a581e30dd2 0x12c464c8ca518f2) (w 0x1f143fc87eb0fe6 0x98c5ce4c919922 0x95413c8b289933 0x28d264fcb9d1932)) (q (w 0x150c3be4a358626 0x21641954c919922 0x14c44e48598b2a 0x5440b187470dd2) (w 0x2fac09b4ca5827e 0x292c6184ca781fa 0x329c3944ca98af2 0x4fc0a8815b0e8e)))))) (q (q (q (q (q (w 0x1ebc19583310602 0x14fc648432b9166 0x124c24786489923 0x32b65e082ae9957) (w 0x30ec50b807f112d 0x32762498c9c942f 0x15ec3168ca10b3d 0x6ac13489149943)) (q (w 0x2ecc45785b50f2e 0xba40e7822103a2 0x15e42c1857104aa 0x328c18487650fda) (w 0x1fdc2fb8ca10fea 0x18d44768625121e 0x1a1c3f984b10c66 0x1fac64884b30c8a))) (q (q (w 0x24843f44bb38612 0x241a657c5a1090a 0x56c3a38729183a 0xcac599813f02a2) (w 0x1e5a658c7eb1766 0x32c43d74cb3983a 0x30c42bd8c9e9963 0x6842cf8797120e)) (q (w 0x8c43fb852b031e 0x12c40f1852318f2 0x1a1c30a87f30fe2 0x32c41708c910966) (w 0x12dc27b8858993f 0x32640c7819109de 0x160c6548797120e 0x12c43b287ed0fb2)))) (q (q (q (w 0x12cc34386150fe2 0x32c417087eb1922 0x328c3fb8c9f0efa 0x1fcc25887f71942) (w 0x12de31a890f0fd6 0x54430ac9230e8d 0x16741cd84ab027e 0x114c22b8c9d0c8e)) (q (w 0x1fb43ec85931812 0x22ba42cc7f70fd6 0x15c43cb82550322 0x21642bc8c311952) (w 0x23b434287f7059e 0x215c31a890f0c66 0x1df431c88cd0c6e 0x1fcc65884b1192a))) (q (q (w 0x1a1c3f683150b6a 0xc4c3b28c910966 0x185438444b7896e 0x185609f816102a2) (w 0x1e5c42cc9550e11 0xc542da82bf059a 0xcac15c832f0626 0x326630a87650fda)) (q (w 0x1a1c3f58cb1096e 0x17da25bcc910966 0x17de64884b30c8a 0x23bc2c8845709f9) (w 0x8ec5898b490596 0x1d943f685f7047a 0x3244259863d0d16 0x18543fb863710ae))))) (q (q (q (q (w 0x2ecc3d784b70fd6 0xc4c589877c8bef 0x1d943f685f7192e 0x3244259863d0fe6) (w 0x303c5c545f7896e 0xae448386458342 0x1fac652832d0d17 0x17dc18487f10efa)) (q (w 0x8744574bb39922 0x32cc36a82570c3e 0x1c243a38729195e 0x1fac64d815102b6) (w 0x2c4c5a48b07027e 0x1fdc5d9823d0476 0x18f43b287ed0612 0x17dc25b8c910966))) (q (q (w 0xcb40d089069693 0x1df40f18c970462 0x1fdc30a8b071626 0x17dc5a487af0fd6) (w 0x1fcc3f887650fda 0x8e464884b30c7a 0x9d465644b7896e 0x32443f884b10342)) (q (w 0x1d1c65987288bef 0xba4647859e9693 0xc2425885130a0e 0x1fdc31a890f0c4a) (w 0x15c25d9c4b70c66 0x167c2bc8c3104ee 0x18d448784b10a0e 0x2ecc3d784b70fee)))) (q (q (q (w 0x4145038348981f 0x63c3f483911616 0x115c45784690c8e 0x12a412a83d50d0a) (w 0x15c42b784b50f2e 0x15ec2c08ca90b32 0x1fb43ec85791862 0x32443f884b10fde)) (q (w 0x323e30a83170e52 0x414601808505f5 0x167423f84850fd2 0x1fac2888507191e) (w 0x18d448788d911da 0x18cc3fb8639119a 0xc045d987af096e 0x2ece60783170e52))) (q (q (w 0x4fc0a8815b1691 0x22cc59982c31693 0x17dc483832c981f 0x18f4589877d194a) (w 0x30c42bd8583096a 0x1fdc64887650fda 0xae46288906896b 0x167a2fbcca5065a)) (q (w 0x303c25a84b70a0e 0x1ebc18487eb0fee 0x9542fb44b59766 0x1504289877d05d2) (w 0x1fac25a86d50b76 0x32443f887af0612 0x241a25acbb3096e 0xcb438482b912aa))))))) (q (q (q (q (q (q (w 0x1fac30a85079936 0x144e25a8bb30fee 0xae448382d110b1 0xa0e280828290b3) (w 0x4045d9c26b05f5 0x7741418915181f 0x1fc42588c8f90f2 0xc5c3948c8b1922)) (q (w 0x12dc25a85130602 0x12de0078198896b 0x16d225ac4b50ff1 0x1f12289c2c5057a) (w 0x3f45a544b5896a 0x2afe0828abe9923 0x2cdc64fc07b1531 0x21fc3f44ca184e2))) (q (q (w 0x1ca2651c47f090a 0x121424b87e9157e 0x73c1774ca988fe 0x32be04e82b6995b) (w 0xc0415c8c37112d 0x225e139832f0662 0x3282658c3f5137d 0x225c4834ca18342)) (q (w 0x4e244bc7c50662 0x2cc3844cb380a6 0x109c3944cb59716 0x11fc24284970fd2) (w 0x31f265cc5a3196f 0x2c8265dc5a10af2 0x32f615c89070342 0xc5c17d81010e51)))) (q (q (q (w 0x2d2c3a34cbf8602 0x1e2407389ff01e6 0xf5465149ff8fd2 0x1fd461885610b42) (w 0x1fdc3fc87eb096a 0x33061ef84689947 0x12141cd845308ae 0xe343f48aa1149e)) (q (w 0x1fb429585210702 0x18cc46c87f70fd6 0x2a863e287f91666 0x330e2cf8579168d) (w 0x18d448783091542 0x1fac65287f91666 0x2302662c5590f8a 0xba43a38255195e))) (q (q (w 0x8d40e7804500b2 0x18cc31283090462 0x1fac65287f91666 0x7b46204caf8f8a) (w 0x115c1cd82d91566 0x12ac65d87090b02 0x32dc37f85a10952 0x1fdc3fc87ed0fb2)) (q (w 0x1f143f58ca50a0a 0xa5c5d44cbb8336 0x245413482af056e 0x32ec657824d0492) (w 0x18e44668ca3198a 0x18cc4b38635121e 0x32943fc83091666 0x11f2657c7c50fd6))))) (q (q (q (q (w 0x22943f48cbb87ea 0x16459d874701ce 0x8d40e7851f008a 0x2ccc31985e50462) (w 0x1f143f58ca50ff2 0x1fa40798746998f 0x39c5d483f51256 0x33240fa8b3a9993)) (q (w 0x115c1cd85731566 0x12a425585790b02 0x245465b826f0b42 0x1f64663824d0492) (w 0xc2428287f70fda 0x18e44668635121e 0x1fac65287f91666 0x9340d34cc78f8a))) (q (q (w 0x155c65b8a6c9997 0x332c3fc87eb0252 0x12e42958caf198e 0x18e44668ca3198a) (w 0x18cc4b38635121e 0x32943fc83091666 0x328c65c87c50fd6 0x18cc31a8967121e)) (q (w 0x32943fc83091666 0x1fa2536c7c50fd6 0x149c1c0838d1982 0x32be3f6852b0736) (w 0x115c6578c970b45 0x32a425484ab08a6 0x1fac65287f70ff2 0x243c46681e30f8a)))) (q (q (q (w 0x18cc31a863911b2 0x1f143f58ca5112e 0x225e2ac8a6d0f5e 0xc044b38ac705f1) (w 0x241c19589710c66 0x329425a8ca91942 0x1ebc0f187c50fd6 0x1fd43fb8c3114da)) (q (w 0x2b1e44b84bd0ff2 0xcbc2958ac90c69 0x30c45638c950a46 0x29b43d781e3112e) (w 0x1f143fc87eb194a 0x150c3f848978fee 0x225c3be84b914db 0x18d44878cc2958f))) (q (q (w 0xc242ac8b331542 0x2272550c7f90f8a 0x32563a38ac980aa 0x4fc0b181510dd2) (w 0x2b1c3e287eb1542 0x225c536877c9543 0xd2413b894c995f 0x60c0d14b0b9616)) (q (w 0x63c15282551652 0x1fbc4ea8a171616 0x18cc4768797112e 0x1ebc50b89070656) (w 0x1fac3e28ac71542 0x328a0d1ccaf0ff2 0x18cc31a8967121e 0x1f141848b33112f)))))) (q (q (q (w 0x302c5ce4aa18ff2 0x2a845a482c304ba 0x1f143f584b50612 0x1fd43fb8c310a0a) (w 0x25c2550c7f90346 0x1f1430a87f9197e 0x1fdc3e288590fd6 0x2b1e3fc87eb1952)) (q (w 0x167434d839b0a65 0x23343648c990956 0x1ac435789670c76 0x1f1430a85050ff2) (w 0x95456345338fd6 0x235c18a85330ac6 0x1fdc61884b51952 0x18543fc81a30fea))) (q (q (w 0x1fac3e28aa10f5e 0x1fcc29f87f08347 0xbb234dc1a30a67 0x15e428585731992) (w 0x1fac65b85a10b46 0x2a863fc87c50612 0x2a8465b825514a1 0x243c3e287f90fd6)) (w 0x294631986350c4a 0x1fcc3f58ca51666 0x1ebc3fc87c50346 0x1543)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(8,103375185313602399407587400),(10,130868802688602808906743815),(27,2028404384167864260245419238465542),(28,129207784546474),(40,19948973277227347091734534),(54,7674638264414590042248),(69,58654213782778251633642296189116481565),(79,14564114486),(99,1425454),(101,12215115830),(137,156547503123621811077211596800598703620128),(146,990895282853224588),(148,128108541165735),(191,14905419600110310195234),(204,10847144907794660253702),(209,129206978265136),(210,8486326530506415726742),(212,27808651527870649867649038),(224,1040418382992457758),(230,70124486732194071539032209),(234,837765196256469035),(236,10994736874783114616842),(237,10994736881380184383498),(251,212523165492200682788326650029407069528578917757329434),(256,128452353101016640017219596),(290,247603725700719154157431570448),(303,1801471740409708595),(304,1378164161762459699),(305,1378164162030895155),(321,127008761045161),(322,114859759342597481028821024),(356,11806208973589042167833),(361,2028399433919380983149711151349784),(379,846779546229620893),(404,26599578080260235488075790),(405,792346307286115673470891655216),(414,12987052816778589241376),(416,14794739153262386675778),(422,1468229558448218118),(425,127008761372873),(438,1026941125120966798),(440,128108541427911),(444,1094503917571219657),(447,127008090169480),(450,1486246156249423882),(465,560806112327559904653583697038207839625245),(470,129206643695786),(472,129207314808974),(486,125358554357905),(494,503637179181652529255754080857739783372866),(495,34458075595187426402336840),(496,1522279352254496851),(497,12618090910408166268950),(514,309521584070535900715809177632),(527,1697892797673570336),(530,36574286084320138514137113),(531,133605428519069),(537,1026940026482221198),(540,8412683686993852940441),(560,46850487488851722501439520),(561,4464634531228745654297),(588,2028478672963555933725056765018140),(592,36573843362462369485094944),(599,299616551934913576221182001177),(601,194620672491619),(602,14362107990),(603,10847144907794660253719),(605,15705358563),(606,16242229475),(607,16242262243),(621,37782510927659966457446429),(628,128106460790951),(638,1621353597059530792),(641,128108541313192),(643,6490900968027095294366976083197984),(646,69293514628534381390676508779802746962),(649,123617129618052973334986786),(650,1035927981598785678),(658,1058470171004756141),(665,128658297241686),(668,127557107581101),(669,14430150809),(670,130307833028780),(674,93696068076206599713513494),(678,14020088509751536091179),(690,111829918476942290041921591),(693,309519768837001462063827255318),(698,1094498966211305555),(706,4427745561524495106099),(707,13724936101522781667380),(709,16443408564),(722,1751936541212622854),(723,1035945575596810399),(724,1769950939722104838),(725,1787965338231586822),(726,14315123789751604543522),(727,282280554242613596177798856738),(728,1823994135250550790),(729,1842008533760032774),(730,15089887040847405711394),(731,3449143),(732,3514655),(733,3547451),(734,37782916774058281973399612),(735,101167351988383),(737,3318025),(738,837768498281513018),(739,3481873),(740,3547409),(743,3350805),(746,3449113),(747,3514649),(748,3547417),(750,87971601817753),(751,3416349),(752,3514653),(753,3547421),(754,3383583),(758,12214599737),(759,109962371203209),(760,14647165183078376472610),(761,14794739135668052885538),(762,14499591248083033849922),(763,6490943066150783559806292129751100),(764,215511393419310),(765,10671595673),(767,2150183021712667094620374800023562),(769,32947139636541134836424714),(770,224307486441518),(771,3383599),(772,309521584070576447957808676896),(773,32040223946946570214768650),(774,3186995),(775,127008023134391),(777,1382641371768242182),(778,7896048690010092216353),(779,1585381974309797920),(781,1896046233139855382),(783,3547447),(784,824246703410593945),(786,3383611),(787,3416379),(790,14020088512500852293692),(792,15637995687),(797,3547457),(798,3187043),(799,247613398103517356855681695750),(800,3187015),(801,14647165200672710262850),(802,127005942538415),(803,14942313105852063088706),(804,15052993570294320398402),(805,3318099),(807,455609692782968003228951773320),(808,2711851),(810,3187027),(811,1801502529151467603),(812,16443482301),(814,8634121175972521050284),(816,1418702609883824188),(817,3514711),(819,2842945),(820,1292583676697788442),(822,3514715),(824,1044962122311065775),(825,3579060201952221806617),(829,9530122311),(830,1441255788969852960),(832,11585118278274758623261),(833,1418702609883955260),(836,3383655),(837,1040449173411512377),(838,15503909019),(841,3383659),(842,111832427540413526741770338),(843,1783485382936592428),(844,1819514179955556396),(845,126458199195696),(846,11806208973589243494429),(847,2454431560583041301546289728946210),(848,126457998663854),(849,103915929821340),(850,1053945129088696474),(851,8707921672960638042284),(852,13688047119174080364604),(853,3416435),(854,3449203),(859,15772377181),(862,16443408569),(863,34760011924705551143452694),(866,36574286156395326617550880),(867,1896081970556502072),(869,1950089428668399638),(870,86441553801710807428620317),(875,12765561280205473407007),(878,10604380193),(879,12618090910408166268998),(895,4464548965583463874585),(926,309521584070535900715876286496),(941,7859258829188887683222),(954,114362498277535),(955,936857586359476391),(960,103370832332375810365915223),(961,133603280773274),(962,100616052662426),(963,27808651550416138681237526),(964,27808651491857247890653210),(967,16926990841650492131713038),(1056,125359158403281),(1057,13557637262),(1058,2629919),(1059,1445673074652561430),(1060,126454038577241),(1061,11437373169657520209951),(1062,1292568831210160160),(1063,10551947470165694996502),(1064,129206374768782),(1065,29319845736440270149992480),(1066,1292568830941724704),(1067,3449209),(1068,7896048703204231749689),(1069,36574286156377732283760672),(1070,837722313356206107),(1071,1094503917638443206),(1072,1026940026482163865),(1073,284755528881373903497283764246),(1074,36573843403009611417452576),(1075,1058470170803519662),(1076,36574286124865180886564896),(1077,12987070831177367224400),(1078,2892063),(1079,3088695),(1080,13873054991864581070873),(1081,309517654212968340240143351840),(1082,2892091),(1083,1589803657770385434),(1084,12617998506),(1085,16617053857906804222971016431100248073),(1086,36574286084320138245832736),(1087,129207382008018),(1088,100617260548153),(1089,1040456872677785742),(1090,1026940026280788110),(1091,133603012305049),(1092,309521584070549424160954171448),(1093,1855536378696826912),(1094,126458200146062),(1095,3547423),(1096,15975290227836303171598),(1097,129758144512043),(1098,1058448728514674830),(1099,11843899695638334062652),(1100,87971601817742),(1101,86441553801713007995387935),(1102,10738720910),(1103,101167351095319),(1104,120960977617055),(1105,10551947470165694996494),(1106,86441775180659589822799886),(1107,1040440377856114857),(1108,29319845686888028321480733),(1109,34458075451054643992690728),(1110,968374535870169230),(1111,11437526296992653131814),(1112,1621353595046060072),(1113,11806479192865622130736),(1114,36269877760486248263516184),(1115,3911052058432072966150),(1116,125358554357959),(1117,10551974489564368805902),(1118,2629947),(1119,914316493377454108),(1120,19647258394216945615552526),(1121,27506309415048039130251290),(1122,10551929453568162258958),(1123,96218006151322),(1124,29319808829438021958082586),(1125,87971601817750),(1126,3514721),(1127,2892097),(1128,1445708812874547232),(1129,29319845686869884500394006),(1130,3121473),(1131,309521584070553915114385702944),(1132,3383643),(1133,96768768655505),(1134,2842939),(1135,2580767),(1136,86322065391674),(1137,37783211917454912755327005),(1138,117657945710681),(1139,127008023118026),(1140,29319845722916825407553568),(1141,87420771762222),(1142,3383607),(1143,36574286084320138514333728),(1144,2629943),(1145,19647073926779507122053142),(1146,1414228693312036890),(1147,2810167),(1148,1292563883072208918),(1149,3449175),(1150,2810143),(1151,1292581477405999126),(1152,3383639),(1153,3088727),(1154,2547999),(1155,117659958689849),(1156,1040432131183337622),(1157,117659958714422),(1158,2892119),(1159,3416445),(1160,11548112178695171801122),(1161,96768768688287),(1162,963869287847886934),(1163,14315123807345938333762),(1164,98967590600828),(1165,3911052058432072925190),(1166,103366643802285),(1167,133605831188693),(1168,120407261962393),(1169,102815075917977),(1170,16309330098),(1171,120411020517526),(1172,284753715345052498618726211606),(1173,96217939001494),(1174,1094504467595583658),(1175,3416411),(1176,2842967),(1177,1094503917571162290),(1178,118211460276366),(1179,12765664863547799822362),(1180,127006881996969),(1181,936857585822449808),(1182,1040428282691272873),(1183,1044962120432017583),(1184,1040432130981970062),(1185,85766269542459),(1186,8929061886975671803965),(1187,124829265238709666251997271),(1188,1053928081825734717),(1189,19647110820264355939139598),(1190,133605831123122),(1191,981870487116439579),(1192,16309330130),(1193,102816686727318),(1194,102816686727321),(1195,227808473501008997628787286042),(1196,15704260655),(1197,15704899680),(1198,14631010397),(1199,129206173802669),(1200,11806208971939372072977),(1201,3039547),(1202,1053962173196845198),(1203,3383667),(1204,3039553),(1205,716158662750707862),(1206,968361341596418201),(1207,1715907196183052320),(1208,37783211921949166198521888),(1209,309520072027714081350872203293),(1210,3039543),(1211,1670866251771428902),(1212,133605831114962),(1213,37783211944479808718897181),(1214,102816753819802),(1215,37783396497499936803749944),(1216,1855518784631537696),(1217,19647258443769736931311642),(1218,16616688732438838669006218255830958086),(1219,12617969311018801094687),(1220,1693481561117065272),(1221,13872496542212319518776),(1222,13872496542762679066649),(1223,86869271273502),(1224,119308287082633),(1225,128649974456375),(1226,828762947891413043),(1227,13651153631026661179442),(1228,4464580488031405129753),(1229,128655344148651),(1230,1053944579131490446),(1231,121510196510876),(1232,83567246254135),(1233,19647258443765338347929626),(1234,66498447071048940483936400),(1235,15302557905),(1236,3121467),(1237,14020088509751603503133),(1238,68725919686685),(1239,11806461178466844147744),(1240,37783211994024354570240032),(1241,96216797241383),(1242,1058448728581857422),(1243,711635265403674654),(1244,13651108582383788974135),(1245,120410953302203),(1246,12765561280206010277917),(1247,120960977617083),(1248,103915594293390),(1249,96218677321870),(1250,11585073225236054728730),(1251,13490503822),(1252,15503999177),(1253,1693488158186602552),(1254,87421577265242),(1255,1693481561116835896),(1256,1040455769877454919),(1257,1396207697464320022),(1258,15772434637),(1259,35188197744665),(1260,9003105598140983894171),(1261,118761685852310),(1262,134702590918808),(1263,1094495120404332698),(1264,127558852731046),(1265,122407096840658888262115334),(1266,702630265642000443),(1267,1026942225639637192),(1268,114362766712991),(1269,14430060745),(1270,122105197422654854925770786),(1271,12416557208),(1272,8634116677871190278348),(1273,13872496542762007986201),(1274,111063963394207),(1275,1035928531555958934),(1276,1414215499172503594),(1277,1094477526070509718),(1278,1094477526070542490),(1279,4422095175759833844468281657221162),(1280,240188175866959701463600988186),(1281,1094495120471548054),(1282,1292583126337929242),(1283,1094498968963555482),(1284,129207314809030),(1285,96218878656654),(1286,4612122915974116933661),(1287,1292586425544015904),(1288,29319845722898681519357974),(1289,120410617782426),(1290,10551929440923711389721),(1291,133605830910135),(1292,133056142303399),(1293,101167352160406),(1294,27808651491856696322809878),(1295,1099011915513651410),(1296,1292566082363932698),(1297,26296202859679909463449614),(1298,11806479192865420607517),(1299,986391685037965471),(1300,109412682498185),(1301,29319698144468883111936022),(1302,29319698112917294823981078),(1303,29319698112917294823981070),(1304,10551803340134145040406),(1305,129206375014545),(1306,123617277192009961460531234),(1307,127008023134358),(1308,12765709902292852490266),(1309,1058473470949195949),(1310,1562802403186245664),(1311,29319845736440270149648410),(1312,109963579097225),(1313,127008022642771),(1314,133603213525146),(1315,716156463458951310),(1316,10671562897),(1317,1099011914909311159),(1318,986376289995956366),(1319,309514329630174497402702397472),(1320,97025263105560348818325563),(1321,1396214294534086678),(1322,1292563883072307222),(1323,16926990841650492131721238),(1324,14564376781),(1325,26599578134303431016497166),(1326,26599578080272879938953242),(1327,127008761110697),(1328,819723859510845494),(1329,133605160050871),(1330,13557612625),(1331,32040297801471359153422342),(1332,1589839395724034140),(1333,34458075464566542386429992),(1334,126458199195695),(1335,118761685926067),(1336,87421510402081),(1337,1418687215110324256),(1338,1589839395187032124),(1339,134156727500883),(1340,134156726722611),(1341,819690870134980633),(1342,126456051449903),(1343,127008090284242),(1344,13288718411),(1345,10551929453568162258970),(1346,2515308503280075497729613917339700),(1347,824256049930616982),(1348,1589819052812550166),(1349,116010826260658),(1350,1044962122311065769),(1351,73450582312183786861117594),(1352,127000640020519),(1353,13959807051),(1354,297140974714950986839901093940),(1355,128655074705455),(1356,1058448728716075162),(1357,1288108110657085466),(1358,133603012305055),(1359,100615380738099),(1360,8966081492409425510448),(1361,4612208486017445355549),(1362,299616249518986732073845473305),(1363,1292568831210225696),(1364,309521584070549411513952895005),(1365,309521584070549411513952870417),(1366,12618009843415447429145),(1367,13318999627365622546498),(1368,36573216146123571549315086),(1369,269902968788159846498022473772),(1370,269902968788159846498022473789),(1371,1765468785135386664),(1372,259998239548003133278107533346),(1373,13651113095330674655303),(1374,3579060207452397232153),(1375,1058466873409495197),(1376,118761685926043),(1377,534850550051423518200377278608),(1378,4021867630863151349766),(1380,10738720913),(1381,96218408689806),(1382,120410079993883),(1383,10552235715936553009183),(1384,118761685434451),(1385,129204428857489),(1386,3039579),(1387,29319845722916825407553565),(1388,11584825526706122367002),(1389,113652309244507546731610184),(1390,64987511270063823201181838),(1391,1666456664415027250),(1392,1026942225639629000),(1393,114856513089485460734705724),(1394,11806353092076122865689),(1395,118761685827735),(1396,14497276105),(1397,15772385499),(1398,10551947455322220896270),(1399,123615100291544634567647238),(1400,8966176092744169717970),(1401,1094504467595583690),(1402,846853145309220565352855535686),(1403,14020088505352482938909),(1404,94907170881870340119027738),(1405,129207784661197),(1406,113652309244507546731610189),(1407,1715924790516842528),(1408,37783211944482009621430304),(1409,1445708812874612768),(1410,29319845722916825407619104),(1411,11806479223652350337056),(1412,14905428604010761609222),(1414,29319845722928921511723030),(1415,29319845722916825340444701),(1416,16443408573),(1417,117269494144196338226946082),(1418,7748434238013682426006),(1419,133605361270971),(1420,101167351947414),(1421,282283275875256750932985536561),(1422,9003105611335123484846),(1423,13288743054),(1424,1094477526137757862),(1425,1441253589946695712),(1426,1026942225773822109),(1427,37782916796570231252451357),(1428,133605830852786),(1429,517249969341432039186687935647780430217282),(1430,14765744330),(1431,11806479192865622130720),(1432,120960977617053),(1433,11806479192865622065184),(1434,569488992394374353920775962668),(1435,102816619479190),(1436,1558357077607989274),(1437,37781330205425513064038426),(1438,1445708812606111776),(1439,10551785325185745502233),(1440,8412701700842472407194),(1441,1094478076094898330),(1442,1396214294534086694),(1443,16376553698),(1445,87421711761553),(1446,127558852821207),(1447,851283146058317978),(1448,129207314882773),(1449,14765744333),(1450,102816485294234),(1451,134705946779861),(1452,10201276503),(1453,8412701696994047139994),(1454,128658296979510),(1455,819754099772031030),(1456,15503917271),(1457,13651153631026661310546),(1458,94908794393544593559216170),(1459,129206576586950),(1460,15772262598),(1461,133605160050838),(1462,133605831155925),(1463,170160293263096626972260407897636712235040),(1464,114852565094406981989965883),(1465,96218677125262),(1466,1058449279075868826),(1467,1094503917571219669),(1468,120407194804366),(1469,1040456872476901575),(1470,124807925784691),(1471,5829873757557927419934),(1472,13557637318),(1473,571996609764109550677930729494),(1474,120410952949902),(1475,1053962172861112479),(1476,1094498968963571890),(1477,1040432681274695830),(1478,1040455772025569454),(1479,20106703344301109676547727708534161414),(1480,118210050654367),(1481,127008761372838),(1482,1040455773166420142),(1483,544759813427198308464242081834),(1484,11437499272096421175334),(1485,15369691238),(1487,13651540972481123655795),(1488,96718677547955175890878481),(1489,120410684514446),(1490,9530122315),(1491,725166961449500688),(1492,16376553623),(1493,11585118260682304167978),(1494,74051170959814380025741344),(1495,134156727582907),(1496,12987070831177165439005),(1497,103366643851418),(1498,129207784399021),(1499,1346612574749278214),(1500,810742502202261534),(1501,8412557569709665771688),(1502,6899893027719043416128),(1503,98967590600768),(1504,133605830893746),(1505,102815008759950),(1506,36574286124867380446691360),(1507,120410080772283),(1508,127007083249801),(1509,1094503917571063974),(1510,1094503917638443174),(1511,102816753819818),(1512,101716571013289),(1513,127008760971335),(1514,842269349196808334),(1515,85768417288283),(1516,87421577068602),(1517,702645111263797276),(1518,981868288160776281),(1519,837755298839748666),(1520,118208238706845),(1521,309521584070576447957808644128),(1522,37782510941183411468107802),(1523,119857237205085),(1524,37783211921949165929889821),(1525,103366643630231),(1526,1058470170803527855),(1527,7708172377343631389729685710012442),(1528,120406858768467),(1529,1058471271455735950),(1530,129207784300717),(1531,71032878431554702776066216),(1532,1053944579802652841),(1533,65289410570967669760229521),(1534,8966144564796388343986),(1535,128653464494110),(1536,128653464035358),(1537,990912328639144093),(1538,8043492053604476100638),(1539,5829855740962542395422),(1540,14362542169),(1542,1089954680358510679),(1543,103366643851421),(1544,12349530278),(1545,1058472916629209118),(1546,128657491828878),(1547,115459191160925),(1548,109412682432649),(1549,851281496925184150),(1550,100616052662429),(1551,133602945056918),(1552,133602945056927),(1553,515043205641529215043431448602),(1554,702614872478982169),(1555,1040432130981437511),(1556,114852565094406981989916701),(1557,98967590600824),(1558,101167351980187),(1559,101167352111263),(1560,1089988765688963158),(1561,129205234262191),(1562,1058442681200779430),(1563,103366643826839),(1564,968375087236792473),(1565,1094498966815842487),(1566,13651113095330339184727),(1567,1089970077414260853),(1568,124806650757288),(1569,8412557571359201657000),(1570,981870489063325789),(1571,1099011914909573335),(1572,1094478076094898346),(1573,8412710711340798935190),(1574,103367622207080622914215958),(1575,118209849516210),(1576,1040432681274720431),(1577,69823878640316744065187990),(1578,11437499272096421175318),(1579,8375664084311025746090),(1580,15705358383),(1581,981870484633411611),(1582,3039519),(1583,96768767647783),(1584,963870386016215063),(1585,711654509138894875),(1586,6862891406993494630427),(1587,12987052816778924785689),(1588,98967590600800),(1589,1035926881885814886),(1590,8966144560948835467414),(1591,11437373169657520111647),(1592,8966176086144348250290),(1593,1094494020557021362),(1594,129757942775953),(1595,11806208974138932191257),(1596,129207784317098),(1597,777516413555760094553181634604),(1598,134156727550135),(1599,15435825199),(1600,19647110815760756311769105),(1601,1099011913835569335),(1602,14497276083),(1603,46528578015425499835378633176240037896),(1604,93469830922286),(1605,117659421990998),(1606,788217356501598361),(1607,571996610354707156645482569814),(1608,102815008792721),(1609,96218006151318),(1610,963858290918998046),(1611,1058463571920994365),(1613,11806461196059701379097),(1614,122408351372412926619615298),(1615,1058448728716075159),(1616,1058472918575931567),(1618,7895994646814563770401),(1619,846779545021571229),(1620,71032287951064868007419990),(1621,123315045737123898500644930),(1622,1414224295198343194),(1624,133605428519099),(1625,788217906391629969),(1626,69823362117971331022241816),(1627,8966081458869086429270),(1629,133605361270938),(1630,73450766901223912515485753),(1631,64684431233375687139663933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf54285846108f1 0x12142b0859f0fd2 0x235c4b3890f08fe 0x1fd461886330c6a) (w 0x1df46528aa11666 0x12d43d783090a82 0x1fcc3fb87c50fd6 0x1fa2230c7f90346)) (q (w 0xf7c2b9846907ea 0x115c2bc852d0a12 0x23a42d085a308a6 0x1fdc3f68cb7197e) (w 0x1fac3e286150ff2 0x236448782770ab2 0x32f419586330c6a 0x68c3f987c50fd6))) (q (q (w 0x322c34d84610ff2 0x1fca1efc1a30fe6 0x1fa234dc1a30a7e 0x235c23f8485137e) (w 0x18543fb87f9197e 0xf5412a87eb0f8a 0x118425a85610ac6 0xf7c3fb8c310fea)) (q (w 0x18ec345832a87bf 0x1f143fc83df0d62 0x322c34d87f10fd6 0x2aca0d1c1a30fe6) (w 0x12ac2c0839b078e 0x18d448785a10b46 0x1faa195c639119a 0x241a1efc7f9196e)))) (q (q (q (w 0x1c2419682b9110e 0x9041ef86ff0656 0x1f643f98ad30dd2 0xc2411c87f70fda) (w 0x1f143f58ca50ff2 0x17dc13a890688c3 0x14fc3f88a51065a 0x1fe43d7830908c2)) (q (w 0x68c3e287eb194a 0x1f14184889688c3 0x66c5fb468b8ff2 0x1a6e05982b50562) (w 0x9042da860509a2 0x1fb456986e90486 0x8543e287650fde 0x241c38482390fe6))) (q (q (w 0x2c1c1968c9b0572 0x68c3fb87f30d16 0x1fac65287f90612 0x2d943f448d78f8a) (w 0xf5423f84850a16 0x243c2b085a10b3e 0x18cc31a862512ce 0x1f1418487eb096a)) (q (w 0x1fdc61887f50ff2 0xae465a890694a3 0x1fc4528832d1936 0xc243fb88d70a7e) (w 0x1f143f58ca50ff2 0x27fa230c7af08c2 0x219c1ef8381071a 0x8643f987f10972))))) (q (q (q (q (w 0x1ebc18485410a86 0x1df411f86e90ff2 0x54464a43df8f8a 0x235e3e287eb027e) (w 0xf7e0d1846107bd 0x27fe2b1896305d1 0x27fc12a80b30561 0x235c19682b9120e)) (q (w 0x1fcc3458c9b0e12 0x1fac25a85410432 0x1ba43fc87af0612 0x68c230877d047e) (w 0xf7c61887f50f8a 0x195458943df8fee 0x1ba4120832a88c3 0x1fb43ec8ad31952))) (q (q (w 0x185411c87f70ff2 0xcae3f987eb0f8a 0x1c2415c869b120d 0x9dc37f832d0bee) (w 0x1fbc3f98ca90656 0x18540d187f70ff2 0xcae3f587c507be 0x16d432982430791)) (q (w 0x14b422b86490c86 0x12a42c1858103f2 0x243c4b885a30956 0xcb431c88cd0c6a) (w 0x14fc3f88cbd196e 0x1d943f687d90656 0x18540d187f70ff2 0xcae3f587c507be)))) (q (q (q (w 0x2e3413b835117f9 0x1fc425c8a1713aa 0x1df42a085430fe6 0x9dc65f45f78fde) (w 0x17dc19587c50ff2 0x225c283432b87be 0xf7c30a832b0fe6 0x141e3fb87c50fd6)) (q (w 0x9c42b189770f2d 0x12d410e8cbf04aa 0xcac3fa87f71862 0x1df41ef87f9064e) (w 0x68c3f98507192e 0x259c1ee41a38f8a 0x114c22b84850926 0xcb439e89710c66))) (q (q (w 0x12d43f687d910b2 0x1fac3e283df0c2a 0xcac3fa87f71862 0x323c3be43dd8ff2) (w 0x1ca429f85410fe2 0x12fc1ee8301062e 0xf7c19581a30a0a 0xb7a0d1c7c50ff2)) (q (w 0x1692195cbd1179e 0x17c434b43dd81de 0x14d41c4852687bf 0x14d41c58526896b) (w 0x168c287846c8a0f 0x243c4978bee8a1f 0x17de02282348be3 0x24aa30ac0a70b49)))))) (q (q (q (q (q (w 0xd8431f468b8102 0xe74013840b0012 0x4b425484ab0b42 0x1b2408c8117025e) (w 0x18942f085b9119a 0x3a424b82eb0c56 0x121446940278622 0x264406f439d81e6)) (q (w 0xa4c14c869781c6 0x1ba624389bc8d37 0x1c2645180450465 0x32b23becc5f05d1) (w 0x1df45cc479781ce 0x18cc31289c48efb 0x216631389c48fdf 0xa9244bc3890779))) (q (q (w 0x12ca0c8c2c50322 0x16c246bc5ad0c7a 0x1d1a483c04f009a 0x3cc2f8497798c2) (w 0x2f041584991890a 0x29461c6886693ff 0x23d607988f51321 0x149a287c50f05d9)) (q (w 0x834293499183be 0x29ac1744aa18406 0x1be01e806e94d7 0x1894427889f05d5) (w 0x3cc19786330bca 0x2a360e48a8c913f 0x16442ca84030b0d 0xa3414982ae8807)))) (q (q (q (w 0x1cd42bd8738958f 0x2c2e161832c95a7 0x98a5a4c2c30e41 0x121440346138c26) (w 0x16642c94b65907e 0x20c22ccc6b9065a 0x8fc4d74b9d8a7e 0x2c0e2428b03135f)) (q (w 0x31ba5e7c0330c15 0x1a8c17f4905920a 0x176c07c46a385f6 0xe6c2d140f98b56) (w 0x2fbe15d89ed0c8e 0x20c25fbc541106d 0x14fc41b4bfd8a86 0x30c64be86a29817))) (q (q (w 0x10c2645c24d0469 0x31a647c333066e 0x63c10d8c95846a 0x184a10dc239008a) (w 0x8c4063461382ee 0x32661218330992f 0x31a651c543018d 0x29545414ca58a82)) (q (w 0x150c4004a558156 0x32b624285a09953 0x1cca657c5431065 0x2f540634cb5994a) (w 0x32e64808986996f 0x168265ec18f1129 0xdf40114cbf92ba 0x28460758a109983))))) (q (q (q (q (w 0x218a661c5410fa1 0x91c1194cc5890a 0x268453d8700998f 0x26844eb87048e03) (w 0x29ee242886493af 0x108463080a50df9 0x332e4a080c69993 0x92c666c19b0469)) (q (w 0x1b342438a0e8497 0x2bc2d485d08d9b 0x17462438a10815f 0x6324a8c9511045) (w 0xb0c3704a0f9046 0x233c4d74a118dee 0xcb411f8a10999f 0x12143754cd1865e))) (q (q (w 0x12143e34cd38df2 0x3016602875899ab 0x335e24a84910c91 0x18cc1768219065d) (w 0x33662f385e50c4e 0x258e4e289630ac9 0x336e22582c31609 0x30420e0c1c10ea1)) (q (w 0x88c59d4cdd833e 0x3cc66c88a3043e 0x130c2c74cdf8612 0x2ac3cc4ce1898e) (w 0x6dc2d64ce38fd2 0xe6c55a4ce58b4a 0x31ba55ac59d0b42 0x9440374ce791e2)))) (q (q (q (w 0x33a6673833080df 0x87430d4ceb82a2 0x186e098894b0bd2 0x87c676c22519d5) (w 0x33c651a8caa99df 0x632679c4970e69 0x3cc3c842918522 0x7560ea883699eb)) (q (w 0x84a5e7c393179d 0xf601e81e10a6e 0x3de2d585db01ed 0x1b6a109c5430ea1) (w 0x16522d5c15b02c6 0x3822edc2c30896 0x1cda67bc4130836 0xb0c6154b499692))) (q (q (w 0x112c5824b5f96be 0x26604c80e299f3 0x33ee12e83db0acd 0x33f641c84851005) (w 0x83e191820f0241 0x16c243bc8770951 0x150c3bc4cff81ea 0x1f3a681c7cf1a03)) (q (w 0x244416b4d058a86 0x2446447813285af 0x1c921ebc3d70c7d 0x121c3924d07828a) (w 0x3c41c1846e9a13 0x342e101818c8707 0x34363e088a30eb1 0x1b32687c1451461))))))) (q (q (q (q (q (q (w 0x52c38246cd828a 0x58437e4d1182a2 0x51437d4d1382a2 0x55438d4d158296) (w 0x6320aacd150dfa 0x11643df4d158ffe 0x1c6422c883e9a2f 0x345e68b87029a33)) (q (w 0x346e41f84970e6d 0x1dac3ef8b6f105d 0x20225b7c8011066 0x3cc4044d0d9a1a) (w 0xdec2324d1d8f82 0x34861a384649a3f 0x1cda679ccf31079 0x1dc4412883f004e))) (q (q (w 0x10fa691c7bf0fca 0x2f7c3d84d2586aa 0x349e07587b097bf 0x286a694c1b905a5) (w 0x5146914a1b8166 0x213c3954d238e6e 0x150c5b74d2b9462 0x303e18f8c0e9a5b)) (q (w 0x30da664c29d1991 0x9945474c3780fa 0x31c613b8c70951f 0xf234dc1830d35) (w 0xa4c60d403d84a2 0x2ace2628ab29837 0xf7a58ec2771639 0x53464043df898a)))) (q (q (q (w 0x9e0a280269903 0xf24c2c1771309 0x5142e8403d8642 0x136e0ad84da8ba3) (w 0x2322697c2090319 0x16ec17548c981da 0x1aac2864d318cde 0x323c3ec450d925e)) (q (w 0x1ebc22587b29a67 0x97e000825e8f5f 0x34d641c853f1065 0x34de41a853f105d) (w 0x168c2cf849715a5 0x8cc28e888c9a73 0x168c23f8b2c8a3b 0x205c22587f89a77))) (q (q (w 0x1eec29f87b88ff3 0x1cc429f87329a7b 0x200429f88029a7f 0x1efc43287b29a83) (w 0x350e02586f290cb 0x1cb26a2c1410e59 0x8ac1de4d4797b6 0x29e44de4d498a4e)) (q (w 0x26f631288d905d6 0xbaa53cc3ef08e9 0x110c5684d4b81d2 0x30a62468c2895a3) (w 0x2454615844b18d1 0x353e23f887e9a9b 0x1ebc3df4d5187aa 0x355624388069aa7))))) (q (q (q (q (w 0x313a6abc18f1339 0x9d46274d5984e2 0x17a426b86c69ab7 0x357606089268d8f) (w 0x357e6888d130e85 0x2ca26b0c15f0dc9 0x27ea547c4bb151e 0x1e120d2c273034a)) (q (w 0x3044fb4b2982ce 0x2c126b2c2711ac7 0xae407d8be71286 0x30c02c8c2f027a) (w 0x291e0298a46960b 0x359e2428aff1959 0x1c926b4c085056d 0x41c3a181450202))) (q (q (w 0x35b613882fa9ad7 0x11ec1ea847f1619 0x35843824b0d88fa 0x1c1405d89269ac3) (w 0x110c22584590346 0x23c0b580de8177 0x341e6838742924f 0x110c225843b0345)) (q (w 0x11ac1ff860a9adf 0x9c417f43ff88da 0x185a6b9c1e31ae3 0xd2c46c83bf0cea) (w 0x22341c088c308de 0x230e68487c68c2f 0x34260ad81510e35 0x5443a84d079a0e)))) (q (q (q (w 0x4046834d758f9e 0x35e605e892a9aef 0x19ca57cc5bb15f1 0x2e3a339ca150d8e) (w 0x11b42ca8009005e 0x236442b88a5109e 0x19e41828303111e 0x12a437f867f0cea)) (q (w 0x138a363c2d101e6 0xd2c177846f0abe 0xef41df81cf0702 0x8e410d83c30466) (w 0x1a244668331095a 0x1b0431d85bb11b2 0x1142ca86c30d72 0x15fc2ec8c868abf))) (q (q (w 0xf2425688690cfe 0x17342d980470032 0xd0432486530b82 0x13ec27c86430bea) (w 0x229442780090abe 0x120424182d101e6 0x2ba41a440198d8e 0xb7a1e4c53b10c2)) (q (w 0x21c0cd829501b2 0xfcc6ad8a63056e 0x1f4214ac0c104ea 0x594310455f8a7e) (w 0x190e62c80c68b83 0x1f3a329c5430efd 0x5e42b3455f8abe 0x112c3fa417782ee)))))) (q (q (q (q (q (w 0x1fc42258b6e82f3 0x31c6b285430a82 0x158426e882c8eff 0x24044b3850d0dbe) (w 0xf6c25486750cee 0x34d469b84850af6 0x112c2994ae98a66 0x1dfc6b98ae995d2)) (q (w 0x2e3e2428be296df 0x35b25f1cd351a6e 0x2ad26bdc32d0602 0x1434255881d0fc2) (w 0x34d469b84850af6 0x18d431c890f119a 0x10ec1ea855f1af6 0x2f8c221845308ae))) (q (q (w 0x2dbc6ac82b90182 0x2a3a286c77f1ae6 0x1dfe13982ff03c6 0x15e42258d67195d) (w 0x35940638ba90346 0xbec180877f034a 0x2002286c50d04e6 0x2a3e28686538ca6)) (q (w 0x14345478d731a81 0x2a3e1678c988a1b 0x29ac0ba850b0bfd 0x2c1c67082cf03f2) (w 0x243c42b832d0b46 0x293c184863b0b76 0x157c33f86770cf2 0x112c69a84850952)))) (q (q (q (w 0x150c3dc4b6f853a 0x86411e8a6a9933 0xc24599832d0476 0x20643e7863b0b76) (w 0x121425485430cfe 0x34b62258d2c9af7 0x35f62bd83091acd 0x1ee44178d7f9066)) (q (w 0x360606385430f9e 0x360406086a11add 0x14340638d2d0346 0x20ca696c6430a0a) (w 0xa742a187b91af6 0x68c2ac844b018e 0x9d46b18d2d0a1a 0x35f469a4d2d9a5a))) (q (q (w 0x1b7c26b858e9ac7 0x19d433c890110ae 0x1f042bd84850952 0x35ee22587b90f7a) (w 0x3cc4b3898f0ac1 0x35f62548a3f0cea 0x11bc256838114c9 0x179c2f2892f0cea)) (q (w 0x3cc30b80451146 0xd2c26e8d7d180a 0x11430b44dd87b6 0x12146028d0d01e6) (w 0x240444786750952 0x35e426e86df0cca 0xf6c6968d7b0896 0x1f3a532c50d0346))))) (q (q (q (q (w 0x35ec2258a651afe 0x22da532c50d0346 0x228c36b85a3072e 0x2364487884f0152) (w 0x19d433b8755111e 0xc242548d790cfe 0x1f4c3b7883d090a 0x14142258d7b14ca)) (q (w 0x143469681a315d2 0x134c15c8694916f 0x215c34ac58f0b26 0x299633a867912ce) (w 0x35f6242857b0952 0x35fe3dc87bd0f82 0x2ba6b1cd630abd 0x1b1c4278009005e))) (q (q (w 0x1dcc3f38d0d0dae 0x29942bd898f0fae 0x304210829d1af2 0x19d446c867f111e) (w 0x12a433c885719c2 0x1f3c5b88832815f 0x12a433b890f015e 0x225a057c0c11afe)) (q (w 0x1c6429d83c9134e 0x20a46868019008a 0x663f387731056 0xb441828b350b29) (w 0xf242ae871905d6 0x20ac1c0838908de 0xb3c2ca4b718fce 0x15fe2bf8b350b6a)))) (q (q (q (w 0x15fc1828241065d 0x15c37c83c70c92 0x1dcc4148b71077a 0x12b434a83c30fce) (w 0x1aac42b86330cea 0x17a42f28627125e 0x301407980190bce 0x121441987d71af2)) (q (w 0x2bc24084870906 0x2be0608d7f1ac6 0x1c542bfc9d50791 0x20f418484850dfe) (w 0x2bc3e988231a6e 0x143406084bd1afe 0x155a057c8b71a5a 0x1eec2e282490a6e))) (q (q (w 0x345c45c853f05b2 0x25c22e2c7b70f72 0x1a56242857b0612 0x2efa5b8cd350abe) (w 0x1c1416c83c90a4a 0x2fd448c45258f9a 0x149434a8d1905b2 0x12f45b882b908b2)) (q (w 0x243c57145258572 0xcb450786350492 0x22e4242830905b2 0x1f4c411883d0e2a) (w 0x110c21f84590a4a 0x18c42e282b90182 0x2146b48c4f0336 0x110c6b7843f07ce)))))))) (q (q (q (q (q (q (q (w 0x143445b80c1015e 0x21c438140af9a5a 0x10a2292c0b31752 0x164c26b857914ee) (w 0x149415882b910ca 0x19d433c890110ae 0xa5424281a30952 0x1eac3dc87c104ea)) (q (w 0x17161c0888c8a4b 0x236445186d7008a 0x19fc33a8743111e 0x1f5c24284a91af2) (w 0x359c2ba8a3e8d2b 0x2dbc67e830901ea 0x3d62ac84bb1a6a 0x15e431d8b2318f9))) (q (q (w 0xc242548d670cfe 0x24c35e4575890a 0x2cc44380870ae6 0x1b1c51f871907aa) (w 0x1f9c3b9882904ea 0x19ca049c0f30aea 0x2814451467385a2 0x149c022838110cb)) (q (w 0xf5429b81df0c2e 0xb6416d80871232 0x1c640598887011e 0x3cc049895d0ce6) (w 0x3d42ba8d790eb2 0x1a540d182150a7e 0x2bc286852504ea 0x15d441940939a5a)))) (q (q (q (w 0x2bc29286950126 0x68c225850d1a5a 0x24e69680af052a 0x2be126819b0461) (w 0x49c46d89d50081 0x634191824d0336 0x5ac01140f584ce 0xd1420680e301ca)) (q (w 0xab4043819b07ee 0x11fc4ae808f01ea 0xb4438580b31602 0x15ec184873d0572) (w 0x1ec43ff87c71012 0x2fd40d1844b100a 0x24c65480c71a82 0x3d2191c4bd0a1a))) (q (q (w 0xae423f82b100ee 0x2ec439e8b010e56 0x15ec06087ff14ca 0x1ec44048309100a) (w 0x15fc5ee40f58f8e 0x194c6a08bf501ea 0x20043ff84bd0646 0x1c2a07ac50d0126)) (q (w 0xc8e15c82d1110e 0x16541ea84d70851 0x15e448088570ae6 0xcb447786330c6e) (w 0x202418482750646 0x20043e381a30896 0xa5432943238f62 0x143404980f50646))))) (q (q (q (q (w 0x157c6b98d008127 0x220439e40f58f9e 0x11e469b827100fe 0x24c6b6830101ea) (w 0x2c042bd8d3681eb 0x35b418080f508fe 0x1a8423c40f59a6a 0xc8e2bd8b0108fe)) (q (w 0xc8c1fbc543105d 0x35b41808caf018e 0x24c07a8d73018e 0x34dc3048d3481eb) (w 0x24c6ae85328647 0x143607a844b0886 0x31c6b2844b14d9 0x3d62868d7301ea))) (q (q (w 0x2942286c38d0a41 0xc243044525897a 0x3d429286428aff 0x35740d145258126) (w 0x26c2321c4430896 0x148423d852b08fe 0x15ec2af8653871a 0x12f43e980bb0fae)) (q (w 0x19ce0428a8a8177 0x1cf423f82b908f2 0x34dc69e83090646 0x15ec32943239a6a) (w 0x11fc57f8d3a8ca7 0xe34290847b0a56 0x12f432987bd0612 0x35a2329c0bb0646)))) (q (q (q (w 0x11f4294822f00fe 0x194c415838d06da 0x149405d84bd0646 0x24c321809301ea) (w 0xdbc1b980e48177 0xc8e1c68cba81eb 0x2a742b984190d79 0xe3425d452584ea)) (q (w 0x24c23e82750aee 0x24e04980bb07ea 0x313a05dc9a70775 0x35045f18ae90572) (w 0x35ba329c0930102 0x194c34ac07b0106 0x125c39246538126 0x250c4bd46a18fae))) (q (q (w 0x34f42af8d3f0af6 0x4340818d371a6a 0x194e04986530c86 0x14a422083b90465) (w 0x78c03d808318f2 0xf6c5f248719aca 0x20bc08987f0916f 0x150c3b587df1002)) (q (w 0x11b469c88089363 0x21e41c0852b0602 0x31c0f185290a46 0x19dc46c890f1362) (w 0x4045f384a90cea 0x26c625e850501ce 0x8cc2f2804515d9 0x31c11c83a303c6)))))) (q (q (q (q (q (w 0x41c2a18aa90e8e 0x1d943ec87ed0e52 0x4043e287f10fea 0x1fe422584570fd2) (w 0x12f432988711362 0x112c30443a38126 0x24c08683a28ecb 0x1a0458d8af68747)) (q (w 0x1cd45278b07144a 0x243c3e98821107a 0x19dc1ed863b0b76 0x2f9c2548a3f0cfe) (w 0x1f4c45b87d68fd3 0xb3c0f788aa90e3 0x16ec19682eb05da 0x131c2c1867f0c76))) (q (q (w 0x12146b384a90c12 0x199245bca4f0612 0x185c21480451122 0x20f43ac83db09ba) (w 0x3ec43888b71066 0x68c0738d7b0fd2 0xc2444088ee89bb 0x201440487b10af6)) (q (w 0xa7426e86178f8e 0x24c1d1807b0102 0x1f4c6be87d689bb 0x22dc6bf47e98f9e) (w 0xc1459a4871853a 0x326c2c985950906 0x1c6442b86330d8e 0x6416c85e90bca)))) (q (q (q (w 0xae40cd8111031a 0xac415b810f0eb2 0x150c0638bf5160a 0x1dcc3f3883d0f82) (w 0x21c441488331056 0x194c25e80e70fd2 0xe8c03d84dd0102 0x20403d86170126)) (q (w 0x24c34a83a30126 0x43e18886088033 0x1f4c3eb87250d42 0xc5c4bd44dd8f56) (w 0x250c6a78b008c2f 0x22aa30bc6170e46 0xb3c01385bb15b2 0x1dbc3aa87bd0cfe))) (q (q (w 0x2ec450684db0fc6 0x2b4c2c1857b062e 0x21da013c617098e 0x21fc294847f039e) (w 0x9c3e08943071a 0x20c084810309ba 0x6432184bd01ce 0x24c14e86530746)) (q (w 0x9e5ff87508033 0x15da07ac0f506ad 0x24c1d1c0810106 0x27da26ec4bb0032) (w 0x185e049808100f6 0x8cc2ab83b50a4d 0x140c124853703be 0x1af40cd83451882))))) (q (q (q (q (w 0xac415b8573052e 0x20403d80830746 0x6426e80930c2e 0x24e1e185568033) (w 0x13760b181610db1 0x35d230bc13f0f09 0x31c30b86438a86 0x15436d46538032)) (q (w 0x4ec682815b02c6 0x6409f807b01f6 0x31a329c653018e 0x190e00c86530c86) (w 0xf2428e83710aad 0x15c1e98851077e 0x93c3e6855f06e3 0x190c30b8d5f0dba))) (q (q (w 0xdc401343c98032 0x357c1e481510e9e 0x185c32186dd049e 0x56437243718032) (w 0x14c1e4c5ab0e4a 0x4fc03d80fb0276 0x37402b80708a3b 0x110421d853b1172)) (q (w 0xd5a06ec24f189e 0xf4c1df8071003e 0x357c09f861780ae 0x31d2329c6dd049e) (w 0x37415b8631099a 0x2dca06ec24f0882 0x374329469580ae 0x1b74040807b0106)))) (q (q (q (w 0x4fc1b8851d1abe 0x1f3200cc6430032 0x1e3206ec74f02a2 0xdc600c88310a86) (w 0xc2447a451d9af2 0xf6c59c46438c4e 0x31b2329c7f7111a 0x35cc60546c78182)) (q (w 0x229402286528f0b 0x194e07985b90cda 0x7e40d9844d1169 0xa142d1832d147e) (w 0x54418484851666 0x1b4c41f875701e6 0x1e143df86530c72 0x20c414e87f707b6))) (q (q (w 0xdc43ea851d0eae 0x194e00c88071076 0x18ac1968a9f05d5 0x2b44254478d8c72) (w 0x1e3433688cd08d6 0x3cc41f8309090a 0x194c06087850f7e 0x14743ab81511062)) (q (w 0x6440383710faa 0xcb415c88868ca7 0x190c2ba86351812 0xa543df883f0612) (w 0x54440386530efe 0x643ea851d0eae 0x2d04504429586e2 0x70c5dd4371871a))))))) (q (q (q (q (q (q (w 0x26fa28ec235046e 0x25bc2cf457587e2 0x194e07389c48c87 0x28da3bfccc912ed) (w 0x2e45234785813a 0x20ae3808a248fd3 0x2282438c0bf16d5 0x15ec4b8487787ea)) (q (w 0x15e44b84881862e 0x22d619c8a669143 0x1e4a45bc3090f11 0x3cc23548b993ae) (w 0x20440a887d092df 0x25ee0a887c692ef 0x1e324d8c1630de5 0x25ec3a44a658cda))) (q (q (w 0x1d4e4bb875292f7 0x1c9438281410e85 0x25de0a486fa8283 0x299e07683110f11) (w 0x211a536c2c71705 0x204253bcc770142 0x57437649b19362 0x29aa0aec4dd0e1a)) (q (w 0x25ec3fd44dd8b76 0xb140c982a892f7 0x23d631388f49517 0x50c4bb4a9d8bce) (w 0x2a7e3648cac92ef 0x1b5a554c25505d1 0x1d2a51ec151147a 0x341c3e4872d0286)))) (q (q (q (w 0x23e647c812c95b3 0x2b8e04780b501c1 0x16b2201c6b50805 0x2a9c51846b58596) (w 0x35843e44aa7860e 0x1c041984ae982ba 0x26f607689bc95db 0x2bfe37e81530e35)) (q (w 0x2bfa582cb7f0eb1 0x2eea0a0c14112ee 0x9b617e82fb04da 0x2d0a4bbc2770d49) (w 0x3f44b64aff8202 0x2c8e08087829637 0x2cd6196830110f1 0x1d5a201c5b50805))) (q (q (w 0x1cfa5b7c81502a2 0x23ca5b8c79b02a2 0x26a43404b738472 0x26a43164b7f9852) (w 0x30415b49a985d6 0xae412a89829777 0x260e0d08b8b056e 0x1cfa5f1c233018d)) (q (w 0x299a3bfcc610efe 0x51c1944a67891a 0x1e26076878897ff 0x10c25b5c0b516d5) (w 0x4a411848fd91fa 0x4b44278c648253 0x31861c388e69853 0x2cba632c4851009))))) (q (q (q (q (w 0x4ba654c8a3108a 0x9c417b4cbb81d2 0x33261fe863e85ef 0x339231fc4090c7d) (w 0xfc451b4005800a 0x140416d81cc99cb 0x2cf44b041cd833e 0x340615c84da967b)) (q (w 0x1d540ad88cb0e69 0x1c54058813f02a2 0x1f4c0a881610eaa 0x34b607988049197) (w 0x1e92465c8cb1025 0xb645074d398586 0x35861bd80249a9f 0x28226b1c5411069))) (q (q (w 0x28d21bac37506de 0x12142344a09835a 0x35f61f187c69af7 0xf026bfc07b05fd) (w 0x643ea496592ca 0xbde19082f69b03 0x31342bd890313e5 0x197c49784689207)) (q (w 0x360e22887d4989b 0xac26c2c1a109e9 0x23f40994d8785b2 0x9740748a549b13) (w 0x36361ed846e9b17 0x282a6c7c24d018d 0x2a0a6c8c18d03be 0x2943c94d9391be)))) (q (q (q (w 0x7d41764d958e0a 0x1c0445c4d9783fa 0x366612e82aa9173 0x16d26cdc671018d) (w 0x3cc4324d9d8482 0x203c29f881090cb 0x34ac61487b09b3f 0x1c344a78a769853)) (q (w 0x23ca695c7c90f36 0x29da6d0c0a10292 0x78c59a4a778292 0x36960ef818c9b47) (w 0x7624e7c2c7139d 0xe541c2c3850ca2 0x25bc23781f1006a 0x16ec33682ef05d6))) (q (q (w 0x3cc2b386b10d5e 0xe560ef8cc683e3 0x2584328cda3018d 0x369e1c6847c998f) (w 0x4ba6d4c4850951 0xf4c038485590aa 0x36ae11282a880e3 0x8c2534ca691b51)) (q (w 0xe1c5bd4dad834e 0x2dee1e683bd077e 0x11b26d7c27d0b5d 0x6d455c4db1890e) (w 0x8e427b885a9573 0x2afe5928abe90b7 0x11b26d9c055077d 0x18226dac5a30a12)))))) (q (q (q (q (q (w 0x36de3cd890b092e 0x36e6190831f0319 0x261c62a858d0ac9 0x23ec337861f0156) (w 0x36ee1ed866b0d5a 0x149a6dec1310e7d 0x2bdc176852b039e 0x11243244af78622)) (q (w 0x1f454c4dbf888a 0x370e22684ac9b83 0x2a8a6d8c0ed1b61 0x14fc3d14aa38af6) (w 0x90412186b49b8b 0x245a35ac32f065a 0x2b826e3c3c5078e 0xdbe1de83bf06de))) (q (q (w 0x3132423c8470659 0x1eaa626c6df07b6 0x1cda6e4c7bf0586 0x23126e5c7d50286) (w 0x37363d287551196 0x2042688cd110f91 0x150c29f80c71532 0x243c2a682e89b9f)) (q (w 0x26b4396454d8c4e 0x3746126893c935b 0x374e21788f718a9 0x10bc21883fb07c1) (w 0xe2e1c58b5a87f7 0x1fd26eacd63018d 0xc0c0bf4dd79106 0x2740558dd69bb3)))) (q (q (q (w 0x5ac5fd4dd79046 0x210e1c6884297f7 0x376e16080a11295 0x22526eec0591b99) (w 0x377e0f182330376 0x378616081490f1d 0x37c071837b13cd 0xb6c16c8d1486f7)) (q (w 0x378e0f180c693cf 0x99616c82650561 0x379605588fd1189 0x267e23d899f08f9) (w 0x34426f3c2490319 0x1c343a58d118292 0x23546564de99abe 0x35f43e248d5865e))) (q (q (w 0x1d2a6f5c7d31afb 0x3744064ded980a 0x37be0f1852281bb 0x361a6f8c12d0ead) (w 0x32ec3ac4d8784d2 0x6326f9c7c10e72 0x10ba6fac1bd12fa 0x37e62268df7814a)) (q (w 0x164463807b0275 0x37f60cf8b369bf7 0xe961e083a5077d 0x25be4b7855d1959) (w 0x189c497890f05d6 0x121445180f30bce 0xcb42f886349bff 0x41c6bb88071a36))))) (q (q (q (q (w 0x31c4190830101ce 0x12ec620891d1ae6 0x30ec16c82db034a 0x9cc44380b30572) (w 0x1cda638c83f0faa 0x35dc2bc8d1b17d2 0x1a9458e81070202 0xae461d89090972)) (q (w 0x1f5413988870166 0x112c6388e01907e 0x110c53181a31812 0xb7c5e28e009c07) (w 0x67c15c8579052e 0xac45f38d071906 0x4040838083056e 0x3816139807b021a))) (q (q (w 0xae43828d131759 0x35e459080b31752 0xc0413981a11212 0x12e450b4bad9686) (w 0x9cc5d686a5142f 0xfcc0608440975b 0x380438b4e0786aa 0x2eb67018e05175a)) (q (w 0x2eb400c8c710e2d 0x2b644508c82975b 0x164086808312ba 0x270454c83210602) (w 0x6f40c682b9123a 0xac40d282650976 0x9cc49289ff056e 0x1c3440b87c90166)))) (q (q (q (w 0x12e44ad41bd975a 0x6f4059890913fe 0x6f61398bad0e1a 0x67c4f7829718d1) (w 0xadc15881a51906 0x696139807b0106 0x6944bb8a1718fd 0x52447741a5818e)) (q (w 0x30dc3a585790602 0x242460480bd1752 0xb4406282731c0e 0x1ec6e74265902a) (w 0x12ec0f1832a9143 0x203c45089ff0562 0x31413981a504ca 0xada0d2c1bd0f92))) (q (q (w 0x9965d48c7d1bea 0x81418088ef0af2 0xb4470289fd1686 0x584139892508b2) (w 0x81413982648657 0x201a132cb4313fa 0x15e432c8d671962 0x2d0c18082651143)) (q (w 0x20fc13989251c0a 0x359a195c1610656 0x21c3e380bd1abe 0x1964208841d1962) (w 0xc042bc829b0b16 0x1f5c7028b4304ca 0x24947038c090656 0x6940de80c504e6))))))))) (q (q (q (q (q (q (q (q (w 0x104618088a08657 0x996641808304c9 0x30dc39b8d010561 0x1046139841115fe) (w 0x10442218a631811 0x20fc139892504ca 0xcac6c0801902c2 0x6960de80c5034a)) (q (w 0x12a20dec3d51bc9 0x30dc09e42658896 0xcae2668d2e84e7 0x32e2208c9110cc9) (w 0x31468848a187aa 0x247616c8a1a9223 0x7324fec0fb1651 0x5246ed41cd84a6))) (q (q (w 0x5d60ba85fe93ff 0x3322261c4c31571 0xcdc1eb45ff866e 0xffe26383fe87af) (w 0x4ba50bc32717dd 0x2136025823f109a 0x31a4b5c0ff12d5 0x15e45e24a1b9226)) (q (w 0x2bfe2258bc49573 0x130a4dbc9b70e7d 0x33e43a54b298476 0x86c6374b438e86) (w 0x17de11c85f6975b 0x1cb25f7c2c71789 0x316c6934c7181da 0x11ec470872298fb)))) (q (q (q (w 0x2386233847f092e 0x31fe11e82850be5 0x5560aa8d450e19 0x229265ccd75101d) (w 0x502452c309153a 0x1e620a0c13f0246 0x1ea254ec70b0142 0x205c41f8719131a)) (q (w 0x48e10781229993 0x83e38182d10f7d 0x15da67cc4591789 0x2a1a680c3f304ee) (w 0x9ec30941bb8376 0x2a1e5b787d484f7 0x1e425b7c9b70ead 0x10542c54d119b92))) (q (q (w 0x34be1618b2e9a4f 0x8d2571c86115c5 0xc5c3e04d45834e 0x379a6e4c9430e46) (w 0xc244394dcf849a 0x121457587c690e7 0xe4c3054ddb88fe 0x379e0fe83de8c17)) (q (w 0x3602700c0b31715 0x328a701c8b91c0e 0x14a2702c38917da 0x1f22195c5210656) (w 0x2fc4954e099b02 0xe3a706c0c71c17 0x112c3ea438f88ce 0xf041a5842f1c1f))))) (q (q (q (q (w 0x12ac33a8901071e 0x4fc0638059090a 0xaa21c7c7c5013a 0x22e424d8c031aae) (w 0x2f43c98b7902e2 0x187c480842d07aa 0x383c256867f0cea 0x38343e2838f0f8e)) (q (w 0x2744d383d30796 0x1641e187cd1256 0xe3e09f8505018e 0x126e07f849b08f1) (w 0x11346fc890d1761 0x1dd41a58b850f8a 0x85409f87d7071e 0x126c392438f80b2))) (q (q (w 0x1c143e88109071e 0x271a1c7c3eb0f92 0x284c1a4855f06a2 0x369c6bc8793071e) (w 0x1f3408488c716f2 0x1645d1438f80b2 0x2374177438f871e 0x126e1ed825d08de)) (q (w 0x138626b84e11331 0x33ec1c084b110cd 0x31c2a087d10936 0x97417786290d5a) (w 0x2b7c5c6449b8f56 0x271e51b835507aa 0x4cc3a180b91171 0x2741558c55044a)))) (q (q (q (w 0x1ab424d87c5138e 0x18a43e785b90b6e 0x1f1c17785430c56 0x31c3d5825d053a) (w 0xf6c4cb87d68937 0x271e3d5825d0faa 0x1c9436e813f1839 0x2b7e3e486e502b2)) (q (w 0xcc4e382e101ed 0x11a42358793015a 0x23644b38adf1bd6 0x5640a786751202) (w 0xf0c1e986e5094e 0x44c1ed84210ab2 0x1d843e487d50896 0x31c2a185410f8e))) (q (q (w 0x95448440338f86 0xc2412e883c81ef 0x1ec20acc2ed05de 0x1eb43de87b30226) (w 0x2ac3a844a78ebe 0x55c37649c78f42 0x55e1e4872d0f92 0x5d21e4cdc90f55)) (q (w 0xbac174803103de 0x1bf4168875695bf 0x7de1b081f6970b 0x12620f4c1e91891) (w 0xc442874499873e 0x381c25d85768a1f 0x2dfa5d1c27507e6 0x318c3914b7f84ba)))))) (q (q (q (q (q (w 0x312662d87b101d6 0x1c5a334c6690259 0x1b8262dc7d518ee 0x482631c793029a) (w 0x1e6263bc08100ee 0x114437e4cf599ea 0x54466f4d578eae 0x384616887249c1b)) (q (w 0xcb425581f70951 0x177c3198675065e 0x384e18385e70bca 0x385640a81630ded) (w 0x2422708ce110df5 0xe8a70bc27500f6 0x117421d4e198972 0x2db45374e1b87ca))) (q (q (w 0x2b92537c3e5129a 0x275e38b87d513ae 0x1bec386815b0e09 0x54e0a9872c9c3b) (w 0x387e149821118d1 0x38863cd8a550e95 0x388e1c6854b0a4d 0xdd65a883750691)) (q (w 0x32f60228cbd0f55 0x187c45d884f0552 0x36a43eb4e25911e 0x1164712867f1c4f) (w 0x28448888b90faa 0x3e2712c7050f26 0xaa462a800b0056 0x223c30f88bb025a)))) (q (q (q (w 0x15ec5d885930d86 0x11643b087c30fae 0x32f207cc0a11222 0x187c45d82a918aa) (w 0x3e265ec0a1111e 0x1f547128cbd0cfe 0x3e638288b90f26 0x1b0c4c6857b0fad)) (q (w 0x38961b2863e997b 0x334154800b009a 0x176430f88bb019e 0x12a41cc8cbd111e) (w 0x1d843e187cb095a 0x32f6050891108b2 0x223c30f8dab1175 0x3e40638cbd0cfe))) (q (q (w 0x1e4c3ea87050142 0x220c6c040f99172 0xe2405d4cbd8f9a 0x34941aa886108ba) (w 0x138c15085949b57 0x223c34488570262 0x13dc33f86750cf2 0x1b742ab87430952)) (q (w 0x31c5198d4913d2 0x376c4ea84b10a86 0x1f5c3c9834b008a 0x1f546c080bb077a) (w 0x117429a83890796 0x36ac3e7844310c2 0x8ac06342a18f9a 0x198633082ec89c7))))) (q (q (q (q (w 0x63448e8dfb1bd1 0x1f340ef82b70336 0xa8421d4689827e 0x11fc23583db0f8a) (w 0x341c08181250f8e 0x1ec46c80e71abe 0x1f5a092c13f0106 0x49460e89e593ca)) (q (w 0x4fc34481e5040e 0x1ec176830104aa 0x73c177825d0f26 0x1f243d580e70c4a) (w 0x1f1451b89f6824b 0x230c235879307b6 0x3ec08387c70936 0x1ec46c80e70212))) (q (q (w 0x1f1224dc0830102 0x121423583db197a 0x444081831d0f8e 0x9f412e879313ca) (w 0x79417782ed03da 0x236431280e705c2 0x9f60e787c900f6 0x28dc6b2886101f1)) (q (w 0x246c3e283910876 0x230c235846d07b6 0x1eac08681010f8e 0x241c026862f04fa) (w 0x1d0c0978045009e 0x1f0c3e680c70936 0x23642f280e70ec2 0x1f4c041807b039e)))) (q (q (q (w 0x3602026c7c90a0a 0xbbc12e87931212 0x39c02681e30f56 0x20403d81cf0c4a) (w 0x492026c7c90fa6 0x1f4c3e4804d1ad6 0x4960588a46809b 0x9f61fa81091b4d)) (q (w 0x369a18ec2771531 0x18be1fa849b8206 0x19d43e482650fa9 0x11fc56c8cbb0bca) (w 0xfd408687ab10fe 0x11431787250646 0x369a191c27d0e86 0x18be19187c507de))) (q (q (w 0x1f243eb83111601 0x110c43f8ad908fe 0x1eac2b98a030af2 0x1c94086808100f6) (w 0xfbc13e862f0206 0x328a13ec3230f8a 0x26343ea4311863a 0x215c2bc87050f92)) (q (w 0x1eac07981330bd2 0x1d0c022827d0f8e 0x3042b987930622 0x27405f80b500fa) (w 0x1f22191c3f30f9e 0x51c317c4431c4e 0x15c65146898876 0x179433a86890dca))))))) (q (q (q (q (q (q (w 0xfcc3e780450266 0x1eac13e87c701e6 0x107423246898e0a 0x1e4c13a80870ae6) (w 0x10ec38286890142 0xfcc1918441069e 0x107415087c8883b 0xa861f983230876)) (q (w 0xa843a180591a05 0x18ba150c7cf0622 0x1b7409785e50cea 0x10ec02c80570e86) (w 0xa84041807b01ce 0x328c13e87c7008a 0x293436e42a18f9e 0x3302188c13f02ae))) (q (q (w 0x318c39f43238396 0x39c5f987c6883b 0x2314096884f008a 0x1592317c0ab0f9a) (w 0xde41a445658af6 0x2764293437996ee 0xfa41c68b571b4e 0x95450046898abe)) (q (w 0x15cc073847f039e 0x369c43f83110a4e 0x157c13e838d16ae 0x1f241e186890f56) (w 0x16ec174431187d2 0xecc42f43e98cfe 0x1f409e43b395e6 0x147c0738743129a)))) (q (q (q (w 0x23641198a390dae 0x21ac2a18675018e 0x1a261c084850896 0x2fc3a18de90739) (w 0x10dc220845d013a 0x1a243e283e50f92 0x2fc02d46898f92 0x230e1f383c10882)) (q (w 0x15e430f8b450ae5 0x319c0af84af0cfe 0x8d43828e03031e 0x1e4c063853b090a) (w 0x382468283e50f8e 0xd541db84bd0622 0x1f242a485550786 0x1f344d387d70faa))) (q (q (w 0x12f2188c3d30dca 0x230c11784f30542 0x269c2a783110782 0x148429383d30f9a) (w 0xecc68244af8a92 0xca1d9c5490a9e 0xce3e48467090a 0x1d0c36e804b145d)) (q (w 0xf0c08486e50f92 0x13444548c381ce 0x230c063838f0dba 0x149c25787c50896) (w 0x1f241e1838d1682 0x1f341e783d30faa 0x18bc3d5404d8a92 0x8d40d3855f1bbe))))) (q (q (q (q (w 0x36043c988c5008a 0x112c256867f111e 0x14bc28b462f8faa 0xf0425883810bf2) (w 0x16942d485ad09da 0x12415e82c50696 0x23146378a2b008e 0x6840e787930156)) (q (w 0x1f2c11a8233031e 0x8543eb87610f86 0x1a4c33f861f111e 0x134422584ad0cea) (w 0x1e4c1db893e8b53 0x223c2d48045118a 0xf0c22584ad0cfe 0xf0c3a186dd0c5e))) (q (q (w 0x1f543e4854f0aaa 0x1a246f545a98dca 0x4f404e83570b4e 0x1f3c3e4844b0842) (w 0x26d43d5838f0f8e 0x39c2e28a388b4f 0xe3c3e3855f0b4e 0x1f5c3e689a7079e)) (q (w 0x19d446c89010842 0xf0c3ea844b095a 0x108602c85550f92 0x55c0af85fb0e09) (w 0x25920afc6e50f92 0x16427589f50a3e 0x1f4c1d1892a8b4f 0xd2c51586df013a)))) (q (q (q (w 0x1f1c11a85a709da 0x24041c780591226 0xf0c22584ad0cea 0x15542d4815f0842) (w 0x10863ea87c90a9e 0x15561f58b251661 0x2ea2210c3d30841 0xc442208437082a)) (q (w 0x1f344d383e514de 0xae43228e088623 0x215c4c688690f26 0x1f5422c84ad0cf2) (w 0xc443e945a78f92 0x14ec38285a70af6 0x269c3eb87d50786 0xc4621087c50f9a))) (q (q (w 0x57e1e9815f0db9 0xcc3e343118622 0x1f441d987d3009a 0xc4406387d70a82) (w 0x12bc1da88828067 0x15042a187d10f9e 0x13618880c70f9a 0xe3466a43b3817e)) (q (w 0x1f4433a84af0956 0x27409885410bca 0x12c01987c5009a 0x31c3eb87c90786) (w 0x136372815f0622 0x1f1402683b30e85 0x31a019c3d30066 0x3cc237404d9596)))))) (q (q (q (q (q (w 0xe04188c3db02bf 0x20cc18b87308767 0x208461e87ec8843 0x12be26384c10ffa) (w 0x331a2d3c44b0851 0x15ec33f8d370c76 0x203a2d4caff04ca 0x17163f88831067a)) (q (w 0xad415b81c91885 0x150c388462f8996 0x2cbc422884e8d13 0x1fc602586f88fdb) (w 0x150c3a88cdf1001 0x230e31d8ba09117 0x35c2212c8e50849 0x37f425e491b821a))) (q (q (w 0x1fc03d8da693b3 0xeac1d7855693ef 0x5843108e1c875f 0x31a310c13f15b2) (w 0x11ec5f34a0180b2 0x2b240ab4a4d88fe 0x2bce49580c69593 0x17c2598c10715b1)) (q (w 0x2cc4196863504ee 0x12e44334b3181ce 0x150c2a087310e66 0x15442774b45818e) (w 0x25e25d0c23516ef 0x281e1d183f5140e 0x30f615c86731691 0x318e09f813715b1)))) (q (q (q (w 0xe8c39b872d15fe 0x15e41f9872900fe 0x1c9461e80850ae2 0x359a633ca0712ba) (w 0x318c392844b1b92 0x162c53787290e5a 0x9dc03e826f0e72 0x319c2b785770af2)) (q (w 0x1cdc1d18a070e56 0x2ea420a8d1e8adf 0x281e21b8441016a 0x29be22080b51ac1) (w 0x319e0df8019034d 0x14d442880690aad 0x8c29d83d30692 0x21461b98a290a06))) (q (q (w 0x21464288a6f086d 0x2d12503c3f3140d 0x146428d823110f2 0x155a514c56f18ea) (w 0x14ec4d383490a6a 0x281c1b98a290042 0x6040e281cb064a 0x1cbc1f988510306)) (q (w 0x1cdc633856f0976 0x72c1aa8a068397 0x2d2439241cb8e5a 0x21462a1871e8a6b) (w 0x13ca503c5410e3d 0x8d4191824d1832 0x15bc25c8cb51596 0x1c840738a5c9453))))) (q (q (q (q (w 0xc9444381eb0f06 0x6040e38dd10696 0x1c6c22584f30306 0xc8c01180210b56) (w 0x15c02c872d0e4a 0x1ca439b85410e3e 0x15bc25c87330396 0x150c50040219452)) (q (w 0xefa514c0210e62 0x8d438f406b80d6 0x1ac0118543038a 0xd5c3988a29113a) (w 0x2312010c1cb0042 0x223c30f8331175a 0x112c39640238c76 0x1ca439b859300d7))) (q (q (w 0x2cc0e38024838b 0x1b0c0118721055e 0x2ea42bc8ad9038a 0x1c6c0e5872900fa) (w 0x1b0a012c7250042 0x2b640e281c78046 0x71638d87250e52 0x1c6c3928ad90045)) (q (w 0x199403589869453 0x1cdc2b983d51452 0x7142bc87290e36 0x305c13241c58396) (w 0x23343968a2998c6 0x204042884b0c3a 0x307c39081c504aa 0x1cdc010871b004a)))) (q (q (q (w 0x2cc2010c1cb0e52 0x9dc43c82ff0602 0x940f18850804b 0x128c658872b12ba) (w 0x1cc41a283430e72 0x2f242b784bb0e4a 0x55c52740258042 0x14642ab823900d2)) (q (w 0x1ce45c083bf117e 0x1cb422580250e46 0xdf41bb83730e6e 0x15bc25d85050e4a) (w 0x72c39480211792 0x2e1c02c8b788043 0x2ac052871b0df6 0x2ea40408a28804b))) (q (q (w 0x164c1ea85790ae6 0x198c46686b9085a 0x94154861d11da 0x112c0c781a10e42) (w 0x12e427581cb0e52 0x1cdc010872d18ce 0x12e43998a070ade 0x1cdc010872d18ce)) (q (w 0x2cb44ae40218ade 0x221c29a402588fe 0x1cdc01082b91c22 0x38444438b488043) (w 0x68a034c7370572 0x110c2258bdb16d6 0x15e457f41c58e6e 0x2ea460b86210e52)))))))) (q (q (q (q (q (q (w 0x242470b807f0182 0x1cdc00c806904ea 0x1ccc50387250e5a 0x15bc39b80190972) (w 0x31cc07040698e5a 0x20403a808301be 0x4fc0b08c630df6 0x86392872d0042)) (q (w 0x11fc4ae8cb11b91 0x15cc2bc8bc511de 0x1cb439b81c50106 0x38639280691692) (w 0x73c0e5c5170e65 0x11d417c83810a3e 0x25742cd83010d26 0x2f1447786b908fe))) (q (q (w 0x15bc25887370b26 0x1a45a487390e5a 0xd162b985790e4a 0xdde0118665130d) (w 0x1cb4395895d147d 0x1c6c1bb872886fb 0x1c841be810b07de 0x39c39280691692)) (q (w 0x84070437787aa 0xdf60e2872c81c3 0x29341c0851f0395 0x1a4c46684a90b2e) (w 0xcb447786330c72 0xbfc17d81cf0602 0x1cb42b784b10e6e 0x1c940348b490e72)))) (q (q (q (w 0x12a41fa895c8397 0x1c8c5978639119a 0x1ce4396837d0396 0x8439280691692) (w 0x7145e241cb81c2 0x72c2b98c170af2 0x2d24396873701c2 0x386010872500d2)) (q (w 0x18ec19682771b91 0x2d2460b84a90cfe 0x35bc010872500d2 0x1cb42b780e10ada) (w 0x8607080810e6e 0x18ec2cc40e180fa 0xd120e5c6651202 0xc046e482fb06ee))) (q (q (w 0x1ca21a2c0e10e4a 0x25740e583ef085a 0xf54010809d0e72 0xd1447785790ae6) (w 0x1c940348b490e6e 0x18e446684a901c2 0x2d243968345065a 0x1bea034c72500d2)) (q (w 0x1cb456c81610162 0x1a2010c0210e4a 0x863968021038a 0x25c418082fb1b91) (w 0x2b4c4ae8725187a 0xfc404187370e72 0x2d46b78c850042 0x1cdc2258bdb0346))))) (q (q (q (q (w 0x259c4cb40698886 0x15ac319842301c3 0x1c845a48022838b 0x1a6034872c868b) (w 0x318a035c06b0e6d 0x68c05a843b0106 0x351c034844300d6 0x1a8c4be80e280d3)) (q (w 0x1a8a035c08300f2 0x1ae03580870122 0x41c1388c310561 0x643964377817a) (w 0x35e4040890906fb 0x1cf223ac0bd0e6e 0x1a439b87391b92 0x23a228bc0210e6a))) (q (q (w 0x30f411f8c171b92 0x38440b486db0e5a 0x1cdc09b813f0a2e 0x30b229ac0bd00d2) (w 0x11d438f85350572 0x55a23ac72506ee 0x14d609f813b00aa 0x1c941bb84750a2e)) (q (w 0x4fc5644377817a 0x259c5cf847888eb 0x11fc4ae8a270216 0x2f141808dc90d72) (w 0x1ce4569873d0b26 0x8439a872d08ea 0xddc5a480690e6e 0x15d40d143778e4a)))) (q (q (q (w 0x34fc11a81a1068a 0x18ec1988da30472 0x3724361847f12ba 0x2b4c39e8593178a) (w 0x8439a872d0e72 0x1c6c39280690e6e 0x2e2c1be434586ee 0xae47088b490166)) (q (w 0xd163928737068a 0x1ce46e48c170c11 0x1a401087350e6e 0x2cc15880810e5a) (w 0x1cdc70882b9187a 0x2d244aa87251692 0x1cdc1bec2b91c22 0xec439944758e4a))) (q (q (w 0x21a42a0895d0786 0x11d43968ad3178a 0x1cdc01083450e3e 0x22fc5e3434580d2) (w 0x1504180895d17ae 0x1ce4569873d178a 0x8439a85170e5a 0x293223ac0690e6e)) (q (w 0x39c5e284f50772 0x1cb425f8d3f045e 0x223c6d18b35025e 0x164c6e486c30c76) (w 0x1cd439c8ad30e7a 0x1c6c03487370042 0x1c7c1a2804506ee 0x1cdc1be872508ea)))))) (q (q (q (q (q (w 0x861bb8ad90e4a 0x2cba034c0551105 0x39c5384345919e 0x2e4c2a9877686ef) (w 0x28da1bec355169a 0x4f223ac3f3017e 0x116453d4517813a 0xd5411789648aa7)) (q (w 0x23c4155456d9726 0x63c09f809d065e 0x15be11b88c71256 0x14fc3d389411061) (w 0x8e441b80590ade 0x1d5c3ea89130eae 0xb9c07381d5039e 0x20c20eac7bf05ca))) (q (q (w 0xb9629f82310342 0x4c4096804907b9 0x15be2258bb085cf 0xcfc1af8af50fe9) (w 0x130c1c688e70caa 0xa1c41a882f0b5a 0x164c2ca823b047a 0xcc457285410a86)) (q (w 0x19e431d890110ae 0x20843b7867f0cea 0xb4423381610f16 0x358a143c4590fa6) (w 0xa1c254847f15d6 0x1f4c0b0878b07a6 0xa1e41d871508b2 0x1fd219fc4851079)))) (q (q (q (w 0x110c606859796c2 0xdac2c08c868b33 0x164c2e68a250986 0xa1463f82d10aa6) (w 0x1dbc11d883d1076 0x1344402878b1042 0x243c33f85d90c76 0x12a433c88570cee)) (q (w 0x20ea2c0c7d302c2 0x1604198859b85a2 0x584254867f0c76 0xfdc402833f0fa6) (w 0x116441d433f8f16 0xa1c38a833f07ef 0xcfe2cd87d2850f 0x16542038aaf1161))) (q (q (w 0x2334254883b0b26 0x258431b863910ae 0xf141e38599067e 0x1c540b088210fc6) (w 0x20bc14386f50fa6 0x2cf219fc78b0a86 0x16060b082d108b2 0x1e2c19f859b9076)) (q (w 0xa1c37a87d30e2a 0x23426d8586867f 0x192432385cf0d66 0x34441d84090b26) (w 0xf141e385990952 0x5c0be88210fc6 0x233431b85d510ae 0x150c41789610c72))))) (q (q (q (q (w 0xcfc16681610dea 0x1f4c3c58715050e 0x1e2c14386f50b36 0x5e40987150fa6) (w 0x1ef2068cd250fe9 0xae444789551976 0x5c2b784db0cfe 0x204c22587d31196)) (q (w 0x20145928aea850f 0x1cd401e87bd1c1a 0x14dc63a84ff050e 0x1e940e6891d141e) (w 0x2746d587f50156 0x5c40987d31046 0x150c417883b043e 0x150441a8239107a))) (q (q (w 0xff41f042878f16 0x112c21682651b52 0xcfe05a8daa859b 0x19d458384610599) (w 0x17a42f288fb0c66 0xa1c098883b107a 0x204c410876f043e 0xcfc3fa87d31196)) (q (w 0x150441a8543105e 0xa1e41180170f16 0x36a423f8aeb1009 0x204c22588cb04ca) (w 0x1e9401e8c52859b 0x2ccc15c82c30f7a 0xb3433f863b0662 0x204c2258a0d0e6a)))) (q (q (q (w 0xcfc3fa87d31196 0x20ec41e8823002e 0xb0c676894a87fb 0xff404e80b30f4a) (w 0xcfc3fa82871076 0x15042a18835105e 0x232c409878b1046 0x2132143c0170fa6)) (q (w 0x2d0439a80e7062e 0x20f41c683cf157e 0x1f4c465878b1046 0x213219fc2870dea) (w 0x20f45a0830901ce 0xcfc3de838d079e 0x1bd43e988cb1046 0xcfe6ea878b050e))) (q (q (w 0x4ac19f805b0761 0xef219fcdd5050e 0xff6143812b00b6 0x223c1808d6d1b99) (w 0x293c33f84a711d2 0x4ac4098da9090a 0x3754282804b047e 0x1bd419f8543100a)) (w 0x1e2c3e988cb050e 0x813 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(2,2028404385679464301660220191490057),(8,103375185313602399407587400),(10,130868802688602808906743815),(11,133052585148530),(12,126456119107681),(16,1277980),(17,130869429999517199419834399),(18,13557268573),(19,128658296782878),(25,1712192),(27,2028404384167864260245419238465542),(28,129207784546474),(30,1058448728380383377),(38,91269197053998),(40,19948973277227347091734534),(52,8523422700977024843921),(53,534846620821112814623561818262),(54,7674638264414590042248),(55,7674624745370176069774),(56,792721505079378056),(69,58654213782778251633642296189116481565),(73,129757942775889),(76,65289853400915678606860438),(79,14564114486),(87,100617059385513),(93,125358554300614),(99,1425454),(101,12215115830),(104,8929264581946668630102),(110,15369224225),(112,15237573621365682618418),(122,69521130730622216419066004),(123,1040432130981806131),(124,71031107201812666079772703),(135,2535600816706162261670368614023197),(137,156547503123621811077211596800598703620128),(145,66497783078335928956305556),(146,96217938993297),(148,8597218666330316988586),(160,66497856766229733121884193),(169,702614322790277145),(170,711654513232322591),(171,10470162465),(172,94909605356646480700850202),(174,83572547919905),(175,12765556771658043711519),(186,262473513392659557448776220682),(187,203417369329699),(188,8929187968523784953945),(191,14905419600110310195234),(200,11437526291494759424041),(204,10847144907794660253702),(209,1753174),(210,16308986039),(212,27808651527870649867649038),(221,100617193595030),(222,63774047033422727061168142),(224,711631420401696798),(226,3579439765654531617179110517549393493321203744),(227,113944468524912390973947935),(229,849264650346164774728439889952),(230,1040432130579177617),(234,8633913962000344662043),(236,10994736874783114616842),(237,10994736881380184383498),(244,73450877464594764998754476),(248,2332739577330310856679650824142879),(251,25942769225122153660669548427196984680334556897306),(256,128452353101016640017219596),(263,837753097937174585),(265,126454440779806),(269,3288653839),(290,247603725700719154157431570448),(293,824254950418817166),(303,163425616602537183590800769030),(304,1378164161762459699),(305,1378164162030895155),(306,12987052816778924843040),(310,73450656103665879947215002),(313,846779544954421390),(317,34456821090474779031453702),(318,1094503916765306944),(321,127008761045161),(322,114859759342597481028821024),(323,1089966777066995743),(328,1103507265045233832),(330,1035947773344825441),(336,8966176092193540923456),(356,11806208973589042167833),(358,106394401408633682827034711),(361,2028399433919380983149711151349784),(363,2434136759790973803798492227059736),(370,6752301060730790019179),(371,7890565457472423925014783756255249),(379,842273747243450525),(392,104576326557677776622018591),(398,1094503914618085530),(401,15637545097),(404,26599578080260235488075790),(405,1058470170803470504),(414,12987052816778589241376),(415,1089991518024777759),(416,14794739153262386675778),(418,13023964301730452537376),(422,1468229558448218118),(425,127008761372873),(438,1026941125120966798),(439,1026942225639669902),(440,8670996655768476369050),(442,1058471271456252108),(443,87421241008155),(444,8966176092744169758924),(445,564567458592767445992035500180),(446,1040455773166420145),(447,127008090169480),(449,12765628834200420605963),(450,32039338462682140754927626),(453,71032804604058107328569498),(455,120408268595264),(458,1058442131310518414),(462,309514329630138465305336471574),(465,16309305499),(466,13758939278),(470,129206643695786),(471,127558181560496),(472,129207314808974),(473,104579573292723340455665695),(484,102265050865722),(486,125358554357905),(491,2332724718724998253256490438705158),(494,117570471193471488694116358),(495,32947139636544433371283490),(496,1522279352254496851),(497,12618090910408166268950),(500,1589803657770450986),(507,1089933788496732185),(509,103375628089504463476801558),(510,8929160991460268326943),(511,7018003432872599576236663391862794),(513,511805285337479959051515517612377982173218),(514,309521584070535900715809177632),(516,599215572969437476754308128799),(520,1544751716363321358),(526,819742003264143393),(527,1697892797673570336),(528,1035913683047817277),(530,529884280459922632698105167897),(531,133605428519069),(537,1026940026482221198),(540,8412683686993852940441),(561,4464634531228745654297),(570,133606166683807),(588,2211030263823540322784191168659484),(589,129207314825373),(592,36573843362462369485094944),(599,1666464917665529957),(601,194620672491619),(602,15772262570),(603,10847144907794660253719),(605,15705358563),(606,16242229475),(607,16242262243),(609,31738066224962816346259490),(621,4612122915974116999197),(622,71946777714159531832689697108019986472),(624,4464575984432851640345),(625,97318255845422),(628,128106460790951),(638,1621353597059530792),(641,128108541313192),(643,129207314784426),(646,129758144512219),(647,63145348290970494991996903881921765402),(649,123617129618052973334986786),(650,1035927981598785678),(651,87421510336535),(654,68915671633582329186009230),(658,1094496219580260511),(665,128658297241686),(666,87421644619809),(668,127557107581101),(669,14430150809),(670,130307833028780),(674,93696068076206599713513494),(678,126035128903319903525101618),(681,309521583664748077784295014425),(682,1026941125859541149),(687,15705358400),(690,916113412467674390415538610231),(693,309519768837001462063827255318),(694,70730683861151237516157099),(695,106390084357094681826557981),(698,120960977658043),(703,2535600816706162261670369016897568),(704,36573585072016539659739153),(706,4427745561524495106099),(709,16443408564),(715,1089998117913116758),(722,1751936541212622854),(723,12618117935304398225478),(724,2698703259873012665795882556339212160541655057),(725,702640713217089569),(726,14315123789751604543522),(727,282280554242613596177798856738),(728,1823994135250550790),(729,1842008533760032774),(730,15089887040847405711394),(731,3449143),(732,3514655),(733,3547451),(734,37782916774058281973399612),(735,101167351988383),(736,824246153520562329),(737,3318025),(738,12987543773460409483296),(739,3481873),(740,3547409),(744,3579078226246335963158),(746,3449113),(747,3514649),(748,3547417),(749,113643491624268673533354039),(750,87971601817753),(751,3416349),(752,3514653),(753,3547421),(754,3383583),(758,12214599737),(759,109962371203209),(760,1032515441575152628765896966170),(761,14794739135668052885538),(762,14499591248083033849922),(763,96218407903247),(764,215511393419310),(765,10671595673),(767,247616118444883924500302872582),(769,32947139636541134836424714),(770,224307486441518),(771,3383599),(772,309521584070576447957808676896),(773,32040223946949318993838090),(774,3186995),(775,127008023134391),(777,34456821090472030252384262),(778,117570471175457090184601610),(779,69521130627034477657006225),(781,160949132097927575430135726094),(783,3547447),(786,3383611),(787,3416379),(790,14020088512500852293692),(791,8597025012095827361942),(792,15637995687),(797,3547457),(798,3187043),(799,2028471240184721324206693374050310),(800,3187015),(801,37783211994006760236449824),(802,127005942538415),(803,14942313105852063088706),(805,3318099),(807,455609692782968003228951773320),(808,96722736381093845670412320),(809,11585253399457786454071),(810,3187027),(811,1801502529151467603),(812,16443482301),(814,8634121175972521050284),(816,37783211921946417352228890),(817,3514711),(819,2842945),(820,27808651527870649867649046),(822,3514715),(824,1044962122311065775),(825,14161477815),(829,9530122311),(830,1441255788969852960),(832,11585118278274758623261),(833,1418702609883955260),(836,126454038126616),(837,98418036039830),(838,15503909019),(842,11745443985),(843,55616786528941771532173456),(844,1819514179955556396),(845,6973684499365963677840),(846,11806208973589243494429),(847,2454431560583041301546289728946210),(848,85768417288256),(850,1053945129088696474),(851,8707921672960638042284),(852,13688047119174080364604),(853,3416435),(854,3449203),(858,7870367244415686452791706793541649),(859,15772377181),(862,16443408569),(863,34760011924705551143452694),(866,36574286156395326617550880),(867,8966144560948835704986),(869,1950089428668399638),(870,29319808829440772280672285),(875,12765561280205473407007),(878,10604380193),(879,12618090910408166268998),(884,12765583798204147130397),(895,4464548965583463874585),(896,100065759207481),(900,708154901664426648692720926751),(926,309521584070535900715876286496),(937,128653464518689),(941,7859258829188887683222),(946,309521584070576447957741568032),(954,114362498277535),(958,52178486817342868605389232924977979442),(959,963870386419859479),(960,103370832332375810365915223),(961,133603280773274),(962,127008023134231),(963,27808651550416138681237526),(964,27808651491857247890653213),(966,1059731987518848873676346228762),(967,16926990841650492131713038),(971,1414224301640867890),(983,963872582959571002),(1012,968370137823649937),(1014,309512515282083774287235506198),(1015,11843327642267988451354),(1016,648586519216644111),(1020,117656066662489),(1045,96720780868629031452672029),(1056,125359158403281),(1057,129207314751630),(1058,2629919),(1059,19647258430245742634549270),(1060,126454038577241),(1061,11437373169657520209951),(1062,19647258389713345988214801),(1063,10551947470165694996502),(1065,29319845736440270149992480),(1066,19647110820264355939172366),(1067,3449209),(1068,15385102504420222361626),(1069,70426459684953573556682784),(1070,837722313356206107),(1071,1094503917638443206),(1072,1026940026482163865),(1073,284755528881373903497283764246),(1074,27506087995559712257204238),(1075,1058470170803519662),(1076,36574286124865180886564896),(1077,12987070831177367224400),(1078,2892063),(1079,3088695),(1080,133605160050847),(1081,37782916774043986778521632),(1082,2892091),(1083,133605428519071),(1084,12617998506),(1085,16617053857906804222971016431100248073),(1086,36574286084320138245832736),(1087,129207382008018),(1088,309521584070553915114117136413),(1089,1040456872677785742),(1090,1026940026280788110),(1091,133603012305049),(1092,309521584070549424160954171448),(1093,569518310358178036727345963040),(1094,126458200146062),(1095,3547423),(1096,15975290227836303171598),(1097,129758144512043),(1098,1058448728514674830),(1099,129206576586894),(1100,87971601817742),(1101,86441553801713007995387935),(1102,10738720910),(1103,3732416480631746550397719739105311),(1104,15237960912789815353375),(1105,10551947470165694996494),(1106,601676641603635984366515249166),(1107,1040440377856114857),(1108,29319845686888028321480733),(1109,34458075451054643992690728),(1110,968374535870169230),(1111,11437526296992653131814),(1112,1621353595046060072),(1113,11806479192865622130736),(1114,3911169165216524091398),(1115,309512818472836928721450778650),(1116,12215058489),(1117,10551974489564368805902),(1118,2629947),(1120,19647258394216945615552526),(1121,130870831952068450076327953),(1122,10551929453568162258958),(1123,96218006151322),(1124,29319808829438023770046493),(1125,16241279009),(1126,3514721),(1128,1445708812874547232),(1129,29319845686869884500394006),(1130,309520072249192106574746091552),(1131,262474119626695491017844785186),(1132,3383643),(1133,96768768655505),(1134,2842939),(1135,2580767),(1136,66196141946244982651985978),(1137,37783211917454912755327005),(1138,117657945710681),(1139,127008023118026),(1140,29319845722916825407553568),(1141,87420771762222),(1142,3383607),(1143,36574286084320138514333728),(1144,2629943),(1145,19647073926779507122053142),(1146,1032515439619671655611281924127),(1147,2810167),(1148,16926990787607296603275286),(1149,3449175),(1150,1292580927314640918),(1151,1292581477405999126),(1152,3383639),(1153,309521584070549423609117614102),(1154,10588822942266880737311),(1155,14942159963120948469775),(1156,1040432131183337622),(1157,117659958714422),(1158,2892119),(1159,3416445),(1160,2214846489),(1161,96768768688287),(1162,963869287847886934),(1163,14315123807345938333762),(1164,98967590600828),(1165,120409074098346),(1166,12282405017),(1167,133605831188693),(1168,120407261962393),(1169,102815075917977),(1170,16309330098),(1171,6789108968389319205000),(1172,284753715345052498618726211606),(1173,96217939001494),(1174,1094504467595583658),(1175,3416411),(1176,2842967),(1177,1094503917571162290),(1178,118211460276366),(1179,12765664863547799822362),(1180,127006881996969),(1181,936857585822449808),(1182,1040428282691272873),(1183,1044962120432017583),(1184,1040432130981970062),(1185,85766269542459),(1186,8929061886975671803965),(1187,124829265238709666251997271),(1188,1053928081825734717),(1189,19647110820264355939139598),(1190,133605831123122),(1191,981870487116439579),(1192,15369650290),(1193,102816686727318),(1194,102816686727321),(1195,227808473501008997628787286042),(1196,15704260655),(1197,15704899680),(1198,14631010397),(1199,129206173802669),(1200,11806208971939372072977),(1201,287236849089221411937397956634),(1202,128657491804302),(1203,3383667),(1204,3039553),(1205,986375740105891990),(1206,968361341596418201),(1207,517286689366230118061172669833153459150879),(1208,37783211921949166198521888),(1209,309520072027714081350872203293),(1210,3039543),(1211,1094503364862263450),(1212,133605831114962),(1213,119857371365409),(1214,102816753819802),(1215,37783396497499936803749944),(1216,1855518784631537696),(1217,4685689757393953241241532473016346),(1218,2028404386284037923462673126735878),(1219,12617969311018801094687),(1220,1693481561117065272),(1221,13872496542212319518776),(1222,13872496542762679066649),(1223,86869271273502),(1224,1062978718233125037),(1225,128649974456375),(1226,828762947891413043),(1227,13651153631026661179442),(1228,4464580488031405129753),(1229,128655344148651),(1230,1053944579131490446),(1231,986400482137440410),(1232,83567246254135),(1233,19647258443765338347929626),(1234,66498447071048940483936400),(1235,15302557905),(1236,309521584070553912365539541018),(1237,14020088509751603503133),(1238,85770296361021),(1239,96718529974000387191210001),(1240,1053921484755968033),(1241,96216797241383),(1242,1058448728581857422),(1243,819742001720664094),(1244,13651108582383788974135),(1245,120410953302203),(1246,1022612225890252600466699935773),(1247,120960977617083),(1248,103915594293390),(1249,96218677321870),(1250,11585073225236054728730),(1251,8486322015906839584791),(1252,15503999177),(1253,1693488158186602552),(1254,87421577265242),(1255,13873000948669119651865),(1256,1040455769877454919),(1257,1396207697464320022),(1258,15772434637),(1259,11806600820294681067575),(1260,8929246551607455588502),(1261,118761685852310),(1262,134702590918808),(1263,1094495120404332698),(1264,127558852731046),(1265,122407096840658888262115334),(1266,85766202433595),(1267,8043613682685285965914),(1268,114362766712991),(1269,14430060745),(1270,122105197422654854925770786),(1271,12416557208),(1272,8634116677871190278348),(1273,13872496542762007986201),(1274,111063963394207),(1275,15772377239),(1276,1414215499172503594),(1277,1094477526070509718),(1278,100615985537169),(1279,2398324453952106733582),(1280,10671480878),(1281,1094495120471548054),(1282,1292583126337929242),(1284,1012672734756945604285275889698),(1285,96218878656654),(1286,4612122915974116933661),(1287,1089970077414260850),(1288,819734301381173264),(1289,120410617782426),(1290,10551929440923711389721),(1291,284361177655804617240852458975203837999482091549876258),(1292,133056142303399),(1293,96768433053742),(1294,27808651491856696322809878),(1295,1099011915513651410),(1296,1292566082363932698),(1297,26296202859679909463449614),(1299,986391685037965471),(1301,29319698144468883111936022),(1302,29319698112917294823981078),(1303,29319698112917294823981070),(1304,10551803340134145040406),(1305,129206375014545),(1306,123617277192009961460531234),(1307,127008023134358),(1308,12765709902292852490266),(1309,1058473470949195949),(1310,240188176272918688670088126495),(1311,29319845736440270149648410),(1312,109963579097225),(1313,127008022642771),(1314,133603213525146),(1315,788217356233130129),(1316,10671562897),(1317,1099011914909311159),(1319,309514329630174497402702397472),(1320,1058470171944370350),(1321,1396214294534086678),(1322,26296202859679909463449626),(1323,16926990841650492131721238),(1324,14564376781),(1325,26599578134303431016497166),(1326,26599578080272879938953242),(1327,127008761110697),(1328,819723859510845494),(1329,133605160050871),(1330,859185701154617269142688104474),(1331,4612095886679368613917),(1332,309520072655047512639608127520),(1333,52174511276858908223245567086349860904),(1334,571996609764109550677863374870),(1337,1418687215110324256),(1338,1589839395187032124),(1339,2398346975798534291481),(1340,1094495670428688586),(1342,126456051449903),(1343,127008090284242),(1344,13288718411),(1345,10551929453568162258970),(1346,2515308503280075497729613917339700),(1347,10604183585),(1348,1589819052812550166),(1349,11437526317883373985814),(1350,1040455771153162409),(1351,11806461178465904492561),(1352,127000640020519),(1353,13959807051),(1354,297140974714950986839901093940),(1355,128655074705455),(1356,1058448728716075162),(1357,1288108110657085466),(1358,8043600154838469697559),(1359,15200680130468276559932),(1360,129206173704365),(1361,37783396492986989851140125),(1362,299616249518986732073845473305),(1363,19647221536757595215470614),(1364,1414228693312036906),(1365,309521584070549411513952870417),(1366,12618009843415447429145),(1368,36573216146123571549315086),(1369,32947139672586426409041964),(1370,63140865388218089759925032312006836290),(1371,1765468785135386664),(1372,74051171000361621958098976),(1373,13651113095330674655303),(1374,3579060207452397232153),(1376,118761685926043),(1377,534850550051423518200377278608),(1378,4021867630863151349766),(1379,103916131229862),(1381,96218408689806),(1382,120410079993883),(1383,10552235715936553009183),(1384,118207567044691),(1386,3039579),(1387,29319845722916825407553565),(1388,10604478497),(1389,113652309244507546731610184),(1390,64987511270063823201181838),(1391,52174349017582079009859655311515041832),(1392,1026942225639629000),(1393,68916704736807853516595336),(1395,118761685827735),(1396,10201727009),(1397,15772385499),(1398,11806735945873540644896),(1399,123615100291544634567647238),(1400,8966176092744169717970),(1401,87421510402094),(1402,846853145309220565352855535686),(1403,7708093146764150929878369727389722),(1404,130872714015405558066536474),(1405,129207784661197),(1406,113652309244507546731610189),(1407,36574286124867380379582496),(1408,37783211944482009621430304),(1409,20771641845889226296923010266824966161),(1410,711654507394080798),(1411,11806479223652350337056),(1412,14905428604010761609222),(1413,11806461178467179749408),(1414,542278793642921171429886263318),(1415,29319845722916825340444701),(1416,16443408573),(1417,117269494144196338226946082),(1418,7748434238013682426006),(1419,133605361270971),(1420,101167351947414),(1421,968376734893449369),(1422,1099011915446182062),(1423,13288743054),(1424,1094477526137757862),(1425,133603280773277),(1426,1026942225773822109),(1427,37782916796570231252451357),(1428,259998238514953939953316651042),(1429,517249969341432039186687935647780430217282),(1430,14765744330),(1431,11806479192865622130720),(1433,11806479192865622065184),(1434,11806758473767282212896),(1435,102816619479190),(1436,1558357077607989274),(1437,37781330205425513064038426),(1439,10551785325185745502233),(1440,8412701700842472407194),(1441,391225625814816265119904038942),(1443,16376553698),(1444,819740898450939932),(1445,87421711761553),(1446,127558852821207),(1447,851283146058317978),(1448,129207314882773),(1449,14765744333),(1450,102816485294234),(1451,134705946779861),(1452,10201276503),(1453,8412701696994047139994),(1454,128658296979510),(1455,6715425585332478287929),(1456,15503917271),(1457,13651153631026661310546),(1458,119854821285981),(1459,129206576586950),(1460,15772262598),(1462,133605831155925),(1463,100066161795102),(1464,819741997962543137),(1465,53497365842395795596451862),(1466,1058449279075868826),(1467,127008761061542),(1468,120407194804366),(1469,8523422703179604828302),(1470,124807925784691),(1471,37783396492986988307603485),(1472,13557637318),(1473,571996609764109550677930729494),(1474,711652308370792478),(1475,1053962172861112479),(1476,1094498968963571890),(1477,1040432681274695830),(1478,1040455772025569454),(1479,309521584070576447408052830240),(1480,118210050654367),(1481,127008761372838),(1482,1040455773166420142),(1483,544759813427198308464242081834),(1484,11437499272096421175334),(1485,15369691238),(1486,15436021867),(1488,1040455770481934478),(1489,133606368010423),(1490,9530122315),(1491,725166961449500688),(1492,16376553623),(1493,11585118260682304167978),(1495,134156727582907),(1496,12987070831177165439005),(1497,103366643851418),(1498,129207784399021),(1499,1346612574749278214),(1500,810742502202261534),(1501,118209782366374),(1502,6899893027719043416128),(1503,98967590600768),(1504,133605830893746),(1505,102815008759950),(1506,36574286124867380446691360),(1507,120410080772283),(1509,1094503917571063974),(1510,1094503917638443174),(1511,32040223946949318993838107),(1512,101716571013289),(1513,127008760971335),(1514,842269349196808334),(1516,87421577068602),(1518,981868288160776281),(1519,981886983817895994),(1520,118208238706845),(1521,96768432914478),(1522,37782510941183411468107802),(1523,119857237205085),(1524,37783211921949165929889821),(1525,103366643630231),(1526,1058470170803527855),(1527,299616551934913580619228512281),(1528,120406858768467),(1529,1058471271455735950),(1530,129207784300717),(1531,15704457263),(1532,1053944579802652841),(1533,65289410557456870878118033),(1534,15436021807),(1535,26599578080259685329543182),(1536,128653464035358),(1537,990912328639144093),(1538,981871586695684126),(1539,5829855740962542395422),(1540,14362542169),(1541,15704457319),(1542,1089954680358510679),(1543,12550840477),(1544,12349530278),(1545,1058472916629209118),(1546,128657491828878),(1547,115459191160925),(1548,109412682432649),(1549,103916131229846),(1550,100616052662429),(1552,133602945056927),(1553,515043205641529215043431448602),(1554,702614872478982169),(1555,1040432130981437511),(1556,86446239720617418101612566),(1557,98967590600824),(1559,101167352111263),(1561,129205234262191),(1562,1058442681200779430),(1563,12617998487),(1564,968375087236792473),(1565,1094498966815842487),(1567,1089970077414260853),(1568,124806650757288),(1569,8412557571359201657000),(1570,981870489063325789),(1571,1099011914909573335),(1572,8043618172539943247899),(1573,8412710711340798935190),(1574,34760011924706101771714630),(1575,118209849516210),(1576,1040432681274720431),(1577,69823878640316744065187990),(1578,11437499272096421175318),(1579,8375664084311025746090),(1580,15705358383),(1581,11806600820292197998623),(1582,3039519),(1583,96768767647783),(1584,1040451924875935949),(1586,8929205985121317691485),(1587,1035919732711039073),(1588,98967590600800),(1589,1035926881885814886),(1590,8966144560948835467414),(1591,11437373169657520111647),(1592,702614324535320603),(1594,129757942775953),(1595,990890335050899596),(1596,129207784317098),(1597,777516413555760094553181634604),(1598,8043618171432042995739),(1600,2398328957001978265617),(1601,1099011913835569335),(1602,14497276083),(1604,93469830922286),(1605,96218610188430),(1606,788217356501598361),(1607,188022327369750),(1608,102815008792721),(1609,96218006151318),(1610,96768164479022),(1611,96768433111086),(1612,126456319918127),(1613,11806461196059701379097),(1614,122408351372412926619615298),(1615,1058448728716075159),(1616,1058472918575931567),(1617,1425511),(1618,1425515),(1619,846779545021571229),(1620,309512515282083774287235506190),(1621,123315045737123898500644930),(1622,14020088509750865256508),(1623,15436054575),(1624,133605428519099),(1625,788217906391629969),(1627,842268248410013742),(1628,126454441230369),(1629,10551803340134145040398),(1631,14020507366508322521148),(1633,15703998511),(1634,309519770017737215563647942678),(1635,96722736381093845670297617),(1636,1693453525650997364),(1637,1040432130646196270),(1638,824255500577480846),(1639,106692167985821077882535953),(1640,96720780832567248749453344),(1641,981863890114289680),(1643,123314123386407213708361757),(1644,86742825904327641916506138),(1645,299610809352780439751368302624),(1646,127005942538409),(1647,37782289463144991374442527),(1648,206716307021912),(1649,8043744286519219970071),(1650,127008291610774),(1651,11843201539279130247199),(1652,215421213946507966182341214239),(1653,240186664156269352916145717279),(1655,240186664156269352916078551055),(1656,20771215915288153484462613428554760226),(1657,1089956879381831773),(1658,8043618185727237677083),(1659,8154420235271450837128),(1660,36574286124867378299011097),(1661,111829881506892948957519927),(1662,1053962166686457949),(1663,122407096840672632358789126),(1664,133605831139515),(1666,15435563055),(1668,711654509541597217),(1669,1026919682966642856),(1670,86446239720618523787264014),(1671,10551974491763392094230),(1672,102266795671609),(1673,711652310518341665),(1674,981883686357368922),(1675,837753100084912186),(1676,83571206004825),(1677,85769960824925),(1678,981886981669904411),(1680,119310770569368),(1681,6862891422939030634527),(1683,16443449524),(1684,2129900615736198756450881027457048),(1685,539796869009287016404792639519),(1686,8929205979070312210459),(1687,96718677800160054364004384),(1688,1562782060006227994),(1689,188030850195478),(1690,15705358460),(1691,133056612319346),(1692,8929043853335708835897),(1693,14020511895396717264956),(1694,128658297012282),(1695,128658296766492),(1696,128658297274458),(1697,8633724803119682150415),(1698,8486322025807343845518),(1701,11584825526706189361181),(1702,963869287847886937),(1703,73146838206245638688153714),(1704,129207313866835),(1705,117660227149882),(1706,981850695974756381),(1707,711652309981650974),(1708,118210050850999),(1709,133605092688055),(1710,120411020517559),(1711,86871619936289),(1713,133056611369007),(1714,1035946124346056878),(1715,37783211944481459865616416),(1716,116010759012502),(1718,103366643867802),(1719,945838393240854617),(1721,1058448729051619482),(1722,1035914782559707169),(1723,842260002139545633),(1725,12765709902292852555850),(1726,103371201321300479883870230),(1727,102816283967639),(1728,126456118911040),(1729,48934106431513),(1730,1040455772025577647),(1731,1094475326912929942),(1732,26297162157915291007500302),(1733,284752505349182113926925770781),(1734,12765664862997775466522),(1735,11879653422),(1736,8670996634326321660046),(1737,11621840609843316252698),(1738,819738700904136727),(1739,1414190210337841178),(1740,11437499272096353927190),(1741,1044962122311065646),(1742,1012665177679242374300435759121),(1743,15705358432),(1744,2398324453952576544793),(1745,96722736381154319414001696),(1746,8670996634326321684648),(1747,129207314825370),(1748,12987070831177367224352),(1749,8671010171516167069846),(1750,8486322025807343861928),(1751,282280554353321082217820389410),(1752,12765583798203610259485),(1753,114362498146449),(1754,940939006552453628518105317402),(1755,4340886303139153842114720598065181),(1756,1026924631440031901),(1757,859166961513258265664530341919),(1758,86444911428887246354432014),(1759,123314123386405015691821122),(1760,1058448728514576535),(1761,12986944724889504055321),(1762,128655075106870),(1763,117269494288329120636485649),(1764,102265050898493),(1765,85769960300575),(1766,86447125146319662665621518),(1767,125356406612143),(1768,127005338452137),(1769,284752808613717738307371589654),(1770,133056611860594),(1771,73148535122020941823205399),(1772,1000285777286429109445917474850),(1774,708174849198727253695167913998),(1775,1058448728514699406),(1776,2398324455051618361358),(1777,129205167022126),(1778,26297162157928485549760526),(1779,32947139636549381710479394),(1780,10604445729),(1781,103372086783084842277404694),(1782,119857371389982),(1783,1062978719843836079),(1784,10552249244875833425942),(1785,86445059002895917297958926),(1786,8412557572458243481754),(1787,12617969311017995788313),(1788,12618009843414642122777),(1789,11745362079),(1791,2535585955985303143781221217329166),(1792,1040432681274695833),(1794,1058470171004854375),(1795,133606166683831),(1797,118209245339802),(1799,53332287348800),(1801,390660774542806199975480254115423709274138),(1802,79172890796065),(1803,1094501715326394523),(1804,133606435250331),(1805,1094492921246458006),(1806,85772107784216),(1807,1067457027952148576),(1808,450657930411919904025178538010),(1809,129207314555050),(1810,16617236411973846406574649498386112518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2742258dab0fe9 0x204c41188c111d2 0x3754025823f002e 0xa1c37a8543105e) (w 0x11863c587d31196 0x204c3fa844b0811 0x2d82204c83d1076 0xff41c4840910c2)) (q (w 0x20bc6ea80171046 0x1cd4080878b0a86 0x337c3de8461062e 0x2014409883d090a) (w 0x1f4c465833f1076 0x3c400243fd8f16 0x4bc0328285062a 0x243c4b0832f0262))) (q (q (w 0x19dc31d888f0b92 0x8fc24284ab0cfe 0xff41e1883d0096 0xa1c37a833f100a) (w 0x1e2c41087e30ede 0x163e988cb1026 0x5c143c1690bb9 0x248219fc0050eaa)) (q (w 0x143aa801702d2 0x1cd40b28ca687fb 0xc0418483170f7a 0x143aa80170fa6) (w 0x1cd40b289208813 0x12ac2428497100a 0x10241978639119a 0x1e2c1e986f5047e)))) (q (q (q (w 0x1f4c4658813002e 0x20f41e180050eaa 0x20ec166859688c3 0x36a42a18443105e) (w 0x18e44668813100a 0x232c204832f1ac6 0x2484253c78b0fa6 0x59419f86f5047e)) (q (w 0x1d5400b87d30f16 0xb3441d433f800a 0x4d46d383f10fea 0x23346b189210762) (w 0x1bd411f832f0c72 0x1f4c465878b07fa 0x11840028755002e 0x15454941358812))) (q (q (w 0x248c3de821914ce 0x129c11f86f502d2 0xcfc39a8135100a 0x1d5400b87d30f16) (w 0x1641e8461000a 0x20f200bcacb02e1 0xcbc3e9413598ca 0xcfe03e8d7e859b)) (q (w 0x1c5426d80b502f1 0x20ec3d286ff0586 0x314441e8735182e 0x1f4002897d063e) (w 0x1f4c180807f00f6 0x2fac00281dd141e 0xcfc25f8d370506 0x327a0bcc07b000a))))) (q (q (q (q (w 0x204c002817900fa 0xcfe16382a882f3 0x1fd41fec3f11b4d 0x2c409887548813) (w 0xa0c5074461813a 0x140f181dd097e 0xa0c1248a0e894f 0x12aa2c3c005097e)) (q (w 0x8e41664599892e 0xec2858602859b 0x4642d181f30052 0x20f424b88128b37) (w 0x112c26d45c98e6a 0x18865f988048b9f 0x192641180e701da 0x7cc014803b0709))) (q (q (w 0x24bc08c82ed08da 0x37da014c5df0c4e 0x2edc0ec403b88a2 0x7ce1768d9703b3) (w 0x11402c812f0ea9 0x375c0964385800a 0x34e441d4693870a 0x1a8e0028d370342)) (q (w 0x208c351810317e5 0x7e428483de8d67 0xa1425585a30726 0xcb40d98a39090a) (w 0x1cd41e185988db7 0x201435186b30762 0xe1419682350db6 0x19b446686330d92)))) (q (q (q (w 0xbb431586250b72 0x1f4c59d83090472 0x1666002876f1026 0x20f2351c0a50fe9) (w 0xb6c6a745998b32 0x1cd46dc87bc8d67 0x1b6e41180eb01e6 0xbec69b826b094d)) (q (w 0x1bee0028c3305fa 0x140f184a71a6d 0x24f41468a0e894f 0x1c7e00281e31532) (w 0x1c543d286b31715 0x1404e80a30156 0x1dde1618cea8e53 0x20ea3c5c5990f79))) (q (q (w 0xa2c484482f8896 0x2146184883c906b 0x8cc48980451b99 0x2cbc3de48bf800a) (w 0x233e46580051b46 0xb0c3d286450031 0x143e988cf0572 0x24f616188ce9243)) (q (w 0xae415f89530f49 0x68459b495382f2 0x28960d08018940f 0x13a611a84e9077d) (w 0x28a600280451bb9 0x27d64fa8a190a51 0x18ec3e98945065d 0xe344028db10cde)))))) (q (q (q (q (q (w 0x16411b89f50702 0xb8411c88cb000a 0x172456b4a198222 0x1f4c3fa8945105e) (w 0x34dc02c894106fa 0x140888a19097e 0x23ca2e4c2e10472 0x1e941be87d30d46)) (q (w 0x16411b8941031e 0x232c00284bf1a6e 0x199c51c46a38472 0x1f4c465883d1666) (w 0x27d41c0838d100a 0x8e40028059046e 0x1cd42fd87150d46 0x232c2cc81cf0b92))) (q (q (w 0x5e4083892a8b93 0x293c41e4945800a 0x266c351871493eb 0x39c002892b0162) (w 0x1a8e4a287bd0b92 0x369c40289f50fa5 0x172407382391196 0x303435189450f7a)) (q (w 0x1fc05880bf0fea 0x172407380051256 0x12b22e4c9450f7a 0x175c46680cf00c2) (w 0x1fd41548c0d0c3a 0x1e9405f88f30582 0x1c54465809d017a 0x172402c8235031e)))) (q (q (q (w 0x39c2cc4061800a 0x78c3de81cf1196 0x1f4a351c0051226 0x24ac5a586f500c2) (w 0x1862e480050d46 0x18439a86490b31 0x73c46581e30f7a 0x172400280591226)) (q (w 0x18cc597883c80c3 0x1f4c16082a911da 0x1ef42cc80e70a2e 0x34dc0d087a5128a) (w 0x73c11a818f00c2 0x232c002891300b2 0x1f4a030c7150b92 0x73c2cc45178582))) (q (q (w 0x172446580051226 0x172607389450f7a 0x1842e480b11255 0x34c1bf4061800a) (w 0x49c08f8b2501aa 0x7ac0478205040e 0x3a40798735100a 0x208c0bc87bd0b32)) (q (w 0x34dc03087551196 0xf3c2ab40d3839e 0x49c4028b2509fe 0x814104820701e6) (w 0x208c3de81eb0b32 0x1bea06ac1cf1196 0x208c04780d51b72 0x12fc14180610eaa))))) (q (q (q (q (w 0x1fd206ac0051a6e 0x20142b680eb12ae 0x1843aa88cb000a 0x15ba104cd37097e) (w 0x1fd4055882f1512 0x125c41d820919ca 0x21c41e87a507aa 0x129c13580911212)) (q (w 0x34c03087551196 0x35439a80051a6e 0x1ef407485988123 0x232c06a87350122) (w 0x2460e780610eaa 0x259400084670cad 0x28a44c3800d008e 0x223c48087a50262))) (q (q (w 0xd2c33f86751b0a 0x2af425683f90dea 0x1dbc1e189a707a6 0x232c00288230fc6) (w 0x1d540518d37097e 0x8c33240d380c2 0x1f4c45c87a51bf2 0x8d41df81a10696)) (q (w 0x1843aa88cb000a 0x1e92011cd370e2a 0x215c6c284f1139e 0x4c419485e90696) (w 0x20ec0118045045e 0x232c60680a301a6 0x1c5425f80610eaa 0x29b2011c0051a6e)))) (q (q (q (w 0x20ec67287a5013a 0x2d842b68d850886 0x1c5401187f506aa 0x1469b84bf0122) (w 0x16dc28b82a88047 0x1d5405088bb0bd2 0x176c3e9409180c2 0x4d425440d390ae)) (q (w 0x2d8405a844319ca 0x179433a80d30fea 0x6843d288cb0bd2 0x1ef2069c4f7000a) (w 0x201445186db10f2 0x373423087f519ca 0x1d5446580d3070a 0x12fc41d828300c2))) (q (q (w 0x63c3d280910e2a 0x8c40d08233008a 0x23fa048cd37000a 0xd2c45f844b0156) (w 0x2445a684ed0fea 0x6843d280610eaa 0x34dc002883b0462 0x8e0118091897e)) (q (w 0x26d43de80f30c41 0x208c5418dcd008a 0x1843aa88cb000a 0x165c069c7a50046) (w 0x844273855681ab 0x1c7c1188039075a 0x8c0028c3303c6 0x1cd41c588048073))))))) (q (q (q (q (q (q (w 0xe43de80e901e6 0x22ec38a886108be 0x1d544658823025e 0x1fd43d2802300c2) (w 0x1a4a01cc0d501a6 0x232c4118bf31a5a 0xe402289b50f7a 0x8c0308755000a)) (q (w 0x248441d40398f4a 0x18cc01180d3907a 0x4c201cc0390bca 0x18cc2f284090e52) (w 0x20f407988cf100a 0x1843aa88cb0b32 0x11432282b90fa6 0x1ef40ef81cf046a))) (q (q (w 0xe40d0823103c6 0x20ea01cc0050046 0x102206ac0390032 0x32a42f288051452) (w 0x232c49e82c30c66 0x1e9441e80610eaa 0x4d641d80450f7a 0x73c40280f30b31)) (q (w 0x14411823317e6 0x8c03087551196 0x82409a87d28413 0x4d606a80230f7a) (w 0xb0c3fa84850b51 0x1bd441d8441100a 0x2143e983b9071a 0x26d454c8bed00ae)))) (q (q (q (w 0x3543d2813502f2 0x8c4658005107a 0x34a011c039097a 0xe1401cc5e50c66) (w 0x34dc01180e71196 0x26d40e7878a81ab 0x35446580050466 0x35601180e71a6e)) (q (w 0x24243d280390d25 0x232c002807b0102 0x1d5406a802301ce 0x20bc6d4403980c2) (w 0x1ef40868805107a 0x1fd404881cf0b32 0x1a4c2f286750d1a 0x1ec04089090f4a))) (q (q (w 0x8c07388cb000a 0xe4030875501aa 0x7ec1b4887a8047 0x19425584010742) (w 0x17ac2e38a2f00c6 0xe609785e50cea 0x2ccc67889530f79 0x20843f1876f107a)) (q (w 0xb3411c87d30662 0x93c37a83c71196 0x20ea031c023000a 0x1f4c1988065859e) (w 0x24601182391196 0x1f8c595858d0b39 0x2446f3883d1042 0xf1c1e280630952))))) (q (q (q (q (w 0x19d416683310072 0x179c2f2890f0c66 0x20843f1876f025e 0x8e403087551196) (w 0x93c37a87d30a0a 0x9241268a0f04f2 0xb5201cc023000a 0x225426880e518ce)) (q (w 0x181404b86230c2a 0x1cd42f985ad0f7a 0xc5c18a8309146a 0x85441087e30ede) (w 0x14140308755000a 0x1c5404e82b904f2 0x24618f887880c7 0x125c08b808901c5))) (q (q (w 0x184465873502da 0x2260118005049e 0x24600281e30121 0xa7c200858d0b09) (w 0x7cc17585a30b3e 0x18c04480910f7a 0x141410a87e30ede 0x9241268a0f0fa6)) (q (w 0xae422180470092 0x18d448785df0c4a 0x4b40648715013a 0x1bd406986330bca) (w 0x1140118005049e 0x1843aa88cb0072 0x18e3e98065107a 0x1f8c3b781d90b31)))) (q (q (q (w 0x1964658005042a 0x38c34d828f05f1 0x140f1809102da 0xa7428a408980c2) (w 0x1844302826109a2 0xc1417580010b66 0x1ef42cc8065039e 0x8543f1876f0112)) (q (w 0x93450782790a0a 0x11c02480450492 0x110c12786f50072 0x1794096809d0c4a) (w 0x1f4c03183310c66 0x232c0118239000a 0x1c52032c0610eaa 0x12aa032c06507ee))) (q (q (w 0x114c6e385b31956 0x1e9441d861508ae 0x20f41fb87150d66 0x1794466812d00ca) (w 0x18c19886330c72 0x232c41087e30ede 0x12412487d30472 0x93c37a8039008e)) (q (w 0x1843aa8023000a 0xf0c1d8880480c7 0x19646584ad1b52 0x19433f863b01a5) (w 0xe40228063107a 0x20141c68aa08073 0x82c5ba87bd01e6 0x8c0308755000a)))))) (q (q (q (q (q (w 0x388a031c03901ce 0x3cc4028bf30456 0x1843aa80e71046 0x19601180050072) (w 0x1ef40f18b4f16e9 0x141268a0f00ca 0x18c01c80e70046 0x18e1a88b808073)) (q (w 0xc0418f8cf311d1 0x34dc2c382391196 0x19601180390fa6 0xdf43fa882f1766) (w 0x12fc002897d1716 0xe40118d370b0e 0x20bc068408982f2 0x24601c8d370886))) (q (q (w 0x25e441822d1725 0x244032822b10f1 0x196011800502f2 0x19d4217867b0959) (w 0x3262f485e511f6 0x32409680e70111 0x25c3fa872900ca 0x1441181790122)) (q (w 0x12fc03087551196 0x8c69b8587030e 0x371c25640658072 0x18e447488cd091e) (w 0xb9c41e8b330612 0x20843f1876f0192 0x1bd43e982391196 0x1943de8005049e)))) (q (q (q (w 0x161c0c38729105e 0x34dc03087550046 0x214446040898072 0x232c3948089008a) (w 0x61c11c80610eaa 0xe43e98d370b0e 0x18603287bd0046 0x1fd41aa8d8506f9)) (q (w 0xe425f8d3700c2 0x1640980050046 0x7d401a83970c05 0x18cc46c887308da) (w 0xf6c43240239666 0x51c4fb80050f8e 0x8341c086e5125a 0x1d0c0228aa1048e))) (q (q (w 0x37ac07984108073 0x11446d380618f8e 0x2efc14b87d50ae6 0x1d0c3e287050072) (w 0x2f403f80c10166 0x8c45e8804500f6 0x32843d581a11282 0xe6484809d18a2)) (q (w 0x1f12032c9f71211 0x24cc03040899b06 0x32843d580650112 0x1fc0d08bbb013a) (w 0x2cc38280bd0e86 0x213a030c0451212 0x2a94447847f0282 0x1f1c6f580f30cca))))) (q (q (q (q (w 0x1f1438284510e86 0x1f5450f8bf3000a 0x70c0c68297158e 0x2cc0398061046a) (w 0x2eec05e807f00f6 0x6843e6803903be 0x242404e8ca10f56 0x2444194403998a2)) (q (w 0x8d449f80450696 0x304416f81bb0392 0xe40d0826700fa 0x1a2a030c7c5018a) (w 0xe4030874300fa 0x373a030c7c51b06 0x1de401c87cd04ce 0xa2c16d8da480cb))) (q (q (w 0x1c1403286450462 0xe40d087cd00c2 0x35a451b40618ef2 0x68401c806100fa) (w 0x22243e340398ef2 0x1f2470787d708fa 0xd2c5c983b90f8a 0x6843ea82b91b0a)) (q (w 0xe425f80050c8a 0x267404280810ef2 0x1863bc80390342 0xbc417a8beb0c5d) (w 0x19c40d0806103ba 0x1863bc8039097e 0x1965de8ac7186d 0x1940f580b313dd)))) (q (q (q (w 0x1844848c51151a 0x1de40d08039097e 0x1d0c2288bfe80c3 0x2cc05e87c50e0a) (w 0x1f5412786e50182 0x6841188d850696 0x25040228039097e 0x373a032c77900c2)) (q (w 0x1945c589090516 0x6843e680610462 0x309c21740618ef2 0x23ec3ea84510b2a) (w 0x51c09885e910ae 0x27405982b90e0a 0x2e8c4848c510f8a 0x1de402c874304ea))) (q (q (w 0x19637280610072 0x1d0c3e283d51561 0x267405e8bbb1906 0xb6448487d50e0a) (w 0x9345df8269052e 0x250411a82030c8a 0xe43bc81a100ca 0x25f2032c6e500c2)) (q (w 0x2c844fd851d00f6 0xe402287cd133a 0x1de40d0806500c2 0xe412787788073) (w 0x1de40d0803911b6 0x1964ee85728073 0x15ca039c0ed0e49 0x3142044c419081e)))))))) (q (q (q (q (q (q (q (w 0x16ec3be409184aa 0x2d2a04bc25d0c3e 0x2f2c00240d181f6 0x35624288b681a7) (w 0x1c3468980d11c39 0x85c174411782ba 0x1209ac25d1732 0x45c38241419712)) (q (w 0x6ee47a800482f3 0x1bdc0a7c14f1029 0x114440341c98eae 0x10bc21883db0e16) (w 0x77e267829083b3 0x120f9c0a10e05 0x302c41841f58aee 0x1f5433e887883f7))) (q (q (w 0x8e409785e50c66 0x80e11b8231008a 0x20fc1c08c4508d9 0x22e2104c80717da) (w 0x1f5459a82b90c9e 0x12f40d281a7037e 0x179449786330412 0x11402b812f0bce)) (q (w 0x199c104420d8eae 0x8e43ea84bd065e 0x83428a8233034a 0x80c26888790602) (w 0x1ec0738c0b0eae 0x41c08680750202 0x40408387571b96 0x19a4243881480eb)))) (q (q (q (w 0xc0465f420387b6 0x15cc43c8579107e 0x179c4878203000a 0x1fdc3d380ab1506) (w 0x1d4418868d1212 0x1d5c39b88071b96 0x2040838101021a 0x1d6073808300f6)) (q (w 0x1d5a101cb651029 0x82602280590262 0x30ac146807505fd 0x95417f420d9382) (w 0x8e4118818f0556 0x17a403a88c10b6e 0x11402c82090eae 0x1f5418087a7041a))) (q (q (w 0x8e41728836841b 0x1d5c03a88c11ae6 0x37c2108c04500b2 0x179454c80e7020e) (w 0xcbc29f8633106e 0x270411c88311886 0x83410882331282 0xbf441383010faa)) (q (w 0x934118420d80ea 0x21847028c0a8423 0x2843fb871701ca 0x85e03b88270156) (w 0x4fc0a380df0e2d 0xaac30e85b90412 0x95403e8077042e 0x1643ab8bd105fe))))) (q (q (q (q (w 0x6fc0c780570dee 0x29140ce84bd1062 0x66c3d389c300ea 0x2ac3fb40778422) (w 0x36b46e58a37041a 0x24ac10583210eae 0x1f40428c2b0f4e 0x21e417f8b5504e2)) (q (w 0x2c4203ac07700ea 0x78c03a4077882a 0x6fe5228004828f 0x11042b98077186d) (w 0x82e13b83f3086e 0x139458883470cb9 0x1e0a106c5770976 0xe8c2b8894d1622))) (q (q (w 0x15a4106421184ee 0xf540a78de4841b 0x1d40ee820d0ae6 0x1fdc0d287a70696) (w 0x20fc29589aa829f 0x179c4878557102a 0x1cdc6e58579025e 0x1e0c5918baf01ce)) (q (w 0x84425d84e5029e 0x53e13b86f70eae 0x53c1aa84bb1a01 0x1640a38045076e) (w 0x53e03a822b00ae 0x111422483c51529 0x2ec418b84ab0b42 0x1cdc68d890f0cea)))) (q (q (q (w 0x9e460785e70bca 0x2a1c41f818d118a 0x20c449c87d5102a 0x1f940d287a70a7e) (w 0x1d40ee8757104e 0x53c10587f70ab2 0x20dc02c80570dee 0x6320a7c045028e)) (q (w 0x9c415682db05b2 0x2ac05187a70e2e 0x2e72105c09d104e 0x20dc10587f71726) (w 0x8bc0ee80590eae 0x51c0a784bf00ea 0x14fc14188308417 0x85e1dc84f4841b))) (q (q (w 0x1fc221816d00d5 0x2f1c23e8b0d1b72 0x10c2035c26b021a 0x1fdc40383db17a6) (w 0x2054035822b9726 0x85c5c987f7000a 0x8340c6853f1062 0x209c41b805900ae)) (q (w 0x774117814f097e 0x17a447d814700ea 0x1f52035c20b0412 0x20fc15687371056) (w 0x11f44be8db900fe 0x9ac413810d178e 0x23ec319806b0456 0x1410485e90bca)))))) (q (q (q (q (q (w 0x63429f8831042e 0x209c41b820b041a 0x774117814f097e 0x15c0e4814700ea) (w 0x35bc254406b80b2 0x24bc4878db4829f 0x82654c80c68393 0xbaa105c1f907bd)) (q (w 0x3102106c0f30612 0x162450f4217863e 0xaec56f422b95e2 0x30d2123c1b304ba) (w 0x24b400242678492 0xa3e6038756851b 0x12148c3ef0009 0x9bc002426984d2))) (q (q (w 0xa7e2b8800484df 0x12166c5730009 0x9dc00242d58972 0xb962ac84be84ef) (w 0x1218fc3e50009 0xfd4002432987da 0xdf61f9800486d3 0x1213ac2750009)) (q (w 0x156425e437f93be 0xe2e4bc8004870b 0x121d0c9fb0009 0x247c00243ad90be) (w 0xfb64a6800487cb 0x121f7cb470009 0x2c5c00243f394c6 0xfde5b6800487eb)))) (q (q (q (w 0x12200c4270009 0x2ebc00244098f06 0x109e5e080048823 0x1221bcc3b0009) (w 0x156461f4461988e 0x12e65258004894f 0x1225ecc830009 0x2c7400244bf98da)) (q (w 0x13c65d4800489cf 0x1228bc5f10009 0x221c002451d9962 0x15b650f80048ad3) (w 0x12292c5250009 0x1b1c00245719ab6 0xe8e1d180048ae7 0x122bbcb230009))) (q (q (w 0x26f4002458594f2 0x9b613680048b0f 0x122c4c8710009 0x21dc002459792ee) (w 0x16865e680048b33 0x120d2c1a50009 0x381c00245a9924a 0x7a60f480048b8f)) (q (w 0x120acc55902b1 0x340400245c99746 0x17c645280048bd7 0x122f9ce190009) (w 0x11d4002437986f2 0x9f613e800488eb 0x2762257c559095d 0xc7400246038ab2))))) (q (q (q (q (w 0x18165018004863b 0x12310ce1b0009 0x308400246239c2e 0xa8615080048c93) (w 0x12030c55900c1 0x24cc002406580ca 0x22604480048ab3 0x12108c2110009)) (q (w 0x8ac002464f9b0e 0x15407d8156800b 0x8ae09f813b026e 0x205232bc0591105) (w 0xa6404d46679aaa 0x21c06b84170236 0xb0c44040878876 0x35e0838e0a8137))) (q (q (w 0x9dc204837d010d 0x143a043c0bf1722 0x195a08dc0ed091a 0x19fa287c7cd017e) (w 0x23a4254823915f2 0x18cc4768c548cf7 0x1fec22588068cfb 0x1a0e34182e88d17)) (q (w 0x1b7a04ac095024d 0x121c2258265121a 0x20543748736824f 0x1a4e0b08116890f) (w 0x167a34dc3431a41 0x12662bd862d0932 0x1c843c9815b0f35 0x1ace04082cc8d47)))) (q (q (q (w 0x1b1e3c9805516e1 0x2dc216ec29305b9 0x1a8c09f87931132 0x32c20e46a38d8e) (w 0x14f42ab441d8d46 0x15c1e983bd09d2 0x1ecc6888afe89d3 0x38543ea453d8f7e)) (q (w 0x1c8c0ad87b28d47 0x92406346c78f56 0x6040ee8dac8db7 0x1ce03987c68dd3) (w 0x201a37acc710ff5 0x107c2c840ed81da 0x1cda37dc2c3083f 0x290467b40ed81da))) (q (q (w 0xa9220dc41b01c6 0x54a25bc2a7096e 0x30943e4415382c2 0x1cc20a9c17902a6) (w 0x1c5640787cf02b6 0x5041d1807d097d 0x1812394c79f0e3f 0xa4423c807b013e)) (q (w 0x27405f8dbc8e6b 0x19fc4478473097e 0x10743cf879b0952 0x11439a847f0886) (w 0x4bc084873e88e7 0x114239837f01ce 0x19fc447884106de 0x10743cf879b0952))))))) (q (q (q (q (q (q (w 0xdbe39a847f0886 0xa4453f89f70975 0xdbe1b786050e52 0x3274530868f15b5) (w 0x215c3d387950f3a 0x118e2bd846288e7 0x12fe5cc897519f5 0x2ab2354c6a90ac9)) (q (w 0xf6c231472987b6 0x2c2c3e387050fae 0xd2c0ec86650c76 0x1645d04735970e) (w 0xc04513475585ca 0x198c31981d9065a 0x22e4154861d11da 0x9ac5e1809d027e))) (q (q (w 0x41c615813d0272 0xd2c02c87a70faa 0x7663aa819d031e 0x764276854f0ee9) (w 0x41c5aa41d985ca 0x26d46ef8c791882 0x76602c81d903c6 0xe3a2a7c0bd140d)) (q (w 0x23b439a86331616 0x32c13982a90602 0x2f0c45c8755031e 0x370404e8dfb027e) (w 0x76402c8107027a 0x26220ecc54f0346 0x764063454f8af6 0x1d566e489e48e6b)))) (q (q (q (w 0x207c3b7cdef018d 0x1334264853f0a86 0x2e623becc6b0ef3 0x1324286478391da) (w 0x13b440d450d899a 0x198c21487790696 0x1e2e26584c90c3a 0x2943a7896b0e1d)) (q (w 0x1e2c153884b013a 0x2d7c6a684db0e5e 0x16a412a880d177e 0x118448a895107aa) (w 0x1e7c0c2818b0312 0x118626484cf0972 0x207a25ccca5103d 0x1df2286cca50a1a))) (q (q (w 0x1324286877d8ce2 0x62c0c481850996 0x2ee40e385928f17 0x76448a8d4d01ba) (w 0x13243bc881b169a 0x129c413879f0996 0x2efc5af891908c2 0x6243c581850316)) (q (w 0x63c63740dd8a1a 0x23b427789151772 0x18cc40d8b4d03b2 0x1bbc0b183310ef2) (w 0x2efc2658239049e 0x20340c4818b030a 0x2e6c6a641c78992 0x1bbc0b188690ef2))))) (q (q (q (q (w 0x6240c58185177e 0xf4c41383c3101a 0x132c0e38557094e 0x13340c58189030a) (w 0x6145df829d16be 0x1e7a0e3c1890316 0x132c26481c70efa 0x71e0c58189030a)) (q (w 0xe0448a8d4d1899 0x329440f832b1736 0x62c40d84ed0696 0x132c0c481850992) (w 0x1ffc2a1880d090a 0x6240c2891901ba 0xfbc0e380c70316 0x1d3a06ec4cf0992))) (q (q (w 0x3cc397870f191a 0x3543c486ff01ce 0xe041c687ff090a 0x207c291832b039e) (w 0x203426684c90a7e 0x62c0c28bbf0612 0x246406e87b70312 0x209c0c58189030a)) (q (w 0x1a9c25c40d59946 0x13240c480dd099a 0x16a40428950838f 0x207c44982e883b3) (w 0x2e6430c854d0c4e 0x2d7c0ec84a704ba 0x63c0e386710f3e 0x132406a881b09de)))) (q (q (q (w 0x1edc18484cd0996 0x61448c8bbf01ba 0x2ec06ac18b0312 0x213c0798a048177) (w 0x616652880281bb 0x6260638ca51a85 0x20fa0c5ccc30071 0x1d541e441c78ff2)) (q (w 0x1bb466984aa83b3 0x3e607c87428657 0xf26256890d0855 0x35421a845d1109) (w 0x16542bd81c68857 0x3541a444358b22 0x118606a88608693 0x221221cc0d50871))) (q (q (w 0x3540c644a781aa 0x12e606a8840831b 0x220a264c0d51649 0x3545a044cb81aa) (w 0xdb606a836c899b 0x269a219c0d50865 0x35457044cf81aa 0x16a606a8c4a8a1b)) (q (w 0x2d6a353c0d518a5 0x3542b946ed81aa 0xdc606a83708ae7 0x3642136c0d504d9) (w 0x3541e646ef81aa 0x1c3e06a8db8879b 0xdea397c0d51a15 0x3546fa437b81aa)))))) (q (q (q (q (q (w 0x1d5606a8dce8e9f 0x2fca3bcc0d516f5 0x3541bc477d81aa 0x1a606a806886f3) (w 0xdd22aac0d50aa9 0x354002437581aa 0x195e06a8656800b 0x1c7a3c4c0d515c5)) (q (w 0x29419f40d581aa 0x50c0558aa6867f 0x33471280ce8e3f 0x150c0e043998732) (w 0x2d8a0e0c0c7194a 0x195a3c5c3370672 0x2d843ec4657817e 0x41c6bb814e8f3f))) (q (q (w 0x1d123d2c07b0106 0x2c2c09f8151118e 0x1f0c3d284090602 0x19bc46c863b0cea) (w 0xcd43ed848508d2 0x196416647a5866e 0x14741b484090cb3 0x1f943ee87a5021a)) (q (w 0x1e9613b8ca50fce 0x164c221844b0f3d 0x15ec3c589670d72 0x1f943ee87e70586) (w 0x1e963d287b78f86 0x2ac3c384850fb9 0x1ef619b83350666 0x5944e283070e4d)))) (q (q (q (w 0x164495813b01ce 0x2ac05287450e0e 0x16ec3318c8f013a 0x9742b386b10d5e) (w 0x1f923e2c3370672 0x1f743ed88c90896 0x4fc0b281090e4e 0x294495813b0e0e)) (q (w 0x1643d68337013a 0x1f6a3e6c7a5194a 0xcd4073846f0212 0x1a7439347d3866e) (w 0x1f0c3f281650586 0x3294463813f0f5a 0x267416089d28fc7 0x24bc3e987e30e0e))) (q (q (w 0x199432f863b0c3e 0x141402c87cd191e 0x1f363d28ca50f86 0xcb23e9c2e31095) (w 0x1f740a88a8305c6 0x1f92171c7c31096 0x223c30f82e30586 0x2ac64786650c76)) (q (w 0x1f0c3e6874505c7 0x1f6a3e6c7a50f5a 0x544630804510ca 0x11843ee83cb074a) (w 0x2d841aa8337066a 0x215c2ca87e48fc7 0x95c12085e90986 0x37844ff88bb0dce))))) (q (q (q (q (w 0xcec3b1804500ae 0x2d842218ca509a2 0x1f643f187070582 0x1f0c3d287ad0f9a) (w 0x3a44d287268677 0xf4c516816f01ce 0xefc20984170786 0x1f7419d84a7074a)) (q (w 0x4ac5b0844306aa 0x1f8c38381490142 0x1e943d687cd0fb2 0x195c3a241498f86) (w 0x32943e687d90292 0x5be3878c328293 0x15645fa828303bd 0x77e14882d50ada))) (q (q (w 0xcee6d18b2f0f59 0x1e2c0ef8d7b0fb5 0xcec31988d912ce 0x1f0c3f287e70586) (w 0x5243f08337066a 0xcdc19c89b883bf 0x2d8417187d8874b 0x27541bc42e38f86)) (q (w 0x2d4405d441385aa 0x1f6c1aa838d082f 0x9743e281f10fb2 0xcdc19c82e30826) (w 0x1f0c10a81490fc2 0x78c6e8816e83e3 0x5243f081f10f5a 0x1f640ef87dc82df)))) (q (q (q (w 0xccc4da80451bca 0x77e0a487e1066e 0x1c1c52e87e30fb1 0xb8c1838a770886) (w 0x50c0ef87ad01d2 0xccc3e1816f0e4e 0x1e2c4b4833a8287 0x1f943f3828d0586)) (q (w 0x5243f081e30a96 0x1f0c12786e7029a 0x7c43d641438286 0x24c469941438286) (w 0x1f6407980ab08de 0x104c5288b610fb6 0xb840a18337066a 0x5360a487e105aa))) (q (q (w 0x57e19b833502bd 0x4cc1ba80ab0f3d 0xbbc0e78223096a 0x1ac42dd888f04ba) (w 0x57c3ed81430ef6 0x5341d286af0cda 0x2ea0a1c1490fc2 0x1c9c20784c906a2)) (q (w 0x39c0748da708f6 0x57c3ed838d0286 0x5341d286af0cda 0x1f720a1c1490fc2) (w 0x13246f28727028a 0x2ec47383510fb2 0x11ec022840f099e 0xccc1c6877d1b4e))))))))) (q (q (q (q (q (q (q (q (w 0x5160a487e1066e 0xe345b08355082d 0x1eb40868144829b 0xf4c37341438286) (w 0x1f6c3de87e6828b 0x1214429416f8286 0x1f9c3ee8de903bf 0x110c19b833508c2)) (q (w 0x1f641aa8b6116d2 0x4ac0a487e102de 0x331a0a1c1430fb6 0x18ec64886e702c6) (w 0x10a426d86650e4e 0x1f943ee82c30896 0xcdc19987c30fce 0x50c3a281490fc2))) (q (q (w 0x104c5b0416f8fb2 0x5243f0816f03e3 0x34bc1bb82ec82df 0x2e431d85bb039e) (w 0x14ac383866f051a 0x12142de86ff08d2 0x1f943ee87e70612 0x1d1419b83350f86)) (q (w 0xb5406a87db0286 0x5bc3d681490fc2 0x326c2fd87068293 0x136c33287270c76) (w 0xb0c22583090852 0x1f0c3f287dd0fce 0x50c3a283370666 0x5243ec816f0f5a)))) (q (q (q (w 0x2c6c39341438f6e 0x5440ad87ad0e8a 0x1c1c19d87d91732 0x1f843bd844b09b2) (w 0x150c2c98591131a 0x18ec30f86b90a7e 0x1e2c2bd86b112ce 0x110c2c441498586)) (q (w 0xcdc19a8d7a82df 0x1f6c4fb860485c7 0xcec31988d905c6 0x1f743e185430ef6) (w 0x5bc3a281510fce 0x5be3ee87c30886 0xe3443f89eb0991 0x1fa437343778522))) (q (q (w 0x5440b186930e8a 0xddc3ed848510a6 0x136c39385430ef6 0x1f0c19b833502de) (w 0x1f820b7c7e70fba 0x5be3ef816f0a7e 0x1d1404e813f1925 0x1dec63782a90676)) (q (w 0x14fc3f0854309b2 0x18ec30f86b90bb6 0x112c21486651202 0xb0c0a4816f0fb2) (w 0x1f0c3f287dd0fce 0x50c3ef83370666 0x13343cb85288287 0xccc2d34149871a))))) (q (q (q (q (w 0xb545ca416f866e 0xe962bc84f08677 0x24ac03f807d0ab1 0x129e65287e0882f) (w 0x1e542e4838d0b09 0x17243ca44cd8286 0x19843f345598286 0x15e42838307039e)) (q (w 0x16a407387ad0e4e 0x4340818559059a 0x11fc13a80c10ae6 0x50c3ca87c3099a) (w 0x2dc4b544cd8522 0x56c0b087270e0e 0x15660a187950f86 0x5bc2b9c90d04c9))) (q (q (w 0x1564349c7e50b4f 0x1f643ee859908fe 0x14dc4c84559899a 0x1f0c0e587e68dcf) (w 0x1c3e0b785a70896 0x1d8e0a180190f29 0x54438782b90c8a 0x15643a284cd0fb2)) (q (w 0x50c3ca87c30fba 0x1c3c57584a68e1f 0x13343ec85a708fe 0x1f0c2ac874502a2) (w 0x5ba266c7e50fba 0x1f9c3ee82e31262 0x1f643f284cd0fb6 0x169e209855996c2)))) (q (q (q (w 0x15641fb858b07dd 0x242435381e687df 0xfbc0c38269084e 0x1e541fb838b00fe) (w 0xe2e2d385590286 0x79c0f482930d4d 0xa4e13481871212 0x2c4432281e903cd)) (q (w 0x1fc16684150d7a 0x61e0c382690526 0x36c06c8623023d 0xb7c3938207040a) (w 0x1eb45fc8a671882 0x73c26687db066a 0x12f206cc1430f2a 0x191406c83a100fe))) (q (q (w 0x61c6938ca50342 0x15640a187950716 0x3662d387e10fce 0x1f7208fcc57086d) (w 0x22cc31988d905c6 0x8e4124811f0f5a 0x68432282310572 0x1f6c0a187950f86)) (q (w 0x36465287e7099a 0x1f9206cc5a70fc2 0x3663ee80d90ec6 0x47e3f3844303bd) (w 0x1f7c0a68b610fb6 0x1dec65285430fc2 0x61e19b833500b2 0x3ec4568137027e)))))) (q (q (q (q (q (w 0x77e0a187950186 0x79e0a18c1d0f29 0x1f9406c878b0fcd 0x1134214865f0d56) (w 0xccc0f381650e0e 0x1f740ef87d9066e 0x30c0c384ca83bf 0x1a4a0c3c1430f2a)) (q (w 0x1f0c0ad87e7092e 0x1c9c0ad81870fb2 0x79e3ee87c303be 0x5e15682d9002d) (w 0x1f7400b8a250fc9 0x2f402c813b03be 0x50c3ca85430ef6 0x1bbc1268ccc802f))) (q (q (w 0x1f843bd8059002e 0x50c3ca853f0a86 0x5c0f387de802f 0x1f640b787e4802f) (w 0x1eb20c3c18702df 0x42c42183b10292 0x24ac073846f0fb6 0x1f843bd80bd00b2)) (q (w 0x1f7c1c2853f0a86 0x16ec331866d030e 0x9542b386b10d5e 0x77c393815b002e) (w 0x1f0c19b8339066a 0x1f7406c81430f2a 0x1661838d4a802f 0x1e543ee80190fc9)))) (q (q (q (w 0x27dc3ed41498286 0x23ec265816e830f 0x219404e866b008a 0xcdc19a80dd02be) (w 0x1f0c00b874502a2 0xec206ec1490fba 0x1d14022804b028a 0x39c6d34145802e)) (q (w 0x57e04e807f025a 0x39c0efc0630dd9 0x51465d812f0e4e 0x5340b78665111e) (w 0x54406e87db071a 0x1f743e180170e8a 0x239a06ec7ad0292 0x1d3a0a2cb610972))) (q (q (w 0x35b459b867312be 0xe340a187951b4e 0x2d8206ec0dd021a 0x54419b8335023e) (w 0x1f743e180170e8a 0x5ba08fc7db0292 0x47c3f382e31262 0x3763ee80dd0fb6)) (q (w 0x214c35f84430f3d 0xcdc19a8333090a 0x5c3a2815101b2 0x2740a487dd0f86) (w 0x3740c387e701ba 0x2e2a06ec215094e 0x13dc06085950572 0x6845b089e10886))))) (q (q (q (q (w 0x198c35c816f0fca 0x9542b386af12ce 0x1f7406c83370672 0x1e540a480dd0ef6) (w 0x17dc09840d98286 0x47e31d888f0662 0x47c33280c102dd 0x2424628809d0572)) (q (w 0x5c3a2815101b2 0x1e540d087dd0f86 0x52406e877b0286 0x36604e80f6802f) (w 0xd2206ec10d1ae5 0xe241a440f786a2 0x322a0a4c3510287 0x85c136416f833a))) (q (q (w 0x6760a887d6830f 0x69a0f3c4710b51 0x6320f4c8951bbe 0x78c6ef8bd516aa) (w 0x8161c6837e83c7 0x2f82103c3e70eb5 0x103c2d4421782ce 0x28840964231893e)) (q (w 0x31bc015827a8527 0x187c54188c50556 0x26b213dc017111e 0xb8e18088170aee) (w 0x29a2199c0f30525 0x12045424335890a 0x339219bc0170906 0x2f943e343398182)))) (q (q (q (w 0x274265437f8f92 0x43a1d0c1a30717 0x93432e410f892e 0x39c0f143ef8302) (w 0xfde4628a83008a 0x103e19081e110f1 0xbc0ff85b10d31 0x4642d18009072e)) (q (w 0x177c487812d08da 0x18cc31a85e511b2 0x31a08cc017091a 0xeac1d841ff9212) (w 0x181425d837510fe 0x20c040807b0282 0xcb40d98a6a8283 0x6ce31d85bb065e))) (q (q (w 0x105600b82e71b8d 0x13f2213c86d04c9 0x21bc2c944378d22 0xee44ce446f9096) (w 0x162238cd850342 0x1a7202ccd0f11be 0x59c659448d8cfa 0x25660d809482cf)) (q (w 0x127e24288d1165d 0x129e58588451189 0x31a0f1c1e3018d 0x7242f344b987ee) (w 0x9fc1b18336897b 0x164c2ca84a91b52 0x17a42f288570cea 0x13360968a2d14ae))))))) (q (q (q (q (q (q (w 0x227ec0b50875 0x5c2d84001802e 0x162e00b85b28ab3 0x191a1a0c0170681) (w 0x5c48b45a7802e 0x16ce00b85f48b63 0x2a522d2c0170b49 0x5c4f145df802e)) (q (w 0x44e00b81128beb 0xda2fbc01715dd 0x5c34f4037802e 0x188e00b8ab28c0b) (w 0x32aa323c0171939 0x5c483465d802e 0x185600b86148cc7 0xf7233ec0171309))) (q (q (w 0x5c66b43dd802e 0x1a6600b8a168d27 0x184a34fc0171569 0x5c67f4613802e) (w 0x18fe00b863e8d4f 0x371a35fc0171b7d 0x5c0284707802e 0x7de00b81f680a3)) (q (w 0x97a387c0171c25 0x5c173425f802e 0x1c9e00b8cf085cf 0xe6224cc0170931) (w 0x4542544017802e 0x17942ea8675019a 0x28453b8b3f0bd2 0x55208ac1510582)))) (q (q (q (w 0x44463e41558256 0x17560958c488733 0x34aa3a2c12b15b1 0x336465d415582aa) (w 0x140e28185388eb7 0x14e605588fd1505 0x1d5a3b1c49712e1 0x20da3bdcb6f1686)) (q (w 0x1e8c3e887bb1a5e 0x6743ac478b9072 0xa4423c419d902e 0x262c2d285b08f2b) (w 0x60455085028f2f 0xf2c25a88e703ca 0x164a0c0c3890686 0x2b2a281c2c30a8a))) (q (q (w 0x26522a2c1a100ae 0x18cc19682eb0572 0x4bc2f385e50c4e 0xba401882ea8f3f) (w 0x1eb63f7832e8f4b 0x168a3dbc02d02e9 0x12a23dec30f1b2e 0x2404466842d17e2)) (q (w 0x18fa3e1c6330c72 0x12b41b280030906 0x233406780cd0952 0x295c015861d0bae) (w 0x2840a5878f054e 0xc07880168057 0x4b445d84a9095a 0x175c2dc88cd019e))))) (q (q (q (q (w 0x28fa001c0a10296 0x98c07884830aba 0x173430685a50682 0x1c205808d0b96) (w 0x52c06780cd06d6 0x1e5c309400784fe 0x3c4005848306c6 0x4b445d84a9095a)) (q (w 0x174c2ec85e50cfe 0x1654154827f000e 0xc360861d131a 0x11640a580a10056) (w 0x1e10f80c68007 0x226200bc0c51bd1 0x31409f815300aa 0x5e0628ae9002e))) (q (q (w 0x8aa015cdfb018d 0x5c0bc86dd0162 0x4fc058813a811b 0x23402a801702f2) (w 0x1eac0a887408163 0x1b7400e8070818b 0x76126813f1abe 0x7600e80570db9)) (q (w 0x1c617688dd126d 0x2d320a5c1f90365 0x23b435c859509ee 0x13542b1417985ca) (w 0xb1c0508a568367 0x93641a8b8a83f3 0x98e45789b305dd 0x2c2a0fcc25d03f1)))) (q (q (q (w 0xbba13fc9c5117a 0x187431588af18be 0x345c5f787028683 0x3cc3d5436b8f7e) (w 0xfc424d440b8f8e 0xa5c14582cc88b3 0x64446b85628517 0x132c2158b608323)) (q (w 0x10ae1be86b2852f 0x126e2358ad5132d 0x1f3c3788163101d 0x13564ce80c68997) (w 0x32e2062c0c50f65 0x70c397455d8a86 0x14d211bc235046e 0x2d8229ac1530172))) (q (q (w 0x2f8429a45cb8886 0x150c2654535827e 0x6be0d782d68997 0x31a028c19700a1) (w 0x14ec1a441978d2a 0x30e42f642d79466 0x15c06345cd8572 0x31c16b87528ba7)) (q (w 0x32e436e85430a7e 0x7c3c442d78a6a 0x4fc56c82d70686 0x1d4a00fc5350dba) (w 0x7c6f442d78a7e 0xe9c0a2401f8a6a 0x51600f853b0692 0x4821d3c45f17f5)))))) (q (q (q (q (q (w 0xd240a2803f0d1a 0x14ec05a813f074e 0x14d436e808f003e 0x31a00fc53515b2) (w 0x7c6f4403f849e 0xd3c1a4401f8a6a 0x10fc2198440828b 0x56c0688732874f)) (q (w 0x3463e887531362 0x6ba0adc59b05d9 0x1ef415582650616 0x243c2db8675138a) (w 0x179c2f485e50c4e 0x9740558a8314aa 0xefc1a58dd2835f 0x12b2219c3c3094a))) (q (q (w 0x197435f842f06b6 0x2c155443f8926 0x2ac2f288ed118a 0x14d62bd8afe894b) (w 0x187c2cdca530599 0x12a457f867f0af2 0x18fe2bd88388c1b 0x1a5631b88570b26)) (q (w 0xf5435c825501c1 0x414601859305f6 0x33f44a4878b0af6 0x1a5458583011072) (w 0x1f44068847f053a 0x202450687fa81c3 0x31a34ac72b0f8e 0x31742b241dd83ba)))) (q (q (q (w 0xf8c40345659136 0x3e607c87c887c7 0x36a2359c4851789 0xd9419b4345868a) (w 0x36a467089f30512 0x1ae406680cf0952 0x199448085d90cea 0x3360528df91456)) (q (w 0x31c6d1884507ed 0x61c190826c8513 0xfde6d18740830f 0x15ec0898abb0dbd) (w 0x259c480848507b6 0x10b22eccda90cea 0x215c2db88fb0a06 0x1ec466287c08a07))) (q (q (w 0x2bd432a85b08dbf 0x1b7e36f87b28e5f 0x1fea3c4cbed018d 0xc9c123478f90ba) (w 0xc9e6a986de848f 0x35f447d850307c5 0xb6c61543e391f6 0x16544378b988dbf)) (q (w 0x2ac6cc479789ee 0x359c18487608f8b 0x1f36225857b0bb2 0x37123ecc0ab1251) (w 0x1f6e01389c70156 0x258a124c2490dd1 0x34bc1fb46e98af6 0x1f761ed8aa287ef))))) (q (q (q (q (w 0x1f0211bc2371715 0x1ecc3d88d53066a 0x183445086748fbf 0x2ac16184cc8c1b) (w 0x109e213889a8fc3 0x4c2ff47e3890a 0x261c15484ad06b6 0x3bc47688cd085e)) (q (w 0x18cc31c81cb0926 0xc246978cdb108e 0x29d413240138586 0x2cc0818b148fcb) (w 0x4a3f3c36904ea 0x241446240138896 0x68412682368fd3 0x20fc18489c4846f))) (q (q (w 0x260a3f7c7d50f4e 0x175461487f5813a 0x83415c80908fef 0x213c2f386270fda) (w 0x1ffe184827e8123 0x3cc18487f50121 0x1c6405084cc8123 0x1fe23fac8291a32)) (q (w 0x20a440b84cd03e2 0x2ac0f881a2899b 0x1fe43f684cc8ff3 0x1cf2266c2c301e6) (w 0x201c3858bdd05a2 0x20164f386448ff3 0x243c24c81110fed 0x18d422d84550bca)))) (q (q (q (w 0xb4459788ef0c66 0xc24402870b0ff2 0x68413388090af6 0x44640387b10ffa) (w 0x62222ac12b12f5 0x1e020c4c045163e 0x17a41c083c311f6 0x3cc4518865145e)) (q (w 0xb0c710445b87b6 0x1266485844b04ba 0x37623c0cc23077d 0x156435a8a8f060a) (w 0x19fc023863b0b4a 0xf0c1e9833d0dc2 0x2a422d80450f02 0x24a43cd879d0eba))) (q (q (w 0x3cc09584990fb2 0xe441ef449987b6 0xc4c10782cf08c2 0x12146b381fd178a) (w 0x2d8422187b3066a 0x7f628287bf0ebe 0x1ecc6a984850225 0x14140fe81a30ebe)) (q (w 0x7f63df857b09a2 0x68c24285091899 0x1ecc6a987df0696 0x32940d08d851726) (w 0x15ec0fe82e50f76 0x7f63d587bf0f82 0x83e66f8091018d 0x28ba1c8c7d5107e)))))))) (q (q (q (q (q (q (w 0x14261e183d30fe2 0x99c060824d1231 0xd540d089390122 0x9361ea860e8183) (w 0xefc1c0804510ca 0x31c66f850911ce 0x110c1aa80f30182 0x83c40b40c196c2)) (q (w 0xdfa060c0c10b4b 0x3cc06087d7049a 0x31a060cb610886 0x2743c082370a12) (w 0x116c3e68929008a 0x9361ed80f30896 0x68c12685a50f91 0x20e2060c5050182))) (q (q (w 0x116a107c7d1041e 0x71c0d18235008a 0x19c45c98551102e 0x329403081a10122) (w 0x304172820f0a82 0x1eca060c1fd0722 0x1efc5b084430d66 0x68c055832683fb)) (q (w 0x34443e0857b03fa 0x7f606087bf0f22 0x213c44d80450741 0x1fbc31585b91146) (w 0x2d9a11ac0f30f4e 0x93622e8461099e 0x93438243278e32 0x27c0fc83270ffe)))) (q (q (q (w 0x1f5a1c8cb6106aa 0x68c24c87930aca 0xb0c0bc88ae8743 0x11444886c282f3) (w 0x1c142bd82970b1e 0x63c27b81790fae 0x9740fc8b93169a 0xe44221809f05ca)) (q (w 0x3cc11a83a116c2 0x2972060c0c103fa 0x20dc3d188110896 0xd4427f83ac82f3) (w 0x275413a83ed0692 0x3042e341f985aa 0x27413a890883fb 0x36a208fc1a1023e))) (q (q (w 0x19fc11ac7b31aa6 0x1f0432282b9023e 0x1eac3dd81fd194a 0x2ada1c8c0c103f2) (w 0xf1c19b85b302fa 0x12a419e84810906 0x71c40b85930b2a 0x19fc3618829107e)) (q (w 0xae4048811f0df2 0x8542a286450072 0x83a048c1a309a2 0xe440fe8091194a) (w 0x155a048c0c103f2 0x13dc26780bb0752 0x165422e84610472 0x18ec42b87030662))))) (q (q (q (q (w 0x136c33f86790006 0x1d7c3da84431b52 0x1f043c88d110f66 0x28da0bec7ab0f7e) (w 0x11443283d5016a 0x239c1df869b0702 0x7f61aa8b6113e2 0x27451687ed102d)) (q (w 0x118418f88b9146e 0x7f41e183cb099e 0x3cc5b084130886 0xf0c3c288d2841f) (w 0xdfc0fe848507aa 0x3cc5b084430f92 0x104c0be820f0fae 0x2440608b6106aa))) (q (q (w 0x176c0da85ae82fb 0x215c18a83311096 0x336c2c1863b0c3e 0x121457f867f0cf2) (w 0x1ed40d187b3046a 0x34440fec7bf0ebe 0x3043d587c10f22 0x13343d4420f8122)) (q (w 0x151c146431f907e 0x34c1d683bf045e 0x14141818c81a7 0xd441a480058652) (w 0xb544ea8bf501a6 0x34c00284ce81a7 0x1ea2002c2d517ea 0x20a40e388170fc2)))) (q (q (q (w 0x32a451c85ec81a7 0x24bc36b820301a6 0x1141c088a30bce 0xa3607983bf0776) (w 0x226a069c0d3107d 0x3cc3d38203097a 0x36a40e48676866f 0x3cc485879b090a)) (q (w 0xdfe05587ec8393 0xc2419b81c90586 0xa341a5817901a6 0x1f8c3e4417981e6) (w 0xa363c987d70faa 0x2440d1817982f2 0x3040be8005041e 0x7260e487a2866f))) (q (q (w 0x2ac3f6839d0bd9 0x3cc06983090392 0x2ac2258a2c8393 0x7243c987d50f92) (w 0x3cc00283370786 0x3040be81a3041e 0x337c18f43378122 0x724661428d851a)) (q (w 0x83c14681790786 0xcdc063817d0346 0x1cf2048c0910182 0x68c34586450572) (w 0x68408882e51726 0x201c3d888090612 0x1fec12687f88183 0x31da088cb6106aa)))))) (q (q (q (q (w 0x249c0b582b100ce 0xae41df893b0166 0x34520bcc3090e7a 0x2df4318891d1476) (w 0x1fe40bc8cdd1822 0x182423f810f0e56 0x1a2c39e82b90ff6 0xc2440381110346)) (q (w 0x230c33f41798f62 0xf0c1e9833d0dd6 0x31c40387fb02f2 0x1ec418481110346) (w 0x202406081850256 0x19541f080108183 0xf1c24785b10c82 0x1a2c19e8265078a))) (q (q (w 0x68c40387fd0ff6 0x47c332867f0b8e 0x151432286eb0572 0x3294060880909a2) (w 0x1f1c06081f91006 0x63c3cb40c18122 0x2d845c98b4d0886 0x1cf42e58ce28223)) (q (w 0x1ec440483090ad6 0x201c06087990586 0x155a08fc0910f8e 0x239c1df83a9045a) (w 0x12b44f083c313e2 0x200c3fd84f7194a 0xd5422184130b2a 0x4c3fd417996c2)))) (q (q (w 0x23340bc81a319c6 0x34bc31b863910ae 0x1e64161811f1012 0x1ec43e388070182) (w 0x24604887670ffa 0x188c46c848b126d 0x13dc21a897f0d72 0x7b429b825118ea)) (w 0x38c15c82d9031a 0x15ec221844f088e 0x60c0b30a0a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363152390),(1,164713282907300581937537245383196120678425),(2,129208119844978),(3,11677343759),(8,103375185313602399407587400),(9,1393961288191071237026515345867653634431639574),(10,130868802688602808906743815),(11,270361),(12,126456119107681),(14,788222854126379041),(15,1761313),(16,1277980),(17,170158797597620390137328398109107162447898),(18,13557268573),(19,128658296782878),(20,567608602161276513951392656056229189337105),(21,10738720814),(25,1712192),(27,247603725368623709387250311174),(28,127005874454574),(29,12618117929805699014681),(30,1058448728380383377),(31,11879456814),(38,91269197053998),(40,255032272520084151639889534986),(44,29318849468124207614500886),(48,1040432126954569774),(49,15503802569),(50,7748465774756885626994),(52,1040449722094108817),(53,102816082419832),(54,7674638264414590042248),(55,7674624745370176069774),(56,284754017687187867269845041178),(57,981870484969185307),(58,102816082641016),(59,16443449533),(67,968376734893424754),(68,121510330515570),(69,58654213782778251633642296189116481565),(70,1179681),(72,1040451373172523039),(73,129757942775889),(74,66497672402373436857565324),(75,1072109273214080734491128037431),(76,65289853400915678606860438),(77,309521584070553915114050027549),(79,14564114486),(87,100617059385513),(88,1302561),(93,14228734150),(96,11802263215662145999690186450003892901416239210614456842682394),(98,102265185058849),(99,1425454),(100,86745666869564125003120662),(101,12215115830),(102,164715609056293214608402239853931062886425),(104,128649974784033),(105,35560540592837951690526592687690473498),(106,124259512541298),(107,118210050777247),(108,1040432130980995095),(110,1058466321506164911),(112,4746383463504526401794694638403639),(118,981870488727281691),(122,69521130730622216419066004),(123,127007821758663),(124,8670789456647290773568),(135,309521584070576445756839034909),(136,571996610391298864027663794231),(137,19109802627395240610011181250072821792),(138,240186966387719739778397323289),(139,83567246057496),(140,436943330464079867606855939024829863378959),(141,940939013525403961419945697309),(145,66497783078335928956305556),(146,96217938993297),(147,299616249703454172813558284317),(148,8597218666330316988586),(154,6369444173129812637842476311650351),(160,8486488680432690905202),(161,129206845006024),(162,118211728736455),(163,129205167054968),(164,1058472920253817031),(165,589388003217035608222901295356299104829472),(166,129208120205527),(167,106393220434204796455190560),(169,10470228001),(170,65893172486485231494725663),(171,10470162465),(172,94904919883651758474739738),(173,4237569029563800474965969709925440927150850065),(174,83572547919905),(175,10552596076480952533023),(179,788217356501598353),(183,127005338443918),(186,262473513392659557448776220682),(187,203417369329699),(191,14905419600110310195234),(192,1058464123690893486),(195,68613440133636077340803186),(196,1053951176133042191),(197,128658364096576),(198,12081004712),(200,276895188119542529707702894009510433681369394770706466),(203,11409694766),(204,10847144907794660253702),(206,10604216353),(209,1753174),(210,12550856818),(212,27808651527870649867649038),(215,93546610447365407402543579115395911905928722279251992),(217,111829918476949987696984103),(221,1032479775902164654429017956383),(222,63774047033422727061168142),(223,102815746965618),(224,95668115750942),(226,3579439765654531617179110517549393493321203744),(227,14362312793),(229,849264650346164774728439889952),(230,1040432130579177617),(234,8633913962000344662043),(236,12483526717),(237,10994736881380184383498),(238,102815948431406),(239,1040451924003102874),(241,1058448727105191982),(243,8154447287109207810198),(244,8671005645374336917646),(248,129208120172658),(249,6862873374452841963543),(250,124258908258418),(251,3166841946426044148029137236295895989476368410),(252,129208119910514),(253,15705358456),(254,291312613170808802309570281373792888684575),(255,1040432131183132718),(256,128452353101016640017219596),(257,14630715485),(258,1058466323384975474),(259,7933059316282608001174),(260,1058448728715903022),(261,32947139636544433706827810),(262,94905288935630121780789279),(264,15168135282),(265,126454440779806),(267,118208171581585),(269,3288653839),(277,10671538209),(280,995415378846384278),(282,106393368170289171337265184),(283,1040432130981806222),(290,247603725700719154157431570448),(291,52174531574135881825906638357912756270),(292,1035930730847658157),(293,824254950418817166),(303,17531416866987304116371462),(304,1378164161762459699),(305,52178486814857015110190098567072727066),(306,12987052816778924843040),(307,129204361732262),(308,100617462112370),(310,6936818041063652671602),(311,12148170866),(313,846779544954421390),(314,12282388594),(315,12550824050),(317,71946777681972486200700469567958466566),(318,1058466318552809536),(319,299616248522722925113529073690),(321,127008761045161),(322,114859759342597481028821024),(323,87421711753361),(324,4766829272729370187430001906024479),(325,115461137539186),(327,711652310518538270),(328,120410953375858),(329,18136064199188913963876374),(330,1035947773344825441),(331,127008022667406),(335,134155586650226),(336,8671005660764881961024),(356,11806208973589042167833),(358,134154512908402),(361,2028399433919380983149711151349784),(362,129208120270962),(363,128653464494113),(366,103916265455784),(369,102811988394045),(370,15705333875),(371,963203790936997240536834424849),(379,842273747243450525),(392,104576326557677776622018591),(398,1058448728514576498),(401,15637545097),(403,8670947113973417213976),(404,14295916658),(405,12987489691780497276944),(409,27505276271257128777539606),(410,37783211994024354503131168),(412,127008291610807),(413,8671010164367127068786),(414,12987052816778589241376),(415,11437526309087280939033),(416,8681307118151712408278467210526746),(418,309514329630174497402702463008),(420,14228750536),(422,1468229558448218118),(425,127008761372873),(436,14698569842),(437,460559638075388343017011601440),(438,120410080493710),(439,986406528108871734),(440,1058466322378703002),(442,129207314882764),(443,1058466323385000050),(444,1058472920589369458),(445,66800678634040638034854036),(446,14430134386),(447,2535526531840143661294372874616863),(449,12765628834200420605963),(450,15436898419),(453,127008022577175),(455,120408268595264),(458,1058442131310518414),(460,981886975428763675),(462,309514329630138465305336471574),(465,15167873138),(466,10134397042),(467,118210788769934),(471,127558181560496),(472,129207314808974),(473,104579573292723340455665695),(484,240186967199498103152342990870),(486,14228791441),(491,2332724718724998253256490438705158),(494,14351832620417824284678),(495,32947139636544433371283490),(496,1522279352254496851),(497,1042411407431183614644270325782),(498,124259646742642),(500,1589803657770450986),(502,124259109585010),(503,8634121175972521042089),(505,118761685704818),(506,120410080764018),(507,435600479280990322611738818990461361061918),(509,103375628089504463476801558),(510,129207314866330),(511,7018003432872599576236663391862794),(512,120960977182834),(513,511805285337479959051515517612377982173218),(514,309521584070535900715809177632),(516,103366643630194),(517,981886977643372571),(519,129205167038621),(520,134153036587122),(522,389299645075102643614248539636182877913105),(523,8671010142375350845554),(525,547234787217611054777789235344),(526,12214255649),(527,36574286156377732552261664),(528,1035913683047817277),(530,529884280459922632698105167897),(531,2454411750218125035474440857845791),(533,134154848264306),(537,23596129642475155042909435547246583830),(538,13872915380278011953208),(539,1837526379173314600),(540,968389382297403545),(543,67797768039999964398932169738355474454),(554,119852807495711),(556,129207314866333),(560,119311441690777),(561,37783396492984790827851801),(567,299616551602849651702133833759),(568,70730683861142989232857263),(569,69954314986248832617811685594341376054),(570,127008022716530),(579,12765849526525684760635),(582,284745856257174233466464870422),(589,309521584070553929409513275418),(591,309514329630138468605683499040),(592,36573843362462369485094944),(594,124824800856404757194203143),(595,299607786041985620508739362830),(599,1666451723256750181),(601,194620672491619),(602,15772262570),(603,767611684168065468537604784168),(604,708172733762614003680923615263),(605,15705358563),(607,284755831075917288663650066470),(609,31738066224962816346259490),(612,121510733349021),(613,126453501255713),(615,1736913),(618,1053944578527313966),(621,4612122915974116999197),(622,71946777714159531832689697108019986472),(624,4464575984432851640345),(625,97318255845422),(627,1099006964489633906),(628,8633895978397020291217),(632,16375799922),(638,118761685926041),(641,1042382087327481035551121268758),(643,129207314784426),(646,121510599155912),(647,1040449723167924288),(649,123617129618052973334986786),(650,1035927981598785678),(651,1032495794575179479632694444058),(654,120960977428594),(658,995410978652020850),(665,128658297241686),(666,309521584070576447957741535264),(668,26297162157928485549760538),(669,14430150809),(670,56221765749391227049426976),(674,127005875363985),(678,126035128903319903525101618),(679,13873000950870357991480),(681,309521583664748077784295014425),(682,120410819068061),(684,222653386407942),(686,126454440779809),(687,15705358400),(692,101167351930994),(693,309519768837001462063827255318),(694,1099007517198532722),(695,106390084357094681826557981),(696,118209849516146),(697,12655011423452152913952),(698,120960977658043),(699,103366643654770),(703,2535600816706162261670369016897568),(704,36573585072016539659739153),(706,990912328974811250),(707,1022612221130992629449635618845),(708,118761685508210),(709,224852409663494),(715,1053945128820097138),(716,120960977199218),(717,93700753977060328970051606),(720,1058473471284396146),(723,1824012830304206920),(724,995413729243398294),(725,702640713217089569),(726,14315123789751604543522),(729,1769969634775760968),(730,15089887040847405711394),(731,3449143),(732,3514655),(733,3547451),(734,37782916774058281973399612),(735,101167351988383),(736,824246153520562329),(737,3318025),(738,12987543773460409483296),(739,127008022913138),(740,128657290354802),(742,968371786687971385),(743,37783396411919996394340381),(744,3579078226246335963158),(745,9731956782),(746,981886983817388059),(747,3514649),(748,20771641890459601515178760084308377632),(749,113643491624268673533354039),(750,87971601817753),(751,36272091640008665385730100),(752,3514653),(753,3547421),(754,3383583),(757,124259243876466),(758,12214599737),(759,109962371203209),(760,309519467786282299260091490318),(761,129208119681138),(762,14942272545964605792262),(763,15089702383366206349318),(764,215511393419310),(765,10671595673),(767,247616118444883924500302872582),(769,8375664083211111284851),(770,299613227610234533879222730786),(771,3383599),(772,309521584070576447957808676896),(773,32040223946949318993838090),(774,3936246243149711280171542755869999340584165398),(777,4206118886174890213382),(778,14351814606019314769930),(779,69521130627034477657006225),(781,160949132097927575430135726094),(783,3547447),(784,968391028141899890),(785,4021867635813772754988),(786,3383611),(787,3416379),(790,14020088512500852293692),(791,8597025012095827361942),(797,3547457),(798,3187043),(799,1053908841110855786),(800,3187015),(801,37783211994006760236449824),(802,127005942538415),(803,14942425704640249831496),(804,100616455315570),(805,3318099),(807,824258247879999602),(808,96722736381093845670412320),(809,11585253399457786454071),(811,127008022847647),(812,995410979054829682),(814,15053106169082507141192),(816,37783211921946417352228890),(817,1823983689890258959),(819,119854821253149),(820,27808651527870649867649046),(822,3514715),(824,1044962122311065775),(825,14161477815),(829,29079742750146929419105613692732178458),(830,247605841542286926641138581510),(832,11585118278274758623261),(833,37783211994004011390222378),(836,126454038126616),(837,119852807954519),(838,15503909019),(841,15052993577442286829597),(842,981870486714253360),(843,55616786528941771532173456),(844,34712057819312087065533747433459632737751801389090),(846,11806208973589243494429),(847,7707625169460216035147098670899272),(848,85768417288256),(849,9664659489),(850,1053945129088696474),(851,14942272559708702466054),(852,2535600816705977789725482202652727),(853,3416435),(854,3449203),(859,15772377181),(862,16443408569),(863,15052993577442018517068),(866,36574286156395326617550880),(867,102265050841121),(869,1950089428668399638),(870,29319808829440772280672285),(875,12765561280205473407007),(877,11879686190),(878,10604380193),(879,6826119564971933376632),(883,129206173687981),(884,2535600816705940878208092799950874),(886,986399382491603098),(887,1058444880223993998),(890,981870487116668955),(893,36574286156377732552253472),(895,4464548965583463874585),(896,100065759207481),(899,14315123814493300858897),(900,708154901664426648692720926751),(903,47688082829932397421023843468236267546),(906,126454307012641),(911,26296534919090934823247901),(915,2535548817784198423395765091368994),(916,103367400765086945107173401),(919,56826809262115181792102282274938617926),(922,69823362131476081516896302),(926,309521584070535900715876286496),(930,10469253151),(935,842274846687944858),(937,128653464518689),(938,12081045679),(941,1318505194875462800580500705722382),(945,309520072249075010235386822685),(946,309521584070576447957741568032),(951,1062978719843835950),(954,114362498277535),(955,299610809168213914324107051039),(956,1040451924674093198),(957,55011954377971918168129566),(958,129207314366606),(959,963870386419859479),(960,62869381905153601038860314),(961,15237528551280588808230),(963,27808651550416138681237526),(964,1058470170803527726),(965,11806970151753713795104),(966,1059731987518848873676346228762),(967,981886979790856219),(970,990912328974418034),(975,30409457654975815814022800758880288782),(978,1414163272303001611),(982,284745856294081232413839851546),(983,963872582959571002),(987,262473513392659557448776220687),(990,114859537981668596111482906),(993,794823699591872109683300106262),(994,93695994163116321102151711),(998,2535600816706494325583344669515808),(1001,767549120744280908782603853851),(1005,8634112154476527411223),(1006,37783396492986990186684445),(1010,309521583812322030925807845408),(1011,986388934245425266),(1012,26296202859673312393682958),(1014,309512515282083774287235506198),(1015,11585374999400195514394),(1018,206912284576319093672379643636234299105306),(1020,4421941665151181959016831261311008),(1023,309521584070432314625576140826),(1059,19647258430245742634549270),(1060,126454038577241),(1062,19647258389713345988214801),(1063,10551947470165694996502),(1065,29319845736440270149992480),(1066,19647110820264355939172366),(1067,3449209),(1068,15385102504420222361626),(1069,70426459684953573556682784),(1073,284755528881373903497283764246),(1075,1058470170803519662),(1076,36574286124865180886564896),(1077,12987070831177367224400),(1078,2892063),(1081,37782916774043986778521632),(1082,2892091),(1084,12617998506),(1086,36574286084320138245832736),(1092,309521584070549424160954171448),(1093,569518310358178036727345963040),(1094,126458200146062),(1095,3547423),(1099,129206576586894),(1101,86441553801713007995387935),(1102,10738720910),(1103,3732416480631746550397719739105311),(1105,10551947470165694996494),(1107,1040440377856114857),(1108,29319845686888028321480733),(1109,34458075451054643992690728),(1110,968374535870169230),(1111,11437526296992653131814),(1112,1621353595046060072),(1113,11806479192865622130736),(1114,3911169165216524091398),(1116,12215058489),(1120,19647258394216945615552526),(1122,10551929453568162258958),(1123,96218006151322),(1126,3514721),(1129,29319845686869884500394006),(1130,309520072249192106574746091552),(1132,3383643),(1136,66196141946244982651985978),(1137,37783211917454912755327005),(1138,117657945710681),(1140,29319845722916825407553568),(1141,87420771762222),(1142,3383607),(1143,36574286084320138514333728),(1144,2629943),(1145,19647073926779507122053142),(1147,2810167),(1148,16926990787607296603275286),(1149,3449175),(1152,3383639),(1153,309521584070549423609117614102),(1156,1040432131183337622),(1157,117659958714422),(1159,3416445),(1160,2214846489),(1165,120409074098346),(1166,12282405017),(1169,102815075917977),(1175,3416411),(1178,118211460276366),(1179,12765664863547799822362),(1180,127006881996969),(1185,85766269542459),(1187,124829265238709666251997271),(1189,19647110820264355939139598),(1191,981870487116439579),(1194,102816686727321),(1196,15704260655),(1197,15704899680),(1198,14631010397),(1199,129206173802669),(1200,11806208971939372072977),(1202,128657491804302),(1203,3383667),(1205,986375740105891990),(1206,968361341596418201),(1207,517286689366230118061172669833153459150879),(1208,37783211921949166198521888),(1209,309520072027714081350872203293),(1214,102816753819802),(1215,37783396497499936803749944),(1216,1855518784631537696),(1217,4685689757393953241241532473016346),(1219,12617969311018801094687),(1223,86869271273502),(1225,128649974456375),(1227,13651153631026661179442),(1228,4464580488031405129753),(1230,1053944579131490446),(1231,986400482137440410),(1232,83567246254135),(1233,19647258443765338347929626),(1236,309521584070553912365539541018),(1239,96718529974000387191210001),(1243,819742001720664094),(1245,120410953302203),(1247,120960977617083),(1248,103915594293390),(1250,11585073225236054728730),(1252,15503999177),(1253,1693488158186602552),(1254,87421577265242),(1256,1040455769877454919),(1257,1396207697464320022),(1258,15772434637),(1259,11806600820294681067575),(1261,118761685852310),(1268,114362766712991),(1269,14430060745),(1270,122105197422654854925770786),(1271,12416557208),(1275,15772377239),(1276,1414215499172503594),(1278,100615985537169),(1280,10671480878),(1284,1012672734756945604285275889698),(1285,96218878656654),(1288,819734301381173264),(1289,120410617782426),(1290,10551929440923711389721),(1293,96768433053742),(1294,27808651491856696322809878),(1297,26296202859679909463449614),(1301,29319698144468883111936022),(1302,29319698112917294823981078),(1304,10551803340134145040406),(1306,123617277192009961460531234),(1307,127008023134358),(1308,12765709902292852490266),(1310,240188176272918688670088126495),(1313,127008022642771),(1315,788217356233130129),(1316,10671562897),(1319,309514329630174497402702397472),(1320,1058470171944370350),(1322,26296202859679909463449626),(1324,14564376781),(1325,26599578134303431016497166),(1326,26599578080272879938953242),(1327,127008761110697),(1328,819723859510845494),(1330,859185701154617269142688104474),(1334,571996609764109550677863374870),(1337,1418687215110324256),(1339,2398346975798534291481),(1342,126456051449903),(1344,13288718411),(1345,10551929453568162258970),(1347,10604183585),(1349,11437526317883373985814),(1351,11806461178465904492561),(1352,127000640020519),(1355,128655074705455),(1357,1288108110657085466),(1358,8043600154838469697559),(1359,15200680130468276559932),(1360,129206173704365),(1364,1414228693312036906),(1365,309521584070549411513952870417),(1372,74051171000361621958098976),(1376,118761685926043),(1377,534850550051423518200377278608),(1378,4021867630863151349766),(1379,103916131229862),(1382,120410079993883),(1383,10552235715936553009183),(1384,118207567044691),(1388,10604478497),(1390,64987511270063823201181838),(1391,52174349017582079009859655311515041832),(1395,118761685827735),(1396,10201727009),(1397,15772385499),(1398,11806735945873540644896),(1401,87421510402094),(1403,7708093146764150929878369727389722),(1405,129207784661197),(1406,113652309244507546731610189),(1407,36574286124867380379582496),(1408,37783211944482009621430304),(1409,20771641845889226296923010266824966161),(1410,711654507394080798),(1411,11806479223652350337056),(1412,14905428604010761609222),(1413,11806461178467179749408),(1414,542278793642921171429886263318),(1415,29319845722916825340444701),(1416,16443408573),(1417,117269494144196338226946082),(1418,7748434238013682426006),(1420,101167351947414),(1427,37782916796570231252451357),(1428,259998238514953939953316651042),(1430,14765744330),(1431,11806479192865622130720),(1433,11806479192865622065184),(1435,102816619479190),(1436,1558357077607989274),(1437,37781330205425513064038426),(1444,819740898450939932),(1445,87421711761553),(1446,127558852821207),(1449,14765744333),(1450,102816485294234),(1451,134705946779861),(1452,10201276503),(1454,128658296979510),(1456,15503917271),(1458,119854821285981),(1459,129206576586950),(1460,15772262598),(1463,100066161795102),(1465,53497365842395795596451862),(1466,1058449279075868826),(1467,127008761061542),(1468,120407194804366),(1470,124807925784691),(1471,37783396492986988307603485),(1472,13557637318),(1473,571996609764109550677930729494),(1474,711652308370792478),(1478,1040455772025569454),(1479,309521584070576447408052830240),(1480,118210050654367),(1481,127008761372838),(1482,1040455773166420142),(1483,544759813427198308464242081834),(1484,11437499272096421175334),(1490,9530122315),(1491,725166961449500688),(1493,11585118260682304167978),(1498,129207784399021),(1506,36574286124867380446691360),(1507,120410080772283),(1511,32040223946949318993838107),(1516,87421577068602),(1519,981886983817895994),(1521,96768432914478),(1523,119857237205085),(1524,37783211921949165929889821),(1530,129207784300717),(1531,15704457263),(1532,1053944579802652841),(1534,15436021807),(1536,128653464035358),(1538,981871586695684126),(1540,14362542169),(1543,12550840477),(1544,12349530278),(1545,1058472916629209118),(1546,128657491828878),(1547,115459191160925),(1548,109412682432649),(1549,103916131229846),(1550,100616052662429),(1559,101167352111263),(1563,12617998487),(1575,118209849516210),(1576,1040432681274720431),(1578,11437499272096421175318),(1579,8375664084311025746090),(1580,15705358383),(1581,11806600820292197998623),(1584,1040451924875935949),(1588,98967590600800),(1589,1035926881885814886),(1591,11437373169657520111647),(1597,777516413555760094553181634604),(1600,2398328957001978265617),(1602,14497276083),(1604,93469830922286),(1610,96768164479022),(1611,96768433111086),(1612,126456319918127),(1618,1425515),(1620,309512515282083774287235506190),(1622,14020088509750865256508),(1623,15436054575),(1625,788217906391629969),(1627,842268248410013742),(1628,126454441230369),(1629,10551803340134145040398),(1633,15703998511),(1636,1693453525650997364),(1637,1040432130646196270),(1639,106692167985821077882535953),(1640,96720780832567248749453344),(1641,981863890114289680),(1645,299610809352780439751368302624),(1647,37782289463144991374442527),(1649,8043744286519219970071),(1650,127008291610774),(1651,11843201539279130247199),(1652,215421213946507966182341214239),(1653,240186664156269352916145717279),(1655,240186664156269352916078551055),(1658,8043618185727237677083),(1660,36574286124867378299011097),(1661,111829881506892948957519927),(1662,1053962166686457949),(1666,15435563055),(1668,711654509541597217),(1670,86446239720618523787264014),(1671,10551974491763392094230),(1672,102266795671609),(1675,837753100084912186),(1676,83571206004825),(1677,85769960824925),(1678,981886981669904411),(1681,6862891422939030634527),(1684,2129900615736198756450881027457048),(1687,96718677800160054364004384),(1688,1562782060006227994),(1690,15705358460),(1693,14020511895396717264956),(1694,128658297012282),(1695,128658296766492),(1696,128658297274458),(1698,8486322025807343845518),(1704,129207313866835),(1705,117660227149882),(1707,711652309981650974),(1708,118210050850999),(1710,120411020517559),(1714,1035946124346056878),(1715,37783211944481459865616416),(1716,116010759012502),(1718,103366643867802),(1719,945838393240854617),(1721,1058448729051619482),(1722,1035914782559707169),(1728,126456118911040),(1730,1040455772025577647),(1732,26297162157915291007500302),(1733,284752505349182113926925770781),(1734,12765664862997775466522),(1735,11879653422),(1737,11621840609843316252698),(1738,819738700904136727),(1739,1414190210337841178),(1741,1044962122311065646),(1742,1012665177679242374300435759121),(1743,15705358432),(1744,2398324453952576544793),(1747,129207314825370),(1748,12987070831177367224352),(1751,282280554353321082217820389410),(1753,114362498146449),(1755,4340886303139153842114720598065181),(1757,859166961513258265664530341919),(1761,12986944724889504055321),(1768,127005338452137),(1777,129205167022126),(1778,26297162157928485549760526),(1780,10604445729),(1782,119857371389982),(1785,86445059002895917297958926),(1788,12618009843414642122777),(1791,2535585955985303143781221217329166),(1792,1040432681274695833),(1807,1067457027952148576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29641bd8b190241 0x2cc06f80e300ce 0x236459c4067811e 0x164c1a586b90776) (w 0x1e0403382b91112 0xf4c09f808f0182 0x73400f81a307b6 0x2a1c0ce857b1bd2)) (q (w 0x15140ce830912b6 0x11540a880c501e6 0x2443a2812b0dba 0x163c3de8d2880cf) (w 0x1b2412d85bb0b26 0x251c24d866f0d72 0x1f24242844b126e 0x7c0d183db1222))) (q (q (w 0x1f5c2bd87cb0ec2 0x19c20587ab0faa 0x4ac36e83d308aa 0x256a033c091053a) (w 0x1b742a2815103f2 0x30604880670256 0x19c06081f91985 0x4ac36e8545018e)) (q (w 0xc2437440678122 0x314543819d0f1e 0x54400f81a30256 0x244033841d08aa) (w 0x1141a58d888183 0x36341c083bd0776 0x102c3d587d51b76 0xf4c22a83db0182)))) (q (q (q (w 0x1074055812b0dba 0x24400f81a300ce 0xfb413781228183 0x17cc047814907ca) (w 0xb540028b8d10ce 0x93c03784e8800b 0x144ad806f80ae 0x2b641e9813f1bd2)) (q (w 0x1b74060806702a2 0x1ba08fc0910256 0x486652806f87a6 0x47c3e4800501a2) (w 0x19c0608ad91bd2 0x4ac048813f0dba 0x110c5b08d52800b 0x112c5b081a280cf))) (q (q (w 0xfe40a440918886 0x47e11b80c68183 0x2672091c5b50d7d 0x2cc48441498342) (w 0x52602b814882f3 0x189409880d905d1 0x36619686330bca 0x19720bec5590c01)) (q (w 0x95469141858b16 0x2df44fb84c90566 0xf4c1dd8aeb06a2 0x7263228a51071a) (w 0x2134073805b0ef9 0x16e063812b0dee 0xc2440a86450392 0x369a0e4c7bf107e))))) (q (q (q (q (w 0x6844848d690102 0x32ec2648736841f 0xeec575804506a2 0x83c02d83d30762) (w 0x2cbc31985e502be 0x20fc18481c90572 0x182202dc38d0f7e 0x2bac23f84c903b2)) (q (w 0x8b62648aea8393 0x57c097820f000d 0x3a423f8b0f0e1e 0x20a41168739165a) (w 0x112c0e487c10ee6 0xe34031814d0346 0x57e4fb820e800f 0x11fc33082230eb5))) (q (q (w 0xc243968b2d01d2 0x31c116857b0f66 0x18c003881702be 0x1e002838d00b6) (w 0x1bb40738d930fdd 0x68c05580590e6e 0x1e9c40a814d04ba 0xe3403180070f7e)) (q (w 0x17a4567405b800a 0x68c0558503161a 0xe340338791029a 0xb0c0738a5482bf) (w 0x7643d486ed04ba 0x336c3d442238612 0x88c11bc44b0c12 0x5340d18b2d08fe)))) (q (q (q (w 0xe34031800702be 0x15aa02dc05b000a 0x68c0afc8170156 0x1ecc3cd85ed029a) (w 0x1e003800500b6 0x369a02dc0ab0a05 0x1c111c3690be6 0x112c0e44007800a)) (q (w 0x53403181a30fae 0x1f243ea81c9871a 0xdb2126c007000a 0xe34126827d0be6) (w 0x8b2003c005000e 0xeea126c38d00c6 0x2cb2128c35107a2 0x946128825b8992))) (q (q (w 0x2b64002828d871a 0x1e09580070dba 0x28c2146c28d0db9 0x125c4c1870f013a) (w 0x612159c30901d2 0x4420c2c81d0eda 0xc7e5b0809f0586 0xf1c31d8a8f0e4d)) (q (w 0x1b1439e8aff0d86 0x30442bd82b90b1e 0x68437184f70f82 0x19c65285450ce2) (w 0x1d7c3df87b30f76 0x1cda19bc2e50f6a 0xd4441f82b304b6 0x20dc6528d8508e2)))))) (q (q (q (q (q (w 0xcdc4128771102a 0xace17283390346 0x4bc09880a907b9 0x22c21b6cb13043e) (w 0x163c1b186470d1e 0x112c33f86c3067a 0x223c1b68b3286f7 0x15ec304837b0c76)) (q (w 0x31c65288390612 0xae416782cb0c8a 0xdee19c81a30896 0x114447825b1be5) (w 0x13dc21a899d0d86 0x19c40d0847106a2 0xb9409583391b0a 0x96c652883884b7))) (q (q (w 0x112c19b837b080a 0x96e15983390346 0x20a41bdc2b90809 0xe4640e8ca50c8a) (w 0x3294322837b0ee5 0x112c1c8825b0eda 0xacc19c81a3066e 0x25fc28580d884b7)) (q (w 0xae4184857b008a 0x191427b8817133a 0x20444ad86710342 0x68c19b82b304b6) (w 0x20fa06cc2e50672 0x27405a88b90ad6 0x1f1212dc7a719ca 0x23b425285591612)))) (q (q (q (w 0xcbc3d6863301de 0x14bc09142b384ba 0x19fc25585a30736 0x13a437b41238daa) (w 0xcde11c81ed0482 0x19d421f81230951 0x17a42f2888f11f6 0x16d42d6824505ce)) (q (w 0x20dc3b88825066e 0xafc41f83090156 0xacc173c7a70576 0xc243d38771057e) (w 0x2ac41f856b107e 0x1504652825b0346 0x1efc40a88370f4e 0x1400380d909a2))) (q (q (w 0x11840f98b8284b7 0x7ce6308b6106aa 0x2ac6378a09087d 0x233419881f30346) (w 0xf0c0e5863b0c3e 0x21a45e286c30d82 0x1f042bd873d0b26 0x1ecc03387911a22)) (q (w 0x36417287b50ebe 0x7ce12d8005000e 0x156468780091975 0x74c0eb85e502fe) (w 0x3a419789a30c66 0x994219833c8013 0x16c5118679008a 0xefa02dc25d0156))))) (q (q (q (q (w 0x3941a4804506e6 0xf5403f83eb14b6 0xd7c23942b388f2 0xcf451586c50cf2) (w 0x15ec04f82b30786 0x1c84047810308fe 0x13b2159c44b021e 0xc8c17283ef1832)) (q (w 0xf3c2aa84ce8647 0x394071816b0646 0x134404782b3013a 0x1c841848237013e) (w 0x2d4c22587a9021e 0x3294184823708fe 0x17b416187a30f52 0xc7c0d182b90e02))) (q (q (w 0x96c00280d903e6 0x1ea2071c00705ca 0x16e225840500b6 0x38c02d815f0f35) (w 0x96c0f9831f0346 0x1400380d905ca 0x1d4c0a48ca481b3 0x2b6409f81210dba)) (q (w 0x1c09587530dba 0x150403040d981b2 0x3182071c7d100c3 0x22e2072c4610786) (w 0x1f540888ce5016a 0x144c34941118f26 0x19d44e28265061a 0x179c2f2835b0c4e)))) (q (q (q (w 0x362c6878a5d145a 0x57e055844b01d2 0x6bc33a84a507b9 0xd220b5c25d0952) (w 0x19741ac81af8aaa 0xc3c28985ad02d6 0xb1c15e82c50896 0x1d843e5815f0e4a)) (q (w 0x341b183d682d7 0xcf44c3842f01de 0x124c2c78a83118a 0x1aec2f386770cbe) (w 0x112c12e854d0c12 0x6f2006c57b0156 0xef423b834b008a 0xe1c1e5849d0176))) (q (q (w 0x1c94081816b068e 0x1d843e587d502be 0x15ec006846f0f26 0x4440d1844b0fae) (w 0xb94071879304ba 0x1eac3e58761000a 0x1f2400387d10faa 0x184090400d81b2)) (q (w 0x3409f8ad90dba 0x36400387d10256 0x9d40bc8064801b 0x1863228bf906d2) (w 0x20dc0028065994a 0x1c5a06cc00d000e 0x3a408a8a2d01ca 0x316a071cb610886))))))) (q (q (q (q (q (q (w 0x12a422f867f0c76 0x1004221847f0992 0x38c39b883f0612 0x2d841488a37013a) (w 0x38e3d380050f7e 0x192c35f83e114b5 0x19f40bf85b50092 0x2424a8491048a)) (q (w 0x1c3c15f81d303ae 0x1c7c149854104ae 0x3a418380591a1e 0xb9c46040098156) (w 0xefc0c780450fd2 0xd4427f83cf09e6 0x20fc18487a70156 0x164264840080b3))) (q (q (w 0x2439b8541194a 0x209423380e30346 0x1c41b87bf0ee2 0x205406c80050f4e) (w 0x26006812b150e 0xdb202cc0650f75 0x23a433f8583111e 0xc2422582651602)) (q (w 0x125c200873280cb 0x1db441c806508fe 0x1840638ca5103a 0xce40d1800700b2) (w 0x1844ad4059800a 0x34003800500b2 0x1f9c56c40598012 0x3409580591bd2)))) (q (q (q (w 0x142c0a54059800a 0x9943f288e90cfe 0x100439040d98612 0x68c06c847f092e) (w 0x1e743d1890b0f52 0x2f1206cc36f0f22 0x1a343ca847f074a 0x2d841488443146e)) (q (w 0x112c306826481c7 0x10040ec40e58156 0x11e2088c0ab108e 0xb0c08880e706d2) (w 0x38c0d180e508fe 0x16400380d90586 0x366002800d0012 0x164c04e85790b35))) (q (q (w 0x2d841488443146e 0x6c4227859481cb 0x17f41fd8199069a 0x17dc2ac864d0cb6) (w 0x2a0c637800b01de 0x3940d180ab094e 0x1794476890110ae 0xc2469786330c6e)) (q (w 0x1e6c2f68541102e 0x36440887b30ed2 0x164003846709a2 0x26002800d0012) (w 0x2b6409f806f12b5 0x240a8812b0dba 0x62a004c00700b2 0x38a005c009000e))))) (q (q (q (q (w 0xa4422080b51172 0x1f543e4800b06aa 0x1660048005001a 0xd2c1df83cf0991) (w 0x343c21780450e4a 0x19d444789010262 0x112c23f82650cfe 0x12a420086a081b3)) (q (w 0x39c54185e50cea 0x2ac1b480d908f2 0x3402c81a30896 0x1e4c3e487d50f56) (w 0x1600280090016 0x4fc56c81210db9 0x243e8800b000a 0xd02002c0070256))) (q (q (w 0x228c42a85b90472 0xbbc0c987b68013 0x2e4768625115e 0x2607982c30011) (w 0x36476862504c5 0x156c02cc20b0b3d 0x313c0d140d995be 0xa540e7808100e2)) (q (w 0x2ccc15c82390466 0x832071c309165e 0x189446c890f12de 0x39618486330c6a) (w 0xbc1b0839307fd 0x1b5c6d484ab195a 0x189433688cd0d92 0x39407187ef0c56)))) (q (q (q (w 0x2d940798dff008a 0x20fc1848005100e 0x16ec554402f8f7e 0x168c11786d5055a) (w 0x27dc6ae847f111a 0xc2459782b9165a 0x168a071c1cf071a 0x189448782ed159a)) (q (w 0x34ea088c6330c6a 0x1e9c12386250d92 0x4445978b3301c6 0x1484294852b039e) (w 0xbc57d838d06ea 0x20fc2a18309018e 0xe1441288310f7e 0x1762017c505000a))) (q (q (w 0x4863af81a31aa6 0x1364154809d1add 0x215c234859107aa 0x19d433c861f11b2) (w 0x188c25583970cfe 0x115c229859d0d3e 0x9120a5c485178a 0x164427d8605078a)) (q (w 0x1b3c46688570956 0x114c2a1814b0da6 0x12aa0a5c485178a 0x18e448788cd0d3e) (w 0x115c0a583310c6a 0x2f14189831508a6 0x643c88d1112e2 0x15ec3af87b5090a)))))) (q (q (q (q (q (w 0x3544216414b8f72 0x354c055853d0396 0x57e68887910346 0x1164470809b0e45) (w 0xe3400c879102be 0x1f042bd814b0f62 0x57e0178505000a 0x16dc004821b115d)) (q (w 0x14a40e781590c52 0x6b43db400984ba 0x16ec45188af02b2 0xc0c12e888f0c3e) (w 0x220acc27f060a 0x56433786d70702 0x18ca004c0c70a0a 0xb0c42a83310016))) (q (q (w 0x1be402b8d448017 0x169c0bf81ab0486 0x1204302859508ae 0x56400486c30906) (w 0xc0c182800b0472 0x1ea412e82c304fe 0x1dcc2a180c70032 0x20244198d1d1052)) (q (w 0xbc2828005070a 0xb3c0ba400982be 0x1e7401681ef160e 0x1ffc33080e512e2) (w 0x3cc2428dff11aa 0x1e0a005c3090af6 0x34bc37d863309b2 0x15ec40087990586)))) (q (q (q (w 0x337c00540e58612 0x14004801901ca 0x260af802f0a0a 0x369c0ec80e704fd) (w 0x16c0d183f108b2 0x27ac0d1400b8586 0x267c23f86ed0fca 0x16ec17680e708f6)) (q (w 0x2984184859f0daa 0x640e7800b0f52 0xe3429085290a56 0xbc0af800915f6) (w 0x1c22004c005070a 0x73c011888f0472 0x15ec31686610daa 0x162005c0c70612))) (q (q (w 0x227c10686250d92 0xc243b485cd04aa 0x1c3416782cb0572 0x14a2017c81505a2) (w 0x18cc0e788d90766 0x1e7a02ccb331676 0x14a41e08045045e 0x1b2406c856080b7)) (q (w 0x19ac46c85bb0d5a 0xe0402d40d98cde 0x23c07a80d90622 0x68c1ed80590166) (w 0xb44167870d005e 0x1da41c282b90596 0x122c184857b1016 0x1ffc3cd800b12ba))))) (q (q (q (q (w 0x150c3fd878f018e 0x205440b8005101e 0xbe28280090f66 0x16446cb84f90c45) (w 0x189448788570b3e 0x2cbc31986350c6e 0x2c2458489005e 0x15ec28287fb0f1e)) (q (w 0x1ecc40b8309102a 0x14004880f0a86 0x2cbc07185ec8017 0xdd429581cf0222) (w 0x2bec1c685210a52 0x150c18480c70016 0x243d9880f102e 0x34d4004c005070a))) (q (q (w 0x240fd400b800a 0x15340c2402f800a 0x18d40778367014e 0x1bec202856b12e2) (w 0x9741618d2f0ffe 0xbc2bd801916ba 0x2469e800b0612 0x140048d9f000a)) (q (w 0x1812005c7d70013 0x37940d1402f891e 0x2e044f587930696 0xf5402286ed1b02) (w 0x369c3be838d0e4a 0x1eac073840b01d2 0x16600480050abe 0x1674053802d1589)))) (q (q (q (w 0x4b409782ef1472 0x223c2dd866d0d92 0x121435886af12ce 0xd41628174805b) (w 0xbbc51c8591006b 0x17a4313892f10ae 0x73c28a405b8bce 0x167436a85bb05de)) (q (w 0xd451c408f890a 0x16ec46c8b9905de 0xc2c33f86750c3e 0x121412e89a9061e) (w 0xe6c1b08622806b 0x23c01a84ab0952 0x134c02d812f008a 0xf64016856309be))) (q (q (w 0x26a424d830b061e 0x121400c879304ba 0x15ec3d587cb0ec2 0x1f3c2a180c70a7e) (w 0x1894364859c805b 0x9745cb82ef08fe 0x73c29580190f26 0x1f1c1c685290a42)) (q (w 0x1eac1c28059005a 0x157c3ea800b0af6 0x243e480050012 0x2e0c988ae8013) (w 0x1c0c68b81150005 0xb63df875f0f6a 0xd61e689350691 0x205202cc6b704c9)))))))) (q (q (q (q (q (q (q (w 0xc2442785e70376 0x36a422183f280b7 0x201c40a81bb0cee 0x2c52047c7bf0612) (w 0x3661be80b5190a 0x38e5458daf054d 0x1854309800b0b59 0x2e07880e3014e)) (q (w 0x167a072c9ed065d 0x1eca074c4c7098a 0x110c06c40f58032 0x2a088c8cd1b52) (w 0x18741968b07062a 0x444381400b8c72 0x1e443af87b50006 0x8d43df87b301ea))) (q (q (w 0x17541cc800b119a 0x1e443af87b50f62 0x39c3df87b901ea 0x4461b48da68017) (w 0x2e69e80e70016 0x17a418a85b701c5 0x36a2071c12d108e 0x24bc33a846b15a2)) (q (w 0x45624285e70bca 0xef40a1c34f0285 0x4540978045074e 0x38c04e8621099e) (w 0x1efc3af87b5005a 0x2c3c881fd0f66 0x34f43dc80f51a22 0x1400487c10f7e)))) (q (q (q (w 0x25c42bc842a805b 0x8140ec88e101c7 0x5661c687c106ee 0x68c541886d00b1) (w 0xb43d887b302b2 0x3d43c88d110016 0x143df8d3d0f82 0x6440b400b8012)) (q (w 0xe9c3108144805b 0x34340968045013a 0x100a07acd1d0256 0x215c47c8a8b09b2) (w 0x35bc4e541598b6e 0x56404e837d059a 0xcc411c834104aa 0x17942dc88570c66))) (q (q (w 0xb0c3b988290bd2 0xc0c4198543018e 0xf2c1de4159860a 0x343407a80450712) (w 0x5644c040f58256 0xb0c68e80f50bca 0x3d669a802d0f52 0x1fd407a80d30345)) (q (w 0xb0c4048d1d102e 0x2c41f802d0f52 0x1f0a016c0050012 0x1c3c09740f581ce) (w 0x11fc0a08817008a 0x8142c2873901ce 0xe343b9882906ee 0x2c2c3e98a8282b3))))) (q (q (q (q (w 0x187c00c87a90586 0x16433f863b111e 0x34d40ac81a3102e 0x24002883f005a) (w 0x225c1a4402d8016 0xd3c31083c302b3 0x1141d389d70956 0x1e9c04e86350cee)) (q (w 0x23c02d81bb0be2 0x24005802d0612 0x15a438b405b900e 0x179c5978a150572) (w 0x3cc18481bb0c6a 0xf7c2d1408f900e 0xaec01181ef0726 0x234c50e890f057e))) (q (q (w 0x2ac2f387ed0666 0x68c04787a71136 0x80c2a180f300b6 0x1dc44188807102a) (w 0xb41848009000a 0x632011c5050016 0xdf40578a0b0516 0x11431282ed039e)) (q (w 0xae45978ca90c66 0x643fd878f0ae2 0x7bc122405b8612 0x12ac2c6805f0cc2) (w 0x18d433b8b331b52 0x1d7424285f10376 0xb2c67a87990f3a 0x17e18482cf0586)))) (q (q (q (w 0x114c32e84150955 0x13642fb84a108ae 0x179409882a90092 0x18e4466863311da) (w 0x2cbc31a890f01d2 0x276c1a4408f8612 0x23c02840f388c2 0x23b42f281310552)) (q (w 0x1460778b2f0c66 0x35bc32e84f90941 0x29c2fb837d029e 0x18e44668051013a) (w 0x1d9c400890f01d2 0x2cbc31a81bb0f32 0xc24095888b00be 0xe9c25a814480a3))) (q (q (w 0x2a7402281cf0c42 0x211c09782ed013a 0x179431281bb00a2 0x17c59786330c6a) (w 0x146095888b0612 0x18841a784cf02b1 0x27438683a700bf 0x32a43f68a77008a)) (q (w 0x1fec3c7879b0bda 0xc24011805b00a2 0x2c016888b018e 0x146004812b000a) (w 0x2d7469781bb0c69 0x7ec6a08d9f0032 0xc24004800500a2 0x1c32028c00b005a)))))) (q (q (q (q (q (w 0x16e15c82d10ad2 0x193c0e780af0ddd 0x28c312870d05da 0x1fb43198045013a) (w 0x1e3c02d8b2f1952 0x16e18480190ff6 0x1f9451e83970415 0x1e643ae8485149e)) (q (w 0xc2416782c30596 0x338c009408f8896 0xd143b387fd0f32 0xdfa009c44b011e) (w 0x4c3fd879b0bda 0x24282802300b6 0x2c016888b018e 0x1440d1812b000a))) (q (q (w 0x6466d8b5c8027 0x7ec6a08d9f090a 0x1402881a30026 0x4e005802d0612) (w 0x10ac04486bd189d 0xe3410285850102 0x16e403d878c8047 0x632028c0e7025a)) (q (w 0xac415a82690336 0x16c32786de80b7 0x14404e80a30e2e 0xe3437380230346) (w 0x2a6c0a040898222 0xddc39b8d1b0e1e 0x23e0738771104a 0x7bc2d185b5087d)))) (q (q (q (w 0x19d42938b330a56 0x73c48788fb0c66 0x17a42f282bf0576 0x2a0c42382930bce) (w 0x1e9c04781a30156 0x31c08880e70112 0x7ec40a8543071a 0xc2441287711062)) (q (w 0x23e07a88468113 0x27403f80511b4d 0x446022877c81eb 0x632028c0510262) (w 0x28c386864f05b6 0x2cbc31985e500a2 0x68c07a805b0572 0x1b9c18480190046))) (q (q (w 0x11fc0714023871a 0x8141b785850586 0x39c5864051871a 0x3bc176405b825a) (w 0x22ac30881ef0002 0x2b7c02d80a904c2 0x18ec44785bb1666 0x1d7448580590cfe)) (q (w 0xb0c16585ed0f3a 0xe342828309059e 0x231407381108003 0x233402c879b1506) (w 0x2cbc31986390bca 0x8c02881a30002 0x4c0448309042a 0x14004800b005a))))) (q (q (q (q (w 0x68c0c085a88003 0x11fc032836913ee 0x20643b5880f15d6 0x22400080c70a86) (w 0x24005802d0026 0x1f6c0474001800a 0x34bc16181a30896 0x367c00c8b5d01aa)) (q (w 0x4ac04480010976 0x2c0168309000a 0x1f5c000c0090026 0xe745d28a1c8017) (w 0x17c3824013890a 0x4c04e80a1074e 0x109c0d140138542 0x121400c87930026))) (q (q (w 0x2c3e487c70f56 0x2400080050faa 0x2e00280010abe 0xe345ab842b1119) (w 0xec4267827d0efa 0x14000800904fa 0x14000855f0016 0x31c12786168003)) (q (w 0x32e46f486dd0a86 0x7c09f80050256 0x92c0c640018002 0x21b402d4005872a) (w 0x296c6a884a88013 0x16422580088017 0x15ec4034009871a 0xde2009c5631012)))) (q (q (q (w 0x3444ad402394b2 0x344408402d994a 0x118457380f280b7 0xcfa02fc349069e) (w 0xe144334065831e 0x369c3be805706d2 0x22d467d4057871a 0x10641664089815a)) (q (w 0x34619f870a811f 0x31841c383ab0b09 0x3be22585d881c7 0x4a079c44b021d) (w 0x13f2009c25d19f6 0x2d8442440f587e2 0x1c7408941118886 0x27a4063412b8e56))) (q (q (w 0x5161e18a728283 0xb1c2ca84d91731 0x187c38c8833107e 0x53e33c88570cfe) (w 0x56638c87291011 0x1642088c1111811 0x9742bd8b990366 0x5ae0cd80c682bf)) (q (w 0x31a0bac21503c9 0x14c06341798342 0x61611780c680a7 0x31a0c5c229018d) (w 0x24e406341939382 0x66e28a80c68333 0x2e520d0c2151719 0x2fd406341ad842a))))))) (q (q (q (q (q (q (w 0x6ce61780c68363 0x31a0ddc775018d 0x315c063406d80da 0x74e10a84e6837b) (w 0x29420ebc2151ac9 0x2bc06341e5842a 0x7be6b980c6815f 0x1a920f9c26d018d)) (q (w 0x8542cb41fd842a 0x83637780c68417 0x31a094c129018d 0x2dd4063421b9966) (w 0x8be46380c68453 0x31a119cdd1018d 0x291c063423598a2 0x9161c780c68487))) (q (q (w 0x31a125ce01018d 0xa0c063424f8eaa 0x49609280c684af 0x31a12dc31d018d) (w 0x1ac0634147828e 0x1d603a80c680d7 0x31a04bc097018d 0x99c06342618c8a)) (q (w 0x99e33d80c684c7 0x31a124c249018d 0x143c063426989d2 0x35e06b80c684db) (w 0x31a0e0c2150381 0x85419d427d8cae 0xa4620b80c68507 0x31a06ec0dd018d)))) (q (q (q (w 0x61c063416f82de 0x7a60f480c6830f 0x31a149c3ef018d 0x8540c0416782ce) (w 0xa861fb80c68303 0xb200ec01d018d 0x14063402d842a 0x83e10780c6800b)) (q (w 0x31a0c4c2150311 0x1bc063406180c2 0x5260a480c680df 0x68a006c00d018d) (w 0x33ec16a40c7803e 0x2a4419f42158962 0x1a9c0bf42a78076 0x73c2958682855b))) (q (q (w 0xace1c685290a42 0x37b44b886a9018d 0xad63ac83090e92 0x9741c2898f0566) (w 0x1d0c3a087590612 0x43ab829d16de 0x14402c81a2857b 0x1d5c5978639119a)) (q (w 0x1d0c3a0830916de 0x40c02b40518002 0x1d2c0288d090dba 0x362028c0010e86) (w 0x188c38d8d9701ce 0x243c2d185870736 0x115c2bc87470c4a 0x18cc31a844308a6))))) (q (q (q (q (w 0x127c1a289710ef6 0x1d245b78505165e 0xc243ab86ff0dfa 0x13202bc7430e96) (w 0x150c00e85d3034e 0x1446f680570dba 0x1d043ac87510e96 0x7614e82bd0002)) (q (w 0x2bca026c1650055 0x34028c09d01ce 0x17742d5405798aa 0x4fc0b08117024a) (w 0x40e466805881b3 0x33e202fc62100bd 0x1c940b287051172 0x121414e857b16fe))) (q (q (w 0x50428f83a2834f 0x2fc57980330336 0x76401440339402 0x134372872500e6) (w 0xaa4382809d0486 0x1eac2ca84d9067e 0x90e2a182450f8e 0x1cc0ec815b0dc9)) (q (w 0x22e402681690e4a 0x16ec48788570486 0x19dc33c85e30c3e 0x68c22582650cfe) (w 0x1f1c24281a70066 0xa742a1802b048a 0x1f243e7801d0a0a 0x1812019c7ab0fae)))) (q (q (q (w 0x15f42568595078a 0x85c6648d190df2 0xc0c33a86b9009a 0x9fc00681d9060a) (w 0xa7405f8af301ce 0x9743b98a010586 0x14413f400d8f82 0xb0c39c8943091a)) (q (w 0x370c219826480a3 0x13438c814f014a 0x340d181c700a2 0x20cc3e08a010586) (w 0x25742218266801b 0x3ec08485891286 0x280405f8af301ce 0x18e4081895c80e7))) (q (q (w 0x1ce44a1869d19b6 0x3fc3be41038586 0x1384066414f9402 0x13438c814f1012) (w 0x1cc0d181c70206 0xb0c3e08833001a 0x1df2006c01d0066 0x14140a587b10212)) (q (w 0x3ec010414b9402 0x2fc2218af309b6 0x135c066415b8b12 0x53c38187b10aa6) (w 0x1ebc26d8723009a 0x1ee40a5815b0346 0x3400e80330586 0xacc65688008297)))))) (q (q (q (q (q (w 0xe1412e857b02be 0x13426c80d082bf 0x1641a2895d1002 0x68c2258cdb0bb6) (w 0x215c466815f02b6 0x18e44768967121e 0xc2431986350c6e 0x74006814b1a5e)) (q (w 0x2bda006c0330586 0x161439880e708fe 0x3461c68377040a 0x36a442480b900bd) (w 0x68c0c080d11002 0x1641a288008173 0x150c0af80b90896 0x259c4878857119a))) (q (q (w 0x18dc31c88ed0c4a 0x34bc18486330c6a 0x740068caf1932 0x1cba006c0330586) (w 0x23bc31984071202 0x2e61618b0b19b6 0x2bcc068c1cf13f1 0x66a0a5c0bf0336)) (q (w 0x2e9a068c77d01a2 0x257437a802b0052 0x1ecc282804d0e5a 0x1364250415f8ff6) (w 0x57c38688e5067e 0x23ac0a581a301a2 0x18d447686250a86 0x205c69783090c66)))) (q (q (q (w 0xb0c00687b3101e 0x3600e829d0066 0x150c019c13f0055 0x52e006801d0f9e) (w 0x2342a182870e29 0x52c06c8161022e 0x55a08bc01d001a 0x4fc092814b8bba)) (q (w 0x54c07d821a82af 0x1f2409f815702ba 0x3408b880f0a86 0x39c3f7400d803a) (w 0x18cc3128af302b6 0x1f5441f8309065a 0x16240d14117817e 0x23340fb84aa82af))) (q (q (w 0x1fbc3d6862b0bc2 0x13407387371a36 0x1dc4221815715e6 0x2fc41f8309104a) (w 0x3640d181171342 0xa7400e87bf102a 0x99a0adc00d0faa 0x2bcc02680e71a36)) (q (w 0x45c4d0815b1402 0x1efc18481a3017e 0x1f5440a80d9107e 0x45e14e801d001a) (w 0x13431180ed0f79 0xd842228b590736 0x80c24f8da90b46 0x233450080d1100e))))) (q (q (q (q (w 0x18d431c8625121e 0x2054282832d0c66 0x14820adc83f0612 0x28041d8838d0a92) (w 0xec40a280d082bb 0x2ccc6ce86be81a3 0xa42558635078a 0x34440380ed0116)) (q (w 0x346c01581690dee 0xa74500804d0e6e 0x20943b888150a0a 0x3b2014c83f0612) (w 0x13468d826701a2 0xafc15d80291402 0x36408b815b1342 0xc2440a801d053a))) (q (q (w 0x343ea883f0f7e 0x3600688310a86 0x7626384c10ac5 0x274312865315e5) (w 0xc24597856b0c66 0x1b8c07d81668053 0x1ecc3d586c702c6 0x346078860a8117)) (q (w 0x2a0206cc05f0e31 0x11a402281178696 0x240446c81310862 0x51633f8675111e) (w 0x148c1c0852b0b79 0x57e0e7815b8a52 0x199416080a50d95 0x218a0b1c1590e32)))) (q (q (q (w 0x1343828d95089a 0x9143a141678e4a 0x1d5c4c782b48303 0x7de2028758834f) (w 0xa743ab89b70122 0x3400387430e82 0x110c07a828e840b 0x26dc3ac81a7080a)) (q (w 0x1d2c3a1829d0eae 0x7de22581f681eb 0x26dc0fb80f50345 0x1d2c3a1829d0eae) (w 0x164c04b86c281eb 0xfc3ac898f0612 0x3d406386dd0896 0xa743ab89b70e96))) (q (q (w 0x5ec63d40978e86 0x15642fe8601096e 0x1c04b874081eb 0x3ec4b64097801a) (w 0x121457587b083ef 0x7dc1b5821788fe 0x85c57f41f78f66 0x1efc3d981f70346)) (q (w 0x1c8a0fbc29d1a22 0x15ec0fb81d90ec6 0x1efc3d58d110f82 0x36520fbc29d0f66) (w 0x1b0c30f8c550bf6 0x68c2bd844b0b26 0x86e14e826d0fae 0xa7410d85fb1171))))))))) (q (q (q (q (q (q (q (q (w 0x3cc0d1421b8faa 0x86c392826d0fae 0x7dc00687d50f92 0x53c0b140f3812e) (w 0x97422584050bf6 0x714202414f8586 0x68c0a788171a5e 0x53e161825d04fa)) (q (w 0x1e940b9800f01e9 0x23b43128b9918aa 0x53c0ec8b0b0c66 0x3426885050586) (w 0x3cc04b81f704ba 0x3d6014883e801f 0x3d607a85fb1341 0x22a42558875048d))) (q (q (w 0x6ec06085b2829f 0xf141e385f90282 0x49437b814f0786 0x20fc68d80291342) (w 0x209440a80f50e6e 0x14140fb80f3001e 0x2c404b800d09a2 0x63c4e8400f812e)) (q (w 0x22bc21482150bb6 0x23b4480896710ae 0x12fa04bc6330c6e 0x2c4c31e84b3043a) (w 0x25c58583310606 0x974268850507b6 0x4d445940978586 0xc2431d861f0b76)))) (q (q (q (w 0x187c4b381908183 0xc2c187867f0cea 0x1f1c2bd8d671b52 0x1344282814d0fae) (w 0x3ce12e87cb0ec2 0x3d61c680ff03bd 0x1f3408787c70e4a 0x24407981a30fae)) (q (w 0x1eac00785050f92 0x3400387430faa 0x15ec10b8bc481e7 0x34443d980670f82) (w 0x8143a541358f7e 0x290a0a0c00d000e 0x18cc4b38567017e 0xf4c6d9414f935e))) (q (q (w 0x12c4202814f0df2 0x2d841aa831f0886 0x53e161825d053a 0x40c04b80f51011) (w 0x205c3b98829038e 0x1ac44cb40978346 0x10142b580c10846 0xb0c0a781a3012e)) (q (w 0x3c0a0825d001a 0x36a410c83e8812f 0x5342218807149e 0x1bb207ac30916c2) (w 0x2a840ba40ff81fe 0x267c2728507075e 0x3fc59689cd06e2 0x119c1c681e500c6))))) (q (q (q (q (w 0x18943d2808881ff 0x15ac06086330d62 0x226184825d165e 0x16d4589853110e5) (w 0x1a14343863d0b4e 0x40e34c84aa8183 0x18ec46686c91666 0x4c35886af12ce)) (q (w 0xafc15d80c10966 0x44c22284490112 0x68c07f88070406 0x209440a883f01ea) (w 0x9740a080970ee2 0x1344282829d026a 0x3e00780f3001a 0xaaa009c0b10189))) (q (q (w 0x1d0a044c0ad032a 0x9340d340978162 0x25c16180b115b2 0x34003800f0026) (w 0x4c05887568027 0x3e007800d000e 0x4e2c989470d71 0x274217834b0341)) (q (w 0x3062f98290812f 0x15e42b68085053d 0x262079c2d515fe 0x954340872502ca) (w 0xd440d0409987da 0x25c04c80f58692 0x240407982b91172 0x36a433f86750b76)))) (q (q (q (w 0x1f1c22589d5090a 0xb543d587c90fae 0x3040f880230346 0x8e11180071826) (w 0x1f043d8848501e5 0x88c0f881a30f66 0x15e4194856c812f 0x112c16185930133)) (q (w 0x3c00681f10346 0xcc410e82a481e7 0x3cc361863b0c3e 0x30416a83ed04aa) (w 0x3400780071826 0x275407a40f38586 0x30416a80f301eb 0x3c0038c13053a))) (q (q (w 0x88415240f3801a 0x954476862505d2 0xc2469783ed0c66 0x25c079881701ea) (w 0x30416a80230586 0x3400780071826 0x2644b84023853a 0x40c19740978612)) (q (w 0x26631986750d92 0xba417581d10559 0x22647686250112 0x19d404c84491b51) (w 0x25c15f82bb0112 0x3d41fc83ed04aa 0x209440a883f0612 0x80c3df87d50ee2)))))) (q (q (q (q (q (w 0xb541118023100e 0x304c06081f10346 0xa74006800f000e 0x63c27b85a08047) (w 0x25e47b82a88113 0x3d41f6807d0455 0x1c60980c105aa 0xa74006800f0046)) (q (w 0x360848af2800f 0x263a007c08b0189 0x52c57440238002 0x14e029808b827e) (w 0x4ec04e89d309a9 0x30609f800700a6 0x2de2062ca0109a9 0x45c42940f39402))) (q (q (w 0x1ec45ef83db024e 0xa5c39181a301e6 0x280400787b3009a 0x63c5b98be281eb) (w 0x3fe00384d503d6 0x15a081c3050985 0x2804161825d11da 0xc1c698893680af)) (q (w 0x1cdc333880701da 0x37e208bc04d01e6 0x1ecc38180a5012e 0x9c1618028812f) (w 0x157c69a800103f6 0xa60038d3d18b2 0x2346ba81250e21 0x367c2af853f02c2)))) (q (q (q (w 0x1c014805b005a 0x268409286a28053 0x2e202dc0c10586 0x112c24984d709f2) (w 0x3540d18cdb0bb6 0x367c01484bb08ce 0x243c074863710ae 0xac09f8d2f0c6a)) (q (w 0x7ec62c8001004e 0x34d42af8d3d0612 0x110c0ab40c1800e 0x350467e8da904ca) (w 0x367c014882d0182 0x4fc6978639119a 0x316400080270056 0x7ec69e855f1a6a))) (q (q (w 0xd2c0dd40c1800e 0x124c1b180b9024f 0x336c2ed844b0786 0x119c06a81a30b8a) (w 0x215c6cf80290976 0x3a431c88cd0c6e 0x4fc6978635121e 0x316400080270056)) (q (w 0x157c69e830903f6 0x30429f80071a6a 0x4440b28d3e8053 0xa46a08da90236) (w 0x243c46680c10a7e 0x18d431c862511b2 0x4fc6cf8d2f0c66 0x40fd80270056))))) (q (q (q (q (w 0x34f462c855f1a6a 0x28d421b4027800e 0x68c24281668053 0x604136810f0f8e) (w 0x1d0c3e485410122 0x1eac3e887d70faa 0x40138007053a 0xf0c093803a8173)) (q (w 0x21a40d187030396 0x9f407a857b178a 0x1ecc3a0854100ce 0x1eec3e087bf1a22) (w 0x1c0008027053a 0x294219403b8172 0x19d419e82650e32 0xb0c02b81a3009a))) (q (q (w 0x1d6413e80511402 0x13ba028c817107e 0xba40c781d50a9e 0x189442b8b99138a) (w 0x2cbc319863711da 0x1c1728001004e 0x2dba02bc30904ba 0x9c14e805704fa)) (q (w 0x113c2ff40578002 0x10144cb8643073e 0x5cc0ea857b0c5a 0x271417487a5003a) (w 0x18944b3890f1732 0x18cc31a80ad11da 0x40038b2f0ad6 0x268200ec30904ba)))) (q (q (q (w 0x745b782c3022e 0xa7402880570346 0x97405c8001004e 0x244202401d8076) (w 0x256441c88371326 0x2e401d801d0a82 0x1c1200ec027000e 0x1d0c00b808d024a)) (q (w 0x4fc015819c802f 0x2b6201dc007005a 0x14609f86dd00de 0x39c42c4057805a) (w 0x16c02981390c32 0x5c01d830900ae 0x7409f802d001e 0x3e0008007053a))) (q (q (w 0x134382806509a9 0x2364487811b0e4a 0x19d433b861f0b76 0x1f1c0d18da90cfe) (w 0x2440c08a0104da 0x1f5c3ea87430f92 0x9c00387ab0fa2 0x9f401340178002)) (q (w 0x18cc58384c2803b 0x266447988ed06be 0x63c0f6833f012e 0x68c05284d501fe) (w 0x1c8c0268703003a 0x1d040338a0109b6 0x1f043df8d110f66 0x1344003829d0ebe))))))) (q (q (q (q (q (q (w 0x7600b8001004e 0x257201dc073102d 0x17ec0ec8cdb01e6 0xd94081405b902e) (w 0x33c19e8b0b0592 0x23b42eb88cd0c66 0xcfc4cc88f30c3a 0x312032c0a50586)) (q (w 0x16c38c8065031e 0x1d64048803b0346 0x1c3b98817107e 0x3c000802709a2) (w 0x100201dc01d002e 0x1c6c254805b88fe 0xd1426d88cd0e92 0x1d2c59780910c72))) (q (q (w 0x9c14e8b6f0eae 0x7401d800f0002 0x142c5d54065802e 0x25c42d183c50bbe) (w 0x20dc37b8d1b0956 0xc2422584450892 0x18d448786330c4a 0x19e5978639119a)) (q (w 0x19e03384db0041 0x1be29683c5164d 0x18ec2da82411665 0x1ce18481230d7e) (w 0x1cc1338b7901d9 0x20943b88d1b00de 0xafc4c98b491422 0x49403382c30576)))) (q (q (q (w 0x2804184829d009a 0x274006870a80cf 0x6ec1a5842f1bf2 0x240446684ad0786) (w 0x2cbc1a286330c72 0x68c03388b91812 0x5c00e803b04fa 0xa740038027001e)) (q (w 0x2de43fd406780ca 0x2804026872d0236 0xa9c2ca404d9022 0x215c0268c090e1a) (w 0x189448088d9121e 0x18cc31a863711da 0x19c2f68815165e 0xec032827d0346))) (q (q (w 0x1c0138017003a 0x16c3994017853a 0xd1426d84a91006 0x264c31c8091119a) (w 0x1eec41c878b106e 0x5c2a089590fa2 0x9c0078007053a 0x15c029889c801f)) (q (w 0xa74007813f005a 0x643a54007800e 0x4003873f0eae 0xae41258b84801f) (w 0x7605e811e802f 0x4ea006c0bd0019 0xee0298027817a 0x174c00282d90495))))) (q (q (q (q (w 0x4fc01d86dd1bd2 0x140a486dc800b 0x9a002c007083a 0x30541ab40279402) (w 0x280400e403b92ca 0x1c000873e803b 0x1b2026c0070196 0x5c4021803f07a6)) (q (w 0x3ec15b85ef13de 0x9c0d980810a76 0xe9c1a7834915e6 0x1f02013ca01017a) (w 0x1efc3d987b10242 0x1fec3ee872c8087 0x1c2029c815102e 0x20fc40383db02be))) (q (q (w 0x7644ae80530032 0x2f457980e701f6 0x3c0ae80430346 0x16e0268505070a) (w 0xd1c56e84650875 0x9c0d9834f0106 0x2bcc500805b074e 0x9e026800f017a)) (q (w 0x257422182671b3d 0x20c07d843b03b2 0x22b42af80e71a7a 0x9c006803b0186) (w 0x9e0078a01009a 0x83202dc5c90075 0x20c324828b02d6 0x280405e8af30366)))) (q (q (q (w 0x194006805a80cb 0x134013800f1402 0x344fb820e801b 0x37b44b84027809a) (w 0x9c00b87590612 0x401c87410046 0x13400e804d001a 0xae420f4017801a)) (q (w 0x1d6401182610612 0xb946cd84f70072 0x1d5c006804d002e 0x135450080010e82) (w 0x1340068179002e 0x760328c12802f 0x2cc6ab8da90e95 0x1d643a4827503fe))) (q (q (w 0x1d645978639119a 0x98415c80390e82 0x7403085c70346 0x3402680170002) (w 0x5e4000801d018a 0x36026800d002e 0x3e0068033001d 0x4fc007802b0009)) (q (w 0xb5c65c4005801a 0x140038a7c801b 0x20c400c880e801f 0x3c0028543002f) (w 0x7605e822a801f 0x5343ac8c050afd 0x1adc3a440279826 0x1d6418485d90c12)))))) (q (q (q (q (q (w 0x1d2c04880270346 0x1cec3a185051826 0x400787570e82 0x9e00080051802) (w 0x8c1848947153d 0x2443a48759180a 0x1b743a583d3049a 0x1d0c3a0875715b2)) (q (w 0x3c6098027018e 0x40028c010002 0x28dc15c86728003 0x12140d18bc50186) (w 0x7242bd87c70bb2 0x428287610fae 0x35a2011c00f0122 0x4241b88da709d6))) (q (q (w 0x7941c680bd00c6 0x9e000800f000a 0x27bc16f80410129 0x2d9c06d823102e2) (w 0x20c267819f026e 0x10340348d690ce6 0xd545b080c3146e 0xae0138001001e)) (q (w 0x18cc32089010021 0x160419883c70e0e 0x334c38c823f05a2 0x257407d89fd0b82) (w 0x202408983db0902 0x134400287731052 0x68c01380010a0a 0x8c00780910056)))) (q (q (q (w 0x5942df4011809a 0x1f343fc82b90e56 0x44184810f080a 0x401580430346) (w 0x3c04880270a0a 0x3072008c04d0046 0x1094386402382ca 0x205c184857b0046)) (q (w 0x68c00887c900a6 0x1414000802b0086 0x2992008c04d004e 0x2dc011848701da) (w 0xf6c18481130222 0x1dc440a883f16ca 0x10c00888070faa 0x1344013802b0346))) (q (q (w 0x3c02680010a0a 0x440fc800e8023 0x15040024011809a 0x8e00880070f46) (w 0x44013ccc30009 0x1ccc4b587128057 0x2f4202810f05a2 0xac2a087bb1072)) (q (w 0x3c00880050122 0x145fb80230002 0x15fc41c402b8022 0x9c04887bb19fa) (w 0x150400780110056 0x440028bf7000a 0x9e008800512b2 0x41b485250b31))))) (q (q (q (q (w 0x1372011c0270046 0x19fc11d823d0432 0x12a41848a4f068a 0x1eec4018cfd1072) (w 0x2446618007103a 0x440028541000a 0x2fdc0118027001e 0x16008800512b2)) (q (w 0x4002801d0839 0x15bc3eb4001800e 0x2002c7d50f92 0xe341fa400785c2) (w 0x1e241c2800f8002 0x2008c001071a 0x784000401d84d6 0x9e6f180008047))) (q (q (w 0x2015c2770001 0x4140004033821a 0x10e08580008083 0x2026c2f50001) (w 0x41c000405381fa 0x186080800080b7 0x2032c2f90001 0xbec000406785fa)) (q (w 0x1b617f800080d3 0x2037c00703b5 0xbc4000407183ba 0x206190800080e7) (w 0x2046c2f30001 0x255400040919246 0x25e4df8000812b 0x2052c1bf0001)))) (q (q (q (w 0x1c5ec40ad90f2 0x2e62088000816f 0x2060ccb70001 0x2e4400040c3966e) (w 0x33e4be8000818b 0x206acc370001 0x6f400040db978e 0x3b60e9800081d3)) (q (w 0x2079cc0f0001 0xf400040f58a3a 0x3ee0eb8000807b 0x207ecd590001) (w 0x35b400040ff83de 0x40e2bb80008203 0x2082c1f30001 0x82c000410783fa))) (q (q (w 0x42e11480008213 0x2086c2090001 0x1dbc000410f85ee 0x46e3288000822f) (w 0x208fc5750001 0x9c40004121834a 0x49e3a78000824b 0x209ac2730001)) (q (w 0x17ac000413b976a 0x52631780008283 0x20a5c6030001 0x246c000414f84b6) (w 0x576003825e82af 0x20a3c1470001 0x2d54000415f8422 0x1ae035800082c3)))))))) (q (q (q (q (q (w 0x203ac0750001 0x102400041638492 0x21e043800082cf 0x206bc0d70001) (w 0x374000416b8e6a 0x5ce0c3800081bb 0x20bac9bb0001 0x78c000418183d2)) (q (w 0x646003827a830f 0x20d2c2e30001 0x103c00041a78972 0xe00380028367) (w 0x632000c2890001 0x58406080079912 0x11fc08f85328183 0x15ec39e89710896))) (q (q (w 0x157c0fd8d350586 0x1a4180802716ba 0x2fa20ddc0271b3e 0x157c2bd84970586) (w 0x2d740fd8d351a7e 0x6ec0208d9f037b 0xda40fa41bb804e 0x6ee01384bb0376)) (q (w 0x7ec69a82c30a69 0x21404b847f16ba 0x79c2af8d9f0346 0x21406d80971426) (w 0x6ec039804d00fa 0x1ce0dd802b004e 0x284c09483b50525 0x93c0c6800708fa)))) (q (q (q (w 0x58c0b0806d010a 0x1c02081bc800f 0x1e0088d9f00e6 0x1c015803300d9) (w 0xfc134404180e6 0x104008800c80e7 0x7ec00c8d9e801b 0x3600680dd0023)) (q (w 0x602020cc8500d1 0x61a04bc1151536 0x4b409880e7008a 0x1644249802e81bb) (w 0xc4c48788570b3a 0x190c31a8637062a 0x1f1c2bd82c30236 0x1e643b388011012))) (q (q (w 0x10f41dc8186805f 0x11a423683d501ce 0x21421c41158702 0x1840c3810d0772) (w 0x1c64230811512ba 0x236406e809d0142 0x431981a30bca 0x12d43eb82c30236)) (q (w 0x27408a4129804e 0x68c44788d901ba 0x110c22586d50d92 0x15ec24283350b3a) (w 0x45409487a8822b 0x148c294852b005e 0xbe0138075070a 0x37404e805f1539))))) (q (q (q (w 0x431981a30bca 0x1e643e382c30236 0x36208ac027096a 0x179406e809d0142) (w 0x1f5c161811b0c66 0x25e03d809681b3 0x294073807501b2 0x34c3eb40d9804e)) (q (w 0x69c2f286751b52 0x12d406c81a30896 0xbc08a80a501ce 0x34e006802700ea) (w 0x9c05280e7012d 0x4bc022819a812f 0x68c132867f111e 0x34c3d48485012e))) (w 0xbc05280e7022a 0xbe0138075001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,581858114999034308788169736223),(1,20106601917395090494755535584776912921),(2,1585314901885452317),(3,8486488662288063905824),(4,581898011617301592982373523478),(5,58490798723040213455458141154419326990),(6,126458535329838),(7,15772377202),(8,15705358519),(9,4219040814112146444549952522346552),(10,130868802688602808906743815),(11,15436537958),(12,126456119107681),(14,1482931),(15,1761313),(16,1277980),(17,15772000427),(18,13557268573),(19,15771983918),(20,2535561198696006806133832484716578),(21,1466482),(22,15703859233),(23,581901338414083035280936534047),(25,1794203),(26,968390481808597134),(27,247603725368623709387250311174),(28,127005874454574),(29,1053968771273375886),(30,129204227383441),(31,11879456814),(32,118761685745818),(33,14698143899),(38,12013887643),(40,1053942378966401057),(41,10671595675),(43,128655075557409),(44,106394143082156856221294624),(45,1302683),(47,968386080339574898),(48,1286299),(49,15503802569),(50,12617924778),(51,12617859226),(52,12617924762),(53,9597550638),(54,11946770586),(55,1342130966025822218),(56,11611234350),(57,1053942379906736174),(58,11409489966),(59,16443449533),(64,12684992669),(67,118208171556978),(68,1058472913676345383),(69,10671489057),(70,12684976283),(71,995412629731557490),(72,10738720921),(73,129757942775889),(74,12349530265),(76,308306420481840937629328893057121098478408033208909856),(77,309521584070553915114050027549),(79,14564114486),(82,11409768562),(86,1540266),(87,100616723832878),(88,1302561),(91,10671579232),(92,16376103026),(93,14228734150),(96,93468824289326),(97,12282282134),(98,14429716639),(99,704545),(100,86745666869564125003120662),(101,12215115830),(102,164715609056293214608402239853931062886425),(103,12416622746),(104,2150183033501095955063391725543451),(106,1540247),(107,14429708334),(109,14698496188),(110,10552595981365210767382),(112,4746383463504526401794694638403639),(113,1040451924875911282),(114,8194885791725961331990504667365408),(116,1022418831782789166),(118,134156122996783),(119,2535600816706494325583344669311008),(121,1482909),(122,14765744242),(123,127007821758663),(124,8670789456647290773568),(125,126458267099183),(126,14429913271),(127,129204898447406),(128,12617965722),(129,12617752690),(130,846769099258085422),(131,128654807089199),(132,128653196148783),(133,129205233991726),(134,129204562903086),(135,100616925167773),(136,10201383001),(137,19109802627395240610011181250072821792),(139,129758144512046),(140,436943330464079867606855939024829863378959),(141,11806974588824431476768),(143,14765744343),(144,1499250),(145,39461938150166757315176349699717342854711643226144),(146,1499315),(147,101716369662106),(149,296752146233715724539042364193283535798300),(154,103364764582030),(157,15772434605),(160,15168364658),(161,1058464124160794823),(162,874013476387028890214644047894),(163,15771566126),(164,1049439330035351702),(165,1022417732069671027),(166,129208120205527),(167,129202951962670),(169,10470228001),(170,65893172486485231494725663),(171,14698340522),(172,846816878936737813310948958263),(173,581900129045392941349270601788),(174,1992482575181083131910),(175,1851506),(176,12148097178),(177,126456052424750),(179,12617728114),(181,8523359626942741372974),(183,127004935569454),(185,8375578500523533156398),(186,14698602698),(187,203417369329699),(188,127005875298350),(190,164379270135814),(191,14905419600110310195234),(194,94019452526638),(195,129202952192046),(196,1053951167610216463),(197,97318256042030),(198,12081004712),(200,8782565635006296249892509514383366),(201,103915459821614),(203,11409694766),(204,127006881947694),(206,10604216353),(208,1040455772025569327),(209,1753174),(210,7651196989),(212,27808651527870649867649038),(214,1040455773166420015),(215,120410215088285),(216,129207784284206),(217,15772000413),(224,86869069389854),(227,14362312793),(230,1040432130579177617),(250,124258908258418),(253,15705358456),(255,1040432131183132718),(256,128452353101016640017219596),(257,14630715485),(259,7933059316282608001174),(265,126454440779806),(278,129207314743453),(279,87971601793070),(281,127005002899502),(282,1040432681274720302),(283,3691698164114307475834812584394784),(296,1040451924003102865),(299,127008760995886),(305,129204227457070),(306,12987052816778924843040),(311,12148170866),(321,8671010164367126577199),(322,114859759342597481028821024),(326,8671010166564539572257),(329,8634121175972520992814),(330,1035947773344825441),(331,127008022667406),(336,435600478936107654096075691201383096385566),(358,134154512908402),(361,2028399433919380983149711151349784),(362,129208120270962),(366,103916265455784),(370,15705333875),(403,8670947113973417213976),(405,12987489691780497276944),(412,127008291610807),(415,11437526309087280939033),(425,127008761372873),(436,14698569842),(442,129207314882764),(446,14430134386),(449,12765628834200420605963),(450,15436898419),(453,127008022577175),(472,129207314808974),(484,240186967199498103152342990870),(495,32947139636544433371283490),(497,1042411407431183614644270325782),(502,124259109585010),(510,129207314866330),(525,547234787217611054777789235344),(526,12214255649),(528,1035913683047817277),(554,119852807495711),(560,119311441690777),(561,37783396492984790827851801),(570,127008022716530),(595,299607786041985620508739362830),(599,1666451723256750181),(601,194620672491619),(602,15772262570),(605,15705358563),(613,126453501255713),(615,1736913),(621,4612122915974116999197),(625,97318255845422),(632,16375799922),(641,1042382087327481035551121268758),(646,121510599155912),(649,123617129618052973334986786),(651,1032495794575179479632694444058),(665,128658297241686),(668,26297162157928485549760538),(669,14430150809),(681,309521583664748077784295014425),(684,222653386407942),(686,126454440779809),(687,15705358400),(695,106390084357094681826557981),(697,12655011423452152913952),(726,14315123789751604543522),(737,3318025),(743,37783396411919996394340381),(744,3579078226246335963158),(754,3383583),(758,12214599737),(762,14942272545964605792262),(765,10671595673),(770,299613227610234533879222730786),(771,3383599),(772,309521584070576447957808676896),(778,14351814606019314769930),(781,160949132097927575430135726094),(783,3547447),(797,3547457),(799,1053908841110855786),(801,37783211994006760236449824),(812,995410979054829682),(817,1823983689890258959),(820,27808651527870649867649046),(836,126454038126616),(837,119852807954519),(838,15503909019),(842,981870486714253360),(843,55616786528941771532173456),(848,85768417288256),(853,3416435),(870,29319808829440772280672285),(877,11879686190),(878,10604380193),(926,309521584070535900715876286496),(946,309521584070576447957741568032),(955,299610809168213914324107051039),(956,1040451924674093198),(957,55011954377971918168129566),(958,129207314366606),(959,963870386419859479),(963,27808651550416138681237526),(1010,309521583812322030925807845408),(1012,26296202859673312393682958),(1020,4421941665151181959016831261311008),(1059,19647258430245742634549270),(1065,29319845736440270149992480),(1066,19647110820264355939172366),(1067,3449209),(1069,70426459684953573556682784),(1077,12987070831177367224400),(1086,36574286084320138245832736),(1095,3547423),(1107,1040440377856114857),(1111,11437526296992653131814),(1116,12215058489),(1122,10551929453568162258958),(1126,3514721),(1132,3383643),(1137,37783211917454912755327005),(1142,3383607),(1144,2629943),(1145,19647073926779507122053142),(1152,3383639),(1153,309521584070549423609117614102),(1157,117659958714422),(1159,3416445),(1160,2214846489),(1166,12282405017),(1175,3416411),(1179,12765664863547799822362),(1187,124829265238709666251997271),(1189,19647110820264355939139598),(1191,981870487116439579),(1196,15704260655),(1198,14631010397),(1199,129206173802669),(1200,11806208971939372072977),(1202,128657491804302),(1203,3383667),(1208,37783211921949166198521888),(1209,309520072027714081350872203293),(1223,86869271273502),(1225,128649974456375),(1227,13651153631026661179442),(1232,83567246254135),(1252,15503999177),(1258,15772434637),(1275,15772377239),(1280,10671480878),(1293,96768433053742),(1307,127008023134358),(1308,12765709902292852490266),(1316,10671562897),(1324,14564376781),(1327,127008761110697),(1328,819723859510845494),(1334,571996609764109550677863374870),(1342,126456051449903),(1345,10551929453568162258970),(1347,10604183585),(1355,128655074705455),(1358,8043600154838469697559),(1365,309521584070549411513952870417),(1372,74051171000361621958098976),(1376,118761685926043),(1377,534850550051423518200377278608),(1379,103916131229862),(1388,10604478497),(1397,15772385499),(1398,11806735945873540644896),(1401,87421510402094),(1406,113652309244507546731610189),(1407,36574286124867380379582496),(1409,20771641845889226296923010266824966161),(1410,711654507394080798),(1413,11806461178467179749408),(1416,16443408573),(1428,259998238514953939953316651042),(1430,14765744330),(1444,819740898450939932),(1445,87421711761553),(1446,127558852821207),(1454,128658296979510),(1456,15503917271),(1460,15772262598),(1463,100066161795102),(1467,127008761061542),(1474,711652308370792478),(1479,309521584070576447408052830240),(1481,127008761372838),(1506,36574286124867380446691360),(1511,32040223946949318993838107),(1523,119857237205085),(1524,37783211921949165929889821),(1534,15436021807),(1536,128653464035358),(1538,981871586695684126),(1540,14362542169),(1547,115459191160925),(1548,109412682432649),(1549,103916131229846),(1575,118209849516210),(1580,15705358383),(1588,98967590600800),(1589,1035926881885814886),(1591,11437373169657520111647),(1600,2398328957001978265617),(1610,96768164479022),(1611,96768433111086),(1628,126454441230369),(1633,15703998511),(1637,1040432130646196270),(1639,106692167985821077882535953),(1640,96720780832567248749453344),(1641,981863890114289680),(1651,11843201539279130247199),(1652,215421213946507966182341214239),(1653,240186664156269352916145717279),(1655,240186664156269352916078551055),(1662,1053962166686457949),(1666,15435563055),(1677,85769960824925),(1690,15705358460),(1695,128658296766492),(1696,128658297274458),(1715,37783211944481459865616416),(1719,945838393240854617),(1735,11879653422),(1743,15705358432),(1744,2398324453952576544793),(1747,129207314825370),(1748,12987070831177367224352),(1755,4340886303139153842114720598065181),(1778,26297162157928485549760526),(1780,10604445729),(1782,119857371389982),(1788,12618009843414642122777),(1807,1067457027952148576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2dbc3a1863b0541 0x263c295859d0daa 0x9c03a83850a46 0x68a04bc7590e7e) (w 0x9941ea84431582 0x2364466846b1b52 0x1d0c15086330c72 0x25c05280e716de)) (q (w 0x1cfc3a48c050eb2 0x340138075005e 0x122c2448604805f 0x243c42b859d0b22) (w 0x18d431b83150626 0x17b43e4811b0c86 0xe14291857b0a56 0x1fec40b8769101e))) (q (q (w 0x1c3204bc02700ea 0x37404e80a100be 0x431981a30bca 0x25c2f687c90236) (w 0x1d2c3cd8027096a 0x1b72000c00d005e 0x60138001032e 0xc0422180610081)) (q (w 0x25c45e28d3f0a66 0x157c161809b15fe 0x350469a857b090a 0x2d74006800103f6) (w 0x504299402f8002 0x1060fd84bb0896 0x18ec58583010205 0x36a426d867f1a7e)))) (q (q (q (w 0x157c02082c31a82 0x400681fb1a6a 0x367c0008b5d005e 0x58c03986dd0002) (w 0x6403a40018002 0xf6c3f5402f804e 0x205c4ae8c4f02b6 0x19418080af1c3e)) (q (w 0x407f812500c2 0x1fec1c28117004e 0x484000802f001a 0x640fd400d8002) (w 0x400680108033 0x57428885668003 0x2a4142838308d2 0x18ec46c8967121e))) (q (q (w 0x19fc33a8677028a 0x4fc117400d87b6 0x1e0008043000e 0x9c08b854b1435) (w 0x280401d4011870a 0x1c008803b81ae 0xac0fa40078002 0x53c25d8af300fe)) (q (w 0x4600080070086 0x4003805b029d 0x1e00080110076 0x367a008c02f0031) (w 0x280400880b7030e 0x1d0a000c0070002 0x143408f4007960a 0x465b0835302ea))))) (q (q (q (q (w 0x1c943e486750add 0x231425385e50fae 0x64012877a8033 0x13d4022806b0772) (w 0x1a843b24025992a 0x339a017c7d70f92 0xee0178b0b0586 0xafc44781230191)) (q (w 0x10605587e9118a 0x1b4202fcce70659 0x14bc12085a30402 0x17c15f803702fe) (w 0x10402480470ab2 0x20fc41b8d1b0dee 0x20943b888150faa 0x173c3ac40378076))) (q (q (w 0x1d2c3a18b6f0eae 0x940c78185006e 0x9e403981cf0042 0xb9412b818d01e6) (w 0x961808071004e 0x1e9c3d48db70e41 0x40c58b76806f 0x3cc01280368077)) (q (w 0x9c1728257031a 0x960d1830100e2 0x9c17280110076 0x6144b2403b8002) (w 0x10601383551726 0x8dc161894f108d 0x11e055895d005e 0x1cdc1ed80eb0a71)))) (q (q (q (w 0x25941a58047100e 0xdc012877b09c6 0x95c0c680f312ba 0x1040d1830100e2) (w 0x1a401d802705ca 0x1a2c34a40258002 0x63400e80248077 0xb94038800104ae)) (q (w 0x1cc36e401d804e 0x760138071003a 0x68c01784a70ef5 0x110456c8c17006e) (w 0x6cc13181b109d6 0x21403e8301031a 0x4340858161008a 0x41198147030e))) (q (q (w 0x11c01b4025803a 0x25cc38d402f8346 0x2dbc3a48759131e 0x7403640478e86) (w 0xdc00c877a8093 0x11e404081a308fe 0x2140c680450022 0x58406080750602)) (q (w 0x46172823300ce 0x2040238a37005d 0x2140c6806b00fa 0x19c0b080c10602) (w 0x1fa2008c0110466 0x121400640198586 0x68c485879b1b52 0x44024400d8eba)))))) (q (q (q (q (q (w 0x144012801d0002 0x1dc1664011804a 0x3d200ec37d16c2 0x10b2012c3690cb2) (w 0x1dfc08881550ae6 0xb3427883d50d2e 0xa6c14c895d02da 0x1c40c682dd02e6)) (q (w 0x1260d1830102be 0x1e643cd84850fc9 0xb341ea8de50f52 0x155c1a3852b1622) (w 0x1141a583b70526 0x5bc2808d8f0332 0x9c03984d10092 0x740d1830100e2))) (q (q (w 0x4443664049804a 0x840b684f101be 0x5cc14d82991832 0x5bc0c6896505ba) (w 0x1ac3d38807102a 0x9c03984d10092 0x740d1815f00e2 0x37b43bd4049804a)) (q (w 0x740d180250092 0x440b3802b0602 0x29401380510002 0x7601980118022) (w 0xf8c49789370d15 0x2a0c05585e70bd2 0x1e640068792804b 0x257401287a30f52)))) (q (q (q (w 0x1c3bd400d8346 0x68c030895d001a 0x4407380010082 0x1e00e802705ca) (w 0x1c006c06115b1 0x69458540078022 0x18cc33a800504ca 0x359a00eca830bca)) (q (w 0x1e4c485879b062e 0x145a012c7a90f32 0x1f5441f8807062e 0x76541801d0bce) (w 0x1d0c5b78be90eb1 0x68c2bc8025003a 0x1a3405c802112ba 0x23407381030066))) (q (q (w 0x40038011009a 0x1040818ad88083 0x1e008808d000e 0xbe180802f008d) (w 0xee01d895d126d 0x1d4019802f0159 0x4003868d00c2 0xbe008800d0022)) (q (w 0x1dec00e85790049 0x68c010895d059a 0x1a3403080830602 0x39c019802b015a) (w 0x44003802f0002 0x352003c011001a 0x13bc0c68149158e 0x9c03882e514be))))) (q (q (q (q (w 0x36000800702f2 0x252c277898f10b5 0x1b7404e82b901d2 0xfc36d81ff046a) (w 0x494022806b0472 0xe40068ccb192e 0x484000800702f2 0x64c0334007800e)) (q (w 0x1fc579400d9402 0x9bc082829b059a 0x3402d80068023 0x1c06b816b00e2) (w 0x28040b7400d8002 0x1c0008071031a 0x402d80a48003 0x42000c00d000e))) (q (q (w 0x1c00680010306 0xf8a000c00700b6 0x1f543c9844b0156 0xaec15240078346) (w 0xd9c014400d84b2 0x1a142fa88008023 0x158c1ea84b31b4e 0x18cc1518967132e)) (q (w 0x874198894b10aa 0x150c3b58505032a 0x164a00ec2c30af6 0x1ae458585910022) (w 0x25c2008c2c30c66 0x185424285ad062a 0x4c400680f1101e 0x68c1fe8801025e)))) (q (q (q (w 0x1794161801d0032 0x20cc2bd801111da 0x42a1876b1032 0x661038034801b) (w 0xcaa012c5430001 0x32e2013c3c307a6 0x741134029804a 0xb0c19886330c0e)) (q (w 0x27400c81a2803b 0x31bc378871104aa 0x12c6d088af0552 0x43a88045044a) (w 0xb0c198863311da 0xc40be806e8033 0x215400e817b014e 0x179400c800d0262))) (q (q (w 0x4198863313aa 0x1d443b58505070a 0x20cc3e788310586 0x8f410f800c8033) (w 0x1f3c3a880010032 0x29f400085431062 0xa40008c590002 0x440da8330801b)) (q (w 0x20c42bd82c30b22 0x17a42f288570c66 0x20cc40c876b025e 0x6600680e70f9e) (w 0x1084331811901c9 0xec440080610e62 0x11402586f107a6 0x1dac28282790032))))))) (q (q (q (q (q (q (w 0x43e788331032 0x4200cc00d01ce 0x179441880118af6 0x20cc40c876b025e) (w 0x760d580e70f9e 0x20041c08a39101d 0x441d883bd11b2 0x12c378883107a6)) (q (w 0x31ac0d5801d008a 0x206441987cf0032 0x41c2813b0ed6 0x42a1800d01ce) (w 0x453e80010426 0x2bb2006c00118b2 0x89410f82a911e2 0x34425540119342))) (q (q (w 0x1214222866908d2 0x4600880f88033 0x1140068001052e 0x2842e88002803b) (w 0x202440b883f0582 0x1dcc41483270fae 0x2e3c38b40038886 0x186c0508a9d0e1a)) (q (w 0x2da423080f91342 0xd545b084430006 0xe0068001029a 0x1f5c0e38503107d) (w 0x5b41ba841a8053 0xf2c267807b165a 0x8b41d8877d07a6 0x1c92017c38d00c6)))) (q (q (q (w 0x111404c4005800a 0x2c68d83170892 0x17b45a48771104a 0xa4002861b0586) (w 0x41c68063045a 0x179433a85e90156 0x186a002c1a3118a 0xd7400c87c90bda)) (q (w 0xa434583db1bca 0x12bc2f28675125e 0x2ac1f185e70d56 0x140d188c50bd2) (w 0x3428280010006 0x341c5801c8007 0xbc0084005808a 0x2e022800d0002))) (q (q (w 0x1f5c40b8777107d 0x1f2407787d48023 0x201a00cc7610f8e 0x1e1a00ec7fb0eee) (w 0xef41df83810696 0x12c0228145004e 0x80c1618ce8804f 0x6400e83db004e)) (q (w 0x2ac00580ab0022 0x89410f80050346 0xe28280010006 0x186a002c1b90b1d) (w 0x2e2a087d11326 0x25643e8899319d5 0x2c2a08225043e 0x6b4008c1a30156))))) (q (q (q (q (w 0x34001800105ca 0xf7c3488afc8007 0xa0418d81b90a26 0x18245e2859d0b1e) (w 0x19e424b890f10ae 0x112c02c871b0cee 0x1d2c4c78757045a 0xe340a680630e8e)) (q (w 0x1d643a6873b09a2 0x762828003001a 0x263c3ab8b6f1789 0x2d843a58ded0886) (w 0x9e00e8003001a 0x1cec3a580ef0ead 0x9c3a385050eb2 0x3004001801d0e92))) (q (q (w 0xb4a001c0010006 0xc6442b8aff000a 0x19e424b83170636 0x16439080370146) (w 0x2984485822d0012 0x1d741c680630f4e 0x2d840d187a90f3a 0x1e9a002c79b013e)) (q (w 0x1e6c002879901de 0x2d840d187a90eba 0x1cfc54b8505013e 0xe000800d0006) (w 0x160008125020d 0xb7a004c0fb0001 0x229c07e868d019e 0x2d845b48461024a)))) (q (q (q (w 0xc004800306aa 0x23346d489588013 0x13dc221858f0d82 0x2d345b0857b1006) (w 0x316441b88390672 0x1504001800905ca 0x49c15840098002 0x8c01989f70186)) (q (w 0x6a2006c12502ae 0x39c010832d0232 0x2b4036810f0602 0xae416d818d0046) (w 0x1dc40928095123a 0x44c1ed81110faa 0x20fc40a8203100e 0x42a085430ee2))) (q (q (w 0xc004800d0346 0x6600c87d6803b 0x2740e180930791 0x30c157851b0696) (w 0x67c2808a5f114e 0x3cc0368081031a 0x44c4ae80610202 0x20240e3881707b6)) (q (w 0x9e09281a30ee6 0x1cf43fc82b90129 0x82014c57b1ace 0xc0418b810100c2) (w 0x1c32010c44b0052 0x27405982b91206 0x6340cf80c3055e 0x18407981010102)))))) (q (q (q (q (q (w 0x1fec1ed88e30e5a 0x494013857b0042 0x3400e81a30032 0x2400085410a86) (w 0x42a180170006 0xcc00240178006 0x200c0778958803b 0x1db43f98839003a)) (q (w 0x15040048017106e 0x2f12004c0030002 0x110c6f68461170a 0xd545b0814d16d2) (w 0x1d2200bc74b0eae 0x5c3a380ef001a 0x1d5c3ac898f0e96 0xc00487430e76))) (q (q (w 0x2400082130a0a 0xe00080091802 0xa004c1af15b1 0x2724004400d851a) (w 0x944006838705ca 0x260018ad90dba 0x6c225836510d5 0x5463781b70bda)) (q (w 0x1a142e18559032a 0x19d40bb85610966 0x197c480861f0d56 0x2ac1ed84310cca) (w 0x155a00ac57b0a82 0x31a428c850104a6 0xeec01e80f30342 0x19ac234401787a6)))) (q (q (q (w 0x5c0a88485000e 0xf4c00f83bb0702 0x1e063845507b6 0x198c09980f10029) (w 0x5dc2b084b30d0a 0x199432f888f0d56 0x15ec003834b0862 0x2ac2a0802d033a)) (q (w 0x244402e8001083a 0x1b7456c8a8709a2 0x31c004845507b6 0x24740c640078006) (w 0xb46f48ad9007a 0x40038009839a 0x15740018de90dba 0x15a003c0030002))) (q (q (w 0x360018ad9001a 0x1d244c78ded0025 0x112c1e98b6f001a 0xc06386dd0eae) (w 0x400480070e96 0x84c0018de90dba 0x2b0a001c0070002 0xd0c52c8183019e)) (q (w 0x4740b884a3064a 0xfac03c813712be 0x2bac06d805507e2 0x1df46d389f7071a) (w 0x2605e8002800f 0x21405d851f00d9 0x6b41aa8a3707ce 0x594088400d8002))))) (q (q (q (q (w 0x8fc5558bc50e62 0x1bc4161857b090a 0x1f3c40788311066 0x15400688010f42) (w 0x1c05f80c5027a 0x3600085430006 0x3417281ad18b1 0x2f3c255400d8002)) (q (w 0x2364466803b08d2 0x8fc66886330c72 0x1cdc37b83db062e 0x71c0488169104a) (w 0x44422584450d16 0x2f9c0d180190892 0xc043fc88088027 0xf4c5248135128e))) (q (q (w 0x56254867500aa 0xc5c3b981131011 0x19fc31d801519a2 0x2f9c00984a90256) (w 0x1ea2009c1a30032 0x18cc2bd890102b2 0x334c11f896110fa 0xcfc36c40158406)) (q (w 0x258410e86e10dee 0x19fc31d861f15da 0x302445c80150952 0x150c0098b4b0bf6) (w 0x4e0d185410032 0x17ec4ae809b0e59 0x205c1ed84630e1a 0x4c3cd87fb102a)))) (q (q (q (w 0x42a080030032 0x3400180070346 0x38431f8afe8027 0x1e8c4c988370896) (w 0x340d1801312b2 0x203a006c0010a82 0x6340a58a5f052a 0x1c0368c1b0046)) (q (w 0xc00481250202 0x1400680010a86 0x16c0014005801a 0x1540454005800a) (w 0x12003c13f0272 0x1652001c0030162 0x187c35c82a90112 0xd2c6fc86651202))) (q (q (w 0x1622682d514da 0x261de8143077d 0x2006ccc30001 0x89447940139a0a) (w 0x3200ac61b043e 0xc09080010506 0x1f4400287c8802f 0x400b81a30a82)) (q (w 0x1e4c05087d51172 0x1d0c38280030242 0x3a002c0011a0a 0xfb407b400f8006) (w 0x484000802b0342 0x186a00bc9d50006 0x1c4c3d181890142 0xc090828306aa)))))))) (q (q (q (q (q (w 0x1e8a00cc0010a82 0x6e2a08713002a 0x6c00bc2d5002d 0x22e400080190efe) (w 0x70400180050242 0x5200cc0030002 0x150c3d087110142 0x6400288b90002)) (q (w 0x2002c0030242 0x1400ac0030382 0xc00b40059bd2 0x21f42bc80ec802f) (w 0x14c5a586f3047e 0x4444ac84db0e66 0x15043e888371072 0x426888b9002e))) (q (q (w 0x6600280030242 0x200dc0011a0a 0x16c043401d97fa 0x86002801f8006) (w 0x160c31d8b2915d9 0x33457f867f06be 0x200424285531b52 0xc000876b1066)) (q (w 0x42a1880f08a2 0x74010800f0346 0x48400c88b90036 0x6400086890006) (w 0x48400c800114fa 0x400c8c590006 0x1c02981528033 0x22002c0050032)))) (q (q (q (w 0x1bc402283d30a76 0xb0c0028c810c36 0x1e00085431062 0xdf41668d6f1571) (w 0x1214003809d0056 0x203c40088330586 0xc00085431062 0x3c000801314fa)) (q (w 0x8940c84007802e 0x36a430d867f009e 0x200441982c30896 0x2ac0128831101e) (w 0x4c53e80030002 0x400b80070346 0xc0908015001e 0x400b855c800f))) (q (q (w 0x38c2304007800e 0x26002800316c2 0xac1b4808f01e9 0x5600186f70ef2) (w 0x25641618cef0001 0x114025800d002a 0x240d180ab0016 0x454b80070002)) (q (w 0x33f44294009800e 0xf544ac85411006 0x2ec1c080b5146e 0x2d841aa844308ba) (w 0x1c00480050002 0x2a5c00380010022 0x462c80070002 0xc00081c1000e))))) (q (q (q (w 0x401680030242 0x5c0064007800e 0x2e00184748013 0x422002ca490009) (w 0x3600180010086 0x33f43798ccf04c9 0x342a08959106e 0x2400581a3000a)) (q (w 0x1c00080cb002e 0x2400b802c8013 0x1400340098002 0x2e0048012800b) (w 0x1bc4400844b1605 0x1e84418880f1066 0x7c0d1800f0a86 0x2400380010016))) (w 0x240008c59000a 0x400480050996 0x30242 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h55 h59 h61 h73 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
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
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4127,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1100,(R u34 Z2128 34),Z3524⟩,⟨(R u73 (R u65 Z449 65) 73),(R u18 Z1299 18),Z2330,Z3765⟩,⟨(R u73 Z650 73),Z1500,(R u120 Z2680 120),Z3923⟩,⟨(R u82 Z906 82),Z1852,Z2977,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4147,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u55 Z1142 55),Z2170,Z3582⟩,⟨Z518,Z1349,(R (R Z2379 u112 112) u126 126),Z3821⟩,⟨Z719,Z1534,(R (R Z2747 u119 119) u125 125),Z3944⟩,⟨Z961,(R u34 Z1923 34),(R (R Z3200 u61 61) u64 64),Z4044⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1196,(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨(R u73 Z554 73),Z1400,(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2821 55) 63),Z3965⟩,⟨(R u82 Z1000 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3352,(R Z4064 u126 126)⟩⟩,⟨⟨Z372,(R Z1259 u9 9),(R (R Z2270 u112 112) u124 124),Z3719⟩,⟨Z613,Z1447,(R u55 Z2613 55),Z3901⟩,⟨Z796,(R u34 Z1810 34),(R (R Z2933 u59 59) u61 61),(R Z3987 u96 96)⟩,⟨Z1058,(R Z2089 u9 9),Z3456,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4132 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),(R u34 Z2135 34),Z3543⟩,⟨Z459,(R u18 Z1308 18),Z2335,Z3784⟩,⟨(R u73 Z657 73),Z1504,(R u55 Z2703 55),Z3929⟩,⟨(R u82 Z912 82),(R u103 Z1881 103),Z3001,Z4029⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4151 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1156,(R (R Z2191 u47 47) u59 59),Z3593⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3833⟩,⟨Z723,Z1618,(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1937 98),Z3319,(R Z4049 u126 126)⟩⟩,⟨⟨Z305,(R u120 Z1212 120),Z2228,Z3641⟩,⟨Z575,Z1406,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z783,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 (R u120 Z2899 120) 128),Z3971⟩,⟨(R u82 Z1011 82),(R (R Z2034 u39 39) u56 56),Z3399,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z385,Z1265,(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨Z621,(R (R Z1469 u31 31) u61 61),Z2630,Z3907⟩,⟨Z808,(R u34 Z1814 34),Z2946,(R Z3999 u112 112)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2096,Z3463,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4136 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3559⟩,⟨(R u73 Z488 73),(R u82 Z1323 82),Z2342,Z3800⟩,⟨Z671,Z1510,(R u55 Z2712 55),Z3934⟩,⟨Z922,Z1905,(R (R Z3093 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4156 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3613⟩,⟨(R u73 Z539 73),(R (R Z1390 u95 95) u123 123),Z2488,Z3841⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2773,Z3955⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),Z3325,Z4055⟩⟩,⟨⟨(R Z323 u39 39),(R u120 Z1224 120),Z2233,Z3670⟩,⟨Z591,Z1413,Z2594,Z3877⟩,⟨Z787,(R u103 Z1778 103),(R u128 (R u120 Z2903 120) 128),Z3975⟩,⟨Z1025,(R u103 Z2044 103),Z3424,(R Z4074 u96 96)⟩⟩,⟨⟨Z404,(R u73 Z1273 73),Z2307,Z3745⟩,⟨Z633,Z1478,(R Z2643 u119 119),Z3912⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),(R Z4013 u124 124)⟩,⟨(R u18 Z1081 18),(R u73 Z2103 73),Z3488,Z4118⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4141,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u55 Z1133 55),(R u98 Z2160 98),Z3574⟩,⟨Z498,(R u82 Z1331 82),Z2351,Z3816⟩,⟨Z695,Z1519,Z2732,(R Z3939 u126 126)⟩,⟨Z940,(R u34 Z1916 34),Z3196,Z4040⟩⟩,⟨⟨⟨Z261,(R Z4161 u126 126),Z261,Z261⟩,Z1182,(R Z2218 u111 111),Z3618⟩,⟨Z545,Z1394,Z2525,Z3858⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2789,(R Z3960 u126 126)⟩,⟨(R u18 Z985 18),(R u103 Z1997 103),Z3337,Z4059⟩⟩,⟨⟨(R u103 Z346 103),Z1239,Z2242,Z3704⟩,⟨Z607,Z1423,(R u55 Z2601 55),Z3895⟩,⟨Z792,Z1799,Z2912,(R Z3980 u126 126)⟩,⟨Z1046,Z2070,Z3439,Z4081⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1288,(R (R Z2325 u111 111) u125 125),Z3760⟩,⟨(R Z643 u9 9),(R (R Z1495 u95 95) u125 125),Z2655,(R Z3917 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2965,(R Z4019 u96 96)⟩,⟨(R u18 Z1089 18),Z2117,Z3495,(R Z4123 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4128,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1103 82),(R u34 Z2131 34),Z3525⟩,⟨(R u73 (R u65 Z450 65) 73),(R u18 Z1302 18),Z2331,Z3769⟩,⟨(R u73 Z651 73),Z1501,(R Z2697 u124 124),Z3924⟩,⟨(R u82 Z907 82),Z1872,Z2978,Z4026⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4148,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u55 Z1145 55),Z2174,Z3585⟩,⟨Z519,Z1355,(R (R Z2381 u112 112) u126 126),Z3823⟩,⟨Z720,(R (R Z1548 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),Z3945⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1924 34),(R (R Z3201 u61 61) u64 64),Z4045⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1199,Z2223,Z3635⟩,⟨Z557,Z1401,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z780,(R u98 Z1735 98),(R u63 (R u55 Z2824 55) 63),(R Z3966 u96 96)⟩,⟨(R u82 Z1007 82),Z2011,Z3357,(R Z4065 u96 96)⟩⟩,⟨⟨Z377,(R Z1260 u9 9),(R (R Z2274 u112 112) u124 124),Z3722⟩,⟨Z614,Z1453,(R Z2618 u59 59),Z3902⟩,⟨Z797,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),Z3989⟩,⟨Z1064,Z2091,Z3458,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4133 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),(R u34 Z2137 34),Z3546⟩,⟨(R (R Z483 u2 2) u9 9),(R u82 Z1316 82),Z2337,Z3793⟩,⟨Z660,Z1507,(R u55 Z2704 55),Z3930⟩,⟨(R u82 Z914 82),Z1886,(R (R Z3017 u124 124) u126 126),Z4031⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4152 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1158,(R Z2192 u47 47),Z3595⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3835⟩,⟨Z724,(R (R Z1628 u31 31) u64 64),Z2753,Z3951⟩,⟨Z970,(R u98 Z1942 98),Z3321,(R Z4050 u96 96)⟩⟩,⟨⟨Z308,Z1214,Z2229,Z3642⟩,⟨Z581,Z1407,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z784,Z1746,(R u128 (R u120 Z2900 120) 128),(R Z3972 u112 112)⟩,⟨(R u82 Z1012 82),(R u120 (R u103 Z2040 103) 120),Z3412,(R Z4071 u96 96)⟩⟩,⟨⟨Z397,(R u73 Z1267 73),(R (R Z2299 u47 47) u61 61),Z3737⟩,⟨Z622,(R (R Z1470 u31 31) u61 61),Z2636,Z3908⟩,⟨Z814,(R u34 Z1815 34),Z2947,Z4005⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2097 73),Z3464,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4138 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1126,(R u98 Z2154 98),Z3560⟩,⟨(R u73 Z489 73),(R u82 Z1325 82),Z2343,Z3801⟩,⟨Z674,Z1513,(R u55 Z2713 55),Z3935⟩,⟨Z926,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4157 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1179 u95 95) u119 119),Z2198,Z3614⟩,⟨(R u73 Z541 73),(R Z1391 u123 123),Z2511,Z3848⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2776 u56 56),Z3956⟩,⟨(R u18 Z981 18),(R u103 Z1985 103),Z3327,(R Z4056 u112 112)⟩⟩,⟨⟨Z334,(R u120 Z1227 120),Z2235,Z3691⟩,⟨Z596,Z1415,(R u55 Z2595 55),Z3878⟩,⟨Z789,Z1780,(R u120 Z2904 120),Z3976⟩,⟨Z1032,(R u120 (R u103 Z2047 103) 120),Z3432,(R Z4076 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1274,Z2311,Z3756⟩,⟨Z634,Z1481,(R (R Z2645 u119 119) u123 123),Z3913⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u18 Z1082 18),(R u73 Z2106 73),Z3489,Z4119⟩⟩⟩,⟨⟨⟨⟨(R Z167 u2 2),Z4142,(R Z167 u2 2),(R Z167 u2 2)⟩,Z1135,(R u98 Z2161 98),Z3575⟩,⟨(R Z511 u66 66),(R u82 Z1332 82),Z2362,Z3817⟩,⟨Z709,Z1520,Z2733,Z3940⟩,⟨Z948,(R u34 Z1917 34),Z3197,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z262,(R Z4165 u124 124),Z262,Z262⟩,Z1184,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z548,Z1395,(R (R Z2537 u81 81) u97 97),Z3859⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1714 34),(R u120 Z2795 120),Z3961⟩,⟨(R u82 Z997 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3339,Z4060⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1242,Z2243,Z3706⟩,⟨Z610,Z1428,Z2604,Z3896⟩,⟨Z793,(R u34 Z1800 34),Z2921,Z3981⟩,⟨Z1048,Z2076,Z3445,Z4083⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3762⟩,⟨(R u73 Z645 73),(R (R Z1496 u95 95) u125 125),Z2656,Z3918⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),Z2966,Z4020⟩,⟨(R u18 Z1093 18),(R u34 Z2119 34),Z3496,(R Z4124 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1107 82),(R u34 Z2132 34),Z3531⟩,⟨(R u73 (R u65 Z452 65) 73),(R u18 Z1303 18),Z2332,Z3773⟩,⟨Z654,Z1502,Z2700,(R Z3925 u96 96)⟩,⟨(R u82 Z909 82),(R Z1875 u39 39),Z2989,Z4027⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4149 u124 124),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u55 Z1148 55),Z2179,Z3589⟩,⟨Z522,(R (R Z1363 u31 31) u59 59),Z2446,Z3825⟩,⟨Z721,(R (R Z1552 u96 96) u126 126),(R Z2749 u119 119),(R Z3946 u96 96)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1932 98),Z3317,Z4047⟩⟩,⟨⟨Z300,(R Z1205 u56 56),Z2224,Z3637⟩,⟨Z565,Z1403,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z781,(R u98 Z1736 98),(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3967⟩,⟨(R u82 Z1008 82),Z2026,Z3385,(R Z4068 u96 96)⟩⟩,⟨⟨Z378,Z1262,(R (R Z2275 u112 112) u124 124),Z3724⟩,⟨Z615,Z1455,Z2623,(R Z3903 u96 96)⟩,⟨Z804,(R u34 Z1812 34),(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨(R (R Z1070 u69 69) u81 81),Z2093,Z3460,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4134 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3553⟩,⟨(R (R Z484 u2 2) u9 9),(R u82 Z1319 82),Z2339,Z3794⟩,⟨(R u73 Z663 73),Z1508,Z2706,(R Z3931 u112 112)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u103 Z1892 103),Z3087,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4153,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1161,(R (R Z2193 u47 47) u59 59),Z3596⟩,⟨Z532,(R Z1388 u95 95),(R (R Z2460 u47 47) u64 64),Z3837⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2761,(R Z3952 u112 112)⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z3323,Z4051⟩⟩,⟨⟨Z314,(R u120 Z1215 120),Z2230,Z3651⟩,⟨Z588,Z1411,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z785,(R Z1769 u39 39),(R u120 Z2901 120),Z3973⟩,⟨Z1021,(R u103 Z2041 103),Z3417,(R Z4072 u96 96)⟩⟩,⟨⟨Z402,Z1268,(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1826 98),Z2958,Z4007⟩,⟨Z1076,(R u73 Z2100 73),Z3465,Z4116⟩⟩⟩,⟨⟨⟨⟨Z113,(R (R Z4139 u112 112) u124 124),Z113,Z113⟩,Z1129,(R u98 Z2157 98),Z3561⟩,⟨(R u73 Z491 73),(R u82 Z1328 82),Z2344,Z3810⟩,⟨Z690,Z1515,(R u55 Z2716 55),Z3937⟩,⟨Z934,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4159,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1180 u95 95) u119 119),Z2205,Z3615⟩,⟨(R u73 Z542 73),(R (R Z1392 u95 95) u123 123),Z2512,Z3849⟩,⟨Z752,(R u34 (R u1 Z1666 1) 34),(R u120 Z2782 120),Z3958⟩,⟨(R u18 Z983 18),(R u103 Z1988 103),Z3328,Z4057⟩⟩,⟨⟨(R u103 Z335 103),Z1235,Z2239,Z3697⟩,⟨Z598,Z1418,Z2598,Z3879⟩,⟨Z790,(R u103 Z1789 103),(R u128 (R u120 Z2905 120) 128),Z3978⟩,⟨Z1038,Z2064,Z3434,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u73 Z1277 73),(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨Z638,Z1490,(R (R Z2646 u119 119) u123 123),Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R Z2962 u123 123),Z4017⟩,⟨(R u18 Z1083 18),(R u73 Z2109 73),Z3491,Z4121⟩⟩⟩,⟨⟨⟨⟨Z184,Z4143,Z184,Z184⟩,(R u55 Z1136 55),(R u98 Z2163 98),Z3578⟩,⟨Z512,Z1341,Z2364,Z3818⟩,⟨Z713,Z1526,Z2736,Z3941⟩,⟨Z950,(R u34 Z1918 34),(R (R Z3198 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨Z287,(R Z4166 u126 126),Z287,Z287⟩,Z1187,(R Z2220 u123 123),Z3620⟩,⟨(R u73 Z550 73),Z1398,(R (R Z2538 u81 81) u97 97),Z3860⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1719 34),(R Z2804 u126 126),Z3963⟩,⟨(R u82 Z998 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3341,Z4062⟩⟩,⟨⟨Z353,Z1248,Z2253,Z3716⟩,⟨Z611,(R (R Z1442 u96 96) u124 124),(R u55 Z2606 55),Z3897⟩,⟨Z794,(R u34 Z1801 34),Z2922,Z3983⟩,⟨Z1051,(R Z2086 u9 9),Z3451,(R Z4085 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3763⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),(R Z2670 u56 56),Z3919⟩,⟨(R u18 Z891 18),(R u98 Z1841 98),Z2968,Z4023⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),Z3505,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z4131 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1108 82),(R u34 Z2134 34),Z3536⟩,⟨(R u73 Z455 73),(R u18 Z1306 18),Z2333,Z3774⟩,⟨(R u73 Z656 73),Z1503,(R u55 Z2701 55),Z3926⟩,⟨(R u82 Z910 82),(R u103 Z1880 103),Z2990,Z4028⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4150 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1150 u31 31),Z2185,Z3591⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3830⟩,⟨Z722,Z1617,(R (R Z2750 u119 119) u125 125),Z3947⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1936 98),Z3318,(R Z4048 u124 124)⟩⟩,⟨⟨Z302,Z1211,Z2226,Z3639⟩,⟨Z571,Z1404,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z782,(R u98 Z1739 98),(R u128 (R u120 Z2896 120) 128),Z3970⟩,⟨(R u82 Z1010 82),Z2029,Z3395,(R Z4069 u96 96)⟩⟩,⟨⟨Z380,(R u73 Z1264 73),Z2276,Z3733⟩,⟨Z618,Z1464,Z2624,Z3904⟩,⟨Z805,(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R Z1071 u81 81),(R u73 Z2094 73),Z3462,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4135 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3555⟩,⟨(R u73 Z486 73),(R u82 Z1322 82),Z2341,Z3799⟩,⟨(R Z668 u69 69),Z1509,Z2710,Z3933⟩,⟨Z917,(R (R Z1903 u69 69) u97 97),(R (R Z3092 u59 59) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1167,(R (R Z2195 u47 47) u59 59),Z3603⟩,⟨(R Z536 u9 9),(R (R Z1389 u95 95) u123 123),(R Z2461 u64 64),Z3840⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2762,Z3954⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),Z3324,Z4054⟩⟩,⟨⟨Z317,(R u120 Z1218 120),Z2231,Z3661⟩,⟨Z590,Z1412,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z786,(R u103 Z1777 103),(R u128 (R u120 Z2902 120) 128),Z3974⟩,⟨Z1023,(R u120 (R u103 Z2043 103) 120),Z3420,(R Z4073 u96 96)⟩⟩,⟨⟨Z403,(R u73 Z1271 73),(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3911⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u18 Z1077 18),Z2102,Z3467,Z4117⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z4140 u112 112) u126 126),Z158,Z158⟩,Z1130,(R u98 Z2158 98),Z3572⟩,⟨Z497,(R u82 Z1329 82),Z2345,Z3813⟩,⟨Z694,Z1516,(R Z2725 u61 61),(R Z3938 u124 124)⟩,⟨Z937,(R u34 Z1911 34),Z3194,Z4039⟩⟩,⟨⟨⟨Z249,(R Z4160 u124 124),Z249,Z249⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3616⟩,⟨Z544,(R (R Z1393 u95 95) u123 123),Z2513,Z3854⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u120 Z2783 120),(R Z3959 u124 124)⟩,⟨(R u18 Z984 18),(R u103 Z1991 103),Z3333,Z4058⟩⟩,⟨⟨(R u103 Z336 103),Z1236,Z2240,Z3703⟩,⟨Z604,Z1420,(R u55 Z2600 55),Z3881⟩,⟨Z791,(R (R Z1796 u67 67) u97 97),(R u120 (R Z2908 u119 119) 120),(R Z3979 u124 124)⟩,⟨Z1043,Z2067,Z3437,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u73 Z1280 73),(R Z2324 u111 111),Z3759⟩,⟨(R Z639 u9 9),(R Z1494 u95 95),Z2647,(R Z3916 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨(R u18 Z1088 18),(R Z2111 u97 97),Z3493,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4144,Z185,Z185⟩,(R u55 Z1139 55),Z2166,Z3579⟩,⟨Z517,Z1344,(R (R Z2376 u112 112) u126 126),Z3820⟩,⟨Z718,Z1532,Z2745,Z3943⟩,⟨Z952,(R u34 Z1922 34),(R (R Z3199 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨Z288,(R (R Z4167 u124 124) u126 126),Z288,Z288⟩,Z1190,(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨(R u73 Z551 73),Z1399,(R (R Z2539 u81 81) u97 97),Z3861⟩,⟨Z777,(R u34 Z1720 34),(R u63 (R u55 Z2817 55) 63),Z3964⟩,⟨(R u82 Z999 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3349,(R Z4063 u124 124)⟩⟩,⟨⟨Z363,(R Z1256 u9 9),Z2258,Z3718⟩,⟨Z612,(R (R Z1446 u96 96) u124 124),(R u55 Z2607 55),Z3900⟩,⟨Z795,(R u34 Z1802 34),Z2932,Z3985⟩,⟨Z1053,(R Z2088 u9 9),Z3452,Z4091⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u18 Z1297 18),Z2329,Z3764⟩,⟨Z648,(R (R Z1499 u95 95) u125 125),(R u120 Z2679 120),Z3922⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,Z2969,Z4024⟩,⟨(R u18 Z1095 18),(R u34 Z2125 34),Z3521,Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
