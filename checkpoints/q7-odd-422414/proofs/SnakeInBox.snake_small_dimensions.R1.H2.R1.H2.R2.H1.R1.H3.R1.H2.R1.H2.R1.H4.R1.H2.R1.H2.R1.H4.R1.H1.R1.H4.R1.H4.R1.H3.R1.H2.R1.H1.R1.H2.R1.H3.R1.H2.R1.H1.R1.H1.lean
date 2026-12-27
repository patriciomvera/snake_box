import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 90119) (lf 96768768688294) (lf 4353854988144777773126) (lf 86871619387416)) (node (lf 113811198828687) (lf 101167352135846) (lf 2007269) (lf 16107462768)) (node (lf 50031738740763) (lf 4228309039) (lf 132506722107568) (lf 13825294414)) (node (lf 100617059377319) (lf 1695823) (lf 974943) (lf 100617059377319))) (node (node (lf 13355901063) (lf 132503030849681) (lf 16711884953) (lf 86871887822876)) (node (lf 10403094675) (lf 94300641405253634983526424) (lf 66528037642343) (lf 11677810734)) (node (lf 8043618171440365453450) (lf 1745101) (lf 1099011914909499570) (lf 14630600794)) (node (lf 11879653543) (lf 62127843434573) (lf 3178789) (lf 11879653543))) (node (node (lf 11476885643) (lf 133602945163411) (lf 68725718605901) (lf 10940039198)) (node (lf 1237015) (lf 279256166205571098) (lf 59930565173323) (lf 136351656640566)) (node (lf 10671595665) (lf 14027399367) (lf 7986798679) (lf 15435907174)) (node (lf 102816082649227) (lf 14027432081) (lf 3293509) (lf 102816082649227))) (node (node (lf 43432789811215) (lf 16443187381) (lf 1810649) (lf 11678277678)) (node (lf 819742003801809042) (lf 68723839311925) (lf 7449960551) (lf 704576)) (node (lf 1466531) (lf 120410282221707) (lf 136905573990584) (lf 1466531)) (node (lf 11879686285) (lf 133055135768722) (lf 10939924496) (lf 11879686285)))) (node (node (node (lf 1138823) (lf 1450033) (lf 4353854988144777674774) (lf 102264782405656)) (node (lf 216182128902242312) (lf 100617260679318) (lf 4353927054535982366758) (lf 16644333688)) (node (lf 120407060603027) (lf 4722659250934311747632) (lf 64329148424243) (lf 13825441870)) (node (lf 100617059360903) (lf 4058707078566841466894) (lf 778303) (lf 100617059360903))) (node (node (lf 40134926082057) (lf 1080961228892078224) (lf 51133398278219) (lf 102265050841116)) (node (lf 14161207443) (lf 136901614297257) (lf 132506789404841) (lf 11677958190)) (node (lf 414364153013288980) (lf 1630279) (lf 136905641320661) (lf 14630748250)) (node (lf 11879653513) (lf 62127843434513) (lf 3309861) (lf 11879653513))) (node (node (lf 42333143965709) (lf 8929061900174174208146) (lf 14832853149) (lf 10603724830)) (node (lf 47832447000599) (lf 12685107371) (lf 495455339820105770) (lf 12482953274)) (node (lf 1302673) (lf 15638077641) (lf 66528440393785) (lf 15436054630)) (node (lf 1417261) (lf 132505178546321) (lf 3260771) (lf 1417261))) (node (node (lf 113809185431691) (lf 1499191) (lf 1859683) (lf 12483584058)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 7449927727) (lf 15435874368)) (node (lf 1417379) (lf 6241755149) (lf 1990843) (lf 1417379)) (node (lf 1433647) (lf 14564368595) (lf 9664200720) (lf 1433647)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 66526426882121) (lf 119856968712216)) (node (lf 11879456911) (lf 35737953558553) (lf 128108608413863) (lf 11677466670)) (node (lf 120407194820755) (lf 576496490458316848) (lf 531488535422451762) (lf 15435874390)) (node (lf 6715398561535624495238) (lf 114912858267791) (lf 8658067521) (lf 6715398561535624495238))) (node (node (lf 5033517067) (lf 92487031319405306755432466) (lf 423388398255423514) (lf 119857237147676)) (node (lf 7748434236364146507923) (lf 833265998702641304) (lf 136905372803241) (lf 12214517814)) (node (lf 1302559) (lf 127007486189767) (lf 1103514964915290292) (lf 1876074)) (node (lf 58827026571307) (lf 114912858316945) (lf 3244331) (lf 58827026571307))) (node (node (lf 774704907479523466) (lf 7852204085) (lf 14832738461) (lf 15369224222)) (node (lf 87421443301523) (lf 12550758555) (lf 68727060930667) (lf 126456320278586)) (node (lf 1253521) (lf 1663051) (lf 4722911483303528431672) (lf 1015914)) (node (lf 7315234859) (lf 50033618231379) (lf 3309941) (lf 7315234859))) (node (node (lf 113810124972175) (lf 4353710855362368126998) (lf 133056209641634) (lf 704547)) (node (lf 14563877013) (lf 103916332482716) (lf 4722875450107926216752) (lf 16643981376)) (node (lf 1876137) (lf 15906480331) (lf 576529479565672508) (lf 1876137)) (node (lf 4058562945784431853582) (lf 14832836821) (lf 15369109520) (lf 4058562945784431853582)))) (node (node (node (lf 10134610055) (lf 97318524526737) (lf 14564368537) (lf 131951596797976)) (node (lf 1204243) (lf 66524816023605) (lf 1044962122311188646) (lf 119858445107246)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 16443662515) (lf 16643981398)) (node (lf 3288670247) (lf 114363102478478) (lf 3162371) (lf 3288670247))) (node (node (lf 13624254603) (lf 102816485367955) (lf 14698504347) (lf 131951865233436)) (node (lf 117110136348821) (lf 1116994424494424216) (lf 9150666052578913616040) (lf 126456051843126)) (node (lf 10671546511) (lf 113263121064070) (lf 8121147447) (lf 16242221170)) (node (lf 90068884478223274941366282) (lf 16174948559) (lf 3211577) (lf 90068884478223274941366282))) (node (node (lf 1171471) (lf 12685058227) (lf 6376087583) (lf 133051511095326)) (node (lf 100615582834823) (lf 35738222026781) (lf 7584211051) (lf 136351925076026)) (node (lf 417827) (lf 99740291179273090748661770) (lf 136905641107641) (lf 136355683172466)) (node (lf 11879686315) (lf 120410819158163) (lf 3219847) (lf 11879686315))) (node (node (lf 113811198697611) (lf 101717107957911) (lf 958565) (lf 15436374118)) (node (lf 1269787) (lf 4362592287) (lf 132506789224625) (lf 13825130574)) (node (lf 1026919682631073954) (lf 14027432077) (lf 1056879) (lf 1026919682631073954)) (node (lf 97318524510351) (lf 48934106587207) (lf 133050571571216) (lf 97318524510351))))) (node (node (node (node (lf 155655) (lf 96768768688270) (lf 3468384250458863616022) (lf 10939990040)) (node (lf 6420178585566483398790) (lf 101167352135830) (lf 1892455) (lf 16241279011)) (node (lf 102815008792731) (lf 4228309023) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 127005338443943) (lf 61028197556295) (lf 974911) (lf 127005338443943))) (node (node (lf 13356032135) (lf 132503030833297) (lf 136903761928345) (lf 10940022812)) (node (lf 12013707411) (lf 101717107974297) (lf 108807751456828358694338600) (lf 131953073193006)) (node (lf 8043618172539877081226) (lf 1876173) (lf 2007157) (lf 131956025983066)) (node (lf 12416524455) (lf 44535523155985) (lf 3195173) (lf 12416524455))) (node (node (lf 13624369291) (lf 6863008549520194945170) (lf 68725718605853) (lf 95668115193886)) (node (lf 30238650343447) (lf 279255615845777434) (lf 59930564976683) (lf 12214829110)) (node (lf 1302685) (lf 14564270279) (lf 7986798647) (lf 131956831289446)) (node (lf 837765199746654370) (lf 132505178579089) (lf 3342661) (lf 837765199746654370))) (node (node (lf 43433863553039) (lf 12685058197) (lf 1810641) (lf 12214255651)) (node (lf 819738705199775878) (lf 35738221912093) (lf 7449960527) (lf 14630469696)) (node (lf 1859747) (lf 120410416439435) (lf 1121530463204868280) (lf 1859747)) (node (lf 15906250925) (lf 133055538421906) (lf 95667175669776) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 35737416622125) (lf 4353854987594686316566) (lf 10201071640)) (node (lf 360314359609671688) (lf 1515577) (lf 4353927053985891008550) (lf 1335420)) (node (lf 102814874558603) (lf 576496490592567352) (lf 65428660183091) (lf 14630469718)) (node (lf 127005875364007) (lf 4058707078016750108686) (lf 576525630872207422) (lf 127005875364007))) (node (node (lf 756688309946753158) (lf 1466419) (lf 423388948615282762) (lf 10469507100)) (node (lf 12013756563) (lf 136901614297241) (lf 136904835915977) (lf 102266795671606)) (node (lf 414364153013288972) (lf 47834058006599) (lf 136905641320629) (lf 15435874405)) (node (lf 15637815465) (lf 62127843418129) (lf 3326245) (lf 15637815465))) (node (node (lf 9887797121270329483274) (lf 3825639475) (lf 121510733455517) (lf 113260301500446)) (node (lf 47830836371475) (lf 102816351084699) (lf 495455339819909162) (lf 119859250413626)) (node (lf 10537345169) (lf 15638143177) (lf 66527500640313) (lf 16107044970)) (node (lf 3288703019) (lf 16174948497) (lf 3342697) (lf 3288703019))) (node (node (lf 96216999387271) (lf 31339772796967) (lf 63229100089443) (lf 524323)) (node (lf 396347555212083208) (lf 103916399665309) (lf 7449731119) (lf 868416)) (node (lf 1482915) (lf 7315496973) (lf 1794235) (lf 1482915)) (node (lf 61026184060971) (lf 14832804051) (lf 113259361976336) (lf 61026184060971)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 48934106505241) (lf 15369175064)) (node (lf 11879456909) (lf 66524816023607) (lf 127008828350631) (lf 11677491246)) (node (lf 102815008776331) (lf 614467) (lf 531488535422320690) (lf 868438)) (node (lf 8486285992611741450374) (lf 113813078204559) (lf 8658034801) (lf 8486285992611741450374))) (node (node (lf 9597722763) (lf 102816619602099) (lf 14832853203) (lf 15369207836)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 136904835670185) (lf 119858981978166)) (node (lf 34636696870935) (lf 113812943986823) (lf 8121147507) (lf 16107044965)) (node (lf 58827831877675) (lf 14027448521) (lf 3326251) (lf 58827831877675))) (node (node (lf 918820095555379338) (lf 7852236853) (lf 995415378645057692) (lf 126454441230366)) (node (lf 100615582834835) (lf 846779546229620890) (lf 132507057627309) (lf 12483117114)) (node (lf 86871888822416) (lf 50033081294923) (lf 4722911483302723125304) (lf 133057014022256)) (node (lf 4094042157) (lf 63228026216531) (lf 3342709) (lf 4094042157))) (node (node (lf 113811198713999) (lf 4353710855362368028694) (lf 827491) (lf 1335382)) (node (lf 12416393353) (lf 4362592315) (lf 4722875450107926020144) (lf 1015872)) (node (lf 1482925) (lf 13758980237) (lf 576529479565541436) (lf 1482925)) (node (lf 4058562945784431820814) (lf 16443449557) (lf 126453501706256) (lf 4058562945784431820814)))) (node (node (node (lf 11208351879) (lf 132503030849709) (lf 136903762026649) (lf 133051108442136)) (node (lf 3422724115) (lf 35737953443865) (lf 127558852591782) (lf 11677769774)) (node (lf 120409073868939) (lf 1679561) (lf 134706483716275) (lf 1015894)) (node (lf 3825541159) (lf 114363102445710) (lf 3285391) (lf 3825541159))) (node (node (lf 10403045515) (lf 133602810945683) (lf 990912328639266970) (lf 133051376877596)) (node (lf 954848893111279762) (lf 1531963) (lf 61030211084387) (lf 12214681654)) (node (lf 87421577519247) (lf 126457260597382) (lf 7986896999) (lf 16643981413)) (node (lf 90068884532266470469812234) (lf 14027448465) (lf 3277117) (lf 90068884532266470469812234))) (node (node (lf 43431850270731) (lf 16443154611) (lf 6376054863) (lf 136350046027806)) (node (lf 100615985488019) (lf 68723839311931) (lf 7584211047) (lf 12483264570)) (node (lf 811043) (lf 99740291233316286277107722) (lf 136904835801273) (lf 16241361010)) (node (lf 12684992683) (lf 133604958691475) (lf 83572547584016) (lf 12684992683))) (node (node (lf 96217938911367) (lf 101717107859607) (lf 1876195) (lf 868387)) (node (lf 32437673631771) (lf 4228341815) (lf 132506990739664) (lf 119860592590926)) (node (lf 1368103) (lf 15906611405) (lf 1056863) (lf 1368103)) (node (lf 97318524477583) (lf 52232775721031) (lf 136349106503696) (lf 97318524477583))))) (node (node (node (node (lf 155659) (lf 96768768655502) (lf 4353854988144777773078) (lf 95667712540696)) (node (lf 7600770206283894702214) (lf 828762948696850582) (lf 4353927054535982596166) (lf 16241680498)) (node (lf 120407194837147) (lf 4228243487) (lf 1990771) (lf 133054732320846)) (node (lf 100616656707719) (lf 4058707078566841499718) (lf 909407) (lf 100616656707719))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 1117012018828214424) (lf 95667980976156)) (node (lf 10403111059) (lf 136901614297269) (lf 136905372803303) (lf 133052584837166)) (node (lf 1286173) (lf 1876181) (lf 68727597867123) (lf 133055537627226)) (node (lf 15637749927) (lf 62127843434569) (lf 3227941) (lf 15637749927))) (node (node (lf 13624500363) (lf 8929061901273753084066) (lf 14832853205) (lf 100066161770526)) (node (lf 47830836387863) (lf 103916399648923) (lf 61030076604459) (lf 12482773050)) (node (lf 10671562897) (lf 15638012103) (lf 7986667575) (lf 133056342933606)) (node (lf 783720904639398026) (lf 16174948553) (lf 3342667) (lf 783720904639398026))) (node (node (lf 43433863667727) (lf 16443220149) (lf 1777873) (lf 12215148598)) (node (lf 819742003801809030) (lf 68723839311917) (lf 7449960495) (lf 827456)) (node (lf 10773348927599370633250) (lf 113263389532298) (lf 136904768684216) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 1744981) (lf 100065222246416) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 35737416622097) (lf 1777753) (lf 113259898847256)) (node (lf 114908697059469) (lf 35737953558581) (lf 128108608643271) (lf 100067235512366)) (node (lf 120407060603019) (lf 576496490592567344) (lf 63228563054643) (lf 827478)) (node (lf 127005338427527) (lf 114912858300615) (lf 8658067577) (lf 127005338427527))) (node (node (lf 900812294115631238) (lf 63225878470707) (lf 423388948615282714) (lf 113260167282716)) (node (lf 14161240211) (lf 136901614280857) (lf 136904835915945) (lf 12214337590)) (node (lf 10537361549) (lf 56630687948871) (lf 136905641074869) (lf 15436914790)) (node (lf 15637881001) (lf 14027448525) (lf 3162407) (lf 15637881001))) (node (node (lf 9887797121271134789642) (lf 4094074931) (lf 121510733389981) (lf 10603905054)) (node (lf 47830836371463) (lf 12550824107) (lf 495454789460115498) (lf 12483076154)) (node (lf 1286297) (lf 15638012041) (lf 4722911483303528562776) (lf 16241279082)) (node (lf 4094009387) (lf 8855378520966094717072) (lf 3285391) (lf 4094009387))) (node (node (lf 113809185431687) (lf 65424767508531) (lf 106994141352965631956762658) (lf 1335360)) (node (lf 12416393367) (lf 103916399599773) (lf 1974385) (lf 16107044928)) (node (lf 1417385) (lf 14027432139) (lf 16242131130) (lf 1417385)) (node (lf 26941189316623) (lf 16443416787) (lf 9664380944) (lf 26941189316623)))) (node (node (node (lf 89070240874630) (lf 35737416572945) (lf 66526426882073) (lf 126454038577176)) (node (lf 114910844559501) (lf 66524279136281) (lf 127558852821190) (lf 113261375242286)) (node (lf 120407194820747) (lf 680003) (lf 531487984525656114) (lf 16107044950)) (node (lf 8486322021408760414342) (lf 114363102478534) (lf 8658034753) (lf 8486322021408760414342))) (node (node (lf 10403029131) (lf 100617462112403) (lf 14832853195) (lf 126454307012636)) (node (lf 99516071190675) (lf 1116994424628740248) (lf 8855486620552901755048) (lf 12214640694)) (node (lf 10671579287) (lf 127007486173319) (lf 8121147495) (lf 16108003440)) (node (lf 58827831894059) (lf 132505178595529) (lf 3162419) (lf 58827831894059))) (node (node (lf 918828891648401546) (lf 7852171285) (lf 6376087639) (lf 10604068894)) (node (lf 87421443301511) (lf 1548349) (lf 131957302001836) (lf 131953878499386)) (node (lf 319523) (lf 58829979639883) (lf 136905641238745) (lf 136355548954736)) (node (lf 7315365933) (lf 50033618214931) (lf 3252619) (lf 7315365933))) (node (node (lf 96217938911371) (lf 4353710854812276670486) (lf 860261) (lf 14631067738)) (node (lf 14564139161) (lf 4362592311) (lf 4722875450107657584688) (lf 15435874371)) (node (lf 1876141) (lf 14832771277) (lf 576529479028670524) (lf 1876141)) (node (lf 4058562945234340462606) (lf 14564368533) (lf 9664544784) (lf 4058562945234340462606)))) (node (node (node (lf 13355835527) (lf 97318524493969) (lf 16711885001) (lf 136349643374616)) (node (lf 5570453523) (lf 66524816023593) (lf 127008761233574) (lf 15369355310)) (node (lf 6862900449933387776138) (lf 1745097) (lf 16309313747) (lf 15369715802)) (node (lf 3825606697) (lf 113813011087502) (lf 3350935) (lf 3825606697))) (node (node (lf 11476787339) (lf 102816619585683) (lf 1810525) (lf 136349911810076)) (node (lf 954862087250813074) (lf 279256166205636650) (lf 61030211084363) (lf 131953610063926)) (node (lf 87421510402190) (lf 126457663250566) (lf 7986896983) (lf 16644874360)) (node (lf 102816082665643) (lf 132505178595473) (lf 3350935) (lf 102816082665643))) (node (node (lf 43431850270727) (lf 12685090997) (lf 6376054815) (lf 10604216350)) (node (lf 100615985488007) (lf 68723570860085) (lf 7584211023) (lf 548928)) (node (lf 1368227) (lf 120410416455883) (lf 136905574121688) (lf 16644014200)) (node (lf 15906218155) (lf 133055538430163) (lf 85771570872336) (lf 15906218155))) (node (node (lf 113810124955783) (lf 100617327796375) (lf 1908965) (lf 1335402)) (node (lf 50029859676187) (lf 4228341807) (lf 132506990739632) (lf 15369617486)) (node (lf 56628540203047) (lf 15906480269) (lf 1056831) (lf 56628540203047)) (node (lf 96218744414351) (lf 52232641470487) (lf 9664692240) (lf 96218744414351))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 4353827965996922093590) (lf 100065759117336)) (node (lf 7600842263877932630150) (lf 101167352037526) (lf 4353927054535982596134) (lf 16643981347)) (node (lf 102814874558611) (lf 35738222010417) (lf 65428794531891) (lf 136353267253326)) (node (lf 127005875314855) (lf 4058707078566841499662) (lf 909375) (lf 127005875314855))) (node (node (lf 13745036271623) (lf 797232803100295312) (lf 1794139) (lf 100066027552796)) (node (lf 12013723795) (lf 101717107875993) (lf 132506789404873) (lf 136351119769646)) (node (lf 270231922305826828) (lf 125358554317000) (lf 112434528969722038816768052) (lf 136354072559706)) (node (lf 12416589993) (lf 44535523123217) (lf 3260709) (lf 12416589993))) (node (node (lf 7453250302387237781643) (lf 8929043885775664726162) (lf 14832853197) (lf 102265185058846)) (node (lf 47830433718279) (lf 12685107379) (lf 495455339820105802) (lf 113262180548666)) (node (lf 1302681) (lf 14564335817) (lf 2039929) (lf 136354877866086)) (node (lf 837764100167843978) (lf 14027399313) (lf 3318163) (lf 837764100167843978))) (node (node (lf 96216999387275) (lf 9002857885867424759956) (lf 14765719760) (lf 12482723875)) (node (lf 819742003734659206) (lf 68723839311901) (lf 7449927759) (lf 1876032)) (node (lf 1384611) (lf 119860459298954) (lf 1990875) (lf 1384611)) (node (lf 8707709976289488486540) (lf 7852433429) (lf 102264245534736) (lf 8707709976289488486540)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 48934106603545) (lf 10201251864)) (node (lf 9731956873) (lf 35737953558569) (lf 128108608643239) (lf 102266258800686)) (node (lf 102815008776339) (lf 576496490592534576) (lf 531488535422451794) (lf 1876054)) (node (lf 127005875298439) (lf 114912858300559) (lf 8658067569) (lf 127005875298439))) (node (node (lf 2885787659) (lf 92487031301390908245950482) (lf 423388948615217178) (lf 10469687324)) (node (lf 14161436819) (lf 136901614182553) (lf 136905372803273) (lf 113261912113206)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 1117027414004498644) (lf 868453)) (node (lf 1400875) (lf 132505178595533) (lf 3211559) (lf 1400875))) (node (node (lf 112709673787531) (lf 4094107701) (lf 14832803997) (lf 119857371365406)) (node (lf 47832447049751) (lf 12550824091) (lf 1941613) (lf 15369453626)) (node (lf 1286289) (lf 8560262142083443769480) (lf 4722911483303528562744) (lf 16643981418)) (node (lf 3020251149) (lf 1728595) (lf 3277173) (lf 3020251149))) (node (node (lf 96217938927759) (lf 4353710855362368127014) (lf 126459139874978) (lf 13825761358)) (node (lf 14563877015) (lf 103916332548252) (lf 4722875450107926216784) (lf 16241279040)) (node (lf 1482921) (lf 14832738507) (lf 576529479565672540) (lf 1482921)) (node (lf 61026184060967) (lf 14295916693) (lf 119856431841296) (lf 61026184060967)))) (node (node (node (lf 9597689991) (lf 62126769446929) (lf 16711885013) (lf 10201415704)) (node (lf 14027202705) (lf 35737953542169) (lf 127558852821158) (lf 11677646894)) (node (lf 120409073901723) (lf 811075) (lf 16443662563) (lf 16241279062)) (node (lf 8486322024707295297670) (lf 936862535504150670) (lf 8657969217) (lf 8486322024707295297670))) (node (node (lf 11476770955) (lf 133602945179827) (lf 14698569931) (lf 10469851164)) (node (lf 99516339626131) (lf 1116994424628641944) (lf 9150634525732254580904) (lf 15369420854)) (node (lf 10671579279) (lf 126457663258823) (lf 8121147479) (lf 16241279077)) (node (lf 58827831861259) (lf 114912858284177) (lf 3277107) (lf 58827831861259))) (node (node (lf 918828892453732493) (lf 12416622771) (lf 6376087631) (lf 131951999451166)) (node (lf 100615985504407) (lf 35738222026805) (lf 130307430383788) (lf 133053390143546)) (node (lf 352291) (lf 50033081278475) (lf 136905641238713) (lf 16107143280)) (node (lf 7315234829) (lf 133605361361107) (lf 3187075) (lf 7315234829))) (node (node (lf 113810124955787) (lf 101717107957927) (lf 893029) (lf 15435874339)) (node (lf 7969822186296669536392) (lf 4362592303) (lf 132507057856689) (lf 16241279043)) (node (lf 1876149) (lf 15906513101) (lf 1056887) (lf 1876149)) (node (lf 97318524510375) (lf 16443482325) (lf 131951059927056) (lf 97318524510375)))) (node (node (node (lf 11208417415) (lf 132503030849705) (lf 14564270233) (lf 10201563160)) (node (lf 10134659219) (lf 66524816023577) (lf 1908841) (lf 126455514972206)) (node (lf 8043492070650799079562) (lf 1876169) (lf 16309313715) (lf 126458467762266)) (node (lf 7046897705) (lf 1712209) (lf 3293453) (lf 7046897705))) (node (node (lf 13624270987) (lf 133603213631667) (lf 68725718605909) (lf 10469998620)) (node (lf 954862087519273109) (lf 279256166205636634) (lf 61030211084331) (lf 133053121708086)) (node (lf 10671595673) (lf 7047094345) (lf 7986896951) (lf 1876092)) (node (lf 96218878664843) (lf 16174948557) (lf 3178821) (lf 96218878664843))) (node (node (lf 25840603766799) (lf 12416622741) (lf 6375989279) (lf 11677319203)) (node (lf 711652314142883974) (lf 68723570860061) (lf 7584210991) (lf 13825065024)) (node (lf 1400995) (lf 113813212455051) (lf 136905574121656) (lf 1400995)) (node (lf 12685025453) (lf 119860996235410) (lf 86871082516496) (lf 12685025453))) (node (node (lf 113811198697607) (lf 828762948696850582) (lf 1941733) (lf 16107044899)) (node (lf 50031738724379) (lf 4228341791) (lf 132506990543024) (lf 126457662455886)) (node (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 974959) (lf 88859811120682653817520134)) (node (lf 792729753094504590) (lf 65426781003847) (lf 85772107743256) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7e10882170d21 0x1d7c2f1820f0bd1 0x136c26e86fe8ebf 0x1d8e1a383268ec3) (w 0x1d961ce83410731 0x1a7a3b3c5350909 0x1a8a3b4c74309be 0x1da63b484db09d2)) (q (w 0xc3a3b5c05f03e1 0xb64186476d841a 0x1dc610b830e8edf 0x1dce17b82f50d19) (w 0x121a3bac29f061d 0xa2c141477782f6 0x1dee0d284b88ef3 0x1df61cd836d0ec5))) (q (q (w 0xec61d883b7064d 0x13d21dbc3290801 0x83c187477f873e 0x1e0e16c86388f03) (w 0x8123c2c2fd0d21 0xc0c32447878102 0xbd435547898d5a 0x14dc388478b85e6)) (q (w 0x13843a1478d8a6a 0x150438c478f89b2 0x1a5a3c6c78d0e8e 0x1b023c8c6a70a6e) (w 0x1ac23c9c5370a8a 0x1e4e3c987190a72 0x1ae23bec77d0739 0x1d1a3cac5350a72)))) (q (q (q (w 0x1e563ca86c10a86 0x191c3cbc1b503e1 0xbcc34747998c86 0x152c27a479b85ee) (w 0x1e761dd839a8a97 0x16842dac5d70b69 0x12da3cfc165045e 0xc223d0c3450922)) (q (w 0xddc27e47a385b6 0x12842a947a58a02 0x1ea616d830a8f4f 0x13ea3d5c4a509f9) (w 0x62c24b47ad8772 0x1ab437484a50f5f 0x1ec637886ed0d22 0x523d9c2f90619))) (q (q (w 0x20435747b58ce6 0x1d400a47b78d1a 0xc323dcc68b0d52 0x115432747bb85e6) (w 0x19d633a80148f7b 0x1efe39484550e35 0x523e0c68b0029 0x19a400a47c38cda)) (q (w 0xc642ce85c28cd3 0xecc19347c58b56 0x20437d47c7888e 0x116c38547c98d32) (w 0xeb419347cb88ae 0x1f3e37386df0f9b 0x1f4632e845d0e35 0x1f4e325845d0df1))))) (q (q (q (q (w 0x1f56324845d0dc1 0x1f4c22f845b0c99 0x1ac422a86b28fa7 0x1c3c22a871c8faf) (w 0x44408a80148fb3 0x116c339870b0fb7 0x8ac15f47dd88ae 0x1c6c29b875c8fbf)) (q (w 0x1c1c29c86ae8fc3 0xbcc17f86488fc7 0x1f9e05280e68fcb 0x1fa637085450d59) (w 0x1fae32285450c99 0x1c62332c6650029 0x1fb637086b10526 0x5e23f7c18b0511))) (q (q (w 0x17642d147f1834a 0x80a2dcc1650b72 0x166c2db47f38102 0x5e2118c5a70462) (w 0x5e22cdc70f0ce6 0x1b62339c73f0d16 0x196a345c6c90a6e 0x16aa3fac64d0a6e)) (q (w 0x81a2cec1650b3a 0x19122d5c1c100f2 0x14ac3f847f785ea 0x5742b085650902) (w 0x1fe603b87c28fe3 0x1fee03b80750d29 0x45c089810f0ce9 0x1ffe03a813c8ffb)))) (q (q (q (w 0x1fe436f48018226 0x200e18086908ff3 0x1bba402c0810279 0x1bc2403c6f10a66) (w 0x1bba404c6ad0a72 0x52405c6e10a7a 0x1634378480d8222 0x12943ab480f8b22)) (q (w 0xf4c21648118e92 0x1c5425287109027 0x19641e9864e902b 0x190c22e8696902f) (w 0xe5401f80829033 0x1174387481b8736 0x102434b481d8ca2 0x190c17f868e903f))) (q (q (w 0xc1417e86469043 0x1ef432648219042 0x117422c870a8f7b 0x136432a47bd8f7a) (w 0x62c24d48238cae 0x209e0c58206904b 0xe6c1cc833b008a 0xf4c38f482980f2)) (q (w 0x138c32a482b8e8a 0xb6431f482d8c96 0x704103482f85b6 0x191c2d580149063) (w 0x15ac2b488168b57 0x1b8c1e986ee902f 0x1aa2419c56b0ad2 0x1d4241ac62505ce)))))) (q (q (q (q (q (w 0x190a41bc63705ce 0x1a4241cc64905ee 0x20e641c82f9060a 0x86c27f81dd0401) (w 0x117438c483b8772 0xbe4187483d8cb6 0xa862dc82a0907f 0x1b8a2dcc6610029)) (q (w 0x1fe4370811108aa 0x19bc00a46618fba 0x196423586548cdf 0x21060e082028fbb) (w 0xc140f9484380f2 0x211e26984fa908b 0x12da0c9c15d0325 0x212627f84fd0692))) (q (q (w 0x212e27084db0e95 0x213612d85190491 0x213e2a0853b0e2d 0x214623e84810abd) (w 0x34c429c23d0505 0xd1c1a5850090ab 0x1d2c27286a290af 0x137c26c86a090b3)) (q (w 0x14942a8485990b2 0x2176064827290b7 0xc2a42fc3350735 0x6d4160486185ce) (w 0x5bc15a486385be 0x15ec3b642b5856e 0x10542a842b78b12 0x219e26884c890cb)))) (q (q (q (w 0x140427e837709ad 0x89a434c171035a 0xb9c2b9486b834e 0x21be268856e90db) (w 0xb02438c47f09ad 0x6d40fa487385be 0x21de2c4858510eb 0x196a2ccc5d70b31)) (q (w 0xff413848798a4a 0x13fa1fec5890a26 0x5ec245487b8412 0x1d3c14986ea90fb) (w 0x21e643c865c90ff 0x16242c2820d03e1 0x220e1a0833a9103 0x221606e80db0029))) (q (q (w 0x15d2443c5250ae5 0x841cd488989a2 0x149414a83fc9117 0x223e2928512911b) (w 0x22460da822d0579 0x220e1ce88830731 0xa4442e489386c6 0x22560ec81c690bb)) (q (w 0xc3244bc207040a 0x15ec3d448998412 0x2276148889b8b12 0xc3a44fc17b04e5) (w 0x228e10288a18412 0x229614882930c39 0x1a9a453c46b0999 0x1542454c6d9036a))))) (q (q (q (q (w 0xed419348ab852a 0x22be2678570915b 0xc3a458c52507f9 0xb6418548b38526) (w 0x9be116826e916b 0x80a45bc2930c91 0x80a0edc1db03be 0x10410348b98342)) (q (w 0x22f60da84ca9177 0xe6a45fc3ed07c1 0xb5418648c1876a 0x203640687269187) (w 0x119a3e3c4450f8d 0x2042dc48c58772 0x82410248c780fa 0x232e24f85529193))) (q (q (w 0x23362c4857b0ee1 0x233e3ea80810d21 0x2346351820d0bed 0x2342469c1e9041e) (w 0x15ec3d348d18ebe 0xf6421d48d58b02 0xeb4193844511af 0x1f433087f90766)) (q (w 0x1f54373839d072a 0x1154371845b0dbe 0x1d7c27946618dc2 0xf64071818b11b3) (w 0x15ec09e843b028e 0xc7419d87d50b0a 0xe441dd839f0046 0xee437684d10cc2)))) (q (q (q (w 0x1bcc375845b0dbe 0x236e37084550dc6 0x10ec46d83e908cd 0x1f5433080230fb6) (w 0x1b8422a86e30cda 0x16443a88ce91b7 0xf8405488dd827a 0x16242c2843b11b6)) (q (w 0x1bac22d86df02f6 0x1f5433080230fb6 0x15ac36285670cda 0x198637084550dc6) (w 0xe6402c8877119d 0x111422383270766 0x1b9c2b586c50cc2 0x1b8c22d86df02f6))) (q (q (w 0x198637586e108aa 0x1bc243bc2950de1 0x106420b860b111a 0xe341988467064e) (w 0x1b8c1ae86e70b02 0x223622d86df08aa 0x236e03e801f0279 0x64444681a50929)) (q (w 0x19b42388435032e 0x10e446d86f30dce 0x1f5422d86df0cc2 0x159c37786ad045a) (w 0x1154371856b0d8a 0x30413a41978dc2 0x8b40cb8081027a 0x5ec2c485810d5a))))))) (q (q (q (q (q (q (w 0x159c377856b0d8a 0x198422a86e30872 0x1f54370845b0dbe 0x65c06d88dc832f) (w 0x10e436288db002a 0x1bac33083630ad6 0x116c22a86df0dc6 0x16242c286e10faa)) (q (w 0x13ca0cbc17b0cda 0x15ac362466189a2 0x64c0d1828291bb 0x1b7c1d987ce91bf) (w 0x238622383268f9f 0x153a471c2df0c55 0x2041cc48e58942 0x1b7c03e87f891cf))) (q (q (w 0x14942ae86f08ff3 0x5cc11448e98a46 0x23b6103869091d7 0x13ec27f81ab096d) (w 0x21ce2c4887291df 0x23b60d781b511d9 0x1bac07c819710e6 0x23c6379862b0d8a)) (q (w 0x1922479c1050fa9 0x23cc37184590286 0x23d608b87d491e7 0x1b8c47bc4550dc1) (w 0x23cc47888f511f3 0x23ce1dc84fe91e3 0x1f5247ac41d064d 0x143a478c8f1027a)))) (q (q (q (w 0x133c43d48fb8a4a 0x229e45386e890f7 0x159c3778471093a 0x65c33686e70b0a) (w 0x1bac478839306a2 0x6d446e48fd91f2 0x23e437588cf11fa 0x5b415c48f191e2)) (q (w 0x23fe22d86e091fb 0x23c647889018dbe 0xe72481c1b50d89 0x241621d87db00fa) (w 0xe743e783d90ff1 0x2414483c6df072a 0x1b843ea845b0dbe 0xe52484c8f10cda))) (q (q (w 0x242447c490b8f9e 0x1b8c222890a91f3 0x1b8422d84550dbe 0x14c247cc8f111f2) (w 0x24262ae856504c2 0x23a637788e90ae5 0x1f52439c1b510e5 0x19b41cc801d0fb6)) (q (w 0x242e37188f911e2 0x2402486c44511c1 0x159c47449019216 0xd141a1843d0af6) (w 0x15ac36282df11f2 0x1b9c2228447064e 0x1b8c37984490c56 0xb7c44886ac91d3))))) (q (q (q (q (w 0x1b7c3158289119e 0x116c0a1813d015e 0xfa437087d507c2 0x1bbc37986eb0d8a) (w 0x10ec2b3856b08ce 0x1624371890111d2 0x224647b88f1032e 0x2444b88730d21)) (q (w 0x1b140cb866d0676 0xcd43ed48738dd6 0x41431586f310e6 0x1b8c09e80f9022e) (w 0x1b7c1c886e108aa 0x23e444883410cda 0x12d2439c7d511fe 0x22462ae8561035a))) (q (q (w 0x69c44bc1ab0ac9 0x81410381bf0452 0x23a623484c6919f 0x1272478c57b0ae9) (w 0x11c421a8197111a 0x1bbc11686f30dce 0x1ab42b586c50ace 0x116c36f8363110a)) (q (w 0x21cc37084550dc6 0x1332442c7d50cda 0x2214374846b11da 0x15ac37786c50272) (w 0xd440cb85850ace 0x1b8422a86e30dd6 0x13ba442c7d510e6 0x125c376849f09a2)))) (q (q (q (w 0xe6419d839f0772 0x241c3fc831d0042 0x16142bd80a907c2 0x1b7c3ea8873032e) (w 0x159c238888508b6 0x1bac37986e70cda 0x65e37084550dc6 0x10ec48280210fb5)) (q (w 0x1f3c09c83988fb7 0x22140cb87db088a 0x116c22a86df0dc6 0x19b443986e10faa) (w 0x19b61d987cc832f 0x1f362c485850f2d 0xe523e7c0810739 0x11543da47d58772))) (q (q (w 0x237c14447db8cea 0x180e301801490e7 0xc6400385990b7d 0x59e0b38014800f) (w 0x24222ccc3c5064d 0xa222dfc55d0902 0x115437c4885847e 0x1bf2446c7cb0df6)) (q (w 0x1ed2476c70f08b6 0x59247bc66f08b6 0x116c2f547c58f8a 0x116c34b48f98bda) (w 0x116c38148ff8d2a 0x115436549018e2a 0x3fc31749058d92 0x115434c49078e16)))))) (q (q (q (q (q (w 0x1154308490b8d2e 0x110c2ba490f8c1e 0x15ec489c4d11223 0x1c5422a8722922b) (w 0x11be23d846e922f 0x1eea48cc3430671 0x8c40b2491b85b2 0xdac0eb87c48463)) (q (w 0x15d414c829d07ce 0xc2c094812b0ae6 0x247611a82828f8b 0x247e17f82db057d) (w 0x1a490c5330b15 0x1f121a9c35306ae 0xd5e2ca82e701fa 0x1f161a483410935))) (q (q (w 0x2182491c0fb0581 0x165418548618b22 0x119c0a783cc924b 0x135a493c321063a) (w 0x165c2c544d786f6 0x136426884c69253 0x24b625285009257 0x1a497c101085d)) (q (w 0xc9a003c3d507a2 0x1402498c41f0832 0xc3c2a98209093e 0x105c47a4933853e) (w 0x16661df859891eb 0x24d61aa80fd085d 0x140427d81e309ad 0x24e61aa84cc926f)))) (q (q (q (w 0x215c27e84d3064d 0x22e645c820690af 0x24ee1cd801b1035 0x24f6021803b0731) (w 0xc3a49fc4eb0b15 0x30420449418ebe 0x251606784089287 0x251e0c384a9092d)) (q (w 0x64a4a4c49f0909 0xcb4204494b8342 0x170e2e18318929b 0x18924a7c0770279) (w 0x51c41c49518886 0x2556196838492a7 0x247a4abc1510105 0x741ca49598202))) (q (q (w 0x1054455495b8732 0x257e1dc895a92bb 0x24ba4b0c8351249 0x148c2b7495192a2) (w 0x2596038864292c7 0x259e1ca895b0675 0x25a60118021050d 0x1a424b5c5410b15)) (q (w 0x25be2c5896d8f36 0xa04141801f0325 0x25ce062840892e3 0x10024bac1010859) (w 0xddc2334977865a 0x2a4141497986f6 0x25f60c3849692f7 0x8c19c497f895a))))) (q (q (q (q (w 0x12724c0c495092e 0x1dec24e4983866a 0x404160477b892a 0x15724c3c2db130b) (w 0x4041614989894a 0x26360d284b49317 0x364141498f8aca 0x25242b249918556)) (q (w 0xc662e083189327 0x15322e0c29f0615 0x265625085350b26 0xe1a4b5c96b0d2d) (w 0x16442c5499780c2 0x266e4a484fa9333 0x12124cec41b0ac1 0x3fc217499f865a))) (q (q (w 0x268e25284fa9343 0xc3a4d2c3290711 0x58c23749a78522 0x9260b0824888df) (w 0x14ba0c8c15d0321 0x1204298452f8902 0x11c60b184708a63 0x70a123c161048d)) (q (w 0x57c0e341c382be 0x7160af81c4838f 0x1e820cac15d0329 0x58412247a188fa) (w 0x90e0b08242848b 0x12e225ac47d0969 0x11fc26a44b988fa 0x12de23e84b689ab)))) (q (q (q (w 0x231a426c1611099 0x57c44a48c780ee 0x6e60ab81b8912b 0xd621adc31306b5) (w 0x55c0dd43598626 0x128e23a84a28377 0x8ba293c4790a4d 0x5540bf422f82b2)) (q (w 0x56e0ad846c82ab 0x20320bfc2f30f45 0x5643cf446d8d12 0xff629f83fc8f3f) (w 0x249a3d1c5371161 0x20843cc480d889e 0x16ae32085aa8f33 0x9c2410c2fb04e9))) (q (q (w 0xc4c1a948b18606 0xbfe17f89228627 0x2512003c315000d 0x15142c543158a8a) (w 0x207e40c881e86a7 0xd5a467c075119d 0x16840b2435785f2 0x168e2d181648b43)) (q (w 0x5922d2c5a502c9 0x16a40b245a78b4e 0x16a62eb85ac82cb 0x16922d1c5d90b45) (w 0x17342e445a58baa 0x169e2e685a68b5b 0xc622cfc5c70b3d 0x16f42d943198b8e)))))))) (q (q (q (q (q (q (q (w 0x5760ae80148b67 0x520b5c16b0029 0x57c00a416382c6 0x5860b0801482bf) (w 0x520b4c1690029 0x19e400a45bd8c82 0x172634280148b8f 0x522e6c6810029)) (q (w 0x1a2400a45d58c46 0x176633e80148baf 0x5e200ac5e10029 0x440bc400d801a) (w 0x4e00981788023 0x56e239831702b5 0x1e820bcc47b08e1 0x16440bf4317834a))) (q (q (w 0x11c617e886282ff 0x20a22f0c459125d 0x117418a46238012 0x190622a8812862b) (w 0x19e6270835512a9 0x19f61cf83b90d2a 0x78c0b684b70a01 0x13844b7468190e2)) (q (w 0x1a5c2a0890b0d42 0x1a42342c5690d3e 0x1aa434286898b22 0x1e862b4896c8d0b) (w 0xa22342c5670d09 0x340b048138036 0x13842c548298022 0x248e14f886090c7)))) (q (q (q (w 0x1a54493c3550855 0x251634486a8925f 0x10c24aac2db0f75 0xd744b3496f86aa) (w 0x26ae06788b09353 0x162a4d6c3551255 0x21642c549af89c6 0xe5401f83669363)) (q (w 0x52441c49b38736 0x14040f18870936b 0x20d42ba49b789f6 0xe7c1dd88d89373) (w 0x244616f89109377 0x1e844dec9af0d41 0x189440688f50f22 0x1a3c35184d11222))) (q (q (w 0x1aa42b386990d2a 0x1a8434e83270ad2 0x27063c8858a937f 0x27044e1c5291311) (w 0x1e842c549c58f42 0x26fc4e288f50f22 0x1a14350869509c6 0x1a8a4dfc69d064e)) (q (w 0x1a844e2c2df1112 0x272625e8574938f 0x1e8424687df0a41 0x271c1dc87d5136e) (w 0xfac1fb843d06a2 0x189407f86a905be 0x189407f842f089e 0x26ea246c43d089e))))) (q (q (q (q (w 0x26ee42c87df89a2 0x119c4e3c8c50d46 0x123635486a1091a 0x1e8434882db0b81) (w 0x1a9c2b4868f0d52 0x123420c88f50c0a 0x1a741938685137e 0x159c34c85690d1e)) (q (w 0x26f2246c5671216 0x110c49a49bd8f22 0xe7c1e088d8926b 0x24ee49d849a91b3) (w 0x265a4dfc0a907bd 0xb9c2ba49978752 0x2736173830c9397 0x1a3a4e5c4431395))) (q (q (w 0x162c2628569130e 0x228427f49878c86 0x4c00685b8939f 0x2c09049d18022) (w 0x10f44e489c093a7 0x10bc228862505be 0x114431280ff087a 0x1a3c35486a1091a)) (q (w 0x190a4e0c7a10ad2 0x134446c4997932e 0x12341df86a310b2 0x1a4246cc6a90d42) (w 0x1e442128147130e 0x1aa424683210d42 0x270446c84670f42 0x5344a88642930f)))) (q (q (q (w 0x261c3548425028e 0xc844e088d908ce 0x23662b4868f091a 0x254612080db0505) (w 0x24443128143132d 0x216434a84d106aa 0xefc1d685e30d46 0x1a3c35486a10782)) (q (w 0x15d21e0c48d0ad2 0x178e16f82ff0986 0x24424c3c4a5126d 0x2714312499789a2) (w 0x1a7421e8451130e 0x1de24e0c6a10d52 0xc2c06f89c98456 0x1a4400782db123e))) (q (q (w 0x178c312814f0106 0x151434684030852 0x190c08080c5103e 0x1402214c6050d2e) (w 0x110c4e284a51132 0x1a4431285e385b6 0x103421084290286 0x256c19489c108ce)) (q (w 0xd5434a8399072a 0x10a635486a106a2 0xa4414b829b0f3d 0x10c418581b307aa) (w 0x190c08082c1057e 0xb6c2f186250286 0x108434b86050d22 0xf0421489c108ce)))))) (q (q (q (q (q (w 0x1aa434788d90f42 0x1a84282869b0ad2 0x10121e0c48d0d0a 0x159c34c4429882a) (w 0x159c48543c18782 0x105c4e143c18782 0xf064a283c0891b 0xee434a84570cf9)) (q (w 0x19f643786a08bc7 0x1a8a342c29110c1 0x1a9c292843d0cfa 0x1e8635483c10d4a) (w 0x1a5c1e983b9125d 0x23661e086a5087a 0x10ac28784c10add 0x1a441ab86428983))) (q (q (w 0x10542088605028e 0x23644db849f0a9a 0x1a4c34d86970d42 0x113c312843d0cbe) (w 0x149429984450d32 0x1aa41e086a50d4e 0x242c3d0869d064e 0xd5e34e8327088a)) (q (w 0x134435489b90d21 0x1aa421e86a30d42 0x1e86270899e8d27 0x2446cc33b0735) (w 0x24be1b3891f807e 0x178c3d0869512ce 0x262434f86a108d6 0x113c34b853d0d26)))) (q (q (q (w 0xf0435284450d32 0xfdc1ab855d093e 0xd5e34e832707e2 0x1012284c5090ae5) (w 0x21b2349c415018a 0x1a9c4a2c5250886 0x37406d85b89373 0x270e00d815c9383)) (q (w 0xa7c42dc53310b5 0x143a4eac691138b 0x10544ea49d78a46 0xc4a4eac9530c0a) (w 0xe0c20580cd0196 0x189407e858b0862 0x18140a3814d0c86 0x197c34d84150822))) (q (q (w 0x10c41c184008197 0x190c31280fd0b16 0x32e0658147029a 0xc3a066c3d312ed) (w 0xa7c46643838516 0x197e26885708823 0x1aa2065c9530195 0x181420a829f10b6)) (q (w 0x14cc1e986910196 0x138c1aa83848197 0x1a6e4ea86a8870b 0x23144bbc5331362) (w 0x1a9c34b80cb0d2a 0x1a7419383e506ae 0x26ba065c3c10d4a 0x271c34a49d58a66))))) (q (q (q (q (w 0x1a844b686a913aa 0x119c06586990ad6 0xf0435286a706ae 0x275629286a88197) (w 0x25da4ecc56b0d31 0x1a6c29986911266 0x12fe25f85708d37 0x25de14f82db1249)) (q (w 0x1a5c30284650d35 0xc9c065840d0832 0xf0435286a70d3a 0x23143ef86a28197) (w 0x1a6e233858511fe 0x50c31289230d21 0x1a6c20c88190c0a 0x32c2c486a10d52))) (q (q (w 0xd5c34e83270d4e 0x106614588608197 0x260234dc3830ac1 0x178c34f89db894a) (w 0xf3435081790d2e 0x1a5a2f1c3c1136a 0x138c2c589b58a7a 0xf044eec6a50d42)) (q (w 0x105c23385e30d2a 0x32c1ab869d064e 0x1a843ef86a88bc7 0x1a8c4dd86a08fbf) (w 0x25064a086909377 0x178c46289bb0d51 0xc9c20b835708ce 0x15c22f1c0cb0d3a)))) (q (q (q (w 0xb9c2c582bf0a0e 0x1894321869101f6 0xf3440684d10292 0x119c1e086a50d46) (w 0x105c2b5896d0d1e 0x32c1ab869d064e 0x1a8434a84e30d52 0x1a5a283c5e30d32)) (q (w 0x129434f846b133e 0xc2c1458565093e 0x138c283869105b6 0x105c4b686950d42) (w 0x1a94065869d064e 0x15ac34786a90782 0x1a944da85e30d32 0x1a8435489c70782))) (q (q (w 0x32c20b835708ce 0x2452283c69d064e 0x16143ef45e385ce 0x105c46286a308ce) (w 0xd5c065850711fe 0x10b2065c69d064e 0x20e21abc0fd0886 0x1a744e845078286)) (q (w 0x203625384948fbf 0x24561a2834109f5 0x1a924cfc37106c9 0x16742e549bb8ace) (w 0x21be292886e938f 0x274624e8345092d 0xa0a4efc28b0615 0xd2c4db49e18156))))))) (q (q (q (q (q (q (w 0x170641a85c093c7 0x119c1e283bf0195 0xc6c25389b693cb 0x279e11f8280894f) (w 0x174a4f4c8d1061d 0x112c19349eb8b3a 0x16c40dc444b889a 0x8c0c8444d8b4a)) (q (w 0x9224f6c497092a 0x27be144828704ae 0xc9a4f8c0dd031e 0x12ac24a49f3895e) (w 0x12541a1898093eb 0x108c20d832693ef 0x108e1fb89088837 0x1d8a4fcc4a51312))) (q (q (w 0x24223b1c3f106ea 0x24224fdc31d095e 0xd2448449fd8956 0x11ac4a449ff863a) (w 0x280e11e82889403 0x1592502c2a50ac1 0x28262568a078552 0x282e18e83210195)) (q (w 0x283625a816f0a61 0x332507c0211231 0xe7c27f40cd8a76 0x28162958a049423) (w 0x1a3a509c347094d 0x13744b54a158ad2 0x27741e084ab0d3e 0x19f43544a17937a)))) (q (q (q (w 0x107450b855d0a46 0x19f64de89dd0782 0x166450bc4af136d 0x282c34e867d0d46) (w 0x26f44ee83c10636 0x12ac4b5869e8cfb 0x25ae4de89dd0782 0xa2c23383c71281)) (q (w 0x107426e896b0aca 0x27741e0843d137a 0x10744f243c78cfa 0xf1c35149418782) (w 0x277433e843d1282 0x6ac25a43c7937a 0x25061e984008cfb 0x25ae1ca834312cd))) (q (q (w 0x64a4dec0690739 0x13c24eec4b1094a 0x174429349e58412 0x27ac29343198632) (w 0x27ae1a283948ba3 0x22b250cc37109f5 0xed450b48ad875e 0x69c2804a17864e)) (q (w 0x1a061b886809437 0x23ba50cca19136d 0x35c14146818d02 0x26cc1a289b6943b) (w 0x287e1da831b0ace 0x1452510c3290811 0x127c4db4a238456 0x289e1c9843a944b))))) (q (q (q (q (w 0x28a621d83930279 0x126a515c18f1305 0x1dea516c18f066a 0x15923bdc4950696) (w 0x27d2517c4ad055e 0x6840c849f58662 0x12b4154855e9463 0xc2c129854e9467)) (q (w 0x28d61e9840484a7 0xede1cd83d3076d 0x28d251bc3290815 0x1a5c51cc53d018a) (w 0xd0c4d94a3b881a 0x28ec35283c10636 0x1a54505866d0d32 0x28ee302869d078e))) (q (q (w 0x14f40628329103d 0x23d41ae8697072a 0x207e321840d0d3a 0x103440f89c50d4d) (w 0x1814348814308ce 0x1a74505866d029a 0x5343218a3b1376 0x282c33684670286)) (q (w 0x1aa434e83c70d2a 0x22ae29288aa903f 0x1da41a883290fa9 0x1a9c4fe842b0816) (w 0x3141e9858b0d26 0x282c28289b50d2e 0x1a6434e83c70d2a 0x12ac49d46938c86)))) (q (q (q (w 0x15043c8869f0662 0x178450a47918d2e 0x282c336839506a2 0x1a9434e83c70d2a) (w 0x287c3b446438c86 0x1e442c586430662 0x53430286930d4a 0x32c34c84610286)) (q (w 0x207c21e84510892 0xf1c34a8a0b0cda 0x2502321c14f0d3a 0x28ec4b246938a7a) (w 0x13fc21088d1076e 0x149410484cf0d4e 0x20d42b9830d0aea 0x103434b853d0d22))) (q (q (w 0xf1c34a8a0b0cda 0x1aa434c84430d3a 0x26c21dbc6430c4a 0x26e23c8c6970a7a) (w 0x259c348879113f2 0x119c229831b06de 0x282c3368699076e 0x189434e83c70d2a)) (q (w 0xede35485050c86 0x282c33689e30195 0x684113481f8d3a 0x140424b84d30122) (w 0xd741cc84a509f6 0x24f41f0843a906b 0x51c0a88083001e 0xe640bc8835084a)))))) (q (q (q (q (q (w 0x111c1ae89a912b6 0x19b43c8881f0636 0x1a741e386951416 0x27ea40fc3b70a0a) (w 0x153241ac5050d3a 0x11ac3b3850f07f2 0x24dc34f849f09c2 0x1a9c29286a1094e)) (q (w 0x1e4434b853d106a 0x207c23384470196 0x1a54505866d076e 0xede354869d078e) (w 0x1a9c30285c10d21 0x114c233841d083e 0xf1c34a8a0b0cda 0xf0418d86430d3a))) (q (q (w 0x1a942b383b70d4a 0x105435343b7876e 0x1aa434483b6878f 0xfe61e9842a876f) (w 0x125220fc22d1041 0xeb447a45c1894a 0x1a262b389088c87 0x157a3b3c3f30a61)) (q (w 0x15f4279479184ca 0x15f4443481f8b0e 0x7c054815c9043 0x1aec27186ae906b) (w 0x259614f86c09277 0x19824d8c2e70d85 0x85c186466189b2 0x26e644c8202936b)))) (q (q (q (w 0x15ca4ddc20f0619 0x946170830b04a2 0x113e228844f064d 0xa5c185445188ce) (w 0x4433242d785ae 0x189a4e2c6b70026 0x138c35d49fd9362 0x6c0fd8a30942b)) (q (w 0x1af450986b89463 0x284e35d84d909c2 0x21c405881730489 0xfa42b5843901ca) (w 0xc9c4d9893107ea 0x127451884ff06e2 0x1af450986b702f2 0x1edc27086b909b2))) (q (q (w 0x1394346807f0cca 0x1abc1cd8395007e 0x26ca1fac6bb09c6 0x25523dbc3210ace) (w 0x1aac27f82090af2 0xdc435685690d86 0xe541fa87b7064e 0x136435e8a130d6e)) (q (w 0xfd635d84e30d5e 0x8123dbc00d1389 0x884101406b80d6 0x28ee1068954938b) (w 0x1aba51ec21b0405 0x136435e84e30772 0xe721fac3f50d76 0xee41cc4a3f80f2))))) (q (q (q (q (w 0x1aea521c0791483 0x290c522c6bd09b2 0x291e1f483de9487 0x292645c8195040d) (w 0x26da525c3b91489 0x1ae41038a4d8922 0x1aec26c84e10d7a 0x290c1c6835f008a)) (q (w 0x1aea521c3f500f2 0x290e521868d09ca 0x1ac4527c9730c0d 0x15fc20686b71262) (w 0x29461fa83290b0a 0x1912529c09d0f3d 0x12fc1604a5194a2 0x189c36082df0a4a))) (q (q (w 0x181c07c81090842 0x10241e780c50876 0x161c2bc840d0802 0x1ac419485850afe) (w 0x138435c83350cca 0x159c35f8a4307ea 0x19142b586ab0d86 0xee4272868d11ce)) (q (w 0x295635d84d90d7a 0x81a1f8c3f111c1 0x1244470c205112a 0x29541c9835d136e) (w 0x1adc1dc856b07e2 0x1a3452183f51426 0x1ae426c86bd09ca 0xc3252ac6bb09c2)))) (q (q (q (w 0x26c627f82091362 0x26c426789cb0d85 0x10940a686ad0c4e 0x284c2c385790642) (w 0x1acc35d84d90d7a 0x239c52849b194aa 0x1a3452a8a4306ce 0x802509c6bb09ca)) (q (w 0x26c45094a43838e 0x19142108a4e9363 0x268c4db837111ce 0x1ac452589b1094a) (w 0x138434686bd0d72 0x103435d84e509b2 0xfd419485850afe 0x26c6110820487eb))) (q (q (w 0x24ea509c183092d 0x2041cd43f587ea 0x26fe1f489be9497 0xc42527c36d06cd) (w 0x1adc3db4a518412 0x29560d281948f6f 0x28d252bc1830401 0x3fc2384a358a7a)) (q (w 0x296e1aa842e94b3 0x133c52ec1b50991 0x278e4f1868094bf 0x2242211c4230ab9) (w 0x13d2506c909141a 0x227c24d4a61842e 0x29960bc849c94c7 0x58244fc89f0939))))))))) (q (q (q (q (q (q (q (q (w 0x2122533c0a70032 0xa4415b4a698436 0x22060da888094d7 0x15ec536c2910615) (w 0x9c2537c2d90b12 0x29c0b04a718522 0x29d621c87ce94e7 0x1f3c527ca4f0735)) (q (w 0x29e6235848a94ef 0x29ee103804111c1 0x29c253ec2d914d9 0x2552538c5810b12) (w 0xd9421d4a7f842e 0x2a0e0c488e09503 0x9d2542c18b050d 0x5741034a8782f6))) (q (q (w 0x77427e4a8982be 0x16242bd89a69517 0x12740d28190951b 0x83448d4191892a) (w 0x2a4624f8486951f 0x1dba549c35f0731 0x12723b7c5890af6 0x4f254ac01b003a)) (q (w 0x1ed254bc1110152 0x38a54cc0dd01b6 0x4f254dc009001e 0x15ec3dd4a9d9532) (w 0x1e8e11687a2953f 0xa04550c0dd14e5 0xb9c4924aa3850e 0xcce19988c0954b)))) (q (q (q (w 0xed44db83450735 0x29c60648a709183 0xcea553c4a5092d 0x29ac48743b5876a) (w 0x5240a381970bde 0x2aa602c81f294d7 0x1ef2555c07d10bd 0xc32535c45514d6)) (q (w 0x2abe16c8aad841a 0x50c2f78631032e 0x2ac482813d00e2 0x15ec06d8283047a) (w 0x2ac63de888d0b12 0xa0c0a182cf0241 0x2ac433a801f11b6 0x1ef453586b31546))) (q (q (w 0x1c9a46dc455111a 0xa7c15b4a6b8eea 0x2ace23584c89563 0x1f6a55ac76d0bdd) (w 0x2ade3de80dd01b6 0xd9a55cc3670739 0x2ad40cb4abb86de 0x15ec46d828b0292)) (q (w 0x236e22a87bd0b12 0x10741af833b072d 0x1dc00487d911ea 0xe0a55ac88d0f7a) (w 0x17bc10685890af6 0x1ef40cb84550292 0xee425788d8957b 0x52415b85ee91b3))))) (q (q (q (q (w 0x2afe3de819708aa 0x114a560c3450675 0x15841fb839706be 0x1ef403b8ab508ce) (w 0x1dfc0048ac1111a 0x16142bd88d9122e 0x50c44680770012 0x1dfa1cbc49f0f7a)) (q (w 0x119a3bfc5850af6 0xc9c47a856107ee 0x245c3bf839906be 0x1c9c1cb84a50956) (w 0x1f6424f8abf053e 0x243c44688db00ee 0x5242f7820d028e 0x2af43de819708aa))) (q (q (w 0x119454988f4872f 0x1dc3ec85650eff 0x2af444687bd11b6 0x243c1068a6b072e) (w 0x5240a381970bde 0x1ef422a85890af6 0x23661a1833a872f 0x107446dc45308cd)) (q (w 0x2af62c48860956b 0x2adc3eb8abf8522 0x18c40cb8147121e 0x1efc22a87bd0286) (w 0x1ff401188a29587 0x15ec1488a6f120a 0x65c0a186310b12 0x22341cd8147121e)))) (q (q (q (w 0x11543e48ac3027a 0x1ef41cb890b0f96 0x2b1616882069147 0x4f41cd87fd0046) (w 0x15ec3bc830a958f 0x65c48282d90b12 0x2b1c09080ab0c62 0x50c44688a30d66)) (q (w 0x11543e48ac3027a 0x1ef41cb890b0f96 0xc741a188da8ef3 0xd7c09e8a9b0c46) (w 0xe641cd87790086 0xe5c48587cb0f92 0x51c22a8143111a 0x15ec3ba47798f7a))) (q (q (w 0xe0c2b247758b12 0x62c25a87750e4e 0x15ec54686b30302 0x243c1cb890b0b12) (w 0x85c23283b3028e 0x22343bc83b9122e 0x65c22a81490bde 0x11942b248a38f7a)) (q (w 0x76411481ab034e 0x1de41dc8149040e 0x223448588a3040a 0x11543de83970f92) (w 0x245c10b8a6b0f96 0x17bc48787790772 0x11540a48147032e 0x22343de85890af6)))))) (q (q (q (q (q (w 0x14462358510872f 0x29823bcc4af09f5 0x1f2626e85970752 0x1f2e03180650bbd) (w 0x1f2c325805f0bd5 0x228e19683888f97 0x1ab246dc3a909e9 0x18e23b9c7731006)) (q (w 0x200e36a865701f6 0x1722482c5970ead 0x298639c8011001a 0x44006815f0401) (w 0x29ae008800d02ba 0x1b3c008800d0cd1 0x80401d89c2951b 0x4c54649c38406))) (q (q (w 0xb4c2b48246951b 0x29ae0098a6a848f 0x1e263c482f90fed 0x16f23fbc3d30a25) (w 0x2b0e328800d0022 0x15f454a88e50ca5 0xea43304ac78b06 0x2b1c2d5864b1593)) (q (w 0x177c32b8277040e 0x76410c821b05a6 0x824145857d1586 0x197429281790caa) (w 0x16ae32385690cb2 0x4c11e81d905a5 0x16ae32886470b56 0x2b0e32880131585)))) (q (q (q (w 0x81a489c2e71225 0x42c2de8189158e 0x193c29289130c42 0x197432a81790cb2) (w 0x2b1e2be85690ad6 0x193c08389130c41 0x15ac563865d0caa 0x77c10d85ab0cae)) (q (w 0x191c145857d03b2 0x121a2d5cac30cb6 0x2b1e2b484878fba 0x1284565c5870b06) (w 0x62c329817b0cb6 0x2b3656181bd0402 0x188443c82e70ae1 0x15a44e181070cb2))) (q (q (w 0x212426781e505a6 0x9dc32e8acd0cae 0x15f42d582010316 0x191c56181bd0ca2) (w 0xa8c41c87e50c92 0x16ae3c482a70556 0x34566c0130f85 0x2b3e37381bd0382)) (q (w 0x23962c1857d11c9 0x1b9c00680111599 0x2b4610d89c2959b 0x2b4e0c480d90511) (w 0x42c31584430add 0x15f41678ad30f86 0x1bbc292856b0dc6 0x2b4e37584d10ad2))))) (q (q (q (q (w 0x1f0a564c57d1591 0x2b2436f807f00f2 0x81c10482190bd2 0x2b4c16982770402) (w 0x20e456782ab0de2 0x1e2415182a7159a 0x1f9436286eb0de6 0xb4a569c5ab05f2)) (q (w 0x86c568820104ee 0x1b145678ad30dda 0xbe456688390fca 0x1e2415182a70b56) (w 0x1bb42678a6895a7 0x1494221886f0ade 0x1bbc371862b0316 0x15ac08382890dd6))) (q (q (w 0x34c11e82d30ad2 0x1bc4373857d15a6 0x1f943628acf0556 0xa8c1538acd1072) (w 0x16ac17c86f30f12 0x212447286ec94d3 0x1bbc0c585250dd2 0x1bc437385690402)) (q (w 0x1bcc53481df03ca 0xbe43628acf159a 0xa8c15582a70b56 0xa2c3f288390f12) (w 0x239603d87c28b57 0x13f4280837710e1 0x2b4e56486ec94d3 0x4f22d5c1470b55)))) (q (q (q (w 0x1b8a56ac0d1021e 0x1d44724ad786aa 0x6fc03d815e91cb 0x2b6610d8201040a) (w 0x122a56dc5690d89 0x2b762c38583065a 0x64a56fc5830a1d 0x1f0a570c01b0102)) (q (w 0x1b12571c10f0226 0x63c3488ae305fa 0x2b8c3624ae58316 0x1dcc356818d05f6) (w 0x1e143624ae595ca 0xa2412081788f0b 0x1ab434888e5093a 0xce2573c2fb05fa))) (q (q (w 0xcb43704ae993a2 0x68c1004aeb8dd2 0xca424e4aed834e 0x1ba45748ae695df) (w 0x161c1aa838a95e3 0x2bd61968af38b12 0x4f257bc3eb07bd 0x68c0ff4af980f6)) (q (w 0x6241034afb834e 0x2bfe0fe828895fb 0x1e12216c5890859 0x166428047858f36) (w 0x2c0e1d483889603 0xae40c482570511 0x2382582c5ab0f0a 0x22ec09e4b0780f6))))))) (q (q (q (q (q (q (w 0xbec35648bb80ea 0xa22584c78b0d8a 0x12442ae4b0b8312 0x2b3417b87de961b) (w 0x2c461668288961f 0x2c4e2fe85250bf1 0x2c562c1857d0aa1 0x10542c1857d1155)) (q (w 0x1ac418086969157 0x10b6221842c962f 0x2c6616980a7048d 0x2c6e31382f50c55) (w 0x11ec18f847d1301 0x1acc17a86e2963b 0x1bcc17a86c2963f 0xc6c18e84529643))) (q (q (w 0x13442be857088a7 0x2c9626886549647 0x2a54593c18d0409 0x15a40bc84969653) (w 0x6400f82049657 0x87c10d8ac2965b 0x15841a5898c965f 0xc744c74b318abe)) (q (w 0x263e598853107e6 0xa0227ac4df09e9 0xaac3224b3383ee 0x2cd632687f50a8a) (w 0x2cde16a88890cb9 0x2bb4102803d038d 0x2ce60d381a302da 0x2cee18e8599094d)))) (q (q (q (w 0x145259ec59908cd 0x1e843254b3f87a6 0xf261e483269683 0xa1c03c807f14e5) (w 0x13ba5a1c2050502 0x127c2c784db164a 0x19e432a44ef873e 0xee42778656964b)) (q (w 0x2c92277c6530cba 0x14ec2424b2588ae 0xe7c592864c968b 0x13be277864b0ca6) (w 0x156c0d6834b0971 0x2d1e21e8572964b 0xe625a4c4ad092d 0xbc25a5c3bb00e6))) (q (q (w 0x197a177c2ef02e6 0xdbc4d942f18b1e 0x18225a6c9670676 0x1ab25a7c6d9082a) (w 0x12e217dc2fb05e6 0x6240124b518692 0x21325a9c07b01ba 0xcb42444b558576)) (q (w 0x4f40408b578dbe 0x62c3748b550156 0x160c141828702f6 0x2d563f282f30b0e) (w 0x81a40fc4d1103d 0x1f0c0df8b5984fa 0xbcc3f280dd01b6 0x2cf41a4898c96b7))))) (q (q (q (q (w 0xb7c4c6cb4708ce 0x1b9c2be85290de6 0x148c3f281430c56 0xfdc2984b4785e6) (w 0x13e41014b5d8ac2 0x119a5afc349096a 0x62c5a38b5f16ba 0x2b340df8b5b0502)) (q (w 0x37406d87c30272 0x15842b2849f16aa 0x2d1e17987e50dc2 0xa0416f818b1319) (w 0x2d1c12d852d0de6 0x50c31586e70afa 0x158429182f30fca 0x233c551498d8aca))) (q (q (w 0x15944c681810962 0x233a4c6c7e50292 0x36c06e87c315b2 0xaa41528acd168f) (w 0x2d4c45d87c296ab 0x2b6425a8345069a 0x2d54144813d0156 0xd3615482a5159a)) (q (w 0x9043778a010dd5 0x4e436f8289065a 0x1ba41a688e50102 0x52437085870b06) (w 0xd364c682f30fca 0x20409c833915cd 0x12ac46788e100f6 0x52415d834d094a)))) (q (q (q (w 0x5e21a6c2f30fca 0x2b7a45dc4970a2e 0x280617986ef0a46 0x82410d881f0dd9) (w 0x20409b8a80903f 0xe7c40f820500ea 0x108c48484670642 0xf3c1e986e30de6)) (q (w 0x1bac23586e71402 0x157445d86e90dde 0xf3240fc2f30fca 0x2424233831d0642) (w 0x207c37043cd8846 0x2d1c144481f85e6 0xd342ae881f0a32 0xa9456687e50292))) (q (q (w 0xd36179898d0552 0x159c37189970dd5 0x4f240fc2f30afa 0x2042b6833b14ea) (w 0x207c48483cd063a 0x1f9437382bb0dda 0x13f21e6c2f30de6 0xb7c1e6821b115e)) (q (w 0x148c179857d0de6 0x1b7a40fc557079b 0xee425a48af8f9e 0x2d5c040839b0692) (w 0x207c2ae849f1582 0x1bc437085870b06 0x1f940a481430c56 0x207e17986e902f6)))))) (q (q (q (q (q (w 0x22ee088811502b9 0x62c13d8189103d 0xaa41528acd069a 0x1b8420a86f1131a) (w 0xbcc30582fb081a 0x265e1aa8750869b 0x10ea500c25b0501 0x80253ac44706c2)) (q (w 0x29c1244ad9807a 0x1e1256fc2870502 0x1f940a382bb069a 0x2b6656c8204869b) (w 0x156c14180c11469 0x164432e4b47881a 0x2d1c3c44b538b16 0xa025a3c64916a6))) (q (q (w 0x8125a9cadf058e 0xe6a5aac1ab034a 0x23025abcac116be 0xd9c3b248c18636) (w 0x12c45344b5b8636 0x2d8610b84f296bb 0x36c4294b638b2e 0x2d9603a884090a7)) (q (w 0x25ba5b3c32d14f1 0x43c0ae4b698b12 0x2db609e8b6b8226 0x2dbe2c3858314f1) (w 0x2dc635882f50dc1 0xafa2d9c5b30b89 0x162a5b9c2df01f6 0x13943cb4b7589ca)))) (q (q (q (w 0x34406a86648f2f 0x135e23f84d681ab 0x255206ac0d701a9 0x163c33049558b22) (w 0x20a600988288cc3 0x2222443c58d110d 0x115451a48898b1e 0x19e622b8678946b)) (q (w 0x24d21abc45906ad 0x115c066493588ae 0x27ee18f89fa819b 0x236a16bc2f305ad) (w 0x163442d48db89ba 0x27c600589f090b7 0x29fa18cc4790631 0x21445984a7f8b2e))) (q (q (w 0x25762a2895c9663 0x24825aec16d16b9 0x5d442b4b778b1a 0x26a618d89a890af) (w 0x15ca4a2c58d1289 0x11542184b798b22 0x2df622a842a96f7 0x28e2128c59104a1)) (q (w 0xbdc0f8445988b2 0x269e17a89a69473 0x25ca5bfc2f30b15 0x165c489497388ba) (w 0x2e062708a789227 0x273a3c0c2f70f01 0x165449949cf8b2a 0x227e29c889e9267))))) (q (q (q (q (w 0x386070800b01c9 0x2972072c4550d25 0x164c437469389ca 0x28ee2c88a3a90df) (w 0x26ba49cc4e31271 0x11544a04a5d88ae 0x29de0408a769283 0x2e025bfc59116fd)) (q (w 0x11541fc4b818a76 0x11562cb878087f3 0x2a323c0c8b916ad 0x6244f74a8d8d9e) (w 0x24005811c96af 0x2e0e1108b00823b 0x221a5c2c2e716f1 0x244e94b878886))) (q (q (w 0x8c2488a5493a7 0x79453587de9713 0x2e2e28084ff08fa 0x80456c81dd038d) (w 0x2e3e5608394971b 0x99a5c8c31b10e1 0x12dc05d855505de 0x51c0a1827b04fa)) (q (w 0x4f418d832112f2 0x7740208871159a 0x62c00780750406 0xa0a05dcb8d0302) (w 0xc6c11a84b7054a 0x2632177c871159a 0x12dc2a388f5103e 0x36c0c0818b0dce)))) (q (q (q (w 0xaec3c281890f86 0x263617d87e505e6 0x18ac37782df110d 0xae40a1843d12a2) (w 0x12bc0a38b3d0de2 0x134c4c6831d0696 0x1f0c06d82ef02e6 0x62c0c081890176)) (q (w 0xbec28084ff171a 0x1e1437387e5073e 0x2ee17986f30576 0x1b8a177c0db1239) (w 0x160c548491d81ca 0x11ac27e86e90b0e 0x1ba4102817b0dd6 0x1484056813c931b))) (q (q (w 0xae427e85571727 0x36c4a882410b56 0x2e544c686ee972b 0x71c237817303ba) (w 0x814101818b0302 0x3c15d878505e6 0x1ba24c6c2fb0fca 0x2ec2c485871146)) (q (w 0x263404086df00b2 0xbcc15d87850fca 0x9040bc89d08177 0x62c57382890672) (w 0xbcc4c680810176 0x36c00582bb0f0a 0xbcc37082fb0fca 0x250c09e87e48177)))))))) (q (q (q (q (q (q (q (w 0xd342c48583065a 0x104370818b0dd2 0x80c10281890f86 0x1e1405d88e505f6) (w 0x263617987e50576 0xed647383b50f9d 0x1141da898d0dbd 0x80c0c581890f86)) (q (w 0x1e1405d88e5040a 0xbec17982bb0fca 0x16242c184088177 0x92400581928f9f) (w 0x11f423f84fc8327 0x1c2419687488493 0x2b9e09c8286931b 0x12725cac3cf0a41))) (q (q (w 0x641434b978722 0x2e465c884b69733 0x228e37488a30dc1 0x2cc25cdc5670dc5) (w 0x2b9c1024b9d8316 0x2b325cfcb9d15cf 0x2e743e1852b037e 0x81410181810312)) (q (w 0x18aa5d0c95111ca 0x1e140a18149079a 0xa9456682f30576 0x62c2ac85570552) (w 0x1e145d0827b0312 0xbcc05d87e50576 0xcb458143cd85f6 0x20403786df0bd2)))) (q (q (q (w 0x9041444b0380b2 0x2e964728ba381b6 0x161c5814ba7840a 0x1e141798b038b12) (w 0x2e4c3e14ba98576 0x2ea410181bf08de 0x2b3413b827b079a 0x2e8415282a90dc2)) (q (w 0x1ba40c480bb0dda 0x1e143f28ba70316 0xf3617982fb0576 0x90456681bf02d1) (w 0x62c4514b93846e 0x1642c485870512 0xea417d88e501b6 0x20436f806f0bd2))) (q (q (w 0xbcc15d87850fca 0x2e9e43386f29743 0xaec3c28b030fc9 0x5e45788b0385e6) (w 0x2045cf82770dc2 0x2e8417d80db00f6 0x239405d86ed079a 0x1f9417982bb0f0a)) (q (w 0x62c13b898e95e3 0x2e8417d82350dce 0xaec3c288e50dda 0x1ba25cfc7e505e6) (w 0x1b840bc84971606 0xbec11a8adf0aae 0x2ec37683cd1742 0xbcc15d878511ca))))) (q (q (q (q (w 0x2ec5cf8af10fca 0x2da43754af1879a 0x3e445d86e307a6 0xbec0c487e5027a) (w 0x250c17982bb0f0a 0xd342c48583065a 0x62c37483cd0dde 0x1e1417d8af1040a)) (q (w 0xbcc37082f30576 0x250e5ad833a879b 0x10445d8b0394ee 0x6240c587e5027a) (w 0x2e7e15d878505f6 0x1f0c5d0c0451105 0xf3436f8b9f01b6 0x62c10187e505e6))) (q (q (w 0xbec57882050312 0x25b21e6c2bb0f0a 0xa1a17ec2fd0576 0x2534370496d973a) (w 0x1040b04af18182 0x239410282030312 0x1e9c3744b9f8156 0xa241418ae50516)) (q (w 0x1bc41a685830afa 0xf3405d86ed173e 0xbec3f282bb0f0a 0x1044e147a785e6) (w 0x1e9c06e80db0f86 0xaec3c287e505f6 0xcb445747a785e6 0x11437487cf0652)))) (q (q (q (w 0x1f0c10282030316 0x37406d86e111ca 0x1f9417d834d0182 0x22be17982bb0f0a) (w 0x2b963f287a7027a 0xae40d689a51049 0xa1c14485ab04ae 0x16417d85890b0e)) (q (w 0x2b9403785e90752 0x1e9c45788050dbe 0x2ec17986ed0fca 0xf3615d8785079a) (w 0xea42c485871145 0xaec3c288050dbe 0xf32451c7e505e6 0x1bc2f488a30316))) (q (q (w 0x1e9c4578ae500b2 0xaec3f286ed0f0a 0x2ee05d82fb05e6 0xf3624b89d10971) (w 0x1e9e24f83291049 0x2532451ca670501 0x4a457c5890b06 0x110c444494d85de)) (q (w 0x271e4e384a2934b 0x299e551818902b9 0xbec15d80dd1609 0x3745444ae58fca) (w 0x2a0c3e14b0581b6 0xae42a3881e9507 0x8a419d81730686 0xa0c14481a30316)))))) (q (q (q (q (q (w 0x51c541800b0156 0x2045258b05100a 0xaec2f483a90dbe 0xbf405d82fb05e6) (w 0x207e0a4839f09da 0x201406087cf0dc1 0x1b7c525893d0652 0xd340a485e90752)) (q (w 0x207c17e839f05e6 0x2a0e1e98b7a903f 0x2e7e03f80790b79 0x1f925d4ca730501) (w 0x8d4140481f903e 0x157c12d82829757 0x2ebe0098a88975b 0x2ec60c480dd04fd))) (q (q (w 0x3400880130bad 0x19843794bb38e7a 0x1bcc33086ea976b 0xbcc05d881f0412) (w 0x2ba6574849c903f 0x2c1440280db13c1 0x8a24f0c08114ce 0x11bc2904bb792fe)) (q (w 0x2eee0a482289773 0x1c6a5dec1790799 0x2f0638b8bbf8a4a 0xa2457280db02d5) (w 0xbec5518257054a 0x1bb410f821b159a 0xbcc05d82fd103e 0x2ba427c88e695cb)))) (q (q (q (w 0x160c5104bc3892e 0xbcc370834d0b12 0x288446588249443 0xa2c1a685830afa) (w 0xa2406082a50de2 0x87c10d8acd04ae 0x207c17986ed0316 0xa0417d80bb05fa)) (q (w 0x1145e18179046e 0x2b940048075040e 0x1bb410d821f159a 0x2ec17d82f30316) (w 0x26da510c81f05fa 0x1f3a5e2c4fb06fa 0x1ba4370832d069a 0x4f23e7c2f31442))) (q (q (w 0x1b7c3e7c7cf0182 0x207c37682fd076a 0x1bb25e3c2f31442 0x2f2640f82f30772) (w 0x1bbc5e48a1f0c45 0x207c37682fb16de 0x292a5e5c2f305fa 0x1b7c5e583290772)) (q (w 0x1bac103817b0f9e 0x2f1c09e8b05008a 0x1bb451086e905f6 0x1f3e17982fd103e) (w 0x2f1e54481111605 0x288436f8bc9127a 0x2f263e782f305fa 0x8d44a882611771))))) (q (q (q (q (w 0xd342c189409773 0x1bbc0568bb89283 0x1b84371832d1282 0x1ba417d8a890222) (w 0x87c10d8acd1442 0x2ec17e881f0dda 0x2ee65e487cf05e6 0xd5429083cf16f5)) (q (w 0x98437086eb08de 0x288417d82370506 0x1bb410f821b159a 0xbcc05d82fd103e) (w 0x1b8419689409797 0x4543718bcb0dde 0xbcc51086e91772 0x2bc45e487cf01f2))) (q (q (w 0xd342c485831792 0xd361798a210dd2 0x7ec06d82350511 0x2b3417d834d11ca) (w 0x207c376821f0436 0x2ee17980bb05fa 0x2ec004818915c9 0x2ee3f282fd05f6)) (q (w 0x47a179c3550995 0x2e3427f42fb814a 0xd3621a88c485fb 0x147c54a47cf872a) (w 0x207e2918b148fcb 0x1902472c4a111b5 0x288607e89418886 0x1cfa572c3a90cc1)))) (q (q (q (w 0x2bc639e87390a4a 0x34008801302c5 0x62c1e64b1588f6 0x2f2611988289773) (w 0x445e5c01302b9 0x2f3e1f68530979b 0x1d4a28ac46b0a29 0x1c9a5e8c7570a4a)) (q (w 0x1c925e9c63d0886 0x14425eac63b0886 0x169c2dd4bd78b06 0x160c51b839c8b77) (w 0x160c2054a378b12 0xd244f54bd98b12 0x11944b549eb896a 0x2f76173888897b7))) (q (q (w 0x2f7e175823305a5 0xa0a5f0c10705a5 0x2f8e11f89e7003e 0x7c0c28bc90505) (w 0x2f241528280830b 0xb4a5f2c6511586 0x2e7c11e8a03014a 0x6f4100820703be)) (q (w 0x1954564865c97cf 0x2f9e5f3864b0bbe 0x19725f4cb2f1071 0x8f41404beb8cc2) (w 0x2ec2b4864697db 0x193440b842897df 0x16242c18a030182 0x191c3c485ab0c02))))))) (q (q (q (q (q (q (w 0x1542214c65b0176 0xa2c2c1857d10f2 0xaa45f24bf18cb6 0x2c425f9c0bb0c8e) (w 0x2fcc21485bd165a 0x191c0e081bd0f12 0x2fc2214c8390176 0x2b0c152865b082a)) (q (w 0x6f43c484290302 0x180441c80bb0c8e 0x20e2214c64d0b56 0x127c46d4bf195da) (w 0x2fce10b8ae491b7 0x15ac3278443166d 0x191c17686210afa 0x127c5634b378176))) (q (q (w 0x195459b865709fa 0x8040bd818b0ca6 0x2b0c0de81df03ca 0x191c2c3858304ba) (w 0x14a563c8390176 0xde416985bd020e 0x62413b8033011a 0x80427f820303ce)) (q (w 0x191c0de8173165e 0x42c2de40338176 0xb4c4898621020e 0x2b1c324818904ee) (w 0x193c32a8839037a 0x14e05d86470ad6 0x804104821917cd 0x6f4019865700a6)))) (q (q (q (w 0x2ec3238ac71072 0x41c4e586208067 0x9dc169803b0b7a 0x78c10082030312) (w 0x19242be8033099e 0x193c5638839037a 0xce05d86470ad6 0x1932029c4151469)) (q (w 0x196443c8551082a 0x2b0c152865b0ad2 0x191c2c1857d0066 0x16ac300828b0176) (w 0x2fbc21486588067 0xce019865c811b 0x69c0d1808d0401 0xce3c480331072))) (q (q (w 0x1592046c01b1731 0x37a0f3c349068e 0x8fc3b343798842 0x157c06f8283175a) (w 0x8cc29844298842 0x1df432549cb847e 0xcc2148788958f 0xa02214c0bb0c8e)) (q (w 0x1d9c4e58173030a 0x10a45f1855f07e6 0xcc05d86470ca2 0x62441c41858f12) (w 0x7fc5f4867c8853 0xa041198839104e 0x2ec323808d0852 0x6141a587890066))))) (q (q (q (q (w 0x10a6597820083ff 0x1e240198379050d 0x134c27f467d83fe 0x2cde47a84170b32) (w 0x121e141823f090d 0x2ec32385870b06 0x2f7a5ccc7890066 0xde45cc4be38216)) (q (w 0x5ec41c818b0ca6 0x61424f81ff0cfa 0x2d0432a41858f12 0x14ac2cc87dd0c46) (w 0x15842c186510a5a 0x129432984af093e 0x1e2401981850aca 0x13bc32741ff8c9a))) (q (q (w 0x191c1698b8b0ad6 0x10a2277c4a50176 0x2cbc56884ef04fa 0x1e242b281e91586) (w 0x16f2277c033030a 0x5ec24341ff83fe 0x160c0ff842909de 0x127c05d86470b0e)) (q (w 0x6142b284a50ca6 0x2bf20ffc7890066 0xcc0ff8487811a 0xcc24341ff8f12) (w 0x82456444878f12 0x19c56c864b0bbe 0x12d4413818b173e 0x191c2b48531063a)))) (q (q (q (w 0x16f432b865d0176 0x19540b981ff090e 0xcc0c285650f12 0x13be01981850ac2) (w 0x192a298c0330ac1 0xd141ca864d15ba 0x1f742b2804303ce 0x14b429582d3141a)) (q (w 0x62c329853104ca 0x2b0c5f28bc902f6 0x7fc24385bd09de 0xcc05d86470ca2) (w 0x8020f3c1850f12 0x6040198185112e 0x61641c81e70f12 0x160c2b08b470abd))) (q (q (w 0x15ac32785890b0e 0x79e01980bb0c8e 0x62c32987dd13ae 0x15a440b86591072) (w 0x61411e82810c9a 0xcc05d86470b06 0x14c32641858f12 0x196432786010182)) (q (w 0x15a42b588550506 0x1e2411e865b0066 0x6140ffc0bb0c8e 0xb4c0528282890f) (w 0x2f5c32a44ef847a 0x19f62928b228a63 0x1e24140817b1595 0x225e05d86470066)))))) (q (q (q (q (w 0x81c119801904fd 0x2ec32381890852 0x283641c87890066 0x15ac1738b870c9d) (w 0x61432d8be30c42 0x191c3c485690cb2 0x28342de86490176 0xcb43264ac9890e)) (q (w 0x210c0bd864b0916 0x161c2c18b2f0852 0x16f441c80bb0c8e 0x1972243c487141a) (w 0x196c25086571592 0x1f742434a0d830a 0x196c2508657141a 0x2ec3238569030a))) (q (q (w 0x15a42988658890f 0x225c11580bb0c8e 0x8442ef4487890e 0x1884221886e8a63) (w 0x19640c2865b0a0e 0x19742b5864f0ad2 0x21be32a80bb0c8e 0x1ebc10081ab0799)) (q (w 0x614276886f0316 0x15a40bc84870ca6 0x21be05d86470f12 0x62c21482330501) (w 0xcc05d86471072 0x21bc32b44298f12 0x21e424386530852 0x191c0c285690cb2)))) (q (w 0x2d545e441858176 0x10a60c4808d0502 0x79c40b87dd13ad 0x62c0ff864d0ca6) (w 0x10a42de823d0502 0x1e2401985830ca2 0x191c41c81c1037a 0x79e32c81850176)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2028466291749516060052333485178886),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(25,101715429285918),(41,4464630029828476837910),(53,792729752825897095),(70,101167351849095),(93,516155),(101,918844286824349742),(102,4243215057748501389391),(106,716156463526002742),(112,100066162573463),(114,517963990832963654),(142,837756402579759239),(170,10847144912192706764806),(173,194621209362531),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,1982691),(191,562985691509096496),(194,93469092077598),(200,8523413684433464967302),(201,599232499111751435999570624679),(202,1035927981128999046),(203,778304),(220,10994736874783114616842),(221,10994736881380184383498),(225,102266259734699),(226,95669055742090),(227,102266125508746),(237,103915594293390),(243,1089999213532012574),(255,1116979578871996446),(279,11289920813158069854226),(280,2312442300355490579888528234397714),(289,837769598330101906),(290,1089973376620331187),(291,56826413423925238221193362),(292,16175112368),(296,563000535318773813),(297,316949224417000704401700487221),(311,35667554709024130099240998),(336,2434136757675242939008448914014232),(346,136351858475160),(347,427877702486581265),(363,576496490391183385),(375,828762948898119827),(376,563013732679901244),(377,4058770143805837008938),(381,8043492070650799120522),(382,8892267494516890919078),(383,270248416054075421),(393,2028466290842674116885172300431366),(394,396364600662482975),(395,136355079839911),(396,297140974714950986839901093940),(409,1085481323139809415),(422,1085487921216741579),(425,4722861930511541452855),(427,562999986703556637),(428,12175328513094859710474),(429,12175328519691929477130),(444,9187455916698049331334),(449,833236304170303536),(450,3948026620171965292614),(459,14630510679),(472,1026937277300465809),(474,72846267066411499455242374),(475,95663820357678),(480,133604085973038),(483,9150368735829206351897),(484,8892357580805304320145),(486,9150666051479267508390),(504,1026942225773961416),(506,119309226336310),(508,517964540790104138),(510,35063091947850996377903154),(520,4464621024826768957457),(524,833234654902861853),(525,1121521666105114777),(527,4353949547791886106646),(529,9187568547375831818456),(534,4612095891077683453978),(549,1026942225773822109),(550,2150183021712667094620374800023562),(551,125359158263965),(552,1026939476256555165),(553,121510666248348),(554,62126769504303),(556,4243161012903637934105),(566,74959267578856266007511130),(567,1884387),(568,4612167936026263920666),(582,1121529914053157077),(593,13282196222757367775272),(595,132506654998729),(602,1080992019110232232),(603,1117020816129196200),(604,1117024664621220008),(607,38690238436165147829960747),(608,21270183525948022788615549289702842450),(618,16108069036),(619,15906611372),(631,6936818046012461760659),(634,4722875446807511826479),(643,11678228543),(644,38690238431651101231513651),(648,4353954082181329248306),(650,4353949574183386759218),(659,13724918087124272185396),(663,136355885498580),(664,5829819707764255350814),(677,316949224232560298457716695088),(716,132506453704913),(717,98967590600790),(718,15089887040847405711394),(719,3318029),(720,14315123789751604543522),(721,14499591230488700059682),(722,14647165183078376472610),(723,14794739135668052885538),(724,3186983),(725,12416393279),(726,3285347),(729,2711851),(730,3186995),(732,783706608773414958),(733,11695686131284848214050),(734,711649014735487006),(735,1121529363693240532),(736,1121528813870399686),(737,15052993570294320398402),(739,1035908187906162790),(740,1089951383434608754),(742,1080944184179867760),(744,2434178864865468816020628893401122),(746,702641815480746012),(747,1116972981198831736),(748,80273610948714),(752,414381198463688735),(753,37783101309055213106634781),(769,684627416971264024),(785,7674777889749484298379),(800,517964540790104090),(801,1121521666105155791),(815,4722929496602325114940),(816,563012083009585200),(818,819735405792378934),(820,837749804301860922),(822,125358554357967),(823,927821796849270862),(825,98967590600828),(826,981864992377716826),(828,3948067152569081397327),(830,37783396492999086156800060),(832,74962293182703809416749256),(834,4611978786491718672409),(836,9187523509179930837204),(837,136351925067834),(841,486447590205251631),(845,75264635254966529005436976),(943,95667176218673),(944,126457662546031),(945,125359158403281),(946,113813011112078),(947,134706416525492),(948,131956831797359),(949,33247747651866065744683025),(950,4722659250934043238417),(951,427877702687916061),(952,4722875425365827190801),(953,12215238719),(954,544987786076618777),(955,6161744005855139651682),(956,1121528814205796553),(957,74962256293719262833090758),(958,8412692695292820635790),(959,9187505488733301489803),(960,70428415427167397363171462),(961,8855139778499468304443),(962,12483674175),(963,932341891634348191),(964,12215107647),(965,102266795728959),(966,16644882551),(967,131956831281259),(968,1121523863249158325),(969,16644489335),(970,136354878374007),(971,3947882487389555646478),(972,460566288716981280709896552462),(973,102266258858047),(974,113812742217870),(975,282280554095039643588122443794),(976,35667259750294327170621519),(977,309521584070567438007828676663),(978,132506722082992),(979,1040432130981437511),(980,4722929468561355661368),(981,1121528814205984944),(982,132506990739663),(983,1044962122311065775),(984,68308736531263476317208622),(985,576496490458251295),(986,80273610948694),(987,819754099772031030),(988,5866722219609308495918),(989,576496490458341424),(990,14631026783),(991,14630748255),(992,80273610948732),(993,80273610948672),(994,127007620407462),(995,1026942225773895887),(996,508963937799643153),(997,927828394320977935),(998,3948031106177258872846),(999,8892317050607614156998),(1000,10604216415),(1001,13825720415),(1002,132505044336838),(1003,119858982019126),(1004,15369715807),(1005,981864992377716831),(1006,1089957978155278366),(1007,810743601982406702),(1008,16644014199),(1009,1117005969500332110),(1010,1094501715057696903),(1011,819742004003135622),(1012,12214788160),(1013,100066162303006),(1014,136351656362041),(1015,1040432131183337622),(1016,9187573042176412975271),(1017,932341891634380959),(1018,136350046019614),(1019,4353954082180255375410),(1020,716152614697943104),(1021,716150965162065966),(1022,842260551895662682),(1023,788217356300238987),(1024,842269348257251467),(1025,8855274911783164182555),(1026,932341340804694166),(1027,136355683164224),(1028,136351656632384),(1029,16241320000),(1030,1085494518957547718),(1031,16644055165),(1032,1121524408642306150),(1033,824256598411174023),(1034,1121524407836917846),(1036,95668115595310),(1037,62871780463815627174445190),(1038,15369224287),(1039,1103448435065348152),(1040,4612231017210392862780),(1041,131951999442974),(1042,1044962120432017583),(1043,1040432130981970062),(1044,1026919683100868776),(1045,8929260079443331440723),(1046,113260301770782),(1047,85766269542459),(1048,842269348726947979),(1049,102810176348224),(1050,116009685147786),(1051,85769021038653),(1052,11678236735),(1053,1085481321395232934),(1054,136350046027871),(1055,576496490189815839),(1056,842269899086741643),(1057,932347939015483531),(1058,4058499894839288782862),(1059,1085495067505434797),(1060,74962293209726508034556072),(1061,16107036775),(1062,134702658117778),(1063,16241320039),(1064,16711983288),(1065,842274297670262931),(1066,842274297670213779),(1067,8892375597952793968813),(1068,16107552879),(1069,563016481593032760),(1070,35666521704868450446655513),(1071,1040445877024571527),(1072,562985691710423069),(1073,4722897966456460001342),(1074,38690090871222504845148185),(1075,4612194985665601749034),(1076,1085469226834428073),(1077,833263249520951440),(1078,4722929496600915484701),(1080,15906472108),(1081,8486326530506415587462),(1082,33249407921889691792883726),(1083,1116927895785627673),(1084,1116979576859156510),(1085,132505110683697),(1086,6161744005855072501830),(1087,136346555850807),(1088,32342270848831749764554766),(1089,1035941727305842822),(1090,1094477526070509718),(1091,563016481593065532),(1092,563012083009683516),(1093,936862532081139847),(1094,14631419999),(1095,4612231018861203963954),(1096,75264635363109006095352008),(1097,8486488676033771954310),(1098,102266461053066),(1100,797207507151339580),(1101,563002184586190904),(1102,4612113896130075877401),(1103,571996609764109536384279568406),(1104,797207507151339576),(1105,6789226069126523510922),(1106,1116976274834137143),(1107,69517477874432918591897642),(1108,9150422825756194070571),(1109,37783396492984789552783385),(1110,1085492868750647503),(1111,3800425643785434161174),(1112,4353683833214512390166),(1113,4722911454162846146608),(1114,4722659250934244638749),(1115,711635265403674654),(1116,96218677321870),(1117,986380138286637190),(1118,4058770143804695994415),(1119,134706416476306),(1120,132505044328590),(1121,851250702679785520),(1122,132505916866767),(1123,932332543839166510),(1124,96218408665137),(1125,8596759265629327523896),(1126,508958989057720337),(1127,616566683083077915697698963595),(1128,1080959577744744497),(1129,1080943079768596527),(1130,4464621029226829250616),(1131,8117553797862142460051),(1132,126458401448070),(1133,8596759261228663439377),(1134,14697365562),(1135,69519986937908557633470598),(1136,837765749099577482),(1137,702630265642000443),(1138,38690090848697359345778705),(1139,936862535503962271),(1140,1022377595801264202),(1141,1080963428250878096),(1142,15369617503),(1143,74962293209726508034818248),(1144,563009333425307708),(1145,132506990534832),(1146,136904500256972),(1147,927821796849270879),(1148,113259362115600),(1149,4612231018861204095058),(1150,1116994424494465176),(1151,113261375381550),(1152,131955220676703),(1153,837728358858350635),(1154,131950053392449),(1155,981870486445580315),(1156,9187568547375831777492),(1157,119858445148206),(1158,125359158419656),(1159,119856968753176),(1160,4722929492202801815581),(1161,4612194984015260295197),(1162,132506990485703),(1163,131956025983071),(1164,119310837670022),(1165,576496490391142429),(1166,8043298378478862778432),(1167,8486439136441965019275),(1168,4722911481653858385982),(1169,4612230989720588623897),(1170,544971293200973880),(1171,3948026620722459328591),(1172,4353940568632795340862),(1173,563012083009732682),(1174,1121528813870252208),(1175,69521278345119850548519112),(1176,125358889861273),(1177,596749967542816792195078012953),(1178,4612167953620597465117),(1179,1085495068847743184),(1180,481939042305957930),(1181,113261912383542),(1182,114363102093451),(1183,4722897959308023545903),(1184,4612203982418153283610),(1185,69521278340611848713355398),(1186,4612231017210325770269),(1187,1085494518957400233),(1188,8596714223584733315142),(1189,1035925232752582790),(1190,68915560944106289157628051),(1191,932332544376094859),(1192,1094475876803010707),(1193,11678195775),(1194,68723839295536),(1195,6420178590514285723782),(1196,4612095881731566354463),(1197,114363102478471),(1198,4722911482202070376473),(1199,132505044336775),(1200,52594029082358659680763950),(1201,1103452285839442012),(1202,9150404751430072582169),(1203,1035942277397692616),(1204,109413756493959),(1205,1035947225267167434),(1206,75264635363083714307678358),(1207,3948026620172099510298),(1208,8486331036855090659496),(1209,4353827965996116467737),(1210,3468402267056396263455),(1211,4612230989720588869657),(1212,15906570445),(1213,950360688727310483),(1214,1044962122311065769),(1215,1121523315976364201),(1216,1044962122311254216),(1217,1040455772629418119),(1218,3357586677581343965215),(1219,9187564043226448634064),(1220,1121530463808970968),(1221,3357586677030984171551),(1222,1035941172315086919),(1223,616567288431679170616388649127),(1224,1121496924475826311),(1225,616559428347311871236395253830),(1226,544999334170386520),(1227,68175828475979),(1228,4612217503662865915966),(1229,596758433233287575521941274694),(1230,1121530461929537689),(1231,130305953980554),(1232,3468402267055859392541),(1233,1121528814205984976),(1234,4612194984015260254237),(1235,576496490122706969),(1236,1035948324778795213),(1237,4353823445353052389407),(1238,4612194984015730270287),(1239,4722897966455855898686),(1240,1085463728604979342),(1241,981899081869263046),(1242,4722875425365827223569),(1243,132506722107596),(1244,52896777140706607834316860),(1245,4722875425365827223599),(1246,932356186828841099),(1247,119861331779735),(1248,6752292044734167334958),(1249,792729753094414482),(1250,1085463728873414798),(1251,2434149150677748454006948261855266),(1252,100615380738099),(1253,1103498469489172659),(1254,4722929468561355571229),(1255,72846488431799445993537592),(1256,127008761258150),(1257,981886983818403975),(1258,783692863468625966),(1260,102816014876718),(1261,9187564043226314293448),(1262,9187564044322335940742),(1263,833236304170303548),(1264,7637780809464249835658),(1265,614091105752709611690147807435),(1266,6530723924975274524776),(1267,1094477526137757862),(1268,72541969292404120854446136),(1269,8855486620551492485288),(1270,8560329705972183711912),(1271,8929061901822569136274),(1272,8929264565456209174663),(1273,9187564044325960188108),(1274,1121523315976560841),(1275,1044962122311344334),(1276,75264561580636860640370904),(1277,1121529364297220297),(1278,819740898450972726),(1279,9187568545176003158217),(1280,1103483076057931942),(1281,842273746773524627),(1282,1121529912375042229),(1283,1121523865061089449),(1284,1121523315305275561),(1285,117109666349102),(1287,119310837670039),(1288,132506990280785),(1289,1044962122311000233),(1290,100063007858742),(1291,9187564041576107335884),(1292,132506722107595),(1293,1085495067505270953),(1294,828762948696793241),(1295,133606837706953),(1296,4612203982418153299997),(1297,806209212203679826),(1298,132505111461993),(1299,66499000698578623949652111),(1300,544759813722756087395885727894),(1301,1040455772629557383),(1302,1044962121035997319),(1303,1121523315305160857),(1304,100067437764751),(1305,1121530463137489065),(1306,517963990832963606),(1307,62569364289221819795759126),(1308,4058576456583313965070),(1309,562985691509022737),(1310,1085463729074946190),(1311,932356186829086859),(1312,132505044336782),(1313,6862981525173181923466),(1314,131953610055734),(1315,119861331779730),(1316,8486322025257252274310),(1317,936862535235526815),(1318,8892371089404827590823),(1319,8043712772873949134986),(1320,797207507151323192),(1321,282280555164959807612756787240),(1322,1049465169229701254),(1323,1040428282691272873),(1324,4612167953619255418909),(1325,3948026620722459303962),(1326,4722897966455654572094),(1327,8744252145727787458607),(1328,8929034874177625145458),(1329,574474000999941304421664088086),(1330,133056410730662),(1331,6789226074074862731402),(1332,132506721845420),(1333,8412526042313250930856),(1334,4722659250934311739417),(1335,3505174140419878133785),(1336,3505273222910215340057),(1337,98416425255046),(1338,986403780873633931),(1339,8043712770123626700938),(1340,35667554925223303646330918),(1341,837765749099683982),(1342,38688024583653332013522969),(1343,563012080190840849),(1344,66499000698578074529382538),(1345,517963990765748250),(1346,1040432681274695830),(1347,6161743979463571816470),(1348,788210208669253766),(1349,1085495065357689003),(1350,837768498281513018),(1351,4722659249284171669521),(1352,8596714223584733315110),(1353,936862535705018507),(1354,127008760782983),(1355,986404327542382734),(1356,824246153117778006),(1357,100065759912075),(1358,6752224487990373728342),(1359,427877702755115056),(1360,824257148771033226),(1361,828762947891486858),(1362,4612230989720588845085),(1363,1121528813870399654),(1364,5276264235128024588326),(1365,1040445877024710791),(1366,4722659250934311673873),(1367,38688024583653331476652049),(1368,4464539943539593912337),(1369,4243246592293017018410),(1370,75263676006304287393652892),(1371,981885334215278687),(1372,8043712773423704948874),(1373,121510666264714),(1374,563002184586166301),(1375,4612113896129807228953),(1376,128108541304966),(1377,810742502202261534),(1378,842269348727054478),(1379,564566249962158785836746391582),(1382,98967590600768),(1383,6899893027719043416128),(1385,594249001736804540446295851025),(1386,842260551761551502),(1387,981843547941068864),(1388,96768768655499),(1389,16307978298),(1391,8929061902373466046630),(1392,8486434611399444652175),(1393,842260551895662656),(1394,4612194984014454849553),(1395,6789226074625692450975),(1396,1040455772562309254),(1397,126449139376192),(1398,101716571013289),(1399,127008760971335),(1400,136355684065397),(1401,3948013102775342194702),(1402,32342566113845914739662862),(1403,121510666330258),(1404,788217356300238983),(1405,833262149740863630),(1406,824254950485901447),(1407,6752310067930112114831),(1408,1085495068847669424),(1409,569518312166184187614867832966),(1410,6752296548333794738314),(1411,6862977016624879583367),(1412,12483739711),(1413,824256600088952967),(1414,9187577554024525258919),(1415,810743601982406719),(1416,842273747109200022),(1417,1089950282781990928),(1418,124806650757288),(1419,100067235774527),(1420,56826413423925238221193367),(1421,100066027626524),(1422,15504023758),(1423,119858981978175),(1424,12214829119),(1426,131957033476281),(1427,1040428282691043463),(1428,1040455770549117063),(1429,127558852501670),(1430,96768768532615),(1432,9187577558973266985127),(1433,6789226075725338370219),(1434,833252802750767134),(1435,9187564041576442626221),(1436,102266997956777),(1437,132506655162569),(1438,1085492869287575764),(1439,4353949569234779168818),(1441,7637780809464317075622),(1442,4243246590093725286470),(1444,1121523315976249510),(1445,113813010899089),(1446,69521389070620839036649606),(1447,9150422813659485626426),(1448,1117024664621293736),(1449,8929075413172348158118),(1450,128104850071694),(1451,73146875099735434166681735),(1452,6752314571529672384654),(1453,981898531710288010),(1454,136905372336297),(1455,70428415436174596618125454),(1456,38689795687284129957158929),(1457,4169459615996366561297),(1458,842269899086880907),(1459,292188609947429303471884066854),(1460,3948013104425213616154),(1461,842264950210781318),(1462,6899834472126385078406),(1463,4243233078742872481830),(1464,12214517823),(1465,4611965274043233591325),(1466,4722897966455855759407),(1467,4612231017211601076286),(1468,563013731270271036),(1469,409875400350056474),(1470,414381199336292426),(1471,4612217503662865915963),(1472,517972787932479526),(1473,8892375604000107913361),(1474,563013731270271005),(1475,4612231017210325729309),(1476,128106460790951),(1478,1067455378080784550),(1479,8597218680626048745606),(1480,9150652541780165492904),(1481,601694174053664785228046057536),(1482,1099011914909237331),(1483,8523413690482456576143),(1485,16308191296),(1486,75264635363083714307678375),(1487,7637740263321761865758),(1488,8486434613047034208390),(1489,1094475325906346131),(1490,73448995838140904985714752),(1491,4169459615447818698794),(1492,6789226069126523469958),(1493,828762948898177171),(1494,9187523484988258820246),(1495,564555066033151200969620537478),(1496,6789226075725204021383),(1497,1116991675178483832),(1498,508965587134185520),(1499,616566683636709930837038432400),(1500,74962256293718160435437736),(1501,1080961228892078239),(1502,9150675063626660118694),(1503,66528306159702),(1504,133049028091990),(1505,4888632711089964507923970438455430),(1506,132506722107533),(1507,569514986439516566874164904070),(1508,8412557571359201657000),(1509,68915413320611904489603206),(1510,8412526040113757872262),(1511,134706416476340),(1512,1090003059340124272),(1513,9150566931049000927325),(1514,8929206002164486258781),(1515,4280162597888548397106),(1516,391858252256108566),(1517,126458401513674),(1518,4612194984015327404061),(1519,6899906541816393212058),(1520,6936818042713054355603),(1521,6899906541816393212043),(1525,5829680092879352365086),(1526,842274297670320275),(1528,833259400894595135),(1529,4612194984014454988817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc194832d158d 0x19342b2855f16de 0xa040bd81fd03fe 0x1e240198651047a) (w 0x61405d86470caa 0x624166828083ff 0x1ebc32981ff0b7a 0x7043c4803303ce)) (q (w 0x191c41c81790cb2 0x29a2019c1850176 0x105442d41859722 0x7fe0c5828083cf) (w 0x2ec32385690065 0xf402283988067 0x121e51a864e8853 0x159240bc1191385))) (q (q (w 0x225e2af886f8ece 0x13442c785250ae1 0x23840228bc293af 0x2ba40408827040a) (w 0x28360bc89f10316 0x2b1e15282a91629 0xcc4564c4350729 0x2b2e2228447064e)) (q (w 0x2ab24dac2e71369 0x1c42ed860b05ce 0x10d447383990c0a 0x11242ff85890af6) (w 0x183c22e86010c3e 0x15ec4da4ad1921e 0x118c56849b58b12 0x183422d860e95a3)))) (q (q (q (w 0x1762568cad115bb 0x1cc40098011001a 0x4c006815e9647 0x44006866e965f) (w 0xb025a0c6fd0026 0x13943a04b478176 0x3ec3184b6f89d2 0x14ec23587a09717)) (q (w 0x2e4605d87968f43 0x27b25ccc46b0d25 0x17c4224bc3894a 0x2f9e06686d097cb) (w 0x2fa60da84e50995 0x2e2a5f7c46b0e3d 0x8b43694b8b8202 0x33c061860e97eb))) (q (q (w 0x5f42a1848897ef 0x8b429f827097f3 0x1aac0da86ba97f7 0x2ec29f826e97fb) (w 0x6c0e3820284df 0x4043104bff8012 0x2ffc0ca4c0181fe 0x181c06286b097ff)) (q (w 0x2ec0f84c0397ee 0x301e0088014980b 0x44009800d0b8d 0x4c5304c098e5a) (w 0x6d402f8c0494c3 0xef42804c0589ca 0x303622f838a9817 0xafa607c0cf04e5))))) (q (q (q (q (w 0x36c5334c118176 0x13ac03288449827 0x305e1f9852e982b 0xca60cc20d107d) (w 0x151438b4c1b85f2 0x11f42ae4c1d8a7e 0x1d7c3764c1f8902 0x5f43a04c2191a6)) (q (w 0x1e5e0f987970d76 0x308e3a8817f0dd5 0x309627584e50e01 0x1f4a613c4d10d25) (w 0x214c5334c29828e 0x139c1c44c2b96ca 0x5cc47e4c2d865a 0x30be02f864c91fb))) (q (q (w 0x260a618c50515bd 0x2d541e64983831a 0x1b442f4c33892e 0x30de03c8202986b) (w 0xe6261cca9515d1 0x30f60348c3b86c6 0x2a7250ec5ab1439 0x2f042b84aff95fe)) (q (w 0x261605d8984987f 0x8244aa4c4185b6 0x311605d858a9887 0x5fa623c4a50abd) (w 0xefc27f4c498412 0x158447a841d096a 0x10842b04c4b8abe 0x2d260c18b48989b)))) (q (q (q (w 0x1644627c0bb0615 0x21ec3dd4c5185b6 0x774534487b8aea 0xf2c27f4c538f56) (w 0x219a62ac4cf0bda 0x86c2cd4c578afe 0x29fc2f64c59843e 0x16441854c5b8776)) (q (w 0x148c32f881498bb 0x197e21085610aca 0x23144d48445142d 0x222262fc70f0772) (w 0x1c5462d8467087a 0x1ef42108c5b98be 0xa443078b7f0fa6 0x1c442708c510fda))) (q (q (w 0x1ac460e86e105b6 0x1594294885698c3 0x82440a8c4714d2 0xc2c3dd828b0fda) (w 0x136427087150e22 0x1b8416d85910176 0x9b415f4c638e26 0x318c6288c4504db)) (q (w 0x159c38587bd0202 0xb6c2c886b10176 0x1b82631c64d0dc2 0x120c32f4c6598a2) (w 0xa44307871318c2 0x318c632828b0fda 0x1b8416d85910d62 0x50c483465f8d92)))))) (q (q (q (q (q (w 0x31861498c50920f 0xc2c14881470c1d 0x2ec37085910d62 0x10ba631c6e105b6) (w 0x1b22632c5750986 0x166232fc65f18c6 0xeb44d44c63891a 0x31a60bd820098cf)) (q (w 0x2692635c22d1821 0x2ec5b94c6d85be 0x31be2b387bc96e7 0x295232fc65f0e35) (w 0x13843894a558036 0x19b42334c718e22 0x31d62578b0098e7 0xc2a63bc2170f75))) (q (q (w 0x218c389426d84da 0x31e6107895490c7 0xb6c2c880bb13bd 0x15941f9885698f7) (w 0x205442bcc4714d2 0x1c4a63ec7110e2a 0x23d462f4c7f89ca 0xf2c60584a51352)) (q (w 0x83c10687150bda 0x317262fc9550412 0x5242f64c5d85b6 0x2ec15e4c81841a) (w 0xb7c07d8c6a857b 0x134447987149907 0xb7c6354c85899e 0x2dd605d8b7498d7)))) (q (q (q (w 0x1932643c39f0cc1 0x10342334c899806 0x32361dc85009917 0x13fc28084d313e5) (w 0x27cc1e183c893e7 0x9f44df85208787 0x2b645968a728793 0x323e0c58a850502)) (q (w 0x96e598825b131d 0x1c5a521cad91485 0x34c3da4c918a66 0x25f60d6897c9927) (w 0x2ec388878d10c5 0x1b84364871b0b22 0x8241458c8e90c7 0x164405d89550616))) (q (q (w 0x1c6c4318c9585b6 0x218e32f86e10d92 0x23c264bc1470f79 0x321449888c5087a) (w 0x325c614870f18ce 0xc2c104829f0c1e 0xb6c2c880bb12aa 0x1c6437086c90e36)) (q (w 0x226a478c71310c6 0x325c307889b853e 0x30fa614c6e10d92 0x1c542688c290ace) (w 0xb6c2c8871311e2 0x1c6437086c90e36 0x1a5c64a869710c6 0x1b84364871b0cbe))))) (q (q (q (q (w 0x404483864c90c7 0x23c636485670e16 0x23c40da82db168d 0x218c37086c90e26) (w 0x31542b848f18e36 0x1c544aa8209041a 0x16444788bc118f2 0x1b84364871b05b6)) (q (w 0x2552431c8630e32 0x241e3de88f19902 0x1074321837112cd 0x148c625856111ea) (w 0x32145a185710302 0x92c5294b438e1e 0x2ec16082bf0366 0x2d0c37c83550862))) (q (q (w 0x3254104828b033a 0x1c3408089550616 0xb6c2c882690176 0x218c37086c90e36) (w 0xafe282865f0e26 0x1fc409e852b0791 0x80c0df80410b36 0x2b9c533818100ea)) (q (w 0x824145846f12a2 0x19344aa830b192a 0x164405d856d057e 0x1b84364871b05b6) (w 0xafe385865f10c6 0x6d462088f10c99 0x1b2438582bf0d2e 0xafe389871b0dc2)))) (q (q (q (w 0x2dfa1e4c49f0eed 0x3254388884f09c2 0x1c4c37086c90e36 0x197c15f86970ace) (w 0x13fc2358a5e8e1b 0xa2c38a83cb18fa 0xc2c104820f0bda 0x2ec38b89551476)) (q (w 0x1b2438d82db0b22 0x1c4c27288630dc2 0xafe15f870d0ace 0x1c3c63388f518b5) (w 0x3254389871b05b6 0x1c6c09887d30f7a 0x218c15f86e10d92 0x6245d0470d8cbe))) (q (q (w 0xa2c102820313c2 0x25541858c950412 0x164405d888d0102 0x1b84364871b05b6) (w 0x1c34326865f057e 0x1fc61f08a748eef 0x278638788f5082e 0x45454c8b570f69)) (q (w 0x233a529c65f0222 0x2a7406d814913c2 0x28345748081100a 0x294c0bc818b13e2) (w 0x159252fc65f0ace 0x11ac2c085851522 0x27864f08a669687 0xbbc4a68b37131d))))))) (q (q (q (q (q (q (w 0x5ec0c08b4313c2 0xc2c104828b15ce 0x294c52f871112aa 0x19343bb85670e2e) (w 0x164405d870f0e1a 0x1b84364871b05b6 0xafc389865f10c6 0x1c3c62f87d28e1b)) (q (w 0x1a5c478871b120e 0x1c6c43182bf0e1a 0x2b7a15fc6e10d92 0x18c51c470d8302) (w 0x1e3c42587408eef 0x218e149830a9097 0x23c63a684e30e09 0x241e29b853d0eb1))) (q (q (w 0x5ec0f68205076d 0x1eca0f6c20900b2 0x1fc59349e1841a 0x13642688b6294a7) (w 0xba62dd82e894bf 0x4ba2ddc0791171 0xb9c3164ae7806e 0x2cde03f8206964f)) (q (w 0x1c0a5a1c4d90e45 0x1af25b1c4e309b2 0x99a5d0c6b9094a 0x12b424d40f181e2) (w 0xfde1fb89ca9853 0x30fe2a285410d71 0x259645289650c0d 0x21de45288770c15)))) (q (q (q (w 0x229660180c90c01 0x312e30684e30c2d 0x2cba62ac9330ead 0xa4c4d54b2f8022) (w 0x88c11288289357 0x298639c8a6098b7 0x1c0a3bbc20d0eed 0x267a62fc4eb09be)) (q (w 0x574140499f808a 0x1b7c03185e898fb 0x32161aa8c0c9903 0x325631c82e70ead) (w 0x325e31c80fd0e45 0x218e32288630cb5 0x7ae16081eb0f75 0x14f431d42c18202))) (q (q (w 0x326e12582a09933 0x2b7a64ec82f0619 0xb6c1604c9f830e 0x255438442c18b16) (w 0x189c29c863c9943 0x329625285649947 0x329e38580cf0d65 0x301e0068013180d)) (q (w 0x48e004800b0245 0x3012654c1010d55 0x58463e4c05841a 0x22a6454874e98fb) (w 0x1772655c5330e09 0x16441604cad85b2 0x15e40f542c185f2 0x32be4e5856083d7))))) (q (q (q (q (w 0x241e4838c910e31 0x1582648c0d30b79 0x2972658c2ad0a56 0xbac5614cb38a7a) (w 0xa4c3834cb585da 0xa4c5d94cb78d5e 0x150c3584cb98f6e 0x175261fcc3f0e22)) (q (w 0x32ee008800d0026 0x213c388853d0e89 0x326664c862e997b 0x194a65fc2f70619) (w 0x1732660c65b0a6a 0x330e008800d0026 0x1452662c52b188d 0x20242c54cc78a7a))) (q (q (w 0x332e295855e9993 0x262a666ca350dc5 0x11ac59f498b836a 0x333e0ec8b2e967f) (w 0x1ae2668c53f0c89 0x1d3a669c53f0a76 0x1c9a66ac6d9036a 0x14e43594cd794ba)) (q (w 0x14c432b4cd98e4e 0x18f452c87268a63 0x296636c874f0eba 0x336e36a81b50e95) (w 0x337636185390eb9 0x337e36380650c8d 0x1d02670c0650cb9 0x14e436c4ce38a76)))) (q (q (q (w 0x14dc3834ce58d56 0x44006867499cf 0x1cd46614ce98026 0x33a638e8ce89987) (w 0x166a2f8c5f1180d 0x339c37c4c078a6e 0x1c2c2a0871e99cf 0x1c6c2a0874899d7)) (q (w 0x1c9c29b870a99db 0x18f429b862e99df 0x1c5429b875499e3 0x33d6272875099e7) (w 0x33de29985350e89 0x10ea67cc53b0eb1 0x14cc2fd4cfb821a 0x1d5c5bb875299fb))) (q (q (w 0x327e0b78c9e99ff 0x33de67b8cf90e8d 0x1d5267cc47d0929 0x14cc3aa4cff99fe) (w 0x32ac3834d018ea6 0x1d4c29d87429957 0x440068bca9a07 0x34162548a689797)) (q (w 0x2b7a683cb730c71 0x2b7a684c851131e 0x14420c9c9710326 0x25c63a9874b17a2) (w 0x2f460c381ab092d 0x193265dc6331975 0x15043894d0b8a7a 0x150438a4d0d8e82)))))) (q (q (q (q (q (w 0x63c5514d0f8e86 0x2045cf4d1198fa 0x30860f48c20973f 0xb0a452c2691149) (w 0x307c34442c38176 0x2cee18f8b3a8d13 0xe12616c45b1859 0xa945d6438588ae)) (q (w 0x303e2a28c0e975b 0x29b2432c53710c9 0xbdc3b64a6d85ea 0x212612488488edb) (w 0x271a4ffc31f13fd 0xc7463a447588ea 0x31d62758776938f 0x1e5a689c4eb03e1))) (q (q (w 0xbdc18447978176 0x34562c6854e8613 0x27ca459c2f51165 0x5d41e149f382ea) (w 0x117e22f893e8787 0x21d2180c30104e9 0x21444c7487589ca 0x96e428825a927f)) (q (w 0x218a4b8c53512e1 0xc0c60748638066 0x2fee05d8bfa931f 0x27fa22bc45714b5) (w 0x2ec4c54347868e 0x1e5e5b787969317 0xf0a459c5951165 0xc1422f42238446)))) (q (q (q (w 0x7ae2c381ea8787 0x117e06e80db02bd 0x25c63aa89710e85 0x17ea4ffc1dd165d) (w 0x2eca52dc5ed0a6e 0x26344b94c07980e 0x1d32607c65d0c3e 0x139430b4d1789ca)) (q (w 0x346e1088ae49a33 0x18fa5a7cb4f0d91 0x110c3144d1d81fe 0xfa421d4d1f8d96) (w 0x28d4196871e9a43 0x239437c4d238812 0x4c0ae8ae891cb 0x185a692c00d0022))) (q (q (w 0x582693c713082a 0x139c3814d29847a 0x1d123b0c7610e86 0x1d22695c74d09c2) (w 0x2122696c75109c2 0x5e454a4185830a 0x303e607871a9093 0x62c697c51f0501)) (q (w 0x1b4c27086d09a63 0x1c7c27087209a67 0x2cb43f282889a6b 0xe623f2c18b040a) (w 0x6840c94d37990e 0x5bc386419395be 0x111c59d83268e1b 0xc0aa4d39888a))))) (q (q (q (q (w 0x5642d1879f0b5e 0x11cc23b86928007 0x74c12681990006 0x2e444c58b4703ea) (w 0xe08084e5036a 0x19520acc4e30dfd 0x62445d41998f32 0x30045c5864e83a7)) (q (w 0x93607f845683eb 0xa239c0631721 0x1e6603286938176 0x2cba45dc0650005) (w 0x60456c4d3b837a 0x34fe06d8a029a7b 0x17326a0c2ed05a5 0x1a8a6a1c8531002))) (q (q (w 0x27ba351c6ed05ee 0x280a6a2c289015e 0x324246fc23d11be 0x40c2ea4c9181ae) (w 0x25bc36f4d47821e 0x33da4b7c6eb0dc6 0x36c4024d498ad2 0x43c08985d69a97)) (q (w 0x353e19687049a9b 0x1baa02bc3af00ad 0x27126a8c6e909c2 0x13842ec4d5380ce) (w 0x353c3a24d558b8e 0x34f26a7ca350812 0xdc44774d3d843e 0xe5418d88ef8646)))) (q (q (q (w 0xa7c4324d579366 0x87c0c082009ab3 0x357609c8b049ab7 0xd924bdc0af12f5) (w 0x2d1a6afc7ff100a 0x2bac36f4d6185b2 0x5660ac87409ac7 0x1e7a6b2c8ad0729)) (q (w 0x139c3804d678396 0x19520acc15909c2 0x220a6b4c65309c2 0x1bba6b5c0430076) (w 0x1bac37486c51732 0x35b623588fa9733 0x30f24e2c0731389 0x27246084c3d877a))) (q (q (w 0x23826b7c30b1393 0x159c2b589ef0032 0x4826b8c00b0012 0x255432e41218286) (w 0x65c0a785df041a 0x35d60c48d709ae7 0x191c08e8d731031 0x8c21c839c823b)) (q (w 0x1f421cc00b13de 0x15ec4e64d7381ba 0x159c6b949cd8b12 0x47422e82be9ae7) (w 0x17aa08ecd751ae6 0x52431686c7155e 0x15ec0cb82bf08b6 0x23fc3e981050b12)))))))) (q (q (q (q (q (q (q (w 0x2732082cd75023a 0x188432b811d841e 0x18bc08e8714939b 0x4124e6c9cd08ba) (w 0x293c1ce41058ad6 0xa24557c023149f 0xafc6bbc2cf1ae7 0x1ef44468ab700fa)) (q (w 0x41608283970012 0xa2c47f876d11f1 0x23403d807d032e 0x15ec06e8149027a) (w 0x11743894d79820a 0xd7447a4d7b8caa 0x35fe53f85de9afb 0x53c3238d818cae))) (q (q (w 0x65c15f89cd08ba 0x257a4e6c7d11032 0x319c47a89cd069a 0x35e43e98d75103a) (w 0x1f4c2b381791456 0x2a721a6c56b1af2 0x243de888d00fa 0xd34082c397020a)) (q (w 0x18b43b786c6869b 0xafc0a1820d08b6 0x27bc0c488ff032e 0x23e406e800b0ace) (w 0x1db447f476f8292 0x65c046807b0516 0x15ec3b78117027a 0x1dbe0a488f901ba)))) (q (q (q (w 0x2a7a4e6c57b151d 0x1dd430b4a8f905e 0x1dd43044a9d8e9e 0x159c21c4a9f8db2) (w 0x1dbc03e813d022e 0x1dd430f443981ba 0x246c31e476f8eba 0x27342ff4d798af6)) (q (w 0x2a7c6bc87750bb6 0x1a9c3ba8604939b 0x1a024e6c8d1139a 0xcce4af83b90666) (w 0xccc32b8c270cb9 0x1f4c40e865308d6 0x35ec22e8659069a 0x159c0bc8a2b0872))) (q (q (w 0x1f4c15f845d0c8e 0x27ba199c4391032 0xccc00d80190ace 0x2d12199cd750016) (w 0xcca1a6c58507f6 0x1fc47043338ad6 0x69c69d43fb8312 0x41221cc205040e)) (q (w 0x336c51c41058666 0x28e646883828667 0x1b6254fc36712bd 0x2d162fd875d1476) (w 0x1b1a613c0811511 0xafa650c45b1942 0x35e61cb8d3b8ad2 0x179a6c1c45102a5))))) (q (q (q (q (w 0x32b618588cd195a 0x16f26c2c5671af1 0x194a6c3c7b508ba 0x195a6c4c71108ba) (w 0x26526c5c71508ba 0x1f7443c834d869a 0x20f422e84a10cb2 0x36146c48d8b057e)) (q (w 0x35fc32347dd8ad6 0xeec0cb82bf08ba 0x319c3e888f508ce 0x1f742b5881d1b16) (w 0x5653f8014932b 0x19b447a8b8f1211 0x111c2228435103a 0x1f746c28105132a))) (q (q (w 0x11540cb47dd8fa6 0x1f763ee87bc932b 0xae25c7c7750c19 0x58463e828901ae) (w 0x35fe0b5816702ba 0x1494250846b0699 0x175c2ec85c70b92 0xd363e085cd0f6a)) (q (w 0x50c0a489cd032d 0x1f740888d4b028e 0x1dc44944a18ad6 0x414250834d1127) (w 0x1c1a1a6cd850fba 0x1c62250c45b171e 0x85c250871111ca 0x51c0a4819711f2)))) (q (q (q (w 0xd3448087dd0af6 0x1f7c08e8196869b 0x59c0a18d5d1976 0x476082816902d6) (w 0x15ac08e815d13dd 0x361408287c10b9a 0x1f7408288930fba 0x65c51c8d08823b)) (q (w 0x237c4398149046a 0x47406d81111a96 0x361408285890af6 0x328208ec34d0fba) (w 0x15ac0cb82bf042e 0x24040b3c14911f2 0x1efa08ec11d0fba 0x65c0a1862f0bc6))) (q (q (w 0x1c2c3ee82358e26 0x47608e8917072e 0xd362c4857b1959 0x128647a89e317b5) (w 0x1ef41dc89a9103a 0x26a44db8ac10f9e 0x4741dc81050f7a 0x1a0423e8a188bc7)) (q (w 0x1a041a58a188d03 0x128446247cf92d6 0x11f45608395086a 0xee40828c67136e) (w 0xc6c4db44a1823a 0x1f766ab8ac10676 0x1f7e0cb829f10b5 0x4741dc81050fb9)))))) (q (q (q (q (q (w 0x2adc46f47dd8942 0x23641af8a4b0fb6 0xee408288f512d6 0x12843ec85e3023a) (w 0x27ec5a645e38fba 0x4142b685e3118a 0x12846bc811d0772 0x11fc27d44a18fba)) (q (w 0x248c31645e388fa 0x116c38487070c1a 0x51c0a18197057e 0x64a3edc7d30b12) (w 0x13fc177894d0436 0xdc4258855b11ee 0x23b40828a1906c2 0x22342b3856b0fb6))) (q (q (w 0x64e08e84a10fa6 0x35142ad81fb0a01 0x4f421d808712f6 0x41447b80db0222) (w 0x105c19381930292 0x15ac3ed841d11da 0x12843e9888d0ace 0x4543f84193823a)) (q (w 0x23b41938193001e 0x15ac3ed8417083a 0x12843e9888d0ace 0x15ac3ed841d07e2) (w 0x64e25088ed111a 0x12bc1a78a070055 0xd862b587da85df 0x51c0a4832705de)))) (q (q (q (w 0x64c2338447088a 0x23b419e888d023a 0x64e08284a10fa6 0xbbe250856b1119) (w 0x23dc1b2811111ad 0xcf644684450fa6 0x81c5af827b0ac9 0x4f451d88ff1a7a)) (q (w 0xf2c47c803f008a 0x116c3638709032e 0x1f6c19e8115057e 0x23b42cc846505de) (w 0x41408e8193077e 0x1f7625087d3111a 0x10ec1f684190ac1 0x18b419e81150fba))) (q (q (w 0xafc3ed845b0e12 0x11940a1819705de 0x64c1df8599088a 0x162444687d311da) (w 0x476250811d020a 0x64e22e8be90d91 0x16140c988bd0c8d 0x191c4bb86008327)) (q (w 0x16240cb82bf08ba 0x1f4441e80ef05df 0x109407a897a867b 0x10ea250c3e907c2) (w 0x64a2c2c363127a 0x544177419386a2 0x20c0c983988fbb 0x1f443ee87d31032))))) (q (q (q (q (w 0x25f45dc4193907a 0x12842c28193150a 0x1dec2688331067a 0x159c3e881791af6) (w 0x15ac6c5881d020a 0x119c3de87d3023a 0xc2441786468327 0x20c107845d029e)) (q (w 0x62c0cb82bf1032 0x2bc4bd82890516 0x15ec1f0800f0152 0x1ef42b3856b020a) (w 0x265440c433d823a 0xa24141818b0516 0x10ec6c380a50156 0x105c082833d0b0a))) (q (q (w 0x207447a835d0732 0x1f4c08e87bd08ce 0x1ef45658d8b0326 0x64e08e87d3103a) (w 0xe641ae893105dd 0x20f43ee881d0106 0x12842c2856b0fa2 0x64c4628567094e)) (q (w 0x4143e987bd023a 0x2eac15182ee867b 0xcf40c5883b0026 0x12844a385851b0e) (w 0x159c3e884a702f2 0x4742b5881d020a 0x64c3e988c50f7a 0xf842c242ef907a)))) (q (q (q (w 0x5e43d78083001e 0x14041cc80910ace 0x129420b88f506e2 0x41446282ef1346) (w 0x4743e9881d0f7a 0x20740c98d390326 0x28a2041c11d0f7a 0x16146bf80db0222)) (q (w 0x1dea0c9c3310942 0x25ea177c19319f2 0x4dc21d83e10706 0x35f4473839911a2) (w 0x65c0a485890af6 0x41423382ef082e 0x474041856702f2 0x1ebc3af8a8e85df))) (q (q (w 0xbbc23e87350d9e 0x5e40a18149032e 0x20c08e856b0ace 0x179c558860885df) (w 0xcf62c48b4510ea 0x1d3c30b8ab10be9 0x282c02c817b067a 0x64c212839b093a)) (q (w 0x52446281050af6 0x159c0bc856b141a 0x65c0a3811d094e 0x89a0c9c08305de) (w 0x268c252850103c6 0x28340bc89470326 0xbbc0a4856b0ace 0x1f320c9c11d0106))))))) (q (q (q (q (q (q (w 0x1cd436787310ebe 0x1c419883270196 0x239c1cc839500b2 0x4742bd856b086a) (w 0x34e2177c445088e 0x20c0c982ef0bc6 0x8d43854193823a 0x20c0c98235872e)) (q (w 0x1ebc269822685df 0x268c25288f50a02 0x1efc4a387df0e32 0xafc2b481790e2e) (w 0x5242068147121e 0x47404187d908ce 0x64c1cb82ef0e2a 0x2f045c287be867b))) (q (q (w 0x18bc0cb82bf0ad2 0x1c641c1c3970286 0x10f40c983970106 0xdec4db44a1867a) (w 0x1284253c9a3094a 0xe5c1778715067a 0x20a0c9c11d0326 0x64c480888d02ce)) (q (w 0x27dc4ee87da82cf 0x5e4506846715d2 0x59c2b3856b1a72 0x20c0c9888d11da) (w 0x13c2041c11d020a 0xee43e94167841e 0x29fc0cb41938106 0x14c422e85ec85df)))) (q (q (q (w 0x8463308d8b0422 0xcf6364845d0c8d 0x1f4c1dd839f0421 0x8460c98d8b0106) (w 0x209c47080410875 0x62c24e8391071a 0x1f4c04182111032 0x5e46bd87bd023a)) (q (w 0x3b46268bb88943 0x1e46a28b5501be 0x84440c818b0f5e 0x12841ec83ed1b0e) (w 0x15ac3368d7b02f2 0x4143de881d0fa2 0x4743e981930106 0x1ef440e87c68327))) (q (q (w 0x31bc0c987d30106 0x84623280828327 0x240431689b50e11 0x65c15f84a508b6) (w 0x5241a3898111f2 0x15ac3ed81790286 0x22340c98083023a 0x1d543ba861888cb)) (q (w 0x14c64be8c9e8943 0x2a743308c9d0db5 0x15ec1cf85890942 0x20c1dd83b911a2) (w 0x16242bd88d10d36 0x119404183bb0772 0x62c4678bb88943 0xd8c21d88bf0942))))) (q (q (q (q (w 0x20c1dd83b9022a 0x8440cb81470286 0x11942b581790a62 0x1f02108c11d0326) (w 0x8442e68669002a 0x20c1dd83b9020a 0x560cb856b08ca 0x12541ec847d0cd9)) (q (w 0x4f41c783910876 0x5e400a80db0222 0x47423281930106 0x245a00ac08308c6) (w 0x11941dc8015046a 0x159c00ac1930106 0xe5c69d80148107 0x30c5fd40158106))) (q (q (w 0x1e8c14981968107 0x30e00a845d0c8a 0x3e40848c6b0c41 0x19142c2843b0b7a) (w 0x4164ad801508ba 0xca408283cf080d 0x35f421088a5072a 0x191432c80c3107a)) (q (w 0x20743e8833d08ba 0x1f4c00a85810cbe 0xff2082c40d0ad6 0x196c300822d052a) (w 0x24c4322865910f2 0x207419e845d0c86 0x5408283ad0cbe 0x177a082c56b0fa6)))) (q (q (q (w 0xcf46c5845d05de 0x23141dd865f0fa2 0x542b5810508ce 0x30c32c41058fa6) (w 0x5432f833d08ba 0x41608287bc8187 0x322208ec8cb1431 0x159c0824193914a)) (q (w 0x29bc36d41058f7a 0x15ac06142118c7e 0x10d44f540c38fa2 0x12ac4fd82358966) (w 0x30c41e88f51212 0x20742228447064e 0x30e2b387d3020a 0x1ef2082c4d112c5))) (q (q (w 0x226c30140c38186 0x45423686690f82 0x65c21d856b0222 0x1aaa177c4270186) (w 0x2584353433d9102 0x179419e868c871f 0x65c0a480150d76 0x2a943a4433d8186)) (q (w 0x2a942ee43fd8c6a 0x50c2c482b70bfa 0x101e06181970292 0x52420382b70bf5) (w 0xe3e1c780c3032e 0x101e2f28a7f0d55 0x50c2c48c951249 0xd3422ec0c3032e)))))) (q (q (q (q (q (w 0x117646a845c869b 0xff201ac03500a1 0x29bc36343fd88ba 0x119622d870888bb) (w 0x21821b0c3611119 0x542c4814712ca 0x1d7431e846d8186 0x17f45c285dc8943)) (q (w 0x11b438d44b39626 0x65c0a183970c5e 0x2afc319446d8186 0x11b448686b70e7e) (w 0x65c0a1814715a2 0x1616061801508ce 0xe4c49e8a9b0279 0x30c00a89b306ce))) (q (q (w 0x16042bd811c8727 0x65c4b28585081a 0xd3400a80c3028e 0x25940a481430ad6) (w 0x2aac1778015032e 0x24340a3842507d2 0x1614061846d06c2 0x4743e783fc823b)) (q (w 0x16140a1840d0b12 0x30c0a3819712ca 0x1b6208ec361002a 0x187431e8a6f0ad6) (w 0x51c0cb811d0d82 0x11b406180150286 0xc940a38424823b 0x47608e80c30b0a)))) (q (q (q (w 0x245a15bc2b71215 0x10f41c142ef919a 0xd3606183970e32 0x119c1a18a4b056d) (w 0x5242f68197069a 0x51c4878295111a 0x543eb811d0186 0x1a9214ac3970e32)) (q (w 0x119438d42b793aa 0x18bc22d862c869b 0xff62b382948707 0x65c0a184111929) (w 0x50c17385dd0186 0x104606181970292 0x11963ab82170edd 0xc7c49b83451591))) (q (q (w 0xa5614a8361023a 0x16242bd84110615 0x30c0a3819712ca 0x50c2598465002a) (w 0x30c0a381970292 0x10f456882950942 0x30c0cb81470286 0x292c1c7429587fa)) (q (w 0x162414a84670686 0x25940a18361023a 0x540618147032e 0xa564b2830e823b) (w 0x54358845b0d5d 0x5c4158885086c3 0x1f2435e438f82ee 0x27da1fec6af0bca))))) (q (q (q (q (w 0x116c22e4411894a 0x15ac1b080150cbe 0x50c446838315ba 0xe0e0618197028e) (w 0x27e44b3836f0725 0x11846c2814308a6 0xe0c0618147071e 0xa441778015023a)) (q (w 0x52400a87d70bda 0x30c0a38ad1032e 0x12ac11a42ef872e 0x11846c28423121a) (w 0x30c0a3838f142e 0xbbc2238445002a 0x285a11ac11d0706 0x2f7436d42ef8bc6))) (q (q (w 0xe4e31486d30daa 0x18ba223ca71032d 0xa441cb8143157a 0x51c48780150fae) (w 0xe5c38d80c3032e 0x11760d08b5c872f 0x11965e184a5092e 0xc34148882f0c11)) (q (w 0xcf423288d1061e 0x15ac4b3839900b2 0x15ec1c78d7d11ce 0x51c0a180150b12) (w 0xe0c06181970292 0x47411a8467083a 0x4761cb8d8502f2 0x173211ac1470c25)))) (q (q (q (w 0x47219ec10f0226 0x29221c1c217190e 0x29fc36b446d8382 0x1a1430c44a18bf2) (w 0x16243ab86bd0c72 0x22742f344b3802a 0xe0c2ed457b8bb6 0xd3444e86c68b03)) (q (w 0x197c22d836115ba 0x50c259434d802a 0x160430b43618186 0xe0c5fa844688b7) (w 0x5432f845b0af6 0xe0e00a84a1080e 0xe0c36182110c3d 0x54061814306c2))) (q (q (w 0xeec1dc83970ace 0x15ac0cb811d069a 0x560618147072e 0x1aea061c07d0279) (w 0x542c5411d8a72 0x84643b86ac832f 0xd362c9858d0ead 0x1d4438484570e51)) (q (w 0xe0e68e872886c3 0xe5e5b184dd0e95 0x1b6c31489130da9 0x344a203c6cb0da6) (w 0x336c5a34447836a 0xd861c1836088b7 0x1b8c3758c6d0de5 0x21ea250c6ed0c56))))))))) (q (q (q (q (q (q (q (q (w 0x163c3aa44b38b22 0x544ba457b8b1a 0x161603085fc8b03 0x10aa2c4c015124d) (w 0x2ec3d4442b802a 0x164e00a89a08b17 0x311208ec11d0e9d 0x28ec2fa45db802a)) (q (w 0x1a6e29589888c07 0x1baa364cc4309fd 0x1bea3afc6df09c6 0x1aca3b7c72109c6) (w 0x14d437447758a86 0xe5c38045358de2 0x307c448477b96c6 0x163c2c886ec8f47))) (q (q (w 0x1d0c2a186bc8b1f 0xd361a6875c8a87 0x33223bac7750e3d 0x277c54247a9802a) (w 0x1efe16c8c4e8f7b 0x1bca3c1c7830dd9 0x1656407875d0b2a 0x17a21c9c3930d89)) (q (w 0x1f3661087c795ca 0x7c23e7cb270e11 0x26ea3e8c7cb1842 0x15ec1a647d385ee) (w 0xd54031838a869b 0x5436f86eb0bd2 0x1ca42c886e28faf 0x1f6e5ee86d48fb3)))) (q (q (q (w 0x34123eec9350c91 0x63403547df82da 0x41c0af89c280d7 0x60c61447f18216) (w 0x163c48286f2901f 0x20660e0815e8b1f 0x269a40ec217107d 0x26fc141483d8412)) (q (w 0x14e429f875890b7 0x1afc29986c090eb 0x138c3a7487590ea 0x138c3a848778e0e) (w 0x54200487b8e12 0x10be00a842e8803 0x102a204c0150811 0x54202440b802a))) (q (q (w 0x10c600a8430880b 0xe1a201c0150805 0x541c44387802a 0xe2e00a838a8713) (w 0x2dda440c0151331 0x541a9488d802a 0x224600a892086a7 0x2dfa1dbc015076d)) (q (w 0x546324893802a 0x227600a8b749137 0x26ba0f6c01503d9 0x5416048bd802a) (w 0x232e00a89288583 0x348a466c01519fd 0x5426048d5802a 0x235e00a896e8983))))) (q (q (q (q (w 0x21ba00ac0151a9d 0x2bf2437cc47094a 0x17400348e58032 0x19e41c583a300b6) (w 0x24ba003c32d06aa 0xee427f896706e2 0x1761a8842e80b7 0xe8e37785910eb5)) (q (w 0xe2a476c57712e5 0xcb42bc88f786aa 0x358c24286e891f3 0x101247fc5790aee) (w 0x64c32249018aee 0x164437041939806 0x178c6be49058e36 0xd2484c3b912d6))) (q (q (w 0xdfc04981e1025a 0x1644356403589fe 0x164430f412d8d86 0x1644374490b8c16) (w 0x15dc200490f8e92 0x24860a1862a922f 0x1b9a42dc85b0a41 0x1002491c73f0b22)) (q (w 0x95c2908927879e 0x13ec0f181a7159a 0x10342bb855b1602 0x24a64918599120a) (w 0x10222c9c4430b25 0x25362bb892f8192 0x27cc10d87d70781 0x216c11b88290446)))) (q (q (q (w 0x157c258894d0d5a 0x10342bc8d631252 0x16643ec8905083a 0x1644210860b1246) (w 0x25a41cd422388de 0x9040b0808d0faf 0xca4204492990b6 0x5cc11349618aee)) (q (w 0x90e005807f0486 0x86c1e0817d0601 0x90c3e1823b0026 0x90e35685770456) (w 0x90c29083cf0809 0x3244b0839b0122 0x12c42ad89290d5a 0x25ac02d891f1432))) (q (q (w 0x15dc237890f0446 0x1664482841d081a 0x1644210860b1246 0x89c47386488447) (w 0xe64194809112e6 0x23a2121c577072a 0x90c36f841106aa 0x28640d384cf09a6)) (q (w 0x129462389a31602 0x164430586eb0446 0x15a4210840d0af2 0x16642b387d9120a) (w 0x298a111c92311ea 0xe0a180c57d0aee 0x291c5bd80ad025e 0xc042378521079e)))))) (q (q (q (q (q (w 0x97c152812d0192 0x134c339825d04ae 0x156c0d384fb178a 0x15a436d89050516) (w 0x1f643a8870906aa 0x18c47c40ad8ace 0x316c10d85fd0782 0x1b0c42d82370ce6)) (q (w 0x2044237898d129a 0x2b42af8c470962 0x241420e840d09da 0x248c47a85670fb2) (w 0x1c24210861f0ea2 0xc0611b885a815b 0x2fe41db8bff05f9 0x11bc4c68301025a))) (q (q (w 0x12942ad88110ce6 0x14045ae89f3093e 0xc06276857d0af2 0x21ac5c8814919c1) (w 0x268c47084d30782 0x740118009188e 0x8240568919066e 0x159c48287090602)) (q (w 0x1b6c3a888f50b32 0x10742b489230446 0x89c473865c815b 0xe64194809112e6) (w 0x28640d384d3072a 0x129462389a31602 0xc0649185990aee 0x40411d8b950861)))) (q (q (q (w 0x292c59b865d0f82 0x8ee36d8673044e 0x8ec10d87970781 0xe6c02c80911462) (w 0x24a409680c912c2 0x82444a84b10ab6 0x16c1a8891f1432 0x2b4180846f12d6)) (q (w 0x23d4111861f0db6 0x24143ec89230b32 0x108420685670ad2 0x5f442e40ad883a) (w 0xa04379890f025a 0x87c0d083c1092e 0x2c0427d84d30ce6 0x1c6c30f859911ea))) (q (q (w 0x108420e857d0aee 0x25ac23986de82fb 0x89450c83c10bd2 0x1b145668599043e) (w 0x88e53482090dd6 0x8962cc884711e9 0x125c19a81a11799 0x29a411184110b82)) (q (w 0x145c0be8591044a 0x120420e85690a32 0x2b42ac85550a56 0x5f61aa8592815b) (w 0x164438480630bf9 0x307c59e42239902 0xcb41c540ad815a 0x1c242c886de844b))))) (q (q (q (q (w 0x19742c886488477 0x1aec49a86ae8603 0xe0e31386b30d86 0xf06056841708cd) (w 0x1bac4aa81ed1859 0x19e424486d30ea2 0xcb42be85790aee 0x14a42ae849f0ad2)) (q (w 0x12341cf8417121e 0x23141e089050476 0x2b61d180ad082e 0xe8c05685670fb1) (w 0xd444b386de815b 0x2aea0f6c593049a 0x9365a689670012 0x1bac31581ed0d89))) (q (q (w 0xd8436d41ed8de6 0x261c12681ed0b22 0x10f41d1844f0ad2 0x7b63ec8923015a) (w 0x1d421b0c4af126d 0xd840f643c18b22 0x2b42318923015a 0x2b342c8867283db)) (q (w 0x271c3bc81a703c6 0xd3a1b0c3c51246 0xd82244c01d002e 0x12bc2ae85650a56) (w 0x248c0f6890d083a 0x2402056c0ad0746 0xcb460441ed8192 0x146600d819486c3)))) (q (q (q (w 0x2d1a3bcc90d08cd 0x30045a347979716 0x80a408c7970c9e 0x102a423c20114aa) (w 0x23a6196885d87a6 0x17b247cc4430b11 0xd545be4901985e 0x1f242fc491987a6)) (q (w 0x21b62bb886c9253 0x9b62c1857704d9 0x2caa4a6c2610561 0x260222ec4a508ba) (w 0x27ec4fc88c502f2 0x2aa24b0c4a50e72 0x824352839902f6 0x28643d78411092e))) (q (q (w 0x105c1df81791602 0x160c39c896111ea 0x129460e86bf0afe 0x323c1db4961997a) (w 0x1d6a4b1c28b0412 0xc2a4b7c63b05ce 0x258e18687d312c6 0x160c2bb86ef12de)) (q (w 0x25843a98c1d0d7e 0x5e45db4975997a 0x13bc56f497783b2 0x20fc2e4828b1756) (w 0x15dc59b882700f2 0x261e60e86bf0316 0x113c592839108cd 0x1ebc24e8c8f040a))))))) (q (q (q (q (q (q (w 0x261c0bc897713ea 0x1ecc16a87390316 0x1bbc2fc8753042e 0x15dc60e86bf12c2) (w 0x2241d5804c92ef 0x55400080270116 0x16840b285a90b3e 0x93c14d81f1039a)) (q (w 0x1a9402f8c19108a 0x17e410b87b312ee 0x5340a786ef0c36 0x213c65e8975024a) (w 0x160c2bb86830e6e 0x25843a98c1d0afe 0xf441ad40278cb2 0x13c420784c30806))) (q (q (w 0xe941d084a30b86 0x419783890716 0x17142e585a902aa 0x7c40e6859d0b42) (w 0x1ecc41f819b049e 0x83c03280c5182a 0x66c12782a0809b 0x7cc186830f03aa)) (q (w 0x159424f820f09e2 0x13430d82ab0842 0x15dc34186f70e6e 0x307435f857f0b06) (w 0x1944b087530a8e 0x1c5c32c80270e0a 0x28042b0404d8906 0x5e45744089854a)))) (q (q (q (w 0x73610c806b0117 0x37c004889511c9 0x323c14084210466 0xa945d58089150a) (w 0x160c02683b70316 0x323a0f9cc1d0d7e 0x73453082a9043a 0x73660e86bf0316)) (q (w 0x107454280210671 0xa8650482a9101e 0x323c0ec88e50115 0x2072045c18b150a) (w 0xa84530808b0516 0x15dc0f981cd0bf2 0x25843a98c1d0d7e 0x1341db80270cb2))) (q (q (w 0x9e65e86ef0b06 0x5e44fb404d8292 0x63c19a8a64839b 0xcbe4b7830c83e7) (w 0x1342fc82170286 0x25843a980270dde 0x9e48385830aee 0x23f45e4817912f9)) (q (w 0x1360c58a850512 0x8a21adc0690735 0x8f45f04095812a 0xe960d3870c8743) (w 0xeae1528a01188d 0xf46004800f01bd 0x78e4d181e31259 0x65a0cfc19f08e9))))) (q (q (q (q (w 0x13ac0cb440f804e 0x128e03a8a3c88eb 0x30322d4c2f71195 0x137c2d4406580ca) (w 0x172e06084088b53 0x35c42a880114cd 0x4cc46b46f78b56 0x4ce2c1840b0702)) (q (w 0x235a3d9c32d17b1 0x304213813d01f2 0x1641c5480f8c92 0xe042c3880f109f) (w 0xcb41aa84270266 0x204c43947b38f66 0x204e2b586e2901f 0x1b142b486ef08b2))) (q (q (w 0x19242d5860b0176 0x1bc4152843890ab 0x1b143738855082a 0x182c3c488390176) (w 0x35b437548558b56 0x15a405886ef079e 0x160c152825f0de2 0x2ec3628789047a)) (q (w 0x2cdc03c8160912b 0xca44128aea9197 0x31420a840892c3 0x25840d58c8e92df) (w 0x109c324813315d6 0x279c37786e107a6 0x1b143c488390302 0xca452741338176)))) (q (q (q (w 0x2fb43e1496197b2 0x1b7c0e08a4f00fe 0x20e40c084270266 0x25d605d86c50f12) (w 0x16ec3e18b5309dd 0x6044f3816f166e 0x2ec36287891072 0x4cc36f897512ef)) (q (w 0x30420549758652 0x1f0c11e827f130f 0x1bbc1e9858300fe 0x20e40e0878913ce) (w 0x9fa4cac0bb0d8a 0x1ba4010846b1446 0x2d6c52787af0676 0x5e44ba899516aa))) (q (q (w 0x1b7c4bb81c10dd6 0x160c21383d30266 0x20e40c089e70dde 0x1b8405d86c50f12) (w 0x237605d88dc8267 0x2ec36281331025 0x25d646e86e28267 0x1bca4bbc3a90711)) (q (w 0x24d431547dd8fba 0x2ec36286490216 0x2f8c3ee862a932b 0x9f416981db159a) (w 0x1b140e08789040e 0x2b4a3eec8390176 0x8044ccc2090436 0x2b3417682d304fa)))))) (q (q (q (q (q (w 0x17a449a862b17c6 0x1b8c4ca87dd00ce 0x1e24324856b0de6 0x2ec36281c10266) (w 0x350456647dd9072 0x2ec3628be30216 0x1f763ee86ea932b 0x1b8466383d30dc1)) (q (w 0x8ac2b586e30dd6 0x1f7454286e90506 0x2ec36287890dde 0x2ec36285691072) (w 0x26861e987b28fbb 0x1ba437089a98dd6 0x1bbc3c488390316 0x268424e86e8935f))) (q (q (w 0x1bbc01086eb02f2 0x15a44d786e11752 0x1f743c480bb0d8a 0x1f7414187888fbb) (w 0x26864d086e0936b 0x26d411f89af050d 0x1e2405d86c50fba 0x1f7605d86c51026)) (q (w 0xe7424e8351114d 0x2cdc03f8021035e 0x1f7436f85870312 0x15a40bc86eb0dde) (w 0x2ec36288390f12 0x1e240fb8baa914f 0x2ec3628839159e 0x7f452749af8266)))) (q (q (q (w 0x29a41408ac10ad6 0x1b140de87dd0dbe 0x1e2441c8c8f0176 0x26d443386ec936b) (w 0x26bc64786e908d6 0x1bbc3c48587035e 0x20e437987c30dd6 0x2cc4132893e90cf)) (q (w 0x1bbc376867d0de2 0x10b233ec2d50de6 0x1b145ef862b01fa 0x10b63c486490176) (w 0x2b340ef81e511e5 0x1b8c0c5867d085a 0x13bc2b588330502 0x29cc05286f310ce))) (q (q (w 0x4cc37588a70f86 0x20e42b487dd0dbe 0x1e2437080bb0d8a 0x34dc02182d2885b) (w 0x2ec36286ed0cfa 0xee449e467d8de6 0x9f437585690cfa 0x8241038789104e)) (q (w 0x1b140e080791086 0x1b7c21688390176 0x15c02348678fba 0x219c02e80578732) (w 0x110c33e8d530436 0x15a42b586e301fa 0x2654379862b0dd6 0x824103882704fa))))) (q (q (q (q (w 0x10b40e0884300f2 0x20e432480bb0d8a 0x1f7436f81330f12 0x1bc42928bd680bb) (w 0x28f437586f304b6 0x1bbc141822b1792 0x1ba409986e70ad2 0x81c3c4805d150a)) (q (w 0x1b140e086df00f2 0x4ce3ee88390176 0xa0c0c4823d02b9 0x2e1c315442d850e) (w 0x4cc216467d8dc6 0x20e405d86c500ba 0x2254379405d8f12 0x2ec3628acf05a2))) (q (q (w 0x62c374818100ba 0x18aa099c7891072 0xe8437786e31442 0xae412e85690ad6) (w 0x192405d86c50a8e 0xae602e85ab0f12 0x15ac371883306ad 0xe823eec0bb0d8a)) (q (w 0x1f7431543a185da 0x1bc41528acd0742 0x1b8409986f30572 0xa240c4818102ba) (w 0x20e432480bb0d8a 0x20e2099c05d0f12 0x1baa15cc7891ae2 0x15ac41986e30f66)))) (q (q (q (w 0x1b7a1d0c0bb0d8a 0xae437147b39352 0x1ba442a807f0f66 0x58402e82771072) (w 0x1e2411f86ef047a 0x10e215cc0bb0d8a 0x8f40b082b91092 0x4cc11f823304ee)) (q (w 0x1b1441c878900ba 0x4ce37086e70176 0x1ba42b589a10dc5 0x2ec36286e7009a) (w 0x20e403c86df0f12 0x1bbc02e85ab0266 0xe84370404d8dd6 0x266456c818b0dd2))) (q (q (w 0xaa456686f30dd6 0x17a42b4804d054a 0x1e2403c80670dbe 0x2ec362813300ba) (w 0x2884370404d9072 0x192437185690dde 0x9dc37989950c56 0x13457d8789040e)) (q (w 0x1b1409981c100ba 0x1b142b588390176 0x77c566404d8176 0x18ac49a86de8267) (w 0x20e4324899500f2 0x1e2402682790de6 0x97409942b980ba 0xae43e180a505a6)))))))) (q (q (q (q (q (q (w 0x81c100856b0dc6 0x2ec36288e517e2 0x13413c827b1072 0x4ce375805d0f12) (w 0x1bc4377852510c9 0x2b3c15286f30ad2 0x16ac305828b0afa 0x1b143c4805d0dc2)) (q (w 0x101215cc8390176 0x2ec36285831066 0x182c20a804d0182 0xaa4378805d0b56) (w 0x1e2402e86e10572 0x2c0c3d9404d8266 0x1b8c3b9804d0dd2 0x4ce194840a80bb))) (q (q (w 0xae637183d312c1 0x1bb22d5c4431241 0x132c26784d10f56 0x1b7c574835503ee) (w 0xb4c0d786eb0572 0x2d24158825d0de6 0x1b143b9858700ba 0x5e437182b50176)) (q (w 0x3042b4856b0dde 0x29c087800f0016 0x1b1406d813901a2 0x2eea158c04d0176) (w 0x2b343788265188e 0x22e4101805d1156 0xb240ed86ef0de6 0x1ab4007800b0ad2)))) (q (q (q (w 0x1b1402687730c16 0x16ac26042b98176 0x2b3413385230f13 0x1bcc45586f11692) (w 0x5e441986ef00ba 0xae41698569037a 0xac446e86e30dd6 0x1ab43b9860b0272)) (q (w 0x36c053809f01a2 0x15f4005800f021e 0x13405d86c50b06 0xac648c86ea80bb) (w 0x1bbc15cc0bb15b5 0x1b7c37185ab0562 0x1743e1802114ee 0x1763798773009a))) (q (q (w 0x174158c1471535 0x2ec362856b009a 0x4e40608a3680bb 0x2ec362804d1066) (w 0x32946108ad28fbb 0x2ba40c5827b0d22 0x1bac06e87dd0dbe 0x17a420682b902f2)) (q (w 0x105437886f30292 0x13402e80d70c16 0x220c1d086de8fbb 0x17406e87dd0dd2) (w 0x333202ec04d0272 0x1b14060805d0ad6 0x17615c86ef0176 0x13437985ab0855))))) (q (q (q (q (w 0x1bbc1e9805d06a2 0x2ec36288130572 0x1bb43e686de80bb 0x204e2d585888fbb) (w 0x130241cc3510715 0x1bac37985ab0a4a 0xf4c02685830afa 0x62c24e44c192ea)) (q (w 0x21561948d631093 0x1ece4ba87b30dd1 0x4f2432c18d16d9 0x21964328867958a) (w 0xf4c2c1857d0f11 0x1e26292804d12ea 0x219404088130dbd 0x2ec36286f30dd6))) (q (q (w 0x204e4ba805d009a 0x2b8c432caaf1589 0x204c3d988050102 0x17405d86c51002) (w 0x1344ba83d3084e 0xb3c6b986de8f67 0x44c4ba84270742 0x1b1402e813d15c6)) (q (w 0x1dcc374804d0176 0xe843fc48138f66 0x1ba4409880f047a 0x13402e80bb0d8a) (w 0x17021d0c7b30ee6 0x1bcc3ee8b3b0672 0x1bac54a81490702 0x78a3eec04d0d22)))) (q (q (q (w 0x2fc058480f8772 0x321c23340bf87ba 0x1bb461080bf082e 0x1bcc1528b0f101e) (w 0x1fe411e897f0506 0x5240a187dd0dbe 0x17454a8ae312a6 0x1bac3488975084e)) (q (w 0x2ec36283a102f2 0x1ecc3b984c10de2 0x235a260c505009a 0x4f407c8ae303e6) (w 0x1ecc3b983a10982 0x2ec362850507a6 0x25d4213805d009a 0xe842b486ee8743))) (q (q (w 0x2bca1d0c0bb0d8a 0x25d440286df10aa 0x16415c81790dd6 0x1306026805d027a) (w 0xf4c1d0843d0b11 0x162637589750dde 0x118c21184910729 0x11861d086e708c2)) (q (w 0xd4423087890de1 0x1f446f8a030856 0x13042c486df0ff2 0x1b1409e86f30dd6) (w 0xe8421e804d0176 0x17415c86ef07a6 0x162436f442b92ea 0x1342158773100a)))))) (q (q (q (q (q (w 0x2ec362856900ba 0xae432086ee809b 0xe8421e804d01f2 0x1022026c6e112ea) (w 0x116430f405d881a 0x73215cc40d0842 0x15dc60781cd894a 0x25ca1d0c421081a)) (q (w 0x1f62215c7d50652 0xe842158d7d08b2 0x14142bb81430cba 0x242c482840d015a) (w 0x163c49185950842 0x35f415c87d88743 0x103405685770856 0x242c2c78923120a))) (q (q (w 0x2b0215cc5950842 0x11863be813d0042 0x4e414381ed0259 0x103407c846115c2) (w 0xc04210890b082e 0x156c1b889a30572 0x23d41df8a190962 0x248c6be87d907a6)) (q (w 0x16542c780ad120a 0x35f43ec83d30862 0x165448280ad06a2 0x1d9a096c58f1246) (w 0x21ac113855f02de 0x239c252880f125a 0x14140a4812d12ce 0x23d41df841d015a)))) (q (q (q (w 0xc042c789230b2a 0x2634072412d8572 0xfc41bd87d91346 0x241420e840d015a) (w 0x248c2ca88f5077e 0x245a0f6c12d0b1e 0xf8421d87d907a6 0x7840498051001e)) (q (w 0x141401a84ff06fe 0x241420b840d015a 0x248c2ca88f5077e 0x15dc4a440358b1e) (w 0x2b43a8846b0af2 0x1654482898d0b1e 0x89a028c12d0e92 0x5ec10380250352))) (q (q (w 0x4440e387c10916 0x52408a8137026a 0x15e42bb88ed0602 0x1f6423584211216) (w 0x2b44828751019a 0x8ec20685950b1e 0x249c21d4025825a 0x15ac02887a5004a)) (q (w 0xd426980cd0fb2 0x15dc3a4898d066e 0x241420e840d015a 0x7b4096823b0742) (w 0x163c491859511ea 0x163c0568505039a 0x266a012c12d0b2a 0x15e42bb875108d6))))) (q (q (q (q (w 0x268c4c68749015a 0x23d41df802506e2 0x1654482858f1246 0x27745514025825a) (w 0x28641af807d0ab6 0xefc52587d50736 0x1442088d6280a3 0x28d419480c90d5a)) (q (w 0x23d420685770802 0x1644210890b1246 0xf4c2828179004a 0x16542c780ad120a) (w 0x24c22c83008127 0x242c482840d015a 0x24e2c785950842 0x23b2096c35d0855))) (q (q (w 0x15dc09684111ac6 0x10844858905081a 0x14140bc80250b22 0x23d404987d9015a) (w 0x4b62c789230b2a 0x107a09aca9707c1 0x5ec0c486ad0192 0x45408888e10f86)) (q (w 0x15dc2b586c50876 0x127c47f41a98b22 0x4d40d48a19039b 0x141402c82230d22) (w 0x10844858905082e 0x243409683010292 0xefc20e80930fb2 0x1ba4235892311ea)))) (q (q (q (w 0x2b401285910dd6 0x20e209ac5950b1e 0x14145cc41a98af2 0x16442ca858f015a) (w 0x2eb435641ed804a 0x2b3420480c10192 0x1a442bb87a5043e 0xd426784d303da)) (q (w 0x50c11d81a90ad6 0x23d448284211216 0x1f64486858f081a 0xc0420e89230126) (w 0x16546b18135025a 0x11ac0e680250b22 0x164437580ad0dd2 0x10442c78595004a))) (q (q (w 0x163c056850502f2 0x68412140358b2a 0x1294407892d092e 0x1f6401a835d1212) (w 0x942c881790126 0x23d4482890b077e 0x1414491840d0842 0x962ca858f015a)) (q (w 0x141449184231189 0x163c0128595015a 0x1f641a883f8806b 0xd4257890d12ce) (w 0xee4462843d13f2 0x163c05685051246 0xd648280250b2a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943669410329915281890429065996001294),(3,149742021958992351863936548954799769665553),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,599232499849341927386772070422),(18,1777793),(19,16241320050),(25,10603716638),(26,1695873),(38,524351),(40,616566985351570444133581906079),(41,4464630029828476837910),(43,40047192331988312521137636160897663115),(45,8892366591302959694000),(46,977345996164481046),(50,4058639521273291857951),(53,1040428282691068039),(65,4243016880121228550169),(68,1121515066753458342),(69,73148535410289809473003693),(70,101167351849095),(74,8855378505021028368525),(86,136905371951218),(93,516155),(95,40213568962728286106120015399418511507),(97,932332544376094855),(101,918844286824349742),(102,4243215057748501389391),(106,716156463526002742),(112,100066162573463),(114,517963990832963654),(120,73752481730198266766049433),(130,9039481125597044629596),(142,136351656632426),(144,8043618173089632895114),(145,981886983952621703),(153,896281202871910422),(170,10847144912192706764806),(172,15436726383),(173,194621209362531),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(178,14905419600110310195234),(179,38689795687284131567771695),(180,95117554827398),(181,99515601338502),(188,1982691),(190,4612167953620597694493),(191,562985691509096496),(194,9150670554525783654568),(200,8523413684433464967302),(201,100066162573335),(202,1035927981128999046),(203,70376663924798),(204,56221470790647125033336846),(207,297137347494716231541116469282),(220,10994736874783114616842),(221,10994736881380184383498),(225,102266259734699),(226,95669055742090),(227,102266125508746),(233,8080498159235068321947),(237,103915594293390),(241,1121528813870252205),(243,4612231017210057261081),(245,4095469951328608182298),(249,1089998117309702279),(250,981871590654828571),(255,1040432681274720431),(264,1116992773347082297),(273,927820696732950543),(274,4058747614811778531342),(279,11289920813158069854226),(280,2312442300355490579888528234397714),(282,15369232408),(285,13825482830),(290,1089973376620331187),(291,56826413423925238221193362),(292,16175112368),(294,8486497689284770390216),(296,563000535318773813),(297,316949224417000704401700487221),(301,75264561576132708304052391),(310,4390617856507961073690),(311,517946396499173414),(330,74960116115567355575648304),(336,9187518993483259306153),(344,100066229674123),(346,136351858475160),(347,1089966775456407598),(350,32989308665898),(351,1523798),(352,37783285704421861342175263),(353,32438948806682),(363,576496490391183385),(372,2515266397298923014271456770277404),(375,9187564032779745878220),(376,563013732679901244),(377,4058770143805837008938),(381,8043492070650799120522),(382,8892267494516890919078),(383,270248416054075421),(388,4722659249834531618863),(393,2028466290842674116885172300431366),(394,396364600662482975),(395,136355079839911),(396,297140974714950986839901093940),(407,73145768047359491278618672),(409,594267438040160716415503294478),(414,8855279415932480438384),(419,136905439715529),(422,16644964481),(425,576521231281930295),(427,562999986703556637),(428,12175328513094859710474),(429,936862535235281035),(432,69519876230419213707763783),(444,9187455916698049331334),(449,8043708257726630379551),(450,481935193277063238),(451,495439944778072078),(452,495439944778039310),(453,495439394686681102),(455,136904567079064),(457,1080966175620038714),(459,131955220668495),(465,16241401970),(466,8929061901823307538601),(469,9187564043223428407462),(472,1026937277300465809),(474,72846267066411499455242374),(475,11677450286),(480,8657911873),(481,576525628791447583),(483,9150368735829206351897),(484,8596934904364990783586),(486,9150666051479267508390),(488,86871620378763),(506,119309226336310),(507,1103503417291497651),(508,517964540790104138),(509,7637789816663504404615),(510,72543150055170422816120886),(513,396364601467912214),(514,531473140380483606),(515,8855419042364402442298),(516,531473140380385302),(517,531472590289027094),(519,1089941486219149374),(520,9187564043226314383566),(524,833234654902861853),(525,1121521666105114777),(527,4353949547791886106646),(529,9187568547375831818456),(532,114363102224523),(534,6899911046515867697290),(535,50583642390554),(536,50033282596890),(540,68915671633582329186009230),(547,32341680539510592244146190),(549,1026942225773822109),(550,2150183021712667094620374800023562),(551,125359158263965),(552,1026939476256555165),(553,121510666248348),(554,62126769504303),(555,481935743771074586),(556,4243161012903637934105),(557,72542411870109318009708570),(558,1121528813870080169),(559,824252750724522122),(562,9187564043226314096814),(566,69520134529876093897367686),(567,1884387),(568,4612167936026263920666),(569,3947959048583220944913),(570,576525628791570479),(579,65892286858086923737743382),(580,8560262142083443318919),(582,1121529914053157077),(592,1080983767805853755),(593,8892118868581959327883),(595,1121528813870358736),(601,72845455040316606268276795),(602,1080992019110232232),(603,1117020816129196200),(604,1117024664621220008),(607,38690238436165147829960747),(618,16108069036),(619,15906611372),(631,6936818046012461760659),(634,4722875446807511826479),(643,11678228543),(644,38690238431651101231513651),(648,4353954082181329248306),(650,4353949574183386759218),(652,1035927981128999055),(659,13724918087124272185396),(663,136355885498580),(664,8929264587446643253417),(666,136354877857856),(673,1080990366620901488),(677,316949224232560298457716695088),(701,136355549028477),(704,414381199000559647),(706,648586521364127759),(709,576529476142719032),(711,1966209),(713,562999986166915101),(714,2031745),(716,132506453704913),(717,98967590600790),(718,15089887040847405711394),(719,3318029),(720,14315123789751604543522),(721,14499591230488700059682),(722,14647165183078376472610),(723,14794739135668052885538),(724,64878769872943),(725,716141066470514752),(726,3285347),(729,2711851),(730,3186995),(732,783706608773414958),(733,932341341543014539),(734,711649014735487006),(735,1121529363693240532),(736,1121528813870399686),(737,15052993570294320398402),(739,1035908187906162790),(740,1089951383434608754),(741,680108420825276486),(742,1080944184179867760),(744,2434178864865468816020628893401122),(746,702641815480746012),(747,1116972981198831736),(748,80273610948714),(749,70376663924795),(752,414381198463688735),(753,16175112400),(760,810742502202146832),(769,5313225301460251009071),(785,7674777889749484298379),(800,517964540790104090),(801,1121521666105155791),(815,12483739734),(816,563012083009585200),(818,819735405792378934),(820,837749804301860922),(822,125358554357967),(823,927821796849270862),(825,98967590600828),(826,981864992377716826),(828,3948067152569081397327),(830,65892213116164768994426940),(832,9150670554527931392200),(834,4611978786491718672409),(836,1121523865262686420),(837,136351925067834),(841,2312459644815663473045342135771150),(845,9187573055923462799541),(849,131953073193023),(868,8892393607397661745211),(891,6899906538517120098367),(902,8929061902373466005673),(943,13825335360),(944,131956832059503),(945,125359158403281),(946,113813011112078),(947,134706416525492),(948,131956831797359),(949,33247747651866065744683025),(950,576496490189807633),(951,119860592762970),(952,4722875425365827190801),(954,1035947773277429850),(955,4058639516323945988113),(956,1026941126060933320),(957,16107815023),(959,9187505488733301489803),(960,70428415427167397363171462),(961,1080949679992578107),(962,12483674175),(963,932341891634348191),(965,102266795728959),(966,16644882551),(967,131956831281259),(968,1121523863249158325),(969,16644489335),(970,136354878374007),(971,8043483010668542902303),(972,2312459644815663563120083932143647),(973,102266258858047),(974,113812742217870),(975,282280554095039643588122443794),(976,4243233079294843084879),(977,9187577558973267247304),(979,1040432130981437511),(980,9150404786068245708862),(981,1121528814205984944),(982,132506990739663),(983,1044962122311065775),(984,68308736531263476317208622),(986,80273610948694),(987,819754099772031030),(988,5866722219609308495918),(989,576496490458341424),(990,571983612963129092403693600828),(991,576496490391207965),(992,80273610948732),(993,80273610948672),(994,127007620407462),(995,43525941701110664744402992),(996,508963937799643153),(997,927828394320977935),(998,594254744798683642616324030511),(999,927827290380312637),(1000,594273484366512391469937319978),(1001,576522879072960559),(1002,132505044336838),(1003,7674777880953391005831),(1004,14630789210),(1005,594267438519762566377617440797),(1007,132506654736553),(1008,16644014199),(1009,1117005969500332110),(1010,8966158051953891205255),(1011,819742004003135622),(1012,12214788160),(1013,100066162303006),(1014,136351656362041),(1015,1040432131183337622),(1016,6899875013319594303622),(1017,932341891634380959),(1018,136350046019614),(1019,4353954082180255375410),(1021,716150965162065966),(1022,842260551895662682),(1023,788217356300238987),(1024,842269348257251467),(1025,8855274911783164182555),(1026,932341340804694166),(1027,136355683164224),(1028,136351656632384),(1029,16241320000),(1030,1085494518957547718),(1031,1121528813870244013),(1032,8043492070644423024682),(1034,1121524407836917846),(1035,8080516174183870578843),(1036,842269349062525062),(1037,62871780463815627174445190),(1038,4722875425365424332817),(1039,1103448435065348152),(1040,4612231017210392862780),(1041,131951999442974),(1042,1044962120432017583),(1043,1040432130981970062),(1044,1026919683100868776),(1045,8929260079443331440723),(1046,113260301770782),(1047,85766269542459),(1048,842269348726947979),(1049,102810176348224),(1050,116009685147786),(1051,85769021038653),(1053,1085481321395232934),(1054,797207507151282201),(1055,576496490189815839),(1056,842269899086741643),(1057,932347939015483531),(1058,4058499894839288782862),(1059,8597218666330316988586),(1060,1040455772025577647),(1061,16108011631),(1062,134702658117778),(1063,644075225155715142),(1064,16711983288),(1065,842274297670262931),(1067,9187564043776405471408),(1068,16107552879),(1069,604188189753717388217981264050),(1070,4353949565386219896854),(1071,1040445877024571527),(1072,562985691710423069),(1073,74960116142588953339854878),(1074,539804425939461355639653089415),(1075,6899870504772298784910),(1076,1085469226834428073),(1077,833263249520951440),(1078,4612222010560893952029),(1079,9187568552323835166900),(1080,15906472108),(1081,8486326530506415587462),(1082,136355683680375),(1083,136353267253359),(1084,1116979576859156510),(1085,13825441903),(1086,6161744005855072501830),(1087,136346555850807),(1088,563014831989858366),(1089,1035941727305842822),(1090,1094477526070509718),(1091,563016481593065532),(1092,563012083009683516),(1093,936862532081139847),(1094,563016481593212990),(1095,4612231018861203963954),(1096,576527280475324478),(1097,563014831989858363),(1099,1121529363692978356),(1100,797207507151339580),(1101,316950432936937920507253448730),(1102,576525630670594095),(1103,571996609764109536384279568406),(1104,797207507151339576),(1105,6789226069126523510922),(1106,711652309847171095),(1108,1116994973847191595),(1110,1085492868750647503),(1111,3800425643785434161174),(1112,4353683833214512390166),(1113,66524816007216),(1114,4722659250934244638749),(1115,711635265403674654),(1116,96218677321870),(1117,18943669410329915909093241120251830303),(1118,576525630670757950),(1119,134706416476306),(1120,132505044328590),(1121,851250702679785520),(1122,132505916866767),(1123,932332543839166510),(1124,96218408665137),(1125,62568515887658852229988495),(1126,9150675063618673688638),(1127,616566683083077915697698963595),(1128,1080959577744744497),(1129,1080943079768596527),(1130,569518308882393487480571158550),(1131,981897973967880218),(1132,126458401448070),(1133,8596759261228663439377),(1135,69520134534379144305860742),(1136,837765749099577482),(1137,702630265642000443),(1138,824254950485975175),(1139,936862535503962271),(1140,35667554893689309088047126),(1141,1080963428250878096),(1143,74962293182692814099144904),(1144,133054732320879),(1146,136904500256972),(1147,4058765631409311236110),(1148,4612167953620799184925),(1149,4612231018861204095058),(1150,136351858401432),(1152,711647911733485583),(1153,837728358858350635),(1154,1056854),(1155,16644980855),(1156,9187564042676088807631),(1158,125359158419656),(1159,15436095590),(1160,4722929492202801815581),(1161,4612194984015260295197),(1162,132506990485703),(1164,4243233072696968011855),(1165,576496490391142429),(1166,8043298378478862778432),(1167,8486439136441965019275),(1169,1876097),(1170,544971293200973880),(1172,73145325262450780327764033),(1173,563012083009732682),(1174,1121528813870252208),(1175,4353827965996116664345),(1176,125358889861273),(1177,596749967542816792195078012953),(1178,4612167953620597465117),(1179,1085495068847743184),(1180,481939042305957930),(1181,113261912383542),(1182,114363102093451),(1183,75264561576132708304060583),(1184,4612203982418153283610),(1185,69521278340611848713355398),(1186,4612231017210325770269),(1187,1085494518957400233),(1188,8596714223584733315142),(1189,1035925232752582790),(1190,1103483625746530456),(1191,932332544376094859),(1192,1094475876803010707),(1194,68723839295536),(1195,6420178590514285723782),(1196,4612095881731566354463),(1197,114363102478471),(1198,4722911482202070376473),(1199,132505044336775),(1201,69822218167598691608150076),(1202,1116992773347090489),(1203,1035942277397692616),(1204,109413756493959),(1205,1035947225267167434),(1206,75264635363083714307678358),(1207,4464643538427194892313),(1208,9150675063626592550962),(1209,4353827965996116467737),(1211,4169459600052776476686),(1212,15906570445),(1213,116010826260627),(1214,1040455771153162409),(1215,1121523315976364201),(1216,1044962122311254216),(1217,1040455772629491847),(1218,409860555399315487),(1219,680108420758126662),(1220,1121530463808970968),(1221,3948013091778883608607),(1222,1035941172315086919),(1223,391843957598109727),(1224,1121496924475826311),(1225,616559428347311871236395253830),(1227,68175828475979),(1230,1121530461929537689),(1231,130305953980587),(1233,1121528814205984976),(1234,4612194984015260254237),(1235,576496490122706969),(1237,36574359866792833389576223),(1238,4612194984015730270287),(1240,1085463728604979342),(1241,981899081869263046),(1244,52896777140706607834316860),(1246,932356186828841099),(1248,6752292044734167334958),(1249,792729753094414482),(1250,1085481321395208337),(1251,1121528813668868272),(1252,6752183903911110189082),(1253,1103498469489172659),(1255,72846488431799445993537592),(1256,127008761258150),(1257,981886983818403975),(1259,4612231017211802509372),(1260,102816014876718),(1261,9187564043226314293448),(1264,4722659249833927499793),(1266,6530723924975274524776),(1267,1094477526137757862),(1268,72541969292404120854446136),(1270,8560329705972183711912),(1271,8929061901822569136274),(1272,8929264565456209174663),(1273,9187564032779745624237),(1274,1121523315976560841),(1275,1044962122311344334),(1276,75264561580636860640370904),(1277,1121529364297220297),(1278,819740898450972726),(1279,1067478468093370536),(1281,842273746773524627),(1282,1121529912375042229),(1284,1121523315305275561),(1285,117109666349102),(1286,73148904457762373859926175),(1287,119310837670039),(1288,132506990280785),(1289,1044962122311000233),(1290,100063007858742),(1292,132506722107595),(1293,1085495067505270953),(1294,824256599015235647),(1295,133606837706953),(1296,4612203982418153299997),(1298,132505111461993),(1299,66499000698578623949652111),(1301,1040455772629557383),(1302,1044962121035997319),(1303,1121523315305160857),(1304,100067437764751),(1305,1121530463137489065),(1306,517963990832963606),(1309,562985691509022737),(1310,1085463729074946190),(1311,932356186829086859),(1312,132505044336782),(1313,837766299459616934),(1314,131953610055734),(1315,119861331779730),(1316,8486322025257252274310),(1317,936862535235526815),(1318,8892371089404827590823),(1319,981898531508961418),(1320,797207507151323192),(1321,1040445325188653191),(1323,1040428282691272873),(1324,9150566947543755718703),(1325,136349106495504),(1326,4722897966455654572094),(1327,4612194984014522097681),(1328,1089970077414260850),(1330,133056410730662),(1331,6789226074074862731402),(1332,132506721845420),(1333,8412526042313250930856),(1334,576496490458308633),(1337,98416425255046),(1338,986403780873633931),(1339,8043712770123626700938),(1340,35667554925223303646330918),(1341,837765749099683982),(1342,38688024583653332013522969),(1343,563012080190840849),(1344,66499000698578074529382538),(1345,517963990765748250),(1346,1040432681274695830),(1347,6161743979463571816470),(1348,788210208669253766),(1349,1085495065357689003),(1350,837768498281513018),(1352,8596714223584733315110),(1353,936862535705018507),(1354,127008760782983),(1356,824246153117778006),(1357,100065759912075),(1359,8892312542059915460743),(1360,824257148771033226),(1361,828762947891486858),(1363,1121528813870399654),(1366,4722659250934311673873),(1367,8043712753078981705863),(1369,4243246592293017018410),(1370,75263676006304287393652892),(1372,8043712773423704948874),(1376,128108541304966),(1377,810742502202261534),(1378,842269348727054478),(1379,1121521114201645228),(1382,98967590600768),(1383,6899893027719043416128),(1386,842260551761551502),(1387,981843547941068864),(1388,96768768655499),(1389,16307978298),(1395,66497856824778177679360139),(1396,1040455772562309254),(1398,101716571013289),(1399,127008760971335),(1400,136355684065397),(1402,32342566113845914739662862),(1403,121510666330258),(1404,788217356300238983),(1407,3712121717019055393730459348320342),(1408,1085495068847669424),(1409,569518312166184187614867832966),(1410,6752296548333794738314),(1411,6862977016624879583367),(1412,12483739711),(1413,824256600088952967),(1414,9187577554024525258919),(1416,842273747109200022),(1418,124806650757288),(1419,100067235774527),(1420,56826413423925238221193367),(1421,100066027626524),(1422,15504023758),(1423,119858981978175),(1424,12214829119),(1425,98967590600810),(1426,131957033476281),(1428,1040455770549117063),(1429,127558852501670),(1430,96768768532615),(1431,1026919682631098536),(1433,6789226075725338370219),(1434,833252802750767134),(1435,932341341542989959),(1436,102266997956777),(1437,16175128777),(1438,1085492869287575764),(1439,35667554911710304935796786),(1440,927840490828922958),(1441,1080983764786307162),(1443,32989308600346),(1444,1121523315976298665),(1445,113813010899089),(1446,69521389070620839036649606),(1447,1116994972370542650),(1448,1117024664621293736),(1450,128104850071694),(1451,73146875099735434166681735),(1452,6752314571529672384654),(1453,981898531710288010),(1454,136905372336297),(1455,70428415436174596618125454),(1456,38689795687284129957158929),(1458,842269899086880907),(1459,292188609947429303471884066854),(1460,3948013104425213616154),(1461,842264950210781318),(1463,15435948079),(1464,12214517823),(1465,562982392370028573),(1468,563013731270271036),(1470,414381199336292426),(1472,517972787932479526),(1473,8892375604000107913361),(1475,4612231017210325729309),(1476,128106460790951),(1477,981870484633411611),(1478,1067455378080784550),(1481,601694174053664785228046057536),(1483,8523413690482456576143),(1485,16308191296),(1486,75264635363083714307678375),(1487,932341339932188702),(1488,9187527987483609186358),(1489,1094475325906346131),(1490,73448995838140904985714752),(1491,4169459615447818698794),(1493,828762948898177171),(1494,1121523862846480534),(1495,564555066033151200969620537478),(1496,6789226075725204021383),(1497,1116991675178483832),(1498,508965587134185520),(1500,74962256293718160435437736),(1501,1080961228892078239),(1502,9150675063626660118694),(1503,66528306159702),(1504,133049028091990),(1507,569514986439516566874164904070),(1508,8412557571359201657000),(1509,1026919682631073959),(1511,134706416476340),(1512,1040455771018895529),(1513,9150566931049000927325),(1514,8929206002164486258781),(1516,391858252256108566),(1518,4612194984015327404061),(1522,4058499894839288782865),(1523,569508637365048019613859307578),(1525,5829680092879352365086),(1527,8486484121854260568154),(1529,4612194984014454988817),(1531,83566574952471),(1533,517946396499173398),(1534,837769589873303595),(1536,711654509138894875),(1538,3947895998188370518033),(1539,1116991675178483831),(1540,1035926881885814886),(1541,1085495067438088337),(1542,4058639521273291726862),(1544,32989308665882),(1545,6789226074074862772362),(1547,136355885498585),(1548,4722659247634904244241),(1549,10603733055),(1550,16241319991),(1551,16711983320),(1552,131951059410991),(1553,58278076153904),(1554,13825335343),(1555,7637740263871517638790),(1557,6899911046515935010975),(1558,463918595744325646),(1560,6863017558368784269427),(1561,74962256293718159898493070),(1562,1040445877024596103),(1563,932341891634380939),(1564,1040455772562309263),(1565,986402681496125579),(1566,1085487920612253835),(1567,15436529783),(1568,4612095881731566288927),(1569,97315168198715),(1571,1121530463808970936),(1572,797205857883873336),(1573,113259899117592),(1574,136905573728409),(1576,68723839295544),(1577,9187564043776405405867),(1578,4219048243263650201884672379043865),(1579,4612222008912633413674),(1580,1085466478122491990),(1582,562985691710447672),(1583,131955220668463),(1584,563016478237351991),(1585,9187573055923462897873),(1587,126458535731405),(1588,96768768688167),(1592,15435948118),(1593,1026941675816779983),(1594,355820107844632593),(1595,4722875425365692997649),(1596,563012080190840879),(1597,101713214709819),(1598,828762946549137542),(1599,7449788463),(1600,927820692370874383),(1601,4612203964823819771933),(1602,33249408052505077646352398),(1605,14765654105),(1606,132506722099376),(1607,1040432681274704047),(1608,6752197464743073595422),(1609,6752197464743073595478),(1610,1080949679992610877),(1611,8855419025868774957083),(1612,133051376918556),(1613,2434136757675242934504849286643736),(1617,1116992773615968284),(1618,1121528813870317752),(1619,981884780364947479),(1620,6863008500583537827867),(1621,1117025762320244814),(1623,75263602219316446341030067),(1624,1121529912375025817),(1625,38689869460740280534294590),(1626,6973711525362110013470),(1627,9150512902143969075257),(1628,74960116241692341310070841),(1629,810742502202245148),(1630,16242229367),(1631,576496490458251311),(1632,1117019162029252638),(1633,1080962878159519856),(1634,9187573055923462537397),(1635,4243233078744013488178),(1637,1121529913448792245),(1639,1026919682966642856),(1640,819742001586921502),(1641,126456051982451),(1642,1116994970222714923),(1643,614084150665624593343284109374),(1644,1117012566570098778),(1645,1080966172666880043),(1646,136351656673399),(1647,7600896314764337471503),(1649,126451824091242),(1650,1116994974384054330),(1651,136353267245134),(1652,981883686357368922),(1653,126458467901530),(1654,15436054647),(1655,136354072551514),(1656,136349911801884),(1657,136355548946544),(1658,8322408495),(1659,136355684073591),(1661,8117553796212875042955),(1662,1116971880411979792),(1664,1117025764601946224),(1665,1090003066655006832),(1667,72541305124040277894774815),(1669,86869405491230),(1670,15436013674),(1671,131956831346800),(1672,8523224525001234464906),(1674,4612231018861271253048),(1675,133048558280751),(1676,83570333179928),(1677,4612194984014454841361),(1679,8043618171438351753274),(1680,8117553800061904306330),(1682,69823878815969223959216296),(1683,83571004751961),(1684,842273747645841542),(1685,133056342933615),(1686,15436054639),(1687,1094499516370313382),(1688,8966158076143683952815),(1689,126456320352314),(1690,126458467835994),(1691,62569364289242712597422128),(1692,1085494519091929307),(1694,1085468127255666827),(1695,842273746773598355),(1697,4868241350068433632791428345151600),(1698,8929174493463661822102),(1699,6899798441129537486876),(1700,136354878414967),(1702,9150427321111833264248),(1704,15435948096),(1706,1035908187906162799),(1707,74962293182698311858643142),(1708,4722911482202070458393),(1709,1085468127255675049),(1710,824254949747777674),(1711,7527185909015792271510),(1712,292766414190911514),(1714,8892357580805170086086),(1715,2312442299146564760276648040136722),(1716,126454441304094),(1717,1035941724151701638),(1719,453131393819343980141442719770),(1722,120408805597319),(1723,4422077857296362573309615776284807),(1728,72541378996592112881328158),(1729,68916741648332389744836752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e84049c3c10dd5 0x8ec4828937093e 0x119c4fc890f006a 0x9405685051246) (w 0x2eba064c5950b1e 0x243a096c011001a 0x163c194832d0b82 0xd411d89050b2a)) (q (w 0x14140bc8389026b 0x8ec2bc8595015a 0xd42c783cb0446 0x28f20d4c0c9073e) (w 0x164096821b1516 0x15e42b58b390712 0xedc09a839f0476 0x2b428281790352))) (q (q (w 0x1574296857d006a 0x3242cc8595004a 0x1f620d4c9230b1e 0xe7c11d81a9070a) (w 0x3242828179026a 0x163c0568093006a 0x15e42bb89490b2a 0x276c487846b026a)) (q (w 0x3241e2850502f2 0x163c0568093006a 0x243c23589930b2a 0x15e42bb813513b6) (w 0x3241e28035004a 0x163c056850502f2 0x2cba012c0930b2a 0x286a01ac2af055a)))) (q (q (q (w 0x2d1a049c5650962 0x842056c1d503a2 0x18c1c340c992ca 0x6a61488bfa826b) (w 0x65a0e6c1010861 0xfe436541d196de 0x1dc61d41d58dae 0x84660d804c83db)) (q (w 0x293a111c025032d 0x2455c423b8012 0x26041a084948487 0xae6149898e855f) (w 0xc3a180ccb70dbd 0x16cc0dc43378a96 0x8440cb41b986b2 0x15921bfc02506f7))) (q (q (w 0x21921d0c287141e 0x12a428043c180fe 0xfc612e8790878b 0x307219cc01d0671) (w 0x100632f86b10ad2 0x10ae2ae894d0ac9 0xbc2230c4d9032d 0x10040cb42f18a46)) (q (w 0x80c28c820088c7 0x118e58b84628917 0x1c4a260c18d166d 0x10040128b7108c2) (w 0x14041c8849889a7 0x12a40c18519840a 0xce22a5c59b18b2 0xf1410284990682))))) (q (q (q (q (w 0x1b8219cc4a90306 0x5cc5348025107a 0x6f41c882028683 0x125462c854b125a) (w 0x183a1e2c719094a 0x27dc1e282ad0682 0x1c64252855f1312 0x27ec1e289da855b)) (q (w 0x98638c855904c2 0xd0650c8a310731 0xfcc0b988ad14d2 0x98465289f70ece) (w 0x1c3c358865f055a 0x1c5438c84a5092e 0x22cc370426189a6 0xf1635882ad8412))) (q (q (w 0x151c20087ed0a9d 0x152e38d858d07e7 0x140424a8391055d 0x1c54101854b093e) (w 0xab635882ad09a6 0xf14534849f07e5 0x16345e082ad037a 0x134c38a865f04c2)) (q (w 0x31c40cb42618e36 0x984200802516e2 0xa4c492426182f2 0x31fc1308462855b) (w 0x65a130c2610d2e 0x9413043c589ca 0xbca130c65f0ad2 0x16b42db43f389c6)))) (q (q (q (w 0x15d425e842e8803 0xbb41758a6a88c7 0xff61fe86ac89a7 0x65a2a5ca7f0d59) (w 0xca4642458989ce 0x5c079802a8b1b 0x126c1cd81a3011e 0x12ac1988565069e)) (q (w 0x306c45a4017883a 0x212c0cb402b8262 0x330c12e8282811f 0x3ce0c087351792) (w 0xcf410884190505 0x1bb43ab8189058a 0x3ce07982ed0c72 0x1c8a0d1cd03011d))) (q (q (w 0x1642b5870315ea 0x84409e88050e2a 0x3cc2b4874b0346 0x3ce0c58743004a) (w 0xb4c13b8d430421 0x68e0798189037a 0xb4c0fe813d0421 0x60439a81a31792)) (q (w 0xa9446641a381e6 0x1cd45e48cc30506 0x9dc12d8970858b 0xb140de82d30456) (w 0x6042b4884b0346 0x1732079c0f30316 0x23a0d1c1070216 0x62c681825b804a)))))) (q (q (q (q (q (w 0x220437642778ad2 0xcf41088276858b 0xa1c079c18901e6 0x2bb40ef8cc284ef) (w 0x1bb21a7c25d0402 0xa2c1008209061e 0x9407981c104ee 0x106440082108833)) (q (w 0x1d0c28a874a8833 0x8f42e6807b104e 0xf4c2c184190456 0x1d4c38a856b0e46) (w 0x3cc14480f3110a 0xb2c57c85cc8a2b 0x14541448419047a 0x65a28ac0f30422))) (q (q (w 0x1cd421c807f0ef6 0x8f42e682330a2a 0x340413b80250832 0x209a2c7c0f3110a) (w 0x340c0cb4595952a 0x22140bc877b0b2a 0x6f459b80250a2a 0x9dc2c782a91986)) (q (w 0x106411e85cd0466 0xa9c661427781e6 0x9dc14444198546 0x2d942e640f381e6) (w 0x9de07980db01ba 0x9dc2b48d0106fd 0x25bc38a4515834e 0x15fc425849b0652)))) (q (q (q (w 0x6b413b86570a2a 0x3cc13d8cc3034e 0x9de3aa84190c32 0x10662b48bbd1095) (w 0x2b6410380670451 0x9ec20c40678382 0x106613b816f01e6 0x9406d8cf306f5)) (q (w 0xec169437b81e6 0x641bd816b0382 0xdee12e80f304f2 0xdfa033c16f00cd) (w 0x19c103845f19e6 0x9ec13b841906f6 0xaa4661406781e6 0xbea033c067054a))) (q (q (w 0xb4c09d81a30076 0x15ac21c834f11ca 0x3cc13c827b0e6a 0x19e03381bd02e6) (w 0x212c169833d06fd 0x2394103882704fa 0x84445e413b81e6 0x4ec03c80750e06)) (q (w 0x239403384ef0b9a 0xdfa09dc74b01e6 0x18e213bc0671856 0x77c66182eb170e) (w 0x62c0c0884b04ee 0x4ec16a82c70502 0xd343a98d010e46 0x19c2b4856b0eae))))) (q (q (q (q (w 0x7f445142778eaa 0xbee07981c100ce 0x2f441a6c84b06fd 0x1cd410282811792) (w 0x34040e0845f037a 0x3cc033856902f2 0xd3217dc27705f6 0x70422f82fb0316)) (q (w 0x9dc07985691a02 0xa0419a8a7284ef 0x1dec425818b093a 0x15a40338179032e) (w 0x14f4012821101e6 0x304c2b487530e2a 0x2e7217dc06701e6 0x9f4169893f04ca))) (q (q (w 0x15a413b806701e6 0x1d44138009067a 0x1d410382fb0382 0xd32079c2fb0382) (w 0x1dec47b42779a06 0x1e419487230e06 0x209c24e856b00b2 0x7043a5817904ee)) (q (w 0x19c4f380f305f6 0x340c45e874a80cf 0xbec03c85690e06 0x84401280670316) (w 0x210417d427781e6 0x9416a889904ee 0x3ce07982110dda 0x3cc2b48d030275)))) (q (q (q (w 0x62c17d81c1004a 0x110c31b406780ce 0x329c32740f38ea2 0x1b1209dc0e50812) (w 0x192213bc6d90526 0xbee1088025061e 0x1b521a6c537032d 0xaf21a7c7230202)) (q (w 0x87c52b437b897e 0x10e620a892e8833 0x12fe30d8a7d0c75 0x65a28ac0cf0815) (w 0xa4c06a458f91e2 0x16b606c8c9281ab 0x2b622d9c56710b5 0x8cc11f88970356))) (q (q (w 0x32ba2dbc27d04f2 0x225c25a831d0696 0x20a21a5c233047e 0x356c10084b58436) (w 0x22c1a545c18466 0x1704119823f1052 0x9f40e0827910a2 0x81a045c0790b6e)) (q (w 0x1624329434b859a 0x16de1088025197a 0x1c5232fc2110fa1 0x13c401386b18a7a) (w 0xf0c2db4767832e 0x1be21e1c025197a 0x1c1438086ff167e 0x15822dbccbd0df6))))))) (q (q (q (q (q (q (w 0x1dce5e783e107d2 0x9a3bec20f0cc1 0x293c2db47898a7a 0xf0e0bc849d0786) (w 0xeda3c8c789032d 0x8ac2b5834b0786 0x9e4010808d04fa 0x8fc69480dd0422)) (q (w 0xf0e0e085c0811b 0x1e8639285110e41 0xedc5b78cbd06fd 0x8fc119886f0422) (w 0x23413c88510786 0x28d434c47a584fa 0x1323d9c6a50d2e 0x20ac20242f785ee))) (q (q (w 0x220437045898b12 0xbdc2db85890e36 0x29d402881590f66 0x10340128cbd064e) (w 0x44c060822b082e 0xf0c257823d0ee6 0x1e940048ac104fa 0x21bc4288897011a)) (q (w 0x14611f82790466 0x5642c4c2f7032d 0xfdc4e588c51416 0x32f401280510ac2) (w 0xf0c119823f10de 0x23413e827910a2 0xf0e012858880a3 0xf0a1fbc0771061)))) (q (q (q (w 0x1ecc65e80511096 0x30413e808d07ee 0x1dc1cd4589847e 0x13d416287568b6f) (w 0x127c56085b7073e 0xbdc0a485651842 0x2340048279004a 0x8fc65e80511096)) (q (w 0x16da162c589081a 0x282c2b2866d1582 0xb141db869d0afa 0x2413c8589081a) (w 0xb1613e808d07ee 0x1c2a2c4c7890785 0x1b8438d862f1226 0x282c2c488150e26))) (q (q (w 0x8fc13c85611396 0x1dfc012805110b2 0x120c1fb80770286 0x8fc0bc849708fa) (w 0xb16046827d058a 0x16260e08075040d 0x16de3a28a350e3d 0x1dce46a8a350df5)) (q (w 0x1dcc00ac0150e49 0x1be43e485ec8ee7 0x1444388477f8dc2 0x144665e87170e26) (w 0x144e28983d30f41 0x32f428885b7002a 0xe8420685230936 0x17ca00ac5650abe))))) (q (q (q (q (w 0x1ba43a186ff0f92 0x8ac29185128743 0x1dca288c23f0f12 0x1e242888561081a) (w 0x9f400a849f0742 0x9e402882c50292 0xe86115823f0182 0x1c143a989290ddd)) (q (w 0x5424f81490742 0x9e413e8051058a 0x2ba4115823f0182 0x23416281790012) (w 0x1c521d0c23f04fa 0x5424f83a10efe 0x8fc11582c50292 0x14413e82790182))) (q (q (w 0x7045ac40158ad6 0x22e046808b011a 0xb163768c950619 0x1c5438984d10ecd) (w 0x30841e187890e36 0x37c0a88211004a 0x234004823d10b2 0x8fc44b849f00a2)) (q (w 0x22c1db823304f2 0xf0a028c0150422 0x5640cb408b984a 0x9e61a88592811b) (w 0x215a1d0c3d3198d 0x258c32b8511894a 0x144e18682090fd6 0x169c33f89630cc5)))) (q (q (q (w 0x148c2938c470b9e 0x15d40eb83e708f2 0x4ac094886d04a2 0x14f42a2851301fa) (w 0x67414584430a6e 0x144e43082e7061a 0x82c2dbc3e70ba1 0xedc094886d04a2)) (q (w 0x1cec34380fd191e 0x1514289865b0d82 0xa2c22185370a7a 0xb9c186819d0412) (w 0x75c2db420b90c2 0x4a443682510aea 0x194c39580fd0256 0xc340ce820b0cee))) (q (q (w 0x150429e82e710c2 0x3aa105c4430a6e 0x103430580c50052 0x311c4c4828b0556) (w 0x169c37584d10dda 0x148c29383190b9e 0x75c1b583e704aa 0x4ac09485750ae6)) (q (w 0x19ac3788443004a 0xa607e86e50dba 0x1ba401482df15b5 0x9410586ad0c92) (w 0x14f43c485450422 0x1662014c5370a82 0x1bb44d1848d0dce 0x1e2437584cf09a2)))))) (q (q (q (q (q (w 0x150437485370de2 0x75e2bf84ca81d7 0xc02f814f0bd1 0xe2a2853d0a82) (w 0x190c1dc8a090451 0x1b7c5a587650c46 0x6fc02281d706aa 0x209c4708205035e)) (q (w 0x14dc37886eb0dce 0x1ba42a286ad0316 0x100411741d78a82 0xb0c62b82dd02b6) (w 0x150429e8545168e 0xe7c00b844e82b7 0x77c0f08661025e 0x56c0d782010412))) (q (q (w 0xa94009880f0dda 0xa0404f80a50552 0x1f0c04c82410fde 0x1bc43c4807f00f2) (w 0x1ab40c586e70a6e 0x56e2a086e90a8a 0x235c1aa83ff0715 0x75c02c815b0dbe)) (q (w 0xaec08080030d22 0x2b6c37584270afe 0x844315864901d6 0x78a001c0290f12) (w 0x67a075c17518c6 0x1df4278815b867e 0x55400081bb09a2 0x168c2d285af0b62)))) (q (q (q (w 0x7c442282e10336 0x610784550fa6 0x2c520aac5690f11 0x2b1c0c3848f1996) (w 0x1aaa0cfcac71a5e 0x323a0ddc5450502 0x59c1db41d793ca 0x1aac2bf849f03ae)) (q (w 0x157c2a086d10a8a 0x14dc36c8c470daa 0x1b5426885410da2 0x1b640dd851b188e) (w 0x1b443c486d30a6e 0x1dc42f341678a82 0xa2c25286d5029e 0x53c40e85e68377))) (q (q (w 0x59c14580eb0daa 0x191c0018211004a 0x18a429b86d9033e 0x1aac2a086d10052) (w 0x59e3c481550a8a 0x1641cd839f0ef9 0x15042a2857f0002 0xedc36685370cce)) (q (w 0x75c4d686c683af 0x75e36984690c8e 0x124c0eb80eb0da9 0x67c0e481670316) (w 0xc3c48211004a 0x150436885450d56 0x59e0aa85370db2 0x2a320cfc2a51989))))) (q (q (q (q (w 0x75e4a3819f01d6 0x53c2f3805f0001 0x1b3433386470afe 0x14dc36c81d70daa) (w 0x1b443d783b70f12 0x82e2a286ab0a82 0x1ebc29b81bb0db1 0x151435585410da2)) (q (w 0x29cc03c88268377 0x323c542828103b2 0x62c24e83350376 0x150436885450d56) (w 0x14ac2d98a048377 0x6ec54682a5046e 0x14dc36c897f0f12 0x150436885450d56))) (q (q (w 0x14ac42d8a048377 0x1592128c2a5046e 0x2a3212ac2ab0842 0x1b44105897f0392) (w 0x14dc36c82510a82 0x1e2421385450d56 0x83c2bf84f08417 0x134436942c38daa)) (q (w 0xb0c0dd83b685bb 0x127c0eb86d505ba 0x1b642a086d10416 0x1e242a286ab0a6e) (w 0x2454a88e08377 0x2161c18b15d2 0x6ec16183b719be 0x82c2568a8d0392)))) (q (q (q (w 0x59c0eb86d504a2 0x191c33386d90d9a 0x55435586d10c52 0x15142bf8211004a) (w 0x109c29b85410f12 0xd62000c0030052 0x104c26184030656 0x110429385c30ae2)) (q (w 0xf542c08431087e 0x1e7c2e285d3000a 0xb5c0ce81cb0b3a 0x15dc062858b12aa) (w 0x40429b853d0a8a 0x67464d400585b6 0x15c42c58955015a 0x19dc29b85450aee))) (q (q (w 0x148c16d85410e56 0x1430a82ab189a 0x19dc61f878d168e 0xb6c080872b0dea) (w 0x40460885410dd2 0x194c2a086e905b6 0xbd402640058a82 0x59e2b58a4e815b)) (q (w 0x8144218b2d02b9 0xb24101419d8102 0x43c1e08a888377 0xca442e41c9822e) (w 0x16e44638d7683af 0x45c089810f1382 0xcc34680bb0d1e 0x1f446f88c68417)))))))) (q (q (q (q (q (q (q (w 0x19b455a407d827a 0x282c06581430d4e 0x1a9434e857d00a6 0x3042b586990ad2) (w 0xd7c06b86050d2e 0x270406d88c71106 0x2ec347807d01ba 0x18141e38a3480fb)) (q (w 0x30406b80150d2e 0x1a3c11e8161129e 0x15f46ac40158176 0x2fa15bc2b7009a) (w 0x1a9c15285071416 0x181434b857d056e 0x28744a782830b72 0x1a6403e81f3002a))) (q (q (w 0x1a3c2b486a50ad6 0x19b454942c38176 0x27d434e8a0b0196 0x270446382b70d4e) (w 0x287430282c301b6 0x1f40f980150d2e 0x15ac35281790d32 0x2ec347857d0ad2)) (q (w 0xcc34686950416 0x15a435f4015815a 0x5617b801480fb 0x32e16981db0451) (w 0x82e1dc8bdd0d79 0xd4415bc3f904c1 0x189c221820b11ce 0x1b0c35981430d5a)))) (q (q (q (w 0x1aec2b4856b0d7e 0xcc05d86ab0d5e 0x119a105c015015a 0x188c161c4530686) (w 0x109c5258081160a 0x201407c842e85af 0x239c1a8812505ae 0x2cdc165828885af)) (q (w 0xb7640287fd0312 0xb7447081d30d95 0x20405d8805127a 0x188c0f682c283a7) (w 0x20416b81d3160a 0x2012161ca4b024a 0xb5e0408b05178e 0xb2c11481a71761))) (q (q (w 0x2cdc10288e1037a 0x20458288050312 0xb5c05587ee85bb 0x2c1440282dd1512) (w 0x1f6c36942d78102 0xb860ed82d285bb 0xfdc45c827d0195 0x20040ce81130382)) (q (w 0xb5c00782dd0197 0x82c05d82c30772 0x13400a80330102 0x3c04080ca833b) (w 0x1b4c52f86d48197 0xe7c1dc80cb0bce 0xcc10580150176 0x231406542c3809a))))) (q (q (q (q (w 0x7b441386cb11b2 0x241618a4b0852 0xcc040820b0176 0x74a0f6c43d002a) (w 0x7b458282d70772 0x5401980810416 0x247a0cec19d0886 0x209c1dc83b51182)) (q (w 0x18a4065c1c10196 0x2ec06e8b050286 0x82c0ce80330102 0x62456241d3802a) (w 0x200408785d503db 0x74c40281430c52 0xcc04080bb033a 0x20120cec0150416))) (q (q (w 0x2ec36d80810392 0x72440086da8393 0x23d42b241c98176 0x32c05d86da83a7) (w 0x6740e480dd160a 0x5401980810416 0x6760048d6a8197 0x72602088271ad5)) (q (w 0x32e01981490195 0x1b1c08781ed1511 0xcc00a820b0176 0x7b6019813d0196) (w 0x244c3818a9109f9 0x2d0438486fb03ca 0x15ac235862d009a 0xb4c38284d304ba)))) (q (q (q (w 0x6040fd81fd0ad2 0x1bf42c3858302f6 0x1b1c00a87010416 0x1bfc14480cb0176) (w 0x43c11e88530fde 0x1b1c0f6807b0cde 0x5401980bb0196 0x5401988010416)) (q (w 0x79605d80cb0d8e 0x1fec05d88310d8d 0x79406e80db0cde 0xcc00a81e90416) (w 0x158438341ed8196 0x99451a840d082a 0x15ac0ed86fb1682 0x60413e827b05a6))) (q (q (w 0x7042b4870503da 0x19bc30687fb0226 0x30406e80db01ae 0x32c36386f903ca) (w 0xcc00a81e90416 0x4c410840158176 0x32e0cb8015802a 0x79653581811485)) (q (w 0x150467580050e91 0xe741b6839a800b 0x82e0da870083db 0xa1a13eca190731) (w 0x1402028c28100a2 0x37409e42c38962 0x11fc4ff42d780f6 0xc661ad881a85bb)))))) (q (q (q (q (q (w 0xe5a195c0c10809 0x364648433f8702 0xd660898d468687 0x271a00bc3b3002d) (w 0x165c3e9431f863e 0xdae0df84a286b7 0x25da032c4eb00c9 0x14cc447436d89ba)) (q (w 0xe5e2a285148717 0x259a1dac5e3126d 0x307c21143c1923e 0xf565b58210878f) (w 0x7c21f3c8af0029 0xc0c13941f1860a 0x100605d84468607 0x1daa201c53d032d))) (q (q (w 0x55c2264305860a 0x104e05d822282af 0x197a211c53d0811 0xec0e4443f98be) (w 0x72600483188077 0x2c0a18ccb690029 0x165c4b144418102 0xdee2bc837a888f)) (q (w 0xb1219cc21f0671 0x943d442c5804a 0x1e2738006889b 0x1ef2229c0bb1add) (w 0x1c41cc448f8176 0x9418640718776 0x236217cc2f90927 0x5cc43744a38042)))) (q (q (q (w 0x144e29984388a0f 0x4ea01dc0090075 0x134226413b8a7a 0x145610482f8889b) (w 0x1912293c20d0609 0xf3c1cb455f916e 0x10c428689388ae7 0x15e60be874e8a1b)) (q (w 0x193c32d83d30715 0x16062c2865c8717 0x19322c2c0630bed 0x1b422c5c6530a82) (w 0x1b6a2cbc541000a 0x19743a887291176 0xa7c36c459d8e12 0x6ac52b45a38c12))) (q (q (w 0x1f2c0f845a59426 0x3c04241f19842 0x265c39445a78016 0xcde10b83368b5f) (w 0x1aaa2afc55f0cb5 0xa4c3aa427784ee 0x88a2d8c6bd0dda 0x85c2ef45b38a72)) (q (w 0x16e632485b78cae 0x328a2e1c9390da5 0xb9c36d45c590c2 0x187a2e7c82f0c52) (w 0x87c25a45d198aa 0x1c1c2738746896b 0x178e46582068ba7 0x10a2302c1330fa9))))) (q (q (q (q (w 0x134111460d8772 0x19ae2b588e08cbf 0x19de37684db0dd1 0x1d6a33fc0ef1009) (w 0x87c161468d97aa 0x180414f865a8587 0x1a565ee86208d1f 0x81a34ec1af1271)) (q (w 0x35a444046a7831a 0xce019865d0c92 0x1de236ec4e90785 0x41432e46e59212) (w 0x15dc21e84ab0aba 0x1a5432e41058caa 0x192421e8651089e 0x1a5420e81048d2b))) (q (q (w 0x195c2c587f50caa 0x1a56012830a820b 0x1b4a37ac2ab1899 0x65a382c6d509b2) (w 0x3004314472b99ee 0x1d0e5c586cb01fa 0x1d9e31682d90dbd 0x24ca3b5c4211949)) (q (w 0xa443714771882a 0x138c59147738c22 0x1df665486b28ef3 0x18023bfc3a916c1) (w 0x1bb23d0c65b082a 0x14144fd47a58f9a 0x17a416d85fc8f53 0x1ecc2b485e68f67)))) (q (q (q (w 0x1eac1bb892c8f67 0x160c2bb8aac8f7b 0x12e1b4804a8aef 0xda6369846b0da1) (w 0x81c52480230475 0x1d7c0cb423b8102 0xeec1dc8c208f93 0x1f4601288908f9b)) (q (w 0x1d223e9c6f1009a 0x1c4400a83d311f2 0x15a43a281430c6a 0x2ec36882110e82) (w 0x1d142b5871e8e8b 0x65a3a2c0bb0da2 0x147c14447d99aa2 0x1f6e19a818f093a))) (q (q (w 0xe740f6856706cd 0x1ba419a87db0032 0x1f0c370880b0a82 0x32e1c080ca8fb7) (w 0x1f76012889d0dd5 0xfec1db47eb8d8a 0x1f0c1c080150fd6 0x1fb606e80c28fd7)) (q (w 0x540bc8a2b0fb1 0x1fac2b480250702 0x32f23ecc7c30fb6 0x7ca3edc56903e6) (w 0x540e841f38ad2 0xe0400a83b7004a 0x7ce0f987db03a3 0x293c010834b0511))))))) (q (q (q (q (q (q (w 0x240f9807f0312 0x6b45e441f38ad6 0xd2e23e82870512 0x256a3edc56902f1) (w 0x1d221bac37506de 0x343c2a086d118f2 0xf0c1db47eb857e 0x1fee2528a2c8ff3)) (q (w 0x204e515856702f1 0x2f446888c3025d 0x544b68285046e 0x48c3ec80250702) (w 0xdd420b881303e6 0x1fec5928d1102a6 0x155437a800b0012 0x190c4ad8373186a))) (q (q (w 0x28b423e818f11ea 0x11f4321885f0032 0xdd44d940bd945a 0x1fc4f4412388ce) (w 0xd9c2b0839d0516 0xeec33683ad0a52 0xe0400a80bd0246 0x28b423e8335004a)) (q (w 0x204c004800b0fb2 0x2f651581790ff6 0xaac626884d1321 0x2c42641238016) (w 0x155633687d6831f 0x155400c801b0509 0x6e2948481031e 0x1b603684891b05)))) (q (q (q (w 0x63e0048b5b0499 0x63a126c5970ff1 0x15642ab846700da 0x1204294866d0036) (w 0x93200dc123017a 0x156c4708a190ed2 0x256c233802312d2 0xe0400a818f0736)) (q (w 0x19b415f8009017a 0x2f45b7824c80db 0x1b403f83b7057e 0x1e8a036c381002a) (w 0xc741908417153e 0x6c05e800900da 0x214463d86728037 0x5dc0b881750d9e))) (q (q (w 0x2400587d90036 0x1b605e8d2a8037 0x257c1ce807f0ed1 0x2a0c20583510652) (w 0x65c15f806d07a6 0x5405e8cbd004a 0xd444af406d8702 0x186c26d8a830c32)) (q (w 0x65c03680c50c2a 0xafc0128381002a 0x2d5a036c0bd197a 0x404036418f8016) (w 0x93600483fa80db 0xedc05e8cbd0785 0xe0400a801b049a 0x194c036871e87f7))))) (q (q (q (q (w 0x1b6091801b017a 0xedc03684e907f5 0x1b61c08015049a 0x32f403686dd0da1) (w 0x6c12683b7017a 0x1fb200dc381002a 0x2c004801b0242 0xafc2b387888037)) (q (w 0x2f400d884b032e 0x7cc1c08015004a 0x319c22282ee80db 0x4861dc8909118a) (w 0x2f40f9801b00da 0x1b600c888a8037 0xafa05ec2c10e3d 0x2f432941238b2e))) (q (q (w 0xbbe4568d56817b 0xfee004807908d9 0xd7c0278429008d 0xc52027c069127a) (w 0x23aa18ac3950652 0x138c316439582de 0x125c0d683cc882f 0x36c06e85d488db)) (q (w 0x1556446863c8913 0x15542abc4d90c6d 0x12942838a688aab 0x141e2828cd310ea) (w 0x6bc5ae85110915 0x159c35945118516 0x15242b884c30862 0x8bc04e85110d82)))) (q (q (q (w 0x1af42da8507004e 0x85410b828b0b42 0xc2c0d9824b0412 0x198c5a38c1112aa) (w 0xb6c55683b70d6a 0x9b42c885db0176 0x8be16d85910bb6 0x50c37880c90b89)) (q (w 0x9a42c18cdd028e 0x92e29c865b0a72 0x9b62fa82170dd5 0xc2e5e58b15154d) (w 0x982049c4b10125 0x141e13484b18a8a 0x1772288c25f025d 0x27ba29cc5ef02fa))) (q (q (w 0x2ba400580211622 0x18922a4c17914ca 0x27c22acc6a111f2 0x2ba400e802110ce) (w 0x2c222c8c18b1092 0x1f602682f500fa 0x209c0d781c10b85 0x2ec06e816300ea)) (q (w 0x5e45d18469002a 0x1fba2cbc2110316 0x1f40bc85970a3e 0x1a942b487848b2f) (w 0x165e17b85970b43 0x333a2dac2f70b41 0x25f410287ef04ae 0x25a42ca801d0042)))))) (q (q (q (q (q (w 0x21243d7847d15d2 0x1f42cb85b50316 0x164203ec0150702 0x522cbc0150702) (w 0xbdc34b83d30ab2 0x1f410885050b2e 0x12744b48ae88ab3 0x15622e1c0150702)) (q (w 0x156603e850502f2 0x110c35d8355056d 0x5403e85591636 0x84203ec04d05ea) (w 0x1f603e85598286 0x58a2cbc1790b2d 0x20ac47c45c5960e 0x109c38886350e82))) (q (q (w 0x15a42ac807d002a 0x161c427813c8bab 0x19e41d380068c2b 0x1cdc34181490bf2) (w 0x8441aa8b7d07a6 0x542ea84430ad2 0xcb42c18986800f 0xe9c6164643802a)) (q (w 0xf945ec80c70626 0x7f4169825d017e 0x176404c823d1406 0x10b402c807b0bea) (w 0x190c400813d0292 0x1cbc3a683d316fa 0x109c19680070cf6 0x15a41088559002a)))) (q (q (q (w 0x1e07484430baa 0x160c10083c909f9 0x131c2678a510b0e 0x1c5c23585870afa) (w 0xb3422f8afe817f 0x15a405f40c78382 0x31c1aa82e70baa 0x1342218bdd00ce)) (q (w 0x2fe00a82110e26 0x5ec1698a9107e1 0x1c6462c80510466 0x2fc145829f1856) (w 0x161c2c18bdd00ce 0x1c4c235804d0886 0x31c2b487170baa 0x84437b860f0422))) (q (q (w 0x186c48c8616817f 0x110c2ff40c7802a 0xcb430a40c7818e 0x3a6108801506aa) (w 0x18dc31d83d3130e 0x160c19680c7000e 0x17542b48559002a 0x18ba003c211028e)) (q (w 0x1e2ac8007017e 0x44c1ac84891615 0xa240c483d4817f 0xd541fc8a98818f) (w 0x31c06e85d90b92 0x44c16780bf0886 0x542b48007021e 0x1afa003c5590422))))) (q (q (q (q (w 0x1aec1aa8569056e 0x540038b1b0886 0x1e2ac804d05ea 0x1b642d1881f0a41) (w 0x94411b83cf169e 0xdac0968b7d03aa 0x4e46ae82bf1a7a 0x1e2c108842701ae)) (q (w 0x5205fc0bb0d9e 0x3e409e41d588ae 0xafa0eac21103aa 0x2fc0ea8059044a) (w 0x2ec68f86d10b0e 0x1342ac8007084e 0x1f4237801506aa 0x2fc44486d4817f))) (q (q (w 0x173c21380bb1a3e 0x1b4c0268559000e 0x2d3a003c0bb000e 0x23a434b40bf828e) (w 0x1a7c00a85830182 0x75603e800705ee 0x75434b80e90d41 0x1c17b807d0d3e)) (q (w 0x168203ec0070b6a 0x1a5a074c2f7000e 0x1f407c80e90c82 0x1c17b86250886) (w 0x176a003c2110286 0x15ec0cb407d89b2 0x1d3c26c80bb09da 0x209c3c640e98db2)))) (q (q (q (w 0x8040c5874683ab 0x1e42eb422589c2 0xade013858e8467 0x1722167c00714b9) (w 0x1c3ad4313821e 0x2ec36b856b0e4a 0x65a1d3c40f06b3 0xf261ac80271a2e)) (q (w 0x1a921eac3a3074d 0xada1e4c3a30792 0x209c07342b786b2 0x14621f2c3c91a56) (w 0xfe62548183043e 0x1d4a207c1f714d1 0x1364036849909f2 0x1d340bc88f11a56))) (q (q (w 0xf24596801f0042 0xf9441382b0884f 0x3c4788d2b00f2 0xf961ea83c90382) (w 0x239c10384911431 0x15d222bc08114ee 0x13fc26984cf0d1a 0x115c32c82f90412)) (q (w 0x16943a983b90dde 0xf544788d2b09b2 0x15ac16a875b0746 0x5e41e4873905a6) (w 0x17240528a730e9a 0x3bc212445787ca 0x21c4462832101df 0x7e455384ff09ae))))))))) (q (q (q (q (q (q (q (q (w 0x122659d83b903fa 0xdbc25280ef18e5 0xe641b38a190642 0x1d4c1dc8b3b0912) (w 0x1ce44788d2b09b2 0x6f41f2874d02f2 0x65c2b583c908ae 0x109c01383590746)) (q (w 0x3142077c3a3074e 0x86c53043a7853e 0x23c426c875307f2 0xf961e481790e9a) (w 0x73c01780490371 0xbe0958b47085e 0x1fba024c3a3056d 0x114527412b84ae))) (q (q (w 0x1145ad41b9873a 0x314a0e7c33b1106 0x62c50142b7894a 0x8145c4839a8747) (w 0x1252217c501084f 0x115e49684a50722 0x12260d581a10935 0xba254c21705f1)) (q (w 0x94536402f85be 0x1d4a27ec6bf098f 0x1d643b58c4d05e2 0x186c628828b0526) (w 0xb6c3a686bf09fa 0x20ec26c875285e3 0x2b6457481c7032e 0xbc40c58b290402)))) (q (q (q (w 0x5e41e48359004e 0xbc615d80250e9a 0x12944968c8d055d 0xbc6178875a855f) (w 0x85410982530461 0x1cc458883f0bf2 0x1afc21380cf0526 0x127c2e480990746)) (q (w 0x323452988430772 0xd6401387370d06 0xbc436b80ef004a 0x1c5c0bc82af0eb2) (w 0x1d4a024c0490792 0xd64013804908c2 0x4f2024c0250e9a 0xf2407788010626))) (q (q (w 0x50c0a384be81df 0xd640fe80ef0dae 0x6340248659004a 0x1fcc2c740ef8792) (w 0xf241ac802701de 0x3be0248659004a 0x3bc10280810b1d 0x941e48359004e)) (q (w 0x1642013c0490cb2 0x9c35f818b0f0e 0x5e41e480490cb2 0xd6419740278dde) (w 0x9c37780250412 0x5344d3861a8093 0x1bbc01282090092 0xa2c4e74049804e))))) (q (q (q (q (w 0x1d6431185c91756 0x28ac1d589d109ee 0x12435f818b0f5e 0xf9447887530772) (w 0xf241ac83d509b2 0x1bbc013874d02f2 0x9c69583d4804f 0x2ca40d68b92804f)) (q (w 0x1260c58c8f0402 0x11b4424839109fd 0xe22077cc8f0316 0x3bc3af86df1422) (w 0x2124194818b08da 0x1a44647817900b2 0x151c23087b081df 0x134012826901de))) (q (q (w 0x202c0bc86eb0906 0x1a440c581f9171a 0x84e3c886e081df 0x151c3d8821589b2) (w 0x120c026802504d2 0x1f22129c1790dd6 0x201c27c82f18732 0x23840228253079a)) (q (w 0x9429880ef040a 0x5e43d7818b009a 0x2472077c2cd0d22 0x1bc4305856b082a) (w 0x2b3c15282a30dc2 0x5a406988fc8627 0xf4178432f838e 0xcbc56c804509f2)))) (q (q (q (w 0x134012846d100e 0x844be83130f5e 0xca407787ef03fe 0x62c01381791092) (w 0x1b7a01ec2530d22 0x1340128079117a 0xf440388270dd6 0x25bc32440ef8d22)) (q (w 0x34c06d86e10c16 0x86c56680ef02d6 0xca437883cd100e 0x16940c582011092) (w 0x1a4401e81790b2a 0x134012821281df 0x3bc2a387b109b2 0x5e4375848304d2))) (q (q (w 0x12d410a86ec81df 0x3bc54287ef04ae 0x134012803d0402 0x1bac348818b0dce) (w 0x1bcc0018b9a807b 0x1bac01284d9032e 0x1a44040803d0dc2 0xe444124003809a)) (q (w 0x1294154830b03c6 0x1e9c20440ef833e 0x1bc429b84150aa6 0x182c00186ed01de) (w 0x1b8406080d30516 0x1f0c12087ef03fe 0x1b9c012807f00f2 0xf42001c03d0d22)))))) (q (q (q (q (q (w 0x2b6410d80110546 0x3be00c86e7010a 0x95c25a851f0091 0x1b9c0d680ef0fde) (w 0x62c01e8ba50006 0xf443f740498d22 0x86c00882370546 0x740428d3d15b2)) (q (w 0x2e943738049104a 0xc348818b007a 0x323c11b84b4803b 0x1b9c00e804983fe) (w 0x1f0a00ec03d0d22 0x1a440c58ad90fca 0x9446d40ef807a 0xdb20d6c5e90dda))) (q (q (w 0x8240d688250652 0x1b7c00e86ed0d22 0x169c07785e90006 0x1a440c5803d174a) (w 0x69c69840038006 0xf4114801d97a2 0xc102882703b2 0x1332077c6910316)) (q (w 0x2ba4234856715ae 0x24306875f0dbe 0x209c07781af0dd6 0x1a4401e818b0006) (w 0x6b62b488e081df 0x1a440c5800301de 0x1640d64003807a 0x12423086ec81df)))) (q (q (q (w 0x1bac373804d004a 0x1f220d6c691007a 0x6b40d382290c1a 0x8140ec804d004a) (w 0x209c0c5803d01de 0x14dc348800300b2 0x67c11440ef8dc2 0x3bc378801d159a)) (q (w 0x81441381d9007a 0x1a440c5800300b2 0x1bc41a686e08007 0x136411b81ff054a) (w 0x86410e86ed159a 0x1a4402680250442 0x76001803d0dd6 0x1bb2077c569065d))) (q (q (w 0xa9416e87ab174e 0x6bc64786eb01de 0x2ba423487ef0ebe 0x2b6401e87c30482) (w 0x62c10280730402 0x1a44001801d00d6 0xaa41a686f0807b 0x1cc3af86e1007a)) (q (w 0xc00e8c8f040a 0x13401286910316 0x13b426f86770007 0xf61d48134803b) (w 0x54a035c567004d 0x8ac0ff40ef91ce 0x6b626c8616826b 0x1c1a0ecc2211815))))) (q (q (q (q (w 0x1c9a030c5fb00c2 0x102c1e98611082a 0x85619482138812 0x15b210cc4c3070d) (w 0x15a4013421d8a0a 0xc741a282ee84a7 0x28d41304257896e 0x8452742ef881a)) (q (w 0x1d54230874e85e3 0xcbe54385e28627 0x1d3a1a2c4610ea9 0x540cb834d89c2) (w 0x35241acc0250702 0xd44302436d8906 0x1d5412983d31506 0x33c0cb874f09b2))) (q (q (w 0x1fbc38c86c10f26 0x196c393836d0e8e 0x294055810f0232 0x941c0801501f2) (w 0x274171823086db 0xc34147828d07a6 0xc0c37882750816 0x1e4c0bd8329019e)) (q (w 0x18f4103839d0d82 0x10c01d87190e4e 0x196c08d810b00f2 0x1cec2608d4d0bae) (w 0xe0400a82bb0d0e 0xee01289c30412 0xb541c080151371 0xd5a04ec0250de2)))) (q (q (q (w 0x1d743938bd30a12 0x18f40bd82750ad6 0x82401384d30402 0x20432d82f90ad2) (w 0x5439e86c1013a 0x9437882d50702 0x824112874e813b 0x20432d82f9032e)) (q (w 0x26e40128381002a 0x5416a86f1013a 0x1d1a04ec0250702 0x65c4138231869a) (w 0xa360128381002a 0x175c1b6823d05a5 0x274146807900fe 0x9d410d8c68851b))) (q (q (w 0x540cb84d90eaa 0x8e45d980250702 0x8ac3a7828d0d82 0x54197809d05a6) (w 0x8ac14686c10702 0x2cda04ec09d05a6 0x1d1a147c07f155e 0xec52484c106b2)) (q (w 0xdb44e1828d03f6 0x8cc103403b813a 0x2741b6803b166e 0x54595808e8077) (w 0x8040d5821f0702 0x29a4189408f804a 0x22e404781fb034a 0x941c0801502da))))))) (q (q (q (q (q (q (w 0x27601280ca811f 0x1b0438c80cf0075 0x23c16381ff0197 0x32a0d2c3590e8e) (w 0x32e04781a509de 0x69611e82390565 0xacc0ef82250139 0x694169825d1766)) (q (w 0x1d3c1b6808f0196 0x4f4060803a8197 0x23c065865b0102 0xa3c2eb403b86da) (w 0xd4449587548197 0xca451f839b0772 0x1e43a3846b1702 0xe6c27c8b50834b))) (q (q (w 0xee43aa41df892a 0x30dc104839f0cc2 0x1d743a7803b0196 0x28641a242258ad6) (w 0x77c5c482250732 0x81c0bd81a50316 0x5e40658079186e 0x15a43ae80270e9e)) (q (w 0x54047803b0ad6 0x241a01dc0250702 0xee01d808f8ad2 0x15ac3ae80070e4d) (w 0x69604782228197 0x32e01d85d30196 0x280a112c025059d 0x36c3f780cb03fa)))) (q (q (q (w 0x1bc417a86c1047a 0x84403d80750bae 0x15a43f7872a8197 0x21dc065823d01b6) (w 0x1d403d85d70102 0x15ac66b4233804a 0x1d3c11986c10496 0x20438381310196)) (q (w 0x9445e4233804a 0x21dc06581a4851b 0xa9c1518b2e834b 0x1b0430e823d04fe) (w 0x30439e80cf018a 0x6f4119865b0e32 0x1fc2eb803b03fa 0x102a119c1a500f2))) (q (q (w 0x1c6439383d315de 0x13843a380270ad6 0x15a40bc874f011e 0x694119803b03fa) (w 0x94065808f032e 0x32e411837e811f 0x1bcc37589d70dd9 0x19242db82fa832f)) (q (w 0x305c13342338abe 0x65c378423d81ea 0x78c34d830a832f 0xa3e012846284ff) (w 0x1b6a151c02508e9 0x941a942a7800e 0xb1e25086c48567 0x33ea167c3d311f5))))) (q (q (q (q (w 0x2d2a171c3630896 0x9403e42f586c6 0xbee4d28cba80fb 0x9a181c5850e05) (w 0x14ac0134237846e 0xc4e2908026861b 0x5e2197c5050a5d 0x146c01341798a0a)) (q (w 0xd3628e8026868b 0x9a1a9c51f004d 0x9418743598a2e 0xc460128310861f) (w 0x154a1b6c0250aa1 0x942a64387804a 0xf26012854e8713 0x9a1eac3d7004d))) (q (q (w 0x14141ee43d787b6 0xf7628283e087b7 0x13ca1f0c50507c5 0x942b743e3804a) (w 0x109e012857487cb 0x15c2230c02509e1 0x8fc0134463804a 0x9162828244847f)) (q (w 0x9a234c529004d 0x943dd42418482 0x1286282880a88eb 0x20fa25bc505100d) (w 0x141445f44bf804a 0x133628285be8987 0x9a277c885004d 0x2544013448d891a)))) (q (q (q (w 0x13ce012895c89e3 0xd1a27ec0251221 0x287c01343478a0a 0x145e01289a68a13) (w 0xf1a28cc0251235 0x9427a43c78a0a 0xc26012830889eb 0x283228dc50515e1)) (q (w 0x9444d451d8a0a 0x1486012889c8a3f 0x1db2294c02510c5 0x944f0452b804a) (w 0x15360128c188a5f 0x32fa2a7c505120d 0x141465e4551804a 0x15662828c988aa7))) (q (q (w 0x32aa2afc50519ed 0x141438645678a0a 0x114e01284528ad3 0x14c22b6c5051a89) (w 0x9424745318a0a 0x15be2828874891f 0x100a14ac0250529 0x14141d24403804a)) (q (w 0xae012802a874b 0x32ca2b8c0250f7d 0x67c0134575804a 0x15ee2828896833f) (w 0x232075c0eb004d 0x9463b408d804a 0x16160128aac8afb 0xcda128c251004d)))))) (q (q (q (q (q (w 0x1ecc0134337804a 0x1656012877e8b1f 0x165a2d0c0251141 0x14140c745978a0a) (w 0x16462828590831f 0x9a2a4c5050a91 0x12401345a79746 0x9601283c48093)) (q (w 0x8f21e2c50514c9 0x9fc013423d8a0a 0x9e658802684ff 0x1b520e5c1cb0925) (w 0x1c59045058f06 0xd5428645b5963e 0x16de0b688688a1b 0x1b0a2dfc7610445))) (q (q (w 0x88a2e4c6b3000e 0x1c3a845d38a7e 0x334c11145d58e42 0x176e10484928baf) (w 0x110c16f851f168d 0x138c36942df81fe 0x104573451f8d8e 0x17fe1f986ae8bf3)) (q (w 0x1522302c3f50805 0x2acc380460f8316 0x1322308c1590dfe 0x6bc26783f317de) (w 0x1d2444986e88c2b 0x15ac264846b06d2 0x18560d784cf0c2a 0xb6c264850b0579)))) (q (q (q (w 0x1ba42b586d10e92 0xbcc38f42bd8a76 0x56430a853b057a 0xaf626781af0c22) (w 0x1c4c066840d12f1 0x7742b588710e42 0x1d0426781af0c22 0xc841ee40cd857a)) (q (w 0x77426b88710876 0x1b4a264c041001e 0xaf467180cd0826 0x5e457440cd82b2) (w 0x30942018712857b 0x8742ea81c1076e 0x184605b812e8a17 0x149437582931a29))) (q (q (w 0x125c553849f0e9e 0x14fc3a884d502f2 0x7740e2860f0d76 0xf9230ac0cd0a16) (w 0x1d3c292861101e6 0x6340ae82b705ba 0xdf430a81f70306 0x135c43884d50ea2)) (q (w 0x71c0e282d10592 0x77426787210a16 0x13240e3450b819a 0x267c0ee850b0ad6) (w 0x2a9c0fb82b68a17 0x103e20784968c2b 0x87230dc56f0445 0x1b2a264c99f0992))))) (q (q (q (q (w 0x125a30ec6c707e6 0x4ba312cb8d09ee 0xd5434c40b98172 0x88c1e184cb002a) (w 0x161c27283b68787 0xedc00386988997 0x132c1e1463b8d52 0xbcc39343c38ad6)) (q (w 0x132c1e185330ace 0x21c426a831b13b6 0x133c264856b0382 0x3340bc81dd035e) (w 0x8f423343c38a16 0x183c30a861a847b 0x13540668179038a 0x3452264c1dd0786))) (q (q (w 0x138c43b85250602 0x15bc28584c910f6 0x103c24f860f0c2a 0x13540668179038a) (w 0x1c9a207c1dd0786 0x16d420744c987e6 0x71c0e2856b0c1e 0x3360ee80cd0786)) (q (w 0xa9e05d82a70d95 0x2e321e1c61d0da5 0x7a40c580031892 0x1b7c0be862a881f) (w 0xfcc316450b8dd6 0x173c213844301e6 0x97c2fc83c30a16 0x2ce416e825d09ae)))) (q (q (q (w 0x1ac0ee81c70386 0x133c0d780cd04a6 0x1d441f987088bf3 0x17e60d784cf0bf2) (w 0x103c37185a10309 0x1b2c39482a709aa 0x7740e18b390bf2 0x103e066806b04a6)) (q (w 0x1b2c2078cd90825 0x94c03585f90ede 0x8dc599440f819a 0x34f402482dd030a) (w 0x94c0e181c708fe 0x88a11bc1dd09aa 0x1686153876f19b2 0x103c11b825300d6))) (q (q (w 0x17fc35d45f9819a 0x1ac15382228bff 0xbcc3f1460f84a6 0xe1a179c60f023a) (w 0x127c179857f1916 0xddc26b81af099e 0x103c11b81dd10e2 0x1b7a179c5f9019a)) (q (w 0x308c1f9870902fe 0x29a4104817f8786 0x1ac0d784cf05e6 0x3340ee84d504a6) (w 0xfcc37542f38bf2 0x133c2ff82930602 0xbcc1458237035e 0xa2c11b85a1019a)))))))) (q (q (q (q (q (q (w 0x334129806b05e6 0x1c1c264874e846f 0x1ac0d784cf046e 0x11bc1284237819a) (w 0xfc42884251833e 0x189c61f84a5188e 0x1b0c35d86af02fa 0xdc02084d70a0e)) (q (w 0xb74128830d038e 0xddc12981c30586 0x77426a823710e2 0xafa01bc0cd00d6) (w 0xdc35582f38a8a 0x70c16182dd04a2 0x8dc438837704a6 0x33403581dd09aa))) (q (q (w 0x824145817e806f 0xb7418682b7188e 0x21c41bb81c30586 0x1ac0ee84d5046e) (w 0x133c0d780cd04a6 0x94c1538037011a 0x88a01bc0cd00d6 0xdc3b786b30a0e)) (q (w 0x8dc16182dd04a2 0x21c426a8377054e 0x334129806b0386 0xc6c19d403783ba) (w 0x256c23f83211aca 0xdc43883af06e2 0x322c07240cd83ba 0x2efc22183e482ff)))) (q (q (q (w 0x94c0bf862f0e36 0x3043f78ca682ff 0x84c05a823c8387 0x5fc385864f0386) (w 0x153c04782dd0c22 0x5e406686150fbe 0x94c16482cd0102 0x7e40af82d10ad6)) (q (w 0x256c0e381c50652 0xdf42148d650732 0x21c419083af06e2 0x774267847f09ae) (w 0xde0ee84d5006e 0x118205acb430e41 0x52066c3e302b6 0x88a0adc0bb17ce))) (q (q (w 0x100c130415f90b2 0x70e2b585c882ff 0x118a0e2c0bb0d56 0x71430241dd899e) (w 0x51c06441c584c2 0x9e21080268427 0xc3a11bc4df0445 0x1aca11ec5610516)) (q (w 0x32462e42b780d6 0x14c12942dd8d5a 0x1acc30382610326 0xc0416e86aa8603) (w 0x1b0422486c30286 0xa52180c381002a 0x231435686bd042e 0xe0400a814f0bca))))) (q (q (q (q (w 0x27214ac30107ea 0x1aea14ac2950f26 0x8442eb830189c2 0xdfa1b8c6b90286) (w 0x5c14a43778286 0x71435b8451029a 0x12941fe429586e2 0x14f41304371893e)) (q (w 0xdf649d837786ee 0x29141be83b90529 0x2554361429586ee 0xade08082b686ef) (w 0x1794355854b0d85 0xdfe35e814f06fb 0x311c356828b097d 0x8240d087b7061a))) (q (q (w 0x1234075849b1602 0xca419686b91742 0x98427686450d6e 0xb6c2ed87bc861b) (w 0x181c4b986c3187e 0x1adc206842111ea 0x191418682610422 0xc360a182950d5e)) (q (w 0x329458081a70855 0x88c61f848d094a 0x1adc356830d029a 0xdfc14a86ab0422) (w 0xc363578a150286 0x114404984af0855 0x8bc35d4387829a 0xe1c1fa82b70d86)))) (q (q (q (w 0xdfc18683b90d5a 0x191435b814f0bca 0xade35582950286 0x50c108814d05b9) (w 0x94c36186ab056e 0x2dbc11142b7852a 0xc3648a880c85bb 0x122a1bfc1bf186d)) (q (w 0x88a1c3c16d037a 0x13ac32f43af98be 0xf8e5aa812c8787 0xdb21f2c3e907b5) (w 0xfac1ed436d8a4a 0x1fbc165882687e7 0xfd603d86a68597 0xaa41528ac71a49))) (q (q (w 0x136411143fd963a 0x11863bc8b40881f 0x2a0c2ec83550cdd 0x126e07c810f0ffa) (w 0x45c6a6833514ed 0x29dc0eb8726895f 0x12bc09e80c10a7a 0x85610a8a7683af)) (q (w 0x2eec252856b03ad 0xfdc10284970356 0x9ca0d5c1790102 0x4f456a80c10192) (w 0x1b0401d8d4d1032 0x14f41c080150102 0x14f402e842a83af 0x2b5409e80c10306)))))) (q (q (q (q (q (w 0x12441948081021e 0x19fc076856480bb 0x309c40081131536 0x260c24881d700ba) (w 0x1760d5817b02f2 0x2d9427c80970729 0x11f41f181671496 0x2040bc805d092a)) (q (w 0x117c1d1881880bb 0x62c0f9882707ee 0x15ac10a40ed8102 0x3042a38ad50a7a) (w 0x204087813d001e 0x59e076826100ba 0x29320d5c1791305 0x15c0ef835f071a))) (q (q (w 0x51409f81790452 0x200408988b91536 0x309c40c83f716ca 0x1742a381670356) (w 0x15e07682610102 0xaf202ec49b0279 0x572076c07b00ae 0x1ec24d82d30472)) (q (w 0x62c13081fd00ea 0x9cc51a8772827f 0x57405880c101a2 0x15841b8840d07ca) (w 0x14f40bd849b07e2 0x15ac2da826304c2 0x34612e826504b2 0x1b0a0a2c67d0de5)))) (q (q (q (w 0x110c20b415d855a 0x1dbc443887b01e6 0x69411182d510f6 0x134c2b585b501a2) (w 0x14f458e8bcb027e 0x60c0c581fb04c2 0x1ec03a806f01da 0x2b540b5406f80ae)) (q (w 0x15ac2da40d18192 0x5fc249875e81db 0x3b416a81bb0412 0x3b420140f380ae) (w 0xf4c2b5876e827f 0x149425d853d0a1e 0x1494231887710f6 0x185a0b3c87710f6))) (q (q (w 0x21fc43b81e7028e 0x4fc43d81670d76 0x199209fc26100ae 0x1b020b3c17b04e6) (w 0x260424f83c904e6 0x99c291832f063a 0x2b5411c809f056a 0x17406880c102ce)) (q (w 0x5e407682610a7a 0x200202ec18d02f6 0x5fa02ec05d0562 0x354064409f81da) (w 0x20dc27187ce81a3 0x4f4068830e81ab 0x21dc3af80d50206 0x8140e08209013e))))) (q (q (q (w 0x176076805d040e 0x100c3bd833908c1 0x3cc0bc813f00ba 0x3b4130806f00ae) (w 0x276c20887a880bb 0x5e404f877b01a3 0x164204fc05700ba 0x15e02b809f02f2)) (q (w 0x15c04fc56b0c75 0x44408a866880af 0x173c47186f281ab 0x3ce3d686fc81db) (w 0x1cfa09fca350e39 0x1b3c2b5871d000e 0x3046af41678176 0x220c220813f0086))) (q (q (w 0x133404081f3081a 0x19cc28d82250dfa 0x154c23583d30a1e 0x1ebc398859b1812) (w 0xc8c0ba817102ee 0x94c38e847d064a 0x30409f418388f6 0x13340f9840d10e6)) (q (w 0x894115873d0dfa 0x302423583a1059e 0x1c74339847d064a 0x5dc0ba859b0a7a) (w 0xd2c25302e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5829734142672689094714),(1,127005874454574),(2,8486484145494565773371),(3,8389353535),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,639039),(11,136904701501641),(13,136903090692231),(14,100612898152512),(18,64878367195183),(19,136901345615986),(20,5829734142672689094685),(21,292766415130451997),(23,20771337597365770760050940288098844689),(25,126454441361438),(26,9187505471138766872729),(27,1941675),(29,9150517408498885935224),(30,4169459600053045157905),(36,72846304054465343981478002),(37,9887873682463994781706),(38,524351),(39,936862535705043083),(40,1121499123901980838),(41,4464630029828476837910),(43,8523238029752802369582),(45,8892366591302959694000),(46,614088081851533396103170089075),(48,9150512881256066441231),(50,355825057190502431),(51,1080966727188471920),(53,1794162),(54,114363102060679),(55,69822365953252905672892531),(56,113813010768017),(62,64878770217019),(65,4243016880121228550169),(68,1121515066753458342),(69,13825392687),(70,126457662586942),(71,1116995523670302840),(73,1121528812863619241),(74,8855378505021028368525),(78,13892501614),(79,12550783022),(86,516151),(90,131956025974874),(92,66498779238556251163148428),(93,516155),(94,4665493998454194715584839088037935),(95,1116994972840304698),(97,932332544376094855),(99,56524034377051842955886655),(100,136351656902713),(101,131951999500318),(102,19940712121438404135620792215157440546),(104,9187564043226314293363),(106,8080511661237051899962),(112,100066162573463),(114,517963990832963654),(116,9150422798818159280241),(117,1121528813869965426),(118,102265050865723),(119,62871780481830575305588880),(120,73752481730198266766049433),(121,1085497268139499598),(130,1080985417207963678),(142,136351656632426),(144,1121528813803233487),(145,1035947773546184823),(149,8523229028602338467990),(150,8412526041763293757582),(153,896281202871910422),(154,1040432681274695731),(157,65893172495472089247703110),(159,8449590633705566298134),(162,8043483044207405826108),(170,12550332503),(171,262473513392659557448776220682),(172,15436726383),(173,69520097334600588331769919),(174,6715173355708886794300),(175,131953073242174),(176,98416089710726),(177,124804368777350),(178,14905419600110310195234),(179,1876031),(180,95117554827398),(181,99515601338502),(188,1859699),(190,4612167953620597694493),(191,100063276548158),(193,8449590673294360961183),(194,9150670554525783654568),(199,6863013050369096867955),(200,8523413684433464967302),(201,100066162573335),(202,1035927981128999046),(203,1117024656701259836),(204,56221470790647125033336846),(206,126457729998987),(207,9187564043223428407410),(209,8855279414832968810608),(210,69521684218514471906558059),(212,4243043903368260165654),(214,83570467921944),(220,981898531509198990),(225,102816551526454),(226,119309226369078),(227,102266125508746),(228,7674777888649368551563),(229,292768064666443819),(230,409872651033993247),(231,69521278340611850659545222),(232,126457730154614),(233,1121523865866567864),(234,9150409315510423502967),(236,1085495067438080145),(237,103915594293390),(238,130300517449788),(241,1121528813870252205),(242,68915634731086982579347628),(245,4095469951328608182298),(246,113813212414094),(248,594273484366512391468930646047),(249,113812004331655),(250,981871590654828571),(255,1040432681274720431),(261,927784408151613483),(264,1294399),(265,136351656960057),(268,33249481911539516882378766),(270,14631256179),(273,7919747134),(274,563014831788744783),(279,450647957290506994339308322833),(280,136354877866095),(281,9150666024536669028382),(282,15369232408),(283,64878769848367),(285,69521278340602505079373983),(286,9187577545768053489712),(287,102816619585650),(288,100617327632498),(289,8043712773423704948871),(290,837769598330101875),(291,56826413423925238221193362),(292,16175112368),(293,136347428249630),(294,932347389729431687),(296,9187564036076602826866),(297,1532018),(298,136904768413849),(299,614091105863399089379644924072),(301,131956831338558),(304,1491030),(310,79172421369905),(311,517946396499173414),(315,1116994974383554617),(316,914299449940336669),(318,1085495067505451150),(319,616566985868173859837609050226),(326,64878367334462),(327,37783027522077269000945690),(330,100066095161398),(336,9187518993483259306153),(337,64876488146991),(339,14631256127),(342,544971293200973879),(343,1121528813870399664),(345,60478978506807),(347,12215099446),(348,4464503914743111925791),(351,1523798),(352,37783285704421861342175263),(353,1121528812326477993),(354,1080949679992586288),(355,1080983769819873344),(357,69822365989283351690920078),(363,824254949747802247),(366,126451756548143),(367,563008783400787997),(368,56523849896099208473297038),(369,68916852337807882366197899),(372,2515266397298923014271456770277404),(375,977381182415790102),(376,8043712744282888683655),(377,12483223607),(378,986402129592852619),(379,516143),(380,35738154827807),(381,3651259630811455218102576257654844),(382,8892267494516890919078),(383,270248416054075421),(384,100063008055350),(385,8855364976076176875535),(386,4058499894839557218321),(388,292766964886405167),(389,75264524642111064458494120),(390,1085497268072366281),(391,35738289111088),(392,35738154893360),(393,1099002567986659442),(394,62871780481782741918474271),(395,136355079839911),(396,481935193411149850),(399,136905372541104),(405,680108420825276498),(407,136355885252723),(409,594267438040160716415503294478),(411,299615645720150700367538536465),(414,8855279415932480438384),(415,16107036751),(416,72846340857894143169798311),(417,824242854582894622),(418,134705409581170),(419,136903225057395),(421,8597025012095827361942),(422,15235440754),(423,8855419042361449373723),(425,15235178610),(427,562999986703556637),(428,16443531378),(429,62126769537071),(432,69519876230419213707763783),(436,1035930176594927674),(437,1085463729074856075),(438,4612231018861204013112),(442,121509928083591),(443,819690870269198384),(444,9187455916698049331334),(445,37783212007540648862769202),(446,837769595913642038),(447,932341891634405515),(449,8043708257726630379551),(450,481935193277063238),(451,8486344547104082747565),(452,545000433883349080),(453,614084151772451754113384202270),(455,136904567079064),(457,1080966175620038714),(458,131953543487632),(459,391858252256043039),(466,6863013051470286495859),(467,563016478237351961),(469,9187564043223428407462),(471,1080977168185933871),(472,1026937277300465809),(474,132506722214096),(475,11677450286),(480,1035942277397676171),(481,64876488163375),(482,127006881923187),(483,1121523865396904051),(486,9150666051479267508390),(488,86871620378763),(490,120410819158130),(491,117112149532786),(493,119860996235379),(494,116562393710707),(496,119860928594035),(498,119861331779699),(499,463919145969770518),(505,121510666330227),(506,1040427732599824519),(508,8892371099300633370793),(509,8486434621845811880075),(510,9187518993483393589420),(512,3947959048583220944910),(513,63229301284926),(514,531473140380483606),(515,8855419042364402442298),(516,531473140380385302),(517,531472590289027094),(519,64878770217022),(521,7919747131),(524,1085494515534741673),(525,1121521666105114777),(527,4353949547791886106646),(529,517962341498273814),(531,68726725247036),(532,114363102224523),(533,9187523502580377649304),(534,6899911046515867697290),(535,72845455409661261185933454),(536,50033282596890),(540,4464643538427195088921),(543,8855364983774905753642),(544,69521278340598655714672774),(547,8523219982912391200828),(549,1026942225773822109),(550,136351656558656),(551,125359158263965),(552,1026939476256555165),(553,6752183906659956383770),(554,62126769504303),(555,75264524642109966758838415),(556,4243161012903637934105),(557,72542411870109318009708570),(558,1121528813870080169),(561,68727262249020),(562,9187564043226314096814),(564,136905641074802),(566,9150666051479267647654),(567,1884387),(568,4612167936026263920666),(569,3947959048583220944913),(570,35738154917936),(579,65892286858086923737743382),(580,127006882013353),(581,8486322025807343861928),(582,1121528813870293106),(583,69822218379288215059660859),(585,35738289143856),(589,510087819334406406429532381271),(592,7986896960),(593,126458401448087),(595,1121528813870358736),(596,508942496047554577),(600,12214788151),(601,72845455040316606268276795),(602,8892357563211104788655),(603,136347428741184),(604,1117024664621220008),(607,35737886392351),(608,1040445325121503367),(609,134704335569011),(611,35738154885145),(613,11677851755),(617,68915745429563624255717533),(631,842273746773524594),(632,828762947421626482),(633,544999332425162777),(634,508963937866612783),(638,563009333156601885),(642,1080966175620202557),(643,974903),(644,132505044328562),(645,7600761188635789230139),(646,34760565327023362839756826),(649,4464630027628312977433),(650,97311141625887),(651,35737819283481),(652,35738087718941),(654,72846303865313609339101299),(655,113262180819002),(656,64878367170607),(659,4058576456033222516753),(660,9150404802557900193822),(661,35737886384145),(663,292766964282286097),(664,8523413677836462268531),(666,136354877857856),(668,539789010548616072404778049552),(673,1080990366620901488),(676,8523323604193842086003),(678,292764765259030545),(679,16643973235),(680,35738154827823),(681,15436013683),(682,74959156763271189135605788),(683,85769491177500),(684,85769893863452),(687,136354877857907),(691,1117005965272440910),(692,6863017558368448749683),(694,7785363769252576936051),(695,136351656632435),(696,35738087784477),(697,950307354829053983),(698,4243233072146943696958),(699,535964093811908625),(700,74958013042607424585293853),(701,1121523862913581171),(702,508942496047783953),(704,711647914283884559),(706,292768064666460177),(708,842269348727087243),(709,126454441369630),(710,60148118291459210752548878),(711,79172488110096),(713,562999986166915101),(714,4169459615996299452433),(715,8523220017003560329279),(716,132506453704913),(717,98967590600790),(718,36225641522078761540078312358022660143),(719,3318029),(721,9150422813657874776121),(722,1040455770481967273),(723,824250001945419890),(724,64878769872943),(725,716141066470514752),(726,824242854582894678),(727,119855089573963),(728,1117024661197946937),(729,66527835963447),(731,132503567728809),(732,1080950781651591198),(733,932341341543014539),(734,711649014735487006),(735,1080990368231505982),(736,596756014607177867081553363110),(737,8523413676736950616127),(738,68613403240146830544224394),(739,1035908187906162790),(741,680108420825276486),(742,1080944184179867760),(743,102265050898493),(744,4219117568812655255390274315624510),(745,63229301080119),(746,14630600767),(747,1035927977571762238),(748,80273610948714),(752,414381198463688735),(753,7637758287067730985106),(760,810742502202146832),(769,5313225301460251009071),(774,132505044082827),(778,9187564043226314039467),(781,1116992770864431166),(785,7674777889749484298379),(786,72846525428928117323718822),(797,14631157806),(800,517964540790104090),(816,563012083009585200),(818,819735405792378934),(820,837749804301860922),(821,986384536802803850),(822,125358554357967),(825,98967590600828),(826,981864992377716826),(832,9150670554527931392200),(834,4611978786491718672409),(836,1121523865262686420),(837,136351925067834),(839,9150296712868308394014),(841,2312459644815663473045342135771150),(842,35738289143864),(846,770174366729855055),(849,131953073193023),(856,131949382230128),(868,8892393607397661745211),(882,616566985831280373339457708232),(890,136905573720217),(898,131953878491194),(929,8043618172539943247899),(930,15435874367),(943,13825335360),(944,131956832059503),(945,125359158403281),(946,113813011112078),(947,927827290380279867),(948,131956831797359),(949,1121528813870055577),(951,119860592762970),(952,596749967542816791645322199065),(954,1035947773277429850),(955,4058639516323945988113),(957,16107815023),(958,8043618185727237677083),(960,70428415427167397363171462),(966,16644882551),(967,131956831281259),(969,16644489335),(970,136354878374007),(971,8043483010668542902303),(972,2312459644815663563120083932143647),(973,102266258858047),(974,113812742217870),(975,282280554095039643588122443794),(976,9150296712869919252510),(977,9187577558973267247304),(978,72540862402179761428758575),(980,1121528812863561843),(983,1044962122311065775),(986,80273610948694),(987,819754099772031030),(988,5866722219609308495918),(992,80273610948732),(994,127007620407462),(995,43525941701110664744402992),(997,927828394320977935),(998,114912857038895),(999,927827290380312637),(1000,66528171900990),(1001,136347160264768),(1002,132505044336838),(1005,1859771),(1006,64875481489455),(1007,132506654736553),(1008,16644014199),(1011,819742004003135622),(1012,12214788160),(1013,8855473085557447860271),(1015,1040432131183337622),(1016,6899875013319594303622),(1018,136350046019614),(1019,4353954082180255375410),(1022,842260551895662682),(1023,788217356300238987),(1024,842269348257251467),(1025,8855274911783164182555),(1026,932341340804694166),(1028,136351656632384),(1031,1121528813870244013),(1032,8043492070644423024682),(1035,8080516174183870578843),(1036,842269349062525062),(1040,4612231017210392862780),(1041,131951999442974),(1042,1044962120432017583),(1043,1040432130981970062),(1046,113260301770782),(1049,102810176348224),(1050,116009685147786),(1051,85769021038653),(1057,932347939015483531),(1058,4058499894839288782862),(1059,8597218666330316988586),(1060,1040455772025577647),(1061,16108011631),(1064,16711983288),(1068,16107552879),(1072,562985691710423069),(1077,833263249520951440),(1083,136353267253359),(1084,1116979576859156510),(1085,13825441903),(1086,6161744005855072501830),(1087,136346555850807),(1089,1035941727305842822),(1092,563012083009683516),(1094,563016481593212990),(1103,571996609764109536384279568406),(1106,711652309847171095),(1108,1116994973847191595),(1110,1085492868750647503),(1113,66524816007216),(1116,96218677321870),(1120,132505044328590),(1122,132505916866767),(1124,96218408665137),(1127,616566683083077915697698963595),(1128,1080959577744744497),(1129,1080943079768596527),(1136,837765749099577482),(1139,936862535503962271),(1143,74962293182692814099144904),(1146,136904500256972),(1150,136351858401432),(1152,711647911733485583),(1153,837728358858350635),(1156,9187564042676088807631),(1158,125359158419656),(1161,4612194984015260295197),(1170,544971293200973880),(1174,1121528813870252208),(1176,125358889861273),(1178,4612167953620597465117),(1180,481939042305957930),(1181,113261912383542),(1182,114363102093451),(1184,4612203982418153283610),(1185,69521278340611848713355398),(1186,4612231017210325770269),(1187,1085494518957400233),(1189,1035925232752582790),(1194,68723839295536),(1195,6420178590514285723782),(1196,4612095881731566354463),(1202,1116992773347090489),(1203,1035942277397692616),(1205,1035947225267167434),(1213,116010826260627),(1215,1121523315976364201),(1217,1040455772629491847),(1218,409860555399315487),(1221,3948013091778883608607),(1222,1035941172315086919),(1223,391843957598109727),(1230,1121530461929537689),(1234,4612194984015260254237),(1237,36574359866792833389576223),(1240,1085463728604979342),(1241,981899081869263046),(1246,932356186828841099),(1250,1085481321395208337),(1252,6752183903911110189082),(1255,72846488431799445993537592),(1256,127008761258150),(1257,981886983818403975),(1259,4612231017211802509372),(1260,102816014876718),(1261,9187564043226314293448),(1270,8560329705972183711912),(1273,9187564032779745624237),(1274,1121523315976560841),(1275,1044962122311344334),(1278,819740898450972726),(1287,119310837670039),(1292,132506722107595),(1296,4612203982418153299997),(1298,132505111461993),(1299,66499000698578623949652111),(1301,1040455772629557383),(1303,1121523315305160857),(1305,1121530463137489065),(1309,562985691509022737),(1310,1085463729074946190),(1311,932356186829086859),(1312,132505044336782),(1313,837766299459616934),(1314,131953610055734),(1315,119861331779730),(1316,8486322025257252274310),(1317,936862535235526815),(1319,981898531508961418),(1324,9150566947543755718703),(1325,136349106495504),(1331,6789226074074862731402),(1332,132506721845420),(1337,98416425255046),(1339,8043712770123626700938),(1340,35667554925223303646330918),(1341,837765749099683982),(1343,563012080190840849),(1344,66499000698578074529382538),(1346,1040432681274695830),(1347,6161743979463571816470),(1348,788210208669253766),(1350,837768498281513018),(1354,127008760782983),(1356,824246153117778006),(1357,100065759912075),(1360,824257148771033226),(1361,828762947891486858),(1363,1121528813870399654),(1372,8043712773423704948874),(1376,128108541304966),(1377,810742502202261534),(1378,842269348727054478),(1379,1121521114201645228),(1382,98967590600768),(1388,96768768655499),(1396,1040455772562309254),(1403,121510666330258),(1408,1085495068847669424),(1410,6752296548333794738314),(1414,9187577554024525258919),(1418,124806650757288),(1420,56826413423925238221193367),(1422,15504023758),(1425,98967590600810),(1429,127558852501670),(1431,1026919682631098536),(1434,833252802750767134),(1436,102266997956777),(1437,16175128777),(1438,1085492869287575764),(1443,32989308600346),(1444,1121523315976298665),(1445,113813010899089),(1446,69521389070620839036649606),(1447,1116994972370542650),(1450,128104850071694),(1454,136905372336297),(1455,70428415436174596618125454),(1459,292188609947429303471884066854),(1463,15435948079),(1465,562982392370028573),(1468,563013731270271036),(1473,8892375604000107913361),(1476,128106460790951),(1483,8523413690482456576143),(1487,932341339932188702),(1488,9187527987483609186358),(1493,828762948898177171),(1494,1121523862846480534),(1498,508965587134185520),(1500,74962256293718160435437736),(1508,8412557571359201657000),(1512,1040455771018895529),(1513,9150566931049000927325),(1522,4058499894839288782865),(1525,5829680092879352365086),(1529,4612194984014454988817),(1531,83566574952471),(1533,517946396499173398),(1534,837769589873303595),(1538,3947895998188370518033),(1539,1116991675178483831),(1540,1035926881885814886),(1541,1085495067438088337),(1542,4058639521273291726862),(1544,32989308665882),(1551,16711983320),(1552,131951059410991),(1554,13825335343),(1555,7637740263871517638790),(1560,6863017558368784269427),(1561,74962256293718159898493070),(1564,1040455772562309263),(1566,1085487920612253835),(1567,15436529783),(1568,4612095881731566288927),(1569,97315168198715),(1571,1121530463808970936),(1573,113259899117592),(1576,68723839295544),(1583,131955220668463),(1584,563016478237351991),(1593,1026941675816779983),(1594,355820107844632593),(1596,563012080190840879),(1597,101713214709819),(1598,828762946549137542),(1600,927820692370874383),(1601,4612203964823819771933),(1607,1040432681274704047),(1611,8855419025868774957083),(1617,1116992773615968284),(1618,1121528813870317752),(1626,6973711525362110013470),(1628,74960116241692341310070841),(1632,1117019162029252638),(1633,1080962878159519856),(1639,1026919682966642856),(1640,819742001586921502),(1641,126456051982451),(1642,1116994970222714923),(1644,1117012566570098778),(1645,1080966172666880043),(1646,136351656673399),(1650,1116994974384054330),(1651,136353267245134),(1652,981883686357368922),(1654,15436054647),(1655,136354072551514),(1656,136349911801884),(1657,136355548946544),(1658,8322408495),(1662,1116971880411979792),(1667,72541305124040277894774815),(1669,86869405491230),(1670,15436013674),(1671,131956831346800),(1676,83570333179928),(1677,4612194984014454841361),(1679,8043618171438351753274),(1680,8117553800061904306330),(1683,83571004751961),(1686,15436054639),(1689,126456320352314),(1690,126458467835994),(1691,62569364289242712597422128),(1692,1085494519091929307),(1694,1085468127255666827),(1695,842273746773598355),(1704,15435948096),(1706,1035908187906162799),(1707,74962293182698311858643142),(1709,1085468127255675049),(1711,7527185909015792271510),(1712,292766414190911514),(1715,2312442299146564760276648040136722),(1716,126454441304094),(1722,120408805597319),(1728,72541378996592112881328158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307c39e84150469 0x125419480e5081a 0x60c0d2847d08f6 0x5dc0ba859b0e3a) (w 0x396398825302e2 0xe120c1c2db0e7d 0xe7c37e8b1d06c2 0x11fc23e84fb0772)) (q (w 0x5c40bb81750b36 0x110c0a18632834b 0x1cc40d287351112 0x2b340c1871d0ce6) (w 0x6960ba817702e2 0x17c2072c0e50d9e 0x82410685030796 0x11f40ba817102ee))) (q (q (w 0x6ae107873508fe 0x5d40b88177180d 0x1b3c16d83088377 0x166c29e82530ce6) (w 0x6ac0dd88510516 0x11f423d87af076e 0x5d40b88167159a 0x150438741bb82ee)) (q (w 0x5c40bb81bb1812 0x4fc12941bb82ea 0x31434a81830d9e 0x184c206828b0b36) (w 0x120437a8c1f10a2 0x3945618167159a 0x3160bb817502e2 0x136c27380f30e69)))) (q (q (q (w 0x1b3a072c47f08fa 0x302407281bb0826 0x3ce0bb817102ea 0x39407987d104a5) (w 0x5c460480c50e7a 0x3160b3817502ee 0x13ec12483cb044d 0x11fc23e817502e2)) (q (w 0x3cc11b873481e7 0x6ec06287af076e 0x3160b3847d08f6 0x5dc14588511971) (w 0x307a079c17502e2 0x1c3a09fc38f0842 0x5c456680f3131e 0x31435b817502ee))) (q (q (w 0x1adc2d9873c8377 0x75e0b380c5027e 0x11ec07284970e59 0x5ec0eb81df88fa) (w 0x94c36741bb8376 0x6960dd8651034a 0x69402e826f0d9d 0x5dc56680f30d6e)) (q (w 0x6ec328813f02ea 0x1cb44f681df02f6 0x31423d847d01ca 0xab202ec1d702e2) (w 0x59c2b586cf0306 0x5dc0b88acd00ba 0x9a409f873d02ea 0x3960728222818b))))) (q (q (q (q (w 0x124a02ec56b00b9 0x2b34367818302ce 0x5c402e817702ea 0x30242a080e480bb) (w 0x1740d583b70f5e 0x11ec2cd80c50d6e 0x5dc0b88acd08fa 0x104a02ec16702ea)) (q (w 0x545cf83b709d2 0x162c32980a90702 0xd0c00d87a0818b 0x16e45f540e58b7a) (w 0xe6c1cf83b90cae 0x15ac1f040f38caa 0xca4079413f84a6 0x3041e7864d0816))) (q (q (w 0x191c06281510b16 0x1012062c0a9027e 0x30406283d101ca 0x162c32680a9079e) (w 0x6c3fa8404818b 0x3041e880df01ca 0x396054864d079e 0x2e7c413860d1045)) (q (w 0x3cc265865481e7 0x1f3427a865681e7 0xedc0e4839f0772 0xe720b3c381002a) (w 0x2e7c41380450266 0x177c19b865a8267 0xee41dd82550cae 0x59c0e4849f073e)))) (q (q (q (w 0x54202840b0652 0xd0c09986490702 0x2a432680c501ca 0x2a407980c1079e) (w 0x3ce0728343018a 0x1bd4082846918e5 0x1fd459a876b06f2 0x39406c80f31a16)) (q (w 0x31602e80a9018a 0x19b2072cc510cb9 0x82425f40f380ba 0x17bc0e685e6820b) (w 0x1b8c0e686c48267 0x93416e83b682cf 0x37c00d81f30f1a 0x5c60548381002a))) (q (q (w 0xe0400a8d550445 0x3642d685c70a82 0x27206cc0a902e2 0xc8455c417196de) (w 0xf54193417587be 0x1b40f681790f8a 0x5d402e8019093a 0x36424e81630032)) (q (w 0x96a06cc8350152 0x9ec2b1878d118a 0x209c10385bb16be 0x291c1c080150c46) (w 0xf7c1f6831d15ee 0x36401f80450152 0x18c40da8d60807f 0x10c437187210d96)))))) (q (q (q (q (q (w 0x14bc0b341638e86 0x4bc0a582d50266 0x10c01f83b702c6 0xe0400a83510072) (w 0x2bdc06283d1079e 0x36409f83df07de 0x417440398152 0x88c127819b0362)) (q (w 0x8342a68be50a4e 0x132c4de85e70a5e 0x1b3433386c50da6 0x28fc1db82bf0d96) (w 0x1b8a01fc381002a 0x88c29385410d26 0xedc02f84cb036a 0x1bac51d87508087))) (q (q (w 0x5451f83b70086 0x163c5a340438702 0x17d42f781b50202 0xedc15f82690086) (w 0xfc1c08015147e 0x296201fc9bd024a 0x28fc1db85370dea 0xfb401f8381002a)) (q (w 0x4fc15f803907be 0x36405483d107c2 0xb640f54043818a 0x132c37586d30c6e) (w 0x4940218222824b 0x28fc1db803f0e86 0x541f0813f0072 0x2a406280d90702)))) (q (q (q (w 0x216201fc06b0073 0xfa41f5809d118a 0x28fc01f83dd0a7a 0xe409f82bf06c6) (w 0x102a01cc0a901b2 0x4fc15f806b0a7a 0x2a419483cf0182 0x14dc111403f8072)) (q (w 0x10e37686f1003a 0x111c16c814d19e1 0x33cc34582bf0816 0x4fc15f80430816) (w 0xe0400a88c50dea 0xfb457b8a47079e 0x2344249404387be 0xc74021833a818b))) (q (q (w 0xca4060803f07be 0xe4054802101be 0x3b42e786c48073 0x8421b839c807f) (w 0xe405480e70032 0x6401082428087 0xf7c190803901ce 0x19aa01cc0a90086)) (q (w 0x51c0718a9b003e 0x2a41f080390102 0x38c54d82f0803f 0x20400f83d5028e) (w 0x17433680390152 0x4e454d8ab8803f 0xf5401c83ad028e 0x38c010805d0cda))))) (q (q (q (q (w 0x10e01c80a9028e 0x7c1dc885902fd 0x7e0218381002a 0x1b4054814701c5) (w 0x2bda00fc039003e 0x10e05484670866 0x291c1f483dd00d5 0x1f82021c0a90086)) (q (w 0x88c34580d992aa 0x100c1ea40df90b2 0x37a071c381002a 0x5407183e104a6) (w 0xafa06fc8590702 0x37a071c0a9027e 0x541f483ed047a 0x16ac44440df8702))) (q (q (w 0x50c371803f0de6 0x1bb2073c6ed0dd6 0x1f3406f86eb176a 0xe7c1c08015076e) (w 0x37e02e866d0772 0x1143d181d50445 0xe0400a88831096 0x3b654483e907da)) (q (w 0x8a461983a50699 0x62c0df8205119e 0x2a2409f80ed104e 0xfa409c80e301be) (w 0xecc1dd866d0772 0x2a400f80dd0086 0x1ba200fc05d0072 0xc4a01cc5410fd6)))) (q (q (q (w 0x174228404388de 0x38e02e832681bf 0x23d2076c05d0b31 0x174498412580ba) (w 0x4e02e80128267 0x32008c05d0021 0x1743b1400d80ba 0x58e02e844a827f)) (q (w 0x2cf20b3c05d0835 0x174456417580ba 0x5fe02e8b0082ef 0x2cba0c1c05d1791) (w 0x17469c419b80ba 0x6ae02e8b82834b 0x113a0d8c05d1219 0x17401a41bb80ba))) (q (q (w 0x4b602e812c806b 0x333a0e4c05d09a5 0x1741d841d580ba 0x77e02e81e483af) (w 0x1b920f2c05d0b81 0x1740e941e780ba 0x7ae02e84b483a7 0x31ca0f6c05d0615)) (q (w 0x17412b421580ba 0x12602e8048846b 0xb8a11bc05d04fd 0x16dc0c2405d80ba) (w 0xb7c0fa802e830b 0x142c379402f8886 0xf0c36f41f58702 0x90e03386d4847b))))))) (q (q (q (q (q (q (w 0x1a8a124c14f0bf9 0xf9a121c0bb0486 0xf4c18c4255969e 0x1b6c01f882084af) (w 0x4f40c780d484b3 0x2ec36580ad0d56 0x172c026879b0422 0x54368832d0b06)) (q (w 0x160c43e425d8176 0x54131c32d0b0e 0xefc6af843a84cb 0x7ac18f82fd0362) (w 0xa1c144856d054a 0x2b4355836904ca 0x1e6c10880bb0da2 0xefc477426f809a))) (q (q (w 0x10ea13fc3650636 0x10f412c42b18ada 0x23f40c242598176 0x10ec158897b03f6) (w 0x1aac00a838104fe 0x2ec03a8669015a 0x1343cd821100f6 0x4e413786d904b2)) (q (w 0x50c0a3825d026e 0x4de10880bb0d96 0xea410b86610db5 0x1aac3698243002a) (w 0x179c05d804d015a 0x56c09b82110292 0x2ec05f41378176 0xc8454040bf8422)))) (q (q (q (w 0x121424f8689078e 0x160c1b482650ada 0x1b4419683810b0e 0x3543ff840d002a) (w 0xafc09b80bf031e 0x2b4355804d0f36 0xafa06ac2110176 0x233a09cc01504c6)) (q (w 0x4e40448a8d06d6 0x37433483690292 0x1e6c10880d501b6 0x2fc20686d1009a) (w 0x2ec35582bf026e 0xa9a044c2a7015a 0x22604480bf80d6 0x2241088597017d))) (q (q (w 0x1e6c05680bb0d56 0xd4c2e14089809a 0x6042cb8b3903fe 0x1e6c10880ad0d56) (w 0x35605d8089009a 0x2241548569017d 0x1343cd80ad0d56 0x95415f40bf8176)) (q (w 0x84414380c101ae 0x2b435580890302 0x35e05d804d0f36 0x1343cd8b390111) (w 0x1b4405f80d68113 0x22605d808901aa 0x27c04440bb84a6 0x8442cb809f85ee))))) (q (q (q (q (w 0x22205fc08904a6 0x200421640d58ad6 0x35e1088089013e 0x1c6c4c68a790e91) (w 0xe042c38583000e 0x2d9c3854137802a 0x94c2ea81370e3e 0x542c385830ad6)) (q (w 0x2fe0bd80bf0112 0xa041088aa101ad 0x22405f8589017e 0x1f0205fc211013e) (w 0x44c06e87fd000e 0x35e1088089021e 0x22408983810935 0x175209bc0150422))) (q (q (w 0x84408b80f904ae 0x1ec46441398112 0x1ca20adc1890422 0x1340ad831105ce) (w 0x4e431880bf0516 0x2240818117026e 0x8fc063404d8422 0x13604480d7009a)) (q (w 0x45c02682f70c75 0x81a026c2110112 0x1c4423580150d3a 0x62416584ef0e26) (w 0x1ed454c870b00f6 0x45c087804d0d2e 0x84404482f70226 0x13416b8210809b)))) (q (q (q (w 0x1c2c003871a817f 0x19d2063c0890ad6 0x171c235856b1272 0x6bc04480150bb2) (w 0x40e49c801481af 0x8440378d3f01ad 0x2240e081bd017e 0x1c33a406f8176)) (q (w 0x15ac06d87c1000f 0x1340448211027a 0x22405f81c100de 0x11ac08189d8809b) (w 0xbdc12981af0d42 0x1522037c089009a 0x22412980150702 0x2ec037869e8177))) (q (q (w 0x1ee2026c2f7009a 0x34fc17b8211000e 0x2fc06a820700ea 0x224108804d013e) (w 0x17545b38744800f 0x161c2c1818b0ad6 0x94c0bd80c7002a 0x70c04f8089000e)) (q (w 0x15d4003c0ad0112 0x1360038222802b 0x175a037c0070565 0x2eac6184089800e) (w 0x2b60038270813f 0xeda05dc28b0d29 0x320c3ab40bf8fde 0x1b5431c8657018f)))))) (q (q (q (q (q (w 0x1af408881190212 0x1b5407c845a81ab 0xedc08481190a0a 0xa2c01540d7800e) (w 0x2ac05286ed0506 0x18e408c86d50cae 0x96a081c1090222 0x40e00381030a86)) (q (w 0x2ac05287ef01a9 0x35603580d70206 0x100a06bc6b100d5 0x1c2df4103800e) (w 0x8ac0a58d068213 0xcfc02641178cae 0x195a09bc0d70e06 0x16c434a41399a0e))) (q (q (w 0x4e436a415b8dda 0x58c51341398456 0x21245dc84ab11c2 0x3c29887af0316) (w 0x4e4035825b02f2 0x1d2c29083b7100a 0x3c53986d501ae 0x35409b87570016)) (q (w 0x290a09cc007015e 0x33c0398395150e 0x61600381730cae 0x8a428b81170c31) (w 0x71c0c282030412 0x1af4122816f02e6 0x14841db88050272 0x8ac03580d70dda)))) (q (q (q (w 0x1b54005800f14e6 0x1c5406a81370e96 0xeba08bc0070eae 0x14843a54139800e) (w 0x1c1db86d501ae 0x1014206821482df 0xf641e780d70e2a 0x3544028657019e)) (q (w 0x61621987150152 0x88a0c4ca8711c1 0x1fbc3a580070f1e 0x2a605480af01ae) (w 0x2a605481850d79 0x1c05480d702bd 0x20406081888153 0x35406b800f100a))) (q (q (w 0x1ac36a822d02de 0x59c2b040af800e 0x148c0b1843b06ba 0x88c425837b13ea) (w 0x9a43a5828b0b62 0x1b543ab86ed05b6 0x8b40bc8bfb000e 0x6a430c415f8daa)) (q (w 0x1ac06b80c102be 0x1b5406a80a90dda 0x20e14880828183 0x30405880b30c32) (w 0x195c36a806b0dda 0x3540548117015e 0x2ce425804c8153 0x2a431c80c70da9))))) (q (q (q (q (w 0x2a603580af0cae 0x62c05380bb0501 0x35c026884b091e 0x1bb43ab82db02de) (w 0x1c36a80a90d7a 0x317c05f40a98ad6 0x2a409b40af8ec2 0x2be00380ae8153)) (q (w 0x13205dc8050189 0x62c2d340bf8ef6 0x1d5c34286ec8183 0x51c30c81430c72) (w 0x212c00380c10d7a 0x31e148852a818b 0x2162062c0c510b1 0x2ec37640d580ce))) (q (q (w 0x123c04340bb800e 0x1b5428280bb0ec2 0x36c376813d01aa 0x50c0a4800f0016) (w 0x2ee1488570810f 0x35e35e80d58dda 0x45e00380c7076d 0x110402b81bd05c1)) (q (w 0x1dec4028081014e 0x1b54376811703d2 0x2c04386bd01ae 0x2a40a38619001e) (w 0x50c0a485f70c72 0x2044414087818a 0x10c41a888590fde 0x1b5406a86bd015e)))) (q (q (q (w 0x3e405280ab067a 0xf4c0a18639010e 0x2a4391800b0e2a 0x2e06281470c32) (w 0x141407f89c90ae1 0x21e37682bb0c72 0x88a052cd0f0445 0x1d2a053c0070016)) (q (w 0x31d2055c75705be 0x36c04340af99b6 0x21e05487230286 0x1af4005806f0e29) (w 0x55438a400b810e 0x2e053800b0daa 0x1d5a037c0070559 0x1bb412986d518a2))) (q (q (w 0xb6c26340878516 0x94c062c6d5014f 0x1d5a06ac6bd0eae 0x212c05240d785b6) (w 0x35c2c283b703fe 0x53c2fb86ed0daa 0x94c0038241010e 0x53430c86ed01aa)) (q (w 0x114a052c6b1010f 0x2a40058657069e 0x35637686d505b6 0xa6c14b81cb02ad) (w 0x73430c8031098a 0x34c11189850d2a 0x1ccc38a83d301aa 0xb6c05282c1010e)))))))) (q (q (q (q (q (q (q (w 0x1bb436a800b0cae 0xc600380a90e46 0x19c052c8590205 0x1d5c38a80870062) (w 0x5ec19483c48063 0x88c4c7840b1096 0xa441e980070a7e 0xc435e8bf70dda)) (q (w 0x1c8c0058657010e 0x1c540a686190152 0x1c29f825a8063 0x110c320871480cf) (w 0x325c31c87230eae 0x2c01880a90cae 0x94c05586d4810f 0xc404386390e46))) (q (q (w 0x1c0ad40318152 0x2ae003830e810f 0x9ca069c0070925 0x1c34a40d5800e) (w 0x45e003827481b7 0x218209bc0071249 0x1c446413d800e 0x55e00389ce82ab)) (q (w 0xeda0adc0070fa1 0x1c44f415f800e 0x59e003828c82c7 0x2320b7c007088d) (w 0x1c162408d800e 0x62600385d0830b 0x15520c7c0070b39 0x1c01241a9800e)))) (q (q (q (w 0x70e00382a2804b 0x5720e5c0070ee1 0x1c207415d800e 0x88e00385d28423) (w 0x132003c0070c35 0xaec15f423f90b2 0x91626e85948487 0x45a12ac5370871)) (q (w 0x1412142578a8a 0x72e29b81ca800b 0x1320f8c13103e1 0x14f415f42438a82) (w 0x96e265804c84b3 0x1ebc56c84f90731 0x96a12ec18b00f2 0x5e412e86d304b2))) (q (q (w 0x96a131c36300d6 0x1952132c36304ba 0xb6c52080770a5e 0x57c13287510dd6) (w 0xd8c035817904ba 0x14842fa426584c6 0x9740af8c3d04ca 0x98c1b1806b02f2)) (q (w 0x976035856b04b2 0x1320e8c07903a1 0xd8c520426396de 0x74612e81d104cb) (w 0xe6403c857702bd 0x1d2416d83b906c6 0x14ec36886e90be6 0x97461e806b03a2))))) (q (q (q (q (w 0x6d437541d18ad6 0x195c68585a884bb 0x9642d4426f8c92 0xc12139c06b04e3) (w 0x9cc36285e904ba 0x146431c425d89be 0x9bc12e86ed0daa 0x1dc03c815f1842)) (q (w 0x1a60e8806b00d2 0x9c43798d370dd5 0x8a456c425d9842 0x62c619897f037e) (w 0xe941144271904e 0x24138888284e7 0x9c6035817906c6 0x57c610825d0309))) (q (q (w 0x744035836304e2 0x40c15f418580d2 0xd8c004888284bb 0xd8c1dd839884e3) (w 0x9c2034c18500d2 0x17400f856d0316 0x1ac1b180790eca 0x154c026406980d2)) (q (w 0x1ac05282be830b 0x1a62b581d100d2 0x652052c55f0099 0xdf435e416d82da) (w 0x2914067841e832b 0x2904411853d0e0a 0x45408d8363009a 0x1a4130806b0a7a)))) (q (q (q (w 0x10403c820702f6 0x208c0678a448083 0x99603c826483a3 0x9c60df81e1008d) (w 0x9c402388b90129 0x4fc690409580f2 0x12b45a58228827f 0x2540fb84971866)) (q (w 0x24441839904e2 0x1041b1806b02f2 0x1c1204ac26500f2 0x33c0268257045a) (w 0x654402855d0466 0x10ec09f801f0986 0x2e2417a81b101e6 0x99404a8ad902f6))) (q (q (w 0x1042b5806b0a7a 0x28fc3b2839904c2 0x1a41b1800f00f2 0x7e0818260801f) (w 0x1a4222843b07aa 0x3c1b18a4110b2 0x10407983988083 0x31843a7404186c6)) (q (w 0x1d4435d86eb0da6 0x19546418636812b 0x132c3a886bb0da6 0x57a09fc04d01e7) (w 0x1a461f800f04c6 0x19542b9805c832b 0x40c26580f30d76 0x6540c883310652)))))) (q (q (q (q (q (w 0x242b5806b02f2 0x9840208077001e 0x334c035400980d2 0x434007813e8083) (w 0x1ac29e81150236 0x26034800904c2 0x104a007c53b0099 0x62c1d54005800a)) (q (w 0x1a614580da80bb 0xbf203bcd2d0099 0x57a079c18b0442 0x9a41e580f3031e) (w 0x1c6a079c48304a6 0x104c60681cd07fe 0x21ec2d780f30b02 0x197412987290db6))) (q (q (w 0x33b402640f38e12 0x1e34026410d9a5a 0x4fe00086da822b 0x1320c7c2090155) (w 0x240c37541918246 0x7361f280b0832b 0x45a119c5370825 0x5b44704265819e)) (q (w 0x4ac542416d838e 0x51603781448257 0x57a0e3cc8f02bd 0x92c0264271904a) (w 0x1b640aa86da8497 0x18fc0d4863882ab 0x45e0bd81168353 0x57a13ac5070099)))) (q (q (q (w 0x69c0ea427f91c2 0x1d720d3c205040e 0x1e5402640e981d2 0x10e23480428503) (w 0x57a141c9c502bd 0x13ac0ad428780e6 0x886110815e851b 0x57a000c0010099)) (q (w 0x6f40af42a38436 0xa9e63d8ca4837b 0x189a156c54f0099 0x5438342b19442) (w 0x132159c7270e9e 0x28f40af42b5905a 0xaf6161815e8577 0x2ee2161cd0b0099))) (q (q (w 0x12940ec42c58a62 0x86e10d838683b3 0xb2e35d80150d65 0x132158c2b10d65) (w 0x3457442cf816a 0xb5e382804c801b 0x2a1216ec5570c71 0x13643a842e1834e)) (q (w 0xb6c29442e38eae 0x1aec10886bc85d3 0x58e194816285e3 0xba632482e90cb9) (w 0xb82101c20302bd 0x122095c18b0256 0xa7c2b842e180d2 0x1644d88060853f))))) (q (q (q (q (w 0x1d3c2c6884880c3 0x14344c542f582f2 0x1b64080874f1152 0xb6c17042f782be) (w 0xc2639486cb05c3 0xe040c5806105e9 0x14cc17b856f0a66 0x290a030c1550826)) (q (w 0x1b140a688fd020a 0x18a217ac28b0316 0x12414582f5027a 0x14ac2f3413d8d8a) (w 0x5340a782f58b46 0x4f40af89350c52 0x1b143698ce50db6 0x31ec079413d80c2))) (q (q (w 0x7a409880030092 0xd542c98ca281e7 0x3cc66e811d056e 0x14dc15f40f38702) (w 0x57c3cc874f023b 0x120c283813d01e6 0x1ca2030c04d00c2 0x1c9c0ad8cd905c2)) (q (w 0x3ce03086e30d96 0x1e5c63a814f0bdd 0xb6c079815f036a 0x1c8437186cb0e52) (w 0x4d2030c04d00c2 0x3ce62889590516 0x36a09ac14d0c2d 0x3cc43d413d807e)))) (q (q (q (w 0x2540af80030a3e 0x18427584e30702 0xbde630872885c3 0xe0403082e10edd) (w 0x1abc630870880c3 0xb8636f86c70e0e 0xb04185c0f302bd 0xc3e37587510583)) (q (w 0x1b7c3848ce70581 0xb8603086c705c2 0xee4082c10505f9 0x62c02482fd8516) (w 0xc4e0e586088623 0x1b4c345831104b5 0x96e10e82e10d8a 0x62c02482fd0005))) (q (q (w 0x14dc18742fd83d2 0x1f84290430f8e9e 0x1bc20dac1b51882 0xc3c26581b50466) (w 0x96c15f82fd02be 0xc4a0dac21d05c2 0x9dc1dc813d029a 0xafc17086c50db2)) (q (w 0x53430f425b836a 0x1b0c14981cb027a 0x12f421342fd8eba 0x189c22185930826) (w 0xc3e16d86bb056e 0x2594147814d17a5 0x3144209887f0526 0x40417e82db061e))))))) (q (q (q (q (q (q (w 0xc8419489b285fb 0x37c305842504aa 0x1bac16f862b029a 0xbf435686f30de2) (w 0x6d43c982bf1676 0xb841dc82e104b6 0x4161458104836b 0xb6c364852503b9)) (q (w 0x1c9c12dc3b903bb 0x1bec18487290d96 0x132c677804c85c3 0x1b8c030872105c2) (w 0xbdc3594061836a 0x1b2c371872700c2 0x943754061836a 0x5563828154836b))) (q (q (w 0x2b60648bf70159 0x104c170c4d90dd5 0x57c079875685ef 0x4ae095815e81e7) (w 0x1d72124c249007d 0x1a2c08e816f05b6 0x13217ec06119e6 0x18416b82c105c6)) (q (w 0xbf416742c185fa 0x1e4c160c0610582 0xb3c03082d6859f 0x1f603e874e85fb) (w 0xc261498a450825 0xb0403080d7010d 0x9b4055408785fa 0xac26c82dd029e)))) (q (q (q (w 0x21c03e83090826 0xb3c160806105fa 0x7411982be8057 0xac37686f10d8a) (w 0x202417b401d80c2 0xac36286ed003a 0x2dcc315401d80c2 0x1a015c4490de6)) (q (w 0x21240af40618ef6 0x209c02288e080fb 0x62c04f8c7c810f 0x35e1b686da813f) (w 0x8ce3a784d90ea9 0x57c0c58d7515d1 0x5e400e82ad184a 0x27a136c01d00d6))) (q (q (w 0x28ac004818b020a 0x9b41dc801d02f2 0x10944ab8a40820b 0xb06004832106ba) (w 0x1b4c3a783a70ea1 0x4cc15684e51a32 0x28ac082815f0582 0x2cec0d888c502f2)) (q (w 0x4161368131003a 0x14941608a250711 0x1bc400186f303d2 0x153c462840d020a) (w 0x4c41dc8b3b0362 0x9b40bc8a2b003a 0x153c162823e820b 0x740358179020a))))) (q (q (q (q (w 0x21dc037893a820b 0x8fc0828006847f 0x147a11fc105007e 0x3245fb804d17f6) (w 0x15bc11f8295029a 0x8fe00e806b020a 0x41411f875f0899 0x1b6413b80d6847f)) (q (w 0x6c4462840d0ade 0x41411f801d1676 0xd7418a82be81af 0xee42b780ad0266) (w 0x71406b822d081a 0x7459d81b1118a 0xbc2056c105047e 0x35e05681050ade))) (q (q (w 0x3a2099c0ad02a9 0x4cc5fd85b10526 0x2b415f80d7019e 0x7403581050ade) (w 0x8cc63082e2815b 0x3a610886ec81af 0x103406481630845 0x33c0bc88c5029a)) (q (w 0x1bb426c844c8267 0xac5b9862b0266 0x8fc11686f3057e 0x1bac37886c5003a) (w 0x1ac08280ad0d5a 0x3a4375401d803a 0x2b62af808c8057 0x3a636c8d3302b5)))) (q (q (q (w 0x742af82310099 0x4ce00e80a4820b 0x1da0aac3010d71 0x4ca03bc01d0abe) (w 0x96c0ac41639096 0x7408280e90266 0x1de00e816300ee 0x7403b8d510265)) (q (w 0x3a6126815e80ef 0x2d2a082c6811481 0x2304082413386a2 0x7408a41058772) (w 0x11e423b8462822b 0x45400e8d3282c7 0x746968114847f 0x45400e8158849b))) (q (q (w 0x15fc27480bc84db 0x58c6b38954817b 0xa6404c8959168e 0x31446aa829d0526) (w 0x414080807900fe 0x1dc13682311a6a 0x93405e815f05b6 0x4c400e8115047e)) (q (w 0x1ac08a801d1096 0x3544209407780ee 0x7403b85350d8a 0x1de0498236803b) (w 0x13fa049c1790f5d 0x90c15f4099806e 0x71415386c2817b 0x58e1b9812e822b)))))) (q (q (q (q (q (w 0x17d211bc4691339 0x110c16f85e10266 0xe0409882dd005e 0x1ae2017c0b503d2) (w 0x10ba007c155001e 0x1b4a039c3bd00e6 0x9543044131804a 0x57a099c2bf0db2)) (q (w 0x260c2e6423f91ce 0x6060c0815e8487 0x57a03fc07f02bd 0x1ec0af418d831a) (w 0x806100815e80f7 0x57a102c20502bd 0x7a4113421f843e 0x81e103815e844f))) (q (q (w 0x57a0e0c1c102bd 0x7a43b4418b8316 0x1d603a815e849b 0x57a0fec1fd02bd) (w 0x1e40af41fb83f6 0x206040815e80f3 0x57a0fcc1f902bd 0x6fc0af41f783ee)) (q (w 0x956421815e837f 0x57a136c1e910b1 0x7a443542958c46 0x76e0ed815e8533) (w 0x57a14eca4902bd 0x2a240af42a794ee 0xb16562815e8583 0x57a167cb3902bd)))) (q (q (q (w 0x2b640af42df9696 0xbf6402815e85ef 0x57a180ca6702bd 0x292c0af4309960a) (w 0xc46413815e861f 0x57a189cb5502bd 0x1e040af43158882 0xc6e28e815e8633)) (q (w 0x57a18ec7af02bd 0x2ee40af431f902e 0x6660f481988647 0x57a192cd5b02bd) (w 0x34f40af43279aea 0xcde0f4894a865b 0x57a0f4c1e908c9 0x6ac0af43398fe2))) (q (q (w 0xcee5a4815e8357 0x57a150c2a102bd 0x4b40af433d908e 0xcfe1b5815e825b) (w 0x57a0e4c1c902bd 0x122c0af43438fde 0xd3e20c815e869b 0x57a1aec4c102bd)) (q (w 0x7fc0af41df83be 0x7960f2815e83ff 0x57a1b0c5e302bd 0x16940af41eb83d6) (w 0xd961fc815e86c7 0x57a11dc23b02bd 0xfec0af43698b8a 0x23e047815e86d7))))) (q (q (q (q (w 0x57a01dc03b02bd 0x3bc0af40498092 0xdb640c815e81df 0x57a1b8c98302bd) (w 0xdfc0af421b8436 0xde6312815e86e7 0x57a1bdc61502bd 0x309c0af437d87ea)) (q (w 0xe0653d815e86ff 0x57a060c0c102bd 0x1740af427384e6 0x7660ec815e80bb) (w 0x57a0d3c1a702bd 0x24c0af416d82da 0x1ce039815e8127 0x57a043c08702bd))) (q (q (w 0x90c0af409f813e 0xbe017815e8487 0x1aca006cb150019 0x15c431f415f934a) (w 0x88403943858526 0x1b44e980c280e7 0x30e01f813680db 0x4ea09bc3d3072d)) (q (w 0xbf209dc565081a 0x2ec31b41118222 0x360432e40bb8c2e 0xb8617086ec8443) (w 0x2a600480a90485 0x2d405484d90269 0x20c5b9895905ba 0x1dec03381791046)))) (q (q (q (w 0xb84382822d05c6 0x6b405440838446 0x3144148821d028e 0xb8c38282e10106) (w 0x19c0bc82230ef6 0x134417280cc80cf 0x2a6136804c8107 0xb5a033c53f00ce)) (q (w 0xea410c40cd85e6 0x18e3bb824500c6 0x185a0d6c01d0495 0x31430c40a7814e) (w 0x9a43f4802a818b 0x33406b81ac8057 0x6c410a40d78056 0x4f41458237005e))) (q (q (w 0x5c1718421029a 0x185a017c84b0ef6 0xb8c16d84d9098e 0x13401782e3018a) (w 0x33401580d70196 0xa3c05d402f80ce 0xb7407f8443028e 0x1ac0a182db016a)) (q (w 0x334017804d05c6 0x2a428380670056 0x17f2015c2690962 0xbf2017c75100c6) (w 0x144a033c0810702 0xee418782610652 0x51c30581ad0ebe 0x1924378802b04d2))))))))) (q (q (q (q (q (q (q (q (w 0xcc407140bb803a 0x336012874e818b 0x35446968c610461 0x1140b640d79a66) (w 0x20411f823b00da 0x34d44ac8d690286 0x34b413480d70242 0x34cc1168b6f1aa2)) (q (w 0xac13a81590772 0x3fe15189f281c7 0x1aa06bc0d704e9 0x2d741a641ad81c6) (w 0x2d1c0d789550412 0xb6c0d68d350202 0x35c6a88d331a5a 0xac13a8b6f04d2))) (q (q (w 0xbf401081ce81af 0x34b416d8b4701f2 0x6e40d78d511a66 0x56404082690476) (w 0x38c13a8b6f00d6 0x35e13a80d71ad2 0x19e0338a9b04fd 0x252071cc6110ed)) (q (w 0x50c061409589ca 0x1b1436c82770c8e 0xe12061c01d04d2 0x1bcc3ae865d0286) (w 0x20b2080c0c3003a 0x6b632d864904b6 0x6b405d821318a1 0x9d413480c30202)))) (q (q (q (w 0x4ca05dc02b003a 0xee41cd8329028e 0x9d428f86470102 0xba2061c02b003a) (w 0x406061801d04d2 0x50c52082790c55 0x1d7c37986e30102 0x572099c2750056)) (q (w 0x9a43ae8143007e 0x286418b806682bb 0xee4520839b028e 0x38c01582690102) (w 0x404035813302ba 0x25413a80bb0186 0x24b2033c27504d2 0x102204ac4a50682))) (q (q (w 0x9d42bf823f114a 0x119c210840d04c2 0x28643ea8329094e 0xac13483b9094a) (w 0x1b4a05dc06701ae 0x139467a86eb014e 0x129c23384210176 0x35c03382750772)) (q (w 0x5e406840a78056 0x3ac6218a688177 0x21ec3af851f0176 0x9d403384a5014e) (w 0xa72015c02b01ae 0x444160406782da 0x2604080090612 0xdcc0ef40a7843a))))) (q (q (q (q (w 0x10a404b82728187 0xc4413f8205037e 0x436540d78316 0x1dd2000c7050db6) (w 0xbc4268804109fa 0x1aec15b86270d86 0x10601586ab0d7a 0x293a071c84b0309)) (q (w 0x212c0c841019286 0x1e32088c0e300d6 0xc6413d804d03a6 0x1141af82fd040e) (w 0x244418315033a 0x10407481110102 0x96417840099096 0x57c36140418056))) (q (q (w 0x1aec020806b008b 0x1af415b862705b2 0x10601586ad0d56 0x8242dc82870409) (w 0x191c32e82db01a6 0x104001818b003a 0x37c0a941338012 0xe4404f82ab0ab6)) (q (w 0x1f418e828700f2 0x104074817901ae 0x5e0048133002e 0x9c2108a2f0259) (w 0xc4413f83d1037e 0x7fa013c18b0256 0x85c12080ab0516 0xc3ab85fd0f82)))) (q (q (q (w 0x1c8c25485ee81af 0xc06b830b05b6 0x9c14380790442 0xafc00b806b0002) (w 0x3a400480030266 0xd4c0ff40018082 0x8a45e882cf002f 0x21c0df82df04e6)) (q (w 0x204103827f040a 0x24020818b0002 0x26015800e8003 0x1b0c117806b0ef9) (w 0x403985e50012 0x55435d86ab0d5a 0x15c4313400f8056 0x183403680668083))) (q (q (w 0x1ac11d83b9056e 0x3c32280810012 0x872004c0010056 0x20452088c5086a) (w 0x71408a801d0c8a 0xac35586ad0002 0x1084077400f8012 0xee415b80771432)) (q (w 0x191400e8ba103b2 0x120c015800109da 0x189a004c00f0012 0x1b0c15b8a4104f2) (w 0x24040806b0d66 0x401586ab001e 0xee40ee865c8013 0x7432d86490c8e)))))) (q (q (q (q (q (w 0x48410e400f8002 0x29a007c001001e 0x3e007800901d2 0xce00e8cc10065) (w 0xcb400882a30185 0xf5c02140678002 0x3fc15e80128087 0x944120804302ee)) (q (w 0x3554002404380d6 0x94403380430cd2 0x3c019801b00d6 0x2019c0090002) (w 0x19a036c081020a 0x10c035837f04a2 0x3c019806d0036 0x55a007c0090002))) (q (q (w 0x62c001800106f2 0x1f41c8801d0cb6 0x27c145800f0012 0x62c0bc80e904fe) (w 0xa52019c00f0012 0xca021c2f709f2 0x2744021827f0102 0x62c0008179063a)) (q (w 0x2a9a019c009001e 0x62c000803302f2 0x191a019c009001e 0x124145800301ca) (w 0x240008033003a 0x63c1024043801e 0x62c00180430102 0x3c01980490516)))) (q (q (q (w 0x78a021c0090002 0x2b1c13881a70722 0x10c252805d154e 0x3c0c580330092) (w 0x177a000c0010012 0x534347852b029e 0x177a004c01d0c92 0x34c300820d02a2)) (q (w 0x2431082d9053e 0x1924323865b0002 0x5c40004009803a 0x2019c78d001f) (w 0x52417a40438152 0x2400086c5028e 0x19e0da800080bb 0x23140ee840d0311))) (q (q (w 0xee42768147034a 0x17403380330012 0x180a019c21d0086 0x1d442c9835100e2) (w 0x13427287210c6e 0x1ac0a181310fba 0x33400480010066 0x17608e80338002)) (q (w 0x19e3aa820f01b1 0x50c16d8bd30965 0xee42a7806b0fc2 0x17436c86f100ce) (w 0x2600480010066 0x2d1a019c17903d1 0x189c16c80fb17fa 0x1ab43558645056e))))) (q (q (q (q (w 0x18aa02ec0010056 0x17e02f85e9029e 0x19e32b8c790cb9 0x312036c24f0105) (w 0x13e0eb839b009e 0x1ce000826d04b9 0x48c021408380d6 0xfc1ad40838106)) (q (w 0x10c09f86ca813f 0x29e039806b057e 0x1b8c349802900bd 0xac37586f30086) (w 0x1ac15f84830002 0x10e05380730106 0x1d4423a8c050491 0x83c05389550002))) (q (q (w 0x18e202fc0010086 0x255401488d3029e 0x17c02687230eae 0xafc03580a70086) (w 0xa6000826d00e6 0xa432380670c91 0x4c400040298002 0x17e1de827c8087)) (q (w 0xee448487a903cd 0x2904048822680cf 0x24b450c817917a2 0x3a041c4a5101e) (w 0x174041800f8aa6 0xa41dc80090002 0x48409180428107 0x48400280290012)))) (q (q (q (w 0xa4004800116de 0x251c1ac8a32800b 0x203c0cf804383da 0x2402e8083000a) (w 0x83c1bb40058052 0xac35686ab0d7a 0xe402640298002 0xe6000824d057e)) (q (w 0x1ae42748c3f0099 0x2a8a02ec0010056 0x286446283370ab6 0x259c1e08b4d00b6) (w 0x17400d806b0a12 0x401c83b9001e 0x12007c009000a 0x347c1c9401b81ce))) (q (q (w 0x1cc03586db0286 0x5bc00d4039800a 0xa40a1803f00d6 0xa60078073000a) (w 0x25541a8807111a5 0x1d5c39186390b26 0x6c00081430052 0xe4039800500d6)) (q (w 0x25fc0a482268037 0x1400081790066 0x3c1dc892d101e 0x2a9a014c01b0012) (w 0x89c62381a106b2 0x24b401481490532 0x3c00d83b9101e 0x600280090002))))))) (q (q (q (q (q (q (w 0x16000820b0d8d 0x4363876708e9 0x3e00081088013 0x4ac1a183531871) (w 0x1d40b0401b8316 0xa6095834300f6 0xc440df8ac7002d 0x5e574836900ea)) (q (w 0x5046108c810801 0x436f86c503ea 0x81403d85cc8067 0x612005c00b05ee) (w 0xe603580010ec2 0xb1a02eca7f0a71 0x1746874071880e 0x343467685410dfe))) (q (q (w 0x1c41638149057e 0x3c08881430002 0x150415f400f8072 0x405f40398dd2) (w 0x1ce0a7803e80e3 0x4363803d0bcd 0x179c03186d2807b 0x743fa807080c7)) (q (w 0xb6402286ba80f7 0xadc2b7862700d6 0x11601586ad0d56 0x1a2c52d8a7f0fc1) (w 0x1c402280030292 0x1c4679807b001e 0x1b8c01986ea808b 0x11403d84b700d6)))) (q (q (q (w 0x31d467e403380e2 0x14cc2b3814919aa 0x52401e40838002 0x1ac36586d306aa) (w 0xf62bf80010d8e 0x18da048c14900f5 0x11cc2ee40a78a32 0x24053835b05b2)) (q (w 0xf40488143041e 0x11403880330106 0xc0c199400980f6 0x2437681491842) (w 0x15fc000804500f6 0x964038400980e2 0x49c02581288067 0x30442cf879f0136))) (q (q (w 0x6dc14d829702ca 0x181c17f80db0366 0xb6435a866302a2 0xadc31380fb0d5a) (w 0x1aec01585e50d56 0x189c16c857d0066 0x1ab435582b70c8a 0x1cc0b7403d8056)) (q (w 0x11601e800f0006 0x2141ac86f507a1 0x6c01380191872 0xf40c58033008a) (w 0x66004800f0002 0x3ec37584710de5 0x53c36286490c56 0x640a7809e8037))))) (q (q (q (q (w 0x7c200dc0190036 0x9e0008649032a 0x400283050bd5 0xba01ec063000b) (w 0x15fc002803d12aa 0x30843e580270332 0x1c42bf80010036 0xb6c28a40058032)) (q (w 0xc9c2e6875705ee 0x195c01886d50dda 0xac00286bd0316 0x3cc3914019801e) (w 0xac35e800f0032 0x1432b86d50dda 0x200c2828b468033 0x1466d86d5029e))) (q (q (w 0x6466d843f0032 0x524002c001000a 0x1bac68d86f28033 0x6e00086df0bd2) (w 0x1b0a013c03300d5 0xadc35786bb00ba 0x401586ad0d56 0xa406e8016805f)) (q (w 0x4017818b0182 0x27c0a18004802f 0x9c00480170036 0x1400c800f0066) (w 0x21c1c08046802f 0x3403a81d503c2 0x3741ca85cd0542 0x40c580290016)))) (q (q (q (w 0x1af40188009001e 0x64002802b002e 0x1c0c05786ec800b 0x5c00c85f70002) (w 0x1fd415a4005800a 0x48a004c01d0002 0x232005c55300d6 0x2e005800d8002)) (q (w 0x3e01580030d59 0x1401581150d55 0x142528093001e 0x2400080ba802f) (w 0xada00cc0050016 0xaf40a981ed033e 0x3ac252802b0356 0x123407680770842))) (q (q (w 0x204200dc009000a 0x1ac5fe86c305b6 0xac35686ab056e 0xd145078284803b) (w 0x7b462381a10912 0x6c00e819f07fa 0x3b40bf807713ee 0x400c848d01d6)) (q (w 0x140058009094a 0xadc06480408013 0x2e01586ad0d56 0x66000802b1275) (w 0x562005c1470015 0x1400c831b0002 0xab461282ad0012 0x50c00440198002)))))) (q (q (q (q (q (w 0x760ac81848037 0x5e00c80170002 0x96400b80010115 0x1bca00cc06b002f) (w 0x1b7c37186eb044a 0x32014c001004f 0x2c004400d8f1a 0x411e800e8017)) (q (w 0x1a4024400f801a 0x5c00d803f001e 0x22c0058005001a 0x14dc2bc400b8002) (w 0x1f84677868b19e2 0x2c00d82bf19ce 0x2e00b800100d6 0x189c35585930d85))) (q (q (w 0x1aec1aa80090286 0x435780190d66 0xcb4008400d8056 0x13c4180400f867e) (w 0x56405e86d08023 0xe4014401b8002 0xa2c0a1813c8053 0xa4128800f0022)) (q (w 0x2c00b800d00d6 0x7b2014c009000a 0x44154802901d6 0x240358251001e) (w 0x1400b800d0016 0x1d040be8634801f 0x6c05e86ff0e3e 0x3c0008c25021a)))) (q (q (q (w 0x600481430032 0x94400080eb0085 0x5c005800d0032 0x334c0594001800a) (w 0x262b58000800b 0x2005c2390001 0x46c000400d85d6 0x4608c8000801f)) (q (w 0x200bc1130001 0xb4400040198216 0xa608780008037 0x2015c1070001) (w 0x94c000402f85a6 0xe616480008067 0x201ec1bd0001 0xb34000403f8382))) (q (q (w 0x10e17680008083 0x2022c2550001 0xb1400040479066 0x12e58c80008093) (w 0x202ec2470001 0x60c00040639656 0x1ae3ed800080d3 0x2038c31f0001)) (q (w 0xce40004073996a 0x1de22e800080eb 0x203dc1c90001 0x14400040838346) (w 0x2160f2800080a3 0x2043c34b0001 0x7cc000408b86d6 0x23e04780008123))))) (q (q (q (q (w 0x201dc03b0001 0x86c000409386da 0x602b80008137 0x15e154818100a1) (w 0x82456688b30f6d 0xb9c069409f843e 0x2be4258280814f 0x26e04d833d14d1)) (q (w 0x2ce00c802b02d5 0x7f40cd82a500a1 0xbf202bc057007a 0x40401180210092) (w 0x8e040808b054e 0xee408281f90131 0x1263ca808d015e 0xed450c896b1189))) (q (q (w 0x87c04683b9046a 0x1e5402480af0136 0x29c36140498012 0x26635682b70c4e) (w 0x1aec36189d70d79 0xdd41b3409b8d82 0x1ea44628b4d12ce 0xbbc69a40a78772)) (q (w 0x98466980cf009a 0x2bc0c98486815f 0x29c20681c50842 0x14024808b0012) (w 0x564044400584c2 0x232002c033000a 0x140048c3f0046 0x1abc11286c2800b)))) (q (q (q (w 0xca011c6b30d76 0x7e4280404981c6 0x24401f81011582 0x2261dc8d57000a) (w 0x23140fd84a30511 0xa8c03483b5020a 0x22419282350a02 0xee400280091aae)) (q (w 0x7ec2ad80508113 0x10744b5805b1432 0xee40488101014e 0x16e002803300ce) (w 0x16c03c88c10529 0x1402483b90112 0x5640c28032800b 0x4d40d44005800a))) (q (q (w 0xf4c171835700a6 0x208c0e880b509b2 0x98400480070466 0xc4c25c40078062) (w 0x1fc1cd84990692 0x1c049818d066a 0x184019800502f2 0x1bc01d40078066)) (q (w 0x26c2b78197017e 0x1c017803305aa 0x2d409b8a44800f 0x10602080068063) (w 0x13452281d104ad 0x5ec130856f0456 0x1c0028363079a 0x1bca003c1790082)))))))) (q (q (q (q (q (q (w 0x1bac37686df0f8e 0x1e00380328083 0x12610284910371 0x13fc02481fd172d) (w 0x3c2029c03d14d2 0xcbc0ba842501ea 0xe641b3832106de 0x7e40fb806309f2)) (q (w 0xdc01c830d00a6 0xd940cd803f0012 0x140038179007a 0x66c1b880930016) (w 0xf4003800506ca 0x87c3ef405b82f2 0x19e16586ae80c3 0x1d3c38382250e4d))) (q (q (w 0x5436f407f8eba 0x2e200ac6eb0dc6 0x55c1df80ed00aa 0x6ec064814f002a) (w 0x1f3a02ac261029a 0x8c0a2883702ce 0x9841598055004e 0x2401b8039061a)) (q (w 0x1c00280610336 0x5e401f803d0ade 0xbe4566405580b6 0x1ec039800d0412) (w 0xd5a021c2d50086 0x1bcc31586e3008e 0x16e03780478012 0x2402d82b10d85)))) (q (q (q (w 0x18842218b7880b7 0x1924327865d10f2 0x16c01d82b280c3 0xb54130804300c2) (w 0x1c1a7802f0012 0x263a037c055000a 0x5ec0a682b70192 0x1ce13081eb0402)) (q (w 0xd840bd8265056d 0x8ac2b780730016 0xe2c32e407384c2 0x1ce130822b00e6) (w 0x16c02389ab13f9 0xb9c030407b8ade 0x186324865d0c42 0x8ac01d807300f6))) (q (q (w 0x26ac033407384c2 0x193c43c87f680cf 0x1cc159801500ce 0x1bc115800904c2) (w 0xcc02a80070ade 0xb8c4a080b4800f 0x1560d48015809a 0x1732033c01b000d)) (q (w 0x15bc1ae85d90422 0x4400780bf00df 0x15bc0338007000a 0xac00c806e80e7) (w 0x3e4002826100aa 0x1cc2b78067000e 0x27a02ac56f017e 0x3c038816b02d2))))) (q (q (q (q (w 0x3e002835d0022 0x1b0c35989410c4d 0xa4c04c4011931e 0x4402d8047060e) (w 0x184008c2610076 0x3e4100807502f6 0xec007800506ba 0x16e003806700aa)) (q (w 0x32413581c501ed 0x11c00880ab0516 0x46130803b00f6 0x197431089450c91) (w 0x47c05080110c9e 0x2cec1dc802d127a 0xa8c04f87e70166 0xa0c007805b0412))) (q (q (w 0x1c07c835d0076 0x140338055069e 0x9c15c82b4800f 0x5ec047802304c2) (w 0x15bc03382010406 0x1fa007c009000e 0x15bc01180271166 0x1c004800f0412)) (q (w 0x2f440e340078066 0x1ac0c5832308da 0x14a007c005000e 0xa2c0048037031e) (w 0x21c01081ff15d2 0x251c24b807d00d2 0x62c001803d02f2 0x460028007001e)))) (q (q (q (w 0x125c27c84f702ad 0x23c0ff828b00d6 0x441888201010a 0x1c007818b0006) (w 0x982003c033000a 0x734215400f8276 0x3c01a825f01c2 0xfc0248a4f0652)) (q (w 0xf419d819b0016 0x5e400280070012 0x2c429683da801f 0x132008c00b04ce) (w 0x14f4065853d0062 0x3c0fe849d0652 0x140bc800904c2 0x863bd801e801f))) (q (q (w 0xe0c668400f801e 0x24a011c0bf0a7e 0x52c1ca400f801e 0x4605b801101c2) (w 0xe641f9816306cd 0xe5407080970162 0x2c05b8011006a 0x52008c0390012)) (q (w 0xb74411853d01fa 0x44016c103016a 0x66c049803f0012 0x9840bc803d0676) (w 0x1400781f9000e 0x8c0a782288023 0xcec00780110012 0xf4002800702f2)))))) (q (q (q (q (q (w 0x141b88020801f 0x3e00d800f02f2 0x460ed807902d1 0x2c8c33982fb19d1) (w 0xb5402180111986 0x3c035836300ba 0x2c32008c0050012 0xc84296879d024a)) (q (w 0x1e41038229009e 0x440b9816b008a 0x14003806b06c6 0x45c1004011801e) (w 0x6ec0c9812f03c2 0x8ac051814d056e 0x27d40098043005e 0x98429e817906c6))) (q (q (w 0x440078005000e 0x6e01682608027 0x6a009c0090026 0x4c005802f001a) (w 0x84004800f0022 0x176429f82108017 0xac00c80830cca 0x5416e400d8016)) (q (w 0x98429e804d0a7a 0x2c07c8009001a 0x81c0358a948017 0x14007800b031a) (w 0x115c4ed400b8066 0x78c15182bb068e 0x5e41bd807703da 0x252006c0050066)))) (q (q (q (w 0x129403180bb0772 0x14003800b0066 0xa2c05580028017 0x69c02b82010412) (w 0x62c0038051054a 0x12a001c0050016 0x1e04082fd03b6 0x1401e837d02d1)) (q (w 0x2e0018029002e 0xf400580070041 0x14001800102e6 0x51c625400f8066) (w 0x24ec43d852509e6 0x5cc003826102b6 0x401e82bb011e 0x40b9800b001a))) (q (q (w 0xcc0078003000a 0x2040bc8c38800f 0xc000803d0622 0xcc00280070316) (w 0xe66982630003 0x1625f81ef01a9 0x1e29f80a90001 0x1394375887f0009)) (q (w 0x1c0f4853f009a 0xc0bc8261019e 0x139411140038002 0xe00080030caa) (w 0x98429e80250d75 0x142001c0010006 0x4e2002c2a9030e 0x2437140078aa6))))) (q (q (q (q (w 0x154403684548017 0x24d4005400d841e 0x1e94375814f0c56 0x2e37580010de6) (w 0x32007c4a10099 0x46389871b0ce2 0x317c005804d0a7a 0x2e00084830a8e)) (q (w 0x1b7c2d4853d0df1 0x400380010016 0x462f87d3000f 0x1a1c006875c8017) (w 0x317c02685330e9e 0x1c00084830016 0x462f8007014a 0x317c358804c800f))) (q (q (w 0x413780070002 0x2e00e80078176 0x9a006c1c30001 0x4e004800b096e) (w 0xca424e817b17c9 0x53c2fd820d00ca 0x1c9c1aa89350c7a 0x34299875d0e9e)) (q (w 0x13ac00481790026 0x56a006c00b0002 0x2c3838001184a 0x2e00580ad001a) (w 0x192c003828d0cb5 0xad2003c0010016 0x2c00386530a76 0x2005c09d000f)))) (q (q (q (w 0x14ec29e85470022 0x2c29e87150942 0x83460585ec801b 0x17c48040118412) (w 0x5ec008884500b2 0x400684a5154e 0x5e400584a10a7a 0x360058553000e)) (q (w 0x46006826d0001 0x14152880f03d9 0x10341958bac800b 0x12940028ca50af6) (w 0x24390871307a6 0x13942bf80070022 0x2dbc001800d0002 0x2a001c001001a))) (q (q (w 0x1162002c0030a9e 0x18dc0a686171a4e 0x2439083d306ae 0x13943a787130ea2) (w 0xe0008003000a 0xc32a84e50585 0x3440c240038002 0x1c6c5f985ec800b)) (q (w 0x14f437c87150e26 0x30946108041009a 0x46128179000a 0xc6128149055a) (w 0x31c35d40058002 0x139437586170bea 0xc0a48001003e 0xf)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1294451),(2,1687667),(3,12215058547),(4,219),(7,7718420544),(25,114),(38,966766),(188,1859699),(194,15435980910),(229,8892267458776789426201),(275,797231703320035375),(310,16107036719),(342,16643940462),(343,1121528813870399664),(684,85769893863452),(1031,1121528813870244013),(1161,4612194984015260295197),(1187,1085494518957400233),(1463,15435948079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574522 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1c2c38a89130e35 0x13429e85590e26 0x251c113400b801e 0x614006c2af101e) (w 0x40a481790016 0x2600181430012 0x24136800d16dd 0xc0a481790002)) (q (w 0x1400382ad0013 0x1d3c1dc81ca8017 0x9b437586170e26 0x1c004800b09ca) (w 0xc0a38001000a 0x66 0x0 0x0))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h80 h95 h96 h97 h107 h112 h117 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1177 u95 95) u119 119),(R Z2191 u171 171),Z3919⟩,⟨Z346,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z4010⟩,⟨Z634,(R u63 Z1571 63),(R (R Z2910 u119 119) u128 128),(R Z4109 u117 117)⟩,⟨Z948,Z1958,(R u63 Z3242 63),Z948⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R u112 Z2268 112),Z3940⟩,⟨(R u65 Z437 65),Z1418,Z2652,(R Z4029 u117 117)⟩,⟨Z669,(R u98 Z1739 98),(R Z2962 u123 123),(R Z4128 u117 117)⟩,⟨(R u82 Z997 82),Z2014,Z3488,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2337,Z3962⟩,⟨Z512,(R (R Z1471 u61 61) u157 157),Z2706,Z4048⟩,⟨(R u80 Z805 80),(R u98 Z1826 98),(R u63 Z3035 63),(R Z4153 u117 117)⟩,⟨Z1063,(R u112 Z2052 112),Z3639,Z1063⟩⟩,⟨⟨Z309,(R u82 Z1329 82),(R u112 (R u80 Z2474 80) 112),Z3982⟩,⟨(R Z561 u107 107),Z1513,(R u63 Z2817 63),(R (R Z4068 u96 96) u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R (R Z3120 u123 123) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z2114 u97 97) u107 107),Z3899,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1182,(R Z2195 u171 171),Z3924⟩,⟨(R (R Z374 u16 16) u136 136),(R (R Z1393 u95 95) u123 123),(R Z2619 u179 179),Z4014⟩,⟨Z651,(R Z1628 u160 160),Z2922,(R Z4113 u126 126)⟩,⟨Z960,(R Z1983 u167 167),(R u63 Z3246 63),Z960⟩⟩,⟨⟨Z161,(R Z1234 u96 96),Z2281,Z3945⟩,⟨(R u65 Z447 65),Z1429,Z2680,(R Z4033 u126 126)⟩,⟨(R (R Z694 u16 16) u142 142),Z1746,Z2994,(R Z4132 u126 126)⟩,⟨(R u82 Z1008 82),Z2021,Z3495,(R u82 Z1008 82)⟩⟩,⟨⟨Z262,Z1286,(R u112 Z2359 112),(R Z3966 u96 96)⟩,⟨Z522,(R u125 Z1482 125),(R (R Z2722 u61 61) u181 181),(R Z4054 u107 107)⟩,⟨(R u112 (R u80 Z812 80) 112),(R u98 Z1837 98),Z3075,(R Z4157 u126 126)⟩,⟨Z1076,Z2056,Z3771,Z1076⟩⟩,⟨⟨Z330,Z1341,Z2488,Z3986⟩,⟨Z565,Z1525,(R u63 Z2824 63),(R Z4073 u96 96)⟩,⟨(R u82 Z902 82),(R u34 Z1923 34),(R u127 (R u125 Z3163 125) 127),(R u82 Z902 82)⟩,⟨Z1129,(R u98 Z2145 98),(R Z3903 u96 96),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,Z2231,Z3930⟩,⟨(R u80 Z387 80),Z1400,Z2630,(R Z4019 u96 96)⟩,⟨Z657,(R (R Z1632 u16 16) u160 160),(R (R Z2934 u61 61) u185 185),(R Z4118 u107 107)⟩,⟨Z964,Z1991,(R u63 Z3268 63),Z964⟩⟩,⟨⟨(R u1 Z213 1),Z1260,(R (R Z2302 u61 61) u173 173),Z3951⟩,⟨Z455,(R Z1441 u96 96),Z2691,(R Z4039 u107 107)⟩,⟨Z724,Z1778,(R Z3016 u126 126),(R Z4144 u117 117)⟩,⟨Z1027,Z2041,Z3521,Z1027⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1303 18),(R u112 Z2370 112),Z3974⟩,⟨Z539,(R u125 Z1493 125),Z2755,Z4059⟩,⟨(R u112 (R u80 Z821 80) 112),Z1852,(R Z3094 u188 188),(R (R Z4161 u117 117) u126 126)⟩,⟨(R u18 Z1083 18),Z2065,Z3848,(R u18 Z1083 18)⟩⟩,⟨⟨Z335,(R Z1364 u155 155),(R (R Z2539 u97 97) u117 117),(R Z3995 u107 107)⟩,⟨(R u80 Z604 80),(R (R Z1550 u96 96) u126 126),(R Z2881 u184 184),(R Z4077 u96 96)⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),(R (R Z3199 u61 61) u190 190),(R u82 Z909 82)⟩,⟨(R Z1153 u151 151),(R u98 Z2154 98),Z3911,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1211,(R u112 Z2262 112),Z3936⟩,⟨Z406,Z1407,(R Z2643 u119 119),Z4024⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R u125 Z2945 125),(R Z4122 u107 107)⟩,⟨(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),Z3317,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1267,(R u125 Z2322 125),Z3957⟩,⟨Z504,(R Z1446 u96 96),Z2699,Z4044⟩,⟨(R u80 Z755 80),(R (R Z1794 u97 97) u107 107),(R u63 Z3025 63),Z4148⟩,⟨Z1046,(R u112 Z2045 112),Z3582,Z1046⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R u63 Z2398 63),Z3978⟩,⟨Z546,Z1503,(R u63 Z2808 63),Z4063⟩,⟨(R u18 (R u1 Z838 1) 18),Z1875,Z3113,Z4165⟩,⟨(R u82 Z1103 82),Z2097,Z3868,(R u82 Z1103 82)⟩⟩,⟨⟨Z342,Z1370,(R u34 (R u18 Z2561 18) 34),Z4006⟩,⟨Z618,(R u63 Z1563 63),Z2904,(R Z4103 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1944 98),(R u63 Z3234 63),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1158,Z2172,Z3915,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1179 u95 95) u119 119),(R Z2192 u171 171),Z3921⟩,⟨Z347,(R (R Z1390 u95 95) u123 123),Z2594,Z4011⟩,⟨Z647,(R u63 Z1572 63),(R Z2911 u128 128),Z4110⟩,⟨Z950,Z1970,(R u63 Z3243 63),Z950⟩⟩,⟨⟨(R u65 Z130 65),Z1224,Z2269,Z3942⟩,⟨(R u65 Z440 65),Z1423,Z2671,Z4030⟩,⟨Z670,(R u98 Z1740 98),Z2965,Z4129⟩,⟨(R u82 Z998 82),Z2015,Z3489,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1282,Z2339,Z3963⟩,⟨Z518,(R (R Z1473 u61 61) u157 157),Z2710,(R Z4049 u126 126)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1827 98),(R u63 Z3036 63),Z4154⟩,⟨(R Z1071 u117 117),Z2053,Z3641,(R Z1071 u117 117)⟩⟩,⟨⟨Z310,(R u82 Z1331 82),(R u112 (R u80 Z2476 80) 112),Z3983⟩,⟨(R Z562 u107 107),Z1514,(R u63 Z2820 63),(R Z4069 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1893,(R Z3121 u123 123),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1115 82),(R (R Z2116 u97 97) u107 107),Z3900,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1184,(R Z2196 u171 171),(R Z3925 u96 96)⟩,⟨(R (R Z378 u16 16) u136 136),Z1394,(R Z2620 u179 179),(R Z4016 u126 126)⟩,⟨Z652,(R (R Z1629 u16 16) u160 160),Z2927,(R Z4114 u107 107)⟩,⟨Z961,(R Z1984 u167 167),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z961⟩⟩,⟨⟨(R Z188 u66 66),Z1235,(R (R Z2297 u61 61) u173 173),(R Z3946 u96 96)⟩,⟨(R u65 Z449 65),Z1430,Z2681,Z4034⟩,⟨(R (R Z695 u16 16) u142 142),Z1751,Z2995,Z4141⟩,⟨(R u82 Z1009 82),Z2027,Z3496,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1290 18),Z2362,Z3969⟩,⟨Z525,Z1490,(R (R Z2724 u61 61) u181 181),Z4055⟩,⟨(R u80 Z814 80),(R u98 Z1839 98),Z3091,(R Z4158 u117 117)⟩,⟨(R u18 Z1077 18),(R u112 Z2057 112),Z3800,(R u18 Z1077 18)⟩⟩,⟨⟨Z332,Z1343,Z2499,(R Z3987 u96 96)⟩,⟨(R (R Z590 u16 16) u140 140),Z1532,(R u63 Z2826 63),(R (R Z4074 u96 96) u117 117)⟩,⟨(R u82 Z903 82),(R u34 Z1924 34),(R u127 (R u125 Z3166 125) 127),(R u82 Z903 82)⟩,⟨Z1133,(R u98 Z2148 98),Z3906,Z1133⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,Z2232,Z3933⟩,⟨(R u80 Z393 80),Z1401,Z2636,Z4020⟩,⟨Z658,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u61 61) u185 185),(R (R Z4119 u107 107) u117 117)⟩,⟨Z966,Z1997,(R u63 Z3269 63),Z966⟩⟩,⟨⟨(R u65 Z221 65),Z1262,(R u125 Z2308 125),Z3954⟩,⟨Z486,(R Z1442 u96 96),Z2693,Z4040⟩,⟨Z736,Z1779,(R u63 Z3019 63),Z4145⟩,⟨Z1032,(R u112 Z2042 112),Z3525,Z1032⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1306 18),(R Z2380 u126 126),Z3975⟩,⟨Z541,(R Z1494 u95 95),Z2795,(R Z4060 u117 117)⟩,⟨(R (R u80 Z824 80) u96 96),Z1854,(R Z3096 u188 188),Z4162⟩,⟨(R u18 Z1087 18),Z2076,Z3849,(R u18 Z1087 18)⟩⟩,⟨⟨Z336,(R Z1366 u155 155),(R u34 (R u18 Z2551 18) 34),(R Z3996 u107 107)⟩,⟨(R u80 Z608 80),(R u63 Z1557 63),(R Z2883 u184 184),(R (R Z4078 u96 96) u126 126)⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),(R (R Z3200 u61 61) u190 190),(R u82 Z910 82)⟩,⟨(R Z1154 u151 151),(R u98 Z2157 98),Z3912,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1212,Z2265,Z3937⟩,⟨(R u1 Z414 1),Z1411,(R (R Z2645 u119 119) u123 123),Z4026⟩,⟨Z664,(R u98 Z1735 98),Z2947,(R (R Z4123 u107 107) u126 126)⟩,⟨(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3324,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1271,(R Z2324 u111 111),Z3958⟩,⟨(R Z507 u66 66),Z1447,Z2701,(R Z4045 u117 117)⟩,⟨Z761,(R (R Z1796 u97 97) u107 107),(R u63 Z3029 63),Z4149⟩,⟨Z1048,(R u112 Z2046 112),Z3602,Z1048⟩⟩,⟨⟨Z304,(R u82 Z1323 82),(R u63 Z2399 63),Z3979⟩,⟨Z550,Z1504,(R u63 Z2811 63),(R Z4064 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1877,Z3117,(R Z4166 u126 126)⟩,⟨(R u82 Z1107 82),Z2100,Z3895,(R u82 Z1107 82)⟩⟩,⟨⟨Z343,Z1375,(R u98 (R u82 Z2577 82) 98),(R Z4007 u117 117)⟩,⟨Z621,(R u63 Z1566 63),(R (R Z2906 u119 119) u128 128),Z4104⟩,⟨Z917,(R u98 Z1948 98),(R u63 Z3235 63),Z917⟩,⟨Z1161,Z2175,Z3916,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1180 u95 95) u119 119),(R Z2193 u171 171),Z3922⟩,⟨Z348,(R Z1391 u123 123),(R Z2615 u179 179),Z4012⟩,⟨Z648,(R u63 Z1573 63),Z2912,Z4111⟩,⟨Z951,(R Z1979 u167 167),(R u63 Z3244 63),Z951⟩⟩,⟨⟨Z139,Z1227,(R Z2273 u107 107),Z3943⟩,⟨(R u65 Z443 65),Z1424,Z2678,Z4031⟩,⟨Z671,(R u98 Z1742 98),Z2966,Z4130⟩,⟨(R u82 Z1000 82),Z2017,Z3491,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1283,(R u112 Z2356 112),Z3964⟩,⟨Z519,Z1479,Z2716,(R Z4050 u96 96)⟩,⟨(R u80 Z808 80),(R u98 Z1828 98),(R u63 Z3037 63),Z4155⟩,⟨(R Z1072 u117 117),(R u112 Z2054 112),Z3670,(R Z1072 u117 117)⟩⟩,⟨⟨Z320,(R u82 Z1332 82),(R u112 (R u80 Z2479 80) 112),Z3984⟩,⟨(R Z563 u107 107),Z1515,(R u63 Z2821 63),(R Z4071 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1901 u97 97) u117 117),(R (R Z3122 u123 123) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),Z2117,Z3901,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1190,Z2223,Z3928⟩,⟨Z383,Z1395,Z2623,Z4017⟩,⟨Z653,(R (R Z1630 u16 16) u160 160),Z2932,(R Z4116 u107 107)⟩,⟨Z962,Z1985,(R u63 Z3265 63),Z962⟩⟩,⟨⟨(R Z190 u66 66),Z1248,(R (R Z2299 u61 61) u173 173),Z3949⟩,⟨(R u65 Z450 65),Z1436,Z2682,(R Z4035 u96 96)⟩,⟨(R u80 Z699 80),Z1763,Z3007,Z4142⟩,⟨(R u82 Z1011 82),(R u112 Z2039 112),Z3498,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1293 18),Z2364,(R Z3970 u107 107)⟩,⟨Z530,(R u125 Z1491 125),(R (R Z2726 u61 61) u181 181),Z4057⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1841 98),(R Z3092 u188 188),(R Z4159 u117 117)⟩,⟨(R u18 Z1081 18),Z2060,Z3823,(R u18 Z1081 18)⟩⟩,⟨⟨Z333,Z1345,Z2512,(R Z3988 u96 96)⟩,⟨(R u80 Z597 80),Z1534,Z2859,(R Z4075 u96 96)⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R (R u125 (R Z3175 u117 117) 125) u126 126),(R u82 Z906 82)⟩,⟨Z1135,(R u98 Z2151 98),(R Z3907 u107 107),Z1135⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1199,Z2233,Z3934⟩,⟨Z395,Z1404,(R (R Z2641 u119 119) u123 123),Z4022⟩,⟨Z659,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u61 61) u185 185),(R Z4120 u107 107)⟩,⟨Z967,(R (R Z2005 u111 111) u119 119),(R u63 Z3271 63),Z967⟩⟩,⟨⟨(R u65 Z225 65),Z1264,(R u125 Z2310 125),Z3955⟩,⟨Z488,(R Z1443 u96 96),Z2696,Z4042⟩,⟨(R u80 Z751 80),Z1791,(R u63 Z3023 63),Z4146⟩,⟨Z1038,Z2043,Z3553,Z1038⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1308 18),(R u63 Z2394 63),(R Z3976 u117 117)⟩,⟨Z543,Z1500,(R (R Z2801 u117 117) u126 126),Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z3111,Z4163⟩,⟨(R u18 Z1094 18),Z2077,Z3854,(R u18 Z1094 18)⟩⟩,⟨⟨Z340,(R Z1367 u155 155),(R u34 (R u18 Z2557 18) 34),Z3998⟩,⟨(R u80 Z610 80),(R u63 Z1560 63),(R Z2884 u184 184),Z4091⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),(R (R Z3201 u61 61) u190 190),(R u82 Z912 82)⟩,⟨(R Z1155 u151 151),(R u98 Z2158 98),(R Z3913 u117 117),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1214,(R u112 Z2266 112),Z3938⟩,⟨(R u1 Z426 1),Z1412,(R (R Z2646 u119 119) u123 123),Z4027⟩,⟨Z665,(R u98 Z1736 98),(R u125 Z2955 125),Z4126⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3328,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1273,Z2329,Z3959⟩,⟨(R Z509 u66 66),(R (R Z1469 u61 61) u157 157),Z2703,Z4046⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1798 u97 97) u107 107),(R u63 Z3030 63),Z4150⟩,⟨Z1051,Z2047,Z3613,Z1051⟩⟩,⟨⟨Z307,(R u82 Z1325 82),(R u63 Z2401 63),(R Z3980 u126 126)⟩,⟨Z555,Z1507,(R u63 Z2814 63),(R Z4065 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,(R (R Z3118 u123 123) u128 128),(R Z4167 u126 126)⟩,⟨(R u82 Z1109 82),(R (R Z2111 u97 97) u107 107),Z3896,(R u82 Z1109 82)⟩⟩,⟨⟨Z344,Z1381,(R u98 (R u82 Z2583 82) 98),(R Z4008 u117 117)⟩,⟨Z622,(R u63 Z1568 63),(R (R Z2907 u119 119) u128 128),Z4107⟩,⟨Z935,(R u98 Z1950 98),(R u63 Z3236 63),Z935⟩,⟨Z1167,Z2183,(R Z3917 u126 126),Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),(R Z2194 u171 171),Z3923⟩,⟨Z349,(R (R Z1392 u95 95) u123 123),(R Z2616 u179 179),Z4013⟩,⟨Z650,Z1617,Z2916,Z4112⟩,⟨Z952,(R Z1982 u167 167),(R u63 Z3245 63),Z952⟩⟩,⟨⟨Z146,(R Z1229 u96 96),Z2276,Z3944⟩,⟨(R u65 Z446 65),Z1428,Z2679,Z4032⟩,⟨(R (R Z692 u16 16) u142 142),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2989,Z4131⟩,⟨(R u82 Z1007 82),Z2018,Z3493,(R u82 Z1007 82)⟩⟩,⟨⟨Z244,Z1285,(R u112 Z2357 112),Z3965⟩,⟨Z521,(R u125 Z1480 125),(R (R Z2721 u61 61) u181 181),Z4053⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1836 98),Z3071,Z4156⟩,⟨(R Z1074 u117 117),(R u112 Z2055 112),Z3756,(R Z1074 u117 117)⟩⟩,⟨⟨Z329,Z1337,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3985⟩,⟨(R Z564 u107 107),Z1516,(R u63 Z2823 63),(R Z4072 u96 96)⟩,⟨(R u82 Z901 82),(R (R Z1903 u97 97) u117 117),(R u127 (R u125 Z3162 125) 127),(R u82 Z901 82)⟩,⟨Z1126,(R u34 Z2137 34),Z3902,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,Z2227,(R Z3929 u107 107)⟩,⟨(R u80 Z384 80),Z1399,Z2624,Z4018⟩,⟨Z656,(R (R Z1631 u16 16) u160 160),(R (R Z2933 u61 61) u185 185),(R Z4117 u107 107)⟩,⟨Z963,Z1988,(R u63 Z3266 63),Z963⟩⟩,⟨⟨(R u1 Z200 1),Z1259,(R (R Z2300 u61 61) u173 173),(R Z3950 u107 107)⟩,⟨(R u65 Z452 65),Z1440,Z2690,Z4038⟩,⟨Z722,Z1764,(R Z3012 u126 126),(R Z4143 u117 117)⟩,⟨Z1023,Z2040,Z3500,Z1023⟩⟩,⟨⟨Z277,(R u18 Z1299 18),(R u112 Z2368 112),Z3971⟩,⟨Z531,(R u125 Z1492 125),Z2753,Z4058⟩,⟨(R u112 (R u80 Z818 80) 112),Z1850,(R Z3093 u188 188),(R Z4160 u117 117)⟩,⟨(R u18 Z1082 18),Z2064,Z3847,(R u18 Z1082 18)⟩⟩,⟨⟨Z334,(R Z1363 u155 155),(R (R Z2537 u97 97) u117 117),Z3994⟩,⟨(R u80 Z598 80),(R (R Z1549 u96 96) u126 126),(R Z2880 u184 184),(R Z4076 u96 96)⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R (R Z3198 u61 61) u190 190),(R u82 Z907 82)⟩,⟨Z1136,(R u98 Z2152 98),Z3908,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1202,(R u112 Z2261 112),(R Z3935 u117 117)⟩,⟨(R u80 Z399 80),Z1406,(R (R Z2642 u119 119) u123 123),(R Z4023 u107 107)⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R u125 Z2943 125),(R Z4121 u107 107)⟩,⟨Z969,(R Z2006 u111 111),(R u63 Z3273 63),Z969⟩⟩,⟨⟨(R u65 Z226 65),Z1265,(R u125 Z2319 125),(R Z3956 u117 117)⟩,⟨Z491,(R Z1445 u96 96),Z2697,Z4043⟩,⟨(R u80 Z752 80),(R (R Z1793 u97 97) u107 107),(R u63 Z3024 63),Z4147⟩,⟨Z1043,Z2044,Z3559,Z1043⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1316 82),(R u63 Z2396 63),Z3977⟩,⟨Z544,Z1501,(R (R Z2804 u117 117) u126 126),Z4062⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z3112,(R Z4164 u126 126)⟩,⟨(R u18 Z1095 18),Z2096,Z3866,(R u18 Z1095 18)⟩⟩,⟨⟨Z341,Z1369,(R u34 (R u18 Z2560 18) 34),Z4005⟩,⟨Z615,(R u63 Z1562 63),Z2898,Z4097⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R u63 Z3233 63),(R u82 Z914 82)⟩,⟨Z1156,(R u98 Z2160 98),Z3914,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1215,(R u112 Z2267 112),(R Z3939 u126 126)⟩,⟨(R u65 Z434 65),Z1413,Z2647,Z4028⟩,⟨Z666,(R u98 Z1737 98),(R u125 Z2956 125),Z4127⟩,⟨(R u18 Z985 18),Z2011,Z3378,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1274,Z2335,(R Z3960 u126 126)⟩,⟨(R Z511 u66 66),(R (R Z1470 u61 61) u157 157),Z2704,Z4047⟩,⟨(R u80 Z804 80),(R u34 Z1811 34),(R u63 Z3031 63),(R Z4152 u126 126)⟩,⟨Z1052,(R u112 Z2051 112),Z3632,Z1052⟩⟩,⟨⟨Z308,(R u82 Z1328 82),(R u63 Z2402 63),Z3981⟩,⟨(R Z560 u107 107),Z1510,(R u63 Z2815 63),(R Z4067 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,(R (R Z3119 u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1113 82),(R (R Z2112 u97 97) u107 107),Z3897,(R u82 Z1113 82)⟩⟩,⟨⟨Z345,(R Z1388 u95 95),(R u98 (R u82 Z2586 82) 98),Z4009⟩,⟨Z628,(R u63 Z1569 63),(R (R Z2909 u119 119) u128 128),Z4108⟩,⟨Z941,Z1955,(R u63 Z3241 63),Z941⟩,⟨(R Z1176 u95 95),Z2184,Z3918,(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
