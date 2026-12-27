import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 138554706460786) (lf 548871) (lf 548871)) (lf 101717107974297) (lf 6376054863) (lf 3539291)) (node (lf 1269787) (lf 118211393167559) (lf 1630362445917470762) (lf 3383707)) (node (lf 125356406571176) (lf 102158438020455122562727954) (lf 9298262528114529304756) (lf 13825064995)) (node (lf 132503030849709) (lf 123709622493337) (lf 3178789) (lf 16912449603))) (node (node (lf 909820593553129612) (lf 103366643826842) (lf 133606435250403) (lf 3408231)) (node (lf 120409073901723) (lf 120410416455883) (lf 68726792478765) (lf 123155503644696)) (node (lf 1384489) (lf 14564368595) (lf 68727329366077) (lf 119858445107246)) (node (lf 102266796671155) (lf 120960977617098) (lf 3162419) (lf 126458199326806))) (node (node (lf 117108525703317) (lf 103916399599773) (lf 1612345848116297798) (lf 3244397)) (node (lf 157232243359766) (lf 7315628109) (lf 7584194665) (lf 117658213859356)) (node (lf 102816082665643) (lf 12617996333166656897094) (lf 2072825) (lf 12214640694)) (node (lf 12685058197) (lf 53332555702301) (lf 3375425) (lf 15369764960))) (node (node (lf 84023517546404981246148614) (lf 811075) (lf 66528037642281) (lf 3342709)) (node (lf 123705863938201) (lf 7584096335) (lf 1099011914909499570) (lf 113260301500446)) (node (lf 12685025453) (lf 66526963769431) (lf 3449251) (lf 128655343566906)) (node (lf 101167352037526) (lf 139103322218701) (lf 3244363) (lf 16644874360)))) (node (node (node (lf 4765048839) (lf 1531963) (lf 1843297) (lf 3318163)) (node (lf 32437673615379) (lf 117661570236615) (lf 130307900334251) (lf 3506559)) (node (lf 56628540153895) (lf 133605361377491) (lf 66528306077753) (lf 1876003)) (node (lf 131953275011240) (lf 52233044189267) (lf 3309861) (lf 13825253454))) (node (node (lf 13892837519) (lf 4094124085) (lf 827491) (lf 3178857)) (node (lf 121506840682651) (lf 14698520779) (lf 110016824868412175078228012) (lf 128653061865496)) (node (lf 11879653543) (lf 14832836821) (lf 1711436585663037500) (lf 126455514972206)) (node (lf 7852171315) (lf 120410617757850) (lf 3391797) (lf 136353804124246))) (node (node (lf 17044108140563) (lf 1135011022429913244) (lf 128108608643271) (lf 3375473)) (node (lf 1288081172555055126) (lf 1062970472097464460) (lf 1990771) (lf 15369207836)) (node (lf 129205167038635) (lf 119311441748167) (lf 2040033) (lf 131953610063926)) (node (lf 31339772698647) (lf 105181121517887267174711324) (lf 3506497) (lf 133055940280416))) (node (node (lf 118209782210711) (lf 1745097) (lf 132506789404873) (lf 3424633)) (node (lf 352291) (lf 925773) (lf 66528306159701) (lf 10604027934)) (node (lf 1433647) (lf 53332287332377) (lf 3383707) (lf 138550948364346)) (node (lf 3825655849) (lf 8265136760400524181660) (lf 3162451) (lf 131956831289446)))) (node (node (node (lf 1269901) (lf 32439015923739) (lf 15101304993) (lf 3490145)) (node (lf 10671595675) (lf 15638012103) (lf 129758144512170) (lf 10200834072)) (node (lf 88858040197222780681601030) (lf 133055538446547) (lf 1693419988130267192) (lf 16241279011)) (node (lf 63225878454323) (lf 52232909905995) (lf 3162411) (lf 131955220676686))) (node (node (lf 3422740499) (lf 68723570860085) (lf 1876195) (lf 3342697)) (node (lf 103914654638221) (lf 15772278987) (lf 132507057873069) (lf 138548666662936)) (node (lf 15637815465) (lf 52232775721043) (lf 16980549853) (lf 136351119769646)) (node (lf 93091568025198314593337364) (lf 68725987057755) (lf 3473719) (lf 15369715802))) (node (node (lf 47830836387863) (lf 21475328056) (lf 127558852821158) (lf 3482023)) (node (lf 87421577519247) (lf 6375989319) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 15772115115) (lf 118761685926086) (lf 3187075) (lf 12482797626)) (node (lf 1396146674501730326) (lf 123709890977949) (lf 3195205) (lf 15436914790))) (node (node (lf 117659959279767) (lf 1876181) (lf 128108608430249) (lf 3219847)) (node (lf 434221) (lf 63227757764691) (lf 112434528969722038816768052) (lf 131951999451166)) (node (lf 166029410254886) (lf 136903762043093) (lf 3375389) (lf 15033172035)) (node (lf 66524279136281) (lf 9298167940976408625308) (lf 3408215) (lf 131957099724906)))) (node (node (node (lf 1663119) (lf 1414162721943142426) (lf 63229100089443) (lf 3260771)) (node (lf 14698127515) (lf 58829979623499) (lf 1941613) (lf 10201096216)) (node (lf 127005875364007) (lf 7852433491) (lf 16712114361) (lf 102266258800686)) (node (lf 102816619602099) (lf 12765570287405265141786) (lf 3408175) (lf 119861129461846))) (node (node (lf 5570453523) (lf 8389107757) (lf 1892455) (lf 3457387)) (node (lf 8117414157133615939732) (lf 630859) (lf 9298240007368016167116) (lf 100066027552796)) (node (lf 58827026571307) (lf 52232775720983) (lf 16980353213) (lf 113261912113206)) (node (lf 16443154611) (lf 68725718605853) (lf 3391803) (lf 133055537627226))) (node (node (lf 47832446984211) (lf 21475328056) (lf 1908841) (lf 3424627)) (node (lf 87421510402190) (lf 13893189774) (lf 133605898215603) (lf 95668115193886)) (node (lf 7315365933) (lf 118211594469526) (lf 3293443) (lf 123157785346106)) (node (lf 100617327796375) (lf 121510733389981) (lf 3342661) (lf 16108003440))) (node (node (lf 7969822190145161576596) (lf 56630151012359) (lf 1925227) (lf 3441021)) (node (lf 1876137) (lf 63227757748243) (lf 136905641320629) (lf 11677319203)) (node (lf 96768768688294) (lf 123709622509721) (lf 3440927) (lf 15704342595)) (node (lf 8120639529) (lf 6510338079) (lf 3359067) (lf 133057014022256))))) (node (node (node (node (node (lf 1161964990027153414) (lf 138555109113976) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 101717107875993) (lf 6376054815) (lf 3244381)) (node (lf 32437673631771) (lf 127007486189767) (lf 1630362445917274154) (lf 3408255)) (node (lf 1368103) (lf 120410953392339) (lf 9298276040562678857908) (lf 14362001443)) (node (lf 132503030849705) (lf 123709622395033) (lf 3195173) (lf 117661569302606))) (node (node (lf 11611119757) (lf 103366643761306) (lf 128658297356515) (lf 3424615)) (node (lf 14698373275) (lf 129206509478091) (lf 68727060930637) (lf 10201374744)) (node (lf 3825541159) (lf 14832804051) (lf 68727329235005) (lf 123156980039726)) (node (lf 133053122248883) (lf 990912328639266970) (lf 3277107) (lf 128657222615126))) (node (node (lf 116560313385109) (lf 139100906021037) (lf 1612345848116297766) (lf 3309933)) (node (lf 1288081172555055126) (lf 14832738507) (lf 202317723697256) (lf 119857237147676)) (node (lf 11745468587) (lf 12617996333166656897046) (lf 2072817) (lf 15369420854)) (node (lf 16443220149) (lf 68725987057693) (lf 3408193) (lf 126458870415456))) (node (node (lf 100615985504407) (lf 630851) (lf 13282160193960349040680) (lf 3252619)) (node (lf 123156108132508) (lf 794703) (lf 133605831098546) (lf 117658348077086)) (node (lf 15906250925) (lf 53332287348761) (lf 3482023) (lf 131953878499386)) (node (lf 100617260679318) (lf 123709890863261) (lf 3342667) (lf 16912449637)))) (node (node (node (lf 204807) (lf 33539064487979) (lf 6510321753) (lf 3375457)) (node (lf 50029859659795) (lf 126457663258823) (lf 130307900137643) (lf 3539327)) (node (lf 56628540203047) (lf 119861130461395) (lf 66528305946681) (lf 15435874339)) (node (lf 1466419) (lf 52233044189259) (lf 3326245) (lf 15369617486))) (node (node (lf 13892968591) (lf 4094124077) (lf 860261) (lf 3211625)) (node (lf 121508719730843) (lf 15772262603) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 12416524455) (lf 16443449557) (lf 1711436585662906428) (lf 128654538260526)) (node (lf 4094107701) (lf 1810525) (lf 3359031) (lf 138552827412566))) (node (node (lf 30238247673875) (lf 1135011022429847708) (lf 128108608413863) (lf 3408241)) (node (lf 88521357615255) (lf 1695823) (lf 64329148555315) (lf 126454307012636)) (node (lf 12550791339) (lf 119311441748119) (lf 1974497) (lf 133053121708086)) (node (lf 30239992635415) (lf 123709890978005) (lf 3522881) (lf 136354475212896))) (node (node (lf 100066162573463) (lf 1876169) (lf 132506789404841) (lf 3449251)) (node (lf 417827) (lf 925793) (lf 66528306159669) (lf 15369224222)) (node (lf 166029410254886) (lf 66526426865689) (lf 3211543) (lf 13825065027)) (node (lf 3825655833) (lf 9298167940976811344028) (lf 3195219) (lf 133056342933606)))) (node (node (node (lf 1663117) (lf 1414163272303001642) (lf 15101272225) (lf 3514795)) (node (lf 102815008792731) (lf 15638143177) (lf 129758144315562) (lf 95667712540696)) (node (lf 100617059377319) (lf 1744981) (lf 1693419988130136120) (lf 16643981347)) (node (lf 63225878470707) (lf 12765570287955625001034) (lf 3309867) (lf 133054732320846))) (node (node (lf 5570224147) (lf 68723570860061) (lf 1908965) (lf 3359083)) (node (lf 121508719763613) (lf 15772377291) (lf 139104127639757) (lf 86871887822876)) (node (lf 15637881001) (lf 48934106587207) (lf 16980549821) (lf 138550143057966)) (node (lf 12416622771) (lf 53332555816989) (lf 3522871) (lf 126458467762266))) (node (node (lf 47832447000599) (lf 21475328056) (lf 1044962122311188646) (lf 3539313)) (node (lf 87971601793174) (lf 1504253957890457670) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 1417261) (lf 118761685926038) (lf 3195139) (lf 113262180548666)) (node (lf 1396146124410372118) (lf 139103053766869) (lf 3227973) (lf 15704342629))) (node (node (lf 1253401) (lf 125358554317000) (lf 9150666052579048063176) (lf 3375485)) (node (lf 10773348927599370633250) (lf 63228026200147) (lf 112434676543674628493180980) (lf 133051511095326)) (node (lf 97318524477583) (lf 119311441764505) (lf 3490077) (lf 827459)) (node (lf 3825639449) (lf 6510338139) (lf 3424599) (lf 133056611369066)))) (node (node (node (lf 1400987) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 120409073885339) (lf 58829979639883) (lf 68727060930667) (lf 113259898847256)) (node (lf 100067236446375) (lf 6241853525) (lf 1121530463204868280) (lf 11677491246)) (node (lf 133602945179827) (lf 121510733439179) (lf 3440943) (lf 123159664394326))) (node (node (lf 15944596496403) (lf 8389107741) (lf 57731273482311) (lf 3506539)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 9298240007368016167084) (lf 102265050841116)) (node (lf 58827831877675) (lf 48934106488855) (lf 139104664395965) (lf 117659958689846)) (node (lf 12685090997) (lf 68725987057749) (lf 3506491) (lf 136354072559706))) (node (node (lf 30238650327047) (lf 581699) (lf 66528037642343) (lf 3539315)) (node (lf 88521357631641) (lf 13893157006) (lf 134156727894226) (lf 100066161770526)) (node (lf 11879686315) (lf 1777753) (lf 3326211) (lf 12483076154)) (node (lf 828762948696850582) (lf 139103053766813) (lf 3162439) (lf 16241279077))) (node (node (lf 972878684850667668) (lf 56630687883271) (lf 59930565173323) (lf 3473789)) (node (lf 1482925) (lf 63228026183699) (lf 139104664576213) (lf 12214255651)) (node (lf 96768768688270) (lf 136903762043081) (lf 3473695) (lf 16107044931)) (node (lf 8120639513) (lf 6376087639) (lf 3391835) (lf 136355548954736))))) (node (node (node (node (lf 2617434119) (lf 136901614297241) (lf 6375989279) (lf 3293533)) (node (lf 50029859676187) (lf 127008023060679) (lf 1630361895557480490) (lf 3441023)) (node (lf 30239724216359) (lf 133605092925651) (lf 2039929) (lf 14630469667)) (node (lf 131953275027628) (lf 136904298930329) (lf 3227941) (lf 119860592590926))) (node (node (lf 13758603405) (lf 102816283967642) (lf 133056343867619) (lf 3457383)) (node (lf 1286173) (lf 13893214411) (lf 68727060930605) (lf 15369175064)) (node (lf 7046766631) (lf 16443416787) (lf 68726792364093) (lf 11677769774)) (node (lf 133053390684339) (lf 120960977617050) (lf 3309875) (lf 131955757547606))) (node (node (lf 116560313417877) (lf 139100906021021) (lf 1612345848116068390) (lf 3342701)) (node (lf 157236471259162) (lf 15906480331) (lf 16175177905) (lf 123155772080156)) (node (lf 129204361732267) (lf 12617996333166656798742) (lf 2072801) (lf 126456051843126)) (node (lf 1499191) (lf 68725718491165) (lf 3440961) (lf 128657893703776))) (node (node (lf 118208171548823) (lf 1459221260487196738) (lf 13282196222757368004648) (lf 3375481)) (node (lf 123156108116120) (lf 925775) (lf 2007157) (lf 119857371365406)) (node (lf 15906349229) (lf 66526426882073) (lf 3514795) (lf 133053390143546)) (node (lf 1515577) (lf 139103322218653) (lf 3457359) (lf 16913309820)))) (node (node (node (lf 335897) (lf 33539064487963) (lf 1585320401457348696) (lf 3408225)) (node (lf 50031738740763) (lf 126458200129735) (lf 129207851638955) (lf 85772107743256)) (node (lf 56628003266567) (lf 133055269994707) (lf 66527500640313) (lf 15704342563)) (node (lf 32439284441139) (lf 51133398278219) (lf 3211559) (lf 126457662455886))) (node (node (lf 113811198828687) (lf 4094124061) (lf 893029) (lf 3260777)) (node (lf 103914654638229) (lf 129207314800843) (lf 139104396091627) (lf 133051108442136)) (node (lf 15637749927) (lf 16443482325) (lf 1711436585126035516) (lf 131953073193006)) (node (lf 7852204085) (lf 53332555817045) (lf 3408183) (lf 123159932829786))) (node (node (lf 17044108140551) (lf 1135011022027194524) (lf 127008828350631) (lf 3441009)) (node (lf 88521357615247) (lf 5302214727) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 129205167055019) (lf 119311441649815) (lf 138555110064352) (lf 136351656640566)) (node (lf 1396146674501828646) (lf 123709890977997) (lf 3547567) (lf 138553498501216))) (node (node (lf 117658348617879) (lf 1745101) (lf 136904835915977) (lf 3539321)) (node (lf 811043) (lf 1728595) (lf 68727597867093) (lf 126454441230366)) (node (lf 20267261994) (lf 66526963769369) (lf 3424537) (lf 14362001475)) (node (lf 8120639543) (lf 9298167940976811278492) (lf 3342675) (lf 136354877866086)))) (node (node (node (lf 1269903) (lf 1414163272303001626) (lf 123709823844512) (lf 3539297)) (node (lf 120407194837147) (lf 1663051) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 127005338443943) (lf 5973385299) (lf 1693419987324829752) (lf 16912449571)) (node (lf 92484965266054652776169490) (lf 12765570287955625000986) (lf 3326251) (lf 136353267253326))) (node (node (lf 3422773267) (lf 8389107765) (lf 1941733) (lf 3391851)) (node (lf 121508719730837) (lf 1053962173398221003) (lf 139104127639725) (lf 10469269532)) (node (lf 1044936280432255142) (lf 48934106587159) (lf 16980484317) (lf 102266795671606)) (node (lf 12685058227) (lf 68725718605909) (lf 3211577) (lf 128657491050586))) (node (node (lf 30238650327059) (lf 2621500) (lf 127558852591782) (lf 3359091)) (node (lf 87971601793166) (lf 113813078204559) (lf 134706483716275) (lf 138548935098396)) (node (lf 4094009387) (lf 972895731106496662) (lf 3227907) (lf 117660227125306)) (node (lf 101717107957927) (lf 121510733455517) (lf 3260741) (lf 15705350250))) (node (node (lf 10330573028832560988180) (lf 1630279) (lf 8855486620552901755048) (lf 3391869)) (node (lf 1417385) (lf 63228026216531) (lf 112434676557187076642734132) (lf 136350046027806)) (node (lf 96218744414351) (lf 123709622509769) (lf 3359007) (lf 1876035)) (node (lf 8120639541) (lf 6510338135) (lf 3490135) (lf 136355146301546)))) (node (node (node (lf 1663131) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 12550660251) (lf 12175256455500821782594) (lf 62129722712109) (lf 117657945423896)) (node (lf 126455515512999) (lf 7852466261) (lf 2072701) (lf 113261375242286)) (node (lf 133603213615283) (lf 121510733439131) (lf 3457327) (lf 14362124374))) (node (node (lf 29139004497941) (lf 103916399665309) (lf 57731273482279) (lf 3539307)) (node (lf 8117414155484147122316) (lf 761933) (lf 9298240007367613317292) (lf 10469531676)) (node (lf 58827831894059) (lf 52232641470487) (lf 1139544861982818492) (lf 119858981978166)) (node (lf 12416622741) (lf 53332555767837) (lf 3522875) (lf 138553095848026))) (node (node (lf 47830836371463) (lf 614467) (lf 62129454243881) (lf 3277173)) (node (lf 123705863954589) (lf 113813011087502) (lf 134156727894194) (lf 102265185058846)) (node (lf 12684992683) (lf 53332287348821) (lf 3350935) (lf 15369453626)) (node (lf 101167352135846) (lf 139103322218709) (lf 3211591) (lf 16242221170))) (node (node (lf 972878685320454294) (lf 12027664488512300269574) (lf 59930565173291) (lf 3539325)) (node (lf 1876141) (lf 102157552558725185994768402) (lf 139104664576181) (lf 12482723875)) (node (lf 96768768655502) (lf 119311441666201) (lf 3490079) (lf 16241279043)) (node (lf 66524279021593) (lf 6376087631) (lf 3473755) (lf 138554572243056))))) (node (node (node (node (lf 4764917767) (lf 1116994424494424216) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 50031738724379) (lf 127008023109831) (lf 130307900334283) (lf 3473791)) (node (lf 56628003282983) (lf 133605361361107) (lf 66528306077785) (lf 15033172003)) (node (lf 131953275027624) (lf 1794139) (lf 3260709) (lf 123159127523406))) (node (node (lf 11745353871) (lf 1548349) (lf 133056612303075) (lf 3539303)) (node (lf 1279072875734867994) (lf 129207314784459) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 7046897705) (lf 14295916693) (lf 1711436585663037532) (lf 15369355310)) (node (lf 4094074931) (lf 120960977551514) (lf 3326259) (lf 133055269191766))) (node (node (lf 1237015) (lf 1135011022429913260) (lf 1612345298024710182) (lf 3285391)) (node (lf 157236471259158) (lf 15906611405) (lf 16175145137) (lf 10469810204)) (node (lf 12550774955) (lf 12617996332616565440534) (lf 2040049) (lf 128655075131446)) (node (lf 31339772796967) (lf 105180088500219139439820828) (lf 3473729) (lf 131956428636256))) (node (node (lf 118209782161559) (lf 1679561) (lf 136905372803303) (lf 3408249)) (node (lf 319523) (lf 7584096333) (lf 68727597867123) (lf 123155906297886)) (node (lf 8707709976289488486540) (lf 66526963769429) (lf 3547567) (lf 136351925076026)) (node (lf 3825655861) (lf 9298167940976811344076) (lf 3490127) (lf 128658296356966)))) (node (node (node (lf 1171597) (lf 33539064422427) (lf 15101305049) (lf 3440993)) (node (lf 10404369013426366930962) (lf 14564270279) (lf 129758144512202) (lf 86871619387416)) (node (lf 56628540137479) (lf 133055538430163) (lf 1693419988130267224) (lf 16107044899)) (node (lf 63225610018867) (lf 51133398212635) (lf 3326247) (lf 128656685744206))) (node (node (lf 1812127763) (lf 8389107771) (lf 958565) (lf 3309929)) (node (lf 121506840682645) (lf 14698537163) (lf 132507057873101) (lf 136349643374616)) (node (lf 12416589993) (lf 1761367) (lf 16980549869) (lf 133052584837166)) (node (lf 7852236853) (lf 53332555817037) (lf 3424567) (lf 14630559834))) (node (node (lf 30238650343447) (lf 21475328056) (lf 127558852821190) (lf 3457393)) (node (lf 88521357582479) (lf 6375989323) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 15772016811) (lf 118211661586583) (lf 3162371) (lf 138550679928886)) (node (lf 1396146674501828630) (lf 139103322218715) (lf 3178821) (lf 15435874405))) (node (node (lf 117659959230615) (lf 1876173) (lf 136904835915945) (lf 3187075)) (node (lf 434217) (lf 50033618231379) (lf 68727597867061) (lf 128653464518686)) (node (lf 20267261990) (lf 123709622509781) (lf 3244315) (lf 14630469699)) (node (lf 66524279136297) (lf 9298154428528259072156) (lf 3359063) (lf 138553901154406)))) (node (node (node (lf 1400975) (lf 1414163272302936090) (lf 1859683) (lf 3162467)) (node (lf 12550643867) (lf 58829174317131) (lf 129207784521898) (lf 102264782405656)) (node (lf 127005875314855) (lf 6241820755) (lf 16712114409) (lf 100067235512366)) (node (lf 92487031319405306755432466) (lf 12765570287955624935450) (lf 3359023) (lf 138552290541646))) (node (node (lf 5570256915) (lf 4094009373) (lf 2007269) (lf 3441003)) (node (lf 8117288054694580748428) (lf 1679437) (lf 130307900154029) (lf 95667980976156)) (node (lf 1400875) (lf 52232775721031) (lf 16980484285) (lf 12214362166)) (node (lf 12148170901) (lf 68725718605901) (lf 3359035) (lf 131956025983066))) (node (node (lf 47830836371475) (lf 2621496) (lf 127008761233574) (lf 3391859)) (node (lf 87971601760398) (lf 13893189830) (lf 134706483585203) (lf 10603487262)) (node (lf 7315234859) (lf 118761685827734) (lf 3285391) (lf 119859250413626)) (node (lf 101717107957911) (lf 139103053766861) (lf 3293509) (lf 16107044965))) (node (node (lf 972865490711134356) (lf 56630687948871) (lf 9150666052578913616040) (lf 3416479)) (node (lf 1482921) (lf 50033618214931) (lf 136905641320661) (lf 138549069316126)) (node (lf 792729753094504590) (lf 136904298930391) (lf 3408159) (lf 15435874371)) (node (lf 3825541145) (lf 6510338127) (lf 3539287) (lf 138554169589866)))) (node (node (node (lf 1663147) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 14698143899) (lf 12175328513094859710530) (lf 68726792478797) (lf 119856968712216)) (node (lf 126456052383911) (lf 7852499029) (lf 68727329366109) (lf 117659421818926)) (node (lf 133603213631667) (lf 121510733373595) (lf 3522863) (lf 15369683030))) (node (node (lf 46731190542357) (lf 139100906021045) (lf 56631493189671) (lf 3178861)) (node (lf 1302559) (lf 893005) (lf 1974385) (lf 113260167282716)) (node (lf 10994520702001000833058) (lf 47834326425623) (lf 3129438) (lf 123157516910646)) (node (lf 16443187381) (lf 68725987057741) (lf 3350935) (lf 15033213024))) (node (node (lf 47832447049751) (lf 680003) (lf 66527500754985) (lf 3309941)) (node (lf 123705863954585) (lf 6510207053) (lf 134156727763122) (lf 10603749406)) (node (lf 15906218155) (lf 66526426882133) (lf 3416479) (lf 126456320278586)) (node (lf 101167352135830) (lf 123709890928797) (lf 3162443) (lf 16643981413))) (node (node (lf 972878685320454292) (lf 12027736546106338197510) (lf 1630362445917470794) (lf 3359103)) (node (lf 1876149) (lf 102158438002440724053245970) (lf 134706483601589) (lf 548899)) (node (lf 96218677297294) (lf 136903762043033) (lf 3522847) (lf 16643981379)) (node (lf 94300641405253634983526424) (lf 6376087583) (lf 3490139) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a2402c30906a1 0xb843ca4807885a 0x1fec405c7cb1013 0x96c1308440901b) (w 0x77c26b8352901f 0x39c076844289af 0x204e340861e9023 0x17042bac6810ae9)) (q (w 0x205e00b82d8902b 0x20663e1845b0f95 0x170240dc36d0d4d 0x205412a481d8d02) (w 0x1f1c1b686aa903f 0x205c24948218ff6 0x172e2b385ca9047 0x206c3e1482584ae))) (q (q (w 0x15942e4481b8fda 0x882413c57d04ae 0x19ac33448298102 0x1444416c5c51057) (w 0x19ac326482f84ae 0x2343ac48318cd2 0x20d6210844e9067 0x165a1bec37d04e5)) (q (w 0x19ac30748378d02 0x143a41cc6690c1f 0x2343af483b88b6 0x15d4305483d8f66) (w 0x2106344853e907f 0x21162be88438aca 0x19fc29f4847818e 0x212e33288498ad2)))) (q (q (q (w 0x182a426c6810cc9 0x1a0433f484f8d02 0x214e29f860b10a3 0x110442ac8130cc9) (w 0x16da42bc45b1076 0xbac37845b78d02 0x15842e2825690b3 0x2176289885b8cd2)) (q (w 0x189242fc66b0b89 0x218e22388618ac6 0x20ea428c8510cc9 0x20742cb48659096) (w 0x213642685aa8b2f 0xb5a433c2ad0741 0x9d416b4869869e 0x21b60f281de90d7))) (q (q (w 0x11da437c28705ad 0x1a043244871825a 0xb6a43ac67f10e7 0x5416c48778032) (w 0xabc43dc3a710f3 0x15fe2b3857e90fb 0x12a42c286630c81 0x16160a6817e8953)) (q (w 0x77a43fc10b02d5 0xbac3db4881833e 0x1674328857a9107 0x221e11686ce910b) (w 0xd02444c27505b5 0xbac3b1488b84ea 0x150c447c759111b 0x224e42585129123))))) (q (q (q (q (w 0x78a44ac04703bd 0x5f244bc4470206 0xfd43cc4899805a 0xfec3d6489b87e6) (w 0x31244dc89b0f36 0xfe4372489d811a 0xffc373489f87e6 0x5b2450c89f0f5a)) (q (w 0xa1c3d948a3827a 0x19bc2d048a58f32 0x229e03480d88b43 0x136a454c1ed0399) (w 0x22ae18283530656 0x140a456c22f04a1 0x8c429441bf837e 0x118426148af89de))) (q (q (w 0x21ce439861e9163 0x1454418c8310985 0x5ec00c84929167 0x5160a281810962) (w 0x682414c2271051 0x16dc2e048b58366 0x180c33185d2916f 0x11421e3c3c704ca)) (q (w 0x205406348b98232 0x19439d48bb84aa 0x35245ec0d300c6 0x184c30848bf805a) (w 0x1792460c5c90c23 0x184c2f348c38ca2 0x15862b085ae8bcf 0x16be33a86770b85)))) (q (q (q (w 0xfec37248c584aa 0x232634085f8918f 0x15942dd48cb8c16 0x233e33b85b8919b) (w 0x23342ff48d18aee 0x25c04c8756919b 0x23562ae85d891a7 0x14fa46bc58b04ca)) (q (w 0xf7413948d98d0a 0xa841d348db87c2 0xdcc1be48dd87ae 0x1c84016878486fb) (w 0xff4200879891bf 0x238e014878491c3 0x5bc472c5630b39 0x1e1a474c5c711cf))) (q (q (w 0x10043cd48eb8052 0x20dc33948ed87ee 0x1bdc20187aa91df 0x1b84201878291e3) (w 0x101420086e291e7 0xfcc3de48f391e6 0x1a042d548f58f9a 0x23e6416851291ef)) (q (w 0x74447dc8f70b81 0x23fe33585f291fb 0x240e1a289018af2 0x15e2482c6810bdd) (w 0x194434349078ac2 0x167629f859d1213 0x159c2cf490b82de 0x1ea2486c16f0b3f)))))) (q (q (q (q (q (w 0x78a487c73b03da 0xf5c13949118232 0x1cec1b0874c9227 0x19dc33a49158e7e) (w 0x15962b2857c922f 0x1f2a48cc81d0bdd 0x35248dc73f03da 0x155c2d1491d8052)) (q (w 0x4022abc587032e 0x173c132491f8f3e 0x248e3f281009243 0x1576079855d0b15) (w 0x5fa2c5c02b02fd 0xabc1d34925802a 0x24a601380d4924f 0x24ae20183f50dcd))) (q (q (w 0x10c4496c43709b9 0xea41a782dc925f 0x24ce00d821e9263 0x5c11249358442) (w 0x24e64608254926f 0x5e249dc14b0e45 0x9c06c493d829a 0x124a4a0c09d127f)) (q (w 0x23f412c4943829a 0x251e01680d8928b 0x252606b801501a5 0x12a4079494b80d2) (w 0x253621084908953 0x17ea4a7c8e904a9 0xa1c16d49518cee 0x255614082da92a7)))) (q (q (q (w 0xb6a4abc8c30af5 0x100c38f49598056 0x6416b495b8db2 0x100c3cf495d85b6) (w 0x240c063495f8dd6 0x1c7420286d89207 0x231e46386e292c3 0x231c20183ff0f31)) (q (w 0x258e15783a0918f 0x7c4b2c11902fd 0xac16d82d9051a 0x8bc11686d492cf) (w 0x95440e867e92d3 0x25ae11d881d8a7e 0x25b6368822d0ec9 0x25be35b823b0e65))) (q (q (w 0x25c6366823b0fed 0x25ce37a83ff0f75 0x1e524bac45b0889 0x1ea24bbc6f5080a) (w 0x31a4bcc6f50806 0xfe4371497b904e 0x1bb2495c92b0f36 0x1bba4bec7c307f2)) (q (w 0x2606379897f8832 0x1f244c1c4190f89 0x1124c2c98107f2 0x10dc26d4987836e) (w 0x52c0bd49898862 0x31a4c6c02b1317 0x1a224c7c16f110a 0x26462be86898c26))))) (q (q (q (q (w 0x109a4c9c5630c9d 0x1cc24cac01d0926 0x1eb24cbc71f06c2 0x266636287cd0772) (w 0x266e0ae81650925 0x18ca4cec4e70a25 0x267e33286338d02 0x2686119813d042d)) (q (w 0x42c474c8e904ad 0x26962e082569347 0x19ac32c49a78ad2 0x26a634086548cb3) (w 0x1944d5c0db01a5 0x26be2b3865a935b 0xfdc1f989a311bd 0x26c62d7825291bf))) (q (q (w 0x18cc33949b38a56 0x9ca4dbc47f136b 0x19dc2d649b98606 0x6ec11049bb8cae) (w 0x245c33349bd8366 0x27062888527137f 0x94c4e1c8b70429 0x1e1c1fe87ac938b)) (q (w 0x2726337854e938f 0x272e07980030b02 0x8824e6c4e70de9 0x19dc32b49cf844e) (w 0x274e42681cc93a3 0x73a4eac9a90cc9 0x73a4ddc4cf1376 0x19942d685130672)))) (q (q (q (w 0x195432b85690abe 0x73c42685128abf 0x157c268833d0662 0x195c33b86208663) (w 0x157e2e08254867b 0x952310c9cd0ded 0x165c12a46558476 0x62c0ed465782da)) (q (w 0x15442a7800283b7 0x154615782d88a9f 0x13424e6c9170c95 0x213428a49d789ce) (w 0x269c2d5484d83a2 0x16e433b8598934f 0x276611782548b33 0x73a4edc8c50a55))) (q (q (w 0x89c12949dd934e 0x1aba4f0c5c113bf 0x85a4f1c1eb03da 0x7b438b48b7916e) (w 0x1f241fb879293cb 0x1cfc1fb873893cf 0x1f2c1fb879493d3 0x1e5c1fb87cc93d7)) (q (w 0xfcc1fb878493db 0x42c0e849c7938e 0x159e2b385bc93df 0x111a4f8c04701b1) (w 0x10c421249f38216 0x27d62db8672884b 0x1d624fbc5630b61 0x27e60c58193044a))))))) (q (q (q (q (q (q (w 0x6c4fdc01d092d 0x27fe24c849093fb 0x125a500c2e50f8d 0x281600b8a038032) (w 0x1e0a198c4e70661 0x95a503c78707ea 0xbac3c84a0983da 0x283622d85149417)) (q (w 0x171a507c4ad0921 0xfe437045638ac6 0x10143734a1187ee 0x5fa508ca110f0e) (w 0x8b44e24a13826e 0x95c2b1864e942b 0x193e0c98a148ac7 0x285639f83f90db5))) (q (q (w 0x244a50bc19309a5 0x28661d0891387a6 0x1e1a50dc09f0751 0x23b45034a1d9416) (w 0x281e14082d691db 0x23ee12988fb039d 0x287e39183f90db1 0x5ea31cc6510c71)) (q (w 0x5ea510c15d02c2 0x27dc3124a238252 0x28960c9821493ef 0x121231ac6770c69) (w 0x159c1094a278832 0x217e42f82529453 0x1d62515c02913d1 0x238a516c75307ee)))) (q (q (q (w 0x271c16588eb07e6 0x1d5c1f9875891c7 0x28c617587f8945f 0x28ce3e183f30f65) (w 0x28d63e183f70f19 0x17a251bc1ed13d5 0x28e62e785e98cde 0x177a51dc26505fa)) (q (w 0xa742e785df8cde 0x14c3504a3d84ca 0x29062738796947f 0x1452521c2ad0751) (w 0x126c2964a4586ca 0xa041b78272948f 0xd5a524c35906a6 0x29361ba8a4b8502))) (q (q (w 0x188a527c3090751 0x4ac0ef4a518cd6 0xf341d34a53823a 0x295e1e6827294ab) (w 0x9ca52cc3cd0741 0xb416c4a5b8652 0x16cc4d784d294bb 0x3624d7c1d30832)) (q (w 0xdd41394a5f813e 0x62c0f14a6186de 0x81e07a820694c7 0x295a532c32304e5) (w 0x10440694a678796 0x29ae1b2851294d3 0x6160c380f50309 0x640c3c41101a9))))) (q (q (q (q (w 0xe92536c09f0752 0x29c61d08a6f803a 0x741d04a738612 0x29de47b864894eb) (w 0x29e60c3801d05b1 0x14b24dbc9b70a59 0x4f424d816d11de 0x29ee472816c91df)) (q (w 0x1ec253eca5303c5 0x14b253fc78b07fa 0x173a540c5690ce6 0x272613280031392) (w 0x1d401f803b0016 0x14ec0e18502807f 0x1e541fe87ba9507 0x1cf41fe8738950b))) (q (q (w 0x1a6c1fe869e950f 0x2a2e20b84dc9513 0x78a546c2e50f6d 0xfec3c14a8f833e) (w 0x1e2a470c8e10f0a 0xfa3cfc79f0802 0x67c112403f85d2 0x235e46b80f29523)) (q (w 0x2a4e3c784010f45 0x2a5638e84010e3d 0x2a5e3d284010f21 0x64c3f5810b0e5d) (w 0x15a42d581cf03a2 0x1eca2b4c2570b82 0x1c8254cc7a107f6 0x1a7a54dc71f07f6)))) (q (q (q (w 0x1a4a54ec69d07f6 0x1a9a54fc71703d6 0x74c54f81eb0216 0xee42964a9f839e) (w 0xfec3db4aa18936 0x10c42114aa38f4a 0x1e3c1fb87c48847 0x1c741fb8722954b)) (q (w 0x24e649c840c954f 0xfae1f5826d07d9 0xd4a1f6c02901ad 0xb943964aa98612) (w 0x136a556c71d1557 0xc1c1d28aaf865a 0x270e4e182549563 0x1c74559c2ad05ad))) (q (q (w 0x9d4210872904ee 0x155e2ab80f2956b 0x10322b8c571014d 0xe9241fc0c3107e) (w 0x138a55bc3a90586 0x11342124ab9833e 0x2af633b85769577 0x103255fc4e71125)) (q (w 0x25443414ac190a6 0x2b1629f83931587 0x15c2563c3f30762 0x94a564c23b010a) (w 0x23e41294acb8476 0x121410884d291f3 0xe4c54085f88423 0xea424682249503)))))) (q (q (q (q (q (w 0x126c23f448d8142 0x2b3e04680c2959b 0x272255ecabd0bf5 0x9ca177c2f705de) (w 0x95a17bc3830702 0x2141cb4ad183f6 0x19242614ad38536 0x87a56bc68115ab)) (q (w 0x30a56cc1b90386 0xa1c1ac4adb8106 0x2b7e1d8839695bb 0x932511ca2302fd) (w 0x7443c4ae18a8a 0xe54465840c90f3 0x14fc4c880c49197 0x156c2df85e29323))) (q (q (w 0x14522f1c003053e 0x123a571c69303f6 0x130a572c2a30966 0x18242c480f308ba) (w 0x6bc11c82650bae 0x19cc293852d063a 0x67c26e4ae78c92 0x8d40d6825295d3)) (q (w 0x11da575c2350a52 0x13fc27b81010962 0x2bbe170872295db 0x2bc6272818b09bd) (w 0x73a579c2270445 0xec43994907920e 0x17cc307840c95eb 0x2bde170872c8c1f)))) (q (q (q (w 0x2b0257cc733095a 0x15f40644afb8766 0x54454840c98c26 0x45c23584508afb) (w 0x17662ec826495fb 0x2be257fc36d0819 0x103257ccac10762 0x1cb430584ad15ea)) (q (w 0x17be2f782e10d02 0x1a2629f86890be9 0x103257ac845159d 0x183633a86770c1a) (w 0x14fa580c3b10a4e 0xf0c5604b038d06 0x1b6457a8718960b 0x13ec5808732960f))) (q (q (w 0xec45604b0189ca 0x19d433b86829613 0x149c586c53f1617 0x13ec39983b1161f) (w 0x3d423a4b1189ca 0x146c2a38541097a 0xdc426f835303ae 0x892589c26d09ee)) (q (w 0x2c560a8819f10f2 0x2c1e36c83ff160d 0xd4c0238069162a 0x210c2ff4b158656) (w 0xebc2f183991087 0x16fc2f682ff1196 0x13402480030ab6 0xd4c1b98693160e))))) (q (q (q (q (w 0xc4c23c86f90e36 0x1b6404683f3065e 0x11c58345e38e32 0xa416c45e38bc6) (w 0x178e16585e30bdb 0x189629f89090c49 0x1cb422d89098882 0x1b641ff854b160f)) (q (w 0x29241a8806904ea 0x2c5e394872714c2 0xd4c58cc0670d25 0x1c8c2f1835b06da) (w 0x137c20b819f162e 0x2c4c3988b1509b6 0x178e13684c90e4e 0x3dc28d854708e9))) (q (q (w 0x88a589c1a1116a 0x12f40b28b1590f2 0x122458985470a82 0x13dc1b884db09be) (w 0xfcc588448984da 0x27942884b118932 0x110430f86810cca 0x116c0af8497082e)) (q (w 0x1c8c2a5872d097a 0x13ec1a882751622 0x9b439384e50656 0x215428a4b118e52) (w 0x1ca4396845b0882 0x103442785aa90ab 0x213e02785ab839e 0x274589c02901b1)))) (q (q (q (w 0x2c6e2d7852c962f 0x1c6458ec22f04a6 0xec442786d9162e 0x9d442a84ad0e66) (w 0xfcc0c5849906b2 0xa416e484f83e2 0x1a4c427834d00d6 0x137c38b835b06e6)) (q (w 0x213e58884db082e 0x1ca258bc6870a7d 0x27942d54b07960e 0x12b439983b10e2e) (w 0x9d40c583f3160e 0x16ae1a9804706a2 0x19436c83f3108d 0x11c2d5836d0d26))) (q (q (w 0x136c20b884f06a6 0x12243988b1109be 0x16ae39085e30e4e 0x2c1a427c5450e65) (w 0x1b641ff8b1f8a96 0x29841a882750bda 0x136c20b85ab0e46 0x178c24487311622)) (q (w 0x1226390826d0e4e 0xb5a2d5c22f0e31 0x1226244828d851a 0x1c8c2f1c3fd15f1) (w 0x1c9c1a8835b14c2 0xbac3964af984da 0x2bde2a38af69623 0x2bdc590c5490e45)))))))) (q (q (q (q (q (q (q (w 0x17d630985f495ef 0x2c8e29f8b0b0a59 0x187a2f1c9970bc5 0x187e22d844115ae) (w 0x2c96172854b0e59 0x2be457b85e30e46 0x1c84244871d0516 0x8642b3868a8913)) (q (w 0x27d429645e38a7e 0x28c38c8233042a 0x26435b80810316 0xf4c196873309be) (w 0x12241d483a10756 0xac414544898932 0x17941694af786a2 0x194634385e58ca2))) (q (q (w 0xac438e853f04ee 0x2c0a343c729052a 0x2a6c3434af98cee 0xcac57b82b30e3e) (w 0x121e244848709b6 0x122630a85cb1595 0x2b02343c2e10e39 0x17342d94b278756)) (q (w 0x14fc0e7868b1653 0x2cb600c80d49657 0x1c72597c5471621 0x2b5c33f4b31964a) (w 0x2bbc38e4ad78a7e 0x20c6418883a95df 0x2c2e29f8b0b0a51 0x19a628a885f0cd1)))) (q (q (q (w 0x14fa42fc21f0e31 0x74c38b46518ca2 0x11ac2288103022e 0xb8439684b10202) (w 0x149c33a86770b5a 0x11c24c87270762 0x11440ec811a8ceb 0x12f2599c42115da)) (q (w 0x1c8c59980f50a96 0xd4c143871d0cea 0x1394393826d06a2 0x138c0c5832b09fe) (w 0x108426d84fb0e66 0xac41444675890e 0x2bb4599c497089e 0x2bb621080f502be))) (q (q (w 0x152c39189971601 0x19d454d8aed097a 0x1c9c13684990e42 0x108426d84fb09ee) (w 0x29d45584675890e 0x108426d832d0cea 0xa2c1a84487890e 0x29d61ad83508ceb)) (q (w 0x2c42576c28d0d0d 0x1c9c2438273095e 0x152430f87309603 0x1cb400b8497082e) (w 0xb5c16c82750e52 0x12bc5808723155a 0x121c3938273058a 0x4740ee461f8932))))) (q (q (q (q (w 0x2c06172871c955b 0x2cd60ee80f70239 0x68259bc3a10e41 0x11bc228811702a2) (w 0x125c0dc81010a06 0x187c21084db09c6 0x9cc16284b3096e 0x217a243c727090e)) (q (w 0x1c8a25bc227045e 0x217e396861f85d6 0x1c7413b85ef0681 0x1c7c2a38997051a) (w 0x217c2578273060a 0x1ca424382ed0e4e 0x10322f7c72307e6 0x1a043058547132e))) (q (q (w 0x1ccc1d883930bf2 0x9cc1828b11095a 0xfcc2f78295058a 0x1c8c24382ed0e4e) (w 0x2ce602f80c28bdf 0x12bc396830915d9 0x1c841838273058a 0x1c8c39384870bde)) (q (w 0x14fa59dc5490bdf 0x1b6426183ff10ea 0x1c8458082d90052 0x1ca4396845b0612) (w 0x185c33785ce90eb 0xa345804b3d84ca 0x121c24c82c510ea 0x21d659d87310e5a)))) (q (q (q (w 0x9cc18282b10519 0x2c043938875090e 0x17be2f7854b0e5a 0x13cc2eb86090cbd) (w 0x116c220487584ca 0xb1443786869603 0x2cfe08b84509677 0x2d0627c819b09b9)) (q (w 0x2cee1398b3b0615 0x2d0e24b801b074d 0xc1c13982c5058e 0x174e2e98264968b) (w 0x1c9c1c38b3b0bdd 0xb9c1324b3b890e 0x13c432e86470baa 0x1a043398527035e))) (q (q (w 0xa541c98a810bf2 0xc4c25e815f092e 0xfcc1d88b3b04da 0x126426487250e36) (w 0x1cb42f7842105da 0x121c2a087330a0a 0x1c822fccb210e4e 0x1c9c2fc8b3b968a)) (q (w 0x17e62f78421090e 0x2cca5a2c60b0819 0x2cce07a815f08ee 0x115a5a3c289089d) (w 0x16e2438c44f10e2 0x2be610b85b995f2 0x36436c822f011a 0x5c0a8801b0e32)))))) (q (q (q (q (q (w 0xff424b8733026e 0x9cc38e82c50966 0x1c9c1828287069e 0x8825a4c421090e) (w 0xc2c2434b4b8386 0x10844388b49070e 0x2d362fc85ef0e4e 0x9b459985450979)) (q (w 0x2c443918b49169a 0x17bc393842110e2 0x121c3938b3b0bf2 0x125a2fcc5ef0842) (w 0x2cee1588b33902e 0x46c22b4b498842 0x11ac080819b0512 0x13745a48421168e))) (q (q (w 0x12bc1398305064a 0x121c39385f90962 0x2c82243c5ef0842 0x23410c45ef9622) (w 0xd5613a83548433 0x17e613982a30519 0x1c8452cc2a714b1 0x2d1e1468aee9643)) (q (w 0x11025a6c12d08e9 0x175c1324b4f90d6 0x2d460fd86928baf 0x208a5a9c3ff0a7d) (w 0x214428a4b558546 0x140a428c1f116a6 0x2d5e26d84e30372 0x105c39881fb10a9)))) (q (q (q (w 0x2156393851d16ae 0x44413288d50b1d 0x145422184ed03fa 0x19ac33286231076) (w 0x2d4c33f86850d02 0x1be438d86d910a2 0x105c398845b0e4a 0x7f6393851d16ae)) (q (w 0x7c42c7c84b0a29 0xd640fe80690e2e 0xff442a827504f2 0x1ca4396873108b6) (w 0xd6c1bc86931642 0x217c5aa871d0cea 0x1c9c13982b7090e 0x9dc48441fd8bde))) (q (q (w 0x116c1fd85f90e3a 0x105c394872d0e62 0x1c9c2f7851d16ae 0x2d1a425c1fd0e3e) (w 0x1c8415383a1079a 0x1c9c13981fd1096 0x18945a741fd8e5a 0x121c151848f082e)) (q (w 0x1c8c1f9872704e6 0x1cc422d87230d0e 0x17be394872d0bde 0x17ba312c1fb04a5) (w 0x17be0fe87330a8a 0x94a425c2a71431 0x17bc390485193ca 0x9cc0fe87331096))))) (q (q (q (q (w 0x17be2a381fd8e4e 0x1c9c139848716a9 0x19d41ad8ac09097 0xfcc56048558e46) (w 0x212c42a88d5932e 0x17bc39183f30762 0x1cca2f7c1fd0a96 0x7f60fe85ef0a86)) (q (w 0x121c249801b156d 0x1c843938273054e 0x28e413241fd83fa 0x208a425c3010bdf) (w 0x242633a885595ee 0x73c38b4a1986e2 0x17fe30985fe9473 0x151c3918aed0e59))) (q (q (w 0x11042608ae695db 0x1a04560833305ce 0x1a1433586230cfe 0x2bb414a83930a7e) (w 0x14fc34186770bf6 0x151c399872d0762 0x1be438d87230a82 0x1c7c1c38a9b0e4a)) (q (w 0x121c50c85490e52 0x7f427b84db082e 0x17ee05183a88667 0x2bdc249801b0751) (w 0x178c38c468386e2 0xea409b80810436 0x1a1a10dc18b0926 0x13dc26f821b055a)))) (q (q (q (w 0x1cb4341871f07ea 0x1c842a485470e46 0xcce0fe84870666 0x123a341c05f039d) (w 0x2194396468795ee 0xdbc33a4a198e52 0x2bde5538a9515db 0x2c7c39183b111a9)) (q (w 0x1c7c394873104ee 0x73c19d851491ab 0x124a19dc71713ca 0x8bc10981370562) (w 0x16f419d819f0e32 0x1a042e686650b66 0x116c29f867f0d16 0x1ca42a58b1f0e5a))) (q (q (w 0x1224206433b8316 0x1c8c4cb8b088913 0x235438e833b0b67 0x1c7c1998731090e) (w 0x16f626d841709be 0x150c39685450c3d 0x123a2dec5bd0e66 0x187e24885cd803e)) (q (w 0x187c46ac417160d 0x2c86394871d04ee 0x99425183b70a4d 0x1a0433786730b9e) (w 0x14fc20f867f0c2e 0x1c9437c871b0676 0x152c39684790992 0x173e04e80d28677))))))) (q (q (q (q (q (q (w 0x7944f2810303b9 0x199431185110886 0x19fc34286810cd6 0xcec27184170a7e) (w 0x152c396845b1642 0xccc3988313090e 0x13ec39984e50e52 0x13ec39985b303fa)) (q (w 0x1c7c19981fd0b7a 0x16ce2dc82148677 0x16e626d8417163d 0x138a2dec4d50d0d) (w 0x9d42dc85bd11aa 0x121c2a5836f06a2 0x16f6199873103fa 0x188e3948b010e59))) (q (q (w 0x2c22343c4871211 0x16f4391868706b6 0x7ec58c45bd8676 0x9d458348d593ca) (w 0x1cc42a1833b06a2 0x13ec26d84170666 0x24260fe85bd0e66 0x1a4c11381fb0cd1)) (q (w 0xd6c194837d0a7a 0x13ec396845b1212 0xcec2de87330a86 0x7f413684870e4e) (w 0xcee39483330e62 0x219c38e82770b71 0xa322dcc7290796 0x212a2dec71d055a)))) (q (q (q (w 0xd141a0803305be 0x9dc342866b0be6 0x1324392871b0a7e 0x265c2de85f38626) (w 0x1cc40fe85b90e46 0xcec39087290666 0x17cc0fe45b98e3e 0x1c8c4cb833b0e52)) (q (w 0xcb4433871d164a 0x1c8419981fd0b72 0x19d22dcc71f0676 0xdbc1e585bd90ce) (w 0x1c842dc8aef0be7 0x1a1639681fd0676 0x121c34282ad0435 0x86e26f833b0e42))) (q (q (w 0x170404d85ab04a5 0x19fc1e186810d6e 0x1a4c0fd853f1582 0xd6c194837d074a) (w 0x1ccc13687270cea 0x219c19486868b57 0x1cc410d85430b56 0x16e42f987230666)) (q (w 0x86e0fe833b0e42 0x86c195832d0b79 0x7f419d87210b72 0x219c1e587228437) (w 0xcce38f8a9b07ea 0x2bdc199836f10a9 0x1c841568a1a8667 0xccc3918a1f07e6))))) (q (q (q (q (w 0x7f4243821b15ee 0x86e040839483fb 0xcce29f8ac30729 0xcee4a684210b99) (w 0xd420fec48703fa 0x121c19d45ab850e 0x16f608184428b73 0x95a2e6c1fb11f1)) (q (w 0x136430f45f383d6 0x1cc233fc1fd090e 0x1a062a4854b160e 0xa32342c72904ee) (w 0x1cc4583827510ee 0x1a1438e854b0a92 0x137420b8a9b0e3e 0x1c9c13983250cfe))) (q (q (w 0x10dc280467f83fa 0x6fe21b81be8a03 0x11ca281c4370a05 0x10cc23a44738866) (w 0x11de219847688eb 0x12e225ec4350979 0x10d425d44b9886a 0x1a1647188a08977)) (q (w 0x118a343c32d1505 0x10bc27944638856 0xa7e12e829e89e7 0x119214ec25d0539) (w 0x10bc27a44658856 0x13c621784f089eb 0x6520cbc0eb032d 0x39c088419581d6)))) (q (q (q (w 0x12ae21684aa8223 0xc02253c42d094d 0x97c17e430184be 0xbfe12f82fe85fb) (w 0x9fa09fc0e9027d 0x96c13e427f84b6 0x1076076841c84fb 0x107a20dc0ed0835)) (q (w 0x28ac50a441f81da 0x21561ff8ace9097 0x2272433c3f315bd 0xa453c48e387f2) (w 0x227e46f889e9213 0xbba46fc3f31611 0xfcc46542ef84be 0x15662ac80029197))) (q (q (w 0xa2adc55b0005 0x155400145538aa6 0x15562c080f28007 0x3ca2c0c58301e5) (w 0x162407945838b0e 0x6c62d481b081e7 0x9922c3c5d104c9 0x181c20342658baa)) (q (w 0x14fe345853e880f 0x15b20d8c6770361 0x184c2b9456d8cd6 0x162633786168ae7) (w 0x16422d4c66f0bb5 0x19c42f545918cde 0x154e33885528ba3 0x161a2c0c6710b01)))))) (q (q (q (q (q (w 0x198c00145878ce2 0x174e33185d28007 0x18b22eac6470c31 0x191c2c145db8c8e) (w 0x99632382648b07 0x15622f5c6090c09 0x18242eb45598c12 0x16562df85948baf)) (q (w 0x156a2d3c5bf0b4d 0x98420e455b8b7e 0x106e130841a883b 0x107220fc261083d) (w 0x10a420d441d8852 0x107e214841e8837 0x1a1a213c431084d 0x100c59c45bf886e))) (q (q (w 0x181e00d89948c0b 0x9cc18283070cfd 0x472304c72703fa 0xd7c2eb46138256) (w 0x23fc30d834106bf 0x1cc458388d9083e 0x1c6c392854b0a92 0xadc17684790992)) (q (w 0x1c7413b81fd0c12 0x1c9c54d871f0bf2 0x185e304826d0e52 0x1c7436c82a30bd9) (w 0x123a30cc3fd07fe 0x2b9a155c4d90556 0x144412985210a46 0x9d41ab88d50a2a)))) (q (q (q (w 0xaac26e8417160e 0xadc37c871b0e4a 0x14fc2e5884908b6 0x1cb430c88d91056) (w 0xde457142ab8e52 0x20ac155862d86b6 0x1ca4396845b11b2 0x135c4f242ab8c32)) (q (w 0x13940df851111aa 0x2364415862d0556 0x1ccc396873108b6 0x1ca42a2854b0a92) (w 0x7f430c848704da 0xaae39086170c12 0xa9c24784170d01 0x17e42478ab5152a))) (q (q (w 0xaac18482a70e3e 0x9b40fe84870e4e 0x2b52155c5b90c12 0x75c45a44d78936) (w 0x17e64c984c28b73 0x1c5c3368b29153d 0x235403480650a22 0xffc45586d9008e)) (q (w 0x116c24d8ad71536 0x1cb4398818b09ca 0x152427184db0e66 0x1ca421185450a96) (w 0x1cac390872704e6 0x116c56b46098556 0x1cb4398849b0c2f 0x15142a585490e66))))) (q (q (q (q (w 0x1ca430483051536 0x1c9c13982ab0e56 0xc1c1e58a708c13 0x182639382730c12) (w 0x1b6230cc22d04a5 0x117c46b462d913a 0x198e42485c08c8f 0x254429588290729)) (q (w 0x19ae4248b030ce6 0xb622d2c5590b49 0x1c7436c8029054a 0x126c30b83fd07fe) (w 0x1524399872d0e62 0x1ca439085450a96 0x185e30482ab0e56 0xa32337c2a9074d))) (q (q (w 0x2a5456b46718542 0x126c184845b0ce2 0x1ccc5ab872d0e62 0x185c2a2854b0a92) (w 0x108c393860904da 0x1826155872b0e52 0x138a30bc323155d 0x17f2192c4dd064a)) (q (w 0x31436c45e58bca 0x19fe2d5871c8cef 0x1cb45668639162d 0x29c439046818e56) (w 0x1c7454a83fd060a 0xc1c1828a9a8d0f 0x14b44da8acc8d17 0x1c844b784170536)))) (q (q (q (w 0xeac1e583df0c2e 0x1cca455c7330936 0x25bc59149958d02 0x1ccc1d583df13cb) (w 0x17402b855a9437 0x1b6253cc0c71457 0xb642ec8a790052 0x1c6c39282950532)) (q (w 0x21042b283130df2 0x2abe11c855c9507 0x139456b852908c2 0x107426d8aeb0c3a) (w 0x132437c8725082e 0x2b0e42486730b82 0x265414a8a83166d 0x10e42d5871f1586))) (q (q (w 0x1cb424d8a1b0e62 0x15242a5872b0e66 0x1741774a838a8a 0xa641a083450db2) (w 0xb6439082750052 0xa5447f83a105ae 0x136c20b899511b2 0xd6c1b7832b0e3e)) (q (w 0x1be43928a1b1506 0x1cac2a287330936 0x94a4cac54b0e5a 0x2b5c25b85290a12) (w 0x105c26c8481026e 0x19cc2e0872d0936 0x1cac58b86391092 0x286e4b78254896f))))))))) (q (q (q (q (q (q (q (q (w 0xd94541c69301c2 0x12dc43882750682 0x23642e088ff082a 0xc14190871f1092) (w 0x2cc44ca82ed0646 0x1cc439382730c12 0xaac2a287330a92 0x22ac34344b78a96)) (q (w 0x2a6a343c72b0e3a 0x22ae19483cb0b56 0x16aa4cac9631535 0x1a1c455899506de) (w 0x152c39684b70d16 0x9cc30482ab0a8a 0x118446b44b78e4e 0x38456886928d0f))) (q (q (w 0x22ae01489528d17 0x27924cac8c50a59 0x279628e83ab07c6 0x1adc4b783b91645) (w 0x198c12b4acf8a3a 0x1a4c56fc1fb15ab 0x2b3c573c0e115c7 0x126c4f284150e62)) (q (w 0x12dc2a585490e5a 0x10a4f2c2ab0e56 0x2de05b80bb0382 0x2c5205dc9cd0a51) (w 0x120438c81c1826e 0x14b420b8227045e 0xd04176838d16ae 0xa6c38e82d704ea)))) (q (q (q (w 0x273628e8727052a 0x2d5c43882ed1115 0x27345668acf882e 0x210431a89170bea) (w 0x1474393871f1606 0x1c724e6c72d0936 0x2bae14a829b10de 0x105c561834910e1)) (q (w 0x126c21c87270d02 0x2bac398872b0e5a 0x18242a489cd0e56 0x27941ad84b704da) (w 0x21024e6c2ab0e56 0x20b428a40c98192 0xbb426f482d84ae 0x2b0e081845493cb))) (q (q (w 0x2736427854b1399 0x2a2a575c13b11ad 0x126c5914a8b8316 0x2c26395872d15df) (w 0x2652436c18b10d9 0xb3423f4b158932 0xb5c438871d082e 0xe84176834104ea)) (q (w 0x2c66396849b0e4e 0x2c6414a8acf0d01 0x2c0c31a871f0e4e 0x1cac39988410bea) (w 0xd945418414959f 0x21242e08acf06b6 0xf3413686090e3e 0x1cc425b89cd0e42))))) (q (q (q (q (w 0x2a0e15585450a96 0x1adc117809b0e31 0x2b3e0fd8acb04a6 0x2d5c14a84170d01) (w 0x1ccc54183090742 0xaac39385450a96 0x273439083cd04da 0x1b62155c549096e)) (q (w 0xff41ff871d1156 0x17b24e6c7211536 0x2a0e4ad8a950542 0x2a0c18482a90741) (w 0x12dc15589cd079a 0x2c3429542ab8c12 0x18261d5896f096f 0x1cbc27383df0e66))) (q (q (w 0x1c9c13983dd0e66 0x242436c49cd8556 0xc8c4e68af707fe 0x1c9c13983cb0e42) (w 0x2a0e2e58252939b 0x1cc257bc5af1595 0x139c30449cd939a 0x1ccc155872f0e62)) (q (w 0x1c9c13983dd07be 0x2a6c1fe867e87bb 0x27341ee86098e42 0x9cc1e583230652) (w 0xa6c54043dd8e4e 0x198c129467f8936 0xf762a483dc939b 0x19ac4e8818b09a1)))) (q (q (q (w 0x246412b466b9606 0x7ec02883431233 0x37434986d906ca 0xf7420a4a8181c2) (w 0xee411d89da9633 0x57c25e49db89ce 0x123c590c497163f 0x276c57386b69647)) (q (w 0x1cc42a287331632 0xd0a592c2ab0e5e 0x62c44a4b3180a6 0x78c4388612912b) (w 0x62c20b871703be 0x1334023805304ea 0x26a41a1834109a2 0x139c2898665120a))) (q (q (w 0x1cc42a2873303f6 0xbd41c0869306b6 0x9cc592836f0e3e 0x184e155872f0e4e) (w 0x2c96231855b0c61 0x129e25385d70c85 0x18ac231464382b2 0x184e2a58612966f)) (q (w 0xe9a596cb2d074d 0x267c5664b39855a 0x267e27384191076 0x1b62567c663159d) (w 0x29c25a3c0df1322 0x2d1c3494b4f8606 0x2d1e1d28081159e 0x2c2e395849b1615)))))) (q (q (q (q (q (w 0x25bc43c83a7055a 0x1c745a382ed1502 0x2d3c38f8b191556 0x1cb42a2873309ce) (w 0x1cc41ee872704e6 0x184c39082ab0e5e 0x2b3c4274a818a96 0xc841c08693074a)) (q (w 0x9cc30987211502 0xe0639883dd0e4e 0x106416c82b10e55 0x144433288130c46) (w 0x9d446a84e70052 0x15141a883530e66 0x2a6c304872908b6 0x152c39683ff0db2))) (q (q (w 0x182639083fd0e3a 0x35c1a7801d05b9 0x1ada309c02901aa 0x1ccc30980dd13b6) (w 0x1c7436c86090a8a 0x1c8454d83fd07fe 0x184e01485508c13 0x18245a7895b152a)) (q (w 0x258c54a46098e5e 0x18241b783211536 0x1c9c13982ab0702 0x235a1c0c73107ba) (w 0x17321eec4a50946 0xab459146098476 0x213e17683528c47 0x2a0611d88c51541)))) (q (q (q (w 0x26421c0c5490701 0x62c1104a9b810a 0xbfa567c0811543 0xa6c56242ff8bde) (w 0x2c660938462958b 0xe4a591c06506a5 0x15743224b4785da 0x2d4e48b8526969f)) (q (w 0x149a5aac4e7161d 0xc3c1a84b598936 0xa14234844e96b7 0x1941ab4b5d8842) (w 0x2d86286825696bf 0x123a5b1c42116ad 0x6b42794b658842 0xc1426d4b678a2a))) (q (q (w 0x2d9c28744fb89f6 0x2da659e841c96cf 0x13725b5c06706ad 0xcc1804b6d89fa) (w 0x144a180c341068a 0x18ac58cc50f1632 0xf22315c6650b0e 0xbf2301c5d30c06)) (q (w 0x2dbe26784cd0072 0xa9c2474b719352 0x9d41ab4b73895e 0xb0415d847e96eb) (w 0x2de62ae863096ef 0x14aa5bdc28506a1 0x2304206460d8c1a 0x17bc5b748c184a6))))) (q (q (q (q (w 0x2df602380c68bdf 0x293a5acc4e716b1 0xacc1d34b7f8132 0x1ea5c1c0a31703) (w 0x99c25e4b85930e 0x2d9424b848702be 0xacc5a14b878842 0x115c14884509713)) (q (w 0x2e3602f80c69717 0x2cd628181bf1669 0x140a5c7c22d1271 0xf0c2064b918386) (w 0x88c0da81a29727 0x7c1114b95844a 0x2e6604b8222972f 0xc3452c4b9b82a2))) (q (q (w 0xd6c20a4b9d84da 0xe54106852a973f 0x19644a8891709a2 0x20725d0c8d91606) (w 0xa545a34ba3845e 0x2e9613b8340968f 0x14aa5d3c2ed0681 0xee45644ba98a16)) (q (w 0xb8c2a587229593 0x2d465a88abe9757 0x1892555cbab1555 0x7e41284bab92de) (w 0x14ac27784ed07ba 0x1a2c50d4bad8a5a 0x139c17a866a9437 0x2e1c1cd8b628cd7)))) (q (q (q (w 0xa4c20a4b878e4e 0xd6c1bc8b50975f 0x172c50d841496a3 0x9a41428b5a9763) (w 0x2ed60cf89349767 0xe9a5dbc047109d 0x67c0ee4bb9852a 0x2ef60f282529777)) (q (w 0x2efe1ec83d504e5 0x123c24b82c7163d 0x133428f847e963f 0xe941d382ed052a) (w 0x2f061e186b7012a 0x6925e1c11b08a1 0x2f160f181e10366 0xd1a5e3c1e504ad))) (q (q (w 0xb4a17cc2f900ae 0xdc41394bc984ee 0xc341d0437186f6 0x2f2e0d1821e86f7) (w 0x16462aa8591027d 0x2f3646c86590999 0x14025e7c2ed1645 0x9b41c045018386)) (q (w 0xa541cc4bd184d2 0x2f56117893897a7 0x34a5d2c2f51749 0x1a245d24bd78102) (w 0x2f6e0cf822097b3 0x107a5eec23504a5 0xc2c26d4b3d967a 0x2f860cf8aac97bf))))))) (q (q (q (q (q (q (w 0x2f8e20f85890aa9 0xdea435c29510d5 0xdee3118b1f04da 0x19da5f2c287089d) (w 0xbb41d48081013e 0x19de16b82750682 0xa7e49085df053d 0x21ba2efc3631661)) (q (w 0x1c8a43bc28710ee 0xab41bd4b2f965e 0x2cc6158886e86f7 0xd0c1a0800704fd) (w 0x2aac43b871c84ff 0x9a41408b5a97cf 0x2aac59d871c96b7 0x2cea5f3cbe7084a))) (q (q (w 0xab443d4be9884a 0x2fb64cb8ac097d7 0x2f9e597872317ce 0x14aa5f7c2af10dd) (w 0x20e42064bf189ce 0x1c7443b8bec9073 0x2fce59787231556 0x161a5fac2ed06b1)) (q (w 0x17725fbc5dd05ce 0x2fdc13e4bf98b0e 0x2c1c22d84430012 0x2aac38d87250e5a) (w 0xd9c46c8a510e52 0x62c49a871897ef 0x14ac2678227045e 0x2fdc2a1873309ce)))) (q (q (q (w 0x2124339832f1582 0x2d125fbc8d90cb2 0x10644248bf7132e 0x2f9c3958bf30e52) (w 0x1cbc59787310e46 0x117c0848442968b 0x2fce04080c497cf 0x13c25fbc2750881)) (q (w 0x296a278c5d70cbe 0xa745664bfb8586 0x6bc18e84f0853b 0x2ffe051857c97fb) (w 0x136a600c2b105b1 0x149a601c30509ee 0x18b25fec52d17fa 0x18b615282d90052))) (q (q (w 0x208a602c34905ad 0x2cbc3984487890e 0xd6c5608722965f 0x9cc18281fc980f) (w 0x7406a41fd8e4e 0x257216ec2dd1813 0xa8c0fe4c0b8502 0x28e20fecc0b090e)) (q (w 0x11c03388d50316 0x2142243c35309c6 0x88c1128227033e 0xa9438c82d9002e) (w 0x9cc390862d10f2 0x1a4c24383050612 0x108c393840d06da 0x15fc2e588d90ac2))))) (q (q (q (q (w 0x7f4424860b0a7e 0x302c555871d10ee 0x2fb20fecaab0e3a 0x1c8c60381fd0a0a) (w 0x29920fecb2f168a 0x2e8438c44878586 0x62c269462d8cd6 0x197e2eb865e8cd7)) (q (w 0x1a0238cc18b09b9 0x1c6c3928419147a 0x211a340c72b1556 0xefc1dd85d91456) (w 0x1c841d58bea90a3 0x1c7439181fd0762 0x2fbc39448d59556 0x2aac38e88d50d02))) (q (q (w 0xec439083bf0776 0x1ccc397872303fa 0x1c6c39288508d03 0x1c7c39181fd0df2) (w 0x17ba340c7330d02 0x27442a3873109ce 0x2fbc39484191606 0xefc1dd871b0e4a)) (q (w 0x1c8c0fe83b10e42 0x1c7438f872b0e66 0xabc33b45ef9556 0x1c741d887210df3) (w 0x18ac48285751556 0xefc25f843909ce 0x1c6c39181fd0776 0x17bc2a387310e4a)))) (q (q (q (w 0x1cbc340873311aa 0xbb45f983a490a3 0xa5423f851f099a 0x17d431a89d10cee) (w 0x10644208b030aca 0x1c841d588510e52 0x1c7439181fd0762 0x23542f7872b1556)) (q (w 0x147e39786810e66 0xcbc28f8547132d 0x1c8c34088d50bde 0x23ea28fc7330e5e) (w 0xa44aa45ef8326 0xe94393830304e6 0x1b6404a83a70542 0xeac1e186b70a3e))) (q (q (w 0xec43908aab0e3a 0x19de39181fd0e66 0x24141a180471625 0x151c39884e70c56) (w 0x12fc38d87250872 0xbb433b871f1622 0x1c841d58095074a 0x147c36c8aab0e3a)) (q (w 0xefc1e186b70e5e 0x1ccc0fe83b10776 0x27445e0462b8e46 0x1cac20c8b030c6a) (w 0x1adc04a83a7055a 0xec439083ab0786 0x2aac38e872303fa 0x1ca4205862a8cef)))))) (q (q (q (q (q (w 0x1cbc28f86d90cee 0x147e39181fd0e66 0x1c741d5830912c5 0xec4390851f1556) (w 0x147e39181fd0e66 0x21042b285f50df1 0x2aac38e851f0e3e 0x1c8c39983b10e42)) (q (w 0x7f4391840b03fa 0x7f42a1885e83fb 0x113c149887083fb 0x18ae094811a8a3f) (w 0x2d7a33bc2f50685 0xbd41a0468186fa 0x214627388f88df3 0x7f42a48b510e61))) (q (q (w 0xb5c151842690bf 0x1be246ac26710e2 0x132446a82750d12 0x1a4c0fd885c91ab) (w 0x217c38f88d505ee 0x2aac38e835b1432 0x1cc4273854b0e4e 0x18b246ac1fd0a92)) (q (w 0x7f42a4873109ce 0xe045ad871f05ea 0x235420a83ab07c6 0x7f4555871d0992) (w 0xe0c571462d8e42 0x2aac4ae871c91ab 0x105c1858b5692ab 0x255413a8283160e)))) (q (q (q (w 0x18b439782ab1816 0x1c9c555871d17a2 0x7f42a487310a96 0x15243988ae70e66) (w 0x222c38f462d83fa 0x217c227835b062e 0x1ca420a82bd078e 0x116422d868b16b2)) (q (w 0x2b5c2e086730bea 0x132421388491082 0x294204871b0e4a 0x1cac24d85490e62) (w 0x1a2e0fe854b0e5a 0x1c9e39888d503f9 0xaac3938ae70829 0xf445f5868b0e5e))) (q (q (w 0x1524398862d070e 0x1ccc555871d03fa 0x1adc4ed87208c5b 0x7f42a487310c5a) (w 0x2c2c396468b8e66 0xe0414184248d6f 0xab41e682d7163e 0x139c34586b717d6)) (q (w 0x152c2a4873112de 0x2aac38e81fd0992 0x2c1a1c0c62d0e66 0x2e1c3118417156a) (w 0x1a4c3318baa8d17 0x1cbc155862d0706 0x7f42a487310702 0x10543318a1a8d6f))))) (q (q (q (q (w 0xaac1338bd107de 0x152439883810e5e 0x1c9e35b862d03fa 0x2faa42fc2811009) (w 0x152c1338bd10d16 0x217c38f85490e62 0x7f415586b70e4e 0x2aac38e83810e5e)) (q (w 0x14fc1d58bb08703 0x1ccc35b83811612 0x25bc2a487310a96 0x7721c0c62d03fa) (w 0x15141c0462d8316 0x18c06b41fd83fa 0x13bc27683dc8703 0x1ade04383948d17))) (q (q (w 0x12f2393c42110e1 0x14be297850301f6 0x1cfc445c2e30e71 0x2556175873e91ab) (w 0x27c35c8afb0e79 0xabc44549638122 0x258e4b183ab074e 0x2b024b7c5390445)) (q (w 0x88c39a496392c6 0xbac3a44997844e 0x237c3a785431433 0x3624b1c9630e7a) (w 0x27c498c2af1262 0xfcc1fa873d0e76 0x212e204884b13d2 0x286e24984c502f5)))) (q (q (q (w 0x124a515c3b117a9 0x212c4b14a39829e 0x1a545e7839492c7 0x24542b8836d1192) (w 0xb843a485470e9a 0x258c1ad88790e72 0x1cd439e822d0766 0x24404e809f0d72)) (q (w 0x15c642584090102 0x126424d84930e8d 0x9544ec899694cb 0x152c1728748932f) (w 0x2ad6171873f1557 0x4dc0b64ae38e72 0x2bee172873895cf 0x2762583c2e30e7d))) (q (q (w 0x151c50c4b098b82 0x2c2e116881c9433 0x2ad655a80290e71 0x1d22244c3c30911) (w 0xb843a4495592aa 0x2cbe0fd874c9623 0x8925a2c0650d29 0x8b412a4b51829a)) (q (w 0x24541b68b4496bf 0x125a5a2c4090e9a 0x198c4564b878842 0x2eae11d874e9743) (w 0x1cfc5d8c5450e9d 0x14b25e0c3b30772 0x11841ee4bcf8466 0x2fae506874497ab)))))))) (q (q (q (q (q (q (q (w 0x1cd45328b1b13b1 0x1d2404e801b003a 0x27c39e8bc10a96 0x1cfc2a2874f0476) (w 0x15c604886b90ae2 0xabc3a38a810e79 0xb9439c82d91802 0x3743a787490d72)) (q (w 0x15c406a85450a96 0x198c4cb4a65956a 0x258c5a285410e9e 0x15c406c884b003e) (w 0xb64532873f156a 0x150c588484b956a 0x3645a28962932f 0x15c4532873f156a))) (q (q (w 0x15c42a38b108ae3 0x299439f884b0e72 0x212e01582d88ae3 0x23061b681fb1181) (w 0x4024b1c59702d9 0x2f72532c241047a 0x6b42954ab583ea 0x15625e0c23504a6)) (q (w 0xf7c1394bdd8116 0x7cc1294bed87c6 0x6d41124bf38452 0x402606c223180f) (w 0x2eac35c4c0f8e86 0x13321f0c3e307c2 0x7e42ae4bab89ce 0x5ce0b9862a9823)))) (q (q (q (w 0x136a315c3b31195 0x88a195c32b0642 0x53411148cb848a 0xcae210832a9827) (w 0x47e511811f02fd 0x240a52bc32914ad 0x37406a490380a2 0x305e01682da982b)) (q (w 0x2d9a60cc3210615 0x116c416465f8cbe 0x2d942108b2096cf 0x67427c84dc9643) (w 0x2141ff80c4833b 0xd3c00a83a889f3 0x284416a892b1142 0x1f241fc86f29837))) (q (q (w 0x9442e089a909a6 0x62c0d28223044e 0x7840f181e50366 0x42c24b8a15130a) (w 0xea450f842505da 0x5c00a802b149e 0x25f416a81031142 0x306c4958a11050e)) (q (w 0x28562a186f085ab 0x306e37882eb0dcd 0x8cc4d089f5148d 0x27d61d488a09343) (w 0x5ba60ec9130749 0x21e44fa4c1f8206 0x284445082af1422 0x30860c984ce93eb))))) (q (q (q (q (w 0x284219ec33d0999 0x24ac18484251676 0x40c4264c239142 0x3096227845708b2) (w 0x111a613c5430f99 0x2bdc52349f793ee 0x20ec4ea84cc95ef 0x228443d8a1093ab)) (q (w 0x30a656687cc90f7 0x228450882af10f5 0x2436486862690f7 0x287a615c59f02e1) (w 0xb540158447121a 0x261416b82d904ea 0x2844437897d1846 0x21ec1cd892b0612))) (q (q (w 0x9c16ac8a113ea 0x228645b825490f7 0x27c4e348b7845a 0x8cc4f6490d85aa) (w 0x1f045df89130d8a 0x7ac47d492b938e 0x25f60da824c91f7 0x7ac4ee498582c2)) (q (w 0x1a44f4804713eb 0x243406c80650d42 0x284616a88ed10f6 0x27b40f5822f1365) (w 0xe9427285310756 0x64c3e4830909be 0x1a44f48a110316 0x36403286a1138e)))) (q (q (q (w 0xb54476887b121a 0x89c0c588fa8a63 0x24ec508c223044a 0x27a435085310eb2) (w 0x364023806900ca 0xb540b488ed121a 0xabc52e453190f6 0x287e16a85311277)) (q (w 0x95a611c14b0445 0x27406a48fd91fa 0x682616c75905aa 0x30be27184db0372) (w 0x30c616a887901b1 0x2972619c87b0a62 0xb54298817f003e 0x7ac47e453190f6))) (q (q (w 0x194350804710f7 0x226c16a80690e7e 0x14c40818c33143e 0x8b40f589448a63) (w 0x30ce04f80d4943f 0xa2a61ac9c705aa 0x30de1ac8353051e 0x30e63e382e50f0d)) (q (w 0x138a61dc30909c5 0x30f618484db0372 0x138a4e5c1551395 0x30f61848c3d0342) (w 0x1a6a61fc14b1729 0x364023806513ea 0x1e0c16a817f0036 0x9c29883f507ee)))))) (q (q (q (q (q (w 0x31064f382d50326 0x31043a980a1187d 0x271c29883f705aa 0x7c0bf4c41838a) (w 0x271c6208a4f0032 0x14c41fa83f70f06 0x27ac51b899c9883 0x21ea4cec9eb06da)) (q (w 0x1a6c0238c410206 0x243401380d900ca 0xfdc16a83f50f06 0x9c4534c418a62) (w 0x31044f4890d1887 0xfd41fb878305aa 0x4640f04c418a62 0x25164f18944988b))) (q (q (w 0x311e16a893b1881 0x89c11782210ea9 0xb400e80d89893 0x310452e82d51882) (w 0x7c08f4c4b85aa 0x313616d82d9050e 0xfd43cc8c4b00d2 0x311c16a8c41005a)) (q (w 0x74a298c53107e6 0xb724fbc41913ee 0x1a1406b42dd8052 0xa1c16e82d49883) (w 0x46a16ec89b138e 0x311e2278457025a 0x7ac34f80651881 0x1b0a625c89b05aa)))) (q (q (q (w 0x1a7c0488757143e 0x3540238065013a 0x42c625889f01ae 0x1c843d6889b05aa) (w 0x227e16e8a330a62 0x226c16a80691881 0x310444f873c9883 0x42c50f86c4913f)) (q (w 0x1a4350873f0122 0x354616804700ca 0x226c16a868501ae 0x14c444f83f30e46) (w 0x35216ec2dd1466 0x1a1616a82cb11d6 0xb7244fc4170909 0x1a1634282d5013e))) (q (q (w 0x293c4f389f913e9 0x27a43508019002e 0x34c023806900ca 0x1a144768c35121a) (w 0x84a342c2dd05aa 0x30b60b689f98b32 0x30ce16a8c3305b9 0x62c0c982250ea5)) (q (w 0x31061498454986b 0x312e48680d305a9 0x293c4f38c3513e9 0x15c434d8019002e) (w 0x312c023806900ca 0xb7416a8783121a 0xb7634283f707ea 0xb72342c28708ad))))) (q (q (q (q (w 0xb7661982d50052 0x311a486c28504e5 0x6940ef4c33850e 0x2f1408e80f70256) (w 0x16ec2b980a6986b 0x106426640a7842a 0x312e08588fc8ae7 0x1c8c43c88a70e7e)) (q (w 0x7ac16a80470a62 0x229c39f80650d42 0x21e406c82d510f2 0x9f2627c2eb05aa) (w 0x13425fcc25b17f2 0xfcc3904c5193a2 0x64c0e647238e46 0x10cc5f287d098a7))) (q (q (w 0xfcc39e4c558862 0x14c43914c578e7e 0x15444a98a328e47 0xd2416d4c4f989e) (w 0x1f1c1f987b698b3 0x165e2cb816a98b7 0x28ba62ec28708a9 0x2514113822f0446)) (q (w 0xa1c00f8a330216 0x151c47a82db05b2 0x30c402380650a86 0x229c62b872318b6) (w 0x24c462782d510f2 0x1f02391c2d510f2 0xb5247ac78b07ee 0x24c639189c714be)))) (q (q (q (w 0x27ac51b89d31419 0xd6c142880493a7 0x1394196851304e6 0x28dc0e7818b09be) (w 0x27a402388f513d6 0x271c55b83a500d2 0xb5449880cb0e46 0x22d428d4a2f85ba)) (q (w 0xa14139832d09be 0x28bc1b888050892 0x18f431b8b291056 0x30f420b8423090a) (w 0x2adc1d2806911ea 0x2a9c09e8209052a 0xea41598aa50a62 0xb5449882dd0196))) (q (q (w 0x1a8231bc723138e 0x1b3a45ac69b07ee 0x120c109849b0466 0x16c42d68639119e) (w 0x27b42a381eb039e 0x271c1428c1d177e 0x22d416e80cb008e 0x14c4553813d00ca)) (q (w 0x1a44f489e70326 0xdc41a882d51262 0x27da517c72311ea 0x9d45178a350216) (w 0x14c4553837106a2 0x279c0c9804711ea 0xb54498806913d2 0x26744f649f78e46))))))) (q (q (q (q (q (q (w 0x23d44e38c1d1256 0x26761428c469257 0x84c20c8a351256 0x18e44678665090a) (w 0x73c2d885ad11ee 0x109c0c989f7146e 0x2a9c09e863713ce 0x1a44f480470a62)) (q (w 0x2adc1d28065116a 0xea41598aa5052a 0xb5449882dd0196 0x28b231bc723138e) (w 0xea400f86371422 0xb740658047138e 0x19445a806913d2 0x18de39182d51262))) (q (q (w 0x28d2495c10b135d 0x2a94213892b188e 0x6d411181511257 0x14c4553818b0346) (w 0x27a416e80cb008e 0xd3c17682d500d2 0x18dc18489e71262 0x94a0d1c723138e)) (q (w 0x89c47b89af8b82 0x8fc238810093ef 0x26fc28844719226 0x11c44f684e717e2) (w 0x744081845308b2 0x271c4f58a3713ee 0x11c61d5822711ea 0x28d2280c53b0a01)))) (q (q (q (w 0x28dc23889f713de 0x146a238c531154e 0x93407b81bb08ea 0x99c2388547188e) (w 0x2cc280853907e2 0x7c0a38427074e 0x68c112822102a2 0xb7406580470a62)) (q (w 0xd2c16a806913d2 0x279c1818931069e 0x1c8c4e386370612 0xe9c159892a8347) (w 0x32c0238531154e 0x64c1a782ed05ba 0xc244f381a3145a 0x1a44f489c70c6e))) (q (q (w 0x11c639182d51262 0x123c51a84191549 0x105c4f68535188e 0x274426884d309ce) (w 0x27ac51b81cf0b5a 0xd3c17680470a62 0x279c0d18a2d0326 0x24c403489e90612)) (q (w 0x18dc238839b05aa 0x23ea238c723138e 0x11c42a089ed045e 0x279c0d18a2d0326) (w 0x11c4e386370612 0x19445a806913d2 0x68e39182d51262 0xfde3e383f70f21))))) (q (q (q (q (w 0x14c4553813d1859 0x62c53e4471845e 0x68c067853108e2 0x27e2238c2d505ba) (w 0x11c44f4887f0326 0x14c4553813d045e 0x151c1fb4471946a 0xeac5f88a4713d6)) (q (w 0xb540668019074e 0x271c4f681a305ba 0x28b40668223044e 0x26a433989ed08e2) (w 0x33c61b82ed09a6 0x10640d182dd05aa 0x68c00b89e7146a 0x14060c5893688eb))) (q (q (w 0x279c2388a2d08ea 0xb5416e81a3019a 0x334280447193da 0x11d60d182dd05aa) (w 0x14a2280c0170345 0x13444d4867313fe 0x10944f382ed09ce 0x88c113847513da)) (q (w 0xc242388aa50a02 0x3344e380cf186e 0x11d616a82dd0346 0xa9c1d382c70929) (w 0x18de0b284bc8a6b 0x27ac2a385350922 0x334280822308ea 0xc242388aa5084a)))) (q (q (q (w 0xb7416a80cf186e 0x2a9223ac9c70346 0xc2421284711406 0x68c06789c7186e) (w 0x5c2238c2dd05aa 0x64c238813713f2 0x8bc61a89e90216 0x2a9c4f68475145a)) (q (w 0xc244f38a350a62 0xb7416a80cf186e 0x2dd2238c9c70346 0x274c222847586b6) (w 0x21842a183f708b6 0x27ac51b81cd0b62 0x2a9c51a810b08e2 0x14c461a89e90326))) (q (q (w 0x33c61b830913ce 0x271c0d182dd05aa 0x14062388541145a 0xe9a29ac019074d) (w 0x33400c801712de 0x11c40d182dd05aa 0x28b2238c501138e 0x95411389d90446)) (q (w 0xb5400b82dd019a 0xbb40c589d68a03 0x119c2fd822513d6 0x40c09e8451145a) (w 0x20dc4d4816f02da 0x279c21385010b82 0x33400c8017149e 0x150c4f68531154e)))))) (q (q (q (q (w 0xb740d189c708e2 0x149a233caa505aa 0xeac24c891709ce 0xe9c24985c313ce) (w 0x6400b8501149e 0x27b4233854713d6 0xb740d180cd0a86 0xd5a066c9c705aa)) (q (w 0xb9447542dd850a 0xfdc0d182d505d6 0xb540d18029019a 0x20dc5738224819b) (w 0x17cc4fa85c10316 0xc3419183a68347 0x64c19843f78bf6 0x119e191830c8663))) (q (q (w 0x1f0a238c49b136d 0x258c12b45018216 0x23b4309889a8a63 0x84a066c0cd05aa) (w 0x3320c6c18d0462 0x139c3de42318a8a 0x40c53142d58f72 0x1c8e2a480cc8be7)) (q (w 0x14a244dc1670201 0x2c59248b58936 0x3403a803f0076 0x1ebc21c887913e2) (w 0xa41fd876f0e0a 0x152c551400b86ca 0x23840058a9908b6 0x29142b680dd0d86)))) (q (q (q (w 0x7ec12b85c51056 0x2a741fd87230f76 0x2e46380cd01be 0x238446380291811) (w 0x2384463802905b2 0x24406a400b8016 0xfe43c80d48077 0x1d60fd836516cd)) (q (w 0x125a2b6c419099d 0x1d4a162c491058a 0xb8c3e348eb85ca 0x1406280873e91db) (w 0x17c1a148f585c2 0x24c61538a549257 0x1ce43a482e10e7d 0x1b8404186be92c7))) (w 0x96f8ea6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652358),(5,119861129502807),(29,87971601817742),(31,113810192195726),(58,544997684231725081),(83,3394471157979148427290),(91,66498742218954119836795020),(93,1661896989761962044),(100,51679127093270),(102,1835103),(121,14905419600110310195234),(136,10846928735012546469894),(143,1035927981598785678),(159,1342104577880981547),(162,132506923163821),(185,100067437764751),(194,16107577518),(195,1013431422864801934),(198,11585118260682304167978),(202,11289668611578937106450),(203,11289920815357093109778),(206,1121529913046163637),(209,6899775868149711446038),(216,126034796609696959604080660),(223,1135043461982617785),(224,113812071473195),(237,828762947891413043),(254,11677712430),(259,1116994424494465176),(264,7505387856700126030729720984199195),(268,11584965138294637936671),(269,12765845008632473411666),(280,2072671),(306,1805998431794724930),(318,1468220762757849094),(319,846849518089057878094811643982),(326,1035945575932575944),(334,7343049354730934353507200694599756),(335,32040223946947669793529922),(341,1094498417932353582),(354,129207784546474),(362,9298249004114326233178),(366,1040450275608436886),(375,30226503189645946920386566),(379,1026944424662892697),(380,103367400751573946060759059),(382,12470404365078758055954),(383,282280555275775397087943344146),(384,6937420966373282454330931436748870),(402,133605831123122),(405,1094503917571219669),(408,309521584070567438007828676663),(409,423388948615282714),(413,133606502392039),(414,1616856045618741330),(426,972895731106103367),(431,122408203798455938494070850),(440,1121521666105204940),(445,623994928667413969166757707983),(446,1026940026482163865),(448,824246703410585742),(483,247617025508246573941046919196),(494,2535581007852255610587576606720034),(496,8302030241399103266870),(501,1135030266232520860),(502,113810192195734),(507,8929210537655118815386),(515,118478272524987259750563870),(525,194620672491619),(526,194621209362531),(527,194621209395299),(529,15705358563),(530,16242229475),(531,16242262243),(561,1621357445551800360),(562,1621361843598311464),(563,133055739773139),(568,37783101309056862441259068),(569,1117024664621465800),(570,118207567044679),(571,1117024664621220008),(579,1026942225236975816),(580,4612122919274195386397),(582,71032767710572707816292511),(595,277331515939669829996165742636),(596,2515288693821595256373964144181282),(597,13429788193594314162220),(603,563013731404709948),(604,1135039063399416012),(605,1135039063399415980),(606,1135039063399170220),(619,1855551773537558632),(632,297140974715023048832253968436),(633,13724936101522781667380),(634,13724936103172250435636),(636,157236269932573),(637,1139544311555875029),(640,8486511180284925698087),(641,1135043461982617780),(655,74962256293719262833090758),(663,9150688574425945243852),(664,3758481450),(666,120960977158287),(671,3539038),(679,1751936541212688390),(680,14698537102),(681,1769950939722170374),(682,14315123789751604543522),(683,2312442300355490579888528234397714),(684,1823994135250616326),(685,1842008533760098310),(686,15089887040847405711394),(687,3375164),(688,3449143),(689,3022904),(690,3514655),(691,3547451),(692,73148498372617745977499670),(694,13651113095330943262770),(696,12215115830),(697,13651113095330943262802),(698,3383583),(702,1094503914618151066),(703,3547423),(704,14499591230488700059682),(705,14794739135668052885538),(706,1058448728514674830),(707,1769969634775760962),(708,3187043),(709,113811198918822),(711,544992735825428536),(712,247605539200129040543652315170),(714,3350827),(715,176474770718758),(716,2580783),(718,2482270),(719,3547439),(720,3186995),(722,1382641371768307718),(723,3350835),(724,3187015),(725,1040450275608510671),(727,3121473),(729,423371354281492506),(731,3383611),(732,102266997989527),(734,1612380482799722594),(735,136355885326525),(741,3547457),(742,544999332492312601),(743,102815075917974),(744,3219795),(745,1787984033285242946),(746,3285347),(747,1824012830304206914),(748,1837523629186318402),(749,3285353),(751,103366736668787293322403865),(753,423370803921633306),(754,1562800753046274118),(755,3514703),(756,3187027),(757,3318109),(758,13893189791),(759,4243021385370190667798),(761,100615380688935),(762,3514711),(764,233653805088872),(765,120410617757883),(767,3514715),(769,307039356319764441765379588124),(770,1288077325875011610),(771,1090000867498418331),(772,4612231017759879962649),(774,37783211944483109401722940),(775,1544788004811014232),(776,3514721),(777,14698537119),(779,133605831188693),(780,175925820325917),(783,15839617250),(784,9298275992726473170974),(785,76171182131347190535807180),(786,175929981108249),(789,3579078226249758515226),(790,101167352037427),(793,3383659),(794,3416427),(795,1135039063399170237),(796,3481963),(801,277331515939669829996165742653),(803,20106703344301110340738612848971055138),(807,4243016880121228533786),(808,51682348712006),(810,21475860509),(811,4026916906),(812,3449203),(815,62476231120297846563905720427876024386),(817,2629726),(820,544992735422545976),(821,1666430276136091730),(823,120960977576090),(824,8486488679886425268424),(826,8486475169637500305608),(827,103367400751576146292432918),(831,2535581007247571375893920432644156),(832,8412683683694915084441),(833,11437373169657520209951),(834,1040455773166624934),(835,20106865608529699711243525526577840162),(836,2809950),(837,2535600817311215543855833111920674),(859,104575551798932480008347677),(892,103367400751576146292432966),(908,134156727894067),(913,2039903),(915,614091710584585833374241325254),(975,125908444364895),(1026,1094495120471548102),(1027,13429788191944845393964),(1028,1117005965339533409),(1029,1117015866715603057),(1030,1117024664017289336),(1031,196819561537603),(1032,196819561537571),(1033,3383655),(1034,2629919),(1035,13893189803),(1036,9150621011627119288416),(1037,9150621011629736509529),(1038,770108),(1039,2351164),(1040,9150666047626010296409),(1041,129758144356554),(1042,3547192),(1043,2351160),(1044,102816283074587),(1045,3449209),(1046,66527433523256),(1047,66528238960696),(1048,36574286196933771651768408),(1049,8264979067335235330075),(1050,1094503917638443206),(1051,3383599),(1052,1697910392141611096),(1053,13872496542763753201752),(1054,8486484160886587252763),(1055,29319919527920161192624150),(1056,3506270),(1057,2842718),(1058,2351198),(1059,6308487190),(1060,3383390),(1061,13893189807),(1062,36573843362457421347078166),(1063,118761685434451),(1064,4612231017210124402744),(1065,2891870),(1066,1288079525166702614),(1067,36574286196931022469922886),(1068,131951999328286),(1069,3088440),(1070,66528238829624),(1071,8966104026902922125513),(1072,3481959),(1073,1914086473058533414),(1074,4464634545523806421080),(1075,12765709902292852490266),(1076,968389932254576791),(1077,13892149319),(1078,100615380738099),(1079,127008023109834),(1080,74962256293719262832951494),(1081,3023207),(1082,307044495029306091031446962228),(1083,15503909071),(1084,1695899),(1085,30239120105494),(1086,14765744335),(1087,1360143716006092842),(1088,1094477526137757846),(1089,131956025860186),(1090,2482463),(1091,1080949679992578107),(1092,13892698183),(1093,113261912268854),(1094,131953878376506),(1095,131956429242426),(1096,139103254822970),(1097,544999332895195192),(1098,101167351095319),(1099,108205613165563492789141574),(1100,932341891634348191),(1101,584376614251204040031496110220),(1102,1288081176581857311),(1103,1630427866859126826),(1104,32989308600346),(1105,166033436925999),(1106,8043712770668483002454),(1107,968374535870169230),(1108,1396182408629731366),(1109,127008023109791),(1110,175930249535544),(1111,14020088512500382261301),(1112,1657391190910009385),(1113,4464621031976212299832),(1114,14020088509751939129404),(1115,32438411829274),(1116,1044962122311065775),(1117,51681073291286),(1118,5903674260600472125494),(1119,932341340871843994),(1120,4464548966684787441689),(1121,3481935),(1122,3121212),(1123,119861130018911),(1124,3383643),(1125,1139513521471725722),(1126,2842939),(1127,3416379),(1128,2580767),(1129,86322065391674),(1130,123159128227894),(1131,247613398103490327562007412770),(1132,3440734),(1133,1139536065151606984),(1134,1139531116141191322),(1135,68725987041368),(1136,119861130412127),(1137,1288082825849298975),(1138,3481903),(1139,28521652262),(1140,3758481446),(1141,113262180835386),(1142,131956428636239),(1143,37783101309053561758769199),(1144,1135024764445753439),(1145,117661569892447),(1146,69521499588903459315114023),(1147,3383607),(1148,544999332492312632),(1149,270246217567641622),(1150,30790016876566),(1151,3449175),(1152,2810143),(1153,3468384250458057990169),(1154,3383639),(1155,1292563883072307222),(1156,123709890879647),(1157,6308618278),(1158,8523422700980582056135),(1159,1117010367546572857),(1160,1040432131183337622),(1161,1139536064883155144),(1162,9150593984536427307062),(1163,3416445),(1164,2809912),(1165,1117015865104793657),(1166,113810192195738),(1167,963869287847886934),(1168,1747451636638908482),(1169,1135006073687965820),(1170,96218677297307),(1171,120960977592474),(1172,96218006151322),(1173,103366625961301253300871199),(1174,133606032556210),(1175,16309330098),(1176,1058469622188712090),(1177,103366643826843),(1178,12617998514),(1179,102816283836559),(1180,436900847076180028),(1181,120410416210079),(1182,1058448728581857446),(1183,96217939001494),(1184,102816082550934),(1185,1062978718233223343),(1186,9150269640692338049046),(1187,932341340804694166),(1188,10738720918),(1189,118209782218911),(1190,1094504467595583658),(1191,4026916902),(1192,3416411),(1193,127008023109774),(1194,131956429209654),(1195,2744607),(1196,13893157039),(1197,963865988372881454),(1198,1695942),(1199,125908443971679),(1200,927837191353917486),(1201,1080987069697146934),(1202,1040432130981970062),(1203,963884133134033071),(1204,138548934582331),(1205,8389378077),(1206,1089973374874959933),(1207,7600896314770914394139),(1208,1135035759427665981),(1209,1117012564959494239),(1210,13208413754460270542886),(1211,1117005967889727583),(1212,1117010365936238687),(1213,51680804855830),(1214,1135011021960085660),(1215,8633787858466026315806),(1216,8929278060856559296542),(1217,8634085096041432768608),(1218,1135011021960126620),(1219,116560246309013),(1220,16309330130),(1221,102816149790862),(1222,113812004274351),(1223,423364206046470166),(1224,6308487194),(1225,3481969),(1226,68726725247036),(1227,1139510767793070134),(1228,9298167939323382202461),(1229,129206173802669),(1230,8523413693780588937390),(1231,309521584070648513799190675530),(1232,309519165923766777377276010522),(1233,56628607377455),(1234,3375160),(1235,2547768),(1236,3383667),(1237,716158662750707862),(1238,968361341596418201),(1239,27649343544),(1240,25568968760),(1241,563013731270230072),(1242,3121515),(1243,37782916841616125345742908),(1244,8412701704141611303112),(1245,35063091961344752762634262),(1246,102816753819802),(1248,37783396497499936804012088),(1249,32989308665882),(1250,270248416993755162),(1252,30226244885679970418049030),(1253,2028404386888390116774549011972102),(1254,6308724792),(1255,102816283836477),(1256,3416435),(1258,299616552599090951114170499154),(1259,13651153631026661179442),(1260,21475860539),(1261,563016481593057309),(1262,30790016974870),(1263,21476384824),(1264,27650400312),(1265,136349642858551),(1266,134156727500883),(1273,13208332681418425950255),(1274,30239925411862),(1277,129207784259739),(1278,15772434587),(1280,131956428505167),(1282,15772434575),(1283,118211393175753),(1284,21475827767),(1285,131955220553806),(1286,13872496541113814548536),(1287,1139543212648317098),(1289,96218408665131),(1290,139098825031710),(1291,13651108582383788974135),(1292,136901412266038),(1293,8892389100502855794830),(1294,131956429406286),(1295,2176963519569899757590),(1296,103915594293390),(1297,96218677321870),(1298,11585073225236054728730),(1299,13355960682153647882282),(1300,1950091627960090666),(1301,4612122919274396975163),(1304,133057014022241),(1308,129758144315567),(1309,247615211861235712817831100434),(1310,30226466282644251840438338),(1311,8264825944947636494359),(1312,9298086821201158496334),(1313,1058466323049865370),(1315,14020088508102268911676),(1316,68917073721256414755258518),(1317,972895730905194646),(1318,1013428127551529110),(1319,1094495120404332698),(1320,3449191),(1321,8486326530506415726742),(1323,8412728729038447386824),(1324,1058469622188753101),(1325,1026942225639637192),(1326,113813010899103),(1328,1026944424662982860),(1330,1026924631440031901),(1331,1026944424931451080),(1332,1013431422864801942),(1333,13872496542762007986201),(1334,1013431426891792543),(1335,120960977617099),(1336,14765744338),(1337,133605428519127),(1338,118211594469465),(1339,3023159),(1340,123623217016592193135329311),(1341,28521652266),(1342,1035928531555958934),(1343,125908712800351),(1344,563012083009675293),(1345,29058629688),(1346,1117012568180719711),(1347,981897980679020598),(1348,981897978665754648),(1349,134156726853683),(1350,131956025802831),(1351,1094477526070509718),(1352,1094477526070542490),(1353,1053959974374162527),(1354,963883581632667694),(1355,1080981572138434655),(1357,51683153666077),(1358,981902376712265752),(1359,767592344306962164347016986646),(1360,103366643630131),(1364,1094495120471548054),(1365,123707272585270),(1366,8486331036855090659496),(1367,123617277192007761833295906),(1368,1094498968963555482),(1369,129207314800838),(1370,175930250043445),(1371,120410617782426),(1372,1094498968359362743),(1373,133056142303399),(1374,2842911),(1375,4612231017210527285304),(1376,53332622934104),(1377,127558852591655),(1378,3948026620722459328591),(1379,563003285842837578),(1380,1855551772060540957),(1381,175930249510941),(1382,13356005721448725102666),(1383,103366642786331),(1384,21475827737),(1385,856686849419560108616812060701),(1386,770104),(1387,62129655578718),(1388,134702725243050),(1389,10551960980964509982742),(1390,1040449725517127830),(1391,8120942617),(1392,1013413832088191132),(1393,13825916982),(1394,1139539913509298381),(1395,20268277807),(1396,1099011914909311159),(1397,17780452892580513592883336991614500898),(1398,69521536631065378811396296),(1399,4612194984015461843004),(1400,133604756594739),(1401,102815746965565),(1402,423388396711567382),(1403,37783101309053561758744605),(1404,423371354281426970),(1405,113261912399926),(1406,1085494518957400233),(1407,12987052816779059101721),(1408,13208413754460270772294),(1409,3407966),(1410,563003286044213277),(1411,123157516771382),(1412,27649876027),(1413,6308716573),(1414,3121246),(1415,563013732344250460),(1416,1080963972637253686),(1417,113810125045910),(1418,130300517253180),(1419,3473502),(1420,113652309244507547402813528),(1421,1445724207111176252),(1422,563009333223710776),(1423,9298240006267967611082),(1424,76171292834334579537576138),(1425,972895731106177177),(1427,121502545199192),(1428,3547447),(1429,423369154989801494),(1430,990912325283471514),(1431,1116992766971658265),(1432,129208120172751),(1433,129207784562890),(1434,623996742240588306150480822446),(1435,1765472633627656232),(1436,1058466873409659034),(1437,15772434639),(1438,34458297019174952104460354),(1439,1044962122311065769),(1440,1121529913046130869),(1441,1058470172011749578),(1442,74960116147105199498666038),(1443,12766097270135124099163),(1444,133606435250383),(1445,1103484725191131290),(1446,8855486620552901755047),(1447,13466573562360965169186),(1448,1058448728716075162),(1449,1878069771875745884),(1450,4612231017211466858588),(1451,76171477315282266889027794),(1452,114852565094406983399596124),(1453,8929206035155875651785),(1454,8966203116541158547657),(1455,21475319837),(1456,175929981476953),(1457,623996742166823858302160109778),(1458,1094504467595583690),(1459,544997684231733304),(1460,34458149445222362428047426),(1461,972895730301067417),(1462,1139544311555596466),(1463,916177787583101432530488442964),(1464,1022640630961644136171813126228),(1465,1085496717980950733),(1466,118761685434439),(1467,1630361895557636173),(1468,13318999609771288756258),(1469,1040450275608510665),(1470,157240296980511),(1471,1094495120404332701),(1472,129207382007962),(1473,129207382007995),(1474,65289816507437976481112214),(1475,1094503917571096746),(1476,129207784669403),(1477,127008761258150),(1478,1288081176313389087),(1479,3579091739248066781213),(1480,1135043461982617789),(1481,12987070831177568550941),(1482,1089973926376063130),(1483,111613048217754),(1484,103366643761309),(1485,129205234262173),(1486,8929282601297611768013),(1487,123709823385689),(1488,68725785452600),(1489,8389378107),(1490,846785747288966696202599587919),(1491,12618523257621661278278),(1492,114852565094394337404878905),(1493,13651153631026661310546),(1494,63144820480378256494269480944104079394),(1495,1049462423001047200),(1496,123707272953910),(1497,8929264583050610270409),(1498,133603280773303),(1499,118761684885527),(1500,120960977158219),(1501,1094477526137757862),(1502,21476352060),(1503,1026942225773822109),(1504,1711543788650594357),(1505,8560329705972183711912),(1506,1089973376687325334),(1507,2621625),(1508,12322888963682485264458),(1509,8929070911221921120426),(1510,522480785271013458),(1511,14020088505352482938909),(1512,123709353738286),(1513,12766061181414520012826),(1514,20771641885508748347590385332159676450),(1515,87971601760283),(1516,34760417766588171598618703),(1517,1094478076094898330),(1518,122407096840658888262115334),(1519,9003105606939157643476),(1520,73450729886136926427529384),(1521,282282369181081190045405478946),(1522,1044962122311327951),(1523,13208413748962376736809),(1524,133056679428303),(1525,931000429492393648415188647990),(1526,1026944424931295389),(1527,127008291610831),(1528,14020088512500852293692),(1529,175925820301337),(1530,118210788769875),(1531,1612398074985767010),(1532,30226318708691662163992582),(1533,1026942225639629000),(1534,63140865398124028221031242144504447042),(1535,1094503916765667511),(1536,15772278926),(1537,1121529913046393045),(1538,977399330801049802),(1539,851283146058317978),(1541,14430101705),(1542,102816485294234),(1543,819754099772031030),(1544,123617129618052973133660194),(1545,1058449279075868826),(1546,1013397337870123150),(1547,113812742463647),(1548,119861331804371),(1549,131956429013022),(1550,9335079442422691332250),(1551,20268245039),(1552,13651113095330338922551),(1553,103366643802266),(1554,571996609764109550677930729494),(1555,132506184548448),(1556,896344759033901351275193958474),(1557,238047421874214),(1558,270248416591077418),(1559,1094498968359354550),(1561,8523413693780991590574),(1562,8929260061856581927062),(1563,1035946125889749142),(1564,131956429406304),(1565,1094498968963571890),(1566,8966135553749580988598),(1567,1089973926376104090),(1568,1040450824424702118),(1569,968374536943952026),(1570,1040432681274695830),(1571,1040455772025569454),(1572,7896008188952144691261),(1573,463901551636111382),(1574,968387731553378446),(1576,1878064824006098994),(1577,11437499272096421175334),(1578,125908511481958),(1580,977399330801049742),(1582,1044962121573064870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c37880830d9d 0x12c62588490937f 0x1b844e3c2e10dcd 0xb8437049d38de2) (w 0x18dc11149e78de2 0x14fa31bc2c50922 0x27ae11789e99452 0x164e09f85590b25)) (q (w 0x5ea4f6c0a10449 0x2c4439c49ef802a 0x27de171875293e3 0x1d4a4fcc09d0445) (w 0x27bc11149ff85c2 0x284617286e09407 0x28a61ce8323061d 0x291a516c6eb0201))) (q (q (w 0x8ec1dc8a2f9362 0x28d650886f09467 0x6fa51bc18113dd 0x144a0dfc4dd064a) (w 0x2e2c14448399072 0x295604e8224948b 0x114252fc42108ad 0x6ec10f4a638842)) (q (w 0x4bc09581789533 0x2a961218bca9547 0x1d62553c3230615 0xbac3ec4b1193ee) (w 0x2f2e1718796964b 0x1fea604c2e30f25 0x313e3ca8c3185ca 0x88a62bc2e30eb1)))) (q (q (q (w 0x2a6262dc1411442 0x4ac0bb4a998366 0xb8c5054177825e 0xec41d986d49417) (w 0x318606f80d698bf 0x318e369836d0d19 0x31963dd836d0d3d 0x1aea633c8eb0ec5)) (q (w 0x1072634c7590766 0x1792635c55d0c3a 0x1f322f2c39304ea 0x282c5004c6d9796) (w 0x2744534a01943a 0x31c6050822298df 0x362639c9a909a1 0x1e1263ac069002e))) (q (q (w 0xb8c3ca4c7785c6 0x1b0c1e187bc98f3 0x29043c94c5f98be 0x31ee17587fa9483) (w 0x27406a80170445 0x183e307867698fb 0x293a63fc4190e89 0xb9434d4c818032)) (q (w 0x321611f821e9907 0x125a643c2e50d55 0x13944f24c89829a 0x1afc17286ce93cb) (w 0x323617187829917 0x1e12647cc770f59 0x324e3db8c9185ca 0x32563ec82e50f15))))) (q (q (q (q (w 0x325e133826907dd 0xd4a4cccc5f1331 0x5844f74c9980d6 0xe9a64dc21f044a) (w 0x130a64ec2b30132 0x3345604c9f88b6 0x18d42404ca18812 0xa6c1cb4ca39606)) (q (w 0x329e04d83a4994b 0x28aa19ec33d0881 0x1202515c409019a 0xec43724ca9827a) (w 0xa4c14788349957 0x32be08b81a0995b 0x1bc2658c4771785 0x152c3734cb385ca))) (q (q (w 0xb9417186f1196b 0x6825a4cb490dc2 0x151c31b4cb783c2 0x12bc23482729973) (w 0x32ee2d0855488d3 0x92a65ec169188d 0x2b52124c24901f6 0x218c58b424b83d6)) (q (w 0xd9434a48638832 0xd943504cbf8e9a 0xd8c3e54cc186c2 0x1a72661ccc10d5e) (w 0x1ea4662c79b06da 0x31e43e54cc39986 0xd441488674998f 0x332e00b81789993)))) (q (q (q (w 0x212a666c1a503b9 0x19c3714ccf852a 0x31360158c4c99a3 0x1bca665cccb02f9) (w 0x9c4c54b499692 0x295e1ba8a569317 0x3062005c32f0015 0x10cc5a64c198696)) (q (w 0x33066608cc4969b 0x19da495c4031255 0x10c4303467787f6 0x2b4e1fe8ad28c0f) (w 0x2272662c4050189 0xff45d2489d87fe 0xbe620182f8974b 0x11a25c6c4031719))) (q (q (w 0x26245ab4469886a 0xbfe12f82fe96af 0xa7a278c42f09e1 0xff45ec429f84ba) (w 0x164e074859297b3 0x19c254fc1c5153d 0x10b41ee467184ce 0x2f562158bd487bb)) (q (w 0x191a345c42d0d15 0x100c48146478856 0x29e62018a789207 0x1be21fac3f50bbd) (w 0xff456243fb87f6 0x1be62d281948bbf 0x2b16192850309b9 0x20d2669c3ab0749)))))) (q (q (q (q (q (w 0x56446b4cd58512 0x336620c844299af 0x1afa66dc2ad05b1 0x53c0bd4cdd85c6) (w 0x338621a861e99bf 0x338e3cb82770fdd 0xd5a672c1b503bd 0x7c16c4ce78516)) (q (w 0x27be00d89ee99d3 0x33ae2288b8b08ed 0x33b63f7845b1005 0x34a677c4d90849) (w 0x2de42324cf180c6 0x2de60348c3488cb 0xbba679c11d03c1 0xa401f427b84f6))) (q (q (w 0x124416284bc807f 0x1fac22d87fe99eb 0x33e63f0810099ef 0x1eaa522ca4508ad) (w 0x121267dc7a709ce 0x19c0ef4cfd8536 0x3346668868e99ff 0x2982680c19f037d)) (q (w 0x139c3f24d0387c6 0x404682c7e10fba 0x342617287929a0f 0x402685c2e50f2d) (w 0x6640804d0d8862 0x1ff427387f89a1f 0x344e2738d089a23 0xee46484d159a16)))) (q (q (q (w 0x1b441dc87b89923 0x34660aa85909a2f 0x88a68dc4e70e99 0x32fc39d4d1d803a) (w 0x347e0a68a02997f 0x156a690c30909b5 0x26c1d34d23809a 0x349e15985fa9a4b)) (q (w 0x89411182411a1d 0x34ae0cf821e9a53 0x296a696c14102f1 0x296e1a98359051e) (w 0x1a3a697c3650ced 0x27442674d3180ce 0x33d40b184909a67 0x27ee4fd82229a6b))) (q (q (w 0x77269bc13119d5 0xbb46694d398232 0x34ee5868bf099a7 0x27961ca89e50a55) (w 0x7c41b280531099 0x2a645518d0c909b 0x34fe11f82209a7b 0x3325a5cb4b15d1)) (q (w 0x7c5274d418a96 0x8ec2964d438036 0x172c32a4d458936 0x351e1d58d450cfa) (w 0xb5c530839b0b55 0x1a7434f8287079a 0x334352840307fe 0xf4443b8a9c9a93))))) (q (q (q (q (w 0x3343548d470d1a 0x3524455868e9a8f 0x352e2a486ae9a93 0x2acc2a58d470d55) (w 0xf3c13986b10506 0x352454e83cb079a 0x31c254ec0cd0d4a 0x14b434b8137044e)) (q (w 0x167c48b88a302da 0x126c26186530c96 0x152c3554d4788b6 0x1a4c39186af1a8e) (w 0x1ac435380cd005a 0x1aa434e84030d1e 0xeac1cf82ad030e 0x1a3c06683cf153a))) (q (q (w 0x1a3c2f6869d0806 0xb5a2f6c69d0806 0x2984349c3510736 0xf341e582730502) (w 0x17b635285ed019a 0x1a3c54ec9090199 0x17b62f6869f07fe 0x26ca6a3c5450d61)) (q (w 0x29a26a4c23b13c6 0x334202868f069e 0x100434e8a89073a 0x3522534c5ed0d36) (w 0x321a6a4c6af09ce 0x1a434a8d490a8e 0xc243568a6906ae 0xf3c35883d10d1a)))) (q (q (q (w 0x1a9454483cd14c2 0x1014347869d019a 0xeac2f6869b0802 0x2a24202868f14da) (w 0x17b606685ed0d36 0x402534c6a50201 0x1e2c0804a6d8faa 0x1e340858738990f)) (q (w 0x35362cf88a29a93 0x1eb26a7c0830d85 0x353a6a8c7870536 0x13c34e4d4f811a) (w 0xdb45604d5380be 0x3343ac86971aab 0x1f246aa86ac9aaf 0xffc3704d55819a))) (q (q (w 0x14439d4d5987fa 0x2b4a6adcd530d2a 0x221444e4d5d92a2 0x1f040804d5f82da) (w 0x358e3e881009ac3 0x14fa6a6cd4d0a7d 0x35960858c2b9856 0x359e3a6810b0fd9)) (q (w 0xe926afc13d1abd 0x35a61848ab714b6 0xa4e14882931009 0x201422482af1991) (w 0xa4c1398bfb0c2e 0xc241d28ab7149e 0x2fee02f81d08893 0x54424b8cef0449))))))) (q (q (q (q (q (q (w 0x327a664c5fb0146 0x139454545638ac6 0x294428888a90886 0x2d9a545c82b0ac2) (w 0x14645744cef83f6 0x4dc0b545199a02 0x5e26b6c2231ad7 0x21ea6b7cd3d02c2)) (q (w 0x131469a4d7180a6 0x6b40794d358922 0x15ea0d6c42f0246 0x3c44d4a7b94f6) (w 0x42c3f3489b802e 0x35ce0b788a30e8e 0x32a258dcb1b1159 0x7b456a4d758936))) (q (q (w 0x35e60cf84de9aef 0x35ee06680df11e5 0x2272103c0fb040d 0x327c3d24d7d8afe) (w 0x123c3d14d7f8a96 0xa5420b849908f6 0x360e175879a9b03 0x36162a387a50a92)) (q (w 0x175c20f82bf16a9 0x2ad42aa80f30b12 0x2d561b3853f0b96 0x62c27284dd19f5) (w 0x2ca441588a90a22 0x35042a1853f11b2 0x139c2778be29b0f 0x8bc68f875497c7)))) (q (q (q (w 0x347e2a187ab044e 0x20726c4c3bb0bad 0x1e8c3d28d411a3e 0x362e5d187549a3f) (w 0x105c68f8d35029a 0x150c3d58d410f46 0x34ac67d4d1f8f4a 0x9442888137044e)) (q (w 0x20ac39d875502d6 0x361c5d088e50b96 0x350458b853f11b2 0x117c0fc85430f56) (w 0x1e943d48417020e 0x2d525d0cd1f0e3e 0x8e407985d7077e 0x14fc2e58255046a))) (q (q (w 0x3504381879d0eda 0xd9c5d085430f56 0x1ea43d2854b0f36 0x2abe11a8aae96ab) (w 0x1e6421e809b1ad9 0x1d545f188df0a1e 0x954113822f0472 0x20ac5aa8b050d82)) (q (w 0x14fc46c88e50b96 0x347c38f8ba1162e 0x35043d487030f3a 0x150c3d5854b0f36) (w 0x128c59e443d8f4a 0x144426184e709da 0x17142e3882b1326 0xc6c1ee4b3d84a2))))) (q (q (q (q (w 0x170c48b852b0a52 0x142c0fa825516ab 0x1e743b68b3d03f2 0x2f8a5d0c7a90e06) (w 0x264c41d84c3094a 0x116c2e285c71056 0x19a40fc82551a3f 0x116c381879d1742)) (q (w 0x280a334c43d0f52 0x8bc3aa814d1a6a 0x19a45d0c51d044e 0x107a334c7a3082e) (w 0x174c1d6839305e6 0x18fc32087990b12 0x1e0c2478807055a 0xb8424c8d8102b2))) (q (q (w 0x264c2ff84c305ce 0x1e743b68b171082 0x1e6c06687a3082e 0x335a31fc7ab0a8a) (w 0x360a320c4c305ce 0x35b63d58cd78a8a 0x2d52334c43d0cd2 0x347c5f18b3d03ea)) (q (w 0x129409b816b020e 0x151424c87ab0922 0x21244c980cd193e 0x1db42e085c7106e) (w 0x1e8c20b87030f3a 0x1c7c3d4843d08b6 0x1b02334c2550cd2 0x89c11d8b559736)))) (q (q (q (w 0x360611787551a3f 0x8bc11d8b550ea9 0x1e8c33482270c7e 0x10f63d4843d08b6) (w 0x33d469a81651405 0x33ea334c14d0922 0x23ca501c4e515d2 0x18c5628b4b10f2)) (q (w 0x27643aa8881033e 0x79448781fb0d3a 0x19242e5884904ae 0x1eac3d484c30ca6) (w 0x2e7e1d58b9e96ab 0x2d52241c1370905 0x1eac24d87a908b6 0x10643d384171b0f))) (q (q (w 0xc7c5604d8d887a 0x7e432083671076 0x1db440e82570356 0x14fc2e587030f3a) (w 0x1ea422d88d91056 0x3343cd8b171326 0x36366c6883b8a8a 0x2ba40cf85331269)) (q (w 0x27643d54533921e 0x28c1854d8f8a86 0x2ae45628b4b064a 0x243c6c78755033e) (w 0x2b626c7c54304ae 0x172c6c74d918036 0x36343d28d410a7e 0x10f420c87a7082e)))))) (q (q (q (q (q (w 0xeec2ec443d9b0a 0x4dc67a4d85877e 0x363e24c861e9b1b 0x14b427682bd0bad) (w 0x245c30f84990a52 0x8bc4ec8d938b86 0x105c3ce876d0eaa 0x10f420d861b0f46)) (q (w 0x187a6cac5490f52 0x2abc2944d97882e 0x1e746cb84991162 0x10f420d861d0e06) (w 0x152c2a487a90f4a 0x264c2e189170f46 0x116459e4d978b8e 0x40c5f184510472))) (q (q (w 0x243c0c581cd020a 0x33ec50184dd0e76 0x1c0c3ce876d09ca 0x15243d4843d0f42) (w 0x14746ca86690e3e 0x152c3d284170f46 0x2f8e1598496967b 0x170447b8b3d1b2d)) (q (w 0x54c0a88cf49b2f 0x1e740fc81f50aba 0x18743d184170e06 0x1ea42a5843d0836) (w 0x2cf42884d998a92 0x5bc2cd882b0ac2 0x4842308ceb0206 0x94411a82390aba)))) (q (q (q (w 0x19a438f8d971b32 0x105c381879d1b2a 0x18743d1851d0f42 0x152c3d2843d0836) (w 0x2b6259ec5490f52 0x2ba40cf8ac502a2 0x365e1d887989b2b 0x198a6c4c3bf1b11)) (q (w 0x198e59e89d9019a 0x68409b80fb19e9 0x68626e818b0426 0x2122331c6630ea9) (w 0x170459e8d99819a 0x62c08288a8967b 0x9526cdc4dd0e76 0x198c59e8d1f9a3e))) (q (q (w 0x132466646638f46 0x36762a48d98967b 0xaf418f84e716d1 0x1e9424d8a470a52) (w 0x8bc5b4c8491a82 0x245c21e879d0eda 0x17046ce87a90b86 0x35044244d9f8cc6)) (q (w 0x1e743b68b689b43 0x1ea42e18917087a 0x2da633185c11b3a 0x31ae27384ef18d5) (w 0xc5c4698aa109a1 0x139c15e85d9076a 0x157430e841d16b2 0x2a8624d84c308c2))))) (q (q (q (q (w 0x1e926d0cda10b81 0x8e43608da11542 0x2da411382350476 0x36743d48d9f0eaa) (w 0x171c4d489171326 0x1e743b685c10b86 0x2da6331843d0e06 0x367e5b489d90ea9)) (q (w 0x332a6d0cb6904a9 0x49c2324da38232 0x1c0c3ce82570986 0x36743d286490936) (w 0x34da6d2c5050a8e 0x34de6d188b90232 0x34dc6d3c90f04ad 0x8e46d287a1082e))) (q (q (w 0x10f45b48da1046a 0x366c6354da98cc6 0x1e742728cfb1406 0x147421e84170e06) (w 0x2e4020830c9b37 0x107404d8ca70992 0x38463e861d118e 0x7ec0fc869d0aba)) (q (w 0x1e7429383ab04ae 0x126c28e854d0e06 0x23dc6cd87a51092 0x36943d48da90e3e) (w 0x89c11a823b0d82 0x8e421e866316d2 0x1142020cd9f1b42 0x130c22c80b9983e)))) (q (q (q (w 0x20dc020867b1326 0x126c21e87a1082e 0x36a438f86630f4a 0xed446982228083) (w 0xaf40b585d9026e 0x1144293859f0206 0x1164635855d0cb6 0x19cc26188b11542)) (q (w 0x36a438f80410c92 0x1e743b687a50936 0x8243d084170e06 0x8ec3608da50f52) (w 0x368411382350472 0x10f43318b691b3e 0x22e42638da28083 0x2a8621e87a1082e))) (q (q (w 0x88c587809b1b2d 0x167c0b6813708fa 0x280c550871f0a7e 0x35043cd8257121e) (w 0x147420b80410a96 0x8ec3608da50f52 0x368411382350472 0x10f43318b691b3e)) (q (w 0x1e8420b8d368083 0x198e2a08543087a 0x1eac550c5451b31 0x17046cbc04116d3) (w 0x1504331890f04ae 0x157a331c0410f56 0x118431f4d999b2e 0x366411582290aba)))))))) (q (q (q (q (q (q (q (w 0x1c0c3ce841b0c3a 0x1d542a087a9087a 0x1043d585430f4a 0x1d54331871f1a9a) (w 0x1043d58545019a 0xd9c274850e8c7f 0x7040b544e98c82 0x13a422c84510206)) (q (w 0x1e0c3d3853f0b3e 0x14cc0fa81f9044e 0x199412b825505c2 0x1c7c6cb85c10c92) (w 0x1c0c3ce876d0cc6 0x33421e87a1082e 0x1e6c31f85410f52 0x1eac2a187a50a8a))) (q (q (w 0x8a460840418082 0x363c26141c18456 0x207221ec45108b2 0x15043d580cd1742) (w 0x284c240463f8a92 0x192452286330056 0x22e408c84590986 0xeec1708a3c8c83)) (q (w 0x2b3452383b1077e 0x2c242e18633122e 0x1642331c22f13b2 0x120411a823908ba) (w 0x192431c82550986 0x126c4248b170b82 0x30460a58c9a9427 0x19043d086631425)))) (q (q (q (w 0x1eac31f87a30936 0x15242a080cd0f36 0x104381879d0eda 0x33ec05d463f82d2) (w 0x187c24c8b550986 0x34dc3d0845b1742 0x147431f87a9097e 0x19061d087988177)) (q (w 0xbb41c882950756 0x245c2b98acd16b2 0x192c56b86331352 0x130c3d38cfb0c92) (w 0x2ec3d1849b1b0e 0x1e8422d80410a3a 0x18fc3d484bf1a6e 0x2ec41d87aa8177))) (q (q (w 0x12fc31f8d370f42 0x12fc3348d8a8177 0x15242a087ab019a 0x1e743b686628723) (w 0x1eac2a4879b0082 0x79c68c463f8a82 0x95c12a848103d2 0x212458b85c10c72)) (q (w 0x126c02087030f3a 0x1eac1c887a30c7e 0x5a42a48541019a 0x68467d43918e76) (w 0x6320d0c75509ca 0xc6c1ee8491026e 0x14ac28984610932 0x20ac0d085110a52))))) (q (q (q (q (w 0x170c2e285b7122e 0x2e843aa82510b82 0x12fc381876d0cd2 0x14741c887a90e76) (w 0x4ec27686868343 0x2ddc29488af0986 0x18cc48b89930902 0x2c6c2e085c30b8e)) (q (w 0x18fe24d822f115a 0xaec27682cf1479 0x2b3452385290716 0x170c3198849122e) (w 0xaee24d82510b82 0x88c049809b118d 0x18cc4248481026e 0x126c2c88480859f))) (q (q (w 0x7340c589348cc7 0x40c331863d1652 0x116c23087a108a2 0xb3c32484c308b2) (w 0x8d411d82390d82 0x18fc3aa82bb044e 0x1db40d087a30936 0x5a402087030f3a)) (q (w 0x35b41c887a90e76 0x2ee05d8391121e 0x62c0d0c4cf0f4d 0x79429081dd1776) (w 0x5ac12b82550206 0x212447289d10b82 0x1d540208b171606 0x124409b80cd1746)))) (q (q (q (w 0x7362a4871f0932 0x175c0ff83691581 0x160407985b51b12 0xb9c09382350472) (w 0x1704261825704aa 0x1db458b88491326 0x33428287030f3a 0x7340ffc5490f36)) (q (w 0xdc17f41cd838a 0x26c43387988723 0x125c65c82950102 0x16d62a4879b0a3a) (w 0x3ca31ec68b0a21 0x170c48b88af1b26 0x198e2e389931162 0x1d54343c01d0c6d))) (q (q (w 0x125c67a81530cc6 0x10f4081816b026e 0x171c4c98d7f0f42 0x12fc381879d0eda) (w 0x9543d4851d0e3e 0x54e0e688371b1e 0x157a21ec5090a51 0x31f20a9cd8102a6)) (q (w 0x54c2a6466381ba 0x147405d84bf039a 0x736066881c82a7 0x3d40818d6b19e9) (w 0x73241dcbc308a2 0x6740d041cd8a92 0x11bc261891f0a42 0x5243d0883b08b2)))))) (q (q (q (q (q (w 0x5bc2da810b038e 0x2c0c2cf895113a2 0x1cec28e80410a7e 0x36743248549019a) (w 0x12fc38f87a30eaa 0x8bc6ce85c104ae 0x6860e6823b0d82 0x1e8441d84590c79)) (q (w 0x4dc0b5810b020a 0x1c0c3b684990922 0x1cec28e871f097e 0x20ea0e6c5c51056) (w 0x35fc26187a108b2 0x12fc2e38993039a 0x2ce20e6c51d0e3e 0x231c47983d10136))) (q (q (w 0x1b0433188490b6b 0x22b4113823b0eaa 0x73641b81cd04a2 0x18f628885210985) (w 0x116c3d0859d1075 0x198c2da863d08b2 0x89c11d87550d82 0x19243328251115a)) (q (w 0x243c2a681cd0b82 0x1e8c0a981a10f52 0x147405d871f097e 0x126c462852882a7) (w 0x8ec16786c08343 0x280c0d081cd844e 0x1043198d750eaa 0x126c0ff87a90a3a)))) (q (q (q (w 0x10f415d483b838a 0x67c186443d8936 0x1e644698c49194e 0xaf42eb8313076a) (w 0x1b0450185270756 0x8ec11c80f30eaa 0x22c421e8235045e 0x20ec32486730986)) (q (w 0x1e743b681ff0f52 0x2ec38f80410e06 0x7140a9849b0a3a 0x2c3c18e8ac09077) (w 0xb9c0798d890bae 0x9540f481e70472 0x3343cd85c104ae 0x1e743b685491b3a))) (q (q (w 0x2692433c49b0e06 0x89c11d86c1059e 0x243c31f82bb0eaa 0x1e743b688670f52) (w 0x54c24d80410e06 0x12420a9c83b0e76 0x54c5b442cf95ce 0xb8459d87829077)) (q (w 0x54c3d585450f36 0x42c22148af8f46 0x1902462c7a108b6 0xeac176838d052a) (w 0x274456084cd08fe 0x143428484c10c72 0x1e9c2748b171606 0x1db46a687550a66))))) (q (q (q (q (w 0x33402087030f3a 0x95c0fc81f504aa 0x15143cd85410f52 0x20ec33286490b82) (w 0x1c7c0a987ab115e 0xac2c240bb8176 0xe360a7858a82a7 0x14a4288831717a9)) (q (w 0x245c4158bf109d3 0x79412885c30b8a 0x133c0c5819103ba 0x4643d38cfb099a) (w 0x104381876d0842 0x231a0c8c7ab045e 0xb443c18c171566 0x14ce3d08b0104ea))) (q (q (w 0x204c02088490322 0x6466ce87a91352 0x2384176818b0919 0x54c26684cf11e6) (w 0x108408c87a719f6 0x344479448d8082 0x40c54781530b0a 0x116c0cf844316a2)) (q (w 0x212424687a1084a 0x1ea44d488130082 0x2a840c887551b3a 0x3082068c71f0f46) (w 0x14ca0a9c7a719f6 0x1ea40a981918842 0x10442480cd0a92 0x1cec4d488130176)))) (q (q (q (w 0x14ce04d86c0891b 0x245c41584e90a55 0x89c12885c30b8a 0x133c0c5818f043e) (w 0x1db43d38cfb099a 0x13a63d580410e06 0x8ec36086630b69 0x64427445b5844e)) (q (w 0x26a440980411092 0x360c2a487a9029a 0x1d546c18549121e 0x335c39d80bb091a) (w 0x1e8c05d871f01a2 0xe2418b8a3a81a3 0x14a429584a30323 0x1e743b685c3122e))) (q (q (w 0x133c01c89d90713 0x1043d38cfb099a 0x3342a487a91352 0x12363d5822f1092) (w 0x2fe4287831b0a55 0x35fc25182d10d16 0x171c48b882b1326 0x1e743b685c30b8a)) (q (w 0x15243d4845b0e06 0x41c4ec82d1819a 0x116c58084430012 0x8bc24684210f42) (w 0x1ea43d588130082 0x123642480cd0a92 0xf72274ccbb0329 0x130c18a81f503f2))))))) (q (q (q (q (q (q (w 0x642320c50f0a22 0x19042608527057a 0x171c48b882b1326 0x64601c85c30b8a) (w 0x1a740318d27118d 0x1ea40f281fb03be 0x332260c0cd0a92 0x130412845b58b6a)) (q (w 0x133c176818b0322 0x1db43d38cfb099a 0x1ea402087030f3a 0x1d542da80cd0a92) (w 0xb445de41918f56 0x2408181071776 0x1e8422d8b010886 0x1d542da81910842))) (q (q (w 0x3342a487a9091a 0x26a440980411092 0x14cc62441918f56 0xe2412842d18476) (w 0x133c3aa80390b6a 0x1e9c67d8153099a 0x15243d487ab0082 0x10844624153819a)) (q (w 0x15243d4890f02a6 0x204c0208849019a 0x2ec0c8873b1352 0x3463d180d119ae) (w 0x24d20a9c1370cad 0x6460cf8255044e 0x18fc15d81cd0ea9 0x104381879d0eda)))) (q (q (q (w 0x7366ce87a90936 0x2594031802b11e5 0x28c46342bb988a 0x67c440822500c6) (w 0xaec38f8d750eaa 0x79448781fb0d3a 0x12043d48137039a 0x10424d88491b3a)) (q (w 0x11e421184270c66 0x3466b680bb01a2 0x2c220e6c9b10a51 0x1e8a15dc7ab01a2) (w 0x1eac06885c11a3e 0xaee66b82bb0eaa 0x1eac24d886703fd 0x231c65141ff8a82))) (q (q (w 0x67c69582d1026e 0x8bc3aa82270082 0x1d5436086631b4e 0x10f4113822f0476) (w 0x1eac2a6849b0986 0x12fc020879d0eda 0x34433986490b82 0x1ea405d8479084e)) (q (w 0x2ee66b82bb03fe 0x1202068ca0519bd 0xac0bd41ff8c72 0x1eac6a08ba28577) (w 0xb4605d87a50a86 0x13a21c4c2b31991 0x133c0fc82390072 0x274412b8255156a))))) (q (q (q (q (w 0x21245818d770b82 0x104381879d179a 0xb443aa40419a82 0x17040c8873a85a3) (w 0x1ea46a088491aee 0x2ec3d282d10a8e 0x82402087aa8323 0x64467d87a705a2)) (q (w 0x1e942a185470f52 0x79431640418176 0xabc42540bb8232 0x81c0a58d3c8323) (w 0x10f60a5822485a3 0x5fa246c14b14a9 0x328a260c113004e 0xfe44e644e98936))) (q (q (w 0x14ce2e588ac87f3 0x22722dac2a30925 0x157e117855f0aea 0xc2a316c081128d) (w 0x279231fc4e3064a 0x1e0a320c91712a2 0x40c454471f85ca 0x1e6e02d854e8f07)) (q (w 0x8cc04183c3014d 0x1e762108b8a814f 0x30241dcabd15a5 0x93c2e080c18aea) (w 0x219e1d986b6849f 0x331227ac31909e9 0x15fc6624845908a 0x22be1568b329103)))) (q (q (q (w 0x153a462c41f17cd 0x1e6a469c5550112 0x4f44f4479b80aa 0x269609e8170921f) (w 0x134a4d8c5890835 0x106c27ac4cf09ea 0x15742c489e58cc2 0x29dc45449e98aaa)) (q (w 0x242a501c10b193e 0x18744f2490b8216 0x284e6ad86e293cb 0x124a51dc1bf03bd) (w 0x84a0b1c15b02c6 0x3c40d484a7027a 0x14ac15f831d09e2 0x170c2db89170a5a))) (q (q (w 0x8bc12a8a2b0b82 0x106426940f18762 0x16de0998b3e894f 0x13ca51ec19b16d9) (w 0xc762888515063a 0x772255cb4f0955 0x33320dac1b50376 0x166410b41dd8226)) (q (w 0x1b5210bc13d1146 0x1ae2279c6d109ce 0xd8463c459983da 0x16962d2819694ab) (w 0x29de40183b10f75 0x1ff2550c14b1731 0x29542064b0985d6 0x2c6e113881c94ab)))))) (q (q (q (q (q (w 0xe001856f011d 0x23e063888502e1 0x15be12d825f068d 0x169607580350b49) (w 0x1812442c1e904ad 0x288a483c05f120e 0x8ec35f4b338056 0x33741e18bca9673)) (q (w 0x20fa52aca55167f 0x239460f483f810a 0x2d3e0238b1703c2 0x2d5620683b118ed) (w 0x1a5225bc3b1096d 0x1a3a597c9e3165e 0x2da61978d5b00a6 0xe522dac4b30b69))) (q (q (w 0x358219ac5ff066a 0x1b325b6c243047e 0xcd40644b999536 0x20fa19acac11082) (w 0x26243ee483f8766 0x24064808b8c9743 0x884112822702a5 0x2fe617087fa977b)) (q (w 0x1bda610c5431415 0x8ec3fe4c499956 0x2143db4c9b8d9e 0xef42ec4ca38d9e) (w 0x177c3bc43c18782 0x2aba655c25f0ede 0x8ec69d4cb983f2 0xcd604683349977)))) (q (q (q (w 0x17625a7cb4f108d 0x8bc5e54cc586ba 0x333608b8ccc9993 0x335e217842b0a1d) (w 0x7d40fc822b01e5 0xeb412b881d0bae 0x7940f04cdd857a 0x337e0b782570206)) (q (w 0x1bd436d81ed1399 0x1e6402f873c9a3f 0x14ac15f86429a9b 0xae41cb46438a4e) (w 0xe5e1d78b0312a2 0x1e663cc8a9b0d81 0x34fe0808d0f1a7d 0x4026b6caaf1b09))) (q (q (w 0x23439a41b98372 0x35fe6b3816e9aeb 0x33fa030c56b00c1 0x327a2b5c2010336) (w 0x29ec0624d818932 0x361e0c985b29b07 0x111a6c5c2e10ec5 0x40c6154d8f882e)) (q (w 0xd8428a4d9383c2 0x126c3c84d9783da 0xb843cb4d998f1e 0x16662cc86d29b37) (w 0x367639c81ed0f29 0x303e60781ed19f1 0x235a6cfcd8b0ea5 0x36863d787050ede))))) (q (q (q (q (w 0xebc6d2c3ad0bb1 0x1fdc1d887b49b4f 0x43417889c89b53 0xbe44318341052e) (w 0x230c13b83611792 0xa5e46c88ff162e 0x2b4a10cc13d0431 0x56c08042f98766)) (q (w 0x1d8c09e87f082b7 0x36ae44e86f69793 0x18c0f04dad8ed2 0x19c5c28cfe9b5f) (w 0x1e5c17287fc970b 0x36ce3ec81009b63 0x36d634d836d0f29 0x1ec40804db785c6))) (q (q (w 0x36ee1b687669b73 0x2d926dbcdb70819 0x200a6decb8702be 0x1a5a6dfc6b106da) (w 0xf0c3cb4dbb9b76 0xec45e54dc18d7e 0xec46df4dc3881a 0xd8c3d54dc59b6e)) (q (w 0x37146e14dc78d62 0x13e627c86d49b8b 0x33aa6e4cd990f2d 0x366429641d583aa) (w 0x366c3fe4dcb8f2e 0x373e18f865e9b9b 0x2d526cac4211b29 0x37466e287bd18ca)))) (q (q (q (w 0xd626d6cdad0f79 0x2343de4dd3889a 0x2b6c6314dd58ed2 0x2641d14dd79b76) (w 0x1da409e87f68747 0x21c45f78bb29bb3 0x10e41438c550a3e 0x202640487fa8a3f)) (q (w 0x109a5f7c0f71999 0xa1c1ab4ccd9662 0x37760a884969bb7 0x6fa634cc690ead) (w 0xb9c6e741d583aa 0x212456088650cca 0xec469d4dcf88b6 0x1e419389869bbf))) (q (q (w 0x1e60338cff06a6 0x1026f0c0671869 0x139c45a4de38686 0x1fa43f787eb0fce) (w 0x37964df80c4916b 0x379e3678a9b0f6d 0x4c608b813108a1 0x21243058a551919)) (q (w 0x2cfe59f8ac094ab 0x36dc6df83c318c5 0xf0e424860b167e 0x36de35583630f49) (w 0x24726f4ca470f6d 0x244069491d8122 0x37b60148a0a9bd7 0x229c080801d1b79))))))))) (q (q (q (q (q (q (q (q (w 0x45c30f8a05086a 0x1a40ef81e10336 0xa46004def8842 0x37ce3058dd09be3) (w 0x11220eac42103a9 0x39c0d644498866 0x2da60e28b68835b 0x263a433c3f310cd)) (q (w 0x6645a54df5880a 0x33960dd8ce49697 0x1642232c42b08c9 0x3a468c459181d2) (w 0x31ae0768c6a9a33 0x20fa255c42d0955 0x1014423483f87e6 0x183e1f9860e9bef))) (q (q (w 0x197a328c3fd0ca1 0xfcc54d465f99ae 0x37e621084da9537 0x31aa652c3fd1949) (w 0xfcc25b4c6b885e 0x1df41fd876c87e7 0x57c08044b784b6 0x18ae043862a82bf)) (q (w 0x228a6fdc2e30f21 0x8cc10b4dfd91ca 0x380604386d49bff 0x327a701c993193d) (w 0xba42eb4e058936 0x381e2b7876c85d3 0x2682704c8a30fed 0x59467a49a1810e)))) (q (q (q (w 0x28c651887c899eb 0x33da49ec1131279 0x2752676cced09ce 0x46467549d58832) (w 0x1d541b0875899ef 0x1fbc11988b48eab 0x1fbc6718862916b 0x382e40087ab0fee)) (q (w 0x1aea706c02b1801 0x383e3b48759160a 0x38463e683610f55 0x144409181ab1a31) (w 0x20ac22184810a52 0x19344098633122e 0x139c26186490c96 0x1cac22d849b0832))) (q (q (w 0x1cc439987290e5e 0x358a325c72d0e4a 0x36cc683851108b6 0x1d7c45a86ca8c9b) (w 0x1ca663186c48e4b 0x772395c2eb0f99 0xf7426141dd81ee 0x318e18483a0916b)) (q (w 0x8cc68cc0830429 0x1b941dc89a09c27 0x268636e86ef0d66 0x213a5bdcb7b04e5) (w 0x185c5ab4e1586b6 0x22ca70bc30914e2 0x4f42f148b386ca 0x33e41b08d609c33))))) (q (q (q (q (w 0x3143784d61923e 0x1e941b087c69c37 0x1d543b34e1d8ff6 0x11c5ba84408eab) (w 0x1ab43548adb0832 0x2dd61ad87290d1e 0x9d426985f3088d 0x17ce1a9835705da)) (q (w 0x6c270fc0871949 0x44c665403d807a 0x388620c85f28363 0x282a711c8470de1) (w 0x2d2c5624e25855e 0x67c2be84231697 0x67c5298a8e9c4f 0x38a604e8e2694a7))) (q (q (w 0x362715c4090a99 0x2abc40e4ded9bda 0x7e45608e2d9b0a 0x876113821c9c5f) (w 0x38c6386877907b9 0x1d92710c0671c41 0x142c2738253045e 0x18fc29d83a69c67)) (q (w 0x894211801f15d2 0x34fa29dc57d0442 0x2fda71ac2230486 0x9145504e379026) (w 0x44c0bb8bba9c73 0x8fc12180150202 0x67c0a58d2b044a 0x14ee0cf853a82ef)))) (q (q (q (w 0x34fe71a81471a7d 0x1a3c3468a9b0d3d 0x1b2c54d87b29c6b 0x232c0724a9b8dda) (w 0x232e06c80d3002e 0x237614088dd04e5 0x364e11181371b25 0x1aca3ccc7990dc5)) (q (w 0x34ba71dc09d012e 0x21244f046898d12 0x1edc1fb801f0446 0x1e9429d87f90d12) (w 0xe3c513468983f6 0x2b0406487f90c6a 0x1fc409b819f1606 0x9145cd82230442))) (q (q (w 0x20fe3db883f0d9e 0x1a24034897b0de1 0x369a344c1fb008e 0x13456089e18ab6) (w 0x1c3c3db883f0092 0xe9a026c7d70ef6 0xfe241fc01f164e 0x20fc1118b27844e)) (q (w 0x1a2446586f1009a 0x102441086ab03f6 0x13617587e91c56 0x1a2602380631c45) (w 0x80c6f382451b25 0x1e42465c7d91a7e 0xacc15787f1052e 0x1dec38787a507ee)))))) (q (q (q (q (q (w 0x253a14bc7f90fae 0x40c41f8223044e 0x34fc10181fd03c2 0x2e6c3f8483f8fb2) (w 0x9d44c38863048a 0xd4c1ab807b0606 0x40c41f8a7d06b6 0x1bc4465829703c2)) (q (w 0x1a2452987f91bda 0x7f469f804d0406 0xbac3f487d91c56 0x80e2cb8254809b) (w 0x25c0518de70de1 0x136175804d013a 0x1d7c3768af50f65 0xa5e1a98040848b))) (q (q (w 0x2b022cbc35b06c2 0x1f5c3bd870f19ba 0x1a263db88490b82 0x36c41fcb0b0d9d) (w 0x7141b08821117a 0x11c6f148218812 0x6417680d9114e 0x1a241d583a7074a)) (q (w 0x17d43b188211582 0x238c3db46899082 0x208642085650ec6 0x12140b8843f05a5) (w 0xabc3f88bc90f22 0x37920b8c2950566 0x20840b883a707b6 0x167c31a86890de2)))) (q (q (q (w 0x14fc58185650bce 0x13471581fd1082 0x20fa0b8c2eb0fd2 0x2043b18e1b0122) (w 0xbac0b888410aca 0x375c347404d809a 0x31920b8c04700ce 0x19c3478dbb10aa)) (q (w 0x53c5f1443f808e 0x11c0648cd08d13 0x232e1ed83a4917b 0x9d413b8c170f21) (w 0x11c3d28e1d068a 0x210406c88a70bea 0x1343f48409004e 0x58c0c448e385d6))) (q (q (w 0x24441f876282c7 0x20fe17588e3013a 0x238e0a58b1b0445 0x21042b28b7d0de1) (w 0x163c1158646930f 0x17040fd862517e6 0x238c410458f9092 0xeac71283a69043)) (q (w 0x1a243f84b7d9582 0x10943fc85f30832 0x2df41ad8e1d1ad2 0x274452889871042) (w 0x1f642048b0311b2 0x20fc02686f10fd2 0x2644378404d85d6 0x13404082eb107e))))) (q (q (q (q (w 0x20860cf8bbc809b 0x1b4a026c04d18f5 0x38541ca483f87b6 0x261e42085ff1582) (w 0x261a29dc53b1c4d 0x21b24c8c0c9008e 0x3241fc85b3008e 0x36403180e496fb)) (q (w 0x2f26204802901aa 0x2f2456083611919 0xfec01488889793 0x21045ec85f50d7e) (w 0x1b2c36086d106c2 0x18c34f4bd98766 0x31dc0148ad101b2 0x2f245ec88490b82))) (q (q (w 0xfec34e4bc98a76 0xb6c0fd82750d5a 0x23642e588ff04ae 0xec06d8cc30a7e) (w 0x370a34ec4090052 0x2f66424860b0a86 0x2f225f1c0db19e1 0x330c5ec853b0d3a)) (q (w 0x10240268bc917c6 0x1a7456f869e8d3b 0x312234ecbc917c6 0xd845608adf8a86) (w 0x1a76026869d0dc6 0xc3c134832119cd 0xa45298bc9986e 0x2f664538c4300d2)))) (q (q (q (w 0xbb426885430c41 0x19c53e83530316 0x19641ad836d0d1e 0x1bcc02688d91582) (w 0xdb469885f289a3 0x2b04528865906b6 0x2fce379898111b2 0x2fcc24884c501a1)) (q (w 0x1bb402684d10296 0x13456f80d1884a 0x1a3a262c69d17b2 0x294c2e080670c4a) (w 0x8840a582271092 0x2f64262819f044a 0x9d44ae44c58d3a 0x1a762a18c5e89a3))) (q (q (w 0x156c07580ed09a5 0x19dc02e80570bb2 0x3884368455b85ea 0xd6c1b680851c6a) (w 0x196434e8ac11322 0x236454d8b9914a2 0x7c40b469d817e 0x2b540f28b4e902f)) (q (w 0x131626281fd1537 0x131256fc1810201 0x150c71344c591c6 0x1b0c4cc8cba969f) (w 0x34d40bd4b998f7a 0xbd42534bf3940a 0x108c2a18b4a894f 0x2d2e0cf8225029a))))))) (q (q (q (q (q (q (w 0x1ef2632ce2f157d 0x150c3b44c778a86 0x1b845f1869a98f7 0x156c3704c8d8d7e) (w 0x22743764ba5974a 0xe3c57c4cbb8ebe 0x32a424284ab02b2 0x1fbc0fa81f90832)) (q (w 0x200456a8da90e2a 0x2c0c31a87691bb2 0xe3e56083af11be 0x91602380690489) (w 0x30d4654c069087d 0x9ea66ec36d19a3 0x19dc1a283430e22 0x30d213dc6770fd6))) (q (q (w 0x335c13d8ce7808e 0x2b042fa882b075e 0x1041b0884111b2 0x1a457a86f69a5f) (w 0x150c61a8769008e 0x21042b28cdd11be 0x33762628d2f009a 0x218c5d2827512b1)) (q (w 0x1d92697c6ef0de6 0x17d42b2855b113a 0xeb446c86591082 0x5fa2adcac1075e) (w 0x2e94081802b102e 0x17d42ad86f31a5e 0xeb446c86591082 0x24fc65d8ac1075e)))) (q (q (q (w 0x12dc66b827b008e 0x15942fa882b075e 0xd8442088d91582 0x1bbc5f186a884f7) (w 0x9ee13d8040896f 0x1b5c36f858f0d1d 0x2b4434b455b8dba 0x19c122855b15ea)) (q (w 0xeb442485c1008e 0x1b2a122cac1075e 0x2f436686d110c6 0x7940ef81a5036e) (w 0x9d440e8257044e 0x40c16c82db0026 0x9145e48bc50056 0x310c56083ab0766))) (q (q (w 0x6de42485c104f6 0x23645288b610889 0x40c65d88490b82 0x10fc1ab8bc504ea) (w 0x15940db835b06da 0x131413d8c431082 0x214c6e141b799ba 0x1041b08e0d048b)) (q (w 0x10fe2b28dac84f7 0x377a2adc84111be 0xdb46df86ad045e 0x2f24033855b1b76) (w 0x283c13d8c431c1a 0x109466e81b7029e 0x1bf20dbc4c5009a 0x3ae07480eb0bc6))))) (q (q (q (q (w 0x163c3588be31b59 0x1c543c0827b9332 0xeb41b084090ed2 0x237c2b28543075e) (w 0x1041b088411582 0x283e2a187ee90a7 0x1041b088df10a6 0x1fdc10c86f690a7)) (q (w 0x237c63d804c8433 0x29f40c5821895a3 0x163c358806717c6 0x102438a87811332) (w 0x2b442a183af075a 0x159c02688df1582 0x163e26281fd0a7e 0x176440e8cb904ad))) (q (q (w 0x21242e08ac70532 0x1d4437e876118f6 0x86214cc3670eb6 0x25a410ccdbf17c6) (w 0x243e09e890f13d6 0x243c25bc4b70d99 0x14fc2b38987011a 0x243e42085ff10ce)) (q (w 0x243c1d882191331 0x86629f85670812 0x23464685df096d 0x21042ff8867130e) (w 0xa642a18218896f 0x165c53e82ed0316 0x134429836d1952 0x13140fe88410aca)))) (q (q (q (w 0x237c2c78a0e8433 0x131402688530432 0xa6621f88408433 0x1d4a21fc5430099) (w 0x2b1c2ef82951096 0x1d54033835305da 0xec446f8d5706b6 0x150c20487610ed2)) (q (w 0xeb41d7827a8b1f 0x9ee4208ac10aca 0x28ac3f787150f02 0x12da429c40906c2) (w 0x165c1768ac7199e 0xdb442085651952 0x7e418e44b78762 0x8a432e86470aba))) (q (q (w 0x2df413285d90456 0x2364046882b072e 0x1f8c38a87810dee 0x156c1b384b70fde) (w 0x163c42980411886 0x13410c85430992 0x31ea10cc1b7098a 0x142c12b431d91be)) (q (w 0x17041d88643072f 0x12de1b388490ce6 0x1d6c3a8831d18f6 0xc760268479097e) (w 0x136424b813713d5 0x2b1c14a8a7d0316 0x1594654859705da 0xd84020836d1082)))))) (q (q (q (q (q (w 0x6dc10c831d11be 0x102413d458f898a 0x36aa13dc7810e2a 0xbb443386d517c6) (w 0x38446df8ca90b2e 0x15942ff827b06da 0xc7420487ef1082 0x150c2c784c50432)) (q (w 0x38344fb427b809a 0x163e0c181b0863b 0x264232ec14f17e5 0x1a3c6df808d0762) (w 0xdb40208c430ad6 0x383418e824506c2 0x5142a1865d1a1a 0x6dc10c827b0b1e))) (q (q (w 0x17ca0a2c4c5009a 0x2e8c63b41b786b6 0x9ee02682198eae 0xc760c1811302f1) (w 0x516262814504f5 0x31c41fbc01f07ed 0x1e9c63287aa898b 0x1c0e1a18e070e06)) (q (w 0xfde58d83f70445 0x229c1d58a9b01a1 0x88c00f8017074e 0x36fa1fbc14507ee) (w 0x1fbc40087f71c42 0x7f458d83f68f57 0x339c38143f791c6 0x199466b88410bea)))) (q (q (q (w 0x1bda381c2ed1092 0x189444988470a46 0x21242e08ac103f6 0x1a5c5d186b08a47) (w 0x30d402380670a46 0xfdc00c8703114e 0x1d7c4ec87ee8a47 0xe9429183a68c4b)) (q (w 0x148e0a28ac10756 0x1d7c3b285730ec1 0x1c0e719852b045e 0x2f341ab850717ed) (w 0x1fdc358841900ce 0xeac38187ef1002 0xd6c1d483a705da 0x294442486730b82))) (q (q (w 0x1d82381c8d90cb2 0x214e26684191746 0x1892449cba30ec9 0x1704719889310a6) (w 0x214e46c86591092 0x20046ec8a270fed 0x8bc6dd48e38fde 0x165c1d580671a76)) (q (w 0x224c42982ed074a 0x18d4381829511c6 0xd84020836d1606 0x238e15983a890a7) (w 0x19cc2e08e330a4d 0x12641d582d91796 0x212424783a7140a 0x109429188530566))))) (q (q (q (q (w 0x148e0a283f703fa 0x2f3407682611c59 0x7e466b83a505da 0x2b0455f86650756) (w 0x214e44984e71092 0x4ec12981f90955 0x121423f84eb0416 0xbb414a8bcd09a6)) (q (w 0xeac15e83a5074e 0x10642e086590c6a 0x212446c8b031582 0x1c5440087690fee) (w 0x12ae25f88530fde 0x12ac56083ab1701 0x12ae026814507ee 0x13ae1578ba313ed))) (q (q (w 0x13ac212865d0e05 0x12ac1b0804106da 0xfde0a283f70a46 0xfdc52886590f55) (w 0xd84020868911b2 0x109429184ab06b6 0xfde0268543028a 0x2dd420c85071799)) (q (w 0x36ec40d86ad0d52 0x294442085650812 0x1892255c36d11b2 0x338a291c04104ee) (w 0xd0402082af09d6 0x389c02088410bea 0xbb4184804106c2 0x5141fb83a5074e)))) (q (q (q (w 0x108c1ea8b5689d7 0xd4c471806902e2 0xdb42b280410612 0x2b04420835b06c2) (w 0xeac0a283f71c4e 0x516026854309d6 0xd4a0b8c58f1a7d 0xd841b68799117a)) (q (w 0x25c62f8ac106b6 0x1ee21fbc081013a 0x34434e84eb9732 0x25c1fb8c5f0622) (w 0x5140268409013a 0x165c654804087ef 0x1ef2312c36106da 0x335c3b787b918ca))) (q (q (w 0xe3e4248665071e 0xd841b68cd10081 0x3ac4208565071e 0x13425f83f703fa) (w 0x2cfa075c1450102 0x7400a809705b2 0x25ac360438f828a 0xfde1b084091c22)) (q (w 0x36fc35689db0e51 0xfdc1a980670d3e 0xd6c0a28409012e 0x13aa1c7c38f06da) (w 0x34462f84091322 0xc4404e809718be 0x3460a28081071e 0x9ec16c88df1c15)))))))) (q (q (q (q (q (q (q (w 0x5fc081801d01a2 0x51400d80eb002a 0x30c2ad86e481d7 0x19c6e886150afe) (w 0x21e45e4804700d2 0x514068808101d6 0x19c2ba8df281d7 0x10443c8bc91952)) (q (w 0x514075836106da 0x2e8c3ab40d181a2 0x376458286cc81d7 0x383c4b48af9027a) (w 0x21e459f43118812 0x1e21fbc099071f 0xbb425580e3178e 0x212445e85c10b2e))) (q (q (w 0x1041b6835b0102 0x27c04c840906c2 0x51406880a307ee 0x10944fe814480f3) (w 0x1a45e4407980f2 0x1342a1807881a3 0x2b642a18ac480f3 0x1340cf8ae90036)) (q (w 0x38e2118079028a 0x12ae62f80911b59 0x13ae6348e190d99 0xd842a188790489) (w 0x51402682190082 0x2442ad421981c6 0x9160fe80810622 0x29f4048818b09d5)))) (q (q (q (w 0xc460fe808100d2 0x38c13d843f0489 0x150c14c4245828a 0x261c1d883b30622) (w 0x13429f857f1952 0x102410c81450102 0x9141b680e304f6 0x21e45aa87bc848b)) (q (w 0x2124048860b0ab6 0x15ac6df4299871e 0xec44c343119246 0x14fc2bf8ca901d6) (w 0x28dc14c836d0622 0x514040801b0b1e 0x1e412285430432 0xfda071c0e3009a))) (q (q (w 0x150c0a2804106c2 0x150c70b804d01c6 0x1e4026842301c6 0x3dc54c8be081c7) (w 0x25c49a899b049a 0x67c2a1801d0036 0x2b042bf84aa81d7 0x12b413d88df0a7e)) (q (w 0xd8400e801b0926 0x1340a280eb0082 0x29f210cc07901c6 0x1894654824589b2) (w 0xdb44fe853f0afe 0x6c24984ad0532 0x13410c80eb003a 0x8660a2807901c6))))) (q (q (q (q (w 0x7400a801b1435 0x1340a2821904f7 0x148c5d3421981c6 0x172c1d58dc10742) (w 0x236429f8ac111fe 0xa66600804106c2 0x9a41948cdb0ce9 0xa6418483a107e2)) (q (w 0x26424984ad095e 0x3ac00e80150036 0x38c02681450812 0x38c13d821900f2) (w 0x1b8203cc04d028a 0xf9a071c6ef194a 0x330c33b40eb8c2e 0xa406c804700c6))) (q (q (w 0x51620487a918f2 0x23fc0a28bd916f1 0x1e43dd87ff11b2 0x8665ec853a828b) (w 0x3c414cc5431005 0x51426482190ece 0x1f7c3bf804d097e 0x3c603c87310f76)) (q (w 0x51630783b10531 0x150c3b38a2b1005 0x330c0a287ff1696 0x24fc3d4804700c6) (w 0x13420480f11886 0xa62078c0790f76 0x31c20a2c76713b2 0x2c6c10cc4c518ea)))) (q (q (q (w 0x21242e081448623 0x3c40268311028b 0x2e8c14c40f180f2 0x1e43b38079009a) (w 0x3c602680f1169e 0x1cc214ccb4b0289 0x1e407886f51536 0x2074687821c8623)) (q (w 0x163c3f0898d0302 0xe3e63c821d8296 0x1ea416c82f517a5 0xd6413a886287e3) (w 0x17cc5e28c590206 0x17fc528865907e2 0x2bd442088d9008e 0x383401587f50832))) (q (q (w 0x1d9c04687ff0fda 0xd64422879486b3 0x1eec1c78767011a 0x13418880f10dea) (w 0x19c0db40f180f2 0x34a41e18a55167e 0x1f840a58171043a 0x196452884190b1e)) (q (w 0x51434487f511b2 0x1fb421287ff01e2 0x3c6026831100f2 0x51665288810c01) (w 0x134188829901e1 0x21b410a40f180f2 0x5c62e485bb04a6 0x1e8a0dbc00b0081)))))) (q (q (q (q (q (w 0x1e1210ec6ef0806 0xa666ac86e5080a 0x30b411785450ded 0x1e2a188c13d019a) (w 0x1e321acc6eb080a 0x1e421c7c6ed080a 0x1a6a1e1c6f1080a 0x1aea1f8c68f080a)) (q (w 0x25a44e143f78476 0x1ecc1ff86ec887f 0x1ef41ff86f68957 0x1bac1ff87b0895b) (w 0x1ecc1fe878c898b 0x1edc1fe879089d7 0x29041fe82d48a47 0xf444b488ee85ab))) (q (q (w 0xe9c37886dd0756 0x23c402088790806 0x3345dd82af0a8a 0x75c2a281be8a77) (w 0x1524562455b840a 0x4740ec80f70a8a 0x334036855b0a76 0x108c10e819112b6)) (q (w 0xc4436e411d8c26 0x62c4ad80410806 0x8740c88a5314fa 0x27c5894311823a) (w 0x47608e83110a77 0x116c6cc81fb1165 0x1e543c687970d36 0x8c42a480410802)))) (q (q (q (w 0x1e52188ca97019a 0x33c22adc0750a92 0x23cc1888d7b013e 0x2c7436e411d823a) (w 0x2ab402081e50806 0x3341e783ab11e2 0x126425e80f50052 0xe9c26c8493079e)) (q (w 0x15f459d80170752 0xab466d802b10f2 0xc46066811d0ce2 0x104200855b0f19) (w 0xacc04f83a70bda 0x156e47980cd00c6 0x12644ec85af179d 0x12543a987970d7e))) (q (q (w 0xf3c02084d90802 0x37400b8a7d0756 0x24fc1d483a70afa 0xacc04f80d301b2) (w 0xc444798a970ab6 0x2d5a08ec0cd023a 0x152470b43118a92 0x1e5a24ac0cd0462)) (q (w 0x124a2adc6f7080a 0x1c8c28180fb097a 0xf3c1e58d4309be 0x108c52c82b30742) (w 0x47418480cd092a 0xf0c6c084928afb 0x204c3248281071e 0x75c28d89771602))))) (q (q (q (q (w 0x9d420b857d09aa 0xf0c1c782931a86 0xe841e582730502 0xd4c03488050566) (w 0x12542118a5914c2 0x4741848989019a 0x1edc1ff86f0823b 0x1c841ff86d88527)) (q (w 0xd361a682d6892b 0xddc1b78c1916ad 0x146e1a7895c89ab 0xffc3ab8d4f087d) (w 0xf722bec4ad1342 0x14a4288810703ea 0x20ac408880f12ea 0x170c2e28813122e))) (q (q (w 0x41e22d82550b82 0x404113802302cd 0x15f40c28135020e 0x12b42628293092a) (w 0x2cec40b84b90b16 0xffc34740238532 0x11cc01141078d3e 0x9b41898c0312e6)) (q (w 0x75c27282750502 0xc440c5819b03b2 0x138c55c84db06a2 0x12ac06684d50a36) (w 0x4740db80690532 0x18f412840238462 0x204c2e586490cca 0x7ec58081358c4e)))) (q (q (q (w 0x3342a4897308b6 0x59e25682930956 0xd34434835104ea 0x8c20b84230562) (w 0x1a403381070532 0x8e118811d036e 0xc1413982a51809 0x8c26280cd149a)) (q (w 0x2f20ebc11d036e 0x12ec0b280438086 0x10442be82c901c2 0x15f205ec0cd0526) (w 0x3c05e841507c6 0x294c24a818b0336 0x212c53e887905b2 0x9cc15281d70462))) (q (q (w 0x13140668a4d060a 0x4740db80230526 0xdbc1188502801f 0x136c1a9819b06ee) (w 0x33459d800f09c6 0x3e08e81b70046 0xde42598167020d 0xac12283531492)) (q (w 0xb5c16c849304ea 0x105c21182b1102e 0x6dc01184c5001e 0x229a007c0cd023a) (w 0x6dc01480bd90f2 0x2a22007c00f023a 0xddc1bc8a8519de 0x148c27580cd06b6))))))) (q (q (w 0x59e08e800f036e 0x204048843f11d5 0x151414c8523114e 0x1a2c68541d7819a) (w 0x20444078511193e 0x171c409882b1326 0x95c09085c10b8a 0x2a2412481fb1136)) (q (w 0x61406980df01ba 0x116c0eb8027002a 0x12e4542818b0336 0x15142a48a3b1c52) (w 0x59c1ab828b04ce 0x148c2758a7f019a 0x3c14c8023036e 0x167823a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,222849156487367541195838472198),(5,14630510679),(7,8966198610191141232735),(17,8966198610189530357855),(29,87971601817742),(30,1032477053826637493076628840473),(31,13892845727),(32,1753174),(33,544757697290793402271590973580),(38,9150666050926625431646),(48,118477903405421912725274630),(58,544997684231725081),(60,9150620989087667724382),(71,3468199578132176691222),(83,4612122900030191558685),(91,66498742218954119836795020),(92,1360214646318710831),(93,1040432130981044275),(94,968387731620356238),(96,227051231723542),(100,51679127093270),(102,1835103),(104,73148498570861901556146335),(113,856725236946700783730016108570),(117,76171292771278136769462476),(120,9150620989089882316894),(121,14905419600110310195234),(131,981871590386688024),(136,10846928735012546469894),(142,8966198610191946539103),(143,1035927981598785678),(152,1040455771018895529),(154,13245325261404917006392),(159,1342104577880981547),(162,3948017612972643049498),(169,11476107311),(173,1026919682966642856),(175,1067478468093370536),(177,1080993116742623400),(179,73451099032712874758168671),(184,15791237168294584082458),(185,100067437764751),(187,9335147001363360571567),(195,1013431422864801934),(198,11585118260682304167978),(200,14698537135),(202,11289668611578937106450),(203,11289920815357093109778),(206,1121529913046163637),(208,563013732679901244),(209,6899775868149711446038),(214,1819518574713471015),(216,100617126535337),(218,103916131229862),(219,14631485535),(220,1103507265045233832),(223,9298276039463032791218),(224,123617129618055172626784290),(230,563013732343971896),(234,5111781311830805532668078679580840),(237,828762947891413043),(238,8929061902373466005673),(254,11677712430),(255,1914089222441812010),(257,32988503293990),(259,136351858401432),(264,7505387856700126030729720984199195),(267,481918149437284378),(268,73148092607368896418406554),(269,12765845008632473411666),(270,1053959971152937055),(280,2072671),(293,6308683801),(295,270246766048395286),(306,1805998431794724930),(317,132506923163803),(318,1468220762757849094),(319,846849518089057878094811643982),(326,1035945575932575944),(329,1080983767940464735),(331,118761349890134),(332,119860593147999),(334,7343049354730934353507200694599756),(335,3911160149773885472843),(341,1094498417932353582),(349,113811266068650),(354,129207784546474),(359,1360216845610401839),(360,9150607480492104474776),(362,76171255841751290015031391),(366,1040450275608436886),(372,1824019978203594818),(375,30226503189645946920386566),(379,1026944424662892697),(380,104576031436796394391986205),(382,12470404365078758055954),(383,34458075595187426402336786),(384,6937420966373282454330931436748870),(398,1085468127255675049),(402,133605831123122),(405,1094503917571219669),(408,309521584070567438007828676663),(409,423388948615282714),(410,29319919527921814218432543),(413,133606502392039),(414,35063091988392191936053318),(426,972895731106103367),(428,125907907100767),(431,122408203798455938494070850),(440,1121521666105204940),(445,623994928667413969166757707983),(446,1026940026482163865),(448,824246703410585742),(452,129208053096635),(454,129206509232294),(455,1035941174596911199),(456,34458075595187426402336795),(459,175929981575257),(465,990912328639266973),(480,15052993577442286780445),(481,1080977170870698079),(483,247617025508246573941046919196),(494,309519165997517728723721584674),(496,8302030241399103266870),(501,1135030266232520860),(502,113810192195734),(504,927828394858242072),(505,563013731606028348),(506,12618009843415447429145),(507,837755300986986554),(508,53330340937759),(509,12618090910408166268998),(515,118478272524987259750563870),(525,194620672491619),(526,194621209362531),(527,194621209395299),(529,15705358563),(530,16242229475),(531,16242262243),(542,102816284008602),(548,1094502817254269082),(561,1621357445551800360),(562,36271648864090106494255138),(563,133055739773139),(564,8892398125847945208020),(568,37783101309056862441259068),(570,118207567044679),(571,1117024664621220008),(577,1630397080600928330),(579,1026942225236975816),(580,4612122919274195386397),(582,102816284008607),(586,981880386882363438),(595,111829881547431942942285874),(596,2515288693821595256373964144181282),(597,1035947771666677855),(598,1135026963469008991),(600,1085496717980573866),(603,20771641883031961390173967773738934338),(606,1135039063399170220),(608,824254950486122655),(610,125908712407135),(616,1695815),(618,623995230382314998365729513623),(619,1855551773537558632),(628,4612194984015730294826),(629,1035947774887903327),(632,36272091640008665385680948),(633,9298248970029465772060),(634,921139219441970303187357696050),(636,10552672603038190100511),(637,1139544311555875029),(640,8486511180284925698087),(652,9298253512116429856951),(653,118211661652119),(655,74962330121229603585056975),(657,1080983771161690207),(663,9150688574425945243852),(664,3758481450),(665,238052656504888),(666,120960977158287),(669,120410416078998),(671,3539038),(679,1751936541212688390),(680,14698537102),(681,1769950939722170374),(682,14315123789751604543522),(683,2312442300355490579888528234397714),(684,1823994135250616326),(685,1135020366399242335),(686,15089887040847405711394),(687,68725584125983),(688,3449143),(689,544997684567400504),(690,3514655),(691,3547451),(692,73148498372617745977499670),(693,1094492919233421465),(694,13651113095330943262770),(695,1540282755446235158),(696,12215115830),(697,13651113095330943262802),(698,3383583),(703,3547423),(704,14499591230488700059682),(705,14794739135668052885538),(706,1058448728514674830),(707,1769969634775760962),(708,3187043),(709,113811198918822),(711,132503433502889),(712,30225285546890752019488808),(713,19949416053143706691321862),(714,3350827),(715,945838393240854617),(716,1116992773615460380),(718,2482270),(719,3547439),(720,3186995),(722,34456821090472030252523526),(723,3350835),(724,3187015),(725,1040450275608510671),(727,3121473),(729,423371354281492506),(730,1139539912234213546),(731,1040455771153162409),(732,102266997989527),(734,1612380482799722594),(735,136355885326525),(741,3547457),(742,544999332492312601),(743,102815075917974),(744,3219795),(745,1787984033285242946),(746,3285347),(747,1824012830304206914),(748,1837523629186318402),(749,3285353),(751,481935743771099215),(753,423370803921633306),(754,60147527928094857838059594),(755,3514703),(756,3187027),(757,3318109),(758,121506236194840),(759,4243021385370190667798),(762,3514711),(764,233653805088872),(765,120410617757883),(767,3514715),(769,307039356319764441765379588124),(770,1288077325875011610),(771,133056746512539),(772,4612231017759879962649),(774,37783211944483109401722940),(776,3514721),(777,14698537119),(779,133605831188693),(780,175925820325917),(783,15839617250),(784,9298275992726473170974),(785,76171182131347190535807180),(789,3579078226249758760989),(790,932341340804661275),(793,3383659),(794,3416427),(795,76171182131347188388020378),(796,3481963),(799,1094498968896454834),(800,8458366497383650343857979038072858),(801,7707625169460437423101979533148226),(803,2454431560583041301546289728946210),(805,5111781311528574073260271263498286),(806,511826555561595491127575758585906794012728),(807,4243016880121228533786),(808,50033081270342),(810,21475860509),(811,4026916906),(812,3449203),(814,138554237534383),(815,7626493056676983223126425174900802),(817,1013413282802032797),(820,9298240006267967332527),(821,1666430276136091730),(823,120960977576090),(826,8486475169637500305608),(827,12618090910408166268950),(831,2535581007247571375893920432644156),(832,8412683683694915084441),(833,11437373169657520209951),(834,1040455773166624934),(835,76171182131347189461901482),(836,129207784661167),(837,309521584144435491191057088546),(841,8154447287659701854406),(859,104575551798932480008347677),(892,163425616602537183590800834566),(908,134156727894067),(911,117661569523798),(914,63143441566239147381290757547715666022),(915,614091710584585833374241325254),(917,138553498501233),(938,9150593984536695742522),(961,1396207701826396210),(973,14351864157160289329175),(974,1094503917571088550),(975,125908444364895),(1026,1094495120471548102),(1027,13429788191944845393964),(1028,1117024662808625249),(1029,1117015866715603057),(1030,1117024664017289336),(1033,3383655),(1034,2629919),(1035,1695915),(1036,9150621011627119288416),(1038,770108),(1039,2351164),(1040,1094477526070411311),(1041,129758144356554),(1042,3547192),(1043,2351160),(1044,102816283074587),(1045,3449209),(1046,66527433523256),(1047,66528238960696),(1048,36574286196933771651768408),(1049,8264979067335235330075),(1050,1094503917638443206),(1051,3383599),(1052,36574286124868480227016760),(1053,86744375574962615928217629),(1054,8486484160886587252763),(1055,9335169515515353694236),(1056,3506270),(1057,2842718),(1059,6308487190),(1060,3383390),(1061,13893189807),(1062,4464580488031405129753),(1063,118761685434451),(1064,4612231017210124402744),(1066,1288079525166702614),(1067,36574286196931022469922886),(1068,131951999328286),(1069,3088440),(1070,66528238829624),(1071,8966104026902922125513),(1072,3481959),(1073,4243233078744483151910),(1074,4464634545523806421080),(1075,12765583798204147130397),(1076,968389932254576791),(1077,13892149319),(1079,127008023109834),(1080,74962256293719262832951494),(1081,3023207),(1082,307044495029306091031446962228),(1083,15503909071),(1084,1695899),(1085,30239120105494),(1086,14765744335),(1087,1360143716006092842),(1089,131956025860186),(1090,21475287081),(1091,1080949679992578107),(1092,13892698183),(1093,113261912268854),(1094,131953878376506),(1095,131956429242426),(1096,139103254822970),(1098,101167351095319),(1099,108205613165563492789141574),(1100,932341891634348191),(1102,157236270161951),(1103,1630427866859126826),(1104,32989308600346),(1105,166033436925999),(1106,8043712770668483002454),(1107,968374535870169230),(1108,1396182408629731366),(1109,127008023109791),(1110,175930249535544),(1111,129207784661199),(1112,1657391190910009385),(1114,7464236253309627766300575099322402),(1115,32438411829274),(1116,1044962122311065775),(1117,51681073291286),(1119,932341340871843994),(1120,4464548966684787441689),(1121,3481935),(1122,886472062527993705985995104297),(1123,119861130018911),(1124,3383643),(1125,1139531116342124698),(1126,2842939),(1127,3416379),(1128,2580767),(1129,16616688732437931716369072554770653190),(1130,123159128227894),(1131,247613398103490327562007412770),(1132,3440734),(1133,1139536065151606984),(1134,626466576730762747728709083290),(1135,68725987041368),(1136,119861130412127),(1138,3481903),(1139,28521652262),(1140,3758481446),(1141,113262180835386),(1142,131956428636239),(1144,1135024764445753439),(1145,117661569892447),(1146,69521499588903459315114023),(1147,3383607),(1148,544999332492312632),(1149,270246217567641622),(1150,30790016876566),(1151,3449175),(1152,188572083085343),(1153,396364600662286361),(1154,3383639),(1155,3209985700644520189978),(1156,123709890879647),(1157,56631157514287),(1158,8523422700980582056135),(1160,1040432131183337622),(1161,1139536064883155144),(1162,9150593984536427307062),(1163,3416445),(1164,2809912),(1165,1117015865104793657),(1166,113810192195741),(1167,963869287847886934),(1168,1747451636638908482),(1169,1135006073687965820),(1170,96218677297307),(1171,120960977592474),(1172,96218006151322),(1173,12617969311018801094687),(1174,133606032556210),(1175,16309330098),(1176,1058469622188712090),(1177,103366643826843),(1178,12617998514),(1179,102816283836559),(1180,436900847076180028),(1181,120410416210079),(1182,8670811988390934077609),(1183,96217939001494),(1184,102816082550934),(1185,1062978718233223343),(1186,9150269640692338049046),(1187,932341340804694166),(1188,10738720918),(1189,118209782218911),(1190,1094504467595583658),(1191,4026916902),(1192,3416411),(1193,127008023109774),(1194,131956429209654),(1195,2744607),(1196,13893157039),(1197,963865988372881454),(1198,1695942),(1199,125908443971679),(1200,927837191353917486),(1201,1080987069697146934),(1202,1040432130981970062),(1203,963884133134033071),(1204,138548934582331),(1205,8389378077),(1206,1089973374874959933),(1207,7600896314770914394139),(1208,1135035759427665981),(1209,1117012564959494239),(1210,13208413754460270542886),(1211,1117005967889727583),(1212,1117010365936238687),(1213,51680804855830),(1214,1135011021960085660),(1215,8633787858466026315806),(1216,8929278060856559296542),(1217,8634085096041432768608),(1218,1135011021960126620),(1220,16309330130),(1221,102816149790879),(1223,423364206046470166),(1225,3481969),(1226,68726725247036),(1227,1139510767793070134),(1228,1135030266030686301),(1230,8523413693780588937390),(1231,309521584070648513799190675530),(1233,56628607377455),(1234,1360145915297783846),(1235,2547768),(1236,3383667),(1237,716158662750707862),(1238,968361341596418201),(1239,27649343544),(1240,213862125977699),(1241,563013731270230072),(1242,3121515),(1243,37782916841616125345742908),(1244,8412701704141611303112),(1245,35063091961344752762634262),(1246,102816753819802),(1247,8855274911783164182555),(1248,37783396497499936804012088),(1249,32989308665882),(1250,270248416993755162),(1251,1008893185533534238),(1252,30226244885679970418049030),(1253,2028404386888390116774549011972102),(1254,6308724792),(1255,102816283836477),(1256,3416435),(1257,1080987069696950302),(1258,299616552599090953313529299026),(1259,13651153631026661179442),(1260,21475860539),(1262,30790016974870),(1263,21476384824),(1264,247617327739705971299544350726),(1265,136349642858551),(1266,8276139231400080858977336694308914),(1267,1080977170870575134),(1268,4125806661722910743014263376384913609589063714),(1269,563001634427650090),(1270,986391134678106271),(1271,11812593819),(1272,1080977172481187894),(1273,13208332681418425950255),(1274,30239925411862),(1275,113262180704314),(1276,103366643761311),(1277,1058470169864003754),(1278,15772434587),(1279,927843785403801658),(1280,16107962574),(1281,36574175493948579189768239),(1282,15772434575),(1283,118211393175753),(1284,21475827767),(1285,16107815009),(1286,13872496541113814548536),(1288,113260301787166),(1289,7896026205551489368087),(1290,139098825031710),(1291,13651108582383788974135),(1292,136901412266038),(1294,131956429406286),(1295,2176963519569899757590),(1296,103915594293390),(1297,96218677321870),(1298,11585073225236054728730),(1300,133055739748507),(1301,563003285842886715),(1302,810742502202261534),(1303,4612194984015327363128),(1304,133057014923378),(1305,4612194984015260221469),(1306,131955221053470),(1308,129758144315567),(1309,76171477315281164491440278),(1310,1139544311555612853),(1311,8264825944947636494359),(1313,1058466323049865370),(1314,1040455773099507878),(1315,14020088508102268911676),(1317,972895730905194646),(1318,1013428127551529110),(1319,1094495120404332698),(1320,3449191),(1321,8966153550553756844182),(1323,8412728729038447386839),(1324,1058469622188753101),(1325,8412710711340798935190),(1326,113813010899103),(1327,1094503917571063974),(1328,1026944424662982860),(1329,1094503917638443174),(1330,1026924631440031901),(1331,1026944424931451080),(1332,810742502202212376),(1333,13872496542762007986201),(1334,1053941280395296874),(1335,120960977617099),(1336,14765744338),(1337,133605428519127),(1338,118211594469465),(1339,9298276025712023183453),(1340,15090724729621026455583),(1341,19260629034),(1342,1035928531555958934),(1343,125908712800351),(1344,563012083009675293),(1345,29058629688),(1346,1117012568180719711),(1347,981897980679020598),(1348,981897978665754648),(1349,1042418959786412277014991396902),(1350,131956025802831),(1351,1094477526070509718),(1352,1094477526070542490),(1353,1053959974374162527),(1354,963883581632667694),(1355,1080981572138434655),(1358,121509927706719),(1359,93700237306117569171046422),(1360,103366643802269),(1361,101716571013289),(1362,76473487157030168680571050),(1363,121510666354899),(1364,1094495120471548054),(1365,123707272585270),(1367,15089999657227509891106),(1368,1094498968963555482),(1369,129207314800838),(1370,175930250043445),(1371,120410617782426),(1373,133056142303399),(1374,2842911),(1375,4612231017210527285304),(1376,53332622934104),(1377,127558852591655),(1378,9298276039463032750258),(1379,563003285842837578),(1380,1855551772060540957),(1381,175930249510941),(1382,13356005721448725102666),(1383,103366642786331),(1385,104576031414278396255133725),(1386,770104),(1387,62129655578718),(1389,10551960980964509982742),(1390,1040449725517127830),(1391,8892357563210970554536),(1392,1013413832088191132),(1393,13825916982),(1394,1139539913509298381),(1395,20268277807),(1396,1099011914909311159),(1397,17780452892580513592883336991614500898),(1398,69521536631065378811396296),(1399,4612194984015461843004),(1400,133604756594739),(1401,102815746965565),(1402,423388396711567382),(1403,37783101309053561758744605),(1405,113261912399926),(1406,1085494518957400233),(1407,12987052816779059101721),(1408,13208413754460270772294),(1409,3407966),(1410,563003286044213277),(1411,123157516771382),(1412,138554572243041),(1413,6308716573),(1414,3121246),(1415,563013732344250460),(1416,123159128260666),(1417,113810125045910),(1418,130300517253180),(1419,3473502),(1420,113652309244507547402813528),(1422,563009333223710776),(1423,9298240006267967611082),(1424,76171292834334579537576138),(1425,972895731106177177),(1426,16108003425),(1427,103910358843423),(1428,3547447),(1429,423369154989801494),(1430,990912325283471514),(1431,136351656902713),(1432,129208120172751),(1433,113811198918825),(1434,623996742240588306150480822446),(1435,1765472633627656232),(1436,927827293534535741),(1437,15772434639),(1438,6863017558368784269427),(1440,1121529913046130869),(1441,1058470172011749578),(1442,74960116147105199498666038),(1443,12766097270135124099163),(1444,1058472916629209118),(1445,614091710621456779331247661210),(1446,1080992019110232231),(1448,1058448728716075162),(1449,1878069771875745884),(1451,9298276039463033012434),(1452,114852565094406983399596124),(1453,8929206035155875651785),(1454,8966203116541158547657),(1455,21475319837),(1457,623996742166823858302160109778),(1458,1094504467595583690),(1459,544997684231733304),(1460,711652309847171095),(1461,972895730301067417),(1462,9335061411529963667552),(1463,916177787583101432530488442964),(1464,1022640630961644136171813126228),(1465,1085496717980950733),(1467,1630361895557636173),(1469,69823878770938177635631308),(1471,1094495120404332701),(1472,129207382007962),(1473,129207382007995),(1474,65289927314005958895829145),(1475,1094503917571096746),(1476,129207784669403),(1477,127008761258150),(1478,157236001693727),(1479,3579091739248066781213),(1480,1135043461982617789),(1481,12987070831177568550941),(1482,1089973926376063130),(1483,111613048217754),(1485,129205234262173),(1486,8929282601297611768013),(1487,123705796304985),(1488,15369650290),(1489,8389378107),(1492,114852565094394337404878905),(1493,13651153631026661310546),(1494,63144820480378256494269480944104079394),(1495,1049462423001047200),(1496,123707272953910),(1497,8929264583050610270409),(1498,133603280773303),(1499,118761684885527),(1500,120960977158219),(1501,1094477526137757862),(1502,102816283836463),(1503,1026942225773822109),(1504,1711543788650594357),(1505,8560329705972183711912),(1506,1089973376687325334),(1509,138552290541665),(1510,522480785271013458),(1511,14020088505352482938909),(1512,123709353738286),(1514,2535600816102142132265419658395682),(1515,87971601760283),(1517,1094478076094898330),(1518,122407096840658888262115334),(1519,9003105606939157643476),(1520,73450729886136926427529384),(1522,1044962122311327951),(1523,13208413748962376736809),(1524,133056679428303),(1525,931000429492393648415188647990),(1526,1026944424931295389),(1527,8929264565456276480169),(1528,14020088512500852293692),(1530,118210788769875),(1532,1117024657037074511),(1533,11437373169657520111647),(1534,63140865398124028221031242144504447042),(1535,1094503916765667511),(1536,15772278926),(1539,851283146058317978),(1540,133054732320865),(1541,14430101705),(1542,102816485294234),(1543,9150404814659709632569),(1544,102816284008621),(1545,1058449279075868826),(1546,1013397337870123150),(1547,113812742463647),(1549,131956429013022),(1550,9335079442422691332250),(1551,20268245039),(1552,16980230241),(1553,103366643802266),(1554,571996609764109550677930729494),(1555,132506184548448),(1556,896344759033901351275193958474),(1557,51680200966182),(1559,1094498968359354550),(1560,136355548954703),(1561,8523413693780991590574),(1562,8929260061856581927062),(1563,1035946125889749142),(1564,131956429406304),(1565,1094498968963571890),(1566,8966135553749580988598),(1567,1089973926376104090),(1568,1040450824424702118),(1569,968374536943952026),(1570,1040432681274695830),(1571,1040455772025569454),(1572,9298140884736309698590),(1573,463901551636111382),(1574,118211393011887),(1575,136355549659256),(1576,1878064824006098994),(1577,11437499272096421175334),(1578,125908511481958),(1579,123157785206842),(1581,842269349196808334),(1582,1044962121573064870),(1583,1135026963334570077),(1584,1013397337601654926),(1585,1094495670428688586),(1587,131955221282874),(1589,37783396502000237560561704),(1590,138553499172988),(1591,968376736504078478),(1593,1860050425496617010),(1598,103366643679391),(1599,8486321992267675230262),(1600,1094495120403939471),(1601,113259899133976),(1602,1139513522210095274),(1603,927840490828922958),(1604,1058470170803527855),(1605,131955221037084),(1607,123159933730906),(1608,8043708226387663626269),(1609,131956026753114),(1610,16108003534),(1611,1135028616763613340),(1612,7969961829223346978968),(1613,1135039057962598461),(1614,129207382007965),(1615,1657391190910009447),(1616,6510313560),(1617,8855419025868774957083),(1618,12765628834750780792858),(1619,990912328639144093),(1621,1053962165746786371),(1622,1094503917571219657),(1623,8523233530552564129959),(1624,614090803558139179633424580776),(1625,131951999180830),(1626,132501755133982),(1627,6863017556719449718934),(1628,123617277286604795088936994),(1630,1040455772025569327),(1631,9150548930945954291766),(1632,1008923974476701785),(1633,1117015867252736089),(1634,123314123386405015691821122),(1635,136354475917432),(1636,1135020362305085499),(1637,11812593830),(1638,1089998118652141775),(1641,120406858768467),(1642,73450914556265487358607560),(1643,206716307021912),(1644,13208386729564038815782),(1647,1441317919296503855),(1648,15772459234),(1650,103916131229846),(1652,13892935822),(1653,9150666051479267508390),(1654,623996742129907791676014731369),(1655,544997684231733273),(1656,824246703410593945),(1657,8486331036854822174870),(1658,76171182140359338062487722),(1659,74962256293718160435437736),(1660,1116991675178483832),(1661,9298249001915302977622),(1662,13355924648408021327914),(1663,968375087236792473),(1664,76171477315281164759933111),(1665,8412728729038313152669),(1666,1135043461781430389),(1667,76171477310752275358351477),(1668,133054732320881),(1669,138552290541681),(1670,124806650757288),(1671,8412557571359201657000),(1672,9298249016208954138736),(1673,8929151941926259171441),(1674,9298248997517256466545),(1675,8929206002164486258781),(1676,11584825526706189361181),(1677,9150404784419448447030),(1678,111613048217770),(1679,9150404802559846350878),(1680,1099011914909573335),(1681,123615100178952994213257234),(1682,990912328102273181),(1683,129207314825403),(1685,1094478076094898346),(1686,842269899086995622),(1689,1878064824006230066),(1691,9150666051479267631279),(1692,1040432681274720431),(1693,4612231017210527318076),(1694,8375664084311025746090),(1696,1974367),(1697,133605361377451),(1698,14020088508102268911645),(1699,123705259687960),(1700,8486430115490425069607),(1701,123705259655192),(1702,8043744286519219970071),(1704,8265123242997524987979),(1705,963853886832238615),(1706,8929233021562958790748),(1707,8264979098123574673466),(1709,963870386016215063),(1710,126034464712438064106168349),(1711,481935191867514911),(1712,74961665921321318558793817),(1713,1035926881885814886),(1714,463922442357039146),(1715,9150620988537844391975),(1716,8966144560948835467414),(1717,166037731794982),(1718,309515236545922655807124865058),(1719,68613513974664914764382374),(1720,47832447107097),(1721,11142887389289425362991),(1722,6863008500583537827867),(1723,8120942647),(1724,1099011913835569335),(1726,238050374803487),(1727,11142950439684209049647),(1729,423364206314905626),(1730,15053106169082507141186),(1731,4243174508307478405146),(1732,14942425704640249831490),(1733,1080966171660509242),(1734,9298240006267967209515),(1735,1612413468081176614),(1736,134702725243035),(1738,76171477315286115515064503),(1739,13872496536165609562167),(1740,8855491110951476633678),(1741,1135020364117450849),(1742,1117005969499996217),(1743,1080977172749623354),(1744,65889777961274711371776040),(1745,127005875372207),(1746,123314123386407214983512130),(1750,10552672637127211860092),(1751,828762947891486873),(1752,138554572914812),(1753,1080962878159519856),(1754,9150512885652569923662),(1755,8855401009271242760281),(1756,981883686357368922),(1758,1094503917571096749),(1762,871585959134056320819559907419),(1763,9298122867041077305433),(1764,9298240005716868702286),(1765,940910601039015841510602686524),(1766,1135039061318140001),(1767,20605488388512722794080815482464305218),(1769,8523418197380820164758),(1770,9298140900131283918875),(1772,9298212957725321977899),(1773,1040450275608486038),(1774,129207784521915),(1776,73148498557335158211854489),(1780,940906973449409311594649436220),(1781,87971601817750),(1783,73450914551753089624760479),(1784,15772278943),(1786,355810211635912726),(1787,5301854230),(1788,1099011915513651410),(1789,131955220676705),(1790,233653402034223),(1791,4612167936026263920666),(1792,9297861642867312123931),(1793,1914096369670127719),(1794,13577366654731688960103),(1795,1540348726613663766),(1796,11142968456277848973359),(1798,15772278959),(1800,9298167937122211668057),(1801,11585118260681968443421),(1807,104576031414278396255363101),(1811,76171477315283363783172250),(1816,579393721486876037111995596840),(1819,1860096054491144290),(1820,139100771704989),(1821,102814739316764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61650289fd114d 0x3c14c81b702ce 0x740b14167823a 0x24fc0a784c102f6) (w 0x108c26c8a7d004e 0x8c0db8c3702ce 0x3e08e800f0532 0x8e3d084030dd9)) (q (w 0x1bc208ec49b0ac5 0xc320b1c7a50806 0x3341d483a70796 0x231c157887902cf) (w 0xe820ebc8f3001e 0xbb453a424590d2 0x2c042b9850f04ea 0x19e440989a91056))) (q (q (w 0x92622d84190ce6 0xa2e3da83ff0ddd 0x28c122884b1869 0xabc0eb800f074e) (w 0xb261248b58848b 0x1f543f28d050fc2 0xc463e887d90fba 0x21e416b834f0751)) (q (w 0x149a189c2af03ae 0x1f7468287e10492 0x15241a6c7e50936 0x9cc3e887d90faa) (w 0xf341e58313149a 0x3c06682450756 0x1e4a122c23103ae 0x10143c74313880a)))) (q (q (q (w 0xc4c379443f8dde 0x139c0fd882e8627 0xfc42a4897708b6 0xf0c0eb80cd00ce) (w 0x3c18982310ab6 0x2752239c245071e 0xd6c1bb897709ce 0x139c19e44b3819a)) (q (w 0x9d42a4897708b6 0x30dc17684b306ae 0xf0c0eb80cd08e6 0xc4c20c82310ab6) (w 0x9141c7843f001e 0xb2627382c8848b 0x3c15984251685 0xacc1188b1f048a))) (q (q (w 0x9160078425048a 0x378219ec37516b5 0x7ec11381070446 0x21e440b856304aa) (w 0x327c32985cb0532 0x21cc64f41078956 0x9d4081847392ea 0xac40b82db02fe)) (q (w 0x3c0eb8299020e 0x12b424d84ab12e6 0x91414582930462 0x1ee41ff86f2820f) (w 0x3342a4810683af 0x109412282991676 0x21ac42b4107801e 0x1f546828419133e))))) (q (q (q (q (w 0x27c49342458fba 0x1d603a869a8967 0x1e5225cc4010d35 0x13063d484bb8802) (w 0x140e04f853501b1 0xabc0b3453580d2 0x15f60078107013e 0x41c2be80690a75)) (q (w 0x1e3403a87948a77 0x18c38f857d8802 0x41c04f8a9701b2 0x640b340d98a76) (w 0x41c007809f01b2 0x3d41038cf281b3 0x30d453e821912fa 0x34c06f80dd1886))) (q (q (w 0x33406c8069013e 0x15241188107001e 0x81e0db80d9819a 0x31bc00e8a5d1869) (w 0x81c0348029114e 0x2832103c107001e 0x204c22d844508ea 0x8662e2882b0b82)) (q (w 0x36410380d111c1 0xd42007c00f020e 0x152c00740d18a36 0x27c337400f819a) (w 0x41e11d88f881b3 0x1a6c35f84e70c11 0x10043c987970f2a 0x33406f80dd0082)))) (q (q (q (w 0xd9425d420791e6 0x10425c82070082 0x81e06688f301be 0x111615480a3074d) (w 0x11d63a983fd0ead 0x12e63de83fd0f2d 0x1afc3a983b9179d 0x21f446344bb8f0a)) (q (w 0x307c4ad453b91e6 0x19f469b8b8b0b3e 0x8ec4db852d082e 0x152402084030d66) (w 0xb5c10e82950936 0x23c413982831566 0xf3c1e683cb07a2 0x3340b1853b0756))) (q (q (w 0x3c479895f118e 0x12cc29dc0cd0a96 0x6de0db853b153a 0x1e5c0fd8d991639) (w 0x10420087950ea6 0x178420e829c8b77 0xf1417485d30c36 0x13b431989171b96)) (q (w 0x214447c85c10b86 0x7ec1b2823b04ae 0x37c06e869b0d7e 0x2a5c4708387019a) (w 0x1e5c549876b0f12 0x27c596429d8802 0x27c5c042e991c2 0x10e4174829d078b)))))) (q (q (q (q (q (w 0x16ea174c8e1001e 0x17b40b38b871042 0x33c454a8019002e 0x104404f8929030e) (w 0x10043ca82e90756 0x3342a285490082 0x6dc470853b001e 0x3a0b3c0cd0a96)) (q (w 0x1d4a0dbc16710ee 0x10144b786bf1bfe 0x156c21f83c31422 0xd24213887085d3) (w 0x101436e453b8612 0x7ec41245bb8ea6 0x19c26183f10ca6 0x3c227835708b2))) (q (q (w 0xba22e4c1b702ce 0x111415483a70132 0x25842e4828504e6 0xc2418184271a6e) (w 0x59c007841314e2 0x10fc24d897706b2 0x3342a2855b0786 0x14ec53842a9836e)) (q (w 0x3c154841506ea 0x3340db835902ce 0x27641fb82548553 0x139c266865b0b96) (w 0x27f404c8313082e 0xe841d382ed0612 0x156c0b382b31706 0xaa406681b70a8a)))) (q (q (q (w 0x17e2154c1b712ee 0x2d64227867b08b2 0x3c21f84270936 0xba618989770786) (w 0x8d435a86bd17a9 0x149c295836b0476 0x199433985130a22 0x2c7c20b84cd1352)) (q (w 0xfc427381fb05d2 0x19c18982ed0736 0xa141ab880506a2 0xf442ad8a6104e6) (w 0xeac1e783cd0796 0xd641e189770552 0x6dc0b3800f019a 0xaa429a81668553))) (q (q (w 0x1a404f80d30822 0x15240b380cd0552 0xff439042a9819a 0x366425d42e98e3a) (w 0x5bc5e843a185ca 0x34dc2288103061e 0x1a42098353084e 0x11642e08837001e)) (q (w 0x95c2e2882b0a22 0xa6406f8a8903f6 0x59c2a48a8505aa 0x3342a281b70552) (w 0x6640b28ae087e3 0x6411282230926 0x5966378151013a 0x5945e28abb0309))))) (q (q (q (q (w 0x374209835707e2 0xaa414c8069019a 0x1a44a48167036e 0x6dc15481670532) (w 0x67c04e893682cb 0xe84291418598de 0x37bc2db81d48743 0x16bc1d041d58842)) (q (w 0x37c54481fb04ae 0x6140ea894b01ba 0x2a142a284b902ca 0x59c00780cd0a92) (w 0x3e0db82a90532 0x59635f83fd0d85 0x3e066854b001d 0x1ce20b3c5b717dd))) (q (q (w 0x6de00786db080a 0x75622c810308a5 0xa140518c23188d 0x29c4181844504e6) (w 0x734113822f0b76 0x7b42738359001e 0x23cc066854912ee 0xf0c21f849b036e)) (q (w 0x15cc1768a708553 0x116c28886651352 0x10fc21382a9071e 0x156c273854b0786) (w 0x25dc0f683130a8a 0xaa60db80cd0a92 0x296433282ed18e5 0x3341ad8a610a26)))) (q (q (q (w 0x26a417689d68743 0x94c02385c106a6 0x64c11783a10bde 0x16ea129c1ed09ce) (w 0x156c15482531706 0x3342a489770a8a 0x6dc189835911e6 0xe860f68c4a8553)) (q (w 0x1cea154c87d0551 0xfc600786db0806 0x33ec27384030de5 0xffc39e43f791e2) (w 0x20c21ffc00f0db6 0xa4c22d849b09ce 0x3682202c1d70956 0x2f9c5668b770716))) (q (q (w 0x144433288130c66 0x14a40f682350472 0x101416482490636 0x126c255845b0832) (w 0x231c6a082930a3e 0x25cc27383ff0532 0x109c154828b03ae 0x116c0f6882e8493)) (q (w 0x152c1498b310956 0xffc14c88c7019a 0x9240eb897309ce 0xffa124c2a9095a) (w 0x152412442a983da 0x29cc0668545019a 0x92443e88f28493 0xe2e5b48a128493))))))) (q (q (q (q (q (q (w 0x12aa202cc4d0929 0xaa42568877023a 0x25cc2a585450526 0x231c14c80cd0a92) (w 0x158a08ec2490516 0xa4c40b84930932 0x15244b982a90a96 0x47459884ab019a)) (q (w 0xac412488c70532 0x4761248299023a 0x3342a481ed12ed 0x7542884249836e) (w 0x19e4594882b03a2 0xd5c5ac80470cfa 0x3342a582850786 0x10fc0db811d0756))) (q (q (w 0xe3a0eac55b09ce 0x25dc1e181d50592 0x10fc12485490a96 0x156c18983ab084e) (w 0xf341398a61079e 0xd64066811d0796 0x16ec4e78bf083ab 0x26a40c581930ce6)) (q (w 0x2c7c20b84cd1376 0xbb41cd839d008e 0x6dc1d5835106ae 0x139c1e6835914c2) (w 0x47406683cf0ab6 0x10941598b1e8553 0x152c4bb82a9050a 0x9cc0ea82490a92)))) (q (q (q (w 0xf341e783590626 0x756066811d0796 0x253a124cccd0a3d 0x1b4c398823b1ace) (w 0xc42154c00f1006 0xa0421282730c46 0x152c20786930492 0xf341e783ab0a92)) (q (w 0x4740ea80cd0796 0x73c578851083ab 0x189c4098b290cca 0x7b422d84170882) (w 0x152c4bb8b570786 0x9d4142838f0a92 0x6dc5308273100a 0x296c02383cb079e))) (q (q (w 0x262408e80cd079a 0x9ca0dbc1d50612 0xc244c48a6110be 0xf2c1e681d5036e) (w 0x1aca0dbc0cd023a 0x3341e886c10806 0xfc20eac1b7023a 0x2d4a124c1b703da)) (q (w 0x144410e86670936 0x8c212845b06f6 0xfdc47888f30756 0x58c08e80cd079e) (w 0x11644e04313836e 0x109c10e844f0936 0x92418982831566 0xeac1fb8d4102c6))))) (q (q (q (q (w 0x9cc47983cf11e2 0x4741e583cd12be 0x25e2124c1b7019a 0x6dc06682490a92) (w 0x105c11d89b68493 0xb5c14a839b16ae 0x9cc47983ab0506 0x7541e583cd12be)) (q (w 0x35040b1849b0492 0x3341e781b711e2 0x42c23941d5823a 0xfc413a819112b6) (w 0x6dc0b1802311e6 0x2d5c1cd82d70047 0x87424d81d50846 0x4741e788f10796))) (q (q (w 0x25e412480cd11e6 0x58e0db8d4102c6 0x2c8401184991045 0x35040b182ad1566) (w 0x23cc08e83cd079e 0x6dc4bc8249019a 0x12aa011c0cd0a92 0x3504149851f0592)) (q (w 0x25cc1d5828b084e 0xcf446d84ad03ae 0x47426288c70532 0x2fa20b1c023019a) (w 0x231c14c81631662 0x62c50141638046 0x3134272849509ba 0x108c22d81ed1382)))) (q (q (q (w 0x12b424d88770956 0xeac00780cd11b6 0xffc2628299023a 0xa2c463816312e6) (w 0x302c0118d410526 0x6de0118299118e 0x185c5ab8487163d 0x75e20780cc83ab)) (q (w 0x116c08581350885 0x12ac202813583da 0xa4c0ea84170842 0x33446d84ad0a96) (w 0xffc262811d001e 0x6dc0b188c712e6 0x293208ec0230532 0x4741ba828101a2))) (q (q (w 0x8c14c88c7019a 0x1d22011c0cd0a92 0x326c47c411d95f6 0x8c06e81639a22) (w 0x130c3fd41b7819a 0x12e416a8106843b 0x926648852c820f 0x13bc124849b1c61)) (q (w 0x1da2145c23b09da 0x89c4b4823b18fa 0x345447c42938046 0x322c0b182930533) (w 0xd2c55b416386b6 0x8c0b1809501a6 0x58c64a8a6082c7 0x58e6278a73019a)))))) (q (q (q (q (q (w 0x8c0488025016d 0x1184145802582ca 0x245c41585150a26 0xd6c12b85c30b8a) (w 0x12e41bc841306de 0x29842a585230a8a 0x58c54280cd14fe 0x152c2b8841313c6)) (q (w 0xde4011800f0a8a 0x36401140b7819a 0xa2e2188ce082c7 0x2dc066816314c2) (w 0x2d8c1a488348593 0x29fc1b7835b020e 0x3341bc8a8903e2 0x13ac542800f150e))) (q (q (w 0x20ac28a8a0d08b2 0x7c41ad8acb0b8a 0x2a1c06683791512 0x9425c8a85001e) (w 0x15142a584130a46 0x2dc1648a7f14c2 0x96066836f06f2 0x126c05bc3fd0f69)) (q (w 0x920f8c5231b32 0x2dc3c7402583ae 0x3c0f68570816f 0x8ec14c41d78046) (w 0x1d8a0dbc1b71a16 0x314c04f818b087a 0x195c092872d1152 0x2dbc20c847d08c6)))) (q (q (q (w 0x24842eb85e90c5e 0x2fc428881cd0582 0x1dec3eb87f11a22 0xe1c19780230ff2) (w 0x106c5b787f2824b 0x7342c485e90936 0x10ac283845b1242 0xb2668985108533)) (q (w 0x126c25187790531 0x4941648507039a 0x23dc4d489171056 0x8ec2e085c30b8a) (w 0x36c41c3832f1596 0x732092c1b706d6 0x1ab424d823b09ce 0x49435486b10d56))) (q (q (w 0x496066802301be 0x2aa40dbc0cb0749 0x37464581250612 0x33420a854b0ae2) (w 0x940eb8023001e 0xa661ce80d2824b 0xb2611d8d051365 0x10dc3f286c91a42)) (q (w 0xf2c1e882730862 0x33409283ab079a 0x496066854503ae 0x1e54066854b1861) (w 0xe92092c1250627 0x1d8c05089311372 0x3343ec87f904a6 0x34540e6433d8046))))) (q (q (q (q (w 0x8c0db8352839b 0x9cc218861e836f 0x8ec0e6849902c6 0x10540db830303ae) (w 0x3c0118571067a 0x9409280cd0a96 0x24c405086ba82c7 0x1b24368827304a6)) (q (w 0x374007857102c6 0x10540db83030046 0x58e0128125019a 0x204050864f0ed1) (w 0x200436a82731262 0x15c40eb81630fca 0xc0c01180dd001e 0x4940668415036e))) (q (q (w 0x10540db8309004a 0x1b220b1c025019a 0x73613987e50592 0xc244c48b630ce9) (w 0xf341e583d1039a 0x49406681630756 0x8c4189802503ae 0xf740c7803c824b)) (q (w 0x11843b787050f72 0x14ac288836b0772 0x245c11d82d5020e 0x2b2c2e2882b0b86) (w 0x12e40078a8703da 0x41e2108718807b 0x1dac380800d07b9 0x2a1427784ed0a46)))) (q (q (q (w 0x13aa0b1c52305ca 0x58c288845b0676 0x92424c81f1007a 0x170c2e289171056) (w 0x594544823b1596 0x152c06e80df0a46 0x7b401180cd082a 0x12e4542800f150e)) (q (w 0xf609280250462 0x26ca0b1c23b15ed 0x58c29141cd85aa 0x2a1c0f680b70a96) (w 0x5941d58a85001e 0x12e4066803d17da 0x2de0928a7f0462 0x9cc15582c71471))) (q (q (w 0x13ac1828487026a 0x148c20b84210cea 0x3c543854b03aa 0x9411884b9150a) (w 0x3340928a7f007a 0x28a40694025816e 0x73205bc0651646 0x2fb40b2823b004a)) (q (w 0x8c425c803d0756 0x2a1c53f8a8503da 0x9600780cd024a 0xa7201ec30714e1) (w 0x8c06680df00ea 0x9ca03ac401152e 0x8c3cf8a6701b2 0x36601280cd11c2)))))))) (q (q (q (q (q (q (q (w 0x3343cf8a67007a 0x41a01ec02511c2 0x23e447d857d09ca 0x1a6c11d805306ca) (w 0x33406e80df0d7e 0x41e0f684010046 0x49602084010f2d 0x36420a832114e1)) (q (w 0x15142a5804100ea 0x3343cf88e114ce 0x1d4a06cc0250982 0x1e4c3cb83311706) (w 0x1042b8840103da 0x130401e80d90a8a 0x943cf88e114ce 0x96011800f019a))) (q (q (w 0x22943658a330fcd 0x11c08583570fd2 0xf619781cf1152 0x21bc21184d507d9) (w 0x86206cc023019a 0x2b2a09ac3a1008e 0x3c06680df165e 0x28cc3dc41638046)) (q (w 0x13cc2738d110fe6 0x126c22d89c0839b 0x8ec64d86cd0d96 0x313210cc1cd1366) (w 0x31343964253801e 0x23dc26e818b007a 0xee44d985c109ca 0x1ff464d87b702c6)))) (q (q (q (w 0x3742a585450d9e 0x8c2b880df13c6 0x104c43b8423001e 0x28cc365403d819a) (w 0xaaa0b1c7b30fde 0xa7600780cd189a 0x15c4085813504ad 0x1f9a09ac00f0046)) (q (w 0x151401e813502c6 0x15c406f89e301ba 0x33443b800f0046 0x1b4c54087fa807b) (w 0xf43dd88030fea 0x3742a58545053a 0xf601280cd0046 0x1edc10cc3b90431))) (q (q (w 0x20ba14ec6cf0ffa 0x38dc2e041cd839a 0x1ccc20c8257182e 0x116c09a81cd1002) (w 0x152c14e802302c6 0x1ed20b1c0cd0a8a 0x58c36687f70432 0x58e066854b0a8a)) (q (w 0x1fd43698a330ff5 0x58e0b187bb1006 0x37c4f18877007a 0x152c2a2802501ba) (w 0x33400780230ae2 0x8c4848414807b 0xa9406c41cd819a 0x151401281cd14c2))))) (q (q (q (q (w 0x8a06cc03d019a 0x278c0b140b7816e 0x151420a8bed016e 0xf400780230ae2) (w 0x3342a580250a3e 0x344205bc0d9084e 0x1514289851519da 0x147c42d80cd0a96)) (q (w 0x15c44f184270a96 0x58e066800f0046 0x58c3f689a30e61 0xd6c1bc825313c6) (w 0x364213851f016e 0x8c2b8854b004a 0x262205bc0cd001e 0x91206cc1cd0692))) (q (q (w 0x257406c8311173e 0x1f9462a87d910ee 0x152c01e80b70fc2 0xf601280cd0a8a) (w 0x9401e8df10045 0x8c53384b2807b 0x94066803d016f 0xc6c20c8b7081b3)) (q (w 0x9143ee8d050cca 0x29b45f2864d069a 0x1f643118c0f1a42 0x10cc3f08c550fca) (w 0x3e421b80fd04de 0x174400780ff0862 0x10241658387080e 0x8c05f832f019a)))) (q (q (q (w 0xf42a2854b01b2 0x33201ec025019a 0x1040058025016e 0x24ec5e140b7807a) (w 0x2c0128023001e 0x3e4218803d0082 0xa3205bc0b70866 0x10400580b7055e)) (q (w 0x11d2012c025007a 0xba40f881a3163a 0x24400c80271642 0xeac2088c970076) (w 0x151425c800f150e 0x9ac3408a890a96 0xa141ab804704ce 0x3341ba8bb30046))) (q (q (w 0x10840f8403d91c2 0x245c08182491716 0x2b2c11d85c3128a 0xf420a80dd02ca) (w 0xa143408357008e 0x9ac13380231766 0x2a140eb800f150e 0x12e401288e106ea)) (q (w 0x3342a585230a8a 0x9c09a82e8807b 0x8c2088c970076 0x152c291854511c2) (w 0x34345403b819a 0x1dac38085110492 0x171417289171056 0x2a24565823b0b86)))))) (q (q (q (q (q (w 0x33406e80df02ca 0x1052006c45b0046 0xf4275800d0076 0x15142a584b90a46) (w 0x23841ba8a8503ae 0x102006c0cd004a 0x3400580251816 0x1cc46b388fc8017)) (q (w 0x14aa006c00f0e9a 0xee3fe8c9b1a22 0xec64f82e51b91 0x171c4c985c3122e) (w 0xe84392403d84ae 0x15a40c5864b044a 0x2e2c0bf8a9f001a 0x170c08188f7122e))) (q (q (w 0x7c12b88fd0b82 0x11c06580cf074e 0x152c06f8b2f01ba 0x104400780230ae2) (w 0x8c2818427019a 0xdd420881b70612 0x8c20883c5019a 0x334012800b0462)) (q (w 0x2de04f8022801b 0x894154803d0e49 0x170c0c58c47122e 0xea412b89f5069e) (w 0x109c0138019002e 0x17b405b81871902 0x152c0238065165e 0xf441d5800f0ae2)))) (q (q (q (w 0xd4a01ec023019a 0xea05bc0230532 0x171c48b89930986 0x264c10e403b8b86) (w 0x116412b85c70076 0x12f407a811b08aa 0xd3c21284930932 0x293c1d48b1f002e)) (q (w 0x27c1598929030e 0x2dc032803d165e 0x10542a583ab07a2 0x3341ba8231001a) (w 0x941338023001e 0x1d4020400d8016 0x41c54b403b9a82 0x3c6a080410ae2))) (q (q (w 0x1afa01ec0230982 0xea03ac6c10802 0x3409284c1007a 0xee118800d040e) (w 0x15c454b81ed145d 0xf4403a82930a96 0x130400780cd0756 0x8c0068a93024a)) (q (w 0x15f201ec03b0016 0x1a6c02988fd1586 0xe0c14781ed0802 0x2ebc0208571152e) (w 0xf405bc54b082a 0x94011800f019a 0xf601d800d0982 0x23f43c681030f39))))) (q (q (q (q (w 0xcdc19c841f1602 0x2f542eb85150c36 0x245c415852d0946 0x171427684ef1026) (w 0x2b2c4d985c10b86 0x1e240f684790992 0x2a5c20087010ed6 0xa4c2a580410ae2)) (q (w 0x3341d583d100ea 0x13040128023001e 0xf400681250076 0x3c06680b70016) (w 0x3426080250046 0x10043c9403b8076 0x75c4d9403d8f4e 0xeac1e880750476))) (q (q (w 0x1304273800b019a 0xc341d24075801a 0x7b419887530142 0x1d402085710802) (w 0x8c007803b007a 0x1304005802504d2 0x3342a2800d024a 0x3454e8022801b)) (q (w 0x342598022801f 0x2012005c00f0016 0x35143b4400d921a 0x3e35d87610ec6) (w 0x2e06685490015 0x47a011c23b0d19 0x6f402240258296 0x1ef201dc07700fa)))) (q (q (q (w 0xf63fb8797194a 0x1ed2022ce010f79 0xf41ca80759bd2 0xf6005891712a2) (w 0x211a03bc00b1a3d 0x177c37740b78016 0xe52065c6e50dc2 0x1f2a066c00b011a)) (q (w 0x1f9a067c73f1aee 0x36600587471216 0xf6023884f0079 0x1d62083cdcd0f99) (w 0x185c1f7411b85c2 0x49619d8421058e 0xf9a09ac00b1745 0x37aa0b1c26704d2))) (q (q (w 0x61e06d816580ca 0xfac06d816507d5 0x68e17685de82cb 0x6de09a854b18d9) (w 0x2b041fc89171751 0x35920dec00b1606 0xb1c07541cd8016 0x323a075c33b0842)) (q (w 0x26245bd41d78a96 0x81e005867e83e3 0x22b210ccbf90f95 0x2d1c590421d83da) (w 0x742118c00b16c6 0x28020e8c1ef0212 0x8c43fb41ef8a92 0x1f9458185df12a2))))))) (q (q (q (q (q (q (w 0xb843e642318016 0x6dc09a8db0848b 0x9260de86e4836f 0x2d5a129c29b1599) (w 0xa363fb84230346 0x1cf2149c545036d 0x2bfc35442999aee 0x177c30887c50fea)) (q (w 0x2f0a14ec00b1082 0xaa621880f90866 0x1b12164c543036d 0x2c58542d59c3e) (w 0xa4c58586c485d3 0x36c6f542938016 0x246c0fd80690d42 0x1f2c29f85cb04ae))) (q (q (w 0xc4600581b707ca 0x2544023884f0199 0x1b9c0468b030192 0xeac14983e50622) (w 0xfa2066c00b036e 0xcec21082c709f6 0x1e142a18a8c8527 0x6dc61080cd036e)) (q (w 0x1b1442186b6819b 0x150406643118016 0x10844ce40cd836e 0xc861ba88da8627) (w 0x1e2c4c481a30fa9 0x1f1416a87868347 0x68c581832112a2 0x6dc066800b0756)))) (q (q (q (w 0x3341ad83ab1942 0x219457885b285ab 0x1f0c043822d05da 0x1f2c36287c70622) (w 0xb541498ca10016 0x103c164835b0756 0x1b0a043c0cd036e 0x103c04387ad171e)) (q (w 0x2c066835b0756 0xf941648c38810f 0x282a043c1b7010e 0x1032043c0870592) (w 0x150404340cd8016 0x67c59a4087836e 0x2b4c37a41b795d2 0x23243ca86d30fea))) (q (q (w 0x95c1f085c11aee 0xa4e00583ab165e 0xfaa164cd5d1605 0x105c12942d58a96) (w 0x19cc176863316ae 0x1d8c11d800f040e 0x1d4c3b087690d76 0x2c59789cc801f)) (q (w 0x19040408bbc8623 0xc8600582550b86 0x1fdc37b883b09f1 0xc8619087970daa) (w 0x21435f85df0d99 0x32c5818951072a 0x89c63e43318016 0x1e5a19bc94b0622))))) (q (q (q (q (w 0xb2437b43399672 0xb26005823b0fee 0x2b82149c2930621 0x24d408c8c11036a) (w 0x6d419082aa836b 0xa4c0cf8935044e 0x3c1f78c97066e 0x10441d5808705aa)) (q (w 0x364456241b587d6 0xa4c0cf8e2715d2 0xfbc0da8423066e 0xeac04382d5001e) (w 0x173a0dac3eb0822 0xfaa149c0df00ca 0x2c346e542ab8822 0xf406443118016))) (q (q (w 0x1b3201ec00b1606 0x328c04286d515de 0xf60058077007a 0xce41648d770da5) (w 0xfac1d5803d07c2 0x113451d40778016 0x19c0f1808586ae 0xa4c1bc8077033e)) (q (w 0xbb4198407787d6 0xfbc64b80770cea 0x3c0da829306f2 0xeac1f582d5010e) (w 0x94c4da8d44801f 0x1d843b486bb0ec6 0xcdc64c40778ea6 0x166459586b8836b)))) (q (q (q (w 0xa4c01e83390592 0x35e4155800b036a 0x105c023818b00ee 0x185c1b78a5b09be) (w 0x9c41368323065a 0x21c1d582d5001e 0x25ac35d400f87d6 0xf604387690016)) (q (w 0x124a03bc32315d9 0x6d616382c302a2 0x16740b6429387de 0x1dc149803c8557) (w 0x325c1f5800f024a 0x1e142a58a8c801f 0x1d22007c3eb001e 0x3a01ec6ab03d6))) (q (q (w 0x2c42007c3eb0a92 0x152c05980871542 0x36d46504077801e 0xaac0fe41258f0e) (w 0x2c4411181370016 0x152c05480b3010e 0x315a03bc077001e 0x21c054c7530a96)) (q (w 0x1e546bb87388167 0x33c17182938016 0xaae2a580cf8016 0x2eec03382d11a01) (w 0xb260cf811903c6 0x2ce2a380b30556 0x2caa168c3670721 0x278c00b82250316)))))) (q (q (q (q (q (w 0x61402380650ae2 0x2c04980d501a6 0x2ef4040814481a7 0x1f1437380cf033e) (w 0x21454741458f0e 0xd6c3058dc500ce 0x2c0cf8ac11092 0x34c0fe8145019e)) (q (w 0x2a42a585470016 0x1dc00780870756 0xbb41aa40778166 0xa6c2ef82d3010b) (w 0xd9c17f40a98016 0x1f4c25b87f48167 0xd6c46180470152 0x2b0458b8df71956))) (q (q (w 0xbb42f240a98016 0x33e005835306ae 0x34e00582990f75 0x2ed411381850491) (w 0x151c3ab87bb01a6 0x1dc3de854b0f5a 0x1d8203bc0870756 0xeac0a2c7530bbe)) (q (w 0xa662ef87c48493 0x92415580971695 0x21c5ab82ed001e 0x92603b84230c2e) (w 0x24c4d6829d0249 0xa64054828c824b 0x2d5c17680cb0526 0x2d5c17681250846)))) (q (q (q (w 0x5142a58423036e 0xeac5ab82ed0492 0x185c25f800f010e 0x36203bc0770846) (w 0x151c03b40a98bbe 0x242c39e407783ae 0x149c4588c6a81b3 0x264c31c867304a6)) (q (w 0xe4c11c85fd1192 0x2c24d829b040e 0xf8c68181f0824b 0xbb408d814587be) (w 0x1da43b18767024a 0xeac3ae87530ec2 0x254410d41d78872 0xc441138b030442))) (q (q (w 0x20a45d642078016 0x254448b85c1072a 0x1fd43f88b031092 0x177c3bc870d0fa6) (w 0xeac26c82070462 0x2c17683e307be 0x2e2c2b087828437 0x81c5f688d90316)) (q (w 0xeac3c587950e72 0x299455042078016 0x4565f68b8b022a 0x1f543ec81250fc1) (w 0x81c1188115024b 0x103c0f882ed0436 0xf7c21c83ab0592 0x86c0a2411587c6))))) (q (q (q (q (w 0x26745f641458862 0x8c40928145022a 0xf8c21c83ab0526 0xf7c0a28b5705da) (w 0x2ba42df8bb4822b 0x75c2a68145022a 0x456043800f00ee 0x46e3a9811b0ec5)) (q (w 0x324c03b81ef0229 0x380c2fe411580ee 0x1d7c14d849b0726 0x1d843b487630ece) (w 0x49600583ab0ea6 0x185c5ab82ed1542 0x3c03b81150846 0x1a2c3f84145810e))) (q (q (w 0x14b4295870d0fea 0x40448b85df0242 0x2c0c188828d1956 0x89c11e82410346) (w 0x185c5ab82ed0756 0x1e320d1c00b0846 0x1e546cc8791193e 0x212432480a90f2e)) (q (w 0xeac0a281b703fa 0x2d5c17681250346 0x1dc08a84230c2e 0x2a6005800f010e) (w 0xeac1138b0d00e9 0x6dc06c40758016 0x185c03a8aa10e42 0x2c3d987bd0846)))) (q (q (q (w 0x3c04380a90eae 0x1d62a4811500ee 0x67c5da80ab0879 0x1dc03a8a008153) (w 0xeac0b28d5680eb 0x2aba03bc0870ece 0x24842ec8589118a 0xfe456082df06ce)) (q (w 0x236452880770dba 0x13241d5873503da 0x1d6c3a986fd08f2 0x1d643b487670ea2) (w 0x21c03a80eb0ebe 0x2c03c40778016 0x3ac3ac807700f3 0x21c3b380750a96))) (q (q (w 0x19d203bc08718ce 0x24a206cc3230652 0x2c6bb41158126 0x136403f8c98824b) (w 0x18dc1128d3d0152 0x2a8405580b50482 0xa2c5308411022a 0x53400783e30a96)) (q (w 0xb0c4a1407f80ea 0x4943a440a9858e 0x1ce205ac7fb0157 0xf9a08ac2e1024a) (w 0x58c07580a901b2 0x1fe03b807500fe 0x1084154831303a9 0x2c6bb811c8153))))))))) (q (q (q (q (q (q (q (q (w 0x2c58b88e51afe 0x1d42a580a9028b 0x1fe005807f03fa 0x389a054c1ed1515) (w 0x3c03f8d95012e 0xf9a007c07700ea 0x58c03b80d9036a 0x3e03a800f01d6)) (q (w 0x3a03bc2450f2d 0x151c6c5407f8a92 0x3c04387530eb2 0x42c3a4400f80fe) (w 0x13c43d41658fd2 0x124c0a8800e8347 0x3641f382c70586 0x1d403f80eb02c6))) (q (q (w 0x315c03ac545001f 0x25ea03fc0870ea6 0x36602780878016 0x862075c543001d) (w 0x1d40b1ca1d024a 0x265c39f40eb81d6 0x3c0758739036b 0x2c199407580ea)) (q (w 0x3c2a0807481d7 0x67c29c893480eb 0x3e03a800f00fe 0x271203ac00b1071) (w 0x31140f181e50316 0x2c061407f8232 0x31e00580c68187 0x3120dbc00b0681)))) (q (q (q (w 0x2c1c940c58016 0x75e005834483ab 0xd0a0f8c00b068d 0x2c1cc42078016) (w 0x86e00582d28433 0x263a118c00b1175 0x2c4b5423d8016 0x9260058938848b)) (q (w 0x2b6a129c00b157d 0x2c424428b8016 0xa660058ad6851b 0x236214ec00b0a7d) (w 0x2c58142a98016 0xb0e00588408557 0x178a163c00b162d 0x2c18042c98016))) (q (q (w 0x32600580c885a7 0x7f216ac00b1181 0x2c13f41fd8016 0xbfe00589ea84ff) (w 0x218a180c00b1609 0x2c5e643118016 0x92e005824a8627 0x2c3a190c00b10c9)) (q (w 0x2c69d43238016 0xcc600584e88653 0x30aa199c00b1039 0x2c19a43378016) (w 0xce6005890a866b 0x15ba19dc00b0911 0x2c6c3433d8016 0xd0e0058dce8683))))) (q (q (q (q (w 0x23a1a2c00b1b05 0x2c5c9408f8016 0xd260058e06868f 0x18321a5c00b15a9) (w 0x2c026434d8016 0xd560058af4809b 0x862005c00b01e1 0x17fc16140f18102)) (q (w 0x356c1c586da86b3 0xdbe461821a86d7 0x17621bac14d13f5 0x1514400436986d2) (w 0xe2e40a80c486f7 0x3121c7c08316be 0x29ec06343918106 0xc5c01b89c88727))) (q (q (w 0x1409189ca806f 0x3140b7816d005e 0x6ac2bf859f018e 0xe562a387fe800b) (w 0xe6609e89d9100d 0xe76261812708c9 0x172c12b800504a9 0x172c2cf8cde800b)) (q (w 0xf0e13a81d68743 0xa342e586731759 0xaaa1e2c22f053a 0x150c51843cd922e) (w 0x2fea1f0c54507bf 0x7521f1c5790ac2 0x316c08043e98762 0x115a1f5c14b1446)))) (q (q (q (w 0x139c53543ed8232 0xfc64c2817a87df 0x8621fbc2f501d5 0x24040f843fd85ea) (w 0x100620c87f487ff 0x82201cabd0431 0xabc43c88170056 0x31c4ab821a880b)) (q (w 0x234201889c880f 0x1d7c19c87348807 0x1964154440d9ae6 0xd9402882068827) (w 0x10fe2fa81f0883f 0x312222c0050539 0xaaa226c2c30aca 0x2a0c14e445398a2))) (q (q (w 0x30e40f80c288ab 0xb1a232c3b10199 0xdac04344738c72 0x11f60d3855688eb) (w 0xb6a243c18b0f05 0x35ac112417382e6 0x12565f5874c8913 0xc8a255c22f1329)) (q (w 0x2cbc23a44ad89ce 0xbbe17781b68967 0x15042a2804d0f8d 0x6ec0ef44b78232) (w 0x44c3ec8d0f1b66 0x1b3c12287fc8973 0x90625b84b90482 0x2fd43d244b99846)))))) (q (q (q (q (q (w 0xc441fb80eb04ea 0xdd436787f10772 0x40c05180970f6e 0x12e404087fd0fd2) (w 0x34ac08c84250ff2 0x5060a084b70482 0x1f640a08d0f1265 0x50625c82410226)) (q (w 0x5846d9424183c2 0x5040dd81791546 0x308a120c2410296 0x52c120817f002a) (w 0x4bc66541418282 0xdd60c48cca8483 0x20437882270185 0x504023848d044a))) (q (q (w 0x9c11886f0891b 0x89c24681d902fe 0x2492246c141008e 0x123410f822303b2) (w 0x8c20a0c14b0282 0x11cc242448d844e 0x75c6a686e4896f 0x7b43b343fb87f6)) (q (w 0x1d2c5c686f28973 0x1edc04687628977 0x1cfc09287ca8983 0x13566fe82c6898b) (w 0xb22274c1250e7d 0x11fc3bc42c98326 0xa72275c25d04c2 0x234c06244ed9afa)))) (q (q (q (w 0x16c0f381e90456 0x2dc1a583330afe 0x53c24b44ef853a 0xe2c12a44f98562) (w 0x141e01684ba8a07 0x5340bd81290b09 0x7b44d388a88253 0x148e0a889f88a3f)) (q (w 0x5e21ffc05f07fd 0x6660cc831d15be 0x81a18ec9830f85 0xaa447f8ca119a6) (w 0x1ef46e386768a5b 0x14e62b687b48a6b 0x164229dcdb70f8d 0x89c199449d893a))) (q (q (w 0x15242a38a008a7f 0x28c04b89988aaf 0x21e440b82228ab7 0xaaa2abc53f0aae) (w 0x1bcc37689811a66 0x15a60a684908ac7 0x40219ac3b10669 0x2a422b6c12b137a)) (q (w 0x28840c4456f902e 0x6c60d881008313 0x270a2b9c8ff0551 0x2d322bec0c9112a) (w 0x21e42b7444b8896 0x162643082c68adf 0x1b822c8c1e50695 0x894040809d0186))))) (q (q (q (q (w 0x7f2061c047033e 0x80e09b814b0406 0x77c08182270186 0x67c49a819f0b22) (w 0x90432b81fc8b3b 0x30c09b815d190e 0x2eec49a82270376 0x30e0cf859d151e)) (q (w 0x5742b68d0d1259 0x6ec095819f1522 0x30e2b780c28257 0x77c0f1812b17b5) (w 0x3ec552412b833e 0x6ee2a087fe82bb 0x3072120c3610199 0x57a181c2690606))) (q (q (w 0x374c211415f886a 0x12c22b6cc3b0612 0x9c4181456f8292 0xde12f80368607) (w 0xfea1f5c09d07d5 0x55c1cc43fb865e 0x16760a6817a8733 0xfaa03cc50500f1)) (q (w 0x7b404343eb804e 0x16ce04a89aa8b5f 0x8fe121823f1a19 0x8f221ec0a30879) (w 0x7b436d45b79ace 0x17262a2873e8b77 0x13022e7c5450f81 0xa4422545d185ca)))) (q (q (q (w 0x1a7c027873c8523 0x1a5c0fd87668897 0x175e02780c68ba7 0x1b843c2808d0ea5) (w 0xb561d982d48bc3 0x1cd21d9c5bb0de9 0x7b43fd44b98972 0x175c34d45bb8e92)) (q (w 0x8743dd45d78e72 0x179609286ae8bc7 0x44c49e812f1775 0x1e546da8cee8227) (w 0x17b63c687910d36 0x1da22f7c3b10f2d 0x17ce4b486bb0476 0x2b7a2f7c5ef0f09))) (q (q (w 0x119c1d441838306 0x4641c64467874e 0x7f409b81cc871b 0x7361518c89092e) (w 0x57e247815f092d 0x2dfa151cd171001 0xacc63144978566 0x18066c280cc8bf3)) (q (w 0x182634781fb0de9 0x2892306c2c1078d 0x152c378460f919a 0x125665f84948c3f) (w 0x188e3a38a090fe9 0x236a1b7c36f058d 0x1cf21f2c3e50d92 0x2b3c22946259aea))))))) (q (q (q (q (q (q (w 0x11fa319c2f507ee 0x110a15cc2b9057e 0xd4a091c1270246 0x1d7a1b9c30506e6) (w 0x1d1a31bc7610832 0xb408f463d98fe 0x192e09e887e8c83 0x2e52326c8791625)) (q (w 0x2ca414e464f8992 0x199e1c184148caf 0xcae1958cad04e5 0xbd4337c08d0431) (w 0x19d620984d28ce3 0x1437946798316 0xc74614467b8efa 0x196a33fc7c70f8a))) (q (q (w 0xd840db465b904a 0x200470287f28d03 0x1bba345c7eb0ffe 0x129e37686e5094e) (w 0x7840f181331a1d 0x4d43e646938866 0x215235bc7590d3b 0x173236cc8ad102a)) (q (w 0xac01245cd9982 0x2bc5cb8d24804b 0x2e141878097015a 0x1f403d8353064e) (w 0x1ee67f819f00ce 0x1b3c2a482eb0d89 0xe9c62f407d8a8e 0x30341f540ad8756)))) (q (q (q (w 0x3472057c14b013a 0xc9e4a68b870a6e 0x311229bc1250da5 0x1114359470380ce) (w 0x1b1c015802903fa 0xb9435f86bd0d6a 0x1c6617286bf05b2 0x327c2a2849b0da9)) (q (w 0x42c35c80790d8a 0x25d4081817f03fa 0x192443082db04ea 0x1b4c365828d058e) (w 0x2c4c35946cb80fa 0x75c177804700ba 0x1ad436382e706c2 0x1b0c00e807d0da6))) (q (q (w 0xb6c13a82a911fe 0x1b2c15788770d82 0x7c00c82b10d9a 0x6617286bf0e32) (w 0x4d41998af30d75 0x6436285450daa 0x6638c801f003a 0x1b2e1138bb50be5)) (q (w 0x1aec366821703f9 0x540518b8712ca 0x1e4040801d0036 0x1f4369854b0d8a) (w 0x6436785430d96 0x2a4409a86ba8037 0x6c1d38217803e 0x1b1436a83ab18be))))) (q (q (q (q (w 0x6436785430a96 0x150c10b86d48d9b 0x85e00d80190d9e 0x293c36083611941) (w 0x152c362801b042e 0x1f436980190d9e 0x142c1f9401b8d9a 0x1b1436a84551942)) (q (w 0x1b2c03e86d30a96 0x1b3400c86cf0a86 0x1a3200dc01b0d86 0x1acc03480630b9a) (w 0x93467280470462 0x6c279854b044e 0x1b4c00c86cf0a86 0x156c293421780fa))) (q (q (w 0x26a411184990ce6 0x109c26781510926 0x62c6878afd082e 0x1b4436a8217126a) (w 0x1e42a1801b09e6 0x1f4369854b0d8a 0x85e36480190d9e 0xd6c1768047052d)) (q (w 0x328422980c907ee 0x28c2ad8e3b0d86 0x24d4111818b0102 0x1b142a184f30da2) (w 0x51c03e86d30a96 0x64367801b042e 0x2fc42ad80ac828f 0xa343398147044e)))) (q (q (q (w 0x152c36285430daa 0x1f436980190d9e 0x1aca0a3c01b0da2 0x2b404f80810a06) (w 0x17cc2a586c518be 0x643678543028e 0x1b5403e86d30652 0x51c2f9801b0da2)) (q (w 0x6e00c86cf0a86 0xccc11382230be5 0x150c00d801d003e 0x1ae200cc0190d9e) (w 0x6603e80190a6e 0x33aa00dc4c708a1 0x24aa00ec4510266 0x22d203ec8250bee))) (q (q (w 0x2b60fa81f90a1a 0x2762099ccf50921 0x16fc11141478716 0xc241d28c2f1a42) (w 0x311c1a78c2e842f 0xfac0a58c06852f 0x5cc342438b9846 0x4645224173850e)) (q (w 0xfde048892887d7 0x18fa263c0df19e1 0x21343e544f38336 0x22b2281c73f0d42) (w 0x132c278450b83ce 0x18e40c6848105fe 0xc7c14e8567058e 0x12ac15e822f0342)))))) (q (q (q (q (q (w 0x7a415e8aeb0936 0xc7c14e85cb115a 0x126c255822f0342 0x1fd43ef877f0e26) (w 0xa742e5850b0ece 0x9c0bd418d8ece 0x1d9c107833282f7 0x181c11d8b148997)) (q (w 0x25c05186d10546 0xa8e0a682231002 0x32821a3c361068d 0x13c616f83691b4a) (w 0xe520fbc1f70695 0x1fe4356834b03f6 0x152c3e4439585d6 0x14362a487fe8a17))) (q (q (w 0xe543e486ad03f6 0x24c67843958696 0x1d9436880e10cf6 0x151440089d90476) (w 0x1ffc0f6874b0666 0xe5439787db0e22 0xd2c14685c1053a 0xcc10c45378a92)) (q (w 0xb0c2ff808b0192 0x1df438884448ab7 0x30222dfc72f0fb6 0x24c06d80d50052) (w 0x8bc11d87650da2 0x1bcc1ca85370f92 0xf7a049c3330b7e 0x24e04988010a6e)))) (q (q (q (w 0xfda1cac2bf0951 0x14de04983df81b6 0x27404987dd0715 0x173602380b68b7f) (w 0xe42303c5bf0de6 0x77a1c8ce1311a2 0x13bc379463f840a 0x6ce0d989108cf7)) (q (w 0x2abc346c1ed08a9 0x1b0e62280788d83 0x126c3f982a30cd1 0x1df43fc82e717fa) (w 0x89c33980930fb6 0x20044ec87650666 0x151c205828d0b82 0x1b0c3a546cd8a0a))) (q (q (w 0x24c36687ff024a 0x1d94303834b03ca 0xa342e0880113b2 0x88c24187f28d9b) (w 0x349404d82951826 0x32843dc83ab0a4a 0x1b443b286cd11be 0x24c400823b13b2)) (q (w 0xb1c31c828d0b82 0x24a241c333044e 0x149619982271542 0x1df438881f911ad) (w 0xd2c19981ab0fb6 0x1b441de82370376 0xaf424183330a4a 0x150424143bd9942))))) (q (q (q (q (w 0x1ab429b867a8a4b 0x81a33dc74b0496 0xd543d383c9062e 0x1e4622804700ce) (w 0x3cc29b85eb0de6 0x7ec0fc874b0d5a 0x8ac29287ff024a 0xef43b2896d045a)) (q (w 0x1f6c3888ca1057a 0x6ac15488ff0126 0x14741a581e50666 0x19c3d343178906) (w 0x102c2048d5506c2 0xc5e18b84830376 0x31142a080790ffd 0x794049831706ab))) (q (q (w 0x25b433d84830696 0x1f6c3be87110eca 0x4940dd43178666 0x181c1aa84830e96) (w 0xd2c0f28483062e 0x141c04941bb8126 0x1d2c38186ac862f 0x79404981ed03f6)) (q (w 0xef60dd850a86ab 0x1d941e4c1351001 0x1ffc1aa82568817 0x1e9c0dd87c90a92) (w 0x102a1aac28d0b82 0xc5c684440b87c2 0x16740948188862f 0x28242e08575062e)))) (q (q (q (w 0x1f243a585490ffe 0x24c3fc83550376 0x35bc62241898816 0x53430381890232) (w 0x24c20583e10cd2 0x102c1f086690546 0x6ec3e4854b0126 0xa8e0f6850c8313)) (q (w 0x1d2c14685c1115a 0x24c6d181bb0f92 0x115410689dc862f 0xc5c1bd440b8192) (w 0xd5218bc1bb0f92 0xa742bf80bf0976 0x22e4696869286f7 0xa742bf84bb0232))) (q (q (w 0x2fc18b87650c0e 0x62421383550126 0x31846b886ac862f 0x24a241c1bb0f92) (w 0x287c35644bb93de 0x35460a80df0da2 0x1d9424180470976 0x6ec3e481750b7e)) (q (w 0x40c18b86f306aa 0xa8c3e440d58126 0x3540bd41758376 0x35618b86f30126) (w 0x3540be802d1489 0x109c1aa832f0126 0x35618b86f30312 0x1d2c08c889907d5)))))))) (q (q (q (q (q (q (w 0x24c18b86f301aa 0x6242138355065e 0xfac43c88be81ab 0xcbc04981750e96) (w 0xd2c0c4842706aa 0x181c622874a82f7 0xd2c4b681e502ea 0x24c0bd80dd0666)) (q (w 0x20020bac1bb0f92 0x33ac2a0828d09ae 0x6ec3e4854b0ff2 0x46406a81310fe6) (w 0x62421388b908b2 0x5d4379837b0126 0x5d61f083c881ab 0x5d43b286690d15))) (q (q (w 0x6ec3e480930a92 0xa3432483e1084a 0x24e06a83bd0ff2 0x60a06ac50908a9) (w 0x5d669c8da30336 0xbb41d382950421 0xa720bdc8cb07b6 0x139c0d041838a66)) (q (w 0x6ee19c86a68313 0x352a151c0291905 0xa8c6378695024a 0x351a151c54b0d56) (w 0xa8c18bc697026a 0x264c06a84c28547 0x9541e685c70a52 0xd5617280c281ab)))) (q (q (q (w 0x7f422d8d370d4d 0x109c14e80050532 0x1a5435186990d22 0x1aa424d86af024a) (w 0x1a545cd83550d56 0x1abc1998227024a 0x152419980230d56 0x1a3c18b85450d62)) (q (w 0x24a011c54b0546 0xebc49042a394be 0x30ec0494317875a 0x1f1c22d850286ab) (w 0xdee3e585010f86 0xef635580530e91 0x5921e4ca3f0e7d 0x13c01143cd85d6))) (q (q (w 0x6e621b81b887c3 0xe921f5cb8d0081 0x138c0494483879e 0x97c1ff86de8977) (w 0xf846a944d784b6 0x33e40b082ba87c3 0x21e45998c0d0446 0x140e29f822289c7)) (q (w 0x17c05b4507829a 0x14362cb80cc8a17 0xc4a292c3b30695 0x14de17a853389ce) (w 0x1676046822f0429 0xc8e1db84a30645 0x13fe5b184ff1bf1 0xe8e1578bbf0745))))) (q (q (q (q (w 0x24a2dfc94d0125 0x13240d243098612 0x66e0cd8092834b 0x24a27ec4fd0125) (w 0x136c04944dd89ba 0x137e26f809289b7 0x24a270c4e10125 0x132421344218842)) (q (w 0x136626c8092884f 0x24a187c4c9061d 0xc1c0494305860a 0xc36264830c860f) (w 0x24a0cfc19f0125 0x293c04944f789ee 0x109626484248b8f 0x24a2f5cab10125))) (q (q (w 0x2a3c049460796ae 0x1a2e5b180928cf7 0x24a27dc4fb0125 0x20d4049469396ba) (w 0x185e30b80928d4f 0x24a192c3250125 0x201404946ad96ca 0x1b365ef80928d5f)) (q (w 0x2e72368cbe10125 0x1c9c04946f38992 0x1c4642f80928e07 0x30d238ccc3d0125) (w 0x13245e2471d8992 0x1c8659080928e3f 0x30fa0cec19d0125 0x6fc04947238992)))) (q (q (q (w 0x1c965628092837f 0x24a393ccd50125 0x132468847299a42 0x1cbe2648d068e5b) (w 0x24a398cae90125 0x2eec04947339a56 0x1d2e61780928e77 0x24a3b2cd430125)) (q (w 0x1124049477d9552 0x1e0e6b480928893 0x24a28cc5190125 0x2d04049478d947a) (w 0x1e665c380928f27 0x24a3ceca3b0125 0x36f4049456b8ad6 0x1e866fc80928f3f))) (q (q (w 0x24a0eec4c903b9 0x13240b3417782ee 0x6160c2809282cf 0x24a007c00f0125) (w 0x2ed404947a398c6 0x3600680928f4f 0x24a054c0a90125 0x298c04947a99522)) (q (w 0x30e06180928f57 0x24a095c12b0125 0x13242b1456d8ada 0x1ee649780928ac7) (w 0x119a0aec4c902b9 0x17e404944678992 0x125e24b80928993 0x24a2fcca530125)))))) (q (q (q (q (q (w 0xc9c04941138226 0x1b2e3658092864f 0x24a279c4f30125 0xa5c049432b8656) (w 0x1f265ff8092852f 0x24a1b9c3730125 0x5d40494217842e 0x24e27f809282eb)) (q (w 0x33f227fc8870ec5 0x2e841c547db8832 0x27462187230612 0x3434193865c8fbb) (w 0x9c094811f18b6 0x1c8e0a58c0d0e46 0x10c413781730569 0x1f74057898b023e))) (q (q (w 0x2c40108c430e46 0x9c04e89290446 0x89401383f10296 0x8604e814b0446) (w 0x2db46dc82d514d1 0x64511838b0fc2 0x38e4121854115c2 0x30343ee82270042)) (q (w 0x274013814b0446 0x47a010c94100ca 0x24fa057c027029e 0x10640ff40b18122) (w 0x116c66c4173858e 0x90e1d58ca083ff 0x7d42ae82370665 0x15043a6834b03f2)))) (q (q (q (w 0x1cdc37d87410782 0x17241ad8ca10d72 0x1d3c12286b8846f 0x129458c4237846e) (w 0x14a42a786290aaa 0x8e40c4426f845e 0x176c2c1841b1632 0x9bc0ca85a30baa)) (q (w 0xcfc4eb83130876 0x19cc39b86fb0e82 0x143c09382a90cb2 0x7d4273828d0cca) (w 0x15c02e835b04a6 0x1cd411781a084df 0x152c65387470e92 0xfec0db86f305da))) (q (q (w 0x2abc19441a18082 0x81c17885d9078e 0xadc0d0826f0cee 0xe0c17b804117da) (w 0x1cdc37d874106f2 0x102411b80a50e86 0x49c16185f50db6 0x139c14686650a1e)) (q (w 0x14a2052c35b04a6 0x49e2738bf10c1a 0x141412980a5165d 0x356c05b40a586b6) (w 0x2943a68377070a 0x19da052cbb10db6 0x15c405241a18ae6 0x1744f08ca0814b))))) (q (q (q (q (w 0x91a02bc1a100ae 0x376c1b5416182c2 0x15a43a341a1808e 0x1c5c39a84990936) (w 0x1d0422281350532 0x116c36d87370df6 0x15243a687490ae2 0x15143a78745084a)) (q (w 0x18cc39a42078a96 0x4762a5811c846f 0xf1439e8227046d 0x199c1d583d10652) (w 0x1d0405b81a101c2 0x15c436d87370df6 0x81c05288770082 0x346c3a6854b0e92))) (q (q (w 0x4742a485450e9e 0x1a5459783ee8343 0x6845f6841501c2 0x1d3c3a6828d0cca) (w 0x21dc02085450a92 0x81c0528743023a 0x1d3c09a8734814b 0x19a45e1411d8a8a)) (q (w 0x81e21086688343 0x81c3a3849b01a9 0x1d343a78aa1044e 0x29408e85450a92) (w 0xa6206ac54b0e92 0x81e3a787470936 0xaa452885bd0b15 0x1c5c0a68669082e)))) (q (w 0x1d0422d8445040e 0x81e3a487370df6 0x1d1406a84450e2d 0x1d045558739040e) (w 0x15c436d87370df6 0x15142a585490e9a 0xd5823a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,222849156487367541195838472198),(2,15975330764082246860831),(5,1117019163707261025),(6,571997215002210520882378014834),(7,995415378846400626),(12,1277980),(13,1085494518957351078),(14,9150666051479267647654),(16,118210050777247),(17,123709487775768),(18,1035941726299537583),(27,30226576958603992139784198),(29,7969948290934929301654),(30,1080963976328511545),(31,13892845727),(32,1753174),(33,544757697290793402271590973580),(34,9298140883638609731611),(38,1117024664419754081),(43,2332724721747608004249686741631007),(48,118477903405421912725274630),(58,4464634536726975152184),(59,1135030265225117809),(60,126456119107681),(61,7969961816579097682073),(62,3247018815224197603359),(63,69822218379288214724108314),(66,972895727079022663),(67,3758350358),(71,211692274780987414),(73,623996741871657937073822146674),(82,1013409982253522998),(83,4612122900030191558685),(84,127243907139973097386860582),(85,131953610137712),(86,7464236255727811469451054901829666),(87,1058472368484507807),(88,96217939026070),(89,2454453842597533747583974833225746),(90,136355549462640),(91,253974),(92,1360214646318710831),(93,1040432130981044275),(94,968387731620356238),(96,227051231723542),(97,102816619053134),(98,19193389082),(99,19193389078),(100,2080587798),(101,70730204155700334916419614),(102,193520556802136),(103,65289927034732198289334346),(104,972895730905170071),(105,136354073067610),(106,123707273224246),(108,30790016819225),(113,856725236946700783730016108570),(117,50583642456090),(120,1558330689328922698),(121,14905419600110310195234),(131,1135039062526771324),(136,10846928735012546469894),(137,8670811988390866919538),(138,927841586917548129),(141,1080987069697179706),(143,1035927981598785678),(145,1612345298024603689),(146,991287),(147,517249969361716922252418954640480748929052),(148,1058448728514699406),(149,842273745968218226),(152,1040455771018895529),(153,9298240006267967348906),(154,1024059),(159,1342104577880981547),(160,1080966727188471920),(162,9150666050928169631791),(163,68723436412954),(169,11476107311),(173,1026919682966642856),(174,9334894774494520754291),(175,1058470170803470504),(176,1135011022429913265),(177,1117024664017289271),(178,8855473083357954695207),(179,8523413677836462268531),(184,15791237168294584082458),(185,517973337956999210),(186,72846304054465343981478002),(187,9335079424828693143666),(189,503678055741790088286143465109240276279323),(193,8389091384),(194,968376736504078450),(195,118208171581593),(196,4612231017211802509372),(198,74962034730071763123576887),(200,14698537135),(202,11289668611578937106450),(203,11289920815357093109778),(204,596756014607177867081553363110),(205,100617462112370),(206,1121520564580032626),(207,102816619585650),(208,5111761502372030161432095437013160),(209,30239120154649),(210,102266662445171),(214,1819518574713471015),(216,8412539555311223431340),(217,8523229028602338467990),(218,1139533863241506870),(219,1540279456911474758),(220,134702188298408),(221,1035911480870297624),(222,4612231007314788188191),(223,9298276030114432434290),(224,123617129618055172626784290),(230,71032730763038616089059383),(232,11437526317883373985814),(234,1558296054712647754),(235,1540279456911376406),(237,828762947891413043),(238,6863017558368448749683),(247,16712073422),(248,1540278906820018198),(251,335897),(254,1425454),(255,108203325485551235583762470),(257,102815813304358),(264,7505387856700126030729720984199195),(267,614086571874999121169972674674),(268,1558295504352788506),(269,183623744045126),(270,1441220608355950647),(280,4026785814),(286,25841073643542),(287,1139535512979595432),(288,1585333595798208599),(289,14831853656),(290,1024029),(292,53332488683580),(293,450585),(295,270246766048395286),(297,563016481593032760),(306,1805998431794724930),(317,132506923163803),(318,1468220762757849094),(319,103375185313602399407587406),(325,1288061931101593622),(326,413),(328,131957033328807),(329,136353267761230),(331,571996610391591634844800704626),(332,7584186472),(334,432),(335,3911160149773885472843),(337,1058472919313989746),(340,420),(341,416),(348,199018786078797),(349,113811266068650),(353,428),(354,129207784546474),(355,424),(356,517946396431958042),(359,1360216845610401839),(360,2454453842597533747583974833225755),(361,846853145309220565352855535686),(366,1040450275608436886),(372,483357),(375,6936831699963037776089680091299846),(380,104576031436796394391986205),(382,12470404365078758055954),(383,68723436568618),(384,68725987016733),(385,1139531116678127770),(386,118211795902578),(387,120410819158130),(388,120410953375858),(390,117661972979827),(391,119860996235379),(392,517972787932479526),(393,63779392733266),(395,14315123814493904920642),(398,8634112177563386011744),(400,544999334170386520),(401,563013732679770189),(402,124259109585010),(403,9335110974215608942706),(404,563016481593065532),(405,8671010171516301705330),(408,563012083009732650),(409,60),(410,4612122917624860860447),(411,3154460710),(412,6912663599),(413,563003285641297949),(414,188022327369750),(416,517946946456313882),(417,2515318406800869481699318296150082),(418,25841342079002),(419,12987070844371909402653),(420,188030850195478),(421,56),(422,4612208489316651565116),(426,1017933926738837618),(428,347),(431,122408203798455938494070850),(436,123314123386405014953541657),(437,963870386419859479),(439,5302206534),(440,1121521666105204940),(441,968391028141899890),(442,1080960129380450470),(445,5030631862445970836595770831593519),(446,1026940026482163865),(448,824246703410585742),(452,129208053096635),(453,1026923531123024026),(454,1058472919918108847),(455,3959676957),(456,562982392370028573),(457,25841342078998),(458,307042076882518938999410982946),(459,175929981575257),(460,110024055992072573796343851),(462,7464223873909382567510261274869794),(464,238056549564463),(465,8412701701392563765405),(473,1116992773749678110),(478,8855256894083166822423),(481,1540340479873966102),(484,8264961083723387428887),(486,8855473083356948062247),(494,309519165997517728723721584674),(495,96217939026073),(496,1013393482733314071),(497,10588822942266880737311),(498,1139534415615557660),(500,12765709902292852555850),(501,157244524519455),(502,1040455772025577647),(505,563013731606028348),(506,12618009843415447429145),(507,96218006151325),(508,53330340937759),(510,12765664862997775466522),(511,391858252256043039),(512,9150638968851158327395),(513,409872651033993247),(514,120410416210060),(515,355825057190371350),(517,265743168031678486),(518,11142887389289694806063),(521,371),(525,194620672491619),(526,194621209362531),(527,12618117929806504124441),(528,129208120270962),(529,15705358563),(530,15436898419),(531,15705333875),(542,120409074057391),(543,1932092074401251350),(546,450396249775161375),(548,1049459124130234482),(549,8043600154838469697559),(550,253978),(553,63779392602162),(554,491576),(561,1621357445551800360),(562,1585335794821455960),(563,986405979695562867),(564,8892398125847945208020),(568,37783101309056862441259068),(569,363),(570,7896026205551489122335),(571,1117024664621220008),(574,2312442301262406305528384630046738),(577,1139534415481421978),(579,1396214301983711287),(580,11142675691517757480998),(582,12683829270),(586,7626800098753644282063944331755574),(587,1058466323385000050),(590,2292182188483658255549408515285032),(595,7505070978810781734718419558088734),(596,2515288693821595256373964144181282),(597,68726725247035),(598,563016481593196636),(600,1085496717980573866),(601,9150548930946357461023),(603,58830449360938),(604,1116994974383554617),(605,124258908258418),(606,1135039063399170220),(608,8855419042361449373723),(610,136354475720800),(611,1013410532143874201),(612,1058466873409724530),(613,1116994970222682139),(616,1695815),(618,7181131823),(619,86867257614391),(620,124808731189362),(621,134155586912370),(622,134155586650226),(623,134154512908402),(624,1099002567986659442),(625,9150517408498885935224),(628,123157517115488),(629,199027308986435),(630,6107389983),(631,3689646084756601061407),(632,123314123386406114666496025),(633,8338910223695510675570),(634,921139219441970303187357696050),(635,136905641074802),(636,129207784562863),(637,1139534964968824946),(638,139104664068210),(639,1080966175620202557),(640,8486511180284925698087),(641,12550750362),(643,129205167055002),(645,5838921759),(646,12987453666284765192284),(652,9298176929482153582706),(653,118211661652119),(655,66524144877606),(657,129205234262175),(658,136351656951838),(662,8080367511959618904086),(663,9150688574425945243852),(664,3758481450),(665,563016481593114706),(666,56829608526831814055728477041100251158),(667,4612231017210795745367),(668,916146359274931756155043266610),(669,8855446079355061403737),(671,189),(679,1751936541212688390),(680,14698537102),(681,1769950939722170374),(682,14315123789751604543522),(683,2039995),(684,1823994135250616326),(685,50032745373715),(686,15089887040847405711394),(687,68725584125983),(688,3449143),(689,70730646661362233630933022),(690,3514655),(691,3547451),(692,1062978719843836079),(693,968374537346556018),(694,70730241089731879131857010),(695,1085496717980688557),(696,12215115830),(697,343),(698,3383583),(702,6789226010846232305690),(703,3547423),(704,14499591230488700059682),(706,1058448728514674830),(707,1769969634775760962),(708,359),(711,132503433502889),(712,185),(713,19949416053143706691321862),(714,3350827),(715,945838393240854617),(716,1116992773615460380),(718,11585118278274758623263),(719,3547439),(720,3186995),(722,34456821090472030252523526),(723,3350835),(724,3187015),(725,1040450275608510671),(727,66524144721942),(729,986375740105891990),(730,1139539912234213546),(731,74961887138102021258993686),(732,102266997989527),(733,1117024661197946937),(735,1062978720179241074),(739,986406529451376754),(741,3547457),(742,1237023),(743,16980418656),(744,8855419042359234781211),(745,1116994972370288697),(747,10552465451750861160479),(748,1837523629186318402),(751,481935743771099215),(752,8043708259925788049435),(753,96723216136084338197880887),(754,136349642842136),(755,3514703),(756,3187027),(757,1017933926604423282),(758,74962256289203563610775630),(759,9298140911124588765262),(761,138550948626493),(762,3514711),(764,8486344547653704138866),(765,120410617757883),(767,3514715),(768,123323420671525002857349186),(769,307039356319764441765379588124),(770,1288077325875011610),(771,9298276030116244635762),(772,1116979579207491614),(775,12802558334100885135386),(776,3514721),(777,14698537119),(779,124259646742642),(780,175925820325917),(783,123705662242846),(784,9298275992726473170974),(785,1441288235905368170),(786,8043618185727237677083),(789,3579078226249758760989),(790,932341340804661275),(794,3416427),(795,8634112156672665083962),(796,3481963),(798,8634112154473641828406),(799,1121496924475826326),(800,8486434619096563007647),(801,7707625169460437423101979533148226),(803,2454431560583041301546289728946210),(805,11142315362309506523183),(806,13892837526),(807,842273197286178931),(808,50033081270342),(810,21475860509),(811,311),(812,3449203),(813,3039288),(814,138554237534383),(815,7626493056676983223126425174900802),(817,1013413282802032797),(819,1013430875927609497),(820,9298240006267967332527),(821,1666430276136091730),(823,12765556771658043711519),(824,104576326557677776622018591),(826,63228495937586),(828,98414009008210),(829,842273746773524594),(831,7342856270845887814182767992504394),(832,12618117935304398225478),(833,11437373169657520209951),(834,1040455773166624934),(835,76171182131347189461901482),(836,129207784661167),(837,623996741871657937073956601970),(838,8120664119),(841,8892389116448459006066),(846,138553498271803),(851,1058473471284658290),(854,1062978720179503218),(855,986407080079966322),(859,138553499009120),(864,123617277286604794686144546),(865,6789226074074258546785),(869,1135007721881223229),(870,9003029041347177382002),(872,69520134538887693346340978),(876,4612095878432829988886),(892,163425616602537183590800834566),(897,614090803705735665615608791154),(904,8080646800015688802418),(908,8338914727845095194738),(910,8486340044054076768371),(911,837770147146154099),(912,76171182131349938308202610),(914,9298276030114096889970),(915,71032952232058840738758770),(916,1099002568590942322),(917,138553498501233),(918,9298239943588489093232),(919,76171477031524700146016371),(920,1099002566443196530),(921,846779546565165170),(925,842274297670320242),(933,1017928976990388338),(938,9150593984536695742522),(946,120410953048178),(958,986407080079573106),(961,8412701704137785655410),(966,1139534962821079154),(969,1121520564311597170),(972,1058472919582457970),(973,14351864157160289329175),(974,76171477238696330990370930),(975,1058472919582482546),(976,1099007517198532722),(977,990912328974811250),(979,103366643867762),(980,842273747041992818),(981,1058473471284396146),(988,15369388146),(996,1058466321506164850),(1005,109412029908202684592807978),(1028,1117024662808625249),(1029,1117015866715603057),(1030,1117024664017289336),(1035,1695915),(1036,9150621011627119288416),(1042,3547192),(1043,2351160),(1045,3449209),(1046,66527433523256),(1049,8264979067335235330075),(1054,8486484160886587252763),(1055,9335169515515353694236),(1064,4612231017210124402744),(1066,1288079525166702614),(1068,131951999328286),(1070,66528238829624),(1072,3481959),(1075,12765583798204147130397),(1079,127008023109834),(1082,307044495029306091031446962228),(1083,15503909071),(1084,1695899),(1085,30239120105494),(1087,1360143716006092842),(1089,131956025860186),(1090,21475287081),(1092,13892698183),(1093,113261912268854),(1094,131953878376506),(1095,131956429242426),(1096,139103254822970),(1099,108205613165563492789141574),(1103,1630427866859126826),(1104,32989308600346),(1105,166033436925999),(1107,968374535870169230),(1108,1396182408629731366),(1109,127008023109791),(1111,129207784661199),(1115,32438411829274),(1116,1044962122311065775),(1119,932341340871843994),(1121,3481935),(1125,1139531116342124698),(1127,3416379),(1130,123159128227894),(1134,626466576730762747728709083290),(1135,68725987041368),(1138,3481903),(1139,28521652262),(1140,3758481446),(1141,113262180835386),(1142,131956428636239),(1146,69521499588903459315114023),(1148,544999332492312632),(1150,30790016876566),(1151,3449175),(1153,396364600662286361),(1154,3383639),(1155,3209985700644520189978),(1160,1040432131183337622),(1161,1139536064883155144),(1162,9150593984536427307062),(1163,3416445),(1164,2809912),(1165,1117015865104793657),(1166,113810192195741),(1167,963869287847886934),(1168,1747451636638908482),(1169,1135006073687965820),(1171,120960977592474),(1172,96218006151322),(1178,12617998514),(1184,102816082550934),(1187,932341340804694166),(1192,3416411),(1193,127008023109774),(1194,131956429209654),(1196,13893157039),(1198,1695942),(1201,1080987069697146934),(1202,1040432130981970062),(1203,963884133134033071),(1208,1135035759427665981),(1210,13208413754460270542886),(1215,8633787858466026315806),(1225,3481969),(1233,56628607377455),(1234,1360145915297783846),(1239,27649343544),(1240,213862125977699),(1241,563013731270230072),(1247,8855274911783164182555),(1249,32989308665882),(1251,1008893185533534238),(1256,3416435),(1257,1080987069696950302),(1259,13651153631026661179442),(1260,21475860539),(1262,30790016974870),(1263,21476384824),(1265,136349642858551),(1266,8276139231400080858977336694308914),(1267,1080977170870575134),(1268,4125806661722910743014263376384913609589063714),(1270,986391134678106271),(1272,1080977172481187894),(1273,13208332681418425950255),(1274,30239925411862),(1275,113262180704314),(1278,15772434587),(1279,927843785403801658),(1280,16107962574),(1282,15772434575),(1283,118211393175753),(1284,21475827767),(1290,139098825031710),(1291,13651108582383788974135),(1292,136901412266038),(1294,131956429406286),(1301,563003285842886715),(1302,810742502202261534),(1306,131955221053470),(1313,1058466323049865370),(1315,14020088508102268911676),(1317,972895730905194646),(1320,3449191),(1323,8412728729038447386839),(1328,1026944424662982860),(1331,1026944424931451080),(1335,120960977617099),(1336,14765744338),(1339,9298276025712023183453),(1340,15090724729621026455583),(1342,1035928531555958934),(1363,121510666354899),(1367,15089999657227509891106),(1370,175930250043445),(1371,120410617782426),(1379,563003285842837578),(1380,1855551772060540957),(1382,13356005721448725102666),(1390,1040449725517127830),(1393,13825916982),(1394,1139539913509298381),(1395,20268277807),(1406,1085494518957400233),(1408,13208413754460270772294),(1411,123157516771382),(1412,138554572243041),(1416,123159128260666),(1417,113810125045910),(1420,113652309244507547402813528),(1423,9298240006267967611082),(1426,16108003425),(1427,103910358843423),(1428,3547447),(1431,136351656902713),(1433,113811198918825),(1435,1765472633627656232),(1437,15772434639),(1438,6863017558368784269427),(1442,74960116147105199498666038),(1444,1058472916629209118),(1448,1058448728716075162),(1452,114852565094406983399596124),(1459,544997684231733304),(1461,972895730301067417),(1465,1085496717980950733),(1476,129207784669403),(1477,127008761258150),(1478,157236001693727),(1480,1135043461982617789),(1488,15369650290),(1493,13651153631026661310546),(1499,118761684885527),(1500,120960977158219),(1503,1026942225773822109),(1504,1711543788650594357),(1505,8560329705972183711912),(1509,138552290541665),(1511,14020088505352482938909),(1515,87971601760283),(1518,122407096840658888262115334),(1522,1044962122311327951),(1523,13208413748962376736809),(1532,1117024657037074511),(1534,63140865398124028221031242144504447042),(1536,15772278926),(1542,102816485294234),(1543,9150404814659709632569),(1549,131956429013022),(1550,9335079442422691332250),(1554,571996609764109550677930729494),(1555,132506184548448),(1561,8523413693780991590574),(1568,1040450824424702118),(1569,968374536943952026),(1570,1040432681274695830),(1571,1040455772025569454),(1572,9298140884736309698590),(1577,11437499272096421175334),(1581,842269349196808334),(1582,1044962121573064870),(1587,131955221282874),(1598,103366643679391),(1602,1139513522210095274),(1613,1135039057962598461),(1614,129207382007965),(1615,1657391190910009447),(1616,6510313560),(1618,12765628834750780792858),(1619,990912328639144093),(1623,8523233530552564129959),(1624,614090803558139179633424580776),(1625,131951999180830),(1626,132501755133982),(1627,6863017556719449718934),(1628,123617277286604795088936994),(1630,1040455772025569327),(1632,1008923974476701785),(1633,1117015867252736089),(1634,123314123386405015691821122),(1635,136354475917432),(1636,1135020362305085499),(1643,206716307021912),(1652,13892935822),(1653,9150666051479267508390),(1659,74962256293718160435437736),(1662,13355924648408021327914),(1663,968375087236792473),(1670,124806650757288),(1676,11584825526706189361181),(1677,9150404784419448447030),(1681,123615100178952994213257234),(1683,129207314825403),(1691,9150666051479267631279),(1692,1040432681274720431),(1694,8375664084311025746090),(1700,8486430115490425069607),(1704,8265123242997524987979),(1711,481935191867514911),(1712,74961665921321318558793817),(1713,1035926881885814886),(1715,9150620988537844391975),(1718,309515236545922655807124865058),(1732,14942425704640249831490),(1733,1080966171660509242),(1734,9298240006267967209515),(1735,1612413468081176614),(1739,13872496536165609562167),(1741,1135020364117450849),(1742,1117005969499996217),(1743,1080977172749623354),(1745,127005875372207),(1750,10552672637127211860092),(1751,828762947891486873),(1770,9298140900131283918875),(1772,9298212957725321977899),(1774,129207784521915),(1784,15772278943),(1786,355810211635912726),(1787,5301854230),(1789,131955220676705),(1794,13577366654731688960103),(1796,11142968456277848973359),(1798,15772278959),(1800,9298167937122211668057),(1821,102814739316764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f208ec4cb0425 0x50c15d420787ca 0x84e1478c408287 0x1d3439f8b2f00e9) (w 0xd6c1be837114c2 0x108c3a1872909ca 0xc241d283ab156e 0xf3c2a4860680eb)) (q (w 0x1c4439c82e30e7e 0xe9455b827300ea 0x1d0c21183090bd6 0x1c6405183a480eb) (w 0x349c03a42378612 0xc2455b8371001a 0x1c6203ac7430e32 0x1d9410b42478146))) (q (q (w 0x8dc123861700ea 0xc2453787a280eb 0x1d0c52b8b06842f 0xabc11bc739042e) (w 0x9be43c85c6848f 0x290a11bc237048e 0x16ac211824790f2 0xa3e11b80750612)) (q (w 0x2f3c3a783cf0369 0xa2c24c8577122e 0x1cd436d86b90926 0x349c04f84970eca) (w 0x11c10b83ab073e 0x8dc14787390efa 0xacc2e341b58612 0x151c5a241b5836a)))) (q (q (q (w 0xa2c17086db0e92 0x14ac1a6867d0afe 0x1ce43be80470756 0x8cc533873f051e) (w 0x244c3a78bbf0d72 0x1abc03a8423050a 0x8ce10b8743046e 0x62c05385710db5)) (q (w 0x1cd411984e509be 0x1cfc5df86b90612 0xa14489874f14ce 0x8dc35780750846) (w 0x1d60da82170e86 0x1b6c2fd8295080d 0x9d418480750ae2 0x8dc3be80470d5e))) (q (q (w 0x2c6203ac28f0e72 0x286439f40a78c5e 0x85e17a827e836b 0x1d046c48d1b014d) (w 0x27a2053c74d0e6e 0x183c43342338456 0x9fe0fd834a846f 0xfd2145c0470741)) (q (w 0x29dc3e5428f85ea 0xaee0f68250856b 0x114a16ac43f0585 0x10242e742f185ea) (w 0xcfe15f864685ef 0x14420b9c49b02e5 0x198c00c434d88be 0x248c19982270476))))) (q (q (q (q (w 0x151407e80ff01f2 0x8b410387e486e3 0x10dc1358227045e 0x1d741998207886a) (w 0x14da1b8c37104d7 0x15143ea89230832 0x3f407c80ff0ad2 0x10c421b8731086a)) (q (w 0x10d421882ce8707 0x15143f242cf8faa 0xb3c1c2c4190a6e 0xb1c472838303fa) (w 0x1ec421b84310e62 0x247c6b185490fc2 0xb3e07c80ff01fa 0xa5424983850fa9))) (q (q (w 0x22844a8813707fa 0x81c6b184350556 0x3f448f875d011a 0x13821c1c0f901fe) (w 0x270c1c1818b0616 0xb3c3ae8207011a 0x1ec413884370862 0x15243f08371145a)) (q (w 0xb3e07f80f901fa 0x10c44e1818b09b9 0x1f521c1c08d086e 0x124449187d90312) (w 0x228409b85450a96 0x1d74103808d0706 0x28b43d884350862 0x3f42a487e106e2)))) (q (q (q (w 0x1ea1b8c0ff01f2 0x7940fd86a506f2 0xdc414e85cb04ae 0x1ee2a487e1059e) (w 0xb3e21984310171 0x7f416388e50171 0x10cc218807b1172 0x1f84092874280f7)) (q (w 0x1ee03d80b98a92 0xdc62a481250fc1 0x7ec35281a519fd 0x15243f0845503ca) (w 0x81c21884370e52 0x69607f807b0eba 0x884176818b08a5 0x1b241e8809b194e))) (q (q (w 0x1cbc19982270476 0x3e40d282f71246 0x1ca42a480fd01fe 0x2e4218807b086e) (w 0x696138830c8173 0x248a103c3d1194d 0x3f407c82f7048a 0x69410386c901fe)) (q (w 0x1d0c21884370e62 0x9ac03d80b906e2 0x358c085851e80f7 0x10cc21881fd1786) (w 0x1d0c07e80ff01f2 0x1bac2d986a48173 0x73c341804700a6 0x358419d86c90cae)))))) (q (q (q (q (q (w 0x1ec3e08547181e 0x1ca448f87b90316 0x1d0c07c80ff01fa 0x69621884370e62) (w 0x10643ea81510921 0x10c41548659099e 0x3f407f872f086a 0x90a103c18b01f2)) (q (w 0x114c1768a710b2e 0x81c3e8845103b2 0x1f0421984310316 0x1ec2a387e10e5e) (w 0x3f407c8923034a 0x75c48f420781fe 0x77c352804700ce 0x3e412981e503f6))) (q (q (w 0xaa447f80fd01fe 0x239405184888487 0x19c0f18103058e 0x90c6b0836d0d4a) (w 0x1f0407e80f901fe 0x78e0fe87e100f6 0x78c13a844f00f1 0x1ec3e084330862)) (q (w 0x6942a382070fc2 0x3fc07e80f91246 0x133c0c5843c83c7 0x1f5420c82a90cb2) (w 0x78c45c85691ac6 0x10cc21885470e5e 0x3e449181a5086a 0xd2a0d2c0ff01fa)))) (q (q (q (w 0x69407c80ff181e 0x303a0d2c54701fa 0x3e40e2834b0a8e 0x1f820f1c0fd01fe) (w 0x1ec3e0854700f2 0x10c40f187431172 0x167c16741e38866 0x81e0fe87d1053a)) (q (w 0x8d4415833f0a21 0x12b415483670472 0x1cbc10382530652 0x1dd438485470fc2) (w 0x1f040d287b10762 0x3f407c892300f6 0x1e20f1c1e301fe 0x76428642078872))) (q (q (w 0xca43058227126a 0x81c3e88451051a 0x151c3f08c0f061e 0x3e421982710862) (w 0x1ec41d880fd01fe 0x6940f1807b0f82 0x3fc07e80f91246 0x1e2c5f2802483c7)) (q (w 0x2e42b487d50bbe 0x62c17685470fc2 0x1ee45d087310d9a 0x6943d883b103c6) (w 0x10cc13884370862 0x248c03d87c1086a 0x2e607f80fd01f2 0x3f407c81351245))))) (q (q (q (q (w 0x150c05c875d01fe 0x1ee03d87c1164a 0xaa447f888903e1 0x23fc26881f08173) (w 0xbb437180f98552 0x1ff207ec51b008e 0x173407e40ff8a82 0x696708880281fb)) (q (w 0x1bda0f1c52f09b9 0x37640b641f18a86 0x3f40348040840f 0xbb402380b88487) (w 0x2e607e80290486 0x1ba121c39b154d 0x42c43d40b98172 0x2e628d80b884d7))) (q (q (w 0x10402382ed01f1 0x2e607e80b900ca 0x103207cc3cd0a01 0x1ec13940fd8b3e) (w 0x9ce03d837c84e3 0x1a2a167c07b1225 0x1ec08042f780f6 0xc3603d87028203)) (q (w 0x1e0a187c07b1839 0x1ec46e433f80f6 0x3603d800c86e3 0x56a1bec07b14cd) (w 0x1ec0d8415b80f6 0x66603d81988363 0xe2a195c07b0655 0x1ec049438380f6)))) (q (q (q (w 0x5de03d81768127 0xe8a0bac07b02e9 0x1ec52b438580f6 0xe2e0e4834a80f7) (w 0xe6e3b6805f0691 0xe7e12f82611755 0x9740fe813d096d 0xdba1d1c75104c2)) (q (w 0x1dfa1e0c25d04b6 0xf043b543c58a8e 0x3174340876c878f 0x17d459488a90206) (w 0x97c12d82c3053a 0x9442908510879b 0x13ac0f683cd08b2 0x199431a877f0ee2))) (q (q (w 0xaac2a3854b0b82 0xf361e38479051a 0x1e021f2c8770ed9 0xf360c58543079a) (w 0x152c10f8b270ee1 0x1b7c2a3877f03da 0x97413084b7026e 0xfc6563877087df)) (q (w 0xfd62a587810ede 0x4dc1f7854313da 0x97c130825d096e 0xd841e243cd879a) (w 0x1af43b8876f0c56 0x1a6406d80df013e 0x11c029894701ae 0xe8c016875104be))))))) (q (q (q (q (q (q (w 0x1dba1e2c3c7079a 0x9740408219013e 0x186435e409f84be 0x151c3bf80db03da) (w 0xf1c1d188bf0ea2 0x254404f894700de 0xcf42fb85f10b96 0xf341d181c5078a)) (q (w 0x942037c32f078e 0x27e3418605041a 0x1dfc2a089d90f01 0x15fc594809f03da) (w 0x17c19e85f70b96 0xf343a8806f0dbe 0x1daa037c3c707ca 0x196c1cf409f85c6))) (q (q (w 0x98450b425183da 0x974337433d84be 0xcb4264439f84be 0x1a4c5b9872904e2) (w 0x24640db432d8842 0x121c26e43c586c2 0x144c22c84e50f56 0x241459486651b2e)) (q (w 0x7b41b081b70bee 0x151c2a5877f0ee2 0x1de4210825f04b6 0xfd21e6c76d00de) (w 0x9741e6832d0a86 0x1be037877904be 0x150c3bf82510f01 0x1dba037c06f0a8e)))) (q (q (q (w 0x974032877d158e 0xd6c2a1878104be 0x152c3b8836d0d32 0xfa21b6c5470efe) (w 0x6f21e6c25f04ba 0xeac24b8d270be6 0x2b1c3b783090992 0x97c12e836d0dbe)) (q (w 0x152c3b885470efe 0x27a0dec5430f02 0x26e184809b1486 0x1dbc04d81830ea1) (w 0x1af412f825d158e 0x1dc40de87810676 0x29c204dc5430a96 0x27e18486070c2e))) (q (q (w 0x26c2118ac70ede 0x1dc42a3825f04ba 0x26e2a187810a96 0x94404d83c50ed9) (w 0x1dfc3b8878103da 0x96c2a3854b0a86 0x1b7a037c06f04be 0x9741cf82190c5a)) (q (w 0xb8c3b8409b84be 0x98412d89f28307 0x946092877e837b 0x18e456687810a82) (w 0x98412e836d858e 0x1e021e2c06f0ef6 0x98429943e98a82 0x2b9c4f643ef84be))))) (q (q (q (q (w 0x6f443b877687eb 0x23fc528876b0736 0x1c6c36f82a90782 0xf341fa876e87f7) (w 0x15042a487810ee2 0x167c2ff84d30316 0xaa414e82c30cb2 0x9441fd825f04c2)) (q (w 0x52408042518e36 0x11bc26184990b7e 0x526210819d08b2 0x40c07a8d8d066d) (w 0x15040a487ab1786 0xa3432481250efe 0x1bc3bd871b038a 0x6f20a4c7790842))) (q (q (w 0x5240cec7770b12 0x52638d83c504a2 0x6da128c2e10ee1 0x96c1b083378ae6) (w 0xb943b543c584be 0x1d44209833c87eb 0x22ba1fdc149067b 0x1084619440d8842)) (q (w 0x7140cec19d0827 0xfec1e0876b0e36 0x10c60a483a30ef2 0x22bc3b78bd70431) (w 0x17fc0de87770842 0x37c16382c310c2 0xd2402380530d32 0x15cc3bc84310eda)))) (q (q (q (w 0x97c12e83a307f6 0xf043b581490e36 0x97c12d8680837b 0x1bc175877a8693) (w 0xe6a0dec1bd0ee2 0xfec2b98779033a 0x1dac0de86df0746 0x71438d81490782)) (q (w 0x67618482468293 0x1dbc0dec359073d 0x943a8819d048f 0x921acc149038a) (w 0x91a1cdc149038a 0x108c1cd87510e32 0x1de2123c1c506b2 0x47c09b84b7015e))) (q (q (w 0x97412386df005a 0xb60a481c504c2 0xb542ff80470135 0x47e12f825b0586) (w 0x1dbc08f80250ea1 0x5240e2802d0eda 0x251c02382d4823f 0xb43b6825f04b6)) (q (w 0x72430c42478292 0xb5452885cb088e 0x1af43a882a9053a 0x47c12380950142) (w 0x1ddc12f826104b6 0x1db426b802d0eda 0x1504334402d805a 0x13ac24e84b6812b)))))) (q (q (q (q (q (w 0x11740c780950ef2 0x2c0422084d30efe 0xb1c52886590c72 0x97412d82090552) (w 0x5a412f877304c2 0xcf4037877b0292 0xfd43bb802d084a 0x942016c06f0ef6)) (q (w 0x1dba04ac77b0a8a 0x2d4404082190146 0x402050c25f04ba 0x1e04599815d190a) (w 0xb1c09b8639159a 0x9740508779096e 0x1bc3bd81c504c2 0x19e40a482c30bfe))) (q (q (w 0x28619e825f04c2 0x28408fc21b0ed5 0xb0c2f3825d04b6 0x108427c81488143) (w 0x96c08f802d0142 0xb616185e704ba 0x974016836d0ef1 0xb6037877b04c2)) (q (w 0x2e22037c4030dbd 0x126425540a18842 0x1f2415987510d5a 0x2841d583cf0f02) (w 0x1dea050c02d0e6e 0x152c3c086cb08e2 0x9741d583cf07a2 0x1de4016873704c2)))) (q (q (q (w 0x1af409e88b6823f 0x20405180990ea2 0x1ea41d141498ef2 0x47c0a483a7003e) (w 0x1de438d802d0e6e 0x96c19b40a18142 0x11cc566411f84be 0x1e0469b84210ef2)) (q (w 0x152c2a2877b0a92 0x1cdc130825d0142 0x162458040a1805a 0x152c3bd85490efe) (w 0x2843bb826104b6 0x4043cf87788143 0x7841578acd022e 0x18fc10287810336))) (q (q (w 0xd8c3bf86990a82 0x23fc02381b70692 0xb1c15482d50c72 0x97c130825d04b6) (w 0xb439b80a10ee2 0x784102869882bb 0x6dc3bf810306c6 0x23fc0238b01088e)) (q (w 0xb1c15482d510c2 0xb843b5815d0eee 0x1cdc12f826104b6 0x1db40508771005a) (w 0x284128415d8ef6 0x6740ae418f8ef6 0x1c6a0cec18f0ed6 0x171c00884050292))))) (q (q (q (q (w 0x63c3b5819d055e 0xabc137401182ba 0x1dac05081828293 0x151c00841498292) (w 0x5241e2876c8023 0x1dfa050c0a10ee2 0xfc2008c0a10022 0x9742a187810a96)) (q (w 0x286008876f04be 0x1dec061854904a1 0x52601687370142 0x11c4a880f10255) (w 0x97412d82d50556 0x1dbc016873704be 0x10843bc415d8022 0x18e45808acd0eee))) (q (q (w 0x20410c85fd10c2 0x97412d812b0f3a 0x2843bd825f04c2 0x1dfc0168737033e) (w 0x443b787810292 0x1e9c24686de8293 0x1db40a4804700d2 0x526016873702ba)) (q (w 0x2560a480a10129 0x25401680c30e6d 0x96c2b982ee812b 0x437f877304c6) (w 0x34da000c0110ede 0x3c426341498842 0x6f415586df12a2 0x1dc400083650d32)))) (q (q (q (w 0x1cdc12f825d078a 0x1dbc04a8751005a 0xf343c040018022 0x25442a485410ee2) (w 0x1dfc008876f0556 0x1daa000c76d0002 0xa403740f185b2 0x1dbc12f825d00df)) (q (w 0x1dac04a87510022 0x57415880f082bb 0x229c36f40f18ed6 0x17fc10c839f0102) (w 0x4f4242815d0c76 0x98412e80f10ef2 0x1dbc04a875104be 0xb439b80010022))) (q (q (w 0x1af4116817081e3 0x26c05880810bfe 0x2543a880691886 0x43b580110ede) (w 0xfa204dc02d0e6e 0x98412e8779159a 0x18e470680a10ef6 0x26c36f839f0bfa)) (q (w 0x443b780950ea2 0x3c6078871b0ed6 0x218458089530eed 0x26c36f839f0bfa) (w 0x1dbc130825b0056 0x1d44050877b0022 0x1dfc000876b012a 0x2541d1400181e2)))))))) (q (q (q (q (q (q (q (w 0x26c60087788137 0x97403780010ed6 0x1d44008876f04be 0x1dec172876b012a) (w 0x98433a40018142 0x62c008c00104be 0x1a64031863f00df 0x47c1b083630efe)) (q (w 0x77a04ac02d0e6e 0x1db4034806f0b22 0x1dc40168737012a 0x2561168d1880df) (w 0x11c03780b70dbd 0x62c52888968137 0x1ddc04d80110552 0xb439b826104b6))) (q (q (w 0xb52050c8770137 0xf94078c25f04b6 0x1dfa04dc09b008e 0x62c34c83490c7e) (w 0xb0c00880510bea 0x26c050876d01e2 0x1cdc03786df0ee2 0x1e02008c3c7005a)) (q (w 0x15242a2877f07de 0x1972000c0110002 0x462108c470a8a 0x1524186826905ed) (w 0x12ec0dc84b1096a 0x1a9c096842109b6 0xc32016c5bf0546 0x13cc08085490962)))) (q (q (q (w 0x4b42108269060a 0x4401682a30d4e 0x11b40ec81e280a3 0xc2c138846906ae) (w 0xb14195802d00a2 0x1a9c15184210b7e 0x99c390402d8022 0x1e34192846908ee)) (q (w 0x1ab40af819b0f26 0x4b4210802d003e 0x4600882a30d4e 0xc2c2a2854905ed) (w 0x10841628271050a 0xac4393402d8022 0x14625e80f508ee 0x1e642df83050a96))) (q (q (w 0x10840168269058a 0x6843a5406f8a92 0xd4c675847703b2 0x152c25e805101ea) (w 0xb1419587990b7e 0x1084016832504d2 0xb62a2806f0a92 0x146016801f0d59)) (q (w 0x9b4037c54b0e41 0xb4028848b0a8a 0x3dc0cd8bc28137 0x32bc0af40a18842) (w 0x28621087ab0142 0x11dc00e80f7196d 0x7621080a10522 0x1c943ce80f71961))))) (q (q (q (q (w 0xd3c32e8151003a 0x12bc2a482f70616 0x1514008842104e2 0x26c01680510916) (w 0x1514133806e8023 0x4401680510916 0x40248d228023 0x110404284d2803b)) (q (w 0x12641380c4805b 0x4a462d8c0d0201 0x4d43ab4051829a 0x216023848c80df) (w 0x21d204dc1250e9d 0x28600083af075a 0x3c6138832b05b9 0x1d243fd821d0ec5))) (q (q (w 0xc141a9411f8ffa 0x2802078c32b01e2 0x1ab459d84af0022 0x108407882c5003e) (w 0x108407882c50eca 0xe2c3a0800481e3 0xa746fb816f01ce 0x4a600082c711ca)) (q (w 0x1e82096c5450eb1 0x37d2049c09309fa 0x5b40fe414d808e 0x1e64210868682bb) (w 0x18c4231416d82a2 0x6b4087855882e3 0x402f868303a6 0x5760b4815c821f)))) (q (q (q (w 0x1d220c1c5450ff9 0x11140fe418f8496 0x6a4050419b8002 0x182c28980cd08ca) (w 0x241c2bc85751056 0x41af419d8c0a 0x6a60008a788343 0x9920d6c0010c05)) (q (w 0x449041b78002 0x6f600085d88373 0x153a0f1c0010b0d 0x42a942058002) (w 0x91e0008bfc8433 0x2f72128c00107b9 0x42c9425b8002 0x97e000865e84bb))) (q (q (w 0x3622130c0010c8d 0x43cd42638002 0xe000800284cb 0x1692133c0010c85) (w 0x41a142698002 0x16000800484db 0x13ba137c00106d1 0x466242918002)) (q (w 0xb5600086008547 0x2b216ec0010889 0x427840ad8002 0xc2e00086f885df) (w 0xc5a186c0011ad9 0x409343178002 0x60008056824f 0xe0a02bc8df01fd)))))) (q (q (q (q (q (w 0x59447e40ff813a 0x1ea2195c74903fa 0x93409b8337812e 0x3d402387a7011e) (w 0x1fec081854101ee 0x7ec39d86d10bf2 0x23e0a081fd03ca 0x31c1138575135d)) (q (w 0x29f419ec0470f4e 0x63c0a0819f011e 0x15d4062408f8de2 0x96409585c10102) (w 0x40c0a6433d867a 0xcf40f2873b03be 0x6143d386f1044e 0x1e440a0819f03fa))) (q (q (w 0xcf6051833e829b 0x37ea1a1c57f018d 0x1f1c05183a9055e 0x101c3c843498612) (w 0xdf41a8871104ea 0xea41d2829500f6 0x3221a4c3090692 0xd2602383490102)) (q (w 0x1941acc18f0d55 0xcf41a486f100d2 0xddc13f87fa80cb 0x23a13fc3790d56) (w 0xd62047c18f030a 0x1aac0478877029a 0x1bc456486ce811f 0x37c070828d0ffa)))) (q (q (q (w 0x1edc00784150a8a 0x3e047827f00ca 0xb2c06185490169 0x11ec123400f801e) (w 0x15043fe83b1158e 0x1fc405a850500ae 0x5942238417039a 0xaa40fe891714a2)) (q (w 0x1d2401282b70556 0xa0406187e904e2 0x1edc3eb82cb10ee 0x280413a87c700ca) (w 0x3c1ab82ed060a 0x3c500408f86a6 0xb2c06180b4829b 0x23c1ad8057029a))) (q (q (w 0x3c3e380650f6e 0xb2c0618024801f 0x12ec13a8d8e80af 0x74c1bf818b06a2) (w 0x16ec2b08a510d56 0xcac0b282a903d6 0x11c3f4805703fa 0x30c3a4800f0172)) (q (w 0x23b202bc8770596 0x2d402b87910a92 0x1e9c24686f080af 0x3c023805700d2) (w 0x15e0a88326801f 0xcca032c0150aa1 0x1ad416e408f8be6 0x1bf416e414d8d8e))))) (q (q (q (q (w 0x5341c781858eb6 0x1b7417486b2829b 0x1bda0a6c1fd029a 0x73636e818f826a) (w 0x31412a820f02b9 0x15942e5859f04ff 0x61415bc2c3053a 0xb2c06181cd030b)) (q (w 0xac0a683db03fa 0x184c16580c305b2 0x25720a6c2af074e 0x1940a641cd8506) (w 0x5361c786d280cb 0xa0e1578a070709 0x19414180b90e39 0x26403282af08ce))) (q (q (w 0x19415784668507 0xa0c437808f0132 0x266157808f0322 0xabc16c80170a05) (w 0xb5a04cc0990146 0xabc233830306e2 0x19643c809900ca 0x1d1c3b0821d0fe9)) (q (w 0x7341be40998fee 0xa0e19c86ec839b 0x3f414e43058db6 0xc1401d84b281fb) (w 0x1c42a4840f0822 0xf440c881fd00ca 0xa449381cd0796 0x249c1be8a070aa2)))) (q (q (q (w 0x193c07e403b855e 0x19443784251676 0x154400b819103fa 0x245200bc2af0b8e) (w 0xffc39f8ca1036a 0x10401d82d704ea 0xeac176801700ca 0x19615783a9074e)) (q (w 0x2164038c5470de9 0x1943738ca106c2 0x10401d85510052 0xabc1d383ab002e) (w 0xc241d2401790f2 0x11fc0ab825c8077 0x8c2032c29b19fa 0x89c2c881df008e))) (q (q (w 0x89207ec7a7033e 0x40c113809d0406 0x1bdc2c8873b0f4e 0x17ca07ec19f01fa) (w 0x55e199809d0122 0x7f20c8cdd50189 0x7e42aa41b5800a 0x2ad4199834b0472)) (q (w 0xb1a0e6c28d0b82 0x61c35541df91ce 0x1bc402c804b0082 0x8a42aa8265040a) (w 0x1c3c3eb876309fe 0x16610285548097 0x57a0c3c4210e95 0xd8c481415f9a1a))))))) (q (q (q (q (q (q (w 0x204062420384ee 0xabe13b836e84bb 0x311216bc0670c11 0x7405b41b38366) (w 0x7637d874105de 0x7f2102c08b0409 0x86403042ef9b46 0x86610c85dc80c3)) (q (w 0xc9e3e284d50eb1 0x5f40bf812f02b5 0x56e0c68802825f 0x3ae0648bb701d5) (w 0x7f20becb29039d 0xd0c2fb41818302 0x14602881fc831b 0x17d410b85a9062d))) (q (q (w 0x6e210bc2c31942 0xeec16983178bd2 0xaa465088ff057a 0xcae46f86b085a7) (w 0x21a19ec8330f59 0x59c67b43439236 0xd26148873e82cf 0x21a8c1250de9)) (q (w 0x61b084650e2a 0x1ef21afc36111bd 0xa2c063406f80de 0x3a4073816a86c7) (w 0x170402380c086d3 0x4be0978c448183 0x6721b6c4ed0f59 0x9b43a6419d83da)))) (q (q (q (w 0x1b4a1b7c7450e82 0x17c064437785d2 0xe1602f8ae28707 0x1f7a1cdc3e31719) (w 0x6cc097439f99ae 0x17cc22a412f8232 0x1134171833c8367 0xea625c834a8747)) (q (w 0x108407885b9037d 0x5d41f68b8b0512 0x1cd20dfc4210232 0x174c1a54289824a) (w 0x1fe023807e8777 0x16721d1c54b0745 0x15dc46786d90176 0x234117807f10aa))) (q (q (w 0x2fc2f0844c80ff 0x21dc02040bb8746 0x1d9c3ac80010783 0xb0c30884ed0eb6) (w 0x62a585430176 0x1d9c25c82530ed1 0xf162a587cc8177 0x1e5a1e3c55f0fed)) (q (w 0x150c1d187530abe 0x13cc3cf815e8747 0x2bf443b84210562 0x152c3ac415f8842) (w 0xf3643b83a28563 0x152c3ac875508c9 0x7941eec8250c2a 0xf340cd876902ea))))) (q (q (q (q (w 0x42a1875b0dfa 0x78c0778b3687c7 0x3341d683af0142 0x6943e685130a2a) (w 0x19b42a587e31006 0x79403f88250c2a 0x1fe25f843902ea 0x1fc0fe8d5f078d)) (q (w 0xe8c0af83e3079a 0xf7203fc0010a86 0x1fc2a187690972 0x1f340ce874e8143) (w 0x33640187e3034a 0x1cfa077c3350f95 0x17c36c415f866a 0x334077815f03da))) (q (q (w 0x1042a1854b011a 0x41e680a100fe 0x115c08189a48003 0x286143895880ff) (w 0x6000854300dd 0x1e5a037c0471221 0xa443a640cd826a 0x1e5a077c7df0e26)) (q (w 0x21dc3aa415f8a8a 0x78e1b083c0833b 0x95411785450f79 0x246a148c29d0b96) (w 0x1514401433585d6 0xebe15b81fc8747 0x20940f285cd1889 0x1bf414e81b5053a)))) (q (q (q (w 0x10b426141b58eb6 0x13b40da43c78856 0x60008883036b 0x1d5c00082910f59) (w 0x13b41d48001836a 0x1c7a000c00101a6 0x2c441d785cd0232 0x6d613782d481a7)) (q (w 0x7ce16f81f30aba 0x1e5404dc1350135 0x150c58880d305c6 0xc6c48b812684df) (w 0xe4442889b30b86 0x8bc2738193043a 0x1f2c3e6873f1236 0x2c442a1826f0f7e))) (q (q (w 0x34e0698001070e 0xf6c64e41278236 0x34c00080bf137e 0xdd210ec2e1089a) (w 0x79459e81dd01f6 0x7f414981190696 0x8743c4870105ba 0x4d440140fb81a6)) (q (w 0x3ec069854c83bb 0xb740b381fc81f7 0x232c17684d3082e 0x20410687cd0d8a) (w 0x954226822f045a 0xa342e087bf0e0e 0x1efc15589d10692 0x34c09380fb0e0e)))))) (q (q (q (q (q (w 0x6fc0cd40fb8002 0x150c1d486fd0eb6 0x49e3ac8d8b01f6 0xeba10ec0810899) (w 0x3ec2a18127037e 0x6fc1c280b6837f 0x3ec000832d0082 0x3ec0a483ae837f)) (q (w 0x1f2137c1bf024e 0x1d242dd818705da 0x108438c804106c2 0x9bc5fc82e10002) (w 0x66a03ec0fb037e 0xd243df87070292 0x1f438387bf037e 0x327203ec0fb024e))) (q (q (w 0xc0412486bf0756 0x1e543cb8361045e 0x42a1832d0082 0x27f422441278ea6) (w 0x3c41aa81d90f56 0x49c50041498842 0x1f607d807d0f0e 0x1f207dc18503f9)) (q (w 0x10203ec001002e 0x30412a41278a16 0x1b4c2f983570106 0xdf41e883cf050a) (w 0x532060c7670002 0x1f43b380c1193a 0x2040a340c18002 0x1ec2a283a71006)))) (q (q (q (w 0x1f43b382b30182 0xca43b440c18002 0xeac1e883cf0be6 0x61610e83a6829b) (w 0x7ec127414d829a 0xd5c0418023008e 0xa1400c85f316d6 0xdf41e883cf00f6)) (q (w 0x327404740238002 0x3040a680230a8a 0x4159800100fa 0x1ee2a5807c8047) (w 0x8a410681a913c9 0x159432c8255045e 0xb0c154844d0b82 0x10e43898767051a))) (q (q (w 0xe3c00c40c188f2 0x57a0c3c00107a2 0x61c0c2415f826a 0x8c02080c1029a) (w 0x4159800100fa 0x30607787668047 0x26a0a6c0230751 0x30403e814d0a8a)) (q (w 0x7b420540238046 0xbda0a6c05f0183 0x10841e58b1f0486 0x52403d85451712) (w 0x8c210800100fa 0x52625c808680f7 0x1a3435c80830191 0x3520c2c0ef0be6))))) (q (q (q (q (w 0x52407781850182 0x1c6402083850a8a 0x4011807b0842 0x8e000801700fa) (w 0x1d3436981930129 0x1c0416e407b8ece 0xadc08d407d8f12 0x8c213816703fa)) (q (w 0xb84055409581a6 0x2ac6ce82568157 0x2034274828d0b82 0xb5204ac0d3012a) (w 0x2ae16f81bd06ce 0x252060c1350fed 0xfaa04ac001002e 0x34e14e857f10ee))) (q (q (w 0x331a077c0170001 0xfe20a4c001002e 0x5d42a181e51992 0x7f415b8b10830b) (w 0x61604a8b11030a 0x6140c3c5430d39 0x84c00641859622 0x29c41eb82cf07a6)) (q (w 0x1364037400d8612 0xeac04083a50a5a 0x1041b08ca1089a 0xebc08c8d37001a) (w 0x52404a854d0002 0x12da006c1851622 0x1b1410783db1772 0x1704040808304aa)))) (q (q (q (w 0x34dc20b828d089a 0x1c1c16e406f8f8a 0x1bc2a6419b8f7e 0x614006819b03fa) (w 0x3601180011622 0x26a037c05b018d 0x340a489f70a86 0x11541178c26830b)) (q (w 0x340c287591236 0x1d20d4cd9f030b 0x5344b141bf824a 0x40d481bf0082) (w 0x6140068149012a 0x1c1c3df8348812b 0x3bc00680950eb2 0x3ea04ac54b001b))) (q (q (w 0x8c04a842702ce 0x5262a2800c81df 0xf440b3c5f304a9 0x24420c2c28d0b82) (w 0x2041d284d90b9a 0x61407d844d1a6e 0x3bc00681490a96 0x4d43fe40ef8002)) (q (w 0xaec0c4874e81f7 0x56a03dc5f300f6 0x26403d80a5024a 0x17042b38149023e) (w 0x8c04a828d053a 0xea203dc0ef001a 0xde43be40a581de 0x102c020804707c2))))))))) (q (q (q (q (q (q (q (q (w 0x3540ad81ed029a 0x170408f80a5011e 0x1ec04a8149051a 0x3bc00680230002) (w 0x16ec0f6815a8003 0x4943b3400d8696 0x20c41f83a68047 0x1b1203dc0c50102)) (q (w 0x314040808302f6 0x29627687ba812b 0x1e409284ed0e79 0x22441b68001014a) (w 0x2024156807a814b 0x1d9c3e582c30aca 0x3be2a1888c80f7 0x8ac02d81090095))) (q (q (w 0x16ec15d840b18a6 0x17043f480790e92 0x41548561051a 0x47e09287448097) (w 0x1ec02580790229 0x40778543014a 0x40528425115e 0xe9c14a82ae8097)) (q (w 0x20404186c507b6 0x7f4212868880f7 0x402580a50336 0x3be000804c8097) (w 0x150c07782eb0169 0x1f1404a8758816b 0x18d405280b5063a 0xaa415585650cb2)))) (q (q (q (w 0x12e000804b0586 0xec446f836704cd 0x12e41a686c0812b 0x139c05580790e6a) (w 0x1d9c3b4875f0ea6 0x1994305875b0dfa 0x296000804b051a 0x12c05282e30199)) (q (w 0x1d9a052c04b0d6e 0x19cc04a40b583ba 0x117c1864095851a 0x126415d8511095a) (w 0x1e424787350972 0x139c04a8757055a 0x1d6c37e87690ebe 0x19942e08479084a))) (q (q (w 0x15940c840cd851a 0x1e404d40ef8586 0x405a80cd0137 0x29425f804b0d6e) (w 0xd9c0568510814b 0xa3419086490cca 0x1da43af845b09ce 0x2b637e87670ec6)) (q (w 0xb843cb88af01dd 0x2b409a84250ffa 0x1adc02580a50002 0x16840e640a58096) (w 0xd9c15c8260815b 0xaec05d85110472 0x2b40ca81c503da 0x18d455a84cf0072))))) (q (q (q (q (w 0xaac2e586650cb2 0x139c189828d0552 0x1da43af8637053a 0x1d6c37e87670ec2) (w 0x2b404d8802815b 0x26e000804b014a 0x2ee09d84a10901 0x29405681350135)) (q (w 0x2c2204dc0010096 0x26c35b40a5826a 0x26e1d1804b8096 0x198427a820d0189) (w 0x1594114822b0aba 0x2b615486590586 0xe52066c54b0095 0x7d40fc8c9f02b2))) (q (q (w 0x192408ac34b01df 0x1514025413b851a 0x1f8c09d87ee8097 0xccc23c87fd0e2a) (w 0x33402580010136 0x163410381108293 0x167c0f681f90b02 0x2438a87e3053a)) (q (w 0xd2c3b4822b0452 0x1fdc20c8b0103fe 0x1ff41548a510fde 0x402581490666) (w 0x1d9a004c0cd0136 0x40c0ed404b826a 0x9d4176897513ae 0x1040338b6b06a6)))) (q (q (q (w 0x128c25280f30342 0x79425c85d303f2 0x19642888299156a 0xd6c2e0866514a2) (w 0xc8414682a908b6 0x1d6c37e875f0ec6 0x334025813509ce 0xa22004c0090002)) (q (w 0x4b4000876700f2 0x424454404b9baa 0x49403c86248137 0xcca066c08d0f76) (w 0x151419e4111822a 0x46ea804b019a 0xc0c1b889fe8097 0x9b41ad87550d5e))) (q (q (w 0x1da43b3875b0812 0x1d7c2a18763025a 0x33600480010ed2 0x45617080170f29) (w 0x1fec08a85450f95 0x1b1208ac8030a86 0x108a096c4831196 0xec1ea8607092e)) (q (w 0x1e43a741498612 0x1040d2852d00be 0xf1404084090292 0x45404185430daa) (w 0x240258081019a 0x1c4435f41498002 0x1b3c65082e106b6 0xec465830f0756)))))) (q (q (q (q (q (w 0xdbc2dd414d8612 0x79413f81fd0d86 0x17c0d6831f10ba 0xe7c29682bd008e) (w 0x53402083610482 0x182c2e08083070e 0xb0c2b2828d0cca 0x33408a829d0b3e)) (q (w 0x4004804b0102 0x5c3c3414d8292 0x42a287c300f6 0x4b400483090082) (w 0x3340a680810106 0x9c203dc04b0102 0xabc3cb82a10cce 0x10420f86b101c2))) (q (q (w 0xec1768307052a 0x1f341e883a5074e 0x1ec3f786d51612 0x45416185f50292) (w 0x402580cd0106 0x12e22680810012 0x1eea03dc1e50af9 0x20e02587670abe)) (q (w 0x1e419e854b0ba1 0x38670681fc819b 0x17843ad86fd05ba 0x33609a80bf019a) (w 0x113203dc07b08a9 0x40258083019a 0x3140928624819b 0x20c06682c30aca)))) (q (q (q (w 0x33611c83328107 0xcf42a58e050981 0x1d843af876700f2 0x1594062828d0c92) (w 0x20c02580010586 0x73a041c04b026a 0x155208ac1d108fa 0x16c13282690136)) (q (w 0x3aa04dc08b022a 0x3ae1d888df06b6 0xaec11c809b0899 0x1d5c39a84b9156a) (w 0x1d6c37e87670ebe 0xa342e082a90ac2 0x24041804b0002 0x189404685e28137))) (q (q (w 0xa342e0809b028e 0x6ca041c0830096 0x19c3ac85d307a2 0x1d9c01d833f00f2) (w 0x17432a80028077 0x17041c380b7005e 0x20401d8041051a 0x24041804b0a3a)) (q (w 0x159406280010dfa 0xe02581350586 0x20c017c5cd067d 0x11f201dc0810012) (w 0x158411c803503a2 0x17c154845513ba 0x24025803b0082 0x1d7c3b386fd0eb6))))) (q (q (q (q (w 0xc25c87350002 0x1aea01dc0c9006b 0xa9c19d87a307b2 0xd6c1bc82730eb2) (w 0x11c027877d0d2e 0x438c84230076 0x1cd4041804b0012 0x102004c0030972)) (q (w 0x1cd401a80090706 0xe02581350006 0x261398a4b04e1 0x280401ac5470005) (w 0x1d2411783408077 0x12e26087fd0ec6 0x17605681230695 0x1c52041c2ff0fdd))) (q (q (w 0x3a4076870d0662 0x112c19586a08137 0x162056c35b06fe 0xb401981af08ba) (w 0x294410a84d3099e 0xa742b382a90cb2 0xb9c123402d808e 0xbf41df831680b3)) (q (w 0x83c18c810f148e 0x5cc29c84d30176 0x158433981930832 0xaac31a82a90cb2) (w 0x2343d787050112 0x3ac3f74089851a 0xad4650408d8f66 0x15541ad80ad17ce)))) (q (q (q (w 0x99421781af005a 0xb2420c8155099e 0x196452883410326 0x324027805b0552) (w 0x2040178126805b 0x86413e402f889a 0x2b602f805b00aa 0x2205dc3390ebd)) (q (w 0x9c4140827301a2 0x32657284fb0013 0x1d5c0ce88df0ed1 0x9041e040d18eb2) (w 0x2452074c2c30c22 0x3b639f8ca10a8e 0x9dc30d841d096d 0x9041698263059a))) (q (q (w 0x43e161861106c2 0x7f208ac10b02dd 0xa3c3de40af815e 0x53c0fe41238d62) (w 0x51e0bc81fc825b 0x7f20a4c17f03f9 0x4640fe414b8296 0x9e01381fc8233)) (q (w 0x7f2015c02b03f9 0x5a4368414d92ce 0x5660b48c32829f 0x7f20adc58503f9) (w 0x34f40fe417392ca 0x5ee67b81fc82f3 0x7f20bfc92903f9 0x163c0fe418584f6))))))) (q (q (q (q (q (q (w 0x6464a081fc8313 0x7f20cdc8bf03f9 0x13e40fe41418282 0x6860d881fc833b) (w 0x7f20d2cd3903f9 0xe340fe41998332 0x6b60b485f88353 0xa5a089c11303f9)) (q (w 0x19040fe41af82d2 0x9601281fc8363 0x7f207fc0ff03f9 0x141c0fe41b387ee) (w 0x5de0bb81fc837f 0x7f20e8c4e303f9 0xf7c0fe417582ea 0x50e0a181fc83b7))) (q (q (w 0x7f2010c02103f9 0x5a420940b18162 0x4be09781fc82d3 0x66a050c0a103f9) (w 0xc1a8415782ae 0x7d606d891c8337 0xba4369834b13c6 0x58c0cd81250ece)) (q (w 0x17120fec54302c7 0xdcc00440a98152 0x2be0e280ae8013 0x151409281fd0169) (w 0x7f6092876703ba 0x1c2c4f441ff8a82 0x2ec0c9822b022a 0xccc442834b0356)))) (q (q (q (w 0xa742cf828d0b82 0x133a103c2a90cb2 0x1bc2106c42f0852 0x41a107c70f05ba) (w 0x4d46d64107826a 0x81a109c29d0afe 0x19641068505026a 0x36b210ac1930552)) (q (w 0x4d414e857f03fe 0x7fc083888f002e 0x276437b4219911e 0x7f42a482188487) (w 0x92c35840af815e 0x4d419c87ee8433 0x2be0ff80af0176 0x17dc0f5805302f9))) (q (q (w 0x8da091c1230d62 0x7d42f986d5008a 0x1f343de82f50246 0x2ba022c7690326) (w 0x862057c1fd0a8e 0xd8410b4123826a 0x37606e81b282fb 0x6be21081af01e1)) (q (w 0x6ce11584a90739 0xa34199864905ce 0x79c3fd87df0e26 0x1d9c3e5834b03d2) (w 0x147421c8479024a 0x7fe2a280af0a86 0x2d60ff81250169 0x79c11941ff8a82))))) (q (q (q (q (w 0x85e1a58333110a 0x4d40c9820d0e2a 0xa3415485c10cb2 0x2234282843908f2) (w 0x7fc05a80af0d6e 0xe720ffc0b50a8e 0x15240ff42198932 0x10840ce41ff816a)) (q (w 0xd74128839c833b 0x8d411c81e90c92 0xccc1a5828d11be 0x1bf43b187690eae) (w 0x2d42a085050872 0x8a40d94233815e 0xccc1a5888505ce 0x170438a87e30ffa))) (q (q (w 0x8cc09a828d0c92 0x6740d780410d6e 0x141421c8479002e 0x71405780b50a82) (w 0x46e08d80af83fe 0x2d408d8541020d 0x151c05a8549015e 0x15040cd40af816a)) (q (w 0x5c01d89d2816b 0xb40448dd48237 0xb6057809b038a 0xb4044c83d0119) (w 0x1f342ce87ac805b 0x2340168126811b 0x159c0e280c10096 0x64c08d80af053a)))) (q (q (q (w 0x2d40c780b5111e 0x33a40d8402d911e 0x1fb2025c1c50052 0x12c500408d823e) (w 0x12e2a2802d805a 0x2d60208b8d0485 0x3605781c50019 0xb6025802d0a92)) (q (w 0x170415d811d0681 0x64c14e8567051a 0x2ee05d802c8097 0x19640c9820d040d) (w 0x494154802d0176 0x192c2a0808c8237 0x167c0e280bb0236 0x23628e802d053a))) (q (q (w 0x17040e282150131 0x23401680af051a 0x192c04140998176 0x2ec04c8193027a) (w 0xa742cf802d011a 0x20e2a08022805b 0xecc11681db0da5 0x714000804b13c6)) (q (w 0x1504000c34b03da 0x23aa025c02d0106 0x1d8c36e83eb10ee 0x20e14e857f005a) (w 0x2d2046c03b031d 0xa342e0808d10ee 0x20c025829d0afe 0x20c0008549005a)))))) (q (q (q (q (q (w 0x15240114083805a 0x4d403b4023911e 0x23643b810680ef 0x1dc00b81350089) (w 0xb4046804101f6 0x11601180830096 0x8c02285490001 0x150425c4001805a)) (q (w 0x11614685c104ae 0x12e24d82390739 0x4940f380450ed2 0x1d843b182570666) (w 0xb421c81c50dfa 0x2bc14686490b82 0x71426a8622808b 0x85a03bc28d0b82))) (q (q (w 0x64c106828d0b82 0x167c1b482a90cb2 0x1dc28288a3053a 0x147414e859f0872) (w 0x1140578001005a 0xb445180c0805b 0x2bc14e859f008a 0x19241ce40018002)) (q (w 0xccc14681e70472 0x3282016c1250696 0x7a4339830d048e 0xd2c199828d05ce) (w 0x58a022c49b024a 0x1c646d640778a82 0x15fc2118001038a 0x2bc03b80bf053a)))) (q (q (q (w 0x4d414e857f07d6 0x36c0b340018046 0x170401181570246 0x4041c6f7051a) (w 0x1dc3fe8d9b00ee 0xea000c023026a 0x1dc041800101a6 0x4d403b87fd1b36)) (q (w 0x1dc011869d0046 0x4d42cf8e088003 0x1dc011803b853a 0x1514000c001015e) (w 0x60008549001a 0x363fa84d50ecd 0x200a011c13910fd 0x2abc0b840779412))) (q (q (w 0x42a381fc8107 0xde16080368003 0x1b6c37a80790dcd 0x2552046c0030002) (w 0xba400c40998002 0x2be00085708033 0x1a40fd8cc11059 0x640fa80b10d42)) (q (w 0x1d643e387cb1032 0x6604680af009a 0x2bc026c0031835 0x2d640b8172811b) (w 0x640268029011a 0x17fc10883fc8033 0x18d415486590586 0x62026c2f50556))))) (q (q (q (q (w 0x1064060408d8a82 0x375402e807a8177 0x294404d81350fc6 0x1304075405d8552) (w 0x17203dc7b70ffa 0x1ec044805d8176 0x223c28280170d3a 0x640708099011a)) (q (w 0x1edc02e87b280f7 0xb6414a8671002e 0x223c16185ff0a0a 0x640708099011a) (w 0x63c015807b0082 0x23a02ec08d111e 0x14d203dc0690162 0x2c4c0238063026a))) (q (q (w 0xb6414a867f10f2 0x17d431a807b0082 0xa416182ab111e 0x17400b80e10a82) (w 0x237a02ec0990032 0x1d5c24d83b100b2 0x1d843b187690eb2 0x16614686730eb6)) (q (w 0x16203dc1430341 0x141407080170426 0x16600c805d0a82 0xf9c0214089815e) (w 0x76426f80e509ee 0x5840a480b900c6 0x7c00982a51626 0xb6443c817f00f6)))) (q (q (q (w 0x5c07084230f26 0x16401480890a82 0x2d2009c01900ba 0x4e00980990056) (w 0xa742e585450485 0x6600980030dba 0x6600c85490025 0xe0200fc5450025)) (q (w 0x7c047404381be 0x4e009801901ba 0x400980350db5 0x1e400cc0010ae2) (w 0xc65a80030dea 0x7e00985470026 0xc743d6804d0f89 0xa5443c800b0eb2))) (q (q (w 0x5c05e804105b2 0x6400980e10a96 0x4c2a3801f0052 0x4040c0807a806b) (w 0x392026c0130312 0x1a42b580d70162 0x5c02684f30052 0x4c07084230a96)) (q (w 0x7e00c8035003e 0x53201ac0190352 0xd421386851716 0xd600c801f0232) (w 0x134097820100d9 0xd405081750056 0x4e00f80190026 0x7c00980290169)))))))) (q (q (q (q (q (q (w 0x4ec19940138032 0x1b5c37486ed026a 0xc37886f50dba 0x7e09a81108033) (w 0x6623c8df10031 0x439a84d50e8d 0x1bba01ac0190026 0xc36e804d89aa)) (q (w 0x1f9a02cc0190026 0x1f4c3b087f1003e 0x167c1b4828d0c92 0xe8200fc7f5053a) (w 0x167c45183bb00c6 0xd400f8059053a 0x7c200cc0130032 0xa342e086dd13b2))) (q (q (w 0x2bc00fc0030032 0x1d9c03c82b0806b 0xdda02cc0350032 0x61c03c800b0122) (w 0x7c01a80590032 0xe62005c0190a96 0x133c28484c3057e 0x82c30e86450836)) (q (w 0x167c32c815d0aba 0x8ac0fc85c10c92 0xa3414e82a90452 0x285400cc3330696) (w 0x1b5c37484791692 0x1bd436e80130872 0x1b9200fc0030016 0x7c37b88df002e)))) (q (q (q (w 0x2c37a86e703c6 0x6430f401f8006 0x1b5c37484791692 0x2c21c86f50dba) (w 0x7e00f80030026 0x21bc03f8295113d 0x13201ac13d050e 0xc00986dd003e)) (q (w 0xa00fcdf10007 0x6f2000c0010ae2 0xd2c19983ad0382 0x167c1b482bd0f6a) (w 0x19941cf84d5053a 0x4c447828d01d2 0x2c0f18017003e 0x1ed451587f6809b))) (q (q (w 0xf0a02cc1e30ec2 0xa432682db008e 0x167c31a80350082 0xa7415580d10bea) (w 0x1342a180590586 0x2c00f801303c6 0xc9c00680170006 0x732006c01f0026)) (q (w 0x1da43ab85371362 0x10a00fc6fd0eb6 0x62014c6ab0052 0x6609a87150fc6) (w 0x8bc0fd836511f1 0x643fe872d0052 0x21dc00b8041003e 0x151423c84390026))))) (q (q (q (q (w 0x4001800b001a 0x4200cc00d0a96 0x340058019081a 0x7946d785d28017) (w 0xec0ef834b0206 0x342a2800b0026 0x772000c0030002 0x43b3800d0a8a)) (q (w 0x12a001c5470003 0xda416e400b8356 0x29435b400d878e 0xc0008541111e) (w 0x2804000c0010a92 0x460008c668007 0xc008800102bd 0x4409a818305ca))) (q (q (w 0x105c33540038006 0x27dc4ec8bca8023 0x150c14685c10d6e 0xc2a580010006) (w 0x245446f874e8003 0x4e10480008007 0x200cc2e11235 0xcd42dd401f804a)) (q (w 0x9614685c104ae 0x2014c14b0001 0x28c000403582a2 0x10e04e80008077) (w 0x2025c0970001 0x88c000404d843e 0x176110800080b3 0x65a034c2250001)))) (q (q (q (w 0x4c0ca407b8026 0x226009813e80ff 0x2046c19f0001 0x19ec000408f926a) (w 0x25e0a780008123 0x204cc15b0001 0x1cc4000409b9a4e 0x2863998000813b)) (q (w 0x2051c73b0001 0x146400040a58712 0x2c60bc8000815f 0x205ac1910001) (w 0x1e9c00040b99c76 0x2f663e80008177 0x205fcddd0001 0x50400040c18f52))) (q (q (w 0x34e291800081a3 0x2061c0c30001 0x155c00040d7847e 0x3860cc800081bb) (w 0x2072c12b0001 0x6b400040e98ade 0x41e089800081f7 0x202bc0570001)) (q (w 0x3fc00041118f92 0x44e009830a81ff 0x208dc1bf0001 0x3034000411d8a06) (w 0x48e0bb8000823f 0x2095c1d10001 0xcdc00040218042 0x1460288000825f)))))) (q (q (q (q (q (w 0x209ac16d0001 0x3c00040fd81fa 0x3e00980648003 0xc4019863d09a5) (w 0x346c266401380aa 0x1fb2018c63d0e9e 0x14fc02640338802 0x4e6014811c80cb)) (q (w 0x7c500413b8076 0x1cf43ed8738827b 0x494401413f8e8a 0x4943dd41418e9e) (w 0x46c04080ea8287 0x150c0a081270286 0x2542e583968287 0x1d3439e829d11be))) (q (q (w 0x12fc0a081430e82 0x4f4292854308f2 0x4f42a384c50276 0x50e2a1813c8283) (w 0x10640558be7155d 0x1ecc3da87bd0576 0x1e143dd87050f5e 0x182c14e85cb0e7a)) (q (w 0x52e1638861051a 0x177c03782fb001d 0x29dc3ca87f50066 0x18e414e857f024a) (w 0x222019c14b058e 0x2ac1f981550b2a 0x1ce43a78d1b027e 0xcc3a087470e9a)))) (q (q (q (w 0x18e4146860b0296 0x2f9c3604033858e 0x1bdc370897f0156 0x1b5c37486ed0dea) (w 0xa3430580330db6 0x4ec0a182c710c2 0x22a2019c141003e 0x169c02a810900f6)) (q (w 0x2ac55a80b7155e 0x1ebc3d987bd0576 0x172c3c287bb0e0a 0xa34305829d1652) (w 0xc5410281b880ab 0x1bc16f8ca50bbe 0x29dc3ca87f511be 0x4943ef87131006))) (q (q (w 0x17fc14e857f00aa 0xd8405940558586 0xb7c46f855b158e 0x1cf439c874f0536) (w 0x1543a087470e9a 0x90416f82d080ab 0x1b8406580e31942 0x1ba437a86e51892)) (q (w 0x182c2ff803300aa 0x4ec0a1828d0586 0x151c2628141003e 0x1e4095401f827a) (w 0x27f450280508067 0x6142a64055884a 0x41c05089fd01ae 0x7c09680550182))))) (q (q (q (w 0xce014803280ab 0x2c0413a802b05b5 0x12b2015c2c710c2 0x168c0db83b7093e) (w 0x133c17982fb00fe 0x1f342738ab50626 0xa742e581c50a86 0x1eb43df82a90cb2)) (q (w 0xac068831d0f8a 0xcc3e187cb063a 0xae00f813b00aa 0x4dc369804b0239) (w 0x1e543fa87db05f2 0x17fc37a87ed0f76 0x1e416386390586 0xac02a801f0276))) (q (w 0x3c13c86508067 0xc746a887870ab6 0x1b9c3e187ad0f8a 0xac16386390066) (w 0x7c13b00aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131955824672880),(1,623996741465752980962195234870),(2,1950113617387208735),(4,7933032308978427805810),(5,7464236255425580095622086169927714),(6,1657490696711823391),(7,9150621011630139269166),(8,1666456668710264914),(9,916146359717950851494646571027),(11,1794255),(12,9150593966939610669113),(13,1085494518957351078),(14,55009703870686927526289433),(15,1035951071812632622),(16,14429708334),(17,11142315362309238022189),(18,136355549806774),(19,10671480878),(20,1400878),(22,4612194984565754224674),(23,120404174102559),(24,7505115550092952816780514607906870),(26,1925291),(27,32946918352193784280997894),(29,1794203),(30,1080963976328511545),(31,13892845727),(32,1753174),(33,1302683),(34,309519468376650186456838889506),(36,3758350362),(37,1286299),(38,12617924778),(40,129202952192046),(42,9150643532931240542254),(43,139103993389170),(44,12617859226),(46,12617924762),(48,25993897523210070901538822),(50,1458346),(52,11946770586),(56,132501755330590),(58,986406528108871734),(59,1441290435867672631),(60,126456119107681),(62,113254932537375),(65,309518863618569955962345816098),(66,12684812319),(67,3758350358),(70,12282388594),(71,1540274),(72,100616455241842),(73,9150643533480057020530),(74,309521584107537497797025341531),(75,8486331036854419079215),(76,129203757498414),(77,15772377298),(78,134155586691186),(79,9298276030116714438770),(80,103366375325810),(81,101167352037490),(82,15772467419),(83,511825889608668849076150633836966855770166),(84,97020761649607368019206182),(85,123323420671536547930841167),(86,2878011861311085076503),(87,1135031363327942770),(88,1022418831782789166),(90,10671538222),(91,253974),(92,10402119708),(93,12617965682),(94,12617777311),(95,15772434634),(96,100616723710066),(97,12281856078),(98,19193389082),(99,19193389078),(100,76473229078271665967931506),(102,1024045),(103,65289927034732198289334346),(105,15772123295),(106,123707273224246),(108,30790016819225),(110,249),(112,8892154900677513232430),(113,856725236946700783730016108570),(114,100615649935474),(116,132506923581613),(117,7932662954980949614618),(118,8892339567504493609014),(119,61147003124512628533347503399548428322),(120,1058472920454709362),(121,14905419600110310195234),(124,8855473106452396498983),(125,1035928529676419119),(126,138550747037810),(127,1302574),(128,12081004712),(135,20771641887984023778770390331337334826),(136,129207314604146),(137,1992482575181083197446),(138,166033168457775),(140,127005875298350),(141,15771844654),(143,12148097178),(145,139100502769710),(146,991287),(147,14361747487),(148,100060860112927),(150,15771983918),(151,100616723734642),(152,1040455771018895529),(153,9298240006267967348906),(154,1135039063265173618),(156,1261614),(162,9150666050928169631791),(163,96768433111086),(164,93469629595694),(169,11476107311),(172,8523413693780991590447),(178,8855473083357954695207),(180,71032915266509249379713071),(189,74962256293718160435380270),(190,299616249887962151446268010574),(191,87971601793070),(192,132503030833198),(198,23018594326),(209,30239120154649),(210,1040432681274720302),(218,123323420671525002857250841),(221,1035911480870297624),(222,224307083640908),(234,1558296054712647754),(235,1540279456911376406),(239,385062),(247,16712073422),(249,58488567363354082089614506812867100697),(251,335897),(257,3800466176182080233497),(262,203417369485362),(263,1080950779504525359),(268,7464513553994379998260925821190178),(269,183623744045126),(270,1269791),(280,4026785814),(286,25841073643542),(288,1585333595798208599),(290,1024029),(293,450585),(297,563016481593032760),(301,14942272545964605792262),(302,19194404895),(303,930968390707639553604299948108),(309,463901001343246358),(312,14228750536),(321,1035914779405180958),(325,238056548720663),(326,413),(329,136353267761230),(334,432),(335,3911160149773885472843),(337,15052993577442018517068),(340,420),(341,416),(346,9298276029017134923869),(349,175929981108279),(353,428),(354,129207784546474),(355,424),(363,74961333740304307300278302),(366,54978735783967),(375,127005875372078),(376,522480784801194034),(382,12470404365078758055954),(386,1035927980456927262),(388,120410953375858),(390,37782621648672198859489314),(392,517972787932479526),(401,563013732679770189),(402,124259109585010),(404,563016481593065532),(409,60),(412,6912663599),(417,9150593966938469425174),(418,25841342079002),(419,12987070844371909402653),(421,56),(428,131953610391664),(431,563016480385097815),(433,1950215881095503903),(436,20267261987),(437,963870386419859479),(445,5030631862445970836595770831593519),(453,3691307031),(457,25841342078998),(459,175929981575257),(461,391843957598109727),(473,1116992773749678110),(478,8855256894083166822423),(484,8264961083723387428887),(528,129208120270962),(529,15705358563),(530,15436898419),(531,15705333875),(549,8043600154838469697559),(550,253978),(553,63779392602162),(554,491576),(561,1621357445551800360),(570,7896026205551489122335),(586,7626800098753644282063944331755574),(595,7505070978810781734718419558088734),(600,1085496717980573866),(605,124258908258418),(622,134155586650226),(637,1139534964968824946),(640,8486511180284925698087),(645,5838921759),(658,136351656951838),(664,3758481450),(669,8855446079355061403737),(671,189),(686,15089887040847405711394),(689,70730646661362233630933022),(690,3514655),(694,70730241089731879131857010),(696,12215115830),(698,3383583),(703,3547423),(712,185),(716,1116992773615460380),(719,3547439),(727,66524144721942),(730,1139539912234213546),(731,74961887138102021258993686),(733,1117024661197946937),(735,1062978720179241074),(741,3547457),(747,10552465451750861160479),(754,136349642842136),(756,3187027),(758,74962256289203563610775630),(759,9298140911124588765262),(767,3514715),(772,1116979579207491614),(776,3514721),(784,9298275992726473170974),(798,8634112154473641828406),(810,21475860509),(812,3449203),(869,1135007721881223229),(917,138553498501233),(976,1099007517198532722),(981,1058473471284396146),(1029,1117015866715603057),(1042,3547192),(1043,2351160),(1083,15503909071),(1084,1695899),(1085,30239120105494),(1087,1360143716006092842),(1093,113261912268854),(1109,127008023109791),(1121,3481935),(1130,123159128227894),(1135,68725987041368),(1138,3481903),(1140,3758481446),(1146,69521499588903459315114023),(1162,9150593984536427307062),(1163,3416445),(1194,131956429209654),(1201,1080987069697146934),(1208,1135035759427665981),(1225,3481969),(1233,56628607377455),(1251,1008893185533534238),(1257,1080987069696950302),(1263,21476384824),(1267,1080977170870575134),(1272,1080977172481187894),(1274,30239925411862),(1278,15772434587),(1280,16107962574),(1282,15772434575),(1290,139098825031710),(1294,131956429406286),(1306,131955221053470),(1320,3449191),(1367,15089999657227509891106),(1370,175930250043445),(1390,1040449725517127830),(1393,13825916982),(1395,20268277807),(1428,3547447),(1431,136351656902713),(1437,15772434639),(1444,1058472916629209118),(1452,114852565094406983399596124),(1459,544997684231733304),(1478,157236001693727),(1480,1135043461982617789),(1504,1711543788650594357),(1554,571996609764109550677930729494),(1572,9298140884736309698590),(1613,1135039057962598461),(1616,6510313560),(1625,131951999180830),(1626,132501755133982),(1628,123617277286604795088936994),(1630,1040455772025569327),(1633,1117015867252736089),(1663,968375087236792473),(1677,9150404784419448447030),(1700,8486430115490425069607),(1713,1035926881885814886),(1715,9150620988537844391975),(1742,1117005969499996217),(1784,15772278943),(1786,355810211635912726),(1787,5301854230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc9405d81231721 0x108c007808d013a 0x3e06e801f00aa 0x3a00fcb2f0695) (w 0x2e4426e400f81fe 0xce2a2800e8057 0x4e4040844d0a49 0xae015804c80ab)) (q (w 0x136007854900a9 0xef424a80530bc9 0x1be14686650082 0x1d2203dc0df02fd) (w 0x277c02e407f892a 0x1bc03f81cf0316 0x2ca4332807b165e 0x8414e828d0b96))) (q (q (w 0x3c2a5804d001e 0x84021804c8043 0x2812010c00f0a92 0x8402880c1084a) (w 0x14fc050404d825a 0x4b401089fd084a 0xa4032404d809a 0x176310856280a3)) (q (w 0x62c02e821d0271 0x146026803300a2 0x14404683250055 0x13421180210066) (w 0x3e00785490052 0x522015c02900d1 0xac05a802703b2 0x10c00780210052)))) (q (q (q (w 0x4c4177400f801e 0x46c213402182f6 0x5400780550042 0x8408c84270132) (w 0x28a00ac00f00aa 0x15408c80150b22 0x2c400d4015801e 0x51c0708181034a)) (q (w 0x15400a81190052 0xee4071400f801e 0x5637b86e50d66 0x4e200dc1ef001d) (w 0x3c2a3801b10f2 0x2394573400f81fe 0xce43f6401b858e 0x9e32980ee8043))) (q (q (w 0x7b447482e51a91 0x45436d4029801e 0x1924006402b8dda 0x3616388e5051a) (w 0xce37d874105b9 0xb1c472800d0055 0x343eb820e801b 0x150c015c00f001b)) (q (w 0x14619c800e809b 0xaec09080830a21 0x1fbc6b184e703da 0x14438587cf0fda) (w 0x12fc14685c10cca 0x109401580e9009a 0x1d0416e86da80ab 0x3c02a805d8df6))))) (q (q (q (q (w 0x17a412d82fc80ab 0xc5423186290c5e 0x72c129851108a6 0xa3433281050392) (w 0x4c0b7805b09ce 0x159405b8b8d018a 0x196416388e50586 0x1fb43f7870b0552)) (q (w 0xa0c25f800f00a2 0xdc2944013801e 0xe408981a70652 0x4340038310806f) (w 0x159405b80c5006e 0x196426786730586 0x346c3a3828d0552 0xc43a7863d0e9a))) (q (q (w 0x1bec3a087450db6 0x15415486590026 0x151c026802b001e 0x6c08f40078056) (w 0x159412e800f000e 0x1e00783050586 0x3a009c159001d 0x83416e402b83be)) (q (w 0xaa432c802b0396 0x2dc14e859f06d2 0xe2c0b7402b801e 0xac2a085248063) (w 0xc2015c00f00ba 0x3c14e80b70b3e 0xde43b80068063 0x14942a380311469)))) (q (q (q (w 0xd6c06740318062 0xad43e5829b1942 0x72c0b740398f76 0x2b7420b82ed09a6) (w 0x11c02f80410026 0xaa405b859f0cb2 0x1c018800f053a 0x3cc02d825a8027)) (q (w 0x14600b8030809b 0x14840b781c705e1 0x172c01682550696 0x144372829d0b3e) (w 0x3c37888770dc6 0x1bdc36b80310872 0x15600980070056 0x1c2018c0370061))) (q (q (w 0xac37b86e706be 0x1b9401886e300aa 0x1542a5801300a2 0x752018cae30027) (w 0xbd4173835d053e 0x5c39e83b111be 0xb0c2ff82cb0e82 0x1c01888770082)) (q (w 0x11e401580130e9e 0x35432a86b8806f 0x172c01b873f00a3 0xac009874f053a) (w 0x11841868240806f 0x95c19984c30016 0xa742e582c30c22 0x1cfc24d828d0c92)))))) (q (q (q (q (q (w 0x1d243a086fb0872 0x1d1c3a788770082 0xa742e5803700a2 0xc4015874f0e92) (w 0x90201bc013000e 0x10439f8915014e 0x182c332854b0e9a 0xdc25f8547051a)) (q (w 0x4c3a7803110ee 0x1e00384390056 0x4e14e828b1bed 0xd8a015caaf0369) (w 0x192400540318afe 0x2e146834b0666 0x3c003801300f9 0x115201bca350027))) (q (q (w 0x184416f81f30056 0x151c01b402b8586 0x1562a1803680a3 0x152c2ae80ab0dcd) (w 0xccc1a5823903f2 0x172c02a86f7156a 0xdc161829d0c22 0x1bd437086e90dae)) (q (w 0xa72009c01300a2 0xde00780318062 0x10ac21684c30fad 0x1a02ac2dd00a3) (w 0x109459d405b806e 0xa34324805480bb 0xa742cf800f06d2 0x19643b801280ab)))) (q (q (q (w 0x23c17a80111675 0x5c32c82270dca 0x19437182a90666 0x4c02e801300b6) (w 0x150400586f68023 0x6f202ec6d70a0a 0x2d645578323076a 0x1b9c2a286f70c42)) (q (w 0x17437a81f902fa 0xccc33980170dca 0x194371828d0696 0x1ba436b82cb0de2) (w 0x4c21c805b0dde 0x1a62a3805d8022 0x5c372817d1969 0x19437180690dea))) (q (q (w 0x4c165843900ba 0x78202ec05b0dd2 0x5bc08180dd05ae 0x62c047406583ca) (w 0x1943718017094e 0x167c1a58333044e 0x1741548659053a 0x4c007805b0022)) (q (w 0x6c02c4007800e 0x641a54011844e 0x4419940138526 0x1e0038043001e) (w 0xa742cf80f902dd 0x6629f80d28023 0x16ea00dc549003d 0x166149834b05ca))))) (q (q (q (q (w 0x3c21082851979 0x1ac078405b800e 0x1504007814500bb 0x6340eb4065800e) (w 0x10845a48cbd04ea 0x1a60208007001e 0x1bc43a481650735 0x2cbc1bd85ed05c2)) (q (w 0x1041b58cc300d2 0x150c2a0800f00ca 0x1c02b40658a8a 0x4dc04080c080af) (w 0x30c4e385310092 0x2ea024c00f000e 0x12430480fb010a 0x1fa2024c007001e))) (q (q (w 0x1f1c35587a50406 0x30c02480010de2 0x2040724049800e 0x1c06380c5008e) (w 0x15c2a2804880d7 0x1262a080650a86 0x6ac4c982190b7d 0x15ec073813702aa)) (q (w 0x31c6fa83930462 0x1960078439000e 0x1be34d81eb0e71 0x11d403780650079) (w 0x1c02e836b1692 0x1a201ec5050a8e 0x1741b5803d1986 0x21c5a4403d800e)))) (q (q (q (w 0x15245978071800e 0x1c02e836b007a 0x175c47a88e8807b 0x274c12b85c10aea) (w 0x1c000800f007a 0x1ee094800e80bb 0x7ac36d407d80de 0x17403e807f8d1e)) (q (w 0x13e02781ba80bb 0x74225407d801e 0x1f439f869500ea 0x68a00ec087000e) (w 0x7434d87391a92 0x268c376401d801e 0x76007801d0db6 0x17400e8547165d))) (q (q (w 0x9ac376401d807a 0x3c043868f0db6 0x1bc6fb807e80bb 0xf400e836b00ba) (w 0x12c4080401b8036 0xd408b81c30266 0x27405780a30176 0x1aa00ec0070842)) (q (w 0x4dc097403d904e 0x40c126816b00bb 0x28c05d80f701ea 0x1d60078007012e) (w 0x239403a81e50079 0x7401ec06b0af6 0x151c03c86f480eb 0x1c06182e10de2))))))) (q (q (q (q (q (q (w 0x6c03a86e7003a 0xb9406140798092 0x1c2a586f100fb 0x1e4024801d007a) (w 0x1bc06c401b8036 0x7603d869b0e72 0xf6347824b0db5 0x271c50a401d803a)) (q (w 0x159403580070186 0xaa024c01d0586 0x7dc02486f7019a 0x1b5c374868f0dce) (w 0x30c161856500d6 0x2ea015c01d000e 0x1f40004049844e 0xac00e80070a96))) (q (q (w 0x1c03680e480d7 0x1be01b801c80db 0x12c2a2803b0029 0x20403782c30bfe) (w 0x74015806b00da 0xc2404d40158036 0x6600c80148037 0x21ea00ec0070269)) (q (w 0xb84350873f0a02 0xb841e4402b801e 0x2015c3590056 0xee50e800705ca) (w 0x1c1c3e2800b0f99 0x1e5c005878e80d7 0x1ae03582e10e02 0xd6403584390055)))) (q (q (q (w 0x10400c85050a82 0x1143c7402b8076 0x1e2438087870f2e 0x15041ac85710056) (w 0x7c00c8015000e 0x152400cc01f0a8e 0x6600c854b00b2 0x89c02181530181)) (q (w 0x1c00c80150176 0x108459d4015801e 0x21dc00a4019800e 0xdac05b803c8057) (w 0x5416580c30056 0x13c019402b800e 0xb2c06180b7001e 0xf40158015000e))) (q (q (w 0x1c00a82cb0186 0x137428b87aa8057 0x27d443d818b0206 0x1eda01dc0070842) (w 0x14ec3e387fd11be 0xee029803a807b 0x128c0f48aaf0545 0xb41a5833311be)) (q (w 0x1a4435886a10d3e 0x5c01e803b0d46 0x1042a385410872 0x1aac00586a8805b) (w 0xb412586910d62 0x15242a085050872 0xac2b888ab0a8e 0x1c00a82cb0186))))) (q (q (q (q (w 0xb2c061801e8017 0x2e00a800b000e 0x1c16580c30021 0x152400a800b001e) (w 0xb2c061801f0a8e 0x8f2005c007002a 0x1c00d40119a92 0x1b9c280823c802b)) (q (w 0x4617080108037 0x1e440b2805f1be9 0x37d200fc00f0de2 0x21c6ce81ed1ace) (w 0xae020800f00be 0x1bc437a836116cd 0xb61d986e70dda 0x6a00ec5410039))) (q (q (w 0x3c02f801f0022 0x7400a89630082 0x15c2a6401193a6 0x258c015802c8037) (w 0x4400d80150082 0xd840344011802e 0x17c6fb87948037 0x9d42fb81d6803f)) (q (w 0x7b41b08c25104a 0x10842a3801f00be 0x2d2402f8343000e 0x151c00a8041000e) (w 0x5c05288d50022 0x32008c0070222 0xb12006c00f003a 0x13ec02d8271006a)))) (q (q (q (w 0x19200ac0070842 0x17c0388d9d03da 0x10400c80071692 0x3400c8963002a) (w 0x16ec02f80708033 0x5402080190e92 0x560038b49001a 0x3c0b480130001)) (q (w 0x2d240938013800e 0x1cf200cc00d000e 0x4c00c873f0006 0xe008800d002a) (w 0x16bc009c5b7001d 0x66014880a802b 0x166c52880ad088d 0x1fb43898d6710fe))) (q (q (w 0x7b4298401d8596 0x105c2da8137003a 0x11c00c80c90012 0x340058007002a) (w 0x4a00ac00f0006 0x10402f85af00be 0x4e0068003002a 0x1404380270461)) (q (w 0x1bec007851d08f2 0x18200ac74d0e82 0x189c0458443021a 0x1cc0078005068a) (w 0x105c2da81370016 0x1c19780c90012 0x1d143a086fb0016 0xeb412f4009808e)))))) (q (q (q (q (q (w 0x1430a866d0482 0x24020891505ce 0x1d3422d89f1002a 0x1d0439f873d0e8a) (w 0x4400380130df6 0x14740068003001e 0x42c22d80a8800b 0xecc37686f504ae)) (q (w 0x3400380050db6 0x102002c00f0006 0x1d242dd81650736 0x3c00386f10002) (w 0x494010800e8003 0xb9c65c81bc8013 0x237c1b3834b0666 0x1cfc39e874f0e9a))) (q (q (w 0x1400486fb0e82 0x4400680030002 0xb2c01b89d28003 0x600380010186) (w 0x151c00040038a86 0x1e5c2f78526800b 0x230c48b821b0f0e 0x40c0e985b10b5a)) (q (w 0x62c24c846b0f56 0x16fc14a84e50202 0x2fc3d080930976 0x32f413a834f006a) (w 0x3a400780f1008e 0x1e52006c0070842 0x17c6fb87870036 0x4008800d0082)))) (q (q (q (w 0x1ce2001c0050006 0x2cec00780030252 0xca001c0070842 0x14001800f0012) (w 0x1d2001c0050a4a 0x1600180010a86 0x25465085c1072d 0x312437a86e5051a)) (q (w 0x3f400286e90dce 0x12fc00185430a8e 0x11e400380110002 0xe2a580548003) (w 0x2d2414140058002 0x1c00780050db6 0x152c01b8cb2800b 0x1c00280c30002))) (q (q (w 0x162a380548003 0x1bc42a080450ded 0x1b6c00386e90dae 0x400286ef0dce) (w 0x150c02a40058a8e 0xcc003802e8013 0xe43ca400d801e 0x2dc02381250fea)) (q (w 0x4004800d000a 0x222a008c12710ee 0x1cf41d880ed10ee 0x34008873f0e9e) (w 0x512006c0550012 0x3400780050a86 0x142c0194011802e 0x1c008809f0082))))) (q (q (q (q (w 0x34000800f0846 0x7a40264011800a 0x2dc01180eb1782 0x200c3dd82b50696) (w 0x1fb438987cb0fea 0x239414685c10fbe 0x142c020800f058e 0x241558917024a)) (q (w 0x1400680010022 0x14292800f0066 0x19c2b68090800b 0x26003808d0016) (w 0x79402586cb04b1 0x2c0338cff01ca 0x12006c007011a 0x3a008c00f0062))) (q (q (w 0x2e2009c22702a6 0x3f400980c1048a 0x4e00385410176 0xd1c087805d0d65) (w 0x279c305854301fa 0xe1c00486e3051a 0x1ba400380c30596 0x2852004c6f50dde)) (q (w 0x5600380c305c2 0x17041b0800d0dc5 0x1b9437a828d11be 0x1c004801501fa) (w 0x1400886e70026 0xe00180018002 0x400185490a49 0x1c02483328003)))) (q (q (q (w 0x8ec39540018002 0x36c05e40038666 0x262a08024800b 0x360008df11401) (w 0x255400180450da9 0x144199800712e2 0x2a008c2c71326 0xc3624005800a)) (q (w 0xda40028c9b0022 0xb1c19988e5044e 0x3c00680090002 0x1d3a004c5430007) (w 0xd2c2cc823b00ee 0x172c12a8227000a 0x40048547053a 0x1642a480038006))) (q (w 0x37c01f80030a96 0xe00580010006 0xc031804301c9 0x580070002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4166,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1423,(R u63 Z2399 63),Z3741⟩,⟨Z618,Z1777,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2089,Z3016,Z3993⟩,⟨Z1212,Z2262,Z3488,Z4101⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1496 u95 95) u125 125),Z2525,Z3786⟩,⟨Z660,Z1880,Z2762,Z3931⟩,⟨Z970,(R u98 Z2145 98),Z3195,Z4024⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3553,Z4118⟩⟩,⟨⟨Z498,Z1534,(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u34 Z1922 34),(R u40 Z2871 40),Z3950⟩,⟨Z1051,(R Z2191 u59 59),(R u128 (R u127 Z3291 127) 128),Z4042⟩,⟨(R u82 Z1331 82),Z2344,Z3614,Z4134⟩⟩,⟨⟨Z536,(R u34 (R u1 Z1669 1) 34),Z2665,Z3849⟩,⟨Z816,(R u40 Z2019 40),(R Z2963 u125 125),Z3969⟩,⟨(R u82 Z1113 82),Z2229,Z3333,Z4060⟩,⟨(R (R Z1392 u95 95) u123 123),Z2369,Z3665,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1447,Z2435,Z3756⟩,⟨Z630,(R (R Z1794 u67 67) u97 97),Z2733,Z3885⟩,⟨Z926,Z2102,Z3086,Z4002⟩,⟨(R (R Z1234 u72 72) u96 96),Z2277,Z3495,Z4106⟩⟩,⟨⟨(R u69 Z341 69),(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z701,(R u69 Z1887 69),Z2778,Z3935⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),(R (R Z3199 u61 61) u64 64),Z4028⟩,⟨(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3564,Z4122⟩⟩,⟨⟨Z513,(R Z1549 u96 96),Z2623,Z3826⟩,⟨(R (R Z750 u7 7) u31 31),(R Z1955 u104 104),Z2912,Z3954⟩,⟨Z1058,Z2198,(R u128 (R u127 Z3296 127) 128),Z4046⟩,⟨Z1349,Z2354,Z3618,Z4138⟩⟩,⟨⟨Z557,(R u98 Z1736 98),Z2679,Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u8 Z2027 8) 40),Z2968,Z3973⟩,⟨Z1129,Z2236,Z3341,Z4064⟩,⟨(R u32 Z1399 32),Z2377,Z3697,Z4154⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1464,(R u128 Z2477 128),Z3762⟩,⟨(R u69 Z646 69),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3920⟩,⟨Z938,(R (R Z2116 u73 73) u97 97),(R (R Z3093 u59 59) u64 64),Z4011⟩,⟨Z1242,Z2287,Z3517,Z4110⟩⟩,⟨⟨(R u1 Z420 1),Z1507,(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨Z711,(R u69 Z1894 69),Z2783,Z3939⟩,⟨(R u82 Z1009 82),Z2171,(R u128 Z3215 128),Z4032⟩,⟨Z1311,Z2332,Z3577,Z4126⟩⟩,⟨⟨Z519,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨Z761,(R u40 Z1963 40),(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨(R u69 Z1069 69),(R (R Z2217 u111 111) u123 123),Z3318,Z4051⟩,⟨(R (R Z1366 u31 31) u59 59),Z2359,Z3633,Z4142⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u98 Z1742 98),Z2683,Z3868⟩,⟨(R u18 Z894 18),Z2067,Z2989,Z3977⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2252,Z3451,Z4085⟩,⟨Z1404,Z2381,Z3718,Z4158⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1473 u31 31) u61 61),Z2499,Z3771⟩,⟨(R u69 Z653 69),Z1860,Z2753,Z3926⟩,⟨Z961,(R u34 Z2125 34),(R u128 Z3110 128),Z4018⟩,⟨Z1262,(R Z2302 u61 61),Z3538,Z4114⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1515 32),Z2594,Z3806⟩,⟨Z720,(R u40 (R u34 Z1906 34) 40),Z2800,Z3944⟩,⟨Z1027,Z2177,(R u128 Z3219 128),Z4038⟩,⟨(R u82 Z1323 82),Z2339,Z3591,Z4130⟩⟩,⟨⟨Z528,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z2647,Z3837⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2958,Z3963⟩,⟨(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3325,Z4056⟩,⟨Z1381,Z2364,Z3641,Z4146⟩⟩,⟨⟨Z614,Z1765,Z2700,Z3876⟩,⟨(R u82 Z909 82),Z2080,Z2995,Z3981⟩,⟨(R (R Z1177 u95 95) u119 119),Z2256,Z3463,Z4093⟩,⟨(R u32 Z1412 32),(R u63 Z2392 63),Z3733,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4167,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1428,(R u63 Z2401 63),Z3745⟩,⟨Z621,Z1778,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z917,Z2091,Z3017,Z3995⟩,⟨Z1215,Z2267,Z3489,Z4103⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3787⟩,⟨(R u69 Z664 69),Z1881,Z2767,Z3932⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3196,Z4025⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2324 u111 111),Z3559,Z4119⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1535,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1936 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3951⟩,⟨(R u69 Z1052 69),(R Z2193 u59 59),(R u128 (R u127 Z3292 127) 128),Z4043⟩,⟨(R u82 Z1332 82),Z2345,Z3615,Z4135⟩⟩,⟨⟨Z544,(R u34 Z1715 34),(R Z2670 u36 36),Z3854⟩,⟨(R (R Z827 u72 72) u96 96),(R u40 (R u8 Z2020 8) 40),(R (R Z2964 u123 123) u125 125),Z3970⟩,⟨(R u82 Z1115 82),Z2230,Z3335,Z4061⟩,⟨(R (R Z1393 u95 95) u123 123),Z2370,Z3670,Z4151⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z1452,(R u40 Z2446 40),Z3758⟩,⟨Z631,(R (R Z1795 u67 67) u97 97),Z2736,Z3886⟩,⟨Z935,(R (R Z2112 u73 73) u97 97),Z3087,Z4005⟩,⟨Z1235,Z2278,Z3496,Z4107⟩⟩,⟨⟨(R u69 Z342 69),(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z707,(R u69 Z1888 69),Z2779,Z3936⟩,⟨(R u82 Z998 82),(R u98 Z2157 98),(R (R Z3200 u61 61) u64 64),Z4029⟩,⟨(R u18 Z1299 18),Z2329,Z3572,Z4123⟩⟩,⟨⟨Z515,(R Z1550 u96 96),Z2630,Z3827⟩,⟨Z751,Z1958,Z2921,Z3955⟩,⟨(R u69 Z1063 69),Z2200,(R u128 (R u127 Z3298 127) 128),Z4047⟩,⟨Z1355,Z2356,Z3619,Z4139⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u98 Z1737 98),Z2680,Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2031 8) 40),Z2969,Z3974⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2239,Z3424,Z4079⟩,⟨(R u32 Z1400 32),Z2378,Z3699,Z4155⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1469 u31 31) u61 61),(R u128 Z2480 128),Z3763⟩,⟨Z647,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3922⟩,⟨Z948,Z2117,(R (R Z3094 u59 59) u64 64),Z4013⟩,⟨Z1248,(R Z2297 u61 61),Z3524,Z4111⟩⟩,⟨⟨(R u1 Z421 1),Z1510,(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨Z713,(R u69 Z1898 69),Z2787,Z3940⟩,⟨(R u82 Z1011 82),Z2172,(R u128 Z3216 128),Z4033⟩,⟨(R u82 Z1316 82),Z2333,Z3579,Z4127⟩⟩,⟨⟨Z522,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z2644 u123 123),Z3832⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1984 u7 7) u55 55),(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨Z1076,(R (R Z2219 u111 111) u123 123),Z3319,Z4053⟩,⟨(R (R Z1367 u31 31) u59 59),Z2361,Z3635,Z4143⟩⟩,⟨⟨Z565,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2694,Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),Z2070,Z2990,Z3978⟩,⟨Z1161,Z2253,Z3456,Z4087⟩,⟨(R u32 Z1406 32),(R u63 Z2385 63),Z3719,Z4159⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1490,Z2511,Z3773⟩,⟨Z654,Z1866,Z2755,Z3928⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2128 34),(R Z3121 u123 123),Z4020⟩,⟨Z1265,Z2307,Z3539,Z4115⟩⟩,⟨⟨Z460,(R u32 Z1516 32),Z2597,Z3808⟩,⟨Z721,(R u34 Z1910 34),Z2801,Z3945⟩,⟨Z1032,Z2179,Z3222,Z4039⟩,⟨(R u82 Z1325 82),Z2341,Z3595,Z4131⟩⟩,⟨⟨Z529,(R u34 (R u1 Z1663 1) 34),Z2652,Z3841⟩,⟨Z804,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3964⟩,⟨(R u82 Z1103 82),Z2223,Z3327,Z4057⟩,⟨(R Z1388 u95 95),Z2365,Z3642,Z4147⟩⟩,⟨⟨(R Z615 u68 68),Z1766,Z2706,Z3877⟩,⟨(R u82 Z910 82),Z2083,Z2997,Z3983⟩,⟨(R (R Z1179 u95 95) u119 119),Z2257,Z3464,Z4095⟩,⟨(R u32 Z1413 32),(R u63 Z2394 63),Z3735,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1430,(R u63 Z2402 63),Z3747⟩,⟨Z622,Z1780,(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z922,Z2093,Z3071,Z3997⟩,⟨(R (R Z1232 u72 72) u96 96),Z2268,Z3491,Z4104⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3789⟩,⟨Z671,(R u69 Z1882 69),Z2768,Z3933⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),Z3197,Z4026⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3560,Z4120⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1536,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 Z1937 98),(R u128 Z2900 128),Z3952⟩,⟨Z1053,(R Z2195 u59 59),(R u128 (R u127 Z3293 127) 128),Z4044⟩,⟨Z1341,Z2349,Z3616,Z4136⟩⟩,⟨⟨Z545,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z2671 u36 36),Z3858⟩,⟨(R (R Z829 u72 72) u96 96),(R u40 (R u8 Z2021 8) 40),Z2965,Z3971⟩,⟨(R u82 Z1120 82),Z2233,Z3337,Z4062⟩,⟨Z1394,Z2371,Z3684,Z4152⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z1453,(R (R Z2458 u16 16) u64 64),Z3759⟩,⟨Z634,(R (R Z1796 u67 67) u97 97),Z2745,Z3918⟩,⟨Z936,(R (R Z2114 u73 73) u97 97),Z3091,Z4007⟩,⟨Z1236,Z2281,Z3500,Z4108⟩⟩,⟨⟨Z346,(R u32 Z1503 32),(R u34 (R u18 Z2560 18) 34),Z3797⟩,⟨Z709,Z1892,Z2781,Z3937⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),(R (R Z3201 u61 61) u64 64),Z4030⟩,⟨(R u18 Z1303 18),Z2330,Z3574,Z4124⟩⟩,⟨⟨Z517,(R Z1552 u96 96),Z2636,Z3828⟩,⟨Z752,(R u40 Z1959 40),(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨Z1064,Z2205,(R u128 (R Z3316 u96 96) 128),Z4048⟩,⟨(R (R Z1363 u31 31) u59 59),Z2357,Z3620,Z4140⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u98 Z1739 98),Z2681,Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z2977,Z3975⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2242,Z3434,Z4081⟩,⟨(R u32 Z1401 32),Z2379,Z3706,Z4156⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1470 u31 31) u61 61),(R (R Z2483 u104 104) u111 111),Z3764⟩,⟨Z648,Z1852,(R Z2751 u125 125),Z3923⟩,⟨Z950,(R u34 Z2119 34),(R (R Z3096 u59 59) u64 64),Z4015⟩,⟨Z1256,(R Z2299 u61 61),Z3525,Z4112⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨Z716,(R Z1899 u97 97),Z2788,Z3941⟩,⟨(R Z1021 u68 68),Z2174,(R u128 Z3217 128),Z4034⟩,⟨(R u82 Z1319 82),Z2335,Z3582,Z4128⟩⟩,⟨⟨Z524,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R (R Z774 u95 95) u111 111),Z1997,Z2947,Z3960⟩,⟨(R u18 Z1081 18),(R Z2220 u123 123),Z3321,Z4054⟩,⟨Z1369,Z2362,Z3637,Z4144⟩⟩,⟨⟨(R Z588 u16 16),Z1746,Z2696,Z3874⟩,⟨(R u82 Z906 82),Z2076,Z2991,Z3979⟩,⟨Z1167,Z2254,Z3460,Z4088⟩,⟨(R u32 Z1407 32),(R u63 Z2388 63),Z3722,Z4160⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1494 u95 95),Z2512,Z3774⟩,⟨(R u69 Z658 69),(R Z1874 u5 5),Z2757,Z3929⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2131 34),Z3177,Z4022⟩,⟨Z1268,Z2309,Z3540,Z4116⟩⟩,⟨⟨Z471,Z1532,Z2598,Z3809⟩,⟨Z722,(R u40 (R u34 Z1916 34) 40),Z2805,Z3947⟩,⟨Z1038,Z2183,(R Z3228 u125 125),Z4040⟩,⟨(R u82 Z1328 82),Z2342,Z3596,Z4132⟩⟩,⟨⟨Z530,(R u34 (R u1 Z1666 1) 34),Z2654,Z3847⟩,⟨Z807,(R (R Z2010 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3965⟩,⟨(R u82 Z1107 82),Z2224,Z3328,Z4058⟩,⟨(R (R Z1389 u95 95) u123 123),Z2367,Z3644,Z4148⟩⟩,⟨⟨(R Z616 u68 68),(R Z1768 u36 36),Z2707,Z3879⟩,⟨(R u82 Z912 82),Z2086,Z2998,Z3985⟩,⟨(R (R Z1180 u95 95) u119 119),Z2258,Z3465,Z4097⟩,⟨Z1414,(R u63 Z2396 63),Z3738,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z1446 u96 96),Z2404,Z3752⟩,⟨Z628,Z1789,Z2732,Z3884⟩,⟨Z924,Z2096,Z3085,Z3999⟩,⟨(R (R Z1233 u72 72) u96 96),Z2276,Z3493,Z4105⟩⟩,⟨⟨(R u69 Z340 69),Z1500,(R (R Z2539 u81 81) u97 97),Z3792⟩,⟨(R (R Z695 u6 6) u16 16),Z1886,Z2776,Z3934⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),(R (R Z3198 u61 61) u64 64),Z4027⟩,⟨(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3561,Z4121⟩⟩,⟨⟨Z512,(R Z1548 u96 96),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u98 Z1948 98),(R u128 Z2903 128),Z3953⟩,⟨(R u69 Z1057 69),(R Z2196 u59 59),(R u128 (R u127 Z3295 127) 128),Z4045⟩,⟨Z1343,Z2351,Z3617,Z4137⟩⟩,⟨⟨Z548,(R u98 Z1735 98),Z2678,Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2025 40),Z2966,Z3972⟩,⟨Z1126,Z2235,Z3339,Z4063⟩,⟨(R u32 Z1395 32),Z2376,Z3686,Z4153⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1455,(R u128 Z2473 128),Z3760⟩,⟨(R Z643 u5 5),(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z3919⟩,⟨Z937,(R (R Z2115 u73 73) u97 97),(R (R Z3092 u59 59) u64 64),Z4009⟩,⟨Z1239,Z2285,Z3506,Z4109⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1504 32),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z710,(R u69 Z1893 69),Z2782,Z3938⟩,⟨(R u82 Z1007 82),Z2170,(R u128 Z3214 128),Z4031⟩,⟨(R u18 Z1306 18),Z2331,Z3575,Z4125⟩⟩,⟨⟨Z518,(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨Z755,(R u40 Z1960 40),(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨(R u69 Z1065 69),Z2211,Z3317,Z4049⟩,⟨(R (R Z1364 u31 31) u59 59),Z2358,Z3632,Z4141⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u98 Z1740 98),Z2682,Z3866⟩,⟨(R u18 Z891 18),Z2065,Z2978,Z3976⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2250,Z3445,Z4083⟩,⟨Z1403,Z2380,Z3716,Z4157⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1471 u31 31) u61 61),Z2488,Z3765⟩,⟨(R u69 Z652 69),Z1855,(R (R Z2752 u119 119) u125 125),Z3924⟩,⟨Z952,(R u34 Z2122 34),(R u128 Z3108 128),Z4017⟩,⟨Z1260,(R Z2300 u61 61),Z3536,Z4113⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1514 32),(R u98 (R u82 Z2587 82) 98),Z3805⟩,⟨Z719,Z1905,Z2789,Z3943⟩,⟨Z1023,Z2175,(R u128 Z3218 128),Z4036⟩,⟨(R u82 Z1322 82),Z2337,Z3589,Z4129⟩⟩,⟨⟨Z525,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2948,Z3961⟩,⟨(R u18 Z1083 18),(R (R Z2221 u111 111) u123 123),Z3324,Z4055⟩,⟨Z1370,Z2363,Z3639,Z4145⟩⟩,⟨⟨(R Z613 u68 68),Z1763,Z2699,Z3875⟩,⟨(R u82 Z907 82),Z2077,Z2994,Z3980⟩,⟨(R Z1176 u95 95),Z2255,Z3462,Z4091⟩,⟨(R u32 Z1411 32),(R u63 Z2390 63),Z3724,Z4161⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1495 u95 95) u125 125),Z2513,Z3784⟩,⟨(R u69 Z659 69),(R Z1875 u5 5),Z2761,Z3930⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2134 34),Z3194,Z4023⟩,⟨Z1274,Z2311,Z3543,Z4117⟩⟩,⟨⟨Z472,Z1533,Z2610,Z3810⟩,⟨Z724,(R u40 (R u34 Z1917 34) 40),Z2859,Z3949⟩,⟨(R Z1044 u5 5),Z2185,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4041⟩,⟨(R u82 Z1329 82),Z2343,Z3613,Z4133⟩⟩,⟨⟨Z531,(R u34 (R u1 Z1668 1) 34),Z2656,Z3848⟩,⟨Z810,(R u40 Z2013 40),(R (R Z2961 u123 123) u125 125),Z3967⟩,⟨(R u82 Z1109 82),Z2226,Z3331,Z4059⟩,⟨(R (R Z1390 u95 95) u123 123),Z2368,Z3661,Z4149⟩⟩,⟨⟨(R Z617 u68 68),(R Z1769 u36 36),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u82 Z914 82),Z2088,Z3001,Z3989⟩,⟨(R (R Z1181 u95 95) u119 119),Z2259,Z3467,Z4099⟩,⟨Z1418,(R u63 Z2398 63),Z3739,Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
