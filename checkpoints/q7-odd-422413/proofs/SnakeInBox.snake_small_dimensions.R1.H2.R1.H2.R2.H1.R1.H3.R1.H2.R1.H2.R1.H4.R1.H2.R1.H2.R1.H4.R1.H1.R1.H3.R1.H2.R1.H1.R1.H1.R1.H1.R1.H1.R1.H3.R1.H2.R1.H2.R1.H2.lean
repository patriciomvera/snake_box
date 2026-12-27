import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2570229 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565330604086) (lf 90119) (lf 90119)) (lf 15637749897) (lf 925777) (lf 942139)) (node (node (lf 25840603766799) (lf 131956831289446) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766673) (lf 66526426882073) (lf 3162419)) (node (lf 84023517438318590189256710) (lf 66524816023577) (lf 1876195) (lf 3309929)) (node (lf 157232243359766) (lf 5839069255) (lf 132506990543024) (lf 95667980976156))) (node (node (node (lf 2617368583) (lf 15369453626) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 63227757748243) (lf 139104597410012)) (node (lf 114908697059469) (lf 32439284424723) (lf 1794139) (lf 3408193)) (node (lf 119307280507029) (lf 9150418326558640242840) (lf 62129454243913) (lf 3375481)) (node (lf 1400995) (lf 5436416009) (lf 134706483585203) (lf 12482723870))) (node (node (node (lf 110510650499207) (lf 14362001475) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417126) (lf 6241853525) (lf 3391763)) (node (lf 5570224147) (lf 3825639445) (lf 6241869909) (lf 3359055)) (node (lf 32437673615371) (lf 35738222026805) (lf 9150666052579048063176) (lf 85771570872336)) (node (lf 30239724199943) (lf 6107537483) (lf 9298276040563618513076) (lf 12482723875))) (node (node (node (lf 5033517067) (lf 15369715802) (lf 5033517067) (lf 5033517067)) (lf 62125695688745) (lf 48934106587159) (lf 3195173)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 139103053652125) (lf 3440993)) (node (lf 51131384569883) (lf 12953518256) (lf 16175177901) (lf 10200834072)) (node (lf 1384489) (lf 14832738507) (lf 66528305946681) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 12214640694) (lf 1204359) (lf 1204359)) (lf 25841543503883) (lf 7583965257) (lf 8389566573)) (node (node (lf 2080497675) (lf 133057014022256) (lf 2080497675) (lf 2080497675)) (lf 132504104607913) (lf 5973286937) (lf 3359031)) (node (lf 118207768879239) (lf 106115288719513) (lf 1892455) (lf 3285391)) (node (lf 88521223381137) (lf 6912794631) (lf 7852679251) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 136351925076026) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 133605361361107) (lf 3227907)) (node (lf 97317584773257) (lf 102816619602099) (lf 6107586635) (lf 3522881)) (node (lf 6789122479188201341064) (lf 4094124059) (lf 66528037642281) (lf 3506553)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1099011914909499570) (lf 14630469662))) (node (node (node (lf 110511187435657) (lf 16241279043) (lf 110511187435657) (lf 110511187435657)) (lf 97318524477583) (lf 6241820693) (lf 3490073)) (node (lf 10134659219) (lf 12416622771) (lf 8389369941) (lf 3539279)) (node (lf 102814874558611) (lf 35738221977629) (lf 15906660523) (lf 102264245534736)) (node (lf 88859811084653856798556166) (lf 14698520779) (lf 2040039) (lf 14362001443))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 62126769446957) (lf 1540278906820018198) (lf 3326245)) (node (lf 954862087519248530) (lf 35737953558581) (lf 23623073880) (lf 3539297)) (node (lf 88521223397525) (lf 581699) (lf 139104396091565) (lf 102264782405656)) (node (lf 7046832169) (lf 14027432077) (lf 1693419988130136120) (lf 105564793733166)))) (node (node (node (node (lf 1335443) (lf 133053121708086) (lf 1335443) (lf 1335443)) (lf 11745468587) (lf 114912656949392) (lf 8389369917)) (node (node (lf 3154370575) (lf 138554706460786) (lf 3154370575) (lf 3154370575)) (lf 8855301943827497320616) (lf 119311441764505) (lf 3506487)) (node (lf 963870386017198226) (lf 106115288703129) (lf 1612345298024710182) (lf 3482023)) (node (lf 88521156264080) (lf 126458200129735) (lf 7718330419) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 119859653066816) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 133605361344659) (lf 3350935)) (node (lf 7674638247921714299016) (lf 133603213631667) (lf 121510733439131) (lf 3227973)) (node (lf 7969822190145161576584) (lf 11584825526706189451290) (lf 132506789404873) (lf 3219847)) (node (lf 1482921) (lf 14564335817) (lf 68727597867061) (lf 16107044894))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 96768768688270) (lf 16443416787) (lf 3391773)) (node (lf 10403111059) (lf 16443187381) (lf 8389369885) (lf 3424599)) (node (lf 120409073885339) (lf 68723839311901) (lf 15839543466) (lf 119856431841296)) (node (lf 100616656707719) (lf 5436448843) (lf 1990871) (lf 15435874339))) (node (node (node (lf 13624500363) (lf 16107044965) (lf 13624500363) (lf 13624500363)) (lf 97318524526737) (lf 14430134423) (lf 3244331)) (node (lf 30238650343447) (lf 35737953558553) (lf 1859683) (lf 3309923)) (node (lf 121506572230797) (lf 696397) (lf 1657386792527921232) (lf 119856968712216)) (node (lf 11879653543) (lf 5436432455) (lf 16712114361) (lf 11677769774)))) (node (node (node (node (lf 1543577607) (lf 12482797626) (lf 1543577607) (lf 1543577607)) (lf 12550791339) (lf 50033618231379) (lf 139104597410012)) (node (lf 1187857) (lf 8855301943827363070096) (lf 136903762026649) (lf 3522875)) (node (lf 10330573028832560988180) (lf 136902151184553) (lf 15503777959) (lf 3277173)) (node (lf 352291) (lf 5973286983) (lf 16443662547) (lf 286750))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 1744981) (lf 3547567)) (node (lf 1812111379) (lf 3825639475) (lf 120960977617050) (lf 3162443)) (node (lf 17044376608779) (lf 12550815898) (lf 136905372803273) (lf 3391869)) (node (lf 1876149) (lf 14564270217) (lf 139104664576181) (lf 11677319203))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 35737416622125) (lf 16443482325) (lf 3473695)) (node (lf 14161240211) (lf 31339772796951) (lf 139103053766861) (lf 3211609)) (node (lf 981870491076804746) (lf 175926223011888) (lf 1941613) (lf 136349106503696)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 1761463) (lf 16241279011))) (node (node (node (lf 918828891648401546) (lf 16643981413) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 5973401673) (lf 3440943)) (node (lf 47830836371475) (lf 66524279136281) (lf 827491) (lf 3457383)) (node (lf 990879889489084556) (lf 1745101) (lf 132507057856689) (lf 133051108442136)) (node (lf 12416589993) (lf 183623408467982) (lf 1024115) (lf 133052584837166))))) (node (node (node (node (node (lf 155659) (lf 12214362166) (lf 155659) (lf 155659)) (lf 8560118009301034123400) (lf 663569) (lf 745531)) (node (node (lf 2080514063) (lf 133056342933606) (lf 2080514063) (lf 2080514063)) (lf 132504104607917) (lf 8120901717) (lf 3277107)) (node (lf 100615582834835) (lf 106115288719541) (lf 1908965) (lf 3342697)) (node (lf 157232243359758) (lf 6912811079) (lf 132506722107568) (lf 100066027552796))) (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 102158438020456222141603906) (lf 3162371)) (node (lf 97316511015049) (lf 63225878470707) (lf 6241869907) (lf 3440961)) (node (lf 119307817394327) (lf 1531963) (lf 62129454243881) (lf 3424633)) (node (lf 1466531) (lf 7047159881) (lf 16309313747) (lf 12885426206))) (node (node (node (lf 92919001325703) (lf 14630469699) (lf 92919001325703) (lf 92919001325703)) (lf 1360113478899417102) (lf 7852466261) (lf 3326229)) (node (lf 3422773267) (lf 7852204085) (lf 6241869901) (lf 3440975)) (node (lf 50029859659787) (lf 35738222026797) (lf 9150666052579048063144) (lf 9663922192)) (node (lf 56628540203047) (lf 5167996939) (lf 9150688575524852891828) (lf 12483584058))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 35737416622097) (lf 1540279456911474758) (lf 3227941)) (node (lf 99516339658901) (lf 12416639155) (lf 995415378645057692) (lf 3473761)) (node (lf 10478020865789331144716) (lf 12953518240) (lf 16980484301) (lf 10939990040)) (node (lf 3825541159) (lf 15906480331) (lf 66527500640313) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 15369420854) (lf 1335431) (lf 1335431)) (lf 32438747488267) (lf 7583965201) (lf 8389566557)) (node (node (lf 3154239499) (lf 136355548954736) (lf 3154239499) (lf 3154239499)) (lf 132503030800529) (lf 8120901657) (lf 3408183)) (node (lf 118209782161559) (lf 136902151184567) (lf 1612345848116297798) (lf 3375473)) (node (lf 106113677893785) (lf 98531217821732469624815622) (lf 7852679219) (lf 117658213859356))) (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 120410819158163) (lf 3285391)) (node (lf 114910844690577) (lf 102816485367955) (lf 6107586587) (lf 3547567)) (node (lf 7969714099905612644488) (lf 3959840811) (lf 108807456308923179341512744) (lf 3539321)) (node (lf 1384611) (lf 14564270279) (lf 2007157) (lf 827422))) (node (node (node (lf 110512261177481) (lf 16643981379) (lf 110512261177481) (lf 110512261177481)) (lf 792729753094504590) (lf 7852433429) (lf 3522841)) (node (lf 10403094675) (lf 12148170901) (lf 6241820701) (lf 3293523)) (node (lf 120407060603027) (lf 68723839311925) (lf 15906463915) (lf 105562780467216)) (node (lf 100617059377319) (lf 14698504331) (lf 2040023) (lf 14362632278))) (node (node (node (lf 13624270987) (lf 138553095848026) (lf 13624270987) (lf 13624270987)) (lf 62126769446953) (lf 14564384979) (lf 3211559)) (node (lf 1237015) (lf 31339772813337) (lf 23623073872) (lf 3162467)) (node (lf 121506840682651) (lf 614467) (lf 139104127393965) (lf 105563317338136)) (node (lf 3825541129) (lf 15906611405) (lf 1693419987324829752) (lf 11677491246)))) (node (node (node (node (lf 89070240874630) (lf 136351656640566) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 131955422757008) (lf 68726792364093)) (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 8855234388183685070992) (lf 136903762043081) (lf 3522871)) (node (lf 963870386017198214) (lf 136902151184565) (lf 15638257891) (lf 3506545)) (node (lf 105563922071704) (lf 126457260597382) (lf 7718199347) (lf 133051376877596))) (node (node (node (lf 13355835527) (lf 12885729344) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 1089990970954121427) (lf 3449251)) (node (lf 7674638256168252850312) (lf 133603213598867) (lf 121510733373595) (lf 3293509)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 132506789404841) (lf 3244411)) (node (lf 1876137) (lf 15638077641) (lf 112434676543674628493180980) (lf 16241279006))) (node (node (node (lf 1006739467) (lf 15369683030) (lf 1006739467) (lf 1006739467)) (lf 96768768655502) (lf 14295916693) (lf 3359007)) (node (lf 12013723795) (lf 16443154581) (lf 105181121517887267174711324) (lf 3473751)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 15839346858) (lf 126453501706256)) (node (lf 100617059360903) (lf 6241755211) (lf 1990839) (lf 15436374118))) (node (node (node (lf 86321394720907) (lf 16108003440) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 972895731106496662) (lf 3309867)) (node (lf 47830836387863) (lf 66524816023607) (lf 13060808269526108487714) (lf 3342691)) (node (lf 720662262378037388) (lf 11953940565911115726914) (lf 1657386792527921200) (lf 15369175064)) (node (lf 12416524455) (lf 183623811153990) (lf 136905641238713) (lf 15369355310)))) (node (node (node (node (lf 2617319431) (lf 117660227125306) (lf 2617319431) (lf 2617319431)) (lf 11745452171) (lf 63227757764691) (lf 16980541676)) (node (lf 10035389090457605750796) (lf 1466419) (lf 136903761928345) (lf 3277117)) (node (lf 10330573028832560988168) (lf 136902151184537) (lf 1044962122311188646) (lf 3309941)) (node (lf 417827) (lf 7047028807) (lf 16443662515) (lf 1335326))) (node (node (node (lf 7305658333200028598407) (lf 133053792796736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 5973385299) (lf 3178761)) (node (lf 3422724115) (lf 4094074931) (lf 120960977551514) (lf 3244363)) (node (lf 32437673631771) (lf 12550750362) (lf 136905372803241) (lf 3416479)) (node (lf 1026919682631073954) (lf 15638012041) (lf 139104933028053) (lf 11678277678))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 26941189365777) (lf 14832803989) (lf 3490079)) (node (lf 14161436819) (lf 1396146674501828646) (lf 121510733389981) (lf 3244381)) (node (lf 1286173) (lf 175926222979120) (lf 13429788191944442740780) (lf 138548129792016)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 1117025763931635894) (lf 16241680498))) (node (node (node (lf 918828892453707914) (lf 16644874360) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783057) (lf 8120901719) (lf 3457327)) (node (lf 30238650327047) (lf 35737953542169) (lf 860261) (lf 3506535)) (node (lf 990878240020267148) (lf 1876181) (lf 132507057660081) (lf 136349643374616)) (node (lf 11879653513) (lf 1712209) (lf 1024091) (lf 136351119769646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117659958689846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 7583965201) (lf 1702428836518117434)) (node (node (lf 3154255887) (lf 136354877866086) (lf 3154255887) (lf 3154255887)) (lf 132503030833297) (lf 5973385241) (lf 3309875)) (node (lf 118207768879251) (lf 101717107974297) (lf 1941733) (lf 3244397)) (node (lf 157232243326990) (lf 6912925767) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 2617434119) (lf 131953878499386) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 102158438020455122562727954) (lf 3187075)) (node (lf 97317584773263) (lf 63225610002451) (lf 6241869899) (lf 3473729)) (node (lf 119307280490633) (lf 4094124083) (lf 66527500755017) (lf 3449251)) (node (lf 1859747) (lf 5973286921) (lf 16309313715) (lf 548894))) (node (node (node (lf 110511187370119) (lf 15435874371) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899384334) (lf 5973385237) (lf 3293463)) (node (lf 5570453523) (lf 7852236853) (lf 8389369947) (lf 3457359)) (node (lf 50031738740763) (lf 35738222026781) (lf 9150634525732254580904) (lf 95667175669776)) (node (lf 56628003266567) (lf 6107521035) (lf 9298262528114529304756) (lf 12885426211))) (node (node (node (lf 10403029131) (lf 131956025983066) (lf 10403029131) (lf 10403029131)) (lf 62126769446959) (lf 1540279456911474710) (lf 3260709)) (node (lf 117108525703317) (lf 828762948696850582) (lf 1135028616360984732) (lf 3490145)) (node (lf 10478164998020038606868) (lf 12953452704) (lf 16980484269) (lf 95667712540696)) (node (lf 2751782921) (lf 14832771277) (lf 1693419988130267224) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 126456051843126) (lf 1204363) (lf 1204363)) (lf 10994520700901422022666) (lf 132505178579089) (lf 8389566525)) (node (node (lf 25840603750407) (lf 138554572243056) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607889) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 118209782145171) (lf 101717107875993) (lf 1612345848116297766) (lf 3441009)) (node (lf 106113677893777) (lf 118210990497927) (lf 64329148424243) (lf 119857237147676))) (node (node (node (lf 11208302727) (lf 12885450816) (lf 11208302727) (lf 11208302727)) (lf 4094009357) (lf 133605361377491) (lf 3293443)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 6107521051) (lf 3178821)) (node (lf 7969822190145161576596) (lf 3959840795) (lf 108807751456828358694338600) (lf 3162491)) (node (lf 1417379) (lf 15638012103) (lf 68727597867123) (lf 1875998))) (node (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (lf 96768768688294) (lf 14564368595) (lf 3162395)) (node (lf 12013707411) (lf 16443154611) (lf 8389369933) (lf 3342675)) (node (lf 102814874558603) (lf 35738221912093) (lf 15235375275) (lf 9664225296)) (node (lf 96218610196615) (lf 119860459298954) (lf 2039991) (lf 14630469667))) (node (node (node (lf 11476885643) (lf 15435874405) (lf 11476885643) (lf 11476885643)) (lf 62126769446929) (lf 14564384967) (lf 3309863)) (node (lf 17044108140563) (lf 66524279136309) (lf 23623041104) (lf 3228003)) (node (lf 86322065875085) (lf 680003) (lf 9298240007367613317292) (lf 10201096216)) (node (lf 7046897705) (lf 14832738445) (lf 16712114409) (lf 117659421818926)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 12550774955) (lf 131955422724240) (lf 14020088509751603462204)) (node (lf 96216999387271) (lf 8855301943827497320592) (lf 119311441666201) (lf 3359035)) (node (lf 963870385950048390) (lf 136901614280857) (lf 128108608643239) (lf 3539313)) (node (lf 105563922071696) (lf 1646665) (lf 63228563054643) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 15369502784) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 981902380739747986) (lf 3482023)) (node (lf 7674638256168252833928) (lf 8929043885775664726162) (lf 120410684874907) (lf 3342661)) (node (lf 1269787) (lf 102816283967642) (lf 136904835915977) (lf 3309947)) (node (lf 1482925) (lf 14027399305) (lf 139104933028083) (lf 16643981342))) (node (node (node (lf 1812045835) (lf 126458199326806) (lf 1812045835) (lf 1812045835)) (lf 96218677297294) (lf 14832836821) (lf 3408159)) (node (lf 14161207443) (lf 1098979476296319124) (lf 139103053766869) (lf 3490135)) (node (lf 120409073868939) (lf 1581121) (lf 129757540335786) (lf 131951059927056)) (node (lf 127005875364007) (lf 7315497035) (lf 1892567) (lf 16107044899))) (node (node (node (lf 95118293082253) (lf 16241279077) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 1777753) (lf 3359023)) (node (lf 47832447000599) (lf 31339772715033) (lf 16309346531) (lf 3359079)) (node (lf 8117288054694580748428) (lf 1679561) (lf 1657386792527724592) (lf 126454038577176)) (node (lf 11342766217) (lf 183623811153934) (lf 136905641107641) (lf 126455514972206)))) (node (node (node (node (lf 4764803079) (lf 119859250413626) (lf 4764803079) (lf 4764803079)) (lf 12550758539) (lf 47834460741651) (lf 16980541660)) (node (lf 10035389090457605750792) (lf 32439284441139) (lf 1117012018962530504) (lf 3350935)) (node (lf 84122774184073) (lf 136901614182553) (lf 1908841) (lf 3342709)) (node (lf 811043) (lf 5973352521) (lf 134706483716307) (lf 11677319198))) (node (node (node (lf 9740205152083657170950) (lf 136352327729216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1062946280693907596) (lf 6241820755) (lf 3457297)) (node (lf 1812127763) (lf 7852171315) (lf 120410617757850) (lf 3293515)) (node (lf 50029859676187) (lf 102816283967642) (lf 132506789159081) (lf 3383707)) (node (lf 1368103) (lf 8560262142083443769480) (lf 139104933028021) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 62125695688749) (lf 16443416725) (lf 3522847)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 139103053766813) (lf 3318163)) (node (lf 51129237069845) (lf 106115288670369) (lf 16980517101) (lf 85772107743256)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 2039929) (lf 16643981347))) (node (node (node (lf 1171471) (lf 16912449637) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 5973401625) (lf 3506479)) (node (lf 47830836371463) (lf 66524816023605) (lf 893029) (lf 3539303)) (node (lf 990879889489035404) (lf 125358554317000) (lf 132506990739664) (lf 138548666662936)) (node (lf 15637815465) (lf 663629) (lf 1024059) (lf 138550143057966))))) (node (node (node (node (node (lf 1138823) (lf 119858981978166) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 7583965261) (lf 2072701)) (node (node (lf 25840603750411) (lf 138553901154406) (lf 25840603750411) (lf 25840603750411)) (lf 106114751733905) (lf 8120901705) (lf 3326259)) (node (lf 100615582834823) (lf 106115288719529) (lf 2007269) (lf 3342701)) (node (lf 1288046537603203086) (lf 5839052807) (lf 7852679267) (lf 105563585773596))) (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 120410953392339) (lf 3195139)) (node (lf 114909770817679) (lf 92487031319405306755432466) (lf 6241869851) (lf 3506497)) (node (lf 119309428007061) (lf 4094124075) (lf 66527500754985) (lf 3473785)) (node (lf 434221) (lf 7047028745) (lf 133605898215603) (lf 14362001438))) (node (node (node (lf 92919001391241) (lf 16107044931) (lf 92919001391241) (lf 92919001391241)) (lf 1360112928808026126) (lf 7852499029) (lf 3424537)) (node (lf 82814444134824463330082835) (lf 7852171285) (lf 6241869853) (lf 3490127)) (node (lf 85232590957988797898440714) (lf 33539064438813) (lf 9150666052578913616040) (lf 100065222246416)) (node (lf 88858040197222780681601030) (lf 12175256454401242972170) (lf 2040051) (lf 12886237248))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 62125695688721) (lf 1540279456911376406) (lf 3309861)) (node (lf 954848893111279762) (lf 1515577) (lf 193520221225040) (lf 3514795)) (node (lf 10478164998020038606860) (lf 106115221553312) (lf 139104396091597) (lf 100065759117336)) (node (lf 3825606697) (lf 15906513101) (lf 1693419988130267192) (lf 102266258800686)))) (node (node (node (node (lf 1335435) (lf 131953610063926) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 132505178546321) (lf 8389501021)) (node (node (lf 2080497671) (lf 136355683172466) (lf 2080497671) (lf 2080497671)) (lf 7084346957107568115856) (lf 136903762043093) (lf 3473719)) (node (lf 118209782145159) (lf 136901614297257) (lf 1612345848116068390) (lf 3457393)) (node (lf 106113677861009) (lf 127007083520135) (lf 7718330451) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 117660629778496) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 120410953375891) (lf 3326211)) (node (lf 7674566190327676371080) (lf 102816619585683) (lf 121510733439179) (lf 3195205)) (node (lf 7969822186296669536392) (lf 3959775259) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 1417385) (lf 13490512009) (lf 66528306159701) (lf 15435874334))) (node (node (node (lf 900812294115631238) (lf 119861129461846) (lf 900812294115631238) (lf 900812294115631238)) (lf 792729753094504590) (lf 14832804051) (lf 3244315)) (node (lf 14161191059) (lf 12416622741) (lf 6241755165) (lf 3359063)) (node (lf 120407060603019) (lf 68723839311917) (lf 15839543498) (lf 117657408552976)) (node (lf 127005338443943) (lf 1679437) (lf 1990887) (lf 14631067738))) (node (node (node (lf 13624369291) (lf 15436914790) (lf 13624369291) (lf 13624369291)) (lf 106114751783085) (lf 14430134471) (lf 3162411)) (node (lf 17044108140551) (lf 35737953558569) (lf 193520221225040) (lf 3260771)) (node (lf 121506572230805) (lf 811075) (lf 1974385) (lf 117657945423896)) (node (lf 7046766601) (lf 15906480269) (lf 16712114393) (lf 119858445107246)))) (node (node (node (node (lf 1006706695) (lf 105565599039546) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 1728595) (lf 139104664527069)) (node (lf 95667109314694) (lf 8855301943827497287824) (lf 136903762043033) (lf 3391803)) (node (lf 1253401) (lf 106115288604825) (lf 15504007335) (lf 3178869)) (node (lf 319523) (lf 5436416071) (lf 16443662563) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 1089988771796639890) (lf 3514795)) (node (lf 1204243) (lf 1482805) (lf 120960977617098) (lf 3162439)) (node (lf 17044376608787) (lf 12550815914) (lf 128108608430249) (lf 3342715)) (node (lf 1876141) (lf 15638143177) (lf 139104664576213) (lf 16912449566))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 16443449557) (lf 3440927)) (node (lf 12013756563) (lf 1499191) (lf 121510733455517) (lf 3539287)) (node (lf 837755303000948874) (lf 175926223011896) (lf 15168258218) (lf 133050571571216)) (node (lf 127005338427527) (lf 6241787981) (lf 1892535) (lf 16107462768))) (node (node (node (lf 112710479126669) (lf 16242221170) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 5973401685) (lf 3408175)) (node (lf 30238650327059) (lf 66524279136297) (lf 1089997568963535010) (lf 3424615)) (node (lf 990879889489084564) (lf 1745097) (lf 1657386792259289136) (lf 131951596797976)) (node (lf 15637749927) (lf 183623811121166) (lf 1121530463204868280) (lf 131953073193006)))) (node (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 6862972516324592599178) (lf 50033618214931) (lf 16980476124)) (node (lf 79724190736521) (lf 63225610018867) (lf 977398781112287384) (lf 3375425)) (node (lf 101715094462613) (lf 9150449853405433594024) (lf 66528037642343) (lf 3252619)) (node (lf 1368227) (lf 7047094345) (lf 134706483716275) (lf 12214255646))) (node (node (node (lf 84122371432583) (lf 138551351017536) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 7852433491) (lf 3490065)) (node (lf 3422740499) (lf 4094107701) (lf 1810525) (lf 3342667)) (node (lf 32437673615379) (lf 102816283967642) (lf 136904835670185) (lf 83572547584016)) (node (lf 30239724216359) (lf 1663051) (lf 139104664330421) (lf 12215148598))) (node (node (node (lf 5033385995) (lf 14630559834) (lf 5033385995) (lf 5033385995)) (lf 35737416622121) (lf 1761367) (lf 3178789)) (node (lf 10182981059645284720658) (lf 1396146674501730326) (lf 139103053717661) (lf 3375457)) (node (lf 51129237069837) (lf 106115221553312) (lf 16175177933) (lf 10200793112)) (node (lf 8486322024707295297670) (lf 14027432139) (lf 66528306077753) (lf 16644333688))) (node (node (node (lf 17043571204107) (lf 16913309820) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849681) (lf 66526426882121) (lf 3522863)) (node (lf 47832447049751) (lf 66524816023593) (lf 958565) (lf 3211625)) (node (lf 17044242358287) (lf 1630279) (lf 132506990739632) (lf 10469228572)) (node (lf 15637881001) (lf 663625) (lf 942171) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fa244ac4fd0ab5 0x1d2a44bc26704da 0x225e44b874504ca 0x142a44cc40107e5) (w 0x143244dc36906de 0xdf244ec197033a 0x204121489f8762 0x228e39e86f49143)) (q (w 0x1a7c329c73d0ca5 0x19e2453c181114b 0x22ae37b88a98e4a 0x1a7a456c48b0ee9) (w 0x5140c048af8e7a 0x179c31a87269163 0x18e435448b38df2 0x195a45ac35b0d53))) (q (q (w 0x221245bc6f70e4a 0x18dc35348ad915a 0xce245cc65b06b6 0x1c9439148bb826a) (w 0x179c45fc6a3117b 0x1caa461c35b1183 0x231632e85e90c72 0x19d2463c49506f9)) (q (w 0x1c9437048c98e7a 0x13b4466c7231197 0x1792468c5e9119f 0x194c36f48d38a3e) (w 0x1c8246bc18511ab 0x1c8c2f448d98e7a 0x1cf436f48db8c66 0x142c451872091bb)))) (q (q (q (w 0x1a5246fc51f11a6 0x102c3a146958e7a 0x18d437c48e18f62 0x19d6457867491c7) (w 0xcda457c8d90d11 0xf7c44f48d98432 0x239e39e870a91cb 0x1c1232ec6390cb9)) (q (w 0xdcc2ad86b10e3e 0x18fe373863e8ab7 0x86412a47058e26 0x23ae0e1824091d3) (w 0x153a476c2050675 0x232438548ef8b3a 0x23ce132835a91e3 0x23d633d87110cb1))) (q (q (w 0x23de3ce82190f41 0xd6c27685e30aed 0x23e634f86df0e16 0x23ee0d182b30025) (w 0xb6a340c72f0d01 0x239c37a48fd85e6 0x944035855291ff 0x240e47a81829203)) (q (w 0x18d432c88bb0305 0x3c40c248bb8cf6 0x241e11a861a920b 0x153a484c55d0af9) (w 0x22940c2490b8aba 0xc440dd490d86b2 0x24463e58012921f 0x1a9c489c6e70dc9))))) (q (q (q (q (w 0x1b1248bc4eb122b 0x1b9c36346c58e22 0x1a3248cc67d0d8f 0x2354275491b8c66) (w 0x52c0a78012923b 0x20742fd882a923f 0x1a5e39d86969243 0x247e3e1891f1039)) (q (w 0x5343e7c7cf0025 0x247e48f81510292 0x4a491c91706b1 0x1f1c00949258fc6) (w 0x1f0e3e180128f8f 0x19a41b986310d69 0x187c11c8364924f 0x243e18b890e9253))) (q (q (w 0xd62248c491118d 0x18d433d48c7922a 0x24ae35282450cf7 0x17a2496c73d0d11) (w 0x24b434f492f917e 0x1a42499c2df1263 0x196c16f89358c6e 0x14142838618926f)) (q (w 0x24ee39286d09273 0x24fe233893d8cae 0x1c844a0c73d0d9d 0x251648d86569287) (w 0x251e2bb86390e29 0x252632d893505c1 0x19fa3dfc7bf0025 0x2536122894b8c72)))) (q (q (q (w 0xd924a7c93b0d85 0xbcc42d495184de 0xdf24a9c82f100a 0x11ec409495589b2) (w 0x250436f4957900a 0x1ce639d873892b3 0x13aa4adc6370cb5 0x19f24aec6370dca)) (q (w 0x18de32d82450c6e 0x1994153862b0d05 0x214c3e581ba8c57 0x1f2e35683728cb7) (w 0x257e0d081a3066d 0x258628285070c35 0x6ea487c95f121e 0x243c3f1c87f0fc6))) (q (q (w 0x19a243fc311062e 0x1ad4318c1a90c62 0xcda160c3730582 0xcda334c3610466) (w 0x864126495f80da 0x259610c855292c7 0xd624b3c27d06c1 0x1cf436049699256)) (q (w 0x19624b6c6df12d7 0x25c61fb896f8d8a 0xd92454c8a90d19 0x24fc0c249738506) (w 0x25de39286c292eb 0x1e3a4bcc1d504a9 0x209a4bdc823068a 0x6124bec793068a)))))) (q (q (q (q (q (w 0x1eec009497f9172 0x260616580e88f77 0x260e12288f50309 0x15120edc19f03b5) (w 0x26162c0857f0766 0x261e0e5827504a5 0x208c3d7813b0f1d 0x262e15483369313)) (q (w 0x154a4c6c6350e1d 0x11ec3fd498f80de 0x6d419049918fda 0x98c1ad4993835e) (w 0x265e0fc828e932b 0x218a4ccc1f303b1 0x11ca4cdc8070386 0xa6c19b499d8922))) (q (q (w 0x13ba4d0c205133f 0x174444144ef919a 0x173c42c49a38baa 0xce24d1c9a310aa) (w 0x22a412349a58592 0x26a63978622934f 0x26ae0d480050cbe 0x17a22d7c5af0bd1)) (q (w 0x16b43da49ad8916 0x22142ea885a935f 0x17242e588549363 0x26bc3db49b19362) (w 0x171c2e58858935f 0x223c2e8885a9367 0x174c42c49b59366 0x174440849b7900a)))) (q (q (q (w 0xd624dbc9b70bb2 0x124dcc2430cea 0x17aa311c6250c46 0x1392312c2df115e) (w 0xbcc3bd48af889e 0x67c0ec49bb85e2 0x1f9417987e883b3 0x18e631c8698937b)) (q (w 0x26b234cc2f90bd1 0x122c27789ad85f2 0x26fe0e1851089df 0x27060d2850109ed) (w 0x155a4e1c6350d1d 0x271e03689c580de 0x272610285590aa1 0x15fc2c083b30821))) (q (q (w 0x1a403585568823 0x2736179835a9397 0x1b024e7c55d0aa1 0x18d435248e791ce) (w 0x274610c82508c6b 0xd6c31ac6350e1d 0x274e2d5861c8e1f 0x18624eac40b0aed)) (q (w 0xbcc3d149d78aba 0x17342e5880493b3 0x17242e384f693b7 0x174c2eb84f693bb) (w 0x255626a895493bf 0x10bc25e49e1896e 0x115c2e149e382a6 0x279e49882dc93cb))))) (q (q (q (q (w 0x41423949e986ae 0x54c25c49eb8922 0x1be64e186f893db 0x186a4e1c4710979) (w 0x114421b49ef8b56 0x27ce183836093e3 0x90a4fac5310af9 0x1a3416d48f191e2)) (q (w 0x187a319c29b0c66 0x1cbc35c468d88b2 0x1fdc13187548d73 0x1c2a4fbc23f04ca) (w 0xbe441e49f99282 0x27f639286f693f7 0x15124ffc1b50531 0x15162be858103fa))) (q (q (w 0x280622b83b906f9 0xa52501c4810bd1 0x1c2a14ac297035e 0x1be416f4297925a) (w 0xf2c25e46f98a1e 0x23c64788574940b 0x4a33fc9470cfd 0x26a435647638ec6)) (q (w 0x26aa356c373000a 0x4a4a3c29d0542 0x7e419041ab8356 0xdf24d4c36506c6) (w 0xac419f4a078766 0x249e49381a89413 0xdf2505c4570c31 0x13a2025c1b30096)))) (q (q (q (w 0x102c27648c7918e 0x283e3738712941b 0x284626c83c90975 0x28162ff8a050fdd) (w 0xd6a509c47d09d1 0x2043a34a159262 0x18743fe4a178fca 0x18ae31581a89433)) (q (w 0x119250dc2bd0b16 0x287e0c08a1d927a 0x288625e83e10971 0x13da511c0f30301) (w 0x1ab227bc5d10baa 0x612512c3c1078a 0xd5a513c2dd128a 0x16842e14a2986a2))) (q (q (w 0x24bc1ab45a1859a 0x28ae144857e925f 0x10041fa896d09cd 0x28be4ac84ec945b) (w 0x62c1b14a3188ce 0x107c20c86ac9467 0x28de1668336946b 0x60c51cc8d509d9)) (q (w 0x28f604184031477 0x17aa51fc13b0301 0x233e28f848b119e 0x288c079847d127d) (w 0xdf421383cc9483 0x29162b1854e9487 0xfca507ca0f0dc9 0x1b52523c4ed12da))))))) (q (q (q (q (q (q (w 0x251416e4935926a 0x1fdc2ae87fc9493 0x1b4446584e89497 0x293651c81809197) (w 0x602527c4010ae1 0x294607f893f927e 0x2822529c0ff0f39 0xffc2764a55843a)) (q (w 0x2966143836694af 0x296e37884f30a15 0x286625f84c51431 0x292a35ac6b506e5) (w 0x13a427684c50802 0x297609a81809497 0x1d9252fc4bf09d1 0x2374344410b8216))) (q (q (w 0x237607a8a308d13 0x23fe2b888ff0a15 0x1b52530c51f0802 0x17ec3fe46d58dce) (w 0x602532c55d14c7 0x16dc5314a6791aa 0x1aac3494a638fde 0xcdc2fe87e68d27)) (q (w 0x298c25b854b0ffa 0x298e2db84590b36 0x10042b88a0f09cd 0x1fdc28f8a1914d3) (w 0x264453287f50ab2 0x17442e387fb14c6 0x239c2b84a198fde 0x29962008a639132)))) (q (q (q (w 0x195c52f8a5d0971 0x1b4439e87250dbe 0x1e7407f84670d9e 0xe143f689910fca) (w 0x171c3f68a190da3 0x173c3fa85d30ba2 0x29ae20085749433 0x29b609a80ff1499)) (q (w 0x147c262899114d1 0x171c25b87fb0fde 0xf8c2ac87f50ba2 0x1ff42af87f707d6) (w 0x1fcc50c837d0ac6 0x27e42314a198b9e 0x27e620083850ae2 0x1b7c5254a699322))) (q (q (w 0xe1423186cf0e7a 0x29be07f81809497 0x16cc35986dd0e35 0x147c2854a7186e6) (w 0x1b8449d846494e7 0x1ac6358837294eb 0x147c3f6855914d1 0x105c3fa87fb0fee)) (q (w 0x171c2e885cf1432 0x1fd44c88a4a94d3 0xdf421487ef0fda 0x17442e38a690abe) (w 0x1fcc50c84170b9e 0x148436e8a5a9433 0x7c0028a350c5a 0x118c23383c5083e))))) (q (q (q (q (w 0x1b04367889907ee 0x1b7c373873d0df6 0x10041c284e70dca 0x119c4ac84e6878b) (w 0x1ace35983728a43 0x1b0c27384a51131 0x1bdc39e87250dbe 0x278237ac4010dea)) (q (w 0x8ac2ad49598792 0x292e46685e4946b 0x186c25f85ab09ce 0x25b42754a5b8c3e) (w 0x20c53bc3f514d3 0x107c20c8a2494f3 0xfcc2318525004a 0x1b04367850b0a22))) (q (q (w 0x1b7c373873d0df6 0xe1427385210dca 0x14860aa84bc883f 0x237a360c0ff05b9) (w 0x147c20088ff0c12 0x1862367c7f50fee 0x1c41e646e589aa 0x1fda39ec5510a9e)) (q (w 0x42a46fc7f514e6 0x42e3f489bd0602 0x226437bc9770ded 0x131430c87fc92ef) (w 0x1fac20f8a25897e 0x153a53dc7f10f72 0x13c453d4a7d877e 0x128439e840114ff)))) (q (q (q (w 0x1fb43fa8a190fee 0x171c4c883790ff6 0x29fc39e4a818ba2 0x14742bf4a7f8942) (w 0x26f41ad85eb04ae 0xfec53f4a838fd2 0x28643f98a810a8a 0xde43fd87ed0fea)) (q (w 0x29fe2e885c71322 0x17443f685c70da1 0x29fc3f785d30fea 0x1fac51283c48da3) (w 0xf3c3f687f10f72 0x1b3a1e7c7f50fee 0x153c3fe84f1070a 0xf3c3f783c912b2))) (q (q (w 0xf3e3f687f50fe6 0x12dc2788a7b0fdd 0xfec1ef83e50a9e 0xdf44c883cf0a8a) (w 0x28642c287f30da2 0x1fec2e887ed0fea 0xe1444c43cf8b8e 0x1c8c39286c30d9f)) (q (w 0x1b461df85ab11a6 0xf3425c8a6d0f39 0xfec1ef837d08b2 0x264436887f70a8a) (w 0x165c2a8854f00e2 0x1fd450c87f3079e 0x1fec3f685d30fca 0xf3e2e785d10b8e)))))) (q (q (q (q (q (w 0x60a368c94308c5 0xbc41ad47238106 0x20c4b8818292b3 0x2606066898092e3) (w 0x170a0efc19f03bd 0x141c2e245c38a0e 0xad60d182b48b8b 0x77210fc1a1043d)) (q (w 0x141c2e041dd833e 0x150e28185428b83 0x151a2a0c5030a81 0x14142b645478a06) (w 0x26660cf89988adb 0x2792500c5071401 0x6944ee49e58a0e 0x277e0d289de93bb))) (q (q (w 0x13da2d0c5070b41 0x13ec29544f7834a 0x16ce27f85b28a57 0xf1a1c5c3690715) (w 0x66410643c786d6 0x14b627d852c841b 0xa9a297c4fb0a5d 0x65c0e342a78336)) (q (w 0x10961b68424838f 0x722211c36d0845 0x67427941c9832e 0x13ce27f8a1a833b) (w 0x107a27fc47d11b9 0x18b4002441f88f6 0x18be31780048c5b 0x12313c6270009)))) (q (q (q (w 0x190406340058c52 0x18a632f81a8818f 0x6a2320c6610351 0x19940d4465f8cc6) (w 0x6a633381a88cc3 0x18121b9c6af06e5 0x1cd430246638e66 0x199e39b86048ccb)) (q (w 0x1942302c72d0c09 0x1cec06346518e76 0x191e3928646818f 0x192231ec7110c79) (w 0x1aac32546498dce 0x1aae39786ea8c97 0x1932357c72f0d6d 0x1cbc337464d8e5e))) (q (q (w 0x181639786048cdf 0x1902313c7310c4d 0x1cc41b946418e62 0x1ade38f86ec86e7) (w 0x197a002c71f0009 0x1c7c358465f8e3e 0x1b9e38486ee8d63 0x1912330c7090cc1)) (q (w 0x1b7435e46458dba 0x1b2e36e86ca8d7b 0x1aca316c6dd0c59 0x1a7432146b38dba) (w 0x1a1e34e86868c87 0x4a317c69d0c5d 0x694009419f833e 0x6860d08012834b))))) (q (q (q (q (w 0x4a0d1c1a30025 0x1e6c00941ad835a 0x1b763e980128d3b 0x4a375c7db0025) (w 0x1f7c00946ed8fae 0x2e00581ba8027 0x6ea007c00f0375 0xdbc0ce40118022)) (q (w 0x11442d0419d89f2 0x13ce0cd84f28377 0x234a2d0c06d131d 0x2c0d146d18da2) (w 0xd141ab46ef801e 0x1c461f585808e13 0x14962928527124d 0x15d2293c1590671))) (q (q (w 0x18b4342471f8c6a 0x17a44a184648e4b 0x1cbe4b781828e5b 0xd3c318473187f2) (w 0x1cd64c685748e67 0xd6239bc62f0de5 0x22fc2f5473b8e3e 0x14743e9c35b0f37)) (q (w 0x1f5e2c0857d04ae 0x3c008800b0f75 0x1cbe39783f48fb7 0x12e23efc083080a) (w 0x3cc50f48bf882e 0x263e3548356924f 0x153a396c0f50e59 0x114430e4a1b8ab2)))) (q (q (q (w 0x29b611a856c944b 0x95c53fc2e706c1 0x2a1607a84649503 0x263430c85590ae1) (w 0x118c2d686d30ffa 0x2a1e28f83850da2 0x1cb2544c031033d 0x1acc380472d85f2)) (q (w 0x2a362ae873c9517 0x14aa547c9d30bd1 0x1eea320c6410dfe 0x15da37fc9eb0212) (w 0xb9c2ef836704ae 0x179438587210bd6 0x4d425c45df8e42 0x2a4609a84ba93d7))) (q (q (w 0x12da549c5bb0c31 0x15fa54ac417077e 0x18d42bb4a978ac2 0xc24519463586b6) (w 0x2a6e1f0854e9533 0x1fd42a283fb14f5 0x1fcc27884f50b3a 0x16761e78a190ff6)) (q (w 0x1f6a53dc91309d9 0x12fc30f47db8fe6 0x14cc2dc87da953b 0x8542a2857d13ae) (w 0x153c2a883df07c2 0x286650c87f30e7a 0x14aa54fc0230715 0x26f42f5452b83da)))))))) (q (q (q (q (q (q (q (w 0xdf2550c28d0a3a 0x13aa26fc4df09c2 0x2a964898aa38802 0x282a553c5d10ff1) (w 0x79c2f34a0b88aa 0x1512294c5290aee 0xa341b24aa98baa 0xeb41d4857c9557)) (q (w 0x16041d9857e955b 0x2ac6169812e955f 0x2a7e1fa8a9f07e5 0x16ca559c4f50a9d) (w 0xb0e2f285eb0586 0xfca55ac5cf0fe9 0x18ba55bc3d707a6 0xfdc1f9805b003e))) (q (q (w 0x119c06084249573 0x173c3fc4abb88c6 0x109455c86cc957b 0x30623184670182) (w 0x1fcc1be8429079d 0x179429585e8957f 0x1ac436d84d28a57 0x157c1e4854e89a7)) (q (w 0x1b6e14683668abf 0xfdc1f9805b078d 0x2b0e20084ec9583 0x15c42bb83dd1469) (w 0x157430f4a358a3e 0x28d4563c7f7158b 0x12fc3fd87eb0fe2 0x18c43814ac98ffa)))) (q (q (q (w 0xd5c48a84e89597 0x2b3e1fe84ea959b 0x2ab437fc6ff08e5 0x2b463f9861f12aa) (w 0x2b44569c4af0c3d 0x27042a783c90796 0x18ba568c55d0baa 0x197435a81830112)) (q (w 0x291c37480f90702 0x133c00a84ed149a 0x1e043ce87bb0996 0xf2c09a815102a6) (w 0x12fc25b84b9077e 0x2b563dc87eb0fe2 0x18043f381551409 0x2b5e1e584ba940b))) (q (q (w 0x16244694ad982aa 0x1b844a088bd08c6 0x255430f4adb8dbe 0xb342e14add8a62) (w 0x157456e890895bf 0x1fcc1fd84010fee 0x4d4537879c95bb 0x186c3ed82cd0672)) (q (w 0x22f45418a2b0506 0x1ba437086a90cba 0x25542738531155e 0x1fcc2ae861f097e) (w 0x29743ce4a2b8fca 0x294c23284170972 0x1ba436f865d1282 0x19b40e44a5389da))))) (q (q (q (q (w 0xe1c316852905c2 0x4e409b85890b26 0x3fc537846508ce 0x22f43ce87b90fd6) (w 0x19743498941131a 0x1ba436f86e30dc2 0x12fc26e84e70f02 0x2b7451587f714a6)) (q (w 0x1fec28485d70fca 0x17e43fe89910fda 0x14a63fc86010fce 0xaa4515c4b30671) (w 0xa142a787db0c3e 0x1d142ae85810516 0xfec20084030fee 0x16ac3684a539382))) (q (q (w 0x139c56a8417150e 0x1fec56287f715b6 0x1fb43fa83851322 0x1f9c29485db14a6) (w 0x1fe42fc87fd0c02 0xfcc2ae8a7c9507 0x1b7c56d896b0fee 0x294c54184bf09ce)) (q (w 0x1fd44e085db070a 0x18043fe87e70a52 0x1fb43fd87f90bf2 0x294e2e785299322) (w 0x154253aca7509d1 0x10045634a7d8b2e 0x174c52887e49507 0xe1425c81350f3a)))) (q (q (q (w 0x26442948a530fea 0x10fc4694a878fda 0x250445e80c108c6 0x139c36f86e112d6) (w 0xce2563c3850802 0x232c2334ad582a2 0x1f941c2879d01fe 0x294c3fa84bf0ba6)) (q (w 0x2a1c29487ed1322 0x2b6e26884e8950f 0xd5a56ec1510f02 0x1fa44de85e90c1a) (w 0x250439086d70d52 0x15840c6807a937b 0xa3455780b30162 0x100c3a28041137a))) (q (q (w 0x2afc3fb807d07f6 0xf2436783f907e6 0x1eec25d85d3077e 0x14a421887fb15b2) (w 0x1f9c56e86d30d8a 0x24ec37087fd0bfa 0xe14543841708c6 0x26443f68a530fea)) (q (w 0xefc54183f2937b 0x275a55fc3850976 0x2b02477c55d11de 0x67455b86f10d7a) (w 0x1fdc46f8401158e 0x1fac55f84b511de 0x1b142c284a10f72 0x105c23186d311c6)))))) (q (q (q (q (q (w 0x1fec4de87f5070a 0x294c4c88a870a52 0x24ec3708a5f0fda 0xe14543841708c6) (w 0x26443f68a530fea 0x13c420f87f48a53 0x2a74541873d0b9e 0x1ee43f587f10aba)) (q (w 0xb0a20fc3750fde 0x128c20c84e7119a 0x1882161c5fb0bfe 0x1b444fc85ab0ab2) (w 0x67435587170586 0xe1428f86f50a16 0x1fdc20085cf0fea 0x17fc3fc83cf083e))) (q (q (w 0xb0e3f785fb0ffa 0x1fec20f859d1431 0x180c3f389910fda 0x17ec3fe85ff0ff2) (w 0x139a20cc5290fde 0x1b1437083f3094a 0x107e23186d31276 0x14a43f785ff1579)) (q (w 0x16741c287f48b3b 0x10643fb8401083e 0x1fb43fd82c3082e 0xb0e29487ef1322) (w 0x157439e85970c35 0xf141e086ce8833 0x1b7c4b585cf0fea 0x10643fb840109ce)))) (q (q (q (w 0x1fac3f883cf06ea 0x1fe44c887ed0f72 0x1fbc2fd87fd0bfe 0xf0616184bf0a52) (w 0x13d455983e10e79 0x1d143908aa0878b 0x100c4a089090b02 0xe1420f846307f6)) (q (w 0x15742e983c50fea 0x17ec3fe85ff0ff2 0xe1455a43c58fde 0xf143fb8401083e) (w 0x1fb43fd83c1082e 0x1fbc2ff87f91322 0x1c4a161c2c30a52 0x15641e0c57114f6))) (q (q (w 0x1fd428f84010c3e 0x2b142ea87fb0fee 0xb0c3fc85f90ffa 0x1c2c56484ea878b) (w 0xfcc362896b0dc6 0x1eec084847306fe 0x17540a983bf0fea 0x1fdc20084b9096e)) (q (w 0xf3e3fe8ad9158a 0x12ec20cc54b0675 0x22426786ac883f 0x1e0407b84eb0306) (w 0x107c09a815114ba 0x244c2ec87e50f3a 0x15c438a87130cba 0x1ee43f587f10ab2))))) (q (q (q (q (w 0x2b643dd80150802 0x187c3fc86010fce 0x10bc2ea87f50a3e 0x120c2458765079e) (w 0x1fdc1e28475090e 0x18043fe87e7158a 0xb0c3fd87f90bf2 0x6021e2c2c30ba2)) (q (w 0x180455343cf923a 0x1fa408587d6883f 0x1d141db828d08e6 0x2abc1fd84031212) (w 0x2422085c55d155a 0xb72294c3b1076e 0x3ac27782f90b16 0x1a4c2ec87e508e6))) (q (q (w 0x2ab408584e70dd2 0x17e43fe85290aba 0x17544e0410b8ff2 0x12fc08584af0a9e) (w 0x2b443b2855d0ff6 0x1fcc1e289550a52 0xb0c3fc85f90ffa 0x14a456887650916)) (q (w 0x1ff44aa82c30ff6 0x1fcc1e287f90bf2 0x15c42ac8a5a8217 0x1ff42ea87f50a3e) (w 0x26343fb84010bf2 0x1fdc20084e70dc6 0x13be3f986fe89cf 0x12f41df8a691131)))) (q (q (q (w 0xdfc1c687bb02a6 0x11d4245876509de 0x1fdc2008a0509ce 0x13be50d857089cf) (w 0x17543fa89c10a3e 0x12fc27586e3131a 0x1fdc20084e7095e 0x1ff44aa84d90216)) (q (w 0x12fc3f987f90bf2 0xb0c1e2841f0fce 0x42e16185d10ff6 0x42c3f785ff154d) (w 0x53419d410b8586 0x36421b42c3843a 0xe1423143c58976 0x153c10a856c883f))) (q (q (w 0x85419d44e78aae 0x1af61df84ba8b3b 0x242439e85311381 0x32407445318aba) (w 0xdf2064c1310266 0x29b226bc4db09ae 0x136e2a7855707d6 0x1b4656086b90f95)) (q (w 0x10043fb85391211 0x3e423446f587f6 0x123c1be44218842 0x1724085448f8926) (w 0x126624c837c8dff 0x27ac53747178936 0x172c3f64745882e 0x11541f2889e8f03))))))) (q (q (q (q (q (q (w 0xf161e284b68f77 0x1fa630f856306f9 0x187a3f8c3c91489 0x16f430e48df8aca) (w 0x1d9427f87e491df 0x1872187c31d061e 0x22fc23444ff8bda 0x1b0c32e893b14ba)) (q (w 0xf141df86cf0d92 0x3fc27f85f70b76 0x100418785cd0fca 0x1fd41c28ac50fee) (w 0x23bc3ed87ed0dfe 0x13fe3fe810b11be 0xcdc19d80d70569 0x42c2e584fe917f))) (q (q (w 0x1fda27fc7f90bf2 0x14e628e85390ae2 0xc3c52e89a50fb5 0x185c2b280ff0bee) (w 0x14e42e6854f0fca 0x18bc35f8ac107aa 0x10841df8089011e 0x1fac1c283f307ee)) (q (w 0x197437f87f50f72 0x1b7c4a0896b0dd2 0x1bd427586e3131a 0x42c3f787f312aa) (w 0x270427f8781097e 0x1f9c3ce87ef0dfe 0x1fe42fc87fd0c02 0x3cc518430f8216)))) (q (q (q (w 0x126c3f8849887ab 0x1fdc20083d50eca 0x1fd44e08385158a 0x42c3f987ed0dfe) (w 0x108608585cb08ea 0xf541c285c90fe9 0x126c24987650fda 0x11d421089550dea)) (q (w 0x1e742fc87fd061e 0x1fbc3fc810b0fe6 0x286a187c7f90bfe 0x124e2b88421877e) (w 0x160a24cc4f10aa1 0x85419b44ff87f6 0x1bd607881808a73 0x186a37fc4bf1521))) (q (q (w 0x171c18747658ad2 0x1aac314410b8216 0x186a3c0c19d061f 0x11f454247b98aca) (w 0x2554549837c8fb7 0x1fbe50785748fcf 0x18823f9c4d70975 0x233427441bb8376)) (q (w 0x1fde1bb84e28feb 0x1ff6134826b0c61 0x6122c6c58d05b9 0x6341b148cd81fe) (w 0x119425581809323 0xd94140887e937b 0x30c31149eb86c6 0x282c1be49f98c52))))) (q (q (q (q (w 0x13b2294c55d0a52 0x292c2764a0588f6 0x28662b3861e9417 0x179a50dc3e706f9) (w 0x283c2bb4a45858a 0x294e2058a0d1497 0x186a52dc0f1144d 0x36c21b4a5d8b72)) (q (w 0x102c3f78a0c94d3 0x29ee52584ec94db 0xcea541c5870339 0x85c19d4a85843a) (w 0xf6c22282c0950f 0x59c0b281e70452 0xb0618088128453 0x1ffa1edc219067d))) (q (q (w 0x86c1284a918bfa 0xc045664a938126 0x19d41214aa18916 0x4fc0a0862e954f) (w 0xbf41a583569567 0x96412f8628956b 0x96412f81a8957b 0x4400787be957f)) (q (w 0x54419d4ac79016 0x2b1e0058ac69593 0xcea566c09504a5 0x36425b4ad18432) (w 0x3cc4ba4add8976 0x2b86156833692eb 0x155c2a883e30799 0x2b964b683f495c7)))) (q (q (q (w 0xd9a563c80b158d 0xd8a573c287062e 0xa041b24ae98622 0x2bb60a4817695d7) (w 0x1f4e132851f0fa5 0x187a28cc51903b9 0x73c1264aef8472 0xcec06b8336839f)) (q (w 0xc4418b8ac695e3 0x2bd609e818295e7 0x2bde2cc84510b85 0x1c6c15385fd0b65) (w 0x12e238dc2bd0d0a 0xb3415a4af992aa 0x2bf62ac857495f7 0x2bfe0d782731309))) (q (q (w 0x912580c94b0485 0x24cc1ad467f8cfe 0x2c0e06981a29267 0x9524d5c2231355) (w 0x24ca582c1a1033e 0x13743c5493385e2 0x186c1f584e2960f 0x99c3a44b098c3a)) (q (w 0x2c3633786289617 0x9024acc26512b1 0xa0c1b046758cea 0x1a7c49682da961f) (w 0x10dc22784ba9623 0x113c21b4b138a42 0xdf42148af8962b 0x13545128af88853)))))) (q (q (q (q (q (w 0xf8c2ab4b1786ee 0x2443a14b198aa2 0xe141fb4b1b810a 0xf0620083c0963b) (w 0x1004572cae509d9 0x2c8607f8464963f 0x1e42591c0910f4d 0x2c9641287b10276)) (q (w 0x289a593c5610aa1 0x10041fa4b2981fe 0x2cb604887a29657 0x228c231858f0a15) (w 0x9522c7c3851282 0x9ec41d4b2f8436 0x2c3754b318eae 0x2a72599c877001e))) (q (q (w 0x9bc0054b358ab2 0x9bc5994b3784ea 0x9bc3774b3984ea 0x2c3e14b3b84ea) (w 0x93259ec821001e 0x3c00581a1033e 0x2d063d6800e967f 0x1a725a1c7ad0015)) (q (w 0x2a225a0cb431682 0x2a26128824d00ce 0x2a2259ec0111679 0x4459f4b4395e2) (w 0x2d0e5a1833a967f 0x445a04b45841e 0x11642e14b418f5a 0x2d2630f8b478c36)))) (q (q (q (w 0x1542171c2e3066d 0x100c2754b4b8472 0x1fd63fa85e8969b 0x12f25a7c47b105d) (w 0xe144174b5181b6 0x277c5714b53906e 0x15945a388de96ab 0x2d5e4b684ec968f)) (q (w 0x170a21ac44f0869 0x15a457f468d8d1a 0x2d662b2855095ff 0xb2419b4b5b8422) (w 0x170634685c096bb 0x1a3626284c70f2d 0x2d7e434848b0ee1 0x15fa5b0c96b07e9))) (q (q (w 0xc640054b638aba 0xad419c4b658626 0x21aa5b4c9a516cf 0x1a36346878d09a2) (w 0x1ea5b5c5b50c35 0xfa605680b307d2 0x2d7246cc2ad11b1 0x8645714b6d8432)) (q (w 0x2dc610c855696df 0xd9a5b9c55912c9 0x2db41b14b758632 0x1744258843496db) (w 0x7345664b778b52 0x73404a824a959b 0x9cc5a0424b84ee 0x25542714b7984f2))))) (q (q (q (q (w 0x2dee22c84df07ca 0x2df61e5814f0975 0x2dfe1d2801b0079 0x104e20983750829) (w 0x99420ac51f0ae5 0xa141458b409703 0x2e16024812a9707 0x2e1e231894f07e5)) (q (w 0x2e263d985ff0f51 0x2dee30d8b7b0c3d 0x15745c5c5bd0c35 0x185c0fc85f6971b) (w 0x2e3e29d857d0b06 0x14ec3d687bb1211 0x1ba458d894c8f5b 0x2de43ce81c309d6))) (q (q (w 0xfec3cf82571706 0x1ebc3d68b8f16c6 0x14ec25f85cd0b92 0x1eb629d8b628f3b) (w 0x187a4a6c31906c1 0x14ec3d689090af6 0x1e765c68b410f3a 0x1eca5bcc55d0c35)) (q (w 0x103c1be4b838c02 0x2e3e12b88b4971b 0x151a5c8c1510971 0x24641224b93876e) (w 0x1cb6240872c972b 0x2e5e3d085fd0f6d 0x2e663b385d90edd 0x2e6e40984810ecd)))) (q (q (q (w 0x1dea5cec3b30a8d 0x1dba5cfc47b08fa 0x122c3af4ba18916 0x9d418383669747) (w 0x2e7c5d0885a974b 0x2e9e2ec8910973f 0x20f25d4c47d0ef1 0x2d3e2e685d9169e)) (q (w 0x17643da847b0f4d 0x86c4804bab8b9a 0x1941f780789203 0x1960bb817d0c3e) (w 0x94a5d6c5cf0f65 0xd8a0fbc1fd03ee 0x86451b4baf8636 0x2ece200880e9763))) (q (q (w 0x248a5dac0e30265 0xc545da4923868a 0x14044ee4bb78e2e 0x277e28089de93bb) (w 0x2bca27bc50109ed 0x62c5744af38612 0x2b9e0c78ae69773 0x2e8228cc0390a31)) (q (w 0x7945bf4ba188f6 0x2dfe0c58bae83cb 0x1bba372c5b70dc9 0x162c38d46ef8022) (w 0x2bfe0db8afe8e37 0x2aa25a3c1b5168d 0x11f41ea4aa98b96 0x2c5e1bd8b1687ab))))))))) (q (q (q (q (q (q (q (q (w 0x14925d7c1b9176d 0x24089452589f6 0xdd429841118222 0x14c60c781108227) (w 0xe14201808507ed 0x145c2d289c0976f 0x2b7e2cd8ade9777 0x55a59ec8211679)) (q (w 0x12e25dec0070012 0x100c3ad4bbf897e 0x1d0620187409783 0x143a5e1c30306c1) (w 0x6f41294bc5870a 0x140c282857e978f 0x2f2e1c288869793 0x2f36443851f1125))) (q (q (w 0x15442a78071043d 0x14b6565852c80e3 0x2b2e2a88b190ad9 0x2f3e441851f111d) (w 0x3c5e8c0111609 0x2cde1378275166e 0x2c00780110025 0x263457e4bd390f6)) (q (w 0x2f56259854e95fb 0x2de25ebc2191685 0x72c4b14bd985a2 0x2f6e1f7807a92c7) (w 0xb925eec0d10671 0x76e00480d103b6 0x27ca5efc1510321 0x17043b24be18512)))) (q (q (q (w 0x1c1404e47658ad2 0x3c00881a48e0b 0x1bba5f1c5010016 0x10143ab4be58552) (w 0x2fa60a88ad097cf 0x562330c6610d35 0x1a6e578833b00de 0xce25f5c51f0bcd)) (q (w 0x1fba5a8c15316a2 0x4dc31747ef8816 0x54425d4bed8272 0x14861e5852097df) (w 0x27025f8c27f04a1 0x25412a497992f2 0xa041438be497e7 0x2fde158833697eb))) (q (q (w 0x2d1a5fcc5d71381 0x23425fdc21517ee 0x12cc34d4bfd8816 0xcda600c55317ff) (w 0x272c4744c03855e 0x2d2e5a58aca9397 0x2efa602c2670e85 0x147c2864bbf882e)) (q (w 0x174c2fc87b2980f 0x2a22605c7b71813 0xe140604c0d82a6 0x303e2fc8bac8183) (w 0xbe424080f50c49 0xa8e15182dc8c4b 0x1dcc00780110ec5 0x6823b9c7730016))))) (q (q (q (q (w 0x1eb2608c0110016 0x2dec2c047ad8512 0x22ae45582449827 0x273a3c6c13b0f19) (w 0x44007800b0342 0x2de428385bd17c6 0xd8414187ad8f5a 0x2a2e545852e982b)) (q (w 0x1e3260bc40d06f9 0xa245b1478d828a 0x17ce2f98b629833 0x306e07f80f10edd) (w 0xa0c60a85f30c35 0x1be22f9c55d0f5a 0x3cc40246f98386 0x1b723d6cc1b0ece))) (q (q (w 0x21bc00780110016 0x2cce0088b3290df 0xfd260ac1c31305 0x221260dc2431232) (w 0x1ffa60ec8130386 0x17442e9881b01fe 0x2a8c04888d6983f 0x231646286f49843)) (q (w 0xe14611c09107f1 0x309e07f82de984b 0x2e02614c13b0de9 0x1432615c2650e1e) (w 0x30b62f385878b0e 0x2d6224cc5590931 0xe143984b59842a 0x30c61028240985f)))) (q (q (q (w 0xb82619c26506b1 0x68261ac0bd0542 0x260a61bc1050212 0x2044bf4c398122) (w 0x1a1c38e4c3b84c6 0x30f626e861c8d0f 0x30fe42e884f0f16 0x225e4fb88971071)) (q (w 0xd924fbc1f90521 0x279c4ac4c4184f6 0xa342c049e785e2 0x2040c14c438aba) (w 0x311e04087a6988b 0x1e02624c2050aad 0x132435947818b62 0x313618083569897))) (q (q (w 0x15da399c34b0e65 0x1ff438e4c4f8802 0x1641064c518b66 0x133426486b498a7) (w 0x31561e585568993 0x314e1208c530489 0x312a52bc48714ad 0x9943f64c4b899a)) (q (w 0x3166155833898af 0x316e17b82ed0c61 0x244262ecb230489 0x147c42a4c5f8292) (w 0x31760e18c5c98c3 0x156a631c95306b5 0x2440c1455b87ba 0x319e34982da98cb)))))) (q (q (q (q (q (w 0x31a613c82730cb5 0x179a635c0750cb5 0x17f440d4c6d8b62 0x31c60de82e098df) (w 0xd92639c3170cb5 0x1b7c5514c758316 0x9bc32d4c778ca6 0x31e663a8bb904ea)) (q (w 0x254a63dcb9f17f9 0x3ec3114c7d8b8e 0x9bc164865a98ff 0x32061b2836304ea) (w 0x196c641c5b916f1 0x321e1398279190b 0x244c2ba8b3509d5 0x322635286a7131a))) (q (q (w 0x102c6448c7d06b5 0x217412b8c8710ae 0x2172645c82f18de 0x2aba646cc6f158a) (w 0x323426f8c8f8aba 0x3236637885d10a6 0x1d3a648c51f1345 0x15d2645c27f1916)) (q (w 0x1d3c4c68c938816 0x196c1ad82770d4a 0x16e42ac823912a6 0x95c30e861f0b6a) (w 0x180c4274c95905e 0x215c64a8c9789ba 0x31bc42e881b1916 0x100464885709917)))) (q (q (q (w 0x254c1ab86a5131a 0x171c417858510b6 0x38408a4c918ab2 0x326e2c289a29933) (w 0x179c393898d149d 0x1c9e2ac8c9b0a3e 0x187c2d585b510b6 0x31bc42e861d10ae)) (q (w 0x217430e85b512a6 0x322c6468c9718de 0x322e637885d1036 0x14c20484450d59) (w 0x101c46380f701f6 0x210451f81831912 0x1a7c32987c910a2 0x194409d816502ce))) (q (q (w 0x12fc1a283590d42 0x596391874e80a7 0x321c42b80531929 0x31bc42e880504ae) (w 0x1e9c645878b105e 0x2abc4aa40539036 0x2b14301884f0aba 0x159432d416790a6)) (q (w 0x216c4a98726888b 0x187430f85ab0b6a 0xd14648861a8e4f 0x1a9a643c82f0f16) (w 0x16d44a98357154a 0xd1439384bf190e 0x59c42b882f0f16 0x217440d8c8b00a6))))) (q (q (q (q (w 0xcb40c0405398de 0x180442c41678ca6 0x2a962ae88568e4f 0x321e18e853b0bed) (w 0x14c645c7271035 0x32362e3872680a7 0x1872648c4570c39 0xefc3ef4c958b6a)) (q (w 0x18742dc8726992f 0x327613782750cb6 0x13743d688b1109d 0x4ec3914c9f98f2) (w 0x1ba432e8c9f0f16 0x102c64e84bf09d6 0x9f442b827b0e9e 0x31bc42e881b0f4e))) (q (q (w 0xb4430e4c9d80a6 0x32860ff8b62993f 0x328442b89d318f5 0x264c3a78c9f0cb6) (w 0xd941b0818d05ce 0x216c637885d18f2 0x327c1b049d380a6 0xf7c053841098f3)) (q (w 0x1dbc5cf88c498f7 0x187c2d58445062e 0x31e442d88050c3a 0x21744e9878b0276) (w 0xd84173881b18de 0x23163d38c9d00a6 0x22c46148b07109d 0x2e7c27486e90cba)))) (q (q (q (w 0x12fc402876f0f5a 0x274e5578c129163 0x3182583c8530ad2 0x16ac2e085e70b9e) (w 0x13ac370861b117a 0x2c1c42b84450816 0xc5c0c7865b0e9e 0xd8417388b10622)) (q (w 0x31bc42e881b06ca 0x231425f8c9d00a6 0x26ca029c7a710b6 0x14e40d80530c02) (w 0x2172222c0fb0309 0x1cf2458c81b0bfa 0xe6c29748c5881a 0x14321cdc50d0a22))) (q (q (w 0x1bcc314819d03d2 0x21c046862f0c46 0x14be0e18241048e 0x14324d9c0f718fd) (w 0x6741cd4b07833a 0x304e18983628737 0xcac29782590481 0x228c47e829d0542)) (q (w 0x180434f88c9125a 0x254c3d381c306ae 0x1f24428884110b6 0x206c6468805105e) (w 0x268a297c0530fda 0x14be297881b0c02 0x70c5c0829711f9 0x15642ae88571346))))))) (q (q (q (q (q (q (w 0xc9442784dd0c3e 0x201442d86030c02 0x1e2c45880530fda 0x20bc40d852f068a) (w 0x30fc2da8858852f 0xd1414b86030c02 0x181c40d882f0a5e 0x5fc3d342979162)) (q (w 0x30a64d987a68a5f 0x305a61fc57310ad 0x15742c08aaf0dca 0x97412d88570e9e) (w 0x261212dc25710a6 0x78413088570aba 0x95c12d808b128e 0x21041238241003e))) (q (q (w 0x14243e4885310a2 0x306442b4c178386 0x1cda60cc51d0a3e 0x1434287819d004e) (w 0x306464288568e6f 0x1c642d94c198a3e 0x17ac0ce84830dce 0x2d8a38cc50d0bce)) (q (w 0x147c60c88570506 0x27f438c4c198a3a 0x305c16f4c61917a 0x1c8438c4c178386) (w 0x305c347892d11c6 0x216c3038c610cf2 0xa7614e81c310b2 0x96c4a3808d0f4d)))) (q (q (q (w 0x210412382410116 0x216c17b87c910a2 0x22c0c387a6928f 0x67437883890c5a) (w 0x27f44ad850d0a1e 0x21044a386790cfa 0xcb415081c30f92 0x3064195829d05b2)) (q (w 0x1804301884f10b2 0x14c3f688b1052e 0xa76402885b1036 0x91c0118ab30f4d) (w 0x8e3e488410662 0x1cdc150c0f70f4d 0x20140e187c91082 0x18b24a3c0530fda))) (q (q (w 0xcbc4a38389018e 0x1b2c21180230416 0x120c16386f10de6 0x179c2f58719033a) (w 0x1a5c390850d0a1e 0x1a2c496867b11c6 0x1f2442082db0d1e 0x20140e186030c0e)) (q (w 0x216460c80530fda 0xa5c42d881b0c02 0xcc2011c29d1162 0x1a4c31c82e10a5e) (w 0x1bcc0ce850d0dfa 0x91c120825b18b6 0x70c42c87c910a2 0x5043228100818f))))) (q (q (q (q (w 0x9c0ce87370de2 0xb84286850f186a 0x1a5c48d89fd0662 0x210406386770cf2) (w 0x31e17c81c30f92 0x1bf43498c2905c1 0x18a4379819d0a1a 0x31c105820718b6)) (q (w 0xa7401182ed05ee 0x214442081c31832 0x14c3f688050f92 0x213c42d82971162) (w 0x206c30088590c06 0x31e04887ec8047 0x206c30080231345 0x234043862c8047))) (q (q (w 0x206c64680228203 0x89c10382408047 0x161460c8b06840f 0x1c2c5628c3e8417) (w 0x81c3c588c909ba 0x81e113822f068e 0x238c3908a450e31 0x96e16d868f125a)) (q (w 0x22c150801f0c59 0x252c349824705c2 0x6a4379820b0dfa 0x96c17682f718b6) (w 0x21040e18c19040e 0x181c40287c910a2 0x14c3f689a310b2 0xc9c19282971162)))) (q (q (q (w 0x1804301884f0046 0x171c42d40239036 0x206c30088590046 0x14e2ae85808047) (w 0x6a6464870b1701 0x2dda103c7ad0f4d 0x18a206cc5a901b2 0x23d4121420b9366)) (q (w 0xdcc36c848c84b7 0x8cc11c8552852f 0xa862068b8c853b 0xb1e14582850cb5) (w 0x186a1a3c2791941 0x18044db437385a2 0xe2601182d71036 0x27d2211c25709fd))) (q (q (w 0xbcc3c1448d881e 0x14be2fc886689ff 0x21a2322c725054d 0x273233bc893098a) (w 0x235c276468b84c6 0x1b660de88e88d2f 0x193e002864f028d 0x614378c8f5048d)) (q (w 0xda41b684688e33 0x66c06186448e4b 0x3fc5248a6e8c8b 0xd4e33083528e6f) (w 0x14ba330c4a3143d 0x11d4097452f8bf6 0x235e1c289be9163 0x2fca332c6b30cc9)))))) (q (q (q (q (q (w 0xffc51848f58432 0x31c21c0c38108f2 0x19cc10649479236 0x251c32b49cd8c5a) (w 0x13a423d8758928f 0x1d045024a45969a 0x2f0450247418f2a 0x29143a084d11126)) (q (w 0x100c20087548e83 0x21ac2ff8890948b 0x1a2416e4ab38a5e 0x2c1e03b837c8d13) (w 0x1d9a5a6c0910f3d 0x1daa160c9bb0582 0x1d7a4ddc9bb13f6 0x27ee22f87ad01ea))) (q (q (w 0x612593c215164d 0x2e060798b778122 0x134a5c6c00f1821 0xc74097443d887a) (w 0x3c0ac4bf3808e 0xb0c3754c118022 0x26cc3e54c178bfe 0xa2c3774c19810e)) (q (w 0x21dc5994c29850a 0x1d6417987469667 0x1cd639a8658986b 0x2a8a61fc26514d5) (w 0x293a62dcc3f141e 0x2cb2507caa3141e 0x292c5514c6184ca 0x24544794a4b8802)))) (q (q (q (w 0x17e442c4c6f9546 0x88c0f1835298e3 0x8545c64c79857e 0x2e34608833e98ff) (w 0x2a8c1ee83c69823 0x1ad2642cc3f1656 0x23f2646c4cf0996 0x2c72454c2471152)) (q (w 0x2eda5cac1c3172a 0x17f44354c9d92d6 0x213c07f8806993f 0x188c0f586289947) (w 0x24c64988c2683d7 0x1982652c215117d 0x24c41ad4661894e 0x1844305892e9263))) (q (q (w 0x19744a089bc925f 0x13a24dec6e90dbe 0xcea330c9bd0cc2 0x53462f49bd8426) (w 0x329e1fd80ae98bf 0x32a6003800902b1 0x32ae42785ff10b1 0x3042656cbe50671)) (q (w 0x1743274c118dde 0x32c616686ee995f 0x32ce3ad85f90ead 0x223465ac5fd1049) (w 0x5160a287fe996f 0x231264fc603193d 0x274a462c0530aba 0x32e65e489d38aba))))) (q (q (q (q (w 0x4a24d3c9a705c1 0x17ec3db4cbb808e 0x25ac4a080c0997b 0x2f160e18bc48183) (w 0x32fe179847b0bd5 0x2192660c2ad0671 0x5d2661c88d0bf6 0x13fc3ca4cc58f76)) (q (w 0x331e11c80ac89ff 0x332619b829b05c1 0x205a665c21d18a9 0x17f440b4ccd8c02) (w 0x33461198b8c999f 0x60a669cb1d0f5d 0x247457a4cd58276 0x334c3d34cd7898e))) (q (q (w 0x1b7c32e896b0306 0x30143d84cd38dd2 0x6c40da8292980b 0x336e0c786da99b3) (w 0x209266ec0910f41 0x327c4904b0b9616 0x1e8430187a89243 0x2cf42fe87e2993f)) (q (w 0x18042fe889099bf 0x20ac2fc882699c3 0x3ec4e64ce399c2 0x218a4e6c061017a) (w 0x2143a74ce58bf6 0x8142ac88f099cf 0x33a61e581aa91e3 0x1e9c3da847b14a5)))) (q (q (q (w 0x301660287b10e86 0x33ae2ff8603104d 0x33ac40e860110cd 0x1dc42ff877899db) (w 0x201c30187fe8ee3 0x3cc23e866099df 0x3c00587ce8cc3 0xa340c847cf8022)) (q (w 0x28e2678c36306c2 0x33d65c08cf38802 0x244200813b1475 0x33de3ae87770ed2) (w 0x33e641286011111 0x220267bccf719ea 0x33d44ba8cfb870a 0x334c2764cfd8122))) (q (q (w 0x1f3a67fc0910802 0x122c41447cf90c2 0x340e5c683369a03 0x224a682c51f106d) (w 0x1da2683c77d0916 0x2e043db4d019a02 0x2e043b44d098efa 0x197468485fd0f42)) (q (w 0x31143d34d098dd2 0x6341b34d0b8e9e 0x343e1818b3c9a1b 0x344614082831489) (w 0x1e12689c5fd0e91 0x1b6c65a4d158bfa 0x10046898d15031a 0x1b6e27684d10806)))))))) (q (q (q (q (q (q (q (w 0x344c688818d06c9 0xc0c2018d1519be 0x1b6e26884ed0db6 0x1b6c65ac1171a11) (w 0x337e140835e8db7 0x1b6e36d8cb509d1 0x2444ba85d71795 0x1b6e36d87b7196b)) (q (w 0x1a5a684ccf510c9 0x222234bcb1b148a 0x1b6a67ac47d19ea 0xe144ba46db88fa) (w 0x33f623e8cfc9a23 0x1c23b2c1b50ec9 0x1d944e080718aba 0x24a46874d138bae))) (q (q (w 0x63430084dd1322 0x344c34b8cf519ee 0x3cc23e8117047e 0x33b436d85d30b9a) (w 0x24468846db8ba6 0x175c2fc888319eb 0x32d62e9847d196a 0x2e340a8830319e1)) (q (w 0x1d945f283370672 0x33f267bc9610be6 0x32d42e98cf70bae 0x33c267bc1170db6) (w 0xc0c562836302d6 0x2f9419b8339171a 0x33c64b085f30eca 0x33c423e86611a11)))) (q (q (q (w 0x1b6c65a85d319ee 0x169c26d46db822e 0x29a22d3c4bb097a 0x13745c88339162e) (w 0xa2434b4a6982a2 0x1b6c1838361050e 0x64234bc47d01e6 0x14ec10146db850e)) (q (w 0x33de0c68aea996b 0x2c7a67ec4030ead 0x173442d4d098122 0x34462458d0f8bb2) (w 0x26dc68ac5f910b9 0x1a5c16b85d91a2f 0x1b7c2018b609a33 0x346e10e855696c3))) (q (q (w 0x1c45f0cbe119e1 0x8fc2e989df0eca 0x277e68c85f3022e 0x147c68484210781) (w 0x1764687885510ae 0x1a5c68885d71382 0x2e0a34bc5d313be 0x1a5c4efc7a10ba6)) (q (w 0x302e34b8c0a99e3 0x1004276858f0dbd 0x147c2ec87a70b1f 0x1ec43d985cd0f6a) (w 0x33c460585d317c2 0x1a5c2eb87af022e 0xa4a08bc6971756 0x4f440e46978472))))) (q (q (q (q (w 0x99c2bb4bab8f0a 0x1df2605c51f0816 0x90a678c7690bfa 0x174c6714d119636) (w 0x17e42e987789a33 0x228439f4d1d8efa 0x347e1b0899104ae 0x1da42e986010ef1)) (q (w 0xd8a54cc1171532 0x100458e4d21831e 0x222444180911a47 0x208c66e8d229a4b) (w 0x34966928601104a 0x349e4148601111d 0x33fa694c5d30b9a 0x1e4c42c813b08f6))) (q (q (w 0x349267fc6011112 0x206c200847b16ae 0x344c2ec8cff104a 0x177454c8d19047e) (w 0x277c2e985d71a52 0x22242ff88649533 0x224c2fc888e99ff 0x34662e985cd1a27)) (q (w 0x3472692c5f90ef1 0x2c542904d1d822e 0x2962694cab315b2 0x17e43f14a59831e) (w 0x90a696cb331a57 0x20465949039206 0x81412b81351206 0xaa44c58bc30672)))) (q (q (q (w 0x2a6458785d31a5a 0x32ce68e830919b6 0x2d2a696c29306c1 0x34b2697c361042a) (w 0x8fc6598d2f1a42 0x270468e83091532 0x1b7a659c5d70ba6 0x13442748c9d993a)) (q (w 0x17e43c988830eae 0x1d6c64e87409a5b 0x177423d8d2d110e 0x28cc68c82d71a2e) (w 0x17642eb85d30612 0x327668e8cb315ce 0xde41e484db0789 0x187c0b5833a89b7))) (q (q (w 0x2f8414986970466 0xd8c0c883610ba6 0x17405e864e97c3 0x6142ff81c51967) (w 0x19741228d1f0306 0x1dec60587151296 0x1de42eb87750b9a 0x2f8414485d30eee)) (q (w 0x64439f815b0102 0x45c11f87610eda 0xd8c1b082570646 0x2f520e2ca99193a) (w 0x1b456281590aba 0x2f9419b833903b6 0xcea3b0c961161e 0x1a5c119861f1802)))))) (q (q (q (q (q (w 0x175c4e087610526 0x28cc1b0823f0ba6 0x71654c8c9d038a 0x1db63ac8c931115) (w 0xcec09a8b1b0305 0x1974121820517ab 0x1db404087151296 0x1db61b082570eb2)) (q (w 0x15d45f0c47b10ad 0x263436f8c0189da 0x2f5432c8653148a 0x30025eac36104ae) (w 0x19f446489130e16 0x8145228b1b0486 0x2d242ac876d17aa 0xa242e985d90b9a))) (q (q (w 0xd8412b81c50362 0x240a0e2ca99193a 0x81409a876d8122 0x2fd45eac3370672) (w 0x25841b08257038a 0x1dca0e2cc9d1532 0xc24185830717f6 0x45c64e81c50606)) (q (w 0x1edc60481c59532 0xc24690430b838a 0xa244e087608ee7 0x30123b0c3610bae) (w 0x17343da851f0bb2 0x1d843d885d70f5e 0x174c3b9830b1466 0x2a640e2875f0612)))) (q (q (q (w 0x206a08bc23f022e 0x1d620e2c76908fa 0x8ec5ed430b810a 0x1d8611f88968477) (w 0x1d923b9c2d713f5 0x34c5ee48978be6 0x2a660068d2893f7 0x14b24c2cbc91309)) (q (w 0x35c0ed452d89f6 0x156e27e855a83b7 0xcea5edcc1719d5 0x2a646714bdd97fe) (w 0x136e2af84da9533 0x2c725fdc40307e9 0x1ac5894bff8806 0xcdc28286ee9803))) (q (q (w 0x2e324c5c98b0aa2 0x1bbc6814c05846a 0x305e2e1861c9813 0xd8a64ec51f14a5) (w 0x346004d038606 0x15dc4738b1c9803 0x34661c287ae9a2f 0x1d2268ec3851045)) (q (w 0x34863ab8d1f8c02 0x1de4694c6010ed1 0x1d2430187509a5b 0x34c63628b1c9a5f) (w 0x42a699c7251081 0x27cc08b8d3584ea 0xb94081852693e7 0x34de08382e48a4f))))) (q (q (q (q (w 0x206a4c5c2191315 0x262c671481b88f6 0x34e64e0836104de 0x34e41ae8bd719c5) (w 0x175c08b810b13e6 0x9d44e0898a93e7 0x175c085836504de 0x27ce671811713e6)) (q (w 0x34e6085827d06c9 0x27ca69dc47b10b9 0x17e444649f38ba6 0x34fe2fc88929a7b) (w 0x350644082670ea5 0x258a6a1c1170215 0x27045a3898b04ea 0x262e2e989f31a86))) (q (q (w 0x3516411860310c5 0x20a44128c9d1045 0x22245e78a52993b 0x2f4a64ecc9d0c02) (w 0x18ba5e9c65b08f6 0x2e0c3d0407f80fe 0x2cf43008b329707 0x351e3008822967b)) (q (w 0x9ec1b04d499106 0x34826a5cd430322 0x32761b08257193a 0x262c5cf8d4b1322) (w 0xc0c1838b3c9a97 0x27cc5a3898b1a96 0x353612b83609a97 0x32726a7c6011049)))) (q (q (q (w 0x262c6a5818f0612 0x2f865f0888a8613 0x206a64ec6011051 0x1c9e693847b0e4e) (w 0x20a2184c98b0612 0x174c184481b9036 0x352e13a83668613 0x25445d2898b1679)) (q (w 0x174c1848d031a86 0x3bc076807e8613 0x3be2ec830880ff 0x15740298c7b0a9d) (w 0x2cfc69c89c1130e 0x2bfc5e48bc30ba6 0x3bc6a1823f04fa 0x2e32077c5d713e6))) (q (q (w 0x15644804309841e 0x261e0d08aca9203 0x91a4c5c3010fa5 0x2b0a4f9c24118c2) (w 0x34142f54aff9226 0x1b8435488bd11e6 0x2c4a5d2c4ed0dd2 0x17e44924b138796)) (q (w 0x2bfc3534bc98dd6 0x2acc0a9833898c3 0x176454c8bc9055e 0x17641c44a998ba6) (w 0x338a681c47b18f7 0x20ba54cc5d31532 0x174c41d85d90b1e 0x32b2682c8370a3e))))))) (q (q (q (q (q (q (w 0x3412109c33b0426 0x1dba656c0ef169e 0x1f4c180851f0b1e 0x1f4c18087790bb2) (w 0xc042008ba49a0b 0x3bc2e98d050eea 0x220a5d2ccad0216 0x2e62682c8630bfe)) (q (w 0xb5c5d2847b0916 0x2e960068b129733 0xabc0d04d398bb2 0x2a146a1c33b0672) (w 0x1b44e089c4950b 0x354654289c58ba6 0x2d2412085590351 0x149c10281b1037a))) (q (q (w 0x5641578c0303b6 0x2f6c48f415984ca 0x1f4c17381590292 0x34142e983230216) (w 0x163c37541498ba6 0x1b7428f85d3174e 0x2a146a8814902a6 0x5265cc8cad1532)) (q (w 0x34e20accafd0aa5 0x176465541a98ba6 0x32aa0edc1550ba6 0x174c5d385d902a6) (w 0x52423d8a8503b6 0x174c0d48cfe8293 0x19d41ac41a98292 0x6a60d48d4283b7)))) (q (q (q (w 0x554293c5d319fd 0x1bb40a985268b1f 0x5260a481a90b1e 0x12ec20b84bf14e9) (w 0x149e1e581a9897a 0x163e40b86031061 0x147c132840114f5 0x351453acd030ceb)) (q (w 0x42c077858f14f7 0x4ec6694a858292 0x2cb427487870802 0x174425d84bf09ba) (w 0x1e8c300883b0796 0x42a57ec817169e 0x25ec4634a7594ea 0x3422463c4bf09ba))) (q (q (w 0x231c25d8b99877e 0x29d43d78d0304ca 0x2a640778a8515fa 0x20ea542c1490216) (w 0xefc30084bd0862 0x20c45a78b2d163e 0x1f1c40b810b0c06 0x2bf6542814901de)) (q (w 0x3845d3c1890251 0x32ae2e98cec97b7 0x10c425c8d03118d 0x180c30088631106) (w 0x2a6453a88230dba 0x2bf41328a850292 0x174c41d4a758216 0x19d4542c8170c02))))) (q (q (q (q (w 0x2bf6077810b0292 0xd6434f865318c9 0x4d457e87af12f6 0x2a1453d814f04ca) (w 0x29d4077810b0292 0x1eba0a7c1491a06 0x1b744638add1732 0x340c08582650cea)) (q (w 0x524542814f1956 0x107a0a7c0ef1532 0x222233ac6df1282 0x231e41286010ba6) (w 0x84a0a4c149029e 0x272c2a881cb0a0a 0xcfc15889c1042e 0x95c480414f842e))) (q (q (w 0x1b8c4c685770ae2 0x351428f840109da 0x71c541850c8427 0x18bc17f866b0de6) (w 0x227446985eb0c4e 0x1b8445188bd1136 0x2b5a0e3c51f0dbe 0x71a10bc4e9097e)) (q (w 0x14429380fd01f2 0x8fc16b8c7b042e 0x18042e98882838f 0x277c0e382179046) (w 0x31520e3ca850426 0x340c0e342138436 0x27140a480ef029e 0x864157833e838f)))) (q (q (q (w 0xf042108a468563 0x2704210c401070a 0x244423d84208a4f 0x69436e851f0bb2) (w 0x189e10c8af08843 0x174c2ec85270711 0x189c10b8d030a3e 0x71e0a481c70842)) (q (w 0x219210bc4dd0971 0x231a210c8250c06 0xac4376414f829e 0x71c0a4814f118e) (w 0x271431386ec829f 0x71c0a4814f118e 0x20a452a888e8293 0x2c4a0a7c6030bfe))) (q (q (w 0x53c434800d14aa 0x1d6454987fa838f 0x248c12b826d04ca 0x12fc26e87950802) (w 0x17f41e588930976 0x53c43481c71052 0x174c447414f907a 0x350a0e3c8690bfe)) (q (w 0x52444580ef029e 0x2a8c4b686ce8a4f 0x12f425f8627877e 0x149c69384310972) (w 0x216c0a78013038e 0x3bc0a488851116 0x5240e3414f8bb2 0x54c0aa8012838f)))))) (q (q (q (q (q (w 0x53e0a78149038e 0x5240a785d31a4d 0x53e26186b48293 0xac410c81a3067d) (w 0x149e1c28882838f 0xf32335c76500e1 0x1fee2ae854f1432 0x1fec44dc3e10799)) (q (w 0x72c12647fb8a9e 0x8746a1489d84f2 0x27046768ab3139e 0x350a480c1490ba6) (w 0x2c4c0e3497b950e 0x2e946a149c58562 0x2866166861c93bf 0x29d66718ad91a85))) (q (q (w 0x240467185211a85 0x2f2c2fc852694f7 0x31c442e452788c6 0x11ec46585269507) (w 0x29ec20b85d91506 0x149e4808a75097e 0x19ac48085d913bd 0x232e29389c10292)) (q (w 0xc0406e81031a59 0x170445e85e905a6 0x186c37085ab15be 0x12fc26a84af09d2) (w 0x1c9c0d08a85158a 0x273c4e282130a9e 0x149c46585d90aba 0x24040a480ef1382)))) (q (q (q (w 0x14f402583bc81bb 0x2f2c2fe8d1c8097 0x3762e980dc8207 0x149e41f84d10f0d) (w 0x271c55981531791 0x170667189c101ba 0x1fea465cb8f0dd1 0x270406e855d138e)) (q (w 0x187a3fdc1490b82 0x24062ae854f0966 0x5244e085c10ff6 0x2445cb40dd81ba) (w 0x3762e980dc8b83 0x1fee3d8898b0ebd 0x94c12a81f90611 0xde41f183c48613))) (q (q (w 0x140c282857c9317 0x23cc132892a8a07 0x277e21789ec938b 0x81a53ac94b048d) (w 0x150c1de42078ee6 0x29ee1418b8c8ee7 0x261a34dc69b0aad 0xce433541ad835a)) (q (w 0x6b60d281ac930f 0x2bc059823700f5 0x2a162e388be846f 0x4ac09882cf01d1) (w 0x2a664dd88009527 0x2cb441b8c151001 0x20c3ad4ad78f46 0x2c4e5b084ea95fb))))) (q (q (q (q (w 0x1c8a5b0c403010a 0x1f3a48ec403123a 0x1c425c7c28b050a 0xf961f0829d07ca) (w 0x2192388c0f11841 0xc5c6a54b998802 0x2f2613f8252974b 0x1fda62ac9370301)) (q (w 0x10043d847f786ea 0x1c1e383889498cb 0xd6a44ac18d1881 0xa1c5ba4c418582) (w 0x4f609e86f496eb 0x31c63a981c30e8d 0xc8253cc40314f1 0x95c5a14c7b8316))) (q (q (w 0xfac1f089649957 0x30c612b8c30995b 0x334e44081c3101d 0x33fe53c84ad1239) (w 0xd6a49bc93716ed 0x23246884cab9956 0x9f45a2890e9a07 0xa2453d496792ce)) (q (w 0x15745bd854494f7 0x9d43774d0592c2 0x86419b8b43055a 0x14ec2be4d1192c2) (w 0x34e632e81809a3b 0x1e7a6a5c1f91665 0x269a103c7ad040e 0x24f423447ad8386)))) (q (q (q (w 0x354e1c284689aa3 0x30e26aac03103b9 0x296c4034d578386 0x201460a88549ab3) (w 0x20c0c24c158f4e 0x357610c869a9ab7 0x1ad211ec20f0479 0x60a242c4850912)) (q (w 0xf742ba4d5f914a 0x101c36f870b09d6 0x358e0c980ac9ac3 0xfda6b2c0910f65) (w 0x130c2754d678122 0x102c04e4d6987fa 0x35b620088889ad7 0x13b26b7c96f1655))) (q (q (w 0x32241ad4d7199fa 0x352e1198d4a9ae7 0x20412dc25b0309 0xfbc1f5817c9aeb) (w 0x48e24f837d0246 0x1ab21f7ccf316ed 0x7aa224c4490172 0x2f402a822d0032)) (q (w 0x61404d809d0306 0x26aa00cc2bf0102 0x2f402e802503c6 0x6140c182450486) (w 0x15615f865d1296 0x2f4012805d0c5d 0x2ddc0c182450486 0x27604886531192)))))))))) (q (q (q (q (q (w 0x22420f5c1ed0a59 0x12fc2ac86130c3e 0xd6c02a8358845b 0x2e40c040558d52) (w 0x2ba05cc0ed0232 0x3940b680ed8542 0x47407280ec893f 0x4762e4888281db)) (q (w 0x184e18b83111665 0x1912356ccbb1665 0x2e4455949ab8286 0xbcc4084cbb99c6) (w 0x5d409280b499e7 0x3c44db412580ee 0x11346488cba82eb 0x20443a28b20889b))) (q (q (w 0x19744a088830bae 0x291c37486df070a 0x14a4444840109da 0x11d443b8ced0792) (w 0x152c30f4745877e 0x10dc06d83389aef 0x187a6bccb9102a2 0x35e41e68d7b8ac6)) (q (w 0x21643d9844d0e8a 0x1fe468488888e8b 0xefc19f82190afa 0x35e42a5833e9af3) (w 0xf2406d837d076e 0x338c5598437096a 0x1ecc23a87451976 0x1d16226887711ca)))) (q (q (q (w 0x12e2472c65d0309 0x60409a83cd08d6 0x22f45474d7987c6 0x5d46bc4a8f8cae) (w 0x1ecc23a8301151e 0x12443bc888f08be 0x1d1443b861f07c6 0x5c02b8448951f)) (q (w 0x24140c081190236 0x1cac1eb865d0c96 0x3c42f488d10fea 0x187440885ab05f2) (w 0x1de4547883b01de 0xf8c1be8491072a 0x21d443b888f0c3e 0x113423a87d91092))) (q (q (w 0x187a547c7450f66 0x21dc547848f07c6 0x11ac65d43e38e8a 0x2aca1f1c74507c6) (w 0x2792247cce317de 0x187419c82cd0bde 0xd6c63c83588e8b 0x194c33d869f048a)) (q (w 0x2440c189030cb2 0x2b7c30e4a8f84ca 0x8644e083370b92 0x2224547810b16de) (w 0x1f6443a88770a52 0x1d1409a83230c0e 0x56c3d9848f1af6 0x1d1622683e317de))))) (q (q (q (w 0xd844c8821919b1 0x17bc2e182d1146e 0x1d1441d8ac50c3a 0x123e1f1848f089a) (w 0x33b425b846b0789 0xf8e22683e3091e 0x11365be82c319d9 0x1fc41be43e387c6)) (q (w 0x21dc4aa84b7084e 0x1d165628888891f 0x4d425684bb10cd 0xefc2a982051206) (w 0xcbc33349918ab2 0x2741218183095a 0x1c54385894b0cba 0x1f6442489910aea))) (w 0x66787ea 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(12,3189376807222061793794119817057447900182994961),(17,117660227911766),(37,4888595568657767060404891605606545),(41,139104395854000),(42,8782530966338704686193726175043598),(50,76472675432724834878128272),(56,9335137993064527020204),(63,1012654900665982928595003252751),(78,124836680609126723541549087),(92,86448526675474818955157523),(96,68623707732133950399835851584589807650),(99,963865983540518927),(100,534854176828936409132123234440),(108,9003105606939358675099),(110,1117019163707097209),(118,40047618158598491807209221849269518476),(119,16644579511),(128,122406174417886809864421391),(129,1135033562417520711),(133,1425454),(136,117659959230615),(137,9335142504912639361225),(139,12953509935),(142,136905438937190),(145,4807495642315481899311115673985172),(146,36558171682014199202284711022618157201),(158,10551947467966604615705),(162,6863008500583537827867),(164,1117024664419754118),(167,123314123368391716492607554),(172,15680642283243920031792),(178,10552501459652729626650),(179,1860019085119840278),(186,513457638600810519),(206,23757471843),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(212,8080583716077814079510),(213,92918531571846),(214,1135039057291722886),(221,9335169523761758757043),(226,963872585039945786),(227,6899906538516784431238),(228,10847144907794660253702),(231,1040428282691272873),(236,1035927981531660455),(237,2398346971951317467174),(238,1035927981128999046),(239,1035927981531652230),(242,1188999232510689289),(245,297137347494716231541116469282),(251,128104850071694),(259,117659959230487),(261,16616688722534411402086030355577626634),(262,1342104577746755594),(265,124259512213643),(267,1139531116342124698),(271,837765199746654346),(276,25942769225122153660684405521167855167062856146970),(278,1089933789302071357),(283,515044717463179285298995609736),(285,130302598029450),(286,8707705472689995358348),(293,788223404620783751),(301,1771099123350428106766),(330,1080969475564880016),(331,2434136767347830231678982132613144),(334,13557440685),(336,1085492868750647441),(337,11437499272096421175318),(339,11289920815357093109778),(344,842273747377537171),(346,1089971177462849682),(352,1116992773347090489),(353,12550643851),(355,8892294512816187121750),(369,102816753836202),(388,68915671633582329186009230),(389,1116971880478531599),(391,13097638680886774136866),(419,1139543209292456105),(425,2515266397298923014271456770277404),(441,139104060121269),(448,5839069206),(452,14362820694),(453,12027736550504451858438),(461,7302553929377092452842147573727270),(480,62129655578712),(482,8929215044004330766538),(483,1486237360156401674),(487,414375148263784470),(490,391857152744218649),(493,102816284008602),(497,1089992070666625138),(498,132505983885485),(500,435806883542358030672054009992),(503,508955139558858774),(520,1085497266260017296),(521,16107839632),(522,13577348635934797389872),(524,130305752522906),(527,1540287703315832914),(528,131956026589296),(529,132506721067057),(530,12470512453668838203410),(532,76473524235186243397812378),(538,995415378779332754),(542,2515266406971510302438390361505820),(546,1288059732078215175),(548,16617236399593237087901235419493253126),(550,133055672197259),(578,15052993573043099418649),(582,1085497268072161425),(583,626470808229403832010195665010),(584,1026940026482163865),(585,13577821513895402668107),(588,11409399907),(591,40047618158598491881005205343362465928),(612,15053106169082238533698),(617,2515266406971510306941989988876316),(619,1026942225773822109),(621,9298249008518950207693),(623,1139536064882999453),(627,9298240001318688735419),(631,13577821562824274280528),(633,4316799350066922192914),(635,1859799),(639,9150404801458388541468),(641,16175112400),(652,109413622153383),(656,120410617634955),(658,2454431560583041301546289728946210),(659,1135012669683376192),(660,1139543212178481356),(661,931039717331005828323848421448),(662,297137347494716228791800496162),(663,16242131069),(664,7896075758342134489233),(668,12550815917),(672,1117024664621465800),(673,1117024664621465768),(674,74962293209726508034818248),(675,1117024664621220008),(685,37480722217142522764345388),(687,132506319544525),(694,1135039063399170220),(707,13208395741161340067878),(710,93696068076206599713513494),(711,119859653853248),(718,12550774938),(720,15838961803),(723,76171292834325781498192026),(727,13872496542212319518776),(729,13724936101522781667380),(736,138550947733519),(737,1117027414004367540),(738,1135041812513849524),(751,1020120928945452853645913292880),(761,139104932995265),(770,1751968432419192890),(777,8929093428119875035250),(785,14351864145614343323654),(786,4464580488031405129753),(787,914292853676146775),(788,14315123789751604543522),(789,2312442300355490579888528234397714),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,1896113853172211750),(794,4169432579004432842800),(795,1292559484488826894),(796,3547451),(798,3481873),(799,3514641),(800,2271889873848535090615370251567138),(801,3350805),(802,282270278373146871828672757766),(803,3449113),(804,3514649),(805,3547417),(806,3186971),(807,1825580289944514897476308764278790),(808,3416349),(809,3383583),(813,963869287847886934),(814,3547423),(815,14647165183078376472610),(816,50033617788953),(817,1783493629810786362),(818,2515301071408230481915288220090426),(819,454657455815683437283889266760937537527822),(820,869297544769192109),(821,76473708765689471380701358),(823,3186987),(826,1589827299216908370),(827,1135043460169924701),(829,3481903),(831,34155991687194967395319822),(832,3186995),(835,3055923),(836,1589801458478759958),(837,11806461178466844139537),(838,138553096110173),(841,3547447),(842,3383611),(843,8855504605810728960144),(844,13872496542762075086873),(845,1017933375103910044),(846,80273610948638),(852,3547457),(853,3187043),(854,40212879281571180919325734689263722610),(855,3187015),(856,14647165200672710262850),(857,14942313105852063088706),(858,15052993570294320398402),(859,3252579),(860,3187019),(862,120960977158219),(864,11437373169657520209951),(866,3481935),(867,3514703),(869,3318099),(871,1504264404861640778),(872,6774572422831445352316657853841474),(874,3514711),(876,102816082411559),(877,7121240442505469853848),(878,1035908187906162790),(882,1139544312226996437),(883,3285347),(885,1089951383434608754),(886,1080944184179867760),(887,1026919683100868776),(888,1292558934397468686),(890,1288059732078313497),(891,2941263),(892,31435871654542306642878486),(895,120410079993883),(898,13614057440757258764296),(899,1837536825003573292),(900,1441187618846343197),(903,202864257859632),(904,4169378522063800885273),(907,1121521666105114777),(908,1734183115005848895502),(909,1819518576525467666),(911,1445717610041311280),(913,157232243359761),(914,188022327369750),(915,1117025762857664601),(918,4464634531228745654297),(919,360328654200455182),(920,333304857412976654),(921,123617277192009961460531234),(922,1292595222710714416),(923,3209985700644520189978),(924,3416445),(925,4169450593402942357552),(926,129757540466892),(928,12987642871347533709399),(930,1139543761396580464),(944,1080969473349263407),(945,684627416971264024),(946,1139547061408899245),(950,216198623455862810),(952,133055537938456),(953,5030631862445675805811126671048840),(960,2535600817311252396811032652480546),(966,981870484633411611),(973,1445722007819452472),(974,1139547611097038878),(982,31131869222130632009891854),(988,16980541613),(989,125359158403281),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(997,14315123807345938333762),(999,981883686357368922),(1001,36574175471422335386845231),(1003,72846488431799447537066040),(1005,1540278906819895321),(1007,508947441903681553),(1009,1135006073687965820),(1011,76473745632148873740386504),(1012,1139536064815988936),(1015,1589832798116904977),(1016,139103389311181),(1017,8412701696994047139994),(1018,544999332760977464),(1019,121510666248348),(1021,594257162502703872842423197726),(1022,123616834470152191827386402),(1037,1117010367815032890),(1079,1035926881885814886),(1087,7121285487298574753916),(1098,106114617417873),(1099,1139543762806513837),(1100,183626025746502),(1101,121510666264714),(1102,1085468127255675049),(1103,1026940026280878284),(1104,11142049619144025038865),(1105,3383655),(1106,2629919),(1107,176473696845846),(1108,299601136580997818180438376462),(1109,1616818657659502606),(1110,1117019161626460249),(1111,1135028616293875868),(1112,6789090952341407989849),(1113,1616858794464968760),(1114,238048629948464),(1115,2941215),(1116,157784281120816),(1117,1364693503376089102),(1118,3449209),(1119,1089973926376145066),(1120,1445722008624889912),(1121,4464634540573453647920),(1122,9335137993066674520209),(1123,131953879081072),(1124,3383599),(1125,194075681103928),(1126,1288077325875011598),(1127,4464621029225822355481),(1128,544999332492476472),(1129,13872496542763753201752),(1130,2892063),(1131,13208332681419566800943),(1132,133603213615279),(1133,1896081971361808440),(1134,3247018814125625499673),(1135,16980345005),(1136,131951059673118),(1137,3481959),(1138,238046347968526),(1139,3023183),(1140,102816082608270),(1141,11142297321521979711530),(1142,12550619179),(1143,139104932823221),(1144,71635164107590728847581198),(1145,1441214007528063023),(1146,842269348726972551),(1147,94012136865822),(1148,15200662114419358572592),(1149,1094477525801844870),(1150,11437526296992653131814),(1151,34156139369264188121284678),(1152,1139543212044279963),(1153,1771099123350428139534),(1154,1288059732078305294),(1155,139104596893867),(1156,139104396050640),(1157,139104396001482),(1158,2398346971950243561486),(1159,9334921798841869369497),(1160,963850593868234838),(1161,3514721),(1162,2892097),(1163,21542699088),(1164,2744623),(1165,3449143),(1166,50579615465489),(1167,707150362641645626),(1168,16913219770),(1169,3394561233270834855965),(1170,1134987379708313724),(1171,3247018815222519644185),(1172,1139531664957218976),(1173,1445681871819423758),(1174,3383607),(1175,4612231005115496538168),(1176,26296534905579585715617823),(1177,2398324453952576495638),(1178,2810167),(1179,2066283060076048801814),(1180,16980418780),(1181,3449175),(1182,2810143),(1183,3247018808625449877526),(1184,3383639),(1185,3088727),(1186,2547999),(1187,1292624905967648790),(1188,1292563332980850710),(1189,3547439),(1190,136902151110825),(1191,2810191),(1192,106114617548960),(1193,9150548936445525671993),(1194,1139536064883155144),(1195,1117010367546597430),(1196,11806425149669825175577),(1197,3514655),(1198,28790456400),(1199,102816283844747),(1200,2072805),(1201,842273747444818089),(1202,129755929600175),(1203,9335137974922652278937),(1204,2398346971951317434382),(1205,3383631),(1206,2892111),(1207,2744607),(1208,360326455177199633),(1209,132504104575136),(1210,3247018808625449869326),(1211,197369921093702),(1212,8929246549407895470222),(1213,842273747377537158),(1214,8929061886975671803965),(1215,2398328957551734079502),(1216,116560246309013),(1217,1771099121151404851214),(1218,9150670557827942449320),(1219,626472622208528149550168653978),(1220,1035930179346415643),(1221,8929291605748087439565),(1222,3481969),(1223,238048629981240),(1225,1116994424628682904),(1226,1441187618644942865),(1227,7084382987553988771984),(1228,1035929631336022183),(1229,8486484158686758821927),(1230,68916704763853643288092822),(1231,12550750259),(1232,12549775403),(1233,7651246166),(1234,102816753819802),(1235,16624574905800796888285198),(1236,9150454355355659141272),(1237,2312420019852856447709170228224006),(1238,1693419988129865753),(1239,1135043453391888414),(1240,8053899350),(1241,117570471175457090184601610),(1242,8053997654),(1243,7651115062),(1244,2398346971951317467150),(1245,1116998270905163831),(1246,102815948292235),(1247,13208332681418425950255),(1248,16242229475),(1249,986406529451376791),(1250,4169256925423617753102),(1251,15167873163),(1252,15167496235),(1253,1017916331868340363),(1254,12462851243135096229352136712359469079),(1255,139104396001450),(1256,102816149790862),(1257,139104396017840),(1258,1657386792259026961),(1259,139104597450972),(1260,864757652734271518),(1261,16710811702),(1262,2040035),(1263,990912328974688403),(1264,9335079442422691348680),(1265,986406529451647123),(1266,1117027414004408500),(1267,34154552728568326877552662),(1268,2398346976349900914710),(1269,7121285473553404272764),(1270,990912328639144083),(1271,16980476021),(1272,1103514963975757970),(1273,11142698173774585741350),(1274,1085497268072218825),(1275,8855301948225745174700),(1276,16616688715106468934918845048620662790),(1277,12550594707),(1278,3449191),(1279,8855301946026721869968),(1280,134704738697353),(1281,13872496542762007986201),(1282,193522167373904),(1283,1049464071731683532),(1284,1094477526070542490),(1285,544999333566283856),(1286,193521630511121),(1287,62129655578716),(1288,139102919434394),(1289,193520221216793),(1290,170978420654128),(1291,6715398548333900587023),(1292,139102986346675),(1293,1067478470241165512),(1294,1292581477406097430),(1295,3247018815222519644182),(1296,120410617782426),(1297,1288077324264357913),(1298,139102986608851),(1299,2066283061724846407694),(1300,1441220604597829661),(1301,995415927796752562),(1302,508957341333929998),(1303,23019061328),(1304,396364601333694486),(1305,106115221397657),(1306,500916249596007452038377671161135122415682),(1307,134702725243050),(1308,19260964944),(1309,396360749754302478),(1310,48380592209937),(1311,1288061931101593622),(1312,391851652568793113),(1313,68916704768357243251392650),(1314,16107307089),(1315,48383880937542),(1316,1292563883072307222),(1317,62129387044912),(1318,396360749754302486),(1319,202317723697256),(1320,3247018808627060531226),(1321,508963938403483665),(1322,1094477526070411403),(1323,23623311433),(1324,869295894494912657),(1325,2066283061724846432270),(1326,139104530301109),(1327,23624130648),(1328,4464621031976145272902),(1329,4169450606598088638534),(1330,508966138500694086),(1331,194065882890262),(1332,9335142492817742848157),(1333,202317723697200),(1334,508966137426739217),(1335,1288077325875011610),(1336,2515308503280075497729613917339700),(1337,13208413754460270772294),(1338,1950084479993561102),(1339,50582904193038),(1340,50582501187601),(1341,8892357570357997478059),(1342,134706483789994),(1343,12953452601),(1344,12952477745),(1345,138554707198038),(1346,1121499123767738538),(1347,102816082509963),(1348,792729753094414482),(1349,2434166482744992868098160277864488),(1350,1139543212044271820),(1352,102266796220470),(1353,534854175943384603354314457224),(1354,120960976576587),(1355,132506721845421),(1356,9150449851754151936057),(1357,129757540491469),(1358,16980475997),(1359,100957333674372041076719688),(1360,544986136809275417),(1361,23623245916),(1362,1139541012214841430),(1363,1445681871819456526),(1364,8892393618398818992328),(1365,132504104468625),(1366,132506990485703),(1367,132506990485680),(1368,74054676273597726984421512),(1369,16913416410),(1370,1441220608355999797),(1371,183624683593798),(1372,1012735900393173226457181380626),(1373,846853145309220565352855535686),(1374,117269494144196338226946082),(1375,122105197422654854925770786),(1376,12323911278598405324870),(1377,23623245912),(1378,16980517084),(1379,819754099772031030),(1380,120409073991837),(1381,1135039062660710570),(1382,792729753027223687),(1383,23623073869),(1384,12550791322),(1385,1139540462795382987),(1386,120409074057373),(1387,69520318997255801788555286),(1388,120960977428619),(1389,193522435817501),(1390,120960977551507),(1391,136355885252787),(1392,133603213615274),(1393,124259445063818),(1394,48383880937486),(1395,106114214731921),(1396,106115020095641),(1397,106114483224721),(1398,8117409653533988520083),(1399,139102986313901),(1400,12550750355),(1401,869296444452053046),(1402,1288079523287638030),(1403,136355885244596),(1404,9335079442422691332250),(1405,1103514961828012178),(1406,1134986279256317967),(1407,28790628440),(1408,1950085030084952078),(1409,98416425255046),(1410,788210208669253766),(1411,8412670170694258139277),(1412,1139544860774793372),(1413,8855274904080005603375),(1414,11031603344631304355874),(1415,132504104665261),(1416,1445686270402904102),(1417,414375151149391886),(1418,1089992620221554834),(1419,139102919499930),(1420,15168282794),(1421,9664061455),(1422,1504258906229702670),(1423,62128313155598),(1424,12617969311018801094687),(1425,117653515919375),(1426,1080966175620202523),(1427,132506319282349),(1428,3209985700644520189966),(1429,183626025746446),(1430,105557411618831),(1431,96218408665227),(1432,8929021365024385925136),(1433,1089970077414260850),(1434,16979435613),(1435,8412584591307564245134),(1436,73147133340642768407642226),(1437,68915892971992665942253714),(1438,1089973376486047912),(1439,8412526042313250930856),(1440,98967590600734),(1441,102816149790890),(1442,102816149790893),(1443,139104865894573),(1444,1139547061408858292),(1445,1135039062660751530),(1446,100059182391311),(1447,105565397917760),(1448,120410080764051),(1449,1035945574924869696),(1450,1026940574090215562),(1451,22482190416),(1452,139103389049005),(1453,139103388950701),(1454,102816753819818),(1455,1117012564556595289),(1456,50582501318673),(1457,139104396050608),(1458,9187505475537685807239),(1459,8929066404873380249746),(1460,8929066406522781909138),(1461,139104933011692),(1462,869297544567840928),(1463,1017933375103950986),(1464,124258371461295),(1465,111063225196653),(1466,1121502421430042769),(1467,157233317142550),(1468,16980541681),(1469,1139540463399346376),(1470,120960977182859),(1471,136902150955161),(1472,1288077325338140697),(1473,16241868830),(1474,65289410570967669760229521),(1475,3247018815225808371782),(1476,16242130974),(1477,139104932954293),(1478,1026919682631098536),(1479,8892312527214696603738),(1480,990912328639144093),(1481,1117024664621359272),(1482,31133049948863736691679246),(1483,16912957470),(1484,131956025802833),(1485,9150404799260976144438),(1486,1117024664621293736),(1487,136353804386393),(1488,117657945710681),(1489,83571004612638),(1490,869290946692645017),(1491,55616380669045303128760456),(1492,1089954680358510679),(1493,8043618171433854951451),(1494,15503081502),(1495,75263159357832243644145800),(1496,134702725243055),(1497,131953609809974),(1498,65288783476248604570755208),(1499,1504258906229432337),(1500,106115020071065),(1501,15235178663),(1502,102265051635847),(1503,120406858768467),(1504,138548129792081),(1505,106115154485424),(1506,13208337187767973240879),(1507,96768768458791),(1508,1085463728604979342),(1509,1135033558256771143),(1510,9298276032309361516649),(1511,9150675058121249792105),(1512,564555066033151200969620537478),(1513,9150548929847785488473),(1514,842270990074765343),(1515,12550799535),(1516,139104395665589),(1517,55616380669045303061651592),(1518,995407130629849244),(1519,8080516165936191045776),(1520,1117024663345430617),(1521,124806650757288),(1522,8412557571359201657000),(1523,1089950282312196177),(1524,120409074032797),(1525,13872496542763753201720),(1526,123615100178952994481725446),(1527,990912328102273181),(1528,1085463728873414798),(1529,75263602025642968384438417),(1530,68915893003520062491336849),(1531,133603213631658),(1532,16242204855),(1533,183623408033806),(1534,4464634545522799476753),(1535,1504258906229186574),(1536,73148092724462484783751307),(1537,102816619511955),(1538,1067478468093370536),(1539,13208413754460270772262),(1540,1026923531458674856),(1541,13577348635934461386769),(1542,8080516174183870578843),(1543,15503171614),(1544,68916815340722098231640220),(1545,136902151151776),(1546,569517102317626487904107937806),(1547,9335169527060293648564),(1548,136126905203972540194504757103782497804303),(1549,2951812344557387202574),(1550,9150620988537844391975),(1551,1094476967924981783),(1552,508957338582114326),(1553,1504242962169978911),(1554,12322888959833321889823),(1555,11437373169657520111647),(1556,8892357563211104788625),(1557,36574175493948579860906031),(1558,931039112868091513011654033446),(1559,3800421133035759681550),(1560,1360184405720948774),(1561,1441214007528095791),(1562,9150404794861318774800),(1563,968367938397724810),(1564,216198623187427350),(1565,2398328957001978265617),(1566,139104597270685),(1567,1657386792527601711),(1568,11807033199947460124720),(1569,1139543210836107409),(1570,1288055334031802385),(1571,963817602411536399),(1572,15168258091),(1573,14942425704639981224002),(1574,1441218405574606873),(1575,202317723664432),(1576,20605407258874308076646580062158987298),(1577,91284893901607603404111910),(1578,2066283055127776673814),(1579,7895990152011029422129),(1580,102816485163155),(1581,508966137695313967),(1582,91281795051286094688944175),(1583,7896048723000072126550),(1584,21542871128),(1585,792356586439530737681744535600),(1586,16106790942),(1587,1950089428668399654),(1588,8892294512816187367510),(1589,64684172933940255078326358),(1590,13872514559910437388341),(1591,508957339790278703),(1592,8486322008206566809616),(1593,64684652625860011387723862),(1594,106114684526745),(1595,19261169756),(1597,614076596982460083579682824349),(1598,8966081495708430155833),(1599,1026923531458666664),(1600,7896075756693806645334),(1601,139104530342069),(1602,61151628041330302333686105106980913162),(1603,9187577559522083152025),(1604,1445794576190799920),(1605,133055269781590),(1606,15052993575241854238749),(1607,139104395796656),(1608,139102986641621),(1609,1657386792527462417),(1610,139104933011676),(1611,914292848843767825),(1612,64684246671374755394920582),(1613,16308289622),(1614,136351925076083),(1615,14631256094),(1616,1139543209292464297),(1617,8043744286519219970071),(1618,1089973926376145069),(1619,5903611203607747166289),(1620,119857237680263),(1621,11806758476523107786808),(1622,121509793718447),(1623,1825580289944846965891783660290054),(1624,1103507265045233832),(1625,1825580289944846965891783660331014),(1626,75264524430413293931511944),(1627,138554572750960),(1628,16980517040),(1629,1135040161769996445),(1630,16912179230),(1631,13872496536164938293303),(1632,133603213615258),(1633,138554573013104),(1634,564566249851307184059699069068),(1635,71635238106271946609098888),(1636,11437823592292419944470),(1637,124259512311947),(1638,105565599457344),(1639,105565599539264),(1640,1026919682966642856),(1641,8855473083357954695207),(1642,1288061931101593614),(1643,409871548636438542),(1644,1080963428250927248),(1645,1085473625417654417),(1646,102258474082319),(1647,869295894763405457),(1648,16913416251),(1649,16913416378),(1650,126458467950694),(1651,963849490866233359),(1652,986399930166952070),(1653,16241868891),(1654,16242131130),(1655,119859251167286),(1656,138550948593688),(1657,8929043853335708835897),(1658,3800425643783286415385),(1659,106114483200145),(1660,133057014612080),(1661,1080990361923018823),(1662,133050571571281),(1663,50583642038289),(1664,1116994972370542650),(1665,1860065814162825258),(1666,1139547061341700296),(1667,1135043455740772441),(1668,508955141370929183),(1669,10552501459652729757722),(1670,869295894964707473),(1671,12281905238),(1672,9335146982121907019948),(1673,138555110080632),(1674,138552827338838),(1675,34155991790799201516257294),(1676,126449676247070),(1677,124258371461259),(1678,1121528814205796521),(1679,102264246001680),(1680,133053390389264),(1681,1504264404861640718),(1682,133051108532248),(1683,136355683713144),(1684,102264782872600),(1685,1135006073687965811),(1686,133053390454808),(1687,119859250855952),(1688,1914086472320417806),(1689,188030850195478),(1690,106114751733806),(1691,6789226075724599992455),(1692,238046348001302),(1693,1135024762164027481),(1694,138554572169328),(1695,138555109081203),(1696,8855473062466562695215),(1697,842273745968119942),(1698,126458468450406),(1699,126456320385126),(1700,133056343523430),(1701,8929057396574412693618),(1702,12953518129),(1703,131953878524016),(1704,1292580927314640918),(1705,1540287703248683030),(1706,1035927981128999055),(1707,3800277003555106447382),(1708,539796866573884427820190605326),(1709,157232243326993),(1710,1017933375103951004),(1711,176473696845838),(1712,226506979254320),(1713,475422173577717847109814812808),(1714,133048557756431),(1715,1504246260704862239),(1716,23623065677),(1717,10035537709245308977160),(1718,133057014022225),(1719,157787502493710),(1720,1585400119405985880),(1721,9334561452039753629744),(1722,1771099123350428106769),(1723,139102986526891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570229,get4 s2570229 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570229 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1004276896d07ed 0x16cc34382a692db 0x9944e988888d0f 0x2646559887704ae) (w 0x2a3e43b840f16f5 0x309a63cc48b09d1 0x22826bcc6571236 0x2f9419b48a184ce)) (q (w 0x27045b74d7b90ee 0x35fe01788e89afb 0xfd26c0c0dd1079 0x100c58948e791ce) (w 0x360e6a881869627 0x196a6c2c79d0f69 0x25bc5374d8791de 0x12e41df813507e6))) (q (q (w 0x2c5e84d89896e 0x2d7445f4bd1801e 0x2a661608a989b17 0x1c8a6c6c8e90215) (w 0x275a4b7c3f512de 0x4d43974d8f88a2 0x364625b8af9077e 0x1b142348a9507f1)) (q (w 0x3fc32b86591276 0x15a430f4d93919a 0x4c401a8c989b2b 0x11c2e582030266) (w 0x14ec2e6828b063a 0x365e4aa861c9933 0xf7e2a783df0e79 0x13aa39ec2731689)))) (q (q (q (w 0x3c44994b45897e 0x339667288869b33 0x226a6cdc03311d1 0x9f45a14d9d80de) (w 0x174c63e4d9f8432 0x145454b865a98fb 0x864634824d039e 0x244462f8c588a2b)) (q (w 0x31662fd885c952f 0x318a6d0c4c509d1 0x2cc03b82570e2e 0x12fc42e817d00ca) (w 0x29342748da107f6 0x213c429813308ea 0xbc02181af02a2 0x194c36f869f18be))) (q (q (w 0x4d43d380eb0302 0x318e1c48a33105e 0x216c42a826d0829 0x14f429f853710ae) (w 0x15ec47482948a6f 0x1d3c29b8203077a 0x215a29bc559105e 0x127c12b83fb0aea)) (q (w 0x156429b80ad015e 0x28cc62f804310a6 0x172460a449f82da 0xd6c3f689530122) (w 0x1a7c056825704ee 0x4d43d381810ca6 0x247229bc16d105e 0x1d3c30f885d098a))))) (q (q (q (q (w 0x544427849f0a6e 0xdc01780350086 0x60432c898d18be 0x28cc09a87a701d6) (w 0x3162090c12102de 0x158c42e449f8c3e 0x2bc3a7891d098a 0x4841be849f07ce)) (q (w 0x318c072816d02de 0x10c0a8884f10a6 0x1e9c1c48c5f005e 0x17ec1a94121826a) (w 0xd6c16e82270576 0xb9c18b882f06ae 0x194c48d869f0242 0x214407581810cae))) (q (q (w 0xc8c3d3815b0f92 0x20140a8884f026a 0x3682090c1e10712 0x213a1f3c6df08ea) (w 0x14de1c481510bf6 0x127229ec3171465 0xeae1d584df1922 0x4aa0b2c1650f4d)) (q (w 0x59405683ab02da 0x214c0c1807d0076 0x317c02181350f4e 0xc740f981f90712) (w 0x1d3c4ca8d8c8757 0xb9c4178043015a 0x194c34f81f303f2 0xd6c1368aa48af7)))) (q (q (q (w 0x23cc42b4aa5905e 0x2d404a82a10fda 0x187c2bd8aa50e9e 0x4ac072816d02de) (w 0xd4c16285e908ea 0x1a7c1ab835b044e 0xeac32b8653117a 0xb9c0fc831d10b6)) (q (w 0x56c42987c910a2 0x317c02181e10646 0x14dc42e882f0242 0x2d21d5c3890a7a) (w 0xfec2bdc857058e 0x2543f684ed187e 0x159c5068856954b 0x159e23a88530e2e))) (q (q (w 0x159c42d89530bd1 0x1b7c552874f0acf 0x196432988bd131a 0x1e9c03e81830cae) (w 0x5b441781b1026a 0x18742d5813108ea 0x4a40b7861f0ab2 0x317c02181210756)) (q (w 0xe2429e853710ba 0x1b7c3908566954b 0x194c0b2456788ea 0x4c409a874f0ace) (w 0x5bc30e85ab0c3e 0x10c09083ab0252 0x14f429b885d18be 0xec450d41658712)))))) (q (q (q (q (q (w 0x187c5528165015e 0x4c4072816d02de 0x14dc42e83ab0252 0x317c42980430242) (w 0x331c32d40438712 0xc7a090c0e302da 0x2d20b2c5f505a2 0x196c11c856b113e)) (q (w 0xeae42980e302da 0x195c42d895311b5 0x3ac09181810936 0x115c0b283ab0252) (w 0x11d409a88530b56 0x95c4a988b48247 0x13a405a87170dd2 0x12fc3dd817109c2))) (q (q (w 0xfc42981230c3a 0x316423a882f18be 0x10c0a8884f0f4e 0x48409541238712) (w 0x60c0c0807d01d6 0xbc09543ab826a 0xfc05a80b302da 0x126e62b885688af)) (q (w 0x39409082a1012a 0x31aa270c03f10a6 0x1384099817d05a2 0xfec27584bf0c3a) (w 0x20bc01f825708ae 0x4cc017812082fb 0x5f41ad82e70262 0x1a7c36f85fb10ba)))) (q (q (q (w 0x1e9c09183ab0ca6 0xfc0218151109e 0x486417838918be 0x3ac0178ca7079d) (w 0x13ac03e8ca68247 0x1a9c32989130306 0x4c4173835b0d3e 0x187c42e84c50246)) (q (w 0x213c09a816d02de 0x5f662f803f02a2 0xb9c07588a706b5 0x4d40be81330256) (w 0x36820becc5f007e 0x186c353885d1226 0x20bc173816506b6 0x5c430f43ab88ea))) (q (q (w 0xfec1f380af10ba 0xbc0c08a4d0ca6 0x213c09a87a701d6 0xe2462f803f02a2) (w 0x127a1f3c4750242 0xeac1f3812902de 0x54442787a702fa 0xe2462f803f0086)) (q (w 0x126a0b7c121105e 0x196c05a823d0542 0x214c07280e302da 0x5b612b8c5f007e) (w 0x4a40b2861b18b1 0xfc0a8884f07ce 0x4840b7816d18be 0x5961c48043105e))))) (q (q (q (q (w 0x5c4262861f10b9 0xbc1fd80ad079e 0x594095845701d6 0x4840b7825702da) (w 0x213c09a87a7105e 0x317c01f804302a2 0x2ee432d41218712 0x10e021812119ee)) (q (w 0x10a090c8b90305 0x28466241658312 0x1a042fc82a68143 0xaec11383530c52) (w 0x194c05b869f06ae 0x614513897f022a 0x4ac17380eb005e 0x20143e488510266))) (q (q (w 0x20bc0f0815b0646 0x1f43d380230a7a 0x60c253884e82db 0x23e425f865317de) (w 0xa8442b826518de 0x2d43f6885b07f6 0x1ac173831d03f2 0x6ac09880730126)) (q (w 0x14f44178853022a 0x39403e87a70046 0x624023816d01c2 0x2d41de8b0682df) (w 0x3dc2538cae82fb 0x90c3298b770306 0x99447c88c918de 0x5f41fd82a110ae)))) (q (q (q (w 0xc740fc81ff10b6 0xcc3f6813105ce 0x5bc00a8095005e 0x21043e4816d01ca) (w 0x56c191880510a6 0x14f441780470312 0x5b603e87a70046 0x1a7c223809d0d69)) (q (w 0x216c4a9835b0bd2 0x215c16381250e2e 0xffc20083fd097e 0x1cac27684e907f6) (w 0x1f2442880550dd2 0x6c40c488531082 0x11d40b2853d105e 0x4962998582813b))) (q (q (w 0xedc09480e50939 0x2842c1416f83fe 0x6240b78203024e 0xc7465a4127808e) (w 0x95c1328857024e 0xbc01887ed013a 0x20bc0238853012a 0x49e03e81650a7a)) (q (w 0x5f603b840d0169 0x62405080e50541 0x3ac472872a8143 0x160c28e816f0bd6) (w 0x1c5c42d89530142 0x11c0c4885302fa 0x11d403e81650a7a 0x73a050c7a702da))))))) (q (q (q (q (q (q (w 0x12fc576416f8432 0x99402a86e909d2 0x147c42a816f0fda 0x21043e488510bd6) (w 0x13a425f817682df 0x254c0b787291226 0x6ac38b80e110b6 0x624429806300ee)) (q (w 0x594011853d105e 0x5b4093847500fa 0x18e05088570f4e 0x18c05a87bb02f1) (w 0x594023818910a6 0x2743f6406382da 0x5b4031825704ee 0x152031c7a700fa))) (q (q (w 0x2b0c374809d8122 0x20bc42087c910a2 0x1fb412b87a70a7a 0x171c5b340a184ee) (w 0x20bc01188f312a6 0xb9c09980e1024f 0x80a0b6c82f11e6 0xea40e6803b023e)) (q (w 0x3841be81ab0766 0x162c322416f81ca 0xb7c02b8021058a 0x29340c288d105ba) (w 0xc74075835710b6 0x5bc099812b05ce 0x214c420816d0216 0x1aa40d88323100a)))) (q (q (q (w 0x13b437486930cba 0x8c29e882f07f6 0xdf4072817682db 0x1dc0b687bb0762) (w 0x28405980ad00e6 0x594023818910a6 0x5da050c0630f4e 0x42a0b6c8530f76)) (q (w 0x7cc0758b770612 0x19740b681330256 0xa8427680e50dd2 0x215c16380b307f6) (w 0x6c40c488530142 0x1e9c0b28023008e 0xaec4fc40a180c6 0xb7416f802100ae))) (q (q (w 0x1ba432e8693030a 0x5dc25f84eb079e 0x5b61ad8357044e 0x30c327862f029d) (w 0xb7c275802100ae 0x244c0c2818105ba 0x1a7c3538653125a 0x121c24183fb02da)) (q (w 0x7e4075885b0166 0x4cc09582e7063a 0x201442087c910a2 0x7840c4815b0646) (w 0x8c29e882f008e 0x11d403187a702ca 0xea401d414f8142 0x1cc03b81ab06fa))))) (q (q (q (q (w 0x47c0fc81f3015a 0x38407280470312 0x80c03b8a06823f 0x194c5bb416f815a) (w 0x9dc3f681270d3e 0x3ac08a803502de 0xa8442b811f0262 0x14f40d8818910a6)) (q (w 0x18c3d38165008e 0x38407280a108ea 0xdc1de411f829e 0x1dc09881ab06fa) (w 0x2bc0fc81fd00e6 0x394070811f0166 0x18c0508475029e 0xde023818910a6))) (q (q (w 0x6240218ad10045 0x18e1738c6e808f 0x5cc07089bd1221 0x624021802300ea) (w 0x13a446580b280ef 0x28625f84750f76 0x38c0b98073152d 0xdc0c480430cb6)) (q (w 0x5b2039c0770046 0x1ba4354835b04be 0x2444bf407789d6 0xfec0598257023f) (w 0xb9c188882f00ee 0x201442087c910a2 0x12fc07587ed0f4e 0x1cc01f80750cb6)))) (q (q (q (w 0x11c021817302ee 0x28203bc0370312 0x2ed4519882f12a6 0x1d432d8baf00ee) (w 0x214c0bb817307da 0xfc0c48043006e 0x308442b407780e6 0x1d40bc80ed097e)) (q (w 0x3ac03b80e30cb6 0x1fb401b87a710a6 0x1de0c480470086 0x4c442b8063105d) (w 0x12fc3dd82a10502 0x1d40bc80af015a 0x214c07280e30cb6 0x28441740638312))) (q (q (w 0x1d4173865b0622 0x5dc0b981290256 0x1cc01f807700c6 0x10c3f6803710a6) (w 0xce2021c189008e 0xbc62f811501a6 0xd4a023c0430046 0x17ac11381e90c1a)) (q (w 0x1aa445e835b06ae 0x13a43fa86e90dc2 0x11d4173885b105e 0x4a415b8baf0622) (w 0x1d404f865b0256 0x5dc0b984bf07da 0x56c19187c910a2 0x10c01180370312)))))) (q (q (q (q (q (w 0x10042bd4047808e 0xa8442b406387f6 0x15412b8265016a 0x1fb403184eb0dd2) (w 0x1f24428803f012a 0x18e03e88531082 0x18c48880690675 0x5e425f8cf7105e)) (q (w 0x384071865b00ea 0x10c0b2804701ca 0x8c0c480370f4e 0xa42021c76f006f) (w 0x2fc2023c1b1036a 0x9bc5a140638432 0x2445534073841e 0x1c8a03bc26511e6))) (q (q (w 0x3554126409f8ca6 0xc40ef40a184a2 0x2be59187ec815b 0x314c16d81a7054d) (w 0x23cc34f88c9125a 0x18b4339868504ca 0x60c09c89b281c3 0x21043e487a7182a)) (q (w 0xd3431480e3900a 0x1dbc4ad80370f16 0xbc417782e90cfa 0x9944e2824512d2) (w 0x14243e48851105e 0x3963f688050386 0x63c1038d4d1829 0x1fb428480e506c6)))) (q (q (q (w 0xe9c01e40e5815e 0x102c6b5867f03de 0x99c122867d0c7e 0x19f44ad80e30c76) (w 0x3c407d81c3048a 0x1d3c13380af182a 0x201428487ed01ca 0x102c00c403d8f4e)) (q (w 0x28cc41789c512d2 0x3054103803d0f16 0x21043e488510f4e 0x19f44ad863f0a12) (w 0x3943a78267048a 0x2bc3f688050386 0x3344588a0c8033 0x19f419c8913056a))) (q (q (w 0x7ec09a80eb040e 0x3344481825b1142 0xd8466c88bf040a 0x214c3a78ce704ce) (w 0x173c3d387ed0ade 0xf600c88550046 0x814057c09104b5 0x14b2072c33b01c7)) (q (w 0x6fc5d08489044a 0xfbc12d85750aee 0x263404884011872 0x39409a81810cb2) (w 0xa1c140865b056e 0x1dbc3e4836104ae 0x63c1038363031e 0x2014011803d06c6))))) (q (q (q (q (w 0xf63d380190fda 0x10e3c582f10085 0xad2076c4bf1545 0x4d4476412781b6) (w 0x23240c1814f8486 0x254c479869f0ca6 0x20bc13287a70b92 0x215401187ed007a)) (q (w 0x1e9c3f680910032 0xf620584ea8033 0x18ec50681e51ad5 0x271402e80f11366) (w 0x339c6858c3b1142 0x201442087c90f4e 0x1a7c464865304ca 0x1a9c48986a50c7a))) (q (q (w 0x1fb400c82e711e6 0x1afc64241658e9e 0x2bd407d805d17da 0x1f244bf81830486) (w 0x232432982651082 0x1a944c6869f12d6 0x24447986a71226 0x6417388050f16)) (q (w 0x59401b87a70fda 0x5941038b7682cb 0x23cc34f86530f4e 0x59600c82e70fda) (w 0x21fc0b6c18f15d5 0x362c11a8b4882df 0x99c205867e82e7 0x1d3c673851f034f)))) (q (q (q (w 0x181c18d816f10b6 0x77e103893682df 0x173c42a81c302de 0x6417387ed100a) (w 0x5be0118165105e 0x162c32b88bd1359 0x216c0638a5b030a 0x5bc42c82e7100a)) (q (w 0x31e103876f0032 0x31c18c831318fd 0x640b78d8b10a6 0x31e0118165105e) (w 0xc6c188817310fd 0x181c00c816f018e 0x31e0118165105e 0x8cc11c8b6b1b15))) (q (q (w 0x31e06387a682cb 0x1e9a0b7c31118e5 0x69a0b9c80503be 0x69e0c7874f19ce) (w 0x91433c8633066d 0xd94575825719ce 0x69e3f6851f034e 0x69c42a85cf1b15)) (q (w 0x5bc01182e7100a 0x85400c831b10b6 0x69e00c816f0046 0x77e42a85cf1505) (w 0x1fb440281a70386 0x31c0ef41a7818e 0x77e3f688050386 0xb9c3f681a702e6)))))))) (q (q (q (q (q (q (q (w 0x1e042f341a78032 0x24b447187210a1a 0x7c07041e58d1e 0xb6c16f8059017e) (w 0x24b40ef89c50482 0x23cc34f85f91192 0x21740d3882f04ca 0x1fb400c82e7018e)) (q (w 0xc8c40288410f92 0xaec31540198046 0x179c39586a906ae 0x7e135826909e6) (w 0x7c28684990829 0x1a9428f88a3131a 0x86465589b50d3e 0x215416d82df017e))) (q (q (w 0x7e42887c90646 0x1a7c02cc2191955 0x31f400f892d018f 0x6440288590b9e) (w 0x154200fc82f0046 0x2f746c340e193ba 0x2fa4474825103e2 0x8c10c89dd0aae)) (q (w 0x69c03e8b2a834f 0x15944ee8557077e 0x17fc427821901c2 0x8c4b589530032) (w 0x2b2a0d3c5851506 0x6d445f41df93ba 0x15bc10c81df03df 0x16144a980230032)))) (q (q (q (w 0x1ff438341df803e 0xe8c52785770456 0x133c20084ed052e 0x21043e488510996) (w 0x181c38582e905e6 0x7c0d386df03be 0x2a8c417880505e2 0x1e2c00f81a70dbe)) (q (w 0xd4c1178c92844f 0xdc3a7826d06b2 0x77c303822702b6 0x1dbc0d3869f0e16) (w 0x214417882ef05d2 0x8c19188050f92 0x267a00fc01f105e 0x69e49682db0432))) (q (q (w 0x64417801f018d 0x6440281a70046 0x15d200fc01f0046 0x31e205803d166a) (w 0x344456585a5066d 0x6403982190ade 0x2a0c0d3c023003e 0x89e28b88e883bf)) (q (w 0x60c32986df0079 0x1e9c25f813500fa 0x2f741138556847b 0x2d0c13d874f047a) (w 0xcdc6408ad102d6 0x2f742ab42278432 0x28640b582271382 0xcdc45f8c8103be))))) (q (q (q (q (w 0x7c10c81a715a2 0x186a00fc0230032 0x15d454181a78ab2 0x60c32c898d080a) (w 0x28dc09a82ad0f4e 0x196c56883370e9e 0x1f412b827504f6 0x8644748073049a)) (q (w 0x7c0de80230032 0x8644778a8483bf 0x2d2a113c0190046 0x864126856f13ba) (w 0x8c00c801f037a 0x2b442598b6e847b 0x277410c85571396 0x8c00c823d044e))) (q (q (w 0x3b2113c01f037a 0x254c02c86a71226 0x640ef882f044e 0x23d414c40ed8046) (w 0x19c48881b1036a 0x15bc5688af1117e 0x86412688e903be 0x6400f81bd0046)) (q (w 0x182430c885c847b 0x147c20a85e70ab2 0x8f42e788550b2e 0x864126825701da) (w 0x22f442d801f037a 0x164352898d0d46 0x77c417822712a6 0x8f2076c0230032)))) (q (q (q (w 0x156420a88550b9e 0x1a944c680ed0aa2 0x89c42d895300b2 0x20bc10c824d04ae) (w 0x6400f81bd03be 0x28dc30d40198046 0x3b610c89ce803f 0x19020efc3731691)) (q (w 0x1c5c2fb41e983d2 0x215c0768022844f 0x2304514423d8032 0x9a62ee882f12a6) (w 0x7a11ec23d1505 0x145410c8a830aba 0x215c011823d1382 0x7c45f423d8032))) (q (q (w 0x6442b855d0046 0xa841478c8e8523 0x1474461430996f6 0xe9e2c0857d04ae) (w 0x16f442d89530612 0x16ac41788530cb6 0x157430d861f08b2 0x2d22184c01910ae)) (q (w 0x27040d8855d0b92 0x215c11e83090757 0x8c14882150032 0x12fc48e87a68523) (w 0xa3419c874f026a 0x77c5a48361059a 0xa442f9861f0c36 0x6442b80230aba)))))) (q (q (q (q (q (w 0xc2609a8d0a8523 0x10a148c2911505 0x20141ac835b06a2 0xec639983568087) (w 0xdc3b782f1090a 0x214426684d10f16 0xece40288410f92 0xf9e00c8ac510ad)) (q (w 0x13541508b610e9d 0x153c1df83e7097e 0x17fc541884f0aba 0x216400c885710a6) (w 0xf9e148823d0fda 0x186c25982cd130d 0x7f432d861f1716 0x14c48482150a9e))) (q (q (w 0x2a0c42789cf0aba 0x216400c88570bfe 0xf9c0118291047a 0xfac2bc8226847b) (w 0xa4647785bd1716 0x273a1f3c5bf0c35 0xd821f6c0531862 0x215c32d82891942)) (q (w 0x173c4c2440d8032 0x8f40d785690506 0x115e00c88570be6 0x215c22b8c830819) (w 0x2f5a206c23d0032 0x8f45bc85b918d2 0x115e00c88570046 0x60c0c280fb17d9)))) (q (q (q (w 0x1d3c48b868a81f7 0xe9c25f83fb0542 0x254c2ae88530c3e 0x16ac2da85b710b6) (w 0x8f400c8857100a 0x115c3f6840d105e 0x645bc8856881b 0x1b9c341440d881a)) (q (w 0x143405f82a7033a 0x2fe0e182db05be 0x228c49685851346 0x179c2d880be88af) (w 0x122645e891b13fa 0x20bc4a983570d46 0x8f42c28323100a 0x216c011840d10ba))) (q (q (w 0x126e19184888933 0x195c123830911d9 0x21540e1849b0cf2 0x1d3c3f680810b9e) (w 0x20140b7818f0e7a 0x103442e823d0b0a 0x8c28e801910ae 0x2e7c2f5449b85ce)) (q (w 0x4d40c08657117a 0x126c1038321134a 0xd941b082e70f4e 0x126e42d851d0046) (w 0x28a42d884570d3d 0x8f4191880504d2 0x1474011840d10ba 0x22f46364269905e))))) (q (q (q (q (w 0x1a2c34f86a308ae 0x9a43c580370e9e 0x217411e8323100a 0x20bc28e8023081a) (w 0x15c061814684d3 0x1a4c0c0818505ba 0x18342f3872b0cba 0x28a455e864d0bf6)) (q (w 0x30e1ab8ab51882 0x15c01085b10c89 0x61416e82df0bce 0x194c49688bd0302) (w 0x81c061869f0d46 0x201442087c910a2 0x217411e85850646 0x216c28e8023081a))) (q (q (w 0x9a43d38953105e 0x42a061c95310b6 0x126c061814797ae 0x22cc05f42698046) (w 0xd3c1a5860d03ca 0x2f5c3f681c30932 0x21541b0882f12a6 0x9a40f0853303fe)) (q (w 0x20143e4885110b6 0x217411e85850646 0x8c00c8857081a 0x2fe11e85c70a3a) (w 0x31a20f2c5c70479 0x256c184426991b2 0x268c0e182410cfa 0xab419b8339040a)))) (q (q (q (w 0xd2e141828d0cb6 0x8f42c288050186 0x95c011801910ae 0x30e0f280bf03fa) (w 0x2fc06182690215 0x8c00c8857047a 0x641348856817f 0xd2a061c023047a)) (q (w 0x8f42c288050512 0x95c011801910ae 0x8f20f2c0c30fda 0x232462e82699936) (w 0x6d414780430d3e 0x103442e88050362 0x20bc06187ed04ae 0x18dc685404383ca))) (q (q (w 0xa3e19e813519ce 0x1bcc381868b0735 0x232439989fd0d3e 0x23ac0ed81e10cf2) (w 0x70c147820519a2 0x95c42987c910a2 0x217442b82c70e9e 0x8f42c28043105e)) (q (w 0x7940118019081a 0x30c3f6880504d2 0x246c47e89b48087 0x339c0edc2450cf2) (w 0x10c14d82ad1852 0x79441782690386 0x201412b80c30fda 0x215c11e858510a6))))))) (q (q (q (q (q (q (w 0x76a021c0230032 0x8f42c28b230386 0x13aa061c29b100a 0x1a7c36f84ed0766) (w 0xfd20edc40d10ba 0x60c0c28247139a 0x76c32988c912d6 0x2c8c2c183fb0f4e)) (q (w 0x964131825f0e9e 0xc8c42087c90186 0x2fc00c88570046 0x30e40281c30086) (w 0xb9c0edccdb040d 0x215c40282db05c2 0x29fc16d41e58032 0x23ea134c1c30d26))) (q (q (w 0xb0c1b08b9f16ca 0x13b4268878b18ea 0x158413486e909d6 0x20bc2c183fb0afe) (w 0x8f4429829b0186 0x6442b840d10ba 0x201402180bf0046 0x1dbc17881728187)) (q (w 0x2b543c54037806e 0x160c1fd84eb09a2 0x217437485fb109e 0x8c00c8857081a) (w 0x201205fc043017e 0x339c1224037806e 0x70c01b874f04c6 0x28a201bc94b100a)))) (q (q (q (w 0x20bc01b878b18fa 0x1aa4206885d047a 0x2ddc3d34037817e 0x76c42b426985b2) (w 0x63c4b941db8032 0xb7c0ed817302de 0x6442b81e504d2 0x91a00cc8050386)) (q (w 0xc2419f8205188e 0x1a4c01b80190e9e 0x8c05f894b0cba 0xfd200cc8050386) (w 0x30c00c4037877e 0x2f5a00cc23d1936 0x8c00c87ed0086 0x20ec2ff88308033))) (q (q (w 0x10e041896e8047 0x162455d85fb0b65 0x1c743668463087e 0x10bc21682b4817f) (w 0xd8c0fc8cd08187 0x2ae435f416f86ca 0x118c1b8841d1582 0x180c4b589410182)) (q (w 0x3061c284ed0dbe 0x25ea0b9c55d12c9 0x5346ae41db83a6 0x76c06b86ed02aa) (w 0x2fdc0ea89c103a6 0x5361078337041e 0x257c37682191805 0x72c439814d17ca))))) (q (q (q (q (w 0x3ba0a6c1d303b6 0x30bc3d841db8b9a 0x155c03e8135077e 0x2204474821915a2) (w 0x175c2ec88571382 0x205a0a6c14d0ba6 0x1eca0f2c82905e6 0xce211ec811119a)) (q (w 0x99412042698b36 0xa3e1c7851a8483 0xcda163c279039d 0x165c2d2861b0a92) (w 0x11a421d842485b7 0x1374562430988ce 0xd3e5d78b328697 0xe3e48183291371))) (q (q (w 0xcbc1cdcd5f06b1 0xe3e048838f064e 0xece35c8051078d 0xbbc044820b0301) (w 0xfd419483430682 0x19744b5835906b6 0x15d438a870b0d52 0x103647385748417)) (q (w 0x107614182891665 0xd8c0fc82d11665 0xb3c60b445786ca 0x1142e581310256) (w 0x117c0ba44998212 0x293424589b482eb 0x12643bc81750802 0x21dc22f842706fa)))) (q (q (q (w 0x4d42ae88890ac6 0xf5c21e417587c6 0x1b7c65d8a130c0e 0x249c1cb8653082e) (w 0x21d44248a411446 0x10f6330847d02b6 0x126643b8a1106f9 0x126421c838109a5)) (q (w 0x56c43a88490c0e 0x126e1eb886710b2 0x2ddc44480630ff1 0x126c6718cfd0802) (w 0x1b7c0c28a1300fa 0x119436b89410cba 0x10f409a84b9082e 0x1984079886709ae))) (q (q (w 0x18e42c847d10ee 0x1de421ec18902ed 0x114c67e87b300c6 0x2e443f983c906fa) (w 0x21dc55984d719c6 0x98c5f487f880c7 0x20ec36486a906b2 0x29e40c583f50c22)) (q (w 0x10f43ab81770106 0x10f66718ab31122 0x2ea40798a2f08c9 0x105c21e80f38ef2) (w 0xefc42c80630f66 0x1fcc1e4837d08a6 0x2acc26b8ce31722 0x1264219406390ee)))))) (q (q (q (q (q (w 0x137c512443380c6 0x18e031843310ee 0x1ecc0c486610ef1 0x5ec0bb88df00f2) (w 0x1fa41bc861d08ba 0x137c25c8867089a 0x18e42c806310ee 0xb0c67684dd16f9)) (q (w 0x10f64f8861c8867 0x33b426e8add096e 0x1176022812e88a7 0x1de438a80f11a71) (w 0xb44200845d0ae2 0x26dc30e85c3179e 0x5d40b484710b96 0x153c2ac855d1112))) (q (q (w 0x1ecc1f189c1091e 0x2b7437584bb026a 0x12dc229842708be 0x114c2ea8ced09ba) (w 0x95c1058b3082d3 0x20c04887f904a2 0x25ac1fa807d0f66 0x10045e785710e16)) (q (w 0xd2c2ac854b1112 0x17542e589b70c3e 0x209c43a88490fb2 0x33b422f83bf09ba) (w 0x1734393417582d2 0x197436f823d09da 0x21641fa86c912d6 0x3cc0c48b848417)))) (q (q (q (w 0x1d5c041820a81e7 0x216426e83e301e6 0x10dc06780d5082e 0x1ecc10b806306ee) (w 0x33b40b483bf02ea 0x10041a5888880c7 0x18e676806301e7 0x2044105c3851b11)) (q (w 0xf8e2e485cd1106 0x95444181d51021 0x29342a5838501fe 0xf8c393861f148e) (w 0x1cbc03e80910ff2 0x33b41df84dd01e6 0x4d425a87b310b2 0x33b40b4817500c6))) (q (q (w 0x1004562882480c7 0xf12079cced09ba 0xde41e487f109ee 0x14c0fe890882d3) (w 0x340418088d082eb 0x33746c843799a5a 0xf8e4108a890216 0x24412ac2550215)) (q (w 0x95c0f8840d00fa 0x2e0c1df854b07c6 0x52c4f08b3d104a 0x11442df85590aba) (w 0x3cc30e861f162e 0x137446f816906fa 0x18c300882119da 0x354067812e81e7))))) (q (q (q (q (w 0x1c5c18e85cb086e 0x1361bb8375009a 0x1e40c4840106f1 0x33e693817b02ee) (w 0x187a06ac3791a4d 0xde6676817789ba 0x293469080eb174d 0x42409743e3947a)) (q (w 0xf8a228c4750e4e 0x1142288401008a 0x33ac0678135123e 0x205a067c3751706) (w 0x137446f80cf1772 0x18042ae882519da 0xb441bc85ab00c6 0x3cc1bb85c305a6))) (q (q (w 0x42c07883ee819f 0xdd607788950ffe 0x205c06ac40101a9 0x137446f806506ea) (w 0x1966968d0119da 0x1ffc69082f917f9 0x35440b80ef031a 0x15744128d0100ca)) (q (w 0x349c2d580630c02 0xde42e182d31706 0x33c69680f306ee 0xe142e4882280cb) (w 0x10042e58c8b07aa 0x34b4300855d104a 0x2e0c031837900ca 0x322c1058b82819f)))) (q (q (q (w 0x17342e588230ffe 0x1004067804d0b92 0x208403285bd167a 0x33b426e80f311be) (w 0x18041bc855d104a 0x30f4676406380c6 0x17fc3e7406380c6 0x328c6ba40659666)) (q (w 0xfd2067c7510f52 0x2bea06ac4eb094a 0x352077c61b022e 0x1ba206ac5ff19fa) (w 0x2441328aa300aa 0x175c67983a681e7 0x186c682888f0b56 0x14c1428b331716))) (q (q (w 0x35454781750226 0x264402a86c90dd2 0x17fc43a88490fb2 0x356559855d0122) (w 0x81419c81351205 0xd8400f82cd04ae 0x186c2f981df1692 0x33b42ae80d50046)) (q (w 0x2caa06ac0911566 0x19744b58183095a 0x222455186e90dbe 0x35604885ff01aa) (w 0x44e17880f112fd 0x15d4105c3bf16e5 0x154364866685a7 0x21d442487d90122))))))))) (q (q (q (q (q (q (q (q (w 0x9440f888e886eb 0x2f5c67643798432 0x175c4e08ae287c7 0x335c3c98433117e) (w 0x9dc44487570816 0x219c5598b3304f2 0xf8c5778ced0432 0xbcc09043e39566)) (q (w 0x223c408813504ae 0x23bc6bd833b17ae 0x2acc1f181b1036a 0x23f21f1cced0432) (w 0xa6c219c2f3142a 0x35ec19b888f1022 0xde455981b511de 0x6f410c825104ae))) (q (q (w 0x33b41f1807d11d2 0x2d6c4bc88be88a3 0x1f41bc845117a2 0x86443b8ab307c6) (w 0x2aca1f1c7b319da 0x15d44444451958a 0x114e55985590aba 0x187a228c4511ad9)) (q (w 0x2644559871508a6 0x27422883e30216 0xf8c08589910f66 0xf8e43a88490fb2) (w 0x60c0c0807f0909 0x6345c487710eae 0x130c26387930316 0x244c27584ed094e)))) (q (q (q (w 0x21243ec84530e26 0x115c30f886710ea 0xf8c01188df0c3a 0x2b1444484011566) (w 0x2634535407f9566 0x187c2ac807f0cb2 0x1fe5598ac51112 0x102c3c9818d0ead)) (q (w 0x122c3fa88d1098e 0x1dc4599894d111e 0xd84173861305a2 0x16ac22b807f04ae) (w 0x2b1430e88df1112 0x219c55983e30046 0xfec0298d6c80ff 0x2e221f1c2571566))) (q (q (w 0x222446789a30cc2 0x25340ff888f16c6 0x1dc417383e310ce 0x45c6c582150c26) (w 0x42c4c8802306c2 0x33b412b8ab317ae 0x1e4c09e87b288a3 0xd941b089a502d6)) (q (w 0x1144599413d84ae 0x8543098771027a 0xd8408b88111b16 0x2f5c08589910046) (w 0xf8c27586e90cba 0x12fc4338ced04ae 0x2634229413d80fe 0x1fc25f84eb0dc6))))) (q (q (q (q (w 0x354433413d827a 0x1ecc03f810b097e 0xf8e6768bd701ab 0x19209ec4010279) (w 0x157413c8273003e 0x114667682191566 0x4f44b285a11135 0x35456884511112)) (q (w 0x1fe1f1807f19da 0x12fc2ac87ef0079 0x2cec3a88a19003e 0x2bc4432825704f6) (w 0x218419b896717ae 0x56c27140d58432 0x7b430d835308b2 0x15d42bb8559045e))) (q (q (w 0x32b401e86e3131a 0xafc2058323097e 0xde40338b54827b 0x237c30e829915f6) (w 0x32246b98359027a 0x217c430852f0816 0x2acc06a80230f9a 0x864578833715a2)) (q (w 0x2f5c228886504ae 0x26403f85ff19da 0x4a40918b8881ab 0x1240c4891f02e2) (w 0x4d467683230fee 0x48e03f85ff097e 0x2944748bbb1ab9 0xdf422a84df0266)))) (q (q (q (w 0x2b445ae82cb0246 0x19450c8cad10c2 0x3543a8827704e2 0x2acc03f85ff17ae) (w 0x4ce6768219066e 0x4b40ee85d50229 0x28c054803f11d2 0x48c1be84550266)) (q (w 0x28645ae82cb195a 0x9dc138806517ca 0xcdc57880d50ea2 0x8644308bd715a2) (w 0x33b4559807f0bfe 0x24c0e78d7c8147 0x3561bc821904ee 0x263420282d307e9))) (q (q (w 0x45634f86a512d6 0x48e676825717ad 0x4ce4038d990f51 0x17fc1268963037a) (w 0x28c3b8821900fe 0x45209ecced0246 0x1d441bc807d0246 0x9e44328ced01aa)) (q (w 0x35603f85ff027a 0xc0443485cd117d 0x17fc0d880d506b6 0x1dc4676821900fe) (w 0x201a06ac1230146 0x2dbc08989c10bae 0x1dc403e80671712 0x1fc2ff81230146)))))) (q (q (q (q (q (w 0x2d6a08acced15a2 0x4cc5f281d51382 0xcdc08a88e9037a 0x17fc4308ab301aa) (w 0x1dc4676821900fe 0x64206ac1230146 0xcec50c816b04f6 0x21845788b3b16da)) (q (w 0x8c10c8bd7066e 0x2acc67680a301aa 0xad2051c07f0bfe 0x3bc08b855d19b2) (w 0x3be43f8a3281ab 0x4561b182c902dd 0x48e67682e31b15 0x1943b883071ab1))) (q (q (w 0x17fc5598ced121e 0x218a032c2e700fe 0x280c0e1884f0baa 0xc642c5880710d2) (w 0x21845c68065060e 0x28c085807f0bfe 0x2acc487877105ce 0x26b2099cced042a)) (q (w 0x201c4348a5b0b16 0x91c0998bc30626 0x195c32c88bd0cf6 0x1fc2ff835d0306) (w 0x4d410280a30216 0x243c3b882e70672 0x33b45598337042a 0x4f65b188648267)))) (q (q (q (w 0x240a0adc4551611 0xce419b8135040a 0x9946b9417184ca 0x1fd2117c401039f) (w 0x2b145bc84bf0b56 0x162c2c9872c8533 0xb8e20088ce85a7 0xd4e5af8a6709d1)) (q (w 0xc4c30e8135097e 0x1f3a1f1c2d1134a 0x192181c3070606 0x5bc04881330536) (w 0x2e24051810b10c2 0x1fc2ff8ced042a 0xc0c40380f107c6 0x17fc297887f0ee2))) (q (q (w 0x8545598b8900fe 0x3c4057406599da 0x8145c480a30216 0x2be032836104ae) (w 0x35443282ab14f5 0x4d438583391816 0x90c48188631192 0x1d4406780810baa)) (q (w 0x21840578771031e 0x8145c480a30216 0x1941b1836104ae 0x17fc4038ab319da) (w 0x172c06740af80fe 0x814051810b050e 0x21a4032836104ae 0x33e03f85ff015e))))) (q (q (q (q (w 0x63c25f87110ee1 0x33c3e7829311de 0x2bc43485f310ca 0x42c03f85ff100e) (w 0xd8410a8b890146 0x2acc676806506c6 0x196051810b022e 0xcdc05180d50215)) (q (w 0x33b4559806515e2 0x33e0328122815f 0xd4c50985cb109d 0x286432984bf0dbe) (w 0x201c45f80f10dea 0x2bc0c78bf50ee2 0x4d4067836106c6 0x33b403283370676))) (q (q (w 0x1fc2ff88611566 0x2de402340659712 0x2bc445f8afb008f 0x11c15a40af866e) (w 0x3c44f3404795f6 0x4bc5ed815a819f 0x219414a80cf0ee2 0x17fc5598b790c3a)) (q (w 0x2e24051810b00fe 0xfba08bc0650046 0x11d44f285cb1946 0x21940678771025e) (w 0x17fc40380a30216 0x1940118b8900fe 0x5d41d583de819f 0x7ec08b80cf0aba)))) (q (q (q (w 0x27ec15580cd19a2 0x201c430829b008e 0x194057807f0bfe 0x11e6768ab30146) (w 0x2e24067cbd50215 0x33b4051804704ae 0x265c5ec8b8e808f 0x1fc2ff804713ee)) (q (w 0x28c03280af042a 0x89a023cced1566 0xc545c585bd0ac6 0x24445588d6815f) (w 0xb842c881178386 0x9942e5884f1946 0x8c5c48b6310ca 0x42c0e1804700ca))) (q (q (w 0x1fc2ff88070146 0x239437e41239566 0x70c17085910a1a 0x56e2e58ca28267) (w 0x48c28e80910266 0x201c051810b1712 0x2e22091c07f0bfe 0x4ce03f85ff02b6)) (q (w 0x28c0adcb770215 0x89e348895b1712 0xb7a091c1330246 0x28c08581c3044e) (w 0x201c032802305e6 0x2652099c07f0bfe 0x89e13180811256 0x4f628e851f0279))))))) (q (q (q (q (q (q (w 0x121c24183d91831 0x1f4c61589c50c6a 0x217c462886504ca 0x89c3a887cd1086) (w 0x4cc09e81c305e6 0x14244e0812310d2 0x2e24051810b1566 0x17fc40380650046)) (q (w 0x21a2091c04700fe 0x2acc0e782f30b92 0x19401180a30216 0x17fc431807f0bfe) (w 0x201c091840100fe 0x2192091c07f0bfe 0x2184559812313a6 0x11e023807f0bfe))) (q (q (w 0x1c542bb41238b9a 0x24420080550267 0x89e5fc8046839f 0x15742a7889b0c3d) (w 0x2acc11389cf043a 0x9940e7422799da 0x217c2eb88630a3e 0x21a45c487cd1086)) (q (w 0x89c43280470246 0x194011807f0bfe 0x42a011c0a30216 0x1cac61640478122) (w 0x354446640658dfa 0x22bc25e407f81fe 0x9cc37740a38976 0xaa444e824d0247)))) (q (q (q (w 0x89e692877c839f 0xa563d882650f45 0x20fa181c3c10f61 0x1eba183c88d04ca) (w 0x8642a843538122 0x208c2fe88868757 0xe7e1cf81ea87b3 0xf7e23e80f508cd)) (q (w 0xcec50c816b17b9 0x55437543e3866e 0x114e23d88d288a3 0x77c5a48ab10c35) (w 0x123e048817088af 0x23ca228c15308a1 0x16ec6cb44999622 0x11ec274449b86ee))) (q (q (w 0x127e13f8582893b 0x131e1bb842715f1 0xb9226fc3851b25 0x74608381d1061a) (w 0xc36469851f0b0d 0x138613687350e45 0x126a279c5051809 0xfac4c5449b86f6)) (q (w 0x14162e68a8487d7 0x15121bdc37b098d 0x1fc426d44c78a06 0x7a627d81e889b7) (w 0x2ba026c1b30099 0xddc02540af8372 0x14560c48c988097 0x3642270c40509c1))))) (q (q (q (q (w 0x177406e452d92aa 0x14be0aa8c0081bb 0xa42025c40f0095 0x98c1cd4291862a) (w 0xc44005439b8102 0x15c4664317862e 0x1b7c52f45338c9e 0x9a613485a88a6f)) (q (w 0xaf422580bb0d0d 0xbe434c811905ba 0x1a4c325848101ea 0x112e4a087210dae) (w 0x29c2240c6b30e35 0x13b41cb83d7088e 0x244c23185e909d2 0x1a8c3538941117a))) (q (q (w 0x12022a2c47b0d3e 0x147c31244818176 0x3622b3c1c30ac3 0x36619c861d05b6) (w 0x6122b5c47b0fe9 0x27643cf45799ade 0x15fe12c81e88af7 0xd5c2d0c9150939)) (q (w 0x3fc6a945a98f46 0x15c01086448b63 0x29bc61386c10692 0x19743498357119a) (w 0x62c0b745b38d52 0x258460445bf9772 0x182657e87b68beb 0x1eda312c4b31135)))) (q (q (q (w 0x31e43da46338122 0x18ee50c86ee8c6f 0x205231ecb4b04a1 0x62c4a846418bf6) (w 0x199e10880a08c9b 0x70c04880f10e31 0x1efc36e869d0ec6 0x1a0e15c86448ce7)) (q (w 0x1ed2115c22b0ab5 0x7943ff457b8af6 0x20e4179888a83cb 0xb8c41c4685901e) (w 0x1a1e41b883d0ed6 0x1a2e3d787fb0f69 0x35ca347ccbd0f51 0x3c449b426d84da))) (q (q (w 0x1b8e04887b08d47 0x48a373c2f905c5 0x2c5425e412384f2 0x13cc2ab46fd8976) (w 0x24d423444f38a9e 0x1b7c275470385c2 0x203407f87ae8e0f 0x119c07a8d2c8e23)) (q (w 0x204238ec4750e2e 0x33e2396c7ff0c02 0x14a436986c51132 0x277426d8ce30e3a) (w 0x8c1c283bf0e5a 0x35242e685cb0032 0x6dc59e471d8b92 0x2372399c1b90366)))))) (q (q (q (q (q (w 0x1cd638b8d2d0802 0x8c26d8475104a 0x1c742a7855d0e5a 0xe1467189dd0e66) (w 0x35242e685cb0032 0x1cd4444473d8b92 0x15741c2873d0c02 0x352439680190a9e)) (q (w 0x27742e5871d09b6 0x338c01185c90b9a 0x18a26dc4750e66 0x338c01184dd089a) (w 0x338c26c816880c7 0x78c0e441698046 0x18b436082e10cda 0x4fc1c283870d26))) (q (q (w 0x28c43748141065a 0x212407f84ed149a 0x283a09fc6010fb2 0x164c23241c98a3a) (w 0x7166458827038a 0xa8c19283571075 0x1a4c4a082dd038a 0x284c37486df0d52)) (q (w 0xc4c18a8d2d01ea 0x33e40e485f705ce 0x186c5bc84bf0ab2 0x173439685bd0c3a) (w 0x338c2e58c8b09b6 0x13e44b586d0838b 0x11e438583d306d6 0x293c5078a6311fe)))) (q (q (q (w 0x322c1c284010782 0x15642e485cb1a92 0x8c1be87e70872 0x5a43998ce319d6) (w 0x15420e4c51d19f2 0x2cf42b285ed120e 0x72429a853f1382 0x27ca0e4c1c519c6)) (q (w 0xefc36786c91296 0x322c1b081c309e6 0x172c2f88d490e5a 0x33e42e485cd13ba) (w 0x241c3998cd1040a 0x71459e82110216 0xefc36741e399c6 0x205c300883a8423))) (q (q (w 0x15940f180e0862b 0x78e0e28ce3167a 0x55a136c40b04d9 0x152c56e84bb00da) (w 0x2b741df8578870f 0x1f404980f10356 0x8c127824b1706 0x24c117810a8127)) (q (w 0xe1c671826d1a42 0x17343968cf90c3e 0x34b40fc81f305ce 0xc54671802300c6) (w 0x24e0f1831d0632 0xb74232859312f9 0x1aa4349894106ae 0x11f450986e90dbe))))) (q (q (q (q (w 0x12fc2e58c8b01ea 0xc6469683150126 0x1cb403182e7063a 0x153a049c1e30b9a) (w 0x338c25f86170c4e 0x4d45378b828357 0x1b2432e804d0972 0xdf40d583c50422)) (q (w 0x1cb44ee873302d2 0x17dc2dd81e30b9a 0x322c2e48d490046 0x33e40e480930b96) (w 0x34b20f1cce309b6 0xe1449d81e307be 0x6ac1e282110d86 0x172c2dd8d491916))) (q (q (w 0x24c2fb85c913ba 0x33e40e485cd0e5a 0x24e26d8ce30046 0x3344119827900e1) (w 0x1f9c55789dd01c2 0x5a40e280930aba 0x24e0118ce30e66 0x207a070ca911029)) (q (w 0x20e20d5c87d0bfa 0x23540c141c58802 0x78e20088248393 0x7e63c285fd0f2d) (w 0xfcc1e9836b0da1 0x24e2e38092845f 0x1c42125c54506ad 0x93e2328463070a)))) (q (q (q (w 0x21a2136c6751585 0xc5604988290c06 0x13a427683ff0991 0x8a61ce82288633) (w 0x1be218ec51f1a2d 0x2e521c3c38501fe 0x4aa1cec08504ce 0x2eaa095c131059e)) (q (w 0xa2409242cf8f1a 0x5160a28806824b 0x24ec23484ab030d 0xf0636486c30cba) (w 0x13a21e2c2650ae9 0xd641ab84eb0452 0x194c328869f0dbe 0x5ba1a2c3450caa))) (q (q (w 0x113619c833b055a 0x2504496858d08c9 0xe9438285768993 0x57c04d43a58746) (w 0x102c31f8913007a 0x244c25f803c8137 0x15c42d587130c3a 0x57e205851f17d6)) (q (w 0x20c26dcd310cb1 0x205a27ccd5b0806 0x20e229ac07d0db2 0x15c327453f9212) (w 0x2e416f82a30042 0x192c34989050302 0x2b6c2f4872b0cba 0xfec484883f0b5a)))))))) (q (q (q (q (q (w 0x122c3e2882d09da 0xa8c29a454581e2 0x1974349890505be 0x15140e242a381e2) (w 0x1cac27685eb0a3a 0x122c2ff82a30dd2 0x1dac54c8801107a 0x20fc48481c48547)) (q (w 0x26b42f585ad0a3a 0x14d61fd848b0e56 0x21c1d0c3a10891 0x46c08c82df0042) (w 0x192c34989050302 0x13a41eb85350cba 0x1f14416883309da 0x1c6a010c0f10916))) (q (q (w 0xb744d685af0202 0x1a4c45e89050172 0x1ba4370865d0c96 0x3c4151810b0042) (w 0x1dac24587c5105a 0x8654c8801107a 0x1232043c4f70aad 0xfe441c8b530aba)) (q (w 0x171c41e41019656 0x25ac36f82a3893a 0x117c589874b0202 0x11261028a748203) (w 0xcf414d8b530e05 0x200407f81350956 0x83219ec82f0ba6 0x18a4315866f0006)))) (q (q (q (w 0xae40f382210a6b 0x19ec17082df048a 0x61c32b86591236 0x161403e8205067a) (w 0x3fc30187c51066 0x20040e1882f0f46 0xcf62e788370ba6 0xb7c0c382b91355)) (q (w 0x19e433e891b12b6 0xcf40e182470f5a 0x180c2e9880101fe 0x20b42c2807d0b1e) (w 0x20bc41887a3002a 0x200219ec5cf106e 0x159607f85458ba6 0x13e219ec33d0215))) (q (q (w 0xcf404a874b0aca 0x1e8c2e78837105e 0x1744417433d8ba2 0x19643628b1d0acb) (w 0x12fc151458d8306 0x1fc2a242a3896e 0xefc15184170a8b 0x1d2c04a810b184a)) (q (w 0x1b1436f858d0806 0x1f40c186590ca6 0x2d4c41b882f0f46 0xa8e2e7833d0ba2) (w 0x1b7c0c2846109d1 0xfe4364896b0cba 0x12f425c83bf097e 0x4d42a28461882e))))) (w 0x20bc3d1807d0546 0x173c19e85d116a6 0x547 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(12,14362787926),(15,1139540460647653546),(16,74960485185570016082788383),(17,1982682),(27,183632065593358),(30,193521630543889),(33,360328654200455185),(35,11677196303),(37,72845750544066088493457553),(38,9187568535829147361433),(41,139104395854000),(42,8782530966338704686193726175043598),(44,1441254696840339512),(49,16241868957),(50,130568453148416927244681254),(56,9335137993064527020204),(57,106115422871725),(59,4169256925423617785887),(63,3210102802481504575502),(67,14430060714),(73,2039994),(77,129661463334018364190367758),(78,1072086299601892661888882589727),(79,227051231723537),(80,8486322025807343861928),(81,9298145413631751454874),(86,1035927981531652239),(87,1139547610493132953),(92,86448526675474818955157523),(95,123323051700608133906350132),(96,2312449737063961341981541204770839),(97,8080642294215360282803),(99,13578389044414869012497),(100,534854176828936409132123234440),(103,842270998530490399),(106,5132048851040162269328752805806127),(108,1139544862452310194),(110,126456119214201),(112,138550948839478),(113,770141927713792022),(114,6899775864301420797974),(118,1139543212044017839),(119,7121285480150742540412),(121,279804675418484490731815976991),(125,1012721392766761445256419581966),(128,5132051329338571711810675487014926),(129,1135033562417520711),(133,1425454),(136,117659959230615),(137,2398324453952106733582),(138,1026926829926441120),(139,31133455808758555693408287),(142,136905438937190),(143,2398328957552807895062),(144,2398328957551734112270),(145,8892357563211104788655),(146,1085494517749522601),(147,1089987120515678387),(149,7969808679346279465096),(153,1945617168411000880),(158,76472601663741494582632538),(159,599189578592249364127955664927),(162,8043618185727237677083),(163,12550799406),(164,1117024664419754118),(166,1080966727188471920),(167,11142675620042320863246),(172,15680642283243920031792),(173,157241839968278),(175,931007378565317623995586510865),(178,76473745411448850015985837),(179,1860019085119840278),(180,16242024634),(182,106114483167377),(183,1026926829993549984),(184,56523849616816649693028366),(185,1139543210433405103),(186,139104395853993),(187,139104060399773),(190,72845344589573134576918664),(206,23757471843),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,16980541549),(212,8080583716077814079510),(213,16912957541),(214,1135039057291722886),(221,9335169523761758757043),(226,131954280898624),(227,6899906538516784431238),(228,194065882890254),(231,596756014607177867081553363110),(232,824256599686324359),(236,1035927981531660455),(237,1581239),(238,1035927981128999046),(239,1139547061408858297),(241,131953878245434),(242,9150449853955188408377),(244,277330306866150144393750085666),(245,297137347494716231541116469282),(247,1089973926376087722),(251,128104850071694),(252,138550948626460),(259,117659959230487),(261,102816082141259),(262,1342104577746755594),(264,1504313883556110423),(265,124259512213643),(267,1139531116342124698),(271,837765199746654346),(275,138554706690072),(276,3166841946426044148030950735741819418986127386),(277,37480722217142522764345393),(278,1089933789302071357),(279,826974172819624157223280246854),(283,515044717463179285298995609736),(285,130302598029450),(286,10552627581334896435214),(288,11142342363015744405542),(293,168800160878664033851721119672496722214964),(295,12618608874393092939858),(298,93469629595694),(301,1771099123350428106766),(308,8966135548799899549850),(310,508963388647989330),(327,8560329705973458714759),(328,76473745654666869326880921),(330,1080969466973904926),(331,2434136767347830231678982132613144),(332,1139543204996775992),(334,13557440685),(336,1085492868750647441),(337,1094480272164970560),(339,11289920815357093109778),(344,842273747377537171),(346,1089971177462849682),(352,1116992773347090489),(353,12550643851),(355,1085494515534741673),(359,981886983817388059),(361,4464630027627306311705),(365,139104530227387),(369,544997684231471129),(385,1080923291176861726),(387,9298239982621621100591),(388,846853145309220564801958363154),(389,1116971880478531599),(390,931039112868091517959456620582),(391,13097638680886774136866),(394,14631256184),(395,8412584594056007590023),(396,15054128499942016876610),(398,36574175471421786637598734),(418,5821299172063615601848455277027354),(419,1139543209292456105),(421,139104395944093),(423,41377130217061116285878842228112162930),(425,126450682683407),(441,139104060121269),(442,40213609309650096820791241441123098655),(444,102816082632846),(445,1139531116678127770),(448,5839069206),(451,31435871731103500308176927),(452,14362820694),(453,12027736550504451858438),(455,292766414593712159),(461,2398346971400487780369),(462,34155954825249610090799121),(463,297137347494756763937762803746),(464,136128400686889749762659555718424179056646),(466,34155438284886500071055374),(467,72846488431799449416114232),(469,129757540212911),(472,1012731670813146649329471389730),(473,1751976677145673803),(480,101250895091998261088796686),(482,13577312604387119996975),(483,1486237360156401674),(487,414375148263784470),(490,391857152744218649),(492,138553901662310),(493,102816284008602),(495,1540278906014588953),(497,9334966834837874622625),(498,132505983885485),(499,139104060350645),(500,435806883542358030672054009992),(501,1090001416650145997),(502,91283234518897568692690982),(503,508955139558858774),(518,4169450593403546238990),(520,1085497266260017296),(521,16107839632),(522,13577348635934797389872),(524,130305752522906),(526,8929309605300572397682),(527,1540287703315832914),(528,131956026589296),(529,132506721067057),(530,12470512453668838203410),(532,76473524235186243397812378),(537,4464404830053416173606),(538,995415378779332754),(542,9335142493367498858642),(546,1288059732078215175),(548,1950152650050027534),(549,849264348114804446113095409689),(550,8966144546653305307290),(552,8929210522808557289586),(553,13872496542763753201751),(555,626472622208505626052795744392),(558,65289410679054060817121415),(560,66194370612934451868721166),(576,289708195437664667597495754773),(578,15052993573043099418649),(580,69953158878997602000673553393532723247),(582,1085497268072161425),(583,6899883986427813683231),(584,1026940026482163865),(585,13577821513895402668107),(588,34154552733074675485499430),(589,139104932815061),(590,193522167414871),(591,1085495067505189009),(611,9150670557827942711496),(612,1022573837773095336522956595222),(617,2515266406971510306941989988876316),(619,1026942225773822109),(621,1292589723743289358),(623,66499000216627483458658318),(624,4169450585154323169297),(627,9298240001318688735419),(631,13577821562824274280528),(633,124258371403944),(635,1859799),(636,463918592455524369),(639,9150404801458388541468),(641,16175112400),(642,136901748490410),(650,75264524574524632911257745),(652,109413622153383),(656,120410617634955),(658,2454431560583041301546289728946210),(659,1135012669683376192),(660,1139543212178481356),(661,931039717331005828323848421448),(662,626466576730740223124978262030),(663,8929210537654111821963),(664,7896075758342134489233),(665,3189129079498663883898924197566310466168438790),(666,2312442300355490579888528435773474),(667,27650662488),(668,12550815917),(670,106114214764697),(671,9335097450772678180928),(672,1117024664621465800),(673,1117024664621465768),(675,1117024664621220008),(685,37480722217142522764345388),(687,132506319544525),(688,36574175471421784959795225),(690,133603548381248),(691,36574175471421784959868953),(693,544999332760969272),(694,1135039063399170220),(700,508947441903648782),(701,1116998272918429726),(703,2271889873847502041422045460684834),(707,13208395741161340067878),(711,119859653853248),(718,12550774938),(720,176479737184343),(723,76171292834325781498192026),(724,58032903867947036598272030),(728,12618036865013211652127),(729,71946777681974904421364665488796540957),(735,1026926829389455513),(736,138550947733519),(737,1117027414004367540),(738,1135041812513849524),(751,1020120928945452853645913292880),(761,139104932995265),(762,1139513522142937256),(770,1751968432419192890),(772,138548129792015),(777,8929093428119875035250),(785,14351864145614343323654),(786,121509659238538),(788,14315123789751604543522),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,138546786983951),(794,4169432579004432842800),(795,1585403414450520089),(796,3547451),(797,9335079442970366541992),(798,9298240001316742316174),(800,138550679658550),(801,3350805),(802,282270278373146871828672757766),(803,3449113),(804,3514649),(805,3547417),(806,869290946961055897),(807,1825580289944514897476308764278790),(808,3416349),(809,3383583),(813,963869287847886934),(814,3547423),(815,14647165183078376472610),(816,50033617788953),(817,1783493629810786362),(818,2515301071408230481915288220090426),(819,8486322025807343886504),(820,869297544769192109),(821,76473708765689471380701358),(823,3186987),(825,569507429804535191909641347114),(826,1589827299216908370),(827,1135043460169924701),(829,3481903),(831,34155991687194967395319822),(832,3186995),(833,282270278373169389826809610246),(834,9150666030035837517881),(835,74962256289195867029110840),(836,1589801458478759958),(837,614090803520912363533076127774),(838,138553096110173),(839,16913219614),(841,3547447),(842,3383611),(843,8855504605810728960144),(844,13872496542762075086873),(845,1017933375103910044),(846,80273610948638),(849,2066283060076048801817),(852,3547457),(853,3187043),(854,40212879281571180919325734689263722610),(855,3187015),(856,14647165200672710262850),(857,14942313105852063088706),(858,15052993570294320398402),(859,3252579),(860,3187019),(862,120960977158219),(864,11437373169657520209951),(866,3481935),(867,3514703),(869,3318099),(871,1504264404861640778),(872,6774572422831445352316657853841474),(874,3514711),(877,7121240442505469853848),(878,1035908187906162790),(881,131948911910927),(882,1139544312226996437),(883,544997684231462937),(885,1089951383434608754),(886,1080944184179867760),(887,1026919683100868776),(888,1292558934397468686),(890,1288059732078313497),(891,2941263),(894,8929210537655118545042),(895,120410079993883),(899,27649605712),(900,1441187618846343197),(903,202864257859632),(907,1121521666105114777),(908,1734183115005848895502),(909,1819518576525467666),(911,1445717610041311280),(913,157232243359761),(914,188022327369750),(915,1117025762857664601),(918,133053390700598),(919,360328654200455182),(920,333304857412976654),(923,3209985700644520189978),(924,3416445),(925,4169450593402942357552),(928,12987642871347533709399),(930,1139543761396580464),(944,1080969473349263407),(946,1139547061408899245),(950,216198623455862810),(953,5030631862445675805811126671048840),(973,1445722007819452472),(974,1139547611097038878),(982,31131869222130632009891854),(988,16980541613),(989,125359158403281),(991,819735405792378934),(993,837749804301860922),(995,864771402066083904),(997,14315123807345938333762),(1001,36574175471422335386845231),(1003,72846488431799447537066040),(1005,1540278906819895321),(1007,508947441903681553),(1009,1135006073687965820),(1011,76473745632148873740386504),(1016,139103389311181),(1018,544999332760977464),(1019,121510666248348),(1022,123616834470152191827386402),(1037,1117010367815032890),(1079,1035926881885814886),(1098,106114617417873),(1099,1139543762806513837),(1100,183626025746502),(1102,1085468127255675049),(1104,11142342353119804121105),(1105,3383655),(1106,2629919),(1108,299601136580997818180438376462),(1110,1117019161626460249),(1115,2941215),(1117,1364693503376089102),(1118,3449209),(1119,1089973926376145066),(1123,131953879081072),(1124,3383599),(1126,1288077325875011598),(1127,4464621029225822355481),(1128,544999332492476472),(1130,2892063),(1131,13208332681419566800943),(1132,133603213615279),(1133,1896081971361808440),(1136,131951059673118),(1137,3481959),(1138,238046347968526),(1140,102816082608270),(1141,11142297321521979711530),(1143,139104932823221),(1144,71635164107590728847581198),(1145,1441214007528063023),(1146,842269348726972551),(1147,94012136865822),(1148,15200662114419358572592),(1149,1094477525801844870),(1152,1139543212044279963),(1153,1771099123350428139534),(1154,1288059732078305294),(1155,139104596893867),(1156,139104396050640),(1157,139104396001482),(1158,2398346971950243561486),(1159,9334921798841869369497),(1161,3514721),(1162,2892097),(1164,2744623),(1165,3449143),(1166,50579615465489),(1168,16913219770),(1169,3394561233270834855965),(1170,1134987379708313724),(1172,1139531664957218976),(1174,3383607),(1175,4612231005115496538168),(1176,26296534905579585715617823),(1177,2398324453952576495638),(1179,2066283060076048801814),(1180,16980418780),(1181,3449175),(1182,2810143),(1183,3247018808625449877526),(1184,3383639),(1185,3088727),(1186,2547999),(1187,1292624905967648790),(1188,1292563332980850710),(1189,3547439),(1190,136902151110825),(1191,2810191),(1192,106114617548960),(1194,1139536064883155144),(1195,1117010367546597430),(1196,11806425149669825175577),(1197,3514655),(1198,28790456400),(1200,2072805),(1202,129755929600175),(1204,2398346971951317434382),(1205,3383631),(1206,62128313122830),(1208,360326455177199633),(1209,132504104575136),(1210,3247018808625449869326),(1211,197369921093702),(1214,8929061886975671803965),(1215,2398328957551734079502),(1216,116560246309013),(1217,1771099121151404851214),(1218,9150670557827942449320),(1220,1035930179346415643),(1222,3481969),(1223,238048629981240),(1225,1116994424628682904),(1228,1035929631336022183),(1229,8486484158686758821927),(1230,68916704763853643288092822),(1232,12549775403),(1233,7651246166),(1234,102816753819802),(1235,16624574905800796888285198),(1236,9150454355355659141272),(1238,1693419988129865753),(1239,1135043453391888414),(1240,8053899350),(1241,117570471175457090184601610),(1242,8053997654),(1243,7651115062),(1244,2398346971951317467150),(1245,1116998270905163831),(1247,13208332681418425950255),(1248,16242229475),(1249,986406529451376791),(1250,4169256925423617753102),(1251,15167873163),(1252,15167496235),(1255,139104396001450),(1256,102816149790862),(1257,139104396017840),(1258,1657386792259026961),(1259,139104597450972),(1261,16710811702),(1262,2040035),(1263,990912328974688403),(1264,9335079442422691348680),(1265,986406529451647123),(1268,2398346976349900914710),(1269,7121285473553404272764),(1270,990912328639144083),(1271,16980476021),(1273,11142698173774585741350),(1274,1085497268072218825),(1275,8855301948225745174700),(1277,12550594707),(1278,3449191),(1279,8855301946026721869968),(1280,134704738697353),(1282,193522167373904),(1284,1094477526070542490),(1285,544999333566283856),(1286,193521630511121),(1287,62129655578716),(1288,139102919434394),(1289,193520221216793),(1291,6715398548333900587023),(1292,139102986346675),(1294,1292581477406097430),(1295,3247018815222519644182),(1296,120410617782426),(1299,2066283061724846407694),(1300,1441220604597829661),(1301,995415927796752562),(1302,508957341333929998),(1304,396364601333694486),(1305,106115221397657),(1306,500916249596007452038377671161135122415682),(1307,134702725243050),(1308,19260964944),(1309,396360749754302478),(1310,48380592209937),(1311,1288061931101593622),(1313,68916704768357243251392650),(1314,16107307089),(1315,48383880937542),(1316,1292563883072307222),(1317,62129387044912),(1318,396360749754302486),(1319,202317723697256),(1320,3247018808627060531226),(1321,508963938403483665),(1322,1094477526070411403),(1323,23623311433),(1324,869295894494912657),(1325,2066283061724846432270),(1326,139104530301109),(1328,4464621031976145272902),(1330,508966138500694086),(1332,9335142492817742848157),(1333,202317723697200),(1334,508966137426739217),(1335,1288077325875011610),(1336,2515308503280075497729613917339700),(1337,13208413754460270772294),(1339,50582904193038),(1340,50582501187601),(1341,8892357570357997478059),(1342,134706483789994),(1343,12953452601),(1344,12952477745),(1347,102816082509963),(1348,792729753094414482),(1349,2434166482744992868098160277864488),(1350,1139543212044271820),(1353,534854175943384603354314457224),(1354,120960976576587),(1356,1116998272919207993),(1357,129757540491469),(1358,16980475997),(1359,100957333674372041076719688),(1360,544986136809275417),(1361,23623245916),(1364,8892393618398818992328),(1365,132504104468625),(1366,132506990485703),(1367,132506990485680),(1370,1441220608355999797),(1371,183624683593798),(1372,1012735900393173226457181380626),(1374,117269494144196338226946082),(1375,122105197422654854925770786),(1377,23623245912),(1378,16980517084),(1379,819754099772031030),(1380,120409073991837),(1382,792729753027223687),(1383,23623073869),(1384,12550791322),(1385,1139540462795382987),(1386,120409074057373),(1387,69520318997255801788555286),(1388,120960977428619),(1389,193522435817501),(1390,120960977551507),(1391,136355885252787),(1392,133603213615274),(1393,124259445063818),(1394,48383880937486),(1395,106114214731921),(1396,106115020095641),(1397,106114483224721),(1400,12550750355),(1401,869296444452053046),(1403,136355885244596),(1405,1103514961828012178),(1407,28790628440),(1408,1950085030084952078),(1409,98416425255046),(1410,788210208669253766),(1413,8855274904080005603375),(1414,11031603344631304355874),(1415,132504104665261),(1417,50582501072910),(1419,139102919499930),(1420,15168282794),(1421,9664061455),(1422,1504258906229702670),(1423,62128313155598),(1424,12617969311018801094687),(1426,1080966175620202523),(1427,132506319282349),(1428,3209985700644520189966),(1429,183626025746446),(1430,105557411618831),(1431,96218408665227),(1432,8929021365024385925136),(1433,1089970077414260850),(1435,8412584591307564245134),(1436,73147133340642768407642226),(1437,68915892971992665942253714),(1438,1089973376486047912),(1439,8412526042313250930856),(1440,98967590600734),(1442,23624130640),(1443,139104865894573),(1444,1139547061408858292),(1445,1135039062660751530),(1446,100059182391311),(1447,105565397917760),(1448,120410080764051),(1449,1035945574924869696),(1451,22482190416),(1452,139103389049005),(1453,139103388950701),(1454,102816753819818),(1456,50582501318673),(1457,139104396050608),(1458,9187505475537685807239),(1460,8929066406522781909138),(1461,139104933011692),(1462,869297544567840928),(1463,1017933375103950986),(1464,124258371461295),(1466,1121502421430042769),(1467,157233317142550),(1468,16980541681),(1471,136902150955161),(1472,1288077325338140697),(1473,16241868830),(1475,3247018815225808371782),(1477,139104932954293),(1478,1026919682631098536),(1480,990912328639144093),(1481,1117024664621359272),(1482,31133049948863736691679246),(1483,16912957470),(1484,131956025802833),(1485,9150404799260976144438),(1486,1117024664621293736),(1487,136353804386393),(1489,83571004612638),(1490,869290946692645017),(1492,1089954680358510679),(1494,15503081502),(1496,134702725243055),(1497,131953609809974),(1499,1504258906229432337),(1500,106115020071065),(1501,15235178663),(1502,102265051635847),(1503,120406858768467),(1504,138548129792081),(1506,13208337187767973240879),(1507,96768768458791),(1508,1085463728604979342),(1509,1135033558256771143),(1510,9298276032309361516649),(1511,9150675058121249792105),(1513,9150548929847785488473),(1515,12550799535),(1516,139104395665589),(1518,995407130629849244),(1519,8080516165936191045776),(1520,1117024663345430617),(1521,124806650757288),(1522,8412557571359201657000),(1523,1089950282312196177),(1526,123615100178952994481725446),(1527,990912328102273181),(1529,75263602025642968384438417),(1531,133603213631658),(1533,183623408033806),(1535,1504258906229186574),(1539,13208413754460270772262),(1542,8080516174183870578843),(1543,15503171614),(1544,68916815340722098231640220),(1545,136902151151776),(1549,2951812344557387202574),(1550,9150620988537844391975),(1551,1094476967924981783),(1552,508957338582114326),(1553,1504242962169978911),(1554,12322888959833321889823),(1555,11437373169657520111647),(1561,1441214007528095791),(1562,9150404794861318774800),(1563,968367938397724810),(1564,216198623187427350),(1567,1657386792527601711),(1569,1139543210836107409),(1570,1288055334031802385),(1572,15168258091),(1573,14942425704639981224002),(1574,1441218405574606873),(1575,202317723664432),(1576,20605407258874308076646580062158987298),(1577,91284893901607603404111910),(1578,2066283055127776673814),(1581,508966137695313967),(1584,21542871128),(1586,16106790942),(1587,1950089428668399654),(1592,8486322008206566809616),(1595,19261169756),(1597,614076596982460083579682824349),(1603,9187577559522083152025),(1604,1445794576190799920),(1606,15052993575241854238749),(1607,139104395796656),(1610,139104933011676),(1611,914292848843767825),(1614,136351925076083),(1615,14631256094),(1617,8043744286519219970071),(1618,1089973926376145069),(1620,119857237680263),(1622,121509793718447),(1624,1103507265045233832),(1625,1825580289944846965891783660331014),(1627,138554572750960),(1628,16980517040),(1631,13872496536164938293303),(1632,133603213615258),(1633,138554573013104),(1636,11437823592292419944470),(1637,124259512311947),(1638,105565599457344),(1639,105565599539264),(1640,1026919682966642856),(1641,8855473083357954695207),(1642,1288061931101593614),(1643,409871548636438542),(1644,1080963428250927248),(1645,1085473625417654417),(1646,102258474082319),(1647,869295894763405457),(1648,16913416251),(1649,16913416378),(1650,138553901924454),(1652,986399930166952070),(1655,119859251167286),(1656,138550948593688),(1657,8929043853335708835897),(1658,3800425643783286415385),(1661,1080990361923018823),(1662,133050571571281),(1663,50583642038289),(1664,1116994972370542650),(1665,1860065814162825258),(1667,1135043455740772441),(1668,508955141370929183),(1670,869295894964707473),(1671,12281905238),(1673,138555110080632),(1674,138552827338838),(1676,126449676247070),(1677,124258371461259),(1678,1121528814205796521),(1679,102264246001680),(1681,1504264404861640718),(1684,102264782872600),(1685,1135006073687965811),(1687,119859250855952),(1689,188030850195478),(1690,106114751733806),(1691,6789226075724599992455),(1693,1135024762164027481),(1694,138554572169328),(1695,138555109081203),(1696,8855473062466562695215),(1697,842273745968119942),(1698,126458468450406),(1699,126456320385126),(1701,8929057396574412693618),(1703,131953878524016),(1704,1292580927314640918),(1707,3800277003555106447382),(1709,157232243326993),(1712,226506979254320),(1713,475422173577717847109814812808),(1714,133048557756431),(1715,1504246260704862239),(1716,23623065677),(1720,1585400119405985880),(1722,1771099123350428106769),(1723,139102986526891),(1724,10588822942266880737311),(1727,842269348727021703),(1728,9150620994039631102016),(1729,26297162157915291007500302),(1730,1139543208419590174),(1733,1089973926577488042),(1734,102815478431790),(1735,1139543211641577683),(1738,139104395952301),(1740,2398324453952576544793),(1741,896319141929336967),(1742,121510666264731),(1743,132504104689839),(1744,193522435842136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570229 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52e033814b0f8d 0x333c19ec8fb07b5 0x20fc04bc2a3012e 0x52c25e806b042e) (w 0x1f403f45458546 0x360452a80928b1b 0xa8c5a9858d1002 0x1f1c284845f0f46)) (q (w 0x52c2a284170862 0xf4458e414b8546 0x1cc432c83c70d8a 0x18bc35f813b19aa) (w 0x4ec6c180f901fa 0x1e8c25087c5105a 0x1fc40045458f0e 0x151440b8a090b1b))) (q (q (w 0x1ac25e841716a6 0x1e8c03e805100d2 0x1a60a5850908be 0x25c41f810112a9) (w 0x12e425e84bf077e 0x1f403487c70862 0x20f2034c2a3106a 0x2b7404984bf093a)) (q (w 0x1cc432983bf0dbe 0x1f45a9881719aa 0x1e1c284845f0f46 0x19c3e381530f8e) (w 0xa8c0a58069026a 0x1a42e7883680d3 0x147c29f40698aca 0x2a6c546406b8a3a)))) (q (q (q (w 0x27bc2f240978aba 0xfb42ae8679117a 0x27f42c385e48203 0x2724527414b917a) (w 0x52c33c870d13e6 0x20fc03581011072 0x172c41e84f70bf2 0x20dc0e185d11076)) (q (w 0x1ae2ec88010baa 0x15642a8820513e5 0x20dc0e184f70ae2 0x4062ec88010baa) (w 0x273c1028b2d048d 0x19e438681011072 0x172c41e84f70296 0x20042ea88370386))) (q (q (w 0x20fc03583fb0bb2 0x4062e8883b0bf2 0x95c1df8b2d1835 0x15745b182050a9e) (w 0x147428f8839139e 0x13dc2fc883f0202 0x175441b85cb107a 0x1ac1fd85d11076)) (q (w 0x1c2c4b58b2a80d7 0x156441c851f149e 0x20f427b8551139e 0x20fc2ea88370b96) (w 0x30dc56984728203 0x1b1c1fc837f0042 0x8142a582470cfa 0x70c1df83cb0202))))) (q (q (q (q (w 0x20fc03584750046 0x172c3d1883b0bf2 0x20042ea8837165a 0x293a010c5d10bb2) (w 0x20e4464851f0e16 0x8142ac855d048e 0x20fc01085570a9e 0x20f427b8b2d0bf2)) (q (w 0x70c2e8883b0b96 0x176440085d5106e 0x1ae24983f48043 0x4062a788f10aad) (w 0x52e131808100a9 0x118a151c9390c75 0x2043d843ed88f6 0x281444244938eaa))) (q (q (w 0x29343d9453f90aa 0xb9618282e48a8b 0x42a182c94108c5 0x6c44ff446387b6) (w 0xeec10085468acb 0x161e63088f28403 0x2cdc31e8ae11381 0x16b610c89d104fa)) (q (w 0x10922d7c5cb0031 0xb74062871b0d96 0x1ba434980f50fb6 0x3292062c6df1282) (w 0xc460ed86130622 0x1f42d68d650ff1 0x16b667185d510ee 0x28a2ddc2f90d45)))) (q (q (q (w 0x2d8448e83bf026a 0x184c5198cdb0eae 0x204401185bb0ef2 0x20440e187b303b6) (w 0x303419d45ed83b6 0x17b4085821904fa 0x157c593845f1346 0x17b60118ce309ee)) (q (w 0xefc3748449010d 0x1d5c67e8b1309d6 0x1e40a881788893 0x12fc2688ad90f26) (w 0x224455580230892 0x296a0bcc5ad19c6 0xce43d982f90536 0x1e4c0c58151044e))) (q (q (w 0x8c2d685ed09a2 0x117c4da81db1022 0x28aa224cce31122 0x186c5628b49059a) (w 0x7da2d6c55d0046 0x14c5b18985014e 0x16b410f827d0822 0x15744e7854f0796)) (q (w 0x17542e58449168e 0x112601184f70abe 0x9f41b383471309 0x153c1e585ad043e) (w 0x8c5a3855d139e 0x1fe40e18178843f 0x87c6718b271b3e 0x17542e581db1022)))))) (q (q (q (q (q (w 0x13dc2af845f1346 0xf20bcc4490046 0x197448981830dfe 0x15642b887150e26) (w 0x28d210fc40b0a9e 0x25ac24384830e16 0xefc5958b1f14f2 0x21d4424840b043e)) (q (w 0x184c1b1421f8046 0x11264828779068f 0x13ac24384830455 0x26342ef85710aee) (w 0x112432986df0cb2 0x2f3c20089b71092 0x181c22f89b50baa 0x172c5a381791112))) (q (q (w 0x1de417c88ce8457 0x1d5c200822b031e 0x5e44448bcf043e 0x17544d189b70b96) (w 0x181c27b845f136a 0x8645a58bd68457 0x19641df81588893 0x1ecc5f387230086)) (q (w 0x2cc410c833b026a 0xd545eb825704f6 0x27b401140439112 0x29e20accc21097e) (w 0x12e425e84bf077e 0x62c3c98cd710ce 0x20440ac80f10ef2 0x1fe45f3808103b6)))) (q (q (q (w 0x1d5c06d80d70f66 0x204453f8a2682b3 0x10743ab808103b6 0x15c60bc8858883b) (w 0x204420e85ad81fe 0xaac14d87b303b6 0x177e24e89a2883b 0x1fe40ac841d1111)) (q (w 0x10760e1811c82b3 0x223c32b891b05c2 0x296c2f6c2f916ee 0x17c60ed881101e2) (w 0xee402781fb06cd 0x184a027c129025a 0x1de402781298b3a 0x1d5c04081590be2))) (q (q (w 0x243d9829b0ff2 0x13e06680d301ae 0x63c0948cdf0d59 0x4b604889048253) (w 0x3c42f6809114b5 0x33402781290ef2 0x1fe406b80d30556 0x1ecc14d81db1022)) (q (w 0xd8412b80e4809f 0x1ecc40887f901e2 0x76c02782b50592 0x4a623d8ada81a7) (w 0x2284481809b0cf9 0x39204dc08104ce 0xd8442c825701fe 0x81404d888902f2))))) (q (q (q (q (w 0x62c3ab87930676 0x1ecc0ed8811031e 0x1fe4069877906c6 0x76c02782b50592) (w 0x70c08e888e81a7 0x246c16e82e105f2 0x204407886f50cae 0x33f427540e583b6)) (q (w 0x224432984d10dbe 0x63c3ab80d5188a 0x1fe41b180e50ef2 0xad416487b30536) (w 0x1e4c09a81db009e 0x34e069802302a2 0x3c437a82f91491 0xb24069836081ab))) (q (q (w 0x13e0ed804f056a 0xd8c04d818f0ead 0x13c1888337040a 0x23ac2ef40d38ff2) (w 0xd845628257097e 0xcdc44b890f040a 0x13c0ed88110ff2 0x194c36f86590cf6)) (q (w 0x21dc2df833681cb 0x4a42b84159809e 0x34c44480e51122 0x1e4c32986df111e) (w 0x2bac1a340d382b2 0x31143ab80e5831e 0xcd20acc0d30ff2 0x27f460341fb8b7e)))) (q (q (q (w 0x5e433c8889033a 0x21644d181c3048e 0x223c0ed8811047a 0x81437987570102) (w 0x1e4c069833f01f6 0x3943ab808103f6 0x1fe443b88490fb2 0x56409a81db1022)) (q (w 0x260a069c7b3009e 0x76c40881c30b5a 0x95c3d98081023a 0x1fe4072875706c2) (w 0xcda0acc0d30636 0x564444809b040a 0x3943c987570f66 0x13c3fc80d316fe))) (q (q (w 0x98415c853481a7 0x1c6417082df04ba 0x246c43a87d91306 0x1202072c1850cae) (w 0x4642238409080e 0x122c4d684e909da 0x223c17c8a5b05f2 0x3940e188830b92)) (q (w 0x194c45e86470dbe 0x212407881850cae 0xc8c0ed881110ea 0x222406987b30ef2) (w 0x304c0b740e58ff2 0x7ee1338d7482b3 0x3963fc8d6501c9 0x1eca11ecba90ae1))))))) (q (q (q (q (q (q (w 0x1ba442c865d1702 0x2242188c4e902f2 0x12fc2688335958a 0x3943bc823d0622) (w 0x2b543c987f901a6 0x2cca027c023009e 0x10fc06240d3856e 0x17544a088590fb6)) (q (w 0x2b0c46888830dbe 0xbe424584010dce 0xfec6218cfc818b 0x122c1f784ed1112) (w 0x338c04986df111e 0x204407889050ca6 0x35c2072c09103b6 0x184c0bc8cdb0e4e))) (q (q (w 0x5e66718093168e 0x120c51a85d51105 0x10045618aa30e4e 0x1b7c52b81791112) (w 0x335432c8653131a 0x24c031888f0f26 0x209c43a88490bfa 0x1ecc04880e50ef2)) (q (w 0xd9a027c7f9009e 0x161c3fc40e58c26 0x122c027883b0602 0x12fc497833482f3) (w 0x18345bc8890847b 0x1fd455083118b56 0x122c0bc8889047a 0x13c41d87790602)))) (q (q (q (w 0x8f626e8bee82f3 0x1fe420e86a30f65 0x223c027883b05e2 0x5e444785cd1022) (w 0x13441ba41798ef2 0x1f6420080f3097e 0x20ec13288751092 0x2caa180c7f9009e)) (q (w 0x3cc36484bf0d7a 0x18c0a88091013a 0x1f6401183010f26 0x20ec13288751092) (w 0x2cca180c7f9009e 0xdf401980750096 0xfc0be80b3016a 0x1c62025c18910ee))) (q (q (w 0x10bc0e1885901fe 0x54c06e84bd1022 0x220c01187f90012 0x1d64e08557040a) (w 0x4c40958d4b0095 0x1bf422781890922 0x21dc25e80a30976 0x13a2025c179007e)) (q (w 0x1b7c30a83570bc2 0x13441a887390d3e 0x60c3c986550ca6 0x1bac025813502a2) (w 0x155c2a7855900ea 0x244027883b1a36 0x8c4e0855f0ff2 0x338c44883011112))))) (q (q (q (q (w 0xe144ce88588097 0x4d425a873106fe 0x1fe4048817910ee 0x8c4e0855f1106) (w 0x1d61df83011112 0x147412384890cf1 0x70c19d83bd040a 0x11cc4db8a4305e6)) (q (w 0x117c027883b0ff2 0x28e0bc88770922 0x28c1c684191551 0x28e375888310ee) (w 0x1184612894f083d 0x2ce048838508f6 0x120c1fe85250a15 0x1aac18c84eb033a))) (q (q (w 0x2af452b86311896 0x2ad412c825f157e 0x25ac354809d0dbe 0x21243ec83f90d92) (w 0x244027883b10ea 0x12405140b58ff2 0x5e443b8a43085e 0xfe437b80b48147)) (q (w 0x1244051847306fe 0xf2c03a80b310b2 0x338c670804b077e 0x2440bc88771122) (w 0x27042af88830ff2 0x12e18088890046 0x242426383bb08ad 0x21dc02585290aba)))) (q (q (q (w 0x27042af85dd02f2 0x12e18088890046 0x273c12b820504b5 0x11ec233407580a6) (w 0x332c37540a3870a 0x28c42c8109020a 0x195c49d807519c6 0x270402580eb16ee)) (q (w 0x222401181791106 0x12e3fc80910602 0xaec12c81e90bcd 0x289c1ab835b0622) (w 0xc0444487d905e6 0x22f402585090122 0x1b7c52b869f0cae 0x20ec3fc8b770ca6))) (q (q (w 0x175c4084075809e 0x1d602580750167 0x175c40880ff1345 0x12e025850900ea) (w 0x1d629684d51b1d 0x4d44b580370df9 0x11ec2768a3b0dbe 0x8c213842b10b2)) (q (w 0x24443b82a107f6 0x1fe418088890096 0xefc25f8a76806f 0x1c1a05ac4bd0972) (w 0x60c3c9865309a2 0xdc05a813502a2 0x24403a889119c6 0x12c1fd82a1081e)))))) (q (q (q (q (q (w 0xc0444487f910ee 0x2d1425b40378046 0x1cbc32983bf0dbe 0x12e05a81350306) (w 0x212426884cb0cc9 0x1d601184a110ea 0x5d414282911665 0xd6205ac87700a6)) (q (w 0x13a41a88a290452 0x194434f86df00ea 0x60c3c986550ca6 0x21243ec813502a2) (w 0x8c027883b10ea 0xfec05a88910646 0x222401b888f0126 0x2afa0bec1790602))) (q (q (w 0x25a43598c8701a6 0x13941a8843908b2 0x21d442487d90f26 0x2244027883b0ff2) (w 0x34e43b81790e2e 0x135c28a8049069d 0x70c59380d30312 0x1c5c2e488831382)) (q (w 0x2d40be84b91442 0x12c1fd83fd07fe 0x8c3fc88770122 0x5e404985cd1022) (w 0xc044448037111e 0x1fc1c2811c816b 0x223c2e68811136a 0x24405a8417006e)))) (q (q (q (w 0x9465940378ff2 0x25a4486839b1372 0x1ba427584d10c22 0x9604082630296) (w 0x156c26982250135 0xe94220860f07ba 0x102c506803d078a 0x9204dc08104c6)) (q (w 0x12fc562889119c2 0x1c5404d888909d6 0x12843ec814b0dd2 0x13c41d80370eae) (w 0x33f442488750ff2 0x25f2012c023006e 0x178c545403780c6 0x1eca027c1ed0746))) (q (q (w 0x8b42ba4025804a 0x314447409b8e16 0x2b4441340b58126 0x10045268329026a) (w 0x223c07f802508f6 0x1ecc44480b30b92 0x319a062c5091346 0x204438a81bd05de)) (q (w 0x1d5c5f2857311ea 0x18a427081e10a46 0xa6c2ac8349069a 0x95c09a84510f26) (w 0x2b2419b83ab0c0a 0xc8c10c8bd715a2 0x21dc43a87d9006e 0x12840128b5b0c0e))))) (q (q (q (q (w 0xf8c5b640d38046 0x76c10c8b71117e 0x8ac0418b30823b 0x1de4309836102f3) (w 0xc9444785db01aa 0x47441380930652 0x34c41d81db1022 0x2d6c44187b31112)) (q (w 0x31601280c51382 0x8a069cad10049 0x34e00380d308a2 0x35fa0bec27f1111) (w 0x3441ed4035806a 0x34c01a86eb1606 0xbe416f40d3804a 0x7b6312861e8313))) (q (q (w 0x2b12114c7230f65 0x8ae43b8c8f12aa 0x248a116c87713a5 0x12fc26e879319fa) (w 0x9f413f883b158a 0x94011822d04ae 0x37a148c5fd1122 0x8c432181630176)) (q (w 0x2b0c2ad8c8d0916 0x1a9c328891314ae 0x1cec19884cb0d42 0x1e4c4be892306b2) (w 0x212447c869500c6 0x20ec148888910ea 0x24c44785fd056e 0xa4444484010646)))) (q (q (q (w 0x1eca05dc2571666 0x1d5c2a983bf0fbe 0x2ec11982710472 0x2ee1488889004a) (w 0x102c64480c506b1 0x1d5c41d82571112 0x17f4448802504ee 0x57a05dc0bb0522)) (q (w 0x220c0c0833105b2 0x22f42ea87b3018a 0x1c3442c865d0c72 0x29b42ba847b0e2a) (w 0x102c0ed881104ae 0xd5459882911112 0x16f4447861f0ab2 0x9d41378b330c3a))) (q (q (w 0x17f444880250176 0x1ba432e8228818b 0x222406284bf007a 0x2ec1aa8b310522) (w 0x251c0c2403d804a 0xf6c03e824d0536 0x2ee07f89d10432 0x1b7c1ac809b09d5)) (q (w 0x3fc059409b8d3e 0x9c413b8b328167 0x2cc2a240c5804a 0x37e0c58ba48167) (w 0x3720afc5d701b9 0x920b1c1d303aa 0x4fc3d940438086 0x100441380930e4e)))))))) (q (q (q (q (q (q (q (w 0x9411f88890086 0x4fe42c81db1022 0x2f5c011822b19c5 0x20c10f4229804a) (w 0x3940c787570f66 0x2d427b851f0ef2 0x17f45a3888f1346 0x209c671809308be)) (q (w 0x8a44448043027e 0x8c25081db1022 0x2a7c00083c68087 0x1b4435786b90716) (w 0x120c2678a350f96 0x244c27684eb14ae 0x1a94353896b131a 0x26da000c4010d3e))) (q (q (w 0x422f870905e6 0x24c2fe8793111e 0x21d4424882700c6 0x10c41d80230942) (w 0x2d60128bd708be 0x2d605a82291111 0x20442eb826d1105 0x21d4424824b05e6)) (q (w 0x1c240ea8cf281cb 0x1f4354888304a6 0x291c51686e9070a 0x12fc1df84011586) (w 0x39420b84b9097a 0x58c69b815e81cb 0x313417987791022 0x2a2209fc0250e12)))) (q (q (q (w 0xa6c06b8331040a 0x1ba43548639027e 0x4d411688891586 0x209c6718037004a) (w 0x24c44780630f26 0x940728022827f 0xdc413813f0bfa 0x24c44780630f26)) (q (w 0x4fe630835681cb 0x39601b80e505ce 0x222407282fd027d 0x24c447872713a6) (w 0x20ec43b803719c6 0xde05a88590086 0xac440880bb0f65 0x303412680310dd6))) (q (q (w 0xdc4e882190a5e 0x9401180b510b2 0x33f4200817c806f 0x27c04d4043804a) (w 0x1d5c444883b0806 0x21dc06281231672 0xcdc578803704ae 0x8643d98ad1026a)) (q (w 0xf4c03a409b804a 0x33f41fa891d0702 0x23a447a807d0eae 0x246c36282e1037a) (w 0x3fc53786570cb2 0xc8c04d82a91022 0xcdc14d8451026a 0x5443c982190f66))))) (q (q (q (q (w 0x26e011802515a2 0x28f4267839900e9 0x4d4191891d12e2 0x2b440a887930f66) (w 0xdc0218023004a 0x223c24b812e80eb 0xb46cc84330ef2 0x1d5c59888f5037a)) (q (w 0x20440698257004a 0x3141548b5d0596 0x26c42c80750eae 0xcdc228829b0f66) (w 0x8c012821915a2 0x5e441d4075806e 0x1d46718037004a 0x2cc0608882804b))) (q (q (w 0x21243ec813b149a 0x10c0318793104e 0x24c447847b006e 0x43a2409b80ea) (w 0x13b4275847b097e 0x21d442486a71226 0x17f467180230942 0x223c0318793104e)) (q (w 0xdc02180750126 0xc9c1ac80248087 0x4ec04d803d10b2 0xdc12b80430f66) (w 0x1d40318793104e 0xde0eb88f4804b 0x60201ec6cd0611 0x173c01240438a66)))) (q (q (q (w 0x130426187ca80eb 0x27e2e380248137 0x31a059c5d10049 0x53a05ac70b0dbe) (w 0x1d1a05dcc450102 0x20c3ac40c58106 0x9bc46c85f4818f 0x2cba069cbd704ea)) (q (w 0xcdc56880671776 0x11d451d40e58432 0x1d0c53687b0827f 0x29140978475027e) (w 0x23a403e80290322 0x3940d1803503ae 0x2bc4165811d1382 0x86409a816b066e))) (q (q (w 0x186c30e855915a2 0xd7413d825701a6 0x9f413a85f516da 0x39613a85f51762) (w 0x3941b082191b15 0x7ba072c0d303b6 0x76c06980e5041e 0x21940fd875081a7)) (q (w 0x8540f7411d8f52 0x264c1b0413f83b6 0x241c11985b5029f 0x5944d4415f83b6) (w 0x6d40ed836306ca 0x325434b814e82cb 0x53e0d781db0c3e 0x15ac40987370f69)))))) (q (q (q (q (q (w 0x186c14d85ab02f3 0x8e409a84bf066e 0x24a40b782e70636 0x641b18365089a) (w 0x76c09f81b512c2 0x197450b818282fb 0x3654470872b0e6e 0x11ec25f88d10bd2)) (q (w 0xa6c29c417982f2 0x63c069801902f2 0x76c18d82e702fa 0x187c25f856a82f3) (w 0x5e409a833b046a 0x5e60ed82e70032 0x5e60bc85ab0f71 0x246c61385cf1839))) (q (q (w 0x3fc04081850cae 0x5e440987b50eb2 0x4fc00c82e70636 0x63c06981db0216) (w 0x167c2aa417982fa 0x8e430f861b17ba 0x5e433483610466 0x5e609f817d0316)) (q (w 0xa040a7816b0321 0x5940698361161e 0x4fc0bc815f0676 0xc842da87b8829f) (w 0x6bc09f8179029e 0x8a09fc1db036a 0x2534143819109ba 0x22fc0b7813f0bea)))) (q (q (q (w 0x16f44b085c703b6 0x152c5a88022829f 0x76c2e388bf056a 0x19ca0afc14f0c36) (w 0x1bf43fb83910076 0x8142a5821d0666 0xf8c2ab41118222 0x2a42e481d90222)) (q (w 0xd8c34b818d014a 0x6c416482ab06c2 0x42c4ee85c702be 0x53c30d80d303b6) (w 0x32c07341118be6 0xc4c16a40cb88b6 0x17d436d894c81cf 0x5640b580cb01ce))) (q (q (w 0x53c0888339066e 0x29b2065c13f12c2 0x35d43af87b108fa 0x1cfc330874281cf) (w 0x187c2ac811d01ce 0x42c47788bf040a 0x81c5ef85f303b6 0x5bc06980190672)) (q (w 0x171c0ed88bf12c2 0x17d44a6828704ae 0x39e09f80cb11de 0x158c03c817b0321) (w 0x2bec199800d019a 0x5bc4a6828701ce 0x187c47785f5117e 0x76c2e380cb0c3a))))) (q (q (q (q (w 0xd8203cc13f12c2 0x76c45f8d8b19b2 0x96c4d08a268197 0x31c42b0875281cf) (w 0x124c040873f0eb2 0x70c17c87748103 0x2044c180e7183a 0x1ed42b387ae81cf)) (q (w 0x4463af879f0f62 0x70c48d82e7184d 0x95c6a0865706c2 0x44404080e7030a) (w 0x246c664408183b6 0x61438c8657040a 0x3642ed40e78386 0x1e40ed82d10592))) (q (q (w 0x16e415680d8823b 0x30e46108cd2829f 0x4440678a19097e 0xd8412b82070216) (w 0x1e40ed8019023a 0x24451340cf81a6 0x204143836105ce 0x203a040c1db0222)) (q (w 0x2e7c14d808107de 0x81c09f80cf0bea 0x1e4069810b0222 0x33ea040c1db0032) (w 0xce409a893f07de 0x2e7c10381110102 0x6403c80d30216 0x3d4407408183b6)))) (q (q (q (w 0x76c10340cf8eee 0x221417c82988223 0xb7c17c8d84823b 0x1b5c32e8693025a) (w 0x4740e1838508ce 0x2e7c040810b027e 0x34c0ed801900f2 0x24407340818222)) (q (w 0x42c04087750ebe 0x1e7a040c11101a6 0x645cf810b19ea 0x20343b3807901a6) (w 0x13b2040c1db0102 0x1b1436f8bfb07e2 0x356c4ba86590ca6 0x645cd82070f3e))) (q (q (w 0x1f94042876700f2 0x76c3a380d303b6 0x2f6409285f4810b 0xa34276836107f6) (w 0xfbc329880f0dbe 0x214103879f16ee 0x76c00c8b9b0fca 0x20403c813f01a6)) (q (w 0x1d7c16987b4810b 0xa6c19c813514de 0x1b5c32e869305ba 0x152428d837f08ce) (w 0x173c0128d8b03be 0xd8417381f303fe 0x18da088c1db050e 0x29444a0875f0dbe))))))) (q (q (q (q (q (q (w 0x244c31b411d88ce 0xb7c62a86910ebe 0x289c2c98a1e824b 0x804058807d0606) (w 0x6f428d851d173a 0x12fc08e837f024a 0x15242ac856300f6 0xdcc09a806d0c3a)) (q (w 0xd744d282d116ba 0x1b62fa818d05ce 0xf8a071c0e30aad 0x144c071811d8a96) (w 0x94036836104ae 0x44408585f5029e 0x2040428b9f040e 0x64069813f00f2))) (q (q (w 0x144c2a740e383b6 0x1fdc16683390966 0x151c071861f0c36 0x81c08885f5031a) (w 0x76c00c8085173e 0x38e040813f00f2 0x53c19c82ab0df9 0x146a092c13f0bea)) (q (w 0xb840de803b034a 0xdfc50f891b0b26 0x54c0c0893f0cae 0x8c092813502aa) (w 0x2e7c04281db0032 0x1e42fa814f004a 0x138a092c081027e 0xf9c1f082cd1456)))) (q (q (q (w 0x47608e861f0c36 0x29429880e30249 0x9403683610152 0x4442fa814f023a) (w 0x2040428b9f040e 0x4fc0ed801900f2 0x132436f406d831a 0xbe463288d109da)) (q (w 0x94036875f0f6a 0x81c08885f5029e 0x1e40408085173e 0x1b609f81db0032) (w 0x1b41468bd906c1 0x2e7c10381110bea 0x76c03c813f0032 0x8a036c0850102))) (q (q (w 0x1b6036819114d2 0x16ac26485370c39 0x2042e7806c8153 0x194c36f84e880db) (w 0x2a43fa408194de 0x6410380810f6a 0x53c01282e7010a 0x187425f89a5026a)) (q (w 0x76c4d48b9f05a2 0x1b6036836300f2 0x1e62ae811d0a9d 0x17d40ec82930a2e) (w 0x76c30380ef03e2 0x243c1b1818f06c2 0x20603680d3027e 0x3bc14480790be9))))) (q (q (q (q (w 0x243c1b183610c0e 0x1ec203cc06d027e 0x8142a589030202 0x155c674869a810b) (w 0x291458d808515e2 0xa4c12b81350216 0x12dc30b85f6810b 0xfac21b87170a96)) (q (w 0x25842e385050936 0x63c14981fd19b2 0x243c1b080d306c6 0x2782054c13f00da) (w 0x176c1478955087a 0x38e004896103b6 0x36457b8617096d 0x3364199854b01c6))) (q (q (w 0x32a4054829303fa 0x63c04080850012 0x1e430380ef06c2 0x34c09f890f06c6) (w 0x2f7430e408180da 0xcdc45f85570b36 0x181c07781db0102 0xd84069807919b2)) (q (w 0x4fc4878363031e 0x1fdc1be407980da 0x11642a784b307c2 0x258403c861f0c36) (w 0x1b409f860701de 0xfec37484ea80f3 0x8144848b1b1602 0x2d2425f8a3719b2)))) (q (q (q (w 0x95c085861f0c36 0x243c1b1818f06c2 0x20603680d3027e 0x2042ae85490195) (w 0xb6c4ee89c10a26 0x243c1b1818f00f2 0x1e603680d3027e 0x20645088c90169)) (q (w 0x1d1c07f8b1b04b5 0x1ec468180b4810b 0x2a619d82050e86 0x42c0ed80810109) (w 0x96a040c33b040a 0x204407849301fe 0xcec102810b03b6 0x20612b810b0152))) (q (q (w 0x20453d82cd16f1 0x63c03c833b0672 0x1b4487836106c6 0x644b080d3027e) (w 0x79c122406d83b6 0x195c48d81bf184e 0x221203cc6590cf6 0x206409830b172a)) (q (w 0x25ca042c5071961 0x6d40d78b0f18f6 0x27a054c5f303b6 0x175403640b58b2a) (w 0x34e1c283f28197 0x9206cc27d1971 0x29f430c40e38b2e 0x496202839c8223)))))) (q (q (q (q (q (w 0x356a096c5fb1125 0x1c543bd865d01e2 0x222c5c989d5025e 0x2de4689413f8a3a) (w 0x13dc0368d12829f 0x53c2b2813f0a36 0x1d6401a8bd704ae 0xb2c0d888131b16)) (q (w 0x2bec10c85cf117e 0x4fe3da85cf0bae 0x48c5d882ad029d 0x2db20a7cbd710f6) (w 0x11242b28151023a 0x270445f8b7116de 0x82c270411d8432 0xab459d883d0fbe))) (q (q (w 0x21ec0a7888b023a 0x2b445eb80d7026a 0x2dc208ec7590f6a 0x73c4e0888b192e) (w 0x1d6409f811d17ee 0x25401980290f6a 0x35c5eb80130492 0x2b44033813510f6)) (q (w 0xa610c83370432 0x5fc5f683811919 0x22dc2884033811e 0x66c0cb89a680cf) (w 0x17c316411d8332 0x53e07f85ae827f 0x1eda0acc5cb00d9 0x180466e81590bf2)))) (q (q (q (w 0x26ba0afc0250122 0x23443d78b830196 0x3194373848b05f2 0x2443d887b50ebe) (w 0x5960ed8b4d004a 0x5920b5cba30f69 0x2c6c146815f031e 0x596216802482bf)) (q (w 0x920bcc5d30049 0x13d4012417b855a 0x6462c285c282fb 0x920cdc5850b89) (w 0x167c01241a591f6 0x7562d18024837f 0xad20efc5a50049 0x16dc01241e78b0a))) (q (q (w 0x7ce218802483df 0x920fdc5850bb5 0xacc01241fd8b32 0x8062c289c083ff) (w 0x92105c6e50049 0x16145b4421f8852 0x8ae2c287648453 0x2d22116cb6b0049)) (q (w 0x307c01242318b0a 0x8e62c288be846b 0x92124c58519c5 0x161459e424b8b4e) (w 0xa3e2c2866a8503 0x1c9a148c5851705 0x282401242938b0a 0x1362c2804c8533))))) (q (q (q (q (w 0x89a011c5850045 0x9a401242278b0a 0xab62c286fc84d3 0x920b4c58502d1) (w 0x161439642b1889a 0x18e2c280628567 0x9215accc10049 0x1a401242bb95c2)) (q (w 0xb2e19e802480d3 0x92093c585024d 0x44401242d194ba 0x4462c2815e804b) (w 0xc520afcc350e95 0x21a216accef05e6 0x25240c342d988f6 0x15d41cf857285b7))) (q (q (w 0xc0e2008a468603 0x42a184c5f91029 0x2d3451d430b80b2 0x1e0c059813b12ae) (w 0x1ffc07082b309ba 0x2002188c79f07f6 0x2024059806d01e6 0xc4e25f88030f7a)) (q (w 0x30c12b89a506c1 0x1b419c80bb08e6 0x52c09a80eb1002 0xa843a387231ab6) (w 0x202c40187bd1012 0x30e32e894b0752 0x19744a582670175 0x45405583608177)))) (q (q (q (w 0x10bc19c833b0452 0x1b41fd804b0962 0x2d34055c0f31002 0x203c18980bb0e8e) (w 0x255427586e90186 0x200c3de880909aa 0x1eec25f879f07f6 0x296205dc3111016)) (q (w 0xad41038ac715e6 0x60c09a80b30b3a 0x17e43cf809116ee 0x1ba432e80bb102a) (w 0xc441fd84bf09d6 0x8a603a880c8297 0x1d1c0598019176e 0x2ec40a85f90296))) (q (q (w 0x12fc27586df12d6 0x9c09f414b87f6 0x359c1fa8abf017a 0x25ac55a809d16ee) (w 0x1b7c40086a90cba 0x2024275814b0dd2 0x12fc1fd88030f7a 0x24405d88151026)) (q (w 0xfec27581c90f3e 0x9e3cf8091097e 0x25ac0c184ad07e9 0x1ba436f8b4d0cba) (w 0xfec013880709d6 0x27c013c4bf0f3e 0x17e404f40bb8046 0x104a09fc027102a))))))))) (q (q (q (q (q (q (q (q (w 0x1ba4061880f0156 0x13544aa84eb013e 0x20240138093027e 0x1e7c1fd88030f7a) (w 0x2ec40587bb097e 0x6341584027969a 0x282c201815e8157 0x15f428e847b0ad6)) (q (w 0x1d6420180808177 0x2abc12b89f50176 0x2060be80808177 0x15ac4dd81950191) (w 0xfec3dd83b50102 0x16ac05980190176 0x9cc18f810b0c36 0x2abc12b82850506))) (q (q (w 0x82c0d781b505ae 0x255426e84bf0ad2 0x33444e74081836e 0x323c0db81af036a) (w 0x187c04081b712aa 0x24a040c09f0ad2 0x17240408201164e 0x25a05dc0810456)) (q (w 0x17242b4822d0402 0x2572061cd950176 0xd6c1d386a707f6 0x2d843a540c985e6) (w 0x1d62064c3bf0192 0xefc08580c916c2 0xa7412b828504e6 0x12fc06181b713a6)))) (q (q (q (w 0x15a430d85ab0c3e 0x83c05040a98152 0xf9427140a1835e 0x15a430f861b08b2) (w 0x27aa054c0a90176 0x28740c240bb8c0e 0x1b7c4ab83048187 0xf4c2128aa3013e)) (q (w 0x1afc36683c706e2 0x22641fb8ab900b6 0x6425088030f7a 0x255a02dc4010166) (w 0x25ac36f8ac30126 0x1f9202dc0b300b6 0xa3413f8801071e 0x100c029874704ae))) (q (q (w 0x27c4ab80c107f6 0x203c03a880d01c2 0x1ffc40187bd00b6 0x16e059801901f2) (w 0x6402d83850451 0xbcc1ab405b8166 0x27a09fc5a10193 0x6cc0db89611a56)) (q (w 0x2584695414b8372 0x57e0db81b30372 0xfec281840110e5 0x6e46958074832b) (w 0x7264b081b70366 0x25ac27983bf01a5 0x196c5e984ed0dbe 0x724437815f0166))))) (q (q (q (q (w 0x6dc0d98501032a 0x4fa069c14b0372 0x894106413f8c1a 0x11944a185ea8297) (w 0x656385857682bf 0x10d20d9cd3b1125 0x193459f41b7895e 0x29343d741b981a6)) (q (w 0x157c01141c9915a 0x8a6069837c841f 0x2552115c0d30921 0x34c521422d81a6) (w 0x46069801084cf 0x2a007c0d3001d 0x34c554400b81a6 0xa7606987e6850b))) (q (q (w 0x1bba158c0d30f75 0x34c10f430581a6 0xc4606989e0843f 0x2cfa189c0d316c9) (w 0x34c5f2431b81a6 0xc860698b8c863f 0xa82193c0d314f5 0x34c60842a181a6)) (q (w 0x5be069816e8663 0x16fa0e7c0d3039d 0x34c18b433581a6 0x48e0698122862f) (w 0x2aa08ac0d30229 0x3d40c440ab81a6 0x4641d0811a81a7 0x12fc56240f587ae)))) (q (q (q (w 0x13a43db88e10313 0xcf623d812909da 0x1edc47b85f90575 0x2d0407287a1047e) (w 0x3963d0827504de 0x9d642080ff1a65 0x37e06f8bb90371 0x9fc51f89d11031)) (q (w 0x20c36b874d0cba 0x3fc03f872500fa 0x21020dcc36d06d2 0x6e63c481b90baa) (w 0xd6c1a3c2571971 0x18c03a434f85e6 0x20c3a6827f13a2 0x1754420807f00fa))) (q (q (w 0x6e61b683690372 0x1b4c1a8c6c51845 0xd7642080ff1a66 0xda40dc87eb0baa) (w 0x1d320dcc7a506d6 0x20c1fd851d093e 0x238c1fc83f30a16 0x3fc69986d30d8a)) (q (w 0x21041b7836b06d2 0x2cc3d281b9108a 0x21321b2c60106c7 0xd9440c80ed0bf2) (w 0xd8e0dc83630402 0xda41b2cc230f49 0x1bec363836786d6 0x70c1b4836f0a22)))))) (q (q (q (q (q (w 0x6e442283630fd6 0xdbc1b489be8373 0xdac1b4835086c7 0x211c132835b0d4a) (w 0x212c17987a50372 0xda42e5835c86a3 0xd443d287eb06d6 0x212a1a8c7eb105a)) (q (w 0x2e1c23d85f9013e 0xdb41b583690802 0x21041a8806d109a 0xd8a1aec1b9108e) (w 0xd9c42286c313fa 0x17e405943638196 0xd441ae8363109a 0x180405943518fd6))) (q (q (w 0xd461a8881906bb 0xd921b1c2750f49 0xd441b186d30d8a 0xd463f5836b06d2) (w 0xd961b6836907d9 0x22621b3c6c51131 0x25dc539436d8d8e 0xdac1b480931096)) (q (w 0x6e4423884506de 0x29cc2e5884a86e3 0xda444c86c313fa 0x211c422836f06d6) (w 0xda41b643738372 0xdb60dc884706d6 0xfe4361893b06c5 0xd441b588e900fa)))) (q (q (q (w 0x14440de837306e2 0xda41b7836d0df6 0xd9c3694351908a 0xdac1b487a504ea) (w 0xd442ea81b9108e 0x9d62e6884a8373 0xd460dc81791005 0x173442083651095)) (q (w 0xd8e0dc88030bb2 0x15644238a6104e9 0xdbc1b483ab01da 0x180440c81b91006) (w 0x9d61a885f9109a 0x308c361893b06c5 0xdac1b482750fd6 0xd4442282010f4a))) (q (q (w 0x6e60dc88030bae 0x84c0e38153033d 0x2ae405f41c783a6 0xa4c20084530146) (w 0x228c36386d50e42 0xe1428782b70df6 0x2d6c1c4851f0502 0x92405b85d9193a)) (q (w 0x71c3e087c30126 0x18040de81d30396 0x8c28482010426 0x162450540bf8372) (w 0x72e200851f04da 0xe240498c9d0526 0x100420641d38bb2 0x9d61df807d04ae))))) (q (q (q (q (w 0x2dc4474824d0ab2 0x2fc0e982190756 0xf205fc5090402 0x50c0c1403d8c5e) (w 0xa842c041438112 0x544011817883a7 0x60445283568503 0x2fc0a688248527)) (q (w 0x1aa05fcd470c02 0x2324363870b0802 0x2f3410282470cfa 0x70c69e85cb0676) (w 0x92410084490216 0x1edc04885f9110e 0x92410084490216 0x1ae2fc88150baa))) (q (q (w 0x19ec12382051631 0x70c10081830cb2 0x139c2fc85d5110e 0x804224810b0122) (w 0x1cc2150c2490baa 0xefc25a847306fe 0x4d423a82a106a3 0x804224810b0122)) (q (w 0x8c12487b70baa 0x172c5e642a18bf2 0x195c2c889fd0a1a 0xa84075818705b6) (w 0x1ac09a87b70122 0x34f4224810b0386 0x175444382010492 0x34fa035c5f9102a)))) (q (q (q (w 0x70c150c5bb0b96 0xd4084810b044e 0x9243db85d5110e 0xd442ab43638bf2) (w 0x196433d8247040a 0x4d40e180910306 0x11cc28c8d9a86a3 0x2dc454484b504f2)) (q (w 0xd4408542798432 0x9243db836304f2 0x17e440a888708ea 0xd8e2ea82010046) (w 0x120c6468acf0f95 0x1e5c07d81390c46 0x6e4048887d0fc2 0x22a414d88ba81f7))) (q (q (w 0x1df407d80ef107e 0x60c2dd8719017a 0x244c4ad8395002a 0x81404882470cfa) (w 0x172c114833b1a7e 0x9245938473084e 0x11d41b182010abe 0x175444381c30046)) (q (w 0x12a077c5f9102a 0xcec2a5828507f6 0xe341148427097a 0x157c124809101de) (w 0x8c1b185d50402 0x24da077c5f90f6e 0x172c68340fb85e2 0x2b4408580ef0212))))))) (q (q (q (q (q (q (w 0x17e4124892506c6 0xa843db40ef80d6 0xa162fc8105044e 0x11cc1c984191559) (w 0x221c23a81c3050a 0x12f400485d50bf2 0x8c1248153085e 0xa86568810a850b)) (q (w 0x1ac0778153050a 0x17e440a82490046 0x8740aa833a80d7 0x924011806b01df) (w 0x4241a8406b8bb2 0x16ec142c77d0456 0x42a1a8c3c90386 0xd44115810904f2))) (q (q (w 0xa6c2b680d50efa 0x221c2a88d3f036a 0x13dc2e58239066e 0xf242ec88150baa) (w 0x54c49281350f6e 0x17e401183cb0492 0x162c45e8698836b 0x6d419d42798cae)) (q (w 0x9e406a41b58492 0x17e409a87b70dea 0x6d60da808684f3 0x205403582790509) (w 0x68410c810b0bb2 0x6d410e802313c6 0x13dc2fc85d5110e 0x9e62e58d3f0492)))) (q (q (q (w 0x91c33e891309d1 0x9e425d84bf0122 0x70c102806b0046 0x86408585d5110e) (w 0x176440a8249036a 0x9e62fc87b70bf2 0x1fd4274858b0d11 0x34f2142c2f901e2)) (q (w 0x1424100820f061a 0x221a186c9fd117a 0x1ac18683518baa 0x172c69f82790bf2) (w 0x70c1a842798cf2 0x176440a8279061b 0x6d42fc82190216 0xc3440a42798492))) (q (q (w 0x17e410c810b0bb2 0x91a1a8c249036a 0x81413c83510c66 0x9242fc82190216) (w 0x162c46d4279836a 0xbcc12388a90cf2 0x2fec5e08b5686a3 0x2441df806b0eb6)) (q (w 0x9240da82190216 0x20fa1b1c5f904f2 0x160469f828d06a2 0x2b941fd830d0b96) (w 0x20540358d091a7a 0x152c1df82050bb2 0x6d410c810b0122 0xd8c2fc82790492))))) (q (q (q (q (w 0x2612035c5f90f6e 0x1d2413f8b6303ee 0x18042ae85d50106 0x6d6049807d00d6) (w 0x8b415883a908e5 0x7d421780b10c3e 0x9dc56682530f86 0x18c5ad807b0c02)) (q (w 0x8c03584f702d2 0x94c28c847283eb 0x292c3b482570456 0x187c25f84af0dce) (w 0x153c041874903ea 0xacc0b4807d0046 0x147c03584f70bb2 0x24c64e85d51a8e))) (q (q (w 0x18043d081b51a9e 0x7de25f8a0e83eb 0x152c0ee8bbd0976 0x18c011825104a6) (w 0x24c64e8d470a3e 0x79438742538ab2 0x95c13d8415199a 0x18040498c9d04a6)) (q (w 0x2b72129c5591a8e 0x9443e1854b03ee 0x1d241298277159a 0x147c0fa85590106) (w 0x8c2ec85d51a8e 0x353c0498c9d00fa 0x6d630087a1036a 0x55e25d8add02ad)))) (q (q (q (w 0x7d63008cdd0215 0x24434e41b5836a 0x1a74582804683ef 0x12d419d425380fa) (w 0xe3430f84730a96 0x299213bc02300d6 0x1ebc3d887b50a3e 0x187c2ac855d0122)) (q (w 0xdfc01c88e90216 0x1f413b826708e6 0x17542e583c9077e 0x6d44ef825300d6) (w 0xd846b142678046 0xec4cc81d903e2 0x9dc500861c84ef 0x9e603e810b1636))) (q (q (w 0x9e41bc82a3066d 0x187c5c8854b00f6 0x99c115846d08d6 0xf2403e89df04a6) (w 0x8045ac85d90046 0x94e03581b50baa 0x2b4408582771635 0x4440c9426780fa)) (q (w 0x1f458d82370162 0xde40ee411180f6 0x44408581dd91d2 0x8ac15883b904ce) (w 0x12cc2ec807d08e6 0x137403d84af045a 0x17541008b5904a6 0x8c1e4806b036a)))))) (q (q (q (q (q (w 0x4bc4c0833884cf 0x8dc058818f13ee 0x7740858b1b0222 0xebc1d483ad1212) (w 0x1ec133846d071a 0x12cc26e822d09aa 0x8042ec8b5904a6 0x6d403e806b0baa)) (q (w 0x1a2a0eec0230792 0x75c10042538122 0x75e4748b0516e2 0x176411582b104f1) (w 0x3a4097827684cf 0x2c41338473084e 0x7c40f38ad50476 0x17644cc81d90362))) (q (q (w 0x1ac10087f10a9e 0x278c0eb810b1636 0x1f40da81dd0046 0x8da016c02d0072) (w 0x175401640398326 0x11bc1c68310805b 0x8a42138310825f 0x1fc4097803b0082)) (q (w 0x1ac01685d50402 0x278c0eb810b1636 0x1f40da81dd0046 0x278c0eb810b03ee) (w 0x1f401181b503ba 0x67c4748046805b 0xb44fd807d0d3a 0x4be2458284808f)))) (q (q (q (w 0xacc3d08d29097e 0x34408681050972 0x24c64e87c3085e 0xb402386010046) (w 0x94c62a816a808f 0x3465a68b2d1532 0x342082ca1903cd 0x17542e581c90386)) (q (w 0x4d408780eb169a 0x11c08480350216 0xcda068c3fb005a 0xb40878009020a) (w 0x21a086c06b008e 0x436011810d0966 0xac01c840f01a1 0xd40858b1b0212))) (q (q (w 0x13640a8807d005a 0x1ac0118047045a 0x1d7c37387b48073 0x103c1e781c90f62) (w 0xe4065811107f6 0x12fc26c822d0b96 0x42401580eb00d6 0x42c58d810f169a)) (q (w 0x4d40168047006a 0x43410a802302a2 0x11c42a584b68057 0xb4086802b0c3e) (w 0x270a015c02300d6 0xac016833b0a96 0x2b7c19c40358046 0xac1bd85cb0c36))))) (q (q (q (q (w 0xae01a806b0046 0x2fb431782a501a9 0x323409740358372 0x8a41ca80350372) (w 0x1e141bd8a110112 0x2ef415987a11a52 0x32743e0881f00c6 0x43c084802b0126)) (q (w 0x8c0168047002a 0x21a015c06b0c02 0xac1e581f50436 0x8c01580ef0046) (w 0xb60d786668057 0xb8461380570d05 0x19743498a6f119a 0x1a2450940358372))) (q (q (w 0x130c2608a708073 0x12b46c140478372 0x2441e083f90952 0x25e04b8ac481a3) (w 0x2b42077c21d139d 0xe2084ca6f026a 0xe64078777019e 0x33e16e89450301)) (q (w 0x3ea086c4bf0939 0xb140f440fb81e2 0x54c463410f84b2 0x5ae0a98d4e8223) (w 0x33ec044808f0079 0x3fc53786571276 0x1f5405b80b310ae 0x203c3d881350942)))) (q (q (q (w 0xf60dc816b0222 0x215a05bc0ff0145 0x24c44580b70166 0xf40c186571276) (w 0x22043d88153026a 0x1d40b58111101e 0x32da01ec1531a9e 0x2de0f9803d042e)) (q (w 0x1e4451f88d50939 0xf425c84bf016e 0x3fc445882503e6 0x24c05988570f62) (w 0xcfa05bc179101e 0x240d282690a9a 0xf40f984bd016e 0x4466a780b7801a))) (q (q (w 0x12f411c854b0c35 0x44415782ab1a7a 0x5ae05b803d01b6 0x2fcc3bb82f10071) (w 0x20e45b085ef0eaa 0x2140cd819100da 0x27b410a84bf08b2 0x33414d880f016e)) (q (w 0x36c004800d1606 0x215c08582ab02d6 0x346a184bd077e 0xf419d80db0012) (w 0x11642e58ade801b 0x2b44006403993be 0xce401e816b0072 0x34a006c111007a)))))))) (q (q (q (q (q (w 0x229446640398386 0xaf4023403d8192 0x1b7c2f484e91b42 0x195c3298397117a) (w 0x29bc5288a4d0e6e 0x21c4342804781fe 0x12042c88b101e 0x6e431640058372)) (q (w 0x3360dc862e816f 0x1ac2069c1b91469 0x6e435940db8372 0x5ae0dc87ca8223) (w 0x188a0c8c1b90d69 0x6e436841938372 0x67e0dc85248337 0x26ca0d2c1b91895))) (q (q (w 0x6e464641af8372 0x7260dc864e836b 0x1520ebc1b90c89 0x6e424240558372) (w 0x3ce0dc80f283bb 0x3020f4c1b9052d 0x6e42d940c18372 0x2760dc809c83e3)) (q (w 0xd120f9c1b90631 0x6e402741f58372 0x60dc8000809f 0x26a021c1b90085) (w 0x6e4019409b8372 0x3d60dc80f48067 0x13a0dcc1db169d 0x11f467a404f89f6)))) (q (q (q (w 0x3fc6a88a6e83ef 0x15ec2d487b48437 0x5960b284b8846f 0x13e207ac2f901e9) (w 0x8ee42e87b701fe 0x1b7c27685cd0365 0x2643048b1d12d6 0x8ec40a885d0806)) (q (w 0x44608887008133 0x13a204ac0951791 0x25044898465177e 0x10a11dc69f0d4e) (w 0x46c05c8467003a 0x1a44324895b0daa 0x72200ec0f10d82 0x15c08d80b9002e))) (q (q (w 0x10e0c98628802f 0x12a05cc27d01bd 0x11f44ba40df8802 0x11ec51c4253870a) (w 0xafc1d181ea84cf 0x1b7c1ac835b1586 0x86408541eb8d3e 0x295c0d7809a8433)) (q (w 0x21f44ad89130286 0x5aa04dc4c50fc2 0x54405542698906 0x9de13280208157) (w 0xf1a13cc27f0215 0x2a8a002c0050d76 0x9cc08540d381a6 0x1ce039810a850b))))) (q (q (q (w 0xb82146c3790215 0x2d60e188d7016a 0x7406a8033144d 0x207c169812f05f2) (w 0x180415982910f82 0xce1fd87d6803b 0x15aa097c0c11461 0x59c16e42978c1a)) (q (w 0x5f404b41678d26 0x13a400d80f4812f 0x1a4c36f811b05be 0x1b5c4a081410c96) (w 0x6e1ef8a5107aa 0x42207ac1090215 0x1b7a02cc059114a 0x13a208dc6e902ce))) (q (q (w 0x1b7c08c801702ba 0x1b5c4a0865d0c96 0xf7c52889750036 0x4240ad401785f2) (w 0x100c055873e8037 0x1b7c09484ed0eba 0x1dec678801b0ca6 0x1d7c3be81db0ece)) (w 0x76c137802c8037 0x157 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,794794986386243217566879891485),(2,27203635184217025241235462),(5,98967590600839),(6,131956093378672),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(11,164713282765316295836968541174041350971414),(12,14362787926),(13,41875712447082629096851684730219986966),(14,3772978833027759777126088565792790),(15,1139540460647653546),(16,118210385412143),(17,1785971),(18,1139540462862155890),(19,995410428828237871),(20,1116995523670302840),(21,14429347855),(22,1035927981665935533),(25,72846488039968137544212536),(26,8782565635006407006921443971874822),(27,1040434330005020807),(28,93696215596118192817561625),(30,36573216069578322816000014),(33,247603725516224686323537100806),(35,20106885878557183034589500497415364634),(37,986403772484018190),(38,9187428918740993122419),(39,4132543599405718667321),(41,139104395854000),(42,1072086299564922611997169934350),(44,56523738819258617728262175),(45,66195551632414175236710423),(49,12483534963),(50,130568453148416927244681254),(51,1292589724481404966),(52,986393881107906624),(53,16913195123),(54,139102583791803),(56,9335137993064527020204),(57,106115422855214),(58,1892466),(59,4169256925423617785887),(60,86743637538542289527496718),(63,3210102802481504575502),(64,9335137989215363416119),(66,337599988720117791765793664167450863984666),(67,14430060714),(73,2039994),(74,1085463728604979335),(75,1139543212379816050),(76,1135024762163879953),(77,1062228720498022948135982325783),(78,130869909614858717284810783),(79,2039922),(80,8486344547104082747565),(81,1540297599927115798),(84,139104395567159),(85,126456790638765),(86,1035927981531652239),(87,1139547610493132953),(89,1761394),(90,7261870236191087639692204715663382),(91,1823976541990764550),(92,1085473624813707417),(93,9334921798840191492241),(95,8855473085561743728755),(96,282281462043940593503136137239),(97,3247018815222519611406),(98,819734300642762767),(99,1116971880478400527),(100,1441218405574606903),(101,139103724642491),(102,1841990940500246534),(103,2066283061724846440470),(104,3357699273068780970006),(105,61151627521332319459810091314063212616),(106,4464359791307088150553),(108,139104395731119),(109,1787984033285242952),(110,126456119214201),(111,986403774698610702),(112,138550948839478),(113,16443531378),(114,869292046606090270),(115,56521082343986918194331662),(118,1139543212044017839),(119,1139543212044017803),(121,34155844167294919096156191),(122,10552379831124628979743),(125,2398324453402820730905),(128,68311761801783068609339406),(129,1135033562417520711),(130,9335043393282626437235),(133,1425454),(134,193528878538839),(135,19442231328228242143259605249863049250),(136,1625854446699905096),(137,2398324453952106733582),(138,106114885968032),(139,31133455808758555693408287),(141,13023667059206975119382),(142,247723820377620494),(143,2398328957552807895062),(144,2398328957551734112270),(145,1085466478256726191),(146,4169428079252425007121),(147,950359589014364275),(148,1585335796432035869),(149,7969808679346279465096),(150,138555109081179),(151,282281462043940593503874539554),(153,1945617168411000880),(158,76472601663741494582632538),(159,37783396501994739197288503),(161,157236269932555),(162,8043618185727237677083),(163,12550799406),(164,1117024664419754118),(165,1342132616232787978),(166,1080966727188471920),(167,1121496366464622615),(171,8117553791813754781834),(172,139104932602043),(175,36573843362474465589395478),(177,100617059360889),(178,990912328974418034),(180,13758840947),(181,1747451636638908488),(182,106114483167377),(183,106114953076896),(184,56523849616816649693028366),(185,1139543210433405103),(186,139104395853993),(187,139104060399773),(188,1499250),(189,102816485367922),(196,16980516957),(200,1837523629186318408),(201,1751918947952836614),(202,1855545175863590960),(205,826974172708916668983967023174),(206,23757471843),(207,299613227610234533879222730786),(208,94018043199622),(209,98416089710726),(210,1824026575273435208),(211,16980541549),(212,8080583716077814079510),(213,16912957541),(214,1135039057291722886),(215,14351814606019314769930),(217,1135043459901522009),(218,1837523629790265373),(219,995413179554685074),(220,12281651264),(221,9335169523761758757043),(223,134705409581170),(226,131954280898624),(227,8338914712451731021991),(228,222846737750257574251306500102),(229,4464630041924179001431),(231,72844680538322124993282214),(232,824256599686324359),(233,1085497266796888209),(234,15235440754),(235,34456525915544701768908806),(236,1035927981531660455),(237,1581239),(238,1837523629521862681),(239,15235178610),(241,131953878245434),(242,9150449853955188408377),(243,819754100241612915),(244,297135835857889432578000748568),(245,8356649896469945385703895852220450),(246,1139540461721182346),(247,139104664330354),(248,8782565635006665274859172003045405),(249,1837662170403078232),(250,710607809089792319497676496922),(251,463918593529339929),(252,138550948626460),(253,1117019165787865203),(254,16443400306),(255,102816350888050),(256,15436898419),(259,117659959230487),(261,1139540462795399282),(262,1342104577746755594),(263,132506319429747),(264,1504313883556110423),(265,124259512213643),(267,1139531116342124698),(268,12550758446),(269,3210102802481504575514),(271,9335038901779036323954),(275,138548666589208),(276,14228750536),(277,119311441690777),(278,139103053766856),(279,826974172819624157223280246854),(280,1139547061005746291),(282,837732206746263575),(283,74960485185537028854874142),(284,842273197957398643),(285,11843796068308227907606),(286,1139531115805499549),(288,11142342363015744405542),(292,16912957555),(293,76171182059276399673557106),(295,12618608874393092939858),(297,463918592455548942),(298,93469629595694),(301,1771099123350428106766),(307,157788039471184),(308,14315218391735078584392),(310,508963388647989330),(314,914328040732762220),(315,968379480584626223),(316,132503030603822),(320,102816619405467),(322,132503030833198),(326,102815679758382),(327,76473708761177622731669619),(328,12483190814),(329,2398346976348290105366),(330,1080969466973904926),(331,4612231004565673582648),(332,842273747041992818),(334,9335174027361318961352),(336,12550619182),(339,11289920815357093109778),(342,8080637785666051260531),(345,102266796138550),(346,102816485163122),(349,102816485294194),(352,1116992773347090489),(353,12550643851),(355,1085494515534741673),(357,6899870498173819601010),(359,981886983817388059),(360,139104060088434),(362,981886985562497081),(364,1117012560395837527),(365,16624574865262352122691598),(369,544997684231471129),(370,6752323580377926148246),(384,61146921975065661993044060364001869858),(385,62128313155654),(386,98968060395688),(387,9298239982621621100591),(388,138550679855158),(389,1441254689458290734),(391,13097638680886774136866),(393,1121502422503882887),(394,14631256184),(395,869296444452053127),(397,810744701695393960),(398,36574175471421786637598734),(399,842273747646120104),(400,98967590625448),(403,1085473625149415595),(408,8043622688235273388188),(410,106114348982425),(414,12987156412764157886493),(419,16980516913),(421,139104395944093),(423,11807055750379109621815),(425,126450682683407),(430,1761339),(445,1139531116678127770),(448,5839069206),(451,31435871731103500308176927),(452,14362820694),(469,129757540212911),(472,1012731670813146649329471389730),(473,1751976677145673803),(483,1486237360156401674),(487,414375148263784470),(492,138553901662310),(495,1540278906014588953),(500,435806883542358030672054009992),(503,508955139558858774),(518,4169450593403546238990),(520,1085497266260017296),(521,16107839632),(522,13577348635934797389872),(527,1540287703315832914),(528,131956026589296),(529,132506721067057),(546,1288059732078215175),(548,1135039062660833455),(549,849264348114804446113095409689),(558,65289410679054060817121415),(561,102816283836462),(582,1085497268072161425),(583,6899883986427813683231),(588,34154552733074675485499430),(590,193522167414871),(621,1292589723743289358),(623,66499000216627483458658318),(631,13577821562824274280528),(639,9150404801458388541468),(642,136901748490410),(656,120410617634955),(659,1135012669683376192),(661,931039717331005828323848421448),(670,106114214764697),(671,12987624847057311547472),(672,1117024664621465800),(673,1117024664621465768),(690,1080969475833340048),(693,544999332760969272),(700,508947441903648782),(701,1116998272918429726),(703,2271889873847502041422045460684834),(707,508955140767023151),(710,475423984420481293670821388302),(711,119859653853248),(718,12550774938),(727,16711598166),(728,12618036865013211652127),(736,138550947733519),(761,139104932995265),(788,14315123789751604543522),(792,15089887040847405711394),(794,4169432579004432842800),(800,138550679658550),(809,3383583),(814,3547423),(815,14647165183078376472610),(817,1783493629810786362),(823,3186987),(826,1589827299216908370),(827,1135043460169924701),(829,3481903),(831,34155991687194967395319822),(832,3186995),(834,9150666030035837517881),(835,74962256289195867029110840),(838,138553096110173),(839,16913219614),(841,3547447),(844,13872496542762075086873),(852,3547457),(859,3252579),(866,3481935),(867,3514703),(871,1504264404861640778),(878,1035908187906162790),(881,131948911910927),(883,544997684231462937),(886,1080944184179867760),(888,1292558934397468686),(908,1734183115005848895502),(911,1445717610041311280),(919,360328654200455182),(928,12987642871347533709399),(944,1080969473349263407),(950,216198623455862810),(953,5030631862445675805811126671048840),(973,1445722007819452472),(974,1139547611097038878),(982,31131869222130632009891854),(991,819735405792378934),(993,837749804301860922),(1001,36574175471422335386845231),(1007,508947441903681553),(1009,1135006073687965820),(1016,139103389311181),(1018,544999332760977464),(1022,123616834470152191827386402),(1037,1117010367815032890),(1098,106114617417873),(1102,1085468127255675049),(1104,11142342353119804121105),(1105,3383655),(1110,1117019161626460249),(1115,2941215),(1118,3449209),(1124,3383599),(1126,1288077325875011598),(1131,13208332681419566800943),(1138,238046347968526),(1141,11142297321521979711530),(1143,139104932823221),(1145,1441214007528063023),(1146,842269348726972551),(1152,1139543212044279963),(1153,1771099123350428139534),(1154,1288059732078305294),(1157,139104396001482),(1161,3514721),(1162,2892097),(1164,2744623),(1165,3449143),(1168,16913219770),(1174,3383607),(1175,4612231005115496538168),(1176,26296534905579585715617823),(1177,2398324453952576495638),(1179,2066283060076048801814),(1181,3449175),(1182,2810143),(1184,3383639),(1189,3547439),(1192,106114617548960),(1195,1117010367546597430),(1196,11806425149669825175577),(1197,3514655),(1202,129755929600175),(1205,3383631),(1206,62128313122830),(1209,132504104575136),(1215,2398328957551734079502),(1217,1771099121151404851214),(1218,9150670557827942449320),(1220,1035930179346415643),(1222,3481969),(1223,238048629981240),(1229,8486484158686758821927),(1234,102816753819802),(1238,1693419988129865753),(1240,8053899350),(1244,2398346971951317467150),(1247,13208332681418425950255),(1250,4169256925423617753102),(1251,15167873163),(1255,139104396001450),(1256,102816149790862),(1259,139104597450972),(1261,16710811702),(1262,2040035),(1268,2398346976349900914710),(1270,990912328639144083),(1277,12550594707),(1278,3449191),(1282,193522167373904),(1286,193521630511121),(1288,139102919434394),(1296,120410617782426),(1304,396364601333694486),(1309,396360749754302478),(1314,16107307089),(1315,48383880937542),(1317,62129387044912),(1318,396360749754302486),(1319,202317723697256),(1320,3247018808627060531226),(1321,508963938403483665),(1323,23623311433),(1328,4464621031976145272902),(1330,508966138500694086),(1333,202317723697200),(1335,1288077325875011610),(1344,12952477745),(1347,102816082509963),(1348,792729753094414482),(1353,534854175943384603354314457224),(1354,120960976576587),(1356,1116998272919207993),(1358,16980475997),(1361,23623245916),(1365,132504104468625),(1371,183624683593798),(1375,122105197422654854925770786),(1377,23623245912),(1378,16980517084),(1379,819754099772031030),(1380,120409073991837),(1386,120409074057373),(1387,69520318997255801788555286),(1393,124259445063818),(1394,48383880937486),(1395,106114214731921),(1396,106115020095641),(1397,106114483224721),(1403,136355885244596),(1407,28790628440),(1413,8855274904080005603375),(1414,11031603344631304355874),(1419,139102919499930),(1421,9664061455),(1422,1504258906229702670),(1424,12617969311018801094687),(1426,1080966175620202523),(1427,132506319282349),(1428,3209985700644520189966),(1429,183626025746446),(1430,105557411618831),(1440,98967590600734),(1446,100059182391311),(1448,120410080764051),(1449,1035945574924869696),(1463,1017933375103950986),(1466,1121502421430042769),(1467,157233317142550),(1468,16980541681),(1471,136902150955161),(1472,1288077325338140697),(1477,139104932954293),(1483,16912957470),(1484,131956025802833),(1487,136353804386393),(1490,869290946692645017),(1494,15503081502),(1497,131953609809974),(1500,106115020071065),(1506,13208337187767973240879),(1507,96768768458791),(1509,1135033558256771143),(1510,9298276032309361516649),(1520,1117024663345430617),(1521,124806650757288),(1533,183623408033806),(1535,1504258906229186574),(1542,8080516174183870578843),(1543,15503171614),(1545,136902151151776),(1549,2951812344557387202574),(1550,9150620988537844391975),(1552,508957338582114326),(1553,1504242962169978911),(1554,12322888959833321889823),(1561,1441214007528095791),(1564,216198623187427350),(1567,1657386792527601711),(1572,15168258091),(1575,202317723664432),(1576,20605407258874308076646580062158987298),(1577,91284893901607603404111910),(1578,2066283055127776673814),(1581,508966137695313967),(1586,16106790942),(1595,19261169756),(1607,139104395796656),(1614,136351925076083),(1615,14631256094),(1617,8043744286519219970071),(1622,121509793718447),(1628,16980517040),(1631,13872496536164938293303),(1633,138554573013104),(1638,105565599457344),(1641,8855473083357954695207),(1644,1080963428250927248),(1646,102258474082319),(1650,138553901924454),(1652,986399930166952070),(1655,119859251167286),(1658,3800425643783286415385),(1661,1080990361923018823),(1663,50583642038289),(1664,1116994972370542650),(1670,869295894964707473),(1671,12281905238),(1674,138552827338838),(1676,126449676247070),(1677,124258371461259),(1678,1121528814205796521),(1679,102264246001680),(1681,1504264404861640718),(1684,102264782872600),(1687,119859250855952),(1690,106114751733806),(1693,1135024762164027481),(1694,138554572169328),(1695,138555109081203),(1696,8855473062466562695215),(1698,126458468450406),(1707,3800277003555106447382),(1709,157232243326993),(1712,226506979254320),(1716,23623065677),(1723,139102986526891),(1724,10588822942266880737311),(1730,1139543208419590174),(1734,102815478431790),(1740,2398324453952576544793),(1742,121510666264731),(1743,132504104689839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570229 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282084c00d0dd9 0x65c12340a184e6 0x9c401641198332 0x50613f81d2805b) (w 0x356a02dc0ff00b5 0x23320adc40304ce 0x944085415d9af2 0x5f62ea838882cf)) (q (w 0xe220c8c4830321 0x94607f81978166 0x1d2133c1af0c51 0x7ac2bb426f8046) (w 0x133427541eb8802 0x7740f9427187fa 0x9c417d863103bb 0x100c54e84ea84e7))) (q (q (w 0x244c124855d1a3e 0x1ffc124834f0d4e 0xa8e30085d71052 0x1234116c22d1589) (w 0x9bc12482a58aba 0x244c50242a38546 0x620086a70002 0x64c374808f11c9)) (q (w 0x4e409b8aa3035e 0x121c0da419382c2 0x6420dac3cf149a 0x1cbc51d83c3090e) (w 0x64c0da81af0112 0xd2413587fd0c52 0x646064835b069a 0x79403187850002)))) (q (q (q (w 0x128430385d70ffe 0x20a43e0881f04de 0x92415188250802 0x6d638581ea8327) (w 0x64e03a86010325 0x1541df86c91655 0x207c66e82650202 0x33320f5c4010f82)) (q (w 0x222a0c9c0750326 0x293a151c49d1546 0x2b92158c4fb09fa 0x1d2440d80830806) (w 0x3740b180950bb2 0xefc30088290ffe 0x8042ae828f0a9e 0x20c5fd40958326))) (q (q (w 0x25ac65c827f0e92 0x254414834f0d3e 0x15742a783bf051e 0x25630081930402) (w 0x80405f81eb0215 0x7940c840bf904a 0x1e1400080bf0ffe 0x1284303840100c6)) (q (w 0x1f0440f8023193a 0x18040c98095104a 0x2643ad40958492 0x25604a8ccc8133) (w 0xe2440d86750939 0x351418a80950166 0x25405940bf8326 0x129c25580be8323))))) (q (q (q (q (w 0x27436440bf903a 0x328c16a89e883d7 0xca40c88179028a 0x25405f8603065a) (w 0xaf636f849c817f 0x28c215fc09502f1 0x11ec200896d02fe 0x11ec11d834e82ff)) (q (w 0x1ffc1c4882901fe 0x7c410b87848477 0x32fc0af872b082e 0x209428f80ff08f6) (w 0xafc3ff81e50476 0x20ac41180b30712 0x2fc04a81931052 0x323c10f415f826a))) (q (q (w 0xe140bf41f19422 0xd5a10fc9890f22 0x9444f4423b8f36 0xb4e27f8783058b) (w 0x224c07082f30589 0x1b4c36286ce858b 0x204c07f838508d2 0xb761df88851116)) (q (w 0x32417ccbb31409 0x1b5c4a086a90dbe 0xe2416e847b049e 0xd2c25d8165082e) (w 0xb4c16284dd042e 0x4ec1968329057e 0x64c09a80bf02be 0x244c06940bf812a)))) (q (q (q (w 0x1a9c2418487131a 0x147c064823b0d4a 0x206c02340d38802 0x207440f80b30712) (w 0x79441481790ffe 0x11e04a80bf02f2 0x110c1a08c510841 0x17ac064834f0bce)) (q (w 0x95c45e869f027a 0x60c09086570ca6 0x217c3e683151242 0x9fc65c40c98c06) (w 0x9ac13380ce827b 0x18d419283410686 0x217c3e68b9901a6 0x4f4210851f0c06))) (q (q (w 0x20c044810b1a5e 0x32418a89210122 0x35140bc8cef05aa 0x25405f80470326) (w 0xa4c19280ce808f 0x226647822c8107 0x12fc26e81f50f29 0x60c059838909be)) (q (w 0x21e404a8047017e 0x20a40c988850fba 0x42a064c2bf1026 0x32404880c70282) (w 0x254023855d0416 0x16c051880c818f 0xe2432b893b069e 0x254329869f0166)))))) (q (q (q (q (q (w 0x16c0cb40c98326 0x3240c08095019f 0xafc02380bf018e 0xe04200822e818f) (w 0x86c528843b0546 0x22144458813070a 0x11c250819310f2 0x196436280c7057e)) (q (w 0x2fc0c086530dbe 0x28c56188808193 0x1b7c06480d388f6 0x60432b86531276) (w 0x64c059838900b6 0x25402382bf017e 0x9440414047818e 0x20ac449881505e6))) (q (q (w 0x25405f82bf008e 0xf4402f8004808f 0x3f4002cb1d07f2 0x24bc09f87f480bf) (w 0x6441c488291036 0xafc02387ff03ca 0x163c023c0470bfa 0x4ec1a587868107)) (q (w 0x28c0cb40bf902e 0x33c0c086571276 0x17f441f80bf057e 0x64c41b883d102e) (w 0x20e0238083012a 0x2cc1c48b5302fd 0x11ec0608a4c817f 0x71405f81970183)))) (q (q (q (w 0x1f1404a80831072 0x64c41b883d102e 0x17f44494047808e 0x46402a40839052) (w 0x9ac1ad40959296 0x23c22240bf85de 0xfdc1c180da811f 0x19641e386c50d76)) (q (w 0x11a063c1850af2 0x8cc65c40c98126 0x1042067c9cf00e2 0xc6a06dc55d0fe2) (w 0x2e944a8827b15d2 0x3fc0be413f831e 0x34a409f8d1e8283 0xe2440d815b003a))) (q (q (w 0x7641481db0baa 0x78c20182a51a3d 0xecc0ab413f8492 0x133c26583bf02d6) (w 0x4fc27583f5097e 0x194c36286df14ae 0x42c5bb8cdd0cb2 0x20a40318785003a)) (q (w 0x12840a08601103e 0x762e4807504de 0x1d400e81db0565 0x81c05c8782803b) (w 0x61c19586f0827f 0x2bdc30e414185b6 0x1dec26e82171772 0x2f2c18141578f2a))))) (q (q (q (q (w 0x24c0d981a9077e 0x105c136415b8712 0x1e540ab821708fa 0x7f430e4157910a) (w 0x87c0afc4dd042e 0x24c00e815b02ae 0x22320abc389026a 0x3fc0ab8b2502be)) (q (w 0x55e09a80b30712 0x28345298a810235 0xe24651875105b2 0xc5428f80b3112a) (w 0x55c6a28421059e 0x24c300801d03b6 0x46e09d85fd0c06 0x514070815f0f05))) (q (q (w 0x76c09a813b0236 0x28c041411b8c02 0x66a0a2c09307b2 0xe045618ab70882) (w 0x21e41518401070a 0x34c1c4801d110a 0x55e00e83890126 0x55c44080a31115)) (q (w 0x194c49d86c50dbe 0x3fc53786570cb2 0x24c00e80b30712 0xe245d980c082af) (w 0x20343de80b31026 0x24c301811b02ae 0x30600e81db0c02 0x221449d86df01a5)))) (q (q (q (w 0x23343d686570ca6 0x24c05983890122 0x18041978251065a 0x55e30082508237) (w 0x30720a0c0910281 0x195c49d814101a6 0xe240c086530dbe 0x55c049810b06ba)) (q (w 0x30408581db0236 0x16c1f740d3803a 0x33bc059838912ae 0x180404980d3101e) (w 0x3060ed80c10216 0x34e0ed85f303f5 0x46e0ed80ff027d 0x34ec05c80170035))) (q (q (w 0x20c08181f90fc2 0x24c00e81f10356 0x4d413e85fd0c06 0x2cc1c4813b0236) (w 0x248200bc0c10c02 0x7c4070401b81b2 0x76c09a801b002e 0x5e30080c104fa)) (q (w 0xe240ed805b1945 0x3640a2401b8166 0x16e0598389003a 0x6c0c086571276) (w 0x3043018601002e 0x33bc04887ac802f 0x17043d640839a8a 0x1e0a05cc3d901c2))))))) (q (q (q (q (q (q (w 0x13c412b8989022e 0x1574067808902ee 0x20c05983890172 0x6c085801d03b6) (w 0x180409d832d065e 0x180400d40838c06 0x266c0a0401b8c06 0x2f8a05cc60319de)) (q (w 0x224144828305a2 0xe240a2855d019e 0x740ed80b906ba 0x60432b893b0c02) (w 0x5c041810b0036 0xae40eb40178182 0x70c04682e105be 0x104c3b9401b80ae))) (q (q (w 0x2a4c074818f0362 0x1f0c022831708ba 0x10bc213846f0452 0x84c06f87f108d6) (w 0x8c03182490056 0x1b9c3b480ab0402 0x208c0498829104a 0x3fc1c480eb003a)) (q (w 0x8d40ed80170ffe 0x26342774045802e 0x6142bc8659077e 0x76c10081fb0056) (w 0x20a400e88230a3e 0x28c202bc0170126 0x2cc1c4881b070a 0x20940f1804500ae)))) (q (q (q (w 0x5c049801d1046 0x63c0248a92808b 0x10bc2138b0b0452 0x5a406f867f0456) (w 0x8c031802b03c6 0x24c41488250a3e 0x208c022810b0386 0x3fc1c480eb003a)) (q (w 0x76c3ff80f10ed2 0x15e00b8235002e 0x1a4c0c0801b0309 0x129406340638cba) (w 0x15e422083d300c2 0x337461083ef0e32 0x209440f805703c6 0x1ffc022810b0386))) (q (q (w 0x7400b882303b6 0x36c5738984808b 0x9242ae828f04fa 0x15e04982010046) (w 0x740788769046a 0x5c02281db0ffe 0x14c1fd8ae48107 0x340413e802b077e)) (q (w 0x15c14780d31216 0x15e04982010492 0x23c03e8bc70069 0x2cc32e8389030a) (w 0x1ffc13e805b0dae 0x11402b808303b6 0xa9a01ac01d002e 0x1a04170820d0006))))) (q (q (q (q (w 0x195c314891b0cde 0x1c6411082ed05ee 0x337461c893716ee 0x15c01a810b0386) (w 0x208c3e0881f0106 0x20a40ed87ff003a 0xe02280170126 0xac411740178522)) (q (w 0x11dc2008aa3070a 0x11ec097401d88f2 0x1e6405983891a32 0x31945d687af0f42) (w 0x27c3da40358006 0xd60018017006a 0x36403880e316f1 0xd464f8b970102))) (q (q (w 0xe200bc0170006 0x1e7a01ac6d70d26 0xe00181db002e 0x42a00bc23f03b1) (w 0x9340854039839a 0x15e4b2810a808b 0x42a02dca870215 0x2dbc08540719512)) (q (w 0x20e606810a8103 0x3362044c8f50215 0x2274085408d847e 0x30611f80ce8173) (w 0x42a063ccad0215 0x53408540cf9b3e 0x3661d5810a81a7 0x2b206dc0ed0215)))) (q (q (q (w 0x5cc08540ad847e 0x38e163810a81c3 0x42a074c9d10215 0x48c08540ed839e) (w 0x45e165810a8207 0x42a08dc4490215 0xa40854037806e 0x48e0b1810a8053)) (q (w 0x42a050c0a10215 0x71c08540e581ca 0x2ae055810a825f 0x42a02cc0590215) (w 0xb4085413b827a 0x17ac57f8728805b 0x2cc3d3410b8a3e 0x1ec4148810b08f6))) (q (q (w 0x11c2bd87af0f6a 0xa4209ec2d70006 0x6209fc003008e 0x244c09d80b3067a) (w 0xd2c3bf834f0d4e 0x1e8c16b813d027e 0x4ee00180470f6a 0x2cc27888d70031)) (q (w 0x1a7c451813b0182 0x4fc3d182d7069e 0x11c3da87af027a 0xc0238c9f0006) (w 0x11e0018047172e 0xce23d80331409 0x11a060c0b30031 0x17ec41840478126)))))) (q (q (q (q (q (w 0x11dc027413b907e 0xc0c987a0809f 0xca09ec0470c02 0x2eb20a0c34f122a) (w 0x11c0018193027a 0x15ca023c0470b92 0x1564180413d84ca 0xc064879e828b)) (q (w 0x24c09f4003808e 0x11c0bc8002808f 0x11e28e813c8007 0x221a049c27103b9) (w 0xc8c00140998132 0x35c25981048193 0x35e001833b066e 0x864100811b0aae))) (q (q (w 0x2cc03641058006 0xf2c125413f8006 0x20c01c811708c6 0xaec5f18d35008a) (w 0xc08d821900e6 0x228c0e2819480e7 0x6740de82570a1a 0x1adc28f825502ce)) (q (w 0x20e441e883700d2 0x1284303813f0cc6 0x53606480030432 0x54412b85271495) (w 0x1a428f82a102ce 0x1cc41c883d106e 0xc10c8105029a 0x95c0dc8a5280d3)))) (q (q (q (w 0x48c04480450e96 0x20f441b851f0292 0x86403481db01a6 0xac59540698006) (w 0x1c2c1c2896b0032 0x1ce28f8a4f14ca 0x6412b802b0241 0xcec02c81350106)) (q (w 0x86440787b10d0a 0x3d2044c00306aa 0xac38a885b0cba 0x100412b80df0aea) (w 0xa843da8083096a 0xefc04480731026 0x80406c85590aae 0x1ce00180690432))) (q (q (w 0x1e3c17980010615 0x48e406888510da 0x181c564808900e6 0x86425082010236) (w 0x302039c00300d2 0x215a044ca61070a 0x2cc3d8868500b2 0x5260018355101e)) (q (w 0x6423d8385148d 0x156402b83bf0166 0x22600180890802 0x641c2806701e9) (w 0xa412a80b3037a 0x86404488130f6a 0x52409180030292 0x2b2433186b7033a))))) (q (q (q (q (w 0x1a410c84a10c0e 0x19e064800300e6 0x19c08d81df066d 0x19e001821900e6) (w 0x15646c682750089 0x80406c812f0aae 0xc03380d30432 0x27a033c06702f2)) (q (w 0x19c2e68067020a 0x85c2a581ba80cf 0x54411e8ad509ba 0x2b2400140698006) (w 0x2260ac800280e7 0xa069c2a90005 0x5ec00140d98556 0x46e10a8002820b))) (q (q (w 0xa091c21d0005 0x554001414d8432 0x54e0a9800282ab 0xa0a8c1510005) (w 0xcdc00141578666 0x56e19d800282b3 0x8320afc3390005 0x7fc00141638192)) (q (w 0x59e157800282cb 0xa0b4c2c30005 0x15c001416b8b3a 0x5ce4f6800280af) (w 0xa02dc05b0005 0x363400140818102 0x5ee4d2800282ef 0xa0bec31f0005)))) (q (q (q (w 0x27ec001417f8a42 0x61e5a88002830b 0xa0c8c0c918a5 0x3240e440838106) (w 0x31e06380028327 0xa0cacd1b0005 0xcc400141978532 0x6a611c80028337)) (q (w 0xa0d5c2a10005 0x7c00141b988c6 0x33e0678002803f 0xa06dc0db0005) (w 0x3840014147828e 0x6ee146800281c3 0xa0e3c30b0005 0x3a400141c98a0a))) (q (q (w 0x3b6076800281d3 0xa0e6cb270005 0x324225417182e2 0x75e2478002839f) (w 0xa0ecc2b50005 0x45c00141dd8576 0x78e56a8002822f 0xa036c06d0005)) (q (w 0xa40014037806e 0x39e07380028053 0xa0a5c0c90295 0x2ec00140a18142) (w 0x39606480e48177 0xa065c0cb0005 0xa04001412f825e 0x7c611e800283cb)))))))) (q (q (q (q (q (q (q (w 0xa077c0ef0005 0x16400140f581ea 0x6e064801a8007 0x35da02cc0c900c5) (w 0x1e0a031c1f109ba 0x32640988150252 0x1ed42bd847b0215 0x2212085c7b10f5e)) (q (w 0x255c23d87b50b62 0x7ea094c019049e 0x19c10080db00d6 0x5fc0ea819483e3) (w 0x1c401c811719d2 0x5940818305008a 0x2840f88159020a 0x26201cc14d00ce))) (q (q (w 0x6ac04182790bf2 0x27742e5814d01b6 0xe601c8067013e 0x65c0768201025d) (w 0x562022c14d0372 0x114041828502fa 0x19c01c814d0172 0x11602d80808073)) (q (w 0x201a02dc1491071 0x271c04040678c82 0x20633b8aa280e3 0x6ac01c820100e1) (w 0x2e607a80c08143 0x188403780c70799 0x6fc535855900ae 0x26340a3815904ae)))) (q (q (q (w 0x1c40a680b90cb2 0xb40ee8ac680af 0x53403e80c50376 0x60c2528c76805b) (w 0x2ecc403802d0e5e 0x51a016c13500ae 0x1e8c28f863504ae 0xb43d78c650af6)) (q (w 0x7a2016c13f00b6 0x13b407f83a30982 0xa6c170850d09d6 0x358448d89fd0dbe) (w 0x195c3298d9902b2 0x2e420081bd04ae 0x20f4434817701d2 0x1ed401488851026))) (q (q (w 0x4fc02d802d10f2 0xa603884f1029a 0x2ac5f18d35028d 0xb6038814d03ba) (w 0x194c17986df0101 0x2cc00c8a6f0006 0x1a3c033802d0276 0x4d401c80291986)) (q (w 0x112014c0a10356 0xe44ee802d80e2 0x7456140298052 0x60409a81aa803b) (w 0x946ce81b8808b 0x1574070820103be 0xb2012c14d139e 0x9a4274402d8402))))) (q (q (q (q (w 0x295c6b4809b035e 0x194c48980450286 0xbcc0e3869f0d4e 0x21ac43e8893107e) (w 0x302022c8150fc2 0x21a441882f30006 0x1a3c02285fb100e 0xa4067802d004a)) (q (w 0xe4016809f0072 0xc05081788007 0x9609688688007 0xa60f382c906c1) (w 0xb60c18a6f0189 0xe60a981550db9 0x572021c08f0085 0x68c0ac404585e6))) (q (q (w 0x6ac0aa8153029a 0x32c2b281a880af 0x53401b81ab0106 0x1d0202dc0570006) (w 0xb601686530dbe 0x640d4856501ca 0x15c01b805b0baa 0x4d400181510106)) (q (w 0xde011814d0356 0x273c2ae801f17c5 0x16e60787b680af 0x15c2ea8019005a) (w 0x5440418279050a 0xdc07181ab026a 0x1d40118003029a 0x172400185d70006)))) (q (q (q (w 0x61c01140038006 0x79c2e582310a96 0x5ba016c15f00da 0x4943ad4037831a) (w 0x17e469e8815110e 0x57a02bc06b1a2a 0xdc02b406f83ce 0x1edc0fb8886806f)) (q (w 0x11cc00c85f9044e 0x139422a83770726 0x2401181731442 0x46c0088ae7006e) (w 0x57c093818500ae 0x56c0378003005a 0x61c2a58230805b 0x1e8a01bc15f03ce))) (q (q (w 0x645968b530b1a 0xde01b802280af 0x20fc5e682f3070d 0x34f440a87b7110e) (w 0x1ac69f8d150bf2 0x90c475835280df 0x1bc001407184ca 0x6201bc037005a)) (q (w 0x70c38c80ff0042 0x1e8c41b8801165a 0x174397406f8006 0x21b4000406180c2) (w 0x70407b805d0326 0x27144bf81210386 0x66430382f311e6 0x6a2000c00304ca)))))) (q (q (q (q (q (w 0x2ecc2bb4037806e 0x88c586819080bb 0x2060a7871880fb 0x15a041c14f1001) (w 0x246c17085930b96 0x70c0418b770cae 0xc3d188371002 0x2332041c037005a)) (q (w 0x256c2e580190122 0xc13288eb0cfa 0x4dc09c8042811f 0x26e448182e9069a) (w 0x24403b878f12b6 0x21b403880630cfa 0xc840f0808f0fa2 0x8c01b82050236))) (q (q (w 0x724001808304ca 0x348c4ed4043806e 0x20345a6809d0d92 0xdc02187bd1012) (w 0x10e001808304ca 0x13400c82110979 0x2564114875f0b96 0x2324363869f162e)) (q (w 0x46c4758b410cfa 0x8c5088037040a 0x1e7c3d7808304ca 0x72021c0030086) (w 0x7636389130e16 0x26fa026c67d1192 0x126434f85911146 0x52a03bc1c311e6)))) (q (q (q (w 0x56a041c225161a 0x1b8c04040438086 0x203c3d88037040a 0x56c021800319a6) (w 0x221c07f8d56806f 0x17e440a83070f6e 0xc01b806b1a2a 0xc9c65c402d805a)) (q (w 0x244001403782b6 0x20626d88cc8087 0x14ec2c183fb0122 0x34543f181fb0512) (w 0x7342fc803700d6 0x157411840378402 0x20fc0228d3e811f 0x17e4047806b1a2a))) (q (q (w 0x26c01581fa8137 0xfec12b8c1a8137 0xc8468e83bf191e 0x1574485829d040a) (w 0x2860e68003139e 0x20429d84231305 0x1ac68a87e301fe 0x17e410780230142)) (q (w 0x24400181c3039a 0xc0e180370136 0x28404740378402 0xc40a8b4d0103) (w 0x17e4100820f0046 0x244040409b805a 0x8c0018037110e 0xde2fc8201041e))))) (q (q (q (q (w 0xdc3db879d011d 0xb40e685f90136 0x1474057402d8402 0x56a01bc13d0eea) (w 0xb340af4081840a 0x1c5401b408f96f2 0x20dc2ac80950226 0x21b400180891716)) (q (w 0x29401d40379102 0x2341c6804101d6 0xd8411481a104b6 0x36408a82050246) (w 0x57c0ad817b06f6 0x106508800300da 0x1a7c46480010485 0x10441b82f311e6))) (q (q (w 0x6c400b8037110a 0x10c04788810006 0x5ec1b040378f5e 0x22041328837011b) (w 0x221c01b82571972 0x3fc61c40378006 0x26e001806b1a2a 0x28600181c3011e)) (q (w 0x17e4050808f0f6d 0x8601080028143 0x18c27f816101e5 0x1f74445815b0046) (w 0xd6417985cb10f2 0x640c1802106b6 0x232407f895b0d3e 0x9144c180410cfa)))) (q (q (q (w 0x8c00181c30136 0xc0d880170122 0xb340d384148043 0x1ec4044815f0f6a) (w 0x2bc2ac804680c7 0x25642bd875f1716 0x1c2c03187a3138a 0x70c12288c90d3e)) (q (w 0x316a023c7b10006 0x2e2c4778559097e 0x34643d180770af6 0x11c015801900da) (w 0x28401087b10f6e 0x17fc2fc80370006 0x1c62010c02d0046 0x345407f80030102))) (q (q (w 0xc023c09100d6 0x71403040639972 0x197c338806f02c6 0x1f14419826104ba) (w 0x95c04682b71072 0x3fc07340618006 0x1be00185cb0032 0xe3401d80a70779)) (q (w 0x12409580510dda 0x1ddc07581af092a 0xdec11480fb126e 0x222c34280450032) (w 0x34314806f0a86 0x97c12c87d510e2 0x5c15b806104ca 0x284401b81c30362))))))) (q (q (q (q (q (q (w 0xc12b808d0ec2 0x70c03180470122 0x8c2ff85f9006e 0x8412b8003005a) (w 0x23465c8294801b 0x8412b800d0f6e 0x362fc802d0006 0x8c036802b0081)) (q (w 0x2e2c2ac8c3e8043 0x204c28f805c806f 0x25438a880f006e 0x2d3400140379012) (w 0x8401b88008077 0x862fc88150006 0x95c132808d1001 0x23c407803b0042))) (q (q (w 0x34406879f102a 0xb40d880170bf2 0x164c16d400d8006 0x70c07f809100fe) (w 0x11a200bc8151796 0x5c3db4021816a 0x17e40358d15110e 0x5e00681350006)) (q (w 0x157407781ed1215 0x2ea01dc201005b 0x22b434c4041831e 0x1043ba80d50b16) (w 0x1f7c1df8100808b 0x1146a08753080a 0x80400188811362 0x60c32b88bd08be)))) (q (q (q (w 0x11603685cb0056 0x95c102802902b1 0x112014c245048e 0x19ec48080290386) (w 0x1b401581830cb2 0x54c09a82010006 0x5142a840458046 0x81400082e9069a)) (q (w 0x1c44798c3304ca 0xc44088370f1e 0x1a7c32c867b131a 0x99467d40018ca6) (w 0x9142c9805708d2 0x47400081c305b6 0x1140a885ff0006 0x80400b80231202))) (q (q (w 0x19ec32b893b01fe 0x4d400c8a6f0cb2 0x11e0018091001a 0x1ddc075822b08e5) (w 0x20e434280fb18aa 0x308c1bf82770006 0x155c1df84b50b96 0x70c1228247040a)) (q (w 0x19ec36281190002 0x11c01581830cb2 0x17fc09a80030fe2 0x8c480804502a2) (w 0x6100800d002e 0xb9c1b08257189d 0x1ed2022c51f00ca 0x252c38580450b96))))) (q (q (q (q (w 0x240401487b11192 0x1b4011802b02a6 0x70c00b800d0402 0xa600180010f5e) (w 0x2fc120807d1865 0x348c2d7404584ca 0x271433e857b0d8e 0x1e8c13281c3048a)) (q (w 0x20c38f40478006 0x1341328241008a 0x1dc17782e918ca 0xac04580191a32) (w 0x17fc48087b1008e 0x70c01487a30046 0x43cc87ab0f5e 0x5c00682010006))) (q (q (w 0x1b406b80868003 0x1d9c17188128053 0xd8402082e70626 0x90c45082570e8e) (w 0x19ec01482050236 0x1b401581830cb2 0x54c3df8003026a 0x5c2014c02302aa)) (q (w 0x994406803703ce 0x20045a68003101e 0x203c01181530052 0x4406879f0076) (w 0x60068003002e 0x15742ea80330f4d 0x36141a786a71226 0x15ec06587a30152)))) (q (q (q (w 0x406580a90f3a 0x1e9c6328a04801b 0x23cc35389130baa 0x343d8857b0f6a) (w 0xc00080cb0f46 0x25fa006c0010b92 0x7c0d44017868e 0x32e412b8243040a)) (q (w 0x6446686590cf6 0x3400080030baa 0x3400180910aba 0xa62ea8000803f) (w 0x17a42f3847f0afd 0x23cc2c5829f1116 0x22f407f8b2912fe 0x2334329869f0cae))) (q (q (w 0x96c11181b48057 0x1a1417982651866 0x474329869f0056 0xa400c80ff119a) (w 0x3400080cb0a12 0x2812015c003003e 0x233432986df038a 0xac41e80290032)) (q (w 0x7c00680010196 0x36001800d0122 0x3400fc5c90001 0x175417c8018801b) (w 0x203c13280550dd2 0x32c40088090f7a 0x1272014c0031026 0x204c00c802b8312)))))) (q (q (q (q (q (w 0x32e412b80550dd2 0xc5a680290baa 0x200440487bd0f3e 0x3400f80010196) (w 0x1b7c0d98ac2801b 0x233432985f91a7a 0x342e485d50032 0x4006805b0002)) (q (w 0x14ac1fe8110803f 0xe04502841b0b12 0x1b7c43e81b30186 0x194c2fc8d3f117a) (w 0x6407f88cd0cae 0x17242b785090baa 0x16c000800d003e 0x16c021800d0002))) (q (q (w 0x34184800d0002 0x3603480728003 0x56a00fc5d70001 0x2014c12302aa) (w 0x173400040338bb2 0xee23d81ca806f 0x20dc41c883d105e 0x18642ac840c8083)) (q (w 0x40457b83bf036e 0x59c048840101be 0x8c10081d701a6 0x76c020800304ca) (w 0x107c0868a948087 0x1b2436b86e9184a 0xbf41a48356808f 0x12455f809c8093)))) (q (q (q (w 0x60c07c8139016e 0x11c354865d16ee 0x22043c88109002a 0x1b8c445885717c2) (w 0x10402188710faa 0xc011800d0052 0xcc00f800103b6 0x6cc0e5400d806e)) (q (w 0x34f469f8d15110e 0xcc01b800d0bf2 0xec3da400d803e 0x42ec87a70b9a) (w 0x343d8801f0f5e 0x97c13983b0801b 0x1b7c014c09304b2 0x246412140338d3e))) (q (q (w 0x32e44178257184a 0x273c2ec83bf040a 0x20fc0ed80031216 0x17e40ed88370402) (w 0x3400081db165a 0x7aa01dc01f0006 0xefc65c8c2504ae 0x224c442890b1a1e)) (q (w 0xc10087dd10f2 0x10e0be815e8083 0x95c60d83fb02ea 0xb465c83bf040a) (w 0x734001890b139e 0x2ddc49e80a2805b 0xbf420d819e808f 0x24ec2f485e5083e))))) (q (q (q (q (w 0x291c36183fd117a 0xb92024c385184a 0xfec05883210062 0x55c51d807b03a2) (w 0xab42ab813503ca 0x41c0118009000e 0x24ec20f4009807e 0x309402486c30b12)) (q (w 0x95c12c8009077e 0x312448140098122 0x1b246118005077e 0x11c07c8009013a) (w 0x2641c28253044e 0x21f40358d151a76 0x83c01688870fc2 0x24410081cd0bfe))) (q (q (w 0x10406e80150006 0x7c01b800d0002 0xe1402f40058076 0x17e40024009817a) (w 0x2c6c1458042800b 0x1edc480802d1972 0x1400085f90046 0x7c10081cd0006)) (q (w 0x4540394001801a 0xe14010400583c6 0x56000809e801b 0x2ca00fc00102f1) (w 0x403a40218002 0x203c669815c8047 0x1a1c2c387b10dc6 0x645cf80751532)))) (q (q (q (w 0x5400080030042 0x1dac0fb8836805b 0x24400b40318f46 0x1ed40e783de802f) (w 0x181c3af879f1a32 0x81c0118031002e 0xc01680210032 0x5e00a8a990002)) (q (w 0x20dc07881c3126d 0xb63b587a31002 0x5e0008179002d 0xc63af82f10f3d) (w 0x1b7c11086310125 0x70c3298ad70e32 0x241417a82eb01e2 0x20fc5968837005a))) (q (q (w 0x1f1441988010ed6 0xa4443402d8f46 0x24dc0e1877510da 0x1b7c34f809112fe) (w 0x205201bcb770ca6 0xdc40487670052 0x19ec34f86df0232 0x25fc5bb86590ca6)) (q (w 0x24b401940298122 0xa019c93305be 0x70c01940298052 0x1d7c3cf87af0f6e) (w 0xc01487990f56 0xbc400687748053 0x27f449d891b0006 0x1d9c0fb880c801b))))))))) (q (q (q (q (q (q (w 0x2ddc32b800d0067 0xa401882c10006 0xb40108019040e 0x7c01180170006) (w 0x1e7c0a087b4801b 0x409f40178aba 0x26b2016c00d0053 0x22f436f849d0c16)) (q (w 0x195c3298887110a 0xc60018b8119ea 0xc43bd80470ee9 0xd41ef40318006) (w 0x1d7c68c87af0f6a 0xb601680030062 0x2e7c01680330f3d 0x8400c8207002a))) (q (q (w 0x8c00681db0006 0x233445b89be801b 0x1ec43718cfb1102 0x15c20b80de805b) (w 0x72018c003165a 0xc3a00ec6fb1146 0x24dc0ce822105d2 0x233403c87191872)) (q (w 0x334c438802d01fe 0x1ec441c86e30faa 0x30e2016c0030002 0x99408f82f3183a) (w 0x6400180ff0062 0x8400c802d0216 0x62016c0150046 0x2d341328bb3063a)))) (q (q (q (w 0x2cc409880f101a 0x4001802d1002 0x112016c0150046 0x1f4a018c69f05d2) (w 0x1ebc3d887b508f6 0x20da019c7a30af6 0x17a201ac83d008e 0xf465f811f021e)) (q (w 0xe0444282f308f6 0x195c45e8091023a 0x119a01bc0ff16ee 0xe145e28937009e) (w 0x12c1fe80370386 0x24ec4fe8129082e 0xc0488b770cae 0xc01a801901fe))) (q (q (w 0x8400c80ff0ade 0xd60118015005a 0x1edc4978297046d 0x15ec3da801708f6) (w 0x8400c80350f46 0x1d1a01ac015005a 0xc12b826303a6 0x274374802a806f)) (q (w 0xc2ae820b006e 0xae40487bd0002 0x15ac374860d131d 0x60a01dc92f09d2) (w 0x1b7c32e896b0012 0x8244dc40098dd2 0x18440668631157e 0x295c24e81f3034a))))) (q (q (q (q (w 0xec17f82fd0012 0x3e407e802b102a 0x255c4068b4d008e 0x1ef440488011026) (w 0x8400c80350f3e 0x5401184a10006 0xae0008179005a 0x24b400dc01b14dd)) (q (w 0x3fc00080030ca6 0x246c4ad801a805b 0x400186790cfa 0x128c24e401b81fe) (w 0x16436b86e91642 0x8400c80ff08f6 0x200441e88371062 0x8c001802b0002))) (q (q (w 0x6c0184035802a 0x30744c18931005a 0x99443c88850fba 0x127200dc0ff0006) (w 0x244c5378863094e 0x1a7c3538653005a 0x6c17988f312fe 0xac010801901fe)) (q (w 0xd413280150046 0x274099401b8006 0x20243de82651766 0x6c40688130a3e) (w 0x540118003006a 0x6c01980c08037 0xc01180150002 0x129c01682bc8037)))) (q (q (q (w 0x334c00c808502ba 0x2f8443286851102 0x1ec4059880f1116 0x8c00d80030002) (w 0x6e00f802b002a 0x342016c001012d 0x8400c8b5301fe 0x6c01688311002)) (q (w 0x342018c0030056 0x221443480ff070a 0x8400c80031026 0x502019c02d002a) (w 0x275a01ac55d05e6 0xdc02981ef004e 0x1574000800304ae 0x30942548128804f))) (q (q (w 0x9c02a86c90dae 0x1ef400a80210032 0xc5a6880d1012 0x640198035100e) (w 0xac018802d0042 0x8400c40278036 0x9c3d1857b002e 0x339200bc01b002a)) (q (w 0x6407f8025008e 0xc00dc0670042 0x5401180170056 0x7c01580170d1e) (w 0x3a00fc029002f 0x3e000815503b2 0x80c09883b70a81 0x3400180ad005e)))))) (q (q (q (q (w 0xfa2012c01703b6 0x2c14380251a1a 0x63c003803f062e 0x6b2003c00d002e) (w 0x1c5738011001e 0x34000816b03b2 0x5b4006400b802e 0x95c3b6400f802e)) (q (w 0x1c0ee835f040a 0x63c0018001062e 0x11a003c017001a 0xe43df801301fe) (w 0x64001800f000e 0x54c09a801703b6 0x54010800b02aa 0x143a003c01f0046))) (q (q (w 0x34640e1851f003a 0x1e7c3d787b50f62 0x76c01180030942 0x6400a8007002e) (w 0x2aac00b81db0042 0x1e00b800d031e 0x23343a18bff0f5d 0x1ba436f865d12d6)) (q (w 0x340c580048017 0x2c3a04005802e 0x1c58d801f001f 0x8c01080190006) (w 0x5c00281db002a 0x32400480468023 0x1e7c3de8813101a 0x2c6c250801f0022)))) (q (q (q (w 0x8400c8003000e 0x140ed80150046 0x2bac0cd4005802e 0x63c5bf8b751826) (w 0x1a3a003c00d002e 0x1c001801f0036 0x5c0ed8023000a 0x2c073853e800f)) (q (w 0x19c010801901fe 0x2c6c002801f0d1e 0x1c00a8a450006 0x2600b81db0046) (w 0x14f40b48be315c5 0x62c4b98bb9066a 0x201a005c017001a 0x3c3cf874719fe))) (w 0x27c03a80071636 0x405980190006 0x2c346801703b6 0x2801f0012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h16 h31 h39 h48 h55 h59 h61 h64 h79 h94 h95 h97 h103 h112 h117 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570229 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4035,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1012 82),(R u48 (R u39 Z2019 39) 48),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z308,Z4154,Z308,Z308⟩,Z1222,Z2233,Z3553⟩,⟨Z534,Z1413,(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z1751 39),(R (R Z2909 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4058,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),Z2080,(R (R Z3228 u94 94) u125 125)⟩,⟨Z383,Z1247,Z2276,Z3615⟩,⟨Z595,Z1444,Z2653,Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),Z2948,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z174,Z4081,Z174,Z174⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3403⟩,⟨(R u1 Z421 1),(R u18 Z1302 18),(R u48 Z2330 48),Z3680⟩,⟨Z632,Z1501,Z2694,Z3896⟩,⟨Z934,(R u39 Z1854 39),Z3013,Z3985⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4126,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1189,Z2174,Z3489⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),Z2375,Z3760⟩,⟨Z681,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u117 Z2783 117),Z3920⟩,⟨Z970,(R u98 Z1936 98),Z3087,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1026,(R u48 Z2028 48),(R u61 Z3182 61)⟩,⟨⟨(R u39 Z315 39),Z4162,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1226,(R u48 Z2241 48),Z3572⟩,⟨Z547,Z1426,Z2594,Z3823⟩,⟨Z814,(R u39 Z1765 39),(R u61 Z2918 61),Z3947⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4063,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),Z2096,Z3321⟩,⟨Z396,Z1262,(R u61 Z2293 61),Z3619⟩,⟨Z612,(R u61 Z1457 61),Z2665,Z3863⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R Z2963 u125 125),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,Z1161,(R u34 Z2135 34),Z3437⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),(R u48 Z2341 48),Z3688⟩,⟨Z650,Z1512,(R u117 Z2733 117),Z3902⟩,⟨Z940,(R u117 Z1886 117),(R u127 (R u123 Z3049 123) 127),Z3995⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3496⟩,⟨(R Z510 u66 66),Z1395,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3764⟩,⟨Z698,(R u34 (R u1 Z1663 1) 34),Z2794,Z3924⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),(R (R Z3094 u59 59) u64 64),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1053 117),(R (R Z2059 u103 103) u112 112),(R u61 Z3187 61)⟩,⟨⟨(R u39 Z320 39),Z4166,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1230,Z2253,Z3578⟩,⟨(R Z561 u79 79),Z1432,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1793 u97 97) u103 103),(R u61 Z2930 61),Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),Z2109,Z3328⟩,⟨Z402,Z1274,Z2309,Z3635⟩,⟨Z616,(R Z1468 u31 31),Z2679,Z3868⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2978,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3452⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),(R u48 Z2345 48),Z3719⟩,⟨Z654,Z1516,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3908⟩,⟨Z951,(R u34 Z1906 34),(R u127 (R u123 Z3056 123) 127),Z4005⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4145,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1211,(R u123 Z2212 123),Z3521⟩,⟨Z518,Z1400,Z2488,Z3773⟩,⟨Z706,(R u34 Z1723 34),(R (R Z2880 u55 55) u64 64),Z3930⟩,⟨(R u82 Z997 82),(R u39 Z1959 39),(R u123 Z3101 123),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4051,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u117 Z1064 117),Z2065,(R (R Z3224 u125 125) u128 128)⟩,⟨Z353,Z1234,Z2265,Z3596⟩,⟨(R Z588 u16 16),Z1438,(R u123 Z2640 123),Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R u123 Z2941 123),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2117,Z3339⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3661⟩,⟨Z620,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2690,Z3874⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2998,Z3981⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1184,(R u98 Z2160 98),Z3464⟩,⟨(R u65 Z450 65),Z1344,Z2363,Z3726⟩,⟨(R Z666 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2753,Z3916⟩,⟨Z965,(R u34 Z1917 34),(R u127 (R u123 Z3063 123) 127),Z4011⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4149,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,(R u48 Z2228 48),Z3539⟩,⟨Z525,Z1404,(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R Z721 u94 94),(R u98 Z1739 98),Z2898,Z3937⟩,⟨(R u82 Z1007 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4036,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1021,(R u48 (R u39 Z2020 39) 48),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u39 Z309 39),Z4155,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1223,(R u48 Z2235 48),Z3559⟩,⟨Z541,Z1421,(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u39 Z1752 39),(R (R Z2910 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),Z2085,Z3317⟩,⟨Z385,Z1248,(R u61 Z2282 61),Z3616⟩,⟨Z598,Z1447,Z2654,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R u123 Z2952 123),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z175,Z4083,Z175,Z175⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3420⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R u48 Z2331 48),Z3683⟩,⟨Z633,Z1502,Z2695,(R Z3897 u79 79)⟩,⟨Z935,(R u39 Z1856 39),Z3015,Z3986⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1190,(R (R Z2191 u47 47) u59 59),Z3491⟩,⟨Z497,(R u123 Z1371 123),(R Z2377 u112 112),Z3761⟩,⟨(R Z692 u16 16),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u117 Z2787 117),Z3921⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z3091,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u48 Z2031 48),(R u61 Z3183 61)⟩,⟨⟨(R u39 Z316 39),Z4163,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1227,(R u48 Z2242 48),Z3574⟩,⟨Z548,Z1427,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z815,Z1770,(R u61 Z2919 61),Z3950⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1089 18),Z2097,Z3324⟩,⟨Z399,Z1267,(R u61 Z2295 61),Z3620⟩,⟨Z613,(R u61 Z1465 61),Z2670,Z3864⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2965,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z186,Z4099,Z186,Z186⟩,(R Z1176 u95 95),(R u34 Z2137 34),Z3439⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),(R u48 Z2342 48),Z3704⟩,⟨Z651,Z1513,(R u117 Z2736 117),Z3903⟩,⟨Z948,(R u117 Z1898 117),(R u127 (R u123 Z3050 123) 127),Z3996⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4132,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1200,(R u123 Z2199 123),Z3500⟩,⟨Z512,Z1397,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3765⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),Z2799,Z3925⟩,⟨(R u18 Z984 18),(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4048,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,(R (R Z2061 u103 103) u112 112),Z3197⟩,⟨⟨Z329,Z4167,Z329,Z329⟩,Z1231,Z2257,Z3579⟩,⟨(R Z563 u79 79),Z1433,(R u123 Z2622 123),Z3831⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1795 u97 97) u103 103),(R u61 Z2931 61),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4071,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R Z2111 u97 97),Z3333⟩,⟨Z404,Z1280,Z2311,Z3639⟩,⟨Z617,Z1490,Z2680,Z3869⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2990,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4117,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3460⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2354,Z3721⟩,⟨Z663,Z1525,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3912⟩,⟨Z960,(R u34 Z1910 34),(R u127 (R u123 Z3057 123) 127),Z4006⟩⟩,⟨⟨⟨Z275,Z4146,Z275,Z275⟩,Z1212,(R Z2218 u111 111),Z3524⟩,⟨Z519,Z1401,(R Z2513 u53 53),Z3774⟩,⟨(R Z718 u94 94),(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u55 55) u64 64),Z3933⟩,⟨(R u82 Z998 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3112,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u117 Z1065 117),Z2067,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R Z377 u16 16),Z1235,Z2269,Z3602⟩,⟨(R Z590 u16 16),Z1439,(R Z2643 u119 119),Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R u123 Z2942 123),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z139,Z4076,Z139,Z139⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3351⟩,⟨(R u1 Z414 1),(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3665⟩,⟨Z621,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2691,Z3875⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z3003,Z3982⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1185,(R u98 Z2161 98),Z3465⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),Z2364,Z3745⟩,⟨Z671,(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2778 u53 53),Z3917⟩,⟨Z966,(R u34 Z1918 34),(R u123 Z3068 123),Z4012⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4150,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1216,(R u48 Z2229 48),Z3540⟩,⟨Z529,Z1406,(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R Z722 u94 94),(R u98 Z1742 98),Z2901,Z3938⟩,⟨(R u82 Z1008 82),Z2011,(R u63 (R u61 Z3127 61) 63),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4039,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R u39 Z2021 39),(R u61 (R Z3149 u53 53) 61)⟩,⟨⟨(R u39 Z310 39),Z4156,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1224,(R u48 Z2236 48),Z3560⟩,⟨Z542,Z1423,(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u39 Z1763 39),Z2912,Z3945⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),Z2089,Z3318⟩,⟨Z387,Z1251,(R u61 Z2284 61),Z3617⟩,⟨Z606,(R u61 Z1454 61),Z2655,Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),(R u123 Z2953 123),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z176,Z4091,Z176,Z176⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),Z3428⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R u48 Z2332 48),Z3684⟩,⟨Z634,Z1503,Z2697,Z3900⟩,⟨Z936,(R u39 Z1867 39),Z3016,Z3987⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4129,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1191,(R (R Z2193 u47 47) u59 59),Z3493⟩,⟨Z498,(R Z1388 u95 95),(R Z2381 u112 112),Z3762⟩,⟨(R Z694 u16 16),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u117 Z2788 117),Z3922⟩,⟨(R u18 Z973 18),(R u98 Z1942 98),(R (R Z3092 u59 59) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1048 u53 53),Z2053,(R u61 Z3184 61)⟩,⟨⟨Z317,Z4164,Z317,Z317⟩,Z1228,Z2247,Z3575⟩,⟨Z554,Z1428,(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨Z817,Z1781,Z2922,Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4065,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1093 18),Z2102,Z3325⟩,⟨Z400,Z1268,(R u61 Z2296 61),Z3632⟩,⟨Z614,(R u61 Z1466 61),Z2671,Z3865⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2966,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z187,Z4101,Z187,Z187⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3441⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R u48 Z2343 48),Z3706⟩,⟨Z652,Z1514,(R u117 Z2745 117),Z3904⟩,⟨Z949,(R (R Z1900 u97 97) u103 103),(R u127 (R u123 Z3051 123) 127),Z3997⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4141,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1202,(R u123 Z2204 123),Z3505⟩,⟨Z513,Z1398,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3769⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),Z2805,Z3926⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R u123 Z3099 123),Z4023⟩⟩⟩,⟨⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R u117 Z1058 117),(R (R Z2062 u103 103) u112 112),(R Z3203 u64 64)⟩,⟨Z332,Z1232,Z2258,Z3589⟩,⟨(R Z564 u79 79),Z1436,Z2624,Z3832⟩,⟨(R (R Z827 u79 79) u112 112),Z1799,Z2932,Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),(R Z2112 u97 97),Z3335⟩,⟨Z405,Z1285,Z2320,Z3641⟩,⟨Z618,(R (R Z1494 u94 94) u95 95),Z2681,Z3871⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2992,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4118,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3462⟩,⟨(R u65 Z447 65),(R Z1337 u94 94),Z2361,Z3722⟩,⟨Z664,Z1606,(R (R u117 Z2751 117) u125 125),Z3914⟩,⟨Z961,(R u34 Z1911 34),(R u127 (R u123 Z3061 123) 127),Z4009⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,Z1213,Z2223,Z3536⟩,⟨Z522,Z1402,(R u117 Z2525 117),Z3784⟩,⟨Z719,(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z3934⟩,⟨(R u82 Z999 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3113,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u117 Z1069 117),Z2068,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R Z378 u16 16),Z1236,(R Z2270 u112 112),Z3613⟩,⟨Z593,Z1440,Z2647,Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2946,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4077,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1126 u94 94),(R u34 Z2122 34),Z3395⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3668⟩,⟨Z622,(R (R Z1498 u94 94) u125 125),Z2692,Z3881⟩,⟨Z917,Z1850,Z3004,Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1186,(R u98 Z2163 98),Z3467⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),Z2365,Z3756⟩,⟨Z678,Z1649,(R u117 Z2781 117),Z3918⟩,⟨Z967,(R u34 Z1922 34),Z3071,Z4013⟩⟩,⟨⟨⟨Z300,Z4151,Z300,Z300⟩,Z1217,(R u48 Z2230 48),Z3542⟩,⟨Z530,Z1407,(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨(R Z723 u94 94),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),Z3939⟩,⟨(R u82 Z1009 82),(R u48 (R u39 Z2013 39) 48),(R u63 (R u61 Z3128 61) 63),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4040,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,(R u48 Z2025 48),Z3177⟩,⟨⟨Z314,Z4157,Z314,Z314⟩,Z1225,(R u48 Z2240 48),Z3561⟩,⟨Z546,Z1425,(R u98 (R u82 Z2587 82) 98),Z3817⟩,⟨(R (R Z750 u31 31) u47 47),(R u39 Z1764 39),(R u61 Z2917 61),Z3946⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),Z2091,Z3319⟩,⟨Z388,Z1260,(R u61 Z2286 61),Z3618⟩,⟨Z607,(R u61 Z1456 61),Z2656,Z3862⟩,⟨(R u18 Z894 18),(R u34 Z1815 34),Z2958,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z184,Z4095,Z184,Z184⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3434⟩,⟨Z429,(R u18 Z1308 18),(R u48 Z2333 48),Z3686⟩,⟨Z643,Z1508,Z2699,Z3901⟩,⟨Z938,(R Z1877 u53 53),(R u127 (R u123 Z3045 123) 127),Z3988⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1192,(R (R Z2195 u47 47) u59 59),Z3495⟩,⟨(R Z507 u66 66),Z1394,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3763⟩,⟨(R Z695 u16 16),(R (R Z1657 u95 95) u128 128),Z2793,Z3923⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R (R Z3093 u59 59) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z2056,(R u61 Z3185 61)⟩,⟨⟨(R u39 Z318 39),Z4165,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1229,Z2252,Z3577⟩,⟨Z558,Z1429,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z820,Z1782,(R u61 Z2929 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2103,Z3327⟩,⟨Z401,Z1273,Z2307,Z3633⟩,⟨Z615,(R u61 Z1467 61),Z2673,Z3866⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2968,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4114,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1178 u119 119),(R u98 Z2148 98),Z3445⟩,⟨(R u65 Z441 65),(R u82 Z1328 82),(R u48 Z2344 48),Z3716⟩,⟨Z653,Z1515,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3907⟩,⟨Z950,Z1905,(R u127 (R u123 Z3055 123) 127),Z3998⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1210,(R u123 Z2210 123),Z3517⟩,⟨Z517,Z1399,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3771⟩,⟨Z704,(R u34 (R u1 Z1669 1) 34),Z2859,Z3929⟩,⟨(R u18 Z986 18),(R u98 Z1950 98),(R u123 Z3100 123),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4050,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,Z2064,Z3220⟩,⟨(R (R Z352 u79 79) u103 103),Z1233,Z2259,Z3591⟩,⟨Z565,Z1437,(R u123 Z2635 123),Z3842⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R u123 Z2940 123),Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4073,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),(R Z2114 u97 97),Z3337⟩,⟨Z406,Z1288,(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨Z619,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2683,Z3872⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2997,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R u98 Z2157 98),Z3463⟩,⟨(R u65 Z449 65),Z1341,Z2362,Z3724⟩,⟨(R Z665 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3915⟩,⟨Z962,(R u34 Z1916 34),(R u127 (R u123 Z3062 123) 127),Z4010⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,Z1214,(R u48 Z2224 48),Z3538⟩,⟨Z524,Z1403,(R Z2538 u97 97),Z3787⟩,⟨(R Z720 u94 94),(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z3936⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3123 u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1070,Z2077,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z380,Z1239,(R Z2271 u112 112),Z3614⟩,⟨Z594,Z1442,Z2652,Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2947,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z172,Z4078,Z172,Z172⟩,Z1129,(R u34 Z2125 34),Z3397⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),Z2329,Z3670⟩,⟨Z630,(R (R Z1499 u95 95) u125 125),Z2693,Z3895⟩,⟨Z922,Z1852,Z3010,Z3984⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4125,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1187,Z2170,Z3488⟩,⟨(R Z483 u2 2),(R (R Z1366 u31 31) u59 59),Z2374,Z3758⟩,⟨Z680,(R (R Z1653 u94 94) u95 95),(R u117 Z2782 117),(R Z3919 u79 79)⟩,⟨Z969,(R u98 Z1932 98),Z3086,Z4014⟩⟩,⟨⟨⟨Z302,Z4152,Z302,Z302⟩,Z1218,Z2231,Z3543⟩,⟨Z531,Z1412,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨Z735,Z1746,(R (R Z2907 u119 119) u128 128),(R Z3940 u79 79)⟩,⟨(R u82 Z1011 82),(R u48 (R u39 Z2016 39) 48),(R u63 (R u61 Z3136 61) 63),Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
