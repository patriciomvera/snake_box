import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241279082) (lf 155655) (lf 155655)) (lf 352291) (lf 14564270217) (lf 3490065)) (node (lf 17043571204103) (lf 11879686315) (lf 1089988771796639890) (lf 3318163)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 193520221224992) (lf 136349643374616)) (node (lf 10671579283) (lf 12550815898) (lf 134706483585203) (lf 12214362166))) (node (node (lf 4764852231) (lf 1026919682631073954) (lf 15906480331) (lf 3309863)) (node (lf 113811198713999) (lf 96218744414351) (lf 14832803989) (lf 3457393)) (node (lf 47832447049751) (lf 16443154581) (lf 1612345848116297798) (lf 100066161770526)) (node (lf 990879889489084556) (lf 12953518240) (lf 2039991) (lf 126456320278586))) (node (node (lf 110510650499207) (lf 1384489) (lf 936862535504150670) (lf 3350935)) (node (lf 114908697059469) (lf 62126769446953) (lf 66526426882073) (lf 3383707)) (node (lf 7896026205551422750854) (lf 35737953558553) (lf 9150634525732254580904) (lf 12215148598)) (node (lf 1318945) (lf 1630279) (lf 16712114393) (lf 14362001475))) (node (node (lf 10403045515) (lf 8560118009301034123400) (lf 132505178595533) (lf 3342667)) (node (lf 3422773267) (lf 132503030800529) (lf 14832722075) (lf 136349106503696)) (node (lf 1269787) (lf 136901614280857) (lf 1657386792527921200) (lf 16644333688)) (node (lf 4362346513) (lf 5436416071) (lf 3195139) (lf 14362165334)))) (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 1466531) (lf 58829174300683) (lf 3522841)) (node (lf 25840603750411) (lf 15906250925) (lf 6241853525) (lf 3490145)) (node (lf 954862087250813074) (lf 3825639475) (lf 126459139874978) (lf 100066027552796)) (node (lf 12550627475) (lf 35738222026805) (lf 66528306159669) (lf 15369420854))) (node (node (lf 10134560903) (lf 56628003266567) (lf 14027432077) (lf 3457327)) (node (lf 96217938911367) (lf 96768768688270) (lf 1540279456911474710) (lf 3277173)) (node (lf 87421443301511) (lf 1396146674501828630) (lf 128108608413863) (lf 113260301500446)) (node (lf 1288047087694594070) (lf 614467) (lf 1892567) (lf 136351925076026))) (node (node (lf 110511187435657) (lf 3288670217) (lf 1712209) (lf 3506497)) (node (lf 6493974569610265067656) (lf 132503030849709) (lf 136903762043093) (lf 10939924496)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 7181459531) (lf 12886237248)) (node (lf 18144022437905) (lf 98531217785703672605851654) (lf 1121530463204868280) (lf 16241279043))) (node (node (lf 13624369291) (lf 102816082665643) (lf 132505178595473) (lf 3490127)) (node (lf 10403094675) (lf 8855301943827497320592) (lf 14765605018) (lf 95667712540696)) (node (lf 32437673615371) (lf 136901614182553) (lf 132507057660081) (lf 11677491246)) (node (lf 88521357598865) (lf 5436416009) (lf 3293443) (lf 868453)))) (node (node (node (lf 1335443) (lf 1417379) (lf 13893197963) (lf 3473695)) (node (lf 87420906365067) (lf 26941189316623) (lf 7852433429) (lf 3424615)) (node (lf 30238650343447) (lf 7852204085) (lf 893029) (lf 15369207836)) (node (lf 51129237069845) (lf 11658617006051033448476) (lf 16443662517) (lf 133053121708086))) (node (node (lf 11208351879) (lf 127005338443943) (lf 1695823) (lf 3309875)) (node (lf 6420178585566483398790) (lf 35737416622125) (lf 14430134471) (lf 3375481)) (node (lf 118207768879239) (lf 12416639155) (lf 66528037642343) (lf 126454441230366)) (node (lf 88521357615255) (lf 630851) (lf 2039929) (lf 12885729344))) (node (node (lf 1812045835) (lf 11879653543) (lf 5436465169) (lf 3195205)) (node (lf 7674638256168252850312) (lf 106114751783057) (lf 136903762043033) (lf 105562780467216)) (node (lf 119307280490633) (lf 101717107974297) (lf 62129722712141) (lf 15436374118)) (node (lf 2214846481) (lf 113812943986823) (lf 16443613405) (lf 126457662455886))) (node (node (lf 86321394720907) (lf 837765199746654370) (lf 47834460741651) (lf 3277139)) (node (lf 12013723795) (lf 63225878470707) (lf 6241820701) (lf 10201096216)) (node (lf 102815008792731) (lf 9150449853405433495704) (lf 132506722107568) (lf 15369355310)) (node (lf 106113677893785) (lf 14027399367) (lf 3482023) (lf 16242221170)))) (node (node (node (lf 1543577607) (lf 1876137) (lf 6241787981) (lf 3195173)) (node (lf 96216999387271) (lf 1360112928808026126) (lf 14832836821) (lf 3211625)) (node (lf 47830836371475) (lf 12148170901) (lf 1941733) (lf 136349911810076)) (node (lf 86322065875085) (lf 1441187618644951072) (lf 9150688575524852891828) (lf 113262180548666))) (node (node (lf 13356032135) (lf 127005875298439) (lf 1504245711217672206) (lf 3473719)) (node (lf 82209907429036952849072140) (lf 62125695688721) (lf 5973401685) (lf 3506553)) (node (lf 118208171532423) (lf 1515577) (lf 132506789404841) (lf 136350046027806)) (node (lf 87971601793174) (lf 1745097) (lf 1693419988130267192) (lf 131954281152576))) (node (node (lf 5033385995) (lf 11879653513) (lf 7583965257) (lf 3342661)) (node (lf 3422724115) (lf 132504104607917) (lf 1117012018962530456) (lf 126453501706256)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 15906480301) (lf 16107462768)) (node (lf 2214830097) (lf 118211393151111) (lf 1933532) (lf 136353267253326))) (node (node (lf 918828891648401546) (lf 1417261) (lf 14295916691) (lf 3473751)) (node (lf 14161436819) (lf 133603213615283) (lf 1810637) (lf 126454038577176)) (node (lf 102814874558603) (lf 3959840811) (lf 7852679251) (lf 133052584837166)) (node (lf 864779649745649816) (lf 14564335817) (lf 3227913) (lf 131956831289446))))) (node (node (node (node (node (lf 548871) (lf 16643981418) (lf 548871) (lf 548871)) (lf 417827) (lf 15638012041) (lf 3522833)) (node (lf 25840603766799) (lf 11611234445) (lf 1744981) (lf 3375457)) (node (lf 99516339658901) (lf 8929043885775664726162) (lf 193520221159456) (lf 86871887822876)) (node (lf 102815008776331) (lf 12550750362) (lf 16309182643) (lf 113261912113206))) (node (node (lf 2617434119) (lf 1368103) (lf 13758980237) (lf 3326247)) (node (lf 96217938911371) (lf 792729753094504590) (lf 16443416725) (lf 3482023)) (node (lf 47832446984199) (lf 1098979476296319124) (lf 1612345848116297766) (lf 102265185058846)) (node (lf 990878240020267148) (lf 12953452704) (lf 1990887) (lf 12483117114))) (node (node (lf 92919001325703) (lf 3288670247) (lf 114363102478478) (lf 3375425)) (node (lf 88520417992841) (lf 62126769446929) (lf 8120901717) (lf 83572547584016)) (node (lf 1253401) (lf 66524816023607) (lf 7315742819) (lf 12482723875)) (node (lf 18144022470681) (lf 56630687899719) (lf 16712114361) (lf 15435874371))) (node (node (lf 11476787339) (lf 1400875) (lf 114912858316945) (lf 3359055)) (node (lf 5570256915) (lf 132504104607889) (lf 14161633435) (lf 85772107743256)) (node (lf 17044376608787) (lf 106115288604825) (lf 1657386792527724592) (lf 100067235512366)) (node (lf 88521357631641) (lf 7047028807) (lf 3227907) (lf 131955757547606)))) (node (node (node (lf 1335431) (lf 1859747) (lf 12175328511995280900106) (lf 3244315)) (node (lf 43432789794827) (lf 15906218125) (lf 7852466261) (lf 3514795)) (node (lf 954862087519248530) (lf 4094074931) (lf 1089997568963535010) (lf 102265050841116)) (node (lf 12550627467) (lf 35738222026781) (lf 13724904574675183108148) (lf 126456051843126))) (node (node (lf 11208302727) (lf 88859811084653856798556166) (lf 15906611405) (lf 3506479)) (node (lf 113810124955783) (lf 96768768655502) (lf 1540279456911376406) (lf 3309941)) (node (lf 100615985504407) (lf 1396146674501730326) (lf 15503777959) (lf 117658348077086)) (node (lf 1288047087694594062) (lf 680003) (lf 1892535) (lf 12885450816))) (node (node (lf 110512261243017) (lf 7046832169) (lf 5436465229) (lf 3522881)) (node (lf 7674566190327676371080) (lf 106114751783081) (lf 119311441764505) (lf 95667175669776)) (node (lf 84122774184073) (lf 66524816023593) (lf 7181459499) (lf 13825064995)) (node (lf 35736342749209) (lf 98531217821732469624815622) (lf 942187) (lf 16643981379))) (node (node (lf 13624500363) (lf 96218878664843) (lf 132505178579089) (lf 3539279)) (node (lf 12013707411) (lf 8855301943827497287824) (lf 120960373571738) (lf 100065759117336)) (node (lf 10404224881745549475850) (lf 9150449853405433594024) (lf 132506990739664) (lf 113261375242286)) (node (lf 106113677910169) (lf 7047159881) (lf 3326211) (lf 1876074)))) (node (node (node (lf 89070240874630) (lf 1482915) (lf 113263389532298) (lf 3490079)) (node (lf 96216999387275) (lf 1360113478899417126) (lf 14832804051) (lf 3457383)) (node (lf 47830836387863) (lf 4094074901) (lf 958565) (lf 10469851164)) (node (lf 51129237069837) (lf 1581121) (lf 16712114389) (lf 136351656640566))) (node (node (lf 13355835527) (lf 100616656707719) (lf 1504246261309063238) (lf 3326259)) (node (lf 7600842263877932630150) (lf 35737416622121) (lf 14430134423) (lf 3424633)) (node (lf 100615985488019) (lf 12282388647) (lf 62129454243913) (lf 10604068894)) (node (lf 88521357615247) (lf 696397) (lf 66528306077753) (lf 15369502784))) (node (node (lf 1812062219) (lf 12416524455) (lf 62127843434513) (lf 3227973)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 136903762026649) (lf 9664225296)) (node (lf 119309428007061) (lf 106115288719529) (lf 62129722712109) (lf 868387)) (node (lf 4362346527) (lf 118210990497927) (lf 16376496348) (lf 13825294414))) (node (node (lf 95118293082253) (lf 783720904639398026) (lf 12470512450370236071954) (lf 3342675)) (node (lf 14161207443) (lf 92487031319405306755432466) (lf 6241755165) (lf 113259898847256)) (node (lf 10671595675) (lf 1531963) (lf 1085497268139327664) (lf 126455514972206)) (node (lf 106113677893777) (lf 14564270279) (lf 3514795) (lf 16643981413)))) (node (node (node (lf 2617319431) (lf 1482925) (lf 7315628109) (lf 3260709)) (node (lf 113809185431687) (lf 97318524510375) (lf 16443449557) (lf 3309929)) (node (lf 47832446984211) (lf 16443154611) (lf 2007269) (lf 10603487262)) (node (lf 720662262378037388) (lf 106115288670369) (lf 2040051) (lf 117660227125306))) (node (node (lf 7305658333200028598407) (lf 6715398561535624495238) (lf 114912858300559) (lf 3506487)) (node (lf 82209907429036952849072136) (lf 35737416605713) (lf 5973401673) (lf 3539321)) (node (lf 7896026205551489900690) (lf 35737953558581) (lf 136905372803273) (lf 11677319203)) (node (lf 87971601793166) (lf 1745101) (lf 1693419988130136120) (lf 133053792796736))) (node (node (lf 9597722763) (lf 15637815465) (lf 5436416017) (lf 3162439)) (node (lf 1812127763) (lf 132503030833297) (lf 1117012018962432152) (lf 9664544784)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 1080994217999302828) (lf 16241279011)) (node (lf 4362346525) (lf 127007486173319) (lf 16376496348) (lf 14362124374))) (node (node (lf 918828892453707914) (lf 4094009387) (lf 16309215443) (lf 3490135)) (node (lf 7748434236364146507923) (lf 102816619585683) (lf 1810589) (lf 10201415704)) (node (lf 10537361547) (lf 3959840795) (lf 7852679219) (lf 136351119769646)) (node (lf 864779649745649808) (lf 15638077641) (lf 3326217) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133057014022256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368227) (lf 8560262142083443769480) (lf 3424537)) (node (lf 43432789811215) (lf 15906218155) (lf 6241820755) (lf 3440993)) (node (lf 117108525703317) (lf 8929061901273685835922) (lf 193519952724000) (lf 10940022812)) (node (lf 10671579275) (lf 102816283967642) (lf 1099011914909499570) (lf 117659958689846))) (node (node (lf 4764917767) (lf 56628003282983) (lf 14832771277) (lf 3359023)) (node (lf 113810124955787) (lf 96768768688294) (lf 1761367) (lf 3506545)) (node (lf 87421443301523) (lf 1499191) (lf 1612345848116068390) (lf 105563719991326)) (node (lf 990879889489035404) (lf 106115221553312) (lf 1990871) (lf 131953878499386))) (node (node (lf 110511187370119) (lf 3825541159) (lf 114363102445710) (lf 3440961)) (node (lf 114910844559503) (lf 106114751783085) (lf 8120901705) (lf 85771570872336)) (node (lf 48929945346057) (lf 66524279136297) (lf 7315742795) (lf 12483584058)) (node (lf 35736342749213) (lf 56630687948871) (lf 136905641238713) (lf 868419))) (node (node (lf 13624270987) (lf 58827026571307) (lf 132505178595529) (lf 3440975)) (node (lf 5570453523) (lf 8855301943827497320616) (lf 14765670602) (lf 86871619387416)) (node (lf 17044376608779) (lf 136902151184553) (lf 1657386792259289136) (lf 102266258800686)) (node (lf 88521357631633) (lf 4899528713) (lf 3260675) (lf 133055269191766)))) (node (node (node (lf 1204363) (lf 10773348927599370633250) (lf 13893214411) (lf 3359007)) (node (lf 25840603750407) (lf 1062946280693907596) (lf 7852499029) (lf 3539297)) (node (lf 1237015) (lf 7852171315) (lf 133056209641634) (lf 105563585773596)) (node (lf 6862900449933387776138) (lf 35738221977629) (lf 16712114419) (lf 12214681654))) (node (node (lf 13355786375) (lf 100617059377319) (lf 14832738445) (lf 3522863)) (node (lf 113811198697607) (lf 96218677297294) (lf 1540278906820018198) (lf 3342709)) (node (lf 118208171548823) (lf 1396146124410372118) (lf 1044962122311188646) (lf 10604027934)) (node (lf 1288047087694561294) (lf 811075) (lf 1761463) (lf 113262583201856))) (node (node (lf 900812294115631238) (lf 7046897705) (lf 5436465225) (lf 3547567)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 136903762043081) (lf 100065222246416)) (node (lf 101715094462613) (lf 66524816023577) (lf 7181262891) (lf 14362001443)) (node (lf 2214846489) (lf 118211393167559) (lf 942139) (lf 117661569302606))) (node (node (lf 7453250302387237781643) (lf 102815948431499) (lf 132505178546321) (lf 3211601)) (node (lf 14161191059) (lf 8855301943827363070096) (lf 14094516378) (lf 102264782405656)) (node (lf 87421711769747) (lf 9150449853405433594008) (lf 132506990739632) (lf 117659421818926)) (node (lf 106113677910161) (lf 5973286921) (lf 3350935) (lf 16107044965)))) (node (node (node (lf 1105927) (lf 1417385) (lf 1679437) (lf 3522847)) (node (lf 113809185431691) (lf 1360113478899417102) (lf 16443416787) (lf 3506535)) (node (lf 47832447000599) (lf 7852236853) (lf 1876195) (lf 131951865233436)) (node (lf 51131384569877) (lf 1441187618913452064) (lf 16712114357) (lf 105565599039546))) (node (node (lf 11208417415) (lf 100617059360903) (lf 1504246261309063182) (lf 3359031)) (node (lf 1187857) (lf 35737416622097) (lf 972895731106496662) (lf 3449251)) (node (lf 118208171532435) (lf 12282388631) (lf 108807456308923179341512744) (lf 131951999451166)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 66527500640313) (lf 126456722931776))) (node (node (lf 5033287691) (lf 15637749927) (lf 7583965261) (lf 3260741)) (node (lf 1204243) (lf 132503030849681) (lf 136903761928345) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 16175177933) (lf 1335402)) (node (lf 35736342732825) (lf 127007083520135) (lf 1999084) (lf 131955220676686))) (node (node (lf 112710479126669) (lf 837764100167843978) (lf 14430150867) (lf 3359063)) (node (lf 12013756563) (lf 102816619602099) (lf 1567303803253391388) (lf 117657945423896)) (node (lf 102814874558611) (lf 4094124083) (lf 1990771) (lf 11677810734)) (node (lf 106113677861009) (lf 15638012103) (lf 3547567) (lf 16644874360)))) (node (node (node (lf 1543626759) (lf 1876141) (lf 14027432139) (lf 3309861)) (node (lf 96217938927759) (lf 97318524510351) (lf 14564368533) (lf 3285391)) (node (lf 30238650327047) (lf 12416622741) (lf 1892455) (lf 10940039198)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 2040039) (lf 12483076154))) (node (node (lf 9740205152083657170950) (lf 8486322024707362447522) (lf 113813078204559) (lf 3522871)) (node (lf 79724190736521) (lf 62126769446957) (lf 8120901719) (lf 3187075)) (node (lf 7896026202252887867526) (lf 66524279136309) (lf 136905372803241) (lf 11678277678)) (node (lf 87971601760398) (lf 1876181) (lf 1693419987324829752) (lf 136352327729216))) (node (node (lf 10403029131) (lf 15637881001) (lf 7583965201) (lf 3211591)) (node (lf 3422740499) (lf 106114751733905) (lf 14832787659) (lf 131951059927056)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 1974385) (lf 16241680498)) (node (lf 2214797329) (lf 1035945575462789254) (lf 3162371) (lf 15369683030))) (node (node (lf 918828892453732493) (lf 4094042157) (lf 14430134419) (lf 3539287)) (node (lf 29139004497941) (lf 133603213631667) (lf 193520221225040) (lf 131951596797976)) (node (lf 12550643867) (lf 102816351084699) (lf 16443662547) (lf 102266795671606)) (node (lf 864779649611399312) (lf 14027399305) (lf 3244301) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 1400995) (lf 1663051) (lf 3490073)) (node (lf 43433863553039) (lf 11879686285) (lf 7852433491) (lf 3473761)) (node (lf 954848893111279762) (lf 1482805) (lf 1585317652275527712) (lf 95667980976156)) (node (lf 12550660251) (lf 102816283967642) (lf 2007157) (lf 12214640694))) (node (node (lf 9597689991) (lf 56628540203047) (lf 15906513101) (lf 3440943)) (node (lf 113811198697611) (lf 792729753094504590) (lf 1540279456911474758) (lf 3539313)) (node (lf 118207768879251) (lf 1396146674501828646) (lf 1612345298024710182) (lf 10603749406)) (node (lf 1302559) (lf 581699) (lf 1990839) (lf 133053390143546))) (node (node (lf 92919001391241) (lf 2751782921) (lf 113813011087502) (lf 3473729)) (node (lf 97316510998665) (lf 97318524526737) (lf 8120901657) (lf 86871082516496)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 7315742763) (lf 12885426211)) (node (lf 2214846493) (lf 98530627489893313900199942) (lf 136905641107641) (lf 16107044931))) (node (node (lf 11476885643) (lf 58827026554891) (lf 114912858284177) (lf 3457359)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 14765670554) (lf 10939990040)) (node (lf 32437673631771) (lf 136902151184537) (lf 132507057856689) (lf 105564793733166)) (node (lf 106113677910173) (lf 7047094345) (lf 3285391) (lf 136353804124246)))) (node (node (node (lf 1335435) (lf 1384611) (lf 13758980235) (lf 3440927)) (node (lf 43433863667727) (lf 1433647) (lf 6241820693) (lf 3359079)) (node (lf 17044108140563) (lf 4094107701) (lf 860261) (lf 117658213859356)) (node (lf 1286173) (lf 35738221912093) (lf 16443662549) (lf 131953610063926))) (node (node (lf 10134610055) (lf 96218610196615) (lf 15906480269) (lf 3277107)) (node (lf 113811198828687) (lf 1450033) (lf 14564384979) (lf 3252619)) (node (lf 100615582834823) (lf 101717107957927) (lf 1908841) (lf 15369224222)) (node (lf 1288046537603203086) (lf 598083) (lf 1117025763931635894) (lf 117660629778496))) (node (node (lf 1138699) (lf 7046766601) (lf 7583965263) (lf 3178821)) (node (lf 7674638256168252850316) (lf 132503030849705) (lf 119311441666201) (lf 102264245534736)) (node (lf 101715094446217) (lf 106115288719541) (lf 1941613) (lf 14362632278)) (node (lf 35736342749201) (lf 127007486189767) (lf 876603) (lf 13825253454))) (node (node (lf 9887797121271134789642) (lf 102816082649227) (lf 1728595) (lf 3162451)) (node (lf 10403111059) (lf 1466419) (lf 1810525) (lf 105563317338136)) (node (lf 87421711769739) (lf 9150418326558640242840) (lf 132506990543024) (lf 11677769774)) (node (lf 88521223381137) (lf 7047028745) (lf 3449251) (lf 16241279077)))) (node (node (node (lf 1006706695) (lf 1482921) (lf 6241755211) (lf 3178789)) (node (lf 87420906365063) (lf 1360113478899384334) (lf 14295916693) (lf 3539303)) (node (lf 30238650327059) (lf 12416622771) (lf 1908965) (lf 133051376877596)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 16443416757) (lf 12482797626))) (node (node (lf 13355901063) (lf 127005338427527) (lf 1504246261309030414) (lf 3424567)) (node (lf 44533509398543) (lf 62126769446959) (lf 1777753) (lf 3473785)) (node (lf 100615985488007) (lf 828762948696850582) (lf 132506789404873) (lf 133051511095326)) (node (lf 720663361889681550) (lf 1679561) (lf 1693419988130267224) (lf 12885770304))) (node (node (lf 2885902347) (lf 12416589993) (lf 5436448785) (lf 3293509)) (node (lf 1812111379) (lf 106114751766673) (lf 1117012018962530504) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 16175177901) (lf 16107044899)) (node (lf 2214830105) (lf 127008023109831) (lf 1999068) (lf 133054732320846))) (node (node (lf 918820095555379338) (lf 837765199679471754) (lf 16309199059) (lf 3424599)) (node (lf 14161240211) (lf 102816485367955) (lf 1810645) (lf 15369175064)) (node (lf 10537361555) (lf 4094124059) (lf 7852679267) (lf 131953073193006)) (node (lf 725166411895472272) (lf 13490512009) (lf 3211529) (lf 15435907174)))) (node (node (node (lf 2617368583) (lf 1876149) (lf 14832738507) (lf 3326245)) (node (lf 113810124972175) (lf 97318524477583) (lf 16443482325) (lf 3375473)) (node (lf 47830836371463) (lf 16443187381) (lf 57731273252903) (lf 95668115193886)) (node (lf 990879889489084564) (lf 12953518256) (lf 2040023) (lf 15369453626))) (node (node (lf 84122371432583) (lf 8486322021408760414342) (lf 114363102478534) (lf 3277117)) (node (lf 97316511015053) (lf 35737416572945) (lf 5973401625) (lf 3219847)) (node (lf 7896026205551489900678) (lf 35737953558569) (lf 132506789159081) (lf 12214255651)) (node (lf 87421510402190) (lf 125358554317000) (lf 16712114409) (lf 13825065027))) (node (node (lf 13624254603) (lf 15637749897) (lf 101553901283135817486237712) (lf 3342663)) (node (lf 5570224147) (lf 132504104607913) (lf 14832787611) (lf 133050571571216)) (node (lf 7969822190145161560200) (lf 136902151184565) (lf 1657386792527921232) (lf 16643981347)) (node (lf 4362346521) (lf 1646665) (lf 3187075) (lf 126458199326806))) (node (node (lf 1171471) (lf 7315234829) (lf 16309182611) (lf 3244381)) (node (lf 46731190542357) (lf 133603213598867) (lf 1585317652275527712) (lf 133051108442136)) (node (lf 102815008776339) (lf 12550815914) (lf 16443662515) (lf 105565330604086)) (node (lf 319523) (lf 15638143177) (lf 3326221) (lf 16107044970))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x202e15c82c30ecd 0x202c36582b70da1 0x203622784329017 0x110a407c3f9077d) (w 0xa52408c44707e2 0x1b0434748138106 0x1836360860c8d1f 0x1ad431348158c86)) (q (w 0x20663608642902f 0x192a40dc0ef0701 0x20761cc864b8bea 0x184c1cc85f30c91) (w 0x208635a86b2903f 0x20962dc88238c8a 0x133c1df48278732 0x20a63608624899f))) (q (q (w 0x1acc415c6b50d09 0x16ec416c5050d67 0x20c60e98504905f 0x1a0a419c5310b6d) (w 0x20de0d688358c1a 0x1a0a41cc6c10d61 0x1a3c358483b8d82 0x1cd422e86c6907b)) (q (w 0x195c340861c907f 0x1a4a420c3b5041a 0x206431246938be2 0x206641c86348c4b) (w 0x20e6222841d101d 0xefa421c6c10d3d 0x16ea422c46308ce 0x17d430a48478d66)))) (q (q (q (w 0x180634586008c2b 0x89c14948498d4a 0x213615b83989097 0x213e31486a30c21) (w 0x111a428c1290379 0x18427448399072 0x14142da856490a7 0x190c341869f0732)) (q (w 0x82417f80128b6b 0x215e1a1832690ab 0x6b242cc84f0355 0xc0242dc1cd0222) (w 0xa142ea485d862e 0x21861ae822090bf 0x4a431c0af0375 0xce40af48658e9e))) (q (q (w 0x21a61ac815490cf 0x1924435c68b0d11 0x199a437c50310db 0x1a2c33446678d46) (w 0x17be2f786368cd3 0x4a351c8350a05 0x1d1400947498e92 0x21c60b6816f0e8b)) (q (w 0x21ce2ec82890745 0x13a2430c36310c1 0x133a43ac4f9081a 0x17c431444cb8996) (w 0x18a63238297099f 0x16ea43bc6c10c69 0x21dc32148799046 0x18ea43ec32b10f7))))) (q (q (q (q (w 0x184c195887f8be6 0x146428d85d29103 0x221635a86769107 0x222625588878c1e) (w 0x1ac433ac6c10ce9 0x22362f7860e9117 0x223e2b285f50d4d 0x21fe309887f0659)) (q (w 0x4a448c0ef0281 0x17d431647418e82 0x224e16283a28beb 0x1ebc3c283430fcd) (w 0x225e27c83be912b 0x1e1444cc4bd0f25 0x227633a86829137 0x140a309c5f30c25))) (q (q (w 0x4a2f9c5f30d12 0x179c317489f8306 0x8822f3c61b05e6 0xed2317c7dd0e9e) (w 0x8241bf48a18c9e 0x146c2ea48a3840e 0x228c43088a58a32 0x8342f6861e90c3)) (q (w 0x187e20884e88bdb 0x6e2451c0f309cd 0x22a60bf88a7824a 0xdfa3a7c74f113d) (w 0x1a0a44fc39f0502 0x6fa455c2971052 0x2943a448ad830e 0x22c605181be915f)))) (q (q (q (w 0x6fa457c8af0f59 0xb4c1cf48b3815e 0x22de3148396916b 0x1a0c360c6c10cc5) (w 0x22ee33386109173 0x1a4c33c48bd886e 0x18de40b8636917f 0xb641d14817852e)) (q (w 0x10fc03280b09183 0x22240d640b1888a 0x231620884e49187 0x4a463c81f0359) (w 0xc64085473d8e7a 0x232e13782a89193 0x233614b884f0359 0x15bc2b683fb0a81))) (q (q (w 0x234617a837e919f 0x234e1fc83ff0ae1 0x1dea46ac5f10d41 0x111246bc76d097a) (w 0x85c1b643db87b6 0x86c1b7436d86e2 0xad41cc4371842a 0x236e0be81f691b3)) (q (w 0xdaa46ec1e30371 0x104a46fc2150436 0x238627384ed083e 0x132c25a48e3815e) (w 0x13b4206843d11cb 0x111221ec47d024e 0x16943fd48e78892 0x168c3f248e98b52)))))) (q (q (q (q (q (w 0x23a647488eb8fbe 0x18ba476c3170701 0x1af42ee48ef84ae 0x834002861711e3) (w 0x23d6132826711e7 0x42a47bc4c70b75 0x167c3f2449d893a 0x16943f348f98b36)) (q (w 0x1f9247dc8f91012 0x1e4247ec7850b4e 0x23f647e85ad0b4a 0x23fe14a8625072d) (w 0x17762ef85dd0009 0x6ea2efc3f107b9 0xe7a480c17303ce 0x1112481c2730502))) (q (q (w 0x228c0df4905806e 0x20642de48a38302 0x177c22149078656 0xa0413a45df888e) (w 0xab2484c2ad0556 0x24264848205040e 0x242e1a083430e01 0x1d9a11ec2050479)) (q (w 0x139a486c7630686 0x11941df490f830e 0x244e1a385ba9223 0x149a47bc34711ed) (w 0x21ec42b4915844e 0xe6248cc399122f 0x1acc2de491b8686 0xae42b245078a0e)))) (q (q (q (w 0x14c42de491d88ba 0x198e4218662923f 0xaaa2f8c5f10c8d 0x17c435048438072) (w 0x1a86265815c8be3 0x1c92490c5870bad 0x16ac28549238686 0x13dc44b450b8b4e)) (q (w 0x217a492c4e5112f 0x1662493c21b0b32 0x21ec19449298936 0x12d2496c3951257) (w 0x175a093c4cb024e 0x249c139492f8636 0x24c60c484e6924f 0x12c41e688971189))) (q (q (w 0xaa2258c411088e 0x24ce2ec82850512 0xab249ac2510551 0x12cc276493780ce) (w 0x161c2ea4939837e 0xd1c0f586f49277 0x120249ec325112a 0xd4c1cf493f892a)) (q (w 0x250e23284449283 0x156a4a2c46703f9 0x153c2ec45698ad2 0x25260c38386928f) (w 0x19ba4a5c49f0bb1 0x2536327866f8d7a 0x141e22e85310a0d 0x1cf24a7c52f0a41))))) (q (q (q (q (w 0x21424a8c0ab015e 0xad436e48518156 0x254e14782b70eee 0x13b24aac3470f79) (w 0x1ad4348447b88f6 0xf5e1eb84468d23 0x10fa4abc499077d 0x2ac4574959879a)) (q (w 0x6040df48af8f5a 0x15bc12d854092b7 0x18dc14945418ad6 0x257e1f983be92bb) (w 0xba24b0c4c10b75 0xe1a174c2eb042a 0x161c2dc42eb85de 0x18b6447862c92c7))) (q (q (w 0x193a373c6e70025 0x193e1da800511e2 0x4a42ec85d0741 0x95c1b7420f841e) (w 0xefa447c3a30742 0x2440dd48f187f6 0x25764ae832c92cb 0x1412284c5150a11)) (q (w 0x1a2c352496788ba 0x25ae25f850092d3 0x25b63b180830d99 0x15ec2f3c5e70419) (w 0x221c254496f861a 0x9fc42049718352 0x25ce41a85009083 0x25d6276841f09cd)))) (q (q (q (w 0x104a4bbc1130351 0x25e627384e500d2 0x25ee194888d0359 0x25f618d85810b31) (w 0xe024bfc8790729 0x22742824981830e 0xe824c1c4ab113b 0x14bc2b8498583e2)) (q (w 0xd341cc85bd055e 0x262618d837e930f 0x6ac41ac8350a09 0x6a24c5c08508a2) (w 0x20b42de498d82ce 0xab2416c531098e 0x1842214935926a 0x7a40de498f80d2))) (q (q (w 0x1a264b486889323 0x14ce29984590abd 0x6d24b4c1730375 0x10ca0dac09103d2) (w 0xca24c9c5051172 0x26560d4888d911a 0x19de33b882b0a01 0x20ae25488870359)) (q (w 0x157a41ac8350351 0x22240d44997889e 0x71c38348898242 0x266e1aa83a09333) (w 0x6a232cc6590769 0x26660b0817d1332 0x18d6280883b0c69 0x77c4c1483b8652))))))) (q (q (q (q (q (q (w 0x1a2c33d499d822a 0x18f6326863c8cf7 0x267e2218033087d 0x26862af868909f9) (w 0xb7c2b8825d0749 0x19de33b84aa9347 0xf724d2c2df073d 0x158a4d3c43f133e)) (q (w 0x4840d449a9889e 0x195c34086aa9357 0x14824d6c3b50b16 0x221425449af8a62) (w 0x194c1da49b18d0a 0x195e32b83b48ca7 0x13f44d9c6b30b6d 0x17642ea84ef0b0e))) (q (q (w 0x10d445c8502936b 0x11cc4a683b4936f 0x26e60c584ec929b 0x174a4ddc1210651) (w 0x208c1ca49bd89ee 0x4843b149bf8b7a 0x270e07881b89383 0x6aa406c3c51019)) (q (w 0xd041cc49c5810a 0x21445e81aa938f 0x232607588c8917b 0x8ea284c20b0a11) (w 0x146c2cc423b840a 0x1436105850c8b33 0x9c2181c2090605 0x81c13a4271840e)))) (q (q (q (w 0x9ce103827284eb 0xc1211fc205047d 0x82418043058412 0x9de10382768603) (w 0x25422adc5190ab5 0x146c4944951814a 0x82e105850a9253 0x14d2285c51b12f9)) (q (w 0x144c2c545358a1e 0xf2e1d383ca8b17 0xbca205c3a90815 0xeac23942f38406) (w 0x8ae0ff822a88e7 0xf1a1e4c3a70791 0x14642b443c7874e 0x24f649e87e68ad3))) (q (q (w 0x2172481c2071205 0x144c4b7485d8412 0x23d610088f492df 0x2672493c207124d) (w 0x17a4002497d897e 0x17ae2f580048bd3 0x122f0c5e10009 0x179400245e38bc6)) (q (w 0x179630b820c800b 0x83230bc6190419 0x187410646198c36 0x186e32883b4841b) (w 0x18121dac6550769 0x1a2c30346058d6a 0x180e32686028c0f 0x196a304c64d0c11))))) (q (q (q (q (w 0x1afc2f0461d8d7a 0x185e35f86168bc3 0x17e230dc6bf0c35 0x1abc2f145f98d5e) (w 0x193635786528bc7 0x1862002c69d0009 0x1a741da46198d3a 0x17a634085e8876b)) (q (w 0x17ea328c6810cad 0x19042ff45fb8c82 0x188e32086228bff 0x17aa319c6410c65) (w 0x81400945eb8c82 0x84e1098012840b 0x4a103c2070025 0x84400942098412))) (q (q (w 0x190638e80128423 0x4a329c7510025 0x1d6400946558eba 0x196e38280128caf) (w 0x4a340c7610025 0x1b24009468b8eaa 0x2e00582208027 0x882007c00f0441)) (q (w 0x145428640118022 0x142e24a850a8443 0x25ba286c4270ad1 0x7444c545698406) (w 0x3c00582088d3b 0x1ad61c583948d5f 0x9ca35ec02f0279 0x3dc1c046bf80ce)))) (q (q (q (w 0x1c1632583968d93 0x12a2318c5e90c61 0x269a38ec5bb1116 0x15542a04751881a) (w 0x1d5645d81aa8a83 0x6ac38f47598872 0x47c08c85ea8ebb 0x23542b14761835a)) (q (w 0x22ee03182729117 0x16f24b7c24b0bd9 0x14bc411c3991046 0x262e2b7856b055e) (w 0x3c008800b0e79 0xd8c1ae82d9133b 0x269e3b883a10746 0x114c3aac7550869))) (q (q (w 0x11bc27349c9810a 0x273608989709397 0x175a38ec1150e39 0x45425449cf892a) (w 0x274e018820493a3 0x16ea38ec3470e39 0x275e35889d59242 0x1a6429a49d98cea)) (q (w 0x25c0de46178c2e 0x276e0c384e88d33 0x1cf24eec10d0379 0x175a4efc1850302) (w 0x58427349e18b26 0x101c0b084e893c7 0x279e2c985d293cb 0x27a6237840709c9)))))) (q (q (q (q (q (w 0x17c61cc85f10ac9 0x7343b3899b0dd1 0x1dc44ce499b83a6 0x1b2c17183a2933b) (w 0x7040ef81dd0ece 0x266e0e0899a93d7 0x26761b1835d1339 0x27b62b783fb0ad9)) (q (w 0xe624f7c32102b5 0xc442c549f1855e 0x10ca188c5b70b7a 0x17aa20bc419082e) (w 0x10dc2198055003a 0x12ac06f8472803b 0x269c3b349f3894e 0x1ba40e081db13eb))) (q (q (w 0x7433949f793d6 0x129c25580df08e6 0x19ce210841281bf 0x19404b80f30e79) (w 0x6ec27384e90372 0x76c1d0876693f3 0x19fc27a49fb8382 0x15420544f58c9a)) (q (w 0x1ba202ac4370866 0x75c4fd8767133a 0x21b4280440b83b6 0x13c2ee464d872a) (w 0x19fe26f85d8809f 0x17624fdc1870371 0x21844c249fd912e 0x15400e866093ff)))) (q (q (q (w 0x15618d8598803b 0x5840c389ab0e3d 0x280627083808cc3 0x1de63bc85cb0ee9) (w 0x1762501c6150351 0xe02502c4130842 0x13f2503c5d70b02 0x25cc4d54847908e)) (q (w 0x5840c3871f038e 0x26c64d885009413 0x174a505c5a30ef1 0x173c3ba4a0d8a9e) (w 0x1d8a508c765141f 0x1c7c0e385a71112 0x5840be81870e0e 0x28443b983c509ce))) (q (q (w 0x1db446b87791416 0x284e03582729423 0x37c25384871065 0x1a1436086751042) (w 0xf1422784fd0d06 0x285e0be8380942b 0xe0a50cc5910ba9 0x28762098a1b80d6)) (q (w 0x283c3b28a0909da 0x1d8c27c84fb0e0e 0x284427784310b4e 0x28263b688d70ef2) (w 0x10c42748a1b1409 0x1134045864e940b 0x14140d5841709e2 0x26640e381190a02))))) (q (q (q (q (w 0x1cf4383871f002a 0x5840c5817d030e 0x1dd42e78765140a 0x11fc39d87690ede) (w 0x19e4333867d0c2a 0x11bc25388850d0a 0x28243bc8773078a 0x105e3b68a0b11ae)) (q (w 0x1ddc27d89f70e0d 0x105c2778a150a02 0x11bc25388850d0a 0x282c3b983c51412) (w 0x1cec3b487790aea 0x105e46b876d0ef6 0x105c39dc5a50ef1 0x1dbe35181a8882f))) (q (q (w 0xca24ccc54f1369 0x5e41c149b585de 0x13a407b848093ef 0x28261e284a6940b) (w 0x1204364c0f90d91 0x283e20984e89417 0x25e4240800d01ee 0x57c073810a9423)) (q (w 0x17b435640e782ba 0x22e04588f2942b 0x27e60b981e513f1 0x1d9a50dc5550ba5) (w 0x102e20581db10e6 0x132626684c9077d 0x134e26a84d3077d 0x203a26ac9e31355)))) (q (q (q (w 0x1392407c499084a 0x5140d649e3940a 0x5dc2734a058176 0x287e2ca85d682ef) (w 0xdfc1c180f50605 0x73408989829443 0x28962d185089447 0x1392513c1110351)) (q (w 0xefa514c42b0842 0x61c1c14a2b884a 0x28be2ab85d4945b 0x105e20b859b0ef1) (w 0x28c604f81e50375 0x1b2c0b9809f0375 0x75c0ee871f0e0e 0x278a519c1c1039a))) (q (q (w 0x277c3ae4a35881a 0x129c23784ed02c2 0x110c4cf83c100fe 0x25439e475d887e) (w 0x12fc4e8473d8136 0x277e4f083be93a3 0xefa4f0c3bb1469 0xe024f3c89713ce)) (q (w 0x5943b04a3581e2 0xb40ad47618356 0xe0251bc3dd006e 0x6242768a3981f2) (w 0x28f634485629477 0x27e251fc89713bd 0x4944a84a4189f6 0x129c01283c892a3)))))))) (q (q (q (q (q (q (q (w 0x18c22140258952 0x291628585da9487 0xe82359c6b30a01 0xb042f64a4783ea) (w 0x292e1cc8a49857a 0x2432526c1210359 0x291a527c339148e 0x7cc1d0499d933a)) (q (w 0x294620f8956948f 0x71c38384fb02ed 0x1cf404f847f0e3e 0x294e07a84e68e7b) (w 0x6f438f899b1381 0x13b24cdc1c1021a 0x15aa4e0c47f0312 0x11844884a558842))) (q (q (w 0x256623289589223 0x295e2f280e10bb9 0x29661db83bb09ad 0x1d8c1a38a4f0dd1) (w 0x266c1e084aa949f 0x21ac280873d088a 0x16f435886b90cea 0x112422e86cb149e)) (q (w 0x1db42d384170ed6 0x1ddc29885a511ae 0x166c3bd85a30ee6 0x1cf44cc89a08e7b) (w 0x168c3b987770a62 0x166c3bd85a511ae 0x1dce2c785d68e7b 0x1dcc1df84610ea1)))) (q (q (q (w 0x217c1394461912e 0x1dde1c083830afe 0x11943ae84110cc2 0x185433a876508c2) (w 0x140434686830b9e 0x1db42d387630ee2 0x1dd42cd85a511ae 0x168c20b876b0e7a)) (q (w 0x7040f089f488c3 0x1c1a330c9eb0dd2 0x74c0ed871f1482 0x198436589a70ece) (w 0x11840e089eb0dd2 0x1aaa230c7790e7a 0x1a2428246618ca2 0x14122afc55f0e7b))) (q (q (w 0xf04473475d897a 0x1414473c07f0ee3 0x19d443581ad0956 0x1aec35886b90c2a) (w 0x11e623c84e69333 0x14120bbc47f02ed 0x15542ec499b9366 0x8ee128823a9343)) (q (w 0x175a4d3c3bb0ab5 0x26624d9c46109de 0x240c1bf49998242 0x26642dd8339121a) (w 0x173c3b281870e3e 0x15fc3b188c509ce 0x118427785a70afa 0x1db43ba84170ed6))))) (q (q (q (q (w 0x16343bd85870e76 0x15923b2c7791366 0x1dee22e89670d12 0x1cec3b2859b11ad) (w 0x25440dc473b8ef2 0x1d9c38f81731202 0x1ba40e081e103a2 0x5b40db47659466)) (q (w 0x1d9c439899c8ef3 0x7044fc871f03a6 0x102e0e0840a8e3f 0x1dac519871f0dd1) (w 0x1cec2058707082e 0x1b2a374c46109de 0x102c38386e90eca 0x118427784170ed6))) (q (q (w 0x21541c0440b8e76 0x4ce09981b8882f 0x175a230c11112f5 0x10ac2b546cb8b22) (w 0x3e424046e9877e 0x1c7e14485d48e0f 0xe7a39dc31f0ba9 0x28f44b34765855e)) (q (w 0x108c03c476788ba 0x235e13783828ed7 0x1e4a480c16d0e81 0x138c2234903869a) (w 0x24060b7890089c7 0x832486c1d90e11 0x13b24a8c2b10566 0x3c3a04999830e)))) (q (q (q (w 0xe0a4cec7890022 0xa7c11d49b382fa 0x2c4ce423b8062 0x27ae04c82aa853f) (w 0x111a4fac1fb02a9 0x8fc15649f9814e 0xe41564a33926a 0x230e08988c2947b)) (q (w 0x1402520c0af0889 0x16142d74a4f89de 0x28542c54a5b8a12 0x22e645c8434942b) (w 0x136626c83b909b5 0x139a188c6610621 0x136e27d817d140e 0x1c8214fc789053d))) (q (q (w 0x21444804661839a 0x1c2439086eb1462 0x7040ed81d303be 0x29764808a3090a3) (w 0x297e16e83630749 0xe8c1ae82d71339 0x1baa4ceca5f0742 0x2974390899d039a)) (q (w 0x2676428877f0382 0x6f409281850e81 0x1bac390809f0376 0x267438481d7038e) (w 0xd741d0499d8382 0x298616b83a294bb 0x1e2452f8a5d0016 0x2674428877f0382)))))) (q (q (q (q (q (w 0x1c240b98a3090a3 0x1bac0e681d70e42 0xbfc1c0485190a2 0x111420f895e933b) (w 0x5d40cf441f8886 0x298e05082aa92bf 0x208e15b85311045 0x1492532c52b047d)) (q (w 0x14c441ec5bd107a 0x29a614485d894cf 0x1d0211fc255047d 0xe9212ac09b012a) (w 0x3d41bf43a583da 0xd8c14f4a6b8706 0xf3c1df4a6d86ba 0x12542cc4a6f90ea))) (q (q (w 0x1aac2c54a718afa 0x7643814a73861a 0x29de44b84e694eb 0xc0a53cc465087d) (w 0xbc1044a7b8636 0xb244674a7d81e2 0x18b414b4a7f842a 0x256e09a895a8c5b)) (q (w 0x82243ec87d0731 0x124c5154a8181e2 0x2a0e1f884ed09d2 0x242615680671211) (w 0xab213dc27b11e5 0x21f2542c207040a 0x205c196487d8682 0x4d609a81b8902f)))) (q (q (q (w 0x2a0e2238a830885 0x682543c1850375 0x8944794a8989f6 0x98c17542298452) (w 0x1752175c293065a 0x271a545c3030636 0xb641cf49c7856e 0x190c43b8326951b)) (q (w 0x2a4624084ec951f 0x2a4e0c080f3037d 0x2a560b984fb09d1 0x26e4240849309d1) (w 0x1c006813c9373 0x1754144855a827b 0xf444a14a97873e 0xefc23b8a769287))) (q (q (w 0x13dc4e78a769533 0x2ac1ed49cf8772 0xf761f983dc9537 0x1b1a54ec53b0ad5) (w 0x1b5254fc087011e 0x2a7e54f87290106 0x157a550c3c5086d 0x22e4282455f889e)) (q (w 0x48425448b9889e 0x1c940e886d09547 0x2a9e08888c6954b 0x1eea554c12112f5) (w 0x1952555c6df05a2 0x2ab63f8800f0016 0x2abe2a784ef0bb1 0x2ac616582c50015))))) (q (q (q (q (w 0x2ace16582c50d5d 0x1e7c007800b0e89 0x4a405481bc956b 0x2ae60c088a6956f) (w 0x2c10382050549 0x1844e94205801e 0x2ad24e9c2a9054a 0x29ac4e94ab58022)) (q (w 0x81600882049577 0x9a455dcabb0705 0x175424f8598957b 0x2a43a44abf8bb2) (w 0x4940bf81be9583 0x2b060518ac082ff 0xaac13580a9040d 0x16ea135c2c9054a))) (q (q (w 0xf143d74ac38d66 0x94c1524ac58f6a 0x7a434c4ac784ae 0x252e4a585989593) (w 0x175a565c85f050a 0x29fa566c50b09be 0x9a41c14a7f8aae 0x2b4618b837e959f)) (q (w 0x2b4e228845d0fa9 0x77456ac45d1059 0x10d6360843495af 0x6fa09ac16d0269) (w 0x2b6e09c8ad98152 0x81c23e88e312b5 0x238e137818715b6 0xe024adc4510a09)))) (q (q (q (w 0x2cc0df4adb8606 0x9b41c140b39502 0x2b7e4768ada95bb 0x6ec570c0630705) (w 0xc0c1c34ae38306 0x6ec53e838095cb 0x2b9e2c685d494fb 0x1ea574c3c50f05)) (q (w 0x10a606480d10852 0x55253ecae314f9 0x10c575c15d093a 0x10ac2ad4aed8252) (w 0xc7c577c5d70baa 0x296e2d18a5a95e3 0x267407b8a250b09 0x267657883a081ef))) (q (q (w 0x1d9a579c4df0b09 0x27aa57ac4c703ba 0xd415549eb845e 0x127c5154af7805e) (w 0xfb400d803c9457 0x2bee227850295f3 0x2b1c155806304e9 0x2b1e12b8253042a)) (q (w 0xadc2b0c5310ac1 0x251e4a3856295fb 0x2bfe282868711aa 0x28ae2ea8a2b0bb1) (w 0x17520c6c0690319 0x1afc4764b018b2a 0x166c2e587369607 0x172c3994b058e66))))))) (q (q (q (q (q (q (w 0xd941cf4b078e6e 0x2c2e44b85d69613 0x2072586c46d077d 0x5f42734b0f855e) (w 0x1c76260871c9623 0x2c4e3d484c10dd9 0x2c563c984c10dd5 0x2c5e25e84bf0e01)) (q (w 0x2c5c3f384c70de9 0x1bcc25f87cc9633 0x2c7625f86fa9637 0xa9258fc4bf0dfd) (w 0x1e2590c2ab00c6 0x6942ec805d085e 0x45433b405d833e 0x289a03cc6fb163a))) (q (q (w 0x294421f41c38386 0x44c0d64677901e 0x1fc0e086fb0e66 0x1fdc28f8296944f) (w 0x117415c856500f2 0x1b6c3ba878d0b3a 0x289c0f680af0b42 0x1a1c2fa861511aa)) (q (w 0x7043ff85010d1a 0xbc440b407980fe 0x20043d18227022a 0x166c1c187f70f1a) (w 0x9cc3ba859d0b42 0x15c415782d905a6 0x12dc37d84ef00f2 0x20e403f841107fe)))) (q (q (q (w 0x10fc33b84e10932 0x13643f087eb101e 0x7f404f81f880f3 0x126441c807909f6) (w 0x28c46540798fd6 0xbc617b8380813f 0xe041c1826f1501 0x74c0f086c68cef)) (q (w 0x205e27789468eeb 0x1e3c465c44f0f05 0x289e02f807a928f 0x294616b82dd053d) (w 0x1e0a591c10302bd 0x13ec3844b25811e 0x2ca62cb83be964f 0x2c8a595c1731511))) (q (q (w 0x1d02596c4d306c2 0x82a597c1250252 0xa24286420b8a2a 0x145602f876a8a1b) (w 0x2a923b5c35514d9 0x7c452e47758eea 0x29b60fa8a5e94bb 0x2be2532c03914c9)) (q (w 0x4ac5974247848e 0x26f62c789bc8257 0x29ca357c0110d5d 0x119454e4a738af6) (w 0x2b260948ac8954b 0x288a53fc21d14fd 0x126420f4a23897e 0xef61de89ce883f))))) (q (q (q (q (w 0x2bb24cec21b1339 0x87c59649cf842e 0x1d461db875095db 0x8a23b9c4f70ee5) (w 0x2409f422983fe 0xbfc07b413b8276 0x4fe407841e81ef 0x156a20fc009139d)) (q (w 0x21c21b49cf850a 0xe7a57cc3c508a2 0x15fc02a437186e2 0x1e7e3cf8ab480ab) (w 0x8fa55ac0350379 0xe7a294c0390a52 0x2cbe1028b2d869e 0x15b2292c3c50a49))) (q (q (w 0x4ca2b6c5170a32 0x1ac2ef413382da 0x2cce0eb870c9663 0x250a59ac1e70741) (w 0x2b44824b378156 0x1fec29888089673 0x1fdc29888029677 0x2cfe0088a84967b)) (q (w 0xb141658ab1001e 0x295620e8a549683 0x1ea5a1c19703ed 0x1afc1c0442f885e) (w 0x2d1610d88d10d7f 0x28ba5a3c2df1281 0x155c2ec4b498b0e 0x155c4a58a2e9697)))) (q (q (q (w 0x1de03b828c9297 0xa36151832f06fd 0x1aba197c8490175 0xa6c1cf484985ea) (w 0x186431f429b91a2 0x2b442184468c33 0xd94165839e8c7f 0x2d3658a87849087)) (q (w 0x17aa5a7c5310b71 0x13a25a8c16502c6 0x86c5784b5382fa 0x2afc4d3859895e3) (w 0x28a42ad49a795de 0x269c1448abe96ab 0x2d6615c86c696af 0x37a5adc3c50e51))) (q (q (w 0x45448340df878a 0x1b9a483c3470982 0x2c37b800f0022 0x2c34546f78dee) (w 0x2d763f58011001e 0x81a5afc26914d5 0x1e0a5b0c0110016 0x1f4a5b1c7d1044e)) (q (w 0x15ba5b2c7990b9e 0x173c5ae4b679456 0x41c1918b698f3e 0x172c3d34107860a) (w 0x1e603c85cf060b 0x3419180ed11c2 0x1e405943238302 0x3400881810646)))))) (q (q (q (q (q (w 0x1e624c81070012 0x9cc006806b1521 0x7dc03c8a2d030e 0x13ec24c83bf07e6) (w 0x167c2d084d30bae 0x15542b385c90b36 0x22d41d085d50a32 0xe7c16c82e3134a)) (q (w 0x2ab42e58b5c80f3 0x146c2c685950022 0xe7c16c89a500f2 0x2ce2e6879e80f3) (w 0x41e2e785cd1001 0x41e08383050f45 0x81c1bf85cf0f3d 0x1abc008800b16ba))) (q (q (w 0xd7c28c8557001e 0x170c2ea807906ca 0x3e4470407980f2 0x1de13b8076860b) (w 0x9de2e685cb0f45 0xc8e09081110de9 0x1e122e6c4fb03ed 0xc8e19186eb0226)) (q (w 0x23323cfc0111559 0x2a4604187a7844e 0x2ab63c982270ff9 0x20da5b5c4690ae1) (w 0x10e25b6cafb011e 0x4841954b6f811e 0x2dce0f683a296e3 0x6e25bac2630525)))) (q (q (q (w 0xadc1cb4b77805e 0x2dee04788cc96f3 0x2df615a8083118d 0x1ee2319c6330d59) (w 0xe8a405c9531016 0x24ac4e3495385a2 0x8bc155492b8682 0x2e06041872a96ff)) (q (w 0x2e0e0dd816f10c9 0x5c453eca7d0371 0x2e1e52486ac970b 0x229a5c4c17510c9) (w 0x11fc49848a782da 0x2e3604d83da9717 0x267a5c7c09d0375 0x5bc4b24b919222))) (q (q (w 0x2e4e208844292cb 0xb243174b95812a 0x4943bc4b97859e 0x2e661b1862e8ef3) (w 0x18ba5cdc1f10745 0x2e6c52e82cb058a 0x2e762cd88949737 0x22d25cfc11d0bb9)) (q (w 0x2abc2814ba1862e 0x23544358aaf8ac6 0x1f825d1c6470c92 0x8fa5d2c79b0b9e) (w 0x16342eb423f8062 0x2ea618f85d6974f 0x1f925b3c9ed16cd 0x10ac1df4bab8b36))))) (q (q (q (q (w 0x2daa5d6c56f11a6 0x45c5cf4baf85c6 0x2ec62c98910973f 0x1b5a354c6a90b15) (w 0x2242f44bb396e6 0xc8c3954bb5811a 0x2eb624c8bac976f 0x2c32427c84f0529)) (q (w 0xb6c3174b0d88d6 0x2bdc4324bb985c2 0x16f4245858a9777 0x11b42b8448b8b72) (w 0x1654577446d8a6e 0x2efe2c8862e977b 0x1c225e0c3430729 0x18c41794bc38686))) (q (q (w 0x246e15a891a8c63 0x27da41bc8370a09 0x182c0b549f784de 0x2b4155416b8bc6) (w 0x182e04188cc8bc7 0x2f161d383ab0959 0x88c14882ab0815 0x18c2148c2af00fe)) (q (w 0x2932101c20301c2 0xafc1cc4631909e 0x26aa5e4c33f178f 0xe425e5c121111a) (w 0x186618583918c32 0x24525e6c0490199 0x19d45514915878a 0x2f4605682ac979f)))) (q (q (q (w 0x2b4c36a844f0db9 0x2b4e17085708dab 0xb1e13482c70551 0x1c825e9c075077d) (w 0x240c3754b25964a 0x255437749039216 0x454372490b9216 0x6b24aac4a50646)) (q (w 0x3c5b04bd5811e 0xd241c7820c96c3 0xadc42683970696 0xb6c17086ae97af) (w 0x2f6e186820297b3 0x2f763e985cb0fad 0x1e7a35fc6bf06fd 0x2d742e5879f8fe2))) (q (q (w 0xadc2278afe97bf 0x1b841a186cc95ff 0x222e445861097c3 0x26a2339c06b0ce5) (w 0x172c3dd4be3856e 0x19542e5868a97cb 0x1fae2e587ea97cf 0x1fee3fd85cb0fed)) (q (w 0x3a607484a30215 0x21325f4c4a31191 0x56a436cafb10da 0x9cc1c14beb8096) (w 0x13cc278865897db 0x2fc61c6839497df 0x18de14c863710ad 0x1f825f9c4ef0a05))))))))) (q (q (q (q (q (q (q (q (w 0xd0c3264bf58b96 0x143c2db464d897a 0x17e42fe45138a26 0x17f643d8b708bf3) (w 0x134c23180750195 0x21ee1c785e488c7 0x2fde0e985fd0731 0x6820bcc1791711)) (q (w 0x15c0b54b8980e6 0x257e080895e97f3 0x293a5fdc103033d 0x14fc5b54bfd90d6) (w 0xc2c1014bff85c2 0x300e03880ca9803 0x3016360867501bd 0x16f2292c2270a49))) (q (q (w 0x55a603c343097a 0xe02604c4990942 0x203c0ce4c0b85f2 0x1c665e18718981b) (w 0x2f0e3c183430fb1 0x2bfe43684ef15fd 0x6d2607c33910d9 0x13ec2ec41b582de)) (q (w 0x304e0e3870c9823 0x2d825f2cbe50f6d 0x71c3854c158502 0x269c16f86ae982f) (w 0x2fd43f24c19914a 0x1ffc03c88029837 0x1ea42e78802983b 0x1ccc2e78722983f)))) (q (q (q (w 0x71c0e886c49843 0x308e10d8aee8d8b 0x1cd2612c6af0d7d 0x173c3c64b5996b2) (w 0x86c1734c278efa 0x29d43634c29842e 0x71c4c646c58d8a 0x17ce2f9862a94eb)) (q (w 0x86c615c59115dd 0x74c0e686ee985b 0x74c0ef86e4985f 0x30ce0b888ec9863) (w 0x30d60e681c70dc5 0x30d437281d70e05 0xe7c17181f6986b 0x173c3764c378742))) (q (q (w 0x30ee2e787a49873 0xdfa61ec3c50ff1 0x31063578c3f96c2 0x2812621c5310ef5) (w 0x1eda502c6150c06 0x2dca622c7950b9e 0x212461f4c4785ae 0x77436b4c3f914a)) (q (w 0x42394c498dea 0x7cc16b839c8003 0x30ee61d87fe9897 0x7da626c3c51185) (w 0xe7c16b82891822 0x86c4a54c118742 0x313e2d381069297 0x30da626c08f1899))))) (q (q (q (q (w 0xe045b0817d069e 0x1e44a5884906fe 0x2d144d34c37914a 0xdfa628c8a51092) (w 0xcc42ac8c53939e 0x314410d8c11157e 0x50c1478c370b42 0x2d82608cc4f0b4e)) (q (w 0x30de424837f168a 0x31463d085cf0fed 0x2c441c083bd0e0d 0x7dc383c17d09f6) (w 0xe7c1d082dd18ab 0x30441a98c4f0b4e 0x982608c143094a 0x7cc5304c578a7a))) (q (q (w 0x1f5c22886de98b3 0x23c227883698b7 0x2d1617a8b44906f 0x10d634184510869) (w 0x1e7a38fc71f15dd 0x7cc0cf40b38166 0x30442d68c1a83e7 0xa241734c118b4e)) (q (w 0x317618c815a85cf 0x1c4a48ec5311239 0xae43bd4c5f8b9e 0x216642c829498c3) (w 0x30da631c5cb0df5 0x2afa61bc8a5151a 0x30dc61482e70b42 0x313c1cf828f0b4e)))) (q (q (q (w 0x169c2d08b56986f 0xe7c61b821705be 0xb745a286f6986f 0xe8461b81f505ae) (w 0x313c608828f073e 0x169c2e586fe8def 0x304437b83550df6 0x2c7658e87e08def)) (q (w 0x1a62543c091150d 0x2940df4b45826e 0x10be145842e9823 0x202a074c32101d1) (w 0xc944aa480b851e 0x1de60f1877892ab 0x259261bc0791295 0x3c440d496583ca))) (q (q (w 0x206e2b688ce81e3 0xe0a467c1cf16f9 0x7245024b7d89c2 0xc4628983108393) (w 0x2eb214dc34f0535 0xeec507456d8ada 0x281647084810926 0x3062507c2811175)) (q (w 0xe0c1c0828105ea 0x16841cf86f7030e 0x31961428b60975b 0xd3c1ab8abf145a) (w 0x229437b8bad06a6 0x1bde2cc85d686af 0x2ca21abc357020d 0x87c44b85d71342)))))) (q (q (q (q (q (w 0x2eb614082729653 0xd5a1a7c34f0741 0x198c55043578b4e 0x2d6c39846638aca) (w 0xa1460c894096b7 0x22941c1838118ca 0x30e437d4941957e 0x30e63338aa09833)) (q (w 0xdfa589cb130f35 0x2f143e04c679092 0x1f8426086fa978b 0x31ae097833698d3) (w 0x844636c09903ed 0xa341c1818b02fa 0x31be1348b5f145a 0x1be23cdc4bd0f35))) (q (q (w 0x1b62638c7df0982 0x102a639c7f90572 0x6cc1464c7586ae 0xd4c55f894118ca) (w 0xa36452839f165a 0xe0414d81b1066d 0xb141658b571092 0x6c6452828d0736)) (q (w 0x310a146c2d118a9 0x194c3408013097a 0xa3409788650cae 0xb4415781b10382) (w 0xcdc07788d104de 0x2d5c1c0839b0536 0x31d416582c51092 0x31bc61f4013914a)))) (q (q (q (w 0xe7c596835506a6 0x2d5a009cc750026 0x16b400983a3069e 0xb4c53f8b2e8027) (w 0x169c00941b1968e 0x41c4528c750362 0x6c63cd87a88027 0x2c4c60f85cf18d1)) (q (w 0x16ac2d38012851b 0xa6e0e889668027 0x2d821a7c2dd0739 0x30c4392435384d2) (w 0x7743684355985e 0x1e540ef86ec8737 0x195e0f488a88ca7 0x7f23cdc09d1321))) (q (q (w 0x62c1c3409d813a 0x6241c048d184de 0x318c37f494185f6 0x1ac2d689b89627) (w 0x2cb62d38383001a 0xe0c1c082fb040d 0x62c596cb2d165f 0x6242d38be6968f)) (q (w 0x1fc2596cb2d168e 0x13bc4d847eb8fd6 0x13b427489b188de 0x1cf639e8564968f) (w 0x313a1cdc39b0ddd 0x304c3924b2d965a 0xc545c3848a96af 0x122e2dc83950732))))) (q (q (q (q (w 0x2e1e1048207070d 0x2d5c0ed81d30e05 0x304e27d84e696af 0x290a0d1c3190345) (w 0xd2c5e34a4380d6 0x15062a083be978f 0xe0c035800d1371 0x14fc2b84b2f965e)) (q (w 0x11d44884c2f9222 0x22c44598412987f 0xfcc1fb815a9163 0x2b1656287ac9887) (w 0x10fa597c5ad165d 0x2c3c3464c4f9222 0x1a403085de98ab 0x1a2c2e7874480d3))) (q (q (w 0x7840ef86c298c7 0x2e562348b9498df 0xaac156825706a5 0x30460c28c1098eb) (w 0x26e2542c0af1509 0x13924dcc00d0316 0x60423c4c77881e 0x6160c2861e88f3)) (q (w 0x187e1dd842113c5 0x145e28b85190ad5 0x13a219ac335070d 0x13a2207c40f0316) (w 0x18a263cc411131e 0x25e263dc84d056e 0x10444dc4c7798ee 0x25564aa8bb698fb)))) (q (q (q (w 0x29f25dbc2d916c1 0x4e434c4a7d830e 0x31fe09e81be8d33 0x2882640c26f1465) (w 0x3b40844c838b36 0x321605581be8213 0xc7408541398272 0x1dfa643c15702ba)) (q (w 0x74c3db4c899216 0x32360f086da9917 0x1bea647cc8b0e65 0x140a648c7b703be) (w 0x10d62288087086a 0x1a8e22886a31389 0x11b2649c8810351 0x113c39a4c9585aa))) (q (q (w 0xd242f24c978e52 0xe6e637839a9933 0x22da64dc9030731 0x89c3664c9d844e) (w 0x9a435746d98db2 0x27dc20b4c9f85f2 0xe0c64f83809943 0x1c40398272993f)) (q (w 0x32960f38b849947 0xdfa653c9650dcd 0x328442a8175040e 0x9bc103417593ee) (w 0x32861578aba93ef 0x1e3a5bac2af16e9 0x66a654c7f9044e 0x22045ea4cab829a))))))) (q (q (q (q (q (q (w 0x150e2a185609103 0x2642656c1111101 0x32841cc4991825a 0x32b61138cac9943) (w 0x22d41698abd10c1 0x2ede16f8bb6995f 0x2760dc809d037d 0x1c82658c2a90815)) (q (w 0x230a191c32312aa 0x221c2564955811e 0x12b61e284ac9967 0x32d601980270809) (w 0x1f343c18aa90e51 0x1cc4554878a996f 0x2aa43754cb98fbe 0xd7c1024cbb8dca))) (q (q (w 0x8fc154420586ca 0x1e9c3ef423f854a 0x1b5a152c72b0f0a 0xd7c51047a79702) (w 0x22941a94b81873e 0xe7c5848b8106be 0x2e0604281ac86a7 0x102a65ec0830359)) (q (w 0x20540d54cbf8f36 0x33062ab879e902b 0x110c1ed84110ca9 0x140c20d856287b7) (w 0x106e22a86830d3e 0xe62661c45d0175 0xd344634ba39746 0x213e42781ac998b)))) (q (q (q (w 0x1f5c663c3c10889 0x123c06b864e8faf 0x8c122827a891f 0xa5c14a80db00ae) (w 0x18542fa81ad0356 0x15c2f54245861e 0xa5c14a80db0046 0x18344148bd50356)) (q (w 0x192c46c4057811e 0x9ee28286df0d1a 0x192c1cc8245072d 0x51c06b81a8848b) (w 0x5b432a40d7821e 0x43e0da8ac90372 0x6d604b80910ca9 0x1b7a2f5cb0d0195))) (q (q (w 0x76c38b81e1021e 0x74c39b81df0dfe 0x4142f5410f8382 0x259432a45eb8296) (w 0x1b7c08781250252 0x78439b86ff0e2e 0x43e0e981df03b6 0x43c3dd8ca5020d)) (q (w 0x4a409286548c9f 0x1bfc36f8a87024b 0x193c38b81d703b2 0xb743cf464f8382) (w 0x53408180c91896 0xd743cf414b8296 0xb5c16e815f194b 0x32c06481a5101e))))) (q (q (q (q (w 0x291a664c7f10296 0x1cc16e879f06ba 0xd8c6524ccb8e2e 0x332c666c39d194b) (w 0xbc0148cc900e6 0x1eec077817b0caa 0x332638b86df0dfe 0x1cc6528a470e2d)) (q (w 0x52c0cd4ccb8e2e 0x66a0a5c7171996 0x2fc16e879f0206 0x32ac6254ccb999a) (w 0x33240a58ccb00e6 0x71c37f86df0e2e 0x193c39b81cd03a2 0x52e08787bb0382))) (q (q (w 0x3294081834f0f3d 0x193e0cd8c59069f 0xd3c0aa80c70739 0x1c5c62c8ca50c9e) (w 0x1cdc0e881c70dbe 0x43c3dd81c10372 0x329452340c78296 0x71c36f871718b2)) (q (w 0x43e08787bb03a2 0x76436f81810369 0x1cdc0de81730e2e 0x52c0e080c7021e) (w 0x5b40da81bc818f 0x1cdc36f87170372 0x1bfc0e681dd03ae 0x31e0e0814b018e)))) (q (q (q (w 0x34a087c0951805 0x52e03a819d02a2 0x12020a8c11111f9 0x5b6588817d1472) (w 0x27520dac6150359 0x158a1a7c60f1042 0x1a9c24a844f141a 0xadc063808f048a)) (q (w 0x193e3f787c90eb6 0x1a1c46a8a0d17c5 0xbca4eac44f0a0a 0x175a179c58b0c66) (w 0x6e2319c49b0932 0x17bc5b84a0d83d6 0xae44094a478c1e 0x1fc63f88c669027))) (q (q (w 0x2f8e0c480f311c1 0x3a198c331070d 0xe1e1378acf126a 0x1202601c4e10881) (w 0x2c59f4a939526 0x17c2174b3f801e 0x2cc2633c443019a 0x9c413a8007014e)) (q (w 0x22ec0038b309957 0xd845b04b3184e6 0x2b445104cc986d2 0x14f412b85709997) (w 0x1722666c53d0b92 0x32d44a14ccf86c2 0x290c053806c996b 0x102a036c411131e)))))) (q (q (q (q (q (w 0x1ac4dc42ad855a 0x82c52d4cd184e6 0x4543bf420b8b0a 0x240c6444a5b8dde) (w 0x334e08581569913 0x25e22e2c5c50809 0x1ac5724cd58aaa 0x33441384ae5801a)) (q (w 0x3346510810684e3 0x4445185d11999 0x164c66648a38a2e 0x145c4a1800b077e) (w 0x110c20888a317ce 0x228e2cf87510b36 0x2bc668cb3119a1 0x167c2d0859b1146))) (q (q (w 0x225c23c48a38b3a 0x23b40834479877e 0x60423c853b0b92 0x1d442cd85170426) (w 0x228c2ca859d0b3e 0x2e4e0528b9288f3 0x165423c8b371615 0x11e65c985171146)) (q (w 0x28fa451caa513cd 0x279e28b859f0ea2 0x334251fcccd17bd 0x31e45f38011059e) (w 0x16842cf859b0a2e 0x28fa008c5710aae 0x155c2cd80110ba2 0x137427080fa8023)))) (q (q (q (w 0x3ec51d810681f7 0x263c20884ec81f7 0x4ec07d82130902 0xc5c18e83610bae) (w 0x32d400885950b92 0x11e44f383b90a76 0x167c3a888a30aae 0x145c2ce859b0b42)) (q (w 0x8742ab8a2a8023 0x229462040fb88ca 0xc742cd80b2863b 0x2c2a059c01101f6) (w 0x864488859308ca 0x2c2a059c0110166 0x1194059821f0b2a 0x146c5d840118022))) (q (q (w 0x3ee1648abc8167 0x2f7223cccd50ba5 0x21f228bc0110b36 0x1eb23a8c1110396) (w 0x44c254498f9786 0xb0c2b149e78982 0x2af6234856e947f 0x6aa585c5a71739)) (q (w 0xbc25c9c72b0f4e 0x2192178c86502f2 0x2ec656489650cae 0x1caa5efc1db0f5d) (w 0x75c0e6870f1866 0x7041d0835d0dea 0xb741d14be7974a 0x7045308be70c5e))))) (q (q (q (q (w 0x1caa5efcbdf17cf 0x77c0e986f51762 0x2e943d78bdf0e1e 0x1de45c14bdf97ce) (w 0x1c3c0e8872b0382 0x2f7c62486d703b2 0x18c1c18ba48ef3 0x229c3bc886500c2)) (q (w 0x76438781d10e56 0x7045ef8c490dae 0x1de60b88ba480c7 0x1cac0318129141a) (w 0x31240e887af0e1e 0x2f7c36b81e103b2 0x229e570886480c7 0x22a40dc81bb0252))) (q (q (w 0x1de63bc81e3174a 0x21a6021812f10d1 0x1862570c17d1749 0xd8c4c2461984fa) (w 0x1f8c5dc80d29707 0x171c18f836a97bf 0x207e40f81aa8b8f 0xe525f3c0c11819)) (q (w 0x231c30686430c32 0xce408681ad12f6 0x1d343ed815f02ae 0x63c1b9878500c6) (w 0x2e945c187af0482 0x2d4a30cc07f0e56 0x2c343f1886d09de 0x95c06987cd0eda)))) (q (q (q (w 0x25404980650672 0x504107815d00e2 0x2e0c3d780630fba 0x18640808105174a) (w 0x2f4a049c1ef008e 0x2f4e069886d880a 0x2f540d5811717f1 0x16d441482950c1a)) (q (w 0x112458687e3056e 0x95c12e87e717a6 0x1db43e6815d06d2 0x26404d802f0066) (w 0x18640828093002a 0x18c3ee87c10e9a 0x7bc0c783730f0a 0x2e945c187af008e))) (q (q (w 0x1962049c07f0e56 0x16ec321848d00ae 0x134c3f388950732 0x13bc3f18bb90296) (w 0x1124226844f0896 0x1a3435d85050a02 0x1f043a687db048a 0x85c0f780630fba)) (q (w 0x12dc5708b830f5e 0x55408284d680af 0x15c20a5c25d07fe 0x52c130815317ce) (w 0x315a0a9c04703de 0xadc3f1815306d2 0x1db43e68057055e 0x26404d802f0062)))))))) (q (q (q (q (q (q (q (w 0x2e0c3d780470fba 0x34a0a9c07f15c2 0x2c321ffc07508d6 0x11ae0f78be7020a) (w 0x16f408681b50d75 0x11ac2b8852f0296 0xffc26987e7112a 0x11c0f780630fba)) (q (w 0x12dc03f8ae11706 0x306a0a5c72b0126 0x14c40dac7df0b46 0x13bc0cf43ff8b7a) (w 0xffc35c886b0a02 0x134c08087e7112a 0x1f7402d8075041e 0x2b845c181ef00c6))) (q (q (w 0x1cac0498153096e 0x6820a5c14b0fc6 0x1f740a580d3101e 0x24c570804703de) (w 0x676080819c8297 0x140408784ef041e 0x91402b868d0f9a 0xb3405f80c50eda)) (q (w 0x12dc0a9814b055e 0x1d343ed807f0126 0x11c0f780630f82 0x1cac5708b830f5e) (w 0x2e344af820e80af 0x1f9c44a88230fbe 0x1f34038807509a6 0x112422784ef0196)))) (q (q (q (w 0x18c3ee85050a02 0x2e0c3d7804703de 0xb343b68057174a 0x225423187cc8127) (w 0x192c122884d011e 0x1d343ed80930d1a 0x7bc03187dd0f82 0x1cac5c187af008e)) (q (w 0xb343b682af00ae 0x22542cd8ada8127 0x1ebc5d28063109a 0x112443680ca817f) (w 0x2fc324886b0a0a 0x4140808141006e 0x1db4049815f02ba 0x1f74166825704b6))) (q (q (w 0x11c10b81ef00c6 0x24e02b8ae11706 0xce40af8101017d 0x3163d78063109a) (w 0x8bc01d814d04c1 0xefc10783fb07e2 0x80a087c1050202 0x14c00f83150af6)) (q (w 0x6b441783290656 0x4341ca87e7106a 0x57c0ab833906d2 0x1f04062840b021e) (w 0xdcc3c280630fba 0x18f430a864b042e 0x1ebc22488310d1a 0x67a062cba51706))))) (q (q (q (q (w 0x203c1fc83bf020a 0x3240388075018a 0x7bc3ee809301a2 0x15c3958ae1008e) (w 0x1f74407819e8127 0x2f5463a840a818b 0x57c0ab8253021a 0x1f343468615018a)) (q (w 0x2c342348831020a 0x1f8c5dc80d10892 0x7bc03187dd0126 0x2e0c3d78047042e) (w 0x15c3958ae1174a 0x14c1858a568127 0x6b4194832b003e 0x1dbc34686150c7a))) (q (q (w 0x9f40cf84ef0a06 0x5aa062c399072a 0xcac00f805301c2 0x21dc0d681a90652) (w 0x112406286430c1a 0xce412b810d01a2 0x1d343ed815f02ae 0xdcc3c280630f82)) (q (w 0x11c12081ef031e 0x2b845d28b830f5e 0x24c25b80570e56 0xefc1f8803a818b) (w 0x3240388075041e 0x7bc0a6825704a6 0x3860808105008e 0x324130807511e1)))) (q (q (q (w 0x190c3068bd4821f 0x1db442280bf0f9a 0x50401a810f059a 0x1f8c070815d021a) (w 0x7bc03187dd161a 0x2b840238b83042e 0x24c25b80570e56 0x2fe0628101020a)) (q (w 0x83c1df80370809 0x96c038807502ba 0x2fc06880cb04ae 0x12dc06281050202) (w 0x7bc3ee80570126 0x306a02bc779008e 0x15c5d287dd193e 0x2b74432409395c2))) (q (q (w 0x2e94039819b0202 0x34205fc1ef15c2 0x12dc407850118aa 0x1c417840c589de) (w 0x2b8431781030336 0x2fc5d2805703de 0x1cc476862e817f 0x15c0f78ae10336)) (q (w 0x225406240e1974a 0x38459189850f5e 0x10b4039862f15da 0x18c3ee819f0336) (w 0xfc0f78ae100ae 0x2db43e640e1817e 0x17ac27788450fc6 0x18bc03981a10196)))))) (q (q (q (q (q (w 0x43407081050206 0x2ec439580630fba 0x2b843b68ba500ae 0x2fc01f81ef0126) (w 0x1f3460787ae81c3 0x211416b815d0fc6 0x324277880f161a 0x18bc03981a10196)) (q (w 0x18c3ee81050206 0x3143d740c983de 0x1cc19c862f06ba 0x67c0cd815502ae) (w 0x2fc01f80e10192 0x1db402b80630fba 0x24e0f7809315c2 0xbc0bc8a350281))) (q (q (w 0x2fe0498ba51762 0x16f413e824b0721 0x192c4108399072a 0x1ebc280868d0d0a) (w 0xd7425b83390fce 0x55c0aa830715da 0x10b403980bd0c5e 0x1f6c0cf819b09de)) (q (w 0x63c1b980630e9a 0x24c5d2805703de 0x113c5ef40bd817e 0x2c343f140bf8892) (w 0x91415782b701a6 0x1f3405f85030d1a 0xfc04c809b0eda 0x1f743e0874d0fb6)))) (q (q (q (w 0x1ebc453807f00c6 0x1cc0d084ef18b2 0x41408081030c5e 0x1cac0498ae1017a) (w 0x2e940f780571762 0x1ce250810a80af 0x24e1dc83f919a5 0x2f613988bb18fd)) (q (w 0x2fe13482c51575 0x1cac191888d0385 0xdc2062c6f50f0a 0x19c14a8273055e) (w 0xdfc1c084cf04c6 0x11840d682ef0c22 0x18c37a8323068e 0x1db45d287e70f0a))) (q (q (w 0x151c40940c98e56 0x133c080c56301c3 0x40e15c861111aa 0x1bd443e810d1159) (w 0x41615b807f00c6 0x7a4564874f0375 0x2254426410f82fe 0x140c346859b0c96)) (q (w 0x219463e818509de 0x1f340c381bf0252 0x43c36b845d010e 0x18c1c9810502fe) (w 0x1fc3b68785044e 0x18f41754105974a 0x1a9c557410f8bea 0xae422e810f0d1a))))) (q (q (q (q (w 0x6ec08681ed0dae 0x1ebc0318187037e 0x1e141138ba5020a 0xf1a082c07f0eda) (w 0x152c2a385270a66 0x45c2f0865d0fc2 0x1a3c46a82930656 0x190c323882910ee)) (q (w 0x18c3e0874d109a 0x23c0468089044e 0x2fd45d5410f856e 0x1e143d7810f112a) (w 0x52e3b681050e56 0x1bd41a38bf511f5 0xe0a0a9c3a103ea 0x18e4267839f16ea))) (q (q (w 0x54c649832b02c2 0x52c1d081f50646 0x2e94082872b0f4e 0x1db43c2822700c6) (w 0x6ac0b28b9e820b 0x1f043a6872b054a 0x21920a5c78500c6 0x7a44548ac915c6)) (q (w 0x1c3c1c785e50296 0x18ac37a861300ae 0x22dc1a0833f0676 0x1ebc15b8c7b052e) (w 0x18c3a687db174a 0x1db43c282270a3a 0xc8c3b282a480af 0x15c1d081ed03ea)))) (q (q (q (w 0x4143b6851d00c6 0x93c1f7803c8297 0x180422e8cc30c5a 0x54e15c82970c56) (w 0x12240a985fb0cb1 0x140c00c83ef028a 0x106c66189670c5a 0x18c3e087db08ba)) (q (w 0x20a4315886b0c02 0x89c36b82b9052e 0x122442040198eda 0x140c05c824f07de) (w 0x330c4b3862d0ac6 0x21ac300845d0836 0xa5c414869f0c56 0xcb418481538572))) (q (q (w 0x189c2f780190656 0x52c36b82b9052e 0x1d343ed8227020a 0x1db43c280630f82) (w 0x41653e8ba48033 0x1f9c55f854f15e9 0x6600c81b48297 0x5e603184ef15f5)) (q (w 0x140a07cc0f90605 0x11745d1418588ba 0x6419c82b70dae 0xdb20cdc0630eda) (w 0x1f7c08281e90b3a 0x4160cd80190726 0xc9c13182ef1291 0x1e1408282270526))))))) (q (q (q (q (q (q (w 0x190c43b8829056e 0x1db400c8339109a 0x15a082cba500c6 0xce41c98785021e) (w 0x1cac475876d0032 0x15e5fa819b020a 0x41643081f514c1 0x18b2087cacb1995)) (q (w 0x1e9c29882b908ba 0xd9c08287e70dae 0x13bc58c85008337 0x21d44e785d915ce) (w 0x18ec0b0886b0706 0x22041958c930f9a 0x1f7c113819b0646 0x15743c280630b46))) (q (q (w 0x1ebc00c83390eda 0x306c0d38ba500ae 0x67e0f58a7c8337 0x1cac5d280570f5e) (w 0x2b5436b41b58336 0x223a120c06303da 0x168c3ef824115e2 0x1f9c37a83390aba)) (q (w 0xabc15c8bb2852b 0x2bd42a7873a854b 0x1f9c5b986d70296 0x30540c388ec8297) (w 0xa54665814b04ae 0x6d437a80190fba 0x2e940cd872b054a 0x52e3b680570f5e)))) (q (q (q (w 0xa041448ae71995 0xa565738c1a836b 0x18bc14a82851459 0x1cac0a5836506be) (w 0x2e9402b87af0336 0x31438740198032 0x52e1ae8b9880af 0x192c1ca830b0bcd)) (q (w 0xaf42b485b90d76 0x150c291419b8582 0x190c323868f11aa 0x1f9c298819b0732) (w 0x1d343ed80dd0b36 0x2bba06ec7e500c6 0x1f820cdc53112c6 0xc9c19587df01ba))) (q (q (w 0x9a40cd40dd86e6 0x1ac42ae8ca111f6 0x18c06e88770c86 0x113c28240dd8fbe) (w 0x168c58580dc8337 0x2e9400c87850fca 0x61206ecbf50f5e 0x327a14ac45d102e)) (q (w 0xa963ee8843030e 0x7ac37a893d0481 0x9061528a7d0fce 0xe8c449899d11dd) (w 0x2efc38f42a58742 0x2fc43042eb858a 0xe7a175c2eb073e 0x7dc17582cb06c6))))) (q (q (q (q (w 0x157412080b5054a 0x2c6448f40b5831e 0x327c35883650fce 0x324c195816110ee) (w 0x1cac0fa83390646 0xb445b98953073e 0x1f7c3ee878500c6 0x2e9400c87e50b46)) (q (w 0x20b2152c0dd17ea 0x210c1cf87e70672 0x327a175c0630596 0x2e6c37a82eb02fa) (w 0x1b5c22e80b50e1e 0x1f7c3ee8785054a 0x2e9400c87e50b46 0x139205ac0dd17ea))) (q (q (w 0x3140bc8367159a 0xbe4558839f0672 0x101c0be870f1836 0x2f4436b87cd1392) (w 0xdf407a88650132 0x2e9400c87dd05de 0x1a0c03080b50446 0x58403f81ab0c1a)) (q (w 0x2d3a062c0630e56 0x168c57787df0b0e 0xce410287e71836 0xdfc134829d073e) (w 0x6ac3078821018a 0x15743ee806300fe 0x1cac0b08ba50032 0xc8c50186ba818b)))) (q (q (q (w 0xe7c19c814b0b72 0x16442988b610596 0x166c57787e70b0e 0x1cac2ae87dd00c6) (w 0xdfc13485a30fbe 0xa8a06ec019174a 0xdf407a82f91566 0x2e9400c87dd01ba)) (q (w 0x3140b080b50446 0x61c5d240c59836 0x9043ef40c5818a 0x2e9400c87850b46) (w 0x1fc15540dd9836 0xce40a586f508c2 0x18c64f82cb073e 0x2d411187dd0f0a))) (q (q (w 0xe0c134838105de 0x1cac5d28019018a 0x210c5b040dd81ba 0x9a4577831b134e) (w 0xe041c180dd0297 0x642ae87dd018a 0x86c5de40c5974a 0x9062a7899681bb)) (q (w 0x298c3e681790bb2 0xe6415782c30dae 0x18c00c80b50446 0x1adc46a80c50f5e) (w 0x5e42eb85870b72 0xb0c36b8a630f9a 0x88c0318399055e 0x1f7c29887af016a)))))) (q (q (q (q (q (w 0x640628c1b0b46 0x5e412085d28547 0x1b5c38f8a6282f3 0x1f342eb84ef030a) (w 0x23542dc858702f2 0xa8c32286471042 0x2d4111855d00c6 0x306c2d187df0a62)) (q (w 0x208424540198032 0x6434686850c96 0x18c3a687db0a62 0x168c3ef85cb0f5e) (w 0x172c47d80c51836 0x660628c1b173a 0x1f8205ac0a90e55 0x26242ea40198032))) (q (q (w 0x5e639d8abe818b 0x209a120c24b0c2d 0x15bc2b582af0a5e 0x5840c38b928547) (w 0x2c0c1b742a580c6 0xe7c4308ccb04ba 0xbae61b80790ae2 0x8ee296823b0889)) (q (w 0x2f2178cb0315a1 0x1f3205ec27300ce 0x32404787a7175e 0x1e43b680bd0e56) (w 0xb7c1cf825d06c6 0x2d205ec0190fc6 0x3dc30a886510b6 0x20bc28285870d1a)))) (q (q (q (w 0x1bd43f380631632 0x15c422480b580fe 0xce403c82ab1642 0xe7c129825d06c6) (w 0x28b402b40c985be 0xbbc1c181611366 0x32405e8ba506fe 0xb7c1cf833906c6)) (q (w 0x2e9460d87850c5e 0x206a02bc0190fc6 0x8542ab82d90b46 0x643f180791836) (w 0x32626f820a817b 0xbe42c883810bae 0x1f8c03c80bd00ae 0x15e5d28c1b0032))) (q (q (w 0x85c17c80c9193d 0x11440ab80b4817b 0x225c03981fb11a6 0x2b436b87cd09f6) (w 0x2dfc04c80270152 0x2aec137886515ee 0x3dc05e862f172e 0x24a039c7dd0bae)) (q (w 0x13aa049c3fd03f6 0x2eec04940b5940e 0x2d40be81870312 0x2c3441784131632) (w 0x14fc2b884491222 0x18c2aa85d1077e 0x163c2c387e70fba 0x16445cb8abb04de))))) (q (q (q (q (w 0x16443178b9716ce 0x1f743c2889500e6 0x1f8c02b8ba51836 0x1ce60d859b0032) (w 0x6ac0d6811d16a1 0x246a05ac0850127 0x112458686d710de 0x18c2ec82a309de)) (q (w 0x2cc41bf40bd8fba 0x168c2be857f12f2 0xabc58685708193 0x3de48d83990dae) (w 0x2f42aa85d10191 0x16342c787e7112a 0x643f187850b0e 0x15c3d78ba51836))) (q (q (w 0x3da064c0730eda 0x1f3207bc7dd00c6 0x11443bb83831486 0x15c45dc86d7054a) (w 0x183443585030892 0x14fc07b86430c92 0x13bc3ee8063077e 0x1db42ea85d70856)) (q (w 0x23ec1a185d709ee 0x643f18c1b0aea 0x15c3d78ba50f0a 0x326039862f0192) (w 0x306c06482f90d7d 0x2f2039c073174a 0x163c3b687e7112a 0x28bc07d8ae70b0e)))) (q (q (q (w 0x1f8c3c280730aae 0x1ebc5d28c1b0032 0x297414f401980ae 0x1bac38489a31182) (w 0x7740ec877f0f1e 0x214436681e108ba 0x13f428084490382 0x1dfc57e876280af)) (q (w 0x2a5c1428abb0a9e 0xce4577871f0baa 0x20842db85bd0b0e 0x14c4343868511aa) (w 0x15c46540738f1e 0x15e3c7807309fa 0x1ce25c84bb0cb1 0x2f63c9891f0f15))) (q (q (w 0x32632186b1130d 0x129c24385790b15 0x95c60a40f78d5a 0x14b2151c3a30742) (w 0x1412152c5a30442 0x1434515435f897e 0xdb6035893886cb 0x28121e3c2cf16fd)) (q (w 0x61c45688d717c6 0xffe48081b887e3 0x1baa1f8c0a907e1 0x7220dc70903ae) (w 0x301425383b308e2 0x1a0c2e786c10cea 0x23ca00ec3c50a0a 0x92400b827d0626)))))))))) (q (q (q (q (q (w 0x5241cc80d7028e 0xafc64c4249835a 0xaee1cb83950576 0xc4e22b845b1141) (w 0x636272818d09cd 0xe521d9c5a10025 0x130446142498492 0x1ea41a187948857)) (q (w 0x84410782e4885b 0x1cdc0638a4c8423 0xd0c42642e58f22 0x115e3c887bb1012) (w 0xe0222dc4db0e0d 0x15fc2ea44638afe 0x8542ab881a88d7 0xa4e15b829288e3))) (q (q (w 0x1762245c3d50a59 0x20541cb44b98516 0x12ee02d807a872f 0x13ae02380d101a6) (w 0x33c066804903f1 0x147627d889700f6 0x340c486c911c1 0xb6416f879e8a47)) (q (w 0x546252815085b3 0x2d4a299c89d0951 0x24fc2eb454389f6 0x179e022815a8b6b) (w 0x56a153c22f054d 0x167c24080f301da 0xedc02584d306d2 0xd5c53d404b8772)))) (q (q (q (w 0x91434640ed8baa 0xd5e04782b715f6 0x24621b4c341154d 0x5c41c145eb8686) (w 0x185e59d85648bf7 0x186610d82170fe1 0x72e1a081cb08c1 0x5540ac840112ad)) (q (w 0x56c06181588803 0x271c31282928187 0x18b61a0832a8c4b 0x18a446c462f8222) (w 0x16ea314c2b50106 0x15ee4dd84bd0af6 0x293231cc1f501a5 0x15b232ec1211966))) (q (q (w 0xb24357456d901e 0xf140e689548593 0x108e2118a268d5b 0xa0e066828304e5) (w 0x2d8235bc1190351 0xa9236bc25311da 0x12aa118c2310a72 0x14e625f82a5822a)) (q (w 0x2bc43180ef0379 0x1a6003806881df 0x6f640883650885 0x13842ec8421139d) (w 0x2d0418d8381037a 0xd9605f8aef0556 0x1076223841d0889 0xd6e1ad84d30bcd))))) (q (q (q (w 0x18bc19c839f0f75 0xabc30785ef0656 0x3092317c8cd035a 0xb5c5d682dd1312) (w 0x278237ac2e30e3e 0x40c0d5470f89f2 0x1b7c22280830892 0x28dc0ad803f004e)) (q (w 0x20944264103818e 0x1bfc09781028e3f 0x31c38f8339069a 0x2b449989a68207) (w 0x195458381030816 0x29dc498890f02c2 0x165c25184950936 0x20142eb8b3b0b0e))) (w 0x2f9463e88010fd6 0x12942d088090766 0x40e08385ab0772 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,136905372664015),(9,16644579511),(12,14362787926),(14,155185874911461141000776386106220859359255),(18,846849518089030855946956030024),(37,75264561522079068555911321),(39,14352192925980401221638),(42,136355885252787),(43,4868283440936426563718429281026102),(46,8117342099539577962640),(49,14362001441),(52,1035945575932190859),(54,936862533691736203),(57,15052993573043837698114),(59,4787153802219367304919365920620682),(60,16712081601),(69,136126074233601554334350604022784301588486),(73,8296213649545309759541139105619982),(78,58034896418086111723847830),(79,842269899086880907),(88,62871780463815627174445190),(89,1121531013564604623),(90,67962582249264943892357097775792627729),(94,931005871429744064899861381174),(95,106115422871725),(97,65288783350142316842197135),(98,129754922918058),(99,16241279009),(100,1020135437826175646525613670425),(107,708186330525489717430808944659),(110,16712073397),(111,465561775529117575319551556915063255744546),(112,91278068836016347458822161),(115,534854176828936409132123234440),(116,134700644655253),(118,8929287087302368182319),(119,932341340871843987),(120,12550594707),(123,123323051700608133906350132),(124,1089987120515678387),(125,132503701938349),(128,7464674484083645453358037196857361),(129,599235522680827703766226452567),(130,869297544836096145),(131,1982650),(132,954879131560116373),(135,74962329882513531613905069),(146,8928940288138948984946),(147,68916704763853643288092819),(149,716156463526002742),(153,824246703410618515),(154,968361891486474387),(156,968387730009702535),(157,963870386419859607),(158,963870386017198219),(159,1026942225639661710),(165,599235522975885525957647655083),(168,968336594128019479),(169,18777373844846104827298954325927272462),(181,163425615864559321056148537350),(182,8929215041255417274525),(186,1094477525533565062),(187,133605428011155),(188,136355684122809),(191,842260551761551502),(194,1585329197415661585),(198,8117513250619136376978),(205,1585329197147611168),(206,66496823744058005826723980),(207,106115422740633),(209,8117382642381584810124),(216,1117010367815032890),(218,9187320823554715820205),(222,1026934528051388558),(225,10551785325185745502233),(228,1072082975572320985181528924174),(229,2398324455051618361358),(249,8117436673482283974801),(257,282270278373146871828672757766),(258,75264044855604722401665196),(259,94018043199622),(260,98416089710726),(261,9150684072474041794738),(262,14905419600110310195234),(263,92918531571846),(264,72542633523834856305410182),(265,99515601338502),(272,1982691),(276,2089335797133173826439968242941962),(277,10847144907794660253702),(280,1085494517078286505),(285,574474002033364376239985836209),(286,1035927981531660455),(287,8597218666330316988586),(288,2271889873848535090615370587144226),(290,71946493676246668789299004826024402958),(291,1188999232510689289),(292,239478555724302879372056982676053456799775627191435274),(298,7637771781922016583734),(309,8892118868581690892434),(312,1089988769246183595),(313,95669055742090),(314,102266125508746),(315,1523827),(317,4908699685272651278412018195226656),(321,515036255499018370953050669192),(326,1117010367815549017),(328,3288653839),(329,11142342363015744405542),(330,13578388967444692860945),(333,1585329197147217937),(335,819754099772031030),(337,1026926829993549984),(338,12617969311017995788313),(339,6494042137350382928007),(342,93469629595694),(349,7870367244415686452791706793541649),(355,842269349196734606),(356,72846193157825370428661928),(364,8929309605300572397682),(370,86447125146319662665621518),(371,8855504605810728960144),(372,1080969475564880016),(373,599235824469470666666760601774),(376,842274847291981996),(377,35365286459710967164330002),(384,837769598330101906),(385,1089971177462849682),(386,927839939864977546),(392,7626485626920758319577906935300162),(393,14315123807346273828881),(398,102816418201768),(401,963870386419859479),(407,111526358554691710335696904),(408,842274847426166938),(410,842273747041992855),(423,1292654047455281208),(425,75264561364439886183399599),(426,105563720712225),(427,18777373909227147820519006505472884767),(429,5050884553629813284674793236496519),(431,1585314902959194137),(434,4868342868103347485691555049947278),(436,19647073926776208520060942),(438,7932870154652897886347),(440,9150454355355390812312),(451,68915671611061580860604555),(456,247606446115881701997610811420),(459,19647258394216945615585294),(461,105563317993505),(466,869295894964723857),(473,1581239),(474,14794739153262386675778),(478,1745050),(483,1085463728806281351),(484,12027736546106405347334),(485,12027736550504451858438),(491,1040449725315760270),(493,73148535419309650628165746),(494,1035947225669755014),(504,73147908220992952078688391),(511,55012028466727876987764790),(512,564567458592767445992035500180),(517,1425454),(519,120960037904523),(523,1094477524124123270),(525,819740904289386529),(526,113813212414094),(527,55616823422433217888854151),(529,111611974221965),(532,435806883542358030672054009992),(533,36573216092080926179401742),(534,9150449853946866901047),(535,130302598029450),(538,3394556734618204373009),(542,68916704750315353595338895),(555,6490985164575116540406651842584608),(557,14362828957),(560,16926990841650492131713038),(561,134706483388570),(565,16309387443),(566,1085494517279621265),(568,1117025214175510701),(569,1522279351851835410),(572,1099010814995218638),(573,133605092835482),(581,8560329705973458714759),(583,16617236399593237087901235419493253126),(590,977380085656101010),(598,12618036865013211848726),(600,1026938926433157259),(604,14765367437),(605,918828892453724301),(612,1121521666105204940),(613,1026940026482163865),(615,3481903),(617,1121521666105114777),(618,86446313615642172389064735),(620,136354006220952),(621,16308986013),(625,950373334117474446),(629,4219246330294658387534535309074577),(634,30226576963107594317611036),(643,299615645461909798531929210897),(644,1884387),(645,136355885244595),(646,15906513073),(649,206716307021912),(650,111611974123661),(651,136905372663886),(654,310374242774525772110095863103153169875082),(657,13825958035),(658,108202698242195238399959087),(660,128106460790951),(665,3247018815225808027670),(666,13282160193960348811304),(668,1540278906014588953),(672,74962293182703809685225672),(673,13557522589),(685,131957301805228),(687,4169450606598625550368),(688,13577348635934797389872),(692,4316799350066922192914),(694,1085492869354692784),(701,931024605758256128112554598431),(709,1675403390463148084),(716,1117027414004367540),(730,1089992070465740946),(738,616568194240501072015941640328),(739,9039881982802352586920),(742,995384038939361424),(750,14351864145614343323654),(751,8486466158039661658246),(752,14499438098204019736582),(753,932341891634348167),(754,14315123789751604543522),(755,65289410679054060817121415),(756,14942159955973048975366),(757,36572404367797585294180384),(758,15089887040847405711394),(759,3449143),(760,34155991687204313848217632),(761,166582186278944),(762,3547439),(764,2203913),(765,102815747006621),(766,11843201539279130247199),(767,3350797),(768,3514641),(769,3547409),(770,3449113),(771,3514649),(772,3547417),(773,14508844000472858901004305),(774,3383583),(777,3514655),(778,3547423),(779,911198831244116011604052148272),(780,8929066405423203303538),(781,14499591248083033849922),(782,3187015),(783,1090001416717254861),(785,3350823),(786,279794095952418220234122723353),(788,19647110815764054913835025),(790,11437274089914821189654),(791,40211459203376132047637477525943402510),(792,215418191336774992334095114254),(793,1777877),(794,170980232855584),(795,299601136580997818180438376462),(796,62871263855890825760309384),(798,3547447),(799,932356185352691847),(800,711649014735487006),(805,3547457),(806,36573400636101000828477472),(807,40213609530032740301756699763498410015),(808,14942313105852063088706),(809,864793393237540897),(810,1089951383434608754),(811,842260551761551505),(812,15052993570294320398402),(813,702641815480746012),(814,26297162157928485549760526),(816,819741997224173593),(817,279805884750227058823260405774),(819,3481935),(820,3514703),(823,3187027),(825,130305953980587),(826,3383639),(827,842269347921715334),(829,3514711),(831,15839420571),(832,1116972981198831736),(836,3023201),(837,80273610948714),(839,3383655),(840,3449191),(841,3481959),(844,968361891486376071),(846,396360199998488593),(848,564565645204038024048273440904),(849,3394556711527386398737),(852,1801504180029521972),(854,31133086873890275574669337),(855,1026919683100868776),(857,207264116572192),(858,11806208973589243494429),(859,10551929440923711389715),(862,7896026202252887867535),(863,102816284000428),(864,3383631),(866,86871888756769),(868,14161502355),(869,16309256373),(874,131955220938833),(875,68915671633577930871070874),(876,8486322008206566809616),(883,684627416971264024),(884,72846340947973834312122568),(890,68915893003516763620647050),(891,1117025763260530868),(898,1950094376806252576),(899,133055269789853),(903,133055269953741),(908,9150404801458388541468),(910,4464634531228745654297),(926,4169432583403485921312),(928,819735405792378934),(930,837749804301860922),(932,864771402066083904),(936,2398324453952576544793),(938,24181431311140196295327758),(940,23879015370781403396653070),(942,1585333595127021600),(944,8296213655892576140887563882962958),(947,4169450597799847788561),(949,869296444452053046),(951,3394561215127013769238),(952,113808983597127),(953,1990869),(954,105563720646689),(957,4169432583401338306577),(973,788217356233130129),(975,1089970077414260850),(1003,8929160958470892666951),(1013,1982693),(1016,73146911993221933660700786),(1021,16242229350),(1029,1080969473349263407),(1030,12322934004626561294410),(1031,125359158403281),(1032,113813011112078),(1033,11142342353119804121105),(1035,1657386791521091632),(1036,3088695),(1038,1950094376537817120),(1039,19647110820264355939172366),(1040,3449209),(1041,299615645461891771489036132384),(1044,3383599),(1045,26599578134303431016497166),(1046,36574175471417936736157721),(1047,4464634531778367258656),(1049,13872496542763753201752),(1050,3246987262537337356310),(1051,34155401386880458299793430),(1052,8412692695292820635790),(1053,27808540730325262957543446),(1054,36573843430029008950460454),(1055,1080950781651853342),(1057,136902151102633),(1058,1026937277300465809),(1059,4464634533977927581752),(1060,8412557571359201657000),(1061,11142297321521979711530),(1062,11806425149669892284448),(1063,14508844018487257410486286),(1065,120959836217483),(1066,1094477525801844870),(1067,11437526296992653131814),(1068,14508844018487257410519054),(1069,1288059732078305294),(1070,7121280982050149761170),(1071,16375980203),(1072,869297544836251801),(1073,932341340871843994),(1075,7969714099905478328377),(1076,6752269527285920596103),(1077,3514721),(1080,6862904954082770862138),(1081,120959232483488),(1082,13893214362),(1083,3383607),(1084,1445722008624758840),(1085,960671696029296936800586317853),(1087,1292563332980850710),(1088,195611453197918226425913270294),(1089,1876188),(1090,3449175),(1091,2810143),(1092,26599578080272879938953242),(1093,1292595222710714416),(1095,9150454355355659141272),(1096,7896026205551691227270),(1099,15302631624),(1100,1116992769119412278),(1101,1117010367546597430),(1103,869297544769192109),(1104,14315123807345938333762),(1105,9187564045975227588812),(1106,229),(1108,842261101920067731),(1109,1589797059895279630),(1110,102815008735374),(1111,7084265876919165763648),(1112,7527185909015792271510),(1113,932341340804694166),(1114,132504104665263),(1116,4169360520861242884110),(1117,95669055742095),(1118,24181431293125797785845777),(1119,2941271),(1120,132504104575136),(1121,26599578080260235488075790),(1122,120960373612683),(1123,19647110820264355939139598),(1124,116560246309013),(1126,14508844000472858901004302),(1127,2398328957001978265617),(1128,102816284008587),(1130,3481969),(1131,102816082509963),(1132,11806208971939372072977),(1133,6899807449979200667792),(1134,716158662750707862),(1135,1116998273120780461),(1136,115462546604170),(1137,968376735967305887),(1138,68916704763853643288092822),(1139,113804889874447),(1140,7651246166),(1142,102816753819802),(1145,2028404384168011861222355525255174),(1146,2170465435547780508135207559380998),(1147,1693419988129865753),(1148,16711041110),(1149,8053997654),(1150,7651115062),(1151,19647258394225192691040270),(1152,6715331001493094449206),(1153,1116992773347090489),(1154,936862532081139847),(1155,4464580488031405129753),(1156,837765749099683982),(1157,1116998270905163831),(1158,819740897712545809),(1159,120960373448863),(1160,1085492868750647503),(1161,13872496542762075086873),(1162,108202661326189092844003375),(1163,11843354666614263267366),(1165,96718529974000387191210001),(1166,13577348635934461386769),(1168,1802357),(1169,7084261359569871495198),(1170,125358420082888),(1171,74962330067175959206125706),(1172,1117027414004408500),(1173,279794095952431733781381193750),(1174,19647258430258388293386262),(1175,14765433011),(1176,120960373448851),(1177,120958024523918),(1178,96218677321870),(1179,788221204657979531),(1180,968384981230633102),(1181,1933429),(1183,1103514963975757970),(1184,12550856851),(1185,1085481323139809415),(1186,63174011932239979156308120),(1187,1080977172481056822),(1189,136355684163757),(1190,282280555201983913344918634514),(1191,1612416766616289350),(1192,122105197422654854925770786),(1193,106114617442449),(1196,1085485721589465289),(1197,1585315452647899153),(1198,16624574910307145563291670),(1200,13872496542762007986201),(1202,87421711687819),(1203,1585329197147226129),(1204,87971601817742),(1205,1585317652208025625),(1206,6715398548333900587023),(1207,123616539322239865447612450),(1208,26599578134303431016529942),(1209,157786093322272),(1210,14094540954),(1211,10551929440923711389721),(1212,120960373604556),(1213,16926990841650492131688462),(1214,3210093795282921119769),(1215,36574286084320138514333728),(1216,12550815903),(1217,3247018814125625311254),(1219,7626978365443625745080110658355225),(1220,134702725243050),(1221,596758433233301074223644999712),(1222,10551803340134145040406),(1223,9150512907648506642489),(1224,968361341327909006),(1225,3246987288378746650656),(1226,16926990841650492131721238),(1227,1657386792527921231),(1228,115462278439071),(1229,4464634540574997348384),(1231,114363102478471),(1232,16175038669),(1233,1085481872358973600),(1234,132504104665257),(1235,1117025764602445996),(1236,1657386792527716400),(1237,10551929453568162258970),(1238,289712427268365160154757873716),(1239,13208413754460270772294),(1240,8154411188485347344406),(1241,12550750365),(1242,1396214294534086678),(1243,3394561240968422752270),(1244,1089988771125354635),(1245,11437373169657520209951),(1246,16309387477),(1247,36573843362462369485094944),(1248,133604220297363),(1249,806232304901111955),(1250,10551893412126692425745),(1253,14765211731),(1254,26599578134303431016529945),(1255,131957301805227),(1256,1540278906819895321),(1257,792729753094414482),(1258,604181234260704899616020488224),(1259,1855604000876593208),(1260,1544855626588028984),(1261,120959836577951),(1262,87971601694743),(1263,1121521666306441416),(1264,1089992070465708237),(1265,1089992070465749194),(1266,14764564507),(1267,12618117929806504124441),(1268,14764630091),(1269,792729753027223687),(1270,132506990485680),(1271,74054676273597726984421512),(1272,1441249191900151840),(1273,103375628089503363965288518),(1274,3894678253593903689401101198688392),(1275,842269349062525062),(1276,932356186829086859),(1277,102815075917974),(1278,15839559880),(1279,869297543963713689),(1280,121509659500722),(1282,8929188015255713890442),(1284,12618036865563303231567),(1285,1089988771796639931),(1286,869282149592932502),(1287,97318457401487),(1288,8929215041255417430220),(1289,111612108570795),(1290,289712427268365146958739079202),(1291,12550815901),(1292,16309387445),(1293,134156593627341),(1294,927853687048986778),(1295,16711909557),(1296,1089973926376145066),(1297,391857152744218649),(1298,1990883),(1300,15906521293),(1301,129757674610888),(1302,12550750367),(1303,16376537261),(1304,932332544577454225),(1305,8486322025257252274310),(1307,569517707961641409315949715604),(1308,116011027349651),(1309,13557522579),(1310,896312544523829383),(1311,13577312604387119996945),(1312,936862535235526815),(1313,114363102224523),(1314,1117022464725639347),(1315,10588822942266880737311),(1316,123616834470152191827386402),(1317,8296297843674519892463142905856032),(1318,10551929453568162258958),(1319,193528878268448),(1320,7121262966551994310710),(1321,120960373383315),(1322,132506722083019),(1324,136354006221005),(1325,7084369463005371957271),(1326,106115020071065),(1327,869287647553724561),(1328,106114483224721),(1329,932341891634348177),(1330,109413622153383),(1331,36574175471422335722389542),(1332,14765400237),(1333,12550750355),(1334,106114214731921),(1335,8523422699330979029146),(1336,136355885244596),(1337,222109201236019),(1338,1288061931101593622),(1339,125358420066458),(1340,1085481323207401670),(1341,1103514961828012178),(1342,12550668447),(1343,1117025214175502509),(1344,98416425255046),(1345,1026934528051200142),(1346,7637740263871517638790),(1347,87971601719435),(1348,87971467575436),(1349,1090000864411017362),(1350,132504104665261),(1351,1445686270402904102),(1352,255032272593907155633241767953),(1353,8929188018558074085518),(1354,13557293213),(1355,1099010264165523640),(1356,1094500067468443802),(1357,1040445877024710791),(1358,1121528814205796553),(1359,927828394320977935),(1360,12322888959833724805134),(1361,12617969311018801094687),(1362,1121528814205788361),(1364,26296202859679909463449614),(1365,8929021365024385925136),(1366,9150620988537844391975),(1368,8412584591307564245127),(1370,752189109372567687),(1371,788217906391621767),(1372,87971601784979),(1373,102816149790890),(1374,1085497266461343889),(1375,136355684122804),(1376,7084337941660231131200),(1377,4464634533977927385120),(1378,8486466157489234174016),(1379,102266997956777),(1380,87421443252359),(1383,102816082665626),(1385,1085495067505139857),(1387,4464621029224211488785),(1388,788217356300238983),(1391,8929066406522781909138),(1394,73147502307052189104947339),(1396,7600878270131204579382),(1397,455616342022563348727372857480),(1399,16376529068),(1400,16107643061),(1401,9003105606939358675099),(1403,96768768532615),(1404,12322888959833657434129),(1405,1585329197416046624),(1406,111225640025577860217970735),(1407,34155401386890355515187232),(1408,16712040629),(1410,16711401502),(1411,16241639454),(1412,136902151110825),(1414,1085492868750647441),(1415,1950155949793017888),(1416,120960373448861),(1417,16241590296),(1418,9150404799260976144438),(1419,136349643120727),(1420,136353804386393),(1421,963883580156223566),(1422,117657945587801),(1423,1089954680358510679),(1426,7600878300365559554063),(1427,121508249124892),(1428,16174874805),(1429,87971601817740),(1430,1499270),(1431,1089973926443040902),(1432,8486466158037782855851),(1433,864776894657339417),(1434,106115221414045),(1435,1085481323139948679),(1436,936862533691826311),(1437,9150675058121249792105),(1438,1117019159009247337),(1439,8412526041763293757582),(1441,8154186046991450177680),(1442,824246703410520199),(1443,7453178208505624264726),(1444,16174653557),(1445,16175038637),(1446,9150548930945954291766),(1448,123615100178952994481725446),(1449,120959836577949),(1450,131957301854380),(1451,105563720744993),(1452,8855148803289835233310),(1453,8486430102296889712670),(1454,98967590600810),(1455,102816082665619),(1456,1026919682631098536),(1457,8486430115490425069607),(1458,13825949774),(1460,102266662387880),(1461,1085495067438088337),(1463,12322780866295170981919),(1464,11437373169657520111647),(1465,106114684543121),(1467,720663361889624199),(1468,11806425149670160719904),(1469,23878056036510077672480790),(1470,121509659500714),(1471,792729753027199111),(1472,10551893412126692392977),(1474,102815075917981),(1475,842257802512646278),(1476,8117346603139205382289),(1477,133605428256915),(1479,788217906391629969),(1480,8892357580805170086023),(1482,132505043869835),(1488,1085473625216540847),(1489,4169324484366434697248),(1490,14362820694),(1491,16712098012),(1492,14765465781),(1494,97318457401482),(1495,1085495067438227601),(1498,122406174417886809864421391),(1499,8892357570357997478059),(1504,11806461178467179749408),(1505,9150512902143969075257),(1506,188030850195478),(1507,11806461178465904492561),(1508,11806208971389213605905),(1509,26296202859679909463449626),(1510,62871559003796005113151628),(1511,15237406969485557424159),(1514,10551893420373096783894),(1515,67132504457827065467285634022837059613),(1516,8892357563211104788625),(1517,289712426013869455805281026054),(1518,16242032718),(1520,9150404794861318774800),(1522,16241918016),(1524,134702188167317),(1525,65289410679062857111486612),(1526,842268799373885578),(1527,15052993575241854238749),(1528,11806208971939774726173),(1529,193528878202912),(1531,26296534905579585715617823),(1533,8117382631936224346265),(1534,235860075937824),(1535,1085481323140030609),(1536,282270278483854357868694290438),(1537,8154397743114857177230),(1539,13872496536164938293303),(1540,8154420235271450837128),(1541,133603213615258),(1544,113810125013131),(1545,14094147738),(1546,1026919682966642856),(1547,837755296490463263),(1548,12483493912),(1549,16242098262),(1550,106110926061674),(1551,16644522104),(1552,12483543070),(1553,16376529077),(1555,12483739702),(1556,1080963428250927248),(1557,133606770385068),(1558,16309420213),(1559,72846193301955953277927593),(1560,86871619674145),(1562,86871888822305),(1563,133057081778349),(1564,15680196381248863199246),(1565,16107651184),(1566,8855473044873370263623),(1567,8892357582454706020559),(1569,7416487435122425118868),(1570,12886425664),(1571,106114483216529),(1573,869295894763380881),(1574,255042247670909137507758366745),(1575,8892357580805170086086),(1576,15436562534),(1577,1080994216388550834),(1580,106114483200145),(1581,1089984369185931345),(1582,65288783476259049662759048),(1583,10469466140),(1584,4169432583401271197713),(1585,102264380407942),(1586,1067478468093370536),(1587,586846450401634976841080094856),(1588,963853891262038105),(1589,6789226075724599992455),(1590,52896445171386274102239367),(1591,83572547919905),(1592,8486466127797655748697),(1593,8855473062466562695215),(1595,120960373604491),(1596,120960239394955),(1598,1089988771460898955),(1599,64684246680382504472526987),(1600,69520134529876093897367686),(1601,1121499123767738538),(1602,932332544376094855),(1603,534854175943384603354314457224),(1604,1116998272919207993),(1605,105560230076447),(1606,79171951271969),(1607,105563720335393),(1608,105563317682209),(1609,16926990787607296603275286),(1610,1085494517279613073),(1611,1080977170870444062),(1613,96723215973969593341706272),(1614,255035295351214087569393582094),(1615,8966144543353965183130),(1616,96720965439677298989531168),(1617,783720353943920781),(1618,8929093428119875035250),(1619,48060594291948071934803992),(1620,8855473083357954695207),(1621,8486466158038588162219),(1622,255039526444008785631066185753),(1623,1085473625619161241),(1624,96768432914478),(1625,1292580927314640918),(1626,72846340893923491622494343),(1627,4340945741489597362302450498011150),(1628,4665484102188652763256395961466894),(1629,3691789782859409328379071029248014),(1630,10551749296938616537105),(1631,716156463458951214),(1632,8929309629489828135026),(1634,299601136322662327557977980942),(1635,114363101986887),(1636,9187505471138766872729),(1639,9187577554574280925337),(1642,1085497817089851598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b416785e3041d 0x165c24a879f1262 0x8b60568942841f 0xefc1c081890caa) (w 0x13dc107449b80aa 0x83e63e870f0936 0x26844bc84951421 0x316c45e8b068947)) (q (w 0xb540b081870dbe 0x174402a89ed0702 0xf14251849f112e 0x1fec53f820f17ba) (w 0xc942d585ad11fa 0x83e08380c70fd6 0x1b7c38fc6a3160d 0xe0416a8161030e))) (q (q (w 0x225c2e8805513da 0x41c3f584ef093e 0x1cee1a781c28e57 0xd0c2f38b13098e) (w 0x2f9432a8b070e2e 0x19c471816102fa 0xc841c083bf116a 0x12bc23e831f1312)) (q (w 0x29c428584950966 0x1cac4d089790946 0x41c06387eb17ba 0x83e10787911012) (w 0x244424d8a431311 0xf1c59f43218b32 0x231432a80ad1266 0xc842cb84951262)))) (q (q (q (w 0x13e419044959342 0x1fac1078495093e 0xb3c3cf420f820e 0x174407d89ed0643) (w 0x295450840fb912e 0x145c21880fb13c6 0x17042df85930b2a 0x41c3f5820f0b3e)) (q (w 0x155c1908570841f 0x13e445189110643 0x125644b853b09ee 0xc8629d83211539) (w 0x2c4c1e285390f21 0x33243fd85a111f2 0x19d465082690b3a 0x1a3434183390c96))) (q (q (w 0x112440785030b92 0x41c24a8bdd0642 0x1fac44b853b09de 0x2f9427d871703b6) (w 0x25f4589432180f2 0x1fec1b0c361078a 0x167428b85c911f2 0x1e45f28449101e)) (q (w 0x14ec2d087910b2a 0xd8224ac7eb112e 0x17243fd88f908a2 0x1e45f2859d0a2e) (w 0x14ec2d087910b2a 0x20721b0c7eb112e 0x1404589868d0682 0x1b7c1b084b709a6))))) (q (q (q (q (w 0x12542b882af05aa 0x13e427785a10f22 0x76c3f588970a76 0x1e45f284fb0e2e) (w 0xd8407d832086c3 0x83c2eb81070fd6 0xc860568a0481f7 0x26aa1b0c20f0bad)) (q (w 0x125625e8343069e 0x12ac5ee84650fad 0xb94090807f010a 0x325436f8791160e) (w 0x18543f588970b5e 0x140434186750d1a 0x3ec4048c1b097a 0x126e063836109de))) (q (q (w 0xe040b081870e3d 0x2f742098a3b0606 0x15c458689110dbe 0x2884167853f04de) (w 0x225c27c84ef0f3e 0xd844a580c709ee 0x127e07d87eb020e 0x242c26381511075)) (q (w 0xc645d085e71626 0x137c1c08adf05de 0x2c1c24d83d3096a 0x225c27780fb1012) (w 0x1fac0838361018e 0xfc20a8c49f0f22 0x18fc57b815111c6 0x9bc2b68a3b0caa)))) (q (q (q (w 0x41c3f583611576 0xbdc116820882a3 0x54427084130702 0x225c27c8abb04de) (w 0x127c3f5810706c2 0xf3423e812682a3 0x32d437f80190426 0x12dc26384bd00da)) (q (w 0x21ac281850118b6 0x1f41a183990c92 0xb542b3850d17ca 0x127c0a882af05a6) (w 0x13e427788090f22 0x252c06384fb112e 0x1fac1b085d501f6 0x31ac37f406d841e))) (q (q (w 0xe6442489870672 0x252c15782cf0a1a 0x2f9410787eb0baa 0x192c59682350766) (w 0x140434288210d1a 0x1b419288fd097a 0x13bc07d8809020e 0x2a8203ec0c706c2)) (q (w 0x2b404c8bdd18b6 0x1b0403e82ab00fe 0x8d425e85010d06 0x16ac59688fd0ff6) (w 0x13bc063806d064a 0x1b607d880906c2 0x10c348894f04c1 0x1bfc2a4860f06b2)))))) (q (q (q (q (q (w 0x23c62687590356 0xf140b08187160e 0x20040838bdd140a 0x175a03ec009000e) (w 0x225c319815b17d2 0xcdc130853f077e 0x3ee1ac8043025e 0x11a455e809b18cd)) (q (w 0x1aec32588d90dbe 0x546297825f0b7a 0x15c45b5844904f5 0x3ec589834d02a2) (w 0x9c43f8807d0e1e 0x1fec2388be508b6 0x16ac00985ad11fa 0xc94036840b0fd6))) (q (q (w 0x1fc203ec5b1020e 0x16b4238823304e2 0x1b42d885ab00fa 0x12f447e407d820e) (w 0x1684404832500fa 0xc0a03ec0c7165a 0x3ee3648381125e 0x139a0a8c90f030e)) (q (w 0x252c13940fb81f6 0x2882107c0fb0316 0xc6c51042138436 0x8b610985d70d7e) (w 0x1b403e820f841e 0x89c1e5425f820e 0x10dc14c811d0cbe 0x15345ea82e50126)))) (q (q (q (w 0x10d42fa86150d82 0x140c36f868d0d06 0x1f243ad8449161a 0x23c0d380c70f22) (w 0x1afc1788c5c8127 0x220408681110dfe 0xd0c3fd879f044e 0x2f9429b853f0806)) (q (w 0x41c04982eb0ae2 0x1e44036840b1002 0x13bc40480c700fa 0x225c1ef856d09ee) (w 0x97c4a584fb0e2e 0x26c104411d8fd6 0x18a41c286df05ee 0x89c27084111176))) (q (q (w 0x1fec3cf8c4f088a 0x14dc29f83f50686 0x1194175857117ca 0x102c083811d17ba) (w 0x31c03e879100da 0x252c27b88971012 0xdb208ec7eb04be 0x28b413882731176)) (q (w 0x252c08e8737030e 0x9c208ec06d020e 0x167c4f68a2d0aae 0x15c2104c151112e) (w 0x14ec38b85170126 0x13dc27d856d07be 0x2c4a049c4ef112e 0x2a7c02582b506d2))))) (q (q (q (q (w 0x2cc58689790dbe 0x31c3c8853d0ae2 0x164c1df807917ca 0x24c2ec85550bae) (w 0x1f408e8209160e 0x1fac400806d0816 0x287c2ec8cc1020e 0x1f41048b070126)) (q (w 0x1fac400806d0816 0xe82025c107023a 0xb8c10782f10b9a 0x1eec03c8c3705b2) (w 0x31c083879106d2 0xabc0368143034e 0xf14215407d8096 0x168447e87fb1012))) (q (q (w 0x23c03e83250b56 0x24e03680c70816 0x20245f281131989 0xc942d083b311fa) (w 0x12c15780c700fa 0x1fec1e78b2880fb 0x18643c88751044e 0x11145d68be50f3e)) (q (w 0x2e5417182db05c2 0x1fc04186df08d2 0x41c0498bdd00fa 0x1b402582af0816) (w 0x306c1138bf680fb 0xd0c1e783cd0ff6 0x1b420588091652 0x24c26985168127)))) (q (q (q (w 0x1e7c20686190f22 0x11142218bad17ca 0x2e5417182db05c2 0x20c5ee86df08d2) (w 0x41c3f5807f011e 0x1b402582af0816 0x1c3a049c07d0dfe 0x2f7428b84d309a2)) (q (w 0x48447c40b38fd6 0x16743fd822716f6 0xabc063840b0166 0x1f437f806d0096) (w 0x89c474411d8f22 0x190c0908829052e 0x102c1a18399118e 0x1b402582af018e))) (q (q (w 0x47440487910126 0x82625e89728287 0x140a12fc0c705ca 0x179c43580b118b6) (w 0xa5c086862b1886 0x23a42658227119a 0x1754286825f0032 0x2ca418d831909de)) (q (w 0xb8c65286bf041e 0x50c3dd8c3705b2 0x31c20581070fd6 0x69c036804b055e) (w 0x1e44049807d0dfe 0x2682058c11d1012 0x1402058c0b109f2 0x50e277811d897a))))))) (q (q (q (q (q (q (w 0x4bc107c1fb15d5 0xb8412c82570012 0x9c43f88619165a 0x914346814314d2) (w 0x23f4383880917ca 0xc942d085ad0766 0x1f437f80930162 0x1f243ad8107034e)) (q (w 0xabc063840b0fde 0x7f203ec06d0096 0xb8412c81b902b6 0x18cc3f88331066a) (w 0x282c24b82710e0e 0x243c53485ad0766 0x1f439b818702a2 0x24e036804b020e))) (q (q (w 0x282c0038b3711c1 0x41c0c385ad165a 0x1194537823a8163 0x282c29b84ed143a) (w 0x28b20a8c2210b5e 0x2564208823b975a 0x2c40c384f902a2 0x1fac049889709ee)) (q (w 0x12c03e8737020e 0x283c49c427b80da 0x54413d8a1d0706 0x1f439b81870162) (w 0x13e4036804b020e 0x24c27b87eb112e 0x287463e823a8163 0x2c42cf8a0b09da)))) (q (q (q (w 0x61c04984f909ee 0x41c025807d0e6e 0x62c32a404b80da 0x1b7c082839e80db) (w 0xadc15c86ff0f76 0x1f6466862f055e 0x84c1c1855b0cfd 0x132c25a88f9124e)) (q (w 0x48437f801907a6 0xedc003810d0222 0x8b2049c3250772 0x2c61db85d9139e) (w 0x2c40a1859d1011 0xa3c063804b020e 0x89c34187fb11d2 0x20140d6807d0c1a))) (q (q (w 0xa3c0498325018e 0x1f63f581070096 0x1b7c1e888450889 0x1fc047808317ba) (w 0x1f61dc87eb00fa 0x24e1a98179073d 0x113c04c844517b9 0x2b5c41686df0892)) (q (w 0x2c6063804b100a 0x175c2ec8a7b18a5 0x84c2ad4105876e 0xd1c0584213939e) (w 0x2afc4f785d48163 0x132c098823b82f2 0x23ec05886ff008a 0x102c10987eb11f2))))) (q (q (q (q (w 0x41c02583b700fa 0x23a4192801907a6 0x28140b0876e8163 0x240038431089e) (w 0xf44500844684f7 0x13bc13d8bdd015a 0x129409080c7100a 0x84c58083030162)) (q (w 0x12c1db807d0816 0x17641928009020e 0x12c1db83250426 0xf6c5ee42d9820e) (w 0x97c1fd807f04f6 0x16bc27782370916 0x48416c8809020a 0x1f420580b1094a))) (q (q (w 0x20140838221064a 0x69c00480c70096 0x1fec2a489ae80fb 0xec1e083d51326) (w 0x1bfc11a807f008a 0x434089840b0356 0x113c13d835702c2 0x1f243ad8bdd140a)) (q (w 0x1c02588050fde 0x13bc0098be50012 0x1a3c3468615097a 0x202460d81430d06) (w 0x31c03e87910b42 0x112430b40b19002 0xaac22285ab055e 0x1ada082c235015a)))) (q (q (q (w 0x2f5c1228bb502c6 0xf44082840b056e 0x192c30a88d50162 0x50c38b868d0d0e) (w 0x1fbc3e4875b09f6 0x306c063804b100a 0x16840098be51012 0x2bf2058c07d0f22)) (q (w 0x8e414987fb0a8e 0x12c40288010446 0x175a089c4cf11aa 0x1bfc097833700aa) (w 0x20241dc8339069a 0x1fc022803a8473 0x6a40d586ff021a 0x2134321860d12ee))) (q (q (w 0x97e02588050472 0x6a40d581191769 0x44c323861117ae 0x1fbc3e4875b04be) (w 0x44e404804b100a 0x8e41558b0f0d4d 0x102c11a80ad020a 0xf4438b81610226)) (q (w 0x2c4508816d09ce 0x12042d0801317ca 0x31c02588051836 0x1e441dc83b70012) (w 0x1e442d6810700fa 0x16b4502407d80fa 0x1c09b81bf0156 0xc0a058c1870012)))))) (q (q (q (q (q (w 0x1c1c082730436 0xd944a241058012 0x49459c80351826 0x6fc0dd8a93140a) (w 0xe0c08280a911c6 0x1f439b81870162 0x12c08387eb0772 0x176201ac009000e)) (q (w 0xd444b804b0426 0x27f203ec1070fd6 0x1f430f87eb006a 0x2c63f58035112e) (w 0xe0a089c61f0bb1 0x8b2092c187020a 0x1f42ec855904e6 0x1fac01a8897000e))) (q (q (w 0x29ec1c0407d820e 0x13a421085d30012 0x41c3f58035112e 0xaf408b808a826f) (w 0xe640d481ab0582 0x16e435d864b0c2a 0x16a42eb8b3b0b0e 0xc1c50f88090686)) (q (w 0x20143f787c90eb6 0x225c00a80c70096 0x2c43c887eb006a 0x41c0c38b0702c2) (w 0x1bda045cbdd17ca 0xeec3f58035112e 0x2c42cf81370116 0x2b41ec841c8117)))) (q (q (q (w 0x2aac30a80b4822f 0x130c1cf86a70cb2 0x266c18f8997098a 0x167c40485991676) (w 0x175c2a78587089e 0x22c1c985a90bb2 0x2c1c38b811717ba 0x105409b818702fa)) (q (w 0x1f243ad81070776 0x31c02588050fde 0x1e443f58035112e 0x1112045c07d0162) (w 0x25e405683d91456 0x22c1df821308ea 0x12c08380b100fa 0x1f63f58035112e))) (q (q (w 0x22e2d681031835 0x1fac44b804b077e 0x2c408b89e08163 0x1f43f58035112e) (w 0x44c2d6807c8163 0x2d63f58035112e 0xefc4bc84750b69 0x1fac01a88970012)) (q (w 0x2c1a058c0b50162 0x104c4bc89db0c9e 0x1c402810717ba 0x2f941df80b10816) (w 0x225c05a89df0026 0x1f402587eb006a 0x1f405a83bf0116 0x12c3f58035112e))))) (q (q (q (q (w 0xd64a086548027 0x1b203ec0131659 0x12436f406d8312 0x1bfc435815b030a) (w 0x98c42586250c56 0x89c27782b714d6 0x2c6547884c8117 0xd0404584d30dfd)) (q (w 0x1fec11380b10672 0x3ac43a893114ee 0x1b242ce82ef1502 0x20143f583810a46) (w 0x1f43c880c70096 0x4c32a810700da 0x225c20789de8117 0x40e1368384816b))) (q (q (w 0x2c042cf8ae51371 0x1f4009806d0ab6 0x12c04580b5076e 0x40a05ac7eb020e) (w 0x3405a821b0606 0x41c009806d0116 0x308c181408b80fa 0x151c42540b594f6)) (q (w 0xe02081c2b715fa 0x3405a801300da 0x2d6083804b00fa 0x23a436481431261) (w 0x2d432a80c7020e 0x20a446a886b0206 0x115c32186470c92 0x1f43c8808b1012)))) (q (q (q (w 0x12c40288010726 0x43a03ec013018e 0xbdc1cf885f0b86 0x195401a8273175a) (w 0x1eec1c08383051e 0x41c009806d00fa 0x2bbc2e880ec806b 0x34035826d09d2)) (q (w 0x1eec1c18381006a 0x4c036804b00fa 0x28e42734035820e 0x4c03680b50caa) (w 0x1b451c407d820e 0x4c05a8655020e 0x2c041668c148117 0xb1c1098a330a3a))) (q (q (w 0x1b7c2d086570142 0x6144048b1f0892 0x1fac0a185010a06 0x102c063804b100a) (w 0x13e42778655006a 0x22c470807d1836 0x41c009806d016a 0x1e7c5f586fe81db)) (q (w 0x2b3c09f83390682 0xb94583807f1376 0xbdc07588b10f22 0xe041778a8105f6) (w 0x3b434686150c7a 0x1b404588e109da 0x13e400980b50caa 0x1f460d87eb112e)))))))) (q (q (q (q (q (q (q (w 0x41c01a840b17ca 0xd0c49d8ac28117 0x1e441098809097a 0x306c04585ab0b3a) (w 0x13bc08380c70096 0x22e5f2807d09f2 0x2cec26386b30b79 0x23ec47e8b131216)) (q (w 0x23841e6812711f2 0x22c252847d0b52 0x1f427784f9112e 0x31c02588050fd6) (w 0x2d432a810700da 0x52c1c0407d8026 0x102c03e808b8706 0x1fac009806d006a))) (q (q (w 0x2bea009c04b020e 0x172c3ff844f102e 0xd6353868d0026 0x175c2aa85931421) (w 0x12e21884a50bb2 0x11242288ad30db5 0x12c29e84ef0a06 0xd434680130b96)) (q (w 0xd600985cb16ba 0x28bc2778afb0ffd 0xb6c36d404b8bae 0x1124228853b0ae6) (w 0x174457d85030ffe 0x1ffa036c4ef112e 0x17642a785571352 0x172c3f5804b00da)))) (q (q (q (w 0x12e353868d0026 0x140437d84b7199d 0x13bc44b853b12d6 0xd450f859501ba) (w 0x4c2e587eb0096 0x50c2eb40358d1a 0x1f616a85708097 0x113c27784a30ffd)) (q (w 0x129425e85050a02 0x172c401868d0862 0x1a3402580b58026 0xd400985cb1006) (w 0x31e0478244806b 0x4340c38c851409 0x15e44f384a9160e 0x41c60d8c6912c2))) (q (q (w 0x37658980130b96 0x3b6401859f1639 0x40e15a80831939 0x1ca087c53d0ae1) (w 0x43c3ff8a4908aa 0x1f143a987e90892 0x43e26e84b480e7 0x61c09681e90371)) (q (w 0x49e2cf88028227 0x15e4307882112c1 0x31a41a689cd12ee 0x58400985cb1626) (w 0x306c0838187160e 0x4dc1a88c6a826f 0x8d42d685a11006 0x624345821b0d7e))))) (q (q (q (q (w 0x172c08383810316 0xd6419b414b8026 0x225a0b6c12f0466 0x2afc07484f906b6) (w 0x2d74632885f0bb2 0x5f41bf812f02da 0xe040c581890d16 0x16b409b880282db)) (q (w 0x52c0b683810b42 0x1fac08380130b96 0x51c0ca83948297 0x200a0cac96b02db) (w 0xc841e3422d8b42 0xa1413989a70b5a 0xbec3f5838318ca 0x41c17a8abf000e))) (q (q (w 0x8cc2d681368467 0x52c00985cb1006 0x168411941378b42 0x2bf4344804a8467) (w 0x2aec419840b0b0e 0x41c4a582890ffe 0x153c00985cb1006 0xf1453c87d28473)) (q (w 0x148444b84e10782 0x161c2bb85b30bae 0x97e00985cb0fd6 0x7ec434849d02b9) (w 0x16dc297826105c2 0x2d744d3804304be 0x16ac19987fb0472 0xbec1c988210d22)))) (q (q (q (w 0x306c119837d025e 0x168455f88030e0e 0x4c2e581370672 0x8e6083814b05ea) (w 0x56c0ac803f03f5 0x1a140258be91252 0xce42d088030472 0xbd41c980130b96)) (q (w 0x306c09b812f0296 0x33211cc1070e0e 0x1fc22486db007e 0x6ac28282af016e) (w 0x191430786850732 0x2ed411a840a816f 0x92c03f820d0076 0xe641ca81ab04fa))) (q (q (w 0x464022864b0c2a 0x25c444b868d0782 0x16242eb804b094e 0x16ec2de85870af2) (w 0x10bc05b8821110a 0x1fa43f58803157e 0x4c2e587c50ea6 0x8e42d0812f000e)) (q (w 0x8cc0b0813705ea 0x41c3838c1b0296 0x12f4116404b834e 0x306c00985cb0096) (w 0x8cc0c38b070b5a 0x2cba025c1070296 0xbec025868b0316 0x4c2e581070296)))))) (q (q (q (q (q (w 0x29f46458b068097 0xecc5f2804b0382 0x12e00985cb020e 0x2c4c644873b1005) (w 0x4be1098106816f 0x2c4c58e83410329 0x190c341812f0166 0x183c30684310c0a)) (q (w 0x4844d589791006 0x306c49f861f092a 0x6240b0804b0f1a 0x2c1c0be8713038a) (w 0x175c08385d9030e 0x42059c0130b96 0x30fc25a412f8992 0x1bec29781310ae2))) (q (q (w 0x1e343f588f70b72 0xf6400985cb0096 0x1fc27184b4826f 0x5840d481ab021a) (w 0x190c4f881368297 0x52c307860d1042 0x2c1c0be8713038a 0xf642eb8587030e)) (q (w 0x41c0c4818b0d16 0x12c3c683430166 0x2c4a09bc0130b96 0x12dc265834f0386) (w 0x4bc4018343026e 0x584025878d0fd6 0x4c2e5817d0e26 0x2cc0838187160e)))) (q (q (q (w 0x133426580b6825f 0x12c3c687eb096e 0x5f438981610726 0x61c58380130b96) (w 0x179a05bc0b3020e 0x23dc18f86fb0262 0x4c62c388030b32 0x6a437d810d0bcd)) (q (w 0xc7c35d86150386 0x2dc2cf85990262 0x4bc66a8475077e 0x584025878d0fd6) (w 0x7140c4818b0d16 0x17640c38b070e26 0x41c0be85d701d2 0x84c05980130b96))) (q (q (w 0x2de08385d90096 0x33c066803f03f1 0x4be44589c4819f 0xd0c09341318586) (w 0x26406782af1746 0x2f7422781310db6 0x15543ff86bf022e 0x2cc05b8559084e)) (q (w 0x175c2a7842f14f6 0xe4c025878d0bb2 0x6240c5868b02c2 0x172c0be8713038a) (w 0x41c0c38b070026 0x12c2ae82128167 0x2de05984f9020e 0x1012098c09b1285))))) (q (q (q (q (w 0x140400c84b707a6 0x102c063868d006a 0x1fa4157856705aa 0x4c2e587c50ea6) (w 0x149460d40c78082 0x12dc20284b50a5e 0x183434886830a02 0x1fec0d5840b0c1e)) (q (w 0x1fc04c8033005e 0x2f74063851d08da 0x1ffc5178b0d0262 0x12c3c68041016e) (w 0x62c34581610726 0x5f438981c50312 0x13bc0838187160e 0x13dc3f5889709f2))) (q (q (w 0x174400985cb09be 0x313c10940418166 0x1b6c35187d307a2 0x1a2c0b0804b0082) (w 0x1c4c0e281890316 0x41c0c38b0702fa 0x1fac44b84f909de 0x172c05984e109ee)) (q (w 0x211460140418026 0x239205bc3d10136 0x48437d801907a6 0x31e3c6810d0222) (w 0x11411d85c502b5 0x12dc2ea84b5163a 0x200c1a185b8826f 0x2f7422787ff0a76)))) (q (q (q (w 0xbc2028c030a5e 0x161c3c681370052 0x112402085d501d2 0x12dc30788210ede) (w 0x6a430686830a02 0x13e444b84df018e 0x12c0c4818b0d16 0x1c4c0e281610fd6)) (q (w 0x41c0c38b0702fa 0x4c2e580b309de 0x1b428e81fa826f 0xd405a8157055e) (w 0xcc60d8b1d17ba 0xdc1e983d1005a 0x1a0c28084b7026e 0x1dbc30686150892))) (q (q (w 0x175407480c70352 0x13e444b84df0082 0x1a2c0e280b309de 0x5f40c58b070e26) (w 0x1fac0b08189030e 0x12c00985cb020e 0x27428e402d8726 0x23242f3809905aa)) (q (w 0xe0456f81051296 0x13ec27c859f0706 0x12bc44b8009000e 0x113c22887ff0db6) (w 0xe4c02581070892 0x4c2e587eb077a 0x23840048a0517ba 0x28b201ac007005a))))))) (q (q (q (q (q (q (w 0x118201bc12511c6 0x215c5898c9b0522 0x12bc40185e70686 0x2b7c17788c90b3e) (w 0x225c1de878d0702 0xdc58388e10fd6 0xb40038009140a 0x18f432581070096)) (q (w 0x76c01a85030d1a 0x4c2e584fb0e26 0x281447084b309de 0xd60048007005a) (w 0x1061c082131515 0x2427c806d9286 0x1a8437d409d912e 0xad431483690672))) (q (q (w 0x1b6c0fd87fb044e 0xbc04d85a90816 0x27403f8027015a 0x41c3f58037160e) (w 0xb41c9804b0f1a 0x13ec38981db09f2 0xde01a80130b96 0x1bec1c288c90801)) (q (w 0x233c1b482630672 0x7ec09082b5109e 0x26c2058b070db6 0x1fc056802f0156) (w 0x13e41c981070fd6 0x172c27d871303b6 0xdc60d806d0026 0x1e340838009006a)))) (q (q (q (w 0x13e401683bd0096 0x4c2e587eb112e 0x83413c8bec806b 0xadc11388cd176a) (w 0x2c1c3ff87fb0242 0x5fc26980110b3a 0xcec1a186fb1006 0x1d4c3f48341067e)) (q (w 0xb4025878d0f8a 0x1c4c0ed87eb09f2 0x1a2c06a8c1b09f6 0x172c01a810718fa) (w 0x200a008c40b0026 0x20843fd857b0b3a 0x190c322822710ee 0x12c3c6839917ee))) (q (q (w 0x172c27d871303b6 0x2af201bc40b0026 0xadc28e87ff0aae 0x1b6c4228037055e) (w 0x1fac5838121119e 0xef41c9804b0f1a 0x31f460d84f9005a 0x102c00985cb020e)) (q (w 0x3c40df40118022 0xabc0398802806f 0x14042818399097a 0x21dc1c6886b0c86) (w 0x76c4dd892d0c76 0x2fac37d406d8242 0x2d7403683390682 0xbbc07582f7027e))))) (q (q (q (q (w 0x4433b8b5f0702 0x31f43458037160e 0x12c3c681071836 0x1fac44b84ef005a) (w 0x4c2e584fb0e26 0x20e40874011806a 0x225c1de83cd1022 0x1044078868a806f)) (q (w 0x41c00880371022 0x172c3f58897005a 0x54a008c0350026 0x2c1c3ff8103071a) (w 0x2540528c4f0db6 0x1d4c3f487eb0822 0x76c01683bd0f8a 0x4403f84fb0e26))) (q (q (w 0x172c025878d044e 0x249c1c140378026 0x16a43fd80370b3e 0xb41de81070816) (w 0xde3f58897079a 0xbbc21e81cb1625 0x2bc1c0868b160e 0x41c3f5803711ae)) (q (w 0x4c2e5804b0f1a 0x4403f8035005a 0xce420086fa806f 0xbbc0758aa90396) (w 0x2bc1c08b0703f6 0x41c3f580a10cee 0x1c4c0ed84f90726 0x1fc00985cb09f6)))) (q (q (q (w 0x1bec06186da80db 0x89c1c6862502a6 0x170c15b87fb11fe 0x2afc3ff85c10b3a) (w 0x217c07582f713da 0x98c5d68273050a 0x1fa41c1838101e2 0x1fac44b87c50ea6)) (q (w 0x1fc27d871303b6 0x31f4345806d0816 0x4401b8c1b020e 0x12c3c6802d006a) (w 0x1a2a008c0130b96 0xde46b8381060a 0x1b608380110a45 0x1ce083802d0701))) (q (q (w 0x44c28084c71625 0x18ec36d8b0710d6 0x18dc42b82b5011e 0x1c4c0ed84ef0bd6) (w 0x98c1778bdd09f6 0x16a43fd82270706 0x1a2c27c8a1d1372 0xdc205806d00e6)) (q (w 0x41c01680350022 0x4c2e5804b0f1a 0x1a2c50e89b9024e 0x13e401a801100da) (w 0xb400985cb020e 0x12c083802d01f6 0xe0407c84e68023 0xd8c63683c6805b)))))) (q (q (q (q (q (w 0x2ac4421839f134e 0x5f40c5868b04e6 0x31940168189030e 0x176451082a3050a) (w 0x2f74229812e805b 0x1a2c30f81170db6 0xabc16881c1160e 0x61c0c587ff0426)) (q (w 0xe7c1d081610312 0xc7c1c086bf116a 0x153c016821b0636 0x12c3f585d90bae) (w 0x4c2e580110f6e 0xfd425a402d820e 0x2bdc60e833901ba 0x22d465782d30ae2))) (q (q (w 0x443db82130aba 0x2214410876f0892 0x1a0c28084b70c1e 0x137c06381a90c1a) (w 0x62c34584f9112e 0x5843f5804b0312 0x41c0c38b07038e 0xb427784fb0e26)) (q (w 0x1b5201ac0130b96 0xb4c14e82d1037a 0xdfc35f80350126 0x1dbc27080110f6e) (w 0x13e444b84df018e 0x12c0c4818b0d16 0x2c1c0e384ef0fd6 0x13ec3898107030e)))) (q (q (q (w 0x58400985cb005a 0x267c2288bdc806b 0x308c1cf82e30db6 0x112401a8a7b062e) (w 0x1a2c06381c70ede 0x62c26f84e1160e 0x41c0b08189030e 0x13bc00887b70096)) (q (w 0x1c4c3f5889709f2 0x4c2e5802d09f6 0x17cc42540378436 0x16a45ee87fb08a2) (w 0x102c13988bb0962 0x2e8403c86db02a2 0x10415782e30382 0x98c17b839f0742))) (q (q (w 0xdc1c1838111da 0x1edc025878d0436 0x13e427781070022 0xb427b87eb112e) (w 0x30ba01bc0130b96 0x1061098c65176e 0x22c5d685c3073d 0x1042ea8abf154a)) (q (w 0xc0c0068a3b0826 0x13dc44b84f90702 0x1fac0258a21005a 0x172c00887b7006e) (w 0x1f4a020c1070026 0xd9c22781f7016e 0xa143b787ff02f2 0xd40638c37113e))))) (q (q (q (q (w 0x137c1be8b070d16 0x5840c481870316 0x288415181c10082 0x225c27b84fb006e) (w 0x1edc01684ef09f2 0x41c3f5804b0022 0x169c008c0130b96 0xb628c8c648027)) (q (w 0x4201ac4bd1749 0x74c62240378b4a 0x1b3c2e786da8083 0x6ac4f284388097) (w 0x19f433c86150cce 0x155c61d406d894e 0x2e9401a853280e7 0x24e2cd80108117))) (q (q (w 0x163c23b85a50415 0x15f44bc409d8022 0x109c1df801108ca 0x77c0738c188167) (w 0x2cac4398c4511be 0x11bc5e740b58382 0x16ec4bc86b1016f 0xe740258339108a)) (q (w 0x2d4610804103a2 0x1644059855b0516 0x6425e85d70b0e 0xefc1fc83fd0b4a) (w 0x70400884270a1a 0x17644418c1f184e 0x2d65438c628167 0x27405940c39592)))) (q (q (q (w 0x1c2a059c0130126 0x2ae406140c798be 0x12c0eb8c190187 0x7040e38c2103b2) (w 0x31c27d80b281bb 0x53c0d240b381ba 0xb5c1458c4b0c72 0x175c2c88a5f16d2)) (q (w 0x3ae27d80110bb2 0x1d40388a310825 0x25c048821080eb 0x34c06582cd05c2) (w 0x2fec5b4804700ea 0x30840b98a951712 0x5dc0e080eb0082 0x37406384fb0022))) (q (q (w 0x1740a681b88083 0x308459a887302e6 0x12c0f081d1188a 0x31c27d81c10082) (w 0xc7c447404181ba 0x308459a85d7174e 0x30640ef81cd188a 0x37406384fb0082)) (q (w 0x4c05981c10022 0x254c37a83a28083 0x62c0c386c516ae 0x285c45281c10702) (w 0x2a1c34540418082 0x2ce4628c7680bb 0x18a2069c5a11905 0x74435140dd839e))))))))) (q (q (q (q (q (q (q (w 0x3c6287824081d7 0xe1a07cc21b05e1 0x7540b640fb8306 0x4160e984948207) (w 0xe5a051c0a301f5 0xf2207dc083056a 0x147c1158535106e 0x187423980e5065a)) (q (w 0x2284311869b0ce2 0x12145f78651076a 0x3961f1850109e6 0x41e1b1835d0015) (w 0x26ec2dd801f17b5 0x161200fc05316e2 0x2b45bf410f88c6 0x45e0948ad88227))) (q (q (w 0xc3424880d905e5 0xd1c48981470652 0x18f430484c1022a 0x49633a86b10cfa) (w 0x2372093c5a31559 0x293c2eb412f82e6 0x4fe2dd8587026f 0x24085815b096e)) (q (w 0x1d428a414b8252 0x13ec0f18a950342 0x8540a5807582e6 0x53652c84128297) (w 0x1924410886b0295 0xabc12b83990c8a 0x85403a414b983e 0x2d94435895a80eb)))) (q (q (q (w 0xec48d80ab0c92 0x135c27583f30096 0x85460f812914b2 0x107c1298ab70816) (w 0xfe426b414f896e 0x309c0208157029e 0x53e04e81290026 0x4fa0a8c0a9054d)) (q (w 0x1914324882110d6 0x12c0a8840b1236 0x42c0a781e9006a 0x85413a814b00ea) (w 0x27400480070082 0x4c6138c1f0686 0x1dc4b3807280eb 0x56c3248a5910d6))) (q (q (w 0xd4025810b1236 0x2400381e903c6 0x1ce1478c1f0252 0x42c27d84b91655) (w 0x4a4004807302aa 0xf145338c3a80e7 0x8dc5b28c5114fe 0xfe401d8a410446)) (q (w 0xd40ad84d71886 0x1294054812f0216 0x1de60f81290012 0x12dc1748b490b75) (w 0x4be0aa815b03d2 0x4bc08581e31655 0xa1c1cc86451042 0x1dc2058073055e))))) (q (q (q (q (w 0x10403a836b16d2 0x4a40048393094a 0x309c60f8343013a 0x30ea039c0131302) (w 0x16ec2c38a1b12ce 0x21ac3228821112e 0x9ac61d40758c92 0x246c1cc840b0586)) (q (w 0x2da410e83bf00ea 0x11401f80430096 0x2402080730056 0x4c6138343013a) (w 0x12944c08c1f006a 0x442c885da8057 0x2d92021c21f112e 0x208c4ea8c511536))) (q (q (w 0x1e6c17689d280e7 0x108427480730816 0x286c61d8043084e 0xe4c0208897077e) (w 0x309c1a181290012 0x164410f82170026 0x1c10d82750022 0x1ce2d18c508087)) (q (w 0xe3c3a183c501e1 0xe6435a84a70b7a 0x192c33a8821072a 0x4dc34686830d0a) (w 0x2d942098a95018e 0x1c2ad855d166e 0xc1c10d84a5006a 0xf7c1db80110b22)))) (q (q (q (w 0x1de50c801080eb 0x1da078c65114e5 0x82c237804300ea 0xd0c01a802b0b22) (w 0x1040088c1f013a 0x26040098c27094a 0x31a015c0110b36 0x1824273810302e6)) (q (w 0x1aec23784ef0c96 0x4544b0871d1586 0xdd419440438682 0x494325863d072a) (w 0x82c23784a90cfa 0x307c14680430b0e 0x306408a83410126 0x10400885750056))) (q (q (w 0x4c4c08c27094a 0x8343cb86508057 0xc2c20c848d07ce 0x16f40ff824306ea) (w 0xca428085130b76 0x18f434186b10656 0x22c254867d0cea 0x10e13e84bd094a)) (q (w 0x1d14027c04f0bc9 0x13c34540758e86 0x13e03a85cf0ea6 0xafc1598cbf0095) (w 0x2a5403281b680eb 0x1d14063817b03c6 0x1e7203bc389071a 0xe62045c7e90b9e)))))) (q (q (q (q (q (w 0x19f432583950086 0x10e25e83430952 0x1f1404ec5cf0f2d 0x106424689ac8207) (w 0x16ec280850507c2 0x19d4410886b094e 0x12f432186450c92 0x9f403a804e825f)) (q (w 0x15d409783950732 0x13e081808b0022 0x129c2de851f00e5 0x21dc33a8821064e) (w 0x25fc3218645061a 0x30640278077072a 0x43408a811b0246 0x44237847f0086))) (q (q (w 0x1d12027c4bd0686 0x5cc0c080c70716 0x2b0c27780b309ce 0x13c105858712fe) (w 0x12940208011097a 0x309c60f83430056 0x12a2015c0131302 0x166c015404f93b2)) (q (w 0xf9c078402b8022 0x1c742de8329091a 0x10640498c1f068e 0x1a0c35885010a0a) (w 0x274433e86750c7a 0x454081808b0082 0x12fc0098981184e 0xf9406c894c80e7)))) (q (q (q (w 0x5240a383290a72 0x1ac4304863d0cea 0x16ec20c84850d76 0xd1c2c3882f1586) (w 0x442ba8c1f0416 0x40c04584a50082 0x12fc0098c27022a 0x1cc2cd807588de)) (q (w 0x2da2039c9810022 0x30ea03bc36306ba 0x21cc46084ef0a0e 0x31441d0833900ee) (w 0x24c60f84bd0b46 0x30640f580c30096 0x3114020801100e6 0xe82015c9810056))) (q (q (w 0x82c2c3882f0672 0x1a0c33a8aa308de 0x24c60f84bd0a0a 0x129402080110892) (w 0x4c613802b1842 0x1de298890680e7 0x306461d80c3844e 0x2b1c1b189a30816)) (q (w 0x166c60f85a318a2 0x298402540d98022 0x2bc42988b690ef6 0x166c60f83a11876) (w 0xabc00885a318a2 0x2a4402540f18746 0x3c416982e30816 0xe8406c83a3055e))))) (q (q (q (q (w 0x166c6288c1f097a 0x36609080110b46 0x4941bd863d1375 0x1d455189cd0cfa) (w 0x309c02080110aea 0x16c40158c210026 0x1cc06c40f1868e 0x1040098c271842)) (q (w 0xb4c61140738056 0xa0415186bf0b22 0x1cc1bf88a50746 0x289457940738022) (w 0x2b0a06cc3810bae 0x19cc2724123897a 0x298c0ba81f6825f 0x2184129812f0226))) (q (q (w 0xb435f82cb073e 0x1cc01585d9050a 0x3642be859106fe 0x2b0c340402d8022) (w 0x2d0c04c8b170312 0xce443082530556 0x1afc5b082cb073e 0x19c452802b0082)) (q (w 0x16342c8858706fe 0x1cc277801101b2 0x324a04cc381005a 0x1ce43c98aad0242) (w 0x9a419c840b0246 0xb42778099113e 0x3642c3858d0b46 0x441bf838102c2)))) (q (q (q (w 0xb601580410026 0x12c28f80830455 0x7d4310832d0b6e 0x30642f482030b0e) (w 0x8419e83450416 0x7c3a1846f00ea 0x2a8c255816502c6 0x20844d58a4d131a)) (q (w 0x1a1430a863d0cea 0x12f4280868d0d06 0x13ec0638093183e 0x104008857509de) (w 0x4840818073094a 0xb4613802b1842 0x4072401f8026 0xc4c33785bb049a))) (q (q (w 0x12ac280850509e2 0x221434185b71546 0x183c30688210bde 0x7c402580c709aa) (w 0x22c008857503ea 0x625e81210206 0x12f400980f1184d 0x1d60168093183e)) (q (w 0x20427885dd0625 0x1a0c52685010a0a 0x19f433a87430c2a 0x12a40b3816502c6) (w 0x2040c12112e2 0x204237820b0b0e 0x7d40f8804b018e 0x4425e80751832))))))) (q (q (q (q (q (q (w 0x309c03984a50082 0x3084081808b0026 0x7c0498c1f0056 0x11bc0214001805a) (w 0xac61081210082 0x46228013184e 0xb62528034803f 0x840ff830b11e5)) (q (w 0x9f412180e300a6 0xcac1948aa30956 0x19d41cc89ab149a 0x1ac432586150c7a) (w 0xb44bf85bb0d76 0xd0c00f820b0b0e 0x129402080110b62 0x462281030116))) (q (q (w 0x309c0158c210242 0x166c60f401f8026 0xe0200fc011003e 0x175c016c01f09be) (w 0xe02021c0110afa 0x1d64b8807382c2 0x11243b740818242 0x225c27083d1087e)) (q (w 0x2660b087f509de 0xb0c58c88670731 0x201c0fd86e1106a 0x244442283f907fa) (w 0x1ef439c87f50892 0x2ab415a88cc81e3 0x2b404d840b0dc2 0xf44078844500fe)))) (q (q (q (w 0x264272840d077e 0x5843de87390fea 0x27b416a8bac8133 0x3ac40386e101e3) (w 0x13bc2e8837f15f6 0x1f6402083b712f2 0x1762075c0110b36 0xefc44b812f9452)) (q (w 0x1a0c04c80eb026f 0x26ac340860d0c86 0x5840c5818901d2 0x163c2d1846309b6) (w 0x1ce43c9820b0242 0x44021859b0fea 0xac25280410026 0x1b32021c01f0002))) (q (q (w 0x226c34e805701e2 0x15e1db85b10f16 0xdfc02b82091355 0xedc4bc84ef0ba2) (w 0x10c40208013026e 0x5842d1858f0a36 0x129410584630316 0x7c00880430b62)) (q (w 0x266277812280af 0xd0c04c812f12f1 0x4c02b87210e4a 0x10c4000802b0082) (w 0x16c4252820b0b0e 0x1c8202bc0110086 0x48425640e99246 0xb6016805681d7))))) (q (q (q (q (w 0x129c1e285a30f15 0x3c2097c67501e3 0x11bc021801113b2 0x226c009802d00ae) (w 0x10c2d884a50026 0x4de25e804281e3 0x7c02080f10102 0x2d6a040c05708de)) (q (w 0x19d425380f18b46 0x12f4237843113ae 0x15c021802b0102 0x2262040c02d0022) (w 0x1a7209fc5b10686 0x16c45f0813f00e6 0x15bc21780ce80e7 0x102c46882d50e82))) (q (q (w 0xf14036807f011e 0x11bc58685a30f16 0x1b63c4847708fe 0x1e3c0cd812f0d05) (w 0x3a40398a1700da 0x7c237802d0056 0x15c00080110082 0x4c02180810686)) (q (w 0x16c425283431136 0xb600980430102 0x1dfc09084bd00e9 0x11bc04080e9005a) (w 0xac020801300ae 0xb6021801f0002 0x16ec2db834501c9 0x183441085ef0d06)))) (q (q (q (w 0x26ac44480150c1e 0x161c38681610e92 0x82c58884e70166 0x1294020857508de) (w 0x4843d887ab0b62 0x10c25e80130efe 0x44000801f1716 0x250c43a8a9880af)) (q (w 0x104403f87b90e92 0x1a0c2748a4d0536 0x19f433a81610c2a 0x2e2c02b8aa312e2) (w 0x1ecc00f80410022 0x1eb4009877f0242 0x425e86d1005a 0x118c105406d8086))) (q (q (w 0x2a8c0b0846f00e7 0x1a0c30a86751356 0x1b4277811d0d1a 0x12940208011097a) (w 0x1dfc02185b1003e 0x331a036c0010026 0x19d452684ab00fe 0x12f434686830c2a)) (q (w 0x13bc27b811d108a 0x4843d980430082 0xb43d680130efe 0x15c03ac06d0002) (w 0x1d241e8844480af 0x2934208846700fe 0x185443a84e91532 0x2a8c4b8867d02c2)))))) (q (q (q (q (q (w 0x1dfc09087b30082 0x1d45c5806d0026 0x401687ad003e 0x10c25e80570022) (w 0x80c185897e80af 0x8410580530b0e 0x12ac2378a4d1376 0x2764027834f10ee)) (q (w 0x442ba810513ae 0x7c1b984a50082 0x1b609080430b62 0x4c3c187bf1786) (w 0x15c01680430b62 0x192c5254075826e 0x1aec1c6845917de 0x16ec4bf882f0246))) (q (q (w 0x1aec1c787048103 0x19641888a490bda 0x141420c84f108b2 0x248441940b3823a) (w 0x14c405986851042 0x10400885750f16 0x285c38c834b0692 0x1cfc3c085b1003e)) (q (w 0xd0c009878f0f0e 0x4409b85a30086 0xe3c07d40b380ae 0x2b42f68b510816) (w 0x4c44a18bef17c2 0x82a067c01507be 0x1294008858f08ee 0x267a072c0430b62)))) (q (q (q (w 0x202097c5d3084e 0x4dc020878f0166 0x1c243c3873f0f02 0x1d040978587142e) (w 0x15c43a8161020a 0x7c5c5840f0086 0x1d420680130022 0x58408287411722)) (q (w 0x4c206840f10ea 0x2e2c02b80e50086 0x220c008801f00ea 0xc3c1a580ce820b) (w 0x2d443b080fb069e 0x914346811d17de 0x1fc056840b056a 0x5409889430d9a))) (q (q (w 0x16c44888c790e82 0x1cfc3c083df1106 0x161c04040cf8f0e 0x33c3c780b30bae) (w 0x1e0439f87870e12 0x15c02180410026 0x285c0088b8b026e 0x39408283bf003e)) (q (w 0x1b203ac0751106 0x4841a1804f0756 0x4dc02b804300ea 0x13742708072809f) (w 0x16c4027801f0022 0x21ea036c043094a 0x2f1c2ee82bb071a 0x1b3408f811902ca))))) (q (w 0x1fc12a81ad0356 0x1cfc3c088111382 0x192c30a806d0f0e 0x1c2444b811d0d1a) (w 0x4c00887890f06 0xb4021801f0082 0x13c27d84ef00ae 0xdb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12953469015),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,242),(9,183),(12,14362787926),(14,155185874911461141000776386106220859359255),(15,12483706967),(18,846849518089030855946956030024),(21,11946680407),(22,11946090575),(26,117660227412057),(27,215),(32,1458209),(33,11946360919),(37,12483428368),(39,120958225145887),(42,136355885252787),(43,97862373867551),(46,5903674256201889136746),(49,14362001441),(52,1035945575932190859),(54,97862373785631),(59,36574175471421784959795225),(60,16712081601),(62,1085495067505189009),(69,1523813),(73,249),(76,8154005879912046985248),(78,12483125315),(79,842269899086880907),(81,8412557569709665673355),(88,279794095989347741577211330592),(90,6862909458781305970822),(91,15237960912789815353375),(94,931005871429744064899861381174),(95,106115422871725),(97,36574175471421784959868953),(98,129754922918058),(99,12483526684),(100,1020135437826175646525613670425),(105,136901748490410),(107,708186330525489717430808944659),(108,134156727574706),(110,2398328957002448101393),(111,465561775529117575319551556915063255744546),(112,91278068836016347458822161),(114,14295646295),(115,534854176828936409132123234440),(116,7084369466306188484638),(117,103366957998188231465033759),(118,83570937643097),(119,932341340871843987),(120,8966045448213338054686),(123,123323051700608133906350132),(124,102816753819822),(128,7464674484083645453358037196857361),(129,1523779),(131,8412584594056007590023),(132,954879131560116373),(135,8966135548799899549850),(137,932341891634372743),(139,788217356300263559),(142,1585333595462623264),(145,4464634533977860276256),(146,849263441162063704976221536281),(147,9150679535333000208423),(149,716156463526002742),(152,1085481323139833991),(153,824246703410618515),(154,968361891486474387),(156,968387730009702535),(157,963870386419859607),(158,963870386017198219),(161,1585388572990169120),(166,9150562459340647260298),(181,163425615864559321056148537350),(187,133605428011155),(194,1585329197415661585),(198,8117513250619136376978),(205,1585329197147611168),(206,66496823744058005826723980),(207,106115422740633),(209,8117382642381584810124),(216,1117010367815032890),(218,9187320823554715820205),(228,1072082975572320985181528924174),(249,8117436673482283974801),(257,282270278373146871828672757766),(258,75264044855604722401665196),(259,94018043199622),(261,9150684072474041794738),(263,31905204307911225325734336770589458568),(272,1982691),(276,2089335797133173826439968242941962),(280,1085494517078286505),(286,1035927981531660455),(287,8597218666330316988586),(290,71946493676246668789299004826024402958),(291,1188999232510689289),(292,239478555724302879372056982676053456799775627191435274),(298,7637771781922016583734),(312,1089988769246183595),(313,95669055742090),(315,1523827),(321,515036255499018370953050669192),(329,11142342363015744405542),(330,13578388967444692860945),(335,819754099772031030),(337,1026926829993549984),(338,12617969311017995788313),(342,93469629595694),(356,72846193157825370428661928),(371,8855504605810728960144),(384,837769598330101906),(398,102816418201768),(401,963870386419859479),(407,111526358554691710335696904),(426,105563720712225),(431,1585314902959194137),(440,9150454355355390812312),(456,247606446115881701997610811420),(461,105563317993505),(466,869295894964723857),(473,1581239),(474,14794739153262386675778),(478,1745050),(491,1040449725315760270),(494,1035947225669755014),(511,55012028466727876987764790),(517,1425454),(523,1094477524124123270),(525,819740904289386529),(529,111611974221965),(532,435806883542358030672054009992),(534,9150449853946866901047),(557,14362828957),(560,16926990841650492131713038),(565,16309387443),(569,1522279351851835410),(572,1099010814995218638),(573,133605092835482),(581,8560329705973458714759),(583,16617236399593237087901235419493253126),(605,918828892453724301),(620,136354006220952),(634,30226576963107594317611036),(644,1884387),(645,136355885244595),(646,15906513073),(650,111611974123661),(657,13825958035),(660,128106460790951),(668,1540278906014588953),(672,74962293182703809685225672),(673,13557522589),(687,4169450606598625550368),(688,13577348635934797389872),(692,4316799350066922192914),(709,1675403390463148084),(739,9039881982802352586920),(742,995384038939361424),(751,8486466158039661658246),(752,14499438098204019736582),(753,932341891634348167),(756,14942159955973048975366),(758,15089887040847405711394),(759,3449143),(760,34155991687204313848217632),(762,3547439),(764,2203913),(765,102815747006621),(766,11843201539279130247199),(767,3350797),(768,3514641),(769,3547409),(770,3449113),(771,3514649),(772,3547417),(773,14508844000472858901004305),(774,3383583),(777,3514655),(778,3547423),(781,14499591248083033849922),(782,3187015),(790,11437274089914821189654),(792,215418191336774992334095114254),(794,170980232855584),(796,62871263855890825760309384),(798,3547447),(800,711649014735487006),(805,3547457),(806,36573400636101000828477472),(808,14942313105852063088706),(809,864793393237540897),(812,15052993570294320398402),(813,702641815480746012),(814,26297162157928485549760526),(816,819741997224173593),(817,279805884750227058823260405774),(819,3481935),(820,3514703),(823,3187027),(825,130305953980587),(826,3383639),(829,3514711),(837,80273610948714),(840,3449191),(841,3481959),(844,968361891486376071),(852,1801504180029521972),(854,31133086873890275574669337),(855,1026919683100868776),(862,7896026202252887867535),(863,102816284000428),(864,3383631),(866,86871888756769),(869,16309256373),(874,131955220938833),(875,68915671633577930871070874),(876,8486322008206566809616),(883,684627416971264024),(884,72846340947973834312122568),(908,9150404801458388541468),(926,4169432583403485921312),(928,819735405792378934),(932,864771402066083904),(936,2398324453952576544793),(938,24181431311140196295327758),(940,23879015370781403396653070),(942,1585333595127021600),(947,4169450597799847788561),(949,869296444452053046),(952,113808983597127),(953,1990869),(954,105563720646689),(1029,1080969473349263407),(1030,12322934004626561294410),(1031,125359158403281),(1033,11142342353119804121105),(1036,3088695),(1039,19647110820264355939172366),(1040,3449209),(1041,299615645461891771489036132384),(1044,3383599),(1045,26599578134303431016497166),(1047,4464634531778367258656),(1049,13872496542763753201752),(1050,3246987262537337356310),(1052,8412692695292820635790),(1054,36573843430029008950460454),(1055,1080950781651853342),(1059,4464634533977927581752),(1061,11142297321521979711530),(1062,11806425149669892284448),(1063,14508844018487257410486286),(1065,120959836217483),(1066,1094477525801844870),(1067,11437526296992653131814),(1068,14508844018487257410519054),(1069,1288059732078305294),(1070,7121280982050149761170),(1071,16375980203),(1072,869297544836251801),(1073,932341340871843994),(1077,3514721),(1080,6862904954082770862138),(1081,120959232483488),(1082,13893214362),(1083,3383607),(1084,1445722008624758840),(1087,1292563332980850710),(1089,1876188),(1090,3449175),(1091,2810143),(1092,26599578080272879938953242),(1095,9150454355355659141272),(1096,7896026205551691227270),(1099,15302631624),(1101,1117010367546597430),(1103,869297544769192109),(1104,14315123807345938333762),(1106,229),(1108,842261101920067731),(1109,1589797059895279630),(1110,102815008735374),(1111,7084265876919165763648),(1113,932341340804694166),(1116,4169360520861242884110),(1119,2941271),(1120,132504104575136),(1121,26599578080260235488075790),(1123,19647110820264355939139598),(1124,116560246309013),(1126,14508844000472858901004302),(1127,2398328957001978265617),(1130,3481969),(1133,6899807449979200667792),(1136,115462546604170),(1139,113804889874447),(1146,2170465435547780508135207559380998),(1147,1693419988129865753),(1152,6715331001493094449206),(1153,1116992773347090489),(1154,936862532081139847),(1156,837765749099683982),(1158,819740897712545809),(1159,120960373448863),(1160,1085492868750647503),(1161,13872496542762075086873),(1162,108202661326189092844003375),(1163,11843354666614263267366),(1166,13577348635934461386769),(1170,125358420082888),(1173,279794095952431733781381193750),(1174,19647258430258388293386262),(1175,14765433011),(1178,96218677321870),(1179,788221204657979531),(1181,1933429),(1187,1080977172481056822),(1192,122105197422654854925770786),(1198,16624574910307145563291670),(1202,87421711687819),(1203,1585329197147226129),(1204,87971601817742),(1206,6715398548333900587023),(1207,123616539322239865447612450),(1210,14094540954),(1213,16926990841650492131688462),(1215,36574286084320138514333728),(1216,12550815903),(1217,3247018814125625311254),(1221,596758433233301074223644999712),(1223,9150512907648506642489),(1224,968361341327909006),(1225,3246987288378746650656),(1226,16926990841650492131721238),(1228,115462278439071),(1234,132504104665257),(1235,1117025764602445996),(1237,10551929453568162258970),(1239,13208413754460270772294),(1240,8154411188485347344406),(1241,12550750365),(1242,1396214294534086678),(1243,3394561240968422752270),(1245,11437373169657520209951),(1246,16309387477),(1247,36573843362462369485094944),(1249,806232304901111955),(1253,14765211731),(1255,131957301805227),(1259,1855604000876593208),(1260,1544855626588028984),(1261,120959836577951),(1262,87971601694743),(1268,14764630091),(1269,792729753027223687),(1273,103375628089503363965288518),(1274,3894678253593903689401101198688392),(1275,842269349062525062),(1276,932356186829086859),(1277,102815075917974),(1279,869297543963713689),(1284,12618036865563303231567),(1286,869282149592932502),(1289,111612108570795),(1290,289712427268365146958739079202),(1291,12550815901),(1293,134156593627341),(1295,16711909557),(1296,1089973926376145066),(1297,391857152744218649),(1298,1990883),(1302,12550750367),(1303,16376537261),(1305,8486322025257252274310),(1307,569517707961641409315949715604),(1310,896312544523829383),(1311,13577312604387119996945),(1312,936862535235526815),(1314,1117022464725639347),(1315,10588822942266880737311),(1316,123616834470152191827386402),(1318,10551929453568162258958),(1320,7121262966551994310710),(1321,120960373383315),(1325,7084369463005371957271),(1326,106115020071065),(1328,106114483224721),(1329,932341891634348177),(1330,109413622153383),(1334,106114214731921),(1335,8523422699330979029146),(1337,222109201236019),(1338,1288061931101593622),(1339,125358420066458),(1340,1085481323207401670),(1341,1103514961828012178),(1342,12550668447),(1345,1026934528051200142),(1346,7637740263871517638790),(1348,87971467575436),(1350,132504104665261),(1354,13557293213),(1355,1099010264165523640),(1356,1094500067468443802),(1359,927828394320977935),(1361,12617969311018801094687),(1366,9150620988537844391975),(1370,752189109372567687),(1371,788217906391621767),(1372,87971601784979),(1373,102816149790890),(1376,7084337941660231131200),(1378,8486466157489234174016),(1380,87421443252359),(1383,102816082665626),(1387,4464621029224211488785),(1396,7600878270131204579382),(1399,16376529068),(1403,96768768532615),(1404,12322888959833657434129),(1405,1585329197416046624),(1407,34155401386890355515187232),(1410,16711401502),(1412,136902151110825),(1414,1085492868750647441),(1416,120960373448861),(1418,9150404799260976144438),(1419,136349643120727),(1420,136353804386393),(1421,963883580156223566),(1426,7600878300365559554063),(1427,121508249124892),(1428,16174874805),(1432,8486466158037782855851),(1433,864776894657339417),(1434,106115221414045),(1438,1117019159009247337),(1439,8412526041763293757582),(1442,824246703410520199),(1443,7453178208505624264726),(1445,16175038637),(1446,9150548930945954291766),(1448,123615100178952994481725446),(1449,120959836577949),(1450,131957301854380),(1451,105563720744993),(1452,8855148803289835233310),(1453,8486430102296889712670),(1454,98967590600810),(1456,1026919682631098536),(1457,8486430115490425069607),(1458,13825949774),(1463,12322780866295170981919),(1464,11437373169657520111647),(1465,106114684543121),(1467,720663361889624199),(1468,11806425149670160719904),(1470,121509659500714),(1471,792729753027199111),(1472,10551893412126692392977),(1474,102815075917981),(1475,842257802512646278),(1476,8117346603139205382289),(1479,788217906391629969),(1488,1085473625216540847),(1490,14362820694),(1491,16712098012),(1492,14765465781),(1494,97318457401482),(1495,1085495067438227601),(1498,122406174417886809864421391),(1499,8892357570357997478059),(1504,11806461178467179749408),(1506,188030850195478),(1508,11806208971389213605905),(1509,26296202859679909463449626),(1510,62871559003796005113151628),(1514,10551893420373096783894),(1516,8892357563211104788625),(1527,15052993575241854238749),(1528,11806208971939774726173),(1529,193528878202912),(1533,8117382631936224346265),(1534,235860075937824),(1535,1085481323140030609),(1536,282270278483854357868694290438),(1539,13872496536164938293303),(1540,8154420235271450837128),(1541,133603213615258),(1544,113810125013131),(1545,14094147738),(1547,837755296490463263),(1548,12483493912),(1551,16644522104),(1552,12483543070),(1555,12483739702),(1556,1080963428250927248),(1557,133606770385068),(1558,16309420213),(1560,86871619674145),(1562,86871888822305),(1564,15680196381248863199246),(1565,16107651184),(1566,8855473044873370263623),(1569,7416487435122425118868),(1570,12886425664),(1571,106114483216529),(1575,8892357580805170086086),(1576,15436562534),(1580,106114483200145),(1584,4169432583401271197713),(1591,83572547919905),(1592,8486466127797655748697),(1593,8855473062466562695215),(1599,64684246680382504472526987),(1600,69520134529876093897367686),(1602,932332544376094855),(1603,534854175943384603354314457224),(1604,1116998272919207993),(1606,79171951271969),(1607,105563720335393),(1608,105563317682209),(1611,1080977170870444062),(1615,8966144543353965183130),(1617,783720353943920781),(1619,48060594291948071934803992),(1620,8855473083357954695207),(1621,8486466158038588162219),(1622,255039526444008785631066185753),(1624,96768432914478),(1625,1292580927314640918),(1626,72846340893923491622494343),(1627,4340945741489597362302450498011150),(1628,4665484102188652763256395961466894),(1629,3691789782859409328379071029248014),(1630,10551749296938616537105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec2c389b10415 0x16c425280410022 0x1b41a18121009e 0x3002027c04300ae) (w 0x2f1425580530042 0xe5452689ab1376 0x192c30a863d0cea 0x15d402786bb0d62)) (q (w 0xdcc25280410022 0x1b41a18121003e 0x10c25e804300ae 0x147c48b8394809f) (w 0x162c012838d061a 0x19bc355846f13e6 0x194427a820b0c3a 0x12341f385871142))) (q (q (w 0x14142de85bb0832 0x19f434686bb023a 0x129402080110aea 0x1c94390802d0b62) (w 0x13c074872d0e4e 0x12f4009802b0002 0x2f2422f40578086 0x186c52485ed0cda)) (q (w 0x1b6278841917de 0x116439a85a30a81 0x1414224806d07be 0x1c6c39785b1023a) (w 0x1b625e872d0e4e 0x46c28f856910ad 0x11bc1f184a9004a 0x17b4105865f01ee)))) (q (q (q (w 0x16f42dd824b0b0e 0x1a0c34286751042 0x1294008838d00da 0x3942d8801f06e6) (w 0xb4396871b0e42 0xe6413e863d097a 0x1c9402b864b072a 0x4021804f01d2)) (q (w 0x1c0c02080130056 0x7c015804f142e 0x42d280188003 0x1aba00fc0110026) (w 0x7d40264025925e 0x2f52015c15b02b2 0x6845ab402d90fe 0x3a439c40418382))) (q (q (w 0x136216877c8087 0x1e3c3dc8343100d 0x15e1a38ad6809f 0x1b62b7825b0ad5) (w 0x275a039c2cf0591 0x1d642b834310ee 0x1f52040cc1303f9 0x48439840b3987a)) (q (w 0x203c37440cf8f16 0x113c3d240e58932 0xfc0f4815681d3 0x2a8c57480ce81f7) (w 0x129c5ad84a9094e 0x1f442b087d8819f 0x198a082c563089e 0x2d3405e411b8a62))))) (q (q (q (q (w 0x4be25d80d0817b 0x32209bc2ef003d 0xecc44740c98982 0xe0c17c82a2827f) (w 0xbe400f414b8702 0x15920a8c011029f 0x54e1f583ed065e 0x55e37181db0ddd)) (q (w 0x11440428c390c21 0xfa424741599702 0xa642a5891482b7 0x19ac33285f50d22) (w 0x420b2caf9044e 0x166c3de416d8b46 0x1834341811d02eb 0x168c5624179949a))) (q (q (w 0x12f410784ab0136 0xbc17c82ff094a 0x1dfc3928121004e 0x3224622801f05fa) (w 0x17bc44283290672 0x6bc5d3860f0f7a 0x2c4439281610242 0xbbc03f890f09ce)) (q (w 0x1943a482fd0efe 0x5ee622801f05fe 0x221455184bd02e9 0x1c943ba8a4d0c1e) (w 0x26e03f80ab0136 0xce40ae814d16a5 0xca437781c116ae 0x185431e885b149a)))) (q (q (q (w 0x1ef425e84a90cfa 0x2ae3d787250242 0x70445c8a1b0f71 0x276c0dc84070826) (w 0x1ef405584bd030e 0x1fc04d87ad174e 0x1ebc17e877f05de 0x1d24013802f0b4a)) (q (w 0x16042378c4505fe 0x5ec2724027803e 0x214a04dc5a50f5e 0x9e04d802700ca) (w 0x26e3928b5702f1 0x1fc0b2816d0f69 0x24420586d1115e 0x13bc27d809b1582))) (q (q (w 0x11ec3bf87af004e 0x1edc00f8c4505fa 0x184032800d00fe 0x5cc5bb8968804f) (w 0xad4041824480c3 0x2ae5d682828137 0x129a012c8830049 0x20c39a414d897a)) (q (w 0xbc482415d8dba 0x26f4488806c82cb 0x24d4205406d8432 0x5e615b873c82eb) (w 0x32020bdc86b0239 0x6da0bfc007014e 0x28320b7c16f0122 0x68c180412d825a)))))) (q (q (q (q (q (w 0x5be0f2816e8313 0x61615c88ab0309 0x17da0c5c54f1275 0x12f425541958bc2) (w 0x13bc4db41a1878a 0x68e27684e7080e 0x101c3418bf309c9 0x5840d587550c1a)) (q (w 0xd1c19541a38346 0x6be26082a4834b 0x15c415585290889 0x12ac3b88504837b) (w 0x183c30688850d06 0x1a6409a86e68387 0x4f40b7413592ca 0x2d140998ca682df))) (q (q (w 0x1b9c0798c128267 0x31bc099816f00c2 0x30c40b981c10372 0x55c09a839302ae) (w 0x7041c98c6f1862 0x1a7c341829481e7 0x6cc05484168267 0x2aec1be801e8153)) (q (w 0x161c229882e826b 0xce41d98aef0f1e 0x55e1d181c1073e 0x8c446183c51971) (w 0x2c543c986cd02ae 0x32ec452820508c2 0x7042d2801905de 0xecc1cf83390746)))) (q (q (q (w 0x19ec07884aa82af 0x1c8426083290c76 0x32dc65d81570e72 0x21544f585e30066) (w 0x4d41c08c9f05de 0x70419c807f0542 0x6455d826f0746 0xe7c45280bf040a)) (q (w 0xce2d283b30646 0xdf418e859101b1 0x3c645286d704a6 0x3c415580a90065) (w 0xe7c05f8abb04de 0xe7c05f88610746 0xb14615831c8067 0xce01982d30596))) (q (q (w 0x2a636387670e69 0xdc2019c0330021 0xecc42f82810b1a 0xe8c0da888e817f) (w 0x3c610d83b30742 0x17645d382e706e1 0x1ce209ac2150766 0x55e09187931796)) (q (w 0x5be39c81d10dc1 0x1b342dd88191375 0x211a0d9c1d1097a 0x5bc0d9883f097a) (w 0x1754177858702ae 0xa240b084ef06fe 0x21cc151833906ce 0xe8c460814b14c2))))) (q (q (q (q (w 0x86c45280190742 0x52e0cf83b30022 0x18540b7c96d0355 0x2d2c41f86bb1796) (w 0x12f4277882f0b76 0xcc00c813702ae 0x52c0fa81c1033e 0x55e1d983670672)) (q (w 0xe0c14280990bb1 0x70400c815702c2 0x2661d983390296 0x2a20abcbcb02dd) (w 0x1a3430a815716b2 0xe0c0b0811d097a 0x217c2a784ef05de 0x17542eb8a2f01b2))) (q (q (w 0x4400c80990b0e 0x67c01983b30816 0xce40a581f50382 0x17bc0938b708133) (w 0x48404181ad0c1e 0x2643c987390dc2 0x4400c833906ce 0x67c01983b30816)) (q (w 0x2660a581f50382 0x227c1cf828908d5 0x7da04cc0110132 0xb5c09a8197145a) (w 0x3c4019839f151a 0x4404c80bf0706 0x86c2cd836e8153 0x4404c80a9042a)))) (q (q (q (w 0xb742e640998766 0xa8c04c831d1612 0x22942cd83b31442 0x1e404c8aef0b2a) (w 0x2fe03c8aee8153 0x3c653d800d04e5 0x2fc2ca8a211302 0x26401983b30152)) (q (w 0x260446d40a98b36 0x288445282a30702 0x2c2416e859b0766 0x2640548a1f063a) (w 0x175c50f8a2101e2 0xcc1d9859b0152 0x30c39840a98132 0x1b9439087350e72))) (q (q (w 0xc5c06c85ae817f 0xecc1d0888f063e 0x2d8c03b40f18152 0x1e0c3e887d90de6) (w 0x53c2d740778faa 0xe0c50984ec824f 0x1a3430a81a902c2 0x2d542ec41358a02)) (q (w 0x2bbc285813509de 0x26407881c11632 0xcc20580bf0646 0x2fe1d980190152) (w 0x1afa09ac57f0b5d 0x2fe0198099017e 0x28b45a3841104e5 0x70458c8099030e))))))) (q (q (q (q (q (q (w 0x64054803301e2 0x9ca0a5c0bf0766 0x1e3a0abca2d1822 0x1be20b7c6fd022a) (w 0x65e38086c3123a 0x1e4c3c5891d0d99 0x55a0cfc197022a 0xcc04c814b021a)) (q (w 0x67c0b7414b817e 0x244c0c58104833f 0x65c3c587fd18e6 0x67c4c180b3078a) (w 0x1a1c34288d51042 0x52c03b86d50a0a 0x6420580bf03da 0x3c40e08b190766))) (q (q (w 0x1bca03bc0330152 0x1b0457c80b382ae 0x70404c85050d06 0xc8c0f686c3021a) (w 0x2c64078840b0df2 0xcc1d980190152 0x2fc22880b2817f 0x43401980990d86)) (q (w 0x3c41d9832303da 0x2fe0ab87828167 0xcc1d9809908a2 0x1b0457c80be820b) (w 0x1b3408285050d06 0x26405981150f16 0x2a458c840b0382 0x7b408680330032)))) (q (q (q (w 0x2ce07883b30646 0xc7205fc45b03ed 0x2ebc1cf825d01f2 0x49c18e40f985c6) (w 0xecc19c839f05be 0x13bc27f41058132 0x15c42bf84490bae 0xb7c1cf825d0d7e)) (q (w 0xecc2d7814f063a 0x21ac093c0990066 0x89c082832b0c76 0x2c6403b840b0382) (w 0x3c405980330152 0xbbc2c380d8820b 0x18f4410832911ee 0x49c34686850b5e))) (q (q (w 0x4143fe83470766 0x2c6407880770382 0x269206cc0b30152 0x53c195831d0672) (w 0x49c34685af0c7a 0x89c05981c10132 0x1dc20580d90df2 0xecc0548b1901e2)) (q (w 0x3e405f40d98066 0xcc07880770132 0x1dc356878280ef 0x6458c840b0e42) (w 0x1e2c37580a90066 0x260a03bc3b301b2 0x28b205fc3c508a2 0x1b3405f87831662))))) (q (q (q (q (w 0x3643c5807703da 0x2c6407881c10166 0x2a404c80330032 0xc6c57740778766) (w 0x6a2054c6bf134e 0x54418e40b38386 0x1de0b68076817f 0x21841cf8251017d)) (q (w 0x2ca205fc0770132 0x39401540d98916 0x14b406c88911886 0x24bc18c80c50ace) (w 0x53c2d786bf06fa 0xecc03c82df063a 0x2fc0f5839f114a 0xcc04c88610742))) (q (q (w 0x4d4577402b80ee 0x2fe05485a30d7e 0x2fc06980671759 0x7d41cf83b31852) (w 0xcc04c88610742 0x882015c02b00ee 0x4ca015c02b144a 0x257205fc8131052)) (q (w 0x5b439840c58db2 0x1cd409988291096 0x98c1d987210d8e 0x167405440d38706) (w 0x1b3409080c50b46 0x98c20583b3017e 0x2a61c082ef0706 0x2a43c7815d0c61)))) (q (q (q (w 0xe0c131840b0766 0x2a6157840b01a6 0x2a45db814f04e1 0x7d40f5802b0706) (w 0x21841cf83a10382 0x2294019809900ee 0x259a015c3b30032 0x293430a84bd0d1a)) (q (w 0x24c60f804b0106 0x111454f40339876 0xb8c1d2407780fe 0x26642a80108107) (w 0x2a60068009003e 0x1ffa05fc0f30ddd 0xbe400840c5967a 0x36623b801081a7))) (q (q (w 0x42072c47f0021 0x160400840f18b06 0x3e62bf801081e7 0x42082c2ff0021) (w 0x26f4008412788f6 0x4d63b980108267 0x420a5c1770021 0x327c008414f9532)) (q (w 0x57620b801082af 0x420bbc20b0021 0x43c008418b8aea 0x65e3658010821f) (w 0x42036c06d0021 0x9c008419f9816 0x466168010804f 0x1cca0d9c44f1325)))))) (q (q (q (q (q (w 0xffa0dac713038e 0x29844ff41c58256 0x1dfc38486eb0d9a 0x74c0e381cd03a2) (w 0x75c59341cb8382 0x1dac1d041cf8dd6 0x76436641d5988e 0x1c840e781c103aa)) (q (w 0x2c9c0ed877f038e 0x32c038812a839f 0x72c61341b7836e 0x6743a041cb8e42) (w 0x30404880971202 0x2b2448040c18376 0x95c2e340c18182 0x4ac07d81550bae))) (q (q (w 0x6dc03889010332 0x3040ea80d10196 0x24404b81c480e3 0x2fec14f407180e2) (w 0xfc02389011712 0x73c0e081cb00e2 0x1dfc0ea8720808f 0x11c38481db038e)) (q (w 0x1c620d80478382 0x2cd45b98ba914a1 0x3040ef877e8183 0x1c402386eb039e) (w 0x11e02386eb0cc2 0x77437588730ed5 0x1b340e781c1166a 0x1dfa038c1cb008e)))) (q (q (q (w 0x11c366807103c2 0x11e02386cd121a 0x1c604880970e81 0x25e3d4804d0245) (w 0x155c2ea80550001 0x155c09983250032 0x1c2a060c093006e 0x1c42065c79503b6)) (q (w 0x18e207dc72f038e 0xb8c58683bf0092 0x3403d84f70257 0x1554212856e82ab) (w 0x55461a419985c6 0x304362819901f6 0x13ec5ab83b3008e 0x41c01f815e82ab))) (q (q (w 0xd741b1800e820f 0x41c320800f873a 0x4ba083c4990942 0x2c341df812b0092) (w 0x3ec0aa8c35020e 0x704362819905c6 0x2d5c1d980470182 0x41e0e3865a8093)) (q (w 0x4ac604802f0851 0x3c03d8107007e 0x11c0608049186a 0x3ec1d982e30332) (w 0x5540e08b570d8a 0x77c599400f89f6 0x1214504402f817e 0x12622e8a3e808f))))) (q (q (q (q (w 0x1ee3998cbd0db5 0x182a05fc0f1003d 0x1b6c3fb82270572 0x59207dc7ff0f1a) (w 0xc02083c8a51222 0xefa095c01f125e 0x229444b412f914a 0x57e452883882ab)) (q (w 0x2a0a005c8a50015 0x22943574165914a 0x53e452814e8333 0x29da0cec8a51249) (w 0x229453741b7914a 0x71e4528910838b 0x15020e5c8a516c1 0x229462741cf914a))) (q (q (w 0x55e452815683ab 0x2c320ebc8a517b1 0x229459f41d9914a 0x28e45280a283bb) (w 0x692039c8a500e5 0x56c0a441a5822a 0x1ba0adc419028e 0x184c05c81ab0326)) (q (w 0x18ac070406f8c02 0x154432c85ff00de 0x12242b185110aa6 0x91a070c2b902a6) (w 0x7fc01180db032a 0xa5c0d681ab0176 0x17d430a86030392 0x259c28180e10d4e)))) (q (q (q (w 0x151c2b140238572 0x17d446a810081b7 0xae4011868d0d0e 0x18ac30080b88047) (w 0x99c42c881300a2 0x17e401e40518572 0x9fc127814500de 0x259c28185630aca)) (q (w 0x1a7c05c80bb035a 0x20a4300861310d6 0x1ba01ec2b90c56 0x140c0a282470bf2) (w 0x184c43581ad12ce 0x2e635280da80df 0x2e4300806f0175 0xf414b881304ca))) (q (q (w 0x8c1d88003075e 0xe03f80510572 0x1124297807d0da5 0x10e42198521010a) (w 0x2f1433c86670d26 0xeb41d483a70242 0x8e0b687c30f82 0x26440f489dd1789)) (q (w 0xd0404187aa807b 0x1c9c369803d0de2 0x10e45b7807f010e 0x19ec33483390752) (w 0x1da411385270d2a 0x5b43e183a7075a 0x14607888e0807b 0x8c393809f030e)))))))) (q (q (q (q (q (q (q (w 0x7c0a88073006e 0x2a011c4310206 0x1cc06080ad16fe 0x5fc00f81510132) (w 0x5b401187bf064a 0xd0c3d5400b8206 0x15c404982df0f96 0x15540e3812f0a7e)) (q (w 0xf43df806d026a 0xbbc06083270332 0x1a5c31e801f02a2 0x1da404e82270a4e) (w 0x5b43e187c50016 0xaa005c3ad074e 0xe9c0a64023806e 0x26bc45f87c10756))) (q (q (w 0xeb41d380930f96 0xdc3e1800b0f8e 0x4c3c0400b82da 0x20642dd400b8016) (w 0x1b60f28b8e807b 0x23d2037c2270349 0x2c002407d8016 0x20e00585e8800b)) (q (w 0xed2042c00b09e9 0x2c45040878016 0x27e0058658813b 0x2d4205cc00b0451) (w 0x2c06f40bb8016 0x37e0058bb481b7 0x80a070c00b02d5 0x2c12241018016)))) (q (q (q (w 0x51600582488207 0x26a00ec00b0039 0x2c0ad409b8016 0xe401884408017) (w 0xe61d9885c8063 0x28ca0a6c4bf0d59 0x10441eb801300ce 0x10440b280a7000e)) (q (w 0x24dc0b24067814e 0x19c2ef89f90a56 0x19e2088007014e 0x29e0908cb31355) (w 0x1b120a9c41102c9 0x29402d80951512 0x49a02dc1c102a6 0x117400141278822))) (q (q (w 0xe366878f0f1a 0xcc32e83c114f1 0x102c6138c2102aa 0x29404a807f00ce) (w 0x49c00c805b02a6 0x13b423784e90026 0x2c5c5a340338822 0xfdc0498c870646)) (q (w 0x6402d81c507ba 0x29400980070282 0x124c093800d02a6 0x13a427d815509da) (w 0x89c0c240078822 0x1c8439a86c70e62 0x32a446a8048801b 0x18442a380270db2))))) (q (q (q (q (w 0x293407d884f119a 0xc405807f0242 0x1c0ea816d001a 0x102c27d802b03f6) (w 0x29404a807f00ce 0x4c00c805b02a6 0x13a424984ef024e 0xe019841109da)) (q (w 0x5b4001803700d1 0x1e1a3800a8007 0x52406b801701c1 0x2ad4542400d80a6) (w 0x1e540e98722802f 0xce43c8398804f 0x1261a381111329 0x102a02dcc170e45))) (q (q (w 0x6044e1406785aa 0x70401180698072 0x29b45ae4095803e 0x1b6c37d8c5914ba) (w 0x1ccc0da81d1039a 0x52c0954095812a 0x2ae403080b4814b 0x414030805c816b)) (q (w 0x32340ed8713016a 0x2543db8c8f1922 0xe202ec1c1003e 0xdcc0f5801f1572) (w 0xe44fd87a28073 0xaa030c1eb0252 0x22a43458183025a 0x7ac01c87a300c2)))) (q (q (q (w 0x12f404988028073 0xac1d980a480c3 0x4aa04ac03709de 0x12a4237801f14a6) (w 0x29d4307888509de 0xac3d180950e26 0x1e3401b87e10242 0x18401c87330766)) (q (w 0x1ffa04ac0370fc2 0x111440181c71066 0xf041e287d30126 0x2d40b687f6816b) (w 0x120c03f86851042 0x143388473090e 0x2934010875300a6 0x26ac071818b0956))) (q (q (w 0x19d4254868d0c2a 0x25402e85010d06 0x1ccc1d9878d0242 0x1601b87e10072) (w 0x1401b80610fc1 0x1bec26380ec800b 0x26d40bb4021800a 0x48c34685870c7a)) (q (w 0xb4c2b840398a02 0x16f4224852f018a 0x21dc43586b106be 0x1f8408a83290c76) (w 0xd1c010805d006e 0x1437d80931006 0x7c17783b30f1a 0x79c09f402182da)))))) (q (q (q (q (q (w 0x25620c808480c3 0x16f4280848d07ce 0x1834410868311ee 0xd1c41a81a90c1e) (w 0x2a05ac111098e 0xcac28285010036 0x18142f786830292 0x131c1a3860f0c1a)) (q (w 0xef408481f28017 0x2c03d8c1309f6 0x1d4c05a816102d2 0x84205805d0fd2) (w 0x44438980931006 0x1bec1d9878d0e66 0x35c070400b800a 0x14c04686070c26))) (q (q (w 0x12419484610c76 0x2c3d18a1705de 0x1743a987330222 0x1e341a380210816) (w 0x24c40184c70766 0x18438980050df6 0x2e38980050126 0x2c010c4fb032d)) (q (w 0xdc3f0400b8e26 0x1bec1d9878d022a 0x21c3544049800a 0x3fc07e83ef0832) (w 0x141428089130b7a 0x21ac35881470292 0xca431d88770c0e 0xd1c00f818b05de)))) (q (q (q (w 0x2c0248061898e 0x1437d80931006 0x1743f483b30f1a 0x2e134840a800b) (w 0x260a024cacf0815 0x6c003401d803a 0x1a0c0a4832b0a02 0x19d40b486090c7a)) (q (w 0x14e44448a230cfa 0x340c88500800f 0x18543048683028e 0x230c003867d0cea) (w 0x1e1a385391112 0x181c30986430289 0x27cc337809c801b 0x1ee04189508037))) (q (q (w 0x20e10081ff0531 0xe601c80b70d05 0x21e1f084850129 0x25657d811d0fb1) (w 0x2d9462881590095 0x2765238a4c8097 0x2d609080371749 0x1ea205bc1af0ddd)) (q (w 0x63427780e3823a 0x20ac306846f0d06 0x1d5a076c1a7035a 0x47207dc1ff0526) (w 0xe609084bd0072 0x139a07ec1c70889 0xe427785d701e6 0x1df45d287a9003e))))) (q (q (q (q (w 0x58401b8013009a 0x1c2405a892c81ff 0x13ec05240b58e32 0xddc00980b5020b) (w 0x2d607f816706f6 0x3fe22e82c30be1 0x4262af85450365 0x12f40d0819b0ff1)) (q (w 0xd0c5e58ba48223 0x7c613803705de 0x311405a8013183e 0x40a05acc4503a6) (w 0x1e62041c5f50106 0x155c14f40e981d2 0x8406a83008207 0x14c04680e1003e))) (q (q (w 0x1d0c1d98a4d1356 0x21c3ae4021831e 0x1a0c55184ab01c6 0x84307860d110a) (w 0x1e745d28121031e 0x294c00f40218f52 0x38c076846f09de 0x2214341807f1546)) (q (w 0x484307860d0386 0x162e78004810f 0x3562238a3d1465 0x28623480a10379) (w 0xcb419583090201 0x14e0298227011a 0xe419c8055152d 0x25d427383b909de)))) (q (q (q (w 0x2e9407280f5036e 0x7c00880370602 0x24c3d483b30efa 0x14c0d64011800a) (w 0xe630a863d0352 0xecc008810500b5 0x2d1a008c005034e 0xc042b880f50876)) (q (w 0xb4c5d0823f0552 0x239c0d640558766 0x1a3404384ab0eba 0x102c01c80210cfa) (w 0x1ea43d08cab00aa 0x6c400880c1003e 0xdc5d281210126 0x143be816d0316))) (q (q (w 0x88c15540218766 0x6b4196840b00fe 0x19f430a863d0072 0x1e6402581a105c6) (w 0x24c3d487a10042 0x48400f82ef0022 0x5b40c58037174a 0x861d980050efa)) (q (w 0x8402d800f0149 0x69c1d980050022 0x3bc00b8908801f 0x3082008c863015e) (w 0x1a400f400f801e 0x1ba010c00f002f 0x1e82025c67d0c7a 0x1bb436787a900ae))))))) (q (q (q (q (q (q (w 0x3c0f681eb000a 0x24c0b68c3b0042 0xdc08a8ba4800b 0x307c0638c1900c2) (w 0x7ac00280790116 0x16010800f03ce 0x102a010c28f0479 0x8bc2054055815a)) (q (w 0x16e167840a80af 0x102a034c28f04e5 0xb2c205407984de 0x236057840a810f) (w 0x102a052c2cd0815 0x2adc20540ad9466 0x38655d840a815f 0x102a076c8b30815))) (q (q (w 0x290420540ef95ee 0x4060ab840a81eb 0x2cc2091c28f1945 0x7742054127851e) (w 0x28e051840a8257 0x102a096c8630815 0x45c205413f94c6 0x44e089840a822f)) (q (w 0x2aa039c0730815 0x27dc20540ab851e 0x1b6036840a8283 0x102a050c0a10815) (w 0x35420540118022 0x18e01b806281ab 0x5a008c0030021 0x1600780050382)))) (q (q (q (w 0x7040dc86bd0375 0xecc3c6400f806e 0x143be85cf000a 0x11c06d40058766) (w 0x21ac0cd84fd00c6 0x1ac435c86c10cea 0x6c200bc5310b7a 0x1343ca8823006e)) (q (w 0x11e3d48005064a 0x11c42583790161 0x190c41482b7044e 0x19d400d4063909a) (w 0x19344bf8643091a 0x2da00dc3431782 0x21c403640b7958a 0x32c0f080af0d9e))) (q (q (w 0x70400287950ca6 0x19e03380a0815f 0x9a050c1e90279 0x3a2057c005015e) (w 0x1d741578223027e 0x18f4435839910ae 0x301c35d86b90c96 0xdc07f80190d9e)) (q (w 0x1e943ca8c510a62 0x13400f82ef183e 0x5b40028093064a 0x11c0b687a081b7) (w 0x11e04987a501b6 0x5cc0a58bfb0601 0x704192801f09f6 0x11c01386530196))))) (q (q (q (q (w 0x5cc0364027800a 0x1b6c4df838b018e 0xdc03180ff006a 0x30841a180c500ba) (w 0x307c61d85cf18a2 0x1405a8027188a 0xc0410d8514804f 0x2a540a5806d0312)) (q (w 0x9a023c4fb02e6 0x3112013c09302da 0x2d46104063800a 0x138408b406d800a) (w 0x7f405680d5004a 0x440338cab02ea 0x3041928005011a 0x25bc2de4011804e))) (q (q (w 0x19d4410839901ee 0x1a141c783150c96 0x193404b868d0d06 0x11e41e284ef01c6) (w 0x11c38580110f32 0x6c400f80f901e2 0x1e743d4804d0f42 0x5b403180050e86)) (q (w 0x9c03680370032 0x14340994011864a 0xab453280f501fa 0x2346558cb102ea) (w 0xdc0b680c1064a 0x11c00f4025804e 0x6a013c06d064a 0x741c5844b089a)))) (q (q (q (w 0x2d940638753078a 0x173c0458c51006a 0x9c60f83250032 0xdc0b680630022) (w 0x4613b806d004a 0x4405785cf00b9 0x6e19281048023 0x1d431d84ef02f5)) (q (w 0x89c00c803510ae 0x18c1928c51006e 0x5b400f82ef0022 0x173c0654011983e) (w 0x4402e80050036 0x994158884a800b 0x309c04980048023 0x6e1b980058026))) (q (q (w 0x291200ec0230009 0x285c27d8c130ce6 0x8e002817d0a86 0x12012c0d30009) (w 0x5f400240278132 0x11e0c38004806b 0x12026c37d0009 0xe0c002405d82e2)) (q (w 0x2e005800480c7 0x12033c0790009 0x384002406d945a 0x126024800480f3) (w 0x12045cb110009 0x6c1c840979366 0x2b65be80048133 0x12057cb870009)))))) (q (q (q (q (q (w 0x57400240b58202 0x31e4878004818b 0x12051c0a30009 0x17ec00240cb94fa) (w 0x36e291800481a7 0x12070c9990009 0x6c09240e3942e 0x3d6087800481d3)) (q (w 0x1207bc1510009 0xac00240f9833e 0x2a605480048057 0x1207ecb850009) (w 0x22b400240ff8282 0x14e00d8052800b 0x4aa00dc01b0071 0x3cc2ed403982ea))) (q (q (w 0x13ec43a8c13139e 0x4ea071c03501c6 0xf4401d815f01ce 0x9640a781fb0772) (w 0x21d401b80a504ae 0x13402a811300ae 0x3dc00f82070396 0x2c00e80e30152)) (q (w 0x39407a405780ce 0x21c08980ff004e 0x19c00580f90396 0x23840798aee810f) (w 0x15c005801f009a 0x2b42ec400b80ce 0x35401c8cb10512 0x3dc00f802700aa)))) (q (q (q (w 0x29a01cc0030016 0x1ff41e2880d13d2 0x1a0c04a811109de 0x13c4c788850cce) (w 0x2f2c30786110c1a 0x422027c1211356 0x1e3444d8531078a 0x1e3c3c9878b0f06)) (q (w 0x12f400b40558032 0x1cc439c8c970086 0x5e39a871b0e52 0x5c027816100c5) (w 0x6400f82ef00aa 0x62c01b802b0126 0x2d5a005c0390016 0x2c01b802b0046))) (q (q (w 0x25c5ab40178072 0x24c0058017003a 0x16c089400b8026 0x1ff407587d8802f) (w 0x33c44d84bd0e72 0x5c028402b8032 0x7c0268027016a 0x1e200bc00b00ce)) (q (w 0x5c00f802500e6 0x294040400b8016 0x9c09580ef022e 0x21c05f80f5004a) (w 0x18c09680ed0092 0x11c284808d0006 0x28c47040178016 0x11c00f80f701e2))))) (q (q (q (q (w 0x6ba005c00b002e 0x2f43c7401781d2 0xe605b87bc804b 0x2a021c5fd0729) (w 0x2214015400b82da 0x80407d87468093 0x13041a3803c809b 0x8c04b403d834a)) (q (w 0x13e1a48bf08047 0x1465ea88870341 0x1560dd8091015d 0x2bc0f4809118fd) (w 0x2840dd405580aa 0x1bca02bc091037e 0x1baa02dcb630c5a 0x19e4bd8cb9029a))) (q (q (w 0x1c845ad80170e71 0x32b43da40178dca 0x1bbc392877f0f5a 0x1bcc1a0878280e7) (w 0x206049890280f3 0x1bbc3da804b0071 0x1cc0498c888073 0x12e1aa800b02da)) (q (w 0x19a039c1371255 0x23c040800105de 0x19e19180190016 0x18ec43b80890019) (w 0x1e458d805b013a 0x1d2c379878316c6 0x6419180670f9e 0xd54005816d006e)))) (q (q (q (w 0x5b400b400d8096 0x3401b8019160a 0x36009818b06aa 0x31200bc0fd005d) (w 0x17402b800f0012 0xe2004c02f0736 0x6404987bd02da 0x4c3bf800b006e)) (q (w 0x1e0c08a8072801f 0x1c52017caff0de6 0x201c3f6802300c2 0xbc3c786fd02de) (w 0xdc00c80091632 0x3400580931912 0x1ac034402f801e 0x2c08a8b4700da))) (q (q (w 0x13bc31a4039808e 0x1be41138075064e 0xbbc00580390e02 0x2c6400c80c10002) (w 0x322401b800902da 0x34007802f0126 0x1401480aa8013 0x1c402b805503b2)) (q (w 0x4d4065806d03fa 0x11c06d80090046 0xdc0058093005e 0x1ef2002c013001a) (w 0x1dfc3dc87b50186 0x37c53940098dde 0x12a424388c701ae 0x31c401987310df2))))))))) (q (q (q (q (q (q (w 0xca41958aad044e 0x2084302804d004a 0x183441488770cea 0xadc42686430c8a) (w 0x6464480090646 0x121c18a8a14801b 0xf415882b31546 0x1d4402184c101d2)) (q (w 0x1fb43ab88071952 0x3439a878f0dfa 0x5b40498c890012 0x4c01b80190016) (w 0x1fc222400d8316 0x1c11383c1013a 0x1bbc3bf87b50f7a 0x322439287470f62))) (q (q (w 0x9c29f8cb4800f 0x30400080f70332 0x2ffc07b81028003 0x43c986cd1316) (w 0xc009800b119e 0x32443b806e8003 0x1b9439087310e72 0x71c0e780070002)) (q (w 0x341918019026a 0x4c644816d0016 0xdc26c8b19000a 0x1a340a140018126) (w 0xd54000400780ea 0xc64280ae8003 0x4e4013400d808e 0x3e00f80470006)))) (q (q (q (w 0x4c00080090032 0x2c0b68093000a 0x34c030870c8013 0x30400c812714b6) (w 0x40058009006e 0x1dfc37787b102da 0x24c3de80050026 0x18ec58c8bfc8013)) (q (w 0x43405f8329018e 0x7c05482ef001a 0x24c6448001001e 0x312011c0050026) (w 0xc0068135020e 0x208a006c0a9008e 0x2c3c7800f169a 0x1e2c0048c890002))) (q (q (w 0x24c011879302da 0x400680050026 0x5c0004005800a 0x600e80050382) (w 0x1eb43de80510f69 0x2602989aa800b 0x2c9415b89470235 0x1e4c3c787830f16)) (q (w 0x184c004400d8efe 0x2c313862b0bde 0x2ab2004c1210316 0x231c466800f8686) (w 0xb4007897a802f 0x2ec4d5400f811e 0x18ec042809f0c26 0x5424283c30832))))) (q (q (q (q (w 0x12ac08e875d065a 0x1a3417787491546 0x7c05480030cfa 0x1425e82270036) (w 0x1d1c3d887bd0f6a 0x16090818b0016 0x1a011c14300e9 0x2d8c3ec801b097a)) (q (w 0x7c177800f0fa2 0x1e090818b0016 0x2de404c816300f9 0x190c00882931356) (w 0x18ec43b80090c26 0xcb400b833f0676 0x201c55682b70162 0x1fcc3fe875f1006))) (q (q (w 0x7c17781210016 0x2a8c0a189ca8013 0x18ec0b0867b10d6 0xd0c25e89bb1796) (w 0x2600f82ef0012 0x15c403b82af002d 0x73c29f83d10262 0x30409a8199038e)) (q (w 0x3dc01380150012 0xc090800b003e 0xdc00c8005000e 0x50a002c09302da) (w 0xac02489d90d0a 0x13c05c40078032 0x183415884090c86 0x6ac40f87590e12)))) (q (q (q (w 0x263c38161006a 0x13b4032805f1799 0x75c007c8e1036e 0x112422886cd0012) (w 0x4003846f0346 0x2c9444d878d0efe 0x14408c800d078a 0x1e2c04987930f06)) (q (w 0xdc00c800b02da 0x1e00f80f7000a 0x10e415880590171 0x183c33280830356) (w 0xf1401580490cfa 0x102403d40098032 0x3a008c75910b2 0x1b340eb801102c2))) (q (q (w 0x11bc0d1844908a2 0x1c1a4807d0012 0x1e1c39f8001044a 0x34592878d0efe) (w 0x14408c811f078a 0x1e2c04987930f06 0xdc00c800b02da 0x1e00f80f7000a)) (q (w 0x14bc0eb81d90ae1 0x1dfc06e883d0d9a 0x1e0c1e2889b0f26 0x24c00681350f16) (w 0x2c00280370032 0x1c00f80f702da 0x149c2a484388013 0x189c31586910cd2)))))) (q (q (q (q (w 0xd2c1a4807d0532 0x1dfc3c380070012 0x47c1e28b250f1a 0x1e4c3c180510232) (w 0x2c0b6878b0126 0x1e00280370032 0x2603181610165 0x33406881ef0845)) (q (w 0x840188251042a 0x36000803f0016 0x135c51b80970215 0x4ba007c00101b2) (w 0x3c0ce840d026a 0x24086803b07a2 0x95401f80ab001a 0x318419c84490d9a))) (q (q (w 0x2c298882302f2 0x643c587930002 0x2a407b80371136 0x26001801f004e) (w 0x3c404588c913e9 0xa7c29f857104ae 0x1a3408e84ef1696 0x4c402286cd0136)) (q (w 0x4d40e38107039e 0x3dc01380090f1e 0x2c0b68001003e 0x1e4c3bf87870e7e) (w 0x1401b80190126 0x8a002c0070006 0x21ac01b8019097a 0x1cc411388570c76)))) (q (q (w 0x2c00f82ef02da 0x1439c87250e42 0x25a002c0130126 0xd427d80410246) (w 0x143ba8b570016 0x3140948c84800b 0x600080470006 0x2384070806b00d9)) (q (w 0x7c002804701e2 0xc00080048007 0x3a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4159 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z3397⟩,⟨Z305,(R u82 Z1103 82),(R Z2114 u97 97),Z3756⟩,⟨Z486,Z1282,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3938⟩,⟨(R u109 Z657 109),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2948,Z4036⟩⟩,⟨⟨(R u1 Z101 1),(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3505⟩,⟨Z336,Z1167,(R u98 Z2161 98),Z3829⟩,⟨Z531,(R u82 Z1334 82),(R (R Z2615 u55 55) u59 59),Z3964⟩,⟨(R Z721 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 (R u123 Z3051 123) 127),Z4059⟩⟩,⟨⟨Z174,Z970,(R Z2006 u111 111),Z3613⟩,⟨Z383,Z1200,Z2233,Z3881⟩,⟨Z564,Z1400,Z2697,Z3984⟩,⟨Z777,Z1746,(R u123 Z3100 123),Z4081⟩⟩,⟨⟨(R u65 Z231 65),Z1021,Z2040,Z3670⟩,⟨(R u1 Z423 1),Z1227,(R u109 Z2311 109),Z3916⟩,⟨Z618,Z1436,(R (R Z2881 u55 55) u64 64),Z4014⟩,⟨(R u48 Z797 48),(R u34 Z1800 34),Z3319,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z864 65) 82),Z1868,Z3439⟩,⟨Z314,(R u82 Z1115 82),(R u34 Z2128 34),Z3762⟩,⟨(R Z509 u66 66),(R u18 Z1290 18),(R (R Z2537 u97 97) u117 117),Z3944⟩,⟨(R u109 Z663 109),Z1501,Z2969,Z4043⟩⟩,⟨⟨(R u65 Z116 65),Z936,(R u98 Z1944 98),Z3540⟩,⟨Z343,(R (R Z1179 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3847⟩,⟨Z543,(R (R Z1364 u31 31) u59 59),Z2630,Z3969⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3061 123) 127),Z4063⟩⟩,⟨⟨Z185,(R u18 Z982 18),Z2011,Z3618⟩,⟨Z400,Z1212,Z2252,Z3899⟩,⟨Z590,Z1407,(R u61 Z2717 61),Z3988⟩,⟨Z782,Z1769,(R Z3123 u128 128),Z4097⟩⟩,⟨⟨(R u65 Z238 65),Z1051,Z2047,Z3686⟩,⟨(R u65 Z437 65),Z1232,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3922⟩,⟨Z632,Z1440,Z2901,Z4020⟩,⟨Z808,(R u34 Z1812 34),Z3325,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z902 82),(R u109 Z1893 109),Z3464⟩,⟨Z328,Z1135,(R u34 Z2137 34),Z3787⟩,⟨Z518,(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3954⟩,⟨Z678,(R Z1525 u62 62),(R u126 Z2998 126),Z4047⟩⟩,⟨⟨(R u65 Z126 65),Z950,Z1958,Z3560⟩,⟨Z347,Z1184,(R u123 Z2210 123),Z3858⟩,⟨Z547,(R u123 Z1371 123),Z2652,Z3975⟩,⟨Z751,(R u34 Z1715 34),Z3071,Z4071⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z997 82),(R u48 Z2020 48),Z3633⟩,⟨Z404,Z1216,Z2259,Z3903⟩,⟨Z606,Z1423,Z2756,Z4006⟩,⟨(R u48 Z786 48),Z1779,(R u126 Z3220 126),Z4108⟩⟩,⟨⟨Z275,(R Z1071 u117 117),Z2068,Z3703⟩,⟨(R u65 Z446 65),Z1248,(R u48 Z2342 48),Z3926⟩,⟨Z647,Z1445,(R (R Z2910 u119 119) u128 128),Z4027⟩,⟨Z815,(R u98 Z1826 98),Z3335,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z909 82),(R u34 Z1916 34),Z3489⟩,⟨Z332,(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3794⟩,⟨Z525,(R u82 Z1322 82),(R u98 (R u82 Z2586 82) 98),Z3959⟩,⟨Z702,(R (R Z1631 u31 31) u64 64),Z3015,Z4053⟩⟩,⟨⟨(R u65 Z130 65),Z963,(R (R Z1984 u47 47) u55 55),Z3577⟩,⟨Z377,Z1192,(R u48 Z2224 48),Z3863⟩,⟨Z556,Z1394,Z2680,Z3979⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),(R (R Z3093 u59 59) u64 64),Z4075⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1008 82),(R u48 Z2028 48),Z3641⟩,⟨(R u1 Z414 1),Z1223,(R Z2272 u112 112),Z3912⟩,⟨Z614,Z1428,(R u126 Z2799 126),Z4010⟩,⟨(R u48 Z792 48),Z1790,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4112⟩⟩,⟨⟨(R Z296 u66 66),Z1076,(R u109 Z2097 109),Z3721⟩,⟨(R u65 Z452 65),Z1268,(R u126 (R u109 Z2363 109) 126),Z3934⟩,⟨Z652,(R u61 Z1465 61),(R u61 Z2918 61),Z4031⟩,⟨(R Z826 u112 112),(R u98 Z1836 98),Z3353,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4160 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z3399⟩,⟨Z308,(R u82 Z1108 82),Z2117,Z3758⟩,⟨Z497,Z1285,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3940⟩,⟨Z658,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u123 Z2954 123),Z4038⟩⟩,⟨⟨(R u1 Z102 1),Z917,(R u98 Z1938 98),Z3506⟩,⟨Z340,(R Z1176 u95 95),(R u98 Z2163 98),Z3830⟩,⟨Z532,(R Z1337 u94 94),(R (R Z2616 u55 55) u59 59),Z3965⟩,⟨(R Z722 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 (R u123 Z3055 123) 127),(R Z4060 u117 117)⟩⟩,⟨⟨Z175,(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),Z3614⟩,⟨Z384,Z1202,(R u48 Z2235 48),Z3895⟩,⟨Z565,Z1401,(R u61 Z2705 61),Z3985⟩,⟨Z778,Z1754,(R u123 Z3101 123),Z4091⟩⟩,⟨⟨(R u65 Z232 65),Z1023,Z2041,Z3680⟩,⟨(R u1 Z424 1),Z1228,(R u109 Z2320 109),Z3918⟩,⟨Z619,Z1437,(R (R Z2883 u55 55) u64 64),Z4017⟩,⟨Z804,(R u34 Z1802 34),Z3321,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 (R u65 Z866 65) 82),(R Z1877 u45 45),Z3445⟩,⟨Z315,(R u82 Z1121 82),(R u34 Z2131 34),Z3763⟩,⟨(R Z510 u66 66),(R u18 Z1293 18),(R Z2538 u97 97),Z3945⟩,⟨(R u109 Z664 109),Z1503,(R Z2990 u62 62),Z4044⟩⟩,⟨⟨(R u65 Z117 65),Z940,(R u98 Z1948 98),Z3542⟩,⟨Z344,(R (R Z1180 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3848⟩,⟨Z544,(R (R Z1366 u31 31) u59 59),(R u123 Z2640 123),Z3970⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3062 123) 127),Z4065⟩⟩,⟨⟨Z187,(R u18 Z983 18),(R u48 Z2013 48),Z3619⟩,⟨Z401,Z1213,Z2253,Z3900⟩,⟨Z593,Z1412,(R u61 Z2718 61),Z3993⟩,⟨Z783,Z1770,(R u63 (R u61 Z3135 61) 63),Z4099⟩⟩,⟨⟨(R u65 Z239 65),Z1052,Z2053,Z3688⟩,⟨(R u65 Z440 65),Z1233,(R (R u109 Z2327 109) u125 125),Z3923⟩,⟨(R Z643 u45 45),Z1442,(R (R Z2906 u119 119) u128 128),Z4022⟩,⟨Z809,(R u34 Z1813 34),Z3327,(R Z4144 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z903 82),(R (R Z1901 u97 97) u117 117),Z3465⟩,⟨Z329,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3789⟩,⟨Z519,(R u18 Z1305 18),(R u34 (R u18 Z2561 18) 34),(R Z3956 u117 117)⟩,⟨Z680,Z1606,(R u126 Z3003 126),Z4048⟩⟩,⟨⟨(R u65 Z127 65),Z951,(R (R Z1979 u47 47) u55 55),Z3561⟩,⟨Z349,Z1187,(R u123 Z2212 123),Z3860⟩,⟨Z550,(R u123 Z1382 123),Z2653,(R Z3976 u117 117)⟩,⟨Z752,(R u34 Z1723 34),Z3086,Z4072⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z998 82),Z2021,Z3635⟩,⟨Z405,Z1217,Z2265,Z3904⟩,⟨Z607,Z1425,Z2757,(R Z4007 u117 117)⟩,⟨(R u48 Z787 48),Z1781,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4109 u117 117)⟩⟩,⟨⟨Z287,(R Z1072 u117 117),(R Z2089 u45 45),Z3706⟩,⟨(R u65 Z447 65),Z1260,(R u48 Z2344 48),Z3928⟩,⟨(R u109 Z648 109),Z1447,(R Z2911 u128 128),Z4028⟩,⟨Z817,(R u98 Z1827 98),Z3337,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z910 82),(R u34 Z1922 34),Z3493⟩,⟨Z333,Z1156,(R u98 Z2157 98),Z3799⟩,⟨Z528,(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),Z3961⟩,⟨(R Z718 u94 94),Z1649,(R u127 (R u123 Z3045 123) 127),Z4054⟩⟩,⟨⟨Z139,Z964,Z1988,Z3578⟩,⟨Z378,Z1196,(R u48 Z2228 48),Z3864⟩,⟨Z561,Z1395,Z2690,Z3981⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),Z4076⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1009 82),(R u48 Z2029 48),Z3642⟩,⟨(R u1 Z417 1),Z1224,(R Z2274 u112 112),(R Z3913 u117 117)⟩,⟨Z615,Z1430,(R Z2802 u117 117),Z4011⟩,⟨(R u48 Z793 48),Z1791,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4116⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1081 18),(R u109 Z2102 109),Z3722⟩,⟨Z455,Z1273,(R u126 (R u109 Z2365 109) 126),(R Z3935 u117 117)⟩,⟨(R u109 Z653 109),(R u61 Z1466 61),(R u61 Z2919 61),Z4032⟩,⟨(R Z827 u112 112),(R u98 Z1837 98),Z3359,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4162,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z859 65) 82),Z1850,Z3434⟩,⟨Z309,(R u82 Z1109 82),(R u34 Z2122 34),Z3760⟩,⟨Z498,Z1287,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3942⟩,⟨(R u109 Z659 109),(R (R Z1498 u94 94) u125 125),(R Z2963 u125 125),Z4039⟩⟩,⟨⟨(R u1 Z103 1),Z924,(R u98 Z1942 98),Z3536⟩,⟨Z341,(R (R Z1177 u95 95) u119 119),Z2170,Z3831⟩,⟨Z539,Z1341,(R (R Z2619 u55 55) u59 59),Z3966⟩,⟨(R Z723 u94 94),(R (R Z1657 u95 95) u128 128),(R u127 (R u123 Z3056 123) 127),Z4061⟩⟩,⟨⟨Z176,(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3616⟩,⟨Z389,Z1210,(R u48 Z2240 48),Z3896⟩,⟨Z574,Z1403,(R u61 Z2708 61),Z3986⟩,⟨Z780,Z1763,Z3112,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1027,Z2043,Z3683⟩,⟨(R u1 Z426 1),Z1230,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3919⟩,⟨Z620,Z1438,(R (R Z2884 u55 55) u64 64),Z4018⟩,⟨Z805,(R u34 Z1803 34),Z3323,Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 (R Z900 u2 2) 18),(R u109 Z1880 109),Z3460⟩,⟨Z317,(R Z1126 u94 94),(R u34 Z2134 34),Z3764⟩,⟨Z512,(R u18 Z1297 18),(R (R Z2539 u97 97) u117 117),Z3946⟩,⟨Z665,Z1512,(R u126 Z2992 126),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z118 65),Z948,(R u98 Z1949 98),Z3543⟩,⟨Z345,(R (R Z1181 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3849⟩,⟨Z545,(R (R Z1367 u31 31) u59 59),(R Z2643 u119 119),Z3973⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3063 123) 127),Z4067⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z985 18),(R u48 Z2016 48),Z3620⟩,⟨Z402,Z1214,Z2257,Z3901⟩,⟨Z594,Z1413,(R u61 Z2720 61),Z3995⟩,⟨(R u48 Z784 48),Z1777,(R u63 (R u61 Z3137 61) 63),Z4103⟩⟩,⟨⟨Z244,Z1057,Z2056,Z3690⟩,⟨(R u65 Z441 65),Z1234,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3924⟩,⟨Z645,Z1443,(R (R Z2907 u119 119) u128 128),Z4023⟩,⟨Z811,(R u34 Z1814 34),Z3328,Z4145⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z906 82),Z1905,Z3467⟩,⟨Z330,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3791⟩,⟨Z522,(R u18 Z1306 18),(R u98 (R u82 Z2577 82) 98),Z3957⟩,⟨Z690,(R (R Z1629 u31 31) u64 64),(R u126 Z3004 126),Z4050⟩⟩,⟨⟨(R u65 Z128 65),Z960,(R (R Z1982 u47 47) u55 55),Z3572⟩,⟨Z353,Z1190,(R Z2218 u111 111),Z3861⟩,⟨Z551,(R u123 Z1383 123),Z2670,Z3977⟩,⟨(R Z771 u95 95),(R u34 (R Z1729 u2 2) 34),Z3091,Z4073⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1000 82),(R u48 Z2025 48),Z3637⟩,⟨Z406,Z1218,Z2269,Z3906⟩,⟨Z612,Z1426,(R u126 Z2793 126),(R Z4008 u117 117)⟩,⟨Z789,Z1782,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4110⟩⟩,⟨⟨Z288,(R Z1074 u117 117),(R u109 Z2091 109),Z3716⟩,⟨(R u65 Z449 65),Z1262,(R (R Z2354 u45 45) u62 62),Z3929⟩,⟨Z650,(R u61 Z1454 61),Z2912,(R Z4029 u117 117)⟩,⟨Z820,(R u98 Z1828 98),Z3339,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z912 82),(R u98 Z1932 98),Z3495⟩,⟨Z334,Z1158,(R u98 Z2158 98),Z3823⟩,⟨Z529,(R u82 Z1328 82),Z2594,Z3962⟩,⟨Z719,(R (R Z1653 u94 94) u95 95),(R u127 (R u123 Z3049 123) 127),Z4057⟩⟩,⟨⟨(R Z165 u2 2),Z965,Z1997,Z3579⟩,⟨Z380,Z1197,(R u48 Z2229 48),Z3866⟩,⟨Z562,Z1398,Z2691,Z3982⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1742 98),(R (R Z3096 u59 59) u64 64),Z4077⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1011 82),(R u48 Z2031 48),Z3644⟩,⟨(R u1 Z420 1),Z1225,(R u109 Z2307 109),Z3914⟩,⟨Z616,Z1432,Z2859,Z4012⟩,⟨(R u48 Z795 48),(R Z1796 u97 97),Z3317,Z4117⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1087 18),(R u109 Z2103 109),Z3724⟩,⟨Z471,Z1274,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3936⟩,⟨(R u109 Z654 109),Z1490,(R u123 Z2941 123),Z4034⟩,⟨(R Z829 u112 112),(R u98 Z1838 98),Z3375,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z862 65) 82),Z1852,Z3437⟩,⟨Z310,(R u82 Z1114 82),(R u34 Z2125 34),Z3761⟩,⟨(R Z507 u66 66),Z1288,(R (R u48 Z2461 48) u64 64),Z3943⟩,⟨(R u109 Z660 109),(R (R Z1499 u95 95) u125 125),Z2965,Z4042⟩⟩,⟨⟨(R u65 Z115 65),Z935,(R u98 Z1943 98),Z3539⟩,⟨Z342,(R Z1178 u119 119),(R (R Z2191 u47 47) u59 59),Z3832⟩,⟨Z542,(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3967⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3057 123) 127),Z4062⟩⟩,⟨⟨Z184,(R u18 Z973 18),(R (R Z2010 u111 111) u119 119),Z3617⟩,⟨Z391,Z1211,(R u48 Z2242 48),Z3897⟩,⟨Z588,Z1404,(R u61 Z2709 61),Z3987⟩,⟨(R u48 Z781 48),Z1768,Z3113,Z4095⟩⟩,⟨⟨(R u65 Z237 65),Z1039,Z2044,Z3684⟩,⟨(R u65 Z434 65),Z1231,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3921⟩,⟨Z621,Z1439,Z2898,Z4019⟩,⟨Z806,(R u34 Z1811 34),Z3324,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z901 82),(R u109 Z1887 109),Z3463⟩,⟨Z320,Z1129,(R u34 Z2135 34),Z3784⟩,⟨Z513,(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3950⟩,⟨Z671,Z1514,(R u126 Z2997 126),Z4046⟩⟩,⟨⟨(R u65 Z125 65),Z949,(R u98 Z1950 98),Z3559⟩,⟨Z346,Z1182,(R u123 Z2199 123),Z3854⟩,⟨Z546,Z1369,Z2647,Z3974⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1714 34),(R u123 Z3068 123),Z4068⟩⟩,⟨⟨Z194,(R u18 Z986 18),(R u48 Z2019 48),Z3632⟩,⟨Z403,Z1215,Z2258,Z3902⟩,⟨Z605,Z1421,Z2753,Z3996⟩,⟨Z785,Z1778,(R u63 (R u61 Z3139 61) 63),Z4106⟩⟩,⟨⟨(R Z272 u2 2),Z1063,Z2064,Z3697⟩,⟨(R u65 Z443 65),Z1235,Z2329,Z3925⟩,⟨Z646,Z1444,(R (R Z2909 u119 119) u128 128),Z4026⟩,⟨Z814,(R u34 Z1815 34),Z3333,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z907 82),(R u34 Z1910 34),Z3488⟩,⟨Z331,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3792⟩,⟨Z524,(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3958⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),(R u126 Z3010 126),Z4051⟩⟩,⟨⟨(R u65 Z129 65),Z962,(R (R Z1983 u47 47) u55 55),Z3575⟩,⟨Z363,Z1191,Z2223,Z3862⟩,⟨Z555,(R Z1388 u95 95),Z2679,Z3978⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),(R (R Z3092 u59 59) u64 64),(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1007 82),(R u48 Z2026 48),Z3639⟩,⟨(R u1 Z411 1),Z1222,(R Z2270 u112 112),Z3907⟩,⟨Z613,Z1427,(R u126 Z2794 126),Z4009⟩,⟨(R u48 Z790 48),Z1789,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4111⟩⟩,⟨⟨(R Z295 u66 66),(R Z1075 u117 117),(R u109 Z2096 109),Z3719⟩,⟨(R u65 Z450 65),Z1267,(R u126 (R u109 Z2361 109) 126),Z3933⟩,⟨(R u109 Z651 109),(R u61 Z1457 61),(R u61 Z2917 61),Z4030⟩,⟨(R Z825 u112 112),(R u98 Z1829 98),Z3352,(R Z4153 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z914 82),(R u98 Z1936 98),Z3496⟩,⟨Z335,Z1161,(R u98 Z2160 98),Z3826⟩,⟨Z530,(R u82 Z1329 82),Z2604,Z3963⟩,⟨(R Z720 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 (R u123 Z3050 123) 127),Z4058⟩⟩,⟨⟨Z172,Z967,(R (R Z2005 u111 111) u119 119),Z3602⟩,⟨Z382,Z1199,(R u48 Z2230 48),Z3868⟩,⟨Z563,Z1399,Z2692,Z3983⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z3099 123),Z4079⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1012 82),Z2034,Z3651⟩,⟨(R u1 Z421 1),Z1226,(R u109 Z2309 109),Z3915⟩,⟨Z617,Z1433,(R (R Z2880 u55 55) u64 64),Z4013⟩,⟨(R u48 Z796 48),Z1799,Z3318,Z4118⟩⟩,⟨⟨Z300,(R u18 Z1095 18),(R u109 Z2109 109),Z3745⟩,⟨Z472,Z1280,(R u48 (R Z2457 u47 47) 48),Z3937⟩,⟨Z656,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u123 Z2942 123),Z4035⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z3380,(R Z4158 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
