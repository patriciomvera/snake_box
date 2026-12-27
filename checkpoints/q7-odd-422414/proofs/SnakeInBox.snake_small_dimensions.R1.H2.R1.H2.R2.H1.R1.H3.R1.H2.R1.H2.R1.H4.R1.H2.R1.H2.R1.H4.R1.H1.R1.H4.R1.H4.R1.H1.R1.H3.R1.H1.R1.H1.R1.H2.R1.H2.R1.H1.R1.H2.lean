import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s791320 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103916399648923) (lf 1044962122311188646) (lf 126454307012636)) (node (lf 82209907429036952849072136) (lf 15638012103) (lf 1666395641519816754) (lf 12483076154)) (node (lf 1286173) (lf 133605361361107) (lf 3326247) (lf 131957099724906)) (node (lf 90067113590792198824411146) (lf 53332555767837) (lf 3539313) (lf 90067113590792198824411146))) (node (node (lf 11208351879) (lf 16980091067) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 14161240211) (lf 120410282221707) (lf 8389566517) (lf 15705071722)) (node (lf 88521357615255) (lf 16443449557) (lf 3424585) (lf 88521357615255)) (node (lf 12685025453) (lf 123709890863261) (lf 3375485) (lf 12685025453))) (node (node (lf 11476787339) (lf 680003) (lf 110016824868412175078228012) (lf 1876003)) (node (lf 14429642899) (lf 44535523139655) (lf 1711436585126035516) (lf 16912449614)) (node (lf 10805829789) (lf 6510288983) (lf 3440987) (lf 10805829789)) (node (lf 11745419407) (lf 123709890961569) (lf 123154966773776) (lf 11745419407))) (node (node (lf 43432789811215) (lf 1630279) (lf 1925351) (lf 117659421818926)) (node (lf 120407194837147) (lf 132506252353737) (lf 3547567) (lf 126458870415456)) (node (lf 1466531) (lf 1558295504352788506) (lf 3424615) (lf 1466531)) (node (lf 12550824083) (lf 827491) (lf 15033171992) (lf 12550824083)))) (node (node (node (lf 1597575) (lf 103366643826842) (lf 7047274569) (lf 10603487262)) (node (lf 114910844559501) (lf 14564270217) (lf 134706483585203) (lf 131953878499386)) (node (lf 85837127663781805736280076) (lf 133605361344659) (lf 3211569) (lf 138554572243056)) (node (lf 129205167038635) (lf 68725718556701) (lf 3473779) (lf 129205167038635))) (node (node (lf 7305658333200028598407) (lf 16980091053) (lf 15906726091) (lf 138549069316126)) (node (lf 46731190509587) (lf 1679437) (lf 134706416615636) (lf 16241942642)) (node (lf 87971601760398) (lf 9003002018649834406036) (lf 3440975) (lf 87971601760398)) (node (lf 15906349229) (lf 8265136760400524181660) (lf 3473789) (lf 15906349229))) (node (node (lf 13624500363) (lf 1728707) (lf 139104127639757) (lf 15704342563)) (node (lf 14429642887) (lf 1504245711217672206) (lf 139104597410012) (lf 131955757547606)) (node (lf 15100813471) (lf 6510288921) (lf 3375457) (lf 15100813471)) (node (lf 62125695688721) (lf 123709823844512) (lf 131951059927056) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 47834057990151) (lf 1974385) (lf 15369355310)) (node (lf 102815008776339) (lf 1080987069898653840) (lf 3522841) (lf 138553498501216)) (node (lf 1876141) (lf 120960977617098) (lf 3391851) (lf 1876141)) (node (lf 4094074931) (lf 1876195) (lf 16107044888) (lf 4094074931)))) (node (node (node (lf 1335443) (lf 33539064504349) (lf 62129453998121) (lf 10603749406)) (node (lf 1204243) (lf 50033081294923) (lf 134156727763122) (lf 14362894422)) (node (lf 121506840682651) (lf 8929206034056095482002) (lf 3277117) (lf 121506840682651)) (node (lf 6862972516324592599178) (lf 139103322218715) (lf 3408249) (lf 6862972516324592599178))) (node (node (lf 13422895238) (lf 483375) (lf 15772246187) (lf 12483584058)) (node (lf 14228357269) (lf 14832738507) (lf 25233883240) (lf 14630469710)) (node (lf 18144022470673) (lf 1540279456911376406) (lf 3342675) (lf 18144022470673)) (node (lf 3288719403) (lf 9298167940976408625308) (lf 86871082516496) (lf 3288719403))) (node (node (lf 42333143965709) (lf 1679555) (lf 132507057627309) (lf 16241279011)) (node (lf 10330573015638421438472) (lf 53331750412305) (lf 1139544861982818492) (lf 14630559834)) (node (lf 15100813457) (lf 123159866687700) (lf 3490145) (lf 15100813457)) (node (lf 11879702673) (lf 63229100089443) (lf 10603446296) (lf 11879702673))) (node (node (lf 96217938911371) (lf 127008023044231) (lf 1657386792527921200) (lf 133052584837166)) (node (lf 120409073901723) (lf 47834460741651) (lf 3522847) (lf 15705350250)) (node (lf 10847144904496058220550) (lf 120410617757850) (lf 3178861) (lf 10847144904496058220550)) (node (lf 1466519) (lf 1892455) (lf 10940022812) (lf 1466519)))) (node (node (node (lf 1543626759) (lf 68723570745373) (lf 1925227) (lf 119857371365406)) (node (lf 10403111059) (lf 58829979639883) (lf 8389566579) (lf 1876035)) (node (lf 8117414157133615939724) (lf 14564368595) (lf 3195205) (lf 8117414157133615939724)) (node (lf 7315267629) (lf 139103053766813) (lf 3506553) (lf 7315267629))) (node (node (lf 5033517067) (lf 1548449) (lf 62129722712141) (lf 14362632278)) (node (lf 47830836387863) (lf 15906513101) (lf 68727329235005) (lf 15435874382)) (node (lf 53328528777241) (lf 118761685926038) (lf 3424599) (lf 53328528777241)) (node (lf 3154436111) (lf 1585320401323032608) (lf 13087408144) (lf 3154436111))) (node (node (lf 918820095555379338) (lf 1876169) (lf 9298240007367613317292) (lf 102266258800686)) (node (lf 50031738724379) (lf 62127843385361) (lf 3326211) (lf 131956025983066)) (node (lf 417827) (lf 1794139) (lf 3309923) (lf 417827)) (node (lf 16174686353) (lf 8634112179769926238370) (lf 1597464) (lf 16174686353))) (node (node (lf 1187857) (lf 7047028807) (lf 1085497268139327664) (lf 12482887738)) (node (lf 8043492070650799079562) (lf 102158438002440724053245970) (lf 3309861) (lf 128658296356966)) (node (lf 1035923583015338118) (lf 51133398294557) (lf 3441009) (lf 1035923583015338118)) (node (lf 4094124075) (lf 1612345298024710182) (lf 10469621788) (lf 4094124075))))) (node (node (node (node (lf 1138823) (lf 102816351084699) (lf 1908841) (lf 128653330300956)) (node (lf 88520417992845) (lf 14564335817) (lf 1666395641519685682) (lf 15369453626)) (node (lf 51131384569883) (lf 133605361377491) (lf 3162411) (lf 133056611369066)) (node (lf 102816082665643) (lf 68725987057741) (lf 3359091) (lf 102816082665643))) (node (node (lf 13355835527) (lf 139100906021037) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 14161436819) (lf 129207314768011) (lf 7852433461) (lf 16107044931)) (node (lf 88521357615247) (lf 14564368533) (lf 3457357) (lf 88521357615247)) (node (lf 11879686285) (lf 139103322218653) (lf 3391869) (lf 11879686285))) (node (node (lf 13624270987) (lf 811075) (lf 139104396091627) (lf 1876131)) (node (lf 10671546503) (lf 1504246261309063238) (lf 139104664527069) (lf 123159664394326)) (node (lf 123705863954589) (lf 5973401625) (lf 3473755) (lf 123705863954589)) (node (lf 792729753094504590) (lf 123709890896033) (lf 15369109520) (lf 792729753094504590))) (node (node (lf 43433863553039) (lf 47834058006599) (lf 1925295) (lf 119858445107246)) (node (lf 102814874558611) (lf 132506252353681) (lf 3383707) (lf 128657893703776)) (node (lf 1859747) (lf 121510733439179) (lf 3457383) (lf 1859747)) (node (lf 16308986035) (lf 860261) (lf 1875992) (lf 16308986035)))) (node (node (node (lf 1204363) (lf 103366643761306) (lf 7047274537) (lf 10940039198)) (node (lf 6493974569610265067656) (lf 15638012041) (lf 133605898215603) (lf 133053390143546)) (node (lf 85837127663781805736230924) (lf 8043744303020015894674) (lf 3162419) (lf 138554706460786)) (node (lf 102816082649227) (lf 68725718491165) (lf 3506547) (lf 102816082649227))) (node (node (lf 22541666230281) (lf 16980091037) (lf 15906726059) (lf 11677319203)) (node (lf 29139004497941) (lf 7315496973) (lf 138554908639444) (lf 16912449603)) (node (lf 87421510402190) (lf 1761367) (lf 3457359) (lf 87421510402190)) (node (lf 15906218125) (lf 9298167940976811344028) (lf 3383707) (lf 15906218125))) (node (node (lf 7453250302387237781643) (lf 1859779) (lf 139104127639725) (lf 15704809578)) (node (lf 48929945346057) (lf 1712209) (lf 139104597409980) (lf 133055269191766)) (node (lf 10805813393) (lf 5973286937) (lf 3408225) (lf 10805813393)) (node (lf 62125695639569) (lf 123709823778976) (lf 133050571571216) (lf 62125695639569))) (node (node (lf 87420906365063) (lf 56630151012359) (lf 62129722695729) (lf 126455514972206)) (node (lf 120407194820755) (lf 1080987069898621072) (lf 3522845) (lf 15435874405)) (node (lf 15302230178) (lf 990912328639266970) (lf 3441003) (lf 15302230178)) (node (lf 7852171315) (lf 1908965) (lf 16241279000) (lf 7852171315)))) (node (node (node (lf 1597587) (lf 68723570860085) (lf 131957033582820) (lf 13087522846)) (node (lf 1812127763) (lf 58829174317131) (lf 1099011914909499570) (lf 14630469699)) (node (lf 6936696433977169445004) (lf 1744981) (lf 3350935) (lf 6936696433977169445004)) (node (lf 8633859947400709554314) (lf 123709890977949) (lf 3424633) (lf 8633859947400709554314))) (node (node (lf 1138699) (lf 483359) (lf 1062978719843958954) (lf 1597603)) (node (lf 1237015) (lf 15906480331) (lf 25233883224) (lf 15033172046)) (node (lf 18144022437905) (lf 1540278906820018198) (lf 3424597) (lf 18144022437905)) (node (lf 3288719399) (lf 1843297) (lf 10939924496) (lf 3288719399))) (node (node (lf 112711552835723) (lf 1745091) (lf 139104127393965) (lf 16241680498)) (node (lf 1269787) (lf 62127843434513) (lf 3162371) (lf 15369715802)) (node (lf 1008894837821505680) (lf 119311374647496) (lf 3514795) (lf 1008894837821505680)) (node (lf 16174686383) (lf 106993846205060452603936802) (lf 1335320) (lf 16174686383))) (node (node (lf 96217938911367) (lf 1035937878814244998) (lf 1657386792527724592) (lf 138550143057966)) (node (lf 120409073868947) (lf 63227623530515) (lf 3178789) (lf 16108003440)) (node (lf 11745419399) (lf 1810525) (lf 3285391) (lf 11745419399)) (node (lf 1368215) (lf 1612345848116297798) (lf 95667980976156) (lf 1368215)))) (node (node (node (lf 4765048839) (lf 11658617006051033448476) (lf 59930565173323) (lf 123155906297886)) (node (lf 12013723795) (lf 50033081278475) (lf 7852679253) (lf 1876163)) (node (lf 8117414157133615890572) (lf 14832804051) (lf 3293509) (lf 8117414157133615890572)) (node (lf 11879686315) (lf 139103322218709) (lf 3539321) (lf 11879686315))) (node (node (lf 9597722763) (lf 1450145) (lf 62129722712109) (lf 14630469667)) (node (lf 47830433718279) (lf 14027432077) (lf 1711436585663037532) (lf 15704342606)) (node (lf 53328528777233) (lf 118761685827734) (lf 3473751) (lf 53328528777233)) (node (lf 11142049619144025096206) (lf 1585320401054597152) (lf 9664315408) (lf 11142049619144025096206))) (node (node (lf 1171471) (lf 1745101) (lf 1974507) (lf 11677491246)) (node (lf 87421711769747) (lf 62128917192721) (lf 3350935) (lf 133055537627226)) (node (lf 811043) (lf 1558296054712647754) (lf 3342691) (lf 811043)) (node (lf 1080961229026328720) (lf 8929260084949279064226) (lf 639000) (lf 1080961229026328720))) (node (node (lf 26939175837705) (lf 99135754527527676485877768) (lf 1990771) (lf 117660227125306)) (node (lf 8043618172539944263826) (lf 102158438020455122562727954) (lf 3326245) (lf 131956831289446)) (node (lf 3288670247) (lf 68725718605901) (lf 3457393) (lf 3288670247)) (node (lf 3959840795) (lf 15504007335) (lf 119857237147676) (lf 3959840795))))) (node (node (node (node (lf 1204359) (lf 846779546229620890) (lf 7584161895) (lf 131951865233436)) (node (lf 97316511015053) (lf 14027399305) (lf 1666395090623021106) (lf 126456320278586)) (node (lf 51131384569877) (lf 120410953375891) (lf 3309867) (lf 138554169589866)) (node (lf 96218878664843) (lf 53332555702301) (lf 3391859) (lf 96218878664843))) (node (node (lf 11208417415) (lf 139100906021021) (lf 1630361895557480490) (lf 131951999451166)) (node (lf 7748434236364146507923) (lf 981896882577490058) (lf 139104664576213) (lf 16107724912)) (node (lf 87971601793174) (lf 16443482325) (lf 3359055) (lf 87971601793174)) (node (lf 15906250925) (lf 139103053717661) (lf 3416479) (lf 15906250925))) (node (node (lf 11476885643) (lf 1630403) (lf 132507057873101) (lf 15435874339)) (node (lf 118208171532423) (lf 1504246261309063182) (lf 139104664527037) (lf 15369683030)) (node (lf 10805829777) (lf 5973385241) (lf 3490139) (lf 10805829777)) (node (lf 1450033) (lf 123709622460577) (lf 126453501706256) (lf 1450033))) (node (node (lf 43433863667727) (lf 56630151028807) (lf 1892527) (lf 123156980039726)) (node (lf 102814874558603) (lf 1008921229187940496) (lf 3490065) (lf 131956428636256)) (node (lf 10773348927599370633250) (lf 121510733439131) (lf 3506535) (lf 10773348927599370633250)) (node (lf 16308920467) (lf 893029) (lf 15435874328) (lf 16308920467)))) (node (node (node (lf 1335435) (lf 102816283967642) (lf 7584161865) (lf 95668115193886)) (node (lf 7674638256168252850316) (lf 8560262142083443769480) (lf 134156727894226) (lf 138550948364346)) (node (lf 88521223397517) (lf 8929188018558074372242) (lf 3309875) (lf 88521223397517)) (node (lf 129205167055019) (lf 123709890978005) (lf 3539315) (lf 129205167055019))) (node (node (lf 40133852274697) (lf 139100905906333) (lf 15772442827) (lf 11678277678)) (node (lf 10470203538) (lf 100344827939109294114947084) (lf 7852597337) (lf 16913031292)) (node (lf 1318945) (lf 1540279456911474758) (lf 3490127) (lf 1318945)) (node (lf 8707709976289488486540) (lf 9298167940976811278492) (lf 9663873040) (lf 8707709976289488486540))) (node (node (lf 15944059559947) (lf 11953940565911115726914) (lf 130307900154029) (lf 16107044899)) (node (lf 10330573015638421454868) (lf 44535523123217) (lf 139104597278908) (lf 138552827412566)) (node (lf 123705863938193) (lf 123709622509781) (lf 3440993) (lf 123705863938193)) (node (lf 11215841098488869093392) (lf 123709555343520) (lf 138548129792016) (lf 11215841098488869093392))) (node (node (lf 96216999387271) (lf 118210990497927) (lf 62129454063665) (lf 128654538260526)) (node (lf 102815008776331) (lf 1728595) (lf 3440927) (lf 15436914790)) (node (lf 1368103) (lf 120960977617050) (lf 3457387) (lf 1368103)) (node (lf 7852236853) (lf 1941733) (lf 16912449560) (lf 7852236853)))) (node (node (node (lf 873787397950750854) (lf 68723570860061) (lf 128108541542600) (lf 10603839518)) (node (lf 5570224147) (lf 58829979623499) (lf 133605831098546) (lf 14631329882)) (node (lf 8117288054694580748428) (lf 7852433491) (lf 3547567) (lf 8117288054694580748428)) (node (lf 1417261) (lf 139103053766869) (lf 3449251) (lf 1417261))) (node (node (lf 5033287691) (lf 385055) (lf 1941613) (lf 639011)) (node (lf 17044108140563) (lf 13758980237) (lf 25233784920) (lf 827470)) (node (lf 53328528793625) (lf 119311441748119) (lf 3359063) (lf 53328528793625)) (node (lf 26941189316623) (lf 1585320401323098192) (lf 95667175669776) (lf 26941189316623))) (node (node (lf 95118293082253) (lf 1679561) (lf 9298240007368016167116) (lf 16912449571)) (node (lf 50029859676187) (lf 62127843418129) (lf 3195139) (lf 126458467762266)) (node (lf 319523) (lf 123159866687688) (lf 3539297) (lf 319523)) (node (lf 11879686289) (lf 106994141352965631956762658) (lf 11677319192) (lf 11879686289))) (node (node (lf 711647915559436422) (lf 1035945575395639430) (lf 1657386792259289136) (lf 12482797626)) (node (lf 120409073868939) (lf 63228026216531) (lf 3195173) (lf 16242221170)) (node (lf 15503581351) (lf 68725987057755) (lf 3375473) (lf 15503581351)) (node (lf 11946737814) (lf 1612345848116297766) (lf 102265050841116) (lf 11946737814)))) (node (node (node (lf 9597689991) (lf 12685107373) (lf 59930564976683) (lf 10604027934)) (node (lf 14161207443) (lf 58829174300683) (lf 7852679221) (lf 15435874371)) (node (lf 1302559) (lf 16443416787) (lf 3342661) (lf 1302559)) (node (lf 12684992683) (lf 123709890928797) (lf 3187075) (lf 12684992683))) (node (node (lf 10403029131) (lf 12617908384) (lf 68727060930637) (lf 14631067738)) (node (lf 10671546515) (lf 15906611405) (lf 1711436585663037500) (lf 16107044942)) (node (lf 53328528744465) (lf 118211594469526) (lf 3359067) (lf 53328528744465)) (node (lf 97318524477583) (lf 12986944727638820388896) (lf 117657408552976) (lf 97318524477583))) (node (node (lf 43431850270727) (lf 1876181) (lf 1974503) (lf 13087653934)) (node (lf 87421711769739) (lf 132506252353741) (lf 3449251) (lf 138553095848026)) (node (lf 1368227) (lf 1558296054712647706) (lf 3359079) (lf 1368227)) (node (lf 1466419) (lf 8929278099347788546210) (lf 14362001432) (lf 1466419))) (node (node (lf 82209907356971112272592904) (lf 14027399367) (lf 64329148555347) (lf 119859250413626)) (node (lf 8043618172539944263818) (lf 120410953392339) (lf 3211559) (lf 133056342933606)) (node (lf 7046832169) (lf 51133398229021) (lf 3482023) (lf 7046832169)) (node (lf 11584825526706189451290) (lf 127008828350631) (lf 123155772080156) (lf 11584825526706189451290))))) (node (node (node (node (lf 1335431) (lf 103366643826858) (lf 62129454243913) (lf 138548935098396)) (node (lf 114909770817679) (lf 15638143177) (lf 134706483716275) (lf 128655343566906)) (node (lf 51131384569869) (lf 133605092909203) (lf 3522863) (lf 133057014022256)) (node (lf 102815948431499) (lf 68725987057693) (lf 3424627) (lf 102815948431499))) (node (node (lf 13356032135) (lf 12684992669) (lf 15906726115) (lf 133051511095326)) (node (lf 15944596496403) (lf 1053954476615417994) (lf 138554908754148) (lf 16241279043)) (node (lf 87971601793166) (lf 14832803989) (lf 3408207) (lf 87971601793166)) (node (lf 12684992653) (lf 139103053652125) (lf 3441021) (lf 12684992653))) (node (node (lf 13624369291) (lf 1663171) (lf 132507057873069) (lf 15436374118)) (node (lf 14429708439) (lf 1504246261309030414) (lf 139104664395965) (lf 126458199326806)) (node (lf 123705863954577) (lf 53332287234073) (lf 3318163) (lf 123705863954577)) (node (lf 62125695688745) (lf 123709823844560) (lf 128652524994576) (lf 62125695688745))) (node (node (lf 87420906365067) (lf 56630687948871) (lf 131957100691630) (lf 11677769774)) (node (lf 120409073885339) (lf 1080978823225868432) (lf 3522833) (lf 133055940280416)) (node (lf 1417379) (lf 121510733373595) (lf 3359083) (lf 1417379)) (node (lf 1089973376418857106) (lf 958565) (lf 15704342552) (lf 1089973376418857106)))) (node (node (node (lf 1597579) (lf 1548349) (lf 7584161833) (lf 102265185058846)) (node (lf 7674638256168252833928) (lf 1663051) (lf 134156727894194) (lf 1597518)) (node (lf 103914654638235) (lf 8929206032956583854226) (lf 3522875) (lf 103914654638235)) (node (lf 129205167022219) (lf 123709890977997) (lf 3375481) (lf 129205167022219))) (node (node (lf 9664798854) (lf 1135011022429847708) (lf 15772442795) (lf 12482723875)) (node (lf 14228299922) (lf 14027432139) (lf 206715971502168) (lf 14362001486)) (node (lf 18144022470681) (lf 1540279456911474710) (lf 3162451) (lf 18144022470681)) (node (lf 1433647) (lf 9298154428528259072156) (lf 85771570872336) (lf 1433647))) (node (node (lf 24740957921293) (lf 1646787) (lf 139104396091565) (lf 16107462768)) (node (lf 10330573015638421454856) (lf 62128917192783) (lf 139104060407996) (lf 123159932829786)) (node (lf 15100813469) (lf 123709622509769) (lf 3473761) (lf 15100813469)) (node (lf 11879702701) (lf 1859683) (lf 10469212184) (lf 11879702701))) (node (node (lf 96217938927759) (lf 127007083520135) (lf 1657386792527921232) (lf 131953073193006)) (node (lf 120407194820747) (lf 50033618231379) (lf 3473695) (lf 15704342629)) (node (lf 10846892702916925472774) (lf 120960977551514) (lf 3506539) (lf 10846892702916925472774)) (node (lf 1466535) (lf 2007269) (lf 86871887822876) (lf 1466535)))) (node (node (node (lf 1105927) (lf 68723570810909) (lf 131957033566408) (lf 117658348077086)) (node (lf 10134659219) (lf 58829040082955) (lf 2007157) (lf 15033983072)) (node (lf 8117414157133615939732) (lf 102762974726248130400632852) (lf 3178821) (lf 8117414157133615939732)) (node (lf 4094042157) (lf 139103053766861) (lf 3473785) (lf 4094042157))) (node (node (lf 5033385995) (lf 1548465) (lf 68727060930667) (lf 1335374)) (node (lf 47830433718291) (lf 14832771277) (lf 2072701) (lf 1876046)) (node (lf 18143888220177) (lf 118761685926086) (lf 3408215) (lf 18143888220177)) (node (lf 3154468903) (lf 1585320401323098144) (lf 102264245534736) (lf 3154468903))) (node (node (lf 774704907479523466) (lf 1745097) (lf 8855504637150434525356) (lf 16912769148)) (node (lf 32437539397643) (lf 53331750363153) (lf 3293443) (lf 128657491050586)) (node (lf 352291) (lf 123159866671304) (lf 3162467) (lf 352291)) (node (lf 16174686381) (lf 106994141370980030466244642) (lf 12482723864) (lf 16174686381))) (node (node (lf 783705509597364358) (lf 1646665) (lf 16175177937) (lf 13087752250)) (node (lf 6862900449933387776138) (lf 50033618214931) (lf 3260709) (lf 16913309820)) (node (lf 15503515783) (lf 53332555816989) (lf 3408241) (lf 15503515783)) (node (lf 1531963) (lf 1612345848116068390) (lf 13087506460) (lf 1531963)))) (node (node (node (lf 10134610055) (lf 12685107357) (lf 1630362445917470794) (lf 15369224222)) (node (lf 12013756563) (lf 129207314784459) (lf 8389566549) (lf 15436636262)) (node (lf 10551681742394114621454) (lf 14832836821) (lf 3375433) (lf 10551681742394114621454)) (node (lf 15906218155) (lf 139103322218701) (lf 3219847) (lf 15906218155))) (node (node (lf 10403045515) (lf 614467) (lf 68727060930605) (lf 15033720928)) (node (lf 118208171532435) (lf 8707854109071898132620) (lf 1711436585662906428) (lf 16241279054)) (node (lf 88521357631633) (lf 1777753) (lf 3391835) (lf 88521357631633)) (node (lf 96218744414351) (lf 123709890961617) (lf 119856431841296) (lf 96218744414351))) (node (node (lf 25840603766799) (lf 1026937276964864194) (lf 1974447) (lf 11677581358)) (node (lf 102815008792731) (lf 123709085556881) (lf 3482023) (lf 15369764960)) (node (lf 1400995) (lf 1558296054712582170) (lf 3408231) (lf 1400995)) (node (lf 11289668610479358230546) (lf 1876069) (lf 14630469656) (lf 11289668610479358230546))) (node (node (lf 82209907429036952849072140) (lf 14564270279) (lf 1666395641519816786) (lf 123157785346106)) (node (lf 8043618171440365453450) (lf 133605092925651) (lf 3309863) (lf 138553901154406)) (node (lf 1400875) (lf 68725718605853) (lf 3506545) (lf 1400875)) (node (lf 103916399648939) (lf 15503777959) (lf 15369207836) (lf 103916399648939))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1992386c303066d 0xb0a387c5c10392 0xa0c12f4711859e 0x1c562d5855c8e27) (w 0x179238bc4050dc1 0x1c6e20287198692 0x1c7637283490bd1 0x164a38cc7190dc1)) (q (w 0x16542bc471f8b2a 0xa0c1ab47218b26 0x1c962ca854c8e47 0x1ca61dd87278b26) (w 0x1014257472b8966 0x1cbe2d5858e8e5b 0x1cc626e85930965 0xfcc399c7150b1d))) (q (q (w 0x158a39ac4050e5a 0xabc389473789be 0x1ce62d585748e27 0xeea39dc7270965) (w 0x1384278473d8a92 0x15fc2a984e489e3 0x1cfe0f1820689cb 0x1d0616d813d0775)) (q (w 0x4aa285c59d0a15 0x84c25e4743818e 0x103c23842138942 0xa0c19d4745838e) (w 0x1ce42ae474784fa 0x10141fb874988de 0x1c84238474b886e 0x10dc202874d896a)))) (q (q (q (w 0x1d461ff833a8e9f 0x1d4e0ce819f0995 0x152a3aac1490251 0x523abc5a30b4a) (w 0x16823acc6910c72 0x154c2a8475b89c6 0x14ae2be852a8ebb 0x14f2296c5530a59)) (q (w 0x1d7e2a4853d8b56 0x18f634a863d0029 0x523b0c53d0b41 0x523b1c6570d5a) (w 0x5231fc63f0d2e 0x1472318c6770c62 0x1d9627d824d09b6 0x1d9e1cf839b04bd))) (q (q (w 0x8a426781a50479 0x3f400580fa8ed3 0x3f6321801481f7 0x190e07580ef0029) (w 0x1dae123824906d1 0x1db61f683ef0991 0x13b43b7c5950a71 0x14d23b9c3310ee3)) (q (w 0xcc42c787758b56 0x141e27085068eef 0xcc43bcc76f0a51 0x73c11e477b858e) (w 0xe5c12f477d8452 0x1dfe3ba8548872f 0x5aa2d1c5a50b45 0x1bdc32b8673039e))))) (q (q (q (q (w 0x1dce3b9811e8f03 0x18e6362863902d5 0x132a362c5170499 0x5aa3c1c3ed07de) (w 0x8f232bc6f70cae 0x136c27d47858452 0x1d440fa44db82ca 0x1e1e038865e89f7)) (q (w 0x1e260ae816103e9 0x3c407680e90c79 0x914124833c8f17 0x1e3e3b783308f1b) (w 0x14923c8c75b0a49 0x1e562a487938b56 0x169429f4797858e 0xd743ccc5370a7f))) (q (q (w 0x1e7617a835c8f37 0x14ea277c52b09dd 0xcc43cfc3f70e6e 0x1e8e0eb823c8f43) (w 0x8cc32c47a58452 0x8c430747a78c1a 0xb1a3d3c7a7046a 0xbd436a47a98ef2)) (q (w 0x10141fb47ab8dfa 0x18b432e80148f5b 0x1e343c480148f5f 0x1a3c31b80148f13) (w 0x189c1e886228c6f 0xfa41f7848c8f63 0x1ed60ae81788f67 0x198226fc4df0af5)))) (q (q (q (w 0xdfc367457b8682 0x159a3dbc5fd0dd2 0x1c8425a45678b56 0x161a3ddc46f0f73) (w 0x16ac2c145878b2a 0x1efe0f082088f7b 0x12d23adc75b0b05 0x13742d347c18b1e)) (q (w 0x164226ec593097e 0x1f1625d87c38b46 0x134a3e3c1410249 0x427984d38b3a) (w 0x126c25947c982ca 0x1e2c03585be8f97 0x16942c247cd81e2 0x1f3e3de858e8b0b))) (q (q (w 0x126431447d18902 0x1cc639885a68fa7 0x18fa3eac5a30aed 0x138428747d781d6) (w 0x143e059812a89c3 0xf6e0b183e907b5 0xef43ecc7270969 0x1f6e20284b4877b)) (q (w 0x132239cc7390a49 0x1ee423a47dd892e 0x1f8622184c88fbf 0x12a21cbc395072d) (w 0x100c14647e38642 0x11fc21a87dc8fcb 0x1f9e2be856c8fbb 0x15a23f4c4a90991)))))) (q (q (q (q (q (w 0x125c26545698b4a 0x88426645a5886a 0x1fb618e830c8fd7 0x133a3f7c2210415) (w 0x9241b847f1864a 0x167429747f3848e 0xef23fac5170a5f 0x1b021dec2db080a)) (q (w 0x100c25a47f78932 0xa26144808e8ff3 0x15d23fdc4370981 0x12ac24747fd8eea) (w 0x29419180b08fff 0x2c621b8472814b 0xf1a2b0c5950ac1 0xcf2400c34d071a))) (q (q (w 0x97a401c025004e 0x1d1c19c8805863e 0x1cbc2924807856e 0xd341a7825e8e5f) (w 0x202e0ee81f49013 0x203625987cf0905 0x138e271858308fd 0x70a2c1c3430965)) (q (w 0x1f7420f480f833a 0x204624b84b08fbb 0x1a4634880c70f19 0x27c409c7b503e9) (w 0x5240ac0bd024a 0x11d22e9c5d90ba6 0x134c28b45d98af2 0xf62269c24d0002)))) (q (q (q (w 0x12aa28bc46508c6 0xb8412f44c7898e 0x20660638124902f 0x7d240dc067024d) (w 0xadc1e4481d83c6 0x96c1a9881f879a 0x115c264482184aa 0x2052411c25f0642)) (q (w 0x2643aa4815800a 0x2f40924825824e 0xf22414c0eb104f 0x832389c3cb0e26) (w 0x874105482b83c6 0x1d963b28164905b 0xf22417c4a1093e 0x1322418c3cb0506))) (q (q (w 0xb7423b825f0642 0x20d606186369067 0xeb21ecc3e907b1 0xeea1d5c3ab04b6) (w 0x154c2bf43ad85b6 0x8340c4816a906f 0x524092483983c6 0x20f6192848c9077)) (q (w 0x27c01f80210f5d 0x133241fc1250252 0x133433948418722 0xdc4158836c9087) (w 0x211e0f18494908b 0x21260a882df0795 0x134a067c02b019d 0xa9a425c2910536))))) (q (q (q (q (w 0x21361b68369008e 0xb9a427c4890951 0x95c1e383c9029a 0x10dc20f414d84b6) (w 0xcc43bf83ba90a3 0xbdc17784d290a7 0x205e16e881685df 0x215614c80d506bd)) (q (w 0x15b62b6857d0a85 0xd24394c7290969 0xc242cc40510af 0x216e047808d003a) (w 0xeda42ec37506bd 0x162a42fc35d0ebe 0x162e2a2847f0aa6 0x123a41bc8370aa1))) (q (q (w 0x1e54161486183c6 0x1c941db48638776 0xb3c23745398a72 0x21961a483b68e4b) (w 0x219e2ac83d707e5 0x21a61ba87310975 0xddc33982250be5 0xdcc1ba884306ea)) (q (w 0x210e1a485d4844b 0x19ca28ec51d0499 0x21a624b84a510d2 0x1e9a435c3430ba9) (w 0x1ccc25a486d908e 0x19bc437c40507e6 0x31c3d348718cd6 0xc8424881e310e7)))) (q (q (q (w 0x123243ac33d066e 0x10d44348877884e 0x51c17348798af6 0x21ee22d83c9078e) (w 0x6ac043804b0029 0x116417381e501f6 0xf1c24a8847029a 0x116c215887b0792)) (q (w 0x1294190825b084e 0x1974334862d064a 0x21d443c866510ee 0x12e331865d04e6) (w 0x27c00a80f50f4d 0x1244316865d0c86 0x12c1b88369064a 0x1c84237404b8852))) (q (q (w 0x19bc202872d010f 0x32419c414d8cd6 0xce419088768357 0x10d443446438192) (w 0x121c43d886c8e43 0x1994192832104b6 0x109c24a44878e42 0x21ac3318877090e)) (q (w 0x12e02586430cc2 0x12c1b4832510ed 0x19bc167814c8097 0x12e214804a829b) (w 0x10a623788370769 0xd7c2c985950a81 0x8541038658890f 0x11840254643841e))))))) (q (q (q (q (q (q (w 0x6ac13983368097 0x21b6316816a8e43 0x1974025825f089a 0x19a4436404b8cd2) (w 0x21de0a487a690eb 0x1e9a43cc6690955 0x12ac248487d83c6 0x1d7e3af83b890ff)) (q (w 0x197c16788430851 0x10d4224867306ea 0x19ac3378665080a 0x11bc3fe832c8853) (w 0x1ff632f82cf04ce 0x97c17f86610af6 0x19a433784050852 0x12c17684350cba))) (q (q (w 0x10a622d86650cd6 0x19bc2bd84050ff9 0xc04330825f088a 0x199421486630606) (w 0xbb421a865d0cd2 0xf1a214c66b0096 0x21da222c2bd0572 0x220624787fd83c6)) (q (w 0xf2c43cc25b10f2 0xae415e8449084e 0x54417344278852 0x220e1e383c90893) (w 0x97c442c3190636 0x12c32e8669084e 0x1e9a025c45b0852 0x109e334862d1072)))) (q (q (q (w 0xfca214c2210f4d 0x21ac1964887880a 0x222e3b7832e9113 0x1184025488d8a9a) (w 0x223e0a483cc8097 0x223c15b81490791 0x101c2a38866911f 0x6400082ef09ae)) (q (w 0xcb4198829b05ee 0x149429a8711058e 0x15242a985ab0aca 0xb3c13383b50aa2) (w 0xcc43bf83b4880f 0x1e9c0f1887e8a4b 0x15961ab83368aa3 0xed228dc51b0499))) (q (q (w 0x1dfe16784050fb2 0x12dc2a8c6690aa1 0x21fe255848c90cf 0x12dc43f83cf10e1) (w 0x31c43348918cd2 0xcfc4488261067a 0x197a433c65d0e42 0x19ac2bd83750efe)) (q (w 0x15441a9888e9123 0x197412f88910cca 0x219c33484b70cde 0x197c2bd877e8aa3) (w 0xda41b9838f0cca 0x219c2a88663053e 0x19a432e825f0cd6 0x6642ec45518cde))))) (q (q (q (q (w 0x15c42c984410b2a 0x125c2ce84af029a 0xf3c1eb848d0aae 0x11ec333862b0cb6) (w 0xb3c33584050832 0xdcc264414d8cde 0x125c2d58549076a 0x10141f987350aba)) (q (w 0x66633782cf0cd6 0x5340cc82610ac9 0x199432f8721067e 0x197412f82a90096) (w 0x11062a886730cd2 0x8c40e88770251 0x31c19e8273004e 0x1d9c267865d0852))) (q (q (w 0x19a432e804b0882 0x662220c5510ce6 0x15ec32f8267029a 0x1984154866b0096) (w 0x21dc410414d8ce6 0x1cd41e788470333 0x99c24b866110d6 0x19943b3865f0992)) (q (w 0x19cc2208661029a 0x97c335804b0aa2 0x53633786690cba 0x110616287950771) (w 0xeea2a8c7f50499 0x116c0a6455d8f2e 0x15162a98544829b 0xdc22a9c31f06d1)))) (q (q (q (w 0x10f4203456581ea 0x116c337440786ea 0x197c43484070ae3 0x196c39086610af6) (w 0x11ec32e86670c56 0x19cc190866b0832 0x1cb2203c14d094a 0x99c2b887110e5e)) (q (w 0x197c39086610af6 0x101c3318369051e 0xc8424b866b0cba 0x1c82203c14d064a) (w 0x1ddc25744198cba 0x99c20283430172 0x197c33785d50c1a 0x1122252c45b10f6))) (q (q (w 0x15c61e483c704b6 0x199420c84a50cc1 0x125c335825b080e 0x101e0a683250642) (w 0xda433183750efd 0x197c22d842d0cde 0x1234335834d0cca 0xc7c2648673067e)) (q (w 0x5360258407029a 0x116c32f826710e1 0xcfc24683cf0cd6 0x536203814d0cc2) (w 0x1984133886b10e1 0x116c24683cf0cd6 0x101c32e87210cbe 0x221c337414d829a)))))) (q (q (q (q (q (w 0x18416344078cd6 0xf2c18f83cc8833 0x37c10f8208894b 0x1c463b384c88bb3) (w 0x64239ac2670585 0x5320ffc1ff033a 0x96c442414d88c2 0x4923bbc45b029a)) (q (w 0x284106842710ee 0x1dfe32e830b013a 0x21da3cbc88f01f1 0x1fd61e68797041a) (w 0x219e094802103e9 0x18b432e801501f2 0x21a4092842690d3 0xadc3fa83350782))) (q (q (w 0xe3c3bf83070742 0x19a432e877704be 0x1fd60a6848b085e 0x21a643b8239040d) (w 0x8740b54871879a 0x19a431687a7040e 0x49401f812890f7 0xcd41e0887b110b)) (q (w 0xe3c3bf87f510e2 0x534217848b056e 0x19a432e877704be 0x83408787968feb) (w 0x1e5e1e48877040e 0x18b432e88670029 0x81c0d3805690cf 0x21dc0a38143057e)))) (q (q (q (w 0x122c43d8867078a 0xc1c025842f085a 0x97c3cb814d066a 0x1ddc3bf83070fea) (w 0x122c21786690cba 0x21a41e4442d829a 0x21dc07688388f2f 0x19a4316887b110a)) (q (w 0x1dfc2168797066a 0x1ddc0a6842f0916 0x14ec444442d8fea 0x99c20385630afa) (w 0xbb421683030cc2 0x5341e7865f0cd6 0x5e40fa440788b6 0xc2c002809d0146))) (q (q (w 0x53432e862d0eee 0x10b625b887882f3 0x21dc1b080d30419 0x1cb42c985950a82) (w 0x19cc38884970912 0x1c4c1e3833f085a 0x10cc14782b1055e 0x19bc33582ed0096)) (q (w 0x97c331840708b6 0x19740a6817905fe 0x223c43e442d8cd2 0x354447860c8ac7) (w 0x49410180fe8eef 0xf0443e877f910a 0xe841838563066a 0x19a432e82ff04be))))) (q (q (q (q (w 0x97c203839f0ffe 0x19740a6817905fe 0x46a3cbc42d0cd2 0x221405782bb03fe) (w 0x21f40a483cb0efe 0xc1c2b183350c5a 0x19a432e82ff04be 0x53c07c84268eff)) (q (w 0x21dc0c7888f084f 0x1ffe11084ce8feb 0x5aa3fac7f50791 0x11d40e2823d033a) (w 0x19a431683cb0596 0x219e335866f080a 0x434213814700ad 0xafc0c4818f1072))) (q (q (w 0x18b443383c510ee 0x16542bc84310cd2 0x116c337872d0b26 0x1fd419f866b092e) (w 0x10b43cb877f091e 0x5e417f830704be 0x534025865d0cd2 0x21dc11e4057880e)) (q (w 0x80c0ff81910336 0xcca0a3c0450c5a 0x183405c80610f52 0x21dc2da80f10baa) (w 0xf1c1e482cb05be 0x163c3964179871e 0x64619685350b56 0x125c1338179067e)))) (q (q (q (w 0x10cc1b78147091e 0x198412f829f071e 0x19a402b83030602 0x534176804b0cba) (w 0x116c337865f0cd6 0x1842da404b880e 0xb2c17182c700af 0x53612583da828f)) (q (w 0x79a0bcc16307b1 0x92418541e782c2 0xafe1f784a883ff 0x9d2185c16307b9) (w 0x9241874275848a 0x64e0af8192861f 0xc32152c2470549 0x924188430d8492))) (q (q (w 0x91612282728623 0x12aa139c3ef094d 0xfb422b433387de 0xa9e12382a687b3) (w 0x105a1edc3eb0825 0xfb422c43dd87d6 0xfb61f68454880f 0x1fb21f5c3eb0829)) (q (w 0xfbc3f144138492 0x105e0b18516882b 0x131a213c3ef109d 0x5640ef442d864a) (w 0x5be0aa816e82b3 0xbe20efc24105f5 0x55c0c042f98482 0x5560aa81708303)))))))) (q (q (q (q (q (q (q (w 0xf4a0b8c15b07a9 0x56c1eb42fb82b6 0x91e123871287a7 0x212a1eac78d100d) (w 0xefc419423f847e 0xbbe12082ee877f 0x2003c00702d5 0x136400043d789ae)) (q (w 0x626a80008863 0x59222ac4f302c9 0x13dc0b2445789ea 0x59627c816488b3) (w 0x9ea126c5190499 0x147c13d44a78a42 0xab629182ac84f7 0x129a18bc533062d))) (q (q (w 0x165418b44a78b2a 0xab62be82ac862f 0x13a2254c51509cd 0x145427544ab8a2a) (w 0x13562ce8556898f 0x226bc59d0a05 0x167c22b40018b3e 0x9362cf824c88af)) (q (w 0xf5a22cc57308b1 0x151c28d43d78a8e 0x139e289850089b3 0x52218c5130861) (w 0x58c00a415d82ba 0x57e0af801482c7 0x520b0c1610029 0x182c00a416782ce)))) (q (q (q (w 0x13ae323801489d3 0x52279c6530029 0x17c400a44f58c9e 0x13e6325801489ef) (w 0x5aa00ac5b30029 0x440b5400d801a 0x5ae319816a8023 0xbea0b8c24302e1)) (q (w 0x90c1e942fb8486 0x5c61f081708487 0x90a17dc3e105f5 0x1a6c07e424387c2) (w 0xf4e125817881fb 0x105a185c3e90615 0xc7421343e187d2 0x109e1f7842c882f))) (q (q (w 0x5aa0b1c24b02c5 0x184c274416b8d36 0x13a634f84ea885b 0x13d2275c6a909e5) (w 0x17dc27b44f38d4a 0x13de35084f889eb 0xefa00ac5b90029 0x28c40943bf85c2)) (q (w 0x12a27cc005013a 0xa6439a404b88c2 0xf22281c65f0a03 0x123419083250ffa) (w 0x12c32e8179092a 0xc7444083c88a27 0x5e4289831b0632 0x1974334825f0096))))) (q (q (q (q (w 0x145629f85268a27 0x1232281c2cb0a05 0x145e025865d02f2 0x123a28cc0a3091d) (w 0x78c07f451b8ac6 0x119c16e83cb0742 0x1ff443e8885024a 0x7fc28d8335091e)) (q (w 0x96c32e81790a32 0x145e02585130a2e 0x146e006800702c1 0x119a28cc51903fd) (w 0x1ff41e5851f85ba 0x19a424a887f073e 0x144c12d865d02f2 0x102c3b245218096))) (q (q (w 0x1140c9440b8812 0x14ce3b383328a47 0x14d6002809d1025 0x3e22a3c7770be5) (w 0x223c3218209008a 0x14f42d084bf041e 0x19cc29a854706ba 0xdcc1d087670be6)) (q (w 0x197440f8877078e 0xbb424b86630cd2 0x145c290851f0912 0x14ca2a3c04b0a26) (w 0x8222abc6690cba 0x53c0a4800301f2 0xcd40fa87b50472 0xf2c43b853506a6)))) (q (q (q (w 0x6740c943358aae 0x28410685358412 0xcd42a345578016 0x144c12d804b0a3e) (w 0xcd628b85210912 0x3da286c3d70a19 0x133c100810f0292 0x125404f866910fe)) (q (w 0xa8415982af0796 0x19740bc884506d2 0xdba087c38f04b6 0xd4c1e341798542) (w 0xc0c1c7825b0a3e 0xcd40258513021e 0x8061108840821f 0x45e10f80df022d))) (q (q (w 0x12d2150c7eb0ce5 0xd7c2a083358e3e 0x1de4164451381a6 0x147e18d883c8a2f) (w 0x1486247831d0929 0xd7c02d80d3024d 0x15bc2968545058a 0x197c337829910a2)) (q (w 0x1ff41e6845d0596 0x198c1b9866d10fa 0x147c1e784910ce6 0xe341cd831b064a) (w 0x7c43aa4547863e 0x15bc29682c500b6 0x1da4411452d90a2 0xb2c29686730adf)))))) (q (q (q (q (q (w 0x21f43fe83cb0792 0x19a412f85470cda 0x1174337804b0cba 0xc84441452d821e) (w 0xa6422e852d0922 0x97c2a3884d0cc6 0x19b432e810f0cd2 0x11742b8452d8096)) (q (w 0x14b22b8c321021e 0x15c2296c65f079e 0x43c296848d0a8e 0x12c32e866904be) (w 0x43c22e84488a5b 0x14b418c83c9078e 0x1974334825f0a8e 0xd7a224c04b021e))) (q (q (w 0x364260852d8ec2 0x5722a3c21506fe 0x7d401f80db02ee 0x8f22b8c755024a) (w 0x15f60038573844e 0x164e207840d0ec9 0xb2c17180570589 0xb8e1bf885480af)) (q (w 0x14ac16980610589 0x21540a885430b6a 0xe842f9888f0c1a 0x165614c881f06e6) (w 0x149c1bf853f10a9 0x1840a782c50be6 0xb7c2da888f0c1a 0xa642ca83c70596)))) (q (q (q (w 0x207c22e865f0cde 0x1124087804b0cda 0x123c1e788508b2b 0x21542a185330fce) (w 0x19a432e860d10fa 0xdcc025866d0532 0x16761e088208a67 0x167e1af80d31031)) (q (w 0x136426d84110a25 0x127c2ac855b0416 0x5fc107821903da 0x108c26084bb02e2) (w 0x14f43f385a110a2 0x16742cf81ed8a86 0x17cc2a386590a66 0x199c1b983a10782))) (q (q (w 0xfc423d862b0cb6 0xcfc22482a904b6 0xa6433784370b2a 0x12c336810f0cbe) (w 0x144e10f82068823 0xb8c21185f302fe 0xb14293853f0ad2 0x21242da82d300c2)) (q (w 0x10dc306887d0f4e 0xccc24842e38532 0x112412d83528a67 0x14ca2cec5950ab3) (w 0x167c1ad87fd05da 0x7b41bf84b704b6 0xdfc2a386590b3a 0x11ec315865b0cce))))) (q (q (q (q (w 0x165419f82a907e2 0x10441718299086e 0x1124337810f0cbe 0x2ba0f6c04b0cda) (w 0x25e0928115012e 0x20fc24583dd0801 0x9c40628571067a 0x25c06e80db0f5e)) (q (w 0x50c1e582bb0ab2 0x104417181ed0be6 0x43c336865d0cbe 0x19bc2ca844904b6) (w 0x1040c940978096 0x11cc3ea84bc822b 0x25c22e810e8287 0x7b600387ae812f))) (q (q (w 0xf1c43b82b90ffd 0xd4c224839f103e 0x25c339844904b6 0x10a406384fa85c7) (w 0xf1c2b182b9099e 0x12240fa4411873e 0x1dc1388177067a 0x10a40638129110a)) (q (w 0xae41e28711099e 0xe7c334865d05be 0x148a15cc10f0822 0x133c104820708a6) (w 0x1ff411082df873e 0x12c15c83cb10ee 0x31c19d42b9873e 0x10460698360873f)))) (q (q (q (w 0x112404b82b90ce5 0x10a416f409785c6 0x222a15cc87d0f4e 0x47c2ea84ed0686) (w 0x1840bb881d0166 0x18343d785f30262 0x34c07880f501ce 0x197c42485b50332)) (q (w 0x198418482ed06de 0x4c61c783690606 0x15a420f4199855e 0xb1443f8527079e) (w 0x4c41a9828f0606 0xf1c169825b0cd2 0x16d432f860d00c2 0xae433984371092))) (q (q (w 0x19b40cc83cb0292 0x12c1c7845d0cde 0x112404b8663021e 0x25e176832e8097) (w 0x43e0f185351055 0x642098c2710679 0x19bc32f826710d6 0x66624c82f50cd6)) (q (w 0x664157c7210cc1 0xe6c339831b063e 0x19a412f838d0cc6 0x66602586710cba) (w 0x11fc15cc5870a51 0x19b41e8850305bf 0x1c8433082f508b6 0x19ac02586710cba))))))) (q (q (q (q (q (q (w 0xc2628a835a85c7 0x126418d831f05c5 0xe6c339804b0ce2 0x97c1c686630332) (w 0x12ea0ccc65d0cd2 0x1d841ae42e3886a 0xd743cc832e8853 0x112617a83430172)) (q (w 0x18342ea80d5055e 0x12c338831b0292 0x198c1ce85f3079a 0x97c18f8373071a) (w 0x6660cc865d0cd2 0xa6425d876106b5 0x1184336865f086e 0x12ec3c882c2855f))) (q (q (w 0x19b21cec4370532 0x9841ce84ed88c2 0xbd433083370cbe 0x19cc1b9839d855e) (w 0x198c18d831f0596 0x12c3388499071a 0x19a412f839b0ce6 0x13ee33781990cba)) (q (w 0x16d4291c2d30cbd 0x12641e68151073a 0x12c33883730ce6 0xc6c18f84fb0cde) (w 0x97c1cd838d0cc6 0x11740cc865d0cd2 0x15142bf41998332 0x36421484be873b)))) (q (q (q (w 0x106c25d4429842a 0x13ee2d1835b08fe 0x14ce23787390585 0x87c08c80890479) (w 0x38c0ea81ec8113 0x87c044823d01ca 0x1122044c7a70cd2 0x66444141ed81aa)) (q (w 0x19a43b4886c8a6b 0x151e3b8811e8a8b 0x2f43d74559865e 0x103c3b245638186) (w 0x15fe0cc83c88ae3 0xd822cac7750f81 0x10d4237459d8a7e 0x14ec33984df0992))) (q (q (w 0x99c0c8832d0932 0xdfc1574191880a 0x65c3b2459f8932 0x12f4109840d081e) (w 0x15d42d0846f08e6 0xd840fd84828b57 0x19642d5853d0f7a 0x17cc1bd8089022e)) (q (w 0x126421b859f055e 0x19b414c856f0ce6 0xb9c0c8866b08c2 0x18ac32d86670cbe) (w 0xc8c19f866f0626 0x1974334825f0642 0x19c41e582cb05ea 0xd3433081990096))))) (q (q (q (q (w 0x14d432e866904be 0x11241bf82a08113 0x45e0a4860d01aa 0x21da0c8c4dd0965) (w 0x2240a785f3022e 0xd3419086610baa 0x1974334825f0a6a 0x22602586710332)) (q (w 0xb7a08bc58508fd 0x19cc28183d10932 0x11741df866d0cd6 0x19a432e83cb08b6) (w 0x12c338866105ea 0x19a412f834d0332 0x1f8433941fb8cba 0x7ec2bf42a18932))) (q (q (w 0xdfc0f641fb8112 0x53c0a485f30c1a 0x3542ac41ed8baa 0x18342da80b900c2) (w 0x53c0a481510be6 0x197c2ea8343025a 0x9841cf42af85ea 0x14ac02b82c30c1a)) (q (w 0x19cc24c847f0b12 0xf44176831d0992 0x19b433587210532 0x197422d845d08ee) (w 0xb2c32f804b0ce2 0x97c1578661078e 0x19c40cc865d0cd2 0x1f9c29d40578096)))) (q (q (q (w 0x99c1e8832d083e 0x19ac32f82f50532 0x10d4221866d08ba 0x6640f686730992) (w 0xc8419f804b0ce2 0x97c02b834d0cc2 0x2240fd865d0cd2 0x1cb439782c280af)) (q (w 0x1184335408984ce 0x197432f884d0112 0x1264044c369051e 0x4a20f6c2cb0cde) (w 0x151433941fb80d6 0x12c33883cb03da 0xc641a68661067e 0x1974334825f0a6a))) (q (q (w 0xb4c04441ed8332 0x19bc33884990cbe 0x22410086728113 0x7b443b81510b6a) (w 0xd3418c83210cc2 0x97c0258535067e 0x198c0cc865d0cd2 0xbf4390408980ae)) (q (w 0x14a405c878e83db 0xa3c07882c30c1a 0xdba100c36906da 0x51c147860d01e2) (w 0xcb429d852b0586 0xd0c133820105da 0xb2c2ea81ed0cc2 0xf241e3865f10ee)))))) (q (q (q (q (q (w 0x51e22e866b0cba 0x14a438f82a10965 0x197c42682670586 0x19ac32e83cb0596) (w 0x7b61b4828f08ba 0x197c13380610ee5 0x5242da860d0172 0x34c0f6812d02a2)) (q (w 0xc84330836d0baa 0x51c19f834d0632 0x97c044845d0cd6 0x19c40cc865d0cd2) (w 0x15e02b86630096 0xf2a044c45d0cd5 0xdfc21441478596 0x10fc21e87648333))) (q (q (w 0x3bc07587ae83db 0x75c10e823c8403 0xabe21b846e8543 0xd7216fc26707e5) (w 0xd6a191c0d506fe 0x8c19e434d8b16 0xe7e0eb887486f7 0x97a17cc55105f1)) (q (w 0x12ea1d2c3a5074e 0xbb419b43a7886e 0x27418743bf84c2 0x222214c33b066e) (w 0x64218443f84ce 0x6616382c3006a 0xcb4198809503bd 0x77c00c8530806b)))) (q (q (q (w 0x2561968331012a 0x4c20efc1390ba9 0x9fc1ab41318192 0x110e130833a8863) (w 0x137625f8757076d 0x17ca1d3c499074d 0x7c3d7450383be 0x14d639d83b48a63)) (q (w 0xcea2a2c88d076d 0x394105455184e2 0x156640b83ca81cb 0xcb22b7c3731061) (w 0x28c2ab457f84ce 0x162e26a81708aaf 0x167e10e81890415 0x16ae12b827d0851))) (q (q (w 0x21d22d9c8110995 0x13bc16245b983aa 0x11bc21a85b289df 0x17c607087c68b67) (w 0xee4305c7570981 0x14c2316c387042a 0xdbc093809d0086 0x14c607085f106da)) (q (w 0xdbc176828f0fb9 0x79c0fa45f186da 0x18ce061817703cf 0x1002321c0c90aa1) (w 0x13fa323c33b03e6 0x88c26744ff87ae 0x11840a6464b8896 0x115426b81808c9f))))) (q (q (q (q (w 0x1a6e0f081f48ca7 0x8b6225822d099d 0x1a7e12b825b00ad 0x15fa354c56710a1) (w 0xacc1b4457f85ea 0xadc12f4711857a 0xabe16782ae8e27 0x1232397c44f0995)) (q (w 0xd9c21945198a32 0x1cee1e784328e6b 0xee23abc44b0995 0x11ca3b0c2db0276) (w 0x126425f4771906e 0x1c9e39383b68ee7 0x25a3bbc22910e9 0x30419c40978166))) (q (q (w 0x7c4249477f860e 0x11bc41b83ba8f1f 0x1e5e18c830e8f23 0x11d23ccc25b07b1) (w 0x1ea616d83ad106e 0xcb2197c2f5065d 0x36c41347c185ea 0x1f7638f87da8f8f)) (q (w 0x8f208bc1170a6d 0x69426545378eee 0xe1c30583b68fc3 0x1f8e43e86708c17) (w 0x1dc616d87710759 0x13761c3813b09b9 0x17cc10f85310f4d 0xdcc1ba83870cc6)))) (q (q (q (w 0x120417981588a63 0x156c28582fb08fe 0xbce0f684db08aa 0xbee43a81d50b69) (w 0x197a285c5d50e82 0x153c26f8473059e 0x89c43a47eb886e 0x1fd624c81908fdb)) (q (w 0xa5e21082970301 0x1ff6260846b0969 0x147410d83830981 0x116426d81ed0a22) (w 0x1034250849f032a 0x12d42598875081e 0x152c2a685a30e3e 0x16d430683ad0466))) (q (q (w 0x199c080814b0282 0x406096862b0cb6 0x7b6250849f03d9 0x854207840d05e5) (w 0x12bc3968219042e 0x126425f83a70976 0x152c2d185490f7a 0x12d210cc54d0e3e)) (q (w 0xa5c336421b881e 0x73402882ad08c2 0xa5e06c835c839b 0x19ac23087eb0cd9) (w 0x153438f84b5080a 0xbce16d82fa855b 0x8f40e282ad076a 0x168c38f87fc85f7))))))))) (q (q (q (q (q (q (q (q (w 0xe0e2a5854d055a 0x17cc1c181df076d 0x77e17d820f0fda 0x8f40e282ad0a15) (w 0x210c33781df0a62 0x135c0b881cc83bf 0x19ac2ad851d0a12 0x127c26d845708aa)) (q (w 0x11ac202840d08da 0x85c25a84b302fa 0x1c7c0cb82150432 0x153415685f30ace) (w 0xe0c08085490a9e 0x18ac32d8667076e 0x77c09686730cde 0x17ca0bec6730cca))) (q (q (w 0x19bc0be83870202 0xd24339866503be 0x572080c6650baa 0xb1a012c025013a) (w 0xddc42f409d8f26 0xc8418c848c82fb 0x1f0417a879a832f 0x99c28b857e839b)) (q (w 0xab63ca82c483bf 0xbee212856d06bd 0xd461a8825706a9 0x1dd43c985010129) (w 0xeec253854c812b 0x15ca1aac02d027a 0x1ccc1fb438383aa 0xa2c42d4425896a)))) (q (q (q (w 0x27c103408f811e 0x874003428b8416 0xe5c1b64459840e 0x15a42c285f088d7) (w 0x129e0b6880a88db 0xcea26bc1f10411 0x582012c337004a 0x11fa04dc09b003e)) (q (w 0xa2280c72d0f9e 0x1e5c19d402982e6 0xdbc18d87128a13 0x27c0fa450b86e2) (w 0x145e13f82448a23 0x12c2298c33d0672 0x8ec0e145698e3e 0xc8413683568adb))) (q (q (w 0xc0c246833d0672 0x17c607787d68ae7 0x49a389c0bf0249 0x31c094473381de) (w 0x1e5e3da81e68f2b 0xcea3cdc1c90b6d 0x145a3dac2870502 0x145e19e83390046)) (q (w 0x1e5e3cb802103cd 0x82421584170995 0x12743b247c18416 0x1aca3e7c49b0ecb) (w 0xd5c19c47d785a6 0x1ff618683708fd7 0xe66070839906dd 0x201e06180bd0eb1))))) (q (q (q (q (w 0x1594186831b06dd 0x1f0e3e184bc8acb 0x11aa405c2390411 0xe9a180c25f0602) (w 0x13c3e447318e62 0x1942d8404d809a 0x17c2dd404f80c6 0xb1a027c04f0c2a)) (q (w 0xb3c2dd405f84ce 0x1f26169847480cb 0xeea3c8c2cf0f21 0x10ca156c2cf055a) (w 0x1f3409448118312 0x1d0409a8619024a 0x4923e6c12d0bbe 0x181c09a862901be))) (q (q (w 0x1f341ba83770bda 0xb3c1da83bb025a 0x208e1c383b68f9b 0xf1c1e68111075d) (w 0xb1c0dc83f69067 0x20de13387930e2a 0x1d7e1bb875f06bd 0x47611a811d0fc5)) (q (w 0x6060c083d70a09 0x1bd4006800709d5 0xbb420882088a0b 0x1a208c84703c6) (w 0x1c31847e3839e 0xb1241cc683001a 0xb4c28ac35f0a2a 0x117c34386890532)))) (q (q (q (w 0xd0442f483d88c6 0x210e17a885e907f 0xc3a425c0111071 0x10b2427c3650636) (w 0x219e30f8007001a 0xa6405887390589 0x44433473985a6 0xc9415f48678c3e)) (q (w 0x21ae26788698996 0x14b614c852d0ff5 0x1f4c436c7d10961 0x7740f186270f62) (w 0x21e63e184b090e3 0x125c3e9848f0c4d 0x21c4103820f10f2 0x10143118629086e))) (q (q (w 0x10dc202887890f7 0x123c290833290f3 0xa64168875e90fb 0x12ca440c0d90ebf) (w 0xa6422047278e4e 0xbd40cc444185a2 0x112c434864a9107 0xbd441f42238446)) (q (w 0xdc442282a68c97 0x1fc63f882be907f 0x64c15e845f07b1 0x1d4e3a984cd0996) (w 0x9ca422c3770881 0xb6c35e47f18fe2 0xddc303486985a2 0x1d7c33e460786ea)))))) (q (q (q (q (q (w 0x1a1c33c85b70bea 0x34c07680ef1113 0x3a40758888911b 0x1d7c3c5488981a6) (w 0x13dc31b84f50c62 0x34c4468889002a 0x3b4074863e9113 0x1a0c008488d8cfe)) (q (w 0x1cc3c4489181d2 0x225629e83609127 0x91244bc19b0479 0x9fc04f81f502ea) (w 0x1e24050833d0672 0x1941dd4899818e 0x8c44464065875a 0x7243b8489b8cca))) (q (q (w 0x227e1ff8812913b 0xcf404f81f51132 0x226606387890142 0x228628b817500ed) (w 0x228e2eb81390be9 0x1e42452c3e1091d 0x18142fc88a7880a 0x229c36a48a98c02)) (q (w 0x22a40be86b10db2 0xa6444a858e9157 0x1acc36786e30966 0x118c45284971156) (w 0x2256069817508be 0x8c4331817d0be5 0x204c44d84611112 0x340d68435112a)))) (q (q (q (w 0xc64187835704b2 0x2c069878d067e 0x4b4077803d01ba 0x11417681ef0252) (w 0x5f2456c0c7007e 0x17d433e88af8692 0x204a458c2310bae 0x1eb23a8c0c70ea2)) (q (w 0x22ce1ae85430e6e 0x22ca45ac3490b9d 0xd242ef48b386ee 0x14ca459c8b51166) (w 0x1b8c38b82d30532 0x22cc35986cf0b82 0x10d444a87190e3a 0x964187800d035a))) (q (q (w 0x118c22f824504ae 0xcec130875102ea 0x34c3c682ed115a 0xf406e80450016) (w 0x7bc0b6812d01de 0x8e40a2823b0eaa 0x31c44c803f0252 0x31c0ba85308a67)) (q (w 0x14cc19e889f0ea3 0x19b2299c0c703de 0x17cc32f85b50ebe 0x118444482310cc6) (w 0x226c094812d01a6 0x17cc45785d48ebf 0x14c417688b10cc6 0x374069889b0ebe))))) (q (q (q (q (w 0x4a40a2812d01de 0x1d540638899007e 0x15b40638899007e 0xfc02281290a66) (w 0x2162299c0c71132 0x7040fa475f85a6 0xfaa444c5170146 0xb442ae48958f6a)) (q (w 0x226606c817c8abb 0x1c43c484651111 0x222606385330e86 0x175433283491131) (w 0x226611886630be6 0x19fc44dc3490ab9 0x227e2eb86790b6e 0x16d4332889b0f0d))) (q (q (w 0x1dc44f82310baa 0x16c063833b04c2 0xa4c3e587648f0f 0x19bc33686710436) (w 0x113c22582790606 0xb1425a84b31132 0x1e4c38f82ed0ce6 0x15242a6833d0c5a)) (q (w 0x6b41dd8261086a 0xec02082d10aba 0x199c02d80770cbe 0x16d42f9862b0cb6) (w 0x9e60ca82310cca 0x21d23b2c2db10b1 0x9e6063823104f2 0xc0c34388450cf9)))) (q (q (q (w 0x343cb81ad088e 0x145c005803b0082 0x1d9434480770cf2 0x1a0c02d80c70d0a) (w 0x98444f47cb8b6e 0x132c3464845867a 0x12cc10d849703da 0x22742a684350e3e)) (q (w 0x9dc22e86890e82 0x1f2c422831906ae 0x19642db85f50cfe 0x19d4340862f0bae) (w 0x8e43c3833f04f2 0x5040a4823b028a 0x49402d812d1112 0x9e606385330e86))) (q (q (w 0x10043da845d07b9 0x4c413881f50916 0x14063863302ee 0x126427185488a67) (w 0xb441e8868d0776 0x19e4343868b089e 0x1c8c22d830308f2 0x4ac176831901fe)) (q (w 0x9c0108803004a 0xd2400280030f1a 0x1102271c5d70cfe 0x19e41bb868700c6) (w 0x1e1e181867d08b6 0x9843dac0630ab9 0x19643c3833d0cf2 0x1a2427181e708be))))))) (q (q (q (q (q (q (w 0x19fc2db83490eca 0x8ec0a285f51072 0x31c44a81410292 0x14cc34285d7000a) (w 0x15ca271c12d04f2 0x1cc09580ff07c2 0x15ce00280030f1a 0x1e1e17683031131)) (q (w 0xd5c07f828f0aa5 0x9b409582d110c6 0xcf41bd865f04c2 0x16d41a487870672) (w 0x8c42b986650baa 0x138c0a08149028a 0x31c0f38003025a 0x1d92136c279000a))) (q (q (w 0x19943378553827a 0x15ce2ea85b50cd6 0x15f61ab82590af9 0x8f411882271071) (w 0x142be834f0096 0x68c1d0811a8afb 0x8c434188391012 0x119a025c34f0096)) (q (w 0x66c0d281d70866 0x95412c82a5000e 0x15f411b804b06ae 0xc0c17f80ff015e) (w 0x8c1bd833b0916 0x9b4094812500e6 0xc3c681f503ce 0x31c13c8533000a)))) (q (q (q (w 0x19cc168862c8097 0x11e426684350cbe 0x19942b98365082a 0x22643c385f30b6a) (w 0x51411c87230462 0x4b427181410476 0x4a43aa82ed0632 0x8440180250256)) (q (w 0x22540258173004e 0xc063878d0a66 0xddc2fa402584f2 0x156c0b8404b8cfe) (w 0xa64162426d89b6 0xbfe074871284f3 0x1cc03780710029 0x9417f87950917))) (q (q (w 0x7d4101856c89c7 0x4ac076878902e6 0x138c012848b018e 0x6fc11c82048a67) (w 0xce20dfc1e103ea 0x6fc09540a5814a 0x138c29980e9017e 0x1cc09540bf804a)) (q (w 0xc1441f41bf818a 0x3c43f981bf02be 0x202a271c18d0316 0x62c0df815f03c2) (w 0x126439341bf804a 0x11042ed85338692 0x117c352457d86ea 0x10d43ff86ad086e))))) (q (q (q (q (w 0xee42a485670846 0x1a5c1d482d106ee 0x944129812d0292 0x1a5434782990bee) (w 0x18b606387888bef 0x2fc0df85f70d41 0x94271818d02fe 0x1a3e0b981f4837f)) (q (w 0x1a3c0af85f709ed 0x6fc09080e90406 0x6340c5817f017e 0x110205fc02509c6) (w 0x50405f418d86ea 0x31c4498128817f 0x62c05f82ff037f 0x1c40df40bf804a))) (q (q (w 0x62e01282ff0f2a 0x6fe07680710e85 0x1e2403981730385 0x62c0df823b018e) (w 0x8120dfc025017e 0x62c11c80e903c2 0x2fe0df8025017e 0x31c033806b0f11)) (q (w 0x8c284837a80d7 0x62e07680f10f12 0x1e220dfc0f10415 0x7d2271c0410046) (w 0x3b410187891006 0x31c19e84e30e86 0x4ac09f88a089c7 0xbfc0f0869b014a)))) (q (q (q (w 0x138c002800b01d2 0x8c09540a5818e 0xc3c3f544e3818a 0xb222fbc25504b6) (w 0x226c2f343098612 0xc2618482990b8e 0x1aec35f857d0d81 0xc2630383090b76)) (q (w 0x1e2407681870415 0x15f611c8025018e 0x179e31e86d30019 0x6fc0af80410e85) (w 0x943c585e70fe6 0xce4415830e8bcf 0x9743a183570082 0x1e2400680ed04b2))) (q (q (w 0x179c1ac8149018e 0x15f611c80250afa 0x942be80e90f7d 0xf4c430457d8472) (w 0x1264338845d08b6 0x153438f84b3092e 0x4041c38349076e 0x942ea85f30ce6)) (q (w 0x5240a0812d017e 0x5dc21783d28bcf 0x78c40e820710fa 0x9c07885088d1f) (w 0x140fa82091006 0xe741ae4509818a 0x1c6c2ef85db0e4a 0xe1c36e439d8692)))))) (q (q (q (q (q (w 0x1c741ce83770d2b 0x17ea1cec8ab116a 0x1ed2303c6070d2a 0x177c2df86b10692) (w 0x12b424185ea8d2b 0x1cdc2c383f70692 0x1c642a185410372 0x1a5442f835d0612)) (q (w 0x10d41ce845b0c0e 0x138c0698203035a 0x1c2a8833b04c2 0xc3c02c825d0632) (w 0x51411d812d0bee 0x77400280030292 0x179c062868f0a12 0x9411c857d0282))) (q (q (w 0x167c15341b985da 0x9641d8800706de 0x138c19d835704aa 0x5240dc80f105fa) (w 0x5042be80c50006 0x1ed42e341b9804a 0x1fdc35f43098532 0xc262598309073b)) (q (w 0x1afc36082190d79 0x1bfa1d8c6350d6a 0x126424e86550816 0x1d9437e44ad87c6) (w 0x12b42f587070b96 0xec414884b50966 0xd7c184845b1152 0x6b429e871f086a)))) (q (q (q (w 0x15242a68241032a 0x1641db885f000e 0x34c34a825d0626 0x9841ab85f70c0e) (w 0xcfc13f81bf0416 0x6ac052833d0262 0x51411d812d0372 0x1a3c00280030292)) (q (w 0x15f406281410bce 0x1c0a098c0250472 0x12642e541b98932 0xcfc40643098b9a) (w 0xcec0ee831385da 0x6fc2718209014a 0x1a3c373849901e2 0x9411c857d018a))) (q (q (w 0xec60a481310dd2 0x7742a085870905 0x9c06981f506ba 0xc3c18c833b09c6) (w 0x12b6062800505da 0x6b425984350f89 0x12b40d580a5067e 0x17dc36787b700b2)) (q (w 0x1c37384990762 0x4c436f86e90d1e 0x51411d8141004a 0x1400181490472) (w 0x1332052c57d018a 0x9fc20a8357063e 0x200c0d5833d103a 0x1c0cf87fe8263))))) (q (q (q (q (w 0x95412c82070752 0xc64187835703c6 0x105c26643b1800a 0x9c40e81f5109e) (w 0x4c41d8833b09c6 0x8e40a080c5000a 0x94052857d0292 0x1f0420b8752804f)) (q (w 0x6fc2718209067a 0x314052802701e2 0x9411c857d0006 0xc6440e830e804f) (w 0x84078833d0676 0x31409481250046 0x10410540a585fe 0xf4a062c0ed024e))) (q (q (w 0xec622d813188ba 0x29601280270149 0x29431680ed1031 0x9e012802705fe) (w 0x26e093809b0411 0xcba052c0630e71 0x1e4c13d44ad8a72 0xb340168409058e)) (q (w 0x26e062809a84f7 0xa4614d829105dd 0xeba14dc2bd07b1 0x1eda166c25504ae) (w 0xb3441842ef8c0e 0x4e43e9872689c7 0x14262f786270692 0x185a29cc8790c45)))) (q (q (q (w 0xa6c266457d8686 0xdcc398429b8996 0x12641e683cb067e 0xd2409e87708b0f) (w 0x1d9c1cb83a88bcf 0xade19283a5056e 0xba6174825505d5 0x11c2172c25b05c9)) (q (w 0x1de416142eb880a 0xadc2674325865a 0x11741f542b78996 0x11c07b43a588f2) (w 0x181e14c835e87d7 0x133a316c28707b9 0xb4068463586e6 0xb60e584db0a3a))) (q (q (w 0x175a2bdc57b0cc9 0x117c17346958686 0x70a037c06f0d2f 0x744173469b83e6) (w 0x1a86022869b03a6 0x1bc3aa8127100e 0x174a352c1f7004a 0x30c35086ad8686)) (q (w 0xf343aa8127017a 0xf34037833f103e 0xf34352833f103e 0x1a6a037c33f103e) (w 0x304216869b830a 0x1a434b46a1839e 0xce406081670d42 0xd0c30b81ab10ce)))))))) (q (q (q (q (q (q (q (w 0x187c2e8825f0636 0x207c119806f0c26 0x1be19f83cd0792 0x189c21984990a71) (w 0xcdc3868363029a 0x6a430b8629059a 0xd0c1138229033a 0xcfc11e820f10ce)) (q (w 0x73c43342cd8c42 0x11942e88625059a 0x1cc0618028859b 0x73c3c284e28053) (w 0x209c00880db01d6 0x73c34d40db84b2 0xc6e038800d0eaa 0x36c18d86ad0eb1))) (q (q (w 0xa1416680250052 0x1bc12c82e104fa 0x7dc19f83cd0792 0x15f42e840298466) (w 0xd041a185e080df 0x1b0c1a485dc81b7 0x186c1a485d084b3 0x36c12c8025059b)) (q (w 0xa611981f70052 0xd8e05e8511104d 0x144612b825b05cd 0x57607580ef02b9) (w 0x186a29cc0db04b1 0x174407d814f0692 0x36c012825881f7 0x7dc07d80258292)))) (q (q (q (w 0x1d6207dc0290466 0x36c2ee42598f12 0x1b0a2bec5d1017e 0xd2430d80bf01b6) (w 0xa0412f457d8afa 0x20041b2838f066e 0x1ec41fa4613878e 0x9842ba870d0e2a)) (q (w 0x188c21b874b08de 0x10d43a44697880a 0xbf43d887e907ea 0x18a41c883690606) (w 0x189416984050d2e 0x5b4231845f0c2a 0xfc23286210ada 0x16c430f8045008e))) (q (q (w 0xce234dc14902a2 0x1a6c07b80c10142 0x15f40a4814f00de 0x8cc0fb833f01f6) (w 0x304216406f8052 0x79a07bc3390356 0xc1421681730192 0x18a207bc0f70606)) (q (w 0x9f434b83c70722 0x1854122862505a6 0x5d4310846308be 0xe4423640fb82da) (w 0x1a5c1fa86290abe 0x1ec431282d3080a 0x118c22f86150c46 0x189c0b681750c42))))) (q (q (q (q (w 0x73c0e141ab8606 0xacc1ec80490086 0x118c1c887e906de 0x1d6c25e427d88be) (w 0x1f4c10a843708fe 0x1ec4312827d0c52 0x187c231845f0c46 0x9f617682330c4e)) (q (w 0x6ac13e84650c41 0x8cc07b830305fa 0x10c2b641ab83ee 0xcdc07d83710092) (w 0x17bc07b80030356 0x186c0a8814f0b62 0xcfc1a183490c2e 0x1744037802903ee))) (q (q (w 0xa04390406f8466 0x9403740f7866e 0x14e2012c02903ee 0x1be0148149017e) (w 0x1854311852d0c49 0xdfc10a846308be 0x53c2f780d90c52 0x9403782cd0c32)) (q (w 0xd8205fc2330052 0x1e4c29e82c3077e 0x15d42c785b281f7 0xb4c14c840501f6) (w 0x119430a86230c42 0x2fc22f862508c6 0x36411c83430c2e 0x5440a785b10bde)))) (q (q (q (w 0x1bc2e88619059a 0x8cc19f8029004a 0x19840638746804b 0x223c1e6825f0686) (w 0x197419f81490d3e 0xd2433240298cd2 0x943d385d50052 0x219a012c23103ee)) (q (w 0x75c4334029844e 0x2fe133885280df 0xf8207dc24b0615 0x28442741ab8496) (w 0xa06063880684fb 0x16aa159c0110a35 0x1dac42642838506 0xc2e3d9887e859b))) (q (q (w 0x18ca17cc24105f1 0x1fcc2854337800a 0x6060ab8180877f 0xdea1f0c13b1101) (w 0xf940f6437b803e 0xb5e16b835483db 0x9ea1aac3e30815 0x5ac159427b84ca)) (q (w 0xb5e1a382d68567 0xb1a13dc34b04f5 0xd1e13382d100c6 0x7ac0ac80370a19) (w 0xd741ad80930176 0xbd4197848508fe 0x1a0c425403787a2 0x2ee0b981e68127)))))) (q (q (q (q (q (w 0xb1a0acc2f502f9 0x143a02ec05d04d2 0x7ae2ae885300b6 0x210a134c29106bd) (w 0x1992148c02501b2 0xa1c2da83cd05a2 0x6a423c83a5011e 0x117c43a865f034e)) (q (w 0x23e1658231047a 0x16d433282d10cbd 0x1d741db435b88be 0x17321f1c599070e) (w 0x17e21f2c6c105a2 0x182a205c5af05a2 0x5241ad446d842a 0x23e0478231028a))) (q (q (w 0x1e9a236c02508d9 0x7dc047850b88be 0xfe42ad8242811f 0x1dd438a80190afe) (w 0xed429285490f26 0x18041f086d48487 0x143637c86e10b8a 0x9a606c837704d1)) (q (w 0x16d4332843f03d5 0x49c09681450292 0x94118845f0cc2 0x197a21fc743011e) (w 0x10fe118843f08be 0x2dc00c83150a39 0x1cac25a84090526 0x99c4318853065a)))) (q (q (q (w 0x117422d866b0cda 0x15343c987750e3e 0x4b41dd85d50a92 0x199c315808f004a) (w 0x1984332865f0cb6 0xd5404440198462 0x1c7c08484b50556 0xe1c24f84a1098e)) (q (w 0x1cac2aa854d08da 0x1ddc0ca83bb0ce6 0x8f443a820f0a06 0x196c315808f004a) (w 0x62044c2310be6 0x19940698089004e 0x1fb411e40198462 0xebc2ac40898282))) (q (q (w 0x80400787771042 0x8f443980c30ac6 0x640a4869f0eaa 0x10fc22f86690112) (w 0x20fa00cc23103ee 0x1400586630402 0x123433887970afe 0xcc424b82ed0166)) (q (w 0x1c7c3b784b3065a 0x198413382c70a52 0x116c335865f004e 0x16c22e845f0762) (w 0x9411881f70032 0x7dc2854019811e 0x99c0f540198032 0x2de1bb8290811f))))) (q (q (q (q (w 0x194100c8690b91 0x1e7c2bf42918776 0x11f41f942ab84ce 0x1dbc2b0872d065a) (w 0x99c16385290e3e 0x1acc37386c305a6 0x16c01287170b82 0x10fe3ee854c8813)) (q (w 0x524204847d8522 0x140e00c8025025a 0x142e1b783970dfd 0x1cac14786d50932) (w 0x4c16d82ad016e 0x1ae436386e10c02 0x1bb427485c50dfa 0x4b402d80250a06))) (q (q (w 0xab609181410292 0x13cc038880f0019 0x8f41b181e70186 0x23c36445038de6) (w 0x4b40128121018e 0x3ac41f408f85a2 0x7d40f380a30016 0x17241f086d9011e)) (q (w 0x5040a286e50c0a 0x1af40fb85030292 0x118c38084650df6 0xc5419640a38032) (w 0x12cc3648267012a 0x15343ba871f004e 0x172414882d10a92 0x4b40a481450dca)))) (q (q (q (w 0x1af4351864d004a 0x1cc27940958032 0x1da218ac129110a 0x123c43e800d084e) (w 0xc5406181f109e6 0x11ec04a823d06c6 0x1bcc37d87010146 0x6ac23184650032)) (q (w 0x49c02281c2812b 0x165419840a380e2 0x13a418ac267080a 0x2cc06182810c6e) (w 0x8a41854503804a 0x584159824904a6 0x79c094807301fa 0xd8c051850303ea))) (q (q (w 0x6ac23281f7047a 0x1d7c00a40a3812a 0x13a431b85d30c7e 0x11bc20d886e83cf) (w 0x1b0c16982670586 0x1d7403285c10dc6 0x165c2cc879309be 0x19620284b50b1e)) (q (w 0x154c35942c3804a 0xb0e16185db0b76 0x1d4c0fe82150dfd 0x1cac2aa849709c2) (w 0x1b8430082db0522 0x34c0bf82c30b8a 0x79c039812b0386 0x118c2328019004a))))))) (q (q (q (q (w 0x5040a4812d012a 0x28c11c8027028a 0xab20f3c1f503ba 0x9d4017812b051a) (w 0x79c00281e5013e 0x514174809503ea 0xd44232801907b6 0x27e0518149004e)) (q (w 0x119404f80bd0a05 0xb3c05f409f812a 0xbb41b98544817f 0x1b84286837106de) (w 0x79e01286b90d8e 0x79c23e80650d65 0x12409587430166 0x27c03881c3008a))) (q (q (w 0x4b40a48141028a 0x6401280950146 0x16c2024c46308ca 0xb3c169861b02a2) (w 0x186c42c85d080cb 0x4b42d88151012b 0xa4204fc23300ca 0x8cc012861b0fb2)) (q (w 0xd7a03cc079025a 0xe4430c829901b2 0x10dc31484cf06e6 0x14f426f846f086a) (w 0x8e425a858f0b2e 0x27c03c814f0bde 0x118c311802500ca 0x6431284050c2a)))) (q (q (q (w 0x8cc23280490c42 0x27e1b9814680f3 0xabc3fd846f0c36 0x168c26f8629086e) (w 0x219c2c885970452 0x1e411e820f096a 0x18843118615080a 0x119423180490c4a)) (q (w 0x12600c80250466 0xcec0d3834f10b5 0xb4c30d85b1047a 0x188a03cc2cb059e) (w 0x8a4314843708c6 0x185c03c846f047a 0x9842cb84df04ce 0x5b42c7871507ee))) (q (w 0x188400c8625080a 0x12443381f302ea 0x9425a86150466 0x188400c8625080a) (w 0x1e6119804902ea 0x4a2051c4050dfd 0x17c36441c18382 0x5f8d7a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,15302230151),(6,15302230155),(8,15302230163),(10,657604719695413264),(12,16174678075),(18,729147),(19,1761439),(20,103914453311518),(22,1716479571543891518534967139152360535551277122164583727121),(26,846853145309220565352855535686),(27,276898478962457506218146157910980581873304172916654105),(36,96768768655419),(37,8264979100320718872634),(38,16616688715103144019930474951534026758),(39,86871082655759),(43,1013422079767593006),(46,12322816898391328563207),(47,100954161338808816494051342),(50,5940563222603443593246),(53,968361340858146959),(55,132503030710302),(60,792729752423350331),(67,1697919189174255696),(68,792729202600419374),(71,39880105735204237681028443589308801041),(73,12483657786),(74,67705675578509914112524318),(75,1540347081171599447),(77,58639839069342331684733079),(78,1860030631871299598),(79,123705796304977),(81,1135033558256984169),(82,309519165923762284772832174097),(88,13577366650333239574576),(91,34760196392146287232024605),(93,8929061897423448850567),(95,279805582297415733729370046486),(98,846779545021571211),(103,84628054184646193696653329),(109,15033114711),(114,846779545692643467),(123,8597218685024632193218),(125,16242262243),(126,125903880405126),(128,1135039062526509102),(135,8966171564951662182538),(138,1053937981860438159),(139,1544798451580813394),(142,98417968562207),(152,16175153379),(161,37783212016548399215509552),(163,123709823385681),(166,16242229475),(170,1324114368224616454),(172,284755528844466903997535723546),(174,8080547694432385982598),(175,873792345753075846),(176,873796743799586950),(177,124804368777350),(178,14905419600110310195234),(179,873793445264703622),(181,1597612),(183,1324083581899038726),(184,194621209362531),(188,990912328303329419),(190,29319808829438021958082586),(192,163425616307353245215308726278),(197,599227965676726780499659473039),(198,309517352166097981353805094926),(200,563013731270459452),(201,1053937981860438154),(203,133605831155925),(204,4612208486017445355549),(213,1859759),(220,1089999761073676394),(223,986391685037899935),(224,788221754749477014),(230,34760011924706101771681818),(239,284757342233196325944452268046),(245,26421530147491132530697548603102330897),(246,309520375071023889232731373602),(253,720663361621205127),(255,981902380739747986),(256,1080943082923106385),(265,1711436585125765173),(268,58654720899970234230488250732834471965),(269,206715770044457),(273,1139543762403811501),(274,73751374862455614747664430),(278,1139539913106366621),(287,2028466290842674116885172300431366),(289,79328026359724462025801966705613249421111220983054354),(290,126457260597382),(291,8412728728488221696160),(294,14499591248083033849922),(300,675620217716523094),(308,3858165048411301542463756833301405698562957318),(310,282281160255261575416230772770),(313,16913441010),(314,126458200121478),(316,12322906976431257542670),(317,3800385103688582176782),(318,133055739748507),(320,87421308977238),(321,1089990971021205705),(324,65591900464948588764602508),(325,103366643761299),(331,12765561280206010277917),(333,9335151511563211866284),(336,132503701921952),(338,119860459298954),(339,128656552321162),(341,284757644907386598719950020646),(345,15302287532),(347,76473265980763713637466300),(348,3039567),(351,16443654356),(358,1053963273782313164),(363,3837359656632313913361),(367,13208337187768711700559),(369,1711498158918238300),(370,1008923428546740368),(372,131956429430928),(373,1657386792527913008),(375,1135030266030686301),(377,6530931090557260931118),(380,282280555275775397087943393298),(381,32342381650910975959056410),(383,968376734960574611),(384,626471110534645705914879328410),(388,1135040156668960784),(389,1135040711928479954),(390,1089988771796639890),(391,1089990970819895442),(392,1089990970954113170),(393,977397125401698354),(394,4169428079804328566806),(395,127243722573444371188432916),(397,1026944421843951755),(401,12765709898993713274909),(402,26599578134329822517215302),(407,12618090910408166268950),(409,16913440980),(410,28253683800),(411,1089998115900219527),(419,100949106403997718168330257),(422,35063091961364546388115530),(424,15034163414),(426,259998541189180248672323338274),(429,1085490665162940462),(433,91270203826323),(445,118211594018951),(449,95118494507153),(459,9335079443522806939842),(460,1139531115805270173),(462,138554706403406),(463,132503030841390),(466,1085497266528649392),(467,14020088509202183315548),(469,1135030266232520860),(470,12987016787981636993041),(472,1974499),(478,34155954870292205648740369),(479,8412701700842472407194),(489,15705358563),(490,8412710711340798976150),(491,14942159955973048975366),(492,1080994218401956012),(493,16108036326),(494,16108036296),(496,32342344752912630836076561),(497,13909408034862643019805),(498,1134986279256858705),(501,7490215850328657715346),(502,1135039063399416012),(515,1135039063399170220),(516,40213812381364365484043787361315455035),(517,702640713217220636),(520,104581049532202128883015754),(521,1103514963975757970),(522,16443654361),(523,16443400371),(524,12322785372643577290769),(530,468430992001515558),(531,16443482301),(532,8929206035155875692742),(534,711649014735487006),(536,123159866671303),(543,194071386447960),(544,264948488252807814147404341262),(545,118761685434439),(546,130307229155533),(548,34760011924705548257411097),(554,14315123789751604543522),(555,14499591230488700059682),(556,1026923531324440711),(565,76472970792326687394119834),(566,4612172460517417549853),(579,1697907643161067546),(581,788217355763310608),(594,123709354016928),(595,10066747431),(596,3547409),(597,3547417),(598,284755528881373903497283764246),(611,3547421),(617,2028448957264014187361744988487686),(618,3187043),(619,103366643630231),(620,14942313105852063088706),(621,15089887040847405711394),(622,37783211944479808718872593),(623,3481969),(625,9298172442926029996188),(626,3023121),(627,3350823),(628,1035908187906162790),(629,1089951383434608754),(630,127005270818862),(631,1292577078822649870),(632,3547423),(633,1080944184179867760),(634,702641815480746012),(635,1053922586415644778),(636,126457998590099),(637,69293514628534381390676508779802746962),(639,10883876259756947619846),(640,35063092028924588582436946),(642,133052450881650),(643,3547439),(644,623994925641792085780804648985),(645,4665518775693940340246536208220262),(648,131955691233424),(649,102816283967645),(650,27808651518889292021841934),(651,1035946125889290383),(652,9003105606939157643476),(654,15052993570294320398402),(655,133605831188693),(656,133605831123122),(657,783688463005630481),(661,3481935),(663,3187027),(664,1035946125889290374),(665,4612203985717023735833),(666,522470889263661136),(667,1139507474426232878),(668,15034138713),(670,3383643),(671,3416411),(675,12654610566797003505678),(680,1040450275608019079),(681,508963389251461137),(683,1053958323832209555),(684,72846193360509895997669536),(690,599229175598864247485581377675),(691,3383659),(692,28253782120),(695,123708548317277),(696,18777475341083718233678146044734832674),(697,8855473106451860422702),(701,1008923975952834606),(705,206715971362841),(706,3416435),(707,68009751919502221825155179),(709,213862662848611),(713,2292172282847133573443739837628450),(718,1878051077896093722),(719,129205167038618),(721,3416445),(722,139100838338669),(732,97318457188398),(745,80273610948632),(748,102816283877533),(755,4169450602747650056209),(760,8265127720761850642528),(763,73148277209933016974147730),(771,12765628834750780792858),(777,4726366006318911342307970383364251),(790,16108036313),(792,837749804301860922),(794,139104060145757),(795,80273610948686),(796,14362706006),(798,981864992377716826),(799,1008886590141939808),(801,127008090284167),(803,8560329705974465749190),(805,34760196396652087761698842),(807,16242270435),(809,2028384577127457100133599765872650),(811,16912842876),(839,9298253491225708642439),(840,13087531094),(842,102260554784826),(847,123709353738286),(852,15237573616967099367498),(866,14315123807345938333762),(903,8264925050529462878257),(904,130306826453197),(906,3383655),(907,1035951067181686880),(911,3449209),(912,8486475169637500256450),(915,522470889263661088),(916,468427693466714144),(917,522470888995160096),(918,1693417239149863000),(919,1139544862318100653),(921,986376289995833483),(922,71335294344912791315759259),(925,1062978718233084003),(926,1855536378696826912),(927,133603280773290),(928,12987016787981636935697),(929,118208171557006),(930,1657386792527454249),(931,118211527385238),(934,508966138500808752),(935,4612194984016065790000),(936,7933045803835330912390),(937,9335151508261589835914),(938,123705729663118),(939,1139544861915447469),(940,963850593868234838),(942,3514721),(944,12987016787981905403921),(945,1134987379708313724),(947,9335079445721964413122),(948,139102986281120),(949,14765744323),(950,16980418780),(952,34156139337730741036646417),(953,1711436585595797564),(954,3383639),(957,26599578125322072902254606),(958,139099966382240),(959,133605160050835),(960,138550344384558),(961,16980418748),(964,968356393055764614),(965,842260551895662682),(966,14430003350),(967,1099011914909499543),(968,34156139369260888915304480),(969,3383631),(970,118208238706830),(971,73148498426724169733521551),(972,1080994218402029740),(973,6862837375892594237487),(974,12765664863547799822362),(976,31435871735624143372337174),(977,132503769030816),(978,139104395567264),(979,12483674270),(980,34155991763778151360233489),(981,8929260079443331440723),(982,1612350795918393382),(983,783706608773414958),(984,8929278060856559296542),(988,24764022872),(989,508966138500808784),(990,3383667),(993,1697925786780926012),(995,87971601817747),(996,13577312602188029493265),(998,7140032168158544747770912027902031),(999,2373326680062230796825448426045474),(1000,1697920838911410226),(1001,1134993975368638494),(1002,3121521),(1003,1008868445381074961),(1005,206715770167384),(1007,508963938403745840),(1008,1139544858761240749),(1009,125356205269127),(1010,7969930299079226622057),(1011,3481963),(1012,9335142502164531478740),(1015,139100771664026),(1016,134706416681148),(1017,14698438810),(1018,563013181514645564),(1020,25234841688),(1021,14020088508102268911676),(1022,73148092724476231900414098),(1023,139104060407995),(1026,8412710712439907877058),(1028,8412728726839155589314),(1032,8707921672961711890605),(1033,1035925782508257414),(1034,1035923582545551507),(1035,8892357587952331268290),(1037,720663361889640587),(1038,133603213492374),(1039,123709555318944),(1040,123709421101216),(1041,12987070831177165439005),(1042,1013397887760097422),(1043,87971601793171),(1044,120407261962387),(1046,102815948423322),(1047,2535590908651601301738126032830498),(1048,123709823721632),(1049,623989789920938291659305222299),(1050,716155363678830670),(1051,124825428261896389619474479),(1053,123705729695894),(1054,3772961493101612096324547733757966),(1055,1053962723422060682),(1056,1139544861244612796),(1059,133605831098555),(1060,123709823754385),(1062,8634067138824709439682),(1064,13356005721448725102666),(1066,104576031414278396255133725),(1067,468427692929450009),(1068,4169428084751660744729),(1069,7674746351356409421964),(1070,12765709902292852490266),(1071,29319845736440270149648410),(1073,29319698112943136233275424),(1074,1585320401322639385),(1075,11544018974),(1076,131947905556497),(1077,139104463192252),(1078,522480785673699378),(1080,623992508860167629124949303326),(1082,11678351406),(1083,123707541799073),(1084,4612208498113751343164),(1085,5111746644369815161012281513140254),(1086,138554774405298),(1089,37783212025546253091168285),(1091,1612350795918622790),(1093,1896063827473743894),(1094,8264857502583775559738),(1096,774706557485211706),(1098,128108541436054),(1099,103365704245408),(1102,34156139337730740969537553),(1105,837755299107913761),(1106,1099011912761753775),(1107,34156139364757289287933984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s791320,get4 s791320 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s791320 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e402481f30381 0x7063eb85c080f3 0x79e03c81450292 0x79c16782db0b75) (w 0x1b920f3c079028a 0x52400c81e70402 0x90a0f3c079028a 0xbb43a886c904ce)) (q (w 0xf8406c817d06ee 0x19340b9816d004a 0x7f60ba86fb0d46 0x4ac013805b00bd) (w 0x1af40fe86d901d6 0x5d437d8091017a 0x17240a086050092 0xeec2a48793028a))) (q (q (w 0x9400c81490dca 0x17e0f38079025a 0x23e0ae808f0255 0xbb417b87510d91) (w 0x1b6406c817d03fa 0x5cc01286bd011e 0x1b940ba86fb025a 0x13cc00780710b92)) (q (w 0x5cc00c860500be 0x5140a081490092 0x109202fc1e700f2 0x1acc361808f84ce) (w 0x5f601287170dc2 0x1eac07581eb0d71 0x1dd419687ad0b8a 0x7ae1dd85490e2a)))) (q (q (q (w 0x9410a849909b9 0xb14147850b03fb 0x1b54075812b00b6 0x1ae42e286fd016e) (w 0x1e4c05e80130dda 0x3ae01283bb0a92 0x1ac436083970991 0x1afc21a80b703fa)) (q (w 0x125c23786b70b76 0x3ac396840504ce 0x153c26f801303d6 0x941dd854d0e3e) (w 0xf6c1748275051a 0xd440a2802f0032 0x17c0b9802702fa 0x1240b681750292))) (q (q (w 0x3ae0f38079025a 0x79439584971149 0x9c0be801301d6 0x5b40ba814900be) (w 0x1e409680250092 0x216436340eb83ce 0x9c0be80eb0bba 0x4b4024817502da)) (q (w 0x17c0f380790292 0x5f6012872881d7 0x9c36141eb880a 0x5d401386c68403) (w 0x4b410081eb0092 0x7ae0f380790292 0x25c235420180be 0x1b5437f815d0256))))) (q (q (q (q (w 0x3c03880b703fa 0x1bb427485c50dfa 0xeec2a48775087e 0x25e0ba8173004a) (w 0x1b3c05985f10255 0x102413382ab0f42 0x1c5c37086b30dce 0x9d41a8828d012e)) (q (w 0x5b401282010656 0xbc096817507b6 0x17c0f3804902e6 0x52400c814505d2) (w 0x1aca04bc0eb00f2 0x2de38b86e1011e 0x7f61bb8269052d 0x3c180839702f1))) (q (q (w 0x13740f6846c82f3 0x5740bc86ff042a 0x1bb401281fd0daa 0x3c322869d0dd6) (w 0x103413182d682bb 0x171410d805d02ba 0x1f6c27485e50d72 0x15343c9853d0e3e)) (q (w 0x9405b83bb0a92 0x17c0f3812d02da 0xd44146809701d6 0x641ed814905d2) (w 0x9d403c8145005e 0x1240b981750656 0x17f204bc05f03d6 0x25c2e7860110b2)))) (q (q (q (w 0x5240a081e700be 0x1e4096804902ea 0x4b40a7809480bf 0x19402481750c42) (w 0x17c00c862500f2 0x4b40be40958466 0x1240ba8621080a 0x64312807900ca)) (q (w 0x6b204bc23300be 0x8e4433818500a6 0x1094404844280a7 0x5b4012843500a6) (w 0x1884202861f00f2 0x17c312804902ea 0x1eec00782330032 0x5d43108405004a))) (q (q (w 0x189403c80650092 0x185404b861b0032 0x1240f9823300be 0xa5c1bc823e80a7) (w 0x994135853d06c2 0x36425a84250b1e 0x14c417683050c32 0x14c21680910182)) (q (w 0x18240b9816d004a 0x5d431084050c3a 0x17bc00c86250092 0x8cc02f8615012a) (w 0x14c047861680a7 0x10140b680250c2a 0x189402481750c42 0x126119801900be)))))) (q (q (q (q (q (w 0x14bc32f82670069 0x130424f843d0d8a 0xd641b987730322 0x15c13b84e31062) (w 0x9c10786611042 0x1e9c0a4823d0112 0x12dc32d866703ee 0x16442d1858f0eea)) (q (w 0x643378405096a 0x40401282310092 0x12dc11880490032 0x108410d826c806b) (w 0x15242a685670e3e 0x12dc00c810080a7 0x107a02fc0490462 0x135428e81710526))) (q (q (w 0x1c7c10d845509b6 0x197c2d085a70ace 0x118433684370ff6 0x6443fa84a1093e) (w 0x15c13b883106e6 0x9c10781951042 0x17c0a4823d10ea 0x1e9c01280350cd6)) (q (w 0x18ac00c866f03ee 0x8c4024865b0cce 0x34403d810a806b 0xf5c06b810880bf) (w 0x2ac0538165009a 0x126c28e404d80be 0x108c02984db0526 0x17402681f90422)))) (q (q (q (w 0x17cc32d86670c56 0x12ac16d872b0112 0x159c3c98555098e 0x12d4206821b0a92) (w 0x17543a0854d0e3e 0x9c3308875032a 0x1994012812d0ee2 0x14dc0a285b510ee)) (q (w 0x7dc3d380350ce6 0x8c400c80490cde 0x133432f8373086a 0xb6c39584970996) (w 0x19bc3d381450b6a 0x7dc43b86650032 0x14dc11c8025025a 0x8c402480350ce6))) (q (q (w 0xb6c2b9885909da 0x51433285d50b6a 0x19cc29b812d10ee 0x19bc0fb87a7006a) (w 0x6611880490032 0x125c21a82370995 0x1c7c25981ed0ce6 0x153c26f84730a9a)) (q (w 0x640e28025076a 0x1034118865b0c56 0x8c443a4035881e 0x69431a81008093) (w 0xbcc01a80490342 0x11a411880190766 0x11542c58420806b 0x130410983a703f2))))) (q (q (q (q (w 0x15d42bb85670b46 0x640e284370162 0x148c11886670c56 0xdcc1f884610cda) (w 0x9c41080571062 0x7dc3d382310292 0x12cc14c84868093 0x19b426584970cbe)) (q (w 0x3641b9802508c2 0xe8c2f983910cc6 0x9c41080571062 0x8c40fb87a70292) (w 0x16d420780490ce6 0x6540d081d5034a 0x8c401a86650032 0x19ba01ac23110ea))) (q (q (w 0x8c400c8035073e 0x12601284b4806b 0x13626f87c90cbd 0x75c2cb85b50cde) (w 0x71443a804903aa 0xd611880350032 0x14e118839f0031 0x16d4024804d0b2d)) (q (w 0x71443a81d5080a 0x19bc01a866b0032 0x16ea01ac23100a6 0x6416d82cf03a2) (w 0x30c00a4049806a 0x560a48755104a 0x5424581bd06c5 0xd8a00ac5c10292)))) (q (q (q (w 0x1acc0de86370292 0x209441a404d80e6 0x13435981490eaa 0xd400c801505a6) (w 0xd400c81d10092 0x1adc16985c2802b 0xd400a81d10636 0x640e881c10032)) (q (w 0x185200ac049006a 0x540e885b105a6 0x5601a80190466 0x1bf2024c2b9058d) (w 0x44274404d880a 0x14e0e787e3001a 0x640e280250fbd 0x1bb40294015802a))) (q (q (w 0x14e21b8770804b 0x5420284650049 0x1b3200ac019006a 0x13ca02fc6cb0932) (w 0x440e986f30fc6 0x74c0e786f3001a 0x5600a80350032 0x1c9a00cc01109e5)) (q (w 0xc7419c40358692 0x47c14c84ee80f3 0x226168885680f7 0x21d2047c1ef040d) (w 0x10b2037c06f046a 0x14ca048c7af046a 0x198c3328673044a 0x25613986710baa))))))) (q (q (q (q (q (q (w 0x1f4c1a483750e4d 0x18a42e886190c36 0x1e9c04a82350c4e 0x75c037409588be) (w 0x8d4433406f88be 0x1e9c150809790ea 0x117c04b40ab88be 0x126408e8206812f)) (q (w 0x132c2088094816f 0x1cac2a484970a7a 0x1e9c16584770776 0x2ac11c812d08be) (w 0x1fa404a40d18762 0x14f40a584110752 0x12d4044858f0b6a 0xe94201825504ae))) (q (q (w 0x5a411c812d08f2 0x17541a480d10762 0x19b432f82990cca 0x1bc055809708b6) (w 0x117c11a86630f4e 0x81c0f180948113 0x4b4044819f089e 0x1e9c05580970472)) (q (w 0x1124330408988be 0x20cc08e837f1012 0x114441682070ce6 0x1a7c40b819f089e) (w 0x198c06a81690cba 0x125c2b440d1846a 0xebc42a84cb0a82 0x95414383c706e6)))) (q (q (q (w 0x34423c83a50806 0x53c34f85f3102e 0x198c2ea865f0112 0x1e9c11a865d0cda) (w 0x8e422d806f08be 0x22604b81690156 0x81c2ab818701f1 0x78c42380d18412)) (q (w 0x35e26587f10762 0xbea06cc1e310f9 0x82410380d302fe 0xce41e2847881d7) (w 0x185c07581f1112a 0x1f4c1a682ed05ea 0xa6406c87b10c4e 0xec422e86150c42))) (q (q (w 0x35c314837f0c46 0x35e2f786190f4e 0x14f41af82990c29 0x189c3e984bb0b42) (w 0x20b410380d303c6 0x67c227862906fe 0x53c2f780d7086a 0x2ac11c806f0f4e)) (q (w 0x116c311845f012e 0x124206bc0890c32 0x217a068c1e301a2 0x124410482ed01a6) (w 0x125c397809503c6 0x4b422f87a70e4e 0x113c26740958156 0x2541b983750c52))))) (q (q (q (q (w 0x174430d83490c32 0x8e404b808901ae 0x8d433540898156 0x8d433940958c42) (w 0xd9426740d78c52 0x67c1d880d9108e 0x3ae0f18209040e 0xe1c2d8814b0bdd)) (q (w 0x1f4c395872705a2 0x189c2e8834901ae 0x22411c809701d6 0x117c3d380ab025a) (w 0x113c3f8872e8213 0x42c08486148217 0x8e43d3808901d6 0x3ae22f80970156))) (q (q (w 0xa4c1a2821706a9 0x168420f84b3097a 0x16243de87e70b1e 0x189c3d887d30902) (w 0x81c0ee81e310e2 0x18440ca8435033e 0x11e2084c6230c12 0x21c402c840305ba)) (q (w 0x20b410381ad01ea 0x185406b810902a2 0x1bc22e845b012a 0x3ac30d814f0bde) (w 0x2ac11c80970ba2 0x57622f87a70112 0xb8416e82a7077d 0x21c4101840308f2)))) (q (q (q (w 0x11fc133804882db 0x213417e82ed0c2e 0xb2c1e1881705ba 0x1c5416f40498c2a) (w 0x12c4309858f0c2e 0x11e41d28403050e 0x3cc04880090092 0x5740c3816d0412)) (q (w 0x36431387b10fa6 0x17440b480d70212 0x116c1e9814f0bde 0x13c30a845d012a) (w 0x1bc0448239012e 0x186c0a8845f0f4e 0x126055823501d6 0x1242278391099d))) (q (q (w 0x22411a80eb0c36 0x12604b80ab0472 0x99c17680f70cc1 0x1c543de83f308fe) (w 0xf4424c84b10b1e 0xe4406b80d90ce2 0x19b42018287078e 0x25432f8479074a)) (q (w 0x117440b845b07a6 0x1e9c044806f0d3e 0x12432e809702d2 0x624098404f88be) (w 0x1be0f1820710fa 0xe1c2f9814b06b5 0x19c424c872b0e4e 0x4b43d380d700de)))))) (q (q (q (q (q (w 0xd2404b80ab0472 0x1242ea804f0cca 0x125c393406f88be 0x1bc267872f06e6) (w 0x4b402786650692 0x175404b80ab0472 0x1c9a027c45f0092 0x602037c349070e)) (q (w 0x108420f80b50072 0x162427887e7023e 0xf4403084810b1a 0x16d422e80950cbe) (w 0x5c037866502a2 0x47404885f30932 0x34c07380f503ba 0x81c145866d01ae))) (q (q (w 0x67c223844f105a 0x196c2ea804f086a 0x25c0ca80490c1a 0x2ac09680890472) (w 0x12600a845f0f4e 0x13e22283130e21 0x101416980870961 0xfb423080950cbe)) (q (w 0x22621a866f009e 0xce438f833f0965 0x112425d86610b4e 0x224331830f06fe) (w 0xa2c06981dd03e2 0x35c024882d040e 0x1e9c10e869f0c1a 0x5442da814f0be6)))) (q (q (q (w 0x21d40cf843508f6 0xa6403085148113 0x118432f866d05a6 0xa3c408866c8123) (w 0x14f42d1835f074e 0x1014258858f0b22 0x354048814d012a 0x1e9c306847b06fe)) (q (w 0x53414f84328123 0x6b407a846100b2 0x25610e81890b3e 0x98432f82d30831) (w 0x1014330866b0c8e 0x12c419f83430806 0x169c3c9871f0966 0xd2c2b840978b42))) (q (q (w 0xb2055c4b30962 0x47c03e807f0196 0x12ac32f82d300c2 0x2ac2cd84f10952) (w 0x85c08281070206 0x12ec25e83890716 0x19b407d8437012e 0x2240488663012a)) (q (w 0x35c024866f08f6 0x196c333862b0c1a 0x8ec3d38875032a 0x5442da814f0be6) (w 0xd0c445856a805b 0x10dc05986610842 0x19b43d7868f0606 0x6240c383cf01a2))))) (q (q (q (q (w 0x21f417680a102fe 0x4742488209040e 0x53c016807d8ce2 0x183406b80490cde) (w 0x21d410e869f0666 0xb2c058402d8f4e 0xd9c12340898b0e 0x19a4044866d0866)) (q (w 0xe8440440958d3e 0x17cc330811b0672 0x254331809105ea 0x120c24082ed079e) (w 0x7740f8811d015e 0x19bc41682070516 0x1974334860d0092 0x68c0cd81c50d3e))) (q (q (w 0x8f40ea85b5034a 0x1ef443a87a7043a 0x2462cb84df0b1e 0x15c3a381f1040d) (w 0xd0c33083cd103e 0x66c04884b3067e 0x21d410e802d047a 0x164a016c0d70f4e)) (q (w 0x11c41c4838b042e 0x8f2048c4bb097a 0x16d42f9821f0b72 0xb40968133025e) (w 0xb630687a70baa 0x25611e821d10e9 0x21d411b819b016d 0x126403e4095812a)))) (q (q (q (w 0x53c2ea88750472 0x18340168497012a 0x1243d3866f01ae 0x1f60d580d8805b) (w 0x25637a84990ded 0x443b184990a09 0x25604a8007001a 0x1661f680590359)) (q (w 0x70a04bc1831059 0x2de01f808f811e 0x2d4149829d09a5 0x13c43c9811f058a) (w 0xb4c23785810aea 0x17ac24f827b086e 0x1bf42e587030d7e 0x189c3538651009a))) (q (q (w 0x1d400b84990e0e 0xf9c024846508c6 0x8740c1808f00b6 0x5440968095039e) (w 0x25c05b80d3047a 0x2540e7821d0306 0x20200bc02d00fa 0x72c01587c909ca)) (q (w 0x9ec15484d902ca 0x118c05186ff00b2 0x127436082d308ca 0x1c2c2f685cd0936) (w 0x5c38486550d56 0x25c05b808f00b6 0x8f4096814f02a2 0x6540e7821d0306)))))))) (q (q (q (q (q (q (q (w 0x1f402483e7012a 0xf443e84017805a 0x28c37f87050962 0xda2015c7090e16) (w 0xaec15a83c70626 0x73c1c7804f035a 0x8740c1820703ba 0x10dc1698086809f)) (q (w 0x172c38186bf0962 0xac0278707009a 0x118c103805903ba 0x1d400280f908ca) (w 0x23c00b807d0092 0x53c0c18097016e 0xb40e7823d02a2 0x83c43c402b843a))) (q (q (w 0x13cc0af84f7040e 0x34008876309d2 0x13e0b580070566 0x1c006801102c5) (w 0xb04237407587d2 0x159c26f83f310a2 0x12c42c785970e2a 0x1bb421b83d1080a)) (q (w 0x1adc37986f50dee 0x1194231804f0de2 0x12403e80170056 0x12643834017805a) (w 0x1014258402b8e12 0x206181848c809f 0x21e3fd87d50161 0xa3c04bc64f0865)))) (q (q (q (w 0x34c073861910ba 0x11cc31184350416 0x153c29e84df0162 0xb6c09e83b90a92) (w 0x124312860d0392 0x32e00a860f043e 0x6b2068c1d50565 0x34402a85a305c6)) (q (w 0xd2425985b10b22 0x1f4c01482b30196 0x12dc0f186270a12 0x186c30f80150c1e) (w 0x52c2d840298ba2 0x183a02ac23d0196 0x183a065c0150a26 0x10b430f801508b2))) (q (q (w 0x87c07240298052 0x25a06bc0150c1e 0x188c21a820b008e 0x153c26f80b108e6) (w 0x3442d8876105b6 0x187c00a860f03c6 0x81c0e280490c4a 0x35c2f780150c1e)) (q (w 0xa611b861b0052 0x183c023c21d10cd 0x1cfc31340d1802a 0x3441a483b70432) (w 0x5430785ef0272 0x186c30e86090c22 0x34602486250ba2 0x87c06581e300a9))))) (q (q (q (q (w 0x54307802901a2 0x812014c5d10c36 0x183a02ac21f01c6 0xa402380150516) (w 0x189a014c0150c1e 0x10841d383cf01b2 0x15242a585670b46 0x10dc00a860f096e)) (q (w 0x4b444b8866808f 0x183c09c85ef043e 0x11c31140cb802a 0x219c1a48189076e) (w 0x1894014817f0196 0x186c00a860f0092 0x71404440298ba2 0x17bc30d814f047a))) (q (q (w 0x137c1d3837f06ea 0x18942c885970b46 0xfec23340478092 0x2642ab81f5092a) (w 0xd430d839101f2 0x4b40f1810f0222 0x8f43ff886b092e 0x66c0c3819f0ea6)) (q (w 0x87402485d10306 0x1332044c0150c1e 0x2012065c41704fa 0xce419e878d04fe) (w 0x35e1e0835081a3 0x72426f84030f91 0x18342a1828d0c2a 0xd74130802f0ece)))) (q (q (q (w 0x734001800f016e 0x16c430c80f905ea 0x18940a888410786 0x34c313828b0092) (w 0x174430b83430222 0x20b406580d101ae 0x187c10381f108a6 0x21ac0d2823d099a)) (q (w 0x183c433821d0e7e 0x9bc200400f802a 0x1014004862104be 0xe5425a842d0806) (w 0x153430c871f01ea 0x3c30d83b70c96 0x133406886170686 0x12431285d10c3e))) (q (q (w 0x34c07d86270516 0x4b422981f103de 0x32c43581a5047a 0x22439f882d040e) (w 0x543078867043a 0x54428883c6801f 0x130c20a80350c36 0x4b40078497057e)) (q (w 0x1cfc43581a5047a 0x87402485d10112 0x3e00a860f10ce 0x8740c4873f0445) (w 0xbd41668618805f 0x12cc2c787bd0906 0x32c19c86170686 0x189c20a81dd03e2)))))) (q (q (q (q (q (w 0x125c39f882d040e 0x1ffc2668453033e 0x1744017800f06e6 0x543078867043a) (w 0x186c1a4872a801f 0x8f4222812d00ca 0x18942e881a507da 0x54307821d0092)) (q (w 0xa3c0d884228113 0xbb42f783690122 0x137c30c848301ce 0x11c2b387bd0b46) (w 0x18442c785910b2e 0x54307861d0c12 0x11e0248625086e 0x10b411d803d0359))) (q (q (w 0x1f4c04486430792 0x183c10e873f0c4e 0x185c30d833f002a 0x11c25983430692) (w 0x1884232860d0c2a 0x174431180fb10f6 0x18a40ca80490c4a 0x81c0ee828b105a)) (q (w 0x87439f86270fa6 0x1f22023c0150c1e 0x21243d685b10366 0xcf43c6880904c2) (w 0x12431284050c3e 0xb2c03283ca8113 0x10140448617106e 0x22638a80490c4a)))) (q (q (q (w 0xe1c3e680e70bdd 0x183c19f80890c36 0x18a40248625002a 0xf1c30d409186e6) (w 0x185c41b82cb059e 0x120c17680910672 0x16643de84df0eba 0x1014258858f0b2e)) (q (w 0x118430686210c2a 0x18941b9804708c6 0x7c40ee882d0092 0x1cfc31387d3040e) (w 0x24600a860f043a 0xf1c30b82cb106d 0x120c17680890672 0x163c2cb87bd09be))) (q (q (w 0x188430a84050962 0x118c230860d0052 0x18a40248625008e 0x1f4c10381f103ba) (w 0x183c10e873f0c4e 0x1862023c091002a 0xf3c21a86230e6a 0x120425d83a705ea)) (q (w 0x16443de85a30906 0x17441a184b30b1e 0x120439d86228113 0x163c1e087bd0b0e) (w 0xaf415884b306ae 0x34419f831f04fe 0x185c19c833d07aa 0x244023827d0112))))) (q (q (q (q (w 0x189c0ee81f10fa6 0x187c39f882d040e 0x183c10e80490c4a 0x2c2023c629002a) (w 0x16a426f861505a6 0xf3c06c8627074e 0x20ba044c6230c52 0x2c425d82d905aa)) (q (w 0x159c2ba85a10e8a 0x16c40e480890842 0x1824308802902a2 0x183400a860f0c3a) (w 0x18943148623086e 0xe1c30d40298092 0x2260a581510bde 0x15d405880650c29))) (q (q (w 0x189421b84210ace 0x1c7c05540918092 0x2c40a18579042e 0x189c3e9861500ca) (w 0xe2c04883cf01b2 0x186c0a785ef0712 0x2242d881c90bce 0x8f431184370052)) (q (w 0x60c0cd81890c1a 0x3c314804702fe 0x18944338195043a 0x187430486110092) (w 0x3e2e880150c1e 0xafa014c343065d 0x11e14d886b0f32 0x1961a482db0e55)))) (q (q (q (w 0x21aa044c2d3010d 0x64a048c047034a 0x2ae0cf84650856 0x2de05e80c30ba5) (w 0x178c00680110ba5 0x13da06bc5e3000e 0x1bc4008800d000e 0x3960c1828a81c7)) (q (w 0x3ae008800702bd 0x196207bc07510f9 0xa643674103802a 0x88410341058d66) (w 0x44003863e8213 0x4e42d6410f801a 0x2e433d411b8276 0x43a08ec5d70c1e))) (q (q (w 0x1c274410f8dbe 0x47e376800d0022 0x8f2098c0110a09 0x62439f4133828a) (w 0x57611a800e8277 0xb1413382990df1 0x94c1854163858e 0x1cfa0b6c24b0492)) (q (w 0x4920b8c21d030e 0x127c26c409b8136 0x1264250826c82e7 0x5e606e881a82eb) (w 0x5f624a852103fd 0x1cf20a3c1470161 0xb6c384417f85a2 0x16ec16785c88303))))))) (q (q (q (q (q (q (w 0x8643b0418590d2 0xd1c36a41a1870e 0x5ac00680ea8357 0x4c637a813081d7) (w 0x6c638483750db1 0x6ce2e683750b7d 0x6f61c283810a39 0xe001800501f1)) (q (w 0x34003801109e9 0x3400380188387 0x1c141ba86d68033 0x8843c182b2839b) (w 0x79e114810a83a7 0x7ae37c83470b8d 0x7b634283470b6d 0x13e342804f0d11))) (q (q (w 0x3da03ac22900e9 0x1e6c34441f38566 0x7f6024810083f3 0x4400680070c79) (w 0x66379801883ff 0x80615980eb040d 0x8f20ffc6d303fd 0x75409942038122)) (q (w 0xacc07581088423 0x16ba10ac7830427 0x46e08d85cf027a 0x86e06b81390385) (w 0x175a112c2290421 0x76400c42318692 0x18c2df41d983aa 0x4e42ff42338d62)))) (q (q (q (w 0xb1210dc21b01ae 0x8ce1af86b10466 0x17e435881590d7d 0x86436d42358d5e) (w 0x17ec36e863b0db2 0x89c04942198d26 0x1b3402f84be847f 0x46419380ae8487)) (q (w 0x72402940af8226 0xdd40d981cd0db2 0xec406c4053896e 0x46610e813a8227) (w 0x8843c181e70401 0x79e1ff833c839b 0xccc12b83210e41 0x124a100c3030102))) (q (q (w 0x14c0c0424b8642 0x14e1dd83b70366 0xf4a0c0c14b0705 0x207406c825387f6) (w 0x1544316840084c7 0x7bc0c3825904e2 0x61e104820b03c2 0xada12cc5f707d9)) (q (w 0x113c0eb84790e8e 0xacc003881284cb 0x1c1148264800f 0x1e22e88950f1a) (w 0xe08883650005 0x1d5a132c7e10535 0x10c419e42698452 0x154c2db426b8672))))) (q (q (q (q (w 0x9be342868904db 0xafc229831d0599 0x9a2138c4cd099e 0x9d6114844b0fe2) (w 0xafa025c04b0cf9 0x3aa03cc41500f2 0x1cfc3c184670232 0xc0af41198442)) (q (w 0x1332001c7ff047a 0x36213bc07901a2 0x284001427b87a6 0x211c104819b033e) (w 0x8840f181710e7e 0x5c60d281da8007 0x1ea20dcc4370371 0x17fc0e1427f8392))) (q (q (w 0xf941c3840a8387 0xa3621b85e68517 0x7b633d81ed0cf1 0x1a1c34481c90519) (w 0x1a34146c5d70b6e 0x173413f87088523 0x1cca14bc7090146 0x30c0fd429b80ce)) (q (w 0xa7e035879483f7 0x1f1c153c0150c61 0x3da154c15d0282 0x7c401d80af044e) (w 0x1f1c06e8125024e 0x4f40c642ab8282 0x16dc33e86790d0e 0x116c00a85d70d1a)))) (q (q (q (w 0x4a402d812501c2 0xaac15480c30282 0x118434240e182ba 0x16dc344828d0aa6) (w 0x38400a85d70d1a 0x63613785d681c3 0x54148426f802a 0xff4125428d88c2)) (q (w 0x7b2125c33d04d6 0xe1c1db85490f26 0x117400a868d0bea 0x9ae08d83b30a72) (w 0xf4c10040e181c2 0x9c070420188b6 0x9bc14680e182ba 0x117414640e181c2))) (q (q (w 0xa4601f8076851b 0x7ca154c03f01fd 0x3f607e816d02ce 0x5140fd87c702f2) (w 0xa6c41480fc82db 0x1c9a0f9c14503f6 0x542eb85f50272 0x209c0508491092e)) (q (w 0x5140fd80fd03ca 0x3840b681f305de 0x2861d9853902ba 0x22c04682850061) (w 0xf407b81d50063 0x19c094812703e2 0x3840a281fb0142 0x92c1b1408b82ba)))))) (q (q (q (q (q (w 0xa7c0f283070efe 0x5141d9808b018e 0x24a045c15d01c2 0xc40ea808d802a) (w 0xa9c0338127007a 0x5140fd808b102a 0xf60ae81af01c2 0x1a2c2fa849900dd)) (q (w 0x22e00a85d70d1a 0x57401e812d0282 0x38611387a28143 0x31c09282910251) (w 0x5b6113808c81fb 0x374093803b015e 0x232125c7c7054e 0x9ac050828581c2))) (q (q (w 0x20543cb812884d7 0x9ac1374291818e 0x6bc050828d0522 0x22a050c03d02ba) (w 0xa9a045c0151146 0x5140fd87c702f2 0x57401e80a10116 0xa04256863c807b)) (q (w 0x28605e80b309d6 0x9ae06b80950069 0x13ac2e985330ec5 0x4fe09f817884df) (w 0x2ea00bc15d002d 0x55c3294005800a 0x1be09c806e8177 0x1920abc15b02e9)))) (q (q (q (w 0x5441e4065827a 0x5d6368821882b7 0x1e9a01bc015006d 0xf9c0ab4005800a) (w 0x48411c84d682af 0xb120bcc15d007a 0xa2c1db421985a2 0x10c2b242818776)) (q (w 0xa3612b82e48517 0x20fc1ce81630355 0x11e4165828d061a 0x12d402f83090806) (w 0x15343c9871f0966 0x454140819f0a92 0x16c0f0804108b6 0x117409582090416))) (q (q (w 0x14e40a28141025a 0xecc0d7803d0226 0x8e411d817902ba 0x18c22081aa82f3) (w 0x1c9c02f830903d6 0x116c1d982ef046a 0xbbc1db85490f26 0x11740bc80d301e2)) (q (w 0x14e40a28141025a 0x5741d9803d0226 0x6ae013815c82f3 0x86c411417982f2) (w 0x57c10241eb8386 0x2bc00f81f10076 0x87c3e38127024a 0x16643ae81eb01be))))) (q (q (q (q (w 0x195c04a85390966 0xecc0ae811302d6 0xee01e81790542 0xbfc092818b0251) (w 0x44c0bc803b018e 0x98a01dc03d02ba 0x8e409d82090242 0x57a09dc1e301ee)) (q (w 0xaa0bcc0c3017a 0x62e25f84c10372 0x1c7c23387f90801 0x14c137854d0046) (w 0x6bc07d83b305de 0xc3412b83dc8373 0x8c233883f0802 0x1040dc87f302ce))) (q (q (w 0x7bc0f8812b022a 0x4b4104820b03c2 0x14e411c81450282 0xf401d813b01f6) (w 0x1060d783b302ba 0x1bbc38281a10e05 0x171c38086030c92 0x217c12082350c0e)) (q (w 0x14c2a481750a7a 0x14e406980f105de 0x4b402081b98766 0xec09d81450282) (w 0x170a020c15d007a 0xf7c32086990342 0xacc00c81310386 0x1eaa0d0c2090b3e)))) (q (q (q (w 0x17c0158309077a 0x5d442f81850e56 0x34c07882ef076e 0x10423082970342) (w 0x8e40a28141025a 0xf401d813b0a72 0x160a020c3b302ba 0x6862f486c90056)) (q (w 0x62c121832f0e15 0x3143ba85a3041e 0x2842a4854b02ea 0x7c059853900a6) (w 0xecc1778127024a 0x19c29c80a080a7 0x7ec1d98127024a 0x1d6432584ea8317))) (q (q (w 0x34c07680e90f16 0x62e0fd818b03d7 0x19c05b813909e9 0x7ec0938125104e) (w 0x12b4260870a816f 0x83c1218175086a 0x10c06285a3012e 0xedc050854b031e)) (q (w 0x49400f80b30a72 0x2861d982ef024e 0xa2c0bc81610419 0x49c0928827003e) (w 0x14a0bcc0f10fe6 0x76a029c11b0372 0x1f1c057823d0346 0x14c0c7c0df043e))))))))) (q (q (q (q (q (q (q (q (w 0x1040bc803b035e 0x174a029c15d007a 0x3b407484f50272 0xecc177818b016e) (w 0x8f205bc1fb02f2 0x1f1c09380af010a 0x14c05b80df043e 0x14e020803d02ba)) (q (w 0x113423787e504bd 0x5a40c48097086a 0x8c119826b051e 0x61417481a1003a) (w 0x137c38f83290252 0x2406187930a7a 0x153c2a68311015a 0x34c07481eb0a92))) (q (q (w 0xbbc1d580a1076e 0xec0d7818f0236 0x9cc1d9853906a2 0x14c0ae804102f2) (w 0x874108401d807a 0x7405b803c8047 0x49200ec15d0082 0x7406f85d903e2)) (q (w 0x76020803d02ba 0x3dc10e88970e7d 0x10400e803b83c6 0x61c233401d807a) (w 0x31c195820b022a 0x6ac00e403d8e86 0x64c0e98206803b 0x106110886b034a)))) (q (q (q (w 0x16fa029c19f01d5 0x2162e585bd0c96 0x1b6436481590c09 0xddc04240a18e0e) (w 0x28444e85bf0b5e 0x82c15980d3089e 0x10d40298207037e 0x5040a2886b0a72)) (q (w 0x1e0c0ae83b3025a 0x84a042c01d0442 0x31411e8041005e 0x6bc1108783010a) (w 0x16da017c01d02ba 0x1ea2020c6890ee2 0x1a142db81c9080a 0x1ef401b40858d12))) (q (q (w 0x21942a487750a7a 0x18bc2eb867d0096 0x19ec33a86850d16 0xecc29c80150d0e) (w 0x103420787ce806f 0x1ea403281950872 0x175c04981c9113a 0x1a2c31786810b6e)) (q (w 0x5434386890cea 0x2b608580928097 0x514096802f0095 0x2de1d9815d0a72) (w 0x2dc076c2750119 0x5fa05bc02f003a 0x4560f686790f26 0x2dc11c80150159))))) (q (q (q (q (w 0x232056c02f003a 0x14e402580b7844a 0x4f42eb404b8766 0x8ac101413d8b6e) (w 0x57402580b70236 0x3b4056802f003a 0x232025c02f003a 0x2b402580ed8f4a)) (q (w 0x94a017c02f003a 0x3a40fa817d085e 0x1cfc104812101e2 0x862025c22103c6) (w 0x2b62db867900c6 0x1a2444e85a50b05 0x5433d85b70bae 0x1020acc3b30a72))) (q (q (w 0x1062db86890392 0xeec2a6871f02b1 0x5140968239030a 0x14e400e802f0096) (w 0x16da0acc3b302ba 0x4b422e8015022a 0x74017804b028a 0x5641d9815d0a72)) (q (w 0x21600a8084822b 0x8f4062819b0325 0x2140acc2210e7e 0x57400e802f022a) (w 0x128c18b417f835e 0x115c0de80a905e2 0x139c2fa824d0002 0x19f40aa839909fa)))) (q (q (q (w 0xa3c14c829d0376 0x10e421d841d00c6 0x9fc0e4840d081e 0x10433c80ad00ba) (w 0x1a042db86870d12 0x5433d86750c5e 0x1e4c2aa85070a9a 0xfc40c283bb0a92)) (q (w 0xbc08a815902fe 0x60d7815d003a 0x4f2020c1af08cd 0xecc29c8001002a) (w 0x74017811502b2 0x56407681af02ba 0x57400e802f022a 0x6bc0ac80b7035e))) (q (q (w 0x7408a802f02ba 0xdcc24b85348003 0x8f40ed822d04d2 0x614042811b0456) (w 0x116c29c84610232 0x7408a802f0002 0x46405b81af0766 0x6bc000846108b6)) (q (w 0x600e802f02ba 0xaf401e827d01a1 0x1e443580fb099a 0x761108783018e) (w 0x3a43c4817708cd 0x207439f8209008a 0x31c110801d03c6 0x5740138000803b)))))) (q (q (q (q (q (w 0x8843c180068003 0x132c0b8823c800f 0x7d407f84890456 0x1e241bd80210606) (w 0x494094803f00d6 0x1f243594021818e 0x1c5c257859709be 0x1fc08383a6805f)) (q (w 0x16042bb84a90b46 0x70403184730286 0x6bc38785c10d66 0x118437184370932) (w 0x1c3c2e085fd005e 0xbe3748499035e 0x36c3738145025a 0x52400081410d86))) (q (q (w 0xf60a480010dca 0x4ec02ec0150cfd 0xf60008149007a 0xb2414785650209) (w 0x99c198853b0a56 0x18fc36186b300c6 0x2cc09080c3017a 0x116c37181450b82)) (q (w 0x4140ef406b8292 0xcb203cc6b30d9e 0x2c1454085822e 0x4ac04282ed107e) (w 0x18c133807901e2 0x1b8c1e886c30d66 0x170422d806b0dce 0x40a486e1028a)))) (q (q (q (w 0x1ba4373849900ba 0x13ea005c0010292 0x2a035c53f0b0a 0x52436180db08ba) (w 0x172005c03d0002 0x52401e800b0226 0x984192400b8002 0x100435981c1020a)) (q (w 0xbd43a684030e2e 0x7bc36786e301f6 0x43c10381bf0446 0x884435843500a6) (w 0x1c3c37380db0dbe 0x1740a481450dca 0xf60008149035e 0x174110810b021d))) (q (q (w 0x52400586c3007a 0x12c02e403d8002 0x40a4800b007a 0x220c2ef400b82ba) (w 0x2161c88518807b 0x21ac3c180530fdd 0x111416640a98442 0x3cc42084150826)) (q (w 0x2a4110886b0722 0x8843c18052815b 0x2dc1598108816f 0xc12981f4816f) (w 0xe4407c80130132 0x1140c9819f0ffe 0x8840f1873f0412 0xda40f283ea8027))))) (q (q (q (q (w 0xfd204cc49506da 0x159c1e88421036e 0x10dc17585750e2a 0x17f409b802e817b) (w 0x1b940d7818f0b82 0x2c29c85e10002 0x17400086e70002 0x19c31f402f8002)) (q (w 0x3460fd8127104e 0x17f43e3813f0c7d 0x17c436782f50332 0x3460fd80d1111a) (w 0x402e82a1021d 0x1ba424c80d1005e 0x2c00086c30dce 0x2f620280bc805f))) (q (q (w 0x7fc1a1837f0fe9 0x83c10e80d70386 0xf34252835281a3 0x138c076c2e701b7) (w 0x6bc4108179031e 0x13da078c00b005e 0x3b2079c4e9017a 0x3fe27180ed9042)) (q (w 0x1a22082c01503f1 0x543464107802a 0x45615280968217 0x68c0cd80af01ba) (w 0x5b411e81db02e2 0x208402080ff0f8e 0x6bc078800b005e 0x1a1405e86868083)))) (q (q (q (w 0x41c082810b002a 0x7e00f8166815f 0xa8c093883b104e 0x5c40cd809706ce) (w 0x1a5433d409783b6 0x37600a87f5017b 0x2054093801f1075 0x6a421983670546)) (q (w 0x25c11e822f033a 0x3b412788310726 0x2c0178041015e 0x7e0a680f1035e) (w 0x7c020c0150d15 0x10c3fe401f81e2 0x49c076807704ae 0x1dc07782a680ef))) (q (q (w 0x1de41481af066e 0x1dc076824b09c5 0xf42e74077866e 0x1e7201ec3430d2a) (w 0x17d433e853d06fe 0x126425980150b1e 0x25c24c803c812f 0x25e00a867a807b)) (q (w 0x2c0788077003d 0x44079401f805e 0xd0c3a786ed001a 0x195c06b863901c6) (w 0x8f410881c503b2 0x195c0688638801b 0x57a03bc21d043e 0x31404d811501d2))))))) (q (q (q (q (q (q (w 0x844006840702d6 0xdcc0a3400d80ee 0x8f403584df038a 0x1dc2c8859701c6) (w 0x342c182f508c2 0x6404a81ff0c72 0x2084098865701ae 0x8c005817903f6)) (q (w 0x17d2006c02f003e 0x232011c67d06fe 0xf4085406b8422 0x19c153882701a6) (w 0x2340c081a70062 0x1ac04b823703f6 0xc6005801f001a 0x7ec14d8829054d))) (q (q (w 0xf40188040807b 0x36005801f001a 0x37c1ae837f0385 0xa4059883b01a6) (w 0xbd42c787750a7a 0x2540ff86390b06 0x5e4098865701ae 0x75c046401f8542)) (q (w 0x3400f8031847a 0x8a01ec00b005e 0x38408580dd002a 0x7c020820f011a) (w 0xf4005802f001a 0x10c18c836a807b 0x3bc1c681270792 0x10633b8631102e)))) (q (q (q (w 0xf3423c828701b5 0xcdc3cb87548087 0x5402040678186 0x8f40d480670086) (w 0x20a4046816903ae 0xbc006801f007a 0x152006c00b035e 0x340ae401f83c2)) (q (w 0x24422580b6801b 0x1332017c78310d6 0x99201ec3c9082a 0xe6c15f808d04ea) (w 0x8f4017805d007a 0xbe005800d0002 0x88401ec2290119 0x232017c00d005e))) (q (q (w 0x232020c7a5042a 0xbc3d280410442 0x3da006c00b001a 0xbe0f1873f0336) (w 0x1a1c33e80a50cf1 0x1440b94041802a 0x168c0b2807f0976 0x15dc10b81370952)) (q (w 0x2c404385f50b02 0xb4c03183730726 0x10407686791062 0x10dc3a6840f081a) (w 0x19d434085d70d0e 0x19ec34a86890c5e 0x1f22020c0150b6e 0x1a1433c84050f72))))) (q (q (q (q (w 0x16dc020846100a3 0x19ec34686890d2a 0x1442db4041802a 0x14633d86890d2a) (w 0x2340ca81d50081 0x8f4017805d038a 0xbe000800d0016 0x2c01781130061)) (q (w 0x22433c402f801a 0x36a018c68d0d0e 0x8c27180870596 0x8dc01740418d1a) (w 0x78c10e80f680ab 0x3b42b7803080cf 0x572018c6890b6e 0x83c020803103e6))) (q (q (w 0x1a1c34480010cfe 0x2c0338093044e 0x1fea018c00d005e 0x16440f985a30046) (w 0x10634684b50f4e 0x16840ab82990d51 0x8c3fd81910cf2 0x6bc3d381f30cfa)) (q (w 0x71c02084050d1a 0x654113803103f2 0x1a2404986870d2a 0x19c10781af0cf6) (w 0xc600a800d005e 0xb2c18581970799 0x221c23a82ed079e 0x1dd438a84df065a)))) (q (q (q (w 0x99c25a858f0b2e 0x1a543428679080a 0x216a020c67b0cfe 0x102035c3cd0512) (w 0x2c0338001002a 0x340188461005e 0x163c0da809c8083 0x1ac25a84250596)) (q (w 0x7e40d3840504ce 0x24c34a86850cf2 0x10400a867b0cfe 0x2c02a80670002) (w 0x340188461005e 0xbc0068067020e 0x65c28f83c88063 0x10c40b845d07a6))) (q (q (w 0x19dc11b80930352 0xbc000867f0d06 0xc4005811308b6 0x852017c015001a) (w 0x88439f823d0336 0xb4c03182788063 0xe443c9867d0cf2 0x7543b4858f0b6e)) (q (w 0x1a1c04985d70b06 0x99424b867b0d12 0x34018823d00ba 0x54005802f0002) (w 0xbc0058031007a 0x754028403d801a 0x8f400a81c50126 0xf423081190016)))))) (q (q (q (q (q (w 0x1060d7802f001a 0xfbc12e80850ed9 0x109c12384328087 0xacc290848f098a) (w 0x1d4087804301d6 0x401e80410452 0xf6005802f001a 0x14840be83910ab1)) (q (w 0x5ac02182b30022 0xf43d283b1021e 0x340058001005e 0x1b8c03c86e08017) (w 0x1cb2006c6c30dce 0x3542a340118f86 0xde01b867e805f 0x58201ec26b021d))) (q (q (w 0x164102825103c2 0x23c038812300e6 0x5401b40418306 0x8ec01e8041006f) (w 0x5140058101025a 0x58a021c14105de 0x15240ba805f0f26 0xedc39380a1059e)) (q (w 0x814069800d046a 0xfb4128816703c2 0x20c034806d035a 0x4b40c1808f00b6) (w 0x14e4096803705de 0x4b41778153007a 0x1bfc24c86fc806f 0x1c9c184802b077a)))) (q (q (q (w 0x6403280d68057 0x12640264051812a 0x1cac38f84b50146 0x6c41d682db0a9a) (w 0x1402015c02b0366 0x1b3c24c82f507a2 0x1b9c37286e30dc2 0x52c01586e90d86)) (q (w 0x10c11d8539006e 0xae0058101025a 0xde02885c301d5 0x54c0458041037e) (w 0x82c0c180368083 0xde00a818d01ce 0x1b413740418082 0x60c072808f00d2))) (q (q (w 0x1bc0e14043807a 0x13604a865701ae 0x23c034806d02cd 0x1dac026818301ca) (w 0x52c045804306e6 0x10611d812d0082 0x19fc0ee8183040d 0x1c5c1e8801510da)) (q (w 0x1b9437186e10932 0x10408786e90dce 0x59c03681528083 0x23c10580f501ce) (w 0x10e0c180e5037e 0x2c08080410055 0xae005810108ca 0x10633d83410cfd))))) (q (q (q (q (w 0x2c08084630055 0x1560a480168057 0xc5433c40598056 0x1a24342811d0d2a) (w 0x16402fc0150cf6 0xb202cc02b0292 0xac0a4805908ca 0x1cb408f402b8016)) (q (w 0xd0c25e85a70e3e 0x195c00c80d7086e 0x8740718639012a 0x1264008402d841e) (w 0x1a2434284370d2a 0x1a1c33d868d0d16 0xae11c802a8023 0x19c4332849900dd))) (q (q (w 0x19cc02cc5d50be6 0x7f2031c14108be 0x2c015806308be 0x54045867e80c7) (w 0x19e22f810280cb 0x18c034c1490091 0x134087402b8056 0xb2035c1cf00c7)) (q (w 0x874031402d88c6 0x1ae080806b047a 0x118c00c874f01c5 0x73c01285390f02) (w 0x1ac10f823d038a 0x2c080802b08ca 0x1be0e7808c80d7 0x194037816d0479)))) (q (q (q (w 0xac005810100d6 0x138c0bc801680cb 0x2084005805780ae 0x1d3a035c02b00ca) (w 0x35c00c86390686 0x118c01280e30f02 0x1ac038c1cf038a 0x119402b406b8016)) (q (w 0xac005882100d6 0x7540c7405780ca 0x1c2035c875002e 0x2c02b806b08ca) (w 0xb202bc0650056 0x8f410e887508ca 0xb6015800b00ae 0x2c016806f0205))) (q (q (w 0x54231801080af 0x2c0168103041e 0x11940158057047a 0x46005802d0206) (w 0x19a016c45f10e9 0xac008802d0542 0x15401d40118016 0x17d2015c07d0202)) (q (w 0x10140a584b507c6 0x1a2433f8685031a 0x5401dc12d0d1a 0x52402f40558a72) (w 0x44005802b00aa 0x15e3c8867880ab 0x15202fc2d909b1 0x2c015810308ca)))))))) (q (q (q (q (w 0x10dc02b40558022 0x11ba02bc4630d0e 0x137c10787fb013e 0x16442cb823d0b46) (w 0x10dc3a784b5038a 0x2f4344868d080a 0x5434284630d0e 0x4cc11f85f480cb)) (q (w 0x4f409c800f03a2 0x19433f8057026a 0x1540818685080a 0x2f42eb86890d1a) (w 0x2c008802b002a 0x44015810308ca 0x116c13d402b8016 0xac005806700ab))) (q (q (w 0x46015845d0022 0x15e0ae802b804e 0x15c080802b002d 0x19e06a807a80cb) (w 0x35c08783490e9d 0x943c080e30032 0x660d781c5039e 0xdd40a580370b7d)) (q (w 0x43c01e804d00a2 0x9640d64025825a 0x81c08680e703e2 0x8f40a9801f105a) (w 0x10c214401f8306 0x96c128824506ae 0x1b40d683ed04aa 0x60c047801f0106)))) (q (q (q (w 0x5c00c823d004a 0x87410f8062803f 0x216416786c0804b 0x1ba438486ff0bda) (w 0x9411e801f025a 0x19400880170032 0x118c1e980d90056 0x9c3d3401780ca)) (q (w 0x5c00fc0110033 0x5ec01c80ba804b 0x107c21082eb004f 0x1c542b384df07ea) (w 0x21b42c7859703d2 0xf4443c8195009e 0x24c24c8405086e 0x1a2434086870d0a))) (w 0x6bc00a868d0d16 0x12c017004a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,794671),(1,76473524226165299106652318),(2,1089973375009472647),(3,9335137987017280176278),(5,1753135),(6,4908922549543589551652459980193806),(7,1294366),(8,2064598),(9,626471110756033647049564209308),(10,59),(11,138554573111483),(12,14429929646),(14,76473413581741198740406431),(15,16912957614),(16,5132051341126447426666900080550034),(17,8043618171438351753274),(18,1135040163112370406),(19,2028426668902402915933422285578279),(20,12618090910408098652182),(22,16174645294),(23,103668746483508099321872398),(24,139104529899680),(26,522470889263202329),(29,623994323835519718787952345146),(32,1008923976758140986),(33,4543802027595020240875718956130465),(35,9335142504363957125292),(36,1974430),(37,9335146993666778996895),(41,15906668715),(42,1135040712935260347),(43,2064431),(44,8929233033659935596590),(46,15033909344),(47,1002765587665289297588407255057),(50,138554572759214),(51,2170443156859309796560849583915022),(52,16175079585),(55,12483698863),(64,1099011914909573335),(70,1523884),(71,6936818041613878378638),(72,9335142504363957125297),(73,12483657786),(75,14362820694),(76,601707171519056836361146581148),(84,139104462790810),(85,130307631440010),(86,76473487368722993284563131),(94,117660227149882),(95,279805582297415733729370046486),(101,9335142488417951441051),(103,84628054184646193696653329),(114,846779546028318867),(125,16242262243),(126,7932883666001871372422),(129,12483674158),(131,16107651184),(132,139100771729578),(133,16912957564),(140,9335147007963316052142),(142,963872585442344983),(173,460566588513380382849970085902),(174,1294383),(175,873792345753075846),(178,14905419600110310195234),(183,1324083581899038726),(194,131951059804241),(201,1053937981860438154),(213,1761327),(230,139104463233211),(243,1040449725516800150),(256,76171292838835429580660930),(257,9335142504363957125280),(266,139100838912172),(274,139099832049809),(280,102261091672122),(290,126457260597382),(310,56220363783336874226434073),(312,76473487368720244505280685),(314,139104463184045),(315,626470808303172791157879439510),(321,1089990971021205705),(322,132503634706589),(328,73148498557335157607760031),(335,968361891486384273),(336,132503701921952),(340,8043618171440365453455),(373,1657386792527913008),(380,282280555275775397087943393298),(401,12765709898993713274909),(410,28253683800),(411,1089998115900219527),(433,91270203826323),(489,15705358563),(492,1080994218401956012),(522,16443654361),(546,130307229155533),(595,10066747431),(597,3547417),(621,15089887040847405711394),(623,3481969),(628,1035908187906162790),(633,1080944184179867760),(636,126457998590099),(639,10883876259756947619846),(648,131955691233424),(651,1035946125889290383),(654,15052993570294320398402),(668,15034138713),(670,3383643),(691,3383659),(701,1008923975952834606),(718,1878051077896093722),(792,837749804301860922),(795,80273610948686),(799,1008886590141939808),(840,13087531094),(906,3383655),(911,3449209),(915,522470889263661088),(917,522470888995160096),(927,133603280773290),(934,508966138500808752),(935,4612194984016065790000),(937,9335151508261589835914),(957,26599578125322072902254606),(958,139099966382240),(961,16980418748),(967,1099011914909499543),(968,34156139369260888915304480),(979,12483674270),(990,3383667),(1012,9335142502164531478740),(1023,139104060407995),(1028,8412728726839155589314),(1034,1035923582545551507),(1053,123705729695894),(1068,4169428084751660744729),(1073,29319698112943136233275424),(1077,139104463192252),(1078,522480785673699378),(1082,11678351406),(1091,1612350795918622790),(1096,774706557485211706),(1107,34156139364757289287933984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s791320 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x130424b80810045 0x1bc00c4023897a 0xea015c0170022 0xce201bc67f0462) (w 0x19f419182ed0f1e 0x1c7c25884970102 0xcfc2ba85790a7a 0x10dc202874f05d6)) (q (w 0x127c1c484ba8073 0xf616a805e8077 0x19f406a829506bd 0x12e41a580810a3a) (w 0x1c7c25884b5092e 0x11bc2ba85790a7a 0x85c0b284db007a 0x18bc33a8681086e))) (q (q (w 0x52430780390396 0x16dc2fa803b0046 0x101401b8151029e 0x24c0ca85d7086e) (w 0x83c1138022806f 0xf4c0088037047a 0x24c21b802b004a 0xf40b24023802e)) (q (w 0xf340a885b70396 0x128419f83490cfe 0x12c425a82cb093e 0x137c38f847108de) (w 0x65401185a90b4e 0x19d431780930bae 0x10dc20280170d02 0x543434023802a)))) (q (q (q (w 0x5c08580170046 0x9600a86848047 0x5c08380170046 0x4423180188047) (w 0x19200bc0170046 0x119400f801708ca 0x4bc0334017802e 0x1a1c2eb86790cfa)) (q (w 0xcdc07e401f8bea 0xae02b80588047 0xac33980010dd1 0x122015c01700d2) (w 0xae00b802b0282 0xac15081ab0059 0x172016c0170022 0x12408180010292))) (q (q (w 0x12400b4037802e 0x44015802d0522 0x172015c01708ba 0xda000c1030002) (w 0xb6015801700aa 0x4a440a82010551 0xcac0638691024a 0x5c02a802d0092)) (q (w 0xb414280110056 0x117400b802b00aa 0x4600b845f002e 0xfd420f80270841) (w 0x12742c787150ace 0xd0c43684b50e9a 0x14c08485d503ba 0x21ac1e88195086a))))) (q (q (q (q (w 0x1e0c0fb866d008e 0x101433886670442 0x9d443a40178cde 0x440058661002e) (w 0x9da00bc00b0cd6 0x14c08481f10196 0x2a4023886b08a6 0x852013c2210f06)) (q (w 0x88400b802704ea 0x5e00881190022 0xc06180070095 0x64c12484f902be) (w 0xf4c1048495008a 0x116c0f1873f0062 0x441108017039a 0x1e11080908007))) (q (q (w 0x2a40298123011d 0x8ec110878310d6 0x18fc4538636802f 0x1caa015c4f309d2) (w 0x4440c284cd092e 0x1b40218153001a 0x4b429c802b0012 0x2601f805b01ca)) (q (w 0x53c07c839104e1 0x394047803f0012 0x854054843500a6 0x1e0c00b823b10d6) (w 0x2600180110442 0x23c0f880cb0a2d 0x21ac05480530212 0x118c1108783000e)))) (q (q (q (w 0x1c0048202800f 0x4400184630442 0x1cfc0c18214800f 0x884001845f000e) (w 0xe4404c40038022 0x6400540078606 0x19fa004c0030206 0x1a2434285d704da)) (q (w 0xc0a48145002a 0x5e3be808c801b 0x240018011001a 0x47405f8678801b) (w 0x1a14344867b025a 0x6600a80410cfe 0x1dea014c02f0051 0x16dc13382d300c2))) (q (q (w 0x3c3428679023a 0x5440838097002a 0x36001800d0032 0xc00680150179) (w 0x240018011002e 0x21641678678801b 0x542eb86850cfe 0xc083812d0006)) (q (w 0x440048003002e 0x121425383f8801f 0xce419d82ed04c2 0x29c01984fe8033) (w 0x33c066863102de 0x6c05980c90182 0x1ef444383f50032 0x166c2c784ab0e2a)))))) (q (q (q (q (q (w 0x18bc33a8405096a 0x1a1c34583d1035e 0x114c268401988c6 0x202404984150452) (w 0x17d42db80190782 0x4b434186770bae 0x540088151029e 0x24006800f004a)) (q (w 0xcd429440198006 0xb4c0308299058a 0x183c2db867d0cf2 0x9400a84050d0e) (w 0xf4c0018019000e 0x44004800d08c6 0x3c0a8814f0292 0x91414183c68033))) (q (q (w 0x56c002833b06e6 0x19f400f80d50166 0x183c33c80610bea 0xf641148270800b) (w 0xf1c28887e9088a 0x1a0c23180050722 0xb4c0a4814f0b6e 0x3400c833f0cf2)) (q (w 0x5442db80110012 0x1600a8003001e 0x149c05a82f90b39 0x56c162801f06fa) (w 0x35414c806105a6 0x19f433c83450696 0x175c30785f50b6e 0xcac00a86810d0e)))) (q (q (q (w 0x1423d800708c6 0x5240a781510032 0x3423183d30006 0x5c00780110012) (w 0x41c00880090006 0x117c00440038006 0xa4c43140038006 0x100426d851d04c2)) (q (w 0x103c206849d0936 0x1e4439581ef0806 0x197c3388109059e 0x19bc336857b0cca) (w 0x67c333862b0cb6 0x11c0058435032a 0x88407d802710d6 0x16001801108c2))) (q (q (w 0x2c29c87270cc9 0x199401a85d4800f 0xdcc003801d02ba 0x2ac3a987ff092e) (w 0x78c39f8209008a 0xc2308221000a 0x16000812d0022 0x88411e80310121)) (q (w 0x11840028001000f 0xa2000c0110006 0x16d433180b900c2 0x19c42f985d50c1a) (w 0x2c33080ad0cbe 0xc2308013004e 0x53c0a4812d0022 0x5243d3800102a2))))) (q (q (w 0x5444840058002 0x8c41d829f044a 0x44081800b018e 0x1c00087a70006) (w 0x440018461000a 0xc1c0f383628003 0x43d380c70042 0x1400381030016)) (w 0x1194008800308c2 0x1845d0006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h55 h59 h60 h61 h91 h92 h96 h103 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s791320 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1479,(R Z2644 u123 123),Z3955⟩,⟨Z378,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z4057⟩,⟨Z671,Z2096,Z3506,Z4158⟩,⟨Z1044,Z2342,Z3832,Z1044⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1530 96),(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨(R u65 Z450 65),Z1887,(R u60 Z2978 60),Z4094⟩,⟨Z751,(R u98 Z2157 98),Z3654,Z751⟩,⟨(R u82 Z1113 82),Z2370,Z3873,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1668 1) 34),Z2778,Z4002⟩,⟨(R u91 Z554 91),Z1959,(R (R Z3201 u61 61) u64 64),(R Z4113 u103 103)⟩,⟨(R u96 Z806 96),(R u60 Z2229 60),Z3737,(R u96 Z806 96)⟩,⟨(R u119 Z1174 119),Z2474,Z3909,(R u119 Z1174 119)⟩⟩,⟨⟨Z309,Z1746,(R u127 (R u119 Z2843 119) 127),Z4023⟩,⟨Z648,Z2054,Z3339,Z4135⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2302 u47 47) u61 61),Z3787,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u91 Z1273 91),(R u34 (R u18 Z2551 18) 34),(R Z3931 u76 76),(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1496 u95 95) u125 125),(R u60 Z2655 60),Z3961⟩,⟨Z395,(R u98 Z1840 98),Z2948,Z4061⟩,⟨Z695,Z2109,Z3546,Z4164⟩,⟨Z1058,Z2348,Z3839,Z1058⟩⟩,⟨⟨Z139,(R u96 Z1541 96),(R u119 Z2729 119),Z3980⟩,⟨Z466,Z1905,(R (R Z3015 u90 90) u124 124),Z4098⟩,⟨(R (R Z775 u95 95) u111 111),Z2166,Z3683,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2377,Z3877,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1694 65) 98),Z2787,Z4007⟩,⟨(R u91 Z558 91),(R (R Z1984 u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z4120⟩,⟨(R u96 Z813 96),(R u60 Z2242 60),Z3758,(R u96 Z813 96)⟩,⟨Z1192,(R (R Z2484 u111 111) u128 128),Z3914,Z1192⟩⟩,⟨⟨Z329,Z1764,Z2859,Z4027⟩,⟨Z656,(R Z2061 u103 103),Z3439,Z4140⟩,⟨(R u82 Z912 82),(R (R Z2323 u111 111) u125 125),Z3803,(R u82 Z912 82)⟩,⟨(R u18 Z1293 18),(R u98 (R u82 Z2577 82) 98),(R Z3936 u76 76),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1506,Z2666,Z3967⟩,⟨Z406,Z1854,(R (R Z2961 u123 123) u125 125),Z4082⟩,⟨Z701,Z2116,Z3602,Z701⟩,⟨Z1070,Z2358,Z3859,Z1070⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R u63 (R u31 Z1568 31) 63),(R u119 Z2742 119),Z3986⟩,⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R u98 Z1936 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R Z4104 u103 103)⟩,⟨Z779,(R (R Z2195 u47 47) u59 59),Z3706,Z779⟩,⟨(R u31 Z1131 31),Z2381,Z3897,(R u31 Z1131 31)⟩⟩,⟨⟨Z262,(R u98 Z1731 98),Z2795,Z4011⟩,⟨(R Z591 u28 28),Z2020,(R Z3229 u128 128),Z4125⟩,⟨(R u96 Z823 96),(R (R Z2272 u76 76) u124 124),Z3762,(R u96 Z823 96)⟩,⟨(R u96 Z1216 96),Z2499,(R Z3919 u76 76),(R u96 Z1216 96)⟩⟩,⟨⟨Z340,Z1792,(R (R Z2881 u55 55) u64 64),Z4031⟩,⟨Z660,Z2068,Z3467,Z4144⟩,⟨(R Z941 u27 27),(R (R Z2328 u111 111) u125 125),Z3810,(R Z941 u27 27)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z2594,Z3942,(R u92 (R u91 Z1370 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1520,Z2700,Z3971⟩,⟨(R u65 Z443 65),Z1866,(R u60 Z2966 60),Z4088⟩,⟨Z721,(R u98 Z2145 98),Z3633,Z721⟩,⟨(R u18 Z1089 18),Z2365,Z3863,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u92 Z1644 92) 96),Z2756,Z3996⟩,⟨Z519,(R u98 Z1943 98),Z3196,(R Z4108 u103 103)⟩,⟨Z790,(R (R Z2219 u111 111) u123 123),Z3719,Z790⟩,⟨(R u31 Z1146 31),(R (R Z2459 u47 47) u64 64),Z3905,(R u31 Z1146 31)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1737 98),Z2805,Z4018⟩,⟨Z628,Z2030,Z3327,Z4129⟩,⟨(R u18 (R u1 Z838 1) 18),Z2276,Z3773,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 Z1228 96),Z2537,(R Z3927 u76 76),(R u96 Z1228 96)⟩⟩,⟨⟨Z353,(R u34 Z1802 34),(R Z2911 u128 128),(R Z4053 u103 103)⟩,⟨Z666,Z2088,Z3495,Z4153⟩,⟨(R Z966 u84 84),Z2336,Z3828,(R Z966 u84 84)⟩,⟨(R u31 Z1449 31),(R (R Z2620 u55 55) u59 59),(R Z3949 u103 103),(R u31 Z1449 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1490,Z2647,Z3956⟩,⟨Z381,(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z4058⟩,⟨Z681,Z2102,Z3517,Z4159⟩,⟨Z1051,Z2343,Z3833,Z1051⟩⟩,⟨⟨(R u65 Z127 65),Z1535,(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨(R u65 Z452 65),Z1898,(R u60 Z2981 60),Z4095⟩,⟨Z752,(R u98 Z2158 98),Z3675,Z752⟩,⟨(R u82 Z1114 82),Z2371,Z3874,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1669 1) 34),Z2781,Z4004⟩,⟨(R u91 Z555 91),(R (R Z1979 u47 47) u55 55),Z3220,Z4115⟩,⟨Z807,(R u60 Z2233 60),Z3738,Z807⟩,⟨(R Z1176 u95 95),Z2476,Z3911,(R Z1176 u95 95)⟩⟩,⟨⟨Z310,Z1751,(R u127 (R u119 Z2847 119) 127),Z4024⟩,⟨Z650,Z2057,Z3341,Z4136⟩,⟨(R u82 (R u65 Z866 65) 82),Z2307,Z3789,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1274 91),(R u34 (R u18 Z2557 18) 34),(R Z3933 u76 76),(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1497 u95 95) u125 125),(R u60 Z2656 60),Z3962⟩,⟨Z400,(R u98 Z1841 98),Z2958,Z4062⟩,⟨Z697,Z2112,Z3553,Z4166⟩,⟨Z1063,Z2349,Z3840,Z1063⟩⟩,⟨⟨Z158,(R u96 Z1542 96),(R u119 Z2730 119),Z3981⟩,⟨Z471,(R u34 Z1924 34),(R (R Z3017 u90 90) u124 124),Z4101⟩,⟨(R (R Z776 u95 95) u111 111),Z2170,Z3684,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2378,Z3881,(R u82 Z1121 82)⟩⟩,⟨⟨Z244,(R u98 (R u65 Z1695 65) 98),Z2788,Z4008⟩,⟨Z574,Z2011,(R (R Z3225 u125 125) u128 128),Z4121⟩,⟨(R u96 Z817 96),(R u60 Z2243 60),Z3759,(R u96 Z817 96)⟩,⟨Z1201,(R (R Z2485 u111 111) u128 128),Z3915,Z1201⟩⟩,⟨⟨Z331,Z1765,Z2872,Z4028⟩,⟨Z657,(R Z2062 u103 103),Z3458,Z4141⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R Z2324 u111 111),Z3805,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),(R Z3937 u76 76),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1507,(R (R Z2695 u84 84) u124 124),Z3968⟩,⟨(R u1 Z417 1),Z1855,(R Z2962 u123 123),Z4083⟩,⟨Z718,Z2117,Z3613,Z718⟩,⟨Z1072,Z2359,Z3860,Z1072⟩⟩,⟨⟨Z194,(R u63 (R u31 Z1569 31) 63),(R Z2751 u125 125),Z3992⟩,⟨Z512,(R u98 Z1937 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),(R Z4105 u103 103)⟩,⟨Z782,(R (R Z2196 u47 47) u59 59),Z3710,Z782⟩,⟨(R u31 Z1134 31),Z2435,Z3899,(R u31 Z1134 31)⟩⟩,⟨⟨Z283,(R u98 Z1732 98),Z2799,Z4012⟩,⟨Z618,Z2021,Z3317,Z4126⟩,⟨(R Z825 u76 76),(R (R Z2273 u76 76) u124 124),Z3763,(R Z825 u76 76)⟩,⟨(R u96 Z1217 96),Z2511,(R Z3921 u76 76),(R u96 Z1217 96)⟩⟩,⟨⟨Z343,(R Z1795 u103 103),(R (R Z2883 u55 55) u64 64),Z4033⟩,⟨Z663,Z2074,Z3488,Z4146⟩,⟨(R u91 Z960 91),Z2329,Z3823,(R u91 Z960 91)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R (R Z2615 u55 55) u59 59),Z3943,(R u92 (R u91 Z1375 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1521 u32 32),Z2706,Z3972⟩,⟨(R u65 Z446 65),Z1867,(R u60 Z2968 60),Z4090⟩,⟨Z723,(R u98 Z2148 98),Z3639,Z723⟩,⟨(R u82 Z1103 82),Z2367,Z3864,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u92 Z1649 92) 96),Z2757,Z3997⟩,⟨Z521,(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),(R Z4109 u103 103)⟩,⟨Z792,(R (R Z2221 u111 111) u123 123),Z3721,Z792⟩,⟨(R Z1152 u55 55),(R (R Z2460 u47 47) u64 64),(R Z3906 u103 103),(R Z1152 u55 55)⟩⟩,⟨⟨Z300,(R u98 Z1739 98),(R u127 (R u119 Z2834 119) 127),Z4020⟩,⟨Z645,Z2031,Z3328,Z4130⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2297 u47 47) u61 61),Z3774,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1231 u84 84),Z2538,(R (R Z3928 u76 76) u103 103),(R Z1231 u84 84)⟩⟩,⟨⟨Z365,Z1824,Z2912,Z4054⟩,⟨Z667,Z2089,Z3496,Z4154⟩,⟨(R u18 Z971 18),Z2337,Z3829,(R u18 Z971 18)⟩,⟨(R u31 Z1459 31),(R u119 Z2633 119),Z3951,(R u31 Z1459 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1494 u95 95),(R u60 Z2652 60),Z3957⟩,⟨Z382,(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z4059⟩,⟨Z690,Z2103,Z3524,Z4161⟩,⟨Z1052,Z2344,Z3835,Z1052⟩⟩,⟨⟨(R u65 Z128 65),Z1536,(R (R Z2726 u55 55) u61 61),Z3977⟩,⟨Z455,(R Z1900 u103 103),Z2997,Z4096⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2160 98),Z3680,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2374,Z3875,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1689 65) 98),Z2782,Z4005⟩,⟨Z556,(R (R Z1982 u47 47) u55 55),Z3221,Z4117⟩,⟨(R u96 Z811 96),(R u60 Z2239 60),Z3739,(R u96 Z811 96)⟩,⟨Z1182,Z2479,Z3912,Z1182⟩⟩,⟨⟨Z320,Z1752,(R u127 (R u119 Z2850 119) 127),Z4025⟩,⟨Z652,(R Z2059 u103 103),Z3397,Z4137⟩,⟨(R u18 (R Z900 u2 2) 18),Z2309,Z3791,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u91 Z1277 91),(R u34 (R u18 Z2560 18) 34),(R Z3934 u76 76),(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1499 u95 95) u125 125),(R u60 Z2664 60),Z3963⟩,⟨Z403,Z1850,(R (R Z2959 u123 123) u125 125),Z4064⟩,⟨Z699,Z2114,Z3560,Z699⟩,⟨Z1064,Z2356,Z3841,Z1064⟩⟩,⟨⟨Z159,Z1546,(R u119 Z2738 119),Z3982⟩,⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z1929,(R u60 Z3085 60),Z4102⟩,⟨Z777,(R (R Z2191 u47 47) u59 59),Z3686,Z777⟩,⟨Z1126,Z2379,(R Z3895 u76 76),Z1126⟩⟩,⟨⟨Z249,(R u34 (R Z1729 u2 2) 34),Z2789,Z4009⟩,⟨(R Z588 u28 28),Z2018,(R (R Z3226 u125 125) u128 128),Z4123⟩,⟨Z818,Z2250,Z3760,Z818⟩,⟨(R Z1203 u32 32),(R (R Z2486 u111 111) u128 128),Z3917,(R Z1203 u32 32)⟩⟩,⟨⟨Z332,Z1781,Z2878,Z4029⟩,⟨Z658,Z2064,Z3463,Z4142⟩,⟨Z917,(R (R Z2325 u111 111) u125 125),Z3806,Z917⟩,⟨(R u18 Z1306 18),(R u98 (R u82 Z2586 82) 98),(R Z3939 u76 76),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1510,(R (R Z2697 u84 84) u124 124),(R Z3969 u103 103)⟩,⟨(R u1 Z421 1),Z1860,(R (R Z2964 u123 123) u125 125),Z4084⟩,⟨Z719,(R u34 Z2125 34),Z3620,Z719⟩,⟨Z1076,Z2361,Z3861,Z1076⟩⟩,⟨⟨(R u1 Z207 1),(R u63 (R u31 Z1573 31) 63),Z2753,(R Z3993 u103 103)⟩,⟨Z513,(R u98 Z1938 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),(R Z4106 u103 103)⟩,⟨Z784,Z2200,Z3716,Z784⟩,⟨Z1135,(R (R Z2456 u47 47) u64 64),Z3900,Z1135⟩⟩,⟨⟨Z287,(R u98 Z1735 98),Z2800,Z4015⟩,⟨Z622,Z2027,Z3319,Z4127⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2274 u76 76) u124 124),Z3764,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u96 Z1222 96),Z2512,(R Z3922 u76 76),(R u96 Z1222 96)⟩⟩,⟨⟨(R Z348 u103 103),(R Z1798 u103 103),(R (R Z2884 u55 55) u64 64),Z4051⟩,⟨Z664,Z2076,Z3489,Z4148⟩,⟨(R u91 Z961 91),Z2332,Z3826,(R u91 Z961 91)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3945,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1528 96),Z2710,Z3973⟩,⟨(R u65 Z447 65),Z1868,(R u60 Z2969 60),Z4091⟩,⟨Z724,(R u98 Z2151 98),Z3641,Z724⟩,⟨(R u82 Z1107 82),Z2368,Z3866,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2767,Z3998⟩,⟨(R u91 Z550 91),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),(R Z4110 u103 103)⟩,⟨Z795,(R (R Z2222 u111 111) u123 123),Z3733,Z795⟩,⟨Z1161,(R Z2461 u64 64),Z3907,Z1161⟩⟩,⟨⟨Z307,(R u98 Z1742 98),(R u127 (R u119 Z2837 119) 127),Z4021⟩,⟨Z646,Z2051,Z3333,Z4132⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2299 u47 47) u61 61),Z3784,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,Z2539,(R Z3929 u76 76),Z1235⟩⟩,⟨⟨Z375,(R u98 Z1826 98),Z2920,Z4055⟩,⟨Z668,Z2091,Z3500,Z4155⟩,⟨(R u18 Z983 18),Z2338,Z3830,(R u18 Z983 18)⟩,⟨(R Z1472 u61 61),Z2636,Z3952,(R Z1472 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1495 u95 95) u125 125),Z2653,Z3960⟩,⟨Z388,(R u98 Z1839 98),Z2947,Z4060⟩,⟨Z691,Z2106,Z3543,Z4162⟩,⟨Z1057,Z2345,Z3837,Z1057⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1540 96),(R u119 Z2727 119),Z3978⟩,⟨Z460,(R Z1901 u103 103),(R (R Z3013 u90 90) u124 124),Z4097⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2161 98),Z3682,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2375,Z3876,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1692 65) 98),Z2783,Z4006⟩,⟨(R u91 Z557 91),(R (R Z1983 u47 47) u55 55),Z3222,Z4118⟩,⟨Z812,Z2241,Z3756,Z812⟩,⟨Z1189,(R (R Z2482 u111 111) u128 128),Z3913,Z1189⟩⟩,⟨⟨Z328,Z1763,(R u119 (R Z2855 u103 103) 119),Z4026⟩,⟨Z654,(R Z2060 u103 103),Z3399,Z4138⟩,⟨(R u82 Z902 82),Z2311,Z3801,(R u82 Z902 82)⟩,⟨(R Z1286 u90 90),(R u34 (R u18 Z2561 18) 34),(R Z3935 u76 76),(R Z1286 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1500,(R u60 Z2665 60),Z3965⟩,⟨Z405,Z1852,(R (R Z2960 u123 123) u125 125),(R Z4080 u103 103)⟩,⟨Z700,Z2115,Z3596,Z700⟩,⟨Z1069,Z2357,Z3858,Z1069⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z1551 u90 90),(R u119 Z2739 119),Z3985⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u98 Z1932 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4103 u103 103)⟩,⟨Z778,(R (R Z2193 u47 47) u59 59),Z3697,Z778⟩,⟨Z1129,Z2380,Z3896,Z1129⟩⟩,⟨⟨Z261,(R u98 Z1730 98),Z2794,Z4010⟩,⟨(R Z590 u28 28),Z2019,(R (R Z3227 u125 125) u128 128),Z4124⟩,⟨(R u96 Z819 96),Z2254,Z3761,(R u96 Z819 96)⟩,⟨(R u96 Z1210 96),Z2488,(R Z3918 u76 76),(R u96 Z1210 96)⟩⟩,⟨⟨Z334,Z1782,(R (R Z2880 u55 55) u64 64),Z4030⟩,⟨Z659,Z2065,Z3464,Z4143⟩,⟨(R Z938 u27 27),(R (R Z2326 u111 111) u125 125),Z3808,(R Z938 u27 27)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R u98 (R u82 Z2587 82) 98),Z3940,(R u92 (R u91 Z1369 91) 92)⟩⟩⟩,⟨⟨⟨Z88,Z1519,(R (R Z2699 u84 84) u124 124),Z3970⟩,⟨(R u65 Z434 65),Z1862,Z2965,Z4086⟩,⟨Z720,Z2140,Z3632,Z720⟩,⟨(R u18 Z1087 18),Z2363,Z3862,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u92 Z1643 92) 96),Z2755,(R Z3994 u103 103)⟩,⟨Z516,(R u98 Z1942 98),Z3177,(R Z4107 u103 103)⟩,⟨Z788,(R (R Z2217 u111 111) u123 123),Z3718,Z788⟩,⟨(R u31 Z1140 31),(R (R Z2458 u47 47) u64 64),Z3902,(R u31 Z1140 31)⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1736 98),Z2802,Z4016⟩,⟨Z626,Z2029,Z3325,Z4128⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2275 u76 76) u124 124),Z3765,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 Z1223 96),Z2513,(R Z3924 u76 76),(R u96 Z1223 96)⟩⟩,⟨⟨(R Z349 u103 103),Z1799,(R u119 Z2888 119),Z4052⟩,⟨Z665,Z2077,Z3493,Z4152⟩,⟨(R u91 Z963 91),Z2333,Z3827,(R u91 Z963 91)⟩,⟨Z1447,(R (R Z2619 u55 55) u59 59),Z3948,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1529 96),(R (R Z2721 u55 55) u61 61),Z3974⟩,⟨(R u65 Z449 65),Z1886,(R u60 Z2977 60),Z4092⟩,⟨(R Z746 u47 47),(R u98 Z2154 98),Z3652,(R Z746 u47 47)⟩,⟨(R u82 Z1109 82),Z2369,Z3868,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1666 1) 34),Z2768,Z4000⟩,⟨Z551,Z1955,(R (R Z3200 u61 61) u64 64),(R Z4111 u103 103)⟩,⟨Z805,Z2223,Z3735,Z805⟩,⟨Z1167,Z2472,Z3908,Z1167⟩⟩,⟨⟨Z308,(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2841 119) 127),(R Z4022 u103 103)⟩,⟨Z647,Z2052,Z3335,Z4134⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2300 u47 47) u61 61),Z3786,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1256 u27 27),Z2541,(R Z3930 u76 76),(R Z1256 u27 27)⟩⟩,⟨⟨Z377,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z4056⟩,⟨Z669,Z2093,Z3505,Z4157⟩,⟨Z1023,Z2339,Z3831,Z1023⟩,⟨Z1478,(R u119 Z2639 119),Z3954,Z1478⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
