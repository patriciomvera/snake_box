import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1779120 : Store4 := (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (node (lf 12550824083) (lf 138553498501216) (lf 12550824083) (lf 12550824083)) (lf 16242073746) (lf 16175186128)) (node (node (lf 11879456905) (lf 131951865233436) (lf 11879456905) (lf 11879456905)) (lf 1126003273486450858) (lf 6308986954) (lf 4722911483303528562776)) (node (node (lf 12684861589) (lf 123157785346106) (lf 12684861589) (lf 12684861589)) (lf 1581121) (lf 4722803383716452892704) (lf 16980590780)) (node (node (lf 3959808043) (lf 126457662455886) (lf 3959808043) (lf 3959808043)) (lf 495447641359466566) (lf 925807) (lf 8658034753))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (node (lf 1507506) (lf 2031736) (lf 1507506) (lf 1507506)) (lf 14430126278) (lf 16779206866)) (node (node (lf 1728659) (lf 105564793733166) (lf 1728659) (lf 1728659)) (lf 68723570860061) (lf 8389369885) (lf 2039992)) (node (node (lf 53328528777241) (lf 133053390143546) (lf 53328528777241) (lf 53328528777241)) (lf 106115557171377) (lf 15101264080) (lf 974911)) (node (node (lf 11879702695) (lf 138552290541646) (lf 11879702695) (lf 11879702695)) (lf 53331750412305) (lf 909415) (lf 83572547584016))) (node (node (node (lf 1187975) (lf 138548666662936) (lf 1187975) (lf 1187975)) (node (lf 12953526425) (lf 136354877866086) (lf 12953526425) (lf 12953526425)) (lf 66526426882073) (lf 68727597867123)) (node (node (lf 1253401) (lf 126455514972206) (lf 1253401) (lf 1253401)) (lf 139100906021021) (lf 16913244316) (lf 16846315707)) (node (node (lf 53328528744465) (lf 117660629778496) (lf 53328528744465) (lf 53328528744465)) (lf 56630687948871) (lf 15973802182) (lf 2056431)) (node (node (lf 62125695688721) (lf 131955757547606) (lf 62125695688721) (lf 62125695688721)) (lf 132505178595473) (lf 7449927727) (lf 117657408552976))) (node (node (node (lf 1695879) (lf 117658213859356) (lf 1695879) (lf 1695879)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (lf 136354006220952) (lf 7986896999)) (node (node (lf 1286291) (lf 138550143057966) (lf 1286291) (lf 1286291)) (lf 138551150198940) (lf 778319) (lf 576529479565541436)) (node (node (lf 11745419399) (lf 131954281152576) (lf 11745419399) (lf 11745419399)) (lf 126457663250566) (lf 66528037642343) (lf 8658067553)) (node (node (lf 132504104607889) (lf 1835104) (lf 132504104607889) (lf 132504104607889)) (lf 1728595) (lf 16175194287) (lf 138548129792016)))) (node (node (node (node (lf 1196166) (lf 117657945423896) (lf 1196166) (lf 1196166)) (node (lf 16308986035) (lf 1884262) (lf 16308986035) (lf 16308986035)) (lf 4353854988144777773126) (lf 16175186096)) (node (node (lf 1220755) (lf 136349911810076) (lf 1220755) (lf 1220755)) (lf 1548349) (lf 1810525) (lf 4722911483303528431672)) (node (node (lf 14832607389) (lf 1523770) (lf 14832607389) (lf 14832607389)) (lf 4722659250934311747632) (lf 123709890961617) (lf 16980345020)) (node (node (lf 1425579) (lf 131955220676686) (lf 1425579) (lf 1425579)) (lf 14027448519) (lf 7584211047) (lf 8657969249))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (node (lf 1507494) (lf 2064508) (lf 1507494) (lf 1507494)) (lf 1777753) (lf 16779206834)) (node (node (lf 14161436819) (lf 113261375242286) (lf 14161436819) (lf 14161436819)) (lf 68723839311901) (lf 68725987057693) (lf 16711876792)) (node (node (lf 53328528777233) (lf 136351925076026) (lf 53328528777233) (lf 53328528777233)) (lf 12953551032) (lf 7718363235) (lf 909375)) (node (node (lf 16040452263) (lf 123159664394326) (lf 16040452263) (lf 16040452263)) (lf 62127843434513) (lf 909391) (lf 85771570872336))) (node (node (node (lf 1433745) (lf 95667980976156) (lf 1433745) (lf 1433745)) (node (lf 16711688377) (lf 138553901154406) (lf 16711688377) (lf 16711688377)) (lf 66526963769369) (lf 8121147507)) (node (node (lf 101165338624136) (lf 131953073193006) (lf 101165338624136) (lf 101165338624136)) (lf 139101174472861) (lf 794719) (lf 138555311407290)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 127008023109831) (lf 15973802150) (lf 2048238)) (node (node (lf 106114751783057) (lf 133055269191766) (lf 106114751783057) (lf 106114751783057)) (lf 132506252353681) (lf 7449731119) (lf 123154966773776))) (node (node (node (lf 1695919) (lf 123155772080156) (lf 1695919) (lf 1695919)) (node (lf 279256166205636650) (lf 136355683172466) (lf 279256166205636650) (lf 279256166205636650)) (lf 136354476007576) (lf 7986896983)) (node (node (lf 1532061) (lf 105565599039546) (lf 1532061) (lf 1532061)) (lf 4362592315) (lf 1843297) (lf 576529479028670524)) (node (node (lf 15503581351) (lf 117661569302606) (lf 15503581351) (lf 15503581351)) (lf 647243) (lf 60479716802602) (lf 8658067521)) (node (node (lf 105564995960976) (lf 126458870415456) (lf 105564995960976) (lf 105564995960976)) (lf 7718232147) (lf 16040911055) (lf 85772107743256)))) (node (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (node (lf 16308920467) (lf 1966192) (lf 16308920467) (lf 16308920467)) (lf 14497276114) (lf 132507124760752)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (lf 35738222026781) (lf 8389402717) (lf 4722911483302723125304)) (node (node (lf 990895282651824268) (lf 126456320278586) (lf 990895282651824268) (lf 990895282651824268)) (lf 4722659250934311747616) (lf 15101296856) (lf 1056887)) (node (node (lf 1433647) (lf 133054732320846) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 7584211023) (lf 8657969217))) (node (node (node (lf 9664798854) (lf 133051108442136) (lf 9664798854) (lf 9664798854)) (node (lf 1458342) (lf 131956831289446) (lf 1458342) (lf 1458342)) (lf 66526963769431) (lf 137455262646450)) (node (node (lf 10201768082) (lf 117659421818926) (lf 10201768082) (lf 10201768082)) (lf 106115557187741) (lf 139103322218653) (lf 16980599027)) (node (node (lf 53330676293661) (lf 138550948364346) (lf 53330676293661) (lf 53330676293661)) (lf 12953551024) (lf 4353927054535982366758) (lf 778303)) (node (node (lf 1450033) (lf 1753174) (lf 1450033) (lf 1450033)) (lf 62128917192721) (lf 909359) (lf 102264245534736))) (node (node (node (lf 1695889) (lf 102265050841116) (lf 1695889) (lf 1695889)) (node (lf 16711622809) (lf 133057014022256) (lf 16711622809) (lf 16711622809)) (lf 136904298930391) (lf 8121147495)) (node (node (lf 118759605084308) (lf 133052584837166) (lf 118759605084308) (lf 118759605084308)) (lf 105565801365660) (lf 6510338127) (lf 576529479565672540)) (node (node (lf 53330676293649) (lf 1572928) (lf 53330676293649) (lf 53330676293649)) (lf 127008023044231) (lf 15503769766) (lf 8658067577)) (node (node (lf 132504104607919) (lf 136353804124246) (lf 132504104607919) (lf 132504104607919)) (lf 123159329751184) (lf 16175194343) (lf 1179664))) (node (node (node (lf 113261375783046) (lf 1277980) (lf 113261375783046) (lf 113261375783046)) (node (lf 34088887476266) (lf 138555109113976) (lf 34088887476266) (lf 34088887476266)) (lf 51683221192778) (lf 7986798679)) (node (node (lf 1532051) (lf 113262180548666) (lf 1532051) (lf 1532051)) (lf 4362592303) (lf 4722803383716721393744) (lf 139105067049149)) (node (node (lf 15503515783) (lf 123159127523406) (lf 15503515783) (lf 15503515783)) (lf 4058707078566841499718) (lf 8389533805) (lf 8658034801)) (node (node (lf 131953275027600) (lf 131956428636256) (lf 131953275027600) (lf 131953275027600)) (lf 133605092909203) (lf 16040911023) (lf 102264782405656)))) (node (node (node (node (lf 1368199) (lf 1245208) (lf 1368199) (lf 1368199)) (node (lf 133053390676114) (lf 1982578) (lf 133053390676114) (lf 133053390676114)) (lf 14497276102) (lf 1990771)) (node (node (lf 1466515) (lf 102266258800686) (lf 1466515) (lf 1466515)) (lf 68723839311931) (lf 6510321693) (lf 2040024)) (node (node (lf 35736342732825) (lf 131953878499386) (lf 35736342732825) (lf 35736342732825)) (lf 4722659250934311682080) (lf 15101296848) (lf 1056831)) (node (node (lf 495430047092826154) (lf 136353267253326) (lf 495430047092826154) (lf 495430047092826154)) (lf 62128917192783) (lf 7584210991) (lf 8657838145))) (node (node (node (lf 1179789) (lf 136349643374616) (lf 1179789) (lf 1179789)) (node (lf 1515577) (lf 133056342933606) (lf 1515577) (lf 1515577)) (lf 53332287348761) (lf 16309174450)) (node (node (lf 10470203538) (lf 1425454) (lf 10470203538) (lf 10470203538)) (lf 139101174472891) (lf 15034196124) (lf 16980598971)) (node (node (lf 35736342700049) (lf 113262583201856) (lf 35736342700049) (lf 35736342700049)) (lf 12953518256) (lf 131407143297191) (lf 576525630872207422)) (node (node (lf 62126769446959) (lf 126458199326806) (lf 62126769446959) (lf 62126769446959)) (lf 132506252353743) (lf 7449927759) (lf 105562780467216))) (node (node (node (lf 1433735) (lf 113260167282716) (lf 1433735) (lf 1433735)) (node (lf 136902151184537) (lf 136355548954736) (lf 136902151184537) (lf 136902151184537)) (lf 136904298930329) (lf 8121147479)) (node (node (lf 118759605084296) (lf 136351119769646) (lf 118759605084296) (lf 118759605084296)) (lf 138551351550138) (lf 778327) (lf 576529479565672508)) (node (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (lf 117661570228358) (lf 130857387475110) (lf 8658067569)) (node (node (lf 132503030849681) (lf 138552827412566) (lf 132503030849681) (lf 132503030849681)) (lf 131955422773392) (lf 16175194319) (lf 136349106503696))) (node (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 16845873339) (lf 6308986962) (lf 66528440393785)) (node (node (lf 12483526802) (lf 117660227125306) (lf 12483526802) (lf 12483526802)) (lf 4228341807) (lf 4722803383716721393696) (lf 16980590812)) (node (node (lf 126455515504774) (lf 1687630) (lf 126455515504774) (lf 126455515504774)) (lf 495447641426616394) (lf 1957999) (lf 8658034785)) (node (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (lf 14363025554) (lf 4722875450107926216752) (lf 105563317338136)))))
set_option maxRecDepth 65536 in
private def p1779120 : Prog := (q (q (q (q (q (q (q (q (w 0xa7e0b1816504c1 0xa8614681670461 0xa840b181710465 0x9ec0ac827e8543) (w 0xa960b181ce8547 0x9ba114c0bf0451 0xa32153c195032e 0x9d2154c16102d2)) (q (w 0x6761538291033a 0xa9e099813704d5 0xaae05e80bb044d 0x754156c1590349) (w 0x16c0a942af832a 0xace05d80c68563 0x25c08bc1170355 0x6ae01c8002812f))) (q (q (w 0xa7215ac13704d9 0xca15bc277032e 0x65c12542b98122 0xf400142bb847e) (w 0xafe077825e857b 0xb06144819704d9 0xae40118041005d 0x8ca020c0910196)) (q (w 0xa02119c16102da 0x68a10dc21b0252 0x2ac06242818322 0x2a4030809c8573) (w 0xb0e08881a28153 0x972162c001007d 0x540f642c78272 0xbc01942c9847a)))) (q (q (q (w 0xce0ae81ba805f 0x6d20ddc133058d 0x6400141b58256 0x692165c1bb058f) (w 0xb1c12742cd8222 0xb46013808c859f 0x2320bfc15902fd 0xb5601382d380be)) (q (w 0x23216bc13904bd 0x6416b42d98106 0x4e409b825a85b7 0xb7600082d484b7) (w 0x73a16fc0ed0281 0x3ec08f42e18326 0xae60ed82b885c7 0xb960b280e701bd))) (q (q (w 0x6fa0adc0db02b5 0x34c08442e7835a 0xbae092812085d3 0x4fa176c125027d) (w 0x34406e42ef8256 0x54c00580d681bb 0x7740d0400b82a2 0xa06bc159032a)) (q (w 0x68601c81538022 0xbaa178c0830555 0x78c16f42eb8266 0xbd609a814085e7) (w 0x2a2099c13305d9 0x4d417240a9817e 0x4ce0ec813285cb 0x74a06ec0db01b9))))) (q (q (q (q (w 0x2406c42ed835a 0xbe6003808c85ef 0x74a159c0a70565 0x5ec0e942fb82ea) (w 0xbfe02e800285fb 0x632015c02b01fd 0x24c0d440f981f2 0x63606a810881ff)) (q (w 0x73a180c17703a5 0x64406b416582ca 0xc0e0ae81b681af 0x73a182c07d019d) (w 0x36c09043078336 0xc2e04880ca8613 0x8e02280230059 0x332016c0910609))) (q (q (w 0x36c175404580f2 0xc36073814085d7 0x37a187c0270111 0x21c04640df81b6) (w 0x62a189c05d0623 0x542015c1890056 0x40a069c17b01a6 0x6440dc410381f6)) (q (w 0x6e601482e88313 0x73a03ec07d0199 0x49c090419d833a 0x7240e382808243) (w 0xc5e0e38188862b 0x42218cc01b0375 0x6e416540d981b2 0xb52153c2a70376)))) (q (q (q (w 0x6ec18c82cb0032 0x21c04441bb854e 0xa9e02f8310810f 0xa22165c07103d9) (w 0x34c14143198352 0xc76078807a8637 0x42204dc0610135 0x1c18842f785ee)) (q (w 0x240ab42a7854e 0x75c0e74157800e 0xc360f1830c863f 0x92a090c1cd0241) (w 0x7f411d8241012e 0x90606d82e4812f 0xa090c0db0241 0x6c02f42e5802e))) (q (q (w 0x3a406f405f8032 0x8ea06fc1cd0396 0xb4417240e98452 0x72c06d80e08453) (w 0x952070c0d1039a 0x1c16c43218122 0x49c1124323857a 0x63417b4127824a)) (q (w 0x89601e8242831b 0xc05e8017045d 0xc8619080bb044a 0x8ba174c2e900bd) (w 0xc9e1218325817e 0x23417482f700b6 0xba60018029004e 0x8f2074c2ab01d1)))))) (q (q (q (q (q (w 0x3540aa40df81be 0x5c193405d80ba 0xf417240d585d2 0x636080818c8557) (w 0x402174c0030032 0x71c0d142d985b2 0x44c18a42f78392 0x1c16c8108862b)) (q (w 0xf4001803d0012 0x49c10d42d981aa 0xd61908034824f 0x86e125811103f9) (w 0x2e2193c0dd04cd 0x74c0de80030072 0x6c00980f702f2 0x42c0a28149002e))) (q (q (w 0x1cc00d80f6828b 0x2640a280cd00ea 0x812039c10b0292 0x9fa086c10d0222) (w 0x436086820f021e 0x80a087c0d504e9 0x3540a2c26b0226 0x1cc07f810d021e)) (q (w 0x1ce05d82550132 0x9d206ac0d10299 0x8ba086c10d028a 0xa039c0bf00e6) (w 0x22402c8035004a 0x8bc190810b0116 0x73a012c073017e 0x76c159403582da)))) (q (q (q (w 0x2260ea818880e7 0xc4a019c1d70065 0x75417041458002 0x5960f18164829b) (w 0xc3208ec1370239 0x5ac0ad4189826a 0x4d609a816482b7 0x8ba081c1370205)) (q (w 0x39405f818502f2 0x59616c8250826f 0x48613d8121043d 0x8b20b5c093019d) (w 0x8c411582d901ba 0x60c0ba817902ee 0x4dc05f81cd0396 0x95c06e8250817f))) (q (q (w 0x72c046805b05b2 0x4c0f780eb039a 0x264074801b049e 0x2fc12c80270176) (w 0x2ec04c80e905ca 0xab2046c16b004f 0x98205dc1c9038e 0x56414e41218242)) (q (w 0x33c01341378526 0x51c0de813082d7 0x35412e413181ee 0x9f4151827b04d6) (w 0x72406681d30262 0xe402f80570396 0x16402d82d90006 0x1ac05f808d004e))))) (q (q (q (q (w 0x9c202bc2290026 0x7340e5826301ba 0x2ec193810e80d7 0x2640e681cb00d6) (w 0x23c16c805f004a 0x5ac05f808d00b6 0x4ec02f81210452 0x16c001803900ae)) (q (w 0x7da02bc22900b2 0xa5c13380eb0026 0x9405d82848027 0x16c02f8013011e) (w 0x9c02b8229019e 0x16c14180bf011a 0xb42009c3250452 0xc9400982e500d2))) (q (q (w 0xa3c0ac829a8027 0x9e0498288804b 0xa0c02bc17d0561 0x16e068810280b3) (w 0x22202fc11305ed 0x6c405040698252 0xa1c0c8828a80d7 0x64414a408d8512)) (q (w 0x49401940998532 0x2ee05580328143 0x4fa035c08300d5 0x6bc0e04083821a) (w 0x22e003808a817f 0x272068c0f9023d 0x1240f4409d8026 0x3240c1404b8096)))) (q (q (q (w 0x6ec09e40c983a2 0x48c09d811303be 0xb5c18440d581ca 0x35413c80ef057e) (w 0x3fc04882070512 0x3240e181810246 0xc3c04340c983a2 0x21e0d680c9035e)) (q (w 0x1ca064c013063d 0x67c0db407380aa 0x3260b080c881ab 0x68a06ec013039d) (w 0x5c0d540eb821a 0x40e009803481f3 0x9ca079c0f3028d 0x4c152410f8326))) (q (q (w 0x45e04a81168227 0x47e0cb819b0535 0xa0a090c16d060d 0x4c612f800b02de) (w 0x51e0b9816704c5 0xa620acc12f037d 0x4940fc416b824a 0x47c087827482fb)) (q (w 0x31e05e80c6821f 0x88a08fc1030485 0x616125829d0152 0x7aa0c8c2cb048d) (w 0x12e02581fb00a2 0x4fc0be82f302d5 0x20e093808282d7 0x6140cb80a90431))))))) (q (q (q (q (q (q (w 0x85a054c2b70576 0xa1a0bec2010092 0x1241104185829a 0x53c08440498416) (w 0xa2c0c282888213 0x64c0ca828e829f 0x67e0cc829a830b 0xa52064c1990191)) (q (w 0x9a20d1c299029a 0xa5a0dbc265029a 0xa7414d82910192 0xbfc18840c98496) (w 0x6140cf82908377 0x67e0db8266830b 0x67c07381a3052d 0x67e08d810481cf))) (q (q (w 0x20a0d1c1970205 0x65414140838276 0x6f606e8242836f 0xbbc0f580ed0441) (w 0xb7c14c40ed8282 0x3b608680ed03f2 0xa0a0c04b0276 0x72601c808b8116)) (q (w 0x32a054c0a90269 0x2a40be41cb8172 0x434093813f0092 0x4ac04440a98276) (w 0x12409a817c8257 0x7240e54049827e 0x4d404982c0826b 0x4c06f81ec827f)))) (q (q (q (w 0x4fc0d58019006a 0xd408d8106806b 0x2404980910276 0x7201ac1350356) (w 0x20c01f81b90002 0xd4025809300ca 0xa000c1350122 0xfa00ec01d0372)) (q (w 0x19400082dd006a 0x90c0d182888003 0x5d40c1403584da 0xb2203cc00100f2) (w 0x2a400982470482 0x40d0801f002a 0x4d4049809100f2 0x1e607e819e803f))) (q (q (w 0x24409d801f02a6 0x7e00081350126 0x19400f82dd02a5 0x4c0a6401f8002) (w 0x92418a824a8107 0x2a600981fd049a 0x2e206fc2dd054d 0x11600080450342)) (q (w 0x2a409380150091 0x23c00080450342 0x43c048813b021a 0x12600f81350126) (w 0x51c08580e70279 0x37c01481b9020a 0x2a40248153024e 0x7c00080450342))))) (q (q (q (q (w 0x4d404780910126 0x4c2000c13b00ca 0x65c161401f82be 0x1260ec81b4808b) (w 0x19a054c1dd02fd 0x2f4061406782e6 0x2a60b180a88173 0x26a061c1390611)) (q (w 0x17c0a6409b8026 0xa1c144808d02da 0x3fc04782070516 0x27c065405f8646) (w 0x417d805f013f 0x17c048809e80bf 0x73a02fc00105f6 0x4ac10e409f85b2))) (q (q (w 0x2b414582870512 0x3aa073c0cb0146 0x23c0488289011a 0x3fc02f818501ce) (w 0x17e000813b0646 0x17c073c03d05d1 0x12202fc0010646 0xa2c046821d02ba)) (q (w 0x2640224049850a 0x266105829704e2 0x3ae09d805f01d9 0xa076c05f02d5) (w 0x3b40858037000a 0xde000803d01d6 0xf40018005005d 0x401d80370096)))) (q (q (q (w 0x4415e402f8352 0xbe000802f0023 0x24c02f803b0281 0x44000802f0122) (w 0x39c00040118002 0x600083230022 0x4008c0af017d 0xde08781bc805f)) (q (w 0x3fc017810f023d 0x2bc031806a805f 0x90c16080dc8097 0xbb40af80650096) (w 0xbe07f8001005e 0xc3c0148091033d 0x17e00880df0376 0x702031c30f0115))) (q (q (w 0xfe0d6803f0166 0x24402f804b00f2 0x21c17d404b80c6 0x18c049804a80bf) (w 0x19409d8001005e 0xbe0ae80a88003 0xc12000c00104f1 0xbc104404b80ca)) (q (w 0x43c04c82810222 0x1ae032807c80c7 0xa2409483170299 0xa8403580a3043a) (w 0xb32035c0650076 0xa741088299026e 0x44401281a480f3 0x1ac106829b052a)))))) (q (q (q (q (q (w 0x43c025808f00f2 0x9c4038802e804b 0x9dc13a81f104de 0x4640a44025804a) (w 0x5ec071815080d7 0xb4012806b01ee 0x1aa012c00100ca 0xbc138407181ee)) (q (w 0x32203cc27704de 0x20c0c8406380c6 0x1f4031807880fb 0xb4150804b011e) (w 0x12e01280650192 0x43c02580dd0499 0x12e03280250542 0xa8402580dd0491))) (q (q (w 0x12e0128065021e 0xb40d982fd00e1 0x4012804b00ca 0xa2c0348288804b) (w 0x28c056821d050e 0x114136402d8196 0x23c103808d0512 0x84067402d805a)) (q (w 0x852010c0910082 0xb401b40458252 0x51a025c0250042 0x96012804b002a) (w 0x10400280210019 0x1aa006c02d000b 0xb840b9825f01de 0x1414482430026)))) (q (q (q (w 0x8600982e0800b 0x4012800d0009 0xb8a000c0ff050e 0x1614381c30246) (w 0x9b400280af023d 0x607f8001021e 0x600083230069 0x84a002c1ad0055)) (q (w 0x3611a823900d2 0xa7c146816f04c5 0xa5c0898290804b 0xbc122402d8496) (w 0xd606e824d048e 0x91c122821b01ad 0x4c11f824d0492 0xa2c18182848083))) (q (q (w 0x9e2025c0a3011a 0xabc14240498092 0x9c141810d0516 0x2b4065830b011e) (w 0x411780570092 0x15c0b182828093 0x8bc0248037050a 0x44415740378002)) (q (w 0xa2c103828504da 0x32c04780270506 0x15c11740278096 0x8da013c001004e) (w 0x32c0518001001a 0xbc141400d8122 0xa2402b828500da 0xec013828b001a))))) (q (q (q (q (w 0x3402580cc801b 0x43c1548034801b 0x4117806d00ae 0x44c04b402f801a) (w 0xc401782970522 0x43c0608057004e 0x3411780370276 0x6c01240278002)) (q (w 0xb4020810f039e 0x4006822f021e 0x15c01380cf0122 0x60a006c001045e) (w 0x8bc012c07502f2 0x36000800d004f 0x3419180130485 0x8bc02b82a9033a))) (q (q (w 0x4013400d8002 0xaa404f800d801a 0x65406e402d836e 0xb60168288805f) (w 0xf40a9818d0039 0xc6006802d01a6 0x7400a8147029d 0xc411782d9028a)) (q (w 0x63a00ac00d005a 0xc600180fd010a 0x541918035858a 0x560168057001a) (w 0x3401c805d0005 0x7200ac015005a 0xb640a7401d828a 0x54006802702da)))) (q (q (q (w 0xa240178282805b 0x8bc0b6802f8486 0xa01bc02d0646 0x5d401a803902ae) (w 0x3401680370646 0x3600a8025002a 0xb606f80158022 0x3401682dd007d)) (q (w 0x54017402d802a 0x9401640158552 0x841434015802a 0x740a982250512) (w 0x8cc00a822f0002 0xb4200ec00d0022 0xbb401f80fd0212 0x441178001003a))) (q (q (w 0x5402b800d002a 0x6006801500be 0x362006c05103dd 0x14c0f440158202) (w 0xb6c018401d80aa 0x4540d34021856a 0xb6c00d82d4804b 0x52016c2db0006)) (q (w 0xb412d80d90052 0xad406982db0042 0x454144401585ae 0xa600a81ce8043) (w 0x30a016c06100cd 0xcc142402f8246 0xbe017825e8063 0x74102804f03e5)))))))) (q (q (q (q (q (q (w 0xce00a80dc803b 0xa22000c0150001 0x77c1444035836e 0x54170403784f2) (w 0x10600a8102807f 0x482024c01501a1 0x54171404b802a 0x2e0e8800a802b)) (q (w 0x13e14581db04a9 0x14614382e701fe 0x454015c02b050d 0x7440c04055834e) (w 0x69c0a1805500bb 0x36c08e405180a2 0xbe4169405581f6 0x126094804880bf))) (q (q (w 0x18e00982ab0475 0x17c04080e1059d 0x18c009823b04ae 0x1c004815480bf) (w 0x4c11d805f057a 0x79c13c400782ca 0x5dc0c0400984aa 0x794142405f81de)) (q (w 0x3bc004406384aa 0x19603181770302 0x19e14481e104a9 0x6fc005805b0505) (w 0x14408a826d04be 0x19402781c500ce 0x2e00481430216 0x6fc136812300a9)))) (q (q (q (w 0xa1c032804f04be 0x1740048067022a 0x144033400b8016 0x18c004800b030e) (w 0xa4004c067034e 0x13e05e80068017 0x4c113803d058d 0x3fc00040518456)) (q (w 0x14402781c700ab 0x8f200dc01b00a3 0xc009801b007a 0xa22001c051002e) (w 0x3fc00bc28503ba 0x1fc04d401b80aa 0x5e00b8054807b 0x14614481d50515))) (q (q (w 0x3fc00080ff006d 0x6e12f801b00be 0xa2016c0130059 0xbc17340298336) (w 0x1440004037850e 0x334036802c8003 0x90c030809d0146 0x6c01380010022)) (q (w 0x8ba000c0ff002e 0x4b410e401180de 0x160028286802f 0x7fa005c0010015) (w 0x6e0fd8205009a 0xa013c03b01d1 0xaac07c80450186 0x6c4024402d8026))))) (q (q (q (q (w 0x1c109823505e2 0x1e027802d01d2 0x1c00a82d90459 0xb402782130252) (w 0x1e000802d004e 0x7406081a10035 0x260008008802b 0x90a00dc15b04bd)) (q (w 0x540ff4027817e 0x3e0078022805b 0xa1a011c0090065 0x6b414340338316) (w 0x12600480c4808b 0xa1a026c00905e9 0x2401f404f85ce 0x14600480b8807f))) (q (q (w 0x10202ac323050d 0x2402540418012 0x16e00480c68097 0x352014c0090051) (w 0x14c00640098012 0x17e0af800a801b 0x52031c16d045d 0x5bc005401580a6)) (q (w 0x5e00b81c280cb 0xb412981a10019 0x68400e400d825a 0x360968001001a) (w 0x7610380470439 0x36000800d04aa 0x472016c1690015 0xa2c0d781bf0246)))) (q (q (q (w 0x9b400380fb01b6 0xc121805505b2 0x12c11740038026 0x15413680030556) (w 0xa2401081a6800f 0x4a405580890027 0xa2c003803b043a 0x152003c05504aa)) (q (w 0x74c0af8003007e 0x4e0098007035e 0x57c009802904d9 0x15400381af03a6) (w 0xc00540078006 0x72010c19b0027 0x7c00c80490356 0x9b400182550042))) (q (q (w 0x660d4808f022e 0x29c05280170515 0x54c00740178146 0x7415c400f8072) (w 0x760018255043a 0x48c0a181810061 0x2dc0e8801d001e 0x64002802b0516)) (q (w 0x45c0d381a9011e 0x9540038243002e 0x3e001805e800b 0x59c0b18059045d) (w 0x7c00540198026 0x64142818101de 0x141608003001e 0x3bc032825e800b)))))) (q (q (q (q (q (w 0x15c0bc82830302 0xc6c12f400f8006 0xc005817302e2 0x74007822e803b) (w 0x1ea007c019050a 0x5d4017818301e6 0x9401a80d300ae 0x14200cc005001e)) (q (w 0xdc145815d0012 0x5c01282890326 0x1c00782550486 0x140698019050a) (w 0x15c0088057045e 0x641428025006a 0x1612a8005001e 0x1e14181990025))) (q (q (w 0x15c14181990059 0x5409940098006 0xc640d380950216 0x18c00981930512) (w 0xa2c002827904aa 0x7d2004c0550012 0x60c036807700e6 0x1413c825502f2)) (q (w 0x3e00482430516 0x6040c1831d04bd 0x3c117815f02e6 0x1417582788023) (w 0xf401940138516 0x3c4009825e802f 0x3c0c0818300f6 0x29c00380168027)))) (q (q (q (w 0x5d4117824304aa 0x3c008801303a2 0x6a003c28b0012 0x5d40bb82830296) (w 0x3e020822e8013 0x254103805300b5 0x3c0c982890632 0x184004818300da)) (q (w 0x1413c8255045e 0x66418d826c8013 0x1dc07a800b0336 0x240bc81810306) (w 0x97a004c0050006 0xc6c085800d009a 0xc6413681a7012a 0x64c0cd81990512))) (q (q (w 0x70402e80e50016 0xc00480a30386 0xe003800504f2 0xc0228301006d) (w 0x2c40ac4003800e 0xc1218027035e 0x18a001c007000a 0xe001816900b2)) (q (w 0x13c0e080430169 0x66c0074007808a 0x58401182428013 0x162005c003050a) (w 0x2e003800b0332 0x97c08580150311 0xc6418d81a7012a 0x9540c981990512))))) (q (q (w 0xc142800504f2 0x2c004826d001e 0x9e2003c243000e 0xc14280050142) (w 0x954003828b014e 0x6bc0df40078486 0x4941454009800e 0x1413c81230012)) (w 0x2405d828a8017 0x1412a821d025e 0xec0058003050a 0x1000e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779120 : (runProg 5 (evenMask 217) (s1779120,get4 s1779120 0) p1779120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h75 h79 h80 h91 h95 h109 h111 h114 h117 h123 h128 h136
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u81 := (R u114 Z4004 114)
  have u97 := (R u114 Z4090 114)
  have u45 := (R u114 (R Z4126 u109 109) 114)
  have u53 := (R (R u114 Z4144 114) u117 117)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have u61 := (R u63 (R u53 (R u45 Z3138 45) 53) 63)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s1779120 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1273 91),Z4140,(R u91 Z1273 91),(R u91 Z1273 91)⟩,(R (R (R Z2115 u97 97) u106 106) u109 109),(R (R (R Z2906 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z385 71),Z3957,(R u71 Z385 71),(R u71 Z385 71)⟩,(R Z1495 u95 95),(R (R (R u45 (R Z2300 u13 13) 45) u61 61) u173 173),(R Z3092 u188 188)⟩,⟨⟨(R u77 Z703 77),Z4056,(R u77 Z703 77),(R u77 Z703 77)⟩,Z1606,(R Z2460 u176 176),(R (R (R Z3225 u118 118) u122 122) u128 128)⟩,⟨⟨(R u53 Z1038 53),Z4108,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z1984 u7 7) u167 167),(R u63 (R u53 Z2808 53) 63),(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3934,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R u114 Z4150 114),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩,(R (R (R Z2222 u75 75) u111 111) u123 123),(R (R (R Z2959 u113 113) u122 122) u123 123)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4019,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,Z1510,(R u45 Z2339 45),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z790,Z4062,Z790,Z790⟩,Z1643,(R (R (R Z2486 u80 80) u111 111) u128 128),(R u63 Z3243 63)⟩,⟨⟨(R u71 Z1161 71),Z4113,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2020,(R u63 (R u53 Z2817 53) 63),Z3895⟩⟩,⟨⟨⟨(R u79 (R u71 Z331 71) 79),Z3939,(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,⟨(R u91 Z1426 91),Z4156,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2233,Z2966⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,Z1536,(R (R (R Z2380 u102 102) u106 106) u109 109),(R u127 Z3163 127)⟩,⟨⟨Z795,Z4068,Z795,Z795⟩,Z1763,(R (R (R Z2641 u113 113) u116 116) u123 123),(R u127 Z3254 127)⟩,⟨⟨Z1192,Z4120,Z1192,Z1192⟩,Z2047,(R u63 Z2824 63),Z3907⟩⟩,⟨⟨⟨(R u79 (R u71 Z344 71) 79),Z3950,(R u79 (R u71 Z344 71) 79),(R u79 (R u71 Z344 71) 79)⟩,⟨Z1447,Z4164,Z1447,Z1447⟩,(R (R Z2273 u100 100) u106 106),(R u63 Z3029 63)⟩,⟨⟨(R u79 (R u77 Z645 77) 79),Z4033,(R u79 (R u77 Z645 77) 79),(R u79 (R u77 Z645 77) 79)⟩,(R (R Z1551 u86 86) u90 90),(R u63 (R u45 Z2396 45) 63),(R (R Z3200 u61 61) u190 190)⟩,⟨⟨(R u91 Z960 91),Z4075,(R u91 Z960 91),(R u91 Z960 91)⟩,(R (R Z1795 u97 97) u100 100),Z2652,(R u63 Z3267 63)⟩,⟨⟨Z1228,(R u114 Z4134 114),Z1228,Z1228⟩,Z2064,(R u127 Z2841 127),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3929,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u91 Z1274 91),(R u114 Z4142 114),(R u91 Z1274 91),(R u91 Z1274 91)⟩,(R Z2191 u171 171),(R (R (R Z2907 u116 116) u118 118) u128 128)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3959,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1500,Z2329,(R Z3094 u188 188)⟩,⟨⟨(R u77 Z707 77),(R u114 Z4058 114),(R u77 Z707 77),(R u77 Z707 77)⟩,(R Z1628 u160 160),Z2472,(R (R (R Z3229 u118 118) u122 122) u128 128)⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),Z4110,(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,(R u71 Z1991 71),(R u63 Z2811 63),(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R u114 Z4152 114),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩,Z2223,(R (R (R Z2960 u113 113) u122 122) u123 123)⟩,⟨⟨(R u65 Z452 65),Z4022,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1516,Z2345,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z792,Z4063,Z792,Z792⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u53 Z2499 53),(R u63 Z3245 63)⟩,⟨⟨(R u71 Z1174 71),Z4115,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2021,(R u63 (R u53 Z2820 53) 63),Z3896⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),Z3943,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨(R u91 Z1427 91),Z4157,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2242,(R u63 Z3019 63)⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z4030,(R (R Z612 u75 75) u80 80),(R (R Z612 u75 75) u80 80)⟩,Z1542,(R u63 (R u45 Z2385 45) 63),(R (R Z3175 u109 109) u117 117)⟩,⟨⟨Z796,Z4070,Z796,Z796⟩,Z1789,(R (R (R Z2642 u113 113) u116 116) u123 123),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z1216,Z4121,Z1216,Z1216⟩,Z2057,(R u63 Z2826 63),Z3909⟩⟩,⟨⟨⟨(R u79 (R u71 Z346 71) 79),Z3952,(R u79 (R u71 Z346 71) 79),(R u79 (R u71 Z346 71) 79)⟩,⟨(R (R Z1469 u61 61) u157 157),Z4165,(R (R Z1469 u61 61) u157 157),(R (R Z1469 u61 61) u157 157)⟩,(R (R Z2275 u100 100) u106 106),(R u63 Z3030 63)⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z4050,(R u79 (R u77 Z647 77) 79),(R u79 (R u77 Z647 77) 79)⟩,(R u63 Z1557 63),Z2435,(R (R Z3201 u61 61) u190 190)⟩,⟨⟨(R u91 Z961 91),Z4103,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u53 (R u45 Z1866 45) 53),(R (R (R u53 Z2726 53) u61 61) u181 181),(R u63 Z3268 63)⟩,⟨⟨(R (R Z1229 u84 84) u86 86),Z4135,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,(R u45 Z2076 45),(R u127 Z2849 127),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3931,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z1277 91),(R u114 Z4146 114),(R u91 Z1277 91),(R u91 Z1277 91)⟩,(R (R (R Z2219 u75 75) u111 111) u123 123),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R u65 Z440 65),Z3960,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1503,(R u45 Z2332 45),(R Z3096 u188 188)⟩,⟨⟨(R Z723 u80 80),Z4059,(R Z723 u80 80),(R Z723 u80 80)⟩,(R Z1629 u160 160),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u63 Z3233 63)⟩,⟨⟨Z1129,Z4111,Z1129,Z1129⟩,Z2011,(R u63 Z2814 63),(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3937,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z4154,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩,Z2229,(R (R Z2961 u122 122) u123 123)⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z4023,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,Z1529,Z2371,(R u127 Z3151 127)⟩,⟨⟨Z793,Z4064,Z793,Z793⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2619 u179 179),(R u63 Z3246 63)⟩,⟨⟨Z1182,(R u114 Z4117 114),Z1182,Z1182⟩,Z2031,(R u63 (R u53 Z2821 53) 63),Z3902⟩⟩,⟨⟨⟨(R u79 (R u71 Z335 71) 79),Z3945,(R u79 (R u71 Z335 71) 79),(R u79 (R u71 Z335 71) 79)⟩,⟨(R u91 Z1430 91),Z4162,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2255,(R u63 Z3023 63)⟩,⟨⟨(R (R Z614 u75 75) u80 80),Z4031,(R (R Z614 u75 75) u80 80),(R (R Z614 u75 75) u80 80)⟩,(R (R Z1547 u86 86) u90 90),(R u63 Z2390 63),(R (R Z3198 u61 61) u190 190)⟩,⟨⟨Z797,(R u114 Z4072 114),Z797,Z797⟩,Z1792,(R (R (R Z2644 u113 113) u116 116) u123 123),(R u63 Z3265 63)⟩,⟨⟨Z1217,Z4122,Z1217,Z1217⟩,(R (R Z2059 u100 100) u102 102),(R u127 Z2837 127),(R u114 Z3911 114)⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R u114 Z3954 114),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R (R (R Z1471 u13 13) u61 61) u157 157),Z4167,(R (R (R Z1471 u13 13) u61 61) u157 157),(R (R (R Z1471 u13 13) u61 61) u157 157)⟩,(R (R (R u45 Z2297 45) u61 61) u173 173),(R u63 Z3035 63)⟩,⟨⟨(R u79 (R u77 Z656 77) 79),Z4053,(R u79 (R u77 Z656 77) 79),(R u79 (R u77 Z656 77) 79)⟩,(R u63 Z1562 63),(R Z2456 u176 176),Z3213⟩,⟨⟨(R u91 Z963 91),Z4105,(R u91 Z963 91),(R u91 Z963 91)⟩,(R Z1979 u167 167),(R u53 Z2755 53),(R u63 Z3269 63)⟩,⟨⟨(R (R Z1231 u84 84) u86 86),Z4137,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2106,(R u127 Z2850 127),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u114 Z3933 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u114 Z4148 114),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R (R (R Z2221 u75 75) u111 111) u123 123),Z2912⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4018,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,Z1504,(R u45 Z2333 45),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z789,Z4061,Z789,Z789⟩,(R Z1630 u160 160),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u63 Z3236 63)⟩,⟨⟨(R (R Z1153 u7 7) u151 151),Z4112,(R (R Z1153 u7 7) u151 151),(R (R Z1153 u7 7) u151 151)⟩,Z2019,(R u63 Z2815 63),(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u86 86) u102 102),Z3938,(R (R (R (R Z296 u66 66) u69 69) u86 86) u102 102),(R (R (R (R Z296 u66 66) u69 69) u86 86) u102 102)⟩,⟨Z1394,Z4155,Z1394,Z1394⟩,Z2230,(R (R (R Z2962 u113 113) u122 122) u123 123)⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R u114 Z4027 114),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,Z1530,(R (R (R Z2377 u102 102) u106 106) u109 109),(R u127 Z3154 127)⟩,⟨⟨Z794,Z4067,Z794,Z794⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2639,(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨⟨Z1191,Z4118,Z1191,Z1191⟩,Z2045,(R u63 Z2823 63),Z3903⟩⟩,⟨⟨⟨(R u79 (R u71 Z343 71) 79),Z3949,(R u79 (R u71 Z343 71) 79),(R u79 (R u71 Z343 71) 79)⟩,⟨Z1439,Z4163,Z1439,Z1439⟩,Z2268,(R u63 Z3024 63)⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z4032,(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,(R (R Z1548 u86 86) u90 90),(R u63 (R u45 Z2394 45) 63),(R (R Z3199 u61 61) u190 190)⟩,⟨⟨Z917,Z4073,Z917,Z917⟩,(R (R Z1794 u97 97) u100 100),(R (R Z2646 u113 113) u123 123),(R u63 Z3266 63)⟩,⟨⟨Z1218,Z4123,Z1218,Z1218⟩,(R (R Z2060 u100 100) u102 102),(R u127 Z2840 127),Z3916⟩⟩,⟨⟨⟨Z353,Z3955,Z353,Z353⟩,(R u77 Z1483 77),(R (R (R u45 (R Z2299 u13 13) 45) u61 61) u173 173),Z3075⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z4054,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,(R u63 Z1568 63),(R Z2458 u176 176),(R (R (R Z3224 u118 118) u122 122) u128 128)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R u114 Z4107 114),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R (R Z1982 u7 7) u167 167),Z2806,(R u63 Z3270 63)⟩,⟨⟨Z1235,Z4139,Z1235,Z1235⟩,(R (R (R Z2112 u97 97) u106 106) u109 109),(R Z2881 u184 184),Z3925⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779120 ok1779120)
