import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12550774955) (lf 136904298930389) (lf 3285391)) (node (lf 114908697059469) (lf 106115288719513) (lf 123710025179345) (lf 131951999451166)) (node (lf 84628054252200188107210760) (lf 581699) (lf 16175136976) (lf 126458199326806)) (node (lf 35736342700049) (lf 53331750363153) (lf 3547567) (lf 35736342700049))) (node (node (lf 11208302727) (lf 1360014) (lf 1558296054712647706) (lf 3219847)) (node (lf 10403111059) (lf 9150449853405433495704) (lf 958565) (lf 1335402)) (node (lf 10671579283) (lf 127008023060679) (lf 1135041811574325428) (lf 136354475212896)) (node (lf 15100813465) (lf 119861130461395) (lf 3178789) (lf 15100813465))) (node (node (lf 1812062219) (lf 12416622771) (lf 68725987057741) (lf 126453501706256)) (node (lf 14295670933) (lf 1126003273486385306) (lf 136905372803303) (lf 105565599039546)) (node (lf 14832328845) (lf 15638143177) (lf 136905641238713) (lf 138555109113976)) (node (lf 10773348927599370633250) (lf 16443482325) (lf 3408193) (lf 10773348927599370633250))) (node (node (lf 13758505101) (lf 101717107957911) (lf 16980353229) (lf 10201374744)) (node (lf 87421443301511) (lf 139101174472885) (lf 1135039063399366828) (lf 131954281152576)) (node (lf 122606352326799) (lf 15906611405) (lf 1139548161054703836) (lf 122606352326799)) (node (lf 127005875314855) (lf 1777753) (lf 3359067) (lf 127005875314855)))) (node (node (node (lf 1204363) (lf 4094042157) (lf 123709622395033) (lf 3424627)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 1013431976714764448) (lf 12482723875)) (node (lf 6789122479188201341064) (lf 630857) (lf 203416228479026) (lf 138552827412566)) (node (lf 10805829785) (lf 132505178579089) (lf 3178773) (lf 10805829785))) (node (node (lf 13355835527) (lf 3959873587) (lf 9224371956933029675210) (lf 3383707)) (node (lf 14161240211) (lf 1414163272303001642) (lf 2007269) (lf 102266795671606)) (node (lf 12550627475) (lf 117661167575174) (lf 16577781975) (lf 1876074)) (node (lf 106113677861009) (lf 1744981) (lf 3359031) (lf 106113677861009))) (node (node (lf 10403029131) (lf 12416622741) (lf 15101305051) (lf 138548129792016)) (node (lf 30238650343447) (lf 68723839311925) (lf 136904835915945) (lf 123157785346106)) (node (lf 990895282853200020) (lf 50033081294923) (lf 1121531562716496056) (lf 990895282853200020)) (node (lf 1417385) (lf 1540279456911474758) (lf 3547567) (lf 1417385))) (node (node (lf 43432789811215) (lf 1107986675685277862) (lf 15101321375) (lf 131951596797976)) (node (lf 118209782161559) (lf 16980091061) (lf 925799) (lf 14362001486)) (node (lf 720663361889681550) (lf 5436465223) (lf 1139544861982818492) (lf 720663361889681550)) (node (lf 127005875298439) (lf 66526426882073) (lf 3539291) (lf 127005875298439)))) (node (node (node (lf 1006706695) (lf 15906218155) (lf 8265118743802991411352) (lf 3252619)) (node (lf 1812111379) (lf 106115288604825) (lf 1859683) (lf 639011)) (node (lf 7969822190145161576584) (lf 1876169) (lf 112434676557187076642734132) (lf 126458467762266)) (node (lf 88521357598865) (lf 132506252353681) (lf 3522841) (lf 88521357598865))) (node (node (lf 9740205152083120300038) (lf 102816485367955) (lf 9224362949183415074970) (lf 100065222246416)) (node (lf 1243039680132456466) (lf 138001394393267) (lf 128108608413863) (lf 119858981978166)) (node (lf 102815008776339) (lf 5436416009) (lf 2039929) (lf 15435907174)) (node (lf 319523) (lf 7852433429) (lf 3522871) (lf 319523))) (node (node (lf 13624270987) (lf 16443154581) (lf 14832853197) (lf 100065759117336)) (node (lf 47832446984211) (lf 12953559227) (lf 9150634525732254580904) (lf 136351925076026)) (node (lf 1302559) (lf 6241787981) (lf 138555311210682) (lf 1302559)) (node (lf 1876141) (lf 119311441649815) (lf 3342661) (lf 1876141))) (node (node (lf 87420906365063) (lf 1515577) (lf 1008928926708973726) (lf 102265185058846)) (node (lf 100615985488007) (lf 1441187618913452064) (lf 843855) (lf 1876046)) (node (lf 999886538786652302) (lf 5302181903) (lf 16779231454) (lf 999886538786652302)) (node (lf 7046832169) (lf 136903762043093) (lf 3440993) (lf 7046832169)))) (node (node (node (lf 4764852231) (lf 1062952877763674252) (lf 1794139) (lf 3449251)) (node (lf 5570256915) (lf 7084382990303170461848) (lf 15302680738) (lf 14631067738)) (node (lf 32437673615371) (lf 1630279) (lf 139104664330421) (lf 15369764960)) (node (lf 123705863954577) (lf 1728595) (lf 3440927) (lf 123705863954577))) (node (node (lf 110511187435657) (lf 837769598262853778) (lf 53332555817037) (lf 117657408552976)) (node (lf 12147925139) (lf 138001260044443) (lf 1108013067185733798) (lf 12214681654)) (node (lf 120409073868947) (lf 15638012103) (lf 1693419988130136120) (lf 16107044970)) (node (lf 1368227) (lf 14295916693) (lf 3506491) (lf 1368227))) (node (node (lf 9731940491) (lf 1396146674501828630) (lf 139103322218701) (lf 10201186328)) (node (lf 47832446984199) (lf 12685107373) (lf 1941613) (lf 123158187999296)) (node (lf 1288046537603203086) (lf 15906480331) (lf 1711436585662906428) (lf 1288046537603203086)) (node (lf 10847144904496058220550) (lf 9076798002144061571222) (lf 3359063) (lf 10847144904496058220550))) (node (node (lf 10671480967) (lf 66524816023577) (lf 1585320401323032608) (lf 119857371365406)) (node (lf 6715326495144419672198) (lf 12953551032) (lf 7583965233) (lf 16643981390)) (node (lf 53328528793625) (lf 53331750412361) (lf 3326211) (lf 53328528793625)) (node (lf 12416524425) (lf 123709622509721) (lf 3162467) (lf 12416524425))))) (node (node (node (node (lf 1138823) (lf 11611234443) (lf 123709622493337) (lf 3482023)) (node (lf 114908697059465) (lf 136902151184567) (lf 123710025113761) (lf 136350046027806)) (node (lf 88520954929301) (lf 614467) (lf 7852417075) (lf 14362165334)) (node (lf 53328528744465) (lf 62128917192721) (lf 3383707) (lf 53328528744465))) (node (node (lf 13355786375) (lf 11409866894) (lf 1558296054712582170) (lf 3375485)) (node (lf 12013723795) (lf 9150449853405299277976) (lf 1876195) (lf 16107462768)) (node (lf 10671579275) (lf 118210990497927) (lf 16712130791) (lf 138553498501216)) (node (lf 12953329809) (lf 117661972979858) (lf 3195173) (lf 12953329809))) (node (node (lf 2885902347) (lf 12685058227) (lf 123709890978005) (lf 9664544784)) (node (lf 954862087250813074) (lf 1126002723126591642) (lf 132506789404873) (lf 12482887738)) (node (lf 14832279693) (lf 14564270217) (lf 1121531563521933528) (lf 14832279693)) (node (lf 1384611) (lf 16443416725) (lf 3440961) (lf 1384611))) (node (node (lf 13758734477) (lf 101717107859607) (lf 9298167940976811344076) (lf 15369175064)) (node (lf 100615985504407) (lf 12953559213) (lf 1080994217999302828) (lf 136352327729216)) (node (lf 122606218076311) (lf 14832738445) (lf 1139548161054703804) (lf 122606218076311)) (node (lf 12282290311) (lf 66526963769431) (lf 3391835) (lf 12282290311)))) (node (node (node (lf 1335435) (lf 7315267629) (lf 136904298930329) (lf 3506547)) (node (lf 936836693155233932) (lf 106115288703129) (lf 1013431976714698912) (lf 12483584058)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 2007157) (lf 123159932829786)) (node (lf 10805829777) (lf 132506252353737) (lf 3277077) (lf 10805829777))) (node (node (lf 11208417415) (lf 3691405331) (lf 8191345281055680184474) (lf 83572547584016)) (node (lf 14161436819) (lf 1414163272303001626) (lf 1892455) (lf 105565330604086)) (node (lf 14698111123) (lf 126457260597382) (lf 16577781943) (lf 16108003440)) (node (lf 123705863905425) (lf 6241820755) (lf 3408183) (lf 123705863905425))) (node (node (lf 11476770955) (lf 16443187381) (lf 139103053766869) (lf 86871619387416)) (node (lf 47830836387863) (lf 68723839311917) (lf 136905372803273) (lf 15369453626)) (node (lf 990895282853200012) (lf 50033081278475) (lf 16980599003) (lf 990895282853200012)) (node (lf 1482921) (lf 1540279456911474710) (lf 3178821) (lf 1482921))) (node (node (lf 43432789794827) (lf 1107986675685277846) (lf 14967070935) (lf 136349643374616)) (node (lf 100615985488019) (lf 16980091053) (lf 925775) (lf 14630469710)) (node (lf 999887088878043286) (lf 5436465167) (lf 2056439) (lf 999887088878043286)) (node (lf 8486322021408760414342) (lf 66526963769417) (lf 3318163) (lf 8486322021408760414342)))) (node (node (node (lf 2617319431) (lf 12684992653) (lf 9150593986187843240088) (lf 3375481)) (node (lf 3422724115) (lf 136902151184553) (lf 7181492323) (lf 1335374)) (node (lf 7969822190145161560200) (lf 1745101) (lf 139104933028053) (lf 14630600794)) (node (lf 106113677910169) (lf 1080987069898653896) (lf 3244315) (lf 106113677910169))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 9224371956382669815962) (lf 102264245534736)) (node (lf 10268876947) (lf 103916399583387) (lf 1108013067185963206) (lf 123157516910646)) (node (lf 120407194820755) (lf 7047028745) (lf 66528305946681) (lf 131956831289446)) (node (lf 352291) (lf 14564368595) (lf 3359035) (lf 352291))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 16980353243) (lf 102264782405656)) (node (lf 30238650327047) (lf 139101174472891) (lf 9150666052578913616040) (lf 138550948364346)) (node (lf 1288047087694594070) (lf 7315628109) (lf 2072701) (lf 1288047087694594070)) (node (lf 1876149) (lf 118211661586583) (lf 3342663) (lf 1876149))) (node (node (lf 9731956871) (lf 35737953558553) (lf 1843297) (lf 105563719991326)) (node (lf 118208171532423) (lf 1441187618913386528) (lf 1974385) (lf 15435874382)) (node (lf 1318945) (lf 12322785372643846045710) (lf 3162371) (lf 1318945)) (node (lf 12416524455) (lf 119311441764505) (lf 3490145) (lf 12416524455)))) (node (node (node (lf 2617434119) (lf 11476983951) (lf 51133398278219) (lf 3506553)) (node (lf 10134659219) (lf 9150449853405433594024) (lf 827491) (lf 15033720928)) (node (lf 50029859659787) (lf 47834058006599) (lf 1135043461982748884) (lf 126458870415456)) (node (lf 123708011454623) (lf 6107619411) (lf 3473695) (lf 123708011454623))) (node (node (lf 900812294115631238) (lf 1482805) (lf 68725987057755) (lf 119856431841296)) (node (lf 12147957909) (lf 846779546229620890) (lf 1108012517094375590) (lf 131953610063926)) (node (lf 8043618172539877081226) (lf 14564335817) (lf 1693419987324829752) (lf 16643981418)) (node (lf 1400995) (lf 14832836821) (lf 3522875) (lf 1400995))) (node (node (lf 95117487743115) (lf 1396146674501730326) (lf 15101305037) (lf 117657945423896)) (node (lf 87421443301523) (lf 139100906021037) (lf 110016382146554406048989228) (lf 15369502784)) (node (lf 88521357615247) (lf 14832771277) (lf 139105067245805) (lf 88521357615247)) (node (lf 12282306727) (lf 9076770979996205891734) (lf 3424599) (lf 12282306727))) (node (node (lf 711647915559436422) (lf 106115288719541) (lf 1585320401054597152) (lf 123155906297886)) (node (lf 7896026202252887867526) (lf 106115490054304) (lf 132506990739664) (lf 16912449614)) (node (lf 35736342749201) (lf 62128917192783) (lf 3350935) (lf 35736342749201)) (node (lf 15637881001) (lf 136903762043081) (lf 3342691) (lf 15637881001))))) (node (node (node (node (lf 1204359) (lf 12550758539) (lf 136903762026649) (lf 3359091)) (node (lf 114909770817679) (lf 101717107875993) (lf 123709622460577) (lf 138549069316126)) (node (lf 101715631349911) (lf 680003) (lf 203417436569650) (lf 131955757547606)) (node (lf 53330676293657) (lf 132506252353741) (lf 3260681) (lf 53330676293657))) (node (node (lf 10134610055) (lf 62126769446929) (lf 1558295504352788506) (lf 3391869)) (node (lf 14161207443) (lf 1531963) (lf 1908965) (lf 16644333688)) (node (lf 12550660251) (lf 127007083520135) (lf 16712130775) (lf 15436914790)) (node (lf 15100813457) (lf 119860996235410) (lf 3326245) (lf 15100813457))) (node (node (lf 5033385995) (lf 16443154611) (lf 123709890977997) (lf 131951059927056)) (node (lf 1237015) (lf 1548349) (lf 132506789404841) (lf 117660227125306)) (node (lf 846764701211852940) (lf 15638012041) (lf 1121531563521933496) (lf 846764701211852940)) (node (lf 1417379) (lf 9003002018649834406036) (lf 3506497) (lf 1417379))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 15101321435) (lf 126454038577176)) (node (lf 118208171548823) (lf 139101174472877) (lf 1135037413527748780) (lf 639043)) (node (lf 122606218076303) (lf 15906480269) (lf 1139548161054572732) (lf 122606218076303)) (node (lf 15503646887) (lf 53332287348761) (lf 3440987) (lf 15503646887)))) (node (node (node (lf 1335443) (lf 12684992683) (lf 136903761928345) (lf 3539315)) (node (lf 936836693155233928) (lf 136902151184565) (lf 1013431976446263456) (lf 12886237248)) (node (lf 7969822190145161576596) (lf 1679561) (lf 8389599349) (lf 14630559834)) (node (lf 12953329823) (lf 123709085524113) (lf 3375385) (lf 12953329823))) (node (node (lf 13355901063) (lf 102816619602099) (lf 9224371956933029675162) (lf 86871082516496)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 6913024039) (lf 12214452278)) (node (lf 12550627467) (lf 5436416071) (lf 16577650871) (lf 16644874360)) (node (lf 123708011454617) (lf 7852433491) (lf 3424567) (lf 123708011454617))) (node (node (lf 10403045515) (lf 12685058197) (lf 14832853205) (lf 10200834072)) (node (lf 47832447000599) (lf 106115557187765) (lf 136905372803241) (lf 12483117114)) (node (lf 990895282450497676) (lf 99740291179273090748661770) (lf 16980598971) (lf 990895282450497676)) (node (lf 1876137) (lf 1540279456911376406) (lf 3260741) (lf 1876137))) (node (node (lf 9961593089371192508422) (lf 1107986675685179542) (lf 14967070879) (lf 138548666662936)) (node (lf 118208171532435) (lf 1581121) (lf 876647) (lf 15033172046)) (node (lf 999887088878043278) (lf 5302214727) (lf 2056415) (lf 999887088878043278)) (node (lf 3288670247) (lf 66526963769369) (lf 3375457) (lf 3288670247)))) (node (node (node (lf 4764803079) (lf 15906349229) (lf 9150593986187843141784) (lf 3408249)) (node (lf 5570207763) (lf 136902151184537) (lf 106993846205060452603936802) (lf 14362632278)) (node (lf 1269787) (lf 1876181) (lf 139104933028021) (lf 136354072559706)) (node (lf 123705863954585) (lf 1008921229187940496) (lf 3359007) (lf 123705863954585))) (node (node (lf 110511187370119) (lf 819754100241744018) (lf 1810525) (lf 105562780467216)) (node (lf 99516071190675) (lf 138001394393259) (lf 1108013067185963174) (lf 15369420854)) (node (lf 102815008776331) (lf 14027399367) (lf 1693419988130267224) (lf 136354877866086)) (node (lf 417827) (lf 14832804051) (lf 3391803) (lf 417827))) (node (node (lf 13624369291) (lf 1499191) (lf 139103322218709) (lf 105563317338136)) (node (lf 47830836371463) (lf 12685107381) (lf 7315742763) (lf 12885540928)) (node (lf 1288047087694594062) (lf 14027432139) (lf 1711436585663037532) (lf 1288047087694594062)) (node (lf 1026919682631073954) (lf 9076798002144061571270) (lf 3342667) (lf 1026919682631073954))) (node (node (lf 10671497359) (lf 66524816023607) (lf 1585320401323098192) (lf 10603839518)) (node (lf 118209782210711) (lf 1441187618644951072) (lf 7584161873) (lf 868430)) (node (lf 18144022437905) (lf 1712209) (lf 3187075) (lf 18144022437905)) (node (lf 11342766217) (lf 123709622509769) (lf 3514795) (lf 11342766217)))) (node (node (node (lf 4764917767) (lf 1392806) (lf 51133398212635) (lf 3539321)) (node (lf 10403094675) (lf 9150449853405433594008) (lf 860261) (lf 15436374118)) (node (lf 50031738740763) (lf 56630687948871) (lf 1135043461982748852) (lf 15033253984)) (node (lf 10805780625) (lf 120410953392339) (lf 3490079) (lf 10805780625))) (node (node (lf 900812294652502150) (lf 7852171315) (lf 68725718605901) (lf 123154966773776)) (node (lf 14295441557) (lf 1126003273486450858) (lf 1908841) (lf 136351656640566)) (node (lf 14832378011) (lf 15638077641) (lf 136905775456441) (lf 16912449642)) (node (lf 1466531) (lf 16443449557) (lf 3350935) (lf 1466531))) (node (node (lf 13758472331) (lf 1396146124410372118) (lf 16980386013) (lf 119856968712216)) (node (lf 100615582834835) (lf 16980091067) (lf 139104396091597) (lf 126456722931776)) (node (lf 122606352326811) (lf 15906513101) (lf 139105067180253) (lf 122606352326811)) (node (lf 11342766215) (lf 9076798002144061472918) (lf 3490135) (lf 11342766215))) (node (node (lf 44533509398543) (lf 136901614297269) (lf 123710025212121) (lf 126454441230366)) (node (lf 1253401) (lf 12953551008) (lf 16175169768) (lf 119861129461846)) (node (lf 53328528793617) (lf 53331750412305) (lf 3449251) (lf 53328528793617)) (node (lf 15637749897) (lf 119311441666201) (lf 3211625) (lf 15637749897))))) (node (node (node (node (lf 1335431) (lf 837764100167843978) (lf 136904298930377) (lf 3391859)) (node (lf 720655664502898824) (lf 136901614297257) (lf 1013431976714764496) (lf 12215148598)) (node (lf 119309428072601) (lf 811075) (lf 203417436438578) (lf 136353804124246)) (node (lf 53330676293649) (lf 123709085556881) (lf 3244303) (lf 53330676293649))) (node (node (lf 11208351879) (lf 1466419) (lf 122610379350171) (lf 3416479)) (node (lf 12013756563) (lf 33539064487963) (lf 1941733) (lf 16912769148)) (node (lf 14698143899) (lf 127008023044231) (lf 16712130743) (lf 868453)) (node (lf 15101075617) (lf 119861130453138) (lf 3162407) (lf 15101075617))) (node (node (lf 9597722763) (lf 12685090997) (lf 139103322218715) (lf 136349106503696)) (node (lf 17044108140563) (lf 68723839311931) (lf 136904835915977) (lf 119859250413626)) (node (lf 990879889287708812) (lf 8560262142083443769480) (lf 1121531563521802424) (lf 990879889287708812)) (node (lf 1482915) (lf 1761367) (lf 3522881) (lf 1482915))) (node (node (lf 1171471) (lf 828762948696850582) (lf 15101321431) (lf 10201415704)) (node (lf 118207768879239) (lf 16980123837) (lf 925803) (lf 868419)) (node (lf 122606218043535) (lf 5436465227) (lf 1139548160517701820) (lf 122606218043535)) (node (lf 15503515783) (lf 66526426882121) (lf 3490139) (lf 15503515783)))) (node (node (node (lf 89070240874630) (lf 11611234445) (lf 9150593986187843240136) (lf 3342709)) (node (lf 936836693155217544) (lf 136901614280857) (lf 1013430876934635680) (lf 1335363)) (node (lf 7969822186296669536392) (lf 1745097) (lf 8121131093) (lf 15369715802)) (node (lf 15100813471) (lf 132505178546321) (lf 3490073) (lf 15100813471))) (node (node (lf 13356032135) (lf 100617462112403) (lf 9224371956933029609626) (lf 10939924496)) (node (lf 1220629) (lf 103916399648939) (lf 135805324288167) (lf 117659958689846)) (node (lf 14698373275) (lf 7047094345) (lf 1117028512710705334) (lf 16913309820)) (node (lf 1335331) (lf 6241820693) (lf 3506487) (lf 1335331))) (node (node (lf 11476787339) (lf 16443220149) (lf 139103053766861) (lf 10939990040)) (node (lf 30238650327059) (lf 106115557187757) (lf 8855486620552901755048) (lf 131953878499386)) (node (lf 990895282853150860) (lf 13691871370) (lf 16846119099) (lf 990895282853150860)) (node (lf 1482925) (lf 1540278906820018198) (lf 3293509) (lf 1482925))) (node (node (lf 87420906365067) (lf 1107986125593821334) (lf 14967038111) (lf 100066161770526)) (node (lf 118209782145171) (lf 1441187618913452080) (lf 876623) (lf 827470)) (node (lf 999887088878010510) (lf 5302214671) (lf 2023647) (lf 999887088878010510)) (node (lf 3288670217) (lf 123709622509781) (lf 3408225) (lf 3288670217)))) (node (node (node (lf 2617368583) (lf 15906218125) (lf 9150593986187708924056) (lf 3424633)) (node (lf 1812127763) (lf 136901614182553) (lf 126459139874978) (lf 14630469667)) (node (lf 32437673615379) (lf 125358554317000) (lf 136905641074869) (lf 138553095848026)) (node (lf 106113677910161) (lf 1080978823225868432) (lf 3408159) (lf 106113677910161))) (node (node (lf 92919001391241) (lf 837768498751226002) (lf 53332555817045) (lf 9664315408)) (node (lf 117108257235091) (lf 138001260109995) (lf 1044962122311188646) (lf 126456051843126)) (node (lf 120407194820747) (lf 14564270279) (lf 1693419988130267192) (lf 138553901154406)) (node (lf 811043) (lf 16443416787) (lf 3440955) (lf 811043))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 15101305045) (lf 10201096216)) (node (lf 47832447049751) (lf 139100906021045) (lf 7181459531) (lf 119859653066816)) (node (lf 1288047087694561294) (lf 14832738507) (lf 1711436585663037500) (lf 1288047087694561294)) (node (lf 1368103) (lf 8191327264458147414166) (lf 3457359) (lf 1368103))) (node (node (lf 10671480971) (lf 66524279136281) (lf 1585320401323098144) (lf 117658348077086)) (node (lf 118209782145159) (lf 106115557171361) (lf 7584161841) (lf 16107044942)) (node (lf 35736342749209) (lf 53331750412365) (lf 3227907) (lf 35736342749209)) (node (lf 15637749927) (lf 136904298930391) (lf 3539297) (lf 15637749927)))) (node (node (node (lf 9597689991) (lf 1392782) (lf 1558296054712647754) (lf 3187075)) (node (lf 12013707411) (lf 9150418326558640242840) (lf 893029) (lf 868387)) (node (lf 10404369013426299748362) (lf 98531217785703672605851654) (lf 1117027413064843444) (lf 131956428636256)) (node (lf 12953329817) (lf 120410953375891) (lf 3522847) (lf 12953329817))) (node (node (lf 1138699) (lf 4094074901) (lf 68725987057749) (lf 15369109520)) (node (lf 117110136316053) (lf 1126003273486450842) (lf 108807456308923179341512744) (lf 138550679928886)) (node (lf 14832328853) (lf 14027399305) (lf 136905641238745) (lf 138554572243056)) (node (lf 1859747) (lf 14564368533) (lf 3375425) (lf 1859747))) (node (node (lf 11611021453) (lf 101717107957927) (lf 16980353237) (lf 123155503644696)) (node (lf 118207768879251) (lf 12953559221) (lf 139104396091565) (lf 12885770304)) (node (lf 122606352326807) (lf 14027432077) (lf 139105067180221) (lf 122606352326807)) (node (lf 15503532199) (lf 9076798001593970114710) (lf 3539287) (lf 15503532199))) (node (node (lf 44533509398537) (lf 106115288719529) (lf 123710025212113) (lf 10604068894)) (node (lf 84628054252200188107210772) (lf 12953518240) (lf 16175169744) (lf 123159664394326)) (node (lf 53330676293663) (lf 62127843434513) (lf 3514795) (lf 53330676293663)) (node (lf 1400875) (lf 136903762043033) (lf 3309933) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16523a1c33b062d 0x1d162df85958c52 0x4740a9474782a6 0x171e2c085c68e93) (w 0x170c3a5c6190c2d 0x1d3e08e86c88e9b 0x17c23a8c3fd062d 0x185e30b87538c32)) (q (w 0x11ea3aac53908f6 0x16542f6475782fe 0x184a3adc1570eb3 0x18a42d9475d8c52) (w 0x1d763ae85a88b67 0x167a3afc27104d5 0x35c3a4459f8b02 0x1d8e07383dc8ec3))) (q (q (w 0x1cce27384ed0e65 0x5fc3b2c11d02a9 0x5fc0bd863c8ecf 0x6660cc816e8ed3) (w 0x95a3b5c0f502e1 0xd7427e476d84ea 0x3240ab476f8a02 0x16cc2df477182f2)) (q (w 0xb1c17882a90ee7 0x79425a477582fe 0x1de614581d48eef 0x5ba3bdc5290ae1) (w 0x1a54007477d81ca 0x188e2c186228d2b 0x17142f9c5f50be5 0x180c2eb477f88f2)))) (q (q (q (w 0x180e1c5848c8baf 0x11e22bec57d0b59 0x189c2e045ad8eb2 0x18a42f047818c4a) (w 0x16e23c1c5ed0bc3 0x189c2da47858afe 0x179e3c285e68b6b 0x3a34cc699001d)) (q (w 0x1a3400747858d4e 0x1a6e34d800e8d1b 0x48c345c68b001d 0x115418b47878242) (w 0xb9417e445588b2 0x1de6148877888b3 0x8723a8c3f30ea1 0x18a42d4478983ca))) (q (q (w 0x1e363ae825a8f17 0x16ba3c7c74d0a71 0x12a42b047918afe 0x18642ed4793894e) (w 0xf343cbc5990f2b 0x176631485d88f33 0x15f42cc479b8c26 0x1a1e343800e8f3b)) (q (w 0xc5a3cfc1e504dd 0x17642f647a1889e 0x189631386248f47 0x1c822bfc57f0b39) (w 0x167635986d904ea 0xb4c39786a70ef1 0x172c18547a5859e 0x6ec0de82bc8f4f))))) (q (q (q (q (w 0x129c25485628f53 0x15343d487790f57 0x1cbc35381d48ef3 0x1a9e14582910ef2) (w 0x1de634084eb0ce9 0x15ee0e0857b0b49 0x5b22d2c54d0ae1 0x36c0b547a980ee)) (q (w 0xbe23d7c1310f5b 0x6f413747b1859e 0x1dc0b847b38372 0x16aa3dbc1350f6b) (w 0x8a415547b98b6a 0x1ef62a585708f77 0x12e23dfc6270bc5 0x55a3e0c1df098a))) (q (q (w 0x79425c47c38f32 0x1f1e0f282228f8b 0x1f2633e84f10ce9 0x1f2e33a84ef0cfd) (w 0x1ece29687b3001d 0x1b7636a84f10db9 0x1c0637484f10e01 0x87a349c693001d)) (q (w 0xbac0a647cd840a 0xcf426847cf88c2 0x1ce23e8c4ff09fa 0x8823e9c4ed09d2) (w 0x12a42a247d583b6 0xd0428047d7894a 0x72c14e47d98676 0x73c14f429d8542)))) (q (q (q (w 0x186430442a18392 0x181230cc5b70c13 0xd7427246298c52 0x7340fd850109fa) (w 0x3940c4816a8fb7 0x7240e7829a8fbb 0x10cc1ab834e8fbf 0x14342ac4357885a)) (q (w 0x1e063c082f08fc3 0x189c2d547e38ab2 0x188c30247e58c0e 0xd1e0fd83468c47) (w 0xafa3f3c4a709c9 0x15ac3f4c241048e 0x1fb631286148fd7 0x1fbe17887730555))) (q (q (w 0x16843f8c61f0ae5 0x14da3f9c1c10002 0x143c29c47f5897a 0x1fde1f685388a1f) (w 0x962303c6270c0d 0x181428247e58fca 0xd0c01d46058b06 0x15d42b980008ff3)) (q (w 0x15d628685068ae7 0x1d7612d875d0a75 0x16a43fdc22904b1 0xbc42c1c5bf0b06) (w 0x9d433545a9858e 0x16042dd47fd84e6 0x16ee13b87f68b03 0x125e0df84a3092d)))))) (q (q (q (q (q (w 0x15923fbc27505e9 0x95a3ffc50b058a 0x9d433947b98f72 0x112e22587a09003) (w 0x10b23d0c3bd0a3d 0x83410f48038272 0x201e13f82f8900b 0x1bea404c3c10acd)) (q (w 0x12f429d480b8a1a 0xb4c2b2480d8a02 0x204613b86e2901f 0xf7c1ec83370655) (w 0x205622283169027 0xc5a3c6c78d0a6d 0xfd418b48178776 0x206e1ec881987de))) (q (q (w 0xa8a203c407062d 0x92c290481d8392 0x205240fc5430a92 0x153c2b848158886) (w 0x208e1f485389043 0x193c00748258a1a 0xbfc12382fc8c9f 0x43f885ca904f)) (q (w 0x70c00745cb8616 0x1fc61c583168387 0x20a62a184a9103d 0x1222415c06f02d9) (w 0x1222416c48d06b6 0xca2417c48b0676 0xe0c23d4831866e 0x1d8e3a887629067)))) (q (q (q (w 0x54a223c4470ac9 0x189c2cb48358196 0xd241a585ca8c4f 0xcf419a84b88693) (w 0x10a402a834e906f 0x1e740ab4055885a 0x1e3c178442984b2 0x12240d283968f1f)) (q (w 0x20e6189830f090e 0x1402272c36109c9 0x1e8c23d483b8982 0x189c2f1483d879a) (w 0x189e29185448bc7 0x10262048403062d 0x203241fc4bd0a01 0x1004203484184f2))) (q (q (w 0x1fc61c287f0880f 0x77c007820303a9 0x1d6423d484383ce 0xdf4423c155108b) (w 0x1e0c23b484980d2 0x16f42ea484b8842 0xd36000834d0af2 0x5a22eac19102dd)) (q (w 0x1e442ee484d8322 0x1e763ce82588f23 0x1d4c23b484f82a6 0x1e5c0ab45db8bb6) (w 0x21140a947538796 0x35c3cc815290a3 0x78426284b48f33 0xde61bc847a90a7))))) (q (q (q (q (w 0x17722e8c5d10615 0x17242d845dd8bea 0xf5401683d88b63 0x215e2d8825c90ab) (w 0x1d6623c875902a9 0xf2a42cc0d702a5 0x7cc2a4485b8f2a 0xca242ec4c9096a)) (q (w 0x217e25984b5005e 0x133a430c4c10a85 0x173c18544cf83ee 0x218e06b82588b9f) (w 0xbc2432c0bd0789 0xb1417c48678e9a 0x21ae16882be90d3 0x1e3a436c4c109f5))) (q (q (w 0x1a40aa486f84f2 0x8de0de823690e3 0x147a28dc4a90a35 0x12a4290451f8952) (w 0x12660df84988a43 0x81a11ac1bd0469 0x6e40f542078376 0x8e60de823883d7)) (q (w 0x138a28ec4a90a39 0x129426944e3894e 0x138625384e089a7 0x1f12268c4a509a1) (w 0x12a43d047c58a56 0x218629188608f43 0x144225fc49d097d 0x127c26d45118942)))) (q (q (q (w 0x7660d881d889b7 0x1252180c301063d 0x18c3e7431f836e 0x111e2a5844680c7) (w 0x217224ac7a50d4d 0x115c41c46a78a46 0x1f3e0dd88428f4b 0xd221a6c3030699)) (q (w 0x15e400043038606 0x62bb80008693 0x7022bbc5a10381 0x173418541c18b46) (w 0x15e62fa858e8617 0x17e22c7c5c90b21 0x187c2d345918c3e 0x70631081c08b43))) (q (q (w 0x1612000c6110001 0x180418545858c02 0x168e2f585ce8617 0x3a1a4c5bd0691) (w 0x71c00741b98372 0x6fe0df800e838f 0x3a0d7c1af001d 0x6f400741bb8376)) (q (w 0x7160e2800e837b 0x3a2d3c68f001d 0x1a8c00745bd8d3a 0x1736352800e8b93) (w 0x3a2e7c6a1001d 0x1c0ea400f8c5e 0x2e00581d4800f 0xc7a006c00d03a9))))))) (q (q (q (q (q (q (w 0x12620eac49b060e 0x5f442443078946 0x2c00381bc863f 0x14e43cd83ca8933) (w 0x17d609282be8bd7 0xbf22bdc2cb0af5 0x93406145f985c6 0x5ac0a3814b0136)) (q (w 0x18061a485fa8187 0xe1c308c1a50915 0x1d3429d461f88b6 0x89c3af462185ea) (w 0x16641f4885a8c5f 0x1a7613888688d1f 0x15c22f5c0cd0bd5 0x32c34746a18a46))) (q (q (w 0x1a8e06683ca8d1f 0x17aa352c0270371 0x1ffc29c45eb84ee 0x17642e3861305e2) (w 0x14ac2b8474d8bbe 0x136c2d185fe8ebf 0x7042fe84be89b7 0x12fe30081d48383)) (q (w 0x14e22d1c07102dd 0x21022fec2590a06 0x1df22ffc5990e96 0xb3c17e4195832a) (w 0x1df6260885e8c03 0xafa41cc24f0a3d 0x20e42b34843844e 0xda423a48398ac2)))) (q (q (q (w 0x1e542f783c91093 0xf2242dc5e50f7e 0xd9c1b684750f46 0x12d23d1c85b083e) (w 0x1e8a42dc4bd03ae 0x3941ec47a38736 0x118418b485d88de 0x614178446188be)) (q (w 0x2941d2486984f2 0x12ca439c3dd07aa 0xc8429488758986 0x21e612282be90ef) (w 0x13ea43dc2e705f9 0x13f243ec339066a 0xd3a43fc4ff067a 0x68c17f488186b2))) (q (q (w 0x12ec19c84b49107 0x22161ba84fa8673 0xb04443c2430469 0x1fc424548898586) (w 0x222c1f784889117 0xcd4439488d88ce 0xc84439488f861e 0x1402439c30f0a52)) (q (w 0xd3c21748918986 0xe8c00480a91127 0x113418b489580aa 0x142c313444d88a2) (w 0x1894178855904e2 0x11e42fb85ef0b8e 0x1146260883b06ea 0x8da2acc28305f1))))) (q (q (q (q (w 0x225e137826d0482 0xc5a44cc0f103d2 0x217a1f8c3fb07e2 0xc5a1fdc4b3066e) (w 0x207a202c40d080a 0x130429188610782 0xeec1ad8742881b 0xc3c265881e8e87)) (q (w 0x227616382f09137 0x1592179c2c705e5 0x8d244fc51505ae 0x228615e82c1014e) (w 0x228e0bc80cb1079 0xcf6187833d103d 0x9ba40fc5250ae1 0xdd427f48a58466))) (q (q (w 0x11461638450914f 0x158a454c05f010d 0xc2418048ab89be 0x25c1a4834d0ba6) (w 0x107c210801d008a 0x1a8a00ec3cb0792 0x28c15f404587ca 0x761cd801c812f)) (q (w 0xc0629d84f705e9 0x962184c61708ed 0x35c0ab434d8a06 0x13de0c682fc8843) (w 0x17b42ec85e10039 0x89c284401d88ee 0x185e1f1847a8ba7 0xe92351c51d0789)))) (q (q (q (w 0x137441c48ad8766 0xa5c2a448398626 0x138a457c5230992 0xe6c1e548b18626) (w 0xf261cd83c89167 0x1d4a3c7c50d0f1d 0x5aa45ac0cb0736 0x14542a348b781d6)) (q (w 0x22ee06484289173 0x22f618b836109f5 0x13ea45fc4c10965 0x13ee26e85610a7e) (w 0x151429fc3bd0a41 0x230e29385489183 0x231601580a50371 0x231e35c84ef0d59))) (q (q (w 0x1ab2464c1210d0d 0x9e435e48cb89d6 0x233e02981ba919b 0xd22464c1231191) (w 0xc5a468c1170232 0xb0a469c45b08ae 0x1a1a46ac2c10486 0x235e35a800d0016)) (q (w 0x11ec06580690eb5 0x235e00388d68eb7 0x1aea46cc4af0439 0x1cc11048cb9196) (w 0xc7e08e831e91b7 0x8823d1c43b0f45 0xf2246ec1e700f2 0x10ec23a85ed0bb2)))))) (q (q (q (q (q (w 0x237e2ee83c888eb 0x14e2470c2430ac9 0x13542ab48e384f2 0x200e2a7880289ab) (w 0x1f0a472c2070439 0x5cc17e47c38196 0x23a60ef84b491cf 0x5b2475c2c70f1d)) (q (w 0x23b62348125031e 0x1e0e23b8783083d 0x104e209830f0829 0xbfa20ac6b511ad) (w 0xa2c17d42918522 0xb7c17d46b585be 0xb8c16f841491af 0x52c04e814e91df))) (q (q (w 0x23c60fb81ea813b 0xaf2479c1df0439 0x19247ac2c1014e 0x84e0a381490426) (w 0x23de2f685d91165 0x23161ea88c507b9 0x12ec25e81d70eb9 0x7243e848f98966)) (q (w 0xd561aa839491f7 0x6f247ec8ad07b9 0xe7c40948ff8146 0x240e10288889203) (w 0x88a482c1e504d9 0x95a483c1bb0372 0x3b40b549098452 0x196c076864e9217)))) (q (q (q (w 0x23f647e83de921b 0x1cb2487c2290a0d 0xa425d49118fae 0x143429b4913804e) (w 0x3c40758694922b 0x10bc1da83a281e3 0xc00480fa8d2b 0x238e1f488e2922f)) (q (w 0x155a219c6950865 0x130425a46958fda 0x20fe1ba883e8fdb 0x8da10cc2190015) (w 0x48c0b649198486 0x247606b83ca9237 0x1b64339817d0c69 0x247e06b842882fb))) (q (q (w 0x248610e820d040d 0x1b2c00580070d15 0x249603c816e9247 0x6e410e492781c2) (w 0x2c00389298376 0x87402686a49257 0x3449146a5843e 0x24b611a82be9247)) (q (w 0x6ea497c2350575 0x23d43524931840a 0x24ae006892a9267 0x804499c9330581) (w 0x158c1e0851e926b 0x1a5429b43c18ace 0x2c006868c8d2b 0x1a3249bc6db000e))))) (q (q (q (q (w 0xd743f3493980f2 0x5c249dc4fd0a02 0x71a49ec0db0262 0x24e249fc07700f2) (w 0x1e40dd493980ee 0x250610e82210406 0xafa4a1c3090a71 0xca24a2c2c3041a)) (q (w 0x91c15e49478672 0x252e0f9821c9293 0x22824a6c3190975 0x202428f494f85b6) (w 0xd601a810a9013 0x23ea4a8c0a704dd 0x201416048fb89be 0x9044a448058402))) (q (q (w 0x2026404851c9293 0xe0e1be83830ded 0xf74195830f0749 0xfb432e48ad915a) (w 0x1fc428049538e2a 0xd3c215855092ab 0x255e0f18896869f 0x16ea4acc3070969)) (q (w 0x484485495b8a1a 0x11bc098890a92bb 0x1d403b800e9217 0xb64006495f80f2) (w 0x3cc03c817092c3 0x259607a87b292c7 0x259e29681e304dd 0x23f2496c7e91259)))) (q (q (q (w 0x28c49748fd8ad6 0x176c45949698576 0x15c415c82228bb7 0x25b61b084e292d7) (w 0x25be09880db02d1 0x5140a4836300c9 0xc44252885e86c7 0x15924b9c4a312e3)) (q (w 0x215407c496d92da 0x79c110485587b2 0x77446d49759226 0x25662b5895883bb) (w 0xe1e1c3838d062d 0xe36012802b0441 0x9b413488ff91fe 0x79433e49778ade))) (q (q (w 0xd04267467d89da 0x15224bcc5450a8e 0x14841de830f099e 0xc4c1ca44cf92f2) (w 0x25f6108821c92f7 0x252c110804f040d 0xbe24a5c1f30392 0x1fc4448497f85a6)) (q (w 0x130427e4891861e 0x260e26f887e9303 0x15124c2c29312fd 0x15842b4856b048e) (w 0xe3c18b45618a2a 0x19e621d8678871f 0x17aa4c3c4c90969 0xbac2b445eb87d2)))))))) (q (q (q (q (q (q (q (w 0xa0c134498988c2 0xf8c1f4865e9317 0x19ac1f28720931b 0xfb432d498f931a) (w 0x9fc17f49918dfe 0x3ac4a888b69327 0xc3c189839681d7 0x4cc09b81b8872f)) (q (w 0x263c4c88706916f 0x19641f286e892a3 0x265e1228268932b 0x266638e83e50ccd) (w 0x8724cdc2e505f1 0x28c11b499d809e 0x1f42051c26d04d2 0x83410a821d03ca))) (q (q (w 0x1dc0dc499f8392 0x26764ce82209343 0x159c024836500c9 0x180a4d1c149029e) (w 0x9a24d2c30d0812 0x269e2b580a30562 0x241a4d4c1f70441 0x133449d49ab81da)) (q (w 0x26be2788730935b 0x24aa3e6c0770f99 0x125e251849703be 0x1da431681870cf5) (w 0x26c640c848c8ed3 0xc5a089c0bb0225 0x129c27249b38a32 0x227e2a6889e89cb)))) (q (q (q (w 0x1daa078c0f501e1 0x1da40be476b88de 0x1ad60cf86b482fb 0x26423b4c1a90521) (w 0x11bc0ca498d931a 0x12660068498832b 0x259a47dc1d111f5 0xcec447496781ee)) (q (w 0x226e188889a911f 0x226247ec56d11f9 0xf944514899800a 0x25e63eb89789147) (w 0x26b24c4c1d11311 0x153c47e49918392 0x2266295889891fb 0x1b2481c0091205))) (q (q (w 0x248a036c0010b0e 0xa8417c45878d96 0xbc25888f08d97 0x9ec17082f89247) (w 0x1bec1be8648935b 0x26741088206936b 0x9ec17c49b7843a 0x24aa4ddc92b1373)) (q (w 0x1f9a4dec27f04f6 0x129c27e49bf861a 0x76c3e849c1894a 0x246413349c383ca) (w 0x1342133c005004a 0x14c35244d1937e 0x12d419c84d29233 0x246e03b891a937f))))) (q (q (q (q (w 0x1dc10f805302d1 0x271e0c688d6938b 0x1bb24e4c24f0a89 0x6621bfc63d06fe) (w 0x14ac482419980ea 0x272e0068906920b 0x1c005800d0b99 0x251c25d49cd8e5a)) (q (w 0x1bfa4e7c307128f 0x43a37fc70b1166 0x2de05b80ad0766 0xf62087c3090a75) (w 0xb344954309876e 0x15341e043b3859e 0x274626f85668783 0x22ae26f88091155))) (q (q (w 0x1cba4e9c45b1031 0x1e12396c72d0a1a 0x2c00685cd0a1a 0x6fa396c72d000e) (w 0x128c003800b001a 0x27560f289be8e5f 0x6e24ebc22d0931 0xedc29049d9801a)) (q (w 0xee41db82528a43 0x276e0b982fe8773 0x277616881290575 0x20244efc54d0ac5) (w 0x278e1f488b293c3 0x22824b6c96d13bd 0x15344b649e59292 0x2784458851e92db)))) (q (q (q (w 0x92c458c96d0a9a 0x94136496d92da 0x78c11149e1804e 0x27a6050826a93cf) (w 0x9a2268c4d11275 0x27b629589eb83ca 0x9ac13681e113ad 0x188c3f049ef8a56)) (q (w 0x14fe29f85488c47 0xa4c29184c90c4e 0xfa4066875c8993 0x3d4482475d84ee) (w 0x27ce0f2894693e3 0xafa45fc56b117d 0x24324fac54d05ae 0x1962486c3c701e6))) (q (q (w 0x3432749f789d6 0x198c00386630016 0x27ee2a5856493f3 0x173a4fec56f12e9) (w 0x1ca4006800b000e 0xa140ed826c93ff 0x1c0dd4a018ade 0x11ac3754a03801a)) (q (w 0x2c0038692940b 0x9a2503c6f1001a 0xb9c17c422f845e 0x13b427786f29413) (w 0x129c26f892a8de7 0x282e5048293051a 0x28362a1851312a9 0x24aa507c2d313bd)))))) (q (q (q (q (q (w 0xa4c1468a119382 0x7ac4ce4a139412 0x7fc10e4a15838a 0x21fc4c44a1783ae) (w 0x284c50484fd0a82 0x32432d45419416 0x1c34d465b81ae 0x192504c00b001a)) (q (w 0x282e0a781490092 0x17dc2d88909118d 0x13bc3614a1388f6 0x9c45098a198d9a) (w 0x13bc32c4a1382e6 0x28761f68a1b8cce 0x287e39d84ef0df1 0x75c5098a1d943a))) (q (q (w 0x288627786ec9427 0x1c72511c207043d 0xa2c5098a219442 0x26f44a589b71256) (w 0x13bc37549bd894e 0x19c406586c49427 0x32c3574a258ca6 0x26f232dc65b0ca2)) (q (w 0x140417e8375034e 0x15342a084fd09be 0x26f62af84fc8d5f 0x2822513c00b001d) (w 0x1c2de47198e32 0x16f6392800b001a 0xbe2357c9bd0d5d 0x22d2357c6af137a)))) (q (q (q (w 0x5dc17848b587d2 0x15bc4f549bd84e6 0x514030846293d7 0xe6c4874a098292) (w 0xcfc041803a921f 0x12a425285428107 0x13c02382189453 0xaf412f821c808f)) (q (w 0xa3c14b8a068433 0x28b603a821e9457 0x25f240ec1cf1039 0xb242bd497d83ca) (w 0x110421f85d08af7 0xde61f58378945f 0x2422518c231057d 0x6c0ec4a3383ae))) (q (q (w 0x76609087ac8037 0x251a3d6c07502d9 0x48c4154a359226 0x189e26086269057) (w 0x24ea4c3c1df130d 0xe1a51bc9810422 0x1024246848908ae 0x13bc37444578c3e)) (q (w 0x4840b44a398e06 0x67c17e4a3b81b6 0x28fe0338220947b 0xb14520c1a705f9) (w 0x291627787029487 0x15ca4e3c28d138d 0x90417c4a4781a6 0x1182525c2431493))))) (q (q (q (q (w 0x293626f856710fe 0x293e1a2833f0a01 0x43408480210ff1 0x112a010c247049a) (w 0x9c478424d90fe 0xeb61d6851094a3 0x100644584010911 0xc5a288c5b50f75)) (q (w 0xd8627f87d906c2 0x1422523c0cf148d 0x183c0ea8505075a 0xe4430843ad8bf6) (w 0x183e32d86768bf7 0x12221b0c3bb06c1 0xe241c7461188aa 0x9a44ce88fe8713))) (q (q (w 0x133a1c7c1e5120a 0x158a267c979048a 0x25da33bc24b048e 0x267447248ff933a) (w 0x214e295885291cb 0x8824bbc1db0145 0x28d4110497983ca 0x294e183852b03ca)) (q (w 0x1cce39987d30e61 0x1b7a3e9c27505e1 0x141a52ac6d509de 0x78c47f45078736) (w 0x42c9811e94af 0x47e276873a8003 0xe0623d8381145d 0x164e06b879d10b1)))) (q (q (q (w 0x26023cec04b0299 0xf8c23b4a59842a 0x13bc27386f694b7 0xd161a2803a94bb) (w 0xe0c31b837b0c89 0x217c278872486f7 0x128c18884a50de2 0x10ec1be86ea94bf)) (q (w 0x1042530c47708f6 0x151c2a283bb0682 0x1ff446686508683 0x1ff440886548a8b) (w 0x233627786669023 0x192a087c43b021d 0x298e1e3865b019a 0x29961e5839b0e29))) (q (q (w 0x277a501c00b1405 0x28a24efc4a9094e 0x137c27f4a298ade 0x29a63cb842094cf) (w 0x29ae2b682db13a1 0x9a2440c0571101 0x29b6003800b0372 0x228208fc11f0e69)) (q (w 0x10ec31d47358ada 0xd6c1ca4a6f8c92 0x19e633c868486b7 0x21e62b682d510f1) (w 0x18663dd8619121d 0x15224e8c2eb13a1 0x215c2ef4a718982 0x29ce02f814a90af))))))) (q (q (q (q (q (q (w 0x289a53ac0b30389 0x1262513c007001a 0x1409d4a77848a 0xbac5394a798006) (w 0x29ee266854894e7 0x29b62b7849914d9 0x22120fac1f504d9 0x7cc25a4885897a)) (q (w 0x1a4a53ec56f03f6 0x15bc51a4a7f81c2 0x2a0e07081c69503 0xa5e2b7829714f5) (w 0x281a53dc743028d 0x9d437c4a8585aa 0xba42c34a878d5a 0x342e44a8985d6))) (q (q (w 0x14222e4c00b000e 0x2032545c2290736 0x85449d4a8d86ea 0x10ec3894a8f89fa) (w 0x7d40884a918e7a 0x75c4a641f5850a 0x18342cf8158929b 0x21b626e886c9527)) (q (w 0x1cea54ac21509f9 0x2a5e39e87390a82 0x1a120d4c1a905f9 0x29b2342c6d30eca) (w 0xb4451e4a6d801a 0x5fc0bc8654947b 0x5fc0c2864a9533 0x2c00386989537)))) (q (q (q (w 0x1cac2e44a9d801a 0x19641f686f88b93 0x1c5408e86d0953f 0x1c3e3878a9c9543) (w 0xdf432383ed0c55 0x2a7623b8479153e 0x1bea513c63f144d 0xfb43a04aa38876)) (q (w 0x28143744aa58cda 0x25442358952940b 0x10ec4da4aa788e6 0x2a924dac47b08ee) (w 0x1c22554ca9d0876 0x26d2555c66d07ca 0x27bc26749b59552 0x281c27585c8899f))) (q (q (w 0x2aa60d182fc93df 0x2ab645987970e91 0x29bc38b895314c1 0x1c5a4a9ca9d136a) (w 0x47438b46858d0a 0x68c2fc46d38da6 0x26e616f89b894c3 0xc4c409834f0ebd)) (q (w 0xf6419b84170776 0x2405380ab07be 0x29e44b826f000a 0x72c0f089a70ebd) (w 0x27620f0c27f05f2 0x105a1a7c00b000e 0xf7e1ec83df066e 0xc263d083090a3d))))) (q (q (q (q (w 0x105e0e484c51275 0x1c124ecc50b0ad1 0x1c0a557c66907ca 0x2a5417e49999332) (w 0x22c19f803c952b 0x48c0b5403d810e 0x7e00f80828117 0x2432041c5271315)) (q (w 0x954531490d81ca 0x298e16e8a889317 0x28ea448c3111121 0x62c4154a3b8312) (w 0x99e01382669057 0x82264c1cb0991 0x27043e840218396 0xcf6188833c8fa3))) (q (q (w 0x136a455c1cf1155 0x67422b449f893e 0x136e0e48a1488af 0x66250ac1d11499) (w 0x14ac3bb419988d2 0x269618889a48eef 0xcf21c7c52b071d 0x27041b0433b8676)) (q (w 0xd861758a14867b 0x224a4bdc30f12f5 0xd5c1d183b50626 0x28561088a029127) (w 0x112c2b288391365 0x1bb2526c1d30a96 0x8cc4ee4a8989e2 0x100e201888a93bb)))) (q (q (q (w 0xfa4333488b8912 0x269c2b84ab18e06 0x9fc17c81cb03b6 0x2a26544871a934f) (w 0x269e4d3852b0e65 0x27520dec2330379 0xc1c39982338a56 0x1b224d3c9a713ab)) (q (w 0xbe2362c6c507c6 0x1a9415d4ab38502 0x84410e825f13ba 0x9ec3e889c11256) (w 0x27764d3880705f2 0x13b639e84ed0e6d 0xe0233ec67d0cfd 0x1984326865711a2))) (q (q (w 0x32c06a865f0c56 0x55c0aa8555144a 0x186c2cf86250be6 0x143429c861d0c2a) (w 0x47c33e84ed0e02 0x87c033818d0346 0x24ac26c8211043a 0x9c413d87d11382)) (q (w 0x201c0b989dd05f2 0x3564d38ab312a2 0x35208fc3071469 0xe0616880d594a6) (w 0x1ea268c4d10fa1 0x76c3ea899d04ce 0x63416f82e31256 0xbdc1c089c10346)))))) (q (q (q (q (q (w 0xea06ac9a701aa 0x69c06a4267949e 0xbfc13f89d481ab 0x209c50842f781aa) (w 0x267c17e43819326 0xbdc326c38103a2 0xf8c38440d581aa 0x267449042f78e46)) (q (w 0x7dc472465785fa 0x19f60e589768cc3 0x16f2380c2e305f1 0xe3a2dec4e90bf2) (w 0xc1c119870984fe 0x9ec46b47238e66 0x234644883168e6f 0x1bd2221c443088a))) (q (q (w 0x19f2222c6f3135e 0x66c053467d84fe 0xc1c489807b01ea 0x13fc17e80850a5a) (w 0x24ac50a8201041a 0x1c241c7827b0502 0x79410e8221133a 0x35439189c1088a)) (q (w 0x201c47d89ba814f 0x29c16989df0e66 0x1bce0ed88e481ab 0x24aa362c6c50da1) (w 0x23ec4e089ad0de6 0x35605380d50e66 0x66c055897b07bd 0xca4077807b04de)))) (q (q (q (w 0xa40e28281010a 0x884051845914ce 0x26b449584bb133a 0xc1c25284c303ca) (w 0x1d7c2d286af03c2 0x29c06a852b134e 0x3561008a02814f 0xf202bc057043d)) (q (w 0x19ca0f0c21f041e 0x18d2107ca991536 0x61c4af43df8306 0x61432946f39272) (w 0x1d42ea47098d82 0x9bc05588968bab 0xf7e1ef865491af 0xf8c51c852d07b1))) (q (q (w 0x3c43d9491387c2 0x6740a240f18266 0x171c3a583008f67 0x1882180c5f70be2) (w 0xc0423d84f909ea 0x1b540bf86748603 0x4343fc810889eb 0x188603b876a89f3)) (q (w 0x6d60da81b70a11 0x15a20dbc8ad1025 0x8de11b82450486 0x2382121c1db0439) (w 0x2448c4245848a 0x1fe6029821e8ed7 0x3c61e3813701e1 0x204e0c381850c55))))) (q (q (q (q (w 0x16e4178862f0555 0x94110462f8b8a 0x15c4002854f112e 0x23860bb8658915b) (w 0x240248cc54b1071 0x155a480c52d01de 0x262c30747818f02 0x168e07985a28c1f)) (q (w 0x248632281810cd1 0x3a49cc32307ad 0xa642a4495f8302 0x218435384c10a2e) (w 0x267e40886aa92ef 0x29744d3c4eb0e71 0x27764db84fe93ab 0x2846014802507b9))) (q (q (w 0x1b7a27ac4f50dd9 0x18da512c71d02fe 0x28d637686d5030e 0x19fa527c1870c85) (w 0x6143334a9b944a 0x9dc47c4ab38dbe 0xc34187846291f3 0x293e527871c88c7)) (q (w 0x204c32f81810c79 0x204e50987128c7b 0x16b61be85ad10e1 0x2974438c9d50de9) (w 0x19d40bd863693ab 0xc8c3b14a138daa 0x2976559871c8ec7 0xf7e31e83df0db1)))) (q (q (q (w 0x236a1fac3f508a9 0x6ec35248db83ce 0x1f72559c12d0252 0x2ad609287dd88de) (w 0x2ade19381e70975 0x4b609681290d25 0x24ca55cc19f053d 0x1a0a55dc2f1058a)) (q (w 0x1be255ec72102fe 0x13bc39e480b9016 0xd9c3ac4abf8df6 0xdac23c475986de) (w 0x17842cf85ed02aa 0x108e3ac84230bd2 0x9bc4b380ef0375 0x89c3f740ef8a5a))) (q (q (w 0x794482826f04e2 0x130426f853e8eb3 0x279a29fc9810c4e 0x13ec2034025804a) (w 0x196c307866e89f7 0x196e3cb83ce8c1f 0x1ba4356891f0ce9 0x1fbe0d385f88f2f)) (q (w 0x24aa0f5c02703d5 0x87a149c293051a 0x22824b3c21d14a2 0x25fc2a682d3051a) (w 0xa343d580d49143 0x25fc16989851142 0xa36034815681ab 0x14823d5c54d129d))))))))) (q (q (q (q (q (q (q (q (w 0x22864308a710496 0xa624a7c54d0ef5 0xe14436497f8496 0x26163a2889c90db) (w 0x12324f3c8db139d 0x11ac4804a51867a 0x9f44cb86269203 0xeac04c85ca932f)) (q (w 0xebc04885ca8133 0x3fc04881528757 0x5040444091818e 0x50603b821e818f) (w 0x4fe244813f0215 0x21741eb85290655 0x6ac204848e8657 0xbc40f6857a8357))) (q (q (w 0x5d432a43af85ea 0x102629584ba87af 0x153c09c80a506ad 0x14343cd88228af7) (w 0xc4c1d145cb93c6 0x21760f284089047 0x1a324b5c96b02e1 0x11c2560c0f301da)) (q (w 0x56209cc1310272 0x25341e74ac38cb6 0x15bc2be879504ba 0xc7425c871a929b) (w 0x283238dc56f0632 0x120427d4a0d899a 0x15bc2b68a0d08fa 0x13ee123856488fb)))) (q (q (q (w 0xfea2f1c5e30849 0x272a1fdc4c10a46 0x84a4e5c00b000e 0x15144cf4a0d8012) (w 0x11740c784888a8b 0x18463018610933f 0x1a9a3bec5230ef9 0x178c3b24ac5860e)) (q (w 0x137c4c04ac7823a 0x218428a8ac5140e 0x112e22589fa9593 0x23fa4fdcac90889) (w 0xcd42594ac983b6 0x2a1c36a4acb90be 0x2a044d484b4959b 0x882567c56f137e))) (q (q (w 0x5dc41a4ad19502 0x25162b6894495a7 0x2aa2166c2cd05f1 0xc1c5654ad585a2) (w 0x2694469888a95af 0x29ee0408a7a9117 0x272256cc4c50a01 0xb3c49949c9848e)) (q (w 0xa41944adb8402 0x150c4bf85488653 0x25fe52c89348a87 0x7ae10f81eb0439) (w 0xf0256ec0ab0469 0x27962a689e50422 0xca20e0c1f10381 0x2b6411084b7066a))))) (q (q (q (q (w 0x222a0f8c4c503be 0x20dc194488b8342 0x24ac24b87c10442 0xa2e14582f88653) (w 0x125e16c82d51255 0x24743fd8533121d 0x1e542f485b101ae 0x17a61cd85e50c12)) (q (w 0x11123e0c6131081 0x23dc23d48378a52 0xd7c0a3484187ca 0x23de2b782130916) (w 0x44104823f0fe5 0xbd404880ff03de 0x1e7a11fc1570202 0x794399479f8a56))) (q (q (w 0x8fe11f82f08fe7 0x230a3a3c74705e1 0xe6c34748c19182 0x1b4413a86c08d1f) (w 0x2a6654c86d89187 0xaa2538c52314e1 0x13562da862509aa 0xc2192c325096d)) (q (w 0xecc4dd403183de 0xb3613d82cc83df 0x1ec410082cf0431 0x1e443fd42198ada) (w 0x3344ddc3cd096f 0xf32570c3e915bf 0x28404b4ae386e2 0xe4e3d28392812f)))) (q (q (q (w 0x13da3d2c18f105d 0x5dc45d44f785ba 0xd0c40b482f84e6 0x17d21a1c109021a) (w 0x4f406342dd85ba 0x35c32d8420818f 0xcf63a1833c8beb 0x88a40bc5271181)) (q (w 0x6f2460c571056e 0x275252bc26114ae 0x5dc54c4a6b94d6 0x83e107865f0cf6) (w 0x9844f082651181 0x6f652b81bd0a4e 0x9940de82050439 0x986557871e837b))) (q (q (w 0x1c7a132c6790cf5 0xf21bfc37b06fe 0x205a01ec00300b6 0x9b202dc287099a) (w 0x1264143805b099e 0x16e0de822d0a4e 0xb4c4ef88070931 0xeca267c219045a)) (q (w 0x275415782431382 0x124c394424385f2 0x14e430986290a0a 0x129425a83ed0e4a) (w 0x1c644e6872d13f2 0xa0413f84990e5e 0x15bc121827104be 0x133c10c822d044e)))))) (q (q (q (q (q (w 0xa0c488805a845b 0x864267822d0a62 0x76c536405b8ade 0x2444116c7b1059a) (w 0x15bc29882830106 0x8b4134408380b6 0x1cca116c05b0ade 0x283c3d881cd09a2)) (q (w 0x8b44f584a9094e 0x1caa02dc08300b6 0x1ddc39289c109d2 0x7ba041c4a3094a) (w 0x16c041827f0432 0x158c4d6880880b7 0x9fc47f40838ada 0x13ac39541ef83b6))) (q (q (w 0x8b649582199382 0x24ac37882e505c2 0x20c17282e103de 0xb8433e892a8107) (w 0x90e253856f05ca 0x129c40389ad1255 0x90e041805b0486 0x1b0a12fc4df0e65)) (q (w 0x97a13fc6cf09d6 0x20e041824312fa 0x1cdc4c985f91399 0x2a9c1be875a8487) (w 0x68c0cf86470cd6 0x1be4383824302e6 0x1c54236846b0d06 0x4742d686f884bf)))) (q (q (q (w 0x68c0c686470d06 0x97c21d824302e6 0x20c3a0805b0da2 0x264c39b85bc8487) (w 0x1cbc2e4823302e6 0x264c39b85f90702 0x15bc33e423382e6 0x24ac10c8a0684bf)) (q (w 0x16c4dc825f0433 0xb3627786cc855f 0x1fca172c05b1431 0x83410a821d1386) (w 0x1cca10ac1d105fa 0x87c0f282111386 0x8540b083818442 0x7441c0421583a2))) (q (q (w 0x13fc4be84448703 0x16542f6847906ea 0x275403387cb0eca 0x1cfa249c381042a) (w 0x17b4419847b151a 0x9c45378aa50e96 0x29840cf85990b2a 0x124c21d86850e02)) (q (w 0x854121808300b6 0x17e41c080670832 0x20e11982af05ca 0xdea10ac1730bf1) (w 0x17c423d837509fe 0x1f1425e853b0e96 0x23fc13880730052 0x298403d423383ca))))) (q (q (q (q (w 0x5844ce897d0466 0x88410e820d05fa 0xa04553821503ca 0x20c22281e511fe) (w 0x79422242158486 0x1564106821d0467 0x2a2210aca21042a 0x7bc38c827b071e)) (q (w 0x7bc5364243842a 0x15bc29882831222 0x20c12f870e83df 0x85402d846b03de) (w 0x24aa041c9b90486 0x16c2b7825f14be 0x16e04189b9042a 0xef43ec87f10821))) (q (q (w 0x27043138a711076 0xf9406683cc8107 0x80414982f883df 0x3562a680d4842b) (w 0x9b2121c4070a91 0x238433a41bd837a 0x9ee1db889484bf 0xce2140c1cf0f55)) (q (w 0x6f413442af83ce 0x148c4c341bd8a4e 0xb9604b817084d3 0x28521bdc3e30e75) (w 0x14a455b4381894e 0x10462a6880e877b 0x246216ec54d05b9 0x14480444f889e)))) (q (q (q (w 0x128e237877a8927 0x7620a0c2030281 0x11a43d241d98312 0x13461868762899f) (w 0x26422acc5231141 0x242bd45638a9a 0x149e29389968af7 0xf219ec9c10679)) (q (w 0x78c456403d8392 0x14fe291853e83c7 0x7022d6c4671361 0x9dc57041c1893a) (w 0xcae072832a8b7b 0xe4a04cc3050131 0x7240f04305861e 0xe4e291897683c3))) (q (q (w 0x27921d7c1b1075d 0x11a44cf45c985b6 0xc4618884d08cd7 0x14fa0e6c1cd08f9) (w 0x11bc195447d839e 0xc1618983048657 0x1d62268c1cf0b91 0x104210453f8a56)) (q (w 0x130449d45c98002 0x19f63a683ca8cf3 0x19ba342c3e31285 0x16c053466f9002) (w 0x7944ee405b834e 0x1c8c02d864c814f 0x193652c867880b7 0x16c141838f0889))))))) (q (q (q (q (q (q (w 0x2aac21d865c80b7 0xf1c23d847907ca 0x19e638486c88507 0x2892122c2450931) (w 0x24d2367c1730bf2 0x108c08e86cd05b2 0x2a42383c4ef1026 0x2754367870706c2)) (q (w 0x532367ca2109de 0x1240a7470780be 0x67c2fc40498276 0x12ec01583da8e13) (w 0x4743614327864e 0x1ea1edc6750dd6 0x280238cc0050012 0x2af4371472381d2))) (q (q (w 0x19be33786828e4b 0xe5239bc8c30d51 0x140426e8389066a 0x9d444e473f89fa) (w 0x37e06f80ac8e9b 0x1baa024c0490291 0x179c15647599546 0x179e1cd8229084a)) (q (w 0xab23adc2270f3d 0x1d0c45e47638f72 0xcc45443bb8776 0xe44182476580e6) (w 0x187c2d68819070e 0x13041dd840c860b 0x187e1cd85ea881b 0x1b7c35c87f70e75)))) (q (q (q (w 0x8a43f2890e8f4b 0x444124810a8f57 0x119c2b78a5e8f73 0x27544fd86f88f8b) (w 0x10941e783e106da 0x1f961cd88b313c6 0x1e542cb87bf0196 0x119c51c88350b32)) (q (w 0x8a44a685b68fe7 0x87a3fbc0d70f76 0xe1c0d5480180ce 0x23a419485008357) (w 0x7240e58445098a 0xe1e1f487c08653 0x1eea3e0c1df159d 0x165c2da87fb0d3a))) (q (q (w 0x19a2403c5990afa 0x1ffc487480989d6 0x1ffe30385b50f76 0x28e423287e51025) (w 0x1e542cb87bf08ce 0x47440947e58b32 0x1f9623287e5101f 0xba42b282510291)) (q (w 0x6943ea8a730e1e 0xa340ab863b00ce 0x1ac402d86d702ee 0x15b408a83db023a) (w 0x1c3e234845d08ca 0x1240a489e90d55 0x1594125825105f6 0x16c20a42fb85d2))))) (q (q (q (q (w 0x1e4c12282fb126e 0x105622c8a5485f7 0x21ec03387d50d55 0x5640b9841505f6) (w 0x1f943878ad302a6 0x1174232856f0ada 0xbee23484671472 0x9ac02480a10291)) (q (w 0xba42b2824b04a2 0x9ae3c989f9048a 0x9ac5398a7903c1 0x5ec033862b0faa) (w 0x4743a4815902e6 0x9ae02d86550cba 0x1e54212836d079d 0x9ac2cb85990f7e))) (q (q (w 0x1974328811d0736 0x15bc2b682fb0cb2 0x28e4232846908ba 0x32c50d426b88ce) (w 0x1f2c2338a3904d6 0xca44ea426b88d2 0x10560bb8a5485f7 0x4743fd87ff0b55)) (q (w 0x16f438a46518cba 0x164c45d811d06e2 0x105623284150452 0x1b541ed81770fe5) (w 0x15b432884150dd6 0x28e44c5881108ba 0x11a4232826b08ce 0x290220ac4690f96)))) (q (q (q (w 0x105620a82e785ce 0x16f612a894b0531 0x2754328c77d0889 0x1aae20a8467060e) (w 0x90c26584c70e65 0x15bc2de86ab061a 0x9ac2b6845d0f26 0x90e20a851505ce)) (q (w 0x16f44ea86270889 0x15b4121856505d2 0x9ac20a82e708ba 0xdc00642439432) (w 0x28410b80650216 0x1240a4814f0012 0x147c3d08313017a 0x268c03081aa806f))) (q (q (w 0x15b422e8793029e 0x15920d5c2430342 0x1e4c2328567006e 0x684234856d08ba) (w 0xca410c40378486 0x11743c984670ade 0x275401b82eb0ada 0xf1405283a6806f)) (q (w 0x6aa052c0bd0216 0xba405d85650a32 0x90c22e856d039e 0x1e4c3f884e28357) (w 0x102c247856706ba 0x159428982430342 0x6ac01b856d08ba 0x85c4e889d4842f)))))) (q (q (q (q (q (w 0x29210bc45d0ada 0xe2c00385130076 0x275414b87f10722 0x15b43c9846508ce) (w 0x6ac01b840b091e 0xbac12181a108ba 0x298c15e4037842e 0x15b43c982451406)) (q (w 0x7344ea40a5854a 0xdc22e889f014a 0x159428c88d0814b 0x1114194821905ae) (w 0x1e4c233856f1072 0x29401b856d08ba 0x238c32e40a593aa 0x68637e86d70e2a))) (q (q (w 0x117401b8a6b0149 0x2961838408806f 0x13ea0d5c25f0da9 0x1d5a0e6c56d0496) (w 0x16643ca83cd06d2 0x191a10bc5950bda 0xf2a121c721030e 0x9162ec878b069a)) (q (w 0x20ea12fc3af04b5 0xeaa135c98106ba 0x36c46742978662 0x17543d68a2d124e) (w 0x5ac090868c857b 0x7f60fe834485cf 0x1b84322817b0d01 0x18d444583d6861b)))) (q (q (q (w 0x18fc44543298db6 0xca40bb817b0c56 0xd16059810a8653 0x275a1a6c50d121d) (w 0x1294136826f03f6 0x16c136881d0717 0x22743a2874884db 0xf5e0028956875f)) (q (w 0x26fa205c98d10dd 0x174220ac4b503f6 0xc1c3bb443d887a 0x190c11286de88bb) (w 0xd3c39787ec844b 0x20ac4d5816e894b 0x9ba263c0750316 0x140168897056e))) (q (q (w 0x15ac18380a5128e 0xb44b58898814b 0x79442e89470052 0x9e42e540298a56) (w 0x63c234816c84df 0x138e2fc85868997 0x5ba27dc46f12b9 0x144e23780f3031a)) (q (w 0x28e228cc52303d5 0x314066817108de 0x16f619d83948b0f 0x14660e482010a32) (w 0x21428c819f0541 0x80430087b1043e 0x13f4280893b06ba 0x13449742a180b6))))) (q (q (q (q (w 0x64c013807b0e32 0x1804167821d043e 0x9e02d81cf0402 0x27041d9828b1255) (w 0xb3e20b8444809b 0x9e2a98027009a 0x287a087c3ed021d 0x26d42f8874b122a)) (q (w 0xecc17c82710aa6 0x11140b98553082e 0xa8425e89c11442 0x7aa013c0270aa6) (w 0x264426083b3042a 0xa844e0805b004e 0x7ec49540278aa6 0x270417f88270c02))) (q (q (w 0x85456a8026842b 0xeca013c5530542 0x69418242a1859e 0x153c097886a834b) (w 0xc16528848a859f 0x198228cc27704b5 0x130456545d18392 0x9043cf46019076)) (q (w 0x38e07189048c7f 0xa42322c4c1146d 0x14ac4524661833e 0x180c46946ab83ca) (w 0x148c3004603867a 0x1b6e02d8a548daf 0x19622e4c5c902a5 0xb144ec470f9012)))) (q (q (q (w 0x2a3c365893a8e8b 0x89c4f646cb80b6 0x12940a088548eaf 0x1fb4353824b04c6) (w 0x14a41ec8a7110c2 0x118e174846284c7 0x25e2b682d5012d 0x1a9e1f08543131d)) (q (w 0x1e4e09181210375 0x1e9a3cfc1210c9d 0x7c23d8c4370872 0xa7c4588a7d129e) (w 0x1bb2268c30709a2 0x10423eac675108e 0x13443f4824b027a 0x15342a9849505fa))) (q (q (w 0xb4c17c805b01aa 0x5742138470827b 0xdc2a687e9039a 0x1c64097892c82bb) (w 0x8840b0808508e2 0x24ac0fd81f30a02 0x14bc2b8803702ba 0xbf406a896d027a)) (q (w 0x277c2a6805b05f2 0x80414040d585a6 0x12d206ac05b01aa 0x9142f6413d8a46) (w 0x197c06686fe82bb 0x18441fa888c892b 0x115420143f5806e 0x29da201c9a50c22)))))))) (q (q (q (q (q (q (q (w 0x13742b444a98952 0x1bfe0648a1a89a3 0x7244cd8ab908b1 0x1f962a0805b039e) (w 0xc123f9c80702a5 0x2a4c54547ff8722 0x2a3a403c0d7023a 0xeb210ac2fd042a)) (q (w 0x8921d6c0cf0692 0x2b8c210422589ce 0x17dc2f6859f0bb2 0x33450d44e781ae) (w 0x205e1c889d49013 0xc3c23383070ca1 0x28a43f84397872e 0x205c1cb89d50902))) (q (q (w 0x1946183877c872f 0x52240ec3071501 0x18aa419c3a70152 0x192a316c62d02ee) (w 0x18b6316818102f6 0x20e64ea87c50fe1 0x1f2a435c36d1585 0x2a4506486f88d2)) (q (w 0x282c12783c5074e 0x2a618981cf0182 0x2256233856f05f5 0xc1c35c82c70fed) (w 0x8b4380844514aa 0x1f7a380c4ef112a 0x252c10c47df8fde 0x2a438087df0fef)))) (q (q (q (w 0x120c240847f08ca 0x47441c8315072e 0x119c51c839b10de 0x1b544c281528e03) (w 0x282a3efca13159a 0x196416287ef017a 0x1f7c405861f0c32 0x1c0437c86ad01ae)) (q (w 0x11fc2348037023a 0x119c51c83970906 0x204c43788390626 0x12444a6461988ca) (w 0x16641cd8229100e 0x1b4c06b806902b2 0x1afc37d86490e2e 0xdc232861909da))) (q (q (w 0x56643784671472 0x5642338a530889 0x13bc32141599432 0x10f2276c6370923) (w 0x15f42df841f04be 0x16541b6831b0f7e 0x10842fa85970b32 0xea436f817b04ea)) (q (w 0x1b9c3f8821501ae 0x275455f86b90e4e 0x1a451c81590906 0x119c2b78a5f09da) (w 0x28e41cd803709de 0xe5c277873b08ce 0x5ec232881282f7 0x2b420bdc4690f96))))) (q (q (q (q (w 0x1be4566878d03ae 0x119c51c86ad01ae 0x196451e84690cea 0x2b2c25e880b0c3e) (w 0x56401b856f060e 0x119437584671472 0x5ec35683970df2 0xa14564417b888a)) (q (w 0x11fc05e8a0b150a 0xe140bd81590906 0x97e37889d50fe2 0x1a8a137c0cb04dd) (w 0xb640a48129074e 0x196412f80bd039e 0x1be436a87f104de 0x1bec37589d50dd2))) (q (q (w 0x119423486f10cea 0x120423f8467006e 0x16c0ac83970906 0x20cc432425f82f6) (w 0x1fc44ea4285817a 0x120423f82d9050a 0x119c23281590906 0xdc1cb81cf0a3a)) (q (w 0x3741d342858f8a 0x8b428e83c503ea 0x11942b780a9017a 0x120423f8467006e) (w 0x97c0bd83970906 0x275414287c50fe2 0x37612f88cd0153 0xe5c2b7826d08b9)))) (q (q (q (w 0x5660bd81e502b2 0x13bc06e826f0e75 0x97c1cb817b0db6 0x1d0445a866c81bb) (w 0x5ec36d862d01ba 0x2a42348037072e 0x97c522825f00d2 0x9bc31540dd88ce)) (q (w 0xdc31c86470c92 0x5ec36d80dd08ce 0x1a6206ec0a9072e 0x2674110838d0e32) (w 0xc7438881e502b2 0x19741f480690f86 0x37437e87150c76 0x119405486db0c5a))) (q (q (w 0x5ec1cb846908ce 0x2a640b886f04be 0x37608e82c70555 0x55c1b8836b1079) (w 0x56606583e5042e 0x5ee40587591285 0x7d62a0864d05f1 0x246a12fc0790a25)) (q (w 0xbc47e426d831a 0x14237857112d6 0xd3a017c07901e6 0x9be1d283150772) (w 0xa82017c837005d 0x7243ed42859382 0xd7429285bc8543 0x66c28084fd0d96)))))) (q (q (q (q (q (w 0xc5610a8193032e 0x1304149820112cd 0x2afa18dc9c100b6 0x153c18ec813004e) (w 0xc5418d829f0fd2 0x64c14282f90542 0x13dc02d82150336 0x4d4494428593aa)) (q (w 0xa14150c131005e 0xc562778692850b 0xc5218dc1311251 0xc5601785cf005e) (w 0xd76237877b0889 0x23cc16a82d913fd 0xdc61ae8445056a 0xaec1ca80ab1035))) (q (q (w 0x256410d876f0a02 0x11bc076817100ea 0xc1c43b856b0542 0x63c4a9871c8157) (w 0x14dc30d85f3156a 0x5cc50f82750a1a 0x1cf414286df00ea 0x275405584bd0982)) (q (w 0x15343948371088a 0x5c4485835d0a9e 0xa8418a80ed08de 0x2754260844486bb) (w 0x2a1c405853686e3 0x254c510438d8daa 0x186c2f98ab5031e 0xdc450f84ef071a)))) (q (q (q (w 0x1d44858173097a 0x15342a7846f02e2 0xa14150825501da 0x111454780aa850b) (w 0xa14378854d13aa 0x11bc1ae857109de 0x1a1a055c837062a 0x1aac222428592ca)) (q (w 0x2ac14280ed118e 0x1ed2017c7cd005e 0x131c00740ab8246 0x3cc48d890d0302) (w 0xa160b9846f01da 0x5cc27d87930d49 0xa140b5816f00f2 0x532142c46f02e6))) (q (q (w 0x241c02589d5067a 0x258c1f080ff015e 0x9ba057c21f08de 0x14a41ea88bf053a) (w 0xc5c060825284df 0x13f43b7829d0ab6 0x9bc1e9892304c6 0xc1c25189c10f9e)) (q (w 0x275455f823910e6 0xb1405789070406 0x16fc10f82f1113a 0x96c2d7878b0af2) (w 0x3f401781710b0e 0x75c237896304e6 0x11bc4b189a103be 0x258c3da81b8815f))))) (q (q (q (q (w 0x256c329426388de 0x2afc322889d0da2 0x87c2658a2113aa 0x96c3c585bf0c26) (w 0x39403b899d03ae 0xbc23787b5018a 0x286a137c76b050a 0x3943de8a19015e)) (q (w 0xbc237876b0f6a 0x9bc12a80090a52 0x2bc0b9891a815f 0x160c50c40af88de) (w 0x2be057899c84df 0xf442a28a710e1d 0xa16138825501ca 0x9cc142876b02e1))) (q (q (w 0x1dc23780af0966 0x87a142c2ed0a52 0x3944fb42a18f9e 0x193c14284c10cd2) (w 0x3b41de82730a8a 0xa1607a82ed01ca 0xef414280af1251 0xc5a057c2ed01da)) (q (w 0x1184060825109a2 0xa16029879c84a3 0x159c2b284dd1365 0x79405241d383a6) (w 0x2674478893a814b 0x10aa18ac00300b6 0x152c27287e71046 0x14c00482110ada)))) (q (q (q (w 0x188405786b886bb 0xeb21c6c3070f6a 0x9743b6823b01a6 0x182411081d70f9e) (w 0x8a415685b70afa 0x111425581ff094e 0xfc004869f0dce 0x15343668553009e)) (q (w 0x13e0278978807f 0x474027803f0d71 0x11142b6838d0cfe 0xe5e2a686cd00a6) (w 0x1ae4366811d007d 0x15342228397014a 0x40c0828252807f 0x19fc3d487b5122e))) (q (q (w 0x251c11c87cf007e 0x15ac2b68397014a 0xc2228307094e 0x156c2af80530012) (w 0x15b4136403f8a9a 0x26741388a328207 0xab42db82f90afa 0x8a4081867f023a)) (q (w 0xfc36d86df0d72 0x7fc2a6855f0d9a 0x8142a8403f8e26 0x2e40a6403f807e) (w 0xe5e4ba81bb0207 0x15ac25a84c50702 0x139415a82b9060e 0x15343f3836509c2))))))) (q (q (q (q (q (q (w 0x111401f8211040e 0x6e40818380874f 0xd941d381df03ce 0xae415a84e50fce) (w 0x84401f82070a9a 0x1a74154403f888a 0x18342d885811212 0x75c39d83a78aea)) (q (w 0x1cf40ff899d0c8a 0xffc2ac43a98452 0x15d44de8a1f0cce 0x16dc2d986090b7e) (w 0xb1c1c682a90cfe 0x1ae411483a90dbe 0xd74215804f0732 0x1394270873d00a6))) (q (q (w 0x153c2a582070d9a 0x8440ff856d007e 0x286201fc4451102 0x2b321aec695058e) (w 0x14341ae82ed09de 0xe9a176cabf143e 0x287c52a86ad0452 0xbb455f8a1909de)) (q (w 0x24ec25e899d03ae 0x10ac02783990c8a 0x15b42a884e509c2 0x111444081ff09b2) (w 0x13e1088053007e 0x532142c2490509 0x1d7451c42ed8182 0x2ec128865910ee)))) (q (q (q (w 0x13bc35686f9029a 0x157c0258053007e 0x7940eb804f0aba 0x129c18389b70f9e) (w 0x2b2a01fc009088a 0x130441d886107e2 0x129c2b584dd007e 0x13c2ad8445060e)) (q (w 0x1574142403f93aa 0x12d400484a70f9e 0x157c18384450ad6 0x946027803f097a) (w 0x3044ea89550e7d 0x8e43e7825104a6 0x12f43bb84b3096a 0x13c2af855b007e))) (q (q (w 0x111418384a70ad6 0x251a01fc2050012 0x15ac1cb404f8436 0xc1c49d84c50702) (w 0x1f9c1b284e1088a 0xae415a854d09ca 0xfe108803f040e 0x30604e813b0295)) (q (w 0x239209dc1ad0dfd 0x61450d414b8a9a 0x8e62d1869a835b 0x30a128c68f1069) (w 0x84a142c31706be 0xfbc1df891714f6 0x132c0b582850626 0x49c22484cf0916))))) (q (q (q (q (w 0x882093c18f08d2 0xa160ef821380ea 0x88410f87cf09b5 0x3e21aec9cb0eca) (w 0x74412643818e32 0x2964222424d89be 0x152c26f824d0ace 0xe3617588aa849b)) (q (w 0x2862126c54b049a 0x43406288130f56 0x9540e7829b1472 0x22cc0d043978392) (w 0x16bc3c585dd0c26 0x19e44a888090ff6 0x93451c8173072e 0x5cc0e8861108b2))) (q (q (w 0x73c28f8988874f 0xf0c4c443a989be 0x137c1d389830752 0x142c26f8988874f) (w 0x26221d3c983074e 0x73c3d084df0fb2 0xf021d3c3a7075b 0xe9c16dc1cf05b6)) (q (w 0x15b41c643a789be 0x90c371438d874e 0x5cc0e883f48487 0x11c01e43a7871a) (w 0x73c19580ed038a 0x12201ec1d10392 0x25ec01e805f013a 0xf0c1db8309064e)))) (q (q (q (w 0x5cc0e785690f42 0x23ec18383a908be 0xb6c533856d10fe 0x22aa01ec4df1156) (w 0xbac1d3803d0ad6 0x71201ec24d071a 0x522023c1730116 0x2cc09080630686)) (q (w 0xf4408827103a2 0x2042024c17308b2 0xf40b98459124e 0x712023c049008e) (w 0x11c07080db0282 0x5cc22c803d1022 0x19bc0bf8a54808f 0x5cc22c803d0b3a))) (q (q (w 0x15b4455404984aa 0x100c023804880c7 0x74422c881100c6 0xf6175803d02e6) (w 0x11e26f89810889 0x11c1d6403d807a 0x18e43e88748093 0xc1c03181d108c1)) (q (w 0x11c17588ab0ad6 0x2bc3e5409d89be 0x1fec2d7857f0e92 0x3141838a5504ea) (w 0x5261ec88131432 0xdd436486c50ea9 0x1cdc32984ff1116 0x11ec4428534864f)))))) (q (q (q (q (q (w 0x184c30585f307c6 0x6241cb432b8c52 0x95433d859d0cbe 0xd0c33587ca8687) (w 0x18342cf87610656 0x95430f8327121e 0xb6c126803d03a2 0x22ac02487e50ada)) (q (w 0x73c28f83c30a16 0xbac04e8569008e 0x93440983c709be 0x7440a48a3883a3) (w 0x15b416d803d049a 0x12445587e50ad6 0x11c0e7851f076e 0x137c175809d0ad2))) (q (q (w 0x11c47d8047143e 0x187429d8a1e807b 0x1264338536808f 0x6c12b409d84ea) (w 0x13bc512401b84b2 0x74627a81498f96 0x13ec41585a30d19 0x11bc11c42db88de)) (q (w 0x11bc0b9891b09f6 0xbae09a89028473 0x1a6a193c46f0b45 0xcae03b80790de6) (w 0x93c08681631411 0x11b405d88b90a2e 0xd742b7854708d2 0x152403a89a91476)))) (q (q (q (w 0x25bc0dc424f8ade 0xd7628685ea8687 0x1ad438482910431 0xd744e3873a871b) (w 0x13bc35c866713fe 0x11b4409805b0736 0x287a1cbc46f1472 0x281c1cd89c706ba)) (q (w 0xe5c37586590d5a 0x11bc02d8a3908da 0x105c3e04397957e 0xe3418383970992) (w 0x21ec0c685f908de 0x21241e44397831a 0x17942f087950bda 0xd9c1b68474874f))) (q (q (w 0xdec1cd83a7083e 0x7944e7436789de 0xe9e237856f1132 0x13bc23483670e39) (w 0xc1c30089d486cf 0xd9c1d4c46f0ade 0x28821b3c46f1472 0x2afc23483670876)) (q (w 0xd321b3c46d1026 0xa844f3434d8c46 0x11bc2b780751476 0x11441c1877e8543) (w 0xa8451a8637113a 0xb1c1a686f9051e 0x1b5435686fb0eb2 0xd9c37886eb0dda))))) (q (q (q (q (w 0xe5c234846d074e 0x286c2378a3904e2 0x2b5c41d434d9432 0x207411043678982) (w 0xd121d6c1e5074f 0x1e40b381bb1062 0x624110899d0972 0x7cc0fd81f911e6)) (q (w 0xeb4237856f0536 0xe820fcc39708de 0x59410f41fb876a 0x2406d80ad040e) (w 0x5943b58a22868b 0x86c0c48168876b 0xedc49f821e876f 0x5121dbc1cf076a))) (q (q (w 0x57c10f82070096 0xd141da83b702ce 0x19dc12481fb136e 0x73c12381cd0482) (w 0x11bc236856d03f2 0x7ee1a683a9119a 0x18a417882a70a11 0x17dc2f684d70b8e)) (q (w 0x296c425801d0f06 0x29fa00ec3e30736 0x28ec3d9884d00b2 0x1d0c3dc405980ea) (w 0x92402c8163018e 0xa8403a86f1048e 0x5cc51a84610072 0x9c42558435003a)))) (q (q (q (w 0x1a4423686eb0de2 0xe5c36a86ed0dca 0x7340fc403988d2 0x11bc51c86f90072) (w 0x1ab401e89d48073 0x196401c8a2b0512 0xe650c834d03f6 0x29f202cc83b13a9)) (q (w 0x5943e340c7860e 0x80416c87350582 0x1fa20e6c56d140e 0x15b406381cd024a) (w 0x25d449841f98072 0xc1c3f481390ade 0x11a4237856d1292 0x87c100822c83f7))) (q (q (w 0x9060fd80c702ca 0xb6439789710019 0x31c237856f046a 0x90416082c303f6) (w 0x280a006c7890ada 0x34100872f12e2 0x11bc2b780c703f6 0xfea006c03903f2)) (q (w 0x11bc5388039860e 0x1f5c0c8824e818f 0x31c4ea41f98ade 0x27d431485d2818f) (w 0x1e0c08a85ed09ae 0x10d437a884b08ee 0x7c20fdc2d70aca 0x12a416e4241860e)))))))))) (q (q (q (q (q (w 0xf412081cd03f6 0xf8c0bd83010dee 0x2b3435686f90736 0x15b437586ed0daa) (w 0x28e41cb846d08d2 0xf8c3d141cd88de 0x1a642e6869b0f0a 0x44405f840e83f7)) (q (w 0x12ec01181890212 0x15bc07081e7055e 0x8e234830708de 0xe844268267016d) (w 0x8c446a80ad0436 0x7ec09c80db016a 0x11b42b78023128e 0x7342b682eb1472))) (q (q (w 0x11a412080e3018e 0x71a011c30708de 0x8c16e823113fa 0xc1c2b680e305d6) (w 0x1c0f389408047 0x27c08440ad800a 0x5840b389451112 0x28b410f826702ca)) (q (w 0x2b44a3834f0402 0x15b418389710046 0x11bc12080e30ade 0xbac1a1402393aa) (w 0x23d205ac1730ada 0x2d410d832b092e 0xe5c2b681df03ce 0x11bc183897108d2)))) (q (q (q (w 0xdc425a40b58ade 0x15bc18380b5159e 0x2d6011846f01c6 0x222446a89610581) (w 0x2a0c0b440b7824a 0xb5412982310656 0x11a409288790176 0x2dc1008a0302e6)) (q (w 0x2d4120830712e2 0x286c07182eb0046 0xe5c237856f0ada 0xaa450c4023801a) (w 0x2d612e85ab0b6a 0x3c34d81870d19 0x36406884be816f 0x177430483cf1516))) (q (q (w 0x16e42db834b06da 0x8a41cd82ad0bce 0x31e2368812817f 0xea05fc4ef017d) (w 0x44c0a2814708c6 0x12c101800b0176 0x3f4006846d0372 0x3840b180db0312)) (q (w 0x11a40b3822103be 0x22cc11488568017 0x287a01dc3e1118e 0x22cc025ca2107c6) (w 0x8a412e85af0bba 0xec00581f9118e 0x3140638a3912e6 0x75c07e800d01c6))))) (q (q (q (w 0x15bc23780e1139e 0x3f40118a1908d2 0x271405981ba8017 0x3f40068189021a) (w 0x2fa01dc00b11ba 0x1a2c34981af0b4e 0x4540298121017f 0x7f425c405383fe)) (q (w 0x2cc03a821b0212 0x2ce2b781891476 0x6fa068c0751099 0x86c54089c50166) (w 0x20c4029818902d2 0x11bc0118a390956 0xec463800b018e 0x237407e800d01c6))) (q (q (w 0x1e40f382228017 0xee005821e8047 0x73c01080bb06c5 0x8453a892a8043) (w 0x13e410e816500ee 0x23cc03a816102ce 0x3400580230076 0x15bc237897301fa)) (w 0x130456286a68017 0x1bb2006ca3912a2 0x11bc1d64021932a 0x77)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222849156487367540645478612998),(3,1026919682631073927),(5,127008559587481),(6,40878649503096649110065660356474372185),(7,657604719695413264),(13,93702598165047054264844328),(14,11053743602364924713885934301002947083750097567776),(15,114910240563337),(16,1008923974476439630),(17,127005002817671),(18,100616723685511),(19,8892339555959957332059),(20,8523413697629752058015),(23,14429937823),(24,9740205157030922625030),(26,65289410570967669760229511),(27,16980386015),(28,1121528813870325974),(29,127008559784095),(30,139104395567159),(31,16846266539),(34,12618009843415447429145),(35,1945691385445941304),(36,36574286156377732552261664),(37,136354474958935),(38,8892199941071967682713),(39,74357461319992923063967878),(42,9224371956933029675212),(43,13624262795),(44,16711999696),(45,1581239),(49,9076883581533171761353),(54,193138594659002634868287946758),(65,9187564043225508806808),(69,999887088878010507),(72,708186330525489717430808944659),(75,1004405533388759187),(76,2028471242300489109506482273075206),(78,36574286156377732552253472),(81,9076635854963142459558),(82,1130530514425798827),(83,1085494517749465271),(84,15101321425),(85,122056462221451),(86,8523422681736175411335),(87,69823804979427492749647927),(90,56217264469094571884986390),(91,67706930105748257946779681),(95,30907512475513380810163122835003097114),(96,544759510679549847462653034634),(97,549711876184927797274559578252),(104,716157013416132753),(106,139102583791803),(110,94905288935630121780789279),(111,64987511238522682488291475),(117,74357129084918423297974419),(119,7932924208294927843466),(120,8080642278820653785222),(129,8117414168678286647436),(135,309521583664748077784295014425),(143,1108012516288807055),(147,68917073739274659877347480),(150,102814740168782),(157,8301904116411758010391),(158,1121523866068074662),(159,557140121031123836629127708808),(160,11611136139),(164,1008911880251105313),(165,139105066647718),(172,29319661214943689786515481),(174,106692020515468872425857046),(189,5111781304270628213411732624179232),(190,1008911880251637793),(202,1013428124329910414),(204,123705729663121),(208,931005870987166365753912754266),(210,1026944424998527121),(212,106115489800337),(213,864778000074915873),(214,83569393803297),(218,24830951459),(219,609136020754371208081289920646),(220,91819019944070),(221,94018043199622),(222,1121499123901980838),(224,277330306866150144393750085666),(225,92918531571846),(226,95117554827398),(227,99515601338502),(230,614088083179721491255812276256),(232,123158188507169),(233,76473782548150619974631605),(234,194620672491619),(236,122056462246035),(238,11342585991),(240,6383294109016499798150),(241,1108007568822165639),(245,126456052400296),(247,12618009843414642122777),(248,1085494518957654185),(250,1121528813870129336),(259,102266125508746),(263,1008911880251703329),(265,11141374097),(266,1135039610202054816),(267,710606902247952746125117874198),(268,12081004712),(274,105562780868657),(278,98967590600783),(279,9076626847213997572243),(281,1499303),(282,100067639189650),(283,9335115471767855325330),(284,8265109706362669760545),(287,239478555724302879372056982676053456799775627191435274),(288,132506655047849),(289,9150593972439249518625),(290,124825907809688310046449686),(294,139104395944109),(296,36573363742594709521121305),(303,118210453299335),(304,8855446079355061403737),(305,7932852140254388469906),(306,9298167939323516395550),(308,136904701657257),(309,136905372786893),(310,122058743996555),(311,1445757738725859350),(317,619044074540486814542461558988),(319,16107651130),(320,1139513522277163178),(321,871585958027008451779867836448),(322,127004935708817),(325,106115490029721),(326,10551893412126692392977),(328,106114214789273),(329,1121521664494346412),(331,136128400686889749762659555718424179056646),(334,1116998273120780440),(350,999887088878035089),(358,12482895930),(359,120409476784306),(365,7932964730795164049472),(370,619037121962496781635378372750),(371,549703411785724602656039682112),(373,1126002723394936971),(374,8117526762519073603724),(377,11806479192865622065184),(379,9298167937122211668057),(381,135255232790697),(384,36574175444400737622622240),(385,2028466290842674116885172300431366),(386,1085491220154286240),(387,227),(388,74962477717695242857513110),(389,14794739153262386675778),(390,8855301933380123099169),(392,9076798001593365766279),(394,9298244507116600918155),(397,842260551895695494),(398,9298244503819743928507),(399,29319808829436374502596625),(402,8560329705973458714759),(403,968361891486376071),(404,72846082666519257130737695),(405,8265006123571307733025),(412,1108012517094400166),(413,1135044011805515977),(414,16175046873),(416,616568497505045712391198146712),(419,65289669010057027776749704),(420,15089733908562725388294),(423,1026919682631073959),(426,1008921229120831632),(427,9224371956382669422730),(429,1008927826593251472),(430,4612231001816558919705),(432,139105000104109),(435,1121531563320598742),(440,2040041),(444,12987052816778052313120),(445,1116950988214444119),(447,131956428898385),(448,55011954648223085820502150),(449,131947905556497),(451,124528251687765581784162329),(452,1085492868750647441),(453,74357534931311790071791766),(454,12953321625),(455,15503655095),(457,5050916748232006472816148891484312),(459,127008559866015),(467,127008560038054),(469,16617236399593237087901235419493253126),(470,127008560038071),(471,309512515282083774287235506198),(473,1026926830597660840),(477,8892375604000712237256),(478,127008761372807),(491,1107987775196676231),(493,981886983951990811),(495,1008911879848984609),(504,1121521666105204940),(506,9335137994166656229536),(509,9187564043226314383574),(512,75264524628598619127906464),(514,1121521666105114777),(515,1121521666642092236),(516,1040455772025577638),(517,4543789635498434097596882393235481),(518,76171514199764864455123144),(520,1139544860908855483),(521,1117015867454570648),(522,74962477695182193261224102),(523,138554640228521),(528,10551929453568162258958),(529,29319845736435318991872026),(532,16926990841650492131688462),(537,75566055066689030155616402),(545,8892371100401353335003),(546,230),(547,1139544861244612796),(549,9335151504965135564988),(550,125359158419656),(551,1139547061341610189),(552,5050916748228279694518374927654944),(554,1139536065151606984),(555,1026944424998019217),(558,15571148983),(560,139103523545288),(574,1121528813870055597),(584,9664323600),(585,1035948325248360595),(586,6937138747480824195413878281789495),(587,125357010673832),(588,1026919683100868776),(591,277331515939597768003812868140),(594,616568497394396776992341328040),(603,1544767111539646486),(617,1117024664621220008),(618,126035128903319903525101618),(621,1035927981464371334),(625,7121280980949899935802),(627,106690950599804599530684447),(634,1008911880251097121),(637,118208238706835),(643,1666395639909113906),(647,1693419986251063352),(648,1878034033922203674),(652,11437526291493953937430),(653,138555110105300),(656,138554908500148),(659,9187564043223428407462),(671,571983612040409045366091284506),(672,139104932995265),(673,616568497062287809880083726488),(674,1116998272919207993),(684,9298280541963484332243),(688,9335174027362191507637),(689,1130540411842420905),(697,14351864145614343323654),(698,1666400589724663858),(699,14315123789751604543522),(700,3514649),(701,999919526350086291),(702,3449143),(703,3514655),(706,3285257),(711,3547417),(712,3187043),(713,26296202859679909463449626),(714,3383583),(719,3547423),(720,3186983),(722,139104731513019),(724,37781330205429911982964758),(726,8412728725739174199456),(728,3547447),(729,3383611),(730,3416379),(733,13872496542762679066649),(739,3547457),(740,3189129079498663883898924197570815714727706630),(741,37783396384898398025883670),(743,80273610948714),(744,15637889193),(746,999886538719543441),(747,3481935),(748,3383639),(749,29319845736440270485192726),(750,3514711),(753,1292583126337929242),(756,104878779373510317423648799),(757,4464634531228745654297),(761,3514721),(764,12953428128),(765,1085491220154384529),(766,931024605758134528723592339478),(767,86749319824808420141703193),(768,9187586566722344992982),(769,8892357587953002455200),(770,227056936566834),(771,3416435),(775,963870386419859479),(779,12987052816778589241376),(783,4464634533428104454169),(786,3416445),(787,1121530463808970936),(788,3383667),(790,711652313672458273),(791,8681480432176133911903036615426074),(798,1008889889078911009),(799,1040433231030558870),(802,1135044011470151851),(808,1121528813870301384),(811,106115355689120),(813,1292580927314640918),(816,12953395353),(821,139103322177695),(823,9150449851754554531870),(828,8265006138415116664865),(830,344407298161287724538416036308078697906198),(834,36574286124867380379582496),(838,864771402066083904),(841,80273610948686),(844,981864992377716826),(848,137455665471710),(850,11409776786),(855,1139548710609158337),(858,12953493657),(866,9150593984536695742522),(869,9298276038363923882136),(871,9224380963029684707359),(875,1121528813870399702),(877,1499200),(878,15436611648),(895,83566574952471),(899,8117414164280240144529),(900,12953428121),(908,86871284777103),(909,574471886302310373981977960519),(913,1004420926685913241),(914,9150593972440189042721),(918,9298276004824792498293),(921,1966310),(930,1139540462861721661),(931,19647258430245742634549270),(932,10551947470165694996502),(933,3449209),(934,96718677800160054364004384),(935,8264979067335235330075),(936,1026940026482163865),(937,26599578134303431016497166),(938,36574286124865180886564896),(939,127005942538291),(940,1135026959375114318),(941,127005875159091),(942,4464580488031405129753),(943,137454457438391),(944,86441553801713007995387935),(945,17833722122377505911652378),(947,86441775180659589822799886),(948,106114214731921),(949,1269899),(950,11437526296992653131814),(952,10551974489564368805902),(953,2629947),(954,309514328670813196232205615135),(955,127558852821175),(956,16107421726),(957,137454457438423),(958,9187564043226314358984),(960,37783211994006760236449824),(963,837756952268292154),(964,15503646890),(965,3383607),(966,36574286156372784414244886),(967,37783396371375504784556064),(968,2810167),(970,3449175),(971,529893348768457662137108791310),(972,26599578080272879938953242),(973,3088727),(975,5866762756954025672728),(977,4612122917624928198735),(978,96723216019022085041291296),(979,14315123807345938333762),(980,999887088878043275),(982,999887088878043281),(983,8191196629828960985235),(984,117269494288334069109948482),(987,999901932284985483),(988,7969808679346279465096),(989,1414163272303042586),(990,139104731513051),(993,26599578080260235488075790),(995,127005875323022),(996,15436333086),(997,1294366),(1000,1117025214578606248),(1001,11806461178467179749408),(1002,554644893416712428833380450318),(1006,118208171557017),(1008,1711436585998450748),(1009,37783211921949166198521888),(1011,138554371571884),(1012,1126002723596443802),(1013,1112491924714332314),(1014,9187586566722344992934),(1016,1085492869623087313),(1017,58332847759922129178673174),(1018,1693481561117065272),(1019,102266997997740),(1020,10403037323),(1021,1396148323836420118),(1022,1116976274834137143),(1023,1085491220153893009),(1024,1392655),(1025,8191345281055680061587),(1026,1126002722790916238),(1030,13873037025297109286968),(1031,119850727104539),(1033,1785946),(1034,1026944424931451080),(1036,1026944424662982860),(1039,137455665397975),(1040,135254830178491),(1042,13872514559909296537625),(1043,12953493664),(1044,9298280544712330510548),(1045,122056462180491),(1046,1013431976446238880),(1047,2398324455051618361358),(1051,2023639),(1053,136905372786896),(1055,16174096465),(1056,29319808824933322819051542),(1057,1126003273486254131),(1058,1292586425275514912),(1059,29319698112917294823981070),(1061,29319845736440270149648410),(1063,16926990841650492131721238),(1064,29319698112917294823981078),(1065,1085494518957400233),(1066,4990022473165680938130737479221394),(1068,10551929453568162258970),(1069,1108012517093613607),(1070,127008761233591),(1071,9076843046387410714824),(1072,1121530463808970968),(1073,11437373169657520209951),(1076,11806461196059701379097),(1077,215426352729881618392866275342),(1078,9335174030110903509197),(1080,1966186),(1083,1085494518957662409),(1089,12953518225),(1091,103916064104594),(1093,1085492869623169177),(1094,8892357587952868188320),(1095,9076798003243573190857),(1096,132506655137993),(1097,75566055066689026934325386),(1099,9076635854412245549202),(1101,9298280544712934490313),(1102,11806479192865622130720),(1103,1139547609687875765),(1105,3579060207452397232153),(1107,16175169617),(1109,9335178537559492362413),(1111,1121523315305160857),(1113,1540281106246066198),(1115,986380138286637190),(1117,16926990841650492131713038),(1122,74357129233564151586283658),(1123,1490998),(1124,819742553758810166),(1125,16107618358),(1126,10201194520),(1129,125359426871496),(1130,1126002723327918234),(1131,9076748446053338235030),(1132,135805324288170),(1133,15503335559),(1135,1932094273827299398),(1138,12483657894),(1139,12953550881),(1140,1108013067185963177),(1141,37783396371375504717447200),(1142,123707608785038),(1143,869298644146520118),(1144,1049465169229701254),(1145,15503540393),(1146,1126003273486385299),(1147,611610389601619231736155209866),(1148,4990044759108075033841701679734806),(1150,9261233907786281304210),(1153,1126002723394896011),(1154,127005942538390),(1155,80273879416966),(1156,1396148323836420134),(1158,968361341193633816),(1159,13651113082135461191735),(1161,67103131445364080509722713),(1163,963870386017198219),(1165,122056529404043),(1166,12617969311018801094687),(1167,26296202859679909463449614),(1168,8855121781696299016225),(1169,128106460790951),(1170,999887088878010503),(1171,999887088878035079),(1172,9799024774),(1173,125356406571176),(1176,102815814008966),(1177,137451571470506),(1178,137451571470509),(1179,864790096045736000),(1180,67103352950441143818174599),(1181,138554640236716),(1182,8191196629278802469006),(1185,36574286124867380446691360),(1187,9076838540038198575238),(1191,1139537714217672891),(1194,1085495068847775956),(1199,44131105699797613446176793),(1203,128108541165738),(1204,56826413423925238221193367),(1209,135255434240214),(1210,135255434215559),(1212,15503646862),(1213,123159598211216),(1215,9224493565668645888173),(1216,136905372827879),(1224,138555177181353),(1228,1008923974476578905),(1230,1360011),(1235,16106995791),(1239,15435907151),(1243,15906324646),(1245,26599578080275080573018134),(1248,1974501),(1250,87971601760395),(1252,1121531562716274869),(1253,1026919682631073934),(1254,1116991675178483832),(1257,1026944424931434711),(1258,240),(1259,8412557571359201657000),(1261,12953518113),(1262,132505111314598),(1267,1108012516288807057),(1270,127005942538418),(1271,131953476337832),(1272,1040449723772100767),(1273,9076838540038198714502),(1274,1139513522210095258),(1278,127008761438343),(1279,98967590600810),(1281,1026919682631098536),(1282,122601586999374),(1283,98967590600782),(1288,9076798002144061022343),(1289,864777999538044961),(1291,352295),(1292,1523770),(1293,1245208),(1294,136349643186265),(1295,2031736),(1296,1835104),(1299,810742502202146832),(1302,11409809553),(1303,123315045737123898500644930),(1304,9224218816401206624403),(1306,1008911879311573025),(1308,1753174),(1311,1359887),(1313,15101075517),(1315,117570471175457090184601610),(1316,106115490029747),(1317,12953493683),(1318,76473708761173775380611253),(1319,1008885488482263073),(1322,1572928),(1324,1121528813870096557),(1326,1008911879848673313),(1328,12953428113),(1330,103372308143962049745707030),(1332,12654858277971051143182),(1336,1121528813870317752),(1342,1040455773703315625),(1346,851283145454321742),(1348,15436873824),(1350,13873036977466138828856),(1351,138554640236733),(1352,1135026959979126877),(1354,1085495066498539680),(1355,869262905857409130),(1357,1008911880251326497),(1358,106394622395774242019573792),(1359,1116976276981882958),(1360,9150566947541339070491),(1364,12953550993),(1366,27506309415035391927640086),(1367,8855401009271242760281),(1368,963853891262038105),(1369,12550627462),(1373,96723289783473781921480736),(1375,2064508),(1376,7932964730244871307328),(1378,136904701575337),(1379,27506087995559712257204238),(1382,1116998272918601785),(1388,132506654998697),(1389,137451907014829),(1390,116010692018355),(1391,26599578080275080573018137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c0ef83710a85 0xec237800b0ade 0x13ac5574053872e 0x1ae2006c00d0042) (w 0x1764277839b008a 0x2ce1be847b0bda 0x1ac40d080cd0489 0x1d2c2f685451472)) (q (w 0xdf423d80b30be2 0x10d433e40b39472 0x33432485db0177 0x18c431a839b0f46) (w 0x2334059863b0c8e 0x2ce2a28a390ada 0x33400e80bb02f5 0x73437c86c30736))) (q (q (w 0x1b9436a86590d5a 0x151405986eb0d22 0x15b4255800d00a6 0x2c1ef846d0ade) (w 0xec2378a3908d2 0x362348a21072e 0x761ba883b06fd 0x286c06688411025)) (q (w 0x11b451c88c71442 0x104c00e839707be 0x11a4005846f001a 0x2fc34c400d8076) (w 0x45409281211192 0x11b40c58169138a 0x87c0ff846f1472 0x11dc24a401d80ea)))) (q (q (q (w 0x7201dc5dd0be6 0x7600684ab11b6 0x7845018097040d 0x245c46d821f01f6) (w 0x1d4142801d02be 0x2c2b7846f12e6 0x2b142a1401d801a 0x1d44bc801c80a7)) (q (w 0x15343af800d801a 0x23d410d82e4803b 0xb5c10c40978262 0x153417581b9012e) (w 0x7400681df03ce 0xafc11889288167 0x24c205dc2d70a9a 0x7c44ea40bf80f2))) (q (q (w 0x38e18389ff018f 0x38c27780c7140d 0xc6c18380bb01c7 0x742a682eb00f2) (w 0x146a00ec0b30442 0x64c3d440b38626 0x2ee3db8135122e 0x426006831b02e1)) (q (w 0x66c07d857b0639 0x4244ea8215009a 0x7411081df03ce 0x13602d800d0176) (w 0x292c3f5804f0575 0x56c18384171256 0x270403c82f905fa 0x13c20b83b2809f))))) (q (q (q (q (w 0x7402689d51382 0x86418380c6809b 0xc6c15f89290462 0x1e418389470ad6) (w 0x14343fa404f80ee 0x275455f893b0177 0xbbc063c5c30e96 0x180c47b410d84ea)) (q (w 0x26c490863d1382 0x44e0b9816b0f5e 0x89408980c70fa5 0x2fc52a8275021a) (w 0x251c29188c7143e 0x87415983070052 0x74006804f058a 0x1d403b8079009a))) (q (q (w 0x24ec46a89ee809f 0x1e42b584af0636 0x2fe10d81df00ee 0xc6c15d82310371) (w 0x125c10d807700f2 0x77c05f8973069e 0x71a027c01d009e 0x241a03bc545127a)) (q (w 0x4c409a82b30046 0x272c2058662817f 0x31e49b872d139a 0x62406381df0441) (w 0x5b40b982d511da 0x2fe00682c5017e 0x15f429b825b0d79 0x23b451040c78e96)))) (q (q (q (w 0xdd406385f10506 0x217c25e84d309fe 0xfc285851b061e 0xa742b582bb04a6) (w 0x25c118857b0136 0x5b40b981b9127a 0x42403b831b018a 0x72c00683071472)) (q (w 0x245a03bc1e703ae 0x1edc09a87a90312 0x38c110800d00ee 0x13402780bf060e) (w 0xfec44d404d803a 0x2754027c5230efa 0x7600e804d060e 0x3400e83070051))) (q (q (w 0x13602c8a1e803b 0x1bc200fc01f027d 0x2704395407789d6 0xf8c180407780ee) (w 0x3dc1eb409784ea 0xf2c3cd853a8137 0x1d2408e85e2817f 0x38e246820e818f)) (q (w 0x194a07bc2f70e81 0x1aa2084c67102f2 0x246a086c6b1018e 0x14402b41138312) (w 0x15e03b81a480a3 0x49603b87091255 0x14dc29d850d01ed 0x4e629e84fc81ef)))))) (q (q (q (q (q (w 0x115209fc077062d 0x1dc3a8414580ee 0x56e03b8818828f 0x101a0afc0770fe1) (w 0x1dc003416180ee 0x58e03b83f0800f 0x11320b2c0771119 0x1dc202416780ee)) (q (w 0x5c603b846082d3 0x25520c4c0770931 0x1dc4eb419380ee 0x68603b83b28337) (w 0x280a0d2c07708ad 0x1dc22141af80ee 0x73603b8814837f 0x234a0f0c07713a5))) (q (q (w 0x1dc1c441f980ee 0x7f603b844a83f7 0xa4a101c0771395 0x1dc24b422380ee) (w 0x91603b888a844b 0xd3a123c0770b59 0x1dc1dd424f80ee 0xa0e03b82fa84cf)) (q (w 0x1292142c0770819 0x1dc200428980ee 0xa8603b83f48527 0x49a153c0770c05) (w 0x1dc056412780ee 0x2b6066851880ef 0x17e441387f705fd 0x8520c6c18d055f)))) (q (q (q (w 0x40210ac2fd05a6 0xa5e1a880ff052e 0x352159c4ef0dc9 0x1ad409242d3929e) (w 0xacc37341258cc2 0xb66546847a8567 0x28fc0ab42dd8c26 0xb5451842e58b3e)) (q (w 0xbbe1ce813e85d7 0x195431a81750ce5 0xbac0c442f78c5a 0xafc16088051262) (w 0xa6006802885d7 0xbee41d897b1051 0x7ba187c3e508f5 0xc5e2cc879506d2))) (q (q (w 0xc6e23d84e70ef1 0x5fc38281590cd1 0x5dc2d4431d8e3e 0x1dc21a1c2730192) (w 0x1aec18d831706d6 0x9840bc86e100b6 0x1a0437b8669063a 0xf32130c71f0e0a)) (q (w 0xc5e1b4836b14d2 0x243a18dc18b0f59 0x119c02b431d8c0e 0xd16159834880af) (w 0x1e9a185c2b30615 0xacc2b943498566 0xd36159849e8697 0x291a1a7c2b3145d))))) (q (q (q (q (w 0xacc00043638566 0xdfe15983aa8003 0x1b211fc2b3047d 0xacc2e4406d8566) (w 0xe5e15987b08713 0x23ba14bc2b3052d 0x148c3f642b380b6 0xa2629182888743)) (q (w 0xea0acc17902b1 0xca40be403b878e 0x35c32d88588653 0x2674491893a8753) (w 0x1b343a6873a8757 0xece39e86b90dbe 0xd221dac277052d 0x964287822b0696))) (q (q (w 0xede0f285268457 0xbea1dcc2750bf9 0xe9a17dc4c10a46 0x7a622281e908ce) (w 0x10e15480430555 0x5dc38f81a50cd1 0x1b84340830d02fe 0xf3400a8388834b)) (q (w 0x15fc2ee81010122 0x32443185af0af2 0x24400880008557 0xdfa000c0410202) (w 0x11ec19880110872 0x17cc08080ff08ee 0x213c02085af0af2 0x3240bc88bb04b2)))) (q (q (q (w 0x4408d82968123 0x54c3b8847708f6 0x15e42bf85f30202 0x212a008c0c902f2) (w 0xc2c08d84390a06 0x2c42c4858b0696 0xccc00980930762 0x8f40bc810101fe)) (q (w 0x10e4197822a8127 0x11dc23d811b002e 0x16542fb81530ee2 0x96c049858d0b1e) (w 0x186c2d785bb0a76 0x5e406480910022 0x1fc018401187da 0x60c33240178662))) (q (q (w 0x9dc32c40318c82 0x1194245407f8df2 0x17e44138a268123 0x18dc278803103be) (w 0x3f4239817307be 0x209c52a40318306 0x3f60c28a548127 0x86208dc1f31105)) (q (w 0x24c07e811b0bf2 0xc6018818502e6 0xc410981830c6d 0x60c01882130922) (w 0x286a018c1790f96 0x289a049c031024a 0x5aa07ec2e305be 0x3c06d81210016))))))) (q (q (q (q (q (q (w 0x60e00581128237 0x60c08d800b124d 0x5cc51a84f10c82 0x24c0188a1b02fa) (w 0x249c173411b88e6 0x5f40b981830016 0x36c0c1868c8017 0x61c36e800b01c2)) (q (w 0x24c50d817d0236 0x241a005c03108e6 0x5fc33840e180ea 0x11cc0a4411b8d82) (w 0x5fe1f188448293 0x184c056885b0a75 0xf342ef85d90b62 0x33418388f90632))) (q (q (w 0x208450c40ad84ee 0x143455f41838ff6 0x60c3c586130a72 0x6320c1c7bd04ee) (w 0x60c06487cb005e 0x1f2a0c1c0ad1472 0x58c430421388de 0x11f449d422b84d6)) (q (w 0x58c538423d8982 0x11144ea825984d6 0x29f426f824e85cf 0x15541838abf0742) (w 0x92c23c85ef0c4a 0x8ac1ba84d90a16 0xb9c222883b1302 0x326064884e85cf)))) (q (q (q (w 0x1112173c2e713a9 0x1334185c30711d2 0x92c115432f8ade 0x864222824b84b2) (w 0x1d6212cc9d5065e 0x9644ea86cf06c2 0x119c235856d05ce 0x9662338a210426)) (q (w 0x2882064c2770191 0x18fc48242e788ce 0x32611480c8865f 0x211c3b383750bfd) (w 0x8ce11982208663 0xc0437b833100ce 0x1be432c8a9f04f2 0x1112198c05b0daa))) (q (q (w 0x1bec1b08219065e 0x1d9c2bf862f058e 0x1c8c4ea823300ce 0x281436a833101d2) (w 0x964173856f0ada 0x8ce02d83c70426 0x111436781e511c9 0x84c152856d0466)) (q (w 0x84c407846b08ce 0x1dcc3e9423388d6 0x49433343318f76 0x74c10c433394aa) (w 0x239455f887703be 0x15b418389d50d9e 0xab21a5c46708d6 0x16bc2dc876d142e))))) (q (q (q (q (w 0xcc4162834a86c3 0x13bc15280c90666 0x108c21d8435088a 0x11ac109880f1026) (w 0x13bc35c8a1f05ce 0x1d8a199c2590466 0x88410f81d703fe 0xd842bf815500ce)) (q (w 0x8a437c8acd0daa 0x75c12b434b8d5a 0x7fc17c821d04e2 0x16e43dd82ad058a) (w 0x80a12bc2290b5e 0x67c38486b50522 0x95c2bf815500ce 0x1ab406486590696))) (q (q (w 0x8cc40783330df2 0x67e12c821308d6 0x8c4542812d057d 0xef410c81bb025b) (w 0x11140ef8201040a 0x19c110821f060e 0x84c2b6857f02aa 0xc2a0aac19f0d86)) (q (w 0x1b520ddc9d5098a 0x80456d8acd1576 0x15bc0dd84448407 0xef409689308377) (w 0x2a144998307088a 0x5542e282030432 0x1b0c0dd82590ada 0x24c2096c255033e)))) (q (q (q (w 0xafc1de82190462 0xc1c22289351266 0x6ec2b68115044a 0x8140cd80ee82ab) (w 0x11143c481e50402 0x6ec0aa812d0d5a 0xafa096c19f0d86 0x24cc49882311566)) (q (w 0x1b3c1de821905aa 0x6ec109856d060e 0x11142358467025a 0x74a096c19f1432) (w 0x1ee20aac2e902e2 0x13d20cfc0e70066 0x11bc23388e70292 0x8620a4c12d05ce))) (q (q (w 0xa4441381bb85c6 0x10ec3f0420382e6 0x52410181d08427 0x526096846708de) (w 0x52417381791435 0xc43254203825a 0x4b417381490406 0x784061412d88de)) (q (w 0x8b2061c12d07de 0x97c34981c70386 0x17e4096826d09f6 0xb4432b414982e6) (w 0xbf407e82ff03e6 0x15c50d817302ea 0x1de4153816481fb 0x5240b980fd025a)))))) (q (q (q (q (q (w 0xd2049c0931442 0x4fa01ac3fd01ce 0x49404940fd8642 0x2341af80868127) (w 0x5cc096816e810f 0xd1a046c0f300f2 0x17c09f80070646 0xcc047400780c2)) (q (w 0x12340be408f82e6 0x24c0b9812d011e 0x5cc09680e3011a 0x38a047c08d0126) (w 0x2340498173025a 0x7e40a1803481c7 0x2f40034035891e 0xcc0cf81110216))) (q (q (w 0x38c073803502fa 0x2340498173011e 0xd608d86c8800f 0xcc03080730111) (w 0x5cc1fc814702fa 0x1e003808d0126 0x83c030c05705ed 0x1e0468093000e)) (q (w 0x5f41fc81f90911 0x24c0b9812d05ee 0x1ce003833f011a 0x1cc0198057041d) (w 0x182019c08d0126 0x24e2030c08d0126 0x122422481f9074a 0x42c002812d017a)))) (q (q (q (w 0x5cc03083f901ce 0x77414d40058066 0x4440cf852d0a4a 0x83c019817301ce) (w 0x24c046800502fa 0xc44043813e80c3 0x42c05e80611422 0x4b4107803301ce)) (q (w 0x140b9809302fa 0x13ac0d24033811a 0xcc1f981fb09ea 0x1c002820f02fa) (w 0x16049812d011a 0x4b41cf812b0855 0xce09685d4800f 0x24c07281ad1581))) (q (q (w 0x6b416d40338066 0x8e404981730066 0x13ea019c12d1056 0x24c00280b702e6) (w 0x3940b9812d0116 0xce019809307be 0x56c244888f03f1 0x5cc1234061825a)) (q (w 0x48c02e80c280e7 0x257c346405d87f2 0x123c1fc8a1b00ba 0x24c0b9845b09f6) (w 0x65202ec073000a 0x24341fc87dd003e 0x3c0e181811436 0x14049812d0d1a))))) (q (q (q (q (w 0x4b448d817309f6 0x3e019805d02e6 0x66400280ed01c1 0x1eb2002c00f0066) (w 0x5cc037812d0ff2 0xc32002c00f000a 0x4b417b824509d6 0x24c00280571426)) (q (w 0x16002809303a2 0x3e13c86db0a89 0x38200fc061048d 0x4b419384fb1056) (w 0x3439840338316 0x36c2e7882b09e2 0x173a02ec6f501a2 0x17602e81230242))) (q (q (w 0x1bd411081e7135d 0x2974527805d00e2 0x17623986df1536 0xb8c16f876913fd) (w 0x17602e88e700ba 0x2c02e80310ccd 0x148c1bd870280bb 0x9c38940618a52)) (q (w 0x15c42d2854f0e7a 0x1c601f87d080df 0x11ec19680190131 0x10406b89bb123a) (w 0x17cc2ee8593123e 0x10611488630b5e 0x1cec239881f1331 0x1ce092866707da)))) (q (q (q (w 0xdc417d8a611275 0x1cc2a589d5088a 0x49433383ed0e76 0xbea039c3e108e6) (w 0x13ac39c84450a82 0x11cc09b87a9032e 0x136c1d540878dea 0x13ac39c85410ab2)) (q (w 0x1bd4292885507ba 0x16c001808701f2 0x1cc2043c1250012 0x13ac278873906ce) (w 0x148c22240898dea 0x10ca043c0870112 0x15ac004876b00a2 0x13c4056873080a3))) (q (q (w 0x199c35c870300a2 0x1cec37a8073024a 0x60c478408b80b6 0x16c3de899d0d96) (w 0x1ae4046c9a70006 0x1bd403981250cce 0x20dc043805b0e76 0x232043c0870116)) (q (w 0x11cc39d8413106e 0x494333805b0d72 0x22e04386f500e6 0x150413584db0629) (w 0x16c0b184eb0e72 0x21c37a80090006 0x14404440038116 0xbe2001c0030116)))))))) (q (q (q (q (q (q (q (w 0x14656d81a10446 0x834108813905f1 0x264402881eb040e 0x15ac29187330a82) (w 0x146001805b0112 0x2a541ca8085043d 0x21dc13586451276 0x14c42228371009a)) (q (w 0x207c2a5830710e2 0x60a026c05108e6 0x1cec03984450a52 0x1ae40928667009a) (w 0x32433f405180b6 0x200c08a81330d9a 0x1fec3664087885a 0x177c39e84110b62))) (q (q (w 0x17ac022835d0a16 0x49433380cd04ee 0x19fa022c05b0d72 0x1b3411080c900f2) (w 0x173c0f3812f022a 0x1141cc842d010e 0x144381800300ba 0x13439d81830ad6)) (q (w 0x1ae4092866700e6 0x574342400380b6 0x174001843508ee 0x13439d827700e6) (w 0x199c0288703019a 0xe02d86b9024a 0x1b2c4b385d100e1 0x16c2b887bd00de)))) (q (q (q (w 0x1cc427487390a5e 0x13423980510006 0x1f0a001c05b024a 0x139c187836906d6) (w 0x266433f86f5008b 0xc235846d0e06 0x16c35c805d08e6 0x632001c1250cce)) (q (w 0x12f4087404d81aa 0x9dc026873d0d96 0x11433f87130a62 0x1c0c00184eb0e72) (w 0x16c35c81250cce 0x9c0c6404d80ba 0x11433f804d152e 0x17423984eb0e72))) (q (q (w 0x199c38180030e26 0x1bd402d86b9024a 0x68c18f8642809b 0x1b340c682af0cfe) (w 0x1ce4222852900de 0x13409686f509d6 0x136001871308e6 0x15042b8806f0aa1)) (q (w 0x275439d8525025a 0x4944cc866707da 0xe2398003009a 0x171c2b282c50fa5) (w 0x11ec3aa85f70a16 0x146309880c809b 0x17143a585f305b1 0x17418087390b86))))) (q (q (q (q (w 0x26da037c0030dbe 0x17cc16e407183ae 0x1ce02e85af0f16 0x142c256860500a1) (w 0x1342b2801b06ea 0x7b42bb814b0b42 0x1a7c114890903ae 0xc0439c80730e4e)) (q (w 0x73c00186df00ba 0x130c222401b8476 0x1340e983750a02 0x1ce400d86cd0a9a) (w 0xc36f805d0602 0x10bc23583a28037 0xd941ac81030862 0xdd427f87e70626))) (q (q (w 0x1434097854f0eaa 0x6c39e8a910766 0xc0439c8435039e 0x1b7c3e98209058a) (w 0x14c412a806f0f4a 0x24d200dc00300ba 0xf454883b30a9e 0x1bc3e982c513fe)) (q (w 0x17418087390a62 0x6c12a80030dbe 0x14656c84448037 0x153403889090d99) (w 0x143439e804d0ad2 0x1441ba87550a16 0x1ce421a80730036 0x1bc3e982c50602)))) (q (q (q (w 0x6e00186df00ba 0x1b0c155812f1085 0x15b434882730b52 0x119437681790832) (w 0x13609686e90196 0x28e2028c0a90a01 0x13bc4cc406f825a 0xea2010c12d0042)) (q (w 0xe6c08e80c706da 0x2ac2038c7150df2 0x287c1f4865909de 0x142039c12d00de) (w 0x8403cc9d506e2 0x4b4238402180e6 0x167c2c7823e80e7 0x21442fb81190b8e))) (q (q (w 0x342224087861e 0x564341408980e6 0x2172045c6e30df2 0xf3418384450632) (w 0x1592046c3870bb2 0x171c43482c508a6 0xc3c3aa85f70a16 0x9e42b6808d06ea)) (q (w 0x19c40ac86c2811f 0x23c55f878f058e 0xafa047c27908da 0x159421382830336) (w 0x171c43482c51156 0xc3c3aa85f70a16 0x15bc2b6808d06ea 0x11b4045808f04f2)))))) (q (q (q (q (q (w 0x162a046c12d00b6 0x2c400a80170b0a 0x4041e583cd012a 0x176421f82f501fe) (w 0x1d5416485c70b1e 0x1e3c30e86131286 0x23455f88250a1a 0x16c236808b04f2)) (q (w 0x5e06587ca802b 0x9e41808261002a 0x224236808b025a 0x5602d802100de) (w 0xf3429d84bd0e35 0x79417285df0c3a 0x1bb454480cb04f2 0x1b6c00a867b0e42))) (q (q (w 0x84037808908da 0x22e2ec8386802b 0x127408686890021 0x94405f841d023a) (w 0x102008c39b0bb6 0x17cc01d830f06a2 0x1ac436387fb0b5e 0x4600886970e1a)) (q (w 0x1be201dc4b71165 0x10635e8683008a 0x1adc12082b305f1 0x151435688cb09e2) (w 0x11b4020827104ee 0x4b400a8a390112 0x114361408d8042 0xa5c23b408f8d52)))) (q (q (q (w 0x15e42f98019061e 0x1a442d784290232 0x1fec11480c90dde 0x23c463804515be) (w 0x22423680410c1e 0x8409680151472 0x22c0f7408f811a 0x1112045c319066a)) (q (w 0xb5c526808b11f2 0x9341418307140e 0x132045c12d0ade 0x22c55f878f058a) (w 0xc040ac82610d5a 0x22423680410c1e 0x8409680151472 0xaaa020c08f011a))) (q (q (w 0x1a4436a82cf044e 0xa9402088c7008a 0x5451c8021011e 0x2340448419025a) (w 0x2884044846d0f96 0x540188a20802b 0x11dc00983b4802b 0x16c42f6810104b6)) (q (w 0x177c2ec81190b1e 0x4e0f787991146 0x177c2cf858f0001 0x7bc3cc87c30026) (w 0x3c2e5400184ee 0x5c50f8813157e 0x2afc13b85ca8027 0x16c30788c71026))))) (q (q (q (q (w 0x11940968a1f0026 0x540378469006e 0x560f28a3e8027 0x139c0ab836b08f5) (w 0xee41e54017842e 0x1063a5857d0f2a 0x4c32c80131199 0x109c3f483408027)) (q (w 0x15bc2b6889f0a2a 0x1162328013025a 0x136009812d0105 0x4a039c15100e5) (w 0x1cc054844500b2 0x1ce0eb825a80b3 0x20e00983b713a9 0x45c1c1801900d9))) (q (q (w 0x164c0438adf0232 0x1b54376882f04e6 0x13ac11486ef0d22 0x54413088cb04fe) (w 0x150a043ca390196 0x20c04384c10072 0x4c010856f0396 0xe6096805908ca)) (q (w 0x132041c12d0759 0x20c04382410532 0x16423280210072 0xc1c0274021825a) (w 0x4c02289d5025a 0x9044bf82888073 0x4c4ea812d0ada 0x111402c80210072)))) (q (q (q (w 0x8400687ca8043 0x341074021888a 0xe600980790042 0x11a43e481770db9) (w 0x8401c80311512 0x20ec19d86508043 0x2754096856f0a82 0x286c22280210026)) (q (w 0x4b42b786008027 0xe63a7870a8043 0x1b02022c083118d 0x35c36286c3002e) (w 0x19c4fe82ea809b 0x90418382c5022a 0x1bdc178815302ae 0x10404b85c30b32))) (q (q (w 0x15b400b86f9159a 0x29540968a3901ae 0x20c51c80450096 0x12c51c4059825a) (w 0x1f40364087825a 0x45c08c82f50c2e 0x213c2e185f10032 0x2b343cb80411376)) (q (w 0x35c00b86910df2 0x185a00bc2291472 0x1b8c36a84e7062e 0x1640268087002e) (w 0x28e402280d7001a 0x116510812d0106 0x114183802113a9 0x2992010c00d0f96))))))) (q (q (q (q (q (q (w 0x82020c7950082 0x2ab2006c00d03a2 0x34222402181ae 0x35c03886d0801b) (w 0x15bc0f489f2808b 0x75c1d3404d825a 0x231c06b82750f1a 0x14428684bd009a)) (q (w 0x2afc52a89d5143e 0xdc096830700f2 0x1f2c222806f001a 0x4a006c00d08d2) (w 0xe32006c00d024a 0x5fc146401382e6 0x31429f403786fa 0x1463a28536809b))) (q (q (w 0x199c28480e90eb5 0xdcc1f68a390836 0xdf418f8069006e 0x166c2eb85970c0e) (w 0xde41a4859103aa 0x10dc3a485950bda 0x47421184390e4e 0x30201bc4ef0956)) (q (w 0x8744ce814b041a 0x29c1108081010a 0x166006875f03ca 0x314034c8d71225) (w 0x164321831f006e 0x10242118319086a 0x5441838a21143e 0x1b3408e81e50a56)))) (q (q (q (w 0x1a201bc00d09de 0x9c43ab405981d2 0x165c2da83af01ba 0x2a4421140698e92) (w 0x1b3408e80371442 0x1ac563403789de 0xe5c1ec83630732 0xf841f580610606)) (q (w 0x31406780d31472 0x10dc42785930036 0x231c211822904ea 0x13bc510869f0e4e) (w 0x287c52a800d023a 0xcc200dc037059a 0x7944f34037858e 0xdbc43540618a56))) (q (q (w 0x231c06b85e9084a 0x1c941cd811d00c2 0x1451c8329006a 0x6e00681510036) (w 0x8da028c0510e8d 0x14ac4f680a3045e 0x1874028406183ca 0xc242b4405185ca)) (q (w 0x14fc1978947058a 0x9c402880c507ae 0x26dc25e814500c2 0xc1c50f87770672) (w 0x146006852b03ca 0x474163804d00d1 0x4740288550809b 0x14ac36d85710d9a))))) (q (q (q (q (w 0x186006801b09de 0x231c06482450ccd 0x47400684ef143e 0x18600d8061059a) (w 0x1840b987ff0651 0x204c00681510036 0x1be402c8a9e8037 0x229c3ea4059801a)) (q (w 0x14ac02c801502a2 0xf5a00ac1e50dda 0x544a380a5004a 0xc1c0f2875f136e) (w 0x6c0a883db0a56 0x1b0c1ed8051001a 0x5600d81510daa 0x54436183db0695))) (q (q (w 0x1ab200ac0150036 0x1bec163804d0662 0x1b5436183db0df2 0x204c00d801502a2) (w 0x6ac12284f4802b 0x6c012c00d02a2 0xc7200ac9d5002a 0x1d842c985970a66)) (q (w 0x110423c401b8042 0xd141a7402186ee 0x6cc06983eb093a 0x2743f18119022e) (w 0xdc3ba85a90f1e 0x28e201bc2c70a1a 0x13637c83e300b2 0x242028c00d0489)))) (q (q (q (w 0x5cc0a883290722 0x12c00b4059801a 0x1dda030c8c71442 0x2862034c3070986) (w 0x21dc0348a3900c2 0x59c4ea830702a2 0x1860a881d1002a 0x152034c3d311ad)) (q (w 0x342a5844f05de 0xd32035c30710ee 0x841bc843f0416 0x17cc17987e10aae) (w 0x185430d85c70c4a 0x8628682c70c3a 0x241433380e91471 0x14d4138827907c6))) (q (q (w 0x12f427780210a6e 0x8628683070eee 0x18544f6822709a9 0x134475853504e2) (w 0xb1c28680210dea 0x7943de84bd157e 0x287c183852b0eee 0x344ea84f31432)) (q (w 0x28e41f180168043 0xdc55f401782a2 0x8a413a801700d6 0x288450c8021118e) (w 0x18400a89d5143e 0x5e52a815103a2 0x121c1ec839d02bd 0x8600683f901d2)))))) (q (q (q (q (q (w 0x8450d800f0091 0x12f40e682c70a1a 0x1ddc19c8abf128e 0x28640f287bd03c6) (w 0x5c00a89d5143e 0x295400683070a56 0x27540df8058801f 0x3c00b80150043)) (q (w 0x5c0df8014801f 0x12613782f0806f 0x1ac223827b00a9 0x136006854b089e) (w 0x13450c85a9157d 0x151437f8049058a 0x5c00a88c7048a 0x27540068037001e))) (q (q (w 0x5400b802114aa 0x56296809a801f 0x111200bc00d0bf5 0x14841ec400f801e) (w 0x34135822b02c6 0xde00685708043 0x7a024c00d0ef5 0x7e006813b105a)) (q (w 0xf641ee839d01f9 0x14d2026c00d0a52 0x75c25e825d0a06 0x185c1ba89dd0a02) (w 0x16543a5857d0bda 0x35c21087530b32 0xa5c23d405587c6 0x2aa42bc85f3153a)))) (q (q (q (w 0x416285af0032 0x196403f80b504ba 0x88409281ff03ae 0x19c3778691043e) (w 0xc1f1805509de 0x1fcc08c8229143e 0x275402d88c701ae 0x69c17f40019432)) (q (w 0x290c154401984e2 0x16ac10f85b503fe 0x6448f87fb00ce 0x8a406b80011442) (w 0x106402d8a19118e 0x49432c40019472 0x1ab400085290306 0x6600686f900b6))) (q (q (w 0x6600c8125153d 0x6600c84ef0005 0x28840df81a702c9 0x6000801913aa) (w 0x49432e82770021 0x1fcc550811d07c6 0x4606b847300b6 0xa2a00cc05b118d)) (q (w 0x7dc127865905c2 0xf4357814b0192 0xc2a8811d09de 0x28e43bd8813143e) (w 0x275400080190022 0x112008ca19001a 0x6e08e82290036 0x7e00f83f90dfd))))) (q (q (q (q (w 0x1c8406481250cbd 0x402d86b30072 0x6c40940118022 0x1fca00dc0190002) (w 0x14a4409811d003e 0x4400c801b1472 0xe02000ca190002 0xef40b1804d010a)) (q (w 0x191454a821f009e 0xa54111830704d6 0x54402d81f51076 0x44ea84c10a82) (w 0x442a885708023 0x429189d50a82 0x1ad42714001801a 0x5cc0ba86530522))) (q (q (w 0x7fc47981ba8023 0x1fec2d585b50552 0xbf44138271058a 0x35c0b9822913b6) (w 0x1451c805b118e 0x4c08440198002 0x40a880190d92 0xc141c886328027)) (q (w 0x275400980190022 0x6006800102e6 0x1c72008c05d0e39 0x422240038006) (w 0x4e00687fe8003 0x1be454f807f02f5 0x63400087ca8033 0x6e006816e8003)))) (q (q (q (w 0x5aa00fc00d07b1 0x340b64039801a 0x13600686a0808b 0x249a02ac00d1189) (w 0x340754059801a 0x176006835680b7 0x224a030c00d036d 0x344a7406b801a)) (q (w 0x1be00681d880db 0x246a038c00d0579 0x341494079801a 0x1fe006811280fb) (w 0xb4a040c00d0155 0x3418d4083801a 0x360068924810b 0x241a043c0db0071))) (q (q (w 0x229c30b40898656 0x21e09080868117 0x61450d80590112 0x126c282408982e6) (w 0x1e1c042408d8942 0x19e40c380590c66 0x5cc00086c90d82 0x1c60c8807080b3)) (q (w 0x33401c800d0f3d 0x96a006c079018a 0x16401a40398f22 0x16621d8450806b) (w 0x29c4457828f0511 0xc4c414408582d2 0x1304291808507fe 0xd60008034811f))))))))) (q (q (q (q (q (q (q (w 0x5cc195808707bd 0x1cc110407580ea 0x403a801b018a 0x452a407382e6) (w 0x400787ca810f 0x11c41f86168123 0x24242d785b10be6 0x275401e88e503ae)) (q (w 0x12c04382751432 0xd7c27f40479442 0x484081806509ba 0x2040198171038e) (w 0x1e2c2df82f1058a 0x75c0ef89090432 0x21dc1de803d11ca 0x28e418380af13aa))) (q (q (w 0x28640438275008e 0xce50f84450122 0xac0dc807f01f5 0x6c02280a10442) (w 0xcc0b9800500ea 0x1612a80010122 0x204c51c800d0075 0x19ac09382a107c2)) (q (w 0x9d412a8051031e 0x2864002809113aa 0x189a002ca1f010e 0x75c28a890904e2) (w 0xc1c134813d0512 0x7ba006c4c1007a 0x1b2432980cd0072 0x16bc46f865c8037)))) (q (q (q (w 0x28e400d800d15be 0x99c2b084dd02c6 0xcdc138828f03fa 0x2724430862707c2) (w 0x75c18c82890a2a 0xc1c09e84b311d2 0x142608523007a 0x14a006c44513aa)) (q (w 0x13044368161010a 0x400684450a46 0x144ea803d04aa 0x1ff40388242800b) (w 0x36000807304ea 0x92c1c981050041 0x1b5c11e819307ee 0x12d200dc4c10a46))) (q (q (w 0x24240eb8a1f0176 0x16fc2e1878b0e96 0xae1838445113a 0xac019c275143d) (w 0x262015c4450a52 0x15d43c0835307ce 0x287c28687e111d6 0x1eec021808d0362)) (q (w 0x16cc31486251212 0x16fc2e080d90f16 0xb1c114889d0b52 0x2afc0158a390066) (w 0xae50c8087000a 0xc400580710ca9 0x2afa005c6730db2 0x4542884031800a))))) (q (q (q (q (w 0x3403a80450b56 0x2c01882c70f96 0x3c0158173006a 0x604333400b8002) (w 0x60432c400d8c86 0x14400684ef0c6e 0x44ea801314aa 0x2e01581730016)) (q (w 0x17c1e1819d029d 0x218417d882914b2 0x130429183ff011e 0xc1c1a1804f1436) (w 0x2afc4ea84450016 0x452a87cb000a 0x286422884351432 0x455f8a551442))) (q (q (w 0x2c222800513aa 0x1c1aa8500801b 0xc840578a2d04c6 0x13c32281e7116e) (w 0x10d418383a10966 0x286402c84511026 0x3455f8a551442 0x130429180050002)) (q (w 0x1e4ea84450016 0x288427a80790111 0x5cc00884ef14aa 0x1f2003c001000e) (w 0x224418382850036 0x14222800b000e 0x16000825513aa 0x3d424980f104c5)))) (q (q (q (w 0x3d444b81e500c2 0x231a003c52d002a 0x2754260800508ba 0x3622280910017) (w 0xa8a002c005118d 0x7c197805b020e 0x3d400389f100d2 0xc1c42984090052)) (q (w 0x4002852b03ca 0x64ea8445001a 0x6000800b0889 0xb0c4818add00b9) (w 0x16000854f11aa 0x2003c2310001 0x4bc000400b85aa 0x3e09a8000801b))) (q (q (w 0x200ac2b90001 0x4a4000401b8262 0xae16080008053 0x2018c2bf0001) (w 0xb0c00040338a9a 0xe615d8000806b 0x201dc54f0001 0x804000403d856a)) (q (w 0x11610280008087 0x2023c2b70001 0x1fac000404f8562 0x16647e800080a7) (w 0x202dc9690001 0x27d4000405d8336 0x186036800080bf 0x2034c5630001)))))) (q (q (q (q (q (w 0x6f4000406d844a 0x1ce140800080e3 0x203ac1a10001 0xe2c0004027804e) (w 0x1f646a800080f3 0x203fc9310001 0x74000402f805e 0x20610a8000803b)) (q (w 0x1c2000c0830001 0x1c2041c28703b6 0x10c10d81af04fa 0x292411a40718106) (w 0x14417b4083910e 0x622009c1730026 0x1f6019807300fa 0xc46384ef0031))) (q (q (w 0x532001c3911442 0x661ca835b06be 0x231c50f875d1435 0x6424280551472) (w 0x1c6411081d70962 0x13fc4ba807f0006 0x924029803b007e 0x292c01884bd0986)) (q (w 0x1d449d82f90516 0x420b8081035e 0x11402189d5088a 0xef40354001860e) (w 0xc1c022844500fe 0x1840f881ae8007 0xc200cc04300be 0x6420b81af0016)))) (q (q (q (w 0x10c22289d5060e 0x204c1098abe8017 0x1f4c2e086251442 0x2cc032403194aa) (w 0x7e414e810304a6 0x14e05c805700a2 0xc650f8031118d 0xbd429b81b50381)) (q (w 0x171c314874b0732 0x17dc2f685f101be 0x1d541f58479143a 0xdd451088130876) (w 0x12ac28682cb09fe 0x105c0d7823b09e6 0xef403f80430032 0x9d455f8307088a))) (q (q (w 0x18c0298a550062 0x11401e856b007e 0x10c20b81af0172 0x2c01d83bd00fe) (w 0x11144ea83070032 0xc64638a1f0002 0x186c2f9808b1441 0xee52a827501ee)) (q (w 0xe140af806505d9 0x5e0fc801709fe 0x28e400b803b118d 0xc442f84bd143e) (w 0x15ac01f803d00c6 0x6420b81af0016 0x11402189d5088a 0xc92000c001060e))))) (q (q (q (q (w 0x1fc0f381550986 0x7c40d780070017 0x10c4ea844500c2 0x5e0008047060e) (w 0xb9430685071025 0x14343e588c701ae 0x287c0f38227157e 0xc03f83bd1472)) (q (w 0xc1c20b81af000e 0x11c021844513aa 0x92000c0170002 0x4c00887cb09de) (w 0x4001c1730102 0x1f401a400193aa 0x1b401c40118066 0x5e000844511e6))) (q (q (w 0xbe414f81a90e31 0x20c03a8a4b043e 0x66000844511e6 0xac01b88d9151d) (w 0x1c1a012c8f30022 0x87c00f807b067a 0x62402d8009013e 0x1114479823515ba)) (q (w 0x16406284288013 0x9d410f83ab00ce 0x1f2c50f8a55118e 0x240e78007038e) (w 0x15ac11388f30022 0x6401283bd009e 0xc1c00b84450002 0x2004214400793aa)))) (q (q (q (w 0x1f2c46380d704ea 0x1c51c8a1f14aa 0x400b82270032 0x1112000c9d50006) (w 0xe00080150092 0x2a003c00d0001 0x6bc00a84450052 0x10c222806103e2)) (q (w 0x26000830713aa 0x69c55f80271025 0x1c00489d50102 0x166402580408017) (w 0x36463885901ae 0x19bc13286850cf5 0x287c55f850d001a 0x204c1288a1a801b))) (q (q (w 0x3451c80510f96 0x28e450f800b14aa 0x45400380090006 0x1fa001c9d50002) (w 0x4c0be802911b6 0x275400181730102 0x1a92001c001088a 0x600180010052)) (q (w 0x7942958415071d 0xe2228001060e 0x1e401680ef128d 0x214c25a885d00ba) (w 0x7940218045060e 0x1114000852b0006 0x111400081e5043a 0xe019804c8003))))))) (q (q (q (w 0x8402d80a10d49 0x20ec52c833b0efa 0xc1c32280690512 0x111429180370006) (w 0x1c0e7893a800f 0x400189d50982 0x1c410e4003888a 0x400181e50442)) (q (w 0x8c0e24001888a 0x6c00784450086 0x1bc50d40038002 0x2afc409850d0c3e) (w 0x1cc51c8005118e 0xbc00e8043143e 0xc0038077038a 0x740e781c90282))) (q (w 0x2754000802f088a 0x10c08f87c68007 0x14ac000802f003a 0x222800303ca) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h88 h95 h97 h103 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u87 Z1051 87),Z2261,Z3823⟩,⟨Z383,Z1426,Z2466,Z3977⟩,⟨Z590,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4118⟩,⟨Z794,Z2029,Z3339,Z794⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3868⟩,⟨(R u65 Z443 65),Z1445,(R u34 (R u18 Z2561 18) 34),(R Z4008 u117 117)⟩,⟨(R u78 Z645 78),Z1780,(R Z3016 u121 121),Z4139⟩,⟨(R u78 Z816 78),(R (R Z2111 u97 97) u121 121),Z3488,(R u78 Z816 78)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),Z2343,Z3912⟩,⟨(R u78 Z504 78),(R Z1497 u95 95),Z2678,Z4050⟩,⟨(R u78 Z706 78),(R u98 Z1839 98),Z3112,Z4167⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2160 98),Z3615,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u78 Z288 78),Z1370,(R u78 Z2375 78),Z3932⟩,⟨Z543,Z1539,(R Z2801 u117 117),Z4075⟩,⟨Z759,(R u98 Z1948 98),(R Z3224 u128 128),Z759⟩,⟨Z952,Z2223,Z3733,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1087 18),Z2267,Z3837⟩,⟨Z401,Z1430,(R Z2484 u128 128),Z3985⟩,⟨Z612,(R u34 Z1719 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4123⟩,⟨(R u78 Z804 78),Z2053,Z3412,(R u78 Z804 78)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1248 57),Z2323,Z3881⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z4034⟩,⟨(R u78 Z650 78),(R (R Z1794 u97 97) u103 103),(R u127 Z3061 127),(R Z4144 u117 117)⟩,⟨Z820,Z2117,Z3572,Z820⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1328 82),(R u78 Z2359 78),Z3917⟩,⟨Z518,Z1513,Z2682,Z4056⟩,⟨(R u78 Z720 78),Z1854,(R Z3122 u128 128),(R u78 Z720 78)⟩,⟨(R u82 Z906 82),(R (R Z2191 u47 47) u59 59),Z3620,(R u82 Z906 82)⟩⟩,⟨⟨Z309,(R Z1389 u95 95),(R u127 Z2418 127),Z3936⟩,⟨Z548,(R u78 Z1545 78),(R u63 (R u55 Z2811 55) 63),(R Z4103 u103 103)⟩,⟨(R Z771 u95 95),(R u55 Z1964 55),(R Z3229 u128 128),(R Z771 u95 95)⟩,⟨Z963,Z2233,Z3741,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1109 82),Z2271,Z3854⟩,⟨(R u1 Z411 1),Z1437,Z2488,(R Z3993 u103 103)⟩,⟨Z616,(R u98 Z1737 98),Z2991,Z4127⟩,⟨Z808,Z2057,Z3439,Z808⟩⟩,⟨⟨(R Z164 u2 2),Z1267,Z2327,Z3901⟩,⟨(R (R Z484 u2 2) u14 14),Z1480,Z2630,Z4040⟩,⟨Z656,(R u34 Z1812 34),Z3071,(R Z4153 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2137 34),Z3579,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),(R u78 Z2364 78),Z3923⟩,⟨Z528,(R u78 Z1529 78),Z2697,Z4063⟩,⟨Z724,(R u34 Z1916 34),(R (R Z3175 u117 117) u121 121),Z724⟩,⟨(R u82 Z912 82),Z2205,Z3641,(R u82 Z912 82)⟩⟩,⟨⟨Z331,Z1394,(R Z2430 u103 103),Z3965⟩,⟨Z555,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2823 55) 63),(R Z4107 u103 103)⟩,⟨(R Z776 u95 95),(R u55 Z1977 55),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R Z776 u95 95)⟩,⟨(R u18 Z983 18),Z2252,Z3760,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1126 u88 88),Z2276,Z3861⟩,⟨(R u1 Z424 1),Z1441,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3998⟩,⟨Z632,Z1746,Z3010,Z4134⟩,⟨Z812,Z2064,Z3463,Z812⟩⟩,⟨⟨Z185,(R Z1287 u121 121),Z2331,Z3907⟩,⟨(R u78 Z491 78),Z1493,(R Z2645 u119 119),(R Z4045 u117 117)⟩,⟨Z663,(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),(R Z4158 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),Z3595,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z1364 u31 31) u59 59),Z2369,(R Z3928 u103 103)⟩,⟨Z532,(R u78 Z1534 78),Z2753,Z4070⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1937 98),(R (R Z3200 u61 61) u64 64),(R (R Z750 u31 31) u47 47)⟩,⟨(R Z940 u23 23),Z2219,Z3716,(R Z940 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z1413,(R (R Z2459 u47 47) u64 64),Z3971⟩,⟨Z559,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u55 Z2869 55),(R Z4112 u103 103)⟩,⟨Z784,Z2016,Z3327,Z784⟩,⟨(R u82 Z1010 82),Z2256,Z3765,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z1052 87),Z2262,Z3830⟩,⟨Z386,Z1427,Z2470,Z3979⟩,⟨Z592,(R u34 (R u1 Z1666 1) 34),(R u57 Z2922 57),(R Z4119 u117 117)⟩,⟨Z795,Z2031,Z3341,Z795⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3873⟩,⟨(R u65 Z446 65),Z1446,(R u98 (R u82 Z2577 82) 98),Z4010⟩,⟨(R u78 Z646 78),Z1781,(R u127 Z3049 127),Z4140⟩,⟨(R u78 Z817 78),(R (R Z2114 u97 97) u121 121),Z3489,(R u78 Z817 78)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2356,(R Z3913 u117 117)⟩,⟨(R Z509 u66 66),(R Z1499 u95 95),Z2679,(R Z4053 u103 103)⟩,⟨(R u78 Z715 78),(R u98 Z1840 98),(R Z3118 u128 128),(R u78 Z715 78)⟩,⟨(R u82 Z901 82),(R u98 Z2163 98),Z3616,(R u82 Z901 82)⟩⟩,⟨⟨(R u78 Z293 78),Z1375,Z2376,Z3933⟩,⟨Z544,(R u78 Z1540 78),(R Z2802 u117 117),Z4077⟩,⟨Z763,(R u98 Z1949 98),(R Z3225 u128 128),Z763⟩,⟨(R u87 Z960 87),Z2229,Z3735,(R u87 Z960 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1089 18),Z2268,Z3840⟩,⟨(R Z403 u88 88),Z1432,(R Z2485 u128 128),Z3986⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),Z2965,Z4124⟩,⟨(R u78 Z805 78),Z2054,Z3417,(R u78 Z805 78)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1251 57),Z2324,Z3895⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),Z2594,Z4035⟩,⟨(R u78 Z651 78),(R (R Z1795 u97 97) u103 103),(R u127 Z3062 127),Z4146⟩,⟨Z821,(R u34 Z2122 34),Z3574,Z821⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2361,Z3919⟩,⟨Z519,Z1515,Z2690,Z4058⟩,⟨(R u78 Z721 78),Z1867,(R u127 Z3153 127),(R u78 Z721 78)⟩,⟨(R u82 Z907 82),(R (R Z2193 u47 47) u59 59),Z3632,(R u82 Z907 82)⟩⟩,⟨⟨Z315,(R Z1390 u95 95),(R u127 Z2420 127),Z3938⟩,⟨Z550,(R u78 Z1546 78),(R u63 (R u55 Z2814 55) 63),(R Z4104 u103 103)⟩,⟨(R Z773 u95 95),(R u55 Z1968 55),(R u127 Z3253 127),(R Z773 u95 95)⟩,⟨Z967,Z2240,Z3756,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1119 82),Z2272,Z3858⟩,⟨(R u1 Z414 1),Z1438,(R u57 Z2499 57),(R Z3994 u103 103)⟩,⟨Z617,(R u98 Z1739 98),Z3003,(R Z4128 u117 117)⟩,⟨Z809,(R Z2058 u103 103),Z3445,Z809⟩⟩,⟨⟨Z172,Z1273,Z2328,Z3902⟩,⟨(R u78 Z486 78),Z1481,(R Z2641 u119 119),Z4041⟩,⟨Z657,(R u34 Z1815 34),Z3087,Z4154⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2145 98),Z3589,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1337,(R u78 Z2365 78),Z3924⟩,⟨Z529,Z1530,Z2699,Z4064⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1922 34),Z3177,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z914 82),Z2211,Z3651,(R u82 Z914 82)⟩⟩,⟨⟨(R u87 Z332 87),Z1400,Z2435,Z3966⟩,⟨Z556,(R (R Z1630 u31 31) u64 64),Z2859,(R Z4108 u103 103)⟩,⟨Z777,(R Z1980 u47 47),Z3317,Z777⟩,⟨(R u82 Z998 82),Z2253,Z3762,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u87 Z1167 87),Z2281,Z3863⟩,⟨(R u65 Z434 65),Z1442,(R u34 (R u18 Z2551 18) 34),Z4000⟩,⟨Z633,Z1751,(R Z3012 u121 121),Z4135⟩,⟨Z813,(R u57 Z2076 57),Z3464,Z813⟩⟩,⟨⟨(R Z190 u66 66),Z1288,Z2332,Z3908⟩,⟨(R u78 Z497 78),(R Z1494 u95 95),(R Z2646 u119 119),Z4046⟩,⟨Z670,(R u98 Z1836 98),(R (R Z3096 u59 59) u64 64),(R Z4160 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),Z3596,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z276,(R (R Z1366 u31 31) u59 59),(R u78 Z2370 78),Z3929⟩,⟨Z539,Z1535,Z2776,Z4072⟩,⟨Z752,(R u98 Z1942 98),Z3208,Z752⟩,⟨(R u87 Z948 87),Z2220,Z3719,(R u87 Z948 87)⟩⟩,⟨⟨(R Z348 u103 103),Z1421,(R (R Z2460 u47 47) u64 64),Z3972⟩,⟨Z562,(R (R Z1655 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),(R Z4113 u103 103)⟩,⟨Z785,Z2019,Z3328,Z785⟩,⟨(R u82 Z1011 82),Z2257,Z3774,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u87 Z1063 87),Z2265,Z3833⟩,⟨Z388,Z1428,Z2479,Z3980⟩,⟨Z597,(R u34 (R u1 Z1668 1) 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4120⟩,⟨Z796,Z2051,Z3355,Z796⟩⟩,⟨⟨(R u65 Z125 65),Z1202,(R (R Z2302 u47 47) u61 61),Z3874⟩,⟨(R u65 Z447 65),Z1447,(R u98 (R u82 Z2583 82) 98),Z4014⟩,⟨(R u78 Z647 78),Z1782,(R u127 Z3050 127),Z4142⟩,⟨(R u78 Z818 78),(R (R Z2115 u97 97) u121 121),Z3496,(R u78 Z818 78)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),Z2357,Z3914⟩,⟨Z512,Z1500,Z2680,Z4054⟩,⟨(R u78 Z718 78),(R u98 Z1841 98),(R Z3119 u128 128),(R u78 Z718 78)⟩,⟨(R u82 Z902 82),Z2166,Z3618,(R u82 Z902 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R u127 Z2411 127),Z3934⟩,⟨Z545,Z1541,(R Z2804 u117 117),(R Z4079 u103 103)⟩,⟨Z765,(R u98 Z1950 98),(R Z3226 u128 128),Z765⟩,⟨(R u87 Z961 87),Z2230,Z3737,(R u87 Z961 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1107 82),Z2269,Z3841⟩,⟨(R Z404 u88 88),Z1433,(R Z2486 u128 128),Z3988⟩,⟨Z614,(R u98 Z1735 98),(R u57 Z2966 57),Z4125⟩,⟨(R u78 Z806 78),Z2055,Z3432,(R u78 Z806 78)⟩⟩,⟨⟨(R u65 Z129 65),Z1262,Z2325,Z3897⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),(R u55 Z2607 55),(R Z4038 u103 103)⟩,⟨(R u78 Z652 78),(R u34 Z1800 34),(R u127 Z3063 127),Z4150⟩,⟨Z822,(R u34 Z2125 34),Z3575,Z822⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),(R u78 Z2362 78),Z3920⟩,⟨Z522,Z1527,Z2691,(R Z4060 u117 117)⟩,⟨(R u78 Z722 78),Z1875,(R u127 Z3154 127),(R u78 Z722 78)⟩,⟨(R u82 Z909 82),(R (R Z2195 u47 47) u59 59),Z3637,(R u82 Z909 82)⟩⟩,⟨⟨(R Z323 u23 23),(R Z1392 u95 95),(R u127 Z2424 127),Z3939⟩,⟨Z551,Z1606,(R u63 (R u55 Z2817 55) 63),(R Z4105 u103 103)⟩,⟨(R Z774 u95 95),(R u55 Z1970 55),(R u127 Z3255 127),(R Z774 u95 95)⟩,⟨(R u18 Z971 18),Z2242,Z3758,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1120 82),Z2274,Z3859⟩,⟨(R u1 Z415 1),Z1439,Z2511,Z3996⟩,⟨Z618,(R u98 Z1742 98),Z3004,Z4131⟩,⟨Z810,(R Z2059 u103 103),Z3460,Z810⟩⟩,⟨⟨Z176,(R Z1285 u121 121),Z2329,Z3903⟩,⟨Z488,Z1482,(R Z2642 u119 119),Z4043⟩,⟨Z658,(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),Z4156⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2148 98),Z3591,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2367,Z3925⟩,⟨Z530,(R u78 Z1532 78),(R u55 Z2704 55),(R Z4067 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1932 98),(R (R Z3198 u61 61) u64 64),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2217,Z3670,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u87 Z334 87),Z1401,(R (R Z2456 u47 47) u64 64),(R Z3969 u103 103)⟩,⟨Z557,(R (R Z1631 u31 31) u64 64),(R u55 Z2865 55),(R (R Z4109 u103 103) u117 117)⟩,⟨Z782,Z2011,Z3318,Z782⟩,⟨(R u82 Z999 82),Z2254,Z3763,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2285,Z3864⟩,⟨(R u65 Z437 65),Z1443,(R u34 (R u18 Z2557 18) 34),Z4006⟩,⟨Z634,Z1763,(R Z3013 u121 121),(R Z4136 u117 117)⟩,⟨(R u78 Z814 78),Z2091,Z3465,(R u78 Z814 78)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1297 18),Z2337,Z3909⟩,⟨(R u78 Z498 78),(R Z1495 u95 95),Z2647,Z4048⟩,⟨(R u78 Z701 78),(R u98 Z1837 98),Z3106,(R Z4161 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),Z3613,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z1367 u31 31) u59 59),(R u78 Z2371 78),Z3930⟩,⟨Z541,(R u78 Z1536 78),Z2793,Z4073⟩,⟨Z754,(R u98 Z1943 98),Z3211,Z754⟩,⟨(R u87 Z949 87),Z2221,Z3722,(R u87 Z949 87)⟩⟩,⟨⟨Z363,Z1424,Z2462,Z3975⟩,⟨Z565,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4114⟩,⟨Z786,Z2020,Z3333,Z786⟩,⟨(R u82 Z1012 82),Z2258,Z3794,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1074 u117 117),Z2266,Z3835⟩,⟨(R Z400 u88 88),Z1429,(R Z2482 u128 128),Z3984⟩,⟨Z610,(R u34 (R u1 Z1669 1) 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4122⟩,⟨Z797,Z2052,Z3385,Z797⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2306,Z3875⟩,⟨(R u65 Z449 65),Z1453,(R u98 (R u82 Z2586 82) 98),Z4016⟩,⟨(R u78 Z648 78),Z1792,(R u127 Z3051 127),(R Z4143 u117 117)⟩,⟨(R u78 Z819 78),(R (R Z2116 u97 97) u121 121),Z3498,(R u78 Z819 78)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1325 82),Z2358,Z3916⟩,⟨Z513,Z1504,Z2681,Z4055⟩,⟨(R u78 Z719 78),Z1850,(R Z3120 u128 128),(R u78 Z719 78)⟩,⟨(R u82 Z903 82),Z2170,Z3619,(R u82 Z903 82)⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R u127 Z2414 127),(R Z3935 u117 117)⟩,⟨Z547,(R u78 Z1542 78),(R u63 (R u55 Z2808 55) 63),(R Z4093 u117 117)⟩,⟨Z768,(R u55 Z1961 55),(R Z3227 u128 128),Z768⟩,⟨(R u87 Z962 87),Z2231,Z3739,(R u87 Z962 87)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1108 82),Z2270,Z3849⟩,⟨(R Z405 u88 88),Z1436,(R Z2487 u128 128),Z3991⟩,⟨Z615,(R u98 Z1736 98),(R u57 Z2968 57),Z4126⟩,⟨(R u78 Z807 78),Z2056,Z3437,(R u78 Z807 78)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,Z2326,Z3899⟩,⟨Z459,Z1478,Z2629,Z4039⟩,⟨(R u78 Z654 78),(R u34 Z1811 34),(R Z3068 u121 121),Z4152⟩,⟨Z830,(R u34 Z2135 34),Z3578,Z830⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2363,Z3921⟩,⟨Z524,Z1528,Z2696,Z4061⟩,⟨(R u78 Z723 78),(R (R (R Z1901 u97 97) u103 103) u117 117),(R u127 Z3166 127),(R u78 Z723 78)⟩,⟨(R u82 Z910 82),(R (R Z2196 u47 47) u59 59),Z3639,(R u82 Z910 82)⟩⟩,⟨⟨Z328,(R Z1393 u95 95),(R u127 Z2427 127),Z3964⟩,⟨Z554,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2820 55) 63),(R Z4106 u103 103)⟩,⟨(R Z775 u95 95),(R u55 Z1974 55),(R u127 Z3258 127),(R Z775 u95 95)⟩,⟨(R u18 Z982 18),Z2250,Z3759,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1121 82),Z2275,Z3860⟩,⟨(R u1 Z417 1),Z1440,(R (R Z2538 u97 97) u121 121),Z3997⟩,⟨Z630,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3007,Z4132⟩,⟨Z811,(R Z2060 u103 103),Z3462,Z811⟩⟩,⟨⟨Z184,(R Z1286 u121 121),Z2330,(R Z3906 u103 103)⟩,⟨Z489,Z1491,(R Z2643 u119 119),Z4044⟩,⟨Z659,(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),Z4157⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3593,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),(R u78 Z2368 78),Z3926⟩,⟨Z531,Z1533,(R u55 Z2712 55),Z4069⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1936 98),(R (R Z3199 u61 61) u64 64),(R (R Z749 u31 31) u47 47)⟩,⟨Z917,Z2218,Z3684,Z917⟩⟩,⟨⟨(R u87 Z340 87),Z1404,(R (R Z2458 u47 47) u64 64),Z3970⟩,⟨Z558,Z1644,(R u55 Z2866 55),(R Z4110 u103 103)⟩,⟨Z783,Z2013,Z3321,Z783⟩,⟨(R u82 Z1000 82),Z2255,Z3764,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3866⟩,⟨(R u65 Z440 65),Z1444,(R u34 (R u18 Z2560 18) 34),(R Z4007 u117 117)⟩,⟨(R Z643 u14 14),Z1769,(R Z3015 u121 121),Z4137⟩,⟨(R u78 Z815 78),Z2103,Z3467,(R u78 Z815 78)⟩⟩,⟨⟨Z194,(R u18 Z1305 18),Z2341,Z3911⟩,⟨Z501,(R Z1496 u95 95),Z2670,Z4049⟩,⟨(R u78 Z704 78),(R u98 Z1838 98),Z3111,Z4164⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2158 98),Z3614,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u78 Z287 78),Z1369,(R u78 Z2374 78),Z3931⟩,⟨Z542,(R u78 Z1538 78),Z2794,(R Z4074 u117 117)⟩,⟨Z757,(R u98 Z1944 98),Z3212,Z757⟩,⟨(R u87 Z950 87),Z2222,Z3724,(R u87 Z950 87)⟩⟩,⟨⟨Z372,Z1425,Z2463,(R Z3976 u117 117)⟩,⟨Z588,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4115⟩,⟨Z787,Z2021,Z3337,Z787⟩,⟨Z1023,Z2259,Z3816,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
