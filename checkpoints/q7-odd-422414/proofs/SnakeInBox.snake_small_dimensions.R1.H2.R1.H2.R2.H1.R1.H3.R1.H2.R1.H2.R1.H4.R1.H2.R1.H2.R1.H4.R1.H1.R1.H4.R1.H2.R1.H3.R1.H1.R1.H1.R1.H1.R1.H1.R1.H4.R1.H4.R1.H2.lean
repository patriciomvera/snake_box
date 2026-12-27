import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342614) (lf 90119) (lf 90119)) (lf 1974449) (lf 8120901705) (lf 3326235)) (node (lf 82209907429036952849072136) (lf 12953526425) (lf 13208364209916567371846) (lf 3490135)) (node (lf 7969822190145161576596) (lf 696387) (lf 7449927759) (lf 3391869)) (node (lf 106113677861009) (lf 61028197556295) (lf 13872528070710125199448) (lf 737315))) (node (node (node (lf 79187223900077411688054791) (lf 16643981413) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 133603213631667) (lf 1558295504352788506) (lf 3309867)) (node (lf 12013707411) (lf 103366643826858) (lf 66527500755017) (lf 3490145)) (node (lf 102814874558603) (lf 13423403142) (lf 132506789224625) (lf 100065222246416)) (node (lf 15503646887) (lf 7583965261) (lf 14020102025498824900668) (lf 131953610063926))) (node (node (node (lf 1812062219) (lf 138555109113976) (lf 1812062219) (lf 1812062219)) (lf 1499191) (lf 121510263619740) (lf 3326269)) (node (lf 30238247673875) (lf 95509714816837451367415836) (lf 59930565173323) (lf 3441003)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 133605898215603) (lf 102264782405656)) (node (lf 58827831877675) (lf 63228026183699) (lf 1056893) (lf 12885450816))) (node (node (lf 85771571798154) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3162443)) (node (lf 1253401) (lf 96718788228421268288241712) (lf 68727060930605) (lf 3424627)) (node (lf 2214830097) (lf 5436448781) (lf 112434676543674628493180980) (lf 105563585773596)) (node (lf 11879669927) (lf 16443482325) (lf 3350935) (lf 16107044931)))) (node (node (node (node (lf 1138823) (lf 16912449622) (lf 1138823) (lf 1138823)) (lf 12953460881) (lf 136903762026649) (lf 3178789)) (node (lf 7674638256168252850312) (lf 1531963) (lf 13208364209366475784230) (lf 3359067)) (node (lf 32437539397651) (lf 1745097) (lf 62129856913457) (lf 3506557)) (node (lf 417827) (lf 12322920481182758551622) (lf 136905641238745) (lf 16241279011))) (node (node (node (lf 13355835527) (lf 133056342933606) (lf 13355835527) (lf 13355835527)) (lf 133053390700723) (lf 8389369947) (lf 3359031)) (node (lf 12013756563) (lf 1548349) (lf 13282196226605860028488) (lf 3309923)) (node (lf 1286173) (lf 7047028807) (lf 132506990543024) (lf 9664315408)) (node (lf 127005875298439) (lf 132505178546321) (lf 139104664527037) (lf 105565599039546))) (node (node (lf 5033385995) (lf 34638441930791) (lf 6241853473) (lf 3408193)) (node (lf 47832447000599) (lf 139101174472861) (lf 13355938164155175485482) (lf 3244397)) (node (lf 10805797007) (lf 58829174317131) (lf 1099011914909499570) (lf 10201251864)) (node (lf 12550758539) (lf 14228807826) (lf 8658034753) (lf 12885729344))) (node (node (lf 43431850270731) (lf 35737953558553) (lf 16242229475) (lf 3359055)) (node (lf 48932092911641) (lf 96718788228420168508112928) (lf 139104396091627) (lf 3178869)) (node (lf 4362346521) (lf 14832738507) (lf 139104664576213) (lf 10469720092)) (node (lf 96768433111182) (lf 1540279456911474758) (lf 3547567) (lf 704590)))) (node (node (node (node (lf 1105927) (lf 16107044954) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 136354006204568) (lf 3309861)) (node (lf 5570207763) (lf 11584834534455804051498) (lf 127558852821190) (lf 3490139)) (node (lf 50031738724379) (lf 47834058006599) (lf 62129454063665) (lf 3408255)) (node (lf 1368103) (lf 1712209) (lf 136905573990584) (lf 105565330604086))) (node (node (node (lf 7305658333200028598407) (lf 133056611369066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094074931) (lf 8389369941) (lf 3522871)) (node (lf 15944596496403) (lf 68723839311931) (lf 16712016103) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 7047159881) (lf 64329148424243) (lf 128652524994576)) (node (lf 1908903) (lf 50033618231379) (lf 139104597278908) (lf 12482986042))) (node (node (lf 11476787339) (lf 11437260579666835947542) (lf 1585317652275527712) (lf 3522881)) (node (lf 10268893331) (lf 138551351550108) (lf 129758144315562) (lf 3375473)) (node (lf 1269903) (lf 99740291179273090748661770) (lf 66528306159701) (lf 128653061865496)) (node (lf 128655344099466) (lf 5973385237) (lf 3162371) (lf 133053792796736))) (node (node (lf 9731956871) (lf 66524816023605) (lf 893029) (lf 3490127)) (node (lf 84628054252200188107194376) (lf 106115490054320) (lf 131957302051020) (lf 3252619)) (node (lf 10805813393) (lf 14027432077) (lf 138554908754132) (lf 133051376877596)) (node (lf 11409866894) (lf 1777753) (lf 3522833) (lf 15704342606)))) (node (node (node (node (lf 4764852231) (lf 15435874405) (lf 4764852231) (lf 4764852231)) (lf 92484965266054652776169490) (lf 50033349713947) (lf 3309863)) (node (lf 3422773267) (lf 103916399648939) (lf 127008761233574) (lf 3375457)) (node (lf 10537361555) (lf 47834057990151) (lf 111225898279995991730552880) (lf 3539327)) (node (lf 1499303) (lf 62127843434569) (lf 2072701) (lf 12214550582))) (node (node (node (lf 10268778631) (lf 136355548954736) (lf 10268778631) (lf 10268778631)) (lf 7852204085) (lf 8389369885) (lf 3473723)) (node (lf 86321931657363) (lf 68723839311917) (lf 16712016073) (lf 3309929)) (node (lf 121506572230797) (lf 14564270279) (lf 1666395641519685682) (lf 138548129792016)) (node (lf 1515657) (lf 63227623530515) (lf 909375) (lf 131953878499386))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 12987084339227268874272) (lf 3227973)) (node (lf 100615582834823) (lf 1432179870104240182) (lf 62129722712141) (lf 3482023)) (node (lf 18143888220177) (lf 5436448843) (lf 68727597867093) (lf 138548666662936)) (node (lf 4094042157) (lf 14295916693) (lf 3260675) (lf 704579))) (node (node (lf 1171591) (lf 136902151184567) (lf 57731273482279) (lf 3359063)) (node (lf 101715631349897) (lf 581699) (lf 7584211047) (lf 3506553)) (node (lf 12953329809) (lf 44535523139655) (lf 66528306077753) (lf 12482723875)) (node (lf 62125695672337) (lf 5973401625) (lf 3375385) (lf 16912449614))))) (node (node (node (node (node (lf 286727) (lf 16107044950) (lf 286727) (lf 286727)) (lf 12953460881) (lf 5973286937) (lf 3375389)) (node (lf 114910844559497) (lf 16711688377) (lf 13208364209916567371814) (lf 3539287)) (node (lf 7969822190145161576584) (lf 827469) (lf 1974385) (lf 3416479)) (node (lf 864779649611399312) (lf 43435743043599) (lf 13872528070710125199416) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 133602945163411) (lf 1810525) (lf 3162419)) (node (lf 10403111059) (lf 103366643826842) (lf 66528037642313) (lf 3514795)) (node (lf 12550627475) (lf 1646665) (lf 132506990739664) (lf 102264245534736)) (node (lf 12282290311) (lf 7583965257) (lf 14020102025498824769596) (lf 133053121708086))) (node (node (lf 2885804043) (lf 34638441930803) (lf 138553297895580) (lf 3309887)) (node (lf 47830433718291) (lf 106115557187741) (lf 13355938164705535475786) (lf 3457387)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 134156727894226) (lf 105563317338136)) (node (lf 58827831861259) (lf 102158438002440724053245970) (lf 8658067521) (lf 12885540928))) (node (node (lf 112159850864778) (lf 1515577) (lf 106994141370980030466244642) (lf 3342667)) (node (lf 31338296188951) (lf 96718788228421268288241696) (lf 68726792233005) (lf 3473779)) (node (lf 4362346525) (lf 7315628109) (lf 112434676557187076642734132) (lf 10469531676)) (node (lf 11879669903) (lf 48934106587207) (lf 3449251) (lf 16241279043)))) (node (node (node (node (lf 1204359) (lf 827482) (lf 1204359) (lf 1204359)) (lf 16174817457) (lf 136903761928345) (lf 3195173)) (node (lf 7674638256168252833928) (lf 33539064487963) (lf 128108608643239) (lf 3391835)) (node (lf 50029725442067) (lf 1745101) (lf 62129856716849) (lf 3539325)) (node (lf 811043) (lf 12322920481182758551566) (lf 136905641107641) (lf 16643981347))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 133053122240658) (lf 6241869853) (lf 3408183)) (node (lf 14161240211) (lf 35738222026805) (lf 136905372803303) (lf 3342691)) (node (lf 33537319477275) (lf 5973352521) (lf 132506722107568) (lf 9664380944)) (node (lf 1450151) (lf 131955422757064) (lf 139104127525053) (lf 12482797626))) (node (node (lf 5033517067) (lf 34638441930775) (lf 6241787937) (lf 3440961)) (node (lf 47832446984211) (lf 105565801365660) (lf 130307900334251) (lf 3309933)) (node (lf 1319067) (lf 58829979639883) (lf 133605831098546) (lf 10201284632)) (node (lf 15772115115) (lf 5973385299) (lf 1056881) (lf 126456722931776))) (node (node (lf 43431850270727) (lf 66524816023607) (lf 16242262243) (lf 3408207)) (node (lf 84628054144109948558278664) (lf 106115557171361) (lf 132507057873101) (lf 3277173)) (node (lf 4362346513) (lf 15906480331) (lf 139104933028053) (lf 126454307012636)) (node (lf 11812552870) (lf 1540279456911474710) (lf 3383707) (lf 737358)))) (node (node (node (node (lf 2617319431) (lf 16241279066) (lf 2617319431) (lf 2617319431)) (lf 32439284424723) (lf 136354006106264) (lf 3326245)) (node (lf 1812127763) (lf 11584834534455804051482) (lf 127558852821158) (lf 3539291)) (node (lf 50031738707987) (lf 56630151028807) (lf 111225898279995991999184976) (lf 3441023)) (node (lf 56628540137479) (lf 5436465229) (lf 1121530463204868280) (lf 12214362166))) (node (node (node (lf 13745036271623) (lf 136355146301546) (lf 13745036271623) (lf 13745036271623)) (lf 7852171315) (lf 6241820701) (lf 3359035)) (node (lf 29139004497941) (lf 68723570860061) (lf 136905372803273) (lf 3457383)) (node (lf 85837127663781805736280076) (lf 7047028745) (lf 63228563054643) (lf 131951059927056)) (node (lf 1515697) (lf 63227757764691) (lf 139104060407996) (lf 12483076154))) (node (node (lf 13624270987) (lf 11437260579666835849238) (lf 1585337443753328672) (lf 3547567)) (node (lf 100615582834835) (lf 4362592315) (lf 129207784521898) (lf 3408241)) (node (lf 1237135) (lf 99740291233316286277107722) (lf 66528306159669) (lf 131951596797976)) (node (lf 3288703019) (lf 7852499029) (lf 3187075) (lf 136352327729216))) (node (node (lf 9731956871) (lf 66524816023577) (lf 958565) (lf 3539279)) (node (lf 101715631349911) (lf 106115490054304) (lf 138554371817676) (lf 3375481)) (node (lf 12953329821) (lf 15906611405) (lf 138555110105300) (lf 136349911810076)) (node (lf 1450033) (lf 5973401685) (lf 3277077) (lf 16107044942)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3326247)) (node (lf 5570256915) (lf 103916399648923) (lf 1908841) (lf 3408225)) (node (lf 10537361547) (lf 56630151012359) (lf 111225898279994892218925104) (lf 83572547584016)) (node (lf 1368199) (lf 7583965263) (lf 68727329235005) (lf 12214640694))) (node (node (node (lf 10268844169) (lf 138554572243056) (lf 10268844169) (lf 10268844169)) (lf 4094074901) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 117108525703317) (lf 68723839311901) (lf 1925227) (lf 3342697)) (node (lf 121508719763613) (lf 15638012103) (lf 1666395090623021106) (lf 85772107743256)) (node (lf 1908921) (lf 63228026216531) (lf 210015311740990) (lf 133053390143546))) (node (node (lf 42333143965709) (lf 101167352135846) (lf 1859683) (lf 3293509)) (node (lf 12282159251) (lf 1581121) (lf 68726792478797) (lf 3506545)) (node (lf 35736342732825) (lf 6241755211) (lf 68727597867061) (lf 10469269532)) (node (lf 3288702989) (lf 14832836821) (lf 3285391) (lf 737347))) (node (node (lf 1187857) (lf 12416639129) (lf 61029942616135) (lf 3408215)) (node (lf 119309428072601) (lf 614467) (lf 7584211023) (lf 3187075)) (node (lf 88521223381137) (lf 61028331806795) (lf 66528305946681) (lf 12885426211)) (node (lf 62126769446929) (lf 66526426882073) (lf 3424537) (lf 737366))))) (node (node (node (node (node (lf 548871) (lf 16241279062) (lf 548871) (lf 548871)) (lf 16174817457) (lf 8120901657) (lf 3522845)) (node (lf 6493974569610265067656) (lf 136902151184537) (lf 13208337187768711561254) (lf 3211609)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 62129856946225) (lf 3441021)) (node (lf 319523) (lf 61028197556239) (lf 13872528070710125068344) (lf 15704342563))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 133603213598867) (lf 6241869909) (lf 3277107)) (node (lf 12013723795) (lf 103366643761306) (lf 13282160193960349040712) (lf 3539297)) (node (lf 12550627467) (lf 5436416071) (lf 132506990739632) (lf 105562780467216)) (node (lf 15503646887) (lf 7583965201) (lf 14020102025498287898684) (lf 136351656640566))) (node (node (lf 5033287691) (lf 31339772796967) (lf 138553297830044) (lf 3350935)) (node (lf 30238247673863) (lf 139101174472891) (lf 13355938164705535475754) (lf 3506539)) (node (lf 8117414157133615939724) (lf 1663051) (lf 134156727894194) (lf 10201096216)) (node (lf 10994520700901422022666) (lf 102158438020455122562727954) (lf 8658034801) (lf 12885606464))) (node (node (lf 112160656171146) (lf 35737953558581) (lf 133606435250403) (lf 3391821)) (node (lf 48932092846103) (lf 96718788228421268288176160) (lf 110016382146554406048989228) (lf 3506547)) (node (lf 35736342700049) (lf 100344827939109294114947084) (lf 139104933028083) (lf 10469621788)) (node (lf 11879637135) (lf 48934106587159) (lf 3482023) (lf 16643981379)))) (node (node (node (node (lf 1204363) (lf 15435874394) (lf 1204363) (lf 1204363)) (lf 16174686353) (lf 136354006204616) (lf 3227941)) (node (lf 1204243) (lf 33539064422427) (lf 128108608413863) (lf 3440987)) (node (lf 32437539397643) (lf 14228750536) (lf 62129722695729) (lf 3359103)) (node (lf 434221) (lf 12322920481182758518798) (lf 136905574121688) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 133053390676114) (lf 68725718605901) (lf 3424567)) (node (lf 14161436819) (lf 35738222026797) (lf 132506789404873) (lf 3359079)) (node (lf 51129505521691) (lf 7047094345) (lf 1990771) (lf 9664413712)) (node (lf 1515687) (lf 114912656949392) (lf 139104597410012) (lf 12482887738))) (node (node (lf 11476770955) (lf 34638307581975) (lf 5973352481) (lf 3473729)) (node (lf 47832446984199) (lf 138551351550138) (lf 129758144512202) (lf 3342701)) (node (lf 1319063) (lf 50033081278475) (lf 2007157) (lf 10201374744)) (node (lf 15771984011) (lf 7852433491) (lf 8657969217) (lf 128655746220096))) (node (node (lf 1215980696489771014) (lf 66524279136281) (lf 827491) (lf 3440975)) (node (lf 84628054252200188107210772) (lf 106115557105825) (lf 139104127639757) (lf 3309941)) (node (lf 10625612834976674545680) (lf 14832771277) (lf 138555110105330) (lf 128653330300956)) (node (lf 11812552846) (lf 1540279456911376406) (lf 3424519) (lf 827470)))) (node (node (node (node (lf 1543626759) (lf 16643981402) (lf 1543626759) (lf 1543626759)) (lf 63225878470707) (lf 51133398278219) (lf 3162407)) (node (lf 3422740499) (lf 11584834534455803985946) (lf 1044962122311188646) (lf 3244381)) (node (lf 50031738707979) (lf 56630687899719) (lf 111225898279995991999184944) (lf 3473791)) (node (lf 1324087979878400006) (lf 62127843434573) (lf 136904768684216) (lf 12214452278))) (node (node (node (lf 40133852274697) (lf 138554169589866) (lf 40133852274697) (lf 40133852274697)) (lf 4094107701) (lf 8389369933) (lf 3391803)) (node (lf 46731190542357) (lf 35738221977629) (lf 16712081641) (lf 3506535)) (node (lf 85837127663781805736230924) (lf 99135754527527676485877768) (lf 1666395641519816786) (lf 133050571571216)) (node (lf 1450121) (lf 63228026200147) (lf 1056879) (lf 126456320278586))) (node (node (lf 11476885643) (lf 11437260579116744491030) (lf 1585337443753263136) (lf 3178821)) (node (lf 10268893319) (lf 4362592311) (lf 1941613) (lf 3441009)) (node (lf 87971266216078) (lf 13691871370) (lf 68727329415253) (lf 133051108442136)) (node (lf 4094009387) (lf 14564368595) (lf 3195139) (lf 138551351017536))) (node (node (lf 1187983) (lf 12953526455) (lf 1892455) (lf 3162451)) (node (lf 119307817394327) (lf 106115489988768) (lf 138554573168844) (lf 3424633)) (node (lf 10805780625) (lf 14832738445) (lf 2039929) (lf 138548935098396)) (node (lf 35737416605713) (lf 5973401673) (lf 3162391) (lf 16241279054)))) (node (node (node (node (lf 4764917767) (lf 16107044965) (lf 4764917767) (lf 4764917767)) (lf 92487031319405306755432466) (lf 1558296054712647706) (lf 3162411)) (node (lf 10134659219) (lf 103916399583387) (lf 66528037642343) (lf 3440993)) (node (lf 12550643867) (lf 56630687883271) (lf 132507057856721) (lf 85771570872336)) (node (lf 1892519) (lf 5436465169) (lf 68726792364093) (lf 126456051843126))) (node (node (node (lf 110511187435657) (lf 136355683172466) (lf 110511187435657) (lf 110511187435657)) (lf 7852236853) (lf 139103053717661) (lf 3522875)) (node (lf 116558702747794) (lf 68723570810909) (lf 61030211084363) (lf 3359083)) (node (lf 121508719730829) (lf 14564335817) (lf 134706483716275) (lf 10200834072)) (node (lf 1908873) (lf 50033618214931) (lf 8658067577) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 101167352135830) (lf 63229100089443) (lf 3342661)) (node (lf 12282159239) (lf 35738222010417) (lf 68726792478765) (lf 3359091)) (node (lf 2214830105) (lf 7315497035) (lf 68727329169461) (lf 100066027552796)) (node (lf 7315267629) (lf 16443449557) (lf 3293443) (lf 15435874371))) (node (node (lf 44532435656719) (lf 16711622839) (lf 61029942616103) (lf 3424599)) (node (lf 6789122479188201341064) (lf 680003) (lf 7449960551) (lf 3219847)) (node (lf 106113677893785) (lf 61028331806791) (lf 70926621024313) (lf 639011)) (node (lf 1581233) (lf 8120901717) (lf 3522841) (lf 827478))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981398) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16174686353) (lf 103972048106303450790821912) (lf 3244321)) (node (lf 7674638256168252850316) (lf 16711622809) (lf 13208364209916567142438) (lf 3293529)) (node (lf 1269787) (lf 1679561) (lf 62129856913489) (lf 3473789)) (node (lf 352291) (lf 61028197523471) (lf 13872528070709319761976) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 102266796662930) (lf 6241869901) (lf 3309875)) (node (lf 14161207443) (lf 102816283967642) (lf 13282196222757368004680) (lf 3162467)) (node (lf 837755303000948874) (lf 5973286983) (lf 1085497268139327664) (lf 9664225296)) (node (lf 15503515783) (lf 132505178579089) (lf 139104664527069) (lf 138550679928886))) (node (node (lf 2885902347) (lf 31339772796951) (lf 6241853521) (lf 3375425)) (node (lf 47830433718279) (lf 139100906021021) (lf 13355938164705535279146) (lf 3539307)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 134156727763122) (lf 10201186328)) (node (lf 10994736873683535806474) (lf 16242082003) (lf 1056889) (lf 12885639232))) (node (node (lf 1171471) (lf 31339772813337) (lf 15705358563) (lf 3457357)) (node (lf 48932092846101) (lf 96718788228421268019740704) (lf 110016824868412175078228012) (lf 3539315)) (node (lf 2214797329) (lf 14027432139) (lf 136905641320661) (lf 10469687324)) (node (lf 11476983951) (lf 48934106488855) (lf 3514795) (lf 16912449603)))) (node (node (node (node (lf 9799024774) (lf 15704342618) (lf 9799024774) (lf 9799024774)) (lf 132504104607889) (lf 119311240331416) (lf 3260709)) (node (lf 3422724115) (lf 32439015923739) (lf 127008828350631) (lf 3473755)) (node (lf 50029725442059) (lf 1630279) (lf 62129722499121) (lf 3383707)) (node (lf 1315106070263595042) (lf 12322920480632667160590) (lf 136905574121656) (lf 102266795671606))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 3825639475) (lf 68725718605853) (lf 3506487)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 16175145191) (lf 3408231)) (node (lf 33537051025429) (lf 5436416009) (lf 64329148555347) (lf 126453501706256)) (node (lf 1368201) (lf 1728595) (lf 139104597409980) (lf 12482953274))) (node (node (lf 10403045515) (lf 11437260579666835947558) (lf 1585337443753328720) (lf 3506497)) (node (lf 10256632912558071889926) (lf 138551150198940) (lf 129758144512170) (lf 3285391)) (node (lf 1319055) (lf 58829174300683) (lf 68727597867123) (lf 126454038577176)) (node (lf 129205167022219) (lf 7852466261) (lf 1056833) (lf 131954281152576))) (node (node (lf 9731956875) (lf 35737953542169) (lf 860261) (lf 3457359)) (node (lf 84628054252200188107210760) (lf 106115288670369) (lf 139104396091597) (lf 3342709)) (node (lf 10805813401) (lf 15906513101) (lf 136355885498580) (lf 131951865233436)) (node (lf 11812520078) (lf 1540278906820018198) (lf 3211535) (lf 15435874382)))) (node (node (node (node (lf 2617368583) (lf 16912449626) (lf 2617368583) (lf 2617368583)) (lf 63225878437907) (lf 51133398212635) (lf 3211559)) (node (lf 5570224147) (lf 11584834533905444192282) (lf 127558852591782) (lf 3318163)) (node (lf 10404224881745549475850) (lf 56630687948871) (lf 111225898279995991998988336) (lf 3506559)) (node (lf 1324114368157466630) (lf 5436465225) (lf 1121530463204868280) (lf 12214517814))) (node (node (node (lf 84122371432583) (lf 133057014022256) (lf 84122371432583) (lf 84122371432583)) (lf 3825639445) (lf 6241755165) (lf 3440955)) (node (lf 10182981059645284720658) (lf 68723839311925) (lf 16175145161) (lf 3211625)) (node (lf 103914386186389) (lf 14027399367) (lf 1666395641519816754) (lf 136349106503696)) (node (lf 1908913) (lf 50033483997203) (lf 1056831) (lf 128655343566906))) (node (node (lf 13624369291) (lf 100617327796375) (lf 1585337443484827680) (lf 3195205)) (node (lf 12282175639) (lf 4228341815) (lf 68727060930667) (lf 3457393)) (node (lf 1318945) (lf 1679437) (lf 68727329415221) (lf 136349643374616)) (node (lf 7315234859) (lf 16443416787) (lf 3227907) (lf 639043))) (node (node (lf 1171595) (lf 106115288719513) (lf 57731273482311) (lf 3342675)) (node (lf 119307280507017) (lf 106115221553312) (lf 7584211051) (lf 3449251)) (node (lf 12953329817) (lf 15906480269) (lf 70926621122617) (lf 12214255651)) (node (lf 62126769446957) (lf 8120901719) (lf 3326231) (lf 16643981390)))) (node (node (node (node (lf 4765048839) (lf 16241279077) (lf 4765048839) (lf 4765048839)) (lf 102816619585683) (lf 1558296054712582170) (lf 3244331)) (node (lf 10403094675) (lf 102816351084699) (lf 62129454243913) (lf 3473761)) (node (lf 102814874558611) (lf 15436677319) (lf 132507057856689) (lf 9663963152)) (node (lf 12282290311) (lf 62127843434513) (lf 14020102025498824900700) (lf 128655075131446))) (node (node (node (lf 1138699) (lf 138554706460786) (lf 1138699) (lf 1138699)) (lf 7852171285) (lf 139103053652125) (lf 3277117)) (node (lf 1237015) (lf 68723570745373) (lf 61030211084331) (lf 3391851)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 134706483585203) (lf 100065759117336)) (node (lf 1400875) (lf 63227757748243) (lf 8658067569) (lf 138550948364346))) (node (node (lf 112709673787531) (lf 101167352037526) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 819738705199775878) (lf 35738222010401) (lf 68727060930637) (lf 3391859)) (node (lf 35736342732817) (lf 6241787981) (lf 112434528969722038816768052) (lf 102265050841116)) (node (lf 7315365933) (lf 14564368533) (lf 3326211) (lf 15704342595))) (node (node (lf 26939175837705) (lf 136901614297241) (lf 61029808365639) (lf 3473751)) (node (lf 7969714099905612644488) (lf 811075) (lf 7449960527) (lf 3375485)) (node (lf 106113677893777) (lf 61028331806735) (lf 66527500640313) (lf 704547)) (node (lf 1450129) (lf 5973385241) (lf 3244315) (lf 15435874390))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe22421c47109cd 0x1fdc422c39b09f6 0x13ec3f748479072 0xcf4186484989f2) (w 0x1ab638786ac9097 0x1d4a426c70f0c8d 0x1942427c839080a 0x1bdc37a46518bd2)) (q (w 0x1b52429c64b10a3 0x124236ac6f50dee 0x1bdc34e485588ca 0x115c42cc6f510af) (w 0x160242ec58510b7 0x1c342dd485f893a 0x1c3c37948618bd6 0x2196387869890c7))) (q (q (w 0x1a64433c70f0e19 0x21ae22b88698b76 0x1842319c70f0c65 0xc140c7865b0d2e) (w 0x1ace2f286b290db 0x6b412e486f8912 0x219e43386f290e3 0x217c27c88738b76)) (q (w 0x21de379858290eb 0x1b42431c8630c51 0x21ee38688798e1e 0x1be243ec8590b09) (w 0x1bc4364487f8bce 0x139e18284e70cb2 0x1dba364c1cb03e1 0x16ea440c8110856)))) (q (q (q (w 0x17a438c48838e2e 0x59c22b48858b76 0xb543c74887874a 0x13f4413488985a6) (w 0x5bc3b3488b89ee 0x10143fd87490856 0x55c22b845507ee 0x115c2bf8518911b)) (q (w 0x191c34c86d105ce 0x2246112800e911f 0x1824311c6fb0c45 0x93a10dc18f0436) (w 0xac4170489384d6 0x7b402984d085c3 0x225e3198646912b 0x149244cc4e90a45))) (q (q (w 0x694249489b8956 0x1f5416187be913b 0xb2416387a8913f 0x1c0c34d489f913e) (w 0xb1c15148a18e02 0x229603b800e9147 0xb92453c5eb0dfd 0x1a8c35048a985a6)) (q (w 0x1154456c64f1157 0x22c636c866e915f 0x18b2338c6a30ce1 0x1c0c32448b38bc6) (w 0x1c3c34448b58e02 0x18ea45bc6990d13 0x1c0c31a48b98bce 0x22e645c86908c6b))))) (q (q (q (q (w 0xb9245dc6890dfd 0x1b3c30748bd915e 0x2de05b818f0be6 0x16ea2f9c2cf05e5) (w 0x221431847138e26 0x22fe3878628910b 0x18ba43fc87f0b09 0x1bdc33e45e78bce)) (q (w 0x230e38786789183 0x19b243fc87f0d01 0x9ac40348c59182 0x982463c7c50f2e) (w 0xfdc3d248c9834a 0x230c34c48cb8f2e 0x233e3818700919b 0x1892468c1b70b1d))) (q (q (w 0x176e307821d0bb6 0x1f0a469c6550609 0x235e3e788d589f6 0x17860c785e10c25) (w 0x1642309c67907d9 0x6c42ca48d98aca 0x237616282a291b7 0x3a46fc8ad05c9)) (q (w 0x48c00748e18392 0x72c0f548e3824a 0x1f0c16a879491cb 0x23a60e584d091cf) (w 0x18aa475c20505e1 0x95414988ed8c6a 0x23c6450845891df 0x133a479c5650a89)))) (q (q (q (w 0x1c3c33448f588ca 0xe3447cc69911ef 0x23f6381868a91f7 0x15942c648ff8cf6) (w 0x200c25587fe9203 0x173c2e387d29207 0x6742578496920b 0x24262e387a4920f)) (q (w 0x125a485c6f70cd9 0x6940f8490d834a 0x20a41dd880c921f 0xac415787749223) (w 0xb94426870c9227 0x7240f8484d8b76 0x245e24e8486922b 0x24663f485010ffd))) (q (q (w 0x20ba48dc5c71055 0x7ba48ec4fd09f2 0x24860cc891f83fa 0x20e238bc6a30e2d) (w 0x972491c5cb0b8e 0xd042954925843e 0x179436b4927867a 0x24ae38786bc9253)) (q (w 0x212370c6f70dc1 0x1b72496c04d00a2 0x1354292492f8e1e 0x24ce1b784f29263) (w 0x6ec49ac52b0a4a 0x168c45a82e2926f 0x24ee381862a9273 0x1b7249ec2110541)))))) (q (q (q (q (q (w 0x216422c48a7914e 0x24fe379858688b3 0x1bd42d185e30e09 0x1c1637d85d08deb) (w 0x25060c780070c12 0x16124a1c49b0b05 0x10142c249458aa2 0x1b7e38186de928f)) (q (w 0x3f205ec3df0179 0x174400343df836a 0x36c00745d18ba6 0x131a4a4c0dd0ba7) (w 0x233c36946bd8d7a 0x1af62f586bc8da7 0x9524a5c54f0a71 0x161a4a6c29111da))) (q (q (w 0x7c2431c25310c6 0x9ac3ab494f83a2 0x225c14a495184d2 0x254e16782f0912f) (w 0xbca4aac2690f1d 0x17a431e495782e6 0x18f62a785a28bd3 0x11644a3c26d128d)) (q (w 0x15c2694459880a 0x14c269405780aa 0x21642c3495980a2 0x257627484ce92b7) (w 0x193243cc8790cd1 0x72c0f645e58bca 0x17962f286d692bf 0x1b5e2a682a90b61)))) (q (q (q (w 0x16b2476c8ed049d 0xf742b7496189d2 0x25962a685b092c7 0x7b24b3c6d90d85) (w 0x85414949698356 0x1afe38186be92d7 0x231c13681770e91 0x13542d9496d8482)) (q (w 0x25c62f4829092df 0x178e2f1862d049d 0x16ca316c4d50a45 0x1bec33a497387c2) (w 0x126c24046758caa 0x198637d866092eb 0x7ba4bbc54f0ff1 0x135c2d2497983e6))) (q (q (w 0x25f613687d292f7 0x1ac24bfc4d70a2d 0xacc3b049818dee 0x148c0db85289307) (w 0x1a2e49d868a930b 0x17ae2f586dd0a69 0x161236ec5710b19 0x6ec2c8493b87f6)) (q (w 0x7340f849878b1a 0x262e4b384c69313 0xc1400387050ca9 0x2c401a80330cab) (w 0x56407680ef016a 0xbd40d982f2816b 0x263622d85448e0b 0x16b24c7c22104c1))))) (q (q (q (q (w 0x4443b3499187ba 0x173c3ea49938ff6 0xce419049958b82 0x237e46f8452932f) (w 0x110e221830b0889 0x1b6a222c3a508ad 0x176c0c749998d46 0x266e110854a8bb7)) (q (w 0x219e2dd88670b09 0x21a4229499d8a9e 0x268647e8710933f 0x10a44d1c5bb0836) (w 0x1a2c12849a58b82 0xb5c1dd8215083a 0xd1c1a686548d17 0xcfc19b8496934f))) (q (q (w 0x170c15d82e29353 0x1e641dd87969357 0x26be1058524935b 0xe2c4d8c8f9089d) (w 0x130a4d9c4fb0736 0x14aa4dac4f709ae 0x233422b49b78956 0x6cc2ca49b987da)) (q (w 0x26f60be82f29377 0x26fe1de83b10ca9 0x7cc4e0c49b0a55 0x270e13982e70b0e) (w 0x106c36186d90d1d 0x161a361c34b0992 0x127442dc40510b6 0x271e214841e938b)))) (q (q (q (w 0x114a4b4c96903e1 0x1b924e4c41d116e 0x272e34885350d46 0xd442ef86450cc5) (w 0x26643504351800e 0x127c1d185128cc7 0x273644282509333 0xe224e7c17502a9)) (q (w 0x1a024e8c45711f2 0x1c542dd45e78bce 0x19be33786d90e2b 0x19f633e885708a5) (w 0x115a42bc39b0a25 0x82417b49d3872e 0x1aa4231848093ab 0x16ec38b868093af))) (q (q (w 0xc5c28083ed0e2f 0x276e38885ba93b3 0x184a4eec439133d 0x10a44cf46138e1e) (w 0x278616189bc93bf 0x16ec38087030e21 0xc12388c59f0e03 0x9d412f465d8cba)) (q (w 0x122412683ec93c7 0x1a8c38786b50cf2 0x18a2126c6a10d32 0x22d42d2462990ca) (w 0x113c450859e93cb 0x3240b489b893cf 0x1c34432844e93d3 0x1a0635186808e1b))))))) (q (q (q (q (q (q (w 0xa5c432c5e90e31 0x19444d549eb8b76 0x194c31849ed8d4a 0x32413689cc8c63) (w 0x27c60b4899e93df 0xbd24f9c2b30525 0x1c242d249f582e6 0x9524fbc6a10d46)) (q (w 0xb412f49f98c62 0x9f42ca49fb805e 0x27fe45b845493fb 0x1bb243dc87b0b75) (w 0xc142b0865b0d2e 0x280e24e84809403 0xfaa502c1b304bd 0x1652503c69d1182))) (q (q (w 0x12c42498a09835a 0x196632c83049417 0x2836249802f0641 0x12ac2c64a0f8922) (w 0x284e2b285ac9423 0x28562ca81b705ed 0x177424f869713ad 0xef400a8007137e)) (q (w 0xe341f483ed069a 0x1ad43348679108a 0x1a8434c86a30e1e 0x19a61cd8317089e) (w 0x113a33cc54d0b45 0x1c3e1f686a1919a 0x139a32dc65b0609 0xe9c29444e783ba)))) (q (q (q (w 0x1c3638685ba93af 0x285e1c588f908a9 0x115a33ac6750609 0x1a8c34848fb91f6) (w 0x1a8e43285ba8d23 0xd52432c9ed08a5 0x16626784cd00b2 0x1ac2351c6a30525)) (q (w 0xd1426646b19216 0x21a643484549217 0x26862dd89a10839 0x27b608e82c30545) (w 0xe2250cc49b0a49 0xc5c4224a1b862e 0x287e2558522943b 0xe32510c8fd0835))) (q (q (w 0x61c0e34a23861e 0x217e2e2885e838f 0x1582252c46f0949 0xbec1a9456188e6) (w 0x129e23784a686a7 0x158a254c46f0951 0x11cc2af456388e6 0x8760c4821c8abf)) (q (w 0x65210cc1890431 0x11c42724195830a 0xf1617e83c489cb 0x7121e1c2fd0785) (w 0x6140cb41c5830e 0x11860c58460832f 0x118a22fc18b08bd 0x171c4a344638316))))) (q (q (q (q (w 0x262603b8988928f 0xb82443c5cb110d 0xb5444942e185a6 0x25b64b688069127) (w 0x86a222c5cb0889 0x172c4d9421b8312 0xd4617d83509367 0x1162477c2d711dd)) (q (w 0xbec4d344598b8e 0x237e2e788de934f 0x27124dfc2fd137d 0xfe44f449c58b8e) (w 0x223e2e4888e93d3 0x1a2eec5dd000d 0x175400345df8bbe 0x175e2eb80068bab))) (q (q (w 0x82003c5d9000d 0x18240c740218bda 0x17b6305818e8bb3 0x63a304c60d031d) (w 0x18440c7460b8c1e 0xb6632182d8831f 0xcd2182c6570609 0x199c1b243358cbe)) (q (w 0xd9633283648c1b 0xd922ddc7190b75 0x1bdc2fd43658e06 0x8637b80208bf7) (w 0x183219ac6f70669 0x194c2f8460d8db2 0x17f632985fc8be3 0x1a9a302c6530c09)))) (q (q (q (w 0x1bec2fa460f8df6 0x184637d86148beb 0x175230ac6fb0c39 0x1bf42f645d58dfa) (w 0xc1637e83048bdb 0x18222ebc6f10bad 0x1bc432c46098de2 0x1e36780068c3b)) (q (w 0x1a1a305c6cf0c15 0x1a5c2ee46438d2e 0x194e34b865a8bbb 0x18022fbc6450bed) (w 0x191430d46018c8a 0x190632286408c37 0x11822efc6450bbd 0xbfc22f446185fe))) (q (q (w 0x118e17f846288bf 0x117a230c46d08c1 0x11b4231445f88da 0xb862e182e088c7) (w 0x277a322c5c71119 0x2b41e446578b82 0x13f41a58a1a8cb3 0x197e47e866a8cb7)) (q (w 0xb8a332c11113e5 0xd2c4d14667855e 0x1a5e195886c8d0f 0x145a353c8610c8d) (w 0x23141c746cf90f6 0x15141eb854a8db3 0x1bc647f842087af 0x178237bc11d0545)))))) (q (q (q (q (q (w 0xc4432a46fb8572 0x279417246558632 0x1c0e2ef86aa8dfb 0x22a238cc6a705cd) (w 0x214c2c3488d8c8e 0x7cc24d885385ce 0x151a4d1c5290a46 0x2c09349df875e)) (q (w 0x2636108898c824f 0x279611180db04b9 0x14ac26a81f30df9 0x1b3a37ec4ab0a46) (w 0x233c2d146cf89ae 0x1ac18d838c93e7 0xf044d3431b8a02 0x289632f841a9437))) (q (q (w 0x2182513c65105c5 0x48c1154a2989f6 0x1ad2515c2a50542 0xc5c240841b0d22) (w 0x1a9c1714a2d8696 0x27ce4f989da945f 0x106c29a84c10b3d 0x13f451644c1919e)) (q (w 0x28c606483ea945b 0x1612519c027001d 0xc444d346f58dea 0x1ae251bc319146b) (w 0x13a402c46b98ca6 0xb8c36b85849473 0x1a0c46186510de6 0x139432986ca9477)))) (q (q (q (w 0x17b435b84a489cb 0x17b6381845e894b 0xfa426189670cfd 0xeec1a5831708ba) (w 0x138426f886c8d97 0x28f626b85128e07 0x15ac51fc4f10b59 0x290e2558a0e9483)) (q (w 0x2132522c54d0b21 0x179428c4a478562 0x272c20d45e585ce 0x29261b484cc9397) (w 0xf0a525c16311bd 0xd9c4c243c38cea 0x1a1a33ac059099a 0xde4227468789fe))) (q (q (w 0x23f445583e90836 0x1c4c4ed88831182 0xfa41be844e949b 0x1a3447e88c10d36) (w 0x113c46683e8949f 0x293c20d837b0702 0x22ac2274a4d949a 0x13ec1cd870c949f)) (q (w 0x294e1dd8a4c94a3 0x295621e843f0619 0x103252bc34b13a1 0xf6c4c84a598616) (w 0xb8a52dc40d1323 0x135c2cf4a5d82d2 0x298616482f494bf 0x1492316c49b0c59))))) (q (q (q (q (w 0x14aa531c529067e 0x541c74a65841e 0x1332533c31907da 0x8e42b04a6988ca) (w 0xe22535c5810b0e 0x12221adc35f06b6 0x542ef4a6d832a 0x561c68389008a)) (q (w 0xfb404b83c50cee 0x91c10c43c587d2 0x29be0bf82f48cef 0x10ee30e86950875) (w 0x117a34ac2c912ad 0x83c17b49578d52 0x1141a94a7182fe 0x139a1a9c38d0712))) (q (q (w 0x1274289851906c6 0x139e2f086ba86c7 0x168c35dc8a108a5 0xb8c456845294e7) (w 0x289e51386a494eb 0x124252fc54f14bd 0xcec2494a778996 0xb14152433b8932)) (q (w 0x281e503845294f3 0x2262525c2af1495 0x18440ca497592ea 0x29f611582a694f7) (w 0x29fe19e83411131 0xfa2540c1210549 0x183c2304a83862e 0x1642568468950b)))) (q (q (q (w 0x96a543c4e91132 0x1b5c1714a898442 0x15342c746d790ce 0x233c17185a304c6) (w 0x1154352869b0ca2 0x71a37ec6fd0722 0x1bf2304c6090c3e 0xe6c434461f8956)) (q (w 0x234a545c4fb0dfb 0x145a1a9c3530cc2 0x27dc22a466190f2 0x2a3621c82b310f3) (w 0x982547c4ef0b59 0x2a4606e81a9045a 0x2a4e13183f10b21 0x2a5621883f3089d))) (q (q (w 0x2a5e2488339141d 0x2a6620584090619 0x212a54dc28505ed 0x1b72425c3db06da) (w 0x149254ec3090966 0xa1c2ca49bb9376 0xa161428594953f 0x22a2550c2b105c5)) (q (w 0x18540e24aa38562 0x126c2484aa58bb2 0x2aa610f8260954f 0x26ea555c4b113f9) (w 0x286a4ddc4e9096a 0xac446f4a1b876a 0x114c45b841e91bf 0x2abe1c8852a955b)))))))) (q (q (q (q (q (q (q (w 0x552558c02d132d 0x2ad605f8ab3820e 0x2a0a55bc0cb134d 0x140438b8ab98776) (w 0x2aee1c885288e2f 0x115255ec2b10c3d 0x22ac3624abf8cc6 0x2b0e11082a29583)) (q (w 0x261a51ec39b1479 0x19642a24ac58aca 0x13ac18646598a86 0x19e61548678958f) (w 0x28c2564c56b130d 0x29041864a3187f2 0xe940b084549483 0x2b3633185169597))) (q (q (w 0x296e2748a7f14b5 0xb9a2f5c45b0bd5 0x114a284c5870a12 0x7dc2f0485990b2) (w 0x2b462988250959f 0x157a569c22f0435 0xf3c56ac6530dda 0x16942cf83a1047a)) (q (w 0x2b6604c85d095af 0x13a453f89910619 0x2b6e0d9852a94ff 0xbda52cc30714b1) (w 0x12fc1484add82ee 0x26ba25fc2b10b4a 0x8941534adf895e 0x2b8e18783ec95c3)))) (q (q (q (w 0x862439c8730b0d 0x6fc26446258c4a 0xa8c33c854695cb 0x2b9e32986ec8cf3) (w 0x2ba6289866308ad 0x2b62575c3f708ad 0x70c2644ad98082 0x2bbe34086e495db)) (q (w 0x2a7a578c03301d5 0xc2c2784af38962 0x161c28882e695eb 0x22ac428864708ae) (w 0x1446441871310c2 0xfaa57bc6630a31 0xeec1f44af98776 0x2bf644882a295f7))) (q (q (w 0x2bfe20d88ff07dd 0x872580c8b90529 0x82c295421d8c46 0x2c16141858e9607) (w 0x2c1e1a58a250cb5 0x1a2a584c5e90529 0xa0c2ca468b8192 0x16b42c485229617)) (q (w 0x27dc2294b0d89de 0xf742b849f78872 0xe945668444961f 0x97c06d822c959b) (w 0x10e45394b1184b6 0xee4121821894e7 0x188c22f85350a6e 0x1c0c2f085d90d56))))) (q (q (q (q (w 0xafc15e82b30946 0x167c2c2858110be 0x16dc2a785a314be 0x1a6c4678699125e) (w 0x165210cc69d10a2 0x44420e43b98936 0xac053800e8c47 0x7bc0d3846690bf)) (q (w 0xb1c3ae4b138396 0x2c56214842b0f4e 0x2c5e3cf84ff0f29 0xa9246fc42911bd) (w 0x24405b4b198392 0x76c07383d1046e 0x22a40998131083a 0x1944302868905c6))) (q (q (w 0x24615786a50d32 0x219205bc119001d 0x9cc3d240e78872 0x21960e582a6846f) (w 0x25fa58dc6a705c1 0x46c05b497f89ee 0x2c760e782a6816f 0x29d6202827314e9)) (q (w 0xe6c39082070f41 0xb8c11c85a2963f 0x225c5514b21856e 0x10ac52548978562) (w 0xaac13782e29497 0x2184157888c9647 0x2c9621487a6911b 0x1e7c27d87a11132)))) (q (q (q (w 0x294c1a0833d09fe 0x1e8c2dc85b507e2 0xce4280879d10aa 0x294e1a084ff0f3e) (w 0x1e62593c39d0e41 0x294e3ca879714a6 0x1e5a594c42b1391 0x10a44d68795149a)) (q (w 0x2a9a526c5b90b6a 0xfc45264aa788b6 0x2582526c7990f46 0x12ac2c484691492) (w 0x22642748a7f14b6 0x162658b8a4d0f4e 0x150a524c5010f29 0x7aa526c3dd07aa))) (q (q (w 0x29243ce4b2b8362 0x14a40f088f49493 0x1264526830d09d6 0x294c2c48a4908ca) (w 0x13ec3ca4589962e 0x7ba2c4c5890f42 0x7842924b2d80e6 0x12ac2064b2f892e)) (q (w 0xdbc1b384d1165e 0x1e742c48a530616 0x2cbe27d87a10a02 0x122c598c07503dd) (w 0x14043ce84cd0a4a 0x2cce27d87a1040e 0x1e74599851d14ed 0x29de27d87a10a02)))))) (q (q (q (q (q (w 0x279c599c4290f31 0x135423287a30a9e 0x16d453b84d109a6 0x1346280879d0722) (w 0x132c4f3c07503d9 0x1e9425584910a4a 0xeb43d3820709a2 0x162442583f112c2)) (q (w 0x13ec3d085010f3a 0x294c597830d07ba 0x29de10381ec89a3 0xd540e68053075a) (w 0x13ec3d08b2f09a2 0xa92029c58914a6 0x14c3ca44d18396 0x16262328a4c80a7))) (q (q (w 0x1486245852103dd 0xf22029c053162d 0x7344b44b2f87aa 0x2cde214844e966b) (w 0x16cc3d34b398b6a 0x19441728aa30552 0x1e3c0b584570d4a 0x81447487210f22)) (q (w 0x212c1b383a703e6 0x13ac50f85250722 0x12ac2dc85b507e2 0x13ec3d085010f3a) (w 0x212e3ca84ff0f3e 0xeb459dc20703dd 0x287c26581f0967b 0x283c014802f167a)))) (q (q (q (w 0x294c255884b0642 0x1e7427f879f00a6 0x1e5427d87a10a02 0x212e08e82a4805f) (w 0xaec3c7875d0396 0x19441728aa30552 0xe740b584570d4a 0x81410387910e42)) (q (w 0x1e9c2958b3d83e6 0x16e42da83f11132 0x13ec3d084ff0f3e 0x6742494b3f8f2a) (w 0x7bc2478a0e9683 0x2cfc1d6820700ea 0x14043ce805314a6 0x123e3ca84fb0f42))) (q (q (w 0x7bc59fc029132d 0x1e9c2478b3d091a 0xc341ed83dd12c2 0x294c2dc85b507e2) (w 0x1e7427f879f00a6 0x1e5427d87a10a02 0x24fa017c02f14b2 0x22dc20d40539186)) (q (w 0x1b6455c448d88a6 0x1bc455c448f862e 0x23fc1f446d98776 0xdac1aa46f18842) (w 0x104a49fc4d3099e 0x29aa208c4110612 0xa0417b441395ce 0xa8a573c20914a7))))) (q (q (q (q (w 0x47c0a14b3d844a 0x5e417b4b43858e 0x2d1e0ce81ea968b 0x2d2615280a90541) (w 0x2c9e3ca8075164d 0x1c825a5c8ff0835 0x7c25a6c7a1073e 0x23c44bd4b4f8322)) (q (w 0x64443148f1874a 0x218e24884990936 0x3a5a8c257054d 0x89c2a54b53814a) (w 0xbbe177818296ab 0x97a53ec1c914f9 0x3ec1774b57834a 0x60e102818281f7))) (q (q (w 0xa4a177c1690e95 0xd0424b48ed91da 0x2d6e1d2872a96b3 0x16c42d783730881) (w 0x2d7e10a853896bb 0x14e25b0c3f10b19 0x8541274b638dbe 0x132435f86ae96cb)) (q (w 0xa424c46af8912 0x1b7c29d4b67804e 0x96c06e8b5296d3 0x101437a4b6b84be) (w 0xe444e046f58a9e 0x2db606a800e9383 0x249c5634b6f81a2 0x42c0588130958f)))) (q (q (q (w 0x2dce22e853696e3 0x1962291c4b30a45 0x261c5268b758aca 0xdac2694b778aca) (w 0xe6c394436b899e 0x2dee1cf851896f3 0x2ba62e5839b15d1 0x5060a082f705a1)) (q (w 0x19625bec6570f8d 0x13ec5744b7f949a 0x2e0621c845295d3 0x261a5c1c1b30b1d) (w 0x16fc2894b7f96fe 0x2e1e1cd838a970b 0x16ea42bc5cb10ad 0x21124b8c2b112e2))) (q (q (w 0x133c1a284d50cc2 0x19861cd85cb09a6 0x16dc21589ff083d 0x7142ee862093ff) (w 0x1cd410187d08c43 0x1ec416b87989713 0x197e32f838a9717 0x2e360e4807703d9)) (q (w 0x28ca5c7c8ab0dc9 0x28ce0f681eb009e 0xa92511c8f71445 0x2d245194b91824a) (w 0xf5c2b94b93854a 0x1e40074b958a8a 0x2e661f880fe972f 0x2e6e1a5839d13fd))))))) (q (q (q (q (q (q (w 0x19125cec077172d 0x5d439287c3073a 0xfdc3e24b9f82aa 0x2e8e0888b9a9743) (w 0x5bc0ba87610e4a 0x21642c24ba582ae 0x2e9e0b08b9a90b3 0x1ea25d4c39d142d)) (q (w 0x1e440d382d711c6 0xd2c50b4bab834a 0x285e2dc85b7073a 0x2eb60838b9b0f8d) (w 0xc40e488910cf1 0xeec18781f10fa2 0x1ea420d8389075e 0x1f143e38ba50696))) (q (q (w 0x1a2447b85b9175a 0x115434d88cf0d32 0x5d439287c3073a 0x5bc3b0843902ae) (w 0x88c2354ba58b6e 0x1e445ce849904c2 0x53c5d24bad85ae 0x6b414080f301f2)) (q (w 0x3e619d832081e7 0x113a5d2c4990052 0x1d8434c80b91732 0x285c1c5816111ee) (w 0xe743e384290696 0x16dc5ce80750e4a 0x1f0c03380f30b72 0x2e72079c1b90502)))) (q (q (q (w 0x7ba079c0f301a2 0x6b40798baf8366 0x2e7c5d0887c81e7 0x293c37c487d8b6e) (w 0x1f1c2c2839d0852 0x1f0c13185b71742 0x2e7e14080750e4a 0x23dc1c58a370719)) (q (w 0xe74214844f0d32 0x16dc5d087c50f8e 0x28de3bd87c90b72 0x28da5d8c4650931) (w 0x1f0c0338b9f0ab2 0x1d43928b9d011a 0xc5c3e24a378502 0xa1c3e94b9f8f96))) (q (q (w 0x124a51bc281146e 0x2ed60d68bb388ca 0xe241f483bd134d 0x1f2c18d83170942) (w 0x161c3e8849b176a 0x21f45d0854f0ab2 0x230c42882870fa6 0x115434c869d11ee)) (q (w 0x1d84392839d085e 0x5d43e287c30f8e 0x28dc0aa815702de 0x1f2413185b90b6e) (w 0xa0407987cd0ef6 0x1f1418b87c281e7 0x21f60d68bae8943 0x21f2079c0f302a2))))) (q (q (q (q (w 0x3ce07980d1173a 0x7aa51bc0ab0a8d 0x2ede0d98bb5835a 0xb5c3d48bb98396) (w 0x2eee140827b0f22 0x1f425dec30f0931 0x285c4734bbf8a96 0x10ac43e8bc180ce)) (q (w 0x5bc0ba87610e4a 0x9ec5dd87cd02ae 0x2e41154bc38502 0xb1c08e81430546) (w 0x2f16211842b0ec2 0x1f1433583bb1441 0x1c941a5839d0716 0x16e4033807511ce))) (q (q (w 0x1f445e1887d178a 0x2eec3e680f30faa 0x9ec3c882d70f52 0x10ac5e04a218502) (w 0x227c3b081611787 0x238c44887250546 0x1ea403c807700ea 0x21f45e2c79105ae)) (q (w 0x2eec3e687c71442 0x3ce14080f304f6 0x285a43ec9730add 0x1fe441a89738856) (w 0x285a510c8170eea 0x1d43cf872102d6 0x7ac0f781cb00ce 0xb4c3c781b3035a)))) (q (q (q (w 0x3cc16a87990f2a 0x55403a80629777 0x16cc0b7814506ee 0xa943d3875d0392) (w 0x108c58a84290856 0x9ec3c787991776 0x51607982d305aa 0x7245e3c1b303d9)) (q (w 0x3443c788a5001e 0xb4c0a280d701aa 0x2eea0a2c0f305aa 0x4743ae87990856) (w 0xb540a282d30f1e 0x21f42b64bbb81e6 0xe741d287f28adb 0x10a4215877490fb))) (q (q (w 0x2f2e0d181f09793 0x7ba5e6c27b1775 0x2de422b4bcf80f2 0x2ca25bcc5b7088a) (w 0x10143a54bd18b6e 0xe7447d4bd3902a 0x27125eac5b90b6e 0x1e425ebc167074a)) (q (w 0x2f6644487a905ae 0x1e7c3ca8a170e41 0x2f76215875e97b7 0x14925efc30f17a9) (w 0x31405a4be189d2 0x1784355846097c7 0x2f9e1a5838897cb 0x7ba5f4c34b0715)))))) (q (q (q (q (q (w 0xa7c0f84beb835a 0x2b042644bed84c2 0x16dc215834b08a6 0x269c1c54ac18b72) (w 0xb543cf4bef91ee 0x10e45ed4bf18f9a 0x2fce3ae87990f4e 0x285a5fac45d0d5d)) (q (w 0x2fde3e387d50852 0xe3a5fcc2d50f31 0x205a512c5b9144a 0x2fee5e487690872) (w 0x2ff63fb839d0e6d 0x114a4bbc9770fe9 0x19f457c4bff849a 0x300622e879c8cfb))) (q (q (w 0x192601c3170f39 0x196042808906e2 0x3f2503c5b7140d 0xe405ec103017a) (w 0xa740f44c0581aa 0x8043e741e985ea 0xd341a389be980f 0x2cbc36c8bbe9813)) (q (w 0x1f2c07981030696 0x1f0c3a187c50f9a 0xa7c14e82f50f8e 0xac0d38155020e) (w 0x7bc0e58b130046 0xa7603c800b03da 0x301236cc00b1809 0xa740fe874301e6)))) (q (q (q (w 0xbda14ec2d50016 0x2cbe1408b1383fa 0x2cbc3ab83f70e91 0x302e14182f6980b) (w 0x30166028c0d83fa 0x3cc607c0390205 0xfc4602874301aa 0x13c2079c2d5053a)) (q (w 0x2c7c4ff429d86e6 0x2f258fc34b1736 0x2fc40e581f10046 0x41c5dd800b163e) (w 0x58c3cc879502aa 0x1e406a875d0f22 0x2f60cd81ee8047 0x1cfc5dd8b130046))) (q (q (w 0x1e62011c07901e6 0x1d4390815f1786 0x238c0a28b130f22 0x34447081ec81e7) (w 0x11a258fc8e302aa 0x72c570893f168e 0x1dc45280f317e2 0x238c0a28b13163e)) (q (w 0xa9c05083de81e7 0x78c45280d1163f 0x7c20a2c8e3028a 0x34400781c90356) (w 0x1cfc079814502aa 0x3ce011875d11c6 0x3c0a2c1c912d1 0x48c0688154914b))))) (q (q (q (q (w 0x2c7a5e1c8a51737 0x286c29d4b1f83c6 0xc4418c87d10422 0xe3457082a708b6) (w 0x24bc0e5893f0716 0x285c34c8bf111ee 0x5841ce842b08aa 0x1f143e387c30e4a)) (q (w 0xbdc3b0877b0f92 0x2e7409180d1163e 0x2f0c033807700ea 0x286e2dc85b71776) (w 0x25ca5e1c161142d 0x1d443a5897382c2 0x1d1c03382a70396 0x301603a871b0246))) (q (q (w 0x301417a82991769 0x1dc00781fd05ee 0xb5450d873b0e86 0x5025dac02301e6) (w 0x18422181fd17d6 0x27405282a3058a 0x186006812302aa 0x5065da80231149)) (q (w 0x80c452cbeb05ed 0x2ed40a0806180c2 0x3cc16a8a1b0e86 0xb0c38240238046) (w 0x1cfc16a874301e7 0x2cdc5e241418046 0x123c47b87d10d32 0x1f2c1a5839d0cb6)))) (q (q (q (w 0x16dc3e287c70e4a 0x286e47380670b72 0x1e740b5831717a9 0x286c16a87210f2e) (w 0x7ac24b81cb17e2 0xbdc47381af037a 0x40458f83f1132e 0x2eec06880b901fa)) (q (w 0x8c08e80670282 0x286e5ce807500f2 0x55458fc14516d9 0x50450d811d1736) (w 0x12844dc40238046 0x21f424b81670f96 0x7fc10081b70e4a 0xeec5a5414187f2))) (q (q (w 0x5060a087c49437 0x26e259bc9ad140d 0x1c8443e84971806 0xfe40ff8201036e) (w 0xb540b487970f2a 0xb401581ef0282 0x2e740aa80bf01be 0x47401180e10b6e)) (q (w 0xbd40f182a49697 0x2d2e0798b4a96db 0x247a5dac1cb127d 0x2e740aa80df0056) (w 0x1e725ddc02301c2 0x1e525e2c7cb05aa 0xb543cb87990cb6 0x1a6447b8bc50282))))))))) (q (q (q (q (q (q (q (q (w 0x21f40db8455092e 0x2efa601c1670b6e 0x2b041d783bb08b6 0x1f1c3e183f9140e) (w 0x152c3d14bbf8f8a 0x2b041d789ad08b6 0x1e643ca83f9140e 0x2efe5df82d50f2e)) (q (w 0x1e5c3d183f9166d 0xfe41dd8a06966f 0xb543e287c70fa2 0xb543b04b37966e) (w 0x16dc0a04c058eba 0x10ac1008c028283 0x7bc0a082d50f32 0x2e740f881cb17e2))) (q (q (w 0xb540ff87209807 0x7bc6028c030282 0x2fc06f802d0056 0x3845dd8b9d02aa) (w 0x2f120a0cb4b0046 0x116c23281910912 0xc440e584d303e2 0xd141a589a717e2)) (q (w 0x1e8c34486ad083e 0x26b41de83b10d32 0xfe421589c908a6 0x1ddc2dc85b70f2a) (w 0x443c8815b0f36 0x8c47187970f32 0xd2c5564bbb820e 0x1f0c0ae83f90856)))) (q (q (q (w 0x1f1408380230b6e 0x300e5dd82d50f8e 0x5741fc842b17fd 0x2f1449f84a108b6) (w 0x2fc40e586c9034e 0x1f143e3800f1806 0x2e746028bbb05aa 0x2d2c01185b90b6e)) (q (w 0x7a25a5c141024a 0x544007819b03fa 0x15344ef41e9824a 0x2d2c0f481409777) (w 0x7a60d682f68283 0x1e645a5c2d50f8d 0x5745df842b17ff 0x1840a04bbf97e2))) (q (q (w 0x1845df8c0480c3 0x72c0df80bf0046 0x48c0aa80a5054e 0xb543d340618282) (w 0x228433c4bbf8faa 0x21f40b38b3708aa 0xb5439246798b6e 0x10a45a54c038e42)) (q (w 0x6742334b4b9666 0x8042a581ef1823 0x72c0b38679166e 0xfe43874679854e) (w 0x2cdc0b487c50942 0x2f1423383910a96 0x7bc0d7819d0112 0x2d2c33c8c0303fe))))) (q (q (q (q (w 0x1844f682c7177e 0x29415182a70396 0x16dc0aa80bf014e 0x1860a081230046) (w 0xb543cc8b1517b5 0x2fc4601816717ee 0x2fdc5e08bf88cf3 0x72c33c4b3782ce)) (q (w 0x48c01182a3054e 0x1d447380670282 0x2cda33cc59900c2 0x2efa59bc8e700ce) (w 0x50409186791146 0x2f0c2158c048cf3 0xa9c0e58bf117fe 0x239c03381410246))) (q (q (w 0x301403080751806 0x135447446798cf2 0xe2c15483450b4a 0x72c47b88cf054a) (w 0x11545f886990d36 0x16dc5df8429166e 0xe745ff80670b72 0x1d4601816711ce)) (q (w 0x125c51186989147 0x2d1c21581b708aa 0x11a41638c05033a 0x16dc0e5893f054a) (w 0x288e5ff800d0b72 0x108c2158b431809 0x228c5118bf11782 0x8945ff839d02ce)))) (q (q (q (w 0x239c60186790142 0x19c0a081230046 0xbd233cc06100ea 0x228e1628a7903c6) (w 0x2032473c12316d9 0xc3c18b8811120e 0x3241fc89b911e2 0x1e643fd8159073a)) (q (w 0x203c3f588170e5a 0x1fca511c5b70ed2 0xfe40dd88f1126a 0x59c2db8a170fd2) (w 0xc4418c8bee966f 0x114c5ea83b10d32 0x3241fc839d140e 0x20043f887851036))) (q (q (w 0x59c5108bf3166e 0x288604685b90b6e 0x26cc0dd89350e65 0x1ca4395834b07f2) (w 0x8c5118a210e62 0xaa4451807500ce 0x48c0e588e70586 0x78c33c82f70282)) (q (w 0x48c4518bfb00c2 0x50403088e70586 0x7a40f540238cf2 0x7f4011867900c3) (w 0x28dc59e40238cf2 0x16bc14e85b08283 0x7ac0e58934853b 0x10140b38acc8cf3)))))) (q (q (q (q (q (w 0x239e0cd8b2c9147 0xdbc19f851d0755 0x9401581ee8a3b 0x96c511cb531443) (w 0xdb42204a3784be 0x163a1b6c3e114aa 0xf7446d44418362 0xeb22b8c4410ae2)) (q (w 0xe6c22a4b378616 0x7bc02881d09687 0x6cc0d68bb71697 0x2f0624e851496db) (w 0x2f0e1f488c50711 0x19de11780950ced 0x16ca5edc2c505e1 0xe2a1b6c5af06da))) (q (q (w 0xd2c5f7c8830ce2 0x2fde03381ec97e7 0x2f6a5fcc4b515b5 0x13a42d74c138506) (w 0x305e1a5841e982b 0x215260cc3a90619 0x124a60dc3410672 0x6dc0f74c1d8962)) (q (w 0x12b41864c1f8926 0x108c2d94c2189d6 0x17042e388409847 0x173c1348718984b) (w 0x21bc38a4c2782d2 0xeec57f486f88ba 0xb5c1fc879695ff 0xbda614c2d70e7e)))) (q (q (q (w 0xfe43ab4c2b83ca 0x10143a44c2d87ee 0x30b66168807185f 0x7f4618c27505ed) (w 0xfe43e24c339852 0xb4c6198c358e86 0x14fc056822c9867 0x14fe1698c34845b)) (q (w 0x30d63a383f90fd1 0x1d5261bc3f90ea1 0x53c4904c3987f2 0x14fe29f8c331852) (w 0x97a028c05103d5 0x30ce06b8c298332 0x2c4a61dcbcd17b2 0x30ec61ecbcd02ee))) (q (q (w 0x225229fc53f0512 0x1440f74895839a 0xdde1bb806280a3 0x24d42c783dd158d) (w 0x6c40f743dd8b2a 0x12d449a4ac7836e 0x249606d89249877 0xa9261fc1251631)) (q (w 0x26e2620c2f103c2 0x23c43f94c43862e 0x31163f887f90e52 0x1cac40488f11005) (w 0xc5c4884c479002 0xfac1d7854b07da 0x230c6228c470192 0x24462db84530d32))))) (q (q (q (q (w 0x31161f885951859 0x1c6c3a988f10eb1 0x23c43d34c478ea2 0x24443cf87210f42) (w 0x16dc0d88c45188e 0x30440ce81b1126a 0x7b45fd81cb0532 0x5dc15482ed058a)) (q (w 0x31040ab817302f2 0x3c091892502aa 0x5541768b8c9223 0x244261fc125187e) (w 0x552488cc3f035a 0xd2c5fa4c3f91c6 0x1e543d1831717eb 0x1f0a620c5b90f2e))) (q (q (w 0xb5425087d117ea 0x6fc0e58bf11882 0x6ac0ce81ed178a 0x2ffc0c885b91122) (w 0x1abe2dc86ae97eb 0x196c1f484470835 0xd2c33886810d22 0x1f4c2118a12988f)) (q (w 0x135c24e8b070faa 0x135429287cf0736 0x1b1435a84c7090e 0x1f442a583af188e) (w 0x6c425086af08ba 0x1f140c885b9178a 0x6745ff87c30696 0x72c5f881e1037e)))) (q (q (q (w 0x1e8235ac925054e 0x2c1c1c8839b0a56 0x2f14620854b075e 0x1e5c3ca819d0362) (w 0x64435a82d5162a 0x7840df82a317fe 0x249415381cb17e2 0x2fd415381cb1822)) (q (w 0x52c488800f124a 0x6ac5c646b5987e 0x2d4a35ac1ad0d6a 0x244615182a50392) (w 0x2fd63cb82d50f89 0x30fe211896f0a2d 0x22f615781631179 0x3106183830b081d))) (q (q (w 0x30ba573c18115cd 0x170c5514c2f87ee 0x25fe2df897e9547 0x18f242bc4fb10ad) (w 0x16fc4bd463d8b7a 0x266627c899892f7 0x2e1a591c2d31645 0x172c5a14b8789f6)) (q (w 0x2dee27d8b7a9687 0x93252ec5cf14b9 0xbf41e1424d8b72 0x2a460058a908787) (w 0x28f256ac47315a9 0xb4c5254a3d8b96 0x225e16988969497 0x2e8a310c1870c41))))))) (q (q (q (q (q (q (w 0x171443a4ba382c2 0x26762de899c90eb 0x24e2528c5cb14a1 0x11c438149398b86) (w 0x29d62e38a748e07 0x123a566c5cb1599 0x170c590448f8a02 0x291e1698a469643)) (q (w 0x23c24b8c2d312e1 0x13f443748f18b96 0x228e2e388a290df 0x12fa613c2d5184d) (w 0x173c4f844bf85a6 0x268e2e489a293e3 0x270a51dc5c91475 0x13e41b149c38b92))) (q (q (w 0x2af61698abc86c7 0x19a2048c53f0121 0x172c4cc466989f2 0x2a562e08a949333) (w 0x27a20a0c2250281 0x171452f49e98b9e 0x28f627f8a3c94bf 0x29f244bc5c3112d)) (q (w 0x13fc3614a7d801a 0x2a362e08a8c8d87 0x29d2543c307150d 0x170c5234a7582d2) (w 0x25c62e18970948f 0x12fa37ac5bd0de9 0x17141b144bf8b6a 0x2af62e78abc86c7)))) (q (q (q (w 0x24230fc5cf0c3d 0x172c33440918222 0x2bec2a7887e8cd3 0x16dc0ab845690ff) (w 0x2f345894c478a7e 0xb245924c498e7e 0x1d7410182f50f32 0x31240b3815d0e42)) (q (w 0x1a64623844f08ae 0xa245ec853f0b6e 0x7f45ec4b2585ae 0xa245ec88a50512) (w 0x6ec0d684969893 0x1e5c18b879d061e 0x2c9447b85b9071a 0xeec5e84c4b85ae))) (q (q (w 0x2f6462582f6989b 0x3124144879500ce 0xa245ec81fd05ae 0x1ac18c838c9893) (w 0x29b43ce4c4b8b72 0x2724604841e94db 0x16dc3cc842b0222 0x1a243cd87770a7e)) (q (w 0x312c0b9875d02ae 0x2f6462481790e42 0x2c9447b82d70512 0x21542328a0c989f) (w 0x1e7c3d1846314da 0x1ab44618ba315f6 0x126c19181730eba 0xd4623869d066a))))) (q (q (q (q (w 0x185c2dc80150d56 0x312c5ea80690baa 0x2c9447b81790e42 0x26e406187770f26) (w 0x16dc29f8c4f0622 0x31240bb873f02ae 0x2e2c16b828917b2 0x77c43640358512)) (q (w 0xb5c01a87968647 0xcd622e8482806b 0xd616b80350f29 0x2d32093c009024d) (w 0xd230bc203040a 0x2b1c2954a0d8736 0x185c50687a114db 0xe4416b828917b2))) (q (q (w 0x2c9c16b8795006a 0x30c401ac2d7006a 0x185e2db89f685af 0x1ce200fc01f0329) (w 0x1d924fbc7f9073a 0x2b1a506c71d073a 0xe442958b25829e 0x2d2c0f542d785ae)) (q (w 0x2d361ce8724964f 0x1c945d1c075158d 0xb5c16987c3073a 0x68c0e6800e85af) (w 0x2f565ce81ef03da 0x7ba16bc2d7155d 0x1f1a557c0670322 0x124c3e584a110fe)))) (q (q (q (w 0x14943e987d50996 0x1f440dd827d17c2 0x98413182230f8a 0x14fc2db81eb16d6) (w 0xd406d800d05a6 0x311e1b383549863 0x30c601a81991861 0x7ba247c34b091d)) (q (w 0x312e01a8c498332 0x11742448191164d 0x19b44c08c310f9a 0xb5c03385b9071a) (w 0xa2462587c3062e 0x88c2a54c4f85a6 0xebc62787d118a3 0xe3433688c107d2))) (q (q (w 0x16e43e58467062e 0x30c416b80350a7e 0xb4c62587c300ce 0x88c235833a989f) (w 0x6945d682610642 0x2c1698c4b189e 0x1f14618803501b6 0x295c3e34bad85a6)) (q (w 0x16e42db815502ae 0x1f1a52bc2d30a7e 0xfb433f88b10cb6 0x14fc18b8a57017e) (w 0x1f2c5ea87cd05ae 0x3c02a87c5034a 0xd40f681ef0346 0x1f0c1698bad173a)))))) (q (q (q (q (q (w 0x248401a42d785a6 0xd252bc2d71243 0xbda5d6c2d704ea 0xc5c4164bd5829e) (w 0x2eb45ea4c318ff2 0x29ca16bc2d714ae 0x5cc1674a578b6e 0x2daa5d6c2f714e7)) (q (w 0x313e0d2805104fa 0x31221aec35d0cd1 0x221a334c9e5173a 0x88c13048878d32) (w 0x314e5ce822381b6 0x9f43344c5583de 0x2ae43e34669806a 0xc5c1c6866d1182))) (q (q (w 0x9f45884c578f8a 0x316601a82890cd2 0xb4c29f85b918ad 0x19c0d287cb18af) (w 0x1f0c03a8725073e 0xb4c3e787d1006a 0x312433482d718b2 0x53c4908669806a)) (q (w 0xd4334827905ee 0x2de443e873284f3 0x97a334c5b708ae 0x5743b049218882) (w 0x316602a8a3296f3 0xc5c24386b10719 0x6440d287cb093a 0x1ac601a82d30b72)))) (q (q (q (w 0x59c0dd8bdf1219 0x2f3462b87430f96 0x1ac462a8a370fa2 0x1f4c01a853f0f8a) (w 0xe7c03b806704f2 0x1f0c62580750e4a 0x278c16b82d30f9e 0x942e94279806a)) (q (w 0xd40f7805104f2 0xb5e0288a3684f3 0xc5c24e805307d9 0x16dc62140538b6e) (w 0x552358c39b0ba7 0x278e03b81ed00aa 0x9e601a819904f1 0x131248bc5b9122d))) (q (q (w 0x16e434c892b17ca 0x3c403f813497bf 0x206035808080ff 0x2c42273c4e7094d) (w 0x12ac2c74be58342 0x312e0d1800e9887 0x10ac5564c5596d6 0x315e16987c2955b)) (q (w 0xe6c62b82030e51 0x1bc262dc279074a 0xdac27a4c5d8776 0x3e424c4c5f899e) (w 0x31860d9827881f3 0x2fc3ea85651241 0x1b443e883ed12fe 0x19b447b83bb1182))))) (q (q (q (q (w 0x16e418b865b1786 0x7cc01a82d30a7e 0x24861a58c5b04f2 0x287457d835d0a2d) (w 0x1a7c47b88c31252 0x16e42db844f0d32 0x316c13c81f30a7e 0xb4c3e487c10ef6)) (q (w 0x1594468435d862e 0x7840e68b6a91a3 0x1984468846898c7 0x16e41ae84290faa) (w 0x1f34631831703e6 0x9e423a87c51242 0x1f1c62b82d3006a 0x2b8c486435d85a6))) (q (q (w 0x132436081b71182 0x16e41a580f908b6 0xd40d282790a7e 0x6fc16987cd0f8a) (w 0x1dc4c4890f0f86 0x2d5c5b580bf01ba 0x1f1c1ae87cb034a 0xb4c3e9803505a6)) (q (w 0xd7613c81fd18c2 0x1082330c1fd04f1 0x128448b46c18696 0x127428c86d10d5a) (w 0x2d5c12f87cb0322 0xd416985b90b6e 0x198462d827903e6 0x128613c81b306ba)))) (q (q (q (w 0xc3c1f688c3110d 0x7fc0db8725121a 0x1d0c05f82790a7e 0xd425087c501ae) (w 0x184c368403585a6 0x12743e18519062e 0x16e42db80350f96 0x316c13c81f30a7e)) (q (w 0x12843e2835d017e 0x153c404403585a6 0xc5c3fa435d900a 0x7f401a44a19052) (w 0x11ac07c403584f2 0x9e401a8c068a7f 0xd2c264403585a6 0x184e1ce85d285a7))) (q (q (w 0xd2330c5b71559 0x2e4a01ac27903fa 0xe7442d42798396 0x132c292485b8b6e) (w 0x245e1108b94910f 0x2172490c3bb0a69 0xe7c3fa4aad9576 0x7545524abb8e6a)) (q (w 0x18fe305863e83ab 0x2b8e3d1854f0f49 0x301e14181fd05e1 0x2b2a310c1d30c41) (w 0x1b4c4bf4acb8b6e 0x88415046d392f6 0x2a24015825c98af 0x2b3c32e4c5b8442)))))))) (q (q (q (q (q (q (q (w 0x15b62b685ae98c3 0x15ba1e0c3c10ba1 0x2bd614e856d15ea 0x1014631c3a510b9) (w 0xcf42ca4c658b6e 0xeec516433f867e 0x319e0d2825a945b 0x18f2634c1a101f1)) (q (w 0x2eec2d148a7914e 0x1bfc635c41d1777 0x31b644188610d22 0xf12637c1fd168d) (w 0x2c3c2ca43c5862e 0x2c3e14184b10b1e 0x942637c1cb18dd 0x8c3a04c71842a))) (q (q (w 0x13ec3a34c73806a 0x31de13d8c2898eb 0x149429584ef0759 0x28b622e8a2c98f3) (w 0x163a63dc5a9135d 0x123c3d74c7d8aca 0x1edc3dd87b50f62 0x31fe54c8596891f)) (q (w 0x31e2254c6b90951 0x23ac63d8597124e 0x302c0bc84b50416 0x13f436545978416) (w 0x165e14185968d73 0x7aa150c2c50541 0x1142365c191037e 0x3241fc8af9119a)))) (q (q (q (w 0x31e62e3886888a3 0x31ee2e38405133d 0x32060b0815d0e35 0x2d92641c5c710d5) (w 0x13fc5f34b65806a 0x1e7c5f4879497cf 0xd42df8714990b 0x32260bc82f4990f)) (q (w 0x2632351c0350d45 0x160c44984830a9a 0x263642888b31302 0x2c2a645c21304a9) (w 0x135447a4b0b8962 0x2d7e1dd8b5e991b 0x18c42c1847916c9 0xd443085bb0de6))) (q (q (w 0xc5c1a5882488f3 0x2c6a647c38d0716 0x9ac38c4b1b8b86 0x324e10182f49923) (w 0x325601a80230f59 0x315264bc2210a8d 0x326e5c68c99924a 0xe3253bc07514ed)) (q (w 0x107a64ec3170a02 0x3540aa4b019602 0x194a650c079193f 0xadc37d4ca38862) (w 0x14541d083228df7 0x100432943238a32 0x2b3c3774ca587fa 0x160c1fe823d0ac2))))) (q (q (q (q (w 0x3292653c2e30b0e 0x24a42898c8309b2 0x8e456a45138e2a 0x10d4218865c994b) (w 0x274e20089d28863 0xb8a651c4351945 0x6dc44e4ca9918e 0x2d9400d81969957)) (q (w 0x3a656c8bf18e2 0x11943ff411f823e 0x280c00f8482995f 0x18440cb401f893a) (w 0x32c600d85d91407 0x18c41718b650556 0x8542dd89cd0ca2 0x32d60e681ec9967))) (q (q (w 0x1b3a65bc9670989 0x10e43b346cf89ee 0x32e615482c312f6 0x1ad265dc15d0c2d) (w 0x67460e4cbd83ce 0x16ea65fc465183b 0x7cc1704b099612 0x1c2c19b86510a56)) (q (w 0xc3461085a110aa 0x13ac2a283d70a9a 0x170c47a846509aa 0x126c498470b8562) (w 0x177430c8cac91eb 0x79c0aa4619808e 0x200c49c870b02ae 0x29c27d842901f2)))) (q (q (q (w 0xf2405587e90016 0xf5c2a587fb0a9a 0xd448c84650a8a 0x2a5c2ca40ab8562) (w 0x140427d84651206 0x98c46387e91232 0x1862055c7c50156 0xa4c14880930036)) (q (w 0x22fc3198c7116ca 0x85401a82e30c8e 0x10a430f88028c33 0x231c3f487fb09f6) (w 0xd43bf87d90c32 0x1f1415885c30f2e 0x22cc5b2470b88ea 0x7bc14881910c6e))) (q (q (w 0x29dc03a8207037e 0x13ec0b588030e56 0x85415880350fd2 0x13ac44d4931900a) (w 0x1cac2ca82071532 0x13ec0b588031206 0x231c13487490fd2 0x11d4385893104c6)) (q (w 0x200405588051232 0x1fa2055c7c50f2e 0x2ae055870b89fe 0x217a481c1fb16f5) (w 0x119c0f78155112a 0x1cac2a2854700ea 0x5ac083854d09aa 0x31b42d185a502ae)))))) (q (q (q (q (q (w 0x1bfc0f9842905c6 0x218458d87fb0c8e 0x1f1415885c3006a 0x120242fc7af0156) (w 0x126c4d2844f06f2 0x163c22d83af07e2 0x15342a285470b22 0x1bfc35984290b46)) (q (w 0x218438a87e90d32 0x217c13188c70ff6 0xac42e180350ffe 0x217e3d780ab0f8a) (w 0x55244ac5c3145d 0xf22498c0d10232 0x2eea49cc54b07ae 0x10a443089a50dfe))) (q (q (w 0x24e423288010696 0x1cac3b380751262 0x5ac0b187491637 0xd444a815702d2) (w 0x1fec3f482b10b86 0x187c37e8802912b 0x10a415885c3006a 0x5ac0b18b1a8dfb)) (q (w 0x9a43a486fd02ae 0x1fec3f48895118e 0x170c3cb803510be 0x1ebc05587c50562) (w 0x217e1ce88688dfb 0x291c0df81f303d9 0xe74395489592e2 0x1fec03a842910d2)))) (q (q (q (w 0x170c01a88950fd2 0x1e5c40282150f8a 0x1d44b44b1b8f5e 0x25c40df816b0e56) (w 0x2c6c3d78797042a 0x95258dc8050f8a 0x5540f880bf0322 0x2ac37e8b1a96f7)) (q (w 0x140430c40ab8f5e 0x1bf627d87e88c33 0x246430f8b1b9006 0xac401a87fb0852) (w 0x233c47e8c6a9777 0x5f60be8a529843 0x63a5a5cb4b168d 0x5f41674c6b9946))) (q (q (w 0x7f40be4ca385ea 0x6fc0c8894c82fb 0x253601a81ed03de 0x1d22656c2cf05e9) (w 0x21a2660c76702fa 0x33161d28cc38872 0x331e4038c2d1905 0x3312631cc2d18c5)) (q (w 0x7f40554cc58b7e 0x6b416788ea9993 0x200c0b9814f03de 0x132c5ca4ccb8dfa) (w 0x2db45db81bb135e 0x200c66582f70506 0x26be05585990dfa 0x22cc22980e516c9))))) (q (q (q (q (w 0xa4431d86371156 0x7bc4a681bf0322 0x10e4159814f03da 0x5cc0bb87670e92) (w 0x333610a85b5006a 0xc82667c5991945 0x14ac2658495066e 0x6b45db81bb15be)) (q (w 0x13fc27d88011006 0x125603c87e91232 0x201466682f717d6 0x2ac3cb87af135e) (w 0x217c3f449af9992 0x2fae1ce8cc690bf 0x1d4666c72b0fd2 0xd40d6828303de))) (q (q (w 0x10e442f4cd185ee 0x5cc39587670b82 0x217e3d7803502f2 0x33443d74ccf999e) (w 0x33244d78ccf10be 0x55c65149af8156 0x333e0b3872a9947 0xbdc0d681ef00ea)) (q (w 0x1caa668c74902ae 0x328c6684cd380ea 0x2ac4d78cc90b32 0x6fc64688008157) (w 0x233c14884bf0b4a 0xb8c32386490c66 0xd45dd8919118e 0x10a43e282b10b86)))) (q (q (q (w 0x89a25fc2110ff6 0x1d2439580751262 0x58c0b4816b0ece 0x2ac25f81570f8a) (w 0x12fe05582290f5e 0x168c19583cf080d 0xd2c21486570716 0x22543f487fb00ce)) (q (w 0x63c30a8643038e 0xb8c13582650bb2 0x11c46786510ce2 0x16ec4b8888303a6) (w 0x1ff452386a313b6 0x170c10880350efe 0x1f143cb80e10562 0x9a43538a5c8c87))) (q (q (w 0x1e5c01a86430e92 0x2ac3e282b10b86 0x2dea321c4bf0f5e 0x25c40838631037e) (w 0x170c01a86a30b76 0x5ac39580750562 0x2ac10887970f5e 0x190c0ab84bf0f8a)) (q (w 0x190e1018a6e897f 0x55403a84951999 0x302c05280a905ee 0x5cc0be822703fa) (w 0x12fc05587af006a 0x225616787048d4f 0x2a417b849502a9 0x8141138ccb014a))))))) (q (q (q (q (q (q (w 0x2ac2cc86fd1006 0x217c25f4495897e 0x12fc2cc8895092a 0x58466044958d4e) (w 0x55403a872b02ce 0x55c11380a50152 0x29605584bf092a 0x13e44008bb30ffd)) (q (w 0x6dc0d5880309ee 0x22bc17340ab8402 0x16cc5318a54892b 0x13f40ce87fe897f) (w 0x1a9e2748801164e 0x324440344bf897e 0xd40db81b318fa 0x217e0f985cf1012))) (q (q (w 0x1f1405287970f5e 0x22be01a8860912b 0x1a9c29284af1231 0x13b459349af9636) (w 0x261c63e8a990362 0xe846304a47850e 0x277e2b289de94df 0x219a42fc0ab10bd)) (q (w 0x13f44004b7b985a 0x1ffc27c880317c2 0x1ffa5ddc19d0362 0x10ac3114c8d89f2) (w 0x13e465788009947 0xf342b14caf89ee 0x332630885d89983 0x165439583f10889)))) (q (q (q (w 0x8040db81ff1006 0x333610088029997 0x1a9c58d4cd189f6 0x12d42924cd58b5a) (w 0x12fe25f85a919af 0x200266cc4fd0ffd 0x115266dc4e90e16 0x32c46384cdd884e)) (q (w 0xab410a80351126 0x201c46384790556 0x18c43e2877f0ffa 0x276c36f85370b76) (w 0x1e5c4028215006a 0x12d454c859488f3 0x117a658c28709de 0x13dc27c8acf0d56))) (q (q (w 0x1b2c1484cdf9006 0x51c0bd837699c3 0x3405480a10286 0x16cc29e822d16aa) (w 0x200a0a3c2290b62 0x8b62d984fb19b6 0x85440280ab1129 0x284a1bbc7af0f2e)) (q (w 0x16ea44ac565148e 0x2944048035135e 0xdde1bb8a138f5e 0x7cc523c895118d) (w 0xddc32882e505c6 0x1f140528809006a 0x1ebc3cb8215100a 0x217c4d788ae86ef))))) (q (q (q (q (w 0x1d2413482e30c8e 0xd410a880506ee 0x29440487970f5e 0x33443f443778f8a) (w 0x22a442fc6510b76 0xb8a457c03503e6 0xd42dd8651148e 0x1ebc3e288af135e)) (q (w 0x1fa2523c0a51012 0x18663bf87d90c32 0xa440df8bbb03d5 0x337c29b4bbb806a) (w 0xb9466a854d097e 0x18dc31986e10c8e 0x186446382651776 0x202401a877f0ffa))) (q (q (w 0x2943e28377115e 0x1e5c52388050f5e 0x95400e838e897f 0x1fa403381910696) (w 0x17440e381ed03d6 0x6fc0e985d90c2a 0x44c171829104ca 0x18c42f48671022a)) (q (w 0x213444186a30ca2 0x1fec45784bf0b76 0xd43bf87fd0fb2 0xddc3e287970f5e) (w 0x2ac30c8804838f 0x9a417186510b76 0x1f143cb81c70e92 0x194450987af006a)))) (q (q (q (w 0x71c3a4826905c6 0x1f143cb87af006a 0x71e0b487488157 0x5ac1bbc1ff0e55) (w 0x186605f8154897f 0x231c14a8ab504a5 0x284c44a86310bd2 0x6440f681bf006a)) (q (w 0x1cac03a815703de 0x173c05584bf02d6 0x1e5c05288090f8a 0x173c05581c70f5e) (w 0x69c48c48af8f8a 0x18d408d89db001e 0x6fc05f829102aa 0x24c40f681ef129a))) (q (q (w 0x201410a81c7006a 0x1cac03a84bf115e 0x1ebc055815702d6 0x2ae3e285cf0f2e) (w 0x22ac17382631995 0x32444418651100e 0xd40f98cd10b76 0x1ebc3e285cf0f2e)) (q (w 0xe4c66e48af8fd2 0xff42f0865d129b 0x220c43388ab0802 0x1f6444a8807118e) (w 0x173c01a877f0ffa 0x1ebc3e282ab055a 0x16c4116854d0ff6 0x1fa405582a9115e)))))) (q (q (q (q (q (w 0x32ca44ac0a51012 0xe2428b847705ba 0x2d0c1cd8857082a 0x32c429b85391006) (w 0x1b7c33888ab1252 0x8544ed88830e2a 0x8b444a880508f2 0x16c42d9854d09aa)) (q (w 0x1dfc3fe87fb0fd2 0x2944048797006a 0x2ac15682a90b9e 0xb9a23bc7c50f5e) (w 0x173c01a81f310be 0x201a23cc74904d2 0x16c42a6856516f6 0x20243d78035135e))) (q (q (w 0x8b43f4485f814a 0xaa40528809045b 0x4544f548958156 0x17440f587fb037e) (w 0x3145b281910bb2 0x16ec4e686310182 0xd43bf87fd0fb2 0x201444a821504d2)) (q (w 0x1d24134847910be 0xaa42e7879708ee 0x1f1405582ab055a 0x132c60844778f5e) (w 0x22145b244799272 0x7b40c88479100a 0x24c411685b303de 0x20243cb8035028e)))) (q (q (q (w 0x12fc0e387af014a 0x5ac16f872b00ea 0x2ac154847702ae 0x25aa055c7c50b9e) (w 0xd1c1e14147806a 0xf2c1958213038f 0x51c149841f08aa 0x264c2158a4b1946)) (q (w 0x1a2445587e90ff6 0x22a4323864f0c66 0xabc3cb80350ffa 0x1f143d780ab0ece) (w 0x58c3e285cf03e6 0x8b605587670f8a 0x22fc3198ce116c9 0x16c2195c215006a))) (q (q (w 0xf2c0e343c38aca 0x107c22989d30426 0xcac45582931946 0x191c32786330d12) (w 0x1ff440388c705c6 0x10ac1578797006a 0x71e3e281630b9e 0x2a2a109c0ab0595)) (q (w 0x1a8a195c5cf006a 0x16cc402821519b6 0x200c0e382130786 0x10ac2e781630656) (w 0x8b43f487fb1326 0x1ebc0558767055e 0x1f1405288090f2e 0x84e0df89e68157))))) (q (q (q (q (w 0x173c0b5839d0929 0xdde0f98377045b 0x224c20f828f098d 0x1c54459869112ce) (w 0x13fc1a587131106 0x13a459388010322 0x1ebc01a8a6309aa 0x4e430c825288ef)) (q (w 0xf40f780850322 0x5bc0b5872b00ea 0x1c4c6168c791166 0x200c27d8a510736) (w 0xd452a837708ee 0x201c2e787af0846 0x81c116872a8273 0xcac40181c703e6))) (q (q (w 0x4e43b3899302c6 0x20243cb8035118e 0x2ac21187c5014a 0x4e63d787fb0fd2) (w 0x7fc395816b10d1 0x80440184fb0736 0x71e01a85cf0846 0x249c53185a70b19)) (q (w 0xa1c19f422d8966 0x1d2403a803d0112 0x55c0b581690e56 0x200c27d839b10d2) (w 0x108c01a8a55045a 0x8444ef403d8b9e 0x51c1498ca3100a 0x8b601a86330d12)))) (q (q (w 0xf441b081db0d2d 0x4cc22a845304ca 0x1a6417182e50262 0x58c11686470c06) (w 0xf43b38993055e 0x1fec2e78139038e 0x1f1405584230fd2 0xd43bf87fd0fb2)) (w 0x29440487970f5e 0x7b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(10,67963555881682433734205539306254295058),(15,886453928640694985147770748982),(16,127242025229758921382625287),(17,102816552321087),(23,119309226336310),(26,516155),(30,105565600006230),(40,11812520075),(41,2454451367623817491130021256298518),(43,129207784136843),(44,129758144512204),(48,106114684633248),(50,53198639723788536736989320),(63,3167086949730206889318536343312767618132377617),(64,673463562802440916150167601159),(72,480499971768766437902993168416275446366237),(82,102266796220502),(90,3122240455364105195389349438561857214248787978),(91,10537361542),(94,11812323463),(115,316950432235840032573164355613),(121,106115422748829),(124,127008760971398),(125,8006720191238593806480),(143,842259452384067718),(147,102265051635847),(160,1099011912359174291),(162,12550520971),(163,11585073225236054728730),(190,12953297049),(193,8892127869183204720784),(199,1819509228529090594),(202,161631833481222),(203,161635054706694),(226,1342104577746755594),(234,30225396254380090508722186),(244,106114684608672),(265,11812347947),(268,3936251688831021646868733900778557884997058589),(269,34458075451054643992690706),(270,14352080331592878678034),(273,133602945056915),(283,9150404751430072582169),(294,874016801191291753827765051447),(316,129205234262192),(322,1121523865061171353),(334,1139544862251368636),(336,1139516821147631786),(361,109411845440759198718222378),(363,101167352119462),(364,1819489438058102838),(368,11806479192865622130736),(375,83568924041249),(386,14499591248083033849922),(397,12322888955985366491143),(401,33615965060129381921390249694871349323895721558050),(410,108203104102101054196080678),(413,127008761258150),(415,136903225057464),(424,262466865186225991416331452422),(425,3724374190010358685525486784792619268230922306),(429,12322920488329584156742),(430,1135040155125456982),(433,4103505916690493054526937070523963172245274690),(434,126034501605920164077453324),(437,129207784546474),(438,1139540462124204220),(476,136903694680169),(480,963152110539021030930667094022),(481,1139547611231649980),(482,31243321877583242780869426679584895610552712708130),(491,133605831123122),(494,76171514199768163258138800),(495,6789199044230358679700),(520,16644776088),(521,4192714342501109059612010883309064809450373186),(536,15053106169082238533698),(541,2515266406971510306941989988876316),(544,136905573728423),(545,16913244316),(546,1585329197147226129),(552,284754017687187878264692801561),(556,36574286102342783025283097),(559,194620672491619),(560,194621209362531),(561,194621209395299),(582,38689020838453646253965344),(583,599233709660911500678794788878),(592,1089997561311977543),(594,277330306866276256178634063906),(595,1621361843598311496),(596,297139463225707137219013705794),(608,567652471836961082712777695863899983405138),(616,129205234262170),(626,2271899778577775247328590166507564),(627,297137347494842340577020051490),(644,511837851565370890597002415801707560108064),(648,2596448044913133960453769537191968),(649,4516075147381180327565492660269809183870140448),(654,15906709713),(656,8892380109250009637006),(657,1121528814205796553),(671,1089999768187617414),(687,13724918087124272185396),(688,13724936101522781667380),(689,13724936103172250435636),(694,1139547061408858300),(696,1135044011536875687),(708,1094503917571219669),(715,139104932995265),(733,237503102435390),(744,14351864145614343323654),(745,255042247670913658701652164630),(746,14499438098204019736582),(747,14647012050793696149510),(748,1747451634491162658),(749,282280554242613596177798807570),(750,14942159955973048975366),(751,15089733908562725388294),(752,1842027226665943074),(753,15532437764030356406310),(754,21269940117222110271084279698156814368),(755,2810167),(756,3547451),(757,1860111448459337810),(758,262474119589653374185372729350),(760,3547409),(761,9298028310144627245212),(762,3186967),(763,3350807),(765,3449113),(766,3547417),(768,3350811),(770,3547421),(772,32040223802813787805073418),(773,1805998429646979106),(774,128452353245149422426865676),(775,3187043),(776,3186983),(777,255042247670909146303851315217),(778,3186987),(779,37782916756028488824389661),(781,3350823),(782,14647165200672710262850),(783,5050916748228279671985533182509088),(784,19949416066653954139832326),(785,12765561280206010277917),(786,14757656497436332810258),(788,2892087),(790,132505110683753),(792,3547447),(793,3383611),(794,3416379),(798,14020088512500852293692),(799,1427696060947857442),(800,3350845),(801,106115489833105),(802,193524852006992),(808,3547457),(809,14942313105852063088706),(810,16617114724944771795730637837180223498),(811,4612181464420083810336),(812,134156727894228),(813,100949254004974105169363023),(814,15052993570294320398402),(815,12802535827099206893582),(816,27506309356490795795062810),(817,3023201),(818,94905288935628472513347613),(819,792320313167227029267520159773),(820,12987588770972836552736),(823,184176788488254),(824,3514703),(826,132506990764258),(827,1378133375638200343),(828,9298244508215709925542),(830,316947410068982056475947171862),(832,3514711),(835,38689574245281106435366974),(836,3383643),(837,2332704912893443004169322554933273),(840,3514715),(842,139101174431901),(848,1544805047106994256),(849,4722861911817964634138),(851,76473450488724201384304726),(854,3383655),(855,264950301862821598836293976102),(856,279805581965369832403850493974),(857,3481959),(858,6899834467178045816895),(860,284758853980834210783664201807),(861,1715941832947073056),(862,15237506060223909543978),(863,3416427),(864,12765628834200420999194),(865,32342381650910976496230442),(868,129205166981262),(869,11811512359),(871,38690238422652148112670768),(873,37783101309053563100954672),(874,3088753),(875,435603470956614993225089354420968269217824),(876,828750302836629639),(878,9298280542513307254996),(879,3416435),(880,3449203),(888,27506309415048039130251290),(890,37783396492987538130534425),(891,103366643826845),(893,15089999657227778498594),(894,7584211030),(896,209465555927102),(897,309519165997517732023196090402),(898,12953551008),(901,7449960534),(902,4722861929412097081406),(903,38689020824942297481789462),(904,38690238436164598141517886),(905,230906032668734),(906,233105055924286),(907,316947410474810426097557692478),(908,38689684804132414089986080),(1057,13429788191944845393964),(1058,1504264403250921542),(1059,12323542065895017365574),(1060,15435964527),(1061,103366643761309),(1062,38689684804132414358421536),(1063,1117024659184681049),(1064,3449209),(1065,2596448042192239105997169574150176),(1066,1094503917638443206),(1067,1657386792527921231),(1068,38690090862202111517982752),(1069,299612924493241328095237185553),(1070,38690090862199911957856288),(1072,227057741971518),(1073,38386042693122816755359914631568482326),(1074,129205167079578),(1075,38690090862212007122681912),(1076,4722861929411560063008),(1077,4722861927212536807456),(1078,247613398103517356856889933858),(1079,38689869460746876463071270),(1080,100617260687510),(1081,38690090835187110823575608),(1082,4464634545523806371902),(1083,15200693644017212915768),(1084,38690238400125903638593568),(1085,202868486160446),(1086,16106790929),(1087,2596457950851484363689409118781496),(1088,131951865233501),(1089,235304079179838),(1091,8892389116999019921579),(1092,102266795728959),(1093,131956831281259),(1094,316945897915452737874433409053),(1095,8356652372350208324825991883391008),(1096,1094477525801844870),(1099,37781330205425513064038426),(1100,1139543212648366288),(1101,1121528814205984944),(1102,127558852821175),(1103,851266649557827642),(1104,3121505),(1105,36574175502958526753611793),(1106,106114684551310),(1107,13688047119174080364604),(1109,3514721),(1110,2892097),(1112,3481935),(1113,3449143),(1114,3121473),(1115,2892123),(1116,2842939),(1117,3121499),(1118,316940458302680306703321661469),(1119,3383607),(1120,3449175),(1121,3383639),(1122,2810191),(1123,1116998272918667321),(1124,127005875388566),(1125,136351656386614),(1126,2892119),(1127,3416445),(1128,1139547611231355057),(1129,14315123807345938333762),(1130,105560700477504),(1131,131954281144384),(1132,1139547611231617208),(1133,136903694680231),(1134,1139516821147631770),(1135,309512516130661026575986065440),(1136,102815814008966),(1137,12550627462),(1138,129205167063206),(1139,11812348039),(1140,129758144315579),(1141,132504104698040),(1142,153522700935649406041897353242),(1143,18136064257745605194104854),(1144,309519165923766793321067053073),(1145,1139547611231699122),(1146,132502963200105),(1147,3383631),(1148,2892111),(1149,316945898764084041054958125070),(1150,3416411),(1151,2842967),(1152,1139547611231748312),(1153,111225898279992691517825041),(1154,16644571265),(1155,16175128774),(1156,136351656714294),(1157,129758144512075),(1158,127558852591799),(1159,127005875323022),(1160,846779544618852486),(1161,1134992872366907451),(1162,102815478431883),(1163,9298276039463032807607),(1164,15435948118),(1165,136354877939814),(1166,131957099716711),(1167,12953370766),(1168,13651113095330339184727),(1169,16644964481),(1170,102816686727315),(1171,132505715417264),(1172,3481969),(1173,3383659),(1174,6494024117452704669832),(1175,3383667),(1176,720662262310920334),(1177,138554371817681),(1178,1135039612953886896),(1179,1135039612953501872),(1180,133605830836370),(1181,113643749955257344492765209),(1182,103366643761203),(1183,129207784259722),(1184,247607957051759257103510880262),(1185,13873000952519625441336),(1186,113643749955256794804297784),(1187,1693419988129865753),(1188,12282159242),(1189,13651153631026661179442),(1190,12987084338676909056032),(1191,1053944578527314058),(1192,1116976274834137143),(1193,9298028310144627376284),(1194,6863008486290155315225),(1195,222108463186019),(1196,129207784038539),(1197,13023977843318680387640),(1198,1139543212648317098),(1199,129205167063182),(1200,1139544862318485724),(1201,136355885498585),(1202,139102986403957),(1203,3481963),(1204,1392782),(1206,1116981224045748279),(1207,139102986403949),(1208,4612181450124486393898),(1209,32342123337931752686624782),(1210,7261729108613627952497468728164422),(1211,1135040155125456974),(1212,11141234737),(1213,14020088508102268911676),(1214,9150449786876590481433),(1215,13577366650333239574576),(1216,3449191),(1217,7084252354570109820987),(1218,16175169744),(1219,16712106200),(1220,15771943051),(1221,15680227917992938782762),(1222,573075883791680383298180594422460832997414),(1223,1094477526070509718),(1224,139104060383445),(1226,16913006721),(1227,14564253830),(1228,1657386792527913033),(1229,1094498968359362743),(1230,37783396492997435614281784),(1231,4722861929412096933920),(1232,38689684925745548692537370),(1233,4888645085047202400040100240490528),(1234,4612181464419681255486),(1235,2028466290842674116885172300431366),(1236,127007620407462),(1237,96718677547956825762299933),(1238,100063276326966),(1240,1508776250088030288),(1241,4169378540207890579470),(1242,13356005721448725102666),(1243,1121528813870252208),(1244,38688873246482259215908886),(1245,1139547611097555160),(1246,869298094524833945),(1247,2028466291749516060052333485178886),(1248,132502963167313),(1249,62480206769714182103696266515259326489),(1250,36574175471417936736157721),(1251,1558314196654440474),(1252,38689020838453646253621274),(1253,35063091961364546388115530),(1254,38689684790618316605898774),(1255,693638465322098830),(1256,316945898764084041055226871840),(1257,12987084355169583439904),(1258,106115221422225),(1259,1085497266327126161),(1260,38689426653311919024750614),(1261,228707009413182),(1262,38690238409130902661890077),(1264,869297544769020057),(1265,96767761891467),(1266,133603012305043),(1268,3210093795282921119769),(1269,38689684790619965537730586),(1270,106115422896285),(1271,316949224121776236378945110041),(1272,4058698075764693647385),(1273,38690238436164597067530300),(1274,106115489988765),(1275,138548129792081),(1276,15975159621249294188566),(1277,109413756493959),(1278,136904768684215),(1279,27506014208585616442236954),(1280,2515308503280075497729613917339700),(1281,213861857026054),(1282,100617193570454),(1283,27808540869951695685419030),(1284,136904768684199),(1285,136904701657304),(1286,85771571306524),(1287,127558852821192),(1288,1121530463808970968),(1290,1121515067424571552),(1291,264946977058585755721895387150),(1292,132506990280809),(1293,12654984399105542512714),(1294,12322934004626561294410),(1295,1121528814205984976),(1296,11812397191),(1297,98418103083146),(1298,227808473316528056540720521230),(1299,106692426240241958979567648),(1300,1860057022432141374),(1301,1089974476467519658),(1302,284758551638698843234070356047),(1303,38689684804132414358487072),(1304,1540278906819895321),(1305,96768433021074),(1306,16617195862012337906097615151594356742),(1307,828762948562632842),(1308,1139543212648317132),(1309,6957492958207785945055953966006304),(1310,13577366650333239771215),(1311,9335151511563212128460),(1312,76473745650166570851860680),(1313,1121528813870399688),(1314,136903694680181),(1316,126456051916854),(1318,133605831155925),(1319,1932114615060856912),(1320,508957341333971006),(1321,106114684551321),(1323,37783211903933668177215517),(1324,16644776141),(1325,1139547061341741273),(1326,11806208975238779568153),(1327,114852565094406983399596124),(1328,1139516820409286813),(1329,132506990485680),(1330,1085495067505336465),(1331,846851936235817990384456908807),(1332,1094504467595583690),(1333,7627107077052457967525339046019156),(1334,132505111232654),(1335,18777373889420711876228171802628988962),(1336,1085473625417687185),(1337,1135013221654544545),(1338,4464526432741718720537),(1339,16174629009),(1340,1139516821147566234),(1341,213858635800582),(1342,1089973926375932043),(1343,1139543212648243404),(1344,846779545692643467),(1345,12618036865563303231567),(1346,213862662848611),(1347,9335142504913780211913),(1348,1094477526137757862),(1350,4612172451171568713757),(1351,1139544862318362829),(1352,1089998115900416135),(1353,136905572950073),(1354,1585335794150318160),(1355,127558852821209),(1356,136903761952921),(1357,1121502421899804825),(1358,9298280542513911234761),(1359,136904768684185),(1360,792320315380849830561017430048),(1361,11806479192865622065184),(1362,30225285546889652440678410),(1363,127006881423459),(1364,842273746773524627),(1365,136904701575351),(1366,4888645075376054246186925771128864),(1367,11811479567),(1368,14564253847),(1369,87970997714971),(1370,87970459901975),(1371,136128068501605072126751667837006543773702),(1372,103367400792108542938767439),(1373,1089950282312196177),(1374,616566985867709920896671506464),(1375,1661898637418561568),(1376,2170460491344738048905030718980125),(1377,1094478076094898330),(1378,139104933011672),(1379,1908878),(1380,139104932790485),(1381,12987016785231180177425),(1382,34156213174246631775928337),(1383,123616834470152191827386402),(1384,767558189680284468151704805398),(1385,34458075464566542386429970),(1386,297140974714950986839901093940),(1387,34712091304462774460099080442617849095695989538882),(1388,117570471157442691406618630),(1389,132506722107577),(1390,106115221553305),(1391,132506990731457),(1392,1094477525197996179),(1393,9150675031733708955702),(1394,13356212885382316703818),(1395,12953264273),(1396,4169450606598625550368),(1397,12987084355170120368160),(1398,109411845440759197577207819),(1399,3039575),(1400,693273019548548698589418889223),(1401,136904701575321),(1402,9335169527061636006076),(1403,106692426456441132325404720),(1404,12618090910408166268950),(1405,12618090910408166268998),(1406,8965964399367460831366),(1407,34760011924705551143452694),(1408,227808473021303582470382632986),(1409,132506722107585),(1410,136905574121665),(1411,264950301641537240492568870991),(1412,38689684790620515897524250),(1413,136904701575361),(1414,76473745654662473696542925),(1415,1135044011537260737),(1416,1089973376754573478),(1417,12953518240),(1418,6973711533054328791094),(1419,128655075172406),(1420,103366643630219),(1421,16107036758),(1422,1058448728715903115),(1423,842257253092442254),(1424,940931148534558564588705980448),(1425,96718788228419618550841369),(1426,1908897),(1427,128655344140454),(1428,38688983931451398062055450),(1429,15637807274),(1430,96768164503687),(1431,12953321625),(1432,11812520081),(1433,100063947497526),(1434,15771746443),(1435,117112015749264),(1436,12987070838873948618832),(1437,132502292406414),(1438,1094478076094660755),(1439,14564253839),(1440,15571149026),(1441,1585329197416046624),(1442,106115221553297),(1443,15503589546),(1444,103366643761299),(1445,1053969318881394854),(1446,864770298728800320),(1447,11409670183),(1448,6899906535768877908119),(1449,98416425255046),(1450,8966135548799832473746),(1451,127005942538390),(1452,1040450824424702118),(1453,79172421206097),(1454,1139544860371943580),(1455,111829918476942290041921591),(1456,136905574121561),(1457,1878064824006098994),(1458,11437499272096421175334),(1459,127008760782983),(1460,1878064273109434418),(1461,101167352037514),(1462,15704998073),(1463,10268893322),(1464,703177750965524787600633831443),(1465,13651113095330943262770),(1466,1139547611231699156),(1467,139104933011682),(1468,864776894657339417),(1470,58033051522964969591652384),(1471,136905574211810),(1472,12987084357369210339357),(1473,136905574121649),(1474,111225787599531549741875280),(1475,1504264403250921486),(1476,1089968424253653008),(1477,102266795933759),(1478,12550799499),(1479,3039585),(1480,103366643761291),(1481,103366643810474),(1482,1135043461848514738),(1483,9799065738),(1484,5903647236803349512281),(1485,842261101517365390),(1486,1196175),(1487,1035933472713662528),(1488,105561237168192),(1489,1908881),(1490,127008760971407),(1491,32342123337931752686698513),(1492,316945898911653487293677838350),(1493,8523260545001891299391),(1494,9298028311794029101232),(1495,12416499854),(1496,1094503917571063974),(1497,1094503917638443174),(1498,129207784398986),(1499,1515690),(1500,15772115129),(1502,127008760971335),(1503,1135012671428460607),(1504,911162559004888583535338512432),(1505,272373408220917990300324544582),(1506,1035933479626129471),(1507,12416532622),(1508,138548934844507),(1509,100616723611783),(1510,12416393279),(1511,11812520071),(1512,27506309392519592814026778),(1513,136349643128921),(1514,106115221553295),(1515,4464621029224211488785),(1516,105565600006207),(1517,1139516821147680944),(1518,837755298839748666),(1519,480497645782070232655559334852549906087970),(1520,1139543212648366256),(1521,25577393810342749760629556947743772732714110763015),(1522,1089998115900424375),(1523,12322906976431257542726),(1524,100949364703452945466384398),(1525,614064202725365021477529976849),(1526,6899906533569049313422),(1527,38689684871695755557453838),(1528,1053947878135644223),(1529,316945899465109856002182201358),(1530,105565330784319),(1531,11812552719),(1532,136905372598457),(1533,16912711773),(1534,136349106503761),(1535,105565330817087),(1536,8486321992267675230262),(1537,864791193677455376),(1538,864791194482761756),(1539,16711688380),(1540,2028466291749516073564784185065478),(1541,136902151110816),(1542,16711688352),(1543,7969822190145161576583),(1544,15705333927),(1545,1139547607875936432),(1546,1139544862318485692),(1547,12765628834750780792858),(1548,1085484072456257681),(1549,1094503917571219657),(1550,16711999714),(1551,127008760971406),(1552,8458366497383761163934009743867930),(1553,139104060145757),(1554,16913465473),(1555,495431696830038041),(1556,12349530262),(1557,869295894360752271),(1558,16644243545),(1559,10201538649),(1560,1135033558256771143),(1561,12349530265),(1562,10201276494),(1563,1053925882802675799),(1564,1089954680358510679),(1565,1135044011470176432),(1566,12953264191),(1567,7464553188627929515769365560688688),(1568,14564303000),(1569,1121530463808970936),(1570,127555698098265),(1571,14027415690),(1572,12282364046),(1573,100616522317962),(1574,284753715345052500817749450778),(1575,136904701305008),(1576,1094498968359329939),(1577,133602945056911),(1578,101167351873674),(1579,1094478076094898346),(1580,96767426314379),(1581,1094477526137757831),(1582,34759975017706604842237978),(1583,1135039063265132714),(1584,18777373889419200718953653516160606242),(1585,5030413954167647882956141895090193),(1586,299616552525078768995010813969),(1587,127005942538418),(1588,127008761110662),(1589,309515236398254127624669724706),(1590,40378910957826702684406987016389492762),(1591,129208119992507),(1592,93695994050526330485137430),(1593,819743103312715800),(1594,83570467921944),(1595,12282175638),(1596,4464607512379626340384),(1597,4464607512378418135065),(1598,1139547611231748280),(1599,9187577554573475643545),(1600,83572547657757),(1601,4464607510180603084832),(1602,827014675118191768261771051022),(1603,1909594969066029115),(1604,106115489988753),(1605,93694038682141518159069203),(1606,126451421405270),(1607,6774904233075336800979828582506510),(1608,316949224121677157187142942752),(1609,106115489857681),(1610,100066296184895),(1611,1099011913835569335),(1612,102816686727306),(1613,102816686727344),(1614,12322888959833724805134),(1615,720660613043437703),(1616,87971266240647),(1617,1558295504352665629),(1618,297140974714950986839901093945),(1619,2305112757583953047670214045665269458051845023494152929312),(1620,53174150344402326463549740694133768224),(1621,127008761110705),(1622,9298028310144090374300),(1623,1094499511604994134),(1626,129204428587147),(1627,15680227917992938979370),(1628,940892767501396916500603691094),(1629,37782916756028488824365081),(1630,6899852490922941005887),(1631,136905507037415),(1632,13724936103172250427444),(1633,38690238409126504615378973),(1634,37783101322547866087170065),(1635,74959009121748659915440160),(1636,1328616869145706530),(1637,12987629325365688320032),(1638,11879186518),(1639,79170608832537),(1640,97314228846671),(1641,9597272080),(1643,136905372827824),(1644,126451287154774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae0dd8be116d9 0x6c42958391198d 0x16b44b08b270d4e 0xbdc0ab87af006a) (w 0xf405288090156 0x15342d48aac8263 0x5dc4b68c2d0262 0x171c05582f702ae)) (q (w 0x294404803d100e 0x5dc52941318f2e 0x10ac6168a508267 0x4c43b388030266) (w 0xf40fe80350592 0x1fec3f480a51012 0x318c40141318f5e 0x25b42a680ab0e56))) (q (q (w 0x16c4644815702ee 0x171c09882f505e2 0xf40fe88070f2e 0x2462098c0a51012) (w 0x29444cf880315be 0x4cc3a48c2d02ba 0x108c16485ab0ece 0x4e63f488070b8e)) (q (w 0x200c400854d1829 0xe7427d84ff08b2 0x5dc3958beb0e92 0x4e417a8c8902ae) (w 0x201c3cb80350fd2 0xf409881fd0846 0x4c63d780a51012 0x4e601a842b10d1)))) (q (q (q (w 0x3143ff819304a9 0x4240df85df168e 0x8540a38291021a 0x10dc46c865d100a) (w 0x22cc1f8840307fe 0x1c4c43588690c6a 0x1dfc3fe87d913b6 0x165c58d4109806a)) (q (w 0x1d2439583a50212 0x4cc141815702f2 0xaa416487671816 0x301c2cb88030b96) (w 0xf409881fd0f2e 0xf63d780a51012 0x113a052c8511285 0x19c0aa41098802))) (q (q (w 0x4c62318488821b 0x14ea0e3c03511d9 0x2dda0edc5371982 0x2b4113422d88ca) (w 0xd8627485288657 0x1d241bbc0d718ed 0xd43fd842914ea 0xf440387af0562)) (q (w 0x119407c43d19012 0x11de24d8b6088b3 0x1cac23cc2070a51 0x200c1c8839d09aa) (w 0x233c5a184550b4a 0x125632788ab0c92 0xc161828685080d 0xf21d3c3a71831))))) (q (q (q (q (w 0x264569440784fa 0x12ce01a82950522 0xb5a24ac4950fd1 0x98c0f984bf8332) (w 0xd424a82e31546 0x10a43d782b10b9e 0x1256404803d0ff6 0x21822c6c11b18a9)) (q (w 0x9f425f45a79232 0x288a30cc2010c07 0x6945ab825b00a2 0x125624a87c48d0b) (w 0x1d4498858d02a9 0x1cac13f858d81ae 0x5a40b587670e92 0xf4424a815702c6))) (q (q (w 0x2aa1e8c7c5007a 0x80425f40ab8402 0x12fe22e853a892b 0xdb234bc199164d) (w 0xf2353c52914c6 0x200c1e880ab092a 0x221621587fa90bf 0x664588489388aa)) (q (w 0x191c51487e8912b 0x98c0f982e71153 0x22be2e787af006a 0x191c3798ca705cd) (w 0x10041b148ed8b9e 0x218464184250da2 0x1ff43ec87ff18f2 0x21844474363900e)))) (q (q (q (w 0x7bc03a872b03f6 0x13ec1cd8363034a 0x1ebc01a87e90ff6 0x12ec01e85990b9e) (w 0x3a457c807115e 0x332400f40d381a6 0xb8c22e81f70556 0x191c476898105ce)) (q (w 0x1ffc24e88610e26 0x90401a877f0ffa 0x1ebc40385cf007a 0x22bc5b6401f89ee) (w 0x22be42f83d10f8a 0x1fa43fd839b06c5 0x1ebc25d85cf006a 0x23b61cd87e886c7))) (q (q (w 0x173c01a8861111e 0x1bf41b1868503e6 0x1664403803d0f5e 0xff42a6887486c7) (w 0xe8c26a83230b5e 0x21344478bc10552 0x173c43086d1093a 0x63c47685128647)) (q (w 0x1dfc3fe87d903ee 0xd427b8271093a 0x9c419185cf0f5e 0x1ff43ec87ff003e) (w 0x201c2cc80350efe 0x13c200fc4f70f5e 0xaa42d885af087e 0xd4446884d0ece)))))) (q (q (q (q (q (w 0x32ac235853d03e6 0x173c3d7868504b6 0x69440084f70a06 0xd8c400801f007a) (w 0x217c1e887c5115e 0x23b461f8868803f 0x218442686d10552 0x1bf42e787af006a)) (q (w 0x66451b432383e6 0xb5a1b1cc4912b2 0x11a4289c5650882 0x101c01e832306c6) (w 0x69465f8b108647 0xc8e01e84070646 0xd443086991995 0xf21b1c4f70f5e))) (q (q (w 0xf41b18513112a 0x7c1918801080e 0xf443e285cf10be 0xc8e0dd889c803f) (w 0xd8e25683a90a55 0x68c1d4c1ff03dd 0x24c40aa811b001e 0x13221e8c0d700ea)) (q (w 0x1caa203c9db0d7e 0x5ac3b3874907a2 0x7c0ab816302d2 0x149200fc7c5007a) (w 0xf7429243d18376 0xf413a801e87bb 0x2092256c01f13aa 0x1fd2289c88b123a)))) (q (q (q (w 0x1f5237ec83109fe 0x10a440a485f96fa 0xeec29c488b9082 0x24760e48a80915f) (w 0x11541fb839d0fed 0xb44151494388a6 0xbe417e83ee92d7 0x26be0f98aae9327)) (q (w 0x30ea4efc4b50a55 0x195c3cc49e78396 0x18fe31f82c09427 0xf72511c4290b45) (w 0x119441a43dd896a 0x28de28084ff105a 0x291e0e582d10549 0x292e5e484390ed1))) (q (q (w 0x26e252ac1ff11cd 0x2a0618883f5072e 0x250c22983f70e6d 0x13fc27b87f29287) (w 0x1dcc5068aea9517 0x21044fb8aea955b 0x250e4a18aad0872 0x1cca556c20b07b9)) (q (w 0x21f643e87290736 0x86621c82191595 0x1d0a569c4b1092d 0xe743f54b1b87f2) (w 0x114c22b842916c3 0xf6c1a0840e96f7 0x27ca5bec5910b1e 0x83429549f38852))))) (q (q (q (q (w 0x1cfa5e4c4b51777 0x1d0a11bc951046e 0x1cb24a8c95112fa 0x7fc624497d873a) (w 0x305650281ee97d7 0x13a44194c198332 0x198c42b4c499072 0x2bdc5a146639686)) (q (w 0x10a43964af78736 0x10cc32e4c638e72 0x11bc2c04c89886e 0x12ac2ca4ca788e6) (w 0x23f41ac841e9963 0x32ce21389db10d2 0x47a62dcc5b001d 0x195c3d341218242))) (q (q (w 0x331e25a85949983 0x165446c81b11621 0x332611c85a09623 0x2ef2665c46518d1) (w 0x6b42494bbd88b6 0x17542f74cd58376 0x175c2ff81168bdf 0x1c722ffc09b0baf)) (q (w 0x122266dc16302d6 0xe5c0844cdd88b6 0x331e1438cc68213 0x161a4ebc4eb13ad) (w 0x337e2e7826b07ee 0x1fca670c3170911 0x1fda671c7f109ae 0x402672c79504d6)))) (q (q (q (w 0x1d9205dc4090176 0xeec29d4ce782c6 0x58c4464ce9842a 0x1f84436488d8b9e) (w 0x203a3c3c787103a 0x1512436c8350852 0x212195c5430656 0x17e07b8a9900be)) (q (w 0x337207bc1150bb9 0x44c07b4cdd8322 0x33ae44f876081ef 0x1d82676c53d0b1d) (w 0x22ec2cf4cef8856 0x20bc2cb883299e3 0x170441d4cf3906a 0x35c12f4cf58b96))) (q (q (w 0x33e65be85b099ef 0x33ee3a981690f9d 0x1fda67ec4e915bd 0x1ef267fc747080a) (w 0x101438d4d01880a 0x115467f839d0e6e 0x5e44ea4d0388a6 0x333e667874893ab)) (q (w 0x320439d81670e39 0x1d6420288409903 0x340668087409a0b 0x341e3b284390ff1) (w 0x115c229842913ed 0x340c2148d049a13 0x1d641fc88089a17 0x34266858d089a1b))))))) (q (q (q (q (q (q (w 0x342e104817f1815 0x343e104817f05ed 0x115467f839b109d 0xfe43a7484f88a6) (w 0x344e2148a509a23 0x34563a3815d0ec9 0x59c3a584290eb1 0x5743b74d1798c6)) (q (w 0x2f5c3f74d198ea6 0x1d1c3fb87290fe6 0x1fe467185a49a37 0x293425c840e9a3b) (w 0x21aa25ccc7d11b2 0x5fc2564d1f8736 0x205c5e98b7a895b 0x2dee6818d0918c6))) (q (q (w 0x2f4e3fa839d0e69 0xe841d183ff0cb9 0x34862b284409a07 0x1ec2691c49d10e5) (w 0x12bc49a4bdd97ba 0x1d1a693c20b1a4b 0x2e407e4d298736 0x34b61d2897e9a57)) (q (w 0x2832697c4d70e21 0x200a4fbc9f70872 0x2002698c75307f2 0xfe43d74c37986e) (w 0xfe43b34d338e82 0x6a45b54d358e76 0x294468a41a9801e 0x7a68ac99f1a32)))) (q (q (q (w 0xd414944ad895a 0xa5601a82948527 0xa4214bc035052d 0xd416c4291806a) (w 0x199601a866485b3 0x24c22e6c5cd1205 0x1664525490382de 0x292e2e28bc09263)) (q (w 0x237a084c5c70211 0x11bc27348df806a 0x2a960c38aa489cf 0x216a0eac18703a9) (w 0x11c4272485b82ce 0x2c0601a8b0089cb 0x2bda5e0c16718c9 0x9f45884af789f6))) (q (q (w 0x27ae01a89ea9623 0x22f242ec5c710b9 0xb5464848bd8b9e 0x16360ba858c98cb) (w 0x39a4f9c5c113e5 0xd458440e78b82 0x2ab62cb8aac9613 0xf12209cca70825)) (q (w 0xd463843c58a02 0x274e2e389d298e3 0x288a525c4f91495 0x172c57b4a238b82) (w 0x21fe2de887e95ef 0x319245ec0351179 0x16fc3674c658b92 0x39e0b180e68d9f))))) (q (q (q (q (w 0xe2a02fc0f500bd 0x2cc09a40f5873a 0x2cde1848b36826b 0x1d02594c1111651) (w 0x1302648c72302ce 0x1dd2260c8fd0dbe 0x10bc3af47758222 0xc5c4064d198f62)) (q (w 0x34e61f68af91a6f 0x20324c9c9930fb1 0x239269dc76b0222 0x87c0074d3d8332) (w 0x1ebe1fb87ae9a7f 0x212441385010fe5 0x1e00386249093 0x1fe2312ccd91001))) (q (q (w 0x13e46914cd98a02 0x35060d88b269a47 0x318a025c04b1549 0x10a44064aa5874a) (w 0x9de13b82f69a87 0x20b26a2c4ff0fdd 0xfdc4014cd999b2 0x1ebc3de4d479072)) (q (w 0x352621588148f5f 0x10ac5a188b7182d 0x6640284d4b8222 0x1be0378cb49a9b) (w 0x1d0265ac1670e49 0x288a6a7c7a902d2 0x19f235dc4290d76 0x34fc1514d518856)))) (q (q (q (w 0x355665a87429aa7 0xa9a6abc42b1685 0x14226acc1cb043e 0x1a9434e865110a2) (w 0x142c28388528a13 0x1f1a283c50908ae 0x141c288450999de 0x1f1c36087c28a0f)) (q (w 0x23e464e45118f9a 0xf2c1178c608d83 0x267c65986a30746 0x44409c8ca305c6) (w 0x191c157842b111a 0xd4441869110c2 0xf2e66482e28273 0x14ea429c2ad0bc1))) (q (q (w 0x12fa446c1890316 0x12841f644bf8776 0x8046a644a195f2 0x3326139893a91f3) (w 0x33be100819903d5 0x1b5e43086470dad 0x1eb258ccb191aa5 0x1f0a6a6c7b50a02)) (q (w 0x35144124d53973e 0x13f428087f09a8b 0x2d843964d459a8a 0x5ac0b4871a96c3) (w 0x1f0c22e82d29ab7 0x35763e887c70f9a 0x336c3b081610e49 0x357e0e482a699b7)))))) (q (q (q (q (q (w 0x1af26b0c2a9028d 0x7cc0f546bd837e 0x60008be29ac7 0x1b4a5f1c07703e1) (w 0xaec4bd46d383f6 0x359e0c989409acb 0x20226b4c0b301d9 0x1d9c40088031aca)) (q (w 0x1b4e15d86d29ad7 0x35b63a0815b0ebd 0x205a4a8c9510f21 0x35be41a87f9182e) (w 0x20ba3bac775102d 0x1ca26b8ca8b09f6 0x1f1a6b9c7c302d6 0x1cc26bac72d02d6))) (q (q (w 0xd45504d7782d6 0x4441598b009543 0xa344bd4b018696 0x1a4437f84c7182e) (w 0x321c441886112ce 0xd2c26b85bf006a 0xbbc3e34c8789f6 0x1f340b4875085df)) (q (w 0x35ee13688629af3 0x1f326bec20b1815 0x1faa6bfc7c309fe 0x1f2a6c0c80f09fe) (w 0x20326c1c7c30a02 0x27f26c2c7eb0a02 0x35c43f84d87896a 0xc3c5534a8b9516)))) (q (q (q (w 0x24a45f384c3147a 0x1bfc38388f71256 0xd2c4bd84d70736 0x135c6788c168e0f) (w 0x25ec45d8c16947b 0x28561418a149177 0x2a9e3f5839b1021 0x298a1b1c20706c5)) (q (w 0x173c3e74a6389d2 0x356c6aa4cf18b96 0x36262e388149aab 0x1dba673cce70f85) (w 0x339c52887cf02c6 0x12c45824d8b933e 0xe7c3694b0588ce 0x1fcc2df859e8da7))) (q (q (w 0x247457e4d8d99c6 0x10403585fe95fb 0x1a241c5841b182e 0xe7422a869911ee) (w 0x2bf22ffc34b09fe 0x69c5964d8f91ce 0x36461cd882e965b 0x2bf2569c19d15a5)) (q (w 0x364208fc91d023e 0x24761c7838d0696 0x2bf6110827d18cd 0x41c37f86bd0549) (w 0x135c1a58a3d0b3e 0x7cc1548b928d7b 0xda44744a3d85c6 0x9ac4c6436986e6))))) (q (q (q (q (w 0x2636325849d06e7 0xa7251eca3d05cd 0xa044754d91858a 0x7f45c94d93858a) (w 0x365e1628d958396 0x106a6ccc1b311a1 0x315a32fc34b0cbe 0x1fda62bcac300aa)) (q (w 0x13fc419497792ee 0x13fc41a4d9b8fee 0x2edc12f4d9d8ff2 0x940f84d9f8332) (w 0x9610f8257001e 0x170441b8597107d 0x19c64e4da18b96 0x369645c86229b47))) (q (q (w 0x323e1a58c8f1001 0x20226d3c34b0f3d 0x77c2734da99826 0x1972273c5190a2e) (w 0x1a121ffc3ff0806 0x22f26d5c26303e6 0x7ec39a4dad8856 0x36c645584569b5f)) (q (w 0x10c42f086fb0795 0x10c630f883c8797 0x187e2e383f70e19 0x36ce01a80230f75) (w 0x1e8a58ec1251639 0x3462c4db584d6 0x31660e58968801b 0x20f247dc39b11f5)))) (q (q (q (w 0xb8a6d0c5c71b42 0x29843e84db78df6 0x75c0e24a618ee2 0x14446ae86b9008e) (w 0xeec2dc80350f9a 0x19ec47e867f12ce 0x1f0c3e387d11572 0x5d42c68022838b)) (q (w 0x10ac3a18761179a 0x16e45e18b0707f2 0xd2c18b80350f52 0x8840e241d78f86) (w 0xb1c0b882a30046 0x1f543b081070c2a 0x10a421586f111a6 0x1f043e48447084a))) (q (q (w 0x12ec18b80350f52 0x75c1cb83930696 0x81c64d8022838b 0xfe43a18bcd02ea) (w 0x106c34688c107d2 0x1ea41cd87cf038a 0x75c1a58317006a 0x35720ebcb4d038b)) (q (w 0x1f4c35f81bf0786 0x4741fb866b054a 0x1d845e1865b058e 0x10a4215839d0faa) (w 0xd2c01a87a90b72 0x144621183170976 0x71628881c50e49 0x7160e281d7160d)))))))) (q (q (q (q (q (q (q (w 0x11520ebc1cb1b3d 0x1f0c0ab8511873a 0x107434486990b6e 0x41c3e287d10776) (w 0xfe4626458d8f8e 0x163439281750e86 0x1f1408381570fa2 0x2be43e3458d8f8e)) (q (w 0x1bc622e87ca8c2b 0x34fa583c3bb0389 0x2d3612f825d0346 0xeec0e28bb50f99) (w 0x35763e180350f52 0x36c6dcc14d0045 0x25ea6ddc0350f52 0x36e43d44dbd8552))) (q (q (w 0x81c3e74db9806a 0xaf40ea4dbf8e4a 0x1ea40a9814483ab 0x36ec06e800f006a) (w 0x23341f64db99b72 0x370613e825c9b77 0x2ea62dc85b71751 0x8c329824105b1)) (q (w 0x106c3228425084e 0x23dc18888fd0d32 0xe7407a8bc30cd6 0x16e43e087c91742) (w 0xeec3e380350f52 0x231455c40f58f8e 0x19dc29c42d9993a 0x17744a285510c4e)))) (q (q (q (w 0xd342db8035134e 0xd40eb87a88a73 0x72c0a7896883af 0x36e40eb80230c4f) (w 0x1f1c07a834b0f9a 0x126207ac0350f52 0xc3c6a98677834a 0x317403a8ab2918b)) (q (w 0x1f34235834b118a 0x1f1c6dc8ba103ae 0xc4429c41d78a5a 0x230c497885115f6) (w 0x123422986990d3a 0x3134215810b018e 0x1d0c1fb87611aa2 0x1f240ab817502e2))) (q (q (w 0xeec2db87c10ef6 0x75c01145398f8e 0x75e01a87a90a72 0x243e686b51311) (w 0x1f2c2348b071aba 0x1f1c6dc80350f52 0x69c35a45398a5a 0x2e841ce8bc2918b)) (q (w 0x11ac1a58499061e 0x14e446286c90f9a 0x75c39280f500ce 0x36e401a87a90b72) (w 0x1f0c3e383bb0a5a 0x23145f6802281eb 0x14b46dc85390b1a 0x48c5ce811d0ec2))))) (q (q (q (q (w 0x10ac3e180350f52 0xd43d4811d0ec2 0x1dc6ae458d8f8e 0x1f1c3e584690a72) (w 0x2d2229cc7c30a5a 0x197c3b08429113e 0x2ed40f387cd12e6 0xd43d485b901f2)) (q (w 0x1e45ce80670f8e 0x1d4392839d00ee 0x53c011465f8f86 0x197c2358d59113f) (w 0x14b401a87a9173a 0x163429c87c70776 0x1b242358c1c8b1b 0x1ea429c858d118a))) (q (q (w 0x1f4c2968db9006a 0x68c35a40f581ea 0x66c35a458d931e 0x197e01a87a91b72) (w 0x1f543e784290d79 0x150c1e182010a9a 0x71449c83af0532 0x16e42db87cb08ce)) (q (w 0x7bc36487cd0f8e 0x197c0f880350f52 0x19a20e2c0f50fa2 0x7fc0d9859507e2) (w 0x1b144558ac70402 0x71460e845b05a6 0x16e40f781f1037e 0x163401181570f8e)))) (q (q (q (w 0x197c36487cd1b72 0xd43d480f50fa2 0xb4a1e1c00b038b 0x24ac354865b08c2) (w 0x10434c85dd11ee 0x285c22a8ba700d6 0x16e42db80350bfe 0x10ac67546bd873a)) (q (w 0x1c92559c0350852 0x2acc583c6bd03fe 0x2b8459e81ef037e 0xf0c47181c5011a) (w 0x55c32f86c90f9a 0x1f043bd858d0046 0x1f1c6dc80350f52 0x1af20e2c0f50fa2))) (q (q (w 0x263c01181571566 0x21940df81e70f9a 0x48c1128ae1167a 0x1d45ce8725011a) (w 0x1ea43e0877b038a 0x1f443e38db9006a 0x21c44c741c581ea 0xd43d483c38442)) (q (w 0x1ea432f86c88d7b 0x5245704871806a 0x1ea40e58871173a 0x2fb60118871806a) (w 0x36e401a87a90d7a 0x2e740f38ae0989b 0x197e01a87a90cbe 0x1c9459e8ab3142d)))))) (q (q (q (q (q (w 0x1ea40338075173a 0x2c1a62ec157006a 0x1f043bd848d077a 0x2c1e3e3834b0b6e) (w 0x13543928acd0f9d 0x1d842d981710402 0x10a42158ab30faa 0x7bc0df81f3160e)) (q (w 0x16e432f8c5d03e2 0x1f343e983f70f8e 0x3d43e881c5189a 0x19843b04ab382ae) (w 0xd43d48107023a 0x1af40118ab302ae 0xfdc62687cd0696 0xd43d481c50fa6))) (q (q (w 0x3d43e887c71b72 0x2e745d741c58f86 0x664554825f0cc3 0x36e401a87a90d7b) (w 0x31362a7893a9567 0x2e843e6834b0919 0x16dc03c81a70d92 0x8c0ab81c50846)) (q (w 0xeec3e180350f52 0x2e8655985390f8e 0x1ea435a86c90a7d 0x36e43e88539006a) (w 0x7142118a168a7f 0xd43d4802302ae 0x1f0c0eb87250f8e 0x16ac16841d79566)))) (q (q (q (w 0x134409d835511d2 0x1f341aac36914fa 0x2e8429f806703ae 0xd43d48023038a) (w 0x7120ebcab30fa2 0xd43d4802306aa 0x21143e743559566 0x1264249830f0956)) (q (w 0x14fa1b4c7c3034e 0x1a3c4588369029e 0x1f34235834b0836 0x14e40eb87d306aa) (w 0x108c3e387d10776 0xd43d48023038a 0x227a0ebcab30f86 0xd5601a87a91566))) (q (q (w 0x7bc0f881bf160d 0x1f4c1fb865f18ba 0x55c0e284230f8e 0x14b455987c30046) (w 0xda601a87a903ae 0x2f340b788d90885 0x2c1c1f883f90e86 0x197c0f781f1037e)) (q (w 0x714211836906aa 0x2acc3e1802302ae 0xd43d481d70a5a 0x71443887cc838b) (w 0x1ea4559802303ae 0x16345f641c5806a 0x7140918db9173a 0x119a0ebc0350f52))))) (q (q (q (q (w 0x8844c789391756 0x1ea40e281231b72 0x8a0ebc1d7006a 0x7140eb83558296) (w 0x1f420e2c0350f52 0x3d63e281c501ea 0x14920e2c3bb1341 0x24140ebc4b50402)) (q (w 0x2e0c295436999e2 0x2a646634443896a 0xc3c2488b9e8a73 0x9442f383ec8a7f) (w 0x151c24b8211061e 0xc3452683d508ce 0x261c3c889270192 0x98c0d981ad04fa))) (q (q (w 0x13bc2db8c7d0aca 0xda44ca84b509d2 0xfe44828cf10b9e 0xe445f387c28b1b) (w 0x265467884e90f9a 0x2bec33f88b106d2 0xfe42e7858d0fa2 0x14d424986f08cbf)) (q (w 0x110c295854d0356 0x2bec33d86df0cbe 0xfe448284b50f9a 0xda467884e908d6) (w 0x16343e883bb132a 0x14fc3e144938b9e 0x1f1c2c6846b0926 0xda44ca84b509d2)))) (q (q (q (w 0x173c3e2890519e2 0x173c27785390e86 0x24144ca836919e2 0x124e1dd842086d3) (w 0x165229ac4ab152d 0x3243c8453f97f2 0x8dc4a8458d8e86 0x282c4dd846a8cbf)) (q (w 0x1072378c4b51202 0xeec1f748718776 0xdb6274836c91d3 0xd9e266836700b1) (w 0x28f2482c20117c1 0xcdc24849278396 0x21ec28c4951941e 0x265667287c290f7))) (q (q (w 0x307a4ddcba503e1 0x11944244a17974a 0x1a041f74ab39516 0x2e0e647838a960f) (w 0xeec5b1cb6313b5 0x61c0c584c8973f 0x57e0af8cd29743 0x249403c8989001d)) (q (w 0x2eae0e581f117ea 0x2eac3f48cd11099 0x6ac0f88bb702be 0xda40f981cb0552) (w 0x20045d5c1fd0f8a 0xda442684ff03d6 0x1f140af801f0f8a 0x1e40078b490fd2))))))) (q (q (q (q (q (q (w 0x16520afc01f00ee 0x182558c25f1562 0x249a030c1cb040a 0x2d1a5f6c2db06d2) (w 0x31760e58bf98402 0x1ce03980370111 0x9de00f82770079 0x1d9c140815d0e91)) (q (w 0x33460b187c4991f 0x5743a4820304ed 0x9de0ab84ad0ece 0xbd417b82c3191d) (w 0x9de0ab82770412 0x262c38a44ad99a2 0x5544818b1e9317 0x1d2458fc11d00ea))) (q (q (w 0x1f14256876702d2 0x9de0ab8277003e 0x333c3e2817d0ecd 0x9dc395816b02c2) (w 0x12b6214845284ef 0x21aa4f0c28113c1 0x189405c810507e2 0x6740e581c9001e)) (q (w 0x7b405e8391035a 0x8c13b808903de 0x27841b4803b02f6 0x14aa0bdc1ff007a) (w 0x1d40bd49e1895e 0xfc41c8845682f7 0x9dc2b289010886 0xa60148320991f)))) (q (q (q (w 0x2b4c5858b3f123d 0x6fc5a34b0b833a 0x21344b381f3098a 0x2cfe27b84d70e2a) (w 0x31f419c8029175d 0x116c59f88091202 0x12c460e819d15a6 0xda415482771002)) (q (w 0x317a667cb0b0f8a 0x11941168cd18396 0xf45858bf5199e 0x159414e422d8a06) (w 0x12c2624ccf9012 0x2cfc15b82b9136a 0x333c38a896709ae 0x32fc60e880108b6))) (q (q (w 0x140c14482770ffa 0x12c6578c1c8097 0xf41b48bf50f8a 0x1b3a025cb0b045a) (w 0x1f12116c80111da 0x2cb408f48ed9952 0x7ec4d5872b0ece 0xf413b87c5118e)) (q (w 0x30b24dac1f30096 0x3314222876702fa 0x1714430869904ee 0x27743b34b0b900e) (w 0x1cac0c0817f185a 0x9dc4da82f51616 0x201c2e285bb0ca2 0x23b20bfc1f30096))))) (q (q (q (q (w 0x8b40bf82a91972 0x16ec43086510dfe 0x201c2e2803d04ee 0x5fe40084f70096) (w 0x53c45188c512f1 0x5e43a4872b029a 0x5fc5fa802302ee 0x201c01e880909ae)) (q (w 0x5fe40084f70096 0x5340a788c5123d 0xf45fa81818046 0x228e0a7891e845b) (w 0xb1438288ed833a 0x2e624bcc17f007a 0x219c59e80a3013e 0x2cb42a6803b001e))) (q (q (w 0x7ec0e4872b053a 0x140c13b8c6503e6 0xaa440084f70b8a 0x30b41718a3d0c8a) (w 0x218468f86510d32 0x9dc3f4839b0b76 0x200427b88070b8a 0x8b44bc87c5118e)) (q (w 0x12c01e879702fe 0x28e0ce89ba8097 0x12c232817f8396 0x358c525404b807a) (w 0x19341b989290322 0x231c24e8a3d0c96 0x201c1b48bf50f8a 0x317c26a8b771b2e)))) (q (q (q (w 0x1e5c13b81cb099e 0x1ffc27c8503007a 0xe942f2422d8096 0x9dc40388c7093a) (w 0x1f145fa836909f2 0xfc426b8acc86e7 0xdcc46885951012 0x7f40d981b70e56)) (q (w 0x13e413b81f303fe 0x5ec43e45e58ffe 0xaec13487670e92 0x9dc367884d0e32) (w 0x2fd43e285030f2e 0x2b5c43446458b7e 0x19444cc83cb133e 0x1bfc38a89290b76))) (q (q (w 0x7dc27c85bf10c2 0x1dfc3fe85750c8a 0x135c29682770fb2 0x191627c8bf50f8a) (w 0xa643b38d8f0e55 0x28f44d5829f03f6 0x201c4638b9518ca 0x1f142dd86510c8a)) (q (w 0xf43cb827717ea 0x191640485bf09f2 0x6b40078079123d 0xf45c982f10392) (w 0xf443086ff1972 0x2f400746cf8b7e 0x8c0a78b8d123f 0x13e401e82250d9e)))))) (q (q (q (q (q (w 0x202402585e50ffe 0x19a45638c448d9f 0x22ac0bb814f02f2 0x168437f870910c2) (w 0x301c605854d0552 0x1b3c5ca85450506 0x202426b85bf0c8a 0x1ffc27c850304ee)) (q (w 0x12c11688010bca 0x6b445182f48a8b 0xf45ed82c50c8b 0x1b3e69081ea8cd3) (w 0x23cc14e8299176e 0x7ec1b948a38aca 0x153414e43738f8a 0x214417185830552))) (q (q (w 0x12742dd87130ca2 0x1f144518807118e 0x1514334836917ea 0x9dc11688010bca) (w 0x12c3ff84f90a06 0x544432422d807a 0xdcc364858f0a7a 0x2edc0fe81ab036e)) (q (w 0x72c3ff81ff0e56 0xf4025822d08ce 0x1fec2178c6c86e7 0x2e4c1548865020e) (w 0x1acc38a45458396 0x120e2df84f90906 0x21942a281210ecd 0x127440384410a7a)))) (q (q (q (w 0x1ffc27c85bf0906 0x72c0f5819108b6 0x263451e412188ce 0xda43e288c7100e) (w 0x4844048d971a42 0x1ffc27c879704ee 0x7ac0cd81ad0322 0x8b423381cb06e6)) (q (w 0x7b444f804b007a 0x8b423381cb06e6 0x1152090c04b007a 0x10a45a1422d9a06) (w 0xdce13b87e90ff6 0x115a220c3a508a9 0x9dc1f884838736 0x160e09088048a8b))) (q (q (w 0x17965fa83691451 0x19a640084f710c1 0x11a22f2c5e50fd1 0x140c0e58c5f15e6) (w 0x9a43a488c7007a 0x1452451c7c50f2e 0x15342d082dd0772 0x200427b84d70b22)) (q (w 0x231c13183691146 0x179437f86d10f8a 0x14562c1852d1012 0x14542a2c5450fd1) (w 0x14562f2869906d2 0x210c4378af30ffd 0x14640ee8acf0d9a 0xc14198832710ae))))) (q (q (q (q (w 0x1fa427d839b08ae 0x1dfc3fe8433086e 0x9ac5fa82770fb2 0x15142cc86d104ca) (w 0x160c2f286990a2a 0x1f143cb82690e92 0x1fa2182c369118e 0x1a6413b83051686)) (q (w 0x146a182c7670bca 0x18fc0ef83a50772 0x5ec39581fb05ca 0x16642a283050252) (w 0x191c34c86d10a2a 0x9a413287490bca 0x1dfc3fe8263118e 0xf4144879704ee))) (q (q (w 0xc163e28bf506d2 0x19a412781cb1279 0x8c42f14327917e 0x200431f84f70e26) (w 0xb8c173892703b2 0x4a416383270c8e 0xa2413b877f0ffa 0xed432943b98b32)) (q (w 0x32cc22a841d0746 0x1fec4ed88fd0856 0x93c10882a3020e 0x63c27b87131166) (w 0xaa40ec82b51002 0x1a6417182e7124e 0x1f643bf87fd0c8e 0xc141dc876704ee)))) (q (q (q (w 0xda45fa87c50b06 0x32321dac03d0f2e 0x72c5d58861168e 0x1d9c1da83270cd2) (w 0xda401e87970772 0xc9e18287c517ea 0xed613b88a9124d 0xed4334869906e5)) (q (w 0x1f1418283271012 0xc1601e836917ea 0x1fea193c9ed0079 0x1d9c13b87e91aae) (w 0x1e5c1278211064e 0x22ac38988b3060a 0xc9e40084f71106 0xdce13181fd17b5))) (q (q (w 0x7cc1018b5b12fd 0xdcc4048cb905e2 0x1bfc19382631002 0xf438a86691252) (w 0xc9e40084f7060a 0x233c52f8c07100d 0x9dc21c84410d36 0x15345e043738b96)) (q (w 0x20246d488071b22 0x140c178826306e6 0x1d240b987671002 0x7f40bc872b02ee) (w 0x11021b9c03d0046 0x32e421c87091156 0xdcc1dac2c51012 0x5cc0bc87670e56))))))))) (q (q (q (q (q (q (q (q (w 0xf42e583270046 0xc9e400830504ee 0x21a21dac2770769 0x172c27b8277110a) (w 0xc9e19385828773 0xb1462f8c6f08d1 0x52c26844338396 0x146e46281f0886f)) (q (w 0xc9c09084331b29 0x486182803d0a06 0xf40e581fd03d5 0x2002182c1210322) (w 0x5cc3b383050772 0x1c140bc872b074a 0xc9c1b98582864f 0x301c57a4327860a))) (q (q (w 0x5e41da872a86e7 0x1d9c18288010046 0xb1440485bf0586 0x32e21dac03d064e) (w 0x16fc1da88610dfe 0x13dc19382c51012 0xc1601e83051002 0x1d9c40484391ad5)) (q (w 0x1ffc22e81da864f 0x151446c8af3100a 0x1bbc0bd83270b32 0x7ec56787490e56) (w 0x9a41358265048a 0xb8c1728263118e 0x9dc3bf87fd0552 0x1f1409085030f2e)))) (q (q (q (w 0x1bfc34c86470976 0x13dc5fa87130dc2 0x2dca1dac30506d2 0x2bcc14e87ff0a9a) (w 0xa40f743b98976 0x1ffc19d849903fe 0x12ec235880508ba 0x1c6428784548677)) (q (w 0xee42d982450846 0x28ac0df84c509aa 0x484281879704ee 0x1b8438a89670f8a) (w 0xf427b8bf50e26 0x201418283690a8a 0x91609081910676 0x150c56481410791))) (q (q (w 0x914025856508ce 0x12ec18283690a8a 0xe8463c4245807a 0x63c2f086531912) (w 0x7dc1fe8401056a 0x231c632850705c6 0x1f643bf87fd100e 0x2fd41b4879704ee)) (q (w 0x27c219dc3050f8a 0x100c22b422d845a 0x8b464483a18746 0xb8c0fb82b50bc2) (w 0x9143a48269184e 0x1f643bf87fd0676 0x2fd41b4879704ee 0x191c27b83050f8a))))) (q (q (q (q (w 0x552122c3b50d32 0x4740b882b580ea 0x18fc11889cd017e 0x9a461382e303ee) (w 0x9143b3817b0e92 0x1e5c13b877f0ffa 0x2fd41b4803d0512 0x191c27b83050f8a)) (q (w 0x30fc22042458b32 0x91439581fb074a 0xc143e2836904ee 0xed4368869909ee) (w 0xcee0fd8d2c848b 0x7dc11683a10795 0x1d241348c271b6e 0x135c19d872b02f6))) (q (q (w 0x1ff41228809064e 0x1e5c13b87d90efe 0x1f145fa83690a06 0x191c27b84bb060a) (w 0x218437f86d10d32 0xc145fa836909ee 0xb1c0af876682f7 0x31f4515815f8552)) (q (w 0xc145fa81b3036e 0x72c0f581f30d92 0x20040908191007a 0xc1428a41f782f6) (w 0x9dc3f484fb0e32 0xc143e28bf506d2 0xf40e581eb03e6 0x5ec40081210322)))) (q (q (q (w 0x32bc63241f783ee 0xc145fa815e845b 0x72c0f581f30d92 0x20040908191007a) (w 0x72c515415f82f6 0x9160bd8801007a 0x8ac432804f172d 0x200409081910d92)) (q (w 0x14da027c03d02f6 0x2194108815f06ba 0x2014122804f0246 0x249c323892f100e) (w 0x5ec40081f7118e 0xc141b48bf50f8a 0x116c116803d04ee 0x72c0f581f30f2e))) (q (q (w 0x7dc40381210322 0xc143e2817b1002 0x912027c03d04ee 0x292c3ff804b02be) (w 0x13c2678c5f09aa 0x231c493864d1252 0x7ac0f981f7100e 0x1f140bd88010396)) (q (w 0x644182836917ea 0x9dc01e85030242 0x13e3858c648097 0x9dc0e581219002) (w 0x57c4ae812082bf 0x9dc01e804b1006 0x72c4ae41218f2e 0x1fa456087fa82bf)))))) (q (q (q (q (q (w 0x276c0b98c2f0ece 0x189422e84c50d7e 0x200440282770ffe 0x7de4a8852a82f7) (w 0x5e4395885b0936 0x98c6c9874905ea 0x81416282f10fd2 0x131c1a587fa845b)) (q (w 0x1fa4116871512ce 0x2e4c0df815f1002 0xb14102856d09aa 0x13540bd870b0aea) (w 0xbd45c981bf0ada 0x8140bdcd93058a 0x57c40081210f8a 0x15d401e804b1006))) (q (q (w 0x57c0bd88008243 0x15d401e804b1006 0x5ee2e3812103e6 0x7da116c3370051) (w 0x12c40181f7895e 0x9162e3812103e6 0x6fc26284d50d4d 0x259c1718a3d0552)) (q (w 0x117443087150c8e 0x231c12287ff0c4a 0x7cc0bd8bf50f8a 0x9dc2ba85c70242) (w 0x200c0af8801100a 0x335a090c03d0096 0x5ee0df84c509aa 0x13bc2d48c7f0e91)))) (q (q (q (w 0x28f45db852504d2 0x9dc0bd8b931656 0x191c3e2803d0f2e 0x2fd438a896710c2) (w 0x12c401859706d2 0x1ffc312845d0402 0x307402588031002 0x20140af8121100e)) (q (w 0x4860258803007a 0x201c2558a971421 0x162c54e8a4282bf 0x2a5c658417b900e) (w 0x12ac090815f02f6 0x57e0258803100e 0xaa426880571769 0xb9c32488cf0b42))) (q (q (w 0x8145fa87c5118e 0x16f42ba827703e6 0xf40e584cf09aa 0x72c5a3804b1006) (w 0x13c3e24057807a 0x1e5c13b81f3040a 0x28ca027c04b1006 0x13c400417b8246)) (q (w 0x218443b404f80ae 0x9162ba8bf5118e 0x3492182c8c503dd 0x57c1ae8057009e) (w 0x484404804b1006 0x6ec5ea8ac6809f 0x8140e5893500af 0x7b45db8bd482bf))))) (q (q (q (q (w 0xf40af8327840a 0x9120afc04b1006 0x72c31289350936 0x16f40258803007a) (w 0x169c32342459012 0x9145958935124e 0x12c401803d04ee 0x1f145fa88090b7a)) (q (w 0x319219dc575118e 0x1f1419d81f31232 0x4843cb827702be 0x24645f7415f809e) (w 0x134c1c883450fd2 0x7b461d852b00ce 0xcee02588031656 0xda45fa8ccd13ce))) (q (q (w 0x4840258803007a 0xd760af8807009e 0xc9e193820513cd 0xf40af880706ba) (w 0x57e090804b1006 0x12c40183270079 0x197418987e8864f 0x131426e84db0bc2)) (q (w 0x126c35989670902 0x189449a845d0e2a 0xcec0df81cb1002 0x1f643bf87fd007a) (w 0x155c3ff804b1006 0xc9c5fa83690aaa 0x804404854f100e 0x200c090804f02be)))) (q (q (q (w 0x11a2027c8050096 0xf4027846b18ba 0x192a027c04b1006 0x5045cb40a5814a) (w 0x30b442e81218a9a 0x14ac1c8880704ee 0x98c2cb81ef00a2 0xbc40d681bb0502)) (q (w 0xf402782c50416 0x262a0a0c04b1006 0x1fec0afc4ff0696 0x6fc1b484d50fd2) (w 0x8045c981cb1002 0x2fd401e82010d4e 0xc4e02588030282 0x31f41318a27191d))) (q (q (w 0x1f141b48277096a 0xcee13b8892864f 0x119c186829907ad 0x14ac4f084b71656) (w 0xd741c8833a86bb 0x8041638767009e 0x22ac0258803007a 0xda446382e30c9e)) (q (w 0x2fd43e282770552 0xc9c4b08a8f0282 0xaa40258803009e 0x115219dc14117ea) (w 0x108c2d585290722 0xb8c32788ab0676 0x13c13b8327118e 0x5043e28bf506d2))))))) (q (q (q (q (q (q (w 0x12c40182010552 0x149405282e2864f 0x15942d48807118e 0xaa410083270a9a) (w 0x12c40182770626 0x1f145fa8369009e 0x30b45c040a58282 0x218434c82770266)) (q (w 0x1d9c59581cb0c4a 0x7f416184b5095e 0x200c05288090b82 0x28ba0a0c03d0096) (w 0x12d425788c70c4a 0x12c40185c104ee 0x29440484bb0f8a 0x2caa0a0c1410552))) (q (q (w 0x50440081cb0402 0x5060258803007a 0x201c4b6885b0fd1 0x4cc25a872b0e92) (w 0x2fd401181fd02f2 0x200c01e87970282 0x2e020a0c49b0096 0x484122431392b6)) (q (w 0x2e4c47581c9158e 0x50401e80a5009e 0x12c40184af100e 0x12c40184b50376) (w 0x48602588030402 0x21a20a0c04b1999 0x2e3444842458852 0x7b4013817b10ca)))) (q (q (q (w 0x48449a81cb03d6 0x12c401804f014a 0xa201ec03d0282 0xa648381ef1352) (w 0x1c042d2404b9822 0x2960ab884c809f 0x48601a80230f1d 0x5061f983f50cb9)) (q (w 0x270a0bdc66f0cb5 0x1972193c6470de6 0x2be219dc399072a 0xd761fc8457119a) (w 0x347a1cac5c11985 0x26c432d439989f6 0xd4280886a8743 0x13e158804e874b))) (q (q (w 0x17621dac9bf07d1 0x2eda1dcc2bd057e 0x357a1e5cc290392 0x36c06e800f11c6) (w 0x1dc01243d78d7a 0x1af41eb825703e2 0xff60e48948804b 0x2bea012c0250d7a)) (q (w 0x27e42dd44019436 0x110610a89ea8867 0x12de38d826d0e6d 0x136e00780db1551) (w 0x143e1f685e718e1 0x15161fd85158192 0xbec17f84c30fbd 0x20f454c8cb08aab))))) (q (q (q (q (w 0x98c134826b0eaa 0x160e15885a48aaf 0x169e1b081b71131 0x16ae16381730e09) (w 0x34a2f1c2c71095 0x59c5c440d381b2 0xb1c37b40d982d2 0x18960e78b908bcb)) (q (w 0x28c231fc39b1389 0x12fc3f446499186 0x1fac3fa87f10fde 0xb9445a8a228c9b) (w 0x1af61fc871a8cd3 0x34fa366c31711d1 0x18543e246f781ba 0x1c060e48be28c2b))) (q (q (w 0x34a237bc6f704ae 0x15c412f470b82d2 0x15c637b822104fa 0xb5a3b3c5c710b1) (w 0x9d60fe819904ea 0x7b23bfc67d1021 0x36ec2294797829e 0x210e1cd883a9003)) (q (w 0x212e698839b1869 0xfb242cc39f0719 0x22161fc88778192 0x1fe46718c351975) (w 0x301c6098c590552 0x224e3a380350f5a 0x1fe46838abf12fd 0xb5460980f49133)))) (q (q (q (w 0x1fac228855e9147 0x1bac01e8a31079a 0x34746c682bd0c16 0x1a6434d88c3119e) (w 0x341c44c845503f2 0x1fc40fe88a30ff2 0xd43d687ed0b6e 0x1d9439481570efa)) (q (w 0x1fcc0bb874702e6 0x90464a817910fa 0x182e16a80f50aea 0x1d940bb814f1125) (w 0xbb421b46eb82e6 0xb5407a860b0dd6 0xd43d68241192a 0x10de46286c885db))) (q (q (w 0x182e01a8c6f0f59 0x7e45c981bf17bd 0x135c10c855b03e6 0x3d46c887f91132) (w 0xd43d687ed05aa 0x115c3b2877d0fae 0x15343f98bd70b6e 0x1fdc3a3826d10ba)) (q (w 0x33fc1208c9502ae 0x341c6de41f98fe2 0x1fc46c881f90ff2 0x1a6c2a688cf0c16) (w 0x9b422b885d1a36 0x21f417687f719fe 0xd43d685b70fe6 0x5e4394817302ae)))))) (q (q (q (q (q (w 0x90464a81770e8e 0xc4a0fcc2d501ea 0x8663fc89350936 0xd43d685b7058a) (w 0x8662db821885db 0x2cdc42e854d16b9 0x8640dd852b0722 0x33fc13682ed11d6)) (q (w 0x1d940bc81570fee 0x32540bb874702e6 0xb5407a82050482 0x165c61d421983f2) (w 0xb5407a82050432 0x72c3cb421983f2 0x1eb40fc82050432 0x3d41208035192a))) (q (q (w 0x30640fcc79505aa 0x1eb40f382a68433 0x48c10f8261006a 0x1eb410c8079001e) (w 0x7e41e581f9006a 0x1eb210cc0350f5a 0x3c03b8035122a 0x7e410c80dd01b6)) (q (w 0x3c09281c916a2 0x1eb410c80dd01b6 0x97a0fcc03503f2 0x368c56342198dee) (w 0xc4e1fb845285db 0x9f410cc21904b5 0x36841b4419f833e 0x182e2b285428797)))) (q (q (q (w 0x2a82375c5c11701 0x170425646f78b86 0x1e5e27d8858895b 0x7e2241c5cb0905) (w 0x25cc0fc47ed974e 0x217651281f890b3 0x1aea42dc85b03f1 0x10bc58046bb8b82)) (q (w 0x16f62de8c4c9127 0x199a44ccba903f1 0x174c0fc4667806a 0x14e02981f88ba7) (w 0x7e2451c2831559 0x35c448e46b18d62 0x22d627d88fa9153 0x1292304c1870c11))) (q (q (w 0xd402744a588de 0x15161368544809f 0x27722dfc5bf1a5d 0x8040fb48c78b82) (w 0x5ee27f817a83ef 0x141a334c5cf0cd1 0x38417745078b9e 0x23a61b48d8a91b3)) (q (w 0xdca000c0030001 0x58c09c40038396 0xdce2e486d68273 0x172616d836905c9) (w 0x348a169c4ff05a5 0x172c45a45c58b8a 0x13e2e1804e8daf 0xe622dfc4f70b7d))))) (q (q (q (q (w 0x1dc0a243998b96 0x60028000828b 0x4e22e1c4290e0d 0x24cc4db41398b9e) (w 0x12c423347079136 0x23ee51d83ea916b 0x176a48ac3f70ecd 0x34dc3fd408f811e)) (q (w 0x24763378b83071a 0x24ce43589f7133d 0xfe468684290e95 0x316249ec45708aa) (w 0x12b24accbb512b2 0xebc20e495b92b6 0x13d627a805892bb 0x1e9a33ac4eb0ce9))) (q (q (w 0x251e4208759128e 0x1ef20a1c2cd0285 0x219a4b0c74104e6 0xb1c08f496d84da) (w 0x25ce0d58a04823f 0x28e24bcc0190ba1 0x18fc3e746758cea 0x1f0c3e587d30e86)) (q (w 0x1fdc1cc88388c7f 0x34f40d98a889317 0x6dc676498d8332 0x66413e860304b6) (w 0xb5c26583d09333 0xf46100819919de 0x1fac3fc8cff0cad 0x26d621487f89363)))) (q (q (q (w 0x26ee2338c111695 0x41c4ae49c383fa 0x1d7c15d87be92bb 0x26d43f549139226) (w 0x1fdc280882a936b 0x1241bc8350938b 0x252c04a801d06b2 0x24bc1f5841b083a)) (q (w 0x10a41dd88c30d12 0x22e414b435187ee 0xd661dd82150842 0x179e12a85e707dd) (w 0x11a429d82111191 0x1f2a45cc52d08b6 0xf24eec7cf09f2 0x1d3a00fc01f04ea))) (q (q (w 0x2a0c1f5879d0192 0x1f3c1cd87c293cf 0x277e10089de93ef 0x27e606a80790061) (w 0x169459081dd0bb1 0x74c30441dd85ca 0x74e1498291008e 0x310a149c1bf05a5)) (q (w 0x135c5c246098a9a 0x286e27f876c940b 0x249e1b489270e85 0x14aa50dca1b0ec9) (w 0x12bc5a082010096 0xfec193404b9a8a 0x288e0ce8a16864f 0x2a2a512c2c90e09)))))))) (q (q (q (q (q (q (w 0x9a43e3404b8096 0x173439a4a278e96 0x1fd2514c7d1106e 0x28ce3f487eb173e) (w 0x1f1c40a8cc90e95 0x1daa51cc3690ff6 0x21d63b7877310ea 0x9cc3ae82750ec1)) (q (w 0x64c2444a3b84da 0x188a18ec5b5063a 0x23fe1dd8af911fe 0x28f608882af1611) (w 0x1d4521c16b0e6d 0x2d82525c15702aa 0x267c4358a0d0856 0x5cc0bc8a0c94bf))) (q (q (w 0x43c0858620941b 0x305c263897f0032 0x1a24495892917ce 0x2d0c34c869f11ee) (w 0x1c9c399887d09ae 0x18861a5843909fe 0x267c494c3f90e55 0x1c6c21c84ff0b82)) (q (w 0x188447b8be892ff 0x21f45a18d4b0d32 0x188621c84ff0e66 0x2a3e0ab817712fd) (w 0x2f9c00c85ef00d9 0x42c34c88f70716 0x13fc4ff8455021e 0x2cf45ce406d8696)))) (q (q (q (w 0x14bc15481ed0e6a 0x167c2d28107037e 0x106c60b84c3098e 0x1a6c344892b119e) (w 0xe2e1a584ff0d32 0x13541c5892908a5 0x1c6c03683910a52 0xd4391820502ee)) (q (w 0x170438f8727151e 0x1b60ab86210872 0xe2e03682a90e09 0x82c0998c8112fd) (w 0x4a41c5897b0e66 0x13fc4ed88cf085e 0x9d403685c10046 0xe44595852a80db))) (q (q (w 0x22c40f6806717d2 0x305c399868f040a 0xacc08881bf1176 0x13fc03687231126) (w 0x32c645406d885e 0x22fc56883ea8717 0xdbc4db452f9186 0x58c3a145ef9136)) (q (w 0x30043cf46218e76 0x224e1fb886a8e3f 0x3fa45dc89110c9 0x153c5af49298172) (w 0x162460d830c92ff 0x2a762f48290951f 0x21aa550c4290c3d 0x158a556c39d02ce))))) (q (q (q (q (w 0xf5407f4abf8dde 0x207c49087fc81ff 0xf56239846d1016 0x20aa3fec3f707d1) (w 0x97a490c7ff15d6 0x1a041f54ac18376 0x1c9422287ce87d7 0x3fe1ec80fe888b)) (q (w 0xf0a1ecc2cb0b61 0x8844cd8939014e 0x171c2e08cf2814f 0x315c489499b86d2) (w 0x69c60f4ac98552 0x11f45014acd96ce 0x1414285887888fb 0x22b437b450b8b82))) (q (q (w 0x14fe25a853e90f3 0x1e7c2e182010f41 0x5344628a4703de 0x301415d814b029e) (w 0x7e42dc8bd90046 0x52e07a82d50b32 0x98c4b086090f71 0x1bfc1748d650b46)) (q (w 0xb4c363892b0ca2 0x1edc3af8d191ada 0x7cc48781bf0392 0x3c02880771592) (w 0x16dc01a80dd01ae 0x11ac111845b03f2 0x2db22e1c599034a 0x11ac2e18b57131e)))) (q (q (q (w 0x2daa2e1c1a501ea 0x11944c487bb1772 0x52c01a81a50b86 0x3e419189fa8b87) (w 0x170c304c677034a 0x27ec07c45c38296 0x9f43de4a038932 0x22e449786f30b7a)) (q (w 0xd400f87410776 0x26244a48bcd04c6 0x2e5a2dec52d08d6 0x25242de86c91552) (w 0x11ac0d2898916d6 0x16f62e1852d0c12 0x72c0a7814d0a35 0x170e01680f88a37))) (q (q (w 0x1e7a0a5c5bd0295 0x300c28d84290bfe 0x1ddc3c9815702e2 0x16dc01a8bd90046) (w 0x4a407a82d503f2 0x11ac30445bd8296 0x26245cb86c89593 0x5144a44ad19ab2)) (q (w 0x4745688ac9131e 0x1e44a74ad7834a 0x2cec3914aeb801e 0xe3c19d806b0f72) (w 0x175c30083190712 0x19c43488c17022e 0xb4c1d883bd0d8a 0x1dc48781bf0d86)))))) (q (q (q (q (q (w 0x182422d8aeb007e 0x1edc564834b0446 0x1de40d281f90b72 0x7c01a87ab0f66) (w 0xcee2328608807f 0x175c18c80c707dd 0x1a4420d841d069a 0x22e404686e50d02)) (q (w 0x2a441dd8949001e 0x1d0419d87bb0c12 0xfc4c48b6b179a 0x2b5c3bc87ab003e) (w 0x4a40fc8035034a 0x31c1a685d6807f 0x19f424689c90186 0xfc0a546098776))) (q (q (w 0x306201fc4290b7a 0x16f603c814b81ba 0x46e08d8119001e 0x4c20a5c14b001d) (w 0x177c11186ab0322 0xd3406387bb0d5a 0x274438786090d32 0x17fc1ce8d3308aa)) (q (w 0x55c0b887230852 0x240c06d874102aa 0x7c18b814b011a 0x4a40fc85b90b6e) (w 0x46c01a87ab0ef2 0x5ac36084548263 0x7e42db8429073a 0x19c03a8723003e)))) (q (q (q (w 0xd401f87b50262 0x3372098c0f51112 0x26240e684d30d5a 0x27443db8699068a) (w 0x34cc1ce85ff08a6 0x55c0b8816f0e46 0xc5c3d587790252 0x34cc400414b803e)) (q (w 0x55405f80d71a9e 0x7c18b84290296 0x222408d813100ee 0x16e42db80350f6a) (w 0x46e01f80f503f2 0xa9c0f882570d69 0x4c60e480770012 0xfe4304414b823a))) (q (q (w 0x182603c8c1884af 0x87c5548cbd054d 0x52c4a48609001e 0x2fc20a5c11b023a) (w 0x300c21485ff0c4e 0x1ddc3c9815702e2 0x7e42db80350046 0x46c09480f505aa)) (q (w 0x68c471411b8296 0xb4458c414b84c2 0x16644a480dd024a 0x34fc4b541718236) (w 0xb4469f814a85a3 0x18240b885990236 0x494098417182e2 0xd540b8c1710263))))) (q (q (q (q (w 0x300c36987a085a3 0x224405e8a550402 0x16640fc814f12d6 0x3d416a8c050046) (w 0xb542cc8a470f3e 0x11dc571435581ea 0x272c2468a2d0a9a 0x1e742db89ad007a)) (q (w 0x3d416a87a3007e 0x1e7c38f81f90696 0xd543d18469176a 0x3d416a803f05a2) (w 0x3014217802302ae 0x7c2168c11b02e2 0x2403b81c90d6a 0x5c4011814d05a2))) (q (q (w 0xb4647c888882e3 0x16941aac3910c59 0x1acc37f865b090e 0x16dc34786891162) (w 0x10be0fc83170b72 0xebc1dd8c510f75 0x3c00f842f0836 0x1ed44a781910346)) (q (w 0x119c0fc834b006a 0x15740c7442f8976 0x2faa23bc49f0cba 0x2f34614455d80ea) (w 0x1444391460981ae 0x150a288c15702ea 0x18b607a888907a2 0xb441c78067085d)))) (q (q (q (w 0x16e431687b70696 0x1d7c47b8a570a9a 0x1eec54183af1226 0x114c34c88c31572) (w 0x16dc08d8d191ada 0xfc3da801f062e 0x166401a8d3303f2 0xb4607a81711112)) (q (w 0x1ee436b80671831 0x230c1f680bf05a2 0x34646b684530d32 0x7c18b85b70236) (w 0x34cc0fc803f0f6a 0x3d40b88889006a 0xfc3048888807f 0x2ae201fc0f502e2))) (q (w 0x6745d8411b919a 0x1a644618885061e 0x16dc0ae83f908a6 0x354093815482e3) (w 0x30ac0aa412780f2 0x10be0ce80f885a3 0xd43a08177024e 0x60988ca))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,76473487395726996782145707),(3,1338782651207984607975840436797446),(6,11812429963),(10,67963555881682433734205539306254295058),(15,1523798),(16,127242025229758921382625287),(17,102816552321087),(18,1532087),(20,1085494517816492198),(23,119309226336310),(26,516155),(30,1491030),(31,105561505620031),(37,1917039),(39,4612181473766201106491),(40,11812520075),(41,299615645461891783584133873686),(43,15637946544),(44,129758144512204),(47,616559730283776518244101374091),(48,1085496715766096032),(50,53198639723788536736989320),(54,477888381105830866381948821520),(55,129204428611723),(57,7674638256168789745799),(63,3167086949730206889318536343312767618132377617),(64,673463562802440916150167601159),(71,282280554242613596177798807573),(72,480499971768766437902993168416275446366237),(81,15503999146),(82,48663987101403391227035696),(83,133605830910135),(85,139104395673785),(90,3122240455364105195389349438561857214248787978),(91,10537361542),(93,75263491412736369298186390),(94,11812323463),(105,100615582834826),(108,1089968424253399065),(115,4612082370932885618717),(121,106115422748829),(122,12885426239),(123,122407096840672632358789126),(124,127008760971398),(125,8006720191238593806480),(127,7859263322892843270280),(132,1585333595462557769),(134,87971266215951),(141,106691946796048773169209423),(143,1139544308938154118),(144,100066296062006),(147,837757502091370631),(152,102816619257919),(153,12953452697),(154,703177749821795129833250037772),(156,2292184662247784636626975202754589),(160,15052993573043837698114),(161,623988277804297944960393756820),(162,1532043),(163,11585073225236054728730),(165,842273747578871958),(175,38689611206323248063561770),(184,4929207435324680717250587936399385),(189,316944992623171196288982704190),(190,12953297049),(191,129208120262843),(192,1040437629345513535),(193,8892127869183204720784),(199,1819509228529090594),(202,161631833481222),(203,161635054706694),(207,136901748514951),(212,1040432681274458250),(226,316947410733069348378386087962),(227,18136064262251954405949466),(233,777458384895057663468415369265),(234,37782621486523369612615690),(235,16712081644),(237,921139219441970303187357696050),(238,4326861850884377005263532365592738160592568352),(244,106114684608672),(251,16175128802),(252,639039),(265,11812347947),(268,102816686727334),(269,34458075451054643992690706),(270,14352080331592878678034),(273,133602945056915),(278,14027382927),(283,1116992773347090489),(290,38690238409132553137537056),(294,874016801191291753827765051447),(299,1427404237882711378977389517996276103392755737),(314,1581239),(315,704545),(316,129205234262192),(322,1121523865061171353),(328,1414163272303001642),(329,13356212883732445225039),(330,1414163272302936090),(331,1414162721943142426),(334,1139544862251368636),(336,1139516821147631786),(346,87971266216081),(360,7121271966603282694294),(361,13355924648408021327914),(363,101167352119462),(364,284757342233196325944519417870),(368,11806479192865622130736),(374,12323474436581845762127),(375,105563317551137),(386,8523238031951221866559),(393,12987084355170455969824),(397,12322888955985366491143),(398,108203620579404971728363527),(401,127008761127095),(403,8356949506672030891834229574074393),(405,1099011914909302966),(410,108203104102101054196080678),(413,133606435250359),(415,136903225057464),(424,68623930883212988432957599034452271138),(425,3724374190010358685525486784792619268230922306),(426,132498466873425),(428,284753715308100463677694885914),(429,12322920488329584156742),(430,316947410032070549528281030678),(432,1139543212648169648),(433,132506654941329),(434,126034501605920164077453324),(435,129758144512209),(436,1572993),(437,129207784546474),(438,9335137998013873062076),(441,5131994359915222907970864323952672),(443,1499289),(453,93694961032858202682998803),(458,4612181458371024781341),(460,508955141706596384),(464,2596413379569055351506290824839247),(466,38689426653308070734028832),(467,132505379938449),(468,11141259406),(474,465522895143708307142464802077541291606022),(476,14315236406131708674077),(480,963152110539021030930667094022),(481,133603213631638),(482,3813882065134531181969828853543102339344777250),(485,16241401970),(488,132506923589815),(490,24832262245),(491,12550856882),(492,9335151500565276999836),(494,1135044011469766832),(495,6789199044230358679700),(501,1932092624492707862),(510,102816619520151),(511,15052993573043099418649),(512,34760011924706101771714630),(515,38689684993303390856921130),(520,16644776088),(521,511805950012342414503419243233543486767170),(535,15503999110),(536,329433378858387592948555920636767428378656),(537,38689684790617766514442262),(539,8671010148971816534079),(541,2515266406971510306941989988876316),(544,38689869474233485082574874),(545,136905574195408),(546,106394327428013047157358624),(552,284754017687187878264692801561),(556,1094503917570801798),(559,194620672491619),(560,194621209362531),(561,194621209395299),(571,4549901937576752113299368082287969705744760866),(572,132506990542993),(574,1751961284989214726),(577,1585329197147611168),(582,38689020838453646253965344),(583,599233709660911500678794788878),(585,12765664862997775466522),(586,16174743735),(592,103372086837060417840930838),(594,33853797224871843798024226),(595,1621361843598311496),(596,297139463225707137219013705794),(598,1585335794418778144),(601,6368958896100940945220406138470442),(603,9150269686871960772624),(604,9335174031210079256728),(607,111829881547431942942285874),(608,8458081755156015649691427482067026),(616,129205234262170),(621,842273746773426310),(626,277331515939597768003812868140),(627,4103511361042210299972455345268493553081122850),(634,1135039063265132748),(643,36574175403855696391241760),(644,105563586011200),(645,37783101327067960268169248),(647,284752808613717738307371589654),(648,871566008648060506637989437498),(649,131957100691567),(650,284752808613717738307371589657),(653,1058472918575751231),(654,15906709713),(656,8892380109250009637006),(657,1121528814205796553),(663,8376924879037196996799359030321174),(666,1121528813870399705),(668,136905372565657),(671,136905372664016),(674,36574249186331140179812377),(682,1630431715351429187),(683,599235825318070393513273925687),(686,1499281),(687,13724918087124272185396),(688,13724936101522781667380),(689,13724936103172250435636),(694,1139547061408858300),(696,1135044007845879987),(705,114852675792881974466060347),(708,1094503917571219669),(710,7084369463005371957271),(715,139104932995265),(723,139104396075216),(725,139101174456477),(733,237503102435390),(734,1499271),(735,4612208498113751253054),(737,1040455772092547223),(738,4464621029226359275576),(740,11806208975238779502624),(742,13577312602188029632529),(744,14351864145614343323654),(745,31133086873890826404233238),(746,14499438098204019736582),(747,163425615864559321056148537350),(748,1747451634491162658),(749,282280554242613596177798807570),(750,14942159955973048975366),(751,15089733908562725388294),(752,1842027226665943074),(753,139100771664029),(754,139100771729565),(755,215426352397781691466688806934),(756,3547451),(757,1860111448459337810),(758,262474119589653374185372729350),(759,1121528813870227632),(760,3547409),(761,9298028310144627245212),(762,3186967),(763,3350807),(765,3449113),(766,3547417),(767,174242352154171129044871674471803426930705),(768,3350811),(769,16711606448),(770,3547421),(772,601709892007862232111934595096),(773,1139547611231699154),(774,128452353245149422426865676),(775,3187043),(776,3186983),(777,255042247670909146303851315217),(778,12618437700773613142038),(779,37782916756028488824389661),(780,16712081591),(781,3350823),(782,14647165200672710262850),(783,4464607512380096249918),(784,864776900562919448),(785,12765561280206010277917),(786,129205234262155),(787,15772115105),(788,2892087),(792,3547447),(793,3383611),(794,3416379),(798,14020088512500852293692),(799,614090803521092542702476001312),(800,3350845),(801,106115489833105),(802,106115490062512),(804,1860034480363200537),(806,13651680614313187983410),(808,3547457),(809,14942313105852063088706),(810,16617114724944771795730637837180223498),(811,4612181464420083810336),(812,134156727894228),(814,15052993570294320398402),(815,1116998272919207993),(816,12416499858),(817,4169450606598893985824),(818,11585118278274758623261),(819,96718788228419618752167965),(820,309520072027714082450652397600),(823,184176788488254),(824,3514703),(826,139104396075234),(827,127008761233591),(828,9298244508215709925542),(830,316947410068982056475947171862),(832,3514711),(834,127005942538416),(835,38689574245281106435366974),(836,3383643),(837,2332704912893443004169322554933273),(840,3514715),(842,139101174431901),(843,128655344197808),(848,1544805047106994256),(849,4722861911817964634138),(851,1139543212715114672),(855,264950301862821598836293976102),(856,34155954829757058545614870),(857,3481959),(858,6899834467178045816895),(860,284758853980834210783664201807),(861,4612208486017848016928),(862,684626314170916880),(863,3416427),(868,129205166981262),(869,11811512359),(870,103367400792108542871592982),(871,9335174031207260618922),(874,3088753),(876,828750302836629639),(878,9298280542513307254996),(879,3416435),(880,3449203),(885,1585335794216992797),(888,1139547611097522392),(890,37783396492987538130534425),(891,11806479192865622130720),(893,15089999657227778498594),(894,133056611369071),(896,12550717579),(897,309519165997517732023196090402),(898,12953551008),(899,9298280541963685781680),(901,684609271203635233),(902,4722861929412097081406),(903,38689020824942297481789462),(904,38690238436164598141517886),(905,230906032668734),(906,233105055924286),(907,316947410474810426097557692478),(908,38689684804132414089986080),(911,8634112154473641828406),(947,4464634533977927385120),(954,1134992876326314011),(959,4868095252287207758070364265250838),(963,72539681625894416395173932),(971,12322933991431280402446),(983,136351924822074),(1014,3948013093976497405969),(1022,1540297598853333062),(1057,1135039055814860879),(1058,1504264403250921542),(1059,12323542065895017365574),(1060,16108011631),(1061,131951596609617),(1062,38689684804132414358421536),(1063,106394622792095409355063328),(1064,3449209),(1065,123616354697178089867608098),(1066,1094503917638443206),(1067,1657386792527921231),(1068,3948013093976497332238),(1069,4464580474837332598801),(1070,27808651527893742229381134),(1071,76169410680890284292161568),(1072,227057741971518),(1073,38386042693122816755359914631568482326),(1074,129205167079578),(1075,38690090862212007122681912),(1076,4722861929411560063008),(1077,4722861927212536807456),(1078,138554169442397),(1079,38689869460746876463071270),(1080,12765664863547799822362),(1081,38690090835187110823575608),(1082,614090803520930393326292025372),(1083,12617969311017995788313),(1084,13023964301730452537376),(1085,38689795687281930933878832),(1086,16107307089),(1087,309521584070549424160954171448),(1088,131951865233501),(1089,235304079179838),(1090,1540278906014588953),(1091,8892389116999019921579),(1093,138555109081181),(1094,203417369329699),(1095,8356652372350208324825991883391008),(1096,1094477525801844870),(1097,38690090835177764437868576),(1098,133053390717111),(1099,37781330205425513064038426),(1100,3394534210571746811918),(1101,1121528814205984944),(1102,127558852821175),(1103,102816552181823),(1104,3121505),(1105,16712081601),(1106,106114684551310),(1107,13688047119174080364604),(1108,100954161428869262558674958),(1109,3514721),(1110,2892097),(1111,13651113095329869389874),(1112,3481935),(1113,3449143),(1114,136904903041251),(1115,2892123),(1116,13651613032275862511698),(1117,8966176068549947244678),(1118,3394561233270834855965),(1119,3383607),(1120,3449175),(1121,3383639),(1122,8523238027003419541567),(1123,4612181462769071292445),(1124,127005875388566),(1125,136351656386614),(1126,2892119),(1127,3416445),(1128,1139547611231355057),(1129,14315123807345938333762),(1130,105560700477504),(1131,131954281144384),(1132,105559156334617),(1133,136903694680231),(1134,1139516821147631770),(1135,37782289566731082144284704),(1136,102815814008966),(1137,12550627462),(1138,129205167063206),(1139,11812348039),(1140,72542633429224076134252606),(1141,132504104698040),(1142,15503728801),(1143,18136064257745605194104854),(1144,309519165923766793321067053073),(1145,1139547611231699122),(1146,132502963200105),(1147,3383631),(1148,16174735499),(1149,344402311548263275997368441055444105166870),(1150,3416411),(1151,284754017687192385712879280150),(1152,1139547611231748312),(1153,86321931640974),(1154,139104396075240),(1155,16175128774),(1156,136351656714294),(1157,129758144512075),(1158,127558852591799),(1159,127005875323022),(1160,846779544618852486),(1161,1135009371148263485),(1162,4464634533977860276256),(1163,9298276039463032807607),(1164,15435948118),(1165,136354877939814),(1166,579425456343047732644758929422),(1167,96766822301834),(1168,106394622747046217196896288),(1169,16644964481),(1170,102816686727315),(1171,6490952963022337772759322737246232),(1172,65287897924442826694877320),(1173,3383659),(1174,6494024117452704669832),(1175,3383667),(1176,10470006877),(1177,623968933220035443546672054304),(1178,1135039612953886896),(1179,1135039612953501872),(1180,133605830836370),(1181,113643749955257344492765209),(1182,106394769969718034931777568),(1183,129207784259722),(1184,247607957051759257103510880262),(1185,871585959133831136442225188896),(1186,113643749955256794804297784),(1187,113648325319781065383968884),(1188,12282159242),(1189,13651153631026661179442),(1190,12987084338676909056032),(1191,1053944578527314058),(1192,127558852821201),(1193,9298028310144627376284),(1194,6863008486290155315225),(1195,222108463186019),(1196,15772434619),(1197,316950433453500797768528494624),(1198,1558361479949549659),(1199,129205167063182),(1200,9150422813657874776121),(1201,136355885498585),(1202,139102986403957),(1203,3481963),(1204,1392782),(1205,9298023807094353002650),(1206,316949224343240762349010214937),(1207,139102986403949),(1208,4612181450124486393898),(1209,12282372246),(1210,7261729108613627952497468728164422),(1211,1135043461780512846),(1212,117570655692437422308712458),(1213,14020088508102268911676),(1214,79170877661263),(1215,916113412467674390415538610231),(1216,3449191),(1217,7084252354570109820987),(1218,16175169744),(1219,16712106200),(1220,15771943051),(1221,9150665990447110275104),(1222,133606434889911),(1223,1094477526070509718),(1224,139104060383445),(1225,22951780374),(1226,1116998272918601785),(1227,14564253830),(1228,136905506971831),(1229,128651518410858),(1230,37783396492997435614281784),(1231,4722861929412096933920),(1232,38689684925745548692537370),(1233,4888645085047202400040100240490528),(1234,4612181464419681255486),(1235,2028466290842674116885172300431366),(1236,127007620407462),(1237,96718677547956825762299933),(1238,100063276326966),(1239,3288653839),(1240,76171476905389819678933024),(1241,4169378540207890579470),(1242,16912195662),(1243,1121528813870252208),(1244,38688873246482259215908886),(1245,128658095685808),(1246,869298094524833945),(1247,2028466291749516060052333485178886),(1248,132502963167313),(1249,128658095743162),(1250,136354877866095),(1251,1558314196654440474),(1252,38689020838453646253621274),(1254,38689684790618316605898774),(1255,693638465322098830),(1256,316945898764084041055226871840),(1257,1585333594590093344),(1258,12953518225),(1259,1085496716571312273),(1260,38689426653311919024750614),(1261,228707009413182),(1262,1080990367291924544),(1263,16712081616),(1264,132506654998704),(1265,96767761891467),(1266,133603012305043),(1267,846820506821127387566534443087),(1268,3210093795282921119769),(1269,4722861911267604774938),(1270,106115422896285),(1271,316949224121776236378945110041),(1272,4058698075764693647385),(1273,4612208496463409823804),(1274,106115489988765),(1275,131954280898624),(1276,891803995953234055),(1277,109413756493959),(1278,136904768684215),(1279,27506014208585616442236954),(1280,2515308503280075497729613917339700),(1281,1040455771086053542),(1282,111225787599531549674766416),(1283,27808540869951695685419030),(1284,136904768684199),(1285,136904701657304),(1286,106113677271068),(1287,127558852821192),(1288,1121530463808970968),(1289,55010736973928396520603680),(1290,136903694753952),(1291,15503999142),(1292,132506990280809),(1293,128653330341916),(1294,12322934004626561294410),(1295,1121528814205984976),(1296,11812397191),(1297,1892578),(1298,139101174235293),(1299,864774697379110967),(1300,911197017781428493072353525839),(1301,1089974476467519658),(1303,38689684804132414358487072),(1304,1540278906819895321),(1305,73144734975645969864441906),(1306,16617195862012337906097615151594356742),(1307,9298253512661957206095),(1308,13873068541700488462426),(1309,702628066148712473),(1310,38689684921227653870338077),(1311,9335151511563212128460),(1312,76473745650166570851860680),(1313,1116971880478679073),(1314,136903694680181),(1316,126456051916854),(1317,9150278697373978337313),(1318,133605831155925),(1319,1932114615060856912),(1320,508957341333971006),(1321,106114684551321),(1322,1187975),(1324,16644776141),(1325,1139547061341741273),(1326,11806208975238779568153),(1327,47153420203784997513445408),(1328,76473487107478473721511964),(1329,1139543212648112304),(1330,1085495067505336465),(1331,846851936235817990384456908807),(1332,1094504467595583690),(1333,7627107077052457967525339046019156),(1334,132505111232654),(1335,18777373889420711876228171802628988962),(1336,1085473625417687185),(1337,1135013221654544545),(1338,4464526432741718720537),(1339,16174629009),(1340,1139516821147566234),(1341,213858635800582),(1342,1089973926375932043),(1343,1139543212648243404),(1344,4722758339472834953238),(1345,12618036865563303231567),(1346,213862662848611),(1347,9335142504913780211913),(1348,1094477526137757862),(1349,16108044399),(1350,4612172451171568713757),(1351,1094503917571219660),(1352,1089998115900416135),(1353,136905572950073),(1354,1585335794150318160),(1355,127558852821209),(1356,136903761952921),(1357,1121502421899804825),(1358,1950091627960090666),(1359,136904768684185),(1360,37783396470468992050004030),(1361,11806479192865622065184),(1362,1134986278518628433),(1363,16106864721),(1364,842273746773524627),(1365,136904701575351),(1366,38689684907724551770808337),(1367,11811479567),(1368,9187523493234663153830),(1369,133606770761839),(1370,87970459901975),(1371,136128068501605072126751667837006543773702),(1372,103367400792108542938767439),(1373,1089950282312196177),(1374,616566985867709920896671506464),(1375,15053101676479338151988),(1376,128105386918038),(1377,1094478076094898330),(1378,139104933011672),(1379,1908878),(1380,133056612327607),(1381,12987016785231180177425),(1382,15503999111),(1383,123616834470152191827386402),(1384,1058448729051545754),(1385,16711999686),(1386,297140974714950986839901093940),(1388,117570471157442691406618630),(1389,132506722107577),(1390,106115221553305),(1391,132506990731457),(1392,1094477525197996179),(1394,13356212885382316703818),(1395,12953264273),(1396,4169450606598625550368),(1398,109411845440759197577207819),(1399,3039575),(1400,693273019548548698589418889223),(1401,136904701575321),(1403,4169432585602442068000),(1404,12618090910408166268950),(1405,12618090910408166268998),(1406,1121529913381707959),(1407,34760011924705551143452694),(1409,132506722107585),(1410,1121530463339176129),(1411,1932092074401251350),(1412,4722861911817964568602),(1414,76473745654662473696542925),(1415,1135044011537260737),(1416,1139547609419432119),(1417,12953518240),(1418,6973711533054328791094),(1419,128655075172406),(1420,846779546565034118),(1421,864774697312247872),(1422,129205167079563),(1423,842261101785850001),(1424,940931148534558564588705980448),(1425,96718788228419618550841369),(1426,1908897),(1427,128655344140454),(1428,38688983931451399874019357),(1429,15637807274),(1430,127005405356167),(1431,12953321625),(1432,11812520081),(1433,100063947497526),(1434,15771746443),(1435,14295900304),(1436,12987070838873948618832),(1437,132502292406414),(1441,1585329197416046624),(1442,106115221553297),(1443,15503589546),(1444,103366643761299),(1446,842274297670189194),(1447,11409670183),(1448,6899906535768877908119),(1449,98416425255046),(1450,8966135548799832473746),(1451,127005942538390),(1452,1040450824424702118),(1455,111829918476942290041921591),(1457,38689906390267669997142066),(1458,11437499272096421175334),(1459,127008760782983),(1460,1878064273109434418),(1461,101167352037514),(1462,15704998073),(1463,10268893322),(1464,703177750965524787600633831443),(1466,1139547611231699156),(1468,864776894657339417),(1469,106394770402076797124476960),(1470,1121530462466408600),(1471,136905574211810),(1475,1504264403250921486),(1477,102266795933759),(1478,12550799499),(1479,3039585),(1482,1135043461848514738),(1485,842261101517365390),(1486,1196175),(1488,1630363545428901923),(1489,1908881),(1490,127008760971407),(1494,9298028311794029101232),(1495,12416499854),(1497,1094503917638443174),(1498,129207784398986),(1499,1515690),(1500,15772115129),(1501,132506722107537),(1502,127004733890631),(1503,1135012671428460607),(1505,272373408220917990300324544582),(1506,1035933479626129471),(1507,12416532622),(1508,136905372598417),(1509,100616723611783),(1510,12416393279),(1511,11812520071),(1512,27506309392519592814026778),(1513,133050571571281),(1514,106115221553295),(1516,105565600006207),(1518,102265051127866),(1520,1139543212648366256),(1522,1089998115900424375),(1523,12322906976431257542726),(1524,100949364703452945466384398),(1525,12282110094),(1526,96722736381093846073147424),(1528,1053947878135644223),(1529,316945899465109856002182201358),(1531,11812552719),(1532,16175128746),(1533,16912711773),(1534,136349106503761),(1535,105565330817087),(1537,864791193677455376),(1539,16711688380),(1540,2028466291749516073564784185065478),(1541,136902151110816),(1542,16711688352),(1543,7969822190145161576583),(1544,15705333927),(1546,100616455241870),(1547,12765628834750780792858),(1548,12282151054),(1550,16711999714),(1552,8458366497383761163934009743867930),(1553,139104060145757),(1554,16913465473),(1555,495431696830038041),(1558,16644243545),(1560,1135033558256771143),(1561,12349530265),(1562,10201276494),(1563,128653061865561),(1564,1089954680358510679),(1565,1135044011470176432),(1566,12953264191),(1568,14564303000),(1569,1121530463808970936),(1570,127555698098265),(1571,14027415690),(1572,9335169524304802873450),(1573,100616522317962),(1575,136904701305008),(1577,133602945056911),(1578,101167351873674),(1580,15772115086),(1581,8965959894120512241802),(1584,18777373889419200718953653516160606242),(1585,138548129538064),(1586,4464607497534541529120),(1587,127005942538418),(1588,127008761110662),(1589,309515236398254127624669724706),(1591,129208119992507),(1592,11437499272096421175318),(1593,819743103312715800),(1594,83570467921944),(1595,12282175638),(1597,4464607512378418135065),(1598,1139547611231748280),(1600,85772108693537),(1601,4464607510180603084832),(1602,827014675118191768261771051022),(1603,37783101309053563839307835),(1608,837753103238774817),(1609,106115489857681),(1611,1099011913835569335),(1612,102816686727306),(1613,102816686727344),(1614,12322888959833724805134),(1615,720660613043437703),(1616,87971266240647),(1617,1558295504352665629),(1618,297140974714950986839901093945),(1619,1693423836756484184),(1621,127008761110705),(1622,9298028310144090374300),(1624,1121528813870317752),(1626,864770297587572761),(1627,15680227917992938979370),(1629,37782916756028488824365081),(1631,136905507037415),(1632,623976789983317696341472624672),(1635,136905372663961),(1637,1094503917570941062),(1640,1135039063265132731),(1642,15503999161),(1644,138553901154415),(1645,105563586428961),(1647,13872496536164938293303),(1648,108202919603130170765598758),(1651,105563585888289),(1652,111829881506892948957519927),(1655,16174735530),(1658,16913399937),(1659,101167352037529),(1660,9335174031757284933784),(1661,1080969473886650401),(1662,1139543212648358081),(1664,1116994972370542650),(1666,1135043455740772441),(1668,871585959133813122043715739680),(1669,136902150955153),(1670,138548666663001),(1671,106115221397649),(1672,1035911484024758359),(1673,4612194975218966061118),(1674,594258372572334222128714547262),(1675,1134990678645514273),(1680,1139547611231355047),(1682,1135039612953878704),(1683,1135039612953878721),(1685,55616491367525793297227912),(1688,131951596798041),(1689,102264782659642),(1690,85772108242972),(1692,103371643597287042329468950),(1693,1035913683047768091),(1695,842273747645841542),(1696,128658498338992),(1697,126452226637917),(1698,15705358447),(1699,136355548889177),(1700,136347495669789),(1702,126456320352314),(1703,864793393237540897),(1704,316947410032075056976199131158),(1705,126456722677824),(1706,105563317993505),(1709,83572547919905),(1712,11585406521845049909274),(1715,17115838850115866865028371556230905866),(1716,693273020434118520415205924886),(1719,12766281934764289785882),(1721,105562780581921),(1722,105562780680225),(1723,1053921484755968033),(1724,1053947876122378273),(1725,38386042693122816755359914631501127702),(1726,136905372475552),(1727,128655746261056),(1728,15704383578),(1729,126456723005504),(1730,15435948122),(1731,136905372663991),(1732,16644055130),(1740,139104933011633),(1741,136355146301551),(1742,138554169589871),(1743,12282314902),(1746,11621863147636018077725),(1747,8633895931661332865078),(1749,127005874397233),(1750,3357667745123415752733),(1751,8928872712701510950961),(1752,1932114614792355872),(1753,1089971176120139839),(1754,8929043853335708835897),(1759,864788442750910480),(1760,136901480038550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1822316c51b0045 0xd4316878f02e2 0x4a4214803f04ea 0xfe40648a0682e3) (w 0x5dc2f9460982ba 0xeec3048741179a 0x166401a878f0f76 0x4a4214803f04ea)) (q (w 0x196e13a862c8be7 0xfc0b88c6f0be5 0x2264033895e82e3 0x26e418c8c0903fa) (w 0xfe406486091502 0x5dc397874f073a 0x2064011815702f2 0xd40b8879d0f6a))) (q (q (w 0xfc13a81f90b6e 0xfc13a803d0852 0x1e0c0b8803c8be7 0x5c601f82750be6) (w 0x8c0b9862d0ed5 0x2bbc4a545f384ea 0xeec125824315f2 0x1be41a88a4e8487)) (q (w 0x90c2c2887f0de6 0x16dc3de87af0a9e 0x1e3c3bc803d0852 0x90e01a803f04ea) (w 0xfc01a87bb161e 0x119451143518b32 0xd42f987b506a2 0x5c60b884bb007e)))) (q (q (q (w 0x23044d380cd07dd 0xb6433683f307ea 0x7e418b885d193a 0x2a544d342d98776) (w 0x23dc47e86990836 0x2a521a8c4290cd6 0xd1c4d381410236 0xc5c2dc83510712)) (q (w 0x2ae208dc3bb03f2 0x177c08d83f50d42 0xe7416c806b00d2 0x1a621481f90b6e) (w 0x1c8c10181791815 0x5c425d824300d2 0x1e3c3d587b30ef2 0xfc13a803d006a))) (q (q (w 0x5e4452411b811a 0x1c3a121c20300ea 0xd43a08d330192 0x5435542d98b6e) (w 0x1c3c34c846311ee 0x16e42db844f049a 0x2a6a126c1f9062e 0x9341a8c7af03fa)) (q (w 0x1c8c1ce82d902ee 0x12ec046811b0486 0x1e3c3d587790852 0x9d401e8317006a) (w 0x46e0fc8171007e 0x932121c17706a1 0x90c38780cb00d2 0x12ec2db839d05b2))))) (q (q (q (q (w 0x1eac3d987790852 0xf418b80350f1e 0xfc13a81f902e2 0x90e0cd800e80d3) (w 0x1c8c101806f123d 0xd408d8b9d00d2 0x7f44af4069807e 0x11a40a488ba8237)) (q (w 0x46c03b8079176a 0x5c423a80690046 0xfa034c03f04ea 0x2eb4603411b8506) (w 0x46c01f859903fa 0x5c610289348237 0xaa43af8d010c2d 0xbc40ab817302ee))) (q (q (w 0xfc126c03505ee 0x1a43db84d70236 0xb6601f81fd006a 0xd46136849b10b5) (w 0x1c8c26a87410a4a 0xbdc5a2824d02ee 0x1e3c16c87b9040a 0x46c3de803f04ea)) (q (w 0x1a45b6411b806a 0x7f401f411b8236 0x26c0ea85d6849b 0x131c2d280190086) (w 0x305c20d8ba10aaa 0x24ac4678be717d2 0x1a6434d88f70d12 0x1a42dc85b7006a)))) (q (q (q (w 0x140c43e817317f6 0x9d408d802302f2 0xd2c237803f0b32 0x2d0c021c4d703f2) (w 0x1a40fc8c3703ab 0x5cc5fd817702ae 0x166413a811b0046 0x135c33142d9807e)) (q (w 0x7e40b98bfb02ae 0x166413a811b0046 0x1a461b84c7807e 0x9d408d802302ee) (w 0x131a16cc2d9007e 0x16dc3a884550086 0x2fec0bb815700d2 0x5e4281887d02e6))) (q (q (w 0x166413a811b0046 0x3145784043807e 0x7540fc40c58ba2 0x8c0b98bfb02ae) (w 0xfc2cc82750236 0x26c087897883ab 0x27fc4e889b3091a 0x26e0fc85b90b6e)) (q (w 0x22a42af806b0781 0xf3432e83290946 0xca6377846f0a06 0x2f44085812f0189) (w 0x26c1a3834d0652 0xafc15e85d90bc2 0x55c2db86170b3e 0xb640fc850310fa)))))) (q (q (q (q (q (w 0x1e143cf846f0086 0x23dc35285fd0fbe 0x2b2c34d88cf0d32 0x7540bc87310eda) (w 0x8c0b98bfb00d2 0xfc2cc82750236 0x20601980808137 0x11dc2ad8333094d)) (q (w 0x99c05986bb01e2 0x177c35b85d90772 0x11bc2ea85d10bba 0xedc1998702818b) (w 0x30420e82bd01d6 0x55c0858b710162 0x1e143cf804305b2 0x1a9430285fd0fbe))) (q (q (w 0x1db456586990d12 0x1a40ea81790e62 0x46c011817317f6 0x26c01f859904ea) (w 0xd3408789fe8163 0x2c406240eb83f2 0x1f7c3c2879f05b2 0x20426f84e10bfa)) (q (w 0x1a942f8809b0a1a 0x10c3988bfb1596 0x5cc0ea876d01d6 0x5e4281887d00d2) (w 0x8c0ab859903f2 0x20601f82750236 0x17641dc80b300fd 0x405a80c10ba2)))) (q (q (q (w 0x1fe1878ad28003 0x1ac18d8021104a 0xaa45b885d10066 0x9b42ec883305e2) (w 0x98c124824b04ce 0x17f430288f70002 0x1a6434e84e109be 0x2ba40758af70d4a)) (q (w 0x206c3b687311596 0x131c3cf87850fbe 0x93402182d90102 0x1a40fc850310fa) (w 0x5cc5fd817902ae 0x166413a811b0046 0x30ec4194001807e 0xf2010c20504da))) (q (q (w 0x8405a80338192 0x5e440d8731105e 0x24d2010c2750046 0x16641028043958e) (w 0x35a2035c069007e 0x13742ec803304ce 0x1ac40e83b91976 0x19c00c810b0ba2)) (q (w 0x845f38be9182e 0x1a40fc85b901d6 0x42cc817317f6 0x1a2447b86a50bfa) (w 0x8c0ab84ad0d32 0x8601f82750236 0x1a40fc806d0e61 0x9d408d802302f2))))) (q (q (q (q (w 0x19c035406d807e 0x23dc01087a1190a 0x1a42dc84ad0d32 0x7e4036839d0002) (w 0x9d408d802302ae 0xfe401e4021807e 0xee409a406b84ea 0x6427185d10bb2)) (q (w 0x274444c860d0216 0xc0c1a3805b13fe 0x1a7c07585b90042 0x16dc22a86a50c0a) (w 0x1b41ce806b02ae 0x8c0b98bfb03f2 0x166401f811b04ea 0x62c16987848033))) (q (q (w 0x2f9c3ef4021830e 0x24ac010801905f2 0xe7422a869911ee 0x1a40fc85b700da) (w 0x8c0b98bfb02ae 0xfc2cc82750236 0x1c742ff876c8033 0xd400c875b0ec6)) (q (w 0x55c03481f90b6e 0x8c0b98bfb02f2 0xfc2cc82750236 0x81403380428033) (w 0x1c6c3a9873b10b2 0x5cc03480190ea2 0x46c011817702f2 0x401f859904ea)))) (q (q (q (w 0xfe202895a8033 0x2182021c5991a4d 0x342434c80431a8a 0x30940ab80190b32) (w 0x166461d81330b32 0x1a60dd82f68087 0x24d403481790085 0x170412240438b32)) (q (w 0x2fc0838a4a80d7 0x21bc18b801e80db 0x28bc13189e5107a 0x68c03b882b001e) (w 0x7ac0f68191034a 0xd413a83690fa6 0x1fdc3de828d1066 0x2060df81f31b36))) (q (q (w 0x63c2ee80cd003d 0x20843f2878b04ca 0x394556409b8f4a 0x1f4c16881770eae) (w 0x98c05f80930136 0x7ac0c8824f04aa 0x1e940f987f7020e 0x1ef401a85bb0c62)) (q (w 0x2c65b682f68137 0x7f40df81ed029e 0x29601a80a48167 0x20ac0d284330f49) (w 0x7c0c8839b02f6 0x1fdc05f81f1102a 0x84c0f980a502aa 0x29dc03a883909ee))))))) (q (q (q (q (q (q (w 0x6fc41980350e6e 0x1ef4146828f020e 0x29605987d306d2 0x366c01a816b1099) (w 0x292a060c1f3016b 0x1dc040800f01b6 0x7ac0f6809b004e 0x2940608d9b016a)) (q (w 0x6fc05983690fa6 0x41c41981c10386 0x9e3de828d051e 0x2060c3818b0989) (w 0x220c3388be91025 0x19c41884f706d2 0x26e03a8abb0fea 0x194417482a91631))) (q (q (w 0x32743aa867302ca 0x20a44028263179a 0xb543d18ac9124a 0x1cd455d81230136) (w 0x1dc03a87f5001e 0x1f441b4806700f2 0x1e8c2de8b188137 0x14a052c7d105aa)) (q (w 0x26a059c27307f6 0x204a04dc0751b5e 0x2eba000c83f0002 0x6644a482590136) (w 0xb543d188650392 0xa9c00082c50fa2 0x26e01a87bb0546 0xc01a80a50f75)))) (q (q (q (w 0xd43dd85030532 0x2f1c10c40038136 0x1e8c10f8199173a 0xc53c87d105aa) (w 0x404d80350f76 0xa7c13a8a2a8003 0x401a87bb0536 0x3c5ce8bca8007)) (q (w 0x1f4416a81250f46 0x1eec054829f0006 0x52a001c001006a 0x48c3d1800f01ba) (w 0x1eec3e882d5024a 0x26e0018001006a 0x20c441f81cb0541 0x1cd440987ed0032))) (q (q (w 0x36cc0b981790ee2 0x41c001809b04ea 0x601a87bb0002 0x204c4af87ed1061) (w 0xd43dd81070292 0x5e439a81730ee2 0x20dc13a82051b66 0x6440940038002)) (q (w 0xc46e809b907e 0x1e8a05ac0350f76 0x1eec3e882d507ae 0x1e8a05ac0b5006a) (w 0xa7c3e882d519de 0x20dc01a87bb0006 0x7b2001c0b50002 0x2e7410080a50532))))) (q (q (q (q (w 0xd43dd8275043e 0x441b8003016a 0x30606485d2814b 0x7dc4028c2d1052) (w 0x72c475846b0506 0x1d5405a81570532 0xd43dd8bd302ee 0x1e8c16a87d102f2)) (q (w 0x441b80a51b66 0x453c809a8003 0x2943d182d50fa2 0x600180350f76) (w 0x12ca001cc391559 0xe5c32e409b85ba 0xffc4cf886b084a 0x29644188ab129a))) (q (q (w 0x2d641e8cdf0f45 0x316198857f0951 0x3960f78b3b0305 0x10a078c2e50fa1) (w 0x9b41294043840a 0x43e0ce88288217 0x3c60f9820501e1 0x4be41f843912f5)) (q (w 0xe445e984d508f1 0x20dc21c83950b4a 0x1bf443086ff025e 0x20fc0ab80011062) (w 0x63456a412f8796 0xe4c1e7840509ca 0x1bac2d185a5072e 0x10e434c86ff08aa)))) (q (q (q (w 0x20f453a87d0826b 0xe445e98a1f02f2 0x81450c41498002 0x29d420287d10b0e) (w 0x3ea0a5c00104da 0x226c6218a11040e 0x1a74428814b107a 0x153426a814908aa)) (q (w 0x10e40ab85a30b4a 0x26dc41e40fb8ee2 0xe445e98405040e 0x1c2445584550dd6) (w 0x20a40d287a301f6 0x39409a88610a02 0x55c00087e3106e 0x1d543b884390fea))) (q (q (w 0x13ec1cd839481cb 0x26e135809a826b 0x18cc04d864f1355 0x20a40df8abd107a) (w 0x140434c88ab03da 0xe5422a81f303ea 0x1f4439a8bd3117a 0x20dc072817702ea)) (q (w 0x440f8439026a 0x1fd43b882b302ae 0x3961fd88768137 0x5dc3d180fb0ea9) (w 0x1fd409a883704ea 0x3ee00081570ee2 0x156c135821b03a5 0xb8c21881f5103e)))))) (q (q (q (q (q (w 0x168c07d87d1117a 0x20a432885e9119e 0x115428086a50d36 0x1cd45e9808d072a) (w 0x4d403a8b9d106e 0x4bc25d809b0872 0x43b882b30fea 0xf2c41f81570f76)) (q (w 0x81444b87d0811b 0x100c635409b83e6 0x191c22b84551646 0xa5431d86331156) (w 0x225c1588bd303ea 0x5cc0b787d10eaa 0x207c3f18789011a 0x1cd42cc83cb0512))) (q (q (w 0xfd421a8ca481f7 0x2a5417185a107ee 0x191c37f845708aa 0xa5431d86331156) (w 0xf2c00087e30562 0x30b46d8863a825f 0xaa41418281052a 0x4bc3e889f505ee)) (q (w 0x2f4c5468771100a 0x3ee03a80fb0796 0x155c13585ef1079 0xb8c13186850f46) (w 0x140432388371052 0xa54584863309f6 0x444b82b103e6 0x5cc046412f8796)))) (q (q (q (w 0x7bc26a80fa811b 0x26c17b81ad15be 0x140441b8829011a 0xf2c1448b0909f6) (w 0x1fd409787d10b32 0x1b442ce8516811b 0x20dc27d886110d2 0x2f4c4fa81f3040a)) (q (w 0xaa415987710c86 0x1fd409787d1011a 0x20f2046c3cb0002 0x20a444d86851b6a) (w 0x1fd437e850109d2 0x26e00082e304c6 0xe4422b83f71009 0x165c41e86fd06c2))) (q (q (w 0x26e455809b0fa2 0x191c04d800101e1 0x20fc14a863b0c66 0xd8437e409b811a) (w 0x3ee531836c81e3 0x80415480f10dfa 0x26e046883f0136 0x1fd4000815f1025)) (q (w 0x1a9c26a84e91062 0x20fc58482a90402 0x2361e5809b011a 0x4e2078c27f04b9) (w 0x207c3f1878909f6 0x4be3fa87bb1026 0x1f4209ac4150711 0x165414282630e32))))) (q (q (q (q (w 0x12bc44341498002 0x20f20a5c1f717f2 0xfc461c83f7198e 0x8040a54183900a) (w 0x63606b8b568297 0x20a20e9c20515b9 0x21ac37e85010296 0xe741e580010306)) (q (w 0x81452941838fea 0x5ac0b387d10eaa 0x2cba0c1c18302ae 0xfc40a441d582ee) (w 0x223c24d8399107a 0x1f4451481fb02d6 0x1b441ce807b03aa 0x60c41b84fb10c2))) (q (q (w 0x52600083cb0fea 0x13ec0a480030ea9 0x1fd40008183106e 0x20fa001c3cb100a) (w 0x55c0b480d914c2 0x29441cc84290856 0x1d5440987f50002 0x2d1206cc8051872)) (q (w 0x1d459d8207035a 0x20c20a4c0030e6a 0x14a41b084d502be 0x21ac32b8391107e) (w 0xf2c40987f50002 0x6fc10388051872 0x5a4001873514ee 0x36441b81490fa2)))) (q (q (q (w 0x140408741838eaa 0x36441b8b3b0306 0xc39a80750fea 0x554083809a81b3) (w 0x1bc4af8b6f0f76 0x5d403a83cb0dfa 0x29dc0df820701b2 0x23204dc0030e6a)) (q (w 0x2dbc3dd8155020e 0x5d403a806f12be 0x29dc0df820701b2 0x20f2046c0030e6a) (w 0x5ec1fb88291136 0x1354294839110d6 0x26c046883102be 0x201440987f50002))) (q (q (w 0x29dc0df82070796 0x2d2046c0030e6a 0x5ec41481a51136 0x14a429283910936) (w 0x57c38984d510a2 0x1fd400088310dfa 0x81c1e588051026 0x29dc0df80751676)) (q (w 0x5243e880030e6a 0x2d6473800e8137 0x1dc4481809b00de 0x5243e8808d02c6) (w 0x1cd406c8075040e 0x46405a408d8006 0x2dbc09781550ee2 0x294c037895f0fa2)))))))) (q (q (q (q (q (q (q (w 0x23441b80d902ea 0x7fc001873500ea 0x294204dc0030e6a 0x1aa432983f3084a) (w 0x7b40df82d308c2 0x215c28c84d903e6 0xc3c18884910936 0x20c40bd8be71052)) (q (w 0x22c44b3809b08d6 0xe6c43087150da2 0x1d4046883709f6 0x20141e580030e6a) (w 0x207c3f187f51026 0x105c5c340018002 0x23607d83608007 0x23204dc4cb03ed))) (q (q (w 0xfec1b940b58552 0x13bc4c240d984e6 0xda42bc8a2e81f7 0x2edc633410f85b6) (w 0x1b2410f8b9c825f 0x5260e5812f034a 0x232409781cd1291 0x7d633787968307)) (q (w 0xcdc29387cf09f6 0x1d418783210e4a 0x132c0f7890d00ce 0x25cc0dd8bb70f86) (w 0x26245a98b6b0646 0x69407a83691522 0xcec13a81490306 0x11ac5b38c688293)))) (q (q (q (w 0x2407c41838292 0x11ac0d28183129e 0x32ac51041838292 0xa6414f8ac11222) (w 0x11ac44e81a50306 0x170c46441838292 0x52423586770306 0x52423580a3034a)) (q (w 0x6940c1cc530147 0x86e10086848427 0x13dc07a836903e9 0x6dc48687c3061e) (w 0x1c940a487cd0f9e 0x9d40d2821303de 0x69410981ef0402 0x253c4a4898e83eb))) (q (q (w 0xe0c1f6421380ce 0x220c22d8681080e 0xfec6bf87c301f2 0xda405f80d70e86) (w 0x240df87cd01ea 0x243c0d280a30426 0x1f140a481f500ce 0x69460a414984ea)) (q (w 0x1f4c4cc8caa8427 0x7bc05182130292 0x9d40d281f500ce 0x60c0f740a383fe) (w 0x18f2051c0a3034a 0x1d4a095c12d0256 0x1d2a096c74709f6 0x14aa0a4c7590032))))) (q (q (q (q (w 0x19bc5f341839a82 0xb1c4b741f589fe 0x2d9436582908427 0x91610a86310bd2) (w 0x162124c20d17c1 0x283a125c51d0a42 0x6bc044824b110e 0x29dc1038b3b13ae)) (q (w 0x1d3c3a9807506c6 0x13fc28084fb0ea2 0x67459d424b8e8e 0x326c639424d80ea) (w 0x1d440e8817b035a 0x1354214858284b3 0x126c12485250eb2 0x1c5437f86b3090e))) (q (q (w 0x72c6a7803510c2 0x9343a7831704b2 0x173c1c881af125a 0xb6c17781570496) (w 0x81c53b87470e92 0x356c03a8b3b0322 0x14ac0de80888493 0x1d40ab82070492)) (q (w 0x6bc04442499ab6 0x356c03a815703de 0x127c60483ee849b 0x125c3a78317143a) (w 0x19c434085190936 0x1cf443088830da2 0x7fc12642598e9a 0x31144ec424d9ab6)))) (q (q (q (w 0x2fac06f42858e9e 0xa1206fcd5b00ea 0x173c563819d035a 0x356c03a87470e92) (w 0x37c06d8c73017e 0x356c03a83a902ae 0x37c05b815481bf 0x1d416d862102ae)) (q (w 0xdbc53440df9ab6 0x11041d5831f0002 0x25cc018873f066e 0x7bc4a781bf0106) (w 0x24623807503e2 0x177c0a083b48063 0x121c0228347093e 0x1acc1c58c9d143a))) (q (q (w 0x1c5431886710d02 0x1d3c18b85bb1106 0x6440d181a70e7e 0x4746a780350062) (w 0x1d1439e8155020e 0x188412585cf0e9a 0x1d2416d82ef02ae 0x1c2c6ad80750e8e)) (q (w 0x4412682490ea6 0x7cc12c403181be 0x2884015802d18e6 0x4401880bf01ba) (w 0x9243a9870b01be 0x55c6ad824b0b9e 0x1d1c3a482db05de 0x113460483888023)))))) (q (q (q (q (q (w 0xc5c4ec83ef07ea 0xb644186810ce2 0x45c22f80990a75 0x50446986010c1e) (w 0x1a1c20d8347069a 0x173c1fa83f30892 0x234a018c3bb02c6 0x113a022c425084e)) (q (w 0xe4c2274083826a 0x165c3a940df884e 0x1d642e385cb0eae 0x191417841178b82) (w 0x1e8209ac2c503fa 0x172c40842498b96 0x20444408450849b 0x3243d042598f42))) (q (q (w 0xe744dc42858ea6 0x171c22b428d862e 0xa14440877e8537 0xa8e2e5899a8543) (w 0x182a08bc11706d1 0x1ef2159cc7d116a 0x2c1430542bd8b8e 0x89c11480ad0aca)) (q (w 0x9d44918cf5058a 0x152c00042bf86d2 0xb6609a836885a3 0x1dba16ec5cb0f71) (w 0x14cc16842e58b96 0x209a174c3af08b6 0x172c3f942f18b96 0xca6088824c8607)))) (q (q (q (w 0xcc647985651609 0x205a199c3af07d5 0xa0c1b4436188a2 0x23ac16c80aa86c7) (w 0xda460383691246 0x248c5638be085b3 0x248c0558bd486db 0xda416c82c506da)) (q (w 0xda4099811686db 0x311463e84a0822f 0x7bc5638033033a 0x4cc0a7803d049a) (w 0x9246058681022e 0x9361b4859704ea 0xa5400081bf0d9d 0xca4126863b028e))) (q (q (w 0xa0c12482dd05ca 0xaa413a836d0b2e 0xda416c82c50592 0xda2126c36903fa) (w 0x8e44a0436d83fa 0x740e181c1012e 0x155429d853708de 0xcd424484c50102)) (q (w 0x18dc35989670dc2 0x51c0e388ef0c72 0x64426a82a90b6a 0x246c151845d042a) (w 0x35042928b27033a 0x9341b482c51246 0x9a040c2d906da 0x259c19a84c50afa))))) (q (q (q (q (w 0xb6416285b50d66 0x9e22e824d06d2 0x15dc11c85e1157d 0x61c0e083cd08e6) (w 0x1b8c148853b0a6e 0xaa42cc80270c72 0x3622013c45d05b2 0x1b9c261853b0832)) (q (w 0x20401382450d8e 0xaa42da821508ba 0x246c0c884d50546 0x35042928b27033a) (w 0x9341b482c51246 0x2013c2d906da 0x16a401380818656 0x35042928b271822))) (q (q (w 0xb14126836d1246 0x9e1b482d904ea 0x70c264834f0605 0x99c0ed86e90ba2) (w 0x3244778c71030a 0x45c01e831d077e 0x22cc370853b05fa 0x18e431b86b312ce)) (q (w 0x166413a85b5028e 0x8541b685750552 0x11ac60e82f108ba 0xafc19880010546) (w 0x93416c80270b2e 0x2a74373409786d2 0xb941948096822f 0xb6416480270b2e)))) (q (q (q (w 0x165c124402786d2 0x9c1b482751212 0x9c2cb82dc804f 0xaf41b482d9058a) (w 0xda416c82c5004e 0x1a60348934804f 0xf7204bc0271849 0x33d404b802706c6)) (q (w 0x2052013c36d004e 0x25e013883317e6 0x514448807912d1 0x3746cf4187854e) (w 0x70e00581870456 0x71e0e18b49001d 0x441584bf100d 0x271438986e1030e))) (q (q (w 0x20cc40a80270422 0x61e0c38469176a 0xb1442080191029 0x71c0c382d501ea) (w 0x70c007821f0f4a 0x21320c3c2a7028a 0x2d4c3d28a4b05aa 0xaa4153807915a2)) (q (w 0x31bc3e98c59054a 0x20e427d819d03e6 0x1fdc0c38b4717f2 0x316403b80270396) (w 0x71e03c88e28387 0x9d444f41c38386 0x61c0f38aa883b7 0x1e9410f80db1192))))))) (q (q (q (q (q (q (w 0x3c0ed87d305aa 0x36e03c8077038e 0x36c033839d012d 0x1cdc0e18d9b0fee) (w 0x2b84000409780ea 0x61e2328acc81b7 0x1d0a0e1c1ab13c1 0x295439241c78022)) (q (w 0x5140b48167001e 0x76e0ab8c0d038e 0x3540aa829f12d1 0x514007421f82ae) (w 0x8940ed8b9d043e 0x265c24b891c83b7 0x3f4080887d037a 0x2e40258c3b1ae6))) (q (q (w 0x19c03a81e70046 0xf0c4b581e3050e 0x48c5708b9b01a2 0x87e01381570016) (w 0x2ebc0aa811d0db1 0x119c00781a701aa 0x51410f8939173a 0x55c59781db02ae)) (q (w 0x32041018c0a843f 0x30ea115c15713da 0x10a45288cfb040e 0x1f1c07a87d50e4a) (w 0x5a41fc81670f86 0x9dc10f822b038e 0x21f438641db83b6 0x285468583f11a2e)))) (q (q (q (w 0x87e01381571afa 0x305c1cb8115137d 0x1a4422780df14ce 0x220c34c88c10ce2) (w 0x1a1c1a588610e26 0x1dec3e487d50852 0xd46bf87c30f8e 0x71c6a7816907f2)) (q (w 0x8ae01382771af2 0x87c64082cf1925 0x87e0ed822b02ae 0x2e2c08dc11b0f7d) (w 0x12ac0b84239806a 0x8e410f8d451516 0x87e0ed822b04ea 0x80444d422b86ee))) (q (q (w 0x153426a854308ce 0x27cc02783af0e66 0x1a1c64384ff0562 0x35d4391873918c6) (w 0xb6c0b58d771ae6 0x9c0ed822b0472 0x1a641f1844e848b 0xe7443089a503ea)) (q (w 0x1c946bf834b0852 0x35cc6ba87cd0faa 0x8e41228b2f004e 0x87c0ed827702ae) (w 0x80c54d42458456 0x10a464387ce8493 0x1ea43e187c71876 0x1652126c7cd0faa))))) (q (q (q (q (w 0x3c233848b00be 0x554068802b1272 0xb7c1088295020e 0x17a4129825504c6) (w 0x55c38985bb1166 0x2a2a015c0270322 0x1a1a02fcd450e0e 0x10a4169821105d2)) (q (w 0x1edc3d687b104aa 0xac45989670f7e 0x93402f87130e2a 0x7bc0f68191037e) (w 0x55c10f824917b2 0x91403a822b03b6 0x7fc122402b804e 0xb4c22d893884cf))) (q (q (w 0x25c43ae82111206 0x1e9c3c787990f2a 0x93401581630f3e 0x259c03a81ed037e) (w 0x2f64133805f0e2a 0x55c10f82450492 0xae013822b03b6 0x2fc0aa800d03a1)) (q (w 0x1d413381ed0056 0x360ab81db048a 0x21ea015c0271105 0x360a02fc02709f6) (w 0x137c38841db8146 0x269a10fc027085a 0x1252115c7831032 0x10e4528424584f6)))) (q (q (q (w 0x1e543d0875d0f4e 0x25dc4da87668493 0x99e2a38000849b 0x214fc5490001) (w 0x14b42b742a388ca 0xaf6296846a854b 0x215fc53d0001 0x9c17342cf8a82)) (q (w 0xb66013845685a7 0x216dc02708a5 0x15a400042dd8aca 0xb9e013858485cb) (w 0x1602174c0270b0d 0x14b41e342f1804e 0xc76013859e8607 0x1152194c0270b49))) (q (q (w 0x9c227432b804e 0xd8e01385a28663 0x8a2110c2210001 0x159c00042298a5a) (w 0x896112800086d3 0x11a2171c02705c5 0x14b44b1436d8a5a 0xe5601389448717)) (q (w 0x1b721d4c0271371 0x9c4cf43b78a5a 0xf0601389d08773 0x27ba1e3c0271399) (w 0x9c38743cb804e 0xf3e01389c8879b 0x21821ebc8550001 0x9c43343fb804e)))))) (q (q (q (q (q (w 0x100e01385ba87ff 0x276a202c0270e25 0x9c38a4415804e 0x10660138686882f) (w 0x29aa216c9e50001 0x9c4f54431804e 0x10d632c80008867 0x1c5a224c52d150d)) (q (w 0x9c048444d804e 0x113e52680008123 0x2c8a228c5890001 0x2dfc0004453804e) (w 0x115e013886a88ab 0x104a22fc52d14f9 0x9c4314413804e 0x11a648b800088cb))) (q (q (w 0x21a2235cb950001 0x2a240004473804e 0x11e6296856c88ef 0x2c3a243c0271275) (w 0x325c000448b8a5a 0x129e63e80008947 0x123a254cb550001 0x9c351448f8a5a)) (q (w 0x12fe013884c8967 0x2262c9390001 0x2263c0271842 0x316c00044d7997e) (w 0x137e51b800089bb 0x19f2270c027194d 0x9c54044e3804e 0x1436013894289cb)))) (q (q (q (w 0x28aa28bc027109d 0x332c00045198a5a 0x14860138b288a3b 0x2293c02716f5) (w 0x348400044b98972 0x14ce01388728a53 0x130229bc0271a29 0x14b45f244c1804e)) (q (w 0x150629688948a7b 0x3542250c52d0941 0x9c2464543804e 0x151e0138d7a891b) (w 0x25da2a4c0271341 0x3664000454b8a5a 0x156e57e80008aaf 0x7122afc0271299))) (q (q (w 0x9c27341c5804e 0x1596013871889cf 0x22b3cb750001 0x9c22045699202) (w 0x15b601386668883 0xd722b7cbb30001 0x9c4ec435d804e 0xe8601383a08aef)) (q (w 0x2203c027080d 0x9c0af45799586 0xe9601383a482bf 0xc4a0bdc02702f5) (w 0x9c49e4313804e 0x15fe296864c8afb 0x24ca1e1c3c30001 0x9c5b14581804e))))) (q (q (q (q (w 0x16160138a5e8b07 0x28f208fc11f0001 0x9c5174587804e 0x1676013896c8b13) (w 0x167e013852d1465 0x22d0cac50001 0x9c0ee45a3931a 0x1446013851083bb)) (q (w 0x219dc33b0001 0x14b456445a5951e 0x16d601389208b53 0x95a1eac52d07a9) (w 0x9c0524257804e 0xfe013803e814b 0x22dbc0271559 0x88c00040a7814e))) (q (q (w 0x16ee01388928447 0x7d222cc4590001 0x9c01641f5804e 0x20e0138082805b) (w 0xa3206fc02701bd 0x9c150428d804e 0xa861598000804f 0x2159c8d10001)) (q (w 0x340004187830e 0x65598000801b 0x32d2126c52d0499 0x645df452d82d2) (w 0xb5407a45c197fe 0x1a6102806885ab 0x170e3cc80190f4d 0x171e40780191069)))) (q (q (q (w 0x19922e5c2690b11 0x1dc59a45cf9b4a 0x1eb427f87b68bab 0x73415e80f88baf) (w 0x89c60884c48bb3 0x177610081ee898b 0x1aba2efc121029e 0x231438f879d062e)) (q (w 0x1e7c1a585df0322 0x72c01e814d029e 0xd40fc81210f1e 0x117465b45df837e) (w 0xfdc40a45e1882e 0xd408d87b08bdf 0x1484048832a8237 0x1e2c3e987730856))) (q (q (w 0x2bea048c7bd1042 0xfdc18985f1919a 0x13dc3d045f38856 0xe8c53745ff8f3e) (w 0xee2302c4250c03 0x5a4008460b8846 0xee415586048c1b 0x18162b2858908ae)) (q (w 0x1eb230bc39b0781 0x712310c7b90732 0x574463462d8222 0x10ac6d3848c8c67) (w 0x1e641dd814f18b2 0x55c0fc83f1007a 0x1d7401a878f0242 0x18f61cc87a08c73))))))))) (q (q (q (q (q (q (q (q (w 0x19163ae842b0f31 0x1e3c0b181350f21 0x19143cc862d0772 0x18e43ae802f07e2) (w 0x83c1244645807a 0x5843c887211536 0x231c39f815702c6 0x1d7401783f10c66)) (q (w 0x92631c86450f4e 0x10e409581c50f31 0x1bfc3ae83f1118e 0x18e432287a707f6) (w 0x9243d2802f007a 0x92646084048257 0x4d43d3463395f2 0x98c4b283fe8c73))) (q (q (w 0xbce1f882c905e6 0x180432e88530b91 0x214c32e43a38746 0x43e2a88553021e) (w 0x15460b48d0b0f21 0x17260ce81ff1661 0x190a300c15d0eb9 0x1c843ae86438592)) (q (w 0x5a40b3815d0f22 0x58439046458e7e 0x1e44322864d95ce 0xa0434a465982c6) (w 0x1d74322816b0f22 0x7fc04242818cb2 0x1d40aa8b6f00ba 0x17452a80b680bb)))) (q (q (q (w 0x19160ab805d8076 0x1d740b18ae70f21 0x180439f46458c8a 0x5a43c846018c8a) (w 0x1804322873f0c86 0x180414087208c03 0x574326873e8503 0x58c3c846018eba)) (q (w 0x2cba300c75d0c02 0x174390464382ae 0x55c321879102d6 0x844133405d8c02) (w 0x17142e4879c8c8b 0x98c3d28c2d0242 0x1c84104855105ee 0x5a43c8815702ce))) (q (q (w 0x1716300805d0e7e 0x1e741c88aa10789 0x156449b856f0a56 0xac1ff86710d02) (w 0x1e9c09087930eee 0x98c3d28c2d007a 0x1e843ca8281035a 0x154417b81bb0b8a)) (q (w 0x55c0b387210412 0x1cfc0b487910c02 0x15bc3ce43c580ba 0xa041e28501126e) (w 0x17143d08795035a 0x1c8410482f70376 0x5a43c8815702ce 0x1bd21e2c05d0e7e))))) (q (q (q (q (w 0xaa413183c51666 0x154438282f70f4a 0x59c3c887210412 0xa043d3815702d2) (w 0x17602e873f0c02 0x1e721e2c8b1082d 0x13e466885518546 0x33422e2c7a10bfe)) (q (w 0x10ac50d46018546 0x290c3e9464d9b02 0x1ea40b1875e8cb3 0x16ec6a487728cc7) (w 0x4d43da466588e6 0xce45ac4667806a 0x1d2c67487408cdf 0xa740f184d28ce7))) (q (q (w 0x19cc0aa834508b6 0x41c05f854d0836 0xf1c2c186910dc2 0xeec0158405038a) (w 0x9d463982f50e96 0x1d4c63a8741042a 0xbd4140820504c6 0x16ac13a82c90d2a)) (q (w 0x1ec2269c157038e 0x16ae1e38633042a 0x19ce16481570e09 0x55c01a8c931921) (w 0x19f60b486148cef 0x33ec3e683a70891 0xbbc3e18a510832 0x3d418683f90a5a)))) (q (q (q (w 0x19cc46c83bb0c1a 0x10f4211827709a6 0x5a45bc443d887e 0x23fa21fc43d038e) (w 0x444064868b01d2 0xa0413b81350e46 0x2d12074c15904ea 0x18c4638820904c6)) (q (w 0x3243af8af90d06 0x1da413b81351a6a 0x10f413a828102ba 0x17a46b04159887e) (w 0x188c08886931926 0x4d43a0874b0776 0x55c0ac873b04ee 0x10f413a82810846))) (q (q (w 0x56621e8c81087e 0xd4a140c54d0c89 0x174509435386b6 0x10ea1adc02f07e2) (w 0x1e744f38ab90766 0xaf429a87930f36 0xe6c1cb87a114fe 0xd7c095812907e2)) (q (w 0x1e543d3803d1532 0x17422b83b906b6 0xbc20288c107e2 0x4840b7841086b7) (w 0x13c4611443d8256 0x178c12b84d10bbe 0x2a6401e873f023a 0x170c3c782c7087a)))))) (q (q (q (q (q (w 0x1e4c3bb803503f2 0x1e64095812900ba 0x2c541c585b084af 0x44c14b438b8846) (w 0x63c06781c1042e 0x1e7c02286530bea 0x2bec53f801d064a 0xe8c01e87a10c66)) (q (w 0x1ddc3cd827304e2 0x109c21284570f26 0x105431a84051182 0x1e3c3d283fb0c8e) (w 0xd6c32b87a70716 0x1741f882570772 0x763c88799005e 0x14cc1ff832d021d))) (q (q (w 0x1ddc3cd8791003a 0x1e9421384570f26 0x195c3d3838b0f1e 0xfc412b83b906b6) (w 0x763cc802f00ba 0x4ac00e817305e5 0xd6c3d283b90846 0x1e6412b86570f4e)) (q (w 0x7602e802f07e2 0x4ac090816f081d 0x43e00e830b060e 0x1e9a089c49b1409) (w 0x1e842118391161a 0xe641dc84570cae 0x43c52c87990f2a 0xfc402e802f003a)))) (q (q (q (w 0x8542f287ac803b 0x2f3433b410f8422 0x8c11c86950592 0x93a095c15705aa) (w 0x110416f81bf169e 0x18d420288b3028e 0x1f520a3c215082a 0x35d4631842902d6)) (q (w 0x2dbc4c48d808383 0x12642c8882a842f 0x11fc1f8857b061e 0x2be41f7854d08b6) (w 0x85c1dd88af19d2 0x1b8420a8c7104c6 0xa4431b86351166 0x54c05f81f1037e))) (q (q (w 0x2e8c2ca4217842a 0x95e5638594849f 0x1d943f583bb0a41 0x9e013862109f6) (w 0x10dc46282bd142d 0x46a138c14d029e 0xaf451142f38046 0x21042a287be860f)) (q (w 0x18821adc7a70eb2 0x18f43ca438b9922 0x344c3a543a380ba 0x143c28a82850e8e) (w 0xc3c1ad838b0746 0xbdc13181bb092e 0x52c0ce81fd185a 0xbcc2458c6f0b92))))) (q (q (q (q (w 0x9d401e88ed165e 0x9b44ce435b860e 0x3243198817102a 0x1d04215862c886f) (w 0x10f6597873b0e96 0xb2434a81b313e9 0x23b413a803d087a 0x4b2164c35b026a)) (q (w 0xb240258cfd165e 0x3242096c35b11da 0x9c18785150b92 0x6ec67e84970746) (w 0xa0c616804b035a 0x4d413a803d04c6 0xd6c09680e1144a 0x9e4768b1311da))) (q (q (w 0x6dc6228c810b09 0xb2617b869513aa 0x10f61d180c90b55 0x10f466a8cfd0579) (w 0x23b4164826307f2 0x4b4070835b026a 0x9e13a803d004e 0x1d7c5ee80e90a2d)) (q (w 0x38451280ab0b92 0x48451888c30d32 0xf45c583bb11da 0x4d4013803504ea) (w 0x2f343a0828306b6 0x4d401380351626 0x16ea013c8ed06b6 0x1c8c3de84fb02d6)))) (q (q (q (w 0x172414387b910fa 0x1ea45e687ad0156 0xc2074c01f004e 0x10540e286e111fa) (w 0x13ec528806b080a 0x1ee2018c4290736 0x10643db80310296 0x2f3407487bf0852)) (q (w 0x1ea43d687410776 0x11d43d987ab0f62 0xcc2074c01f004e 0x230434c8afb06fa) (w 0x2ce2096c68d0d12 0x106c1bd83810be2 0x1b2096c3bb025a 0x18cc1dc81c5133a))) (q (q (w 0x240c007406d825a 0x7cc03a8b2d00de 0x1be37b82e10cb2 0xb2606580cd134d) (w 0x22fc3448c710836 0x1bc41086470776 0x8542e787731066 0xfd41f988cb0f16)) (q (w 0x1064013806d07ee 0x2672036c3bb006a 0x1b43e983f7025a 0x9ec1438035004e) (w 0x1b6214801f04c6 0x20ea037c27b0f4e 0xb866ce84fb0296 0x1b84674845b19a9))))))) (q (q (q (q (q (q (w 0x1bc03682e1080a 0x35d2036c035003e 0x2fc0838157056a 0xd41e384b30b12) (w 0x52c408406f8f8e 0x1bc15ac4fb1b02 0x1f1c40b82150562 0x98c013806d0f32)) (q (w 0x229c4bf406d84f6 0x1bc14387f680df 0x1e543fc89b50562 0x9ec03687eb0f86) (w 0x1d4a036c01f004e 0x4b427d8c2d157a 0x1d2c15884290b12 0x71c3a187590e8e))) (q (q (w 0x7c131802700da 0x1d4a036c0e9006a 0x2542037c4fb0156 0x12ac04689b7057a) (w 0xe64567814085c3 0x7cc2af82e10ea6 0x159434c82a90556 0x1d3403783fb0b12)) (q (w 0x1d0c3a587450e7a 0xd400f8263038e 0x1b40748027050e 0x2db426584788557) (w 0x24a2170ccd5168e 0x1e40a9800f132e 0x5bc0f78051092e 0xb2c0d681bb0372)))) (q (q (q (w 0x6e60d9802705c2 0x30b43ab860b06e5 0x6e40e3874300de 0xd413180270556) (w 0x6e2037c06d01d2 0x1b40378747050e 0x2d1c0e582bc80db 0x1b4037c1b319aa)) (q (w 0x10a4096865680db 0xfc46588c2c81d3 0x1d64018875301d2 0x1d143a584750292) (w 0x3112018c7490e9a 0x12c42ca41b98962 0x103c0ce866e8557 0xb861558cf90ad6))) (q (q (w 0x189428c8b490351 0xc2450782bd0996 0x249a0d4c479054a 0x1d4439f865f05aa) (w 0x1a941a58b570ca2 0x138c16d848d017e 0x2ba43a942a58776 0x16c40d4849b095e)) (q (w 0x11e426a82a50846 0x1d243a582e1185a 0x71c3a187470062 0x6a60368289004e) (w 0x214451a865f0729 0x24c34e831916ae 0xb6c24685f3017e 0x30b43ab8543079e))))) (q (q (q (q (w 0xeec3a6873d038e 0x17aa152c42b0e92 0x163c54b86990a9a 0x6e415584b105b6) (w 0xb1c39d842b054a 0x1d241dd80310352 0x71c3a187470e96 0xc6144806d004e)) (q (w 0x1a64461807f15f5 0x7ec02f407f85b6 0x2ffc3e388110e5a 0x52c15e81f680bf) (w 0xfdc28387f30353 0x7e43e189950fee 0x117a0dcc03d004e 0x1b2415e42a5824a))) (q (q (w 0xaae03c8acd034e 0x1b240f5814f07bd 0xa9c050819d0396 0x72c007812301a2) (w 0x63415282ab060e 0x17b2018c06d0062 0xfbc67480cd0196 0xd341c086810dc2)) (q (w 0xa5c1ac863b0c6e 0xaae10a83bb0882 0x17a170cb8f19d1 0xfc42ca8cb10936) (w 0x35d42dd8457102a 0x1faa02fc72d073a 0x2ad42204307856a 0x29dc0c881bf04aa)))) (q (q (q (w 0x22cc03a82151676 0x93c40a4309880a 0x1fac1cc85bb07e2 0x64416f8216869b) (w 0x273c05f825518e2 0x2a9c1a68147020e 0x22cc46083091022 0x5d403a8307080a)) (q (w 0x9c3e3801f17b2 0x1e6401887b1042a 0x85e070806d031a 0x1fac10b82b500bd) (w 0x9c036818d17b2 0x17e0708031003e 0x1f0c3d685870ec9 0xb7e27f82aa842f))) (q (q (w 0xa5410a82af0f21 0x328c34985e9052e 0x52c3b741118222 0x1d9427f84fb0eda) (w 0x13ec0d487b8852b 0xeec14a81110f5a 0x1442157c1bf003e 0x2d7a1a6c42b0222)) (q (w 0x1d7c3ae8773148a 0x1a641f883f7069a 0xfec2c282170dc2 0x2f640df82af080a) (w 0xeec013806d031a 0x384018801f00be 0x220210bc16f02ae 0xfd413284e71962)))))) (q (q (q (q (q (w 0x11cc33286d107e2 0x16146328565097e 0x1eb2132c47507f6 0xfdc290848d0702) (w 0xd3621583bb0be6 0x25a21adcbfd0121 0xc0a10bc14f042e 0x34405c80af0176)) (q (w 0x2bc5ce8968815f 0xc40c68229042e 0x25a2057c0e100da 0xa52057c0af02a2) (w 0x1b7c34884151946 0x3e422d8ce90dca 0x2f64093896903ca 0xeec013806d031a))) (q (q (w 0x384018801f00be 0x2e41ef40bb842e 0x13d2093c153173a 0xdac27d8c490a3e) (w 0x1fdc24884bb099e 0x33a41fb845b1b36 0x1a0436f840315f2 0x18bc3158631061e)) (q (w 0x55405f82550bce 0x7c40c881a7016e 0x85405d80af024e 0x9c036818d17b2) (w 0xc400f805f0776 0x25a2057c21701c2 0x1b410b80bb824e 0x36b43ae412781c2)))) (q (q (q (w 0x1e44390839d024e 0x63401380af0f2a 0x7cc02f80e100da 0x32c41f8807e815f) (w 0x13ec1a687b90122 0x2f64132875f17ba 0x1e3c3bc81f30776 0x1c8c0b587ad073a)) (q (w 0x2bc05d807f8f52 0x9c036818d003e 0x85c02f80e10062 0x2be2ec800e8123) (w 0x16cc09b803901f9 0xe42658a168073 0x78421184290f7e 0xcaa01cc00903a2))) (q (q (w 0x41c01c841d116e 0x240c05780d502aa 0x1c8c03f839d02d6 0x63401387a90f5a) (w 0x7c02f83bb00da 0x78410b80e10062 0x14ea01cc09103c6 0x1a0c3738afb177a)) (q (w 0x7410a82970bd2 0x2ba03fc3bb07e2 0x1fc080809f181e 0x1b40c68155020e) (w 0x17c0708031003e 0x1fe0f181e1037e 0x1fc06880d5015d 0x85c04881e10072))))) (q (q (q (q (w 0x3540ce80ae8073 0x6f4081407f81a2 0x1b41278595042e 0xfdc1ad409181c2) (w 0x278c00780b919b6 0x9c10b80390202 0x7c02f83bb00da 0x1fc04880e10062)) (q (w 0x5d401b81028123 0x1e40d381ef0072 0x1612057c0e100da 0x2e405dccdb055e) (w 0x24408089e3001e 0x6345ec82170072 0x384018802700da 0x24603f80af00be))) (q (q (w 0x40402a809f001d 0x2440ba8075139e 0x1fc070806d015e 0x1d943ad82de8123) (w 0xd64220811105f6 0x2f741e7409f8776 0x3c08c809f0cc6 0x6fc1dd810700aa)) (q (w 0x3f40de849680ab 0x5bc48180b903ce 0x2be03a89ce813f 0x1540578bd90175) (w 0x17c04883f1003a 0xc4036818d003e 0x1fc23a802701c2 0x278c04f800e8177)))) (q (q (q (w 0x2bc10b80390176 0x9c23a899700aa 0x1fc02f8031003e 0x634048801d07e2) (w 0xe2018c0e100da 0x69c0f7805583fe 0x7b2018c03100f2 0x2d1a02ac03100aa)) (q (w 0xc402a80750072 0x2cdc37883b68063 0xe661684ab136e 0x159424d82631889) (w 0xfec36881fb0b9a 0x2aac616405589f6 0x7c037868480bf 0x1fac15a838c80db))) (q (q (w 0x243445c830f0776 0x285c0dd894900ce 0x694342805103de 0xb6434c88f7125e) (w 0xc46aa81a910fa 0xc4036805f004e 0x53c0a6830480bf 0x2e92036cbd90046)) (q (w 0x7ac0f781cb057a 0xb8416c406f833a 0x226c43e838b0746 0x7445d284cb08b6) (w 0x67402881eb03de 0xb6203fc03d1aaa 0x3241ce8c710c52 0x1d2c51387b10e5a)))))))) (q (q (q (q (q (w 0x1bc03f87990fd6 0x1b401e80311aaa 0x1d0a037c02700be 0x1af41fc8d3100aa) (w 0xf46aa8039186a 0xe640d487528073 0x1e7c05a82e280ff 0xd7451887a70b1a)) (q (w 0x16dc27f83bb01d2 0x1a6446186a50ca2 0x14ba048c39d05b2 0xf43cc8a390192) (w 0x1a7442886990cbe 0xd740488284813f 0x197c1ce82d9013e 0x23ea048c03d0732))) (q (q (w 0x32439c84e30846 0x1c8439283bb01d2 0x1fc048872d0e6e 0x1bc0dc865f007a) (w 0x1b40188d550072 0x21f201cc02700be 0x1ec202fc391136e 0x289c6c08c7117da)) (q (w 0x115c064835d0c2a 0x1a94318865105aa 0x1be16c86991186 0xb54037807f0e8d) (w 0x9c6aa803d003a 0xe4208805f07e2 0x313c208401d8062 0x7600e80390062)))) (q (q (q (w 0x355435e80551635 0xe4555803c8073 0x30b461a82011a62 0x74018802707e2) (w 0x1fa41cc88028073 0x9c01c80311aaa 0x17e6aa839880ab 0x19445ab826305a5)) (q (w 0x1a9405f828500ff 0x1d4c3e782d906ba 0x1fc3ca40919022 0xd7403786a5017e) (w 0x1fac3e1874705b2 0x21f402a809100be 0x7cc01380311aaa 0x741008039003a))) (q (q (w 0x26240d98b6a8063 0x7600e85a9034a 0x745ec82710241 0x76013803105aa) (w 0x72018c8ab05b5 0x182c06c401d8b92 0x2a2a01cc7f702d2 0x9ac17140558402)) (q (w 0x1be1dd858280bf 0xb6203fc1f71515 0x1c8c0fc8c91073a 0x260c3ea4091806a) (w 0x22b4189409f9226 0xfdc28340bb80be 0x2c1c01540d184d6 0x27c48987a88223))))) (q (q (q (q (w 0x8bc147821c813f 0x94c12a8099008a 0x1a4431884210836 0x2660158403080e) (w 0x2c2085c0c90215 0xb1403440b182e6 0xfb2034c20505ea 0x107c6048379019a)) (q (w 0x1a0422583970a92 0x349a08cc02b0d22 0x1f5a093c4bb026a 0x6fc0f68067071e) (w 0xbe401584070ce2 0x1f5a09bc2ff05f6 0xd409b81a989fe 0x49e09387ab040a))) (q (q (w 0x19c40df8bf7071d 0xbec17c802b080e 0xb5409bc4ff05fe 0x287c3f241b9824e) (w 0xe4403e84d518ca 0x1afc1c783890aaa 0xbe401584150ce2 0xb543e084bb05f6)) (q (w 0x81c39384ff024e 0x1f63eb81b903e6 0x2d2093c2b100bd 0x9ac169805f03e6) (w 0x25440e1856e80bf 0x1f7c05ac2a3095e 0x1f600e807d0373 0x1f920e1c5010491)))) (q (q (q (w 0x70c1f483f713be 0xe220e1c2f905fa 0x14040e18391078a 0xbec17c87d90fae) (w 0x1f5a0e1c07d0fba 0x2abc1c741e18a02 0x105c4c088b10912 0xbfc17d82f9080a)) (q (w 0xfe430941e38a02 0x1f6439387450192 0x72c53b815702ee 0x7e416a87ab00c2) (w 0x1f43ee81c3006a 0x1d8c21c860880c3 0x5cc3ec87e70e8a 0x70e17e813502ee))) (q (q (w 0x1f43ee806903c6 0x4da034c20500c2 0x81403487ab006a 0x130a034c0610fbe) (w 0x259c240838906aa 0x101420b89811162 0x13f417f82fb05f2 0x1f43ee806905aa)) (w 0x1863eb80610fbe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131956629979247),(1,100949475320866992872972302),(3,1338782651207984607975840436797446),(6,1135044010999431201),(8,83567246057496),(10,67963555881682433734205539306254295058),(12,8389353535),(14,1892467),(15,1523798),(16,1630431714076123171),(17,102816552321087),(18,1532087),(19,15503728755),(20,1085494517816492198),(21,28723494974),(22,149741357284124946465116886814337360117766),(23,119309226336310),(24,235851418894368),(25,100059249319959),(26,516155),(28,5132063681232065224090332623781913),(30,1491030),(31,37783396443447392205013017),(33,1085496166009774171),(34,14315123812294747291714),(37,1917039),(39,4612181473766201106491),(40,11812520075),(41,299615645461891783584133873686),(42,15704924271),(43,15637946544),(44,129758144512204),(46,12214255649),(47,6490997543674864084549563834621984),(48,16173785143),(50,53198639723788536736989320),(53,4612181464419546939424),(54,1040437079254106175),(55,35063092015407191892148274),(57,7674638256168789745799),(63,128658364448879),(64,1099002566376079474),(65,7140235157680448366439184820985926),(70,1139543212648005808),(71,282280554242613596177798807573),(72,12987345580994763358271),(75,136351992373368),(76,85314976584712788840320890790441181340567342682521622),(77,1085497818096656555),(79,1135012671697158205),(81,15503646784),(82,8275495495325027470238759445069849),(83,124257364795506),(85,139104395673785),(87,84672664223889),(88,1053948428160467101),(89,299615645461887267889878343702),(90,132506923622514),(91,10537361542),(93,299609298010939399886734811168),(94,11812323463),(96,255042247670913649905022271513),(98,277330306792439746886575341625),(104,36574175399352096763863072),(105,100615582834826),(108,5131994359915222903467264696385561),(109,842266599142613106),(111,1585317102519705677),(114,12618117929805699014681),(115,4612082370932885618717),(116,309519769796362775329958772768),(117,3357667744022092029963),(120,1121496924475826326),(121,106115422748829),(122,12885426239),(123,122407096840672632358789126),(124,127008760971398),(125,139104395854029),(127,7859263322892843270280),(132,1585333595462557769),(133,93696215524046854884212761),(134,87971266215951),(135,9334759629665683824691),(136,4058675554468357455894),(137,111229772150296315935154256),(139,1670868451063119914),(140,1226677113987706167694439754484926394008870938),(141,16912957503),(143,1139513520599122034),(144,100066296062006),(147,792319408538911166999459979296),(149,819741448072519713),(150,309519770534250554876477759567),(151,127005875388586),(152,102816619257919),(153,12953452697),(154,16980123835),(156,2292184662247784636626975202754589),(160,15052993573043837698114),(161,623988277804297944960393756820),(162,1532043),(163,2880386923175431233051237208563738),(164,138548666163224),(165,16175161575),(172,1139532211961094177),(175,3984978655114472964138),(184,1135039612953886913),(189,32342566113845914806902846),(190,12953297049),(191,129208120262843),(192,1040437629345513535),(193,1085496167016906928),(195,129208119517298),(198,127005942538393),(199,1819509228529090594),(202,161631833481222),(203,161635054706694),(207,136901748514951),(212,7449960515),(220,1085494511440576579),(224,1135012668878069793),(225,7121285474097388052535),(226,34760676011998004210286618),(227,105563317084184),(233,132504104665241),(234,1581209),(235,16712081644),(237,105565398097984),(238,528181378281776867204016186344669364633632),(240,7449927747),(244,106114684608672),(250,3948013103325702045758),(251,16175128802),(252,639039),(265,1139531664554434669),(268,102816686727334),(269,132506654802103),(271,37783212016549499465474110),(272,102816619585650),(273,100616455217266),(274,102816350888050),(277,4665206776114060220146751226658822),(278,14027382927),(283,1116992773347090489),(284,138550948839487),(289,11208376458),(290,16174735513),(292,23019241534),(293,720659512994684952),(294,623996737665277793736596062240),(295,136903694680209),(299,136903694680206),(300,4868228962203051000725886990549017),(307,134154512908402),(314,1581239),(315,704545),(316,129205234262192),(320,115456573587507),(322,8855256894083166822423),(326,31133086873890274567962641),(328,1414163272303001642),(329,13356212883732445225039),(333,1585333595194130464),(334,1139544862251368636),(335,1099002567986659442),(336,9335174026261203189874),(337,129208120270962),(338,102816552149107),(341,1282437145588588169503867508872468180469301274),(345,1139547607271874674),(350,15705333875),(351,134705409581170),(356,16617195862012337906097615702759587863),(359,124808731189362),(360,124258908258418),(361,11806208975238511067168),(362,12885418039),(363,101167352119462),(364,193519952724000),(365,193520221224992),(366,139104933027954),(369,11806208975238779568160),(370,139104664330354),(371,1693419988130136120),(372,1693419987324829752),(374,12323474436581845762127),(375,105563317551137),(376,1693419988130267224),(377,138550680223807),(387,15503056986),(388,596735461318411633478584459319),(393,1585333595462623264),(397,12322888955985366491143),(398,1711436585663037532),(401,127008761127095),(403,8356949506672030891834229574074393),(404,1711436585126035516),(408,193520221225040),(409,1932160244524965910),(410,108203104102101054196080678),(413,129208119910514),(415,136903225057464),(424,8596727708541870350353),(425,3724374190010358692954940556812780699958952002),(430,34759975013199154105229334),(432,5111474264009975627830185374777369),(433,1711436585662906428),(434,126034501605920164077453324),(435,129758144512209),(436,136905641074802),(438,15436898419),(441,5131994359915222907970864323952672),(443,1499289),(458,13872496542212319518776),(460,508955141706596384),(464,264950301641537241042660229199),(465,1080963972033134646),(466,3800425639937143431200),(467,132505379938449),(468,3247018814125625311254),(474,465522895143708307142464802077541291606022),(476,495446542451720224),(480,33248707026690681051070496),(481,102816619348082),(483,4058562950183015301142),(485,36574064718886004769308697),(486,3394597274163891191830),(488,132506923589815),(490,24831221861),(491,1058473471284658290),(492,9335151500565276999836),(494,1135044011469766832),(501,1932092624492707862),(509,27716862014),(510,102816619520151),(511,4464634543873532084280),(512,34760011924706101771714630),(513,28991930430),(514,28186624062),(515,4058765635257266323498),(521,62476231120297846563851675032787419202),(522,27918188606),(523,28455059518),(524,3948017612972844769342),(534,101167351881842),(535,15503999110),(536,931043344219167655751412547668),(537,495428397959561242),(538,134155586928754),(539,5111781273140382489432462289461273),(541,2515266406971510306941989988876316),(544,4243246565351491977242),(545,136905574195408),(546,106394327428013047157358624),(550,34760417753075723381891134),(551,124259378307186),(552,1058472920589443186),(553,11806208973589042167833),(554,136905574072434),(555,495444342891593760),(556,1058472917166243954),(560,194621209362531),(561,194621209395299),(562,4685796227187585439156907138277398),(564,9298276030114566692978),(565,1135043460707270770),(569,495446541914849312),(571,842274297670320242),(574,1751961284989214726),(577,1585329197147611168),(579,13872496542762007986201),(582,3394610785512663367712),(583,579425458482892567591250247694),(585,12765664862997775466522),(586,16174743735),(592,103371643597288691664085014),(593,1098993770350174322),(594,33853797224871843798024226),(595,1139547610493157490),(596,8338874179505261527154),(598,1585335794418778144),(603,9150269686871960772624),(604,9335174021861411586162),(608,1032479775976032704315389599826),(610,8633913996093527572594),(611,1032495794575179479632694444058),(619,136904970133618),(621,842273746773426310),(622,6899911046513921441906),(623,9298181398442399359055),(624,206716307021912),(626,391856603189739542),(634,1135039063265132748),(643,36574175403855696391241760),(644,105563586011200),(645,37783101327067960268169248),(646,106394770402078996147396640),(649,131957100691567),(652,846779546498056307),(653,1058472918575751231),(654,1058472918307094642),(657,1121528814205796553),(659,12987642871347265273888),(660,1139547607271792754),(665,4464607518977232977976),(667,72541305245636370537054270),(668,136905372565657),(670,1040433780853497971),(671,136905372664016),(672,102266930913395),(675,4685796227187585439156907070922774),(677,1135043453391888462),(680,8670992131822111735862),(683,139104932470898),(685,1121523313359118450),(686,1499281),(687,1585317101915709472),(688,13724936101522781667380),(689,13724936103172250435636),(690,4058576464280499388448),(691,1139547610090733682),(692,1139547610493419634),(694,11806208973589243494429),(695,1058473471284396146),(696,1135044007845879987),(699,3800425643785434152982),(700,846779546565034098),(702,12987642818566344540192),(703,13651644583309428244530),(704,76168082668451460773560352),(705,4280162599536406544434),(706,5756032729822767071264),(708,4058576464280767889440),(715,139104932995265),(718,36574286183411974834413593),(719,4280162599536138108978),(720,139104932790386),(721,129205167120498),(722,1058472920589369458),(723,139104396075216),(730,12987624847049795174432),(731,4058680056418180210705),(733,4464607509630847270944),(734,1499271),(735,4612208498113751253054),(736,138551351492671),(737,138550679429174),(738,76171181915150212118994998),(739,138554169442367),(740,1892497),(741,33247858395388050483183641),(742,13577312602188029632529),(744,14351864145614343323654),(745,31133086873890826404233238),(746,1925259),(747,128655343607866),(749,282280554242613596177798807570),(750,16174596238),(752,34760676084064395414978602),(754,139100771729565),(755,215426352397781691466688806934),(756,3547451),(759,136345482371159),(763,3350807),(765,3449113),(766,3547417),(767,1080992565644091446),(768,9298240006268302876786),(769,16711606448),(770,1260141844575621284903469269144624818590859296),(774,10201079841),(775,3187043),(776,3186983),(779,34156213084169693171335200),(780,16712081591),(781,3350823),(782,14647165200672710262850),(783,4464607512380096249918),(784,8855274873293948534816),(787,15772115105),(788,2892087),(792,3547447),(793,34760676007492755315474454),(794,3416379),(796,869297544634531894),(799,614090803521092542702476001312),(800,3350845),(801,12953264161),(804,1860034480363200537),(806,128653330341981),(808,3547457),(809,14942313105852063088706),(810,16617114724944771795730637837180223498),(811,4612181464420083810336),(812,1116998270368808993),(813,1058472918978617407),(814,15052993570294320398402),(815,1116998272919207993),(816,12416499858),(817,864793393505976353),(818,74959156695701799347666976),(819,1139537162514776127),(820,309520072027714082450652397600),(823,127008157278374),(824,3514703),(826,139104396075234),(828,9298244508215709925542),(830,103370241644737436779225110),(832,3514711),(834,127005942538416),(836,3383643),(840,3514715),(842,139101174431901),(843,128655344197808),(856,34155954829757058545614870),(857,3481959),(858,6899834467178045816895),(860,284758853980834210783664201807),(861,4612208486017848016928),(863,3416427),(870,103367400792108542871592982),(874,3088753),(879,3416435),(891,11806479192865622130720),(893,15089999657227778498594),(896,12550717579),(911,8634112154473641828406),(954,1134992876326314011),(963,72539681625894416395173932),(971,12322933991431280402446),(983,136351924822074),(1022,1540297598853333062),(1057,1135039055814860879),(1058,1504264403250921542),(1059,12323542065895017365574),(1060,16108011631),(1061,131951596609617),(1064,3449209),(1071,76169410680890284292161568),(1078,138554169442397),(1080,12765664863547799822362),(1082,614090803520930393326292025372),(1084,13023964301730452537376),(1086,16107307089),(1090,1540278906014588953),(1093,138555109081181),(1094,203417369329699),(1104,3121505),(1105,16712081601),(1109,3514721),(1112,3481935),(1113,3449143),(1114,136904903041251),(1116,13651613032275862511698),(1120,3449175),(1121,3383639),(1122,8523238027003419541567),(1124,127005875388566),(1125,136351656386614),(1127,3416445),(1129,14315123807345938333762),(1130,105560700477504),(1131,131954281144384),(1133,136903694680231),(1135,37782289566731082144284704),(1136,102815814008966),(1137,12550627462),(1138,129205167063206),(1140,72542633429224076134252606),(1141,132504104698040),(1144,309519165923766793321067053073),(1146,132502963200105),(1148,16174735499),(1150,3416411),(1153,86321931640974),(1154,139104396075240),(1155,16175128774),(1157,129758144512075),(1162,4464634533977860276256),(1164,15435948118),(1175,3383667),(1176,10470006877),(1179,1135039612953501872),(1183,129207784259722),(1187,113648325319781065383968884),(1188,12282159242),(1189,13651153631026661179442),(1191,1053944578527314058),(1193,9298028310144627376284),(1194,6863008486290155315225),(1195,222108463186019),(1196,15772434619),(1198,1558361479949549659),(1199,129205167063182),(1200,9150422813657874776121),(1202,139102986403957),(1203,3481963),(1204,1392782),(1208,4612181450124486393898),(1209,12282372246),(1210,7261729108613627952497468728164422),(1214,79170877661263),(1216,3449191),(1219,16712106200),(1220,15771943051),(1221,9150665990447110275104),(1224,139104060383445),(1225,22951780374),(1226,1116998272918601785),(1227,14564253830),(1230,37783396492997435614281784),(1233,4888645085047202400040100240490528),(1234,4612181464419681255486),(1235,2028466290842674116885172300431366),(1236,127007620407462),(1238,100063276326966),(1239,3288653839),(1240,76171476905389819678933024),(1242,16912195662),(1245,128658095685808),(1246,869298094524833945),(1247,2028466291749516060052333485178886),(1248,132502963167313),(1249,128658095743162),(1250,136354877866095),(1251,1558314196654440474),(1257,1585333594590093344),(1258,12953518225),(1259,1085496716571312273),(1262,1080990367291924544),(1263,16712081616),(1264,132506654998704),(1267,846820506821127387566534443087),(1268,3210093795282921119769),(1272,4058698075764693647385),(1273,4612208496463409823804),(1275,131954280898624),(1276,891803995953234055),(1277,109413756493959),(1278,136904768684215),(1280,2515308503280075497729613917339700),(1281,1040455771086053542),(1283,27808540869951695685419030),(1284,136904768684199),(1285,136904701657304),(1286,106113677271068),(1291,15503999142),(1294,12322934004626561294410),(1298,139101174235293),(1299,864774697379110967),(1304,1540278906819895321),(1308,13873068541700488462426),(1309,702628066148712473),(1311,9335151511563212128460),(1312,76473745650166570851860680),(1316,126456051916854),(1320,508957341333971006),(1322,1187975),(1325,1139547061341741273),(1326,11806208975238779568153),(1330,1085495067505336465),(1331,846851936235817990384456908807),(1334,132505111232654),(1336,1085473625417687185),(1337,1135013221654544545),(1338,4464526432741718720537),(1339,16174629009),(1341,213858635800582),(1343,1139543212648243404),(1345,12618036865563303231567),(1346,213862662848611),(1349,16108044399),(1353,136905572950073),(1356,136903761952921),(1359,136904768684185),(1360,37783396470468992050004030),(1361,11806479192865622065184),(1362,1134986278518628433),(1363,16106864721),(1368,9187523493234663153830),(1371,136128068501605072126751667837006543773702),(1379,1908878),(1382,15503999111),(1385,16711999686),(1388,117570471157442691406618630),(1389,132506722107577),(1391,132506990731457),(1394,13356212885382316703818),(1395,12953264273),(1398,109411845440759197577207819),(1401,136904701575321),(1404,12618090910408166268950),(1405,12618090910408166268998),(1407,34760011924705551143452694),(1409,132506722107585),(1416,1139547609419432119),(1417,12953518240),(1418,6973711533054328791094),(1419,128655075172406),(1422,129205167079563),(1423,842261101785850001),(1424,940931148534558564588705980448),(1426,1908897),(1427,128655344140454),(1429,15637807274),(1431,12953321625),(1437,132502292406414),(1442,106115221553297),(1446,842274297670189194),(1448,6899906535768877908119),(1451,127005942538390),(1455,111829918476942290041921591),(1460,1878064273109434418),(1461,101167352037514),(1462,15704998073),(1463,10268893322),(1470,1121530462466408600),(1477,102266795933759),(1478,12550799499),(1485,842261101517365390),(1486,1196175),(1495,12416499854),(1498,129207784398986),(1499,1515690),(1500,15772115129),(1501,132506722107537),(1505,272373408220917990300324544582),(1506,1035933479626129471),(1508,136905372598417),(1510,12416393279),(1511,11812520071),(1516,105565600006207),(1518,102265051127866),(1520,1139543212648366256),(1523,12322906976431257542726),(1524,100949364703452945466384398),(1526,96722736381093846073147424),(1528,1053947878135644223),(1533,16912711773),(1535,105565330817087),(1537,864791193677455376),(1539,16711688380),(1540,2028466291749516073564784185065478),(1541,136902151110816),(1542,16711688352),(1547,12765628834750780792858),(1548,12282151054),(1550,16711999714),(1555,495431696830038041),(1558,16644243545),(1560,1135033558256771143),(1561,12349530265),(1562,10201276494),(1563,128653061865561),(1565,1135044011470176432),(1566,12953264191),(1568,14564303000),(1570,127555698098265),(1573,100616522317962),(1578,101167351873674),(1580,15772115086),(1584,18777373889419200718953653516160606242),(1587,127005942538418),(1594,83570467921944),(1595,12282175638),(1597,4464607512378418135065),(1601,4464607510180603084832),(1612,102816686727306),(1615,720660613043437703),(1616,87971266240647),(1621,127008761110705),(1622,9298028310144090374300),(1632,623976789983317696341472624672),(1635,136905372663961),(1642,15503999161),(1644,138553901154415),(1645,105563586428961),(1648,108202919603130170765598758),(1651,105563585888289),(1652,111829881506892948957519927),(1655,16174735530),(1659,101167352037529),(1664,1116994972370542650),(1666,1135043455740772441),(1670,138548666663001),(1671,106115221397649),(1672,1035911484024758359),(1682,1135039612953878704),(1685,55616491367525793297227912),(1688,131951596798041),(1689,102264782659642),(1692,103371643597287042329468950),(1693,1035913683047768091),(1695,842273747645841542),(1696,128658498338992),(1697,126452226637917),(1698,15705358447),(1699,136355548889177),(1700,136347495669789),(1702,126456320352314),(1705,126456722677824),(1706,105563317993505),(1715,17115838850115866865028371556230905866),(1719,12766281934764289785882),(1721,105562780581921),(1722,105562780680225),(1723,1053921484755968033),(1724,1053947876122378273),(1727,128655746261056),(1728,15704383578),(1729,126456723005504),(1730,15435948122),(1731,136905372663991),(1741,136355146301551),(1742,138554169589871),(1749,127005874397233),(1759,864788442750910480),(1760,136901480038550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a617e82f90ff9 0xbe420b88b11089 0x70c011407d85f6 0x5fa09bc24105aa) (w 0x4dc3d5417f8546 0x13ec3eb4137806a 0x4dc03087e10056 0xbe442287d6826f)) (q (w 0x19c403087e105f6 0x2fc0784061826e 0xfdc4c987450fca 0x19b45e188c107f2) (w 0xbec17c88450736 0x1f64030879305fa 0x1846c38792826f 0x13240df8cee8387))) (q (q (w 0x2f9c27f866b0d7e 0x1e4c17f82fb05f2 0x1f7c3eb87db00c2 0x4bc1fe88c883c7) (w 0x1843c9812f8442 0x1014460806883cb 0x13fc0dc41e7806a 0x1f5c3f287d903ce)) (q (w 0x6e60e181e50f56 0x6417f82fb080d 0x2d43ef87db0fce 0x2d43ef81bf0352) (w 0x1e4c5db821a8353 0x78a0d4c1a900c2 0x10341c881b908a2 0x129a0dcc1b9067a)))) (q (q (q (w 0x1e4c0dc84ab04fa 0x86c56d81a900c2 0x6a625780610f26 0x12142188a7b0dd1) (w 0x19fc46186b30de6 0xbfc17c83f700d2 0x160308301000a 0x126c00284b50fc9)) (q (w 0x162cc81a90fba 0x29fc233844f0869 0x1eaa034c56905ba 0x119c27e80a703ce) (w 0x1f7403087930fbe 0x1f9448281b98fb2 0x1f640d4800500d2 0x10d41e88466800b))) (q (q (w 0xc2c03087930352 0xf441b341c3800a 0xb743f280fb0372 0x6a400284ef0386) (w 0x2692002c0610f26 0x1f7417e82fb03c2 0x1f9c3ed80190352 0x13ec09b4005800a)) (q (w 0x1e4c11080050fc2 0x1f207dc7d700c2 0x13ec07d87ab006a 0x1600287e10fae) (w 0x14280801d0fb9 0x9241f4407d8fae 0x3ee3ec82fd05f2 0x3c41088b690829))))) (q (q (q (q (w 0xfe43f2874501ae 0xbf417f80fb07ee 0x143ec80610f26 0x35c0988b4c800b) (w 0x1eac1fc8745179a 0x3c60308793006a 0x2f0c1ce855d0e4d 0x1f43eb800501e2)) (q (w 0xbf417d82f90fb2 0x2a4a002c0610f26 0x160c1e386330a9a 0x1f60ce85dc80c3) (w 0x2a9c4da84291085 0x1ee2078c4570772 0x154c2524025804a 0x312a07dc2e905ce))) (q (q (w 0xc3c30b4137839e 0x6e661683b88353 0x6e20e1cc2d13e1 0x9da0e7c4230c1a) (w 0x1e940dc8c2d086e 0x1d5c0e787d304ea 0x91c4a541b98846 0x1d641dd8633133a)) (q (w 0x1f520e7c4370e96 0x19f40e180e3133a 0x73c02e8275038e 0x9dc34086df0372) (w 0xee4015841502b2 0x11da071c423185a 0x2ffc13e81598332 0xe6401a87b1026a)))) (q (q (q (w 0x6e62d083f10fd6 0x119c216813716a1 0x9f423b825d11c6 0x15c42ad819f014e) (w 0xfe4478880e826f 0x24c439682a912be 0x7f4603814f0e96 0xa0c0bb817313aa)) (q (w 0x46c09b8bff05e6 0x203209bc8170ff6 0xa1c579859505da 0xfc41fc88b10e96) (w 0x2a9c09b8399082e 0x140c3fd87eb09f6 0x12c42b741378372 0xadc15c808e833f))) (q (q (w 0x3b412888170562 0x17f4318806914ba 0xc3c3528ad30ca2 0xfe44f480c905b2) (w 0xdbc29c874b144e 0x14943cc8bff0722 0x1f1c100860313be 0x4dc40888a3096a)) (q (w 0x1a63fd880b0f02 0x35d46638409074d 0xeaa047c8a305de 0x7fc01d808506e2) (w 0x2cbc19f8d7500ea 0x23e0478157050e 0x7fc01d80750111 0x3034177808f1aea)))))) (q (q (q (q (q (w 0x3032034c06902ae 0xda4207408f82ae 0x6b4044858f067e 0x1d456381ef035e) (w 0x23c0ab8d5503fe 0x2b1c50481ee826f 0x4dc6aa81ff00ea 0x2e740f7408f811e)) (q (w 0x6dc0828103013a 0x55c46d8595037a 0x2a6204ec08f050e 0x1d4044808506e2) (w 0x23c04e81570076 0x2e740a98d2a810b 0x734262408982ae 0x240c0cd88e1001e))) (q (q (w 0x4fa082c1ef12d2 0x4de166814306ea 0x129c09b88e50019 0x22405c81bd035e) (w 0x180c0828b9d02a2 0xa1c0428cdb061a 0x10240ab8c0d0816 0x25ca042c08f013a)) (q (w 0x27e4007419b81ae 0x3426b85d5063e 0x336c04484a71206 0x6ac0ff81b5036e) (w 0x2742058c0d010a 0x360ab808f050e 0x16542e083f108ad 0x6dc0cd887d1092)))) (q (q (q (w 0x3410081fd03fe 0x3a042c4d7050e 0x72c03c815101b6 0x115a047c95f0113) (w 0x19204ec84910fa 0xec03a8175020a 0x54c0a781028077 0x16540f78065837a)) (q (w 0x27206dc28711b6 0x17042ea803b07ba 0x4cc26b8287001a 0x21604280db07e2) (w 0x3f42d780b90595 0x54c0a784ed001e 0x2a64099808f13f2 0x6dc0d88ac7063e))) (q (q (w 0xb74253840b037a 0x135c2ea80850b42 0x10d2042c2871866 0xb742538409116a) (w 0x3c2081c2870b42 0x30ec54585c1001a 0x30cc09980db07e2 0x36e0428103050e)) (q (w 0x16541f885c101e1 0x8040fe81b700aa 0x30cc042810301b6 0x20ea02ac287001a) (w 0xb6432b83b9154a 0x1a5a042c3fb0d32 0x36e0cc825b0442 0x9f40d08ab1092d))))) (q (q (q (q (w 0x132c0f540f18962 0xacc5be85ad0207 0xa0c16e84b90a52 0x301c5398c0c8337) (w 0x303431380550336 0x311435a85368337 0x2a2c56381ef017a 0xb0c5fd814d029e)) (q (w 0xa0c0fe8c0d180e 0x2f60cd80551146 0x307462285130109 0xa0c0fe89c31a82) (w 0x254a042c11b1146 0x2f404282091a1e 0xa0c02a800d00d2 0x2df451f40858336))) (q (q (w 0x2142d082dd1882 0x15414188a30336 0x12e445a84a6810b 0x110c2e483ac817b) (w 0x19bc20783db1482 0x6b416e85a11882 0x159a0cdc055017a 0x66c23341a1889e)) (q (w 0x2eda0cdc5a10342 0x6840cd89910996 0x14a40f541ab8b42 0x6844c884cb0356) (w 0x6ae2d0819b0aae 0x191c34c82e30889 0x6e642483fa836b 0x4f409d808b036a)))) (q (q (q (w 0x16bc2d682a90596 0x2edc5dc84cb17b2 0xd0c253826304fa 0x6ac207833d0682) (w 0x66c53f85a50aae 0xb741f88c410342 0x21402a800d0b42 0x22c2e081b88117)) (q (w 0x15462085a5010a 0x4ec08185248277 0x6cc0d681bb08aa 0x12c1fd41038b16) (w 0x21404585c10206 0x8ec630883a8207 0x3bc0768443065e 0xb4c21384250722))) (q (q (w 0xb6c16c80c914ba 0x1e3441187590faa 0x3403484ad000a 0x22c2e0803d00aa) (w 0x1e9a09dc263010a 0x17e434c813b095a 0x1a42c581030c8e 0x40e1f8808b001a)) (q (w 0xbe1f8802f1981 0x6e209dcad30a25 0x148c19c813b0b4a 0xc7420784d5067a) (w 0x4f6620854d06d2 0x163c25884b50371 0x1a6434d88cf027a 0xfc421484ad0cae))))))) (q (q (q (q (q (q (w 0x22c04285c10206 0x4f6034800d00aa 0xda4207833915a5 0x15408184b10b1e) (w 0x20b42bb87f88207 0x4f43ac80c90206 0x1a401e85c1005e 0x22c0428055001a)) (q (w 0x125441d402f87e2 0xfc400687f90732 0x40e045802f04fa 0x88426e8b1d08cd) (w 0x46c09ec42d014e 0xbc13e808b0206 0x96a081c02f01e2 0x2720cdc27d0332))) (q (q (w 0xfc427a80db03fe 0x9f40cd82bf0032 0x40c02a8c4101e2 0x1a4006808b005e) (w 0xbc13e858f092a 0x6dc0d882d6813b 0xbe017827d013a 0x9f42ca81b70c05)) (q (w 0x135c41a409d805e 0x181427c84f7105a 0x143ea88230f1a 0x14fc1b781d681b7) (w 0x343413480da81e3 0x1f543d387bf1076 0x25543a040db8eb2 0x1a9432888df05a6)))) (q (q (q (w 0x135c3e64103895a 0xc7428281030f96 0x16fc34d84f9119e 0x40e21484ad0cae) (w 0x36a0cdc2b10d75 0x142c4f941038206 0xfe43a182b10cd2 0x40c01e84291a66)) (q (w 0x66c3dc410381b6 0x36c0818d310f9e 0x40e450831c81b7 0x1aa0cdc429095a) (w 0x66c61a8d110a02 0x343422b41a1807a 0x13544d481a119b2 0xe440eb830d035a))) (q (q (w 0x12d429f80f10b2a 0x261c1b4854d01b6 0x27a40cf8c3081b7 0x16541c884f3035a) (w 0x3c625a853f01e2 0x67e41d83990ff1 0x1e9c3ea803d01e2 0x3c40eb819e81e3)) (q (w 0x67e1518a0a81e3 0x17043ac8d0d01e1 0x214045802f013a 0x176a078c00d00aa) (w 0x28c412883bd0312 0xaa0c4c0c904d2 0xadc0c441a18b8a 0x6240cf89dc8313))))) (q (q (q (q (w 0x22141dc830f0276 0x22ac31888c30342 0x11c40ef86a50d32 0xfe40cd84ad0d76) (w 0xa2401e89870a9a 0x18043a7413b8852 0x5020c4c75309f2 0xee44f986fb043e)) (q (w 0x1d4c2df87510312 0x4ec3a6873d0e86 0x10a401e89870a9a 0x1354081413b800a) (w 0x14fc1c881d70afa 0x261c2a684290276 0x2742e080db007a 0x154042808b005e))) (q (q (w 0x3603480f1001a 0x1421384251401 0x3b4196823f005f 0x251c16d82d905d2) (w 0x15d407088231a0a 0x2160ad856c80ab 0xee422b842b154d 0x20e409387b88117)) (q (w 0x27641d87cf0f42 0x209a06dc08b10e9 0x1fcc408801d089a 0x9601a802481e3) (w 0x74a047cb8d011d 0xd443de4103979a 0x49e01a859717c2 0x2c9c1d0819d0ccd)))) (q (q (q (w 0x49c01e8d330f6e 0x1e3c11c8b8b17ba 0xe740b981030e82 0x8145a2872305ee) (w 0x9d405581f9006a 0x2c940b841278236 0x4d400e836d12b2 0x15341d7829e8277)) (q (w 0x230c42882f113ce 0x1a6434e8299012e 0x126c5958ac708ce 0x23c0b88d250a1a) (w 0x23ac4518c2d0276 0x4d4081820503f2 0x8c0b9817902ae 0x25e13a8127007a))) (q (q (w 0x25c1758279126d 0x4d413a8023040a 0x3240294097824e 0x4cc3a08d0104da) (w 0x1ef400e866703fa 0x1e3c04b87b9007a 0x40e13a8035026a 0x1d0443e83f90181)) (q (w 0x302c0998b4502ae 0xf404b86670506 0x9d409a80350f1e 0x306081801d03fa) (w 0x40e06082750471 0xaf42e381130921 0x203436d830f0cb6 0xc41b085d3079a)))))) (q (q (q (q (q (w 0x3241fc835d04b2 0x21f42e1814917f6 0x55c0bc817702e6 0xf406081030046) (w 0xc604b82750b72 0x2fec06483f90799 0x602060c5c30292 0x64406410384ea)) (q (w 0x4d40fc83171862 0x3040818275007a 0x21f409a817302ee 0xf40118179012e) (w 0x34cc048401984ea 0x8e00c803502f2 0x24613a80190471 0x13643db82a300b1))) (q (q (w 0xd5c02d836509aa 0x199c18c8c09137e 0xea450380eb09ca 0x2f74019869b051a) (w 0xf40118d331716 0x5cc391887d0ebe 0x1ee40fc815702f2 0x1ecc3bc878f012e)) (q (w 0x24461e87410062 0x8e01a801904ea 0x2f72019c2a319a9 0xc5c35883cd0256) (w 0x1d043c7803d0192 0x7e404b87b90736 0x9d461e80351a66 0xcc5b640598032)))) (q (q (q (w 0x2c4c01880590cce 0x6600c80910046 0x127417486d50b99 0x7e401a87bd12c2) (w 0x33da011c01901ea 0xc3c1d4403184fe 0x340424b8165073e 0x2fc3a08025003e)) (q (w 0x2d5c0c6821b036e 0x6640fc8b6d0d2e 0x172439182d50f1e 0x16601a801901ea) (w 0x2dac191801d0545 0x1e3c0cc80591312 0x16e00c82d5006a 0x27ec4cb82bf0b25))) (q (q (w 0x12c4569854118ce 0x1e3c02d8c1d04fa 0x16e00c82d5006a 0x2dac4c482a10235) (w 0x1e3c0cc827d0a82 0x24601a801905aa 0x7c68080530049 0x2fc06b88f912c2)) (q (w 0x1e3c0cc825f16d6 0x1ef400c80f505aa 0xd43da8097806a 0xd41dd87b08183) (w 0x2f3c00740eb803e 0xd43c7819911f2 0x3062081c01905aa 0x9402980bf173a))))) (q (q (q (q (w 0x7c07582230206 0x98c13d81b31a02 0x1ed404887bd0182 0xd43c7819900b6) (w 0x3a029c01905aa 0x7bc03c80510446 0xd43c781990366 0x1e5a02dc01905aa)) (q (w 0x22e418786e31162 0x8c3da80f9092e 0x1d402d89490e46 0x7bc028806700f2) (w 0x9ec0d981bb1a02 0x940cc81f904fa 0x6416a80350f1e 0x1644cb85928047))) (q (q (w 0x6dc19d82bf092e 0x1a1429e80dd1956 0x1e3c0cc8b5718ce 0x9600c82d5006a) (w 0x943da8091012d 0x9602980350046 0xd416a878f092a 0x2ac08d40518032)) (q (w 0x982012c02500a2 0x8040818949015a 0xd43c7819911f2 0x146012801905aa) (w 0xebc0288023012d 0x2f408d4053804a 0xc42a08b6b1312 0x1e3c0cc87b500a6)))) (q (q (q (w 0x8c00c82d5006a 0xc601283af00a2 0x319c29e82cf1405 0xebc02880230062) (w 0xd43c78199004a 0x3264011c01905aa 0x9601181990e02 0x3c03c81a3175d)) (q (w 0x9401181250246 0x7242de84da8063 0x4c469f40358046 0xc40118035054e) (w 0x9601281ad0b7a 0x5d4465887d0751 0x482018c0b30e7e 0x6416a8025029a))) (q (q (w 0x3d401887a0806b 0xb543d2812100ba 0x9400c803d062e 0x81c536403183f2) (w 0xa342e98c030722 0x2f14018814f1196 0xf4090805d03f2 0xc600c82d5004a)) (q (w 0x2b1c3d081a9092d 0x2fc4462834b0402 0x146c465814f00da 0x1740fc85b90062) (w 0xb5401287990242 0x3401a80230032 0x259c57285188063 0xd2c57f867f162a)))))))) (q (q (q (q (q (q (q (w 0x1c7c5f883170d9a 0x53c00e8c59178a 0xf409081f90b72 0x6416a80250f32) (w 0x232a018c0310046 0xd600c802505aa 0x300c59d8a550d69 0x185c1e087a1073a)) (q (w 0x1742dc8bc5062e 0xd401880bf007a 0x53c62c8bf10696 0x1e640fc80230242) (w 0x146012801905aa 0x125c43e830f0781 0x231456381ff00fa 0x2fc41a5805100da))) (q (q (w 0x16e401a814f18b2 0x1e64090805d03f2 0x8c00c82d5004a 0x16ca018c031017e) (w 0x100426a8423162a 0x2f141a586b9062e 0x3462c801d17e2 0xf409081f9029e)) (q (w 0xb5401285c30f32 0x8e01880230032 0xfe439f8bcd04ad 0xc401183f1029e) (w 0xb540128121007a 0x2b6402240198032 0x20ac2108be900c2 0xf9c3ce88190f06)))) (q (q (q (w 0x5ec47e88b10632 0x111c20a841703ea 0xfdc20c834b09fe 0x6400283bb07ea) (w 0x1bc25a88488047 0x8542c885950a9a 0x17545da87b5050e 0xdb43a788251056)) (q (w 0x9600c803d003a 0xc620d84470711 0xf54018888d134d 0x33447e86df1162) (w 0x44420a84170196 0xfc401283170a02 0xfcc1fc83f507ee 0xf400e80230776))) (q (q (w 0x25406740258032 0x17dc037839d0636 0x93c32e854d0e42 0x1a64143855f0b22) (w 0x44420b83fb1162 0x1cfc3ce83170a02 0x943cd805d1196 0xfd41f883bb003a)) (q (w 0x6401e83f307f2 0x2adc0ca4025800a 0x118c24481850036 0x1974329861b0d52) (w 0xd1c1a58501062e 0x11b4240401b800a 0x22c4018801b08de 0x105c08888fd1302))))) (q (q (q (q (w 0xfcc1fa8415080a 0xf400c8501062e 0x804536401b804a 0xe3c423839100ce) (w 0xc5c419834b02f6 0xd600c8501007a 0x8d415681151acd 0xa44219825104aa)) (q (w 0x24fc3d78211037e 0x105431a895905a2 0x6400284051166 0x3144d7856480a3) (w 0xb4422838f0abe 0x12042448193134e 0xd42ea805108b6 0x1e943e988210f16))) (q (q (w 0x26044588699001a 0xf94202841707f6 0x140400d83af077a 0xfcc1fa83f7062e) (w 0x1400c8025007a 0xa8c0c3842e8037 0x11840cb8098805b 0xc641f3860f0c22)) (q (w 0xfd420c8031008a 0x23f4419834b1042 0xfdc20b88b1082a 0xa4a01ac019000a) (w 0x1cdc3548a7708c2 0x211c1c9839d0ca6 0x22c401a83e303ea 0xd2c20a84170d7e)))) (q (q (q (w 0x208401688331b36 0xfd41fb87a51056 0x6c012803d07e6 0x940068019000a) (w 0x961528bb48037 0xfdc3fb82871869 0x130420a4035807a 0x14600c87f11a8a)) (q (w 0x8545af82b1022d 0x2ed449f87ad037e 0x1fe44da80510baa 0xdb401e83bb0f2a) (w 0x1945634051803a 0xfdc3fb8a9f006a 0xf41f8801b186a 0x11741a984728037))) (q (q (w 0x35d43968481073a 0x202c2ca824f0936 0x10144c0803d062e 0x203428084171162) (w 0x6400287eb003a 0x20543a58069050e 0xfdc1fa83f907e6 0x6e1f8803d0036)) (q (w 0x6140c58ce10f05 0x1bdc6d58aa2806b 0xaec08e876c80a7 0x41c4e384c7097a) (w 0x1a64344869b0852 0x15e44ae84a280b3 0xaa4158854d0bae 0x1a643448329063a)))))) (q (q (q (q (q (w 0x319a02dc69b119e 0x15e415482e304c6 0x1a94328822100b2 0x10a4051860d00b6) (w 0x14c2eb40598032 0x1944051860d00b2 0x6434c83fb0d4a 0xb6c0068c2c80a7)) (q (w 0x10a4051860d00a6 0x16668887fe80a7 0x100a02dc0190055 0xfe416c40618032) (w 0x123c109815e80cb 0x17440208115008e 0x10ac022882d0ed6 0x108c40c8783134a))) (q (q (w 0x1a4424983bb0832 0xc441a5867114ce 0xac340880d15f6 0x1400c87ff104a) (w 0x1041f380308083 0x124c33883bb0126 0x1ffc1a5802b0d22 0xc600c8825101a)) (q (w 0x35c0b7810d17d1 0x34e40118059088e 0x41c215876b0062 0x19c434086910926) (w 0x1ffc1dd802b0832 0x20943f7880d0696 0x6c410c40238032 0x3512018c27d13fa)))) (q (q (q (w 0x3a020c36d004a 0x17540b78903193e 0x1d3c083842b0ed6 0x1a4451884930836) (w 0x1e7401580230d02 0x6440687ff0776 0x1a60be801a808f 0x1e7451883e90e9e)) (q (w 0xa1c4de406d8ffe 0x16d415480590036 0x17a434c829105b2 0x34ec03686831186) (w 0x85449f81bf0556 0xdfc1c387b50baa 0x11c27f8d450082 0x1e743c187ff0776))) (q (q (w 0x14033880d06da 0xfd41f9822a8123 0x4441f480cd0196 0xac02386810706) (w 0x1ffc1dd80670f3a 0x255a023c019101a 0x1b7c00b8ce901ee 0x1b405f867b0bce)) (q (w 0xaac0838d3b02aa 0x8540ab893f037e 0xe143da80910baa 0x13fc6a28041070e) (w 0x19c3ff83bb008e 0x20341b6879d0f06 0x16200bc019000a 0xaac69d812d00d2))))) (q (q (q (q (w 0x17543ff893f037e 0x1ed427f879d0f06 0x19d466c84290082 0x20341b68d451092) (w 0x5f43e54041800a 0x13543da804f1a76 0x1d3c1a284cd004a 0xeec0e28a31134a)) (q (w 0x20b440684290ffe 0x1a043ce836d0cea 0x1952015c0190056 0x645f64047800a) (w 0x19e10187ce809f 0x88a034c0190b95 0x67422c406d834a 0x246424800b1516))) (q (q (w 0x644018d3101e1 0x25600c82d28127 0xb8a04bc01904a1 0x641dc40998032) (w 0x2ce00c89a4815b 0x195a05ec0191339 0x641e340c18032 0x32e00c83ca818b)) (q (w 0xffa066c01907f5 0x6452840cf8032 0x3ae00c840481bb 0x105a07ac0190829) (w 0x6420c40f78032 0x40e00c89a281f3 0x1872086c0050875 0x143294111800a)))) (q (q (q (w 0x45e00288d28227 0x174208dc0050cb9 0x1400a4121800a 0x48e00c844c802b) (w 0x2c82092c01914e9 0x6422b41278032 0x4c600284128257 0x320a099c01908c9)) (q (w 0x64073413b8032 0x50600c853281cf 0x141a0a4c0190731 0x1409c414d8032) (w 0x53e00c83728273 0x23a20aac01910bd 0x642a3415b8032 0x59600c861e82bf))) (q (q (w 0x15da0b8c0190ac9 0x642c041738032 0x5e600c858482ef 0x16220bdc0191315) (w 0x6443a417d8032 0x61600c859c8303 0x167a0c4c0191361 0x640ee418b8032)) (q (w 0x1400c80a48327 0x65600c8aa0814b 0x16da003c005000d 0x6406c41978032) (w 0x16002804481b3 0x16ea022c01903e9 0x6419341998032 0x67e00c86648337))))))) (q (q (q (q (q (q (w 0x2ea074c01901d1 0x6406840bb8032 0x68600c863281a3 0x18820a3c019028d) (w 0x6403541a38032 0x6a600c85e080d7 0xe20d5c0190611 0x641d140398032)) (q (w 0x6d600c84368367 0x462085c0190215 0x6402f41198032 0x38e00c80e280bf) (w 0x22a0dbc01918f5 0x6404e408b8032 0x36e00c80da813b 0x1ba078c01901e1))) (q (q (w 0x84404b40198032 0x33c14080c480df 0x21240bf8a8a8373 0x6a627e81a8837b) (w 0x35120e1c01d0019 0x74019407f80fe 0xcd435980f68067 0x716154817c81ef)) (q (w 0x1efc234812f08cd 0x2c744a483c2825f 0x9f43df8221025e 0xfaa097c28902b2) (w 0x614062805b0a62 0x2bb20acc26d0192 0x59c3a74185869e 0x9b43a341c98e5e)))) (q (q (q (w 0x37441c41cb8fee 0x12dc445877314e2 0x98c0ae816704da 0x1d4c10582f6839f) (w 0x1d2c3ac842901ba 0x98c32f81cb039e 0x1d3a0e5c05d02ae 0x14040968751016a)) (q (w 0x1c6c1ce816509fe 0x156408841cf8852 0x33c3038393072e 0x4a4125816d032a) (w 0x1ec008874d02ae 0x1ec33c8cac80f7 0x55c5a281bb035a 0x10a406e8753041e))) (q (q (w 0x71c3ab87590e96 0x1d4c01e81cb039e 0x1d643a5842901ba 0x6ec295407b8eae) (w 0x722088c20505ee 0x3843948501033a 0x17246c1412982ce 0x29c4413416d82d2)) (q (w 0x4a40b681ad033a 0x19a0b6c4fb0a02 0xcc17b4067840e 0x5b43b0876b0eda) (w 0x13fc28084fb00ce 0x4a40b4815d02ae 0x1f0c10181e88067 0x5a40ab81290066))))) (q (q (q (q (w 0x80c46a80668067 0x1ca2033c07503de 0x5a4019806702ce 0x81401481108253) (w 0x140427d81c90e66 0xcc0338d550252 0x5a40b380e102ae 0x2edc04d8ade8053)) (q (w 0x1d443a7820505ee 0x1d1c3a984ff0a02 0xa40ab8b2f18ea 0x1ccc27d87288067) (w 0x19e01988d702d6 0x1404398814b0e5d 0x19c0198d7309fe 0x360c0a58d7e8137))) (q (q (w 0xcc033809b02d6 0x19e214812c8067 0x7bc48181cd0485 0x204204dc20112d2) (w 0x350a088c7eb09f6 0x4a64da8cd90a02 0x432096c423029d 0x274c05e83950726)) (q (w 0x30b413981b70276 0x1bcc34c80e1102a 0x26205ec80b019a 0x3862b1826f047a) (w 0x1ce2086c0311621 0x1cba09dc7d502d6 0xcc20a7c7cb02d6 0x1724412416b8382)))) (q (q (q (w 0x2fc06b801b02e6 0x2de05b87f1015e 0x48c25480ff0791 0x203c0d38467104a) (w 0x1fc460c801b129e 0x2c06a8071006e 0x1db458f80b70012 0x1f346bc8d7702c6)) (q (w 0x2b9c005c27702ae 0x20bc43680dc806f 0x1fc461b869514e2 0x20ca038c0370016) (w 0x209401381b90506 0x1c413a879f04c6 0x32461b87f102e6 0x16c3408a31075e))) (q (q (w 0x9d43cf82770052 0x9e01b87510016 0x59c3a886430015 0x1d42013c0270e62) (w 0x5840ae873115ce 0x9e00580270eda 0xde1c888ab00c9 0x19609589c10281)) (q (w 0x1534318806f04cd 0x1be16d89150d4a 0x64416d86290215 0x4d40588b270c9a) (w 0x11f40024071840a 0xc4c174832f0026 0x1a6437980ef0216 0x1a0c46185fd0c62)))))) (q (q (q (q (q (w 0x9b406480e50752 0x4e3188096800b 0x6a058c113031d 0x212205bcd33026a) (w 0x6400e801b0b2e 0x1d243a580b7042a 0xfc4616810d0e7e 0x3434616854d05ba)) (q (w 0x2de1f88c2d130e 0x743a3850100b1 0xe4429f884a81ab 0xfc413a81c700d6) (w 0x1ae05b874b185a 0x1d1c02c82c90d99 0xfcc39e874d003a 0x1ac39f874907ea))) (q (q (w 0x2dc059805b0d02 0x3543a587490776 0x7a02ccc2d001a 0xfc41fc803d0062) (w 0x3ea018c059185a 0x53404a809903b2 0xc446a9882b04e6 0x2f202ccafb0246)) (q (w 0x1ec43e38273010a 0x16c3408059102a 0xd406686f30c8e 0x7c0758981003a) (w 0x9d44d689e680d7 0x7469c80c900d6 0x7c02d86810062 0xe601c818880d7)))) (q (q (q (w 0x7c01882750f86 0x5643ca408580d6 0xc403580850fee 0x5a46a9406b803e) (w 0xc4177801d15f6 0x56457c8814810b 0x21413a805d0192 0x1a04018801f00d6)) (q (w 0x4b4404406b80b6 0x1f1406080ad04e6 0x1faa04ac8070ff6 0xc457c80999a72) (w 0x1a0401a80588167 0x334379864700b6 0x354c01c80eb1302 0x7402d868115f6))) (q (q (w 0xe60188275012a 0x153c07180d9102d 0xe451c88150f8e 0x1bcc0188275012a) (w 0x48c3ce4039819a 0x2ca02cc7950f32 0xf400e80590192 0x16c34080310072)) (q (w 0x4d40da805c8073 0xe413b808504ea 0xc402d868100d6 0x1ae09680ac8073) (w 0x25601c801d1389 0x3364059c2b10249 0x360c33a80b78252 0xdb46a288491a9a))))) (q (q (q (q (w 0x25413a8039003a 0xdb44ac8d44817b 0x2f601c80bd003a 0x66a06ac27503b5) (w 0x230c0cd40d78722 0x106280804081b3 0x16433a826d049a 0x741b68d451092)) (q (w 0xf401c8031012a 0xdc3274095817a 0xde274805f0206 0xc3c19b80d91109) (w 0xe40148094817b 0x26004851c8073 0x1a5a04ac8790959 0xe4439b820d0b4e))) (q (q (w 0x30409581971082 0x36640a817b0fee 0x52462a88f90f9d 0x98c139842d0f86) (w 0x192071c0d904ea 0x18fc0a481971b7e 0x38c03580a30f86 0xc401c80d904ea)) (q (w 0xe5c032878681c7 0x76411e835f07a6 0x2b409580cf03e6 0x9cc0b8817d029a) (w 0x36407181550312 0x2b2032c2750062 0x4bc2f287730856 0x88401888150182)))) (q (q (q (w 0x9cc051813c81b3 0x1ac05140e384c6 0x29c01885a308ce 0x7142bc40a381b2) (w 0x3040738769023a 0x38c0518155025e 0xe4018806501b2 0x2d40bd406584ea)) (q (w 0x19d2051c9c51b36 0x2b3400740d987a2 0x24442480010012 0x2ca004c04b01b2) (w 0x2463d687f9136a 0x3672059c0b71a99 0x2cc19d8d8100a6 0x14c6c040b78012))) (q (q (w 0x2409785a31a8a 0x19405180d5016e 0x35a004c0390062 0x5f2029c199019a) (w 0x9cc05680cf0b36 0x9d42ae8d5480cb 0x53441d40098012 0x14e032806b00a6)) (q (w 0x35243b98a0d1449 0x304056812b1082 0x19601888150fa6 0x10ac3d386951475) (w 0x9b432f87990182 0x2c0c0d940a384c6 0x2de11980cb0f22 0x5542938a65154d))))))))) (q (q (q (q (q (q (q (w 0x2dc2b085990182 0xcb41e981130dda 0x28c0a080cf0936 0xe4445586f309c2) (w 0x4ac02d80cd06be 0xf401c8031015a 0x1a0a032c0650012 0xa8c09940138026)) (q (w 0x114c19280b08147 0x1e943de8425110a 0x76440a88210f16 0x8dc0b8817d00a6) (w 0x1941af86810c8e 0x2b4095805b019a 0x2c6004803d0062 0x5ec4e282a30ce9))) (q (q (w 0x1ef404a88411b36 0x2c401c8031102a 0x1205bc009046e 0xa8c002c15f061e) (w 0x1e3c3d98d4d0192 0x5cc2a840cb807a 0xf40d987950cea 0x440e8004819f)) (q (w 0xf406780371092 0x14042a84037829a 0x32414287950cea 0xc40a6803d006e) (w 0x208c0648004806f 0x1e9c04880b309be 0xc40658095006e 0x2f41904005807a)))) (q (q (q (w 0x20340c382a302be 0x1e6408885010192 0xe401880050fd6 0x2411b80b1007a) (w 0xebc3244005816e 0x1be16d806f0d32 0x1605880050095 0x2460bd80b51389)) (q (w 0x1e54280814b0f39 0xc413680b38366 0xcbc01740b58012 0x12b42708487047e) (w 0x1bcc07680ef05b6 0x1a0c46185fd0d32 0xbe06488850752 0x15e102805717c1))) (q (q (w 0x25c194828b138d 0x1a2446784d50702 0x1a6c29287ef0c62 0x126c23d86a50d32) (w 0x3364094803f095a 0x21246c1820500ae 0x32c017830f0146 0x203201fc03d0192)) (q (w 0xfc3f58501060e 0xc404880b50166 0x1405880090072 0x1c42148d9c807f) (w 0x35fc064826d00de 0x36046cd8a8b162e 0xc40588005007e 0x16004803d0072))))) (q (q (q (q (w 0x5241c885a71071 0xa8c415831713d2 0x1fdc060884112b2 0x14c01e88150f4a) (w 0x1401e80390062 0x15201fc009046e 0x21442fd88ab095a 0x271202ac64b0c9e)) (q (w 0x5fc3ce407182fe 0x13a048c7950a02 0x8dc018803700aa 0xfc04880c900e2) (w 0x2401e8039000a 0x14040bf880c806f 0xe401f80370fd6 0x19041604037800a))) (q (q (w 0x2940ec82311a92 0x1a461380c5015a 0x1e943fb80c10192 0xc402988151042) (w 0x8dc0028289007a 0xde01b804b0012 0x221201fc6390f21 0x11ac18782110026)) (q (w 0x9b406482a30146 0x12e01b80648027 0x12c00480310165 0x360c102808e80a7) (w 0xbc18780a31092 0x1c402980c904da 0x2401e80390062 0xbe0258037000a)))) (q (q (q (w 0x1e442ff8043007d 0x21040218838807f 0x1f4c419813509ee 0x35fc09a8d9c8087) (w 0x10c136806f0852 0xc4017803f0192 0x14004803d0072 0x3612017c04b006e)) (q (w 0xf401c80310026 0x4d40048799102a 0x12c01787c71b02 0x6e2002c005006e) (w 0x4e136805b0666 0xc3c24c81b107ad 0x1a0441588850546 0xc43fb805b02e6))) (q (q (w 0xf402e80c90072 0x4c00280290012 0x17406480390062 0x140148009007a) (w 0x45c5428184805f 0x299c18883b1137e 0x5cc4428a3101be 0x22ac35f87bd0696)) (q (w 0x3cc3fb86710d02 0x1dcc3e9805b01ea 0xc440a88210f16 0x17406481570072) (w 0x5740148009007a 0x14017802702d2 0xe401880290026 0xf4002805d0192)))))) (q (q (q (q (q (w 0x194402740058012 0x743a740098e82 0x1d1c3a480310246 0x26044ba40138e96) (w 0xc5c1d280eb0722 0x116c151874f0a02 0x1d040a487530cea 0x443a480310b46)) (q (w 0x1400987470e86 0x140419d874e804f 0xc401387590182 0x1d2c3a387430022) (w 0xa6a013c0050026 0x40c32783911156 0x5243a984e900be 0x1d0c00887570062))) (q (q (w 0x197c002873f0e8e 0x24352402f804e 0xbc3ac84ad012a 0x443a580270cbe) (w 0x2600280310e86 0x524013c0570ea5 0x1d1c00280090062 0x289439d402f800a)) (q (w 0x37401340378856 0x24018874b006e 0x1d1c0178157000a 0x52c3a74027800a) (w 0x3040a485010ea6 0x9d4018874b00f6 0x1401387590012 0x4a004c0050e8e)))) (q (q (q (w 0x126c5dd4027800a 0x1bcc212871b0262 0xe441c9839d072e 0x4ac06680ad0ea6) (w 0xc427f874b0292 0x9c00487510eae 0x143a180110b32 0x1d2a008c0050e8e)) (q (w 0x1d4401884ff0182 0x2400280110eb2 0x140e380050e8e 0x10ac50680368023) (w 0x30409580ad0eb2 0x1400880310e96 0x9c27f8746804f 0x9e00280090ea2))) (q (q (w 0x45453380470769 0xef408c8393072e 0x1d0433886810762 0x4d402d80f902ca) (w 0x1ec27f834b006e 0x9c0ab87470e96 0x1d4400882750e7e 0x1cf43a487570012)) (q (w 0x1601880050e9a 0x24a004c1a10131 0x52439583911792 0xc43f481970256) (w 0x169c6184011800a 0x524074839101e2 0x2bec09180230256 0x2a9a013c05b0d02))))) (q (q (q (q (w 0x4ac39683911792 0x140188027032e 0x370402c40278022 0x38400c82111462) (w 0x109421381130dda 0x2b406080bf062a 0x1fbc1dd81a115f6 0x4401387c30fd6)) (q (w 0x1a0432386df07aa 0xc402d80cd01ea 0x4600e80050aea 0x6628080671019) (w 0x484003828b0325 0x31c23f80490a76 0x12344388a310186 0x1fbc1dd8af915f6))) (q (q (w 0xf5400c877d0fd6 0x1a2449788cf024e 0x1a6434d86511186 0x4a466c82db0d4a) (w 0x35146c188490cea 0xdb401880111232 0x340024007803a 0x12003c0070023)) (q (w 0x230407540198386 0x340038277010a 0x1e0038029000a 0x3ac06488c10011) (w 0xf400c800d00b2 0x14018800704ea 0x1445188488013 0x4c00c8009000e)))) (q (q (q (w 0x34c63b40058022 0x12003c03d000a 0x3a43df40098a72 0x7c3d887ad0f5e) (w 0x4e1bb80048023 0xac4b88123102d 0x93200cc04102aa 0x85400c87f7132a)) (q (w 0x6c02c86750022 0x175449f81bf003e 0x4600e836d0026 0x48c3d882150031) (w 0x6600f80410056 0xeec275890b0919 0x643f58009136a 0x7c02c836d0cea))) (q (q (w 0x6c2ea893f037e 0x4400e836d0c32 0x141bb80248023 0x741b680110033) (w 0x108c4b289b48023 0x1a6424180ad0316 0x6fc14882a9019a 0x164078893f042a)) (q (w 0x4c00d85d50346 0x21241b680f50c6a 0x6400f801d0022 0x25f2008c01d06da) (w 0x43c4da40198246 0x5e400c80278afe 0x4ac05680f50dbe 0x21c02681d08033))))))) (q (q (q (q (q (q (w 0x5d403a8a77040e 0x16409583910032 0x7400280230036 0xa6009803d0022) (w 0xa2017c2010305 0xa6008801d1a8a 0x81c0398b9b001d 0x641c8817500ea)) (q (w 0xa9401180590256 0x1401e80110036 0x351400e80290026 0x1d9200cc011003a) (w 0x22c0568149004e 0x1b7c00d805901e2 0x7400c851301ea 0x46009803d0022))) (q (q (w 0x666b981231ae9 0x6ac3d681230f61 0x9dc0ab802b0032 0x9400d801100ba) (w 0x9e009801d06da 0x5c06e80030881 0x19c43f787b5101a 0x41c057400380b6)) (q (w 0x1eb405f8017828e 0x9dc09184a10f86 0x16c340801100ba 0x1d4009801b003a) (w 0x5c3d84029800a 0x1d401487c716de 0x9c07880030032 0x1754012893f037e)))) (q (q (q (w 0x741b680050036 0x44009805d04ee 0x152c4eb80088007 0x1fac33a820700a2) (w 0xcc6c188490082 0x4400e836d0006 0x23d407b40038026 0x2cec0df81910352)) (q (w 0x2603a8a77040e 0xd2400a849f0235 0xe6c24083bf0766 0xc5c5418d39143a) (w 0x16c3408671006a 0x5622e80eb1302 0x68408e80bf015d 0x5467387eb0052))) (q (q (w 0xf5400c800901e2 0x3d436f801b0046 0x4c13b801d000a 0x351400880030016) (w 0x12001c01d0006 0x12001c00303aa 0x4543914009848a 0x424533839d137e)) (q (w 0x305c06f819509c2 0x704010834b01f2 0x35cc6ba813b0cb2 0x26ec0fb40118016) (w 0x27200ac14b0402 0x6cc0aa817b01a2 0x4400bc0610ca2 0x19c406686f30d32))))) (q (q (q (q (w 0x1afc02d86910d02 0x1982008ca8b01ea 0x140d2818d00da 0xc01640198006) (w 0x27dc135806a803b 0x2a2c0bd812b002e 0x6c00f801d0366 0x125a00bc0150032)) (q (w 0x1094098849b033a 0x166406f830f0622 0x35cc32c80450662 0x5c00580111aea) (w 0x33437986990036 0x172443e801f1516 0x540018019003a 0x271405d8a488017))) (q (q (w 0x27c66d81771b06 0x1754046803b17f6 0xb2c00482010036 0x2c00f80050006) (w 0xe9c66d819e8023 0x7c172802f0722 0x119c00480811a8a 0x56001800b0022)) (q (w 0xd8c33187751add 0x545fd809f015a 0x2400d80810a9a 0x33402d86ff0d22) (w 0xc00884671a8a 0x296c59340118016 0x2e407e8101035e 0x1e403b8153001e)))) (q (q (q (w 0x2410080ab020a 0x56002816f0006 0x2e409f813700c5 0x1dc0a88075001e) (w 0x5bc04d82cd00f2 0xf840a14017800a 0x15cc11380a90142 0x119c004808108d6)) (q (w 0x440b78015002e 0x2600580050006 0x20843c581390ee5 0x17bc1fb8d470fa6) (w 0x36a008c01f0f5e 0xf642a6818102c6 0x440ad84230a12 0x5600580091092))) (q (q (w 0x56a00bc1ff0075 0x212400a8bfb0022 0x20a008c00b0012 0x1200aca83062e) (w 0x35d200bc003002e 0x4ac0a78d73002a 0x19c4066869910fa 0x56424805b0d02)) (q (w 0x5403a81ff0209 0x7c00180130036 0x1400880090016 0xc006800503aa) (w 0x241c11689e08013 0x67a005c07d0402 0x336c43e8a170002 0x5142e4819d000e)))))) (q (q (q (w 0x600480030016 0x179416382bf0539 0x1a640b540078006 0x5fc00380cd0256) (w 0x21f450b801b037a 0x2c2e4819d0032 0x3400480030002 0x168c23340018006)) (q (w 0x3162003c003014e 0x2e00184670112 0x6c00b8cdb02f1 0x2c4ac807f000e) (w 0x1e0048001028a 0x46112811f08d5 0x3a009cca10009 0x3400580130022))) (q (w 0x1c0b7811d028a 0x2400280030002 0x503aa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h48 h59 h61 h79 h84 h87 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4119 u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 (R u84 Z1215 84) 87),(R u48 Z2240 48),Z3449⟩,⟨Z378,(R u84 Z1437 84),(R Z2615 u59 59),Z3722⟩,⟨Z614,(R u34 Z1716 34),(R u63 Z2823 63),Z3874⟩,⟨Z820,Z1970,(R Z3092 u59 59),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z113,Z4149,Z113,Z113⟩,Z1274,(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),Z2655,Z3762⟩,⟨Z652,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2904,Z3901⟩,⟨(R u84 Z952 84),(R u48 Z2025 48),(R Z3199 u61 61),Z4046⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4167,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1341,(R (R Z2377 u109 109) u112 112),Z3604⟩,⟨Z515,Z1525,Z2706,Z3805⟩,⟨Z719,(R u98 Z1839 98),Z2958,Z3924⟩,⟨Z1032,Z2083,(R u63 (R u48 Z3267 48) 63),Z4065⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z1393 u95 95) u123 123),Z2512,Z3661⟩,⟨Z565,Z1628,Z2768,Z3837⟩,⟨(R u48 Z792 48),(R u34 Z1918 34),Z2990,Z3946⟩,⟨(R u87 Z1156 87),(R u98 Z2160 98),Z3328,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4123 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u84 Z1225 84),Z2265,Z3488⟩,⟨Z404,Z1447,(R Z2620 u59 59),Z3733⟩,⟨Z624,(R u98 Z1736 98),Z2866,Z3878⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u47 47),Z3111,Z4011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1283 u81 81) u90 90),(R u48 Z2332 48),Z3572⟩,⟨(R u65 Z449 65),Z1500,(R Z2673 u20 20),Z3773⟩,⟨Z671,(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),(R Z3906 u103 103)⟩,⟨Z963,Z2056,Z3221,Z4050⟩⟩,⟨⟨(R u1 Z212 1),Z1346,(R u48 Z2448 48),Z3615⟩,⟨Z522,Z1542,(R Z2726 u61 61),Z3813⟩,⟨(R u79 Z752 79),Z1855,(R Z2963 u125 125),(R Z3929 u107 107)⟩,⟨(R u87 Z1063 87),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u63 Z3271 63),Z4071⟩⟩,⟨⟨Z304,Z1400,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3680⟩,⟨Z584,Z1632,Z2781,Z3842⟩,⟨(R u48 Z796 48),(R u98 Z1936 98),Z2997,(R Z3951 u109 109)⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z2191 u47 47) u59 59),Z3339,(R (R Z4103 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4129 u109 109),Z88,Z88⟩,Z1235,(R (R Z2272 u107 107) u112 112),Z3495⟩,⟨(R u1 Z415 1),(R Z1469 u61 61),(R (R Z2641 u119 119) u123 123),Z3739⟩,⟨Z628,Z1751,Z2878,Z3882⟩,⟨Z917,Z2011,(R (R Z3120 u123 123) u128 128),Z4035⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,(R u18 Z1293 18),(R u48 Z2341 48),Z3579⟩,⟨Z460,Z1504,(R u84 Z2682 84),Z3787⟩,⟨Z694,(R u34 Z1813 34),Z2922,Z3913⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2065,(R (R Z3226 u125 125) u128 128),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1364 u59 59),(R u48 (R Z2457 u47 47) 48),Z3619⟩,⟨(R u79 Z539 79),(R (R Z1552 u86 86) u90 90),(R (R Z2750 u119 119) u125 125),Z3826⟩,⟨(R u111 (R u79 Z765 79) 111),Z1875,Z2968,Z3935⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2132 34),Z3317,Z4076⟩⟩,⟨⟨(R u79 Z331 79),Z1407,(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨Z591,(R (R Z1654 u95 95) u128 128),(R (R Z2802 u86 86) u114 114),Z3854⟩,⟨(R u79 Z805 79),(R u98 Z1944 98),(R (R Z3016 u90 90) u114 114),Z3958⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2223,Z3399,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4141,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1256,Z2294,Z3505⟩,⟨(R u1 Z423 1),Z1478,(R (R Z2646 u119 119) u123 123),Z3758⟩,⟨(R u79 Z645 79),Z1764,Z2884,Z3886⟩,⟨(R u87 (R u84 Z948 84) 87),Z2017,Z3177,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4163,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u18 Z1303 18),(R u48 Z2345 48),Z3594⟩,⟨Z486,Z1515,(R u84 Z2693 84),Z3799⟩,⟨Z706,(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z3917⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2074,(R u63 Z3245 63),Z4061⟩⟩,⟨⟨(R u65 Z239 65),(R Z1388 u95 95),(R u48 Z2461 48),Z3635⟩,⟨Z546,(R (R Z1574 u15 15) u23 23),Z2756,Z3830⟩,⟨Z788,(R u34 Z1906 34),Z2977,Z3939⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3323,(R Z4081 u107 107)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1427,Z2598,Z3716⟩,⟨Z608,(R u34 (R u1 Z1663 1) 34),(R u63 Z2811 63),Z3863⟩,⟨(R u79 Z811 79),Z1959,Z3086,Z3985⟩,⟨Z1198,(R u48 Z2230 48),Z3432,(R Z4113 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4120 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u87 Z1216 87),(R u48 Z2241 48),Z3451⟩,⟨Z398,(R u84 Z1438 84),(R Z2616 u59 59),Z3724⟩,⟨Z616,(R u34 Z1724 34),Z2859,Z3875⟩,⟨(R Z829 u112 112),Z1971,(R Z3093 u59 59),Z4005⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1277,Z2329,Z3553⟩,⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),Z2664,Z3763⟩,⟨(R u79 Z656 79),Z1799,(R (R Z2906 u119 119) u128 128),Z3902⟩,⟨(R u87 Z960 87),(R u48 Z2028 48),(R Z3200 u61 61),Z4047⟩⟩,⟨⟨(R u1 Z206 1),Z1342,(R (R Z2378 u109 109) u112 112),Z3611⟩,⟨Z516,Z1529,(R Z2721 u61 61),Z3806⟩,⟨Z720,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z3925⟩,⟨Z1043,Z2088,(R u63 Z3268 63),(R Z4067 u103 103)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1394,Z2513,Z3670⟩,⟨Z571,Z1629,Z2773,Z3839⟩,⟨(R u48 Z793 48),(R u34 Z1922 34),Z2991,Z3947⟩,⟨(R u87 Z1158 87),Z2172,Z3333,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4125 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1226 84),Z2269,Z3489⟩,⟨Z405,Z1453,Z2624,Z3735⟩,⟨Z625,(R u98 Z1739 98),Z2869,Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u47 47),Z3113,Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1285 u81 81) u90 90),(R u48 Z2333 48),Z3574⟩,⟨(R u65 Z450 65),Z1501,Z2678,Z3774⟩,⟨Z674,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),(R Z3907 u107 107)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2058 u103 103) u112 112),Z3223,Z4051⟩⟩,⟨⟨(R u1 Z213 1),Z1347,(R u48 Z2450 48),Z3616⟩,⟨Z528,(R (R Z1547 u86 86) u90 90),Z2733,Z3816⟩,⟨(R u111 (R u79 Z754 79) 111),Z1866,(R (R Z2964 u123 123) u125 125),(R Z3930 u109 109)⟩,⟨(R u87 Z1064 87),(R u34 Z2119 34),(R u63 (R u48 Z3272 48) 63),Z4073⟩⟩,⟨⟨Z307,Z1401,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3682⟩,⟨Z587,Z1644,Z2782,Z3847⟩,⟨(R u48 Z797 48),(R u98 Z1937 98),Z3003,Z3955⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3341,(R (R Z4104 u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4130 u109 109),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1247,(R (R Z2274 u107 107) u112 112),Z3496⟩,⟨(R u1 Z417 1),(R Z1470 u61 61),(R (R Z2642 u119 119) u123 123),Z3741⟩,⟨Z637,Z1752,Z2880,Z3883⟩,⟨Z937,(R u48 Z2013 48),(R Z3121 u123 123),Z4036⟩⟩,⟨⟨⟨Z146,Z4160,Z146,Z146⟩,(R u18 Z1297 18),(R u48 Z2342 48),Z3589⟩,⟨Z471,Z1510,Z2690,Z3789⟩,⟨Z695,(R u34 Z1815 34),Z2932,Z3914⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2067,(R (R Z3227 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z233 65),(R Z1366 u59 59),(R u48 (R Z2458 u47 47) 48),Z3620⟩,⟨Z541,(R u63 Z1557 63),(R (R Z2752 u119 119) u125 125),Z3827⟩,⟨(R u111 (R u79 Z768 79) 111),Z1877,Z2969,Z3936⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),Z3318,Z4077⟩⟩,⟨⟨(R u87 Z332 87),Z1413,(R u34 (R u18 Z2561 18) 34),Z3688⟩,⟨Z597,(R (R Z1655 u95 95) u128 128),(R (R Z2804 u86 86) u114 114),Z3858⟩,⟨(R u79 Z806 79),(R u98 Z1948 98),(R (R Z3017 u90 90) u114 114),Z3959⟩,⟨Z1182,(R u48 Z2224 48),Z3417,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1259,(R (R Z2297 u47 47) u61 61),Z3506⟩,⟨(R u1 Z424 1),Z1479,Z2647,Z3759⟩,⟨(R u79 Z646 79),Z1765,Z2885,Z3895⟩,⟨(R u87 (R u84 Z949 84) 87),(R u48 Z2019 48),Z3196,Z4042⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4164,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u18 Z1305 18),Z2354,Z3595⟩,⟨Z498,Z1516,Z2700,Z3800⟩,⟨Z713,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z3918⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2076,(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),Z4062⟩⟩,⟨⟨Z262,(R (R Z1389 u95 95) u123 123),Z2488,Z3639⟩,⟨(R u79 Z550 79),Z1606,Z2761,Z3831⟩,⟨Z789,(R u34 Z1910 34),Z2978,Z3941⟩,⟨(R u18 Z1088 18),(R u98 Z2154 98),Z3324,(R Z4083 u109 109)⟩⟩,⟨⟨Z353,(R u84 Z1428 84),Z2600,Z3718⟩,⟨Z610,(R u34 (R u1 Z1666 1) 34),(R u63 Z2814 63),Z3866⟩,⟨Z814,Z1961,Z3087,Z3987⟩,⟨Z1202,Z2233,Z3434,(R (R Z4114 u107 107) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4121 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u87 Z1217 87),(R u48 Z2242 48),Z3458⟩,⟨Z400,Z1439,(R Z2618 u59 59),Z3726⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),Z2863,Z3876⟩,⟨(R u18 (R u1 Z833 1) 18),Z1974,(R Z3094 u59 59),Z4007⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1280,(R u48 Z2330 48),Z3559⟩,⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),(R Z2670 u20 20),Z3764⟩,⟨(R u79 Z658 79),(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),Z3903⟩,⟨(R u87 Z961 87),(R u48 Z2031 48),(R Z3201 u61 61),Z4048⟩⟩,⟨⟨(R u1 Z207 1),Z1343,(R (R Z2379 u109 109) u112 112),Z3613⟩,⟨Z520,Z1530,(R Z2722 u61 61),Z3808⟩,⟨Z721,Z1852,(R (R Z2960 u123 123) u125 125),Z3926⟩,⟨(R Z1044 u23 23),Z2089,(R u63 Z3269 63),(R Z4068 u107 107)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1395,Z2525,Z3672⟩,⟨Z575,Z1630,Z2776,Z3840⟩,⟨Z794,Z1929,Z2992,(R Z3949 u103 103)⟩,⟨(R u87 Z1161 87),Z2174,Z3335,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4127 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1227 84),(R (R Z2270 u107 107) u112 112),Z3491⟩,⟨Z406,Z1455,Z2630,Z3737⟩,⟨Z626,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,Z3880⟩,⟨(R u18 Z894 18),(R Z1983 u47 47),(R (R Z3118 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1286 u81 81) u90 90),Z2337,Z3575⟩,⟨(R u65 Z452 65),Z1502,Z2679,Z3784⟩,⟨Z675,(R u34 Z1811 34),Z2912,(R Z3908 u109 109)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2059 u103 103) u112 112),(R (R Z3224 u125 125) u128 128),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1358,(R u48 Z2453 48),Z3617⟩,⟨Z532,(R (R Z1548 u86 86) u90 90),(R (R Z2747 u119 119) u125 125),Z3817⟩,⟨(R u111 (R u79 Z757 79) 111),Z1867,Z2965,Z3932⟩,⟨(R u87 Z1065 87),(R u34 Z2125 34),(R u63 Z3273 63),Z4074⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1404,(R u34 (R u18 Z2551 18) 34),Z3683⟩,⟨Z588,Z1646,Z2787,Z3848⟩,⟨(R Z798 u15 15),(R u98 Z1942 98),(R (R Z3013 u90 90) u114 114),Z3956⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3343,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4131 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1248,Z2281,Z3498⟩,⟨(R u1 Z420 1),(R Z1471 u61 61),(R Z2643 u119 119),Z3745⟩,⟨Z638,Z1754,Z2881,Z3884⟩,⟨(R (R Z938 u20 20) u23 23),Z2014,(R (R Z3122 u123 123) u128 128),(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,(R u18 Z1299 18),(R u48 Z2343 48),Z3591⟩,⟨Z472,Z1512,(R u84 Z2691 84),Z3791⟩,⟨Z697,Z1824,(R (R Z2933 u59 59) u61 61),Z3915⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2070,(R u63 Z3234 63),Z4059⟩⟩,⟨⟨(R u65 Z237 65),(R Z1367 u59 59),(R u48 (R Z2459 u47 47) 48),Z3632⟩,⟨(R u79 Z543 79),(R u63 Z1560 63),Z2753,Z3828⟩,⟨(R (R u79 Z771 79) u95 95),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2971,Z3937⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),Z3319,Z4078⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u84 Z1425 84),Z2594,Z3697⟩,⟨Z598,(R (R Z1656 u95 95) u128 128),(R (R Z2805 u86 86) u114 114),Z3860⟩,⟨(R u79 Z808 79),(R u98 Z1949 98),Z3071,Z3960⟩,⟨Z1196,(R u48 Z2228 48),Z3422,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1260,(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨(R u65 Z434 65),Z1481,Z2652,Z3760⟩,⟨(R u79 Z647 79),Z1766,Z2897,Z3896⟩,⟨(R u87 (R u84 Z950 84) 87),(R u48 Z2020 48),Z3197,Z4044⟩⟩,⟨⟨⟨Z185,Z4165,Z185,Z185⟩,(R u18 Z1306 18),Z2374,Z3596⟩,⟨(R (R Z510 u66 66) u90 90),Z1519,Z2703,Z3801⟩,⟨Z717,(R u98 Z1836 98),Z2947,Z3920⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2077,(R u63 Z3265 63),Z4063⟩⟩,⟨⟨Z275,(R (R Z1390 u95 95) u123 123),Z2499,Z3641⟩,⟨(R u79 Z555 79),Z1617,Z2762,Z3833⟩,⟨(R u48 Z790 48),(R u34 Z1911 34),Z2984,Z3944⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3325,Z4091⟩⟩,⟨⟨Z362,(R u84 Z1429 84),Z2601,Z3719⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R u63 Z2817 63),Z3868⟩,⟨Z815,Z1964,Z3089,(R Z3993 u103 103)⟩,⟨(R u87 (R u84 Z1213 84) 87),(R u48 Z2235 48),Z3439,(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4122 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u87 Z1218 87),Z2247,Z3471⟩,⟨Z403,(R u84 Z1440 84),(R Z2619 u59 59),Z3730⟩,⟨Z618,(R u98 Z1735 98),Z2865,Z3877⟩,⟨(R u18 (R u1 Z836 1) 18),Z1977,(R Z3096 u59 59),Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1282 u81 81) u90 90),(R u48 Z2331 48),Z3560⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),(R Z2671 u20 20),Z3765⟩,⟨(R Z669 u109 109),(R u34 Z1801 34),(R Z2908 u119 119),Z3904⟩,⟨(R u87 Z962 87),Z2053,Z3220,Z4049⟩⟩,⟨⟨(R u1 Z211 1),Z1344,(R u48 Z2446 48),Z3614⟩,⟨Z521,Z1536,(R Z2724 u61 61),Z3809⟩,⟨Z722,Z1854,(R (R Z2961 u123 123) u125 125),(R Z3928 u103 103)⟩,⟨(R Z1046 u23 23),(R (R (R Z2111 u97 97) u107 107) u109 109),(R u63 (R u48 Z3270 48) 63),(R Z4069 u109 109)⟩⟩,⟨⟨Z300,Z1397,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3675⟩,⟨Z581,Z1631,Z2778,Z3841⟩,⟨(R u48 Z795 48),(R u98 Z1932 98),Z2994,(R Z3950 u107 107)⟩,⟨(R u87 Z1167 87),Z2179,Z3337,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4128 u109 109),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1228,(R (R Z2271 u107 107) u112 112),Z3493⟩,⟨(R u1 Z414 1),Z1464,Z2636,Z3738⟩,⟨Z627,Z1746,Z2875,Z3881⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R Z1984 u47 47),(R (R Z3119 u123 123) u128 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1290 18),Z2339,Z3578⟩,⟨Z455,Z1503,(R u84 Z2680 84),Z3786⟩,⟨Z677,(R u34 Z1812 34),Z2920,Z3912⟩,⟨(R u84 (R u82 Z999 82) 84),Z2064,(R (R Z3225 u125 125) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1363 u59 59),(R u48 (R Z2456 u47 47) 48),Z3618⟩,⟨(R Z533 u15 15),(R (R Z1551 u86 86) u90 90),(R (R Z2748 u119 119) u125 125),Z3823⟩,⟨(R u111 (R u79 Z759 79) 111),Z1868,Z2966,Z3934⟩,⟨Z1069,(R u34 Z2131 34),(R u63 (R u48 Z3274 48) 63),Z4075⟩⟩,⟨⟨(R u87 Z329 87),Z1406,(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨Z590,Z1649,Z2793,Z3849⟩,⟨(R u79 Z804 79),(R u98 Z1943 98),(R (R Z3015 u90 90) u114 114),Z3957⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3384,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4132 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1254,Z2285,Z3500⟩,⟨(R u1 Z421 1),(R Z1473 u61 61),(R (R Z2645 u119 119) u123 123),Z3756⟩,⟨(R Z639 u15 15),Z1763,Z2883,Z3885⟩,⟨(R (R Z940 u20 20) u23 23),(R u48 Z2016 48),(R Z3123 u128 128),(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z172,Z4162,Z172,Z172⟩,(R u18 Z1302 18),(R u48 Z2344 48),Z3593⟩,⟨(R Z483 u2 2),Z1513,(R u84 Z2692 84),Z3794⟩,⟨Z703,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z3916⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2071,(R u63 Z3236 63),Z4060⟩⟩,⟨⟨(R u65 Z238 65),Z1381,(R u48 (R Z2460 u47 47) 48),Z3633⟩,⟨(R u79 Z544 79),(R u63 Z1566 63),Z2755,Z3829⟩,⟨Z777,Z1905,Z2972,Z3938⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3321,(R Z4079 u103 103)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1426,Z2597,Z3706⟩,⟨Z600,(R (R Z1657 u95 95) u128 128),(R u63 Z2808 63),Z3861⟩,⟨(R u79 Z809 79),(R u98 Z1950 98),Z3084,Z3983⟩,⟨Z1197,(R u48 Z2229 48),Z3430,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1273,(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨(R u65 Z437 65),Z1490,Z2653,Z3761⟩,⟨Z650,(R (R (R Z1793 u97 97) u103 103) u107 107),Z2898,Z3898⟩,⟨(R u84 Z951 84),Z2021,(R Z3198 u61 61),Z4045⟩⟩,⟨⟨⟨Z194,Z4166,Z194,Z194⟩,(R u18 Z1308 18),Z2375,Z3602⟩,⟨Z512,Z1520,Z2704,Z3803⟩,⟨Z718,(R u98 Z1837 98),Z2948,Z3923⟩,⟨Z1023,Z2080,(R u63 Z3266 63),Z4064⟩⟩,⟨⟨Z277,(R (R Z1392 u95 95) u123 123),Z2511,Z3654⟩,⟨(R Z562 u107 107),Z1618,Z2767,Z3835⟩,⟨Z791,(R u34 Z1916 34),Z2989,Z3945⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),Z3327,Z4093⟩⟩,⟨⟨Z365,Z1430,Z2606,Z3721⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R u63 Z2820 63),Z3873⟩,⟨Z817,Z1968,Z3091,(R Z3995 u107 107)⟩,⟨(R u87 (R u84 Z1214 84) 87),(R u48 Z2236 48),Z3445,(R Z4118 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
