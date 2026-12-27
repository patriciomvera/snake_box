import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351656640566) (lf 90119) (lf 90119)) (lf 58827831861259) (lf 53331750412361) (lf 3211529)) (node (node (lf 112710479093899) (lf 16107044960) (lf 112710479093899) (lf 112710479093899)) (lf 12282388627) (lf 50033349713947) (lf 3473729)) (node (lf 10256632912558071889926) (lf 103366643826842) (lf 136905372803303) (lf 3342709)) (node (lf 18144022454287) (lf 15503777927) (lf 68727597867123) (lf 128653330300956))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 63228026200147) (lf 3277079)) (node (node (lf 96216999387271) (lf 133056611369066) (lf 96216999387271) (lf 96216999387271)) (lf 2007229) (lf 105181121517887267174711324) (lf 3408207)) (node (lf 84626873552489231146975240) (lf 12685107357) (lf 129758144315562) (lf 85771570872336)) (node (lf 53330676293663) (lf 13490512009) (lf 991287) (lf 15435874334))) (node (node (node (lf 9740205152083120300038) (lf 1597536) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 96768768688270) (lf 14832836821) (lf 3195173)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 1859683) (lf 3318163)) (node (lf 32437673631771) (lf 106115557105825) (lf 131957302051020) (lf 138548129792016)) (node (lf 417827) (lf 129206375243915) (lf 136905641107641) (lf 15704342563))) (node (node (node (lf 9597722763) (lf 15704342606) (lf 9597722763) (lf 9597722763)) (lf 62126769446953) (lf 66526963769429) (lf 3162419)) (node (lf 12013723795) (lf 16711622839) (lf 128108608643271) (lf 3391851)) (node (lf 102265051635850) (lf 827465) (lf 1085497268139327664) (lf 133051108442136)) (node (lf 127005338427527) (lf 14832738507) (lf 139104597278908) (lf 131953073193006)))) (node (node (node (node (lf 9518817198302440800262) (lf 13087752250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 62128917192781) (lf 3195149)) (node (node (lf 1171471) (lf 15435874405) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 1558295504352788506) (lf 3178821)) (node (lf 10268893319) (lf 35738222026797) (lf 131957033582792) (lf 3424633)) (node (lf 1288047087694561294) (lf 5973286983) (lf 139104933028083) (lf 138548935098396))) (node (node (node (lf 79187223900077411688054791) (lf 12885729344) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315365933) (lf 16309182611) (lf 3277083)) (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 3825655859) (lf 121510263619740) (lf 3211601)) (node (lf 88520954929301) (lf 16980123837) (lf 62129722712141) (lf 102264245534736)) (node (lf 53328528744465) (lf 15638143177) (lf 1684412238985478198) (lf 16643981342))) (node (node (node (lf 109960827576454) (lf 15704342595) (lf 109960827576454) (lf 109960827576454)) (lf 35737416622125) (lf 9003002018649834406036) (lf 3326245)) (node (lf 1543675923) (lf 100617260679318) (lf 128658297348290) (lf 3473761)) (node (lf 50029859659795) (lf 106115489988768) (lf 1657386792527921232) (lf 95667712540696)) (node (lf 827433) (lf 1679437) (lf 136905573990584) (lf 16912449571))) (node (node (node (lf 10403045515) (lf 16912449614) (lf 10403045515) (lf 10403045515)) (lf 132503030849681) (lf 66526963769369) (lf 3522871)) (node (lf 14161436819) (lf 12953526425) (lf 127558852821190) (lf 3244397)) (node (lf 33537051025421) (lf 1646787) (lf 64329148424243) (lf 10469269532)) (node (lf 126456052375686) (lf 15906513101) (lf 3187075) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 102266259726474) (lf 62128917192721) (lf 3457297)) (node (node (lf 43432789811215) (lf 16643981413) (lf 43432789811215) (lf 43432789811215)) (lf 1515699) (lf 68725987057755) (lf 3293509)) (node (lf 1253401) (lf 68723570860061) (lf 59930564976683) (lf 3375485)) (node (lf 18144022470673) (lf 7047094345) (lf 16980549875) (lf 12482723870))) (node (node (node (lf 10134610055) (lf 133053792796736) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 7852433491) (lf 3522845)) (node (node (lf 82209907429036952849072136) (lf 138555109113976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3691405351) (lf 53332555800609) (lf 3342675)) (node (lf 7969714099905612644488) (lf 1581121) (lf 110016382146554406048989228) (lf 9664413712)) (node (lf 106113677893785) (lf 50033081294923) (lf 8121131065) (lf 12482723875))) (node (node (node (lf 2885787659) (lf 16241942642) (lf 2885787659) (lf 2885787659)) (lf 62125695688745) (lf 1777815) (lf 3244331)) (node (lf 3422740499) (lf 66524816023607) (lf 860261) (lf 3162467)) (node (lf 50031738707987) (lf 680003) (lf 1657386792259289136) (lf 13087473688)) (node (lf 30239724216359) (lf 5167996941) (lf 1711436585663037532) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 15704342618) (lf 13624369291) (lf 13624369291)) (lf 131953275027600) (lf 16711885001) (lf 3473723)) (node (lf 10537345173) (lf 1531963) (lf 1908841) (lf 3408241)) (node (lf 121506840682651) (lf 1745097) (lf 134706483716307) (lf 105563585773596)) (node (lf 7046766631) (lf 15906480269) (lf 3293443) (lf 12214452278)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 1053944579064422538) (lf 114912656949392) (lf 3178773)) (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 1548473) (lf 53332555767837) (lf 3342663)) (node (lf 48929945346057) (lf 11658900734477227884572) (lf 1630361895557480490) (lf 3506557)) (node (lf 35736342749209) (lf 99135754527527676485877768) (lf 16712114389) (lf 639006))) (node (node (node (lf 13356032135) (lf 1597518) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 7852433429) (lf 3473695)) (node (lf 114909770817677) (lf 101717107957927) (lf 1585320401323098144) (lf 3473755)) (node (lf 7969822190145161560200) (lf 1441187618913452064) (lf 132507057873101) (lf 128652524994576)) (node (lf 105563922071696) (lf 58829174300683) (lf 66528306077785) (lf 639011))) (node (node (node (lf 2885902347) (lf 737358) (lf 2885902347) (lf 2885902347)) (lf 35737416605713) (lf 14161600663) (lf 3408175)) (node (lf 5570453523) (lf 66524816023577) (lf 7047274567) (lf 3211625)) (node (lf 102814874558611) (lf 1728707) (lf 132506990739664) (lf 10201374744)) (node (lf 88859811120685952419553314) (lf 7315628109) (lf 139104664527069) (lf 11677728814))) (node (node (node (lf 24740957921293) (lf 16912449626) (lf 24740957921293) (lf 24740957921293)) (lf 63225878470707) (lf 136903761928345) (lf 3326269)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 66528037642313) (lf 3539313)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 134156727894194) (lf 10469720092)) (node (lf 1400875) (lf 1504246261309030414) (lf 3514795) (lf 126456051843126))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 90067113590792198824411146) (lf 62128917192783) (lf 3227913)) (node (node (lf 112710479126669) (lf 16241279072) (lf 112710479126669) (lf 112710479126669)) (lf 16308953267) (lf 1558296054712647754) (lf 3506497)) (node (lf 100615582834835) (lf 103366643761306) (lf 132506789404873) (lf 3252619)) (node (lf 17044242358287) (lf 1035937878814244998) (lf 68727597867093) (lf 131951865233436))) (node (node (node (lf 2617434119) (lf 12885540928) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 63228026183699) (lf 3424537)) (node (node (lf 79174434898054) (lf 136355146301546) (lf 79174434898054) (lf 79174434898054)) (lf 2007189) (lf 139103053717661) (lf 3457359)) (node (lf 84628054144109948558278664) (lf 16980091067) (lf 129207784521898) (lf 9663922192)) (node (lf 53328528777241) (lf 14564335817) (lf 942183) (lf 15704342558))) (node (node (node (lf 9740205152083657170950) (lf 1597541) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768655502) (lf 16443449557) (lf 3227941)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 50029859676187) (lf 106115288670369) (lf 138554371817676) (lf 85772107743256)) (node (lf 811043) (lf 128656552321218) (lf 136904835801273) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 16107044942) (lf 10403029131) (lf 10403029131)) (lf 62126769446929) (lf 53332287332377) (lf 3309875)) (node (lf 14161207443) (lf 106115288719513) (lf 128108608643239) (lf 3457387)) (node (lf 102264984453258) (lf 827469) (lf 1990771) (lf 136349643374616)) (node (lf 127005875298439) (lf 15906480331) (lf 139104060407996) (lf 133052584837166)))) (node (node (node (node (lf 1138823) (lf 12482887738) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 53331750395921) (lf 3244301)) (node (node (lf 17043571204107) (lf 15704342629) (lf 17043571204107) (lf 17043571204107)) (lf 133603213631667) (lf 1810525) (lf 3195205)) (node (lf 12282175639) (lf 35738222026781) (lf 136355080093896) (lf 3449251)) (node (lf 1288046537603203086) (lf 7047028807) (lf 136905641320661) (lf 286750))) (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 7315234829) (lf 1089987672217763986) (lf 3375389)) (node (node (lf 26940249612303) (lf 138554572243056) (lf 26940249612303) (lf 26940249612303)) (lf 31339772698647) (lf 138553297895580) (lf 3162451)) (node (lf 119307817394327) (lf 139101174472861) (lf 68726792478797) (lf 105562780467216)) (node (lf 53330676293657) (lf 14564270217) (lf 2039929) (lf 16912449566))) (node (node (node (lf 109961364447366) (lf 16107044931) (lf 109961364447366) (lf 109961364447366)) (lf 62125695688749) (lf 1777875) (lf 3162407)) (node (lf 1812111379) (lf 1515577) (lf 133056343859394) (lf 3490145)) (node (lf 32437673615371) (lf 106115221553312) (lf 1657386792527921200) (lf 100065759117336)) (node (lf 827437) (lf 5436448843) (lf 136904768684216) (lf 100067235512366))) (node (node (node (lf 11476787339) (lf 786522) (lf 11476787339) (lf 11476787339)) (lf 132504104607889) (lf 12691900403601361141784) (lf 3211577)) (node (lf 1220629) (lf 16711688377) (lf 127558852821158) (lf 3309933)) (node (lf 51131384569883) (lf 1679555) (lf 7718330451) (lf 95667980976156)) (node (lf 3288670247) (lf 14027432077) (lf 3195139) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 126456320278586) (lf 1597579) (lf 1597579)) (lf 128655344124075) (lf 101553901283135817486237712) (lf 3490065)) (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 1548467) (lf 53332555816989) (lf 3342661)) (node (lf 31337759301653) (lf 35738221912093) (lf 1630362445917470794) (lf 3391869)) (node (lf 35736342749213) (lf 7047159881) (lf 16443662549) (lf 12885426206))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 6241853525) (lf 3359007)) (node (lf 88520417992841) (lf 3691405335) (lf 53332555735073) (lf 3277145)) (node (lf 7969822190145161576596) (lf 35738222010417) (lf 110016824868412175078228012) (lf 9664462864)) (node (lf 106113677893777) (lf 58829174317131) (lf 8121032793) (lf 12885426211))) (node (node (node (lf 5033271307) (lf 16643981379) (lf 5033271307) (lf 5033271307)) (lf 35737416622097) (lf 14564253847) (lf 3309867)) (node (lf 5570224147) (lf 66524279136281) (lf 893029) (lf 3195235)) (node (lf 50031738707979) (lf 811075) (lf 13577312604388730732592) (lf 10201186328)) (node (lf 30239724199943) (lf 6241787981) (lf 1711436585663037500) (lf 13087653934))) (node (node (node (lf 13624500363) (lf 16107044954) (lf 13624500363) (lf 13624500363)) (lf 131954281685136) (lf 14564270233) (lf 3506491)) (node (lf 117108525703317) (lf 33539064422427) (lf 66528037642343) (lf 3457393)) (node (lf 121506840682645) (lf 1745101) (lf 134706483716275) (lf 10469531676)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 3326211) (lf 12214550582)))) (node (node (node (node (lf 2617319431) (lf 136351925076026) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 131955422757008) (lf 3277077)) (node (node (lf 43432789794823) (lf 136354877866086) (lf 43432789794823) (lf 43432789794823)) (lf 1515669) (lf 68725987057741) (lf 3424585)) (node (lf 48932092846103) (lf 12953559227) (lf 130307900334251) (lf 3539325)) (node (lf 53328528793625) (lf 14027399367) (lf 16980549845) (lf 737310))) (node (node (node (lf 13745036271623) (lf 737347) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510375) (lf 14564368595) (lf 3490079)) (node (lf 97317584773257) (lf 101717107957911) (lf 1585320401323032608) (lf 3490139)) (node (lf 1269787) (lf 1441187618913386528) (lf 139104127639757) (lf 131951059927056)) (node (lf 105563922038928) (lf 58829979607051) (lf 66527500640313) (lf 737315))) (node (node (node (lf 5033385995) (lf 786510) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 1630359) (lf 3457327)) (node (lf 82814444134824463330082835) (lf 11511308765289750265880) (lf 7047274535) (lf 3309929)) (node (lf 102814874558603) (lf 1859779) (lf 132506990739632) (lf 126454038577176)) (node (lf 88859811120682653817520134) (lf 6241755149) (lf 139104664395965) (lf 11677769774))) (node (node (node (lf 9887797121270329483274) (lf 827488) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11289920813158002606098) (lf 1117012018828214424) (lf 3350935)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 66528037642281) (lf 3391859)) (node (lf 8117414157133615939732) (lf 43435608825863) (lf 134156727763122) (lf 10469769244)) (node (lf 32438747504683) (lf 1504245711217672206) (lf 3547567) (lf 128655075131446))))) (node (node (node (node (node (lf 286727) (lf 105565599039546) (lf 286727) (lf 286727)) (lf 90068884478223274941366282) (lf 53331750412305) (lf 3293449)) (node (node (lf 112159850864778) (lf 16643981408) (lf 112159850864778) (lf 112159850864778)) (lf 16308986035) (lf 1558296054712647706) (lf 3522881)) (node (lf 10268893331) (lf 102816283967642) (lf 136904835915977) (lf 3309943)) (node (lf 1288047087694594070) (lf 1646665) (lf 13724918087124272316500) (lf 133051376877596))) (node (node (node (lf 4764917767) (lf 12885639232) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 12470512450370236071954) (lf 3522841)) (node (node (lf 95667176464522) (lf 138554169589866) (lf 95667176464522) (lf 95667176464522)) (lf 1098981675520901268) (lf 139103053652125) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 139100906021021) (lf 1941613) (lf 95667175669776)) (node (lf 53328528777233) (lf 15638077641) (lf 942135) (lf 16107044894))) (node (node (node (lf 84122371432583) (lf 15435874371) (lf 84122371432583) (lf 84122371432583)) (lf 96218677297294) (lf 16443482325) (lf 3260709)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 50031738724379) (lf 106115490054320) (lf 138554573168844) (lf 10200793112)) (node (lf 368675) (lf 112163810721930) (lf 136905574121688) (lf 16241279011))) (node (node (node (lf 11476770955) (lf 16241279054) (lf 11476770955) (lf 11476770955)) (lf 106114751783057) (lf 66526963769417) (lf 3326259)) (node (lf 12013756563) (lf 136902151184567) (lf 128108608413863) (lf 3506539)) (node (lf 1286173) (lf 827477) (lf 7852679267) (lf 138548666662936)) (node (lf 100067236438150) (lf 13758980237) (lf 1139544861982818492) (lf 136351119769646)))) (node (node (node (node (lf 1204359) (lf 12482986042) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 62128917192777) (lf 3293453)) (node (node (lf 43431850270727) (lf 16107044965) (lf 43431850270727) (lf 43431850270727)) (lf 133602945163411) (lf 53332555817045) (lf 3227973)) (node (lf 12282159251) (lf 68723839311931) (lf 136355549880520) (lf 3187075)) (node (lf 1318945) (lf 4899528713) (lf 16712114419) (lf 11677319198))) (node (node (node (lf 11208302727) (lf 128655746220096) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 1744981) (lf 3391773)) (node (node (lf 82209907356971112272592904) (lf 136355683172466) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3825655847) (lf 138553297830044) (lf 3277139)) (node (lf 119307817394325) (lf 16980091037) (lf 68726792478765) (lf 9664225296)) (node (lf 53330676293649) (lf 15638012041) (lf 8121131113) (lf 11677319203))) (node (node (node (lf 1138699) (lf 16107724912) (lf 1138699) (lf 1138699)) (lf 35737416622121) (lf 14564352151) (lf 3211559)) (node (lf 5570207763) (lf 35737953558569) (lf 133056612294850) (lf 3514795)) (node (lf 50029859659787) (lf 581699) (lf 13577312604388730732592) (lf 102264782405656)) (node (lf 1315106069726691362) (lf 6241755211) (lf 2072701) (lf 102266258800686))) (node (node (node (lf 13624270987) (lf 827482) (lf 13624270987) (lf 13624270987)) (lf 105564995960976) (lf 16711885013) (lf 3359035)) (node (lf 1243039678253408274) (lf 16711622809) (lf 127558852591782) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 1745091) (lf 7718199347) (lf 100066027552796)) (node (lf 3825541159) (lf 15906611405) (lf 3227907) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 128655343566906) (lf 1597587) (lf 1597587)) (lf 128654538793098) (lf 132505178579089) (lf 3522833)) (node (node (lf 25840603750411) (lf 128658296356966) (lf 25840603750411) (lf 25840603750411)) (lf 1466517) (lf 68725718605853) (lf 3162439)) (node (lf 48929945346069) (lf 68723839311917) (lf 1630362445917470762) (lf 3416479)) (node (lf 53328528793629) (lf 5973286921) (lf 139104933028053) (lf 548894))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417102) (lf 7852466261) (lf 3408159)) (node (lf 97316510998665) (lf 3691307031) (lf 53332287299617) (lf 3359067)) (node (lf 7969822186296669536392) (lf 35738221944865) (lf 110016824881924623227781164) (lf 9664503824)) (node (lf 106113677861009) (lf 58829979639883) (lf 8121032761) (lf 548899))) (node (node (node (lf 1812062219) (lf 16644595832) (lf 1812062219) (lf 1812062219)) (lf 62126769446959) (lf 1728711) (lf 3326251)) (node (lf 3422773267) (lf 35737953443865) (lf 958565) (lf 3309923)) (node (lf 85231410240267290920763402) (lf 1630403) (lf 132507057856721) (lf 10201284632)) (node (lf 56628540203047) (lf 7315529805) (lf 1711436585662906428) (lf 11677581358))) (node (node (node (lf 7453250302387237781643) (lf 16241279066) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 16711884953) (lf 3522875)) (node (lf 1237015) (lf 11584825526706189451290) (lf 62129454243913) (lf 3482023)) (node (lf 121508719763613) (lf 116561924391106) (lf 133605898215603) (lf 13087506460)) (node (lf 7046832169) (lf 1504246261309063238) (lf 3350935) (lf 12214599734)))) (node (node (node (node (lf 4764803079) (lf 138550948364346) (lf 4764803079) (lf 4764803079)) (lf 4094009387) (lf 131955422724240) (lf 3326229)) (node (node (lf 43433863667727) (lf 138553901154406) (lf 43433863667727) (lf 43433863667727)) (lf 2007225) (lf 53332555702301) (lf 3162443)) (node (lf 48932092846101) (lf 106115557187741) (lf 129758144512202) (lf 3383707)) (node (lf 35736342749201) (lf 14564270279) (lf 991347) (lf 786462))) (node (node (node (lf 22541666164743) (lf 1597530) (lf 22541666164743) (lf 22541666164743)) (lf 97318524477583) (lf 14832804051) (lf 3522847)) (node (lf 114910844559497) (lf 101717107859607) (lf 1585320401054597152) (lf 3539291)) (node (lf 17044376608787) (lf 1441187618644951072) (lf 139104396091597) (lf 133050571571216)) (node (lf 319523) (lf 99739700883462732043010058) (lf 13872496542763149099064) (lf 786467))) (node (node (node (lf 5033517067) (lf 827470) (lf 5033517067) (lf 5033517067)) (lf 62125695672337) (lf 118761350283414) (lf 3506479)) (node (lf 10134659219) (lf 12953526455) (lf 6913024071) (lf 3342697)) (node (lf 85772310036618) (lf 598083) (lf 132506990543024) (lf 128653061865496)) (node (lf 100617059360903) (lf 7315496973) (lf 139104597410012) (lf 126455514972206))) (node (node (node (lf 9887797121271134789642) (lf 15435874400) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11289920815357025861650) (lf 51133398278219) (lf 3375425)) (node (lf 30238650327059) (lf 1414162721943142426) (lf 62129453998121) (lf 3277173)) (node (lf 8117414155484147122316) (lf 12027736542807803314182) (lf 133605831098546) (lf 10469810204)) (node (lf 32438747488267) (lf 1712209) (lf 3383707) (lf 131953610063926))))) (node (node (node (node (node (lf 155659) (lf 12482797626) (lf 155659) (lf 155659)) (lf 90068884532266470469812234) (lf 62127843434513) (lf 3457291)) (node (node (lf 112160656195725) (lf 16912449632) (lf 112160656195725) (lf 112160656195725)) (lf 16308920467) (lf 1558296054712582170) (lf 3547567)) (node (lf 100615582834823) (lf 1548349) (lf 136905372803273) (lf 3342711)) (node (lf 1288047087694594062) (lf 5436416071) (lf 13724936103172250566740) (lf 136349911810076))) (node (node (node (lf 4765048839) (lf 12885688384) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 16309199059) (lf 3244315)) (node (node (lf 95667176464518) (lf 133057014022256) (lf 95667176464518) (lf 95667176464518)) (lf 1499191) (lf 138553297895628) (lf 3539279)) (node (lf 84628054252200188107210760) (lf 12953559197) (lf 68727060930667) (lf 100065222246416)) (node (lf 53330676293661) (lf 14027399305) (lf 843831) (lf 16241279006))) (node (node (node (lf 110511187435657) (lf 15436636262) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 16443416725) (lf 3309861)) (node (lf 7674638256168252833928) (lf 101167352037526) (lf 133606435250403) (lf 3440993)) (node (lf 32437673615379) (lf 106115490054304) (lf 1974385) (lf 10200834072)) (node (lf 368681) (lf 128656485138570) (lf 136905574121656) (lf 16643981347))) (node (node (node (lf 13624254603) (lf 16643981390) (lf 13624254603) (lf 13624254603)) (lf 132504104607919) (lf 53332287234073) (lf 3359031)) (node (lf 14161240211) (lf 136901614297241) (lf 127008828350631) (lf 3539307)) (node (lf 33537051025429) (lf 11953940565911115726914) (lf 7852679251) (lf 10469228572)) (node (lf 126455515504774) (lf 14832771277) (lf 3162371) (lf 138550143057966)))) (node (node (node (node (lf 1597575) (lf 12483035194) (lf 1597575) (lf 1597575)) (lf 129205167022219) (lf 53331750363153) (lf 3326221)) (node (node (lf 25840603766799) (lf 16241279077) (lf 25840603766799) (lf 25840603766799)) (lf 133603213598867) (lf 53332555817037) (lf 3260741)) (node (lf 12282159239) (lf 68723570860077) (lf 1925227) (lf 3219847)) (node (lf 18144022470681) (lf 5973352521) (lf 139104664576213) (lf 12214255646))) (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 5973385299) (lf 3490077)) (node (node (lf 82209907429036952849072140) (lf 138554706460786) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825655831) (lf 53332555800657) (lf 3293523)) (node (lf 6789122479188201341064) (lf 1135012671898730652) (lf 68727060930605) (lf 9664315408)) (node (lf 88521223381137) (lf 1663051) (lf 8121131097) (lf 12214255651))) (node (node (node (lf 1006739467) (lf 16241279043) (lf 1006739467) (lf 1006739467)) (lf 26941189333009) (lf 1777863) (lf 3326247)) (node (lf 1812127763) (lf 35737953558553) (lf 827491) (lf 3539297)) (node (lf 50031738740763) (lf 614467) (lf 1657386792527724592) (lf 105563317338136)) (node (lf 1368103) (lf 7315497035) (lf 68726792364093) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 15435874394) (lf 11476885643) (lf 11476885643)) (lf 131954281685166) (lf 14564368537) (lf 3391803)) (node (lf 1243039678521843730) (lf 136902151184537) (lf 127008761233574) (lf 3375473)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 13651113095330339110962) (lf 102265050841116)) (node (lf 2751782921) (lf 14832738445) (lf 3260675) (lf 13087719478)))) (node (node (node (node (lf 106662426919046) (lf 131953878499386) (lf 106662426919046) (lf 106662426919046)) (lf 128655344099466) (lf 132505178546321) (lf 3424531)) (node (node (lf 43432789794827) (lf 131956831289446) (lf 43432789794827) (lf 43432789794827)) (lf 2007219) (lf 68725987057749) (lf 3211591)) (node (lf 31337759301641) (lf 68723839311901) (lf 1630362445917274154) (lf 3473789)) (node (lf 18144022437905) (lf 7047028745) (lf 16980582645) (lf 1597470))) (node (node (node (lf 11208417415) (lf 639043) (lf 11208417415) (lf 11208417415)) (lf 1360113478899384334) (lf 5973385237) (lf 3440927)) (node (lf 97317584773261) (lf 11437233557518980268054) (lf 1585320401323098192) (lf 3391835)) (node (lf 7969822190145161576584) (lf 1441187618913452080) (lf 139104396091627) (lf 126453501706256)) (node (lf 88521156264080) (lf 50033081278475) (lf 8120901689) (lf 1597475))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 62125695688721) (lf 1728663) (lf 3359023)) (node (lf 5570256915) (lf 66524816023593) (lf 1892455) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 1663171) (lf 132507057856689) (lf 10201333784)) (node (lf 56628003266567) (lf 5436448781) (lf 1711436585126035516) (lf 11677679662))) (node (node (node (lf 15944059559947) (lf 16643981402) (lf 15944059559947) (lf 15944059559947)) (lf 32439284424723) (lf 136903762026649) (lf 3277117)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 62129454243881) (lf 3506545)) (node (lf 121506572181645) (lf 1630279) (lf 134156727894226) (lf 10469621788)) (node (lf 7046897705) (lf 1504246261309063182) (lf 3482023) (lf 12214640694)))) (node (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 1728595) (lf 3211543)) (node (node (lf 96216999387275) (lf 131957099724906) (lf 96216999387275) (lf 96216999387275)) (lf 1548437) (lf 68725987057693) (lf 3359055)) (node (lf 48932092846089) (lf 139101174472891) (lf 129758144512170) (lf 83572547584016)) (node (lf 53328528793617) (lf 15638012103) (lf 991335) (lf 827422))) (node (node (node (lf 40133852209159) (lf 786499) (lf 40133852209159) (lf 40133852209159)) (lf 96768768688294) (lf 16443416787) (lf 3178789)) (node (lf 114910844690577) (lf 100617327796375) (lf 12986944727638820388896) (lf 3244381)) (node (lf 17044376608779) (lf 106115557171377) (lf 138554573168874) (lf 136349106503696)) (node (lf 352291) (lf 99740291179273090748661770) (lf 136905641238745) (lf 15435874339))) (node (node (node (lf 80396297311661228071944203) (lf 15435874382) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 35737416572945) (lf 1777753) (lf 3522863)) (node (lf 10403111059) (lf 12416639129) (lf 6912794663) (lf 3359083)) (node (lf 102265051635858) (lf 696393) (lf 132506722107568) (lf 131951596797976)) (node (lf 127005875364007) (lf 14027432139) (lf 139104597409980) (lf 128654538260526))) (node (node (node (lf 86321394720907) (lf 15704342624) (lf 86321394720907) (lf 86321394720907)) (lf 12550856883) (lf 51133398212635) (lf 3408193)) (node (lf 30238650327047) (lf 103366643826858) (lf 108807751456828358694338600) (lf 3309941)) (node (lf 8117414157133615890572) (lf 15503794375) (lf 2007157) (lf 126454307012636)) (node (lf 58827831894059) (lf 53331750412365) (lf 3457287) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ce39982570fb1 0x1f3a45ac4d30a65 0x1caa45bc25704c6 0x22de45b872504aa) (w 0xdd245cc40307e9 0x1c7431948bb8746 0x61445fc67d117b 0x21f427988849183)) (q (w 0x2316234875a9187 0x1d7a463c71d0cf9 0x2326454888108d2 0x1a12465c14f0309) (w 0x233619e86858bf6 0x231644d88c510f9 0x18ec19e85f90d05 0x234609d8300919f))) (q (q (w 0x13a2384c70b0e11 0x11cc1ba48d3898e 0x235e38e865691ab 0x1b0a46cc1a10979) (w 0x23760c488db917a 0x1cda336c71d0cd9 0x191a46fc8970822 0xd9c0e686910d82)) (q (w 0x238e463865691c3 0x1bba472c2cb0589 0x17ec31e48e78e3a 0x1a3438186e88c7b) (w 0x184a299c3670a66 0x82c12246138d9a 0x23ae0fc830291d3 0x195c0c382350276)))) (q (q (q (w 0xb1a476c5fd0c66 0x1472083c10703ba 0x235c37748ef8ae2 0x23ce12a833c91e3) (w 0x23d643984930f05 0x23de32d86f50c71 0x61a47cc0f50589 0x23f60d088fb829e)) (q (w 0x23fe2cf85a10ff1 0x23fc40085a71135 0x240e0ff82349203 0x1cca482c78d0f22) (w 0x1542483c1a1033a 0x1bbc19e84bd0b76 0x5a2ddc67d0d86 0x131c4374909851e))) (q (q (w 0x242e2ce859f10ea 0x9ec31f870d0cc1 0xc3419b4661839a 0x243e016804a921b) (w 0x2342488c8f7030d 0x18e419c8187060e 0x196c2fe85f70cfa 0x3ec0c446578cae)) (q (w 0x19b433e49138336 0xc3419c82f7122b 0x14dc2ac49178342 0x246e0ef84ea9233) (w 0x15ea48ec4750b95 0x14dc28e491f8b12 0xcec45f81889243 0x1c4c38a86c49247))))) (q (q (q (q (w 0x1b2a493c4bb124b 0x24ae34189298d9a 0x24be19d892d8976 0x1a92351c6f50d45) (w 0x24c632e86a58d9a 0x19fa499c8db0975 0x1ad249ac7130e2a 0x24e636189378e3a)) (q (w 0x19ba49dc5f90ce5 0x24fe31a893d8e2a 0x1c4249dc93b0d75 0x208400b4941926e) (w 0x251642080169287 0x19124a3c809002d 0x3b40e6861b0dda 0x25260ff87a28c37))) (q (q (w 0x8fa46ac46f11a9 0x24ac19d494b83be 0x196e2fb865a929b 0x57a4a7c681046e) (w 0x199a0afc1610022 0xbe20b0c67d0e3a 0x239c319466784ea 0x15442fd86f88c67)) (q (w 0x254e2d087f092a3 0x1fbc00b495590ce 0x25662fd865e92af 0x1c4a4adc1df0591) (w 0x17e431d495d8e2a 0x258623a85c892bf 0x19024b1c2ef0b12 0x25960e6866b0e1e)))) (q (q (q (w 0x18ec11b85f90cb9 0x259e34483668c77 0x25a63c785a10f51 0x17d60e685f50c91) (w 0xbfa324c5890b91 0x8fa4b5c30100de 0x82c290496d8416 0x20cc2ce883092df)) (q (w 0x1fac2d0883292e3 0x25d62d0888492e7 0x1b2c25d89778fea 0x99c1a245f98bf2) (w 0x25ee263851e92f3 0x90a4bec94f0675 0x2606133897f83be 0x1b0c4c1c71d0d3d))) (q (q (w 0x1ada4c3c3f9130b 0x131c2be49898e2a 0x227428088aa9317 0x263e3518638931b) (w 0x14f42ae499187f2 0x77c14982c29327 0x265e0ef84ec932b 0x1e224ccc1df0489)) (q (w 0x1dfa4cdc30d0616 0x20624cec8130616 0x13ba4cfc7850616 0x6224d0c35506b6) (w 0x259416d49a3919e 0x5a4d2c89112cb 0x20e400b49a78fa6 0x1dec0a1886a9353)))))) (q (q (q (q (q (w 0x8dc47b81889357 0x156c1d2850a935b 0x9fc17f49af8aba 0xa2416249b18636) (w 0xea42af49b38206 0x17dc37949b58746 0x221c24a886a936f 0x1c7436f49b98ef6)) (q (w 0x26ee0ff82fa8e3b 0x94c19e49bd8622 0x2706478854a937f 0xce436fc8c70dbd) (w 0x271614483009387 0x271e2ea89350671 0x179a4e4c67d0671 0x2431f89cb8e1a))) (q (q (w 0x1c5437d49cd839a 0x273e123855c8df7 0xcea1d5c3ab0091 0xc34471c23511c6) (w 0x179c00449d184a6 0x257437845e78bd2 0x274e38a86588bd3 0xb443b1466f8cde)) (q (w 0x245417d49d5859e 0x206c0ff87e493af 0x1f2c16887ce93b3 0x277618388ea93b7) (w 0x175a2fdc5fb0ce9 0xc442ea46758a4a 0x2786336871093bf 0x278e03780710a45)))) (q (q (q (w 0x1a7a4f2c2d10679 0x17dc340469f91ce 0x239e0fc82448bef 0x1bca4f3c4450951) (w 0x14dc2ee45f78bee 0x27064e082348de7 0x17724f4c6f50dc5 0x17824f5c5e30542)) (q (w 0x9e417c49ed8652 0x27c60ff851693df 0x178a4f9c7150dc1 0x27de18389f58a4a) (w 0x8d24fcc5030ab1 0x274c37048f191e2 0x1aae38686aa8dc3 0x1c3434e49d38d12))) (q (q (w 0xd9c1de86890d3b 0x27ee18f85e0877b 0x1cea4fec2470a9d 0x9544ffc7e104a6) (w 0x22dc4ff4a01845a 0x280e29385d693ff 0x153a169c2d31065 0x11041ba4a058a4e)) (q (w 0x142e2858558940f 0x172a504c525139d 0x1712505c5c5053a 0x172a506c4f10afe) (w 0x28461658a0f89e2 0x912509c5090b89 0x254432f4a15841a 0xd2c14c83488cbf))))) (q (q (q (q (w 0x17f438885d692a3 0x244e586888bfb 0x9dc4e6468986ce 0x285e14582c89397) (w 0x177250cc28b0609 0x253425c4a1b8886 0x12ac1b984ac929b 0x12b620884bc8957)) (q (w 0x15da50ec6cd0ded 0x9941204a1f888a 0xf7411588e09443 0x17542eb82d70872) (w 0x1c4419c816d02de 0x12e2315c67d0c56 0x15f2511c18511b6 0xa041624a258516))) (q (q (w 0x28a638a8634944f 0x28ae1d883b70d11 0x64c18b81430c55 0x28b626385768c57) (w 0xce2517c2990b91 0xfb42a14a31862e 0x120c2fe86b49467 0xfdc4c284b68bfb)) (q (w 0x149c2894a358806 0xbc1d0804a946f 0xe86280855e805f 0x200a51cc1b1068d) (w 0x28a435b4a3b861a 0x53c24388cb0d6f 0xed40a184869453 0x28fe5198558947b)))) (q (q (q (w 0x1b8e37186f50d71 0x29061da85190906 0x290e14b82a105fd 0x61c46dc8db0979) (w 0x291e0488405148b 0xf12524c1410309 0xac0254a4b86ae 0x121a025c0c7018a)) (q (w 0x24e425c4a4d8922 0x1b2a528c485149f 0x9842a546cb943a 0x294e1458578943b) (w 0x15f227dc4fb1439 0xfd250ec577052e 0xc0a52ac4bd130a 0xa442e44a57860e))) (q (q (w 0x162c2bd846d14b3 0x236e46d818494b7 0x1f7252ec4030a91 0x1f7252fc7cb0b4e) (w 0x296c3f28a618b3e 0x298e2c9857694b7 0x100425e4a65898e 0x29a623484b894cf)) (q (w 0x1f8252dca6514b5 0x167c3f24a658806 0x29b636284b894d7 0x1f9c537c3250ed5) (w 0x28e2538c4910926 0x1a4c1b34a73863a 0x29d609987488d27 0x1d2253bc32b1471))))))) (q (q (q (q (q (q (w 0x24d42eb4a798216 0xc340d5833914f7 0x29fe1fe84ba94fb 0xd2a540c9250ba1) (w 0x1a145184a8385d2 0x1a1c3344a858d9e 0x2a1e18882f88cd3 0x2a262a486cb096d)) (q (w 0x2a2e38a87130bad 0x22e4546c69f0a91 0x117c2e54a8f8806 0x3143924a9189e2) (w 0x224055818d048e 0x2a4e201854e8157 0x12e252fc28314bd 0x16343f24a9588be))) (q (q (w 0x1f54201854909e6 0x174438987150de2 0x124452f857b0afe 0x14e43ee87e10a4a) (w 0x296c1ba853b0fce 0xdc0f346f18fa6 0x1f62389c2c3058a 0x2a22378c7d70de2)) (q (w 0x131c50e4a5b8806 0x12ea378c6f114bf 0x109c1ba4a979272 0x16345094a998a72) (w 0x167c3f2844b1537 0x2a0a54ec7dd0de2 0x1f3c392874904d6 0x6340d0819f0336)))) (q (q (q (w 0x1f4c54c8a9c9507 0x38c1624a9d8de2 0x2a862c685c8953f 0x13a43ea84f114b5) (w 0xa0c2bc4a5b88aa 0x28bc2f04aa38b1a 0xdd421d843d145f 0x15e2552c53b0b12)) (q (w 0x1a341b34aa78522 0x131c2928a5a8d1b 0x1f9c24887e1153a 0x296e3e986f1154a) (w 0x117c2c68aa71541 0x1f6454e84c714b6 0x17a42e84a5b8fae 0x16cc2d78aa58a92))) (q (q (w 0x2aae28684e89553 0x1bc2556c4f10a91 0x131c52d8aab08aa 0x14042e24a5b953a) (w 0x1f4c54c8a5a953b 0x53c3e646f18de2 0x2a662c485dc94b7 0x2abe0fc83af0a41)) (q (w 0x1172558c14f05f9 0xb9c1634ab38072 0x2ade141857a956b 0x53c2434ab98b1a) (w 0x1a4634883669577 0x2af608582e30589 0x2441fb89850975 0x2b06202819f157f))))) (q (q (q (q (w 0x1f742d38ab90f95 0x2b1652c857a9587 0x53c0a18a6f0f99 0x1f745618a6a94df) (w 0x274e4e9836694d7 0x1c924c3c9870979 0x6840cf87cf04d6 0x1aee36686ba9587)) (q (w 0x112235ac8c70d69 0x2a1425c48c781e6 0x147403983c4950b 0xb6453c43c58a3e) (w 0x1f9a4edc7cf13b6 0x29e624584910bba 0x2b1e1bb80f508b9 0x29aa4f0c9e10ba9))) (q (q (w 0x14042ac4a6b94be 0x2b2e04881869593 0x2b3616280370585 0x2444c8c991030d) (w 0x2b4617285c8959f 0x10aa265c35b0995 0xd541c1442b86b2 0xf0e1ab83c28707)) (q (w 0x27fa1e3c357078d 0x6fc10249ff8662 0xdf61a6837c840b 0x81a1dfc34f077d) (w 0x134427f4207837e 0x161e26a858689ff 0x9f22c2c4d50b09 0x70413d427d8382)))) (q (q (q (w 0x14d6269853484f7 0x1092298c4d30a61 0x6fc101442586a2 0x76e0de81da8407) (w 0x13120ecc1bd03b1 0x70c26144c58386 0x19860e086608987 0x269219fc33f1329)) (q (w 0xd3c51549958f8e 0x28ae0cb88ca934b 0x222f8c5f10011 0x17ac00445f38be6) (w 0x17b62f680088bd7 0xa2004c5ef0011 0x181c02f40298bfe 0x36e30b80da80bf))) (q (q (w 0x7322f7c63f0399 0x190c0e645ff8c82 0x185e32281cc8c0f 0xd9a0e6c6470399) (w 0x1a3c1b3463f8d16 0xe6634d839886cf 0x16a2320c7050b51 0x1c5431645a98e0e)) (q (w 0x188e38586228c5b 0xe6206dc70b01b5 0x1bd430843998e16 0xa637a80288c23) (w 0x18ba02fc6f500bd 0x1a1c30a462f8d9a 0x189634386248c2b 0x1b42318c6870c61)))))) (q (q (q (q (q (w 0x1c3434a46438e1a 0x191e386864a8c8b 0x1822325c70f0da5 0x1c3c2f546098e1e) (w 0x17fe38785fe8bd7 0x180a31fc70f0c7d 0x1c0c2f646038e06 0x181e38186068bdb)) (q (w 0x22343c7030d19 0x1bb430b40098dda 0xd9e37683668c2f 0x1832302c6c10c09) (w 0x1b04357460d8d82 0x17c636085f08d17 0x183a346c6c10d21 0x19ec30e460f8cf6))) (q (q (w 0x193e33d864e8c3b 0x199232ac67b0ca9 0x19ec33c46658cf6 0x17ce33d85f28cf3) (w 0x130a262c3530989 0x133c26244c386a6 0x130e26784c2898b 0x5a33dc35b0991)) (q (w 0x1edc00b468f86b6 0x1a5642180168d23 0x5a34dc797002d 0x214400b46af908e) (w 0x1b3642680168d83 0x291a368c775002d 0x262435046d3833e 0x1bd649e82f88ddb)))) (q (q (q (w 0x28aa381c145150d 0x1572382c6f90c7a 0x1bc10a470787da 0x1c3617985168e17) (w 0xb12387c5f70a9d 0x1adc0c3444d889a 0x198e2f886628e2b 0x18d23dbc1cf058d)) (q (w 0x10f450f46f58dea 0x15e421f857c943f 0x291e4c781869457 0x1adc2444a8787f6) (w 0x2b5618a85f495a7 0x5142eb8941090d 0x2a7256bc311092a 0x125451e458b8b16))) (q (q (w 0x2b6e4db854e95b3 0x1c7456ec4c10a25 0x29ee53d833a95bf 0x2b8626285f30dad) (w 0xcea571c3070bad 0x17a42e9470f8e1e 0x2b9e2f986b095cb 0x9d4574c41f0af5)) (q (w 0x2bb60fc8a4295d7 0x244523ca4707ed 0x2442038a4695df 0x2bce2808a3e95e3) (w 0x29ea472c27511c9 0x15642af8525048e 0x27cc2894a7b8a02 0x43408789a695eb))))) (q (q (q (q (w 0x2be61c089a695ef 0xce257dc4231349 0x2bd43504afd8d0a 0x149c1da85fc95eb) (w 0x2bfe2ce87e48bfb 0x175438185690909 0x2c0e45f83389603 0x2c162a4869f07e9)) (q (w 0x5ea583c5a30fb9 0x50c2f0876b088e 0x27f2584c13b14de 0xc942f049fd8a4a) (w 0x276c16c8a749617 0x152253ac7cf0596 0x5a586c5dd0a4a 0x9d447c4b0f8066))) (q (q (w 0x14c434686ea91f3 0x2b2a589c2291623 0x9c41a54b158282 0x2c662938548962f) (w 0x15b42b389e10e05 0x4ec0c249e1892a 0xb2c2bf85c89637 0x2c0258fc5d5163b)) (q (w 0x1542580c495028a 0x172a590c33d0bee 0x12542424b2385ca 0xa842f14b258286) (w 0x2ca61718a38964f 0x163c53c86f10a81 0x2b9a595c7d306ea 0x80406b84250042)))) (q (q (q (w 0x1f34241848707ee 0xa2c1da851907ea 0x15dc2bd87df0982 0x16843e5842714d6) (w 0x1b0c4c189370e3a 0x10b42c78b2b096e 0x1eb43e887d306ea 0x1f8420187e30fca)) (q (w 0x295456388da8403 0xb8c1a34ac78806 0x66c3e787490656 0x29bc5634ae78342) (w 0x14942ee85e30ae2 0x2aac38e84c10a26 0x295425e83770d86 0x1f84201878d15ce))) (q (q (w 0x1dac2d087cb076a 0x1f94530848b0926 0xd7c2124ac78fae 0x17cc34c86b106fa) (w 0x121c010805501ae 0x24dc358c8b90906 0x12dc51a86c31306 0x1eb43e883b5158e)) (q (w 0x1f5c3f084030fc6 0x2b1e3f28a6109ae 0x147455583c115f1 0x1bc453584c70852) (w 0x1f945308ac70fbe 0x1f543eb82010fc6 0x2986537878c8403 0x15c453882110a3d)))))))) (q (q (q (q (q (q (q (w 0x29c62458a790bc6 0x146428982210a69 0x2b1e2928adc8a6b 0x14f456ec59114f1) (w 0x6ac16c8afc95f3 0x144c3e787490dce 0xc1c19584c101e6 0x17842bb84490a4a)) (q (w 0xdd42c7842714f2 0x122c249876b15f2 0x69c4a640f38fa6 0x91c19487cf0893) (w 0x1294183855d0ed6 0x14f42ee85df07ce 0x274c2124b2d8b22 0x163c2138ab693a7))) (q (q (w 0x3cc5968b2f86ea 0x1f4c1da85a10f96 0xf0428e4b318fc6 0x29c653c8a710ae2) (w 0x15c428583e70de5 0x16443794a79898e 0xdd453c851d07c2 0x1f7c3788a6b084e)) (q (w 0x1f8c3f287d31662 0x2cc61da848294f3 0x1f5c3ea8a790401 0x841be42018fce) (w 0x100c1fb88b914f3 0x2cd649484b69667 0x2b0e2ae8ac30f19 0x2cde25b84b907fa)))) (q (q (q (w 0x8063ec8aff0401 0x2ce601085f30d31 0xfdc599842300aa 0x100c24184871172) (w 0x128c25283749677 0xcac59fc5e3167b 0x6540d0876b0f9e 0x128c3b54b418fa6)) (q (w 0x177a584ca3d1612 0xcf41838a750546 0x91c13587cf0676 0xff4202855d0e4a) (w 0x2cfc3b54a758976 0x29be3e9814314de 0x120a5a1c4870f1a 0xddc49b845d083e))) (q (q (w 0x1524582810b0dde 0xed42d085b30f96 0x1d2429286f10fbe 0x120a582c40308d2) (w 0x131c20f851d075e 0xed45a14b4594d6 0x1e325a3cb450fbe 0x1b1425d8b419682)) (q (w 0x1f745a38b499312 0x1f5c2018b050b3e 0x1aec5848486960b 0x13043c685130dca) (w 0xed42c784270aee 0x1bc429e87df06ea 0x29d2584c7d30a4a 0x262434286c51682))))) (q (q (q (q (w 0x167c3ee8b470d7a 0x1f5458287e11612 0x2bfc3f187e50fae 0x2a345994a758fce) (w 0x1f7c1da859f0b66 0x2c1623285250de2 0x1f8c5958a7114d5 0xce434286a694e3)) (q (w 0xed42cf85b71666 0xcac3e78a710fbe 0x1f8458285e3060e 0x12bc258848b0fc6) (w 0x18fc34b84930ed6 0x11843e887db091e 0x109c4634a7188ca 0x2be41ba48c78b1e))) (q (q (w 0x1dac53888c71613 0x1f8c53a848b0926 0x804234874915fe 0x1f543f287d90fa6) (w 0x17ca100c7e70fae 0x8453ac69901ae 0x120c2438b2b80b2 0x145c51a8b331172)) (q (w 0x2a243ef84f9076a 0x1eb43e885250de2 0x1f745a38b418806 0x1c7449b89830b3e) (w 0x12dc2ce87e30d86 0x1f843ec845f0806 0x2bd25a5c7e70fca 0x1a5c36a8b33098a)))) (q (q (q (w 0x2aaa57ac63f0d1a 0xddc38e85130982 0x13e42a48a8f0dde 0xed42cf87dd15ea) (w 0x1f6c29286f10fbe 0x1f8420187e50fa2 0x2bfc3f18add0fc6 0x1f645a5848f091a)) (q (w 0x286a56ec7e70faa 0xa4c2bd4a1b8882 0x110421d85e11667 0x1f4c29e83750b1e) (w 0x1b0c49b8b429697 0x117c5964b4d896e 0x1f4c5a58a1b06ea 0x1f9c3ec8aff0fc6))) (q (q (w 0x2cb63eb820115ba 0x6ac16c89c30a25 0x23542bb87490982 0xcac3e789c38fa6) (w 0x163c21d85e1060e 0x14f43ef8375076a 0x1f943e985250de2 0x1f9c3f187d70faa)) (q (w 0x2d2c50d8b089697 0x124c3b58aff0fc6 0x80456e8b2d0916 0x1f9c3eb87d90fa6) (w 0xfd434b8a788403 0x1194257863f07ee 0x2c260d5833895bb 0x2aaa596c95d0ba1)))))) (q (q (q (q (q (w 0x1f742638aab88aa 0x16743f18a6b0b3e 0x14c25a5c7e50fbe 0x140c27445318dd2) (w 0xa5c1804b4f86fe 0x2a0e541878c96a3 0x2d4e09d841f0909 0xcac5aac26b0691)) (q (w 0x68c3e787250ed6 0x2d5e0c681ab0352 0x6340ca8ae70ed5 0x24a425d878d15cf) (w 0x16cc3e585490dee 0x2d6620185250b42 0x8045a3818d152d 0x2d6e57f87e30fce))) (q (q (w 0xed43ef84c70789 0x12ec36189370906 0x117420f878d15ce 0x42c5ad836f06fe) (w 0x167c2d087dd0f96 0x117c3e987e716b2 0x11a43a48aff0fc6 0x2d663f084030fca)) (q (w 0x131c5a5836f0789 0x1f7429285270fbe 0x1f4c5ac859f1552 0x100c57f87e30fca) (w 0x131c5a74b4b8fc2 0x2d7606b842496b3 0xe6e1cf839b0ab1 0xe962ae83a50ab5)))) (q (q (q (w 0x2cba5afcb590de1 0x1b52597c7d30a7a 0x35c26284250d16 0x1c7452684830a26) (w 0x1a2e2e88711126e 0x15d45b0c2df0589 0x2cbc5a7837f08ba 0x1f7c1da868b0fce)) (q (w 0x1f743f1852516be 0x78c2774b2f8216 0xf0421489a70702 0x131c28e83c514d6) (w 0xcf43e743c18fa6 0x1a145b1c24704d6 0x101435e855d0e4a 0x2d6c5a383fd096a))) (q (q (w 0x1f742db87e30fce 0x16bc2d087cb165e 0x11a43a48b4b0b3e 0x2bfc22f87e508c2) (w 0x29345ae8482968f 0xfdc53c83f496b7 0x15745b1872494f3 0x29e41fe84b5080a)) (q (w 0x1af435c86850d46 0xd9c34b86ad16b6 0x1f6c345852b0c7e 0x9b225ac3b50fa2) (w 0x15d420b82c505c6 0x140c5a7845d0ab2 0x12d45a3839b074a 0x42c59783c10fbe))))) (q (q (q (q (w 0x16dc2d787dd0f96 0x119422f859f0b42 0x1d2457f87e308c2 0x9b65a587e508d2) (w 0x29e225ac2470679 0x120c24388b91656 0x1f7c1da8517146a 0xe141bf84f111a6)) (q (w 0x1f442928b411512 0x1a2e3ee84030f5a 0x1f7c1da86b11469 0x24dc38e868b168a) (w 0x167c36187dd1306 0x1eb43e88403096e 0x9b457f87e30fca 0x1ac6135855e8d17))) (q (q (w 0xdd42e8853d0fcd 0x14943e9842d0862 0xf065af83c09657 0x15401080d715c1) (w 0xfdc24384830a26 0x260c49b871d07ea 0x2b861da84b70d86 0x144c597c4c11439)) (q (w 0x274c59587110e3a 0x121c24180d7083e 0x14943f187d10fb6 0x1a342c185d09657) (w 0x13140c686d50402 0x1b1438885130972 0x1ae44c4893713d2 0x1f943e887db1656)))) (q (q (q (w 0x1f8c3ee83c10fbe 0x2a0c25c4b2b8a4a 0x130428986e51252 0x10041ff8b2b169e) (w 0x1eb43e8852515c2 0xf043ef83b504da 0x167c3ee85a10f96 0x1f8c34587e10fca)) (q (w 0xd7c53c4ae195fe 0x17ac3568697084a 0x15401080d70012 0xfd41fb84870906) (w 0x12dc3618983126e 0x2cae14182c486bf 0x9ac2de82cb13b6 0x1f942ac855d09e2))) (q (q (w 0x10c459b86c70e12 0x121c24180d713a6 0x1f7c1da87d10fb6 0x24dc3f187cb0782) (w 0x1c9456184b90d86 0xff420083ff080a 0x1f7c1da8ae106be 0x16843ee87cb0782)) (q (w 0x9b434587e10b3e 0x1f8c3f287ad0fa2 0x131c28e426d95fe 0xebc1da87df0b7b) (w 0x1f443ed87dd15ba 0x4c2345c48d091e 0x1c941d681af01e2 0x11fc3ef8acb11a6))))))) (q (q (q (q (q (q (w 0x260c56e878d076a 0xdfc37c86ef0c7a 0x1dac2928b050a92 0x12bc258845f0926) (w 0x18fc34b84690e92 0x123c3e887db08ca 0x1f9a258c7dd091a 0x178a384c49114e2)) (q (w 0x117420f848914c2 0x22d41da870906fe 0x1bbc2a48551044e 0x1a2c35089831312) (w 0x1f9c24587e10962 0x1f8c257845f0922 0x1f6c23286870dd2 0x1f74246848f0fa2))) (q (q (w 0x1a844f985348963 0xf043ef83b515ba 0x1f2c08584b10a8e 0x16842d987dd098a) (w 0x1d2437486d50b3e 0x119423486870d1a 0x1f8c3f287d10fb6 0x1234248848f15fe)) (q (w 0x109c2bb44b184da 0x3cc1ba84430a6b 0xed428984c1169e 0x1f4c2928b5f0fbe) (w 0x1a2e24887e715f2 0x4da29ac58f0a69 0x1d2423981af008e 0xb2c3e789db05b2)))) (q (q (q (w 0x91c13587cf067a 0x270a36ac5030abe 0x6cc2f087cf060e 0xdd4100858f084e) (w 0x12cc39286d501e6 0x122c3e983fd080a 0x1f9c57c84930ed6 0xf043ef83b50922)) (q (w 0x1a1429285a10f96 0x167c3ee868b0dce 0x1f9457f87e304da 0x3cc54184bc81e7) (w 0x12c434586e51252 0x1f942cf87dd04da 0x178a079caff0fc6 0x122c07983c1865a))) (q (q (w 0x12443f384930ed6 0x1bbc55640f384da 0x29e43ef898311a6 0x100c3ee87e315ea) (w 0x1f443ed863f0d2e 0x1a2e2c885788967 0x1ba626386d58506 0xdfc25983b50fbe)) (q (w 0x14943ee87e3070a 0x12f40c682008967 0x13e42a486f71252 0x1bc43ef83b515ea) (w 0x1f443ed85250966 0x12342478aff0fc6 0x12c413684910fce 0x1f942d087cb0b3e))))) (q (q (q (q (w 0xf0407987e10806 0x124424987e70ed6 0xfd2079c26d0916 0x732100c3d3079a) (w 0x1afc250426d85ae 0x9ac1a543c18d0e 0xf641e685128943 0x12ce2fa86dc8963)) (q (w 0x175427cc9250971 0xce449584b88d7f 0x1c262d685d08def 0x1512079c0f30fad) (w 0x270e2de86f106de 0x13aa4edc57f0af1 0x612530c4ef073e 0xc7c1814a718c7a))) (q (q (w 0x2ab614e87129507 0x1bca561c30b0891 0xf12477c53711de 0x2b7626385bd07c2) (w 0x2b8618282930605 0x246257ac9330309 0x15e21d1c3a30752 0x15c42ef4aff850a)) (q (w 0x2cde0ad8302960b 0x2d1e4d38b41841e 0x18aa582cb050789 0x2624592462b892a) (w 0x3cc3ec4b4b8c6a 0xf1428184ca81e7 0xb0a48cc5371232 0x13044ed4b5b8516)))) (q (q (q (w 0x2d762fa870093b7 0x3dc07c80971399 0x6140c3822304c2 0x1a1431e8339067a) (w 0x2d8e165833896bf 0x14745b2c3ed0a89 0xb2c2bf85c696cf 0x1a144ae83390baa)) (q (w 0xff425d86cf0d8a 0xd1253dc50114f6 0x9ac2ae4b6985ca 0xe601c81e496d7) (w 0x13a25b6c53d0bb9 0xb1a01cc4eb0072 0x17225b7c2c90522 0xb2c19e4b7188be))) (q (q (w 0x11c4236837496e7 0x2dce3428b7296eb 0x11de23c847706e9 0x22ea5bbc2ef0695) (w 0x172a45dc44107ce 0x4640c44b7985de 0xc3419c41198162 0x2df6186833a96f7)) (q (w 0x2c3627885bf1619 0x2dfe2cb82e10b8d 0x2e062cb83230bc1 0x269a5c1c4f109d1) (w 0xff41d049c5938a 0x2e1e2808a0a970b 0x28342a44b8981e6 0x257436489b70ba2)))))) (q (q (q (q (q (w 0xc1c5a34a0d8d8a 0x11742ea810f021a 0x16943e5841f0ace 0x2e2e17085c8968f) (w 0x2d1c3e64b8d8b32 0x50c0a783770ed6 0x124424184871172 0x257436189371306)) (q (w 0x107c22e4b478d8a 0x2e3e0c2848501ea 0xc845c8c27f0601 0x53c3b587cd1727) (w 0x13845c7813b0286 0x282c5a383af0a3a 0x18f449b8a0d0a4a 0x124425d86cf0d86))) (q (q (w 0x1f8420185a50f96 0x1f9c3eb878d01e6 0xa8451c4b478fc6 0x1f3c3b582e70b92) (w 0x66c0d081950e92 0x2e242d287cb168e 0x3cc3f187d90f1a 0x2a725a3c7e3160e)) (q (w 0x17825c4c0f30b2e 0x1dac2cb8b95865a 0x2dfa5cbc48b0926 0x2e66292854909e2) (w 0x1f443ed8a6f16bd 0x12045c74b5f8f5a 0x135c1c2837f1676 0xb945af87ce9737)))) (q (q (q (w 0x138408085cb0596 0xebc004851d0c42 0x2e3c24380970136 0x2e6c5378185030e) (w 0x18f43d687d10846 0x1b0c49b89830d9e 0x12ec36489b71732 0x1f5c5cb878d15ce)) (q (w 0x100c3f185a50f96 0x2d1c5c487e10fb2 0x14145bf462181e6 0x2e64310848514de) (w 0x1b0c3648937136e 0x1f2c3c68ae70976 0x1f842018b970b4a 0x1f643f187d71712))) (q (q (w 0x1f8c5838b4701e6 0x159438e8a368c43 0x149c2a48aa50dde 0x1f7428087e10806) (w 0x1f8c07984f10b46 0x1f5c24887df076a 0x29bc50580f294df 0x2d1e31087d90fce)) (q (w 0x4ec1818a5b0f19 0x145c2b581f90912 0x1bbc49b871d0a26 0x1f7c1da85250a92) (w 0x178c3f084030fc6 0x122c249876b065a 0x168c3ee850109e2 0x24dc59d456b8fc6))))) (q (q (q (q (w 0x2a2437783891306 0x100c1da8a8f0a92 0x14945a48b4294b7 0x1f84201856b14b6) (w 0x168c3ee85010a0a 0x1f8c3d687d109e2 0x1f5c31087df076a 0x15ae0798b470fb2)) (q (w 0x3cc5a385970b89 0x108457d456b8ad6 0x60c19981268c43 0xd143c687cf0302) (w 0x159c1c685d5060e 0x293424183f51676 0x18943d687d1146a 0x1b0c49b89830d9e))) (q (q (w 0x100c25b86c512ba 0xb1a093c2470922 0x114428e838d89c6 0x26dc2a88127075e) (w 0x12dc54486c90a4a 0x29bc28087e10806 0x135c22f84f10b86 0x16943e587d70922)) (q (w 0x3cc3f184750e92 0x9fc16241278ad6 0x13a43e6845314b7 0x13344a6830d05c2) (w 0x15642af8539048e 0x6ac3e98b7508be 0x11d43a486b10f9e 0x10143f0872514df)))) (q (q (q (w 0x2712547c3fd0806 0x1f342ea83071682 0x53c09d85670ed6 0x120c26681e30286) (w 0x13a4276878d149a 0x16943e587d3089e 0x257436189370fc6 0x117c24884b70d8a)) (q (w 0xdec27e8398938b 0x17b43438607007e 0xbf429782050ca2 0x108c2b684810ba2) (w 0x1f443ed85670842 0xfe1db83b50f5a 0x296a1bdc30d1299 0x2b8a1ccc20f15ee))) (q (q (w 0x108629083030a4a 0x14841ccc2e10731 0xfc2e887cd0a4a 0xebc2d287cb0ace) (w 0x108201fc3b50fbe 0x4ec0a787cd0732 0x1f8420a8a6e8733 0x1214565803f0e4a)) (q (w 0x1f7c3c6819b0732 0x25744e283af076a 0x1b1c31e85fb126e 0x12dc36786c30d8a) (w 0xf243a48127151e 0x16943e58b7508ea 0x1f8c3eb87d30922 0xfe079856b08be))))))))) (q (q (q (q (q (q (q (q (w 0x2c3424583ed1699 0x100c25e86c9136e 0x2dd422f85010fc2 0x121a093c4710fa6) (w 0x49c5bf43999272 0x1f9c3eb878d15ce 0x16943e587d9007e 0x49e2b580f30fc6)) (q (w 0x11445bf85c30719 0xed43ef853b0a3a 0x1f2c5ba8127075e 0x1f5c3f187d30b4a) (w 0x1f6401f87e70ad6 0xfe3f18b0701e6 0xfc093c44b14d5 0x154405584ba871b))) (q (q (w 0x1a8c4db86c507ee 0x1ae44c483e507be 0x2d1420183af078a 0x14143f089c30de2) (w 0x12443e984c70a02 0x2e2a055c4f10fce 0x169c3e583c58b1a 0xe3405583e58fba)) (q (w 0x1712055c0f3007e 0x3cc05584218b1a 0x1f643eb838d007e 0xe3609383c48157) (w 0x14143788add1531 0xe343e544818fa6 0x171424087dd0b4e 0xfc0558589024e)))) (q (q (q (w 0x140453240ab81e6 0x1eb43e887dd06be 0x100c2938a88824f 0x12062258576871b) (w 0x49c27ec4d70992 0xed401f85630fa6 0x1f7c22f84910b7e 0x2dcc2e3456b81e6)) (q (w 0x6ac25c858d0d9e 0x1ac42af87cf048e 0x100c20287e10e4a 0x1eb43e8835f07fa) (w 0xd7e079803f0ac6 0xfc328c44b1571 0x1d241af85a70f96 0x117c24880f308ea))) (q (q (w 0x15ae2b587df076a 0x1f9a343c30d14f5 0x15ae05587d90ad6 0x124c2f0832d0ed5) (w 0x49e09386c78916 0x12f227ec7d309f9 0x1f3c0d583391256 0x1f84183832b0806)) (q (w 0x124c57c85e10ed6 0x171c1af82cb0916 0x11d43a484fd024e 0xed42b187d316ea) (w 0x3cc2c4845f0fbe 0x2ac3ec856b007e 0x121c0c0878c824f 0x1bbc4c1893707ee))))) (q (q (q (q (w 0x149c50685490976 0xd7e24883b50806 0xd7c3f0850107c9 0x13c43ef80f3007e) (w 0xf9636584ba86bf 0xfc3f3835f0841 0x14942ef435f81e6 0xce42a483070843)) (q (w 0x1b3c3648685136e 0x1d243e781ab0976 0x13f616582e705ca 0xdd43778adf143d) (w 0x177c29283ed0a92 0x1f7428282990bc2 0x100c27e87cb0b4e 0x13c42e483b50fa6))) (q (q (w 0x3cc01f85890b8a 0x2d5c1838afc89fb 0x1d243e785df0d7a 0xb9c172853d0906) (w 0x15dc3e58375083e 0x1f7426485a70a6a 0x13f43f085010a0e 0x17143ef83b50fa6)) (q (w 0xd7c2c485c90596 0x162436380f3007e 0x3cc01f812706be 0x61201fc0ab0fb2) (w 0xa2c18040ab81f6 0xfe01f87d681e7 0x15ea093c4031631 0x12a21afc58d050a)))) (q (q (q (w 0x162454c85df064a 0x15ae0c1848489fb 0xdd2363c3111601 0xa841a346f18a72) (w 0x1d262cc85c88e4b 0xefe4b3869d077d 0x17d234ec50103cd 0x237425d425f84be)) (q (w 0x172c17380388ed7 0xa5c15083008f5b 0x1f4e365854e8f9b 0x17523edc14f0315) (w 0xdc425447dd8b02 0x96c13085f48fbf 0x13c4123854a8fc3 0xd1a3f3c5c7068a))) (q (q (w 0xb941a349c38366 0x1a3437f8584938b 0x281e1f08a068dff 0x1612532c63d1195) (w 0x10d437f4a6b96ba 0x79c50b4a6f8ba2 0xe8c50d8374951f 0x233436743a38a6e)) (q (w 0x286e35b818a919b 0x15ea56fc14f090e 0x14043d64ae3850e 0x2bde28285c495cf) (w 0x12f257cc2750af1 0x10aa57dc5490d96 0x1b2c2a8443b8876 0x2c0620884ad15fb)))))) (q (q (q (q (q (w 0xbea583c9090601 0x9d4161493b9276 0xfe01f87d4961b 0x17223eac937090d) (w 0x165c2f04b198b2e 0x2d0629e8b749677 0x17125a1c0fb1451 0x1c5456c4b459176)) (q (w 0x17742df8558968f 0x91c1a245dd8a7a 0x10443e984ac9693 0x2d3615085c6895b) (w 0x15e25abcafd0979 0xea42864b5d898e 0x283e507855096bf 0x5a5b9c1450909))) (q (q (w 0x1322071c03701c6 0x2e26105824303c2 0x186a1bdc49106f5 0x89408e8437019a) (w 0x5bc0b6848503e6 0x18c449b83390676 0xc2c36786c30d0a 0xf5c21b88e0819b)) (q (w 0x5bc0b681f3044a 0x186e24f8a84844b 0x2a1618b849f1299 0x12ea5c7c2d91001) (w 0x260c1fc4b978d9e 0x12444968b7c9733 0x2e7626385229737 0x3b25cfc2650485)))) (q (q (q (w 0x2812076c5e70c32 0xb6437b45f78bee 0x1184470461988d2 0x51c0a585f29743) (w 0x92412685ee9747 0xc344eb8b7c8bdf 0x2e9607c846a93af 0x2e9e0a4814d0be1)) (q (w 0x264a561c4931585 0x9340e64993882a 0xb5c2fa4ba98492 0xcc11e81e49757) (w 0x1a4c12c825e847b 0x2eb62498a5084bf 0x90a5c1c4c11705 0x53c3694baf8142))) (q (q (w 0x2ece13482409763 0x12da5dac20b0605 0x17825dbc14f0732 0x85c1224bb98526) (w 0x2ef60c683489777 0x2efe25c89390905 0x148c28f83e31495 0x2f0e4c283f69783)) (q (w 0xc025e2c2e9068d 0xc9c1a34bc7851e 0xbe01780c09793 0x12e06383ad0095) (w 0x15e25e5c5450b79 0x17425e6c2850b1a 0x39417f45b98b72 0xfb428540e58606))))) (q (q (q (q (w 0x26f60a289bc979f 0x1d9a5e8c143030d 0xc1c17d41a5834a 0x2f560e7823697a7) (w 0x8da5ebc9590469 0x7fc478465f8cbe 0xf7c20c48f1940a 0x2f6e070801697b3)) (q (w 0x17225eec21d1399 0x8245704bdf96ea 0x98c2fb8b7c97c3 0x2f8e0ef82c68bef) (w 0xbea5f2c1e509dd 0x19bc17b4be78cde 0x2fa610885228cdf 0x2dba5f5c6e10a2d))) (q (q (w 0x1b2c25f4bed83ce 0xfb425444bf940a 0x2fc62f085df17df 0x152a5f9c2570e51) (w 0x1724278857f15ca 0x182c03d4ae58b96 0x19bc11c4bf58bda 0x2fe61298b7c97ef)) (q (w 0xbdc586c1cf1619 0x2fee4ac85fb0466 0x21c25fec50109d5 0x26d43784bff8a42) (w 0x1dc03c89cc8de3 0x14ec14985de80ef 0x1e41ac8b7480f3 0x29642c485790aee)))) (q (q (q (w 0x148a03cc5890af2 0x27021f1c51f07c6 0x27439149c184aa 0x23c3974c018126) (w 0x1faa601cc010f32 0x217a602c82b0b4e 0x21f2603c7f10b4e 0x302e3fa8c098b4e)) (q (w 0x225a606c4070aa1 0x2bea607c7fd0b4e 0x2f0c25e4afb8806 0x1caa608c4031787) (w 0x304e4138793033e 0x30563cc81410eed 0x5043c14c179016 0x12e260cc8170f4a))) (q (q (w 0x120452c4c1b893e 0x169c40144818af2 0x100c1fb4a59913a 0xf8c2a2851e983b) (w 0x208c04e8792983f 0x80c2f886529843 0x1cf413288309847 0x309e37683f6984b)) (q (w 0x90411f8069161d 0x39618180e5161f 0x150a614c29d0af1 0x30ae2ad855f07d2) (w 0x15ea616c29905fd 0xa446164c2f81ce 0x10142088862985b 0x124424987889863))))))) (q (q (q (q (q (q (w 0xf961f285509867 0x30d63c384690e85 0x30de43b84690ea9 0x30e640784930edd) (w 0x30ee2fa86d70989 0xfda61ec3b507e9 0x7741644c3f876a 0x1de424f88789883)) (q (w 0x16242ef4c439866 0x19d64ae8674988b 0x1502623c31b068d 0x82c5e04c4987da) (w 0x313610585229897 0x26e2574c57f15d1 0x30bc5e349b99886 0x30be29387a2978f))) (q (q (w 0x310e2ef8c490bc1 0x312601880370485 0xb1c1618c4f97b6 0x2cf41f384a898a3) (w 0xea42844c53888a 0x10a62ac5c70b92 0x107200dc3950036 0x106220dc41b06de)) (q (w 0x1bc180441986e6 0x107614b82a11486 0x2ef262bc4030975 0x15cc2654bbd848e) (w 0xe5400e804298b3 0x101405884bd07f2 0x14dc59386f28087 0x177c62985e2872b)))) (q (q (q (w 0x2c9e280855a8de7 0x314e2cb83230bbd 0x2f3462dc5a30f4d 0x110454e87a10992) (w 0x141c59e87970952 0xfb42cb87970abe 0x132662985371702 0x15563cb85551689)) (q (w 0x1e4c0d588cd0971 0x11dc16582eb0e8a 0x1e5c2e285c708be 0x155c3ce848b0b2e) (w 0xfb42aa84c9048e 0x13262cb8b8118a6 0x1e9c2aac5a50f1d 0x31763cb8b40968b))) (q (q (w 0x1e8417085a70f1d 0x165c2e48597153a 0x2d0454c8c5a98bf 0x316e28087a10f2e) (w 0xca43c989cf1585 0x1d9c1ba853d0bbe 0x2cf445d84410f36 0x141c2df879d18b6)) (q (w 0x117c26487910f2e 0xa642e344c998be 0x22ec62e8558939f 0x316e2648c5f0f2e) (w 0x179262ec5a30f41 0x316c5a08597139e 0x13263cb8c5f0992 0xdd22f2c3b5090d))))) (q (q (q (q (w 0x14043d049cf882e 0x170e2e18b5e9683 0x19b411a805505f5 0x14525afc1ff11ae) (w 0x12443cd4c5b83fe 0xea41ce88d298bf 0x318e146896898c3 0x1cc63183810d35)) (q (w 0xe04214869a98c7 0x1cc631857d18cb 0x109c5314c63898e 0xf8c1bf837514c7) (w 0x318e263879718c6 0xb12633c4c714c5 0xe41418c699852 0x14e450e84590a1a))) (q (q (w 0x1e5c1068c6706ea 0x131c63185230b7a 0x131c6328a1c88b3 0x163422cc37f08b2) (w 0x3196263807898c7 0x11642638c630901 0x14e4281837488b3 0x14341b78bca98c7)) (q (w 0x28ac2c6859118c6 0x16f45f282830af2 0x1e5c0058073041a 0x28ae22c88d3098e) (w 0x84407481e10d35 0x16345e685770af2 0x1a6c0f082109797 0x15dc2bc80e9050a)))) (q (q (q (w 0x38c162896897cb 0xa5c14e8797143a 0x13bc5158bcb17ca 0x1af2071c4c708b2) (w 0x122c2f14a2b92b2 0x15e414189689797 0x2f962638c650b22 0x147c5f283e30a89)) (q (w 0x318a2a2c4c701c6 0x234c3cb854514c6 0x131c071851f08b2 0x1c6038816281c7) (w 0xb0a22cc9270ba9 0xed4452454585ca 0x298e14b82c2924f 0x994391841107c9))) (q (q (w 0x25e41a287a5048e 0x90c035823e87cb 0x2161f8808480d7 0x8d41fb8aaf0f45) (w 0x1e646018405120a 0x2d021f8c78d0e46 0x1e363c789690b4e 0x2f963d080e30f4d)) (q (w 0x2742633c59f0b3a 0x110c37849d1835a 0x110e2e58c2b0b8e 0xd1a055c18f0155) (w 0x1e72378c2ef063a 0x6b64838723035a 0x1fc2483c9f50a9d 0xdd24fac7fd0806)))))) (q (q (q (q (q (w 0x3c409c4c6b8b32 0x31be04e87f098db 0x3ac13a857f0549 0x25740b682f90baa) (w 0x31c6188862d127a 0xdd2639c4030979 0x69c4974c758b36 0xbb4636492f8616)) (q (w 0xd6c2664c7788ee 0x6b60d68c12899b 0x6a503c357140d 0x6c4378401b83de) (w 0x304e0878c408de3 0x274a463c46f118d 0x135437f49d386a2 0xefe1a783be8dff))) (q (q (w 0x2a12611c1bf1845 0xda448c4a85834e 0x29400580a686d3 0x147c0398a4a814b) (w 0x128c46340a78a3a 0x24661478bc6918f 0xda24f0c31113c1 0x6ac30c436986de)) (q (w 0x292e0078b888c33 0x332582c3591609 0x6543c440cd828a 0xc5c4e34b89910e) (w 0x310629b87fc978f 0x12e263cc22911c1 0xca41a24c7b9252 0x1d0263fc2dd18fb)))) (q (q (q (w 0x1dda640c869080a 0x85a641c721080a 0xd12642c23f00d6 0xb841624c8785ba) (w 0x322e14982c49913 0x3152646c031058d 0x32461638c8f83be 0x1432649c06f161d)) (q (w 0x5a530c4eb14c2 0x100c3ce4c95821a 0x1ce0398210992f 0x16f228fc51f0a3a) (w 0x13fa039c97b00e6 0x14042e344b38966 0x1ccc203885a9933 0x327614082c29937))) (q (q (w 0x171c64fc2970589 0x328e1da85189943 0xc02652c0df02b9 0x1c2c1804ca781be) (w 0x32a618d89b10e17 0x30a2655c10b0589 0x1b8c28c4cad8516 0x1cf420388648dc7)) (q (w 0x22ac2c088a6995f 0x1e1c24a88769963 0x19de30b86769967 0x1494293896f0ff5) (w 0x39610580e4996b 0x32a265bc0f90be5 0x17a45024ca984fe 0x9fc18245e99406))))) (q (q (q (q (w 0x32e60508244860b 0xb1265dc28b05fd 0xdc1624cbd821a 0x296a65fc28b16b6) (w 0xc1c17f4cc1806e 0xe0c073845c9987 0x19ec1c084ec81cf 0x331e4db8a5c998b)) (q (w 0x3232664c5230a81 0x7741224c8d8066 0xa261448cbc9997 0xb0a666c2570e45) (w 0x1bbc5024ccf83be 0x121457485d499a3 0x334e2cf87a095d3 0x1f7625c89250fb9))) (q (q (w 0x172a66ac0e30f45 0xa7454e4a95952a 0x335e28084510b96 0xcda5f3cbe70469) (w 0x13646064337929e 0x53c31c8acf136e 0x253e048840711f6 0x171a66cc2990589)) (q (w 0x1fe266dc5df0aae 0x1de266ec7ff0b46 0x61c47d8cdf8282 0x7fc5f5890299c3) (w 0x144c370823697d7 0x336e66d83448dc3 0x336a671c5010071 0x171a66dc3290b2e)))) (q (q (q (w 0xed44354ce58b12 0x53c66f4ce790b6 0x33a61da8a2899bf 0x336a675c31f05fd) (w 0x7e411f4cdb85d6 0x33be035894699db 0x33742d285a71131 0x168c2d287f899bb)) (q (w 0x33ce2d287f299e3 0x220c67ac5a50fe9 0x22b42d2880099ef 0x16742d087fe99f3) (w 0x16744424cf999f2 0x1d9a67ec88319f7 0x219267fc145029e 0x21da680c7f10b4a))) (q (q (w 0x1dba681c8750b3a 0x30fc3f84d058286 0x66c3994d078ff6 0x23dc47d4d09832e) (w 0xca41a34d0b846a 0x8d449883f69a1b 0x343e0478d0a9263 0x1e9c688c1ff033e)) (q (w 0x2372689c8a10e7a 0x2f7246ecc57013a 0x15e11b823300ae 0xcea68ac2850d15) (w 0x66419c4d1784aa 0x7c427f4d19859e 0x42400b41f189b6 0x329c00b44db820a)))))))) (q (q (q (q (q (q (q (w 0xb1401b82a1083a 0x346e14b829d0586 0x22142ce8a5f1105 0x7fc440887f19ae) (w 0x6644d6823904aa 0x216c3ce8757013a 0x1f644138cab08ae 0x3d416181cf0e26)) (q (w 0x203c14e8297058a 0x347632e88411a36 0x26b268fc09d10b5 0x1e7442d8d21813a) (w 0xd1c1a2818d048e 0x73c3ec82a11a3a 0xa5c16280f50586 0x2743ed4d1d853a))) (q (q (w 0x257c42d879d10d6 0x3d468d880f1a3a 0xa7414b8841058a 0x163444247d98fb2) (w 0x1fd42d285a11106 0x20c25347d98fb2 0x268a3edc17b02f2 0x1c0268ec253011e)) (q (w 0x9ee13d85850cca 0x175425c857f16e1 0x280445b882e8b0b 0x1c0613780c48ccb) (w 0x287245bc2650691 0x15ea500c35b06b2 0x24ec2434d238516 0x53c04781869a4b)))) (q (q (q (w 0x343e0ff8d0e9a4f 0x1a32694c6851611 0xb645844d2b892e 0x126c24b86929a5b) (w 0x34c621a86fe9a5f 0x299a57cc57f15f1 0x126c6954a6788ca 0x19be33782329a57)) (q (w 0x12f261dc5811875 0x103620685490726 0x1a322dcc5b9096d 0x100c1de4d3388c2) (w 0x1034248849b092e 0x26dc4948a03140a 0x19fc340868312ba 0x6121dec5270676))) (q (q (w 0x7e417e440d81ea 0x34de3f086989a6b 0x902299c3d90a65 0x124425d4d39841a) (w 0x17cc34c837c9a77 0x34fe2db8c7a9a7b 0x35062ea89c70e32 0x24a42e98a671621)) (q (w 0x350e33f868312ba 0x35042d885af0ded 0x1bde0a585e68b63 0xcea298c6070a61) (w 0xdd2303c5d71412 0x98c6064a09808e 0x7e412382409a83 0x157433a86349a8b))))) (q (q (q (q (w 0x35261c789d29a8f 0x1bfa510c1f91441 0x12e41e5842f071e 0x293424285d50976) (w 0x22f44c4895d0d86 0x2ba21e5c4910c6a 0x90a574c95d1312 0xba451c4d4b8112)) (q (w 0x315a6a7c3271a9b 0x354e45e8d518d86 0xbec6aac93f0315 0x356617585c89aaf) (w 0x104469d4d5b8b1a 0x357607f85e69a77 0x105c23b858b06e9 0x1a226afc3a1082a))) (q (q (w 0x32400f8d61871e 0x17541eb804f0872 0x61c0c284b90976 0x24a4388816f02da) (w 0x19cc336862f12be 0xc440a0849f05f2 0x53c2488af48873 0xa4c14889789ac7)) (q (w 0x12ec2928bca9acb 0x1a0c4db89290a9e 0xe9c2af4bcb8d02 0xb41d543a7875a) (w 0xa6414f8133025e 0x359e35b8a3c8757 0xcc0f44d699596 0x19b415982f89ad7)))) (q (q (q (w 0x35be2498b729adb 0x17826b8c537164d 0xaa417c4d738b12 0x1a142fd8d758672) (w 0x15726bbcc570d9e 0xac417b4a7f94fe 0x27447142b18466 0x235c33682b09af3)) (q (w 0xaa4156866e8563 0xc34158867d121a 0x26d41f683748563 0x155c01c466f8aba) (w 0x6226bdc4c700e6 0x276c2e94d7d8556 0x51c37b49db98b6 0x357607e8d5c8def))) (q (q (w 0x19c415a865b0471 0x272a6abc2fb1aae 0x7ec0fe81d303a2 0x360617583469aff) (w 0xdd26c1c4910ba9 0x31ec3724d858a7a 0x362612382369b0f 0x362e04c80950be1)) (q (w 0x153c2a5839109fd 0x15721c8c2230452 0x11043374d8d8a6e 0x94c04783368cdf) (w 0x364647b82349b1f 0x364e248814f15d1 0x364a695cd2b1751 0x2aea6cac14f0cce)))))) (q (q (q (q (q (w 0xef428b4d97876a 0x1c740ff852716be 0xc3412a833b0cfa 0x273e20a89ce877b) (w 0x34c253fc52514fd 0x25742eb85d507aa 0x2e6c1bd867f071e 0x2d7e248830d0676)) (q (w 0x25744948a7f0bad 0x198253fc67f0d06 0x366617d82f701aa 0x175420083ff1a61) (w 0x232a698c4bb0972 0x1ac6274d9b81ea 0x313e0ef8be30586 0xbe26cec29718a9))) (q (q (w 0x22f433688cb11f2 0x23e60a7833b0cfa 0x367e14e82990bbd 0x3142136c26d0679) (w 0xea459e4c5180d6 0x36863248ce51ae6 0x15426d1c41713f1 0x105c2af4da58806)) (q (w 0x368c59f4da78a06 0x368e4f98518967f 0x36a614982990585 0x27c26d5c09d11f5) (w 0x3d416349f1876a 0x36be0c48dad839e 0xb025f3c1ff17cd 0x156a160c2930756)))) (q (q (q (w 0x8ac5fa43ab8886 0x3dc07c83dd00a2 0x29240b782fb0bae 0x18f431885fb12ba) (w 0x50418886cf0d8a 0x1404133871280a3 0x198c13e422b85ca 0x22c4248887684fb)) (q (w 0x216042817c87bb 0x8d2221c25313c9 0x31422adc33b13ba 0x2cda331c00f03ba) (w 0xddc27649dd8412 0x62447b823893cb 0x2cde2f88ba891ef 0x5b42c1804f01d9))) (q (q (w 0x18b418b89c702de 0x1612027ca310cfe 0x22f4361863512ba 0x8c4121803e81db) (w 0x8c61238089039e 0x3560e080d504f9 0x248a13ec6770631 0x131c1f14583811e)) (q (w 0x161618b877687c7 0x315c22f898d0b95 0x82c65c46778972 0x218c280885e97eb) (w 0x32e624f876698a3 0x17222c1c2530b05 0x15cc2754db1852e 0x263427644eb9932))))) (q (q (q (q (w 0x1fe428087fc9b67 0x1cbc201873a9b6b 0xebc5ce4c319862 0x288e0a18a229b6f) (w 0x2f32275c50109d5 0x4b41524db9898e 0x102c344412d8b92 0x5d40b883009b77)) (q (w 0x124420288589b7b 0x26826dfc4b9097a 0x1e3a6e0c00f03ca 0x2e3c3a54c6f98de) (w 0xb4c3a74b8f93aa 0x73c4f242d393aa 0x12d616584b493ab 0x17224f2c09d0311))) (q (q (w 0x37162cb8dc385da 0x2cf41ba853d0bc5 0x372615682369b8f 0x1a144ac8dcb937e) (w 0x23c1298d3b0d9e 0x4042f5861e9b9b 0x22a429b88a28203 0x1cec29b87388c3f)) (q (w 0x37465d38ba89b9f 0x374e1918d1b0bbd 0x36ea511c4931445 0x12ec0a6846108ca) (w 0x22f449481870972 0x19f434180ff01fa 0x23e04784431a3a 0x238a385c70b05fd)))) (q (q (q (w 0x18e26ddc2530126 0x2f2c4794adb95b6 0x2a4a6eac2550806 0x2a4425e4a9384aa) (w 0x1a0c4db89290aa2 0x954201833b0d02 0x375e3658c569523 0x1b2c52e4dd99526)) (q (w 0x2bf462b46cb98ae 0xabc0c24afd8806 0x1ddc18b89c701da 0x21a43cc87f11046) (w 0x37342d38c509bb7 0x1e643f888230e5e 0x1cc2628c85910d2 0x20926e6c7410922))) (q (q (w 0x50c6ed4ddd8922 0x376e42c87990eee 0x3b26efc25515f9 0x2f444558de1862e) (w 0x21cc3d28783013a 0x354c5e84de39bbe 0x20946108771105e 0x1eaa6a9cde30f26)) (q (w 0xad411b4c5f98be 0x24b26f1c67d11ae 0xc5c455492d880a 0x50c4394de58f06) (w 0x24ac4794de78f06 0x1cda6f5cc571bd3 0x14046f6c7270b4e 0x1b0c25d8c31080a))))))) (q (q (q (q (q (q (w 0xc845a84def917a 0x37c60c3813b16a3 0x1e343d24def9bde 0x13c46018ddf1bde) (w 0x37c2628c03f18a2 0x7e411a865d12be 0x373462f82531486 0x11d42e48c0318a2)) (q (w 0x314601f818d123a 0x1fac2d2858d1061 0xbb423a85c918a2 0x26fc6be823698a3) (w 0x94c34289590c7a 0x1f64142812c9afb 0x1694441832105da 0x4b60dc8c510fea))) (q (q (w 0xbb42e4857f1bb5 0x9542f44c5188ea 0x38c3d287a30806 0x16943d087a714f6) (w 0x1e3c3b383170b4e 0xe0c22e4ddb8f56 0x3408280e69bbf 0x10743e680e782ba)) (q (w 0x13c46a985070a02 0xbb423a891d0b92 0x21fa3e6c9b918a2 0x21f44418c519b72) (w 0x26242d385a5147a 0x26e443581870c6a 0x1fd43bd89ab013a 0x6bc3e6879d10b6)))) (q (q (q (w 0x4b601f818d025a 0x1cbc24882d1011d 0x219c41b87b910ba 0x21a43cc87f11046) (w 0x168439f408f90b2 0x1f326a9c4050f9b 0x354c25d86cf1afa 0x341c0fc8db69aa7)) (q (w 0x25644c1823507ee 0x167436786c30ffe 0x101412984bb1202 0x354c39387f31002) (w 0x1fca6dbcc0312d2 0x37c643b8def8b42 0x16844014df38922 0x36dc6f98df59162))) (q (q (w 0x6344bb808f12e6 0x3fc1ff8688811f 0x62425d813d027e 0x119445e8929030e) (w 0x4f633e868308c2 0x61404c80fd009d 0x28c433e88bd030e 0x1ee43bb82d10286)) (q (w 0x1fc44118867106e 0x13e42c88690f32 0xb4430d813d1461 0x21b43dd883b0ef2) (w 0x1b0c698413d90ee 0x169431a88bd12ba 0x214c3c3831717a2 0x27409e85a1013a))))) (q (q (q (q (w 0x119618b85b0827b 0x4f609e876d1002 0x92412683ff1741 0x1a2653384bb0972) (w 0x22f433e86c3067a 0x200c3c482d117a2 0x224c3e488b110f2 0x4f604e813d10ae)) (q (w 0x1eac3d484650ecd 0x26e40278973027a 0x23c0d78977009f 0xfc0c68111025a) (w 0x4b62c48a9c811f 0x4f62028d7d172d 0x169439b812d0e79 0x7b413e412d8b4e))) (q (q (w 0xcec11a8237043a 0x1b3c3428959137e 0x1c9c20282530976 0x9f25cbc7f70f5e) (w 0x11d46e24ba1843a 0x2e5a6dbc08f1a63 0x5942e682f11aa6 0x110a5cbc03f12e6)) (q (w 0x1e3c3d48723125a 0x25546018b970f26 0x21b41e0492d807e 0xed42d0861e8783) (w 0xf3421983890782 0xfe425e8a93069e 0x1a9c36786f907ee 0x14942e684051afa)))) (q (q (q (w 0x10ce24585e30f9a 0x1be46838a931881 0x2e825cbc5250d4e 0x26fc19d823505ae) (w 0x2e5c5d0c68512b2 0x1fcc400840504a6 0x10cc3fb87af0e4e 0x25cc24585e30b9a)) (q (w 0xc944aa892d12d2 0x6340dc8c0302ca 0x23c6db803f05e2 0x23b6476867c8867) (w 0xc946db88850886 0x24c12981b90f3a 0x209c42d87f50e66 0x23c01f818d0866))) (q (q (w 0xaac4ac80568867 0x237436780fd01fe 0x2b6a02bc4030976 0x5ac2f181870a4a) (w 0xb3419d80570916 0x100c04e8dd51796 0x124c6b3405784aa 0x21cc44f809d030e)) (q (w 0x24b63c187a51bce 0x229a56dcd6717a1 0x20c25cbc7fd0b4a 0x37244794bcb8b4a) (w 0x23b419e4c4184aa 0x127424c869291db 0x1f1c02b87868933 0x375416888531122)))))) (q (q (q (q (q (w 0x2f4445e85ba80af 0x15c3f9876d1002 0x15e04e840304aa 0x22f447686c30d11) (w 0x22a40c3849305a2 0x379c43987c3111a 0x2743c187fd1096 0x177c20a89e6893b)) (q (w 0x16ee29b8d8d0bc6 0x8d2344c5a10f0d 0x16ec2ef824715da 0x196c51e88a30c3e) (w 0x2f4431a86391312 0x168404e88770926 0x177a2ddc03f0d12 0x279e29b861f8b22))) (q (q (w 0x1ffc4c48a3d0ff6 0x124c5e8859d0c6a 0x16ec3f9876d1002 0xfc04e8057093a) (w 0x2ffa02bc97312d2 0xebc23f85250a22 0x61c60e8a9318ae 0x22f44c189b71252)) (q (w 0x19f4340868303f2 0x27412a833b11c6 0x61c1688b02893b 0x16ee3fe8de71152) (w 0x25dc02bc32300ad 0x10cc0d78d3112aa 0x32aa047c18d011e 0x10ac22e443384fe)))) (q (q (q (w 0x131c63444e589ca 0x2c0e0ac801691c7 0xb7c2194bff82b6 0x2e861298ba09a0f) (w 0x23a6a9cc670f45 0xa2c5b0408f9a0e 0x20c409d80f296c3 0x1b3c31e859d030e)) (q (w 0x36de31e8bd09acf 0x2d862ce8b6110c9 0x2a526e4c59d0f4d 0x17d440984990a02) (w 0x268c0e881d50596 0x204440387b1135a 0x2a5626487a483a3 0x7b44b24dd584aa))) (q (q (w 0xcec19e82370626 0x19da189c65d0d06 0x19de45e86c301da 0x37ce42f8d5f10c9) (w 0x8dc0c482cb1b59 0x1a144ac863d137e 0x1ca420288d90d9e 0x634542876f035e)) (q (w 0x2e843674a85813a 0x6e4202816511b2 0x20443d8818d0e52 0x1a742e54dad813a) (w 0xb141618acd0256 0xe945ec412b85ce 0x37de29b85211b1a 0x4f42488dc51039))))) (q (q (q (q (w 0x36c41624df9901a 0x37ee08582e71b63 0x202c23a8df90fd2 0x12ec2db88cc9bf3) (w 0x23360c68491150a 0x16cc4778551102d 0xed4245845d102a 0x12ec40c8377075e)) (q (w 0x1be42ce83f907ee 0x2e8422f86a70d9e 0x42c466881d1b5a 0x37e440d85a10fd2) (w 0x20343948253080a 0x6343d888111016 0x23360dc81651806 0x23be32d867d1b95))) (q (q (w 0x23f41298639117a 0x300c3f888590e5e 0x21cc186849c950b 0xad46c74ba190f2) (w 0x21e41868583055e 0x23bc40145838fe6 0x36ac5cd8639117a 0x160e20282530b06)) (q (w 0xc341e548ef9b8a 0x199448187388797 0xf2c3a0812d18ca 0x169c2d287370e7a) (w 0x53c6d586390cb6 0x23bc39387310e5a 0x11d42d58c03150a 0x4b601f84751bf6)))) (q (q (q (w 0x1cbc22188bf11f9 0x300c3f8886710b2 0xf0623083c08887 0xfdc53388d9079a) (w 0x4f46be86a70d9e 0x101443b87f31076 0x6c301860a827b 0x8dc25d83db00fa)) (q (w 0x196c36180b1015e 0x22f40fe81fb0c22 0x36ac68586d30c72 0x160c2e6813d029e) (w 0x1c9a00dc253080a 0x110c00d813d8f9a 0xb2c163401b9806 0x8dc4df8443839e))) (q (w 0x18e445e865b0cfa 0x1cbc47e82530b07 0x2362301cc0310b2 0x126c4948d430b5e) (w 0x1a0c0fd81ff092e 0x2fe44e885470b62 0x101443c8ba1061a 0xfdc83b10da)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(13,337590350843382225532459573229868628017176),(20,128450951049373550557331463),(23,62871485144761566481203340),(28,1044962122311057582),(31,1425454),(33,3925385817382702699704222881551757502893400078),(37,70427603630808318149271692),(39,5111781296414861154410959290499096),(40,480499473145944359174848778923432426545168),(43,344406965286544745905353536405043986161696),(47,128451098641342737766514699),(53,96768768655499),(56,111612913737874),(57,8966180598543021457582),(59,2028404380540865417948601748922374),(60,1139547611231772898),(66,586850076478031976435410927754),(71,864793944470593689),(82,11678122127),(83,129758144512204),(85,10551785325185745502233),(102,58654213782778251633642296189116481565),(106,34456821090471478885957638),(109,127242468005662085500534803),(113,133606435250206),(114,8670843516337842946223),(115,69521204522086717856096394),(118,710652844971044110869247524896),(121,1094478076094898330),(128,163424406938721689829441093638),(131,828762948495417479),(140,47525417885100442990887960881211252750),(147,111225787599529900205940815),(149,75264524425910794151272601),(150,41376116022298788061864165984593772575),(158,136351656837136),(175,12483526811),(176,2629943),(210,702614870398582801),(214,12886081569),(230,1819509227992186914),(232,144816906508387913957518596590530243704629298012132375110258704398),(236,10847144912193109426215),(237,10847144912192706764806),(248,1621361843598065703),(253,2810058607799163311420423813546815016713461774),(256,1504253408134668358),(257,10994520702001000833034),(258,10994736874783114616842),(259,10994736881380184383498),(274,212523165492200682788326650029407069528578917757329434),(277,75264524651099022461124785),(280,3288653839),(286,100067437764751),(303,2028448957264014187378789499289617),(310,8194885798074113179568266415456288),(317,36272091640008663909163026),(318,307039355139028683867243692060),(324,102816686727315),(344,37781330205429361757511722),(352,57128534202857056627769488),(361,1116998270905163831),(386,102816619511962),(393,4772522824638343840398824986836989585221943310),(411,19647258430254539801411598),(415,8523265060698026549423),(431,136905506832571),(435,14794739153262386675778),(436,9335142504913780211913),(445,309514329630174497402702397472),(446,1468229558448218118),(449,126457260597382),(454,309519165923820841466545766479),(456,911232676665532739478851264552),(458,139104396075228),(460,1589821252104175642),(461,132506990485703),(464,1121528813870252208),(465,9335137998014409965762),(466,132506990485680),(467,132504641470601),(469,76171514199765411928932528),(478,20771479611373918284407259527203119136),(479,262473514573395310948597170186),(480,20605488346416716349614915931322466332),(481,15705145547),(482,136905506881719),(483,15705137290),(485,390664928846842927453434419242820060839962),(494,1135043453593067613),(497,1094503917571121322),(498,3914970574576588225931615683215390),(504,6775072594736872621048468771045406),(518,1288112508703596570),(524,117112015749264),(525,16107839632),(526,16443203723),(528,139104597016685),(530,1522279351851835410),(533,133055135768722),(537,102816686727321),(540,20771215915279992755492794126762762269),(541,133055471313042),(545,100615380738087),(548,29319845722916825407553565),(550,977397129965658290),(556,37783211944482009084559392),(562,37783396411922745173213213),(571,1121515617918664857),(576,136905574211810),(588,123314123386407213708361757),(590,279803768244499927495080149023),(592,1085473625417711761),(597,16913244316),(598,34156139337730741036646417),(600,1630361895557636173),(601,297137347494842340576483147810),(602,1441253597462929440),(607,2535581007247682056356713288040480),(609,194620672491619),(610,194621209362531),(612,139104932995102),(613,16242229475),(614,16242262243),(621,106662896787594),(626,599233407466485261333368586386),(629,75264598474125005106340006),(636,1715924790516842528),(637,13577348635934797078569),(638,76473745663678468708729019),(639,13282196222757367775272),(645,9150670557827942711496),(655,1062978719843827886),(664,277331515939669825595971534882),(665,2515288693821595332952751874785324),(666,139104530219221),(674,1121502422369714342),(682,12214755358),(685,6491118845475226862268143154495502),(693,104575478007447634317598735),(705,5821504687639524389330273276403726),(706,702630266581557309),(707,1675407239156768852),(709,9187573055923462799573),(724,1837534626316075062),(728,37783396411922745173442592),(732,7708187196958688130282974519984208),(733,41210936098294595000126596284309299214),(734,1094504467595583690),(737,131957033476281),(750,76473745654662473696542925),(754,12765628834750780792858),(755,14351864145614343323654),(756,37783101309053563100954672),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123796898765725730),(760,14942159955973048975366),(761,15089733908562725388294),(762,1842027226129039394),(763,309519165923712737481087778833),(764,15828423408012115968032),(765,3547451),(766,309519165923766794971811274812),(767,1769969632091111458),(769,30409133121576548986538194433256718367),(770,3318025),(771,7708108003858232444792497196466208),(772,3219725),(774,3318029),(775,3350797),(776,3481873),(777,3514641),(778,3547409),(779,1805998429110075426),(780,4464548965583463874585),(781,37782510927659966457446429),(782,3350805),(783,139104530301116),(784,2332724719933924086383570313297926),(785,3449113),(786,3547417),(789,560806112327559904653583697038207839625245),(790,3416349),(791,3514653),(792,3547421),(793,3023135),(797,1292559484488826894),(798,3547423),(799,14499591248083033849922),(800,1819520227806593078),(801,3187043),(802,3187015),(803,3186983),(804,1139547611231617208),(805,3219811),(807,3350823),(808,136905506889911),(810,3350827),(811,750248187656341085507639566350),(813,3481903),(815,34155991687194967395319822),(816,34458075451054093767082002),(817,828762948562706567),(818,8855301942176215605295),(819,1414228693312036890),(820,3547447),(822,3383611),(823,8892326058356624605360),(826,1878131345130750012),(827,47691166132553731076765253620122222624),(828,3350845),(829,15705358563),(834,3547457),(835,5050916748228279694518374927654944),(836,136349911277596),(837,139104530219186),(838,14942313105852063088706),(839,124804368777350),(840,80273610948643),(841,15052993570294320398402),(842,80273610948709),(845,80273610948638),(846,9187564044322335940742),(847,3023183),(849,3481935),(850,3514703),(853,3187027),(855,1035908187906162790),(856,1085495067505336465),(858,2842945),(859,2842911),(861,3514715),(863,37783211944482009621430304),(864,1089951383434608754),(867,940939013525403965817992208413),(869,34156139369260889183739936),(870,1080944184179867760),(872,702641815480746012),(873,3579064710499651502097),(874,139104530219191),(879,2974017),(880,267427390867211961919565250574),(881,1562807901146923050),(884,1139544312159985847),(886,2842959),(888,1121502422637977753),(889,9335115465721481019580),(890,1292566082363998234),(891,117570471193471488694116358),(893,3416435),(895,36272091640008665385730114),(896,594274090083935931278956806284),(897,11585118278274758623261),(898,111526764432600378628030481),(899,1085489020191482032),(900,14020088512500382638172),(901,1053945679448522926),(902,109411771653769707727052827),(903,34156139261156903793066016),(905,1035929081647349934),(906,1562766664964194318),(910,3383659),(914,134703127920800),(932,136903694917816),(949,29319845686869884500361230),(966,132506789003294),(982,75264192600716640590872729),(987,101167351906343),(998,136349105971216),(1001,1589832798117167152),(1002,1860037229746405402),(1004,16443097184),(1005,623985859804967667872587481233),(1006,309521584070576447957808676896),(1007,121509726724252),(1008,15089945614032249954338),(1011,911199133549191299056666550380),(1113,783705507583754289),(1114,13429788191944845393964),(1115,869298093920878737),(1116,12322934001327489499206),(1117,121510599205058),(1118,3383583),(1119,2629919),(1120,1445673074652561430),(1121,1117019159009239136),(1122,1117019161626460249),(1123,1139544310682984601),(1124,1117024659184681049),(1125,10551947470165694996502),(1126,31905244825687199535982109849144385567),(1127,1292568830941724704),(1128,103366643826715),(1129,1094503917638443206),(1130,119310703411353),(1131,3383599),(1132,12986944725439260139551),(1133,29319698112917294823981078),(1134,279803768724178316658479456278),(1135,8855473062466563088465),(1136,247613398103517356856353030178),(1137,8966176092741149540502),(1138,100615380738099),(1139,96218408665131),(1140,1058448728514674830),(1141,103366643630123),(1142,3813556014708317592197497857761294),(1144,309519165923712734181814820878),(1145,11806425149669892284448),(1146,1080949679992873053),(1147,14206428078128464511811598),(1148,3732416480631746550397719739105311),(1149,10551947470165694996494),(1150,86441775180659589822799886),(1151,15436529785),(1152,16644882614),(1153,11142315338119512449038),(1154,91280762353385084899541006),(1155,111230510447942460804562992),(1156,8965991420966902775942),(1157,129207850967130),(1158,11806479192865622130736),(1159,109962371203209),(1160,1364608281359892494),(1161,10551974489564368805902),(1162,2629947),(1163,309514328670813196232205615135),(1164,1099011912359174291),(1165,1044962122311065775),(1166,136904768422041),(1167,1139547611231568050),(1168,1139543212648317130),(1169,19647258394216945615552526),(1170,3121505),(1171,9298212923638247186507),(1172,3514721),(1173,2892097),(1174,594281946773318595245561471008),(1175,29319845686888028321480733),(1176,24181431311148993462222862),(1177,1292586425543950368),(1178,3121473),(1179,3383643),(1180,2892123),(1181,1562782060006162458),(1182,3416379),(1183,2580767),(1184,3121499),(1185,864771402066083904),(1186,80273610948704),(1187,837749804301860922),(1188,1053874751552184350),(1189,1040432131049119914),(1190,29319845722916825407553568),(1191,2292167328366708793777896890294289),(1192,12953452704),(1193,12214804558),(1194,16644489294),(1195,819735405792378934),(1196,3547439),(1197,1040432131183337622),(1198,3416445),(1199,3514655),(1200,136905573728409),(1201,1139547611231428761),(1202,297135834677153674679864803352),(1203,14315123807345938333762),(1204,16644489246),(1205,103366643826827),(1206,1058448728581857446),(1207,1062978718233223343),(1208,136355683762240),(1209,136352328237120),(1210,16643784759),(1211,16644489312),(1212,1085473625686343855),(1213,1094504467595583658),(1214,19647258394225192422604814),(1215,1040432131049119886),(1216,8892371081157080899726),(1217,3383631),(1218,2892111),(1219,29319698112943135964528654),(1220,3416411),(1221,1094503917571162290),(1222,9298280537558256320614),(1223,2744607),(1224,24181431293125797785845774),(1225,1139543210634641553),(1226,74957828291419567651356696),(1227,1044962120432017583),(1228,1040432130981970062),(1229,1134992872366907451),(1230,8486340029205837258813),(1231,8929061886975671803965),(1232,15503745190),(1233,19647110820264355939139598),(1234,2028466290842674116885172300431366),(1235,783706608773414958),(1236,80273610948686),(1237,85768349671451),(1238,14508844000472858901004302),(1239,1117025214578606256),(1240,106115422937258),(1241,842274297670213779),(1242,132505715417264),(1243,3481969),(1244,16912711773),(1245,11585037196439035699226),(1246,94905289007702009469853725),(1247,11806208971939372072977),(1248,34156139369243293977493518),(1249,869298094524833937),(1250,1121502422705299616),(1251,37783211921949166198521888),(1252,1855518784631537696),(1253,16616688732438838669006218255830958086),(1254,247607956756593337525648572422),(1255,1085484072456175761),(1257,34458075586179676921987090),(1258,127558851551271),(1259,37781330205425513064038426),(1260,9150422825756194070571),(1261,63145672633752686771464434882573721647),(1262,846779546028187787),(1263,14020088509750529450013),(1264,4612203982417885093917),(1265,129207784136843),(1266,10551893420373096783894),(1267,1139544312562671804),(1268,3481963),(1269,16980476124),(1270,139104597278913),(1271,11585073225236054728730),(1272,109411771653779054783848495),(1273,3416427),(1274,1080963972637270070),(1275,139102985756733),(1276,1085497268072218825),(1277,1139544860908855483),(1278,1657454966879428688),(1279,1080959577744744497),(1280,1990851),(1281,14020088508102268911676),(1282,13577366650333239574576),(1283,121510599155912),(1284,7822338328239730204809),(1285,16712007896),(1286,874060931337305936670510252112),(1287,111230362855973273595412528),(1288,136903694032953),(1289,9187577558973267247304),(1290,1058442130840731787),(1291,1094477526070509718),(1292,1094477526070542490),(1293,1562766114872803342),(1294,16309305554),(1295,133605831188693),(1296,869290945081884715),(1297,29319808829410534100279318),(1298,1094498968359362743),(1299,101167351906451),(1300,27808651491856696322809878),(1301,2842927),(1302,1099011915513651410),(1303,1139547611298758872),(1304,11806479192865420607517),(1305,138554371817693),(1306,34155733486843123370377230),(1307,13356005721448725102666),(1308,869298094524833945),(1309,9297978704020017471542),(1310,104576031414278396255133725),(1311,9298244509318241820880),(1312,32342381650910976496230442),(1313,16443203754),(1314,29319698112917294823981070),(1315,24181431311140196295327758),(1316,10551803340134145040406),(1317,68613440138143526198296711),(1318,12765709902292852490266),(1319,1562802403186245664),(1320,29319845736440270149648410),(1321,1099011914909311159),(1322,29319698112943136233275424),(1323,102815746965565),(1324,138553901629564),(1325,102816686727318),(1326,13577312604388730871887),(1327,133606435250386),(1328,1117024664487215270),(1329,134702523932838),(1330,15975290227836303171606),(1331,12987052816778052313120),(1332,12987052816778924392473),(1333,297140974715023048830106271778),(1334,1873550777474809888),(1335,517249969341432039186687935647780430217282),(1336,1950076232918056982),(1337,869297544769020057),(1338,98832748210268439733944326),(1339,1139516820946133145),(1340,100957333674368742474727496),(1341,5050916748228279694518374927663136),(1342,309517654397557380915957006361),(1343,794830349495662835124685733920),(1344,1589839395724034140),(1345,1139516821147566234),(1347,23879015370781403396653070),(1348,34156139369260889183813712),(1349,1878069771338743868),(1350,1508768004824694864),(1351,73450729886136376067539078),(1352,5050775587399456383787711003484192),(1353,111225344855148633803726895),(1354,139104931938334),(1355,1562802403186180128),(1356,1139547611231781084),(1357,9187573055373639876808),(1358,1121530463808970968),(1359,950360688727310483),(1360,136905506881720),(1361,136905506963639),(1362,37783212016548400826384464),(1363,134156727894201),(1364,37783396483989137116569680),(1365,9150666051479267860680),(1366,1103508364825346222),(1367,129758143275051),(1368,11584965138294637936671),(1369,972892979441352839),(1370,1121496923670519958),(1371,134156727763127),(1372,136905506832567),(1373,12765561280205473407007),(1374,106115154460825),(1375,240188175867049786649616834577),(1376,3579082724901046706193),(1377,29319808829428677921341469),(1378,1121530463943065810),(1379,1630433372470599754),(1380,1121528814205984976),(1381,10551893412126692425745),(1382,101167352135815),(1383,24181431293125797785845777),(1384,1121530462130938039),(1385,1292583126337929242),(1386,123617277192009961460531234),(1387,4612172457219889520669),(1388,104576695564619044209549341),(1389,264946977058585738679398146062),(1390,8966180598543021744322),(1391,27808651491856696255627278),(1392,12550750362),(1393,134156727763091),(1394,616559428347343398083389521968),(1395,75264524642109967362801817),(1396,1032515441575152628765896966170),(1397,134156726722611),(1398,16443203627),(1399,24181431311140196295327761),(1400,34155069322960886986653713),(1401,76171514199766513923891408),(1402,29319845686869884500394006),(1403,1121530463137759433),(1404,133605830336563),(1405,34156139369260888915304480),(1406,34155991763780352463994912),(1407,134156727894203),(1408,34155991763778151360233489),(1409,7158178960051690094726),(1410,76473524271223836979593404),(1411,73449401725068866288173190),(1412,11806353092076122865689),(1413,1139544860908806301),(1414,101167351095335),(1415,7158129430352400441490),(1416,2271899778577775247328590166507564),(1417,2271899778577775247328590166507581),(1418,86441110953739604382162961),(1419,8855306451275415290000),(1420,139104932790456),(1421,1288114707726852118),(1422,136903694131257),(1423,114857140314784724117061689),(1424,34155991687204313848217632),(1425,1121523865061171383),(1426,12765709898993713274909),(1427,1121528814205984944),(1428,869298094457725081),(1429,133603012305046),(1430,1878069771875745884),(1431,16309174371),(1432,12765628834750780817487),(1433,134156727763133),(1434,1932097572630626384),(1435,2028404388097205273935834830159878),(1436,98832305488410670100766730),(1437,139104932823228),(1438,1139532215182966941),(1439,626470506366937841476809498769),(1440,1121528814003601438),(1441,227808473021290068920909422617),(1442,16241836062),(1443,2535566147130843000300927109513230),(1444,106115490054193),(1445,10588994098295986184221),(1446,136904768463032),(1447,132506655146185),(1448,134702725046426),(1449,1558361479949549659),(1450,1085473625686147217),(1451,34155991763778153507848224),(1452,1094507216374653129),(1453,1094477526137757862),(1454,1099011915513651378),(1455,20771621605571397480369911150154219552),(1456,6899906526421887950926),(1457,1441253589946695712),(1458,138554573168861),(1459,9298240006267967611082),(1460,1121502422705299632),(1461,1085497266528592017),(1462,1139544862318362829),(1463,12282282134),(1464,136905573728345),(1465,12765561280206010277917),(1466,136903761952962),(1467,1121502421899804825),(1468,1121523865061171353),(1469,11806479192865622130720),(1470,11806479192865622065184),(1471,139104932921527),(1472,139104932823227),(1473,127006881423459),(1474,1121528813869989969),(1475,136905372786904),(1476,1134992876326101023),(1477,136905573990583),(1478,136903694917815),(1479,1116992773347090489),(1480,103366643867802),(1481,102816619405466),(1482,139104597278877),(1483,133057014579312),(1484,1860030631871299598),(1485,309514329630138468605683433504),(1486,1094503917571096746),(1487,869290946491195534),(1489,123615100291544634567647238),(1490,851739018086828855079337123847),(1491,122407096840658888262115334),(1492,14905419607257471377442),(1493,123617129618057371515715618),(1494,29319808829438021958082586),(1495,792729752825897095),(1496,29319808829436374502596625),(1497,1085463728873414798),(1498,1058449279075868826),(1499,240188176272918691969226989599),(1500,139104597278899),(1501,8633913992245169733770),(1502,106115488948257),(1503,29319845736440270149992480),(1504,129207784259722),(1505,29319698112943136232964110),(1506,106115489857689),(1507,37783211921949165929889821),(1508,106115221422237),(1509,133053792387127),(1510,136905506963643),(1511,74962293182699961126068424),(1512,10551947455322220896270),(1513,1414234190802927642),(1514,1360178899908419598),(1515,1950085030084952078),(1516,114912589840528),(1517,873796744135131270),(1518,2028404386888058061867123749240838),(1519,1121530461325639864),(1520,102816082509963),(1521,1040432681274695830),(1522,129200267509790),(1523,32340979549718945017839630),(1524,8670987639222433071242),(1525,32644945066125572801159182),(1526,1035928531287326854),(1527,130306960687260),(1528,1139544860371943580),(1529,6862837375892594237487),(1530,8670811983992216232071),(1531,18136064235225958058344462),(1532,96718677547955175890878481),(1533,1072111691360620170398830813226),(1534,1121528813870399654),(1535,873801142584434822),(1536,79170139185167),(1537,9664061455),(1538,126456723587136),(1539,15436529742),(1540,15435825207),(1541,15436529760),(1542,13577312602188029493265),(1543,131956831862896),(1544,34155733468823776722681870),(1545,100617260753031),(1546,85767141941275),(1547,102265051004955),(1548,1080966175620202523),(1549,12987070831177165439005),(1550,12322934001327489499150),(1551,1135039063265132714),(1552,105557411618831),(1553,163425616307353245215308726278),(1554,8929021365024385925136),(1555,1562793056464879630),(1556,133605830893746),(1557,1135039612953886896),(1558,12550873258),(1559,1053911039865626654),(1560,131951059804241),(1561,1134992874514653275),(1562,9150287705671201398812),(1563,1116976276981891161),(1564,837755298839748666),(1565,2535600817310809674953263623241762),(1566,12322906976431257542726),(1567,12322906976431257542670),(1568,792372903211281205311991709710),(1569,1139544862251368636),(1570,1139547611231781052),(1571,106115422945440),(1572,96768768532615),(1573,1058470169796796554),(1574,1058470170803527855),(1575,8523269561548874842287),(1576,9187573050422950969440),(1577,139104932954299),(1578,1121530463741853880),(1579,12987016787981905813536),(1580,134705611301043),(1581,13355929156955920621615),(1582,15435980830),(1583,138544975421470),(1584,1094503917571219657),(1585,72846525446946367144100034),(1586,1139547611231772903),(1587,15771574302),(1588,1094498966547349654),(1589,1121531011081502914),(1590,7969822190145430036616),(1591,100059182391311),(1592,8458230325792717672424338740191258),(1593,12987016787981637378080),(1594,1139545409590984898),(1595,75263159416379038799962248),(1596,2211030260196135593567107884056610),(1597,1932097572630626336),(1598,139101174431920),(1599,139101174423728),(1600,1134986279256858705),(1601,702640713217220636),(1602,1053944579198673062),(1603,106115490046128),(1604,136901480038550),(1605,103916198355094),(1606,101167351849095),(1607,75264635363083714307678375),(1608,75264635363083714307678358),(1609,7158129430351393734795),(1610,873798943158386822),(1611,62127843434526),(1612,1121530463808970936),(1613,79172421288017),(1614,101167352037523),(1615,134702523932822),(1616,1121523862913605782),(1617,13355924648408021327914),(1618,85772310077578),(1619,846779546229465235),(1620,1053948428227633326),(1621,101167352135833),(1622,1094498966815842487),(1623,1089950282312196177),(1624,9298249016208954138736),(1625,1116978477884440669),(1626,500184299868763656465291255862),(1627,1012654900665982928595003260938),(1628,702630267856855070),(1629,1094478076094898346),(1630,101167352135827),(1631,1094477526137757831),(1632,842274297670328455),(1633,102816283967549),(1634,1053969871388590215),(1635,15680241428791619756111),(1636,8855504632750777385130),(1637,824254950485901447),(1638,648580472037040158),(1639,1040432681274720431),(1640,15200680128819680116784),(1641,15436029982),(1642,133606165790750),(1643,136905372786839),(1644,103916131205270),(1645,139104932995265),(1646,16242229430),(1647,85765866643483),(1648,10552240204141474078734),(1649,9187564043226314096814),(1650,1139547611231748280),(1651,7181434955),(1652,264946977058585753522872246294),(1653,1139516821147631786),(1654,96768768655403),(1655,56221544654215406439940154),(1656,15436529779),(1657,12214755418),(1658,12214755424),(1659,16241836128),(1660,16644980918),(1661,16643940448),(1662,16644980832),(1663,85768014356507),(1664,16241836110),(1665,16644980826),(1666,6862891406993494630427),(1667,12550856857),(1668,79167052046361),(1670,139101174431904),(1671,264946673646399610962649014289),(1672,264948488215770193770485899281),(1673,4908922523547625601238539262361647),(1674,139104530219195),(1675,11806425149670160719904),(1676,11806208974138932191257),(1677,134703195054263),(1678,19647110815760756311769105),(1679,52779712503823),(1680,23878056036510077672480790),(1681,1099011913835569335),(1682,27808651491857247890653210),(1683,86441553675605619815735313),(1684,15975317252734481530905),(1685,20771215915288153484462613427749511202),(1686,11806461196059701379097),(1687,123315045737123898500644930),(1688,16980582553),(1689,1002768005516987078039959044162),(1690,1414224295198343194),(1691,12064679585943883489314),(1692,1058442681200525451),(1693,106390084321065885076029457),(1694,252561531298705554139634548742),(1695,15827851404130195546144),(1696,13577312602188029632529),(1698,96216797290539),(1699,86749319824838659194716220),(1700,282280555386455861530536280082),(1701,96768768655375),(1702,106115489833113),(1703,12953297049),(1704,15200626076827052007456),(1705,8121040926),(1706,1418650926796947470),(1707,148570638399438489150583685134),(1708,136905573990593),(1709,136905506881729),(1710,117570471175457090184601610),(1711,616567590700032047328494035089),(1712,16617155289764583561958757454873444358),(1713,309514329630138465305336471574),(1714,132504104624303),(1715,58656080002175292818025153402232889358),(1716,2170445636063934371261629612638225),(1717,126456052375695),(1718,15237280853301016084503),(1719,12765583798204147130397),(1720,9335174030111171993776),(1721,1139547611231649980),(1722,792376528217830102324822147098),(1723,18777313061998336828591735116642123802),(1724,195614173465484308626752667679),(1725,601711705544336743432958910638),(1727,2028404386284037923464322595741730),(1728,136902151209120),(1729,14020088509750865256508),(1730,9335137999113586016450),(1731,1634859997224173600),(1732,1360184397399375886),(1733,122406174417886809864421391),(1734,1139543212648169648),(1736,1292559484488859662),(1737,8458366497383650357368226083987487),(1738,8458542304514273450104985848602655),(1739,104576031414278396255363103),(1740,6368958896100940945218756199923752),(1741,10552217703737335218207),(1742,1121528264047132851),(1743,16980476089),(1744,76473745663655377353769117),(1745,1878059875062857770),(1746,13577312602189237706800),(1747,1085494517279621265),(1748,12685074598),(1749,86441553765684210439553055),(1751,86444985328445285539766286),(1752,1121515066820583574),(1753,623997043955390235263103795302),(1754,9187527987483609186358),(1755,15975290212992829071374),(1756,1121529913650503867),(1757,23878683284360327426474001),(1758,995398333932773533),(1759,12987070831177165438993),(1760,127006680727726),(1761,136905573990553),(1762,139104932790425),(1763,76473450376141908490027165),(1764,16241336350),(1766,1134986277444886544),(1767,9335119933581074186256),(1768,16617195810013112751537708563945447430),(1769,1139540461117464759),(1770,9335173933341664993310),(1771,13614206086488030568480),(1772,279807093454708262015361998880),(1773,343046001769459591154332473474569732358174),(1774,864759854442192960),(1775,8486475166888049688710),(1776,5821668106002793356240876059492381),(1777,11843057419692470886414),(1778,9298239962829606625341),(1779,1080949679992332315),(1780,13023910258534722691104),(1781,279803768724178326555694850080),(1782,126456052187152),(1783,12214804570),(1784,16644489306),(1785,5050916737047597683209292915458126),(1786,138555109589116),(1787,9335137998011658223760),(1789,136903694672025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec46c83db0781 0x1b0c1e0c0af14ce 0x101431c88bd0c22 0x24a41e043db9076) (w 0xf0641d84050c26 0x197419d82f30469 0xf6c0c383c10d06 0x94c43b81fb0b9a)) (q (w 0x7ec2c18daa83f7 0x110c19e41fb84a6 0xc346ca42f3846e 0x27c46e743c1927a) (w 0xed439c43db8a4a 0xff45ec83f70b7a 0x1d041ed83a50aba 0x91c12a89ff0782))) (q (q (w 0x167c39e873705e6 0x196c351867d0b3a 0x18d431c88bd13e6 0x7ec398873f1b56) (w 0x4b400d810b0c06 0x300c0c68111119a 0x6e40b2808f007e 0x125e2d2888287b7)) (q (w 0x75424dc87d18ca 0x160e443887f0fea 0x73c2c1810b1569 0x1fd408582f28b07) (w 0x2fe42c188850b42 0x343c32d867d046e 0x36ac1298639117a 0x203c42d886b0e66)))) (q (q (q (w 0xfc0c68c0307b6 0xaac0e843db811e 0x8dc19e833b043a 0x169c40941d1846a) (w 0x74412383a10557 0xff433e86390cb6 0x2f4445e86c30976 0x37846c6881c83a3)) (q (w 0x1fa418982e7048e 0x1ec408885ab03a2 0x12ec1fe895f1022 0x7465e888bd0d86) (w 0xcf419d821d1755 0x20746c68247046a 0x206c230862b0d26 0xffc200881703a2))) (q (q (w 0x12e462b881507fa 0x19f43618a3d0976 0x18e445e89890cb6 0x27461c8bd10c6a) (w 0x2044405880d0ede 0xbea0e8c7b1100e 0x1a0c339833b045e 0x3241eb8d60845f)) (q (w 0x232c25d84b9086e 0x257c494816d02de 0xc2c249822f0c5e 0x217442c8c150eee) (w 0x27404a88370f72 0x15b46a440998132 0x12e421780d907ae 0x35bc0b782f90976))))) (q (q (q (q (w 0x30543bb830b0926 0x4d2064c85d10b2 0xf5e14a869d008a 0x1fcc0858cab058e) (w 0x2474280886f0b4e 0x127419c88730596 0x32433e87790616 0x262445e86c308ea)) (q (w 0x338431a862d127a 0x23cc49644378132 0x162463282cb153a 0x1e141e587890c92) (w 0x1db42d385a50efe 0x16ac45e867d0ee6 0xaa43fb86608797 0x364124824d0ada))) (q (q (w 0x35bc19d833905f2 0x262449e83cb0616 0x37ec45e867d0c6a 0x11d40648437029e) (w 0x18d44c4893d0c5a 0x26467088bd0d86 0xffc03d43cb807e 0xbd425d816f03fa)) (q (w 0x17d413a860d0932 0x9341658cab1752 0xcec19c87f30492 0x299c18581410b42) (w 0x21b43dd883b0ef2 0x24f4316887710b2 0x22f4361867d0c6a 0x32203dc09919c2)))) (q (q (q (w 0x18d44c4893d0c5a 0x26467088bd0d86 0x5be344876c8193 0xaa41fe8d8d0ff5) (w 0x12ec51e85bb048e 0x127419d833905f2 0x13c0b7830b0926 0x19f431a8989127a)) (q (w 0x33840a788bd0d86 0x12e41d88d32809f 0xbd65338abb03fb 0xbd4247848d0d19) (w 0x10de5d482f594ce 0x1dcc3be87690f0e 0xb2c13a8caa88c3 0xc2c2c1c33905f2))) (q (q (w 0x13c08582f308c2 0xf2c03d814f0192 0x262432d867d0d86 0x18d431c88bd127a) (w 0x4440e8809919c2 0x2a4047803f031a 0x1fd203dc3db035e 0xce416582a91956)) (q (w 0x24f433e82f904ea 0x36ac1858635117a 0x216c435877b1356 0xf6c0d7807b101e) (w 0x1ee047803f031a 0x10145cd8d310f55 0xfc129879b0f32 0x19f417940998f22)))))) (q (q (q (q (q (w 0xf2e31c88bd0cb6 0x24a4021c6010085 0x19742ff86130d4a 0xcec17982d70612) (w 0x354a1edc253137e 0xf6c33e88d7120a 0x1ea42d0878f0216 0x1c8c60182530132)) (q (w 0x1e7c3c5818d0222 0x1e4401f87990f3a 0x2a5204cc08f00f6 0x33fc3c78ddb1aee) (w 0x1e6c3b384930616 0xb1c1eb87a487b7 0xb9c548891d1956 0x1e6423a83db0216))) (q (q (w 0x19ca1ebc7670616 0x32ac13a82f91a7e 0x319c4a443db8596 0xce433e866d05f6) (w 0xf5c3d4896907b6 0x1d9c67f830b0926 0x1e443cd8099035e 0xfc0c6807b0f3a)) (q (w 0x1ba4415407b811e 0x16ac2cf897312e2 0xd9c41a86b308d6 0x12ec1c4848d0922) (w 0x2b3c40f88290da6 0xec41da882d080a 0x444395840507ee 0x208c3c98827031a)))) (q (q (q (w 0x34d45ce4099904a 0x25c44e9882b01b2 0x11ac2d5859d0b3e 0x100421783670d66) (w 0x207c41484bb0972 0xebc1d88493029e 0x35bc51e8abb105a 0x2640d787710926)) (q (w 0x24f44c486a30d86 0x53c31a8639117a 0x208c610882511f6 0x1ec41388050f26) (w 0x4440c6808f007e 0x23e28085ca80f7 0x2f4204cc7f712c9 0x1ebc3b6831312be))) (q (q (w 0x2c4a189c1a10fee 0xe262e885d507aa 0xf561ad835509d1 0xf5e22f84af141d) (w 0xa1438543db8df2 0x17241f784768b77 0xc845a8817b02f2 0x3102300c0f105da)) (q (w 0x22f433e86390cb6 0x14dc6e08b3e8c17 0x2ea4136462b864a 0x2c006815c84db) (w 0x1a2663d865c8c5f 0x1e1234ecad51a5d 0x340b146e9893e 0x31ac2e447698016))))) (q (q (q (q (w 0xdb463b8477008e 0xbb40bc87db0106 0x2764451477d81e2 0x21941658aa08fb7) (w 0x233623a87f10b4a 0x29bc2938db910c1 0x219442e88370812 0x163454e48ef871e)) (q (w 0x12ec4778863125b 0x1a0c4ae89290972 0x2194466833d0cfe 0x12442d385a510be) (w 0x216423a81a110d2 0x233623a8dc50fe2 0x37ca477cdc510d1 0x1cbc41c85a70b4a))) (q (q (w 0x91c12a825310c6 0x233601f87f1119a 0xb9c16282950265 0x1ec466810b1293) (w 0x4ec2ad48cd88ea 0xabc690455b830e 0x378c4d142ad855a 0x684156833d12cb)) (q (w 0x3c409949bf813a 0x7b469080f513a3 0xc5447682cb0132 0x1ebc0d08111060e) (w 0xfea4ffc09d137e 0x52421a8401134a 0x175425d84df03ae 0x24a43fc8187046e)))) (q (q (q (w 0x22f446b898312ba 0x19f433f868314f6 0x127419d894d0ffa 0x1fcc189849113fe) (w 0x4444df87f70f5e 0x75e01f809d0342 0x26fc189cdc51005 0xfc23a81d708ea)) (q (w 0x2b9c1ad8d5e83af 0x1694437887513ff 0x21cc3988a0f8b4e 0x2cda542c4750fe6) (w 0x14c2548c889108a 0x1a4c537842f1662 0x12e425d83ff0802 0x22f44c4895d0d86))) (q (q (w 0x3572298c4910c6a 0x14c40c48187029a 0x212c56a85ef156b 0x2740d0888d0f86) (w 0x2c4e126824904aa 0x1494444884514dd 0xffc200855d0742 0x1b0c25c84bb07fa)) (q (w 0x2d4631a88bd12ba 0xff41d087bf1521 0x8e432e89290976 0x4ec0a6830303f2) (w 0x61c15a80fd01fe 0x16945898b510312 0x124412381a10b4e 0x1fe207fc307013a))))))) (q (q (q (q (q (q (w 0x1b0c2d184bb170a 0x1fdc24888bd0a62 0x2a463fe87ed0f5e 0x2a440c3813b0ef9) (w 0x1ebc3b6872715aa 0xc1c18b80ff0fee 0x92412a82470342 0x2742e6824d04a6)) (q (w 0x19dc33e8b6281ff 0x15fc6e14677917a 0x19dc0c482af138e 0x173404e81a10b4e) (w 0x26604c83388cef 0x19dc3d787fd14fe 0x684088849101fe 0x92412a824708ea))) (q (q (w 0x37144c640ff849a 0x371445546778abe 0x2a465c0898c8efb 0x2a4654882ed1239) (w 0x122c25d83fd0ced 0x169c33bc77d1522 0xc4c45e86c308ea 0x24a433b477d88ea)) (q (w 0x169c15a82390cba 0xc0c0fc8475007e 0x6240c3813b0626 0xfc04e84750efa) (w 0x11d415085c88627 0x2a1407f831305da 0x94c12a82470342 0xfc03d88cd03ae)))) (q (q (q (w 0x111c27281e681ff 0x4dc099802d0516 0xb144d9891d0b92 0x3fc08582e7058e) (w 0x2ad207fc07b08ea 0x68456a85ef0b4a 0x2743e3889110a6 0x934124825510ce)) (q (w 0xabc298818883af 0x29fc19c85f50b4a 0x214c0d0849103ae 0x219c04e87c71122) (w 0x22a41268249048e 0x231c1ba41d784aa 0x2cfc456853d0627 0x215448085a51b4e))) (q (q (w 0x15c19284479002 0x75c12988b10e7e 0x26fc12382551152 0xfc43388770342) (w 0x174207fc0ff1002 0x15743498525086a 0x12e41fe83ff0802 0x22f44ae86c30976)) (q (w 0x341c07f44e58c6a 0x406011810081ff 0x2d82298c5a31135 0x167443246778216) (w 0x226e47582388efb 0x19de2d086770fe1 0x23366d38d85167d 0x156a475cdef01fd))))) (q (q (q (q (w 0x68434289590c7a 0x131428a87fa8ab7 0x190c3158229043a 0x1db44b3880304fa) (w 0x123424887270ffa 0x101420183ff0926 0x16742db88d90972 0xb5c17888ff0b3e)) (q (w 0xb443f687af0fee 0x299c373830711da 0xfc04e855b0d9e 0x168407f455b8342) (w 0xfec53381fc8b6f 0x8e432e86a51252 0x8c181802503f2 0x61c0c4813b174e))) (q (q (w 0x124456a84e51752 0x91c183809d0342 0x370446641fd849a 0x23fc2ce87ff118e) (w 0x7f4401805709cb 0x91c18385ab0342 0x1ff43f687af0fee 0x94c2db872704aa)) (q (w 0x3fc33b88eb0ab6 0x52408041fd807e 0x235c0c38237029a 0xcec491867d117a) (w 0x156e24885b08203 0x200c02b832509c9 0x12743fe85ab0ab6 0x4041298727048e)))) (q (q (q (w 0x68404e87af0fda 0x23ac0fe85a10222 0x15e01f80ff0cee 0x3fe0df81bd0471) (w 0x21ca02bcd0700ad 0x26fc1238255141e 0x20340d0803f025a 0x37ec3f9847510b2)) (q (w 0x23ba0dec87708ea 0x2ea419d41fd861a 0x35b407e867d1b16 0x684117895f1196) (w 0x19f46ba40fd829e 0x139631a88bd127a 0x11d40fe80fd11fa 0x217443387f1029e))) (q (q (w 0xfc40588370f72 0x4b439440fd8342 0x27fc40b412d8342 0x22ba0fec8131032) (w 0xc34455889d13fe 0x954129812d03fa 0x26fc2d385a5048e 0x1fa2096c475007e)) (q (w 0x11d46e2812d1476 0x4b602b81bd01fa 0x22c412384471151 0xc344df860b0036) (w 0x20040278dab0616 0x444183812d1036 0x6f407e809d0342 0x1ca200dc03f00ae)))))) (q (q (q (q (q (w 0x13946d5412d83fa 0x91c129812d029e 0xfc4df85a70b4a 0x19f404c412d8342) (w 0x36ac124824d117a 0x1ebc3f687e90202 0x11d40964099813a 0x4b60d0803f093a)) (q (w 0x27641ba83e31145 0x369c45888c703f2 0x1cfc027814f1aae 0x22a448081d7115a) (w 0x94c096881b10aa 0x2644df85a5048e 0x684088801b093a 0x15c0de80fd013a))) (q (q (w 0x11d46fd401b807e 0xb7c1418caa809f 0x3f616f89d08133 0x14f420a88cd0a15) (w 0x3f446a846f08e6 0xc2c18687871162 0x3f642a810b060e 0x1cfc07e89950671)) (q (w 0x924129824d1152 0xf2c33e824704aa 0x219c6d5809d117a 0xa9c085804f1036) (w 0x1ec08881bd0036 0x6e02b81a1007e 0x9b207ec5a10fd1 0x1fdc3d787ed05ea)))) (q (q (q (w 0x262433e86c30b42 0x36ac1848635117a 0x37bc0d0895301fa 0x26243618436825b) (w 0x6f66d58635117a 0x1ebc3f687e90202 0x254c04e85a10fee 0x4b60d08def025a)) (q (w 0x4b20ebc8c71199 0x21d2096c03f0222 0x20620fec59d0132 0x9b6096859d0132) (w 0xbd62ce809910c9 0x1f244498857086d 0x22f436186351312 0x6f21f1c1a11b56))) (q (q (w 0x75c44441bd8342 0x210c39a888d111e 0xd341a78a8683af 0x10dc07f81bc886f) (w 0x11842cf83e303ae 0x1b0c2ce824704aa 0x22f41e589890cb6 0x36ac0fd86350c72)) (q (w 0xc2c18682f5013a 0x684183826d029e 0x4b40fe810b0b56 0x3fe01f80570036) (w 0x231c4c9880906e9 0x167440988191b4e 0x91c12987290b3e 0x156c0808817103a))))) (q (q (q (q (w 0x202c0e8809d093a 0x68408887b1100e 0xfc09681fd054e 0x6f616f88f88203) (w 0x217c4328da70625 0x91c12a88631326 0x3244348603037a 0x6842ad810b1072)) (q (w 0x160a064c59d0b3e 0x18d445e893d0cfa 0x4040a780c91b56 0x68401f81fd01fe) (w 0x6e02b801b025a 0x15e4b58acd002d 0x3260ad81591289 0x1cca07fc3af0b79))) (q (q (w 0x95412988811abe 0x8e2080c841048e 0xcda096c2f7161a 0x23b44d18307056a) (w 0x62a0dec09d055a 0xc0c11b813b056a 0x1be40fc89590c7a 0x11720e8c54b1382)) (q (w 0x32426d81d78702 0x15cc2b8830112d6 0x11d442085c50072 0x7442938c508193) (w 0x32427885011102 0x220c01f885b013a 0x1fd42d088850b4a 0x6f40c9877b0642)))) (q (q (q (w 0xfc42d85a710fa 0x32600d88870fea 0x221443e81011105 0x4062d085a70b4a) (w 0x6c3fa803f0192 0x17142828b3c8193 0x11d42c4877b1702 0x221443e88830326)) (q (w 0x16842d385a5037a 0x1fd4407885b1082 0xfc3fa80c90202 0x203c683801b101e) (w 0x1f6424040c98036 0x25dc2d28883098e 0x21fc3fa85a710fa 0x274443830d17ce))) (q (q (w 0x21ac064814f10b6 0x24320dec01b007e 0x196c33e82370886 0x238a0e8c6710cda) (w 0x167417c888304ea 0x22142cf887d03a2 0x2f9c43f810b009e 0x216c04e8887061a)) (q (w 0x6f401f886b029e 0x220a0dec0c90036 0x22140e8c59d0132 0x4043fa81fb809e) (w 0x6f600d803f037a 0x21fc2928ce717d5 0x25dc24b8c65188a 0x216c04e85a710fa)))))))) (q (q (q (q (q (q (q (w 0x126c4bb41fd8fea 0x2f9c43f87f50b4e 0x216c04e81fd060e 0x21f20fec86b029e) (w 0xad6442826d8b3e 0x32401f81fb03f9 0x1fd2064c1bd0036 0x3714442810103a2)) (q (w 0x954440899311aa 0x21041298733048e 0x746673887e8203 0x6c0de81010191) (w 0x189c0aa401b807e 0x1e02064c0d70bda 0x2a9206bc777076a 0x1e94080c5270806))) (q (q (w 0x1724278878d0afe 0xbb423a8799123a 0x55662f87ab12d2 0x1e8c0aa8d3112d1) (w 0x169c2d28be482ab 0x121c3108484837b 0x1e3c0de815483f7 0x42c23a894882ab)) (q (w 0x13046d1865883fb 0x31a417ac1cf0466 0x32ec1458a1703f2 0x7f43d4859d0f4e) (w 0x1e6c1da810b0f22 0x1ea2181c7a30f32 0x55418181fd18ce 0x55603d801b007e)))) (q (q (q (w 0x30aa0fec4911139 0x1e940de82470f1a 0x25a2181c78f04aa 0x1e4468383031baa) (w 0x55600d803f02aa 0xc0e430852710c5 0x219a189c92b18ad 0x22a2168c7f105a2)) (q (w 0xc8c6ed433798ae 0xc843b381a70926 0x1e443cc879b12d2 0x5560aa801b007e) (w 0x5521e5ccd30f51 0x55600d87911a0e 0x1f0c446884b11c1 0x110e62c8c5487c7))) (q (q (w 0x111e452849110e1 0x1c8a230c67b0aed 0x95412987a51abe 0x37143d582b1048e) (w 0x1e8c3d087a703fe 0x6f42d385a508ea 0xac63cb878f12d2 0x1ea42ce80990f4d)) (q (w 0x554158804f0562 0x177a0aac01b007e 0x15cc2ef42b18fb2 0x144c0fc852505fe) (w 0x11be26084cd0a32 0x6e00d81550f39 0x34c44b94155980a 0x1a7c60e44978036))))) (q (q (q (q (w 0x2b9c278882f024e 0x209c1da84750f5a 0x20943e78c211046 0x6c4b9801b02aa) (w 0x4ec30088048937 0x2b645268abb0ee2 0x12441da88210d76 0x15cc66185d4893b)) (q (w 0x7fc54e88050afe 0x28dc28c882f03f2 0x11d424e86e50e32 0x25cc24883b50982) (w 0x20944118793104e 0x125c41a849b099a 0x1f3c416815500f6 0x16342e3407b8036))) (q (q (w 0x20c42c68480892f 0x120600d87eb0b4a 0x55424084c71795 0x25cc00d87eb00f6) (w 0x167c415407b8036 0x6543b841559066 0x126e0ff8ab08903 0x1ea24ec53d1591)) (q (w 0x124c51e404f809e 0x7fc3718aba89cb 0x6c02789708ab7 0x174200dc07b0132) (w 0x27bc39e404f9282 0x1694698880080f7 0x5040c345838b3a 0x36d22dec1950b6f)))) (q (q (q (w 0x12442bf84f10202 0x200c1778961123a 0x169440087f10ff6 0x337426b801b0b3a) (w 0x3532080ccf30b06 0x91c49845ed863a 0x229c1838403068a 0x53c1da8ae71aae)) (q (w 0x21d41778475013a 0x7fc2d088ad0f4e 0x133401f801b1032 0x228443287ff19ba) (w 0x36dc35e46018202 0x182e27281950c07 0x1e9c43a8621813a 0x228430085ed0f0a))) (q (q (w 0xfc00d810110ca 0x50c578410199ee 0x180643585ed876a 0x192467284790a11) (w 0x1ce223cc2ef19b6 0x189e40a87a31a4e 0x18ae3cc8d270e5d 0x1e8c3c0809d0b79)) (q (w 0x33822dec81510c2 0x1e6c3bc809d032a 0x18f4338c859101a 0x40423c89008cef) (w 0xba468644798036 0x187a371c01b0d3f 0xd1201cc0390aae 0x404194803905d2)))))) (q (q (q (q (q (w 0x6a01cc01b08f2 0x4240eb47358652 0x109c2bd82870d1e 0x12a41e188d500ea) (w 0x17842ef83ed010e 0x6c41ad82130b22 0x57c39a869f036a 0x1a7c0d881b5014a)) (q (w 0x11e4080801b0072 0x124c4998bd08073 0x25a40b78df103af 0x30c44b184799806) (w 0x1b8c0c681b1036a 0x40401f801b0072 0x6540cf87208073 0x1c861948c428dc7))) (q (q (w 0x1eb6080831f0b75 0x1e9201cc0390036 0x18f411b8187199a 0xa842bc48c792b2) (w 0x26f443b48cd8526 0x228c471c8b10f0e 0x112c09948eb9036 0xa7c2bd88ed88ae)) (q (w 0xd1c14982a111df 0x206a47fc01b0202 0xba447f48e391c6 0x16344b048ff8036) (w 0x243600d810105de 0x1fa2498cbd10ce1 0x12e42d085af13be 0x24f44ae86c311d6)))) (q (q (q (w 0x127c4988635117a 0x11e46408c8312d2 0x6c40da8c03121a 0xfc00d88ff031a) (w 0x2d41f940398072 0x2e243d540b5817a 0x1d04478873a817b 0x1eaa23cc7290e72)) (q (w 0x16ea39dc81d11f6 0xe4080801b0636 0x23ae18d8bc48073 0x1e72486c31b0689) (w 0xee402f49498282 0x93c0e980771396 0x8d411c822304ee 0x24f432d82fb05fa))) (q (q (w 0x5040c386350c72 0x1dec399879d1806 0x21ec0c681b1036a 0x7fc42d883f0f7a) (w 0xd1c14988ee80bf 0x1de00d82e90fb2 0x1ccc64d809311e1 0x17c03b41d390b6)) (q (w 0x40401f801b101e 0x1eb401c87f510fe 0x180c56c405f8036 0x300c02f888710d6) (w 0x6c40da877b0f3a 0x216c43f88ff031a 0xe601f801b0072 0x1e0420281d710e1))))) (q (q (q (q (w 0x17e43087a30e72 0xe400d82e318f9 0x10f4559801680ef 0x12a403a836d0882) (w 0x177c1f680870786 0xb1c14082970bc2 0x84c0858cab02be 0xb8c53b80770682)) (q (w 0xe434f81b5014a 0x300c02f40758036 0x1de488890280bf 0x32aa043c1b50941) (w 0xb8c1a280a58526 0x1c8a080c01b0072 0xb020d2c6e3034a 0x40404383410216))) (q (q (w 0x84e00d803905c6 0x4ae095829712c1 0x238c2ce8d131031 0x73c11b8659127a) (w 0x42c04c82c71a06 0x300c0c6805f0256 0x353c1098347007e 0xb8c0438101048e)) (q (w 0x40603a801b0072 0x1e8c3c081951a41 0x2743c8412b90c2 0x28143d542139016) (w 0x305c60c81810806 0x1be432c893d05f6 0x84c0ff8bfb0466 0x30642018a048303)))) (q (q (q (w 0x62c3c8424f982e 0x1bbc05e824f17ce 0x8dc32e88d712be 0x2743d540bd8302) (w 0x24f417d8c17049e 0x2fec11986f90cb2 0x2f9a0c0c21303fe 0x1e443d586ef049e)) (q (w 0x60411b89ad11ae 0x322c07a812b017a 0x91c6a78da9039e 0x6d41a3834b060e) (w 0x6c01c82e3007e 0x1e9205ec10100ea 0x4ae3c887ab11e2 0x60617181b1162d))) (q (q (w 0x18d449e81ff0259 0x2fda096c6390cb6 0x2fcc40b423383fe 0xb1c13a81cf0466) (w 0x9de601810b058a 0x235c40e8cd1102d 0x9d40e782370466 0x9dc08582c5058e)) (q (w 0xe2119cc031862 0x5a43c442778216 0x1bbc0578187049e 0x197446b861312be) (w 0x9dc16381cf046e 0xd1412384790256 0x69402f8233060e 0x2f461881811806))))))) (q (q (q (q (q (q (w 0xb8c01f80750202 0xe202fc01b0072 0x17e02f801b1952 0x240a03ac1b511d5) (w 0x4b432d83071692 0x2c543ce40bd8c72 0x4060c681b10ef6 0x2f9c6a789490ef5)) (q (w 0xd1c1a58307048e 0x1ccc04980bd0202 0x203a095c2e3010e 0x6c01f812b1952) (w 0x4b4080412b90fe 0x6d418387331806 0x216c171834b068a 0x174c2b28882825b))) (q (q (w 0x1b9c38d8c5b13b6 0xa4c4438bfb0a4e 0x6d41a3869f060e 0x4b412381ff05c6) (w 0x2f4a0b4c87f101e 0x1dec1a3893d0282 0x240c53b81010cb2 0x24c3ce8887017a)) (q (w 0x91c0b4873303a6 0xb8c40781ff025a 0x4ac440887f0036 0x17c01f803910b6) (w 0x1ccc0c88600825b 0x29cc3bd879d00ea 0x21fc0958881025a 0xe4171805f10b6)))) (q (q (q (w 0x1ec39340398036 0x18d4202893d0e52 0x37c449881d70286 0x23b42bd8b4502de) (w 0xa840d2830712c2 0x300c6a7829f0526 0x6c1a3803f010e 0x21946bd885e80bf)) (q (w 0x1ddc21c82790b4e 0x21743f888690f32 0x1ee40588370f72 0xd2c6a781a500be) (w 0x6c01c869f010e 0xbe46bf823680bf 0x18e449e865b05f6 0x6440a08acb0c6a))) (q (q (w 0x1ccc3ce8d4f0ef6 0x20fc42d87f5101e 0x300c02f887b0f7a 0xd1c183803f010e) (w 0x17e00d834b048e 0x75a043cd0d0035 0x65404e8b970806 0x15ec0b789691be2)) (q (w 0xa4c14f896111da 0xfc1a38d4f0542 0x2922095c05f0036 0x1494572412d832a) (w 0x217c433807308ea 0x169443285a70b42 0x4ac3f8886910c6 0x91c1a383070072))))) (q (q (q (q (w 0x21c00d805f0696 0x220c26388cc80bf 0x1fd42d3887d0b4a 0x6c01c834700be) (w 0x10145e8872280bf 0x300c68084bb1906 0x19744af89290ce2 0xf8429081f9046a)) (q (w 0x122c2cd85910952 0x91c1a085e30bbe 0x300c0c6853718fa 0x19d42ae4073807e) (w 0x2f441fe8d46810f 0x25a46f8816f03ae 0xa844b089b91bea 0x6c40c683070682))) (q (q (w 0x1e3a095c1b51806 0x3b409e4169837a 0x320c64084050622 0x338445e86c30976) (w 0x203420281d68303 0x5a40c087290ede 0x4ac1a2807b1372 0x1cc01f8c03031a)) (q (w 0xe402f81b1036a 0x24c43b740738036 0xd12095cce100f7 0x23d20c0c01b0e6a) (w 0x1b0c25d848b120e 0x6f631c88bd136e 0x63401c81690256 0x30c401f8c030362)))) (q (q (q (w 0x6c1a08247036a 0x60602f80730302 0x5a4367863d0255 0x30c460189b90976) (w 0x63401c80730302 0xfc02f81b50362 0x7e45e940738036 0x74e6fb83450303)) (q (w 0x14dc0e983410561 0x131c60441d3901e 0x8dc1238345119a 0xbe44f78d7f1106) (w 0x74c443831105f6 0x1fd441f87bd10f6 0x15320e9c77b101e 0x21f429284ed09e2))) (q (q (w 0x73c0ea83770a42 0x8dc56783af03f2 0x22cc64d8af1046a 0x26dc32d81d31102) (w 0x50431a8639127a 0x1dec399879d0202 0x1cc42d87f5101e 0x6340d881b51806)) (q (w 0x6c01f803900be 0x1fa42d0881a80bf 0x6c174805e80e7 0x406174890c80bf) (w 0x140428380e70601 0x11d418d8297083a 0x39e5398961123a 0x117c5eb86cf0971)))))) (q (q (q (q (q (w 0xdbc6538049026a 0xc0431784a902ba 0xa8c14b818d03f2 0x1f64521841d0b36) (w 0x178c2ef83470916 0x300c123831f0a6e 0x17c53980750202 0x40600d8039007e)) (q (w 0x37c40eb84050279 0x1aac21241d382de 0xe244b380070b02 0x121425c842f077e) (w 0x26244ae86c3149a 0x102c2078635117a 0x21640eb8bd10286 0x219c43487770e5e))) (q (q (w 0x25a40e9883710ba 0x6344dc89771806 0x39c080831b068e 0x1d42a3850f14e6) (w 0x6c01f803900be 0x9c2003c01b05d2 0xc6c1a38345036a 0xba4003805f0036)) (q (w 0x6443bd40078036 0x1c17180a480bf 0xa5c2ef40758036 0x1c0c3c840a58a6e) (w 0x1cec25d8c831262 0x24f44af89290ce2 0x8dc60186590cba 0x1bd467040e79806)))) (q (q (q (w 0x26ac443877b0622 0x26e4073880f0f3a 0x29413840e79806 0xb1c13a81cf01ce) (w 0xe401f810b1956 0xd1c0da818d1472 0xb8c03a8345048e 0xb8c219801b000e)) (q (w 0x310a003c01b000e 0x25ac0ae401b8b22 0x66c3a740398602 0x6ac3a240758342) (w 0x36ac3a240a58342 0x39e3a987550e9a 0x4063fe85a11151 0x5763a585a70eb5))) (q (q (w 0xc044b58ca50589 0x6543a141d384fe 0x68c3b341d58336 0x6da0eac1d50e8a) (w 0x8ce1a3834504d6 0x93e3a9846910cd 0x27420181d7186d 0x9de61a88c9049e)) (q (w 0x288c43280f51655 0x1ddc43388590b3a 0x100c47a84b884f3 0x4ac45e81bd0d86) (w 0x91c13b8279013a 0x1c119834503a6 0x4ae19482dd045a 0x17842ef846d17dd))))) (q (q (q (q (w 0x21920dec59715a2 0x6f213bc85f0b46 0x3722095c12b0652 0x153c29285df0b22) (w 0x11a425e86c9136e 0x1ea213cc0070e8a 0x91c64b8279037a 0x1c11983450f4a)) (q (w 0x4ac3cc82dd0652 0x8b400381d5045a 0x6f6234881a8257 0x30dc12780e71b56) (w 0x1d7423488a284f3 0x18f46d782368563 0x116c27442c192b2 0x16441628713099a))) (q (q (w 0x17841ca8557052e 0x11a438f43418bc6 0x12ec12784050e7e 0x122c1a043b98972) (w 0x1c1388cdb0772 0xd1c0d986cf045a 0x300c160832b068a 0xd1c1a281b3048e)) (q (w 0xd06095832b05ba 0x6341dfc2dd068d 0x4ac19583410787 0x1f430681cc8683) (w 0x17410f81ef07a2 0x8d405880af07ee 0x256430a8983046e 0x11a425e86cf0d86)))) (q (q (q (w 0x10141388cdb0f52 0x6cc1238c030e46 0x59416e8347068a 0x1c3a2812b0656) (w 0x1e643cf878b045a 0x4ac19583c30682 0x18f430a811880bb 0x4ae47d88048233)) (q (w 0x20943678d670c7a 0x20cc24584690972 0xa6414e82e10bc2 0x1e4c03a8c210e9e) (w 0x7be116800700ba 0x4ec5c9812b1049 0x16444b8412b830e 0x12e424585e10b2e))) (q (q (w 0x11a458c8832843f 0x22f4361821f08be 0x30843a7832d0256 0x1c02e879300ea) (w 0x20920f7c1ef045a 0x5044dd434197a2 0x20bc1ca8805105a 0x100c24583070646)) (q (w 0x24f425e84b9043e 0xd0445e86c30c6a 0x308403a81ef0ee2 0x1e4c411822d000e) (w 0xb8458c41ef80ba 0x117c2348833043f 0x1c02e874f03de 0x1244434405d845a))))))))) (q (q (q (q (q (q (q (q (w 0x1d9423488b083df 0x1ea463385bc8683 0x33fc6d585e507a3 0x1b0c49b86cf0c7a) (w 0x1e44109807a8817 0x1b3c205863d00f7 0x18f413c83d08817 0x2b5c2eb83b50e36)) (q (w 0x9e61278c350622 0x23220dec1bd0e99 0x315c29283fd16d6 0x102c13c83b90976) (w 0x8b400381bd049e 0x26e411680070682 0xf4633b86ce84f3 0x1c61b89b90972))) (q (q (w 0x319c313440f845a 0x300416087a9120a 0x1b3c31e8959045a 0x10cc315880a8867) (w 0x3202219c6cf0c7a 0x11e625e84b90922 0x12441dc44a18866 0x1c25083410866)) (q (w 0x2dd45684433845a 0x174413885390afe 0xfc448185250c4e 0x124416087970f22) (w 0x10cc1168c030e76 0x1b3c31e8959048e 0x1b144ae86c31306 0x2c8c14b822a87e3)))) (q (q (q (w 0xb041ed422b95a2 0x12ec2488c5f1156 0x11e422f822b1862 0x1c4a1edc2471806) (w 0x12865518283098e 0x91c21983f107b5 0xb06160879a87e3 0x10ce12386cf1806)) (q (w 0x153642c84050e61 0x30dc25e83470366 0xd1c0c6822d000e 0x117c11588728acb) (w 0x1be425e84bb07ae 0x300c12382c10a9a 0xfc421985650583 0xd141a3818d0366))) (q (q (w 0x32e462b43d785ba 0xfc63d587990f4a 0x306440b8c710f05 0x216462b86351156) (w 0xf461e889b90ce2 0x21a418880ed1195 0x26b469082130eee 0x73c07a8c3307e2)) (q (w 0x2b4414b82c3058a 0x30cc25c845f04f2 0x21a43dc805081db 0x1b3c31e8dab0eee) (w 0x1eac638876680a3 0x33fc242835100a2 0x1b1461980e700f6 0x1b0c49b86cf0c7a))))) (q (q (q (q (w 0x6dc05483d101da 0x63412383d70466 0x1c16e8347068a 0x30c425e4051845a) (w 0x117c1158c3681cf 0x30da076c54d097a 0x1c07680e70582 0x6cc0e940e7845a)) (q (w 0xd1c02880e701db 0x12441a040e7868a 0x11e41ed81d38772 0x39c076822d000e) (w 0x39e1a2834700a2 0x39a0e9c1d308f1 0x3b41a340e785ba 0x26c40fc8bd681db))) (q (q (w 0xd1412380ed1806 0x8ae3be886681db 0x39c36782dd01d9 0x2b42028c3c300a2) (w 0x3b616280e788a2 0x14414982c18542 0x30cc13c84b88787 0x102c3cc4279881e)) (q (w 0x18f4619807b1196 0x3d413c86cf081e 0x1441938293058a 0xb74028831b0786) (w 0x1ec19381d480f7 0x146028822d000e 0x2322020c0410245 0x12ec127807b8806)))) (q (q (q (w 0x6a43a241238972 0x66c38f41a9833e 0x1e0a0d4c1a90e46 0x205213cc75f0346) (w 0x167c42f43c3898e 0xc0c2eb43d190ce 0x377425c43d790d2 0x308409588bd0d86)) (q (w 0xf6e3c98075106a 0x8b4003805d00a2 0x335c46e882e87e3 0x1244162871301ea) (w 0x17244128823052e 0xfc422f84691066 0x1e4c03a874f106a 0x8b4003805d00a2))) (q (q (w 0x1d3c23483da87e3 0x8b4003805d00a2 0x1441f882e11066 0x18d420643db80ba) (w 0xfc60a08c71058a 0x20c43628d93081d 0x20cc234859d0972 0x10e413a83f105c2)) (q (w 0xf6c3b88311093e 0x207c3d9874f106a 0x1e4c03a88051052 0x8b4003805d00a2) (w 0x17402883db065e 0x4ac5e88770865f 0x11a45c588328257 0x22f436184b908be)))))) (q (q (q (q (q (w 0x37744128c210256 0x20843a788351a36 0x174028879300ea 0x1792028c22d000e) (w 0x4ae0c3805d8d6e 0x2d52028c051065d 0xcac4e1432f8366 0x21e461b8dbe87b7)) (q (w 0x74e1dc81d31b9a 0x21e21f8c73b10f1 0x2f22205c81d029e 0xf9c253440d8366) (w 0x204c2cf881a881f 0x15360a787288867 0x1a3a2b2c37308f5 0x321a2c0c10d021e))) (q (q (w 0x167c44c459b864e 0x167439f45bd8b3a 0x18062cf873e8ba7 0x180e43284050e79) (w 0x2162306c33100a1 0x1e1a309c80b0c56 0x1f1c44888b10872 0x229a313c81b10a6)) (q (w 0x7fc452462b8b3a 0x14c4456462f903a 0x22a2338c5bd0a63 0x168c44b462b8c56) (w 0x216233bc8a70ceb 0x61404e8213029e 0x30e4406469f8312 0x1bd62ce87a88d57)))) (q (q (q (w 0x1b8a381ccff05f1 0x50c40646e39a9e 0x16743b147358ede 0x40e0818a268e77) (w 0x1df613882a116d1 0x189a3d6c2830e25 0x2c023dec787032a 0x232c3bc487b84ae)) (q (w 0x7e418248e39492 0x23ae4888234860b 0x1d6a107c20f002d 0x280c43948ef8b46) (w 0x24162cf889491ff 0x21da483c59f1139 0x1dda486c86f0b3e 0x24463bc878113e2))) (q (q (w 0x3282332c22d0cc9 0x384653493185c2 0x252614c8c8a81c3 0x2c42259c4d10965) (w 0x70c61d44d189a6 0x14ce26985328387 0x17b24a9c19d1a39 0x65421c41918322)) (q (w 0xe460e383908873 0x11ba08cc1970231 0x13540e1446f8a1e 0x17b60ca8a228387) (w 0x75a30dc1a70c35 0x10141fb41d7832a 0x10661b8841892c7 0x34324c9c1451759))))) (q (q (q (q (w 0x17ec17c49ad85ba 0x26ce1ac85769363 0x26ee3d2818f0f05 0x313a4dec1df14c1) (w 0x1224dfc1df1342 0xcfc1df43a7874e 0x1ccc02f879c877f 0x99c4a8405f834a)) (q (w 0x77c64249c1807e 0x1d7a1dfc3bf1387 0x63c3bd49bb9376 0x27462cf88849397) (w 0x13de27b84f511c1 0x2212470c59f112d 0x2bac5b946278c4e 0x2766336893705f2))) (q (q (w 0xbe24edcc710c69 0x27be18889df8282 0x2f224ffc59d1031 0x18f46cd4a0f85ba) (w 0x193400181da9447 0xe0e085ff0cc2 0xc26784d318b5 0xbec11c822303d6)) (q (w 0xe0ff89030936 0x18e449e89f30cb6 0x126a0e0c14f0c6a 0x238445441eb84ea) (w 0x315c49c85e4899f 0x33ba326c1450926 0x2386087810d057a 0x36aa513c1450bc9)))) (q (q (q (w 0x338251cc09d0382 0x8ec17f4a3b8382 0xb0a530c27f0586 0x29ce0ef8a6784fe) (w 0x34e253bc28d1979 0x2943c94a7f813e 0x6ac3a64a8580ea 0x167c4624a91900a)) (q (w 0x2ac65008016954b 0x13e624884f91b05 0x1542240c4810f25 0x15ea2dac33d0b6a) (w 0x6bc0bc4ab3884e 0x69c0d08766956b 0x1e62240c481159f 0x1e8256bc8230342))) (q (q (w 0x167c572c82b0342 0x250c0d0869a95cf 0x2c461858618961b 0xcec2a8830909ed) (w 0x22f433e8639136e 0x2c4e4ec867c89ef 0x2eca376c6ed1879 0x167c4374b15813e)) (q (w 0x2cae18685b0962f 0x3a454f4b3f8922 0x2a7e14b8bb881d3 0x167c4158b2b1139) (w 0x7f44374b498866 0x1e625a8c59f1692 0x129a5aac7a30bca 0xebc5434b61943e))))))) (q (q (q (q (q (q (w 0x8dc0fc84df0a42 0xbe2543c09d046a 0x1a0c339833911ca 0x2d8e6568cbe91cb) (w 0x2aca5b5c3170edd 0x28cc2ae458f8b1e 0x2ace1cf83829467 0x1d72387c5250e1d)) (q (w 0x91c6764b7381f6 0x2e261858be6970b 0x37d25cbc5991539 0x17925cec16f0622) (w 0xb4c3f546ed8dda 0x21a42f2887885a7 0xaac3f44ba1914a 0x23fe47f88709757))) (q (q (w 0x25744c48ba1090a 0x1ab40f98616975b 0x10945be821b09aa 0x86e19c85d50862) (w 0x22f44388dab10c1 0xcec4eb867d03fe 0x185e06c821a884b 0x22404e8b9f007d)) (q (w 0x2e7e2d088a28d5b 0x1adc5dcc14f0909 0xc3430c4bc59196 0x1ce42028b9a9793) (w 0x21ba5e5c87f105a 0x103a5e9c7f30b4e 0x2e7c3fd44198832 0x28ce1358a32973f)))) (q (q (q (w 0x1d5c6738b430f39 0x1d125a1c7f510fe 0x1e743c987a91792 0x2164688872e9793) (w 0x2f5e42d879910c2 0x6a43ab8d090f39 0x2f6607d8ce88353 0x2f963fd85a71129)) (q (w 0x2f9e42d8d6310b1 0x2fae6748d6310fd 0x25ca56bcad710b5 0x6844164bef8342) (w 0x6844124bf390fe 0x1bb60a786ec97ef 0x19825fcc1990ead 0x7cc12d82af01a2))) (q (q (w 0x2df419c88cb05f2 0x1c6c342863d0bf6 0x208c0a7830d07ae 0x1e6442e886310b2) (w 0x2aec4a08a028cc3 0x21fc673879d061a 0x2fee413888110d6 0x3d4600c6bb11c9)) (q (w 0x2fde5fb879a9813 0x360260acbf30f45 0x288401f4c17864e 0x23ec6d585170112) (w 0x2bc431e89e90e66 0x2aec0a786bd0d72 0x21fc673879d0a4e 0x312510c88110d6))))) (q (q (q (q (w 0x2bcc40d4af184ca 0x30662d385a11026 0x1fd2619c9370bc9 0x280c0804c398b4e) (w 0x349261dc9370e22 0x3492620c3b519fe 0xed4628c1450622 0x20b40d5875c98b7)) (q (w 0x20bc20184be98cf 0x14b4535437b86f6 0x7cc3e1888d0862 0x2dec5018d830bae) (w 0x149c3864c69861a 0xdec634882f1406 0x1a142f283b50906 0x1b0c38e89370d9e))) (q (q (w 0xdee25c86c512ba 0x31a6412830d11fd 0x100c59acb350e31 0x1982635c87318d2) (w 0x1e4a330c86915ae 0xed41bd8abb167e 0x31de25c86c3126e 0xc3417d80d30435)) (q (w 0x20b40a788cb1772 0x257463b87a30f82 0x1a1431e85fb126e 0x12e436786c30d8a) (w 0x100c59a8a028437 0x2cd618681a10f4a 0x20bc3c98403176d 0x86c60a83b5166a)))) (q (q (q (w 0xbac433421b98d6 0xd24123854b0b5a 0xf5c2e88307068e 0x1b2436289b712ba) (w 0x218c43483030972 0x27564ea823687af 0x3ec1238b690fe1 0x1d4c4db8be70a9e)) (q (w 0x6c43648c3108f6 0xf5c25c81750366 0xdbc255845f0916 0x21a41818441094e) (w 0x353c3a943d790c6 0x12ac3cc83d70336 0x21cc6cb87a487af 0xed438685e4966b))) (q (q (w 0x244a386c71d126e 0x1cc43f98bb78122 0x30c4502824716d2 0x1b3c31e81750366) (w 0x255a5f3c6c9136e 0x24144514c158b42 0x316e0ff8c5a920b 0x1cc40ff830d1b75)) (q (w 0x310263bc871104a 0x53c3914c7b83fe 0xed41868d251b76 0x1adc55d4c7d83fe) (w 0xed463e879311f6 0xc3412984248d6f 0x1e8c4168739029e 0x109663b8c030d6e)))))) (q (q (q (q (q (w 0x1ade68c80fb1181 0x129a460c66715d1 0x2f5a1b8c36f06e2 0x1094411872f04a6) (w 0x16c44334425835a 0x2b2c39f4c7790b6 0x25dc1e085b10c6a 0x37c40a7830d18ee)) (q (w 0x31f60d6896912e6 0x24dc1e081d11575 0x2df433e867f0f1a 0x2f4c0d68c0503a3) (w 0x129c1f6855d048e 0x31f4579867b143e 0x31f620c848b147e 0x2f22641c30d18ed))) (q (q (w 0xed404c89371576 0x91c5be8bcb0cfa 0x77c5798c83190a 0x2f260d682f10916) (w 0x2f2e1f683c50a15 0x2f2433d8a1f094e 0x109401f841906e2 0x2b2a212cc7d0916)) (q (w 0x20b4395814f00ba 0x122c21288230f26 0x2574303405d835a 0x12ec36786c50d0a) (w 0x2094398830d080a 0x2dea212c85910d6 0x216c16883c10cfe 0x6b402e842485a3)))) (q (q (q (w 0x228a02ec48b0832 0x25dc2d887111866 0x15740a785250bae 0x7444b482d1048e) (w 0xc342458a3f15e6 0xbe42fc867285a3 0x15ec4b48275029e 0x129c21e84450b16)) (q (w 0x122c16883fd07ce 0x91c0e842d1861a 0xf9c1f68a3f0aba 0xb4433d8a1f094e) (w 0x2cfc3d441d18916 0xf0431a42d18f3a 0x31dc51c8dab10fe 0x1096186856305a2))) (q (q (w 0xfc2fcc2691385 0xbc42458af3084a 0x5a303c4d7054e 0x90c035845d006a) (w 0x9a462781df0576 0x15ec212828d007e 0x129c21e84450b16 0x122c26b860707ce)) (q (w 0xf9c5e54425854e 0x109433d8a1f094e 0x74602e837103a2 0x9a401f81ff1af1) (w 0xf9c1f6855d048e 0x1a1c33d8a1f094e 0x21c442c85b110ee 0xc340e8886b0f36))))) (q (q (q (q (w 0x29ba0e8c05d0916 0x157429285d10b5e 0xff41ff840104d2 0x36ac25d84b9007e) (w 0x24dc31e86c30e22 0x20b40a785e50d7a 0x208c40f88270f26 0x122c0e88829104a)) (q (w 0x28fa0e8c05d0ac6 0x162c4b444258f1a 0x109621283e7094e 0xb24050828d002d) (w 0x77c121806b0143 0x9a4212828d8216 0x1743ce8a85000e 0x10f4253442583a2))) (q (q (w 0x14942ae857b07ce 0x175c13482750afe 0x1c4401f82f90baa 0x1af449b81ff0bf6) (w 0x53c1da85e51a4a 0x1a303c48b17e6 0xf9c1f6855d04d2 0x2a1433d8a1f094e)) (q (w 0x174303879d084a 0x109618681d115ae 0x25ca303c5011855 0xa361348607051a) (w 0x2b7c303c2b30005 0xa3401f8c210936 0x2a14416856309ae 0x1faa146c793029e)))) (q (q (q (w 0x167c2d38833078a 0x209c14686739056 0x1af42fd8959076a 0x53c2f286b913d2) (w 0x122c4168ad70f26 0x1760e8805d084a 0x74402e8bf710d5 0x131c1f68b6080bb)) (q (w 0x21c36241d195ba 0x10145cd84bb048e 0xc343ce87990e46 0x17ec333857a810f) (w 0x129c38d843d088a 0x122c29283ed0bae 0x19fc33688c0851b 0x91c5be84258cfa))) (q (q (w 0x21c0a7828d0aba 0x21e186848b0832 0xb44333c3c502d1 0x19f445e8daa85a3) (w 0x91c1348b7d007e 0x20a61e889af0cdb 0x19b442d883716bd 0x24545bd466d848e)) (q (w 0x172413a82cb05f2 0x129c21e84450af6 0x16ac336855d07ce 0xb440a7828d1052) (w 0x1740e88563010e 0x199c1e54087861a 0x1fd2146c05d03a2 0x169c44282d1878a)))))))) (q (q (q (q (q (q (w 0xa340d0887d0b3e 0x21e02e81d1010e 0xa3620289331595 0x21c02e81d10ce5) (w 0x199e1f38706810f 0x19b62d383c50fe5 0x2fdc18685b110ee 0x21c435882510de)) (q (w 0x17602e81d10916 0x25dc6748c090bc9 0x2ee2043c14f10fe 0x270a339c14f1276) (w 0x1c1e306803f04ce 0xf2c178879d12d2 0x2bcc2c5840e9053 0x1746ad8828881f))) (q (q (w 0xfc04489808b17 0x18f46d588fb12ee 0x216c43f85e50d7a 0x1c1c3f84829829e) (w 0xbc441488670b42 0xcbc39348c18916 0x6cc4a8432f864e 0x24ee39f826b122b)) (q (w 0x24ec2d08707065d 0x122c41488c1051a 0x20a60a784ab05e2 0x2702460ca0f12ed) (w 0x168419789818c1a 0x634460819f1276 0x2f3a414c4ab1052 0x26be253893b87ce)))) (q (q (q (w 0x20a44e1c67b143e 0x28cc399482986e2 0x179435e863d1596 0x53c245885b10fe) (w 0x99c5eb803e9467 0x199c51fc24704d6 0xfc04e807694df 0x91c13582670e72)) (q (w 0x28cc537828d0cce 0x1de1f3814f0916 0xb4643e85a705a1 0x199c13586e30351) (w 0xb4433d8a1f094e 0x19ec50f84a700ee 0x1742c58829081e 0xfc048890280ef))) (q (q (w 0x91c13582670e66 0xf2a2c5c79d10b6 0x1746ad807703a2 0x5d416e89788dc7) (w 0x12ac306803f1382 0x74402e82b51202 0x744168482980ee 0x1fc2519c82900ee)) (q (w 0x217e42f83c50b4e 0x18341728979007d 0x6cc39b85a70e4e 0x9ac4a8417582ea) (w 0x260419785a70e6e 0x122c1468175065f 0x67c1974175829e 0x217c4c0c175031a))))) (q (q (q (q (w 0x12ac37188291466 0x1de03b81d100ba 0x1b8e33383431541 0x21ac17887071be1) (w 0x12a414c3711386 0x9ac0d9856116ee 0x12e1f783ed07ce 0x20a4207866d10dd)) (q (w 0x20a60e8890c8ac3 0x19b402e80770ac2 0x1dc2b081d110de 0x25fc5a8405d80ba) (w 0x2d8203bc8b11bea 0x1dc20786670cf6 0x36ac044803f04d2 0x2e8435e863d07e2))) (q (q (w 0x684146874105e2 0x1eac43c814f106a 0x1de245888710d2 0x169c45883c51005) (w 0x15860e8889d0b3e 0x227203bc05d00ee 0xbc42cf8df50e0e 0x241a336c8b1110e)) (q (w 0x22c4336870783a2 0x1d02336c07700ba 0x5d4253819f0096 0x12ac207867b143e) (w 0x21e43d58869110e 0x5d6336807700ba 0x12ac0ba81d11301 0x1eac43c8869110e)))) (q (q (q (w 0x176336807700ba 0x1de17c8af90ba9 0x365a0bac5630cc1 0x19b64b48b9f1876) (w 0x1ea429384031551 0xcda42fc7a30f4a 0xf040d085b10d8a 0x5d45fd821b10be)) (q (w 0x5d62458563061a 0x100c2938aa90435 0x209c4178833105a 0x158c24581751046) (w 0x26dc2d9812682eb 0x21dc4388c6b0e2e 0x21ac42c887318d2 0x5d602e848b02ea))) (q (q (w 0x1b14544895d0e11 0x6c461881d3049e 0xfc1df818d0366 0x219c1e889550c1a) (w 0xcde42d830310c6 0x1bbc25d8bbd1409 0x149c183870d0d86 0x4045cf866d0806)) (q (w 0x6c409145b392ee 0xfc36183bf031a 0x2cd444b860d126e 0x27c2336c2f11102) (w 0xefc35c803f13d2 0x1e7443e818d1576 0x1c261da82f11442 0x24a455d885f096d)))))) (q (q (w 0x217e3888719126e 0x17442d685af0719 0x149c384840310be 0xed42d9859f0cda) (w 0x12ca1c6c2f1066e 0x281426c81f50716 0x280c4db830f024e 0x2aec376885f0d72)) (w 0x1ea43e388a90806 0xcdc1da838d110a 0x38d85e2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(3,1425561),(4,14794586003383372562438),(13,1139544312495554748),(20,128450951049373550557331463),(23,62871485144761566481203340),(28,846779546229506194),(31,1425454),(32,381160117260342301880228378392609048100870),(33,4371425231985412696714233838344356115507191822),(37,75264524597062424673362065),(39,1562817797959811164),(40,100611824025647),(43,58639839069355527435075730),(46,76171292838830481576837179),(47,10470162465),(53,96768768655499),(56,111612913737874),(57,136351925583930),(58,864774697848676383),(59,7708093149182888012823166202634266),(60,1139547611231772898),(61,74962255937862865064173647),(66,586850076478031976435410927754),(67,337598989851786794968716192161769749479455),(71,1121528813870317752),(76,16308953241),(80,4929105909737411996040937256116362),(82,83569393803297),(83,129758144512204),(85,10551785325185745502233),(90,71334740848004539675189385),(94,710635920009830720334532567054),(100,1683603422718953213516427619811334),(102,58654213782778251633642296189116481565),(106,34456821090471478885957638),(107,1053928080819183644),(109,127242468005662085500534803),(112,103366643605651),(113,133606435250206),(114,8670843516337842946223),(115,1121530460587352215),(116,116010826260627),(118,9187577533131656716466),(121,1094478076094898330),(126,102266796187706),(127,1094504467595583563),(128,136355549462640),(129,101167351931027),(131,828762948495417479),(140,1072082975572320985181528924174),(145,106394622792095407274688544),(147,111225787599529900205940815),(149,264946977058585738679398121486),(150,10551974491763392094230),(158,136351656837136),(170,136354878455872),(174,126456052252696),(175,12483526811),(176,2629943),(180,15772074014),(183,136351656935452),(186,41875712506516145018311095489492131899),(192,1414234198319259674),(200,34156102417216046910119953),(210,85771571437601),(212,10201727009),(214,12886081569),(222,9150422813660022513722),(224,47688366808428672603897123629693132814),(225,37783396502000237560561704),(230,1819509227992186914),(232,9298253517067185266882),(233,106394770402076797124223008),(234,85772108308513),(235,3579078221848289452046),(236,10847144912193109426215),(237,10847144912192706764806),(245,94907281256061970101428255),(247,1134960438653182030),(248,1621361843598065703),(253,57491443542417847953778846112267059206),(254,9298194897145512566875),(256,1504253408134668358),(257,10994520702001000833034),(258,10994736874783114616842),(259,10994736881380184383498),(263,8670843515787013144710),(265,102258474082319),(269,39881586432801488901736946741258346555),(271,139104932790455),(274,212523165492200682788326650029407069528578917757329434),(277,16644980814),(279,1059696320886729280101571313679),(280,3288653839),(281,8892199941622528704664),(286,100067437764751),(295,1116976276981882958),(303,2028448957264014187378789499289617),(310,15436030048),(315,16242229326),(316,8855139800492855271457),(317,36272091640008663909163026),(318,307039355139028683867243692060),(324,102816686727315),(326,29319845682366284873023505),(341,126456319918135),(342,23878388113937700028153887),(344,9150638986442740342873),(346,16644882528),(352,9187347847351637565618),(360,1121529913314836576),(361,9150449851754151936057),(377,6491118844266153468700924303376398),(378,68612701957576669935296554),(385,1080992561818869838),(386,102816619380779),(393,11843318655411913613344),(407,72846267003338013719404560),(411,41875712499088503749446017378079703118),(415,8523265060698026549423),(416,9298275989428407902297),(431,136905506832571),(435,14794739153262386675778),(436,9335142504913780211913),(440,16913244361),(445,21924665601663726905742508694022516508416880893984),(446,1468229558448218118),(449,126457260597382),(452,517249969260297448407461202620828797698114),(454,343045836792533022714391719079870093549627),(456,111234457600773039487164461),(458,139104396075228),(460,1589821252104175642),(461,132506990485703),(464,1121528813870252208),(465,9335137998014409965762),(466,132506990485680),(467,1085464276884332678),(469,76171514199765411928932528),(476,106394622395774242019573792),(478,20771479611373918284407259527203119136),(479,70730683712514855479402656),(480,1032515439619671655611617468447),(481,8966158076143817539642),(482,136905506881719),(483,15705137290),(485,16644882462),(488,16644882510),(490,15571148995),(491,5111761502069392815090273767505979),(493,1139516820946133137),(494,1135043453593067613),(497,72539681625894416395108392),(498,3914970574576588225931615683215390),(504,10552672619530864033806),(517,1135009369000501275),(518,106115221397649),(519,623997044398305785206686851288),(524,138553297870992),(525,16107839632),(526,16443203723),(528,139104597016685),(530,794830952076856124832513220634),(533,133055135768722),(537,136354878406714),(539,2914887322415409610766),(540,2535548817783202240660741470543901),(541,133055471313042),(545,9187559539076998037683),(547,1135035756072149085),(548,29319845722916825407553565),(550,977397129965658290),(556,37783211944482009084559392),(560,1099011915446534354),(562,37783396411922745173213213),(567,109417121750045719400374346),(571,1121515617918664857),(572,106394769933672195751084064),(576,105563586043937),(587,136905507012792),(588,123314123386407213708361757),(589,94904624852840169098043423),(590,9335174030110903369933),(592,9187573052621773529262),(597,16913244316),(598,34156139337730741036646417),(600,1630361895557636173),(601,36271648864101101610532898),(602,1441253597462929440),(607,2535581007247682056356713288040480),(609,194620672491619),(610,194621209362531),(612,139104932995102),(613,16242229475),(614,16242262243),(615,136355549855856),(616,277331515939597768003812868140),(621,106662896787594),(626,104576031436796394391986205),(629,75264598474125005106340006),(635,26216945751939740300780551935304179265296927047712),(636,37783211944481459865616416),(637,13577348635934797078569),(638,76473745663678468708729019),(639,13282196222757367775272),(645,9150670557827942711496),(655,1062978719843827886),(664,136355684073592),(665,307042076882487431396084695084),(666,139104530219221),(674,1121502422369714342),(678,6862837363796154212368),(682,12214755358),(685,264948790484262715057731133471),(688,76171292811808883812614268),(690,1117012018358452376),(693,104575478007447634317598735),(704,124806851911818),(705,139100435980403),(706,702630266581557309),(707,1675407239156768852),(709,91282791580840072737194043),(711,139104530112690),(717,106115154444445),(724,1837534626316075062),(728,37783396411922745173442592),(729,41210936227051544232451984086809567291),(730,911220587444230069240163860512),(731,10551803340134145040398),(732,7708187196958688130282974519984208),(733,1094503364929478830),(734,16242229369),(737,131957033476281),(745,136349106462736),(750,76473745654662473696542925),(754,12765628834750780792858),(755,14351864145614343323654),(756,37783101309053563100954672),(757,14499438098204019736582),(758,3579078226246335963158),(759,14315123796898765725730),(760,14942159955973048975366),(761,15089733908562725388294),(762,1842027226129039394),(763,309519165923712737481087778833),(764,72846414748441684632526993),(765,3547451),(766,309519165923766794971811274812),(767,1769969632091111458),(768,136349106364432),(769,1089950282312065105),(770,3318025),(771,270909244806659200959247025986784533070030990513201166),(772,3219725),(773,32342344752912628957028366),(774,106115153797167),(775,3350797),(776,3481873),(777,10552375358862626512928),(778,3547409),(779,34714232176000836032636528504545024316930510831648),(780,4464548965583463874585),(781,4612122915974116999197),(782,3350805),(783,139104530301116),(784,32342344752912630030786589),(785,3449113),(786,3547417),(787,623996740063539188493866762271),(789,136355684155504),(790,3416349),(791,9298212957725321977899),(792,3547421),(793,3023135),(797,1292559484488826894),(798,3547423),(799,14499591248083033849922),(800,1819520227806593078),(801,3187043),(802,3187015),(803,3186983),(804,1139547611231617208),(805,3219811),(806,279806791223248854758038175773),(807,3350823),(808,136905506889911),(810,3350827),(811,750248187656341085507639566350),(813,3481903),(815,34155991687194967395319822),(816,623994323982949516602503708731),(817,828762948562706567),(818,1080969473349263407),(819,132505983885488),(820,3547447),(823,8892326058356624605360),(824,16644980966),(825,27808651527886044909617183),(826,131956831314032),(827,133057014972528),(828,3350845),(829,15705358563),(834,3547457),(835,5050916748228279694518374927654944),(836,1364644019581943840),(837,139104530219186),(838,14942313105852063088706),(839,124804368777350),(840,80273610948643),(841,15052993570294320398402),(842,80273610948709),(845,80273610948638),(846,20771215915288153484462613428554760226),(847,10552375305533225426966),(849,3481935),(850,3514703),(853,102265051127866),(854,7121190889709925294095),(855,1035908187906162790),(856,1085495067505336465),(858,2842945),(859,19647258425742143007178777),(861,3514715),(863,37783211944482009621430304),(864,1089951383434608754),(867,940939013525403965817992208413),(869,34156139369260889183739936),(870,1080944184179867760),(872,702641815480746012),(873,3579064710499651502097),(874,139104530219191),(879,2974017),(880,267427390867211961919565250574),(881,616567590699987023428794720417),(884,8928926761944420720733),(886,264946977058590268120166260767),(888,1121502422637977753),(889,9335115465721481019580),(890,16643940382),(891,117570471193471488694116358),(893,3416435),(895,36272091640008665385730114),(896,594274090083935931278956806284),(897,11585257889863274291250),(898,111526764432600378628030481),(899,76171292811808882335645817),(901,1053945679448522926),(902,1022571117394871315027036971067),(903,71633024136651145304473632),(905,1035929081647349934),(906,1562766664964194318),(910,3383659),(912,1139544862251368641),(914,134703127920800),(922,837755296490446875),(925,136349643333656),(932,136903694917816),(948,12483518599),(949,29319845686869884500361230),(958,75264672256576809529098384),(966,132506789003294),(982,1094501165637755054),(987,101167351906343),(990,623996740063539188497021026335),(998,136349105971216),(1001,1589832798117167152),(1002,1860037229746405402),(1004,16443097184),(1005,9150639005139001606187),(1006,309521584070576447957808676896),(1007,121509726724252),(1008,15089945614032249954338),(1011,911199133549191299056666550380),(1044,76171477315286114844033114),(1085,34155991763778151293124625),(1101,91280836198934013349773326),(1113,783705507583754289),(1114,13429788191944845393964),(1115,869298093920878737),(1116,12322934001327489499206),(1117,121510599205058),(1118,3383583),(1119,2629919),(1120,1116998821198667872),(1121,1117019159009239136),(1122,1117019161626460249),(1123,1072128614883190179116829851662),(1124,1117024659184681049),(1125,10551947470165694996502),(1126,16309305533),(1127,1292568830941724704),(1128,103366643826715),(1129,1094503917638443206),(1130,119310703411353),(1131,3383599),(1132,12986944725439260139551),(1133,29319698112917294823981078),(1134,279803768724178316658479456278),(1135,8855473062466563088465),(1136,56221876731643029735268410),(1137,10552240204141474078742),(1138,1059731987518848873676346228762),(1139,96218408665131),(1140,1058448728514674830),(1141,14508844018487257410519054),(1142,950360687183601812),(1143,126454038683672),(1144,309519165923712734181814820878),(1145,11806425149669892284448),(1146,1080949679992873053),(1147,14206428078128464511811598),(1148,3732416480631746550397719739105311),(1149,10551947470165694996494),(1150,86441775180659589822799886),(1151,114856808354456190638047292),(1152,16644882614),(1153,11142315338119512449038),(1154,136355147202666),(1156,8965991420966902775942),(1157,129207850967130),(1158,16644882522),(1159,109962371203209),(1160,109416420453971355838570524),(1161,10551974489564368805902),(1162,106114684526737),(1163,309514328670813196232205615135),(1164,1099011912359174291),(1165,1044962122311065775),(1166,136904768422041),(1167,1139547611231568050),(1168,1139543212648317130),(1169,19647258394216945615552526),(1170,3121505),(1171,9298212923638247186507),(1172,3514721),(1173,2892097),(1174,1121529914053157080),(1175,29319845686888028321480733),(1176,136904768413846),(1177,1292586425543950368),(1178,3121473),(1179,3383643),(1180,2892123),(1181,9150670554528803823816),(1182,3416379),(1183,2580767),(1184,3121499),(1185,864771402066083904),(1186,80273610948704),(1187,837749804301860922),(1188,12685074582),(1189,1040432131049119914),(1190,29319845722916825407553568),(1191,2292167328366708793777896890294289),(1192,12953452704),(1193,2398328957001978265617),(1194,16644489294),(1195,819735405792378934),(1196,3547439),(1197,1040432131183337622),(1198,3416445),(1199,3514655),(1200,136905573728409),(1201,12322861933837510909966),(1202,6510814431904284138174343830298638),(1203,14315123807345938333762),(1204,16644489246),(1205,103366643826827),(1206,1058448728581857446),(1207,1062978718233223343),(1208,136355683762240),(1209,136352328237120),(1210,16643784759),(1211,16644489312),(1212,1085473625686343855),(1213,1094504467595583658),(1214,19647258394225192422604814),(1217,3383631),(1218,2892111),(1219,29319698112943135964528654),(1220,3416411),(1221,1094503917571162290),(1222,9298280537558256320614),(1223,2744607),(1224,24181431293125797785845774),(1225,29319808829438023770046493),(1226,74957828291419567651356696),(1227,1044962120432017583),(1228,1040432130981970062),(1229,1134992872366907451),(1230,8486340029205837258813),(1231,8929061886975671803965),(1232,15503745190),(1233,19647110820264355939139598),(1234,2028466290842674116885172300431366),(1235,783706608773414958),(1236,80273610948686),(1237,85768349671451),(1238,139101174423712),(1239,76171477306276166810370248),(1240,1950091627960090650),(1241,134156727894211),(1242,132505715417264),(1243,3481969),(1244,16912711773),(1245,1080949682677350433),(1246,9150666051479267631279),(1247,1040432681274704047),(1248,132504104468526),(1250,1121502422705299616),(1251,37783211921949166198521888),(1252,1855518784631537696),(1253,702614320642777113),(1254,247607956756593337525648572422),(1255,1085484072456175761),(1256,16643842144),(1257,34458075586179676921987090),(1258,91282459710525253729247246),(1259,37781330205425513064038426),(1260,8377239354492949303023205873852442),(1261,5821517077318000517311196073009178),(1262,846779546028187787),(1263,11584825526706189361181),(1264,4612203982417885093917),(1265,129207784136843),(1266,10551893420373096783894),(1267,1139544312562671804),(1268,3481963),(1269,16980476124),(1270,139104597278913),(1271,11585118260681968443421),(1273,3416427),(1274,1080963972637270070),(1275,139102985756733),(1276,1085497268072218825),(1277,1139544860908855483),(1278,1657454966879428688),(1279,133053390200890),(1280,1990851),(1281,14020088508102268911676),(1282,13577366650333239574576),(1283,121510599155912),(1284,7822338328239730204809),(1285,16712007896),(1286,874060931337305936670510252112),(1287,106115154313373),(1288,136903694032953),(1289,9187577558973267247304),(1290,1058442130840731787),(1291,1094477526070509718),(1292,1094477526070542490),(1293,1562766114872803342),(1294,16309305554),(1295,133605831188693),(1296,4868357719150069374536425230786592),(1297,15975560461407943393311),(1298,1094498968359362743),(1299,104576031414278396255363101),(1300,27808651491856696322809878),(1301,2842927),(1302,1099011915513651410),(1303,1139547611298758872),(1304,11806479192865420607517),(1306,34155733486843123370377230),(1307,13356005721448725102666),(1308,18943669410329915909079727572120764447),(1309,212355140628075931116316942480199668457486),(1310,104576031414278396255133725),(1311,8892384591955559563323),(1312,32342381650910976496230442),(1313,16443203754),(1314,29319698112917294823981070),(1315,24181431311140196295327758),(1316,10551803340134145040406),(1317,68613440138143526198296711),(1318,12765709902292852490266),(1319,1562802403186245664),(1320,29319845736440270149648410),(1321,1099011914909311159),(1322,29319698112943136233275424),(1323,102815746965565),(1324,138553901629564),(1325,102816686727318),(1326,13577312604388730871887),(1327,133606435250386),(1328,6936818046012461818031),(1329,134702523932838),(1330,15975290227836303171606),(1331,102816686727334),(1332,12987052816778924392473),(1333,297140974715023048830106271778),(1334,1873550777474809888),(1336,1950076232918056982),(1337,1040434330609311919),(1338,98832748210268439733944326),(1339,133603012305043),(1340,100957333674368742474727496),(1341,5050916748228279694518374927663136),(1342,309517654397557380915957006361),(1343,1058442681200550027),(1344,1589839395724034140),(1345,1139516821147566234),(1346,105563317608481),(1347,50183144071409987215124336249617506330),(1349,1878069771338743868),(1350,1508768004824694864),(1351,73450729886136376067539078),(1352,7084387477404552478753),(1353,111225344855148633803726895),(1354,139104931938334),(1355,1562802403186180128),(1356,1139547611231781084),(1357,9187573055373639876808),(1358,1121530463808970968),(1359,16980345011),(1361,136905506963639),(1362,1117019161626615897),(1363,134156727894201),(1365,9150666051479267860680),(1366,1103508364825346222),(1367,129758143275051),(1368,133600461799558),(1369,128108541304966),(1370,56825306493165181198278796),(1371,134156727763127),(1372,136905506832567),(1373,12765561280205473407007),(1374,106115154460825),(1375,240188175867049786649616834577),(1376,3579082724901046706193),(1377,29319808829428677921341469),(1378,1121530463943065810),(1379,1630433372470599754),(1380,1121528814205984976),(1381,10551893412126692425745),(1382,101167352135815),(1383,85768417058849),(1384,1121530462130938039),(1385,1292583126337929242),(1386,123617277192009961460531234),(1387,12885540897),(1388,104576695564619044209549341),(1389,264946977058585738679398146062),(1390,8966180598543021744322),(1392,12550750362),(1393,134156727763091),(1394,1035933474257379361),(1395,1035933475532447777),(1396,1032515441575152628765896966170),(1397,134156726722611),(1398,16443203627),(1399,24181431311140196295327761),(1400,62871263851391074423652492),(1401,76171514199766513923891408),(1402,29319845686869884500394006),(1403,1121530463137759433),(1405,34156139369260888915304480),(1406,34155991763780352463994912),(1407,134156727894203),(1408,34155991763778151360233489),(1409,7158178960051690094726),(1410,76473524271223836979593404),(1411,73449401725068866288173190),(1412,11806353092076122865689),(1413,1139544860908806301),(1414,7084207325725359611937),(1415,7158129430352400441490),(1416,36573585126059735993524249),(1417,6511257670956995624020058755538970),(1418,1085463728873414795),(1419,15436030042),(1420,139104932790456),(1421,1288114707726852118),(1422,136903694131257),(1423,114857140314784724117061689),(1424,34155991687204313848217632),(1425,1121523865061171383),(1426,12765709898993713274909),(1427,1121528814205984944),(1428,869298094457725081),(1429,37783396411922745173434400),(1430,1878069771875745884),(1431,16309174371),(1432,12765628834750780817487),(1433,134156727763133),(1434,104580938338282792509104187),(1435,2028404388097205273935834830159878),(1436,98832305488410670100766730),(1437,139104932823228),(1438,1139532215182966941),(1440,1121528814003601438),(1441,579410950118593028835812794400),(1442,16241836062),(1443,2535566147130843000300927109513230),(1444,5111781307900025510752596957823008),(1445,10588994098295986184221),(1446,136904768463032),(1447,132506655146185),(1448,623996741687014832855541620768),(1449,1558361479949549659),(1450,12766200791903456444442),(1451,34155991763778153507848224),(1452,1094507216374653129),(1453,1094477526137757862),(1454,1099011915513651378),(1457,1094498966815826055),(1458,138554573168861),(1459,9298240006267967611082),(1460,1121502422705299632),(1461,6862891425685662310458),(1462,1139544862318362829),(1463,12282282134),(1464,136905573728345),(1465,8633760831917237985303),(1466,136903761952962),(1468,1121523865061171353),(1469,11806479192865622130720),(1470,11806479192865622065184),(1471,139104932921527),(1472,139104932823227),(1473,127006881423459),(1474,96218407903275),(1475,136905372786904),(1476,264938815628572115872812056590),(1477,136905573990583),(1478,136903694917815),(1479,1116992773347090489),(1480,103366643867802),(1481,102816619405466),(1482,139104597278877),(1483,1121528813870317781),(1484,1860030631871299598),(1485,309514329630138468605683433504),(1486,9298276005923229507643),(1487,136355146809450),(1488,12766281934764289785882),(1489,123615100291544634567647238),(1490,851739018086828855079337123847),(1491,122407096840658888262115334),(1492,14905419607257471377442),(1493,126456320933946),(1494,1032518163946133919180303859738),(1495,792729752825897095),(1496,29319808829436374502596625),(1497,1085463728873414798),(1498,1058449279075868826),(1499,86441775126610894857117713),(1500,12765561280206010277919),(1501,8633913992245169733770),(1503,29319845736440270149992480),(1504,129207784259722),(1505,29319698112943136232964110),(1506,27808651527885493341773846),(1507,37783211921949165929889821),(1510,136905506963643),(1512,10551947455322220896270),(1513,15436529754),(1514,1360178899908419598),(1516,2170445636063934492872013892542489),(1517,873796744135131270),(1518,2028404386888058061867123749240838),(1519,1121530461325639864),(1520,102816082509963),(1521,1040432681274695830),(1522,128658296979562),(1523,2164070049548364165185944521648094253276074401388327854105),(1524,8670987639222433071242),(1525,38882454405717718983980421916605538326),(1526,1035928531287326854),(1527,9150449851750460694559),(1528,1139544860371943580),(1530,8670811983992216232071),(1531,105559626563617),(1532,684599924280795167),(1533,72544183117864100927602747),(1534,1121528813870399654),(1535,873801142584434822),(1536,859185701154617269142688104474),(1537,9664061455),(1538,126456723587136),(1539,15436529742),(1541,15436529760),(1542,13577312602188029493265),(1543,131956831862896),(1544,34155733468823776722681870),(1545,100617260753031),(1546,819735405792379001),(1547,136902150979741),(1548,623994626214535076332345704503),(1549,12987070831177165439005),(1550,12322934001327489499150),(1551,1135039063265132714),(1553,163425616307353245215308726278),(1554,8929021365024385925136),(1555,1562793056464879630),(1556,133605830893746),(1557,1135039612953886896),(1558,12550873258),(1559,1053911039865626654),(1560,131951059804241),(1561,15237492540627860709402),(1562,9150287705671201398812),(1563,1116976276981891161),(1564,12214657120),(1566,12322906976431257542726),(1567,12322906976431257542670),(1568,386269634417324117662334672938),(1569,1139544862251368636),(1570,1139547611231781052),(1571,106115422945440),(1572,96768768532615),(1573,1058470169796796554),(1574,1058470170803527855),(1575,8523269561548874842287),(1576,37782326473734976247775261),(1577,139104932954299),(1578,1121530463741853880),(1579,12987016787981905813536),(1580,134705611301043),(1581,309517351981630540618521763869),(1582,15435980830),(1583,138544975421470),(1584,1094503917571219657),(1585,72846525446946367144100034),(1586,1139547611231772903),(1587,8633941001194523336737),(1588,940906974040006873023993561147),(1590,7969822190145430036616),(1591,100059182391311),(1592,8458230325792717672424338740191258),(1593,12987016787981637378080),(1594,1139545409590984898),(1596,2211030260196135593567107884056610),(1597,386269634417324117662334672943),(1598,41875611089516366602709361662291320891),(1599,139101174423728),(1600,1134986279256858705),(1602,1053944579198673062),(1603,106115490046128),(1604,136901480038550),(1606,101167351849095),(1607,75264635363083714307678375),(1608,75264635363083714307678358),(1609,7158129430351393734795),(1610,873798943158386822),(1612,1121530463808970936),(1613,79172421288017),(1614,101167352037523),(1615,134702523932822),(1617,13355924648408021327914),(1621,101167352135833),(1623,1089950282312196177),(1624,9298249016208954138736),(1625,1116978477884440669),(1626,500184299868763656465291255862),(1627,1012654900665982928595003260938),(1629,1094478076094898346),(1630,101167352135827),(1631,1094477526137757831),(1632,842274297670328455),(1634,1053969871388590215),(1635,15680241428791619756111),(1636,8855504632750777385130),(1637,824254950485901447),(1639,1040432681274720431),(1642,133606165790750),(1643,136905372786839),(1644,103916131205270),(1645,139104932995265),(1646,16242229430),(1647,85765866643483),(1648,10552240204141474078734),(1649,9187564043226314096814),(1650,1139547611231748280),(1651,7181434955),(1652,264946977058585753522872246294),(1653,1139516821147631786),(1656,15436529779),(1658,12214755424),(1660,16644980918),(1661,16643940448),(1662,16644980832),(1663,85768014356507),(1666,6862891406993494630427),(1671,264946673646399610962649014289),(1674,139104530219195),(1675,11806425149670160719904),(1676,11806208974138932191257),(1679,52779712503823),(1680,23878056036510077672480790),(1681,1099011913835569335),(1682,27808651491857247890653210),(1683,86441553675605619815735313),(1684,15975317252734481530905),(1685,20771215915288153484462613427749511202),(1686,11806461196059701379097),(1687,123315045737123898500644930),(1691,12064679585943883489314),(1693,106390084321065885076029457),(1694,252561531298705554139634548742),(1696,13577312602188029632529),(1698,96216797290539),(1701,96768768655375),(1703,12953297049),(1704,15200626076827052007456),(1706,1418650926796947470),(1708,136905573990593),(1709,136905506881729),(1713,309514329630138465305336471574),(1714,132504104624303),(1716,2170445636063934371261629612638225),(1717,126456052375695),(1719,12765583798204147130397),(1720,9335174030111171993776),(1721,1139547611231649980),(1728,136902151209120),(1729,14020088509750865256508),(1730,9335137999113586016450),(1731,1634859997224173600),(1732,1360184397399375886),(1734,1139543212648169648),(1736,1292559484488859662),(1738,8458542304514273450104985848602655),(1740,6368958896100940945218756199923752),(1742,1121528264047132851),(1743,16980476089),(1744,76473745663655377353769117),(1746,13577312602189237706800),(1747,1085494517279621265),(1748,12685074598),(1749,86441553765684210439553055),(1752,1121515066820583574),(1753,623997043955390235263103795302),(1754,9187527987483609186358),(1758,995398333932773533),(1761,136905573990553),(1762,139104932790425),(1763,76473450376141908490027165),(1766,1134986277444886544),(1768,16617195810013112751537708563945447430),(1769,1139540461117464759),(1771,13614206086488030568480),(1772,279807093454708262015361998880),(1775,8486475166888049688710),(1778,9298239962829606625341),(1779,1080949679992332315),(1780,13023910258534722691104),(1781,279803768724178326555694850080),(1782,126456052187152),(1784,16644489306),(1786,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6340d9828d0e71 0x53c01f8895077e 0x228c3d1860d0b3e 0xcdc2d9838d10fe) (w 0x174178848b0956 0x2445cc433782ea 0x315c39883770d86 0x14340c681b3132e)) (q (w 0x21bc01f83bf0f36 0x100c6f8859f0c1a 0x21dc255837110d6 0x5d419b885910e6) (w 0x5d602e82f10916 0x167c43e8ae516a1 0x1b1462b433785e2 0x20cc3d483c10342))) (q (q (w 0xcdc44288671152 0x5d402e848b03a2 0x6cc1468736866f 0x21f4507838d831a) (w 0x6cc146873e877f 0x167c4428a0f031a 0xf441e5814f077e 0xcdc25581d11202)) (q (w 0x2b7219bc1750916 0x21dc2cf886f16ca 0x5d419b88288b5b 0xcde1c984b282eb) (w 0x2eb417d861705f1 0x315c36786c50bf6 0x274a2d7cc57124a 0x120c25d85b38802)))) (q (q (q (w 0x19f434189371252 0x2df40f98a6a8c2f 0xdec21a861716f6 0x1754295852d076a) (w 0xffc2d9452b8bae 0x120c25d852d885e 0x1c4438c89371252 0xdee1da837b0a56)) (q (w 0x12dc09381f5066d 0x100c36186ef140a 0x20b441385270e1a 0xc3c3d98823105e) (w 0x34417c41f5861a 0x18d4465837b0bf6 0x53c1e081a10d7a 0x1f0c44687a5166a))) (q (q (w 0xcde41780d18ac6 0x53c0d084250b5d 0x1f0444f882d0f46 0xddc5c1437b8ac6) (w 0x26dc61e8513024e 0x1c4438b89830e3a 0xed450185270806 0x19841bd83370a57)) (q (w 0x135c0e881f517f6 0x16ac02e85630916 0x13c2f241f582ea 0x5dc062404f8a4e) (w 0xff43a981af0266 0x22407a811b0e5e 0x34ec25d82cb048e 0x2df447e88cb0972))))) (q (q (q (q (w 0x109431a86c516f6 0x2b5c186814f0782 0x216c43188230f32 0x137457240c58916) (w 0x1c7462b8c3d0a26 0x100c3888a0d1306 0xed40688a030a4e 0x3462d58bfb06f6)) (q (w 0x2a140bbc2e71955 0x1e943ce8c57066f 0x15cc17d814f02d2 0x24a42908b6703f2) (w 0x1c641f683e10bf6 0x11142ea84a70e36 0x12ac06280d10afe 0x122c02e817503ea))) (q (q (w 0xdc40fa81751426 0x25042f240d180ba 0x9d419b437b9406 0x17ec49482f918ae) (w 0x15fc2ea871b0e32 0x169c3f58a130916 0x1e4c4158827029e 0x7d40ba80d1105e)) (q (w 0x17425580c506e2 0xde41e486fe81a3 0x1bb40278435094e 0x19ec416821b143e) (w 0x20ac40f85630916 0x53c413882f0806 0x1d462b43378f26 0x2ee449b86c302ee)))) (q (q (q (w 0x10d6245841f052e 0x8341c1858108b9 0x147401f85731826 0xf8421a80510a42) (w 0xdc422284a707da 0x284c413805d105e 0x20ac2d387eb066e 0x314068830d0f26)) (q (w 0x1740fa84ab06e2 0x3652062c1750b56 0x7d631a80d1927a 0x13042fd81eb0af1) (w 0xed42f2855b0d7a 0x3ec5f541eb829e 0x66c07d88dc866f 0x156e61787a4886b))) (q (q (w 0x53c14685e50e71 0x24dc4ae85d10ab6 0x30c425d86c30d8a 0x16be0c681b31442) (w 0x3160ba8d5b0189 0xe3414685a70e4d 0x6cc0c6814f1816 0x24a45fb8c56871b)) (q (w 0x21ac0e88c690e32 0x17443988590916 0x15fc22c45b3818a 0x21ac2018a1317ee) (w 0x209418685b306e2 0x21cc42c81750916 0x360222cc05d018a 0x149c5068c57031a)))))) (q (q (q (q (q (w 0x122c0e8832710e2 0x100c255817508b2 0x314439885910d6 0x5d41b88a9b00ba) (w 0x2a5c55d40c580ba 0x11661da81758342 0x7443d58403114a 0x21e4434848b110e)) (q (w 0x17406288ab106a 0x107c6098dde8b67 0x2ee45098573007e 0x22c44018b671b56) (w 0x3d4452863d126e 0x1b3c361859f0b4e 0x12ec57a83af076a 0x100c0a781a102ea))) (q (q (w 0x22741b888870f56 0x21e424588350b66 0x314434805d1156 0x66c6a787648b67) (w 0x2e8449b86c318ae 0xa343a0461790d2 0x185a330c18d0366 0x221c3d5814f0ac2)) (q (w 0x21e445585b30956 0x176245805d018a 0x29b2062c21b17f5 0x22143d483c10342) (w 0xf04536421b9066 0x2d222b0c79915ae 0x86c1368ae705e2 0x16ce1658b088437)))) (q (q (q (w 0x216c42c85611045 0x19b659887a28ac3 0xbde17b82a91b31 0x89c17b81f90a41) (w 0x25745bd85d703e6 0x1b1426a86850bf6 0x12e44a686bf0d9e 0x95443942f7861a)) (q (w 0xf841f682f68ddb 0x1b6217bc48b08be 0x28fc1eb46098c12 0xc1c07d87f116d2) (w 0x18f42fd8d95030a 0x53c25c86cf0d8a 0x122c3a987990336 0x1c3454543d788be))) (q (q (w 0x149c25b86c30d8a 0x1bfe5f28c0f0806 0x1c2642c840310e5 0x19bc134809918f9) (w 0x158c2458561018a 0x11ec00388bb08be 0x1c5e02e844106e2 0x74449d821b0b59)) (q (w 0x122c23d8d4f0e2e 0x129c1b884ab08be 0x15da10dc05d0882 0x2bcc2ac867b0b7e) (w 0x158c06285608b5b 0x216c1eb8858818b 0x15ec148834687af 0x6341bd857f060e))))) (q (q (q (q (w 0x2204510814f009e 0x227a027c87f0f3a 0xed451b437b966a 0x1d7419b87fa8ac3) (w 0x13041bd85610f46 0x1b0c2bb89370e3a 0x16bc23c8c310afe 0x2f6219bc18d0366)) (q (w 0x227c3d287fd0336 0x1c3429544798ebe 0x36022d7c7a30ab6 0x17ec2d78d95060e) (w 0x12dc36786c30d8a 0x13c19b84790806 0x1445f1803e866f 0xcc4027833705ca))) (q (q (w 0xd2418388fe866f 0x1b145f3824712ba 0x66c20184b9097e 0x21ac438879b10e6) (w 0x1bfa23cc48b0eaa 0x13c19b867b1546 0xf5c255845108f2 0x129c1f685ad018a)) (q (w 0x117c22588bb0882 0x17410d84750916 0x20940a78792809f 0x1a142fd8b7d05fa) (w 0x302c54284b90d9e 0x16fc2bd82750506 0x122c3378559048e 0x14840fc88bb08be)))) (q (q (q (w 0xb1462c8c90818b 0x2dec12a82cb007e 0x1adc21289d70fea 0x22041868199029e) (w 0x21ac41387570f3a 0x1fac13a8c88866f 0x17ec0a785a705fa 0x1b3c41287931056)) (q (w 0xcdc54284b905ee 0x117c2b1848b018a 0x74410d847508a2 0x13c29081f90a3a) (w 0xfb41b8844b140e 0x31602e8441094e 0xbde4358dab0f39 0x257c49486130972))) (q (q (w 0xfc60182350cba 0x19bc0d4824704ce 0x117c178848b0096 0xb9422182c48097) (w 0x2245788726866f 0x23ec36980fb007e 0xe340a78d631b56 0x12dc367863d0336)) (q (w 0x5a40ae840317a6 0xcdc6058c07181e 0x14840fc80c50096 0x11d402781d10a3a) (w 0x281c1f683ef0436 0x12ac1b884a71176 0x110422f848b08a2 0x293c55d404b80ba))))))) (q (q (q (q (q (q (w 0x22941da87ab0342 0x20d4443887910d2 0x117c24588b10e0e 0x1eaa027c04b00ba) (w 0x24dc43c8ba1029e 0x1d940d584b90d86 0x316245845f08ea 0x22742d386511005)) (q (w 0x20d402780c503a2 0x13e02e804b110e 0xdc42558d4f08f5 0x316027805d0882) (w 0x1eac455814f0c2d 0x21e4245844b0b5a 0xcdc401421b87da 0x198436985a7065e))) (q (q (w 0x21e43d5814f113a 0x86c0e884510a3a 0x281c1f6804f018a 0x12ac1b88887094e) (w 0x110402588691176 0x12e245805d08be 0x2674185859f0f0d 0x240417888e5009f)) (q (w 0x1aec062c0f500bb 0x2e7a10dc5e519d2 0x24dc6f8816f144e 0xcde633887e865f) (w 0x5bc5cf864d12ed 0xc2c692438d8202 0x1dc4326882e87af 0x16843b14425905a)))) (q (q (q (w 0x2e3c18589c88887 0x11e60b78973065e 0x1dec3ce830b010d 0x2c443ae4087904e) (w 0x24dc2f287811146 0x1e7225fc1230d86 0x1204413877b0326 0x339c55d879c8903)) (q (w 0x2ee433645ad90fe 0x16fe5f789688b5f 0x1d4a043c08710b5 0x255418586190132) (w 0x184e41188670eee 0x1aec3a2810b11c9 0x25a418585e50c32 0x1d9c3c987a90f46))) (q (q (w 0x351419d461799fe 0x19f40038c410112 0xcbc23c830b0c16 0xcbe0b78973173e) (w 0x18643ae85f9000d 0x1e0445187390616 0x12d4642447985e2 0xfc5f1868503be)) (q (w 0x179451c80f50d7a 0xbc42b1847919d2 0xa9c67f828d09ae 0x12d6134824288f3) (w 0x182c01f808903be 0x20b43b8872b00a2 0x185c146832f08f2 0x33fc24580870c26))))) (q (q (q (q (w 0x15cc5898338865f 0x2f8c4de82c90596 0x1d4c003810b03be 0x1ddc4aa830b0c32) (w 0x11e667f882310ce 0xe3404c84bf0849 0x122c197808708f2 0x86c1e8408799fe)) (q (w 0x21c1e58155120a 0x369a043c48b19fe 0x288c22e421b84d2 0x294425c841f0d9e) (w 0x264127432f829e 0x255459e837f065e 0x122c42d879907a2 0xb242ba84ee884b))) (q (q (w 0xfc1bf845d03be 0x33a451c887d01ea 0x1e7459e85a10b3e 0x122c442897710fe) (w 0x11a46c344798ac6 0x1c0ff87450a32 0x2d3c4cb84c1007e 0x2cf41da837f0a06)) (q (w 0x122c3d487a312d2 0x2d3c56389f8897f 0x1ae41fe89e9167a 0x2e7c1da85e502ea) (w 0x5d60a7848b12e6 0xfc0038a390561 0xdfc281832f132e 0x5d415384d70ac6)))) (q (q (q (w 0x5d623c848b097e 0x26dc2da8d3714f1 0x1b0c36486851306 0xed42018c570d9e) (w 0x1e7c3c587a30f4a 0xac626b87930f52 0x25cc5cf840308b1 0x222c4d244598202)) (q (w 0x26c21780d30f82 0x23ec5dc85e51576 0x100c31e893715ea 0x48c46486cf0d86) (w 0x53c19784590132 0xe141bf81750562 0x109423c848b167a 0x19ec36a890081a7))) (q (q (w 0x34e025808701a6 0x1e740cc80990ead 0x25a20bac977104e 0x1c10d809908b2) (w 0xf2c0d081548563 0x2a1459e82b108b3 0x2b5c0d6848102ea 0x34e025848b01a6)) (q (w 0x1d540bac0991be1 0x21dc3bc830b0c32 0x1a2411c42b190d6 0x73c0ff809d186e) (w 0x265c276803f000e 0x1864183801a897f 0x12fc28180990eaa 0x37c42cf886f06fe)))))) (q (q (q (q (q (w 0x1e6c5fb82b1167a 0x21dc412886b10e2 0x12c24580d310b2 0x13e178804e81a7) (w 0x12a21d2c5370749 0x2b7426383ed0a6a 0x131c36a89768a6b 0x221413685738096)) (q (w 0xdbc3ef45b581a6 0x1e6420187a48bf3 0x185e4d886ce8c27 0x163c25d830704ea) (w 0x142c25483fd0de6 0x17e424585371276 0x42c494805c8cc3 0x186444b875b18ae))) (q (q (w 0x13e02789010b3e 0x315c57a89290189 0x198402788a90806 0x5541e883cb19be) (w 0x13e025848b0a6a 0x216402eca5d10e5 0x1b2449b89b71772 0xa5409a81230d86)) (q (w 0x13c41d6841f08ae 0x234c51685790522 0x2d641bf85250bb2 0x122c56e84c701c6) (w 0x13c25284a306ea 0x31602580d30b6a 0x1484543820d007d 0x231431c83af0cb6)))) (q (q (q (w 0x42c2c088cb1452 0xeb60a7890101ea 0x2c145dc83071801 0xcbc1d6845d083e) (w 0xe941cd80a7048e 0x29e0a789010a6e 0x42c57a807b065d 0x1ee0a780f508b6)) (q (w 0xcbe30f85d9156d 0x23945dc8307083e 0x315c3618929126e 0x53c053807b099e) (w 0x109448081550796 0x129425183750916 0x12c06985b5009e 0x29e062890d018a))) (q (q (w 0x131c2ec8aa718d9 0x2a14023845915ba 0x129425183750b6a 0x29c0c681ad0902) (w 0x30e2053c04b01a6 0x1e740cc875705ce 0x247a062c82710fa 0x2fc2069c4570522)) (q (w 0x138422e843d0532 0x16242e2839b954e 0x2a9a1d2c64901a6 0x19241d283ad8cf6) (w 0x7ac3ce43a58b12 0x7ae43f886b10b6 0xe9459e85050759 0x29c2c485c50c92))))) (q (q (q (q (w 0x14dc6cf43a58096 0x19242fc85351426 0x24dc6a843ad8b12 0x303c0b48bb9180e) (w 0xc1c2928b0488b3 0x1a144db833914ba 0x21cc62b86cf0d92 0xb4422c8859104a)) (q (w 0x171427886490596 0x312168c41f0b12 0x37141e282d1150a 0x141c282839f08ba) (w 0xe941d684a5167a 0x162432485c501a6 0x29e025848b014e 0x286a062c38d1be1))) (q (q (w 0x2402168c5af029e 0x35942c7439f8a6a 0xe9613386670952 0x5bc4aa862112d1) (w 0x37c422cc977173e 0x28721d2c3a5007e 0xe9405344e18cf6 0xca437943a58096)) (q (w 0x142e29a85370a16 0x17e402580a7074a 0x25a40ca838c874b 0x37c44bb816f12aa) (w 0xe7e025839f071b 0x16bc21243a5874a 0x15ec361841f126e 0x16446b28b430772)))) (q (q (q (w 0xd240c681b30362 0xe94195848b04ce 0x7921dcc04b014e 0xdfc22e84ed006e) (w 0xde59e84e10a06 0x53c04e860705a1 0x2e7c4b484d70936 0x25642fd89e91202)) (q (w 0x25542d786bd0d72 0xee401f8037083e 0xe9402585630916 0x22dc0d440379be2) (w 0xee609182d1831a 0xdc24dc32b0035 0xde02580a7074a 0x26dc270c4f114b9))) (q (q (w 0xdfc364852509d2 0x4041dc8add098e 0x122c4bb890112aa 0xcac59e89e71a9e) (w 0xf6c13845b58096 0x131c2ec8aa7068a 0x279c2da890115ba 0xdc1edc04b0656)) (q (w 0x31fa01bc0a7074a 0x18340f543a584ce 0x122c1d2803f0b22 0x183443541eb8096) (w 0x12c28581ea8b6b 0x1ab467041eb8bf2 0x1ccc285c63d03be 0x167c0c886bd10fa)))))))) (q (q (q (q (q (q (q (w 0x1dec440879d0b5a 0x63c442887f10b6 0x6463bd879d0eae 0x24dc4ec80d7090d) (w 0x6440ea81230d86 0x33fc00d83070bb6 0x142c39840d78916 0x167c36986cf10de)) (q (w 0x30dc0ea812319be 0x216443b886b0f36 0x35e245809901ae 0x2740c7859f1475) (w 0x216c3bd879d0eae 0x144442887f10d6 0x158c06b803f000e 0x304a06bc2a70662))) (q (q (w 0x107c22e83830506 0x1ec3618937090a 0x75409183d10796 0x17e42458099056a) (w 0xdc0f580d70a6a 0x64667f804b014e 0x64401f80510569 0x7ac06b85350662)) (q (w 0x243402580a7006e 0x12c0f580d70a6a 0x230206bc037014e 0x14442d8479031a) (w 0xdc1d2803f0662 0x64602580a701ae 0x16d20f5c32b13cd 0xe9401f81eb0322)))) (q (q (q (w 0x35c01b80a70096 0x307459c8a788323 0xed461e815302a2 0x1e2c3d18b550b3e) (w 0x100c2d783510f52 0x11741bf89048707 0xe0c0a7807b0bca 0xdec20f8b3d070a)) (q (w 0x1b0c4c189370b5e 0xb4421284790772 0xcac01b8b290916 0x12c0c880a701ae) (w 0x17ec4f4800280f7 0x27435e86b912b2 0x1e742d6859f029e 0x144442887f10b6))) (q (q (w 0x158c245807b007e 0xdc15380a70662 0x1ee0d988b68007 0x53c2b9859f077d) (w 0xe96442885b0f3a 0x131c4de44258916 0xefc146860088f3 0x11e41e883cb029e)) (q (w 0x122c168807b084a 0xb46025832b1652 0xb4401f80510749 0x35c198848b0006) (w 0xe0c880a7006e 0x17ac34b859f06f9 0xfe40a5814701f2 0x1cc40488acb0312))))) (q (q (q (q (w 0x1b0c03d863d1306 0x66c1c2803f0d9e 0x2cf43068403096e 0x21cc3cd8c370eaa) (w 0x1eec42c887710d6 0x2ca40c880031076 0x122c01b80d70656 0x3562001c04b014e)) (q (w 0x12c05380030b12 0x17e429a893a8007 0x91c17a84ec806f 0x19bc1d4839d169e) (w 0x7fc1da88bb167a 0xfc4808b9f12aa 0x35e49488e4814f 0x318413641478972))) (q (q (w 0x13140df85188297 0x54c0a8864b0bd6 0x17941a680210d2e 0x24dc38e88b914f2) (w 0x28d425b86c31306 0x40426b83b50806 0x5464808b9f12aa 0x265c25c8de9007d)) (q (w 0x1d4c1e881ab05b2 0x54e411886710c6 0x21bc01f89971be1 0xad20c8c59f1bd6) (w 0x12c0438535009e 0xac4412404f8902 0xfa027c48b009e 0x167c43e8a39132e)))) (q (q (q (w 0x221443f8977054e 0x6640a5879d10b6 0x2214413879d0eae 0xcf2043c3a90ac6) (w 0x15ec1418973171e 0x19bc2ac82470bb2 0x265c48241ab9176 0x53c6d585e5007e)) (q (w 0x5440a9837b0706 0xea41c285630356 0x260c367863d0d0a 0x2a1425c86c3126e) (w 0x129446a808708be 0x113c225804f167a 0x54e245804b0006 0x53c4728307065d))) (q (q (w 0x31840aa83cb1202 0x2a1425c892902a6 0x113c22f848b010e 0x129446a8b3d08a2) (w 0xc225804b009e 0x19bc0c88872810f 0x1b3c342833d048e 0x2fdc3aa84b905b2)) (q (w 0x216443b882510d6 0x2cf446a83a9010e 0x113c45d804f094a 0xc22f804b0916) (w 0x199c1338006809f 0x11042fc84a908f6 0x162a043c04f0006 0xdd44da85ad1456)))))) (q (q (q (q (q (w 0x122c04384a510fe 0x12c02780030882 0x11ec04c897682a7 0x126c00184410bf2) (w 0x54e025804f02a6 0x12c0a985350569 0x6440a58b3c8323 0x12c0018153110a)) (q (w 0x21c04c838c8297 0xc22085f908f6 0xfc02880a6810f 0x52c19889b504ce) (w 0x21c025804f167a 0x158c0a840a78006 0xed40a787d482a3 0x24141e883cb0d86))) (q (q (w 0x14401f83b9132e 0xea41ce80a702a2 0xcac59e88d5070a 0x117c2458087094a) (w 0x12c02783310006 0x2641cf40878296 0x17e4254847b006e 0x21c00184410096)) (q (w 0x144168803e806f 0xdc25283a307b6 0xc025814b010e 0x11ea01bc04f0662) (w 0xc22085f902ea 0x12fc437404f806e 0x1e6c0cd8df10b3e 0x23541d4839d0eaa)))) (q (q (q (w 0x21c402784a5167a 0xc43588590916 0x13e01b88770096 0x2c5a043c535162d) (w 0x13c0438b3d18c2 0xc025803710ee 0x13e225857a806f 0x33fc3818aeb0909)) (q (w 0x1b0c49b86cf0bf6 0x1624149804e810f 0x12c2c4844117e2 0x11c459e8003006e) (w 0xe0258003006e 0xde1b5836d094d 0x2ab2001ca010005 0x12e4808a530516))) (q (q (w 0x1ca4027c1431ad1 0x202c40a876f0f22 0x52e2c28868814f 0x1e244528a3d0f55) (w 0x50c055415190d2 0x1ddc59287988157 0x1e0459287a282a7 0x54e2418153076a)) (q (w 0x5d63bb8bd10f31 0x227c3d28de7168d 0x1104579847a8323 0x101455f41ab86e2) (w 0x9b64ee8b06837f 0x2e9a158c2850601 0x1a7c0c38ba901f2 0x1b3c342863d067a))))) (q (q (q (q (w 0x206c0de82d90972 0x1e44109880f0e9a 0x1ec44088807100a 0x15404680c885a3) (w 0x24dc1fb84830bca 0x101425d86c31306 0x2384050408d876a 0x77c627824300d6)) (q (w 0x199c5ba40a184d2 0x1fa42d0881b081e 0x6fc39482690142 0xed4407848b0f22) (w 0x6843c840c9902a 0x201440780c905eb 0x1c8a064c0031016 0x1e8c3ca878b011a))) (q (q (w 0x6fc1da8b9e811b 0x25dc4aa808d027a 0xc25581650916 0x2ac41048c2c811b) (w 0x304c1648b5b021a 0x2340dfc28b03be 0x23620c8af30192 0x9b2197c1e1175d)) (q (w 0x9a41978bff0642 0x12ac064808d06db 0x2341b681ac811b 0x37c2046c4ab0192) (w 0x203420c8af3037e 0x234406836d0006 0xb42046c4ab0006 0x23401f848b000e)))) (q (q (q (w 0x22ec20740c98006 0x32606481bf95e6 0x16c4168c3070561 0x2745cf812b0276) (w 0x12e21b6c48b007e 0x1b0c24183f70a5a 0x18e445e89890d46 0x1c3b1437b8c6a)) (q (w 0x2244400837b1226 0xed4095814906da 0x25544b4809d173e 0x32401f89770ac6) (w 0x37d44b9848b011a 0x78c0878a16811b 0x3cc0378b028257 0x4ac190836d9976))) (q (q (w 0x324255808d06f7 0x129c1f381aa811b 0x326207844108ea 0xc1c2d8408d811a) (w 0x21dc6f8812b06da 0x209443581bf101a 0xc245808d10f2 0xbd4407408d8956)) (q (w 0x16fc4bb41ab900a 0x2340d5837b011a 0x23606480030956 0x19ec50f8371135d) (w 0x2a8c3f441ab811a 0xc25383e71832 0x6ac046867b143e 0x23433d81ab179a))))))) (q (q (q (q (q (q (w 0x11146b2857a811b 0x99c33384a7087a 0x203c30680fc8357 0xc04681ab007e) (w 0x16ea07ec0031036 0x6ac07e81bf863a 0x1fa207ec4ab011a 0x129c30683e71832)) (q (w 0x287c5e6803f101e 0x6ac07e80c90cf6 0x70a046c08d0006 0x1c442b085d109f6) (w 0x1ae449b89b713d2 0xed42fe8483062a 0x16e409340c98a4e 0x1c7449486ef0e22))) (q (q (w 0x3f620185270dca 0x203c07e8b2f0ac1 0x205c40d80c9083e 0x202c40a881d100a) (w 0x3312064c4d70916 0x70e0f081ab8a1a 0x9b417ac1590d1d 0x32419081c313ba)) (q (w 0x70c5558a1c8387 0x2e3c6f581008387 0x25544bb8973150a 0x122c1bd803f000e) (w 0x23406483710386 0x2812064c0030956 0x24a43778c57066a 0x70e20186e50e3a)))) (q (q (q (w 0x281402c8c330ddd 0x1b5c32a87e10406 0x70c51b8517098a 0x14ac2938403062a) (w 0x201440b880f076a 0x202c40a8811103a 0xcd611684d70f62 0x21a443083030a29)) (q (w 0x227c19b8c5686f7 0x1b0c1bd8a4110fe 0x1ae449b82ed13d2 0xbfc09d81f9090a) (w 0x172419084c10602 0xd7c20f85750ae2 0x112c1af43378916 0x158c19a833706f7))) (q (q (w 0x78427743378916 0x2c0c13643838702 0xcdc5e6426d93ba 0xc2b1848b066a) (w 0xcd625580c9011a 0x95420181c30bd1 0x205c407803f0ac2 0x202c40a881d100a)) (q (w 0xbd60ad82f4866f 0xcda1c6c55b1bb1 0x122c00184c106be 0xe742ba870a873b) (w 0x122c00184c1066e 0xc8404680c9066a 0x23425584c1066e 0xcde19a848b0006))))) (q (q (q (q (w 0x149c6ec80071521 0x201440b880f007e 0x2f344058815103a 0x3ec4f2439d8916) (w 0xe7e3fe87a50ebe 0x32419a83370739 0x315a064c08d0006 0x2fdc6eb43359252)) (q (w 0x78427684f114ba 0x149c190826d0702 0x376219bc87310e2 0x21ac19b87d717ee) (w 0x209443888730a4e 0x32442c8879101a 0x23425580030916 0x251c02682028193))) (q (q (w 0xe0c36b84290caa 0x1304262821d143a 0x14ac07e8a370a2e 0x206c40783b50a4e) (w 0x202c40a881d102e 0x8b426b85630916 0x78428684ec81fb 0x3f418e826d0702)) (q (w 0xfc306807281fb 0xdc407e81bf101e 0x32404684ab0006 0x7840d5838281fb) (w 0x37c20d5c31d04da 0x21ac0d587d70c1a 0xc07e880d06e2 0x3f6064808d0956)))) (q (q (q (w 0x1e4403d8ac10e51 0x6ae1da852b060e 0x117c5bc86ef09c1 0x307451a874d1306) (w 0x202c3c88213086a 0x6ac01f860d0fd2 0x205c40783b50a4e 0x6ae4058815103a)) (q (w 0xc7415881711b01 0x6ae24581ab02e3 0x3f40d581711019 0x23425580030192) (w 0x9b45b18900811b 0x12ac046867b0866 0x294c48040c98006 0x12a07ec67b0542))) (q (q (w 0x19ec21980fd0192 0x1fa2025c003011a 0x19ec4098aa30b4e 0x23433d8003179a) (w 0x744219404b8096 0x25ba046c0030096 0x2402064c3ed07c2 0x129c21e84451a46)) (q (w 0x23402581d10192 0x12c0e8890081fb 0x10f42228d2282e3 0x1b3c091879c8357) (w 0x199460188c711d6 0x3cc380813b035a 0x285c66c81cf0066 0x148422b81f9151e)))))) (q (q (q (q (q (w 0x1c6de803f1276 0xf9c1b884ab0916 0x129c1f083ef07da 0x7440d58aad1a46) (w 0x15a0dfc28b0096 0x10a40df831d05ba 0x5c41458aad1a46 0x12ac04680fd03a2)) (q (w 0xc5d5408d8096 0x226a07ec04b03a2 0x61c1fc813b09be 0x1fe44ac863d1306) (w 0x10d40cd86cf0d86 0x5a40ae84b7013a 0x301c6078c0b0806 0x10f41af415d863a))) (q (q (w 0x3240dfc4a702e3 0xc8414288d08407 0x7e40b4809d11d6 0xf843338521048e) (w 0x2a140b884a707da 0x1c01f8c071816 0x7445d584ab0406 0x80e001804b011a)) (q (w 0x129c5ba84451425 0x284457e42b186e2 0x302c05282551bd6 0xdec6038c05181e) (w 0xac40648007007e 0xc2458bab0406 0x80e02581d1011a 0xdec0df86e31b01)))) (q (q (q (w 0x117c54d41bf863a 0xac4064803f02ba 0x80c07e86f1037e 0xdc404684ab0916) (w 0xf12025c04b03a2 0x12e025808d0ca2 0x23612a82130469 0x202c3c882130c15)) (q (w 0xc1c1678d288193 0x12e45f8874d0d9e 0x122c22f844108ea 0x3f6407876f034e) (w 0x19242e280d30735 0x162440287e901fa 0x2cf45ba8af681a7 0x162415580d3094a))) (q (q (w 0xc3f4804b00e6 0x3f6001807281a7 0x1e442728195152d 0x2054406848b0ede) (w 0x12c66d88170806 0xaaa0aec0031016 0x129459e8b7515ee 0x34c07e858902ba)) (q (w 0xc40787e90096 0x3f463282aa81a7 0x12c00187e901a6 0x24413189a281a7) (w 0x24242c784a881fb 0x9a419782090cce 0x22439f815d9766 0xed43f2860b1582))))) (q (q (q (q (w 0x11640b785a112d2 0x12c2458977173e 0x6fe6f8895501a6 0x13920e8c5a110ed) (w 0x5bc4b48c571272 0x7444bb8b9f0202 0x122c0df848112aa 0x1c9c0ae87ca837f)) (q (w 0x182c5608089013a 0x1fd43b6848b0f1e 0x1e3a0aec7f3076a 0x1b0c49b81d1947a) (w 0x69c0ae87fd18ae 0x1db43fa87fb0fd6 0x122c0df87f30fe2 0x57648080d30096))) (q (q (w 0x6fe48085350095 0x6843d4415d82ba 0x6843c74203910a 0x140c00d42ab8fea) (w 0x9b40f08383198a 0x18f437342b1864a 0x1d8c04e846f1226 0x2e7c2d08969076a)) (q (w 0xcde5a789771be2 0x37ac367863d073d 0x2e3c19b89750246 0x1b0c38e846e866f) (w 0x11a43fe84b9169e 0x1fec3a58deb076a 0xcdc3f988010fea 0xfc0038b8f12aa)))) (q (q (q (w 0x2cf448083250562 0x122c02580d302ba 0xac433d8d14866f 0x2945fc879c86f7) (w 0x2cf419b837b000e 0x296025815d01a6 0x29448084c71a29 0x2964b9804b01a6)) (q (w 0x199c25482850b1d 0x57618f82330686 0x5741a482670b75 0x29418f801b063e) (w 0x25e20aec04b01a6 0x6c18f823385d2 0x29418f815d000e 0x24020aec04b01a6))) (q (q (w 0x34c0ae8b3d0562 0x29418f85bb0096 0x6fc0aec04b01a6 0x345428d8d9e837f) (w 0x33ac6de83470563 0x5740df8285063e 0x29602580d3014a 0x2fc20aec3b51581)) (q (w 0x34c2c481710646 0x247a0b8c04b014a 0x141c2a041bf8896 0xcde2c48b750b8a) (w 0xcdc03c851b1859 0xc9459e84a51b42 0x5c425284a309fa 0x1e602580d3014a))))))))) (q (q (q (q (q (q (q (q (w 0x315c21980a1102d 0x28f401f89370d86 0x20543c880a70192 0x20143b781a71016) (w 0x203403c848b101e 0x27437040a58006 0xfc29281cf048e 0x27e42768da70982)) (q (w 0xdfc5a785030142 0x2b043948433082e 0x28640788150f22 0x120c04b809b14e9) (w 0x24dc60e8a790bca 0x315c361859f1306 0x68405088170806 0x206c40387b10f22))) (q (q (w 0x203c40a83b5100a 0x202c0528b3d070a 0x12c001848b101a 0x309c24140a180f2) (w 0x1bc65d40a5876a 0xfb46e940a781e6 0x6ac02580c98952 0x852069c0790142)) (q (w 0xdb465d80a71826 0x28414580d3064a 0x10ca050c0790096 0x28402580a78a6a) (w 0x13c457d40d38006 0x234c2928817037a 0xdfc56e8b590132 0xc407880b00f2)))) (q (q (q (w 0x6840698b3d0866 0xc402880f0f22 0x322069c0a10096 0x32602580790356) (w 0xdb465d82b1197d 0x28406980c9064a 0x1ea050c0790096 0x24dc272876f0656)) (q (w 0x6f40cd84b90d86 0xfc39480990e9a 0x203c3c880511582 0x202c198848b076a) (w 0x34c053881481a7 0x1e4050804b101a 0x11e421940a78006 0x14401f80a703d6))) (q (q (w 0x20340698815101e 0x28402583310006 0x36f44d640a780f2 0x284053828b0192) (w 0xf12050c0790096 0x1b0c25c80a788be 0x202c3c88a3d126e 0x12945ba83c48193)) (q (w 0x684064876f01a7 0x122c40a880f0f22 0x203402580a100f2 0xeb2064c003100a) (w 0x2841348d8d1176 0xb843d641718096 0x284069853502e2 0x284a0b8c04b00f2))))) (q (q (q (q (w 0xa3439481710ca2 0x14d43c88acf0286 0x34c3b7880f0bf2 0x203440588050192) (w 0x162403c80030916 0x1922064c04b0142 0xa2c69182e1089a 0xca462240d38b12)) (q (w 0x3245688b7507da 0x1e4050858901a6 0x289460a404b8096 0xd640078013002a) (w 0x15dc2c4885506b6 0xd6c1ac8809006e 0x22b2001c0030096 0x325201bc5a10b4a))) (q (q (w 0x1ea2025c2c91826 0x30b416240798c4e 0xc466540a184fe 0x32617587488063) (w 0xd12069c35b1365 0x125462841718526 0x1e8c63d87908357 0x1dba0f5c7990f36)) (q (w 0x2034405881515b6 0xac61498712842b 0x7a403580a30485 0x8fc6b582408147) (w 0x6144658d048657 0xd0e0488188866f 0x15442a782290965 0x2bd40a1887486f7)))) (q (q (q (w 0x1d8407d88650806 0x6d44418b450f0a 0xdfe0c682a70366 0xab412a896511e5) (w 0x220a156c09d04aa 0x1c942e443858806 0xdc23a82ef0737 0x2440eb8874873b)) (q (w 0x32bc4418b450f0a 0xe740da81b10e7a 0x3374177808f114e 0xdc23a8865054e) (w 0x18f41a187a68363 0x350459086f9055e 0x219439e8caf04c6 0x229c0c681b11062))) (q (q (w 0xa9c66e8475011e 0x124c43a42ef806e 0xe7e18b85d4873b 0xe7c1d1c597115d) (w 0xe7462b86c512ba 0xbbc0d787851106 0x6340d8883110ca 0x17242bf808f114e)) (q (w 0xdc23a85cb09e2 0xdc17682a719ba 0x1b0c2ff804285df 0x22f418a86110d46) (w 0x98c1a189230c72 0xa8c2e440438122 0x4cc1518960862b 0xbbc01b82ed08ea)))))) (q (q (q (q (q (w 0xce418988a685df 0xa9c66e803714f6 0x124443a431390ca 0xea61768036874b) (w 0xc343c289dd1031 0x22821d6c307062e 0xcec501824714fe 0x10c342895d0e7a)) (q (w 0x315c16686cf0d8a 0x4443e2888f0626 0xab401f83ad01ea 0x2d1466e808f114e) (w 0x41436083a910ca 0x6c441882ef0212 0xe94153803708ea 0x371445740439106))) (q (q (w 0x10e01b84750086 0x10c5a281a11105 0x10e15381b11062 0x1654233869d115d) (w 0xdd425d88d9153a 0x34641f483fd16ea 0x1b0c6d38b270abe 0x1404123824d0cfa)) (q (w 0x229c4d1873d117a 0xab404e895313ca 0x1f14427888f10a2 0x21941538cdd006e) (w 0x1d840cc82cf01f6 0xdd2084c8830086 0x157c1f48b75172e 0x140410d8269164e)))) (q (q (q (w 0x42401f803710a2 0x4261538cdd168a 0x59c0d8c17d0f09 0x3464092830701d6) (w 0x4ec36786850c4a 0x22ec46d84bd07d6 0xdc428845f16ea 0x1d840cc82cf01f6)) (q (w 0x1f8434940eb8086 0x1a4a0b3c46308ce 0x273210dc46308ce 0x49404b809b0196) (w 0x1b3c31e86251226 0x49607d88db097a 0x223c12d826102ce 0x66416787c5109e))) (q (q (w 0x220c20180430ec2 0x282a166c3c910ca 0x13c449488d908be 0xb3419e8b210d06) (w 0x1d840cc82cf006e 0x219444184030086 0x2c842788a0a859b 0x59a177c4030332)) (q (w 0xb345ba82ef0f8a 0x1d84167888310a2 0x213c01b88650086 0xf3c52e4167911e) (w 0x1b244c189b714f2 0x29e2189c4030d86 0x315c1e683d9151a 0x1a6436e84ff0626))))) (q (q (q (q (w 0x66413087e10806 0x21445ba82ef0f8a 0x1d841678883114e 0xdc2d088650086) (w 0x119c0b3888f0b4e 0x10c3b08883059a 0x96c1308125114e 0x100c1668b7505de)) (q (w 0x223c4288109114e 0x219401b87c5109e 0x10c3b08199059e 0x4261538b451106) (w 0x14042af80eb170d 0x3f44d188a7048e 0x42439e86030122 0xdc16781991106))) (q (q (w 0x2d1407d886519ba 0x3ae0218761054e 0x219420283a50975 0x22f43618883115e) (w 0x219404881970312 0x426021876101f6 0x10541ba8b750191 0x1cf413586b11b4e)) (q (w 0x21442808cdb0212 0x3261538cdd006e 0x4260d986e906fd 0xfc61282eb0695) (w 0x59e418809d024b 0x20c401b82eb0735 0xb340848882859b 0x20c406488a7115e)))) (q (q (q (w 0x1cf41538b4501d6 0xb361ce87848213 0x229c0d9837f1106 0x2d1407588310192) (w 0x144445a42ef854e 0x94412584ff14ba 0x9c0928d2111ee 0x1b6c375869706fa)) (q (w 0x118c233868d0c7e 0xfdc62b84bd079a 0x26dc35186c307f2 0x244c0cd8639117a) (w 0xbbc1c281671106 0x213c44781090b9a 0x21942d080370b4e 0x229c021876101f6))) (q (q (w 0x2d1407588310192 0xdfa084c73d054e 0x244c0b381b3059a 0x100c25e86cf0c7a) (w 0x42422f88830336 0x1d8443280370e7a 0x20c406488a70086 0x4261538b4501d6)) (q (w 0x2c4056825d00f9 0x1a5c1be8001003a 0xf34349863f0c1e 0x315c0b2846308ce) (w 0x223c44181b7097a 0x101c0548761109e 0xe7460b87848003 0x169c441800118ae))))))) (q (q (q (q (q (q (w 0x22f43618611006e 0x18e435183f907ee 0x1d8407d81970312 0x42420380910086) (w 0x3ac41880c9114e 0x643282a7168a 0x61411880d5056d 0x18f43348b7b067a)) (q (w 0x7616780fb0d0a 0x23ec01bc8bf16f5 0x91c627803e8087 0xcec68b83390596) (w 0xb8453185c88153 0x3561408cbc8193 0x1ffc30682551061 0x274a075c8830002))) (q (q (w 0xf642a74109885e 0x102436186ef0976 0x59e04e8864824b 0x1d82125c40310c9) (w 0x22b42348251800e 0xb36441822d04bb 0x1722177c09d07f1 0xb2c16a8ad50746)) (q (w 0x1f14447833d0676 0x206409d83048627 0x235c47e8187046a 0x183441881a1117a) (w 0xc1644180010ffe 0xdfe1ff848f0975 0x19f436183130d26 0x219443a809d060a)))) (q (q (q (w 0x68416680070ec2 0x223c116860d1062 0x220c00087ff109e 0x11aa166c7a708be) (w 0xd9c34986b30626 0x16ac22f884f111e 0xc4e5c68374860b 0x172c28383050792)) (q (w 0x117c428833d0596 0x179a182c0010ffe 0xd9c4b386b3174a 0x219443a837f029a) (w 0x24a40c48187019e 0xc1433e8683117a 0x1f14427888f0342 0xc162d587a71106))) (q (q (w 0x25e21c2ccab036d 0x20c41728ad10542 0x43ff845f060a 0xb22182c2cd007e) (w 0x42c5b7439b8522 0x22b40ef84690ec2 0x220c18283a38ce2 0x43ff82cd007e)) (q (w 0x1ffc1d18882860b 0x31e42a743a38002 0x22f416a89b7024a 0x6244d189230c72) (w 0xa5c0bb41258342 0x327a0bbc0010ffe 0xea600087ff05ca 0x18e44db824b0aa1))))) (q (q (q (q (w 0x66c1d480f50312 0x2b4444181770ec2 0x1ffc4188b2309e2 0x13c458041778002) (w 0x271414b818d0b8e 0xb0c1238c25067e 0xfc42881df189e 0x20c417288830c1a)) (q (w 0xea2125c0010ffe 0x11c428485c708a2 0xb942a3845f0496 0x92e00087ff1062) (w 0x30940bb809110c9 0x1e9c1508b69048e 0x2b44441860d007e 0x92c00087ff1062))) (q (q (w 0x20641d18bb082ef 0x19c46278a73184a 0x2144441860d007e 0x20c43d3887510ca) (w 0xb740bb80010ffe 0x5de00087ff1062 0x214433882dd189d 0xfc0bb88a704ce)) (q (w 0x220c00087ff0c1a 0x3594076424b9062 0x229c1338b690542 0x220c306803f02ee) (w 0x1ffc418824b05ca 0x97c18240ed8002 0x12ec1bc8463079a 0x1b0c4b183f9097a)))) (q (q (q (w 0x1d8431c88bd0d46 0x223c07a810b0312 0x43ff87c5109e 0x1e9c44c80ed1106) (w 0x5040bc878482ef 0x117c23a86d30376 0xa5c14a88190b92 0x5dc162829304fe)) (q (w 0x1cf40d6860310ca 0x2c3c58a80610f4e 0x3b41988883002e 0x2240ee8851189e) (w 0x35400087ff0482 0x51a0bcc0010ffe 0x1e144cf839d0282 0x117c5ba866702fa))) (q (q (w 0xa4c14b82950b92 0x43ff8851057e 0x220c07681a11032 0x199c1ce81b0828f) (w 0x22bc1ba830d0d7e 0xa842cb82a30b32 0x172c2e485070afe 0x68440c885108a2)) (q (w 0x4b20d8c88301da 0x1e141ce814113b6 0x22bc1ba866702fa 0xa842cb82a30b32) (w 0x117c2e585c90a0e 0x51c16280f50362 0x1bc40c87a70342 0x35400b820900ca)))))) (q (q (q (q (q (w 0x77442880ed1106 0x51e0bc80010ffe 0x32340bcc10d0d81 0x51c121806b058e) (w 0x12f20a3c0010ffe 0x184436180b1023e 0x18e445e826301fa 0x62439e860310ca)) (q (w 0x3b44418089013e 0x80426e84b08363 0x86c3f084f68403 0x1a8c36184bb0402) (w 0x18d431c88bd13e6 0x2972100c40308c6 0x1a9437783f509b2 0xecc28b86e50e3a))) (q (q (w 0x26c5d186930a52 0x100c1008189030a 0x223c432846308ce 0x3b444187c5109e) (w 0x8060fc88a71132 0x21d2125c4530b95 0x219420188db029e 0x83440c88a10402)) (q (w 0x1b040d882410412 0xcc4542810f021a 0x42c3b0888301da 0x43ff8c4f0f4e) (w 0x51c45380f510a2 0xb140a38d9c8403 0x1ffc1008851189e 0x263c60e41478002)))) (q (q (q (w 0x5e608781788403 0x265a12fc0010ffe 0xafe280808f08a6 0x13bc182c4530191) (w 0x6c44cc820d099a 0x6840ef82bf114e 0x1d8444180ed0f4e 0x1ffc07a825f0216)) (q (w 0x32c02041b18002 0x13d40e685f10c0a 0x154416a809b0452 0xcf40c483430a9e) (w 0x18f431289b70676 0x236436786c90d0a 0x10620181a111b6 0x1e1403f831502f9))) (q (q (w 0x614183816b0276 0x122c342863d0676 0x154457e873d0df2 0x172c09284f10122) (w 0x10422f846308ce 0x1f14427888f0806 0x1e9c0d08147048e 0x134432888301da)) (q (w 0x3d412f810b0ec2 0x6c444c80010ffe 0x180c04881768083 0x10445382690e7a) (w 0x6840a388650362 0x10644180ed0f4e 0x22bc0408b3d02fd 0x214419d8b7d133e))))) (q (q (q (q (w 0x12f2026c81901da 0x13434189290c06 0x117c23a8b750376 0xa5436085070b92) (w 0x35449882970526 0xcc4428826904fe 0x3b43d381a1048e 0xb1c0ee82c51106)) (q (w 0x43ff8041028e 0xb145f18d9c809b 0x13400087ff0082 0x13607b85f28083) (w 0x102040c3a50971 0x10600087ff05c2 0x2a143b082d91345 0x2f8c07a810b0f4e))) (q (q (w 0x22b407683311106 0x8fc12389990112 0x1ffc020867103be 0x2a144d140cb8002) (w 0x1ffc07a810b0f4e 0x3b419888830002 0x32c165839b024b 0x266411f8089048e)) (q (w 0x1ffc020867103be 0x77c5b740cb8002 0x1ffc0208671028f 0x6843d341778002) (w 0x244134873c8363 0xb644d189bd10ca 0x1d8454284cd048e 0x42c106806b0f4e)))) (q (q (q (w 0x32c0bb80f502f2 0x10433888ad03be 0xcc444180010ffe 0x36440c4404181da) (w 0xb845318c988197 0x5e622880c882ef 0x97e07681b11105 0x220c23384630599)) (q (w 0x1f8a15fc0410fc6 0xb363d3804102ce 0x12e418ac48d10e9 0xb340c488bd0d86) (w 0x97c44187a701ea 0x248c10e80ca86f3 0x32e16a8ba9039a 0x223c0658ba90249))) (q (q (w 0x1043f180ed0f8a 0x43ff810b0ec2 0x1e9c12f80f5059a 0x1a3420088648197) (w 0x12e41e983790196 0x220c427888f097a 0xb340c488bd0d86 0x32e3d3825f01ea)) (q (w 0x49644183ff10c9 0x49425d848f10e9 0x62445e86c31106 0x1e9c12f80f5059a) (w 0x4942fa821a824b 0x32c15f824d0492 0x213c447810b0ec2 0x220c00087ff0f8a)))))))) (q (q (q (w 0x32e02087e301da 0x16401181ed17b9 0x61c11b8235019e 0x49631e89590312) (w 0x223c19e833b02ce 0x1f8c07687c5109e 0x12f436786850082 0x16c59b41679106)) (q (w 0xfdc0c380cf004a 0x219404e89e505de 0x1b0c31e898302ce 0x213c44784bd0d9e) (w 0x1f8c07688830f8a 0x26141fd40258082 0x76c69784df0972 0x4fc02d823904fa))) (w 0x27437b85f100b2 0x18f44f280cf12b2 0x2dc6470bea 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241279031),(1,1990877),(3,1425561),(4,14794586003383372562438),(13,1139544312495554748),(14,4828281495608178119291935910309700216530485254),(18,8928737590416823812127),(20,128450951049373550557331463),(23,62871485144761566481203340),(24,824254950485975175),(27,10588994084000791724064),(28,846779546229506194),(31,1425454),(32,16241778802),(33,309512515282083774287235506190),(37,7158160957199395111050),(38,1012654900665982928595003195398),(39,264946977058585738679398146065),(40,100611824025647),(43,58639839069355527435075730),(45,11955189679971621456526325605988119285771895146984019338236665046243696646),(46,111230030328147205528698959),(47,10470162465),(53,96768768655499),(56,111612913737874),(57,136351925583930),(58,864774697848676383),(59,7708093149182888012823166202634266),(60,76171477058537498595442720),(61,869298093920854161),(64,106394400913231674891501600),(66,586850076478031976435410927754),(67,874059421176295198406792937531),(70,91280762078642418556985386),(71,1121528813870317752),(76,16308953241),(80,102816619511958),(81,8486322025807343648902),(82,32342160285473544417697806),(83,136905506611289),(84,792351447766887042228163149856),(85,10551947467966604615705),(90,71334740848004539675189385),(94,710635920009830720334532567054),(98,614090803668621461495908622368),(100,136903694672038),(101,16241582194),(102,58654213782778251633642296189116481565),(104,1032515439619671655611281924127),(105,16376553667),(106,12349530259),(107,874040981626041832441477595162),(109,127242468005662085500534803),(112,103366643605651),(113,133606435250206),(114,8670843516337842946223),(115,1121530460587352215),(116,116010826260627),(117,1089933789570146351),(118,16241279040),(121,1094478076094898330),(126,279798327561762279809043578897),(127,1094504467595583563),(128,136355549462640),(129,101167351931027),(131,828762948495417479),(132,34458075608697675058839570),(140,1072082975572320985181528924174),(145,106394622792095407274688544),(146,589385676195802809921743210661550512922638),(147,111225787599529900205940815),(149,1094501715594895495),(150,10551974491763392094230),(158,136351656837136),(163,127005875363990),(165,1134992873239355453),(168,104581381609606656260014171),(169,104580717175522187203534930),(170,136354878455872),(174,32342344757422828875407377),(175,12483526811),(176,2629943),(180,15772074014),(183,136351656935452),(184,106115221577904),(186,10552240221736747139086),(187,1121528813870047398),(188,136901479940247),(192,1414234198319259674),(200,39881586343669805999375561905334886414),(210,85771571437601),(212,10201727009),(213,4612095886679368613917),(214,12886081569),(216,1089933788496535585),(222,9150422813660022513722),(223,1139547611231625394),(224,47688366808428672603897123629693132814),(225,7362824205291480153206371719323709),(230,1819509227992186914),(232,856709517258293228830286331933),(233,106394770402076797124223008),(234,85772108308513),(235,3579078221848289452046),(236,10847144912193109426215),(245,70729023338863350105104414),(247,1134960438653182030),(248,1621361843598065703),(250,710651029405472784137509625887),(253,57491443542417847953778846112267059206),(254,9298194897145512566875),(256,10588940058398791647246),(257,136347495440417),(258,10994736874783114616842),(259,10994736881380184383498),(263,8670843515787013144710),(265,102258474082319),(266,579412159191968562960497106958),(269,123314123386405014953541657),(271,139104932790455),(274,212523165492200682788326650029407069528578917757329434),(277,16644980814),(279,1059696320886729280101571313679),(280,3288653839),(281,1085473625686270105),(286,100067437764751),(293,1121523863920246935),(295,1116976276981882958),(296,133052584837144),(302,9150675027334924083289),(310,73449401725068867697614982),(315,16242229326),(316,8855139800492855271457),(317,36272091640008663909163026),(318,307039355139028683867243692060),(324,102816686727315),(326,29319845682366284873023505),(341,100059920646177),(342,34155069282441135797829663),(344,1035931830493569198),(346,16644882528),(351,1089933787959525401),(352,9187347847351637565618),(360,133603213393981),(361,9150449851754151936057),(377,6491118844266153468700924303376398),(378,1022419930287661190),(379,10551969999160760197152),(385,1080992561818869838),(386,1121505720904499351),(393,9187451438390478127287),(394,1089933788496765013),(405,1035927981665935530),(407,1040428282691068039),(410,15827815375333176762400),(411,86445058993852977741291542),(415,8523265060698026549423),(416,9298275989428407902297),(417,10551893412126692392977),(431,136905506832571),(435,14794739153262386675778),(436,9335142504913780211913),(438,73449401725068868234485894),(440,16913244361),(445,61146921975063847792725458119232389154),(446,1468229558448218118),(447,12986944727088460570656),(449,127008761045127),(450,6789226075724264472720),(452,517249969260297448407461202620828797698114),(454,326709954698558637939305040810972184576030),(456,111234457600773039487164461),(458,139104396075228),(460,1589821252104175642),(463,14020088509750529499165),(464,1121528813870252208),(466,1089939836951601245),(467,1085464276884332678),(469,76171514199765411928932528),(478,20771479611373918284407259527203119136),(480,1032515439619671655611617468447),(481,8966158076143817539642),(482,136905506881719),(483,15705137290),(485,16644882462),(488,16644882510),(490,15571148995),(491,227808473021317092718367973402),(494,1135043453593067613),(497,72539681625894416395108392),(498,3914970574576588225931615683215390),(504,10552672619530864033806),(517,1135009369000501275),(518,106115221397649),(525,16107839632),(526,16443203723),(528,139104597016685),(533,133055135768722),(537,136354878406714),(538,279803768724178321057532600345),(539,2914887322415409610766),(540,2535548817783202240660741470543901),(541,133055471313042),(545,136349642842136),(547,1135035756072149085),(548,29319845722916825407553565),(560,1099011915446534354),(562,37783396411922745173213213),(571,1121515617918664857),(576,12886179873),(587,136905507012792),(588,123314123386407213708361757),(590,9335174030110903369933),(592,9187573052621773529262),(597,16913244316),(598,34156139337730741036646417),(601,36271648864101101610532898),(602,1085463728604979342),(609,194620672491619),(612,139104932995102),(613,16242229475),(614,16242262243),(615,136355549855856),(616,277331515939597768003812868140),(621,106662896787594),(626,104576031436796394391986205),(629,75264598474125005106340006),(636,37783211944481459865616416),(639,13282196222757367775272),(655,1062978719843827886),(661,4685546137609459657245335354990652),(664,136355684073592),(665,307042076882487431396084695084),(674,1121502422369714342),(678,6862837363796154212368),(682,12214755358),(685,1080992561818869790),(688,109412398870107956041179215),(690,1117012018358452376),(693,104575478007447634317598735),(704,124806851911818),(705,139100435980403),(707,1675407239156768852),(711,139104530112690),(717,106115154444445),(724,1837534626316075062),(728,37783396411922745173442592),(729,11806749426435853090841),(731,10551803340134145040398),(734,16242229369),(737,131957033476281),(745,136349106462736),(750,76473745654662473696542925),(754,12765628834750780792858),(755,14351864145614343323654),(758,3579078226246335963158),(759,14315123796898765725730),(760,14942159955973048975366),(761,15089733908562725388294),(762,1842027226129039394),(763,309519165923712737481087778833),(765,3547451),(767,1769969632091111458),(769,1089950282312065105),(772,2957581),(774,106115153797167),(775,3350797),(776,3481873),(777,131947905556510),(778,3547409),(779,1589803657770450970),(780,4464548965583463874585),(781,4612122915974116999197),(782,3350805),(785,3449113),(789,136355684155504),(790,3416349),(791,9298212957725321977899),(792,3547421),(793,3023135),(797,1292559484488826894),(798,3547423),(799,14499591248083033849922),(800,1819520227806593078),(801,3187043),(802,3187015),(804,1139547611231617208),(806,279806791223248854758038175773),(807,3350823),(811,750248187656341085507639566350),(813,3481903),(815,34155991687194967395319822),(817,828762948562706567),(824,16644980966),(825,27808651527886044909617183),(826,131956831314032),(827,133057014972528),(828,3350845),(829,15705358563),(834,3547457),(835,5050916748228279694518374927654944),(837,139104530219186),(838,14942313105852063088706),(839,124804368777350),(840,80273610948643),(841,15052993570294320398402),(842,80273610948709),(845,80273610948638),(847,10552375305533225426966),(849,3481935),(853,102265051127866),(855,1035908187906162790),(858,2842945),(859,19647258425742143007178777),(863,37783211944482009621430304),(867,940939013525403965817992208413),(869,34156139369260889183739936),(870,1080944184179867760),(872,702641815480746012),(873,3579064710499651502097),(879,2974017),(886,1080913392954646575),(890,16643940382),(891,117570471193471488694116358),(893,3416435),(898,111526764432600378628030481),(900,131947905630289),(901,1053945679448522926),(903,71633024136651145304473632),(905,1035929081647349934),(906,1562766664964194318),(910,3383659),(912,1139544862251368641),(922,837755296490446875),(925,136349643333656),(948,12483518599),(949,29319845686869884500361230),(958,75264672256576809529098384),(966,132506789003294),(987,101167351906343),(990,623996740063539188497021026335),(998,136349105971216),(1001,1589832798117167152),(1004,16443097184),(1005,9150639005139001606187),(1006,309521584070576447957808676896),(1011,911199133549191299056666550380),(1085,34155991763778151293124625),(1113,783705507583754289),(1116,12322934001327489499206),(1118,3383583),(1121,1117019159009239136),(1125,10551947470165694996502),(1126,16309305533),(1127,1292568830941724704),(1129,1094503917638443206),(1130,119310703411353),(1131,3383599),(1132,12986944725439260139551),(1133,29319698112917294823981078),(1135,8855473062466563088465),(1137,10552240204141474078742),(1138,1059731987518848873676346228762),(1139,96218408665131),(1140,1058448728514674830),(1142,950360687183601812),(1143,126454038683672),(1144,309519165923712734181814820878),(1145,11806425149669892284448),(1146,1080949679992873053),(1147,14206428078128464511811598),(1148,3732416480631746550397719739105311),(1149,10551947470165694996494),(1150,86441775180659589822799886),(1151,114856808354456190638047292),(1152,16644882614),(1153,11142315338119512449038),(1157,129207850967130),(1159,109962371203209),(1160,109416420453971355838570524),(1161,10551974489564368805902),(1162,106114684526737),(1163,309514328670813196232205615135),(1164,1099011912359174291),(1165,1044962122311065775),(1166,136904768422041),(1168,1139543212648317130),(1169,19647258394216945615552526),(1171,9298212923638247186507),(1172,3514721),(1173,2892097),(1174,1121529914053157080),(1175,29319845686888028321480733),(1176,136904768413846),(1177,1292586425543950368),(1178,3121473),(1179,3383643),(1180,2892123),(1182,3416379),(1183,2580767),(1184,3121499),(1185,864771402066083904),(1186,80273610948704),(1187,837749804301860922),(1188,12685074582),(1189,1040432131049119914),(1190,29319845722916825407553568),(1191,2292167328366708793777896890294289),(1192,12953452704),(1194,16644489294),(1195,819735405792378934),(1196,3547439),(1197,1040432131183337622),(1198,3416445),(1199,3514655),(1200,136905573728409),(1201,12322861933837510909966),(1203,14315123807345938333762),(1204,16644489246),(1205,103366643826827),(1206,1058448728581857446),(1208,136355683762240),(1209,136352328237120),(1211,16644489312),(1212,1085473625686343855),(1213,1094504467595583658),(1214,19647258394225192422604814),(1217,3383631),(1219,29319698112943135964528654),(1220,3416411),(1221,1094503917571162290),(1222,9298280537558256320614),(1223,2744607),(1224,24181431293125797785845774),(1225,29319808829438023770046493),(1226,74957828291419567651356696),(1227,1044962120432017583),(1228,1040432130981970062),(1229,1134992872366907451),(1232,15503745190),(1234,2028466290842674116885172300431366),(1235,783706608773414958),(1236,80273610948686),(1237,85768349671451),(1238,139101174423712),(1243,3481969),(1244,16912711773),(1245,1080949682677350433),(1246,9150666051479267631279),(1247,1040432681274704047),(1248,132504104468526),(1250,1121502422705299616),(1251,37783211921949166198521888),(1253,702614320642777113),(1255,1085484072456175761),(1256,16643842144),(1258,91282459710525253729247246),(1262,846779546028187787),(1263,11584825526706189361181),(1264,4612203982417885093917),(1265,129207784136843),(1266,10551893420373096783894),(1268,3481963),(1269,16980476124),(1270,139104597278913),(1271,11585118260681968443421),(1273,3416427),(1274,1080963972637270070),(1275,139102985756733),(1277,1139544860908855483),(1278,1657454966879428688),(1279,133053390200890),(1280,1990851),(1284,7822338328239730204809),(1285,16712007896),(1287,106115154313373),(1290,1058442130840731787),(1292,1094477526070542490),(1294,16309305554),(1298,1094498968359362743),(1302,1099011915513651410),(1303,1139547611298758872),(1304,11806479192865420607517),(1307,13356005721448725102666),(1308,18943669410329915909079727572120764447),(1310,104576031414278396255133725),(1312,32342381650910976496230442),(1313,16443203754),(1314,29319698112917294823981070),(1315,24181431311140196295327758),(1316,10551803340134145040406),(1317,68613440138143526198296711),(1318,12765709902292852490266),(1322,29319698112943136233275424),(1323,102815746965565),(1324,138553901629564),(1325,102816686727318),(1326,13577312604388730871887),(1327,133606435250386),(1328,6936818046012461818031),(1330,15975290227836303171606),(1331,102816686727334),(1332,12987052816778924392473),(1336,1950076232918056982),(1339,133603012305043),(1341,5050916748228279694518374927663136),(1342,309517654397557380915957006361),(1343,1058442681200550027),(1344,1589839395724034140),(1345,1139516821147566234),(1346,105563317608481),(1353,111225344855148633803726895),(1354,139104931938334),(1356,1139547611231781084),(1358,1121530463808970968),(1359,16980345011),(1362,1117019161626615897),(1363,134156727894201),(1367,129758143275051),(1369,128108541304966),(1370,56825306493165181198278796),(1372,136905506832567),(1373,12765561280205473407007),(1374,106115154460825),(1376,3579082724901046706193),(1377,29319808829428677921341469),(1378,1121530463943065810),(1380,1121528814205984976),(1381,10551893412126692425745),(1382,101167352135815),(1384,1121530462130938039),(1385,1292583126337929242),(1386,123617277192009961460531234),(1387,12885540897),(1388,104576695564619044209549341),(1392,12550750362),(1393,134156727763091),(1396,1032515441575152628765896966170),(1398,16443203627),(1399,24181431311140196295327761),(1402,29319845686869884500394006),(1405,34156139369260888915304480),(1406,34155991763780352463994912),(1407,134156727894203),(1412,11806353092076122865689),(1413,1139544860908806301),(1414,7084207325725359611937),(1419,15436030042),(1420,139104932790456),(1421,1288114707726852118),(1422,136903694131257),(1423,114857140314784724117061689),(1424,34155991687204313848217632),(1426,12765709898993713274909),(1427,1121528814205984944),(1429,37783396411922745173434400),(1430,1878069771875745884),(1433,134156727763133),(1437,139104932823228),(1438,1139532215182966941),(1440,1121528814003601438),(1445,10588994098295986184221),(1446,136904768463032),(1447,132506655146185),(1449,1558361479949549659),(1450,12766200791903456444442),(1451,34155991763778153507848224),(1454,1099011915513651378),(1460,1121502422705299632),(1461,6862891425685662310458),(1462,1139544862318362829),(1463,12282282134),(1464,136905573728345),(1465,8633760831917237985303),(1466,136903761952962),(1469,11806479192865622130720),(1470,11806479192865622065184),(1471,139104932921527),(1472,139104932823227),(1474,96218407903275),(1475,136905372786904),(1476,264938815628572115872812056590),(1477,136905573990583),(1479,1116992773347090489),(1480,103366643867802),(1481,102816619405466),(1482,139104597278877),(1485,309514329630138468605683433504),(1486,9298276005923229507643),(1487,136355146809450),(1488,12766281934764289785882),(1491,122407096840658888262115334),(1492,14905419607257471377442),(1493,126456320933946),(1497,1085463728873414798),(1498,1058449279075868826),(1499,86441775126610894857117713),(1500,12765561280206010277919),(1501,8633913992245169733770),(1503,29319845736440270149992480),(1504,129207784259722),(1505,29319698112943136232964110),(1506,27808651527885493341773846),(1507,37783211921949165929889821),(1510,136905506963643),(1512,10551947455322220896270),(1513,15436529754),(1514,1360178899908419598),(1516,2170445636063934492872013892542489),(1517,873796744135131270),(1519,1121530461325639864),(1520,102816082509963),(1521,1040432681274695830),(1524,8670987639222433071242),(1526,1035928531287326854),(1528,1139544860371943580),(1530,8670811983992216232071),(1534,1121528813870399654),(1538,126456723587136),(1541,15436529760),(1542,13577312602188029493265),(1543,131956831862896),(1544,34155733468823776722681870),(1545,100617260753031),(1547,136902150979741),(1549,12987070831177165439005),(1551,1135039063265132714),(1553,163425616307353245215308726278),(1556,133605830893746),(1557,1135039612953886896),(1560,131951059804241),(1562,9150287705671201398812),(1563,1116976276981891161),(1566,12322906976431257542726),(1567,12322906976431257542670),(1569,1139544862251368636),(1571,106115422945440),(1572,96768768532615),(1573,1058470169796796554),(1574,1058470170803527855),(1575,8523269561548874842287),(1577,139104932954299),(1578,1121530463741853880),(1579,12987016787981905813536),(1581,309517351981630540618521763869),(1582,15435980830),(1583,138544975421470),(1585,72846525446946367144100034),(1591,100059182391311),(1592,8458230325792717672424338740191258),(1593,12987016787981637378080),(1594,1139545409590984898),(1599,139101174423728),(1600,1134986279256858705),(1603,106115490046128),(1604,136901480038550),(1606,101167351849095),(1607,75264635363083714307678375),(1608,75264635363083714307678358),(1609,7158129430351393734795),(1612,1121530463808970936),(1613,79172421288017),(1614,101167352037523),(1617,13355924648408021327914),(1624,9298249016208954138736),(1625,1116978477884440669),(1626,500184299868763656465291255862),(1627,1012654900665982928595003260938),(1629,1094478076094898346),(1632,842274297670328455),(1635,15680241428791619756111),(1636,8855504632750777385130),(1639,1040432681274720431),(1642,133606165790750),(1643,136905372786839),(1644,103916131205270),(1647,85765866643483),(1648,10552240204141474078734),(1649,9187564043226314096814),(1650,1139547611231748280),(1651,7181434955),(1652,264946977058585753522872246294),(1656,15436529779),(1658,12214755424),(1660,16644980918),(1661,16643940448),(1662,16644980832),(1663,85768014356507),(1671,264946673646399610962649014289),(1675,11806425149670160719904),(1676,11806208974138932191257),(1679,52779712503823),(1680,23878056036510077672480790),(1681,1099011913835569335),(1683,86441553675605619815735313),(1685,20771215915288153484462613427749511202),(1686,11806461196059701379097),(1687,123315045737123898500644930),(1694,252561531298705554139634548742),(1701,96768768655375),(1703,12953297049),(1706,1418650926796947470),(1709,136905506881729),(1713,309514329630138465305336471574),(1714,132504104624303),(1719,12765583798204147130397),(1720,9335174030111171993776),(1721,1139547611231649980),(1729,14020088509750865256508),(1730,9335137999113586016450),(1732,1360184397399375886),(1742,1121528264047132851),(1743,16980476089),(1746,13577312602189237706800),(1747,1085494517279621265),(1748,12685074598),(1749,86441553765684210439553055),(1752,1121515066820583574),(1753,623997043955390235263103795302),(1754,9187527987483609186358),(1761,136905573990553),(1762,139104932790425),(1763,76473450376141908490027165),(1766,1134986277444886544),(1768,16617195810013112751537708563945447430),(1772,279807093454708262015361998880),(1778,9298239962829606625341),(1779,1080949679992332315),(1782,126456052187152),(1784,16644489306),(1786,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc02d80f904a1 0x213c44783391752 0x9420080010f8a 0x3b4124824d1106) (w 0x1043f1863d13ca 0x34bc2d8405b90ca 0x15746d38d84827f 0x21442de813f115e)) (q (w 0x3b4441884f111e 0x1643db8238827f 0x4fc16d80f90be2 0x17fc346866b085a) (w 0x213c4478ba90bea 0x32c00087ff0f8a 0x1f8c124824d048e 0xccc16580cf0082))) (q (q (w 0x18f44f2805b01da 0x27430183fd12b2 0xffc20080410fc6 0x16e441802510ca) (w 0x32c00082c70ffd 0x1bdc6608818827f 0x4fc0f380190bde 0x1f14427888f0596)) (q (w 0x1043f180010ffe 0x59e12383a101da 0x20c0edcb750625 0x79c01680330186) (w 0x10400087ff10a2 0xcc170813e8067 0x59c19c816b0f0a 0x3b400087ff0a0e)))) (q (q (q (w 0x91c2af82470742 0x10b43468ba88067 0x15746d3853d06ea 0x19c469588af0187) (w 0x16c36784b90066 0x1f14427888f10a2 0xff402087e301da 0x21941ff84010c06)) (q (w 0xce1238883004a 0x213c44788510185 0x1043f180ed0f8a 0x17d4697405b848e) (w 0x19c402d80c3915e 0x220c3e2884f111e 0x1043f18249049a 0x204441405b81da))) (q (q (w 0x4fe29e81da8103 0x22bc2af85070aba 0x24a425c805b0102 0x1ffc42880330d06) (w 0x100430183fd0002 0x220c012886507fe 0x214409f4033848e 0x30c28380010ffe)) (q (w 0x220c3e2884f111e 0x1f8c124824d0aba 0x220c25c80ed0082 0x12e402d8931048e) (w 0xcc0c388bd0d86 0xff406580010ffe 0x1043f1809d0c06 0x9443283ff0802))))) (q (q (q (q (w 0xc5434940339106 0x1f1444185f500b7 0x3712040c88f109e 0xb5c3b088ad08ee) (w 0x30e076885105aa 0x87428b83b510e9 0x49437380c30102 0x213c447833d0676)) (q (w 0x1f8c04e80ed0f8a 0x12340ab40818082 0x17cc31486930932 0x33c01180590012) (w 0x61c11b82351206 0x19f445e88d713ca 0x14dc29e88a10102 0x220c3e2884f111e))) (q (q (w 0x149402087e3013a 0x8c02c85f28013 0x61c11b8235019e 0x27445e88d713ca) (w 0x241d288ae8047 0x9443283ff0802 0x220a004c0331106 0xc1c2f188af074a)) (q (w 0x16624580ed0676 0x16433e802300b5 0x1f14427888f0012 0xffc20080410fc6) (w 0xcc441802510ca 0x1a14092833c8013 0x2425c894d0d9e 0x223c432809d0066)))) (q (q (q (w 0x3b444187c5109e 0x263d380410fc6 0x19c406582e11b61 0x2422f80010ffe) (w 0x10415f82508047 0x91c1d0825c804b 0x8c0208883004a 0x2b5453d40238012)) (q (w 0x11a424888ad0b52 0x223c003876110ea 0x93444180010f8a 0x1043f18009004a) (w 0x2a72019c4d701da 0xcc457825d0b2a 0x1cf44e7845f1106 0x1f8c004802504a6))) (q (q (w 0x214401180ed0082 0x1ffc2ca8b8a8067 0x3dc4d240018002 0x260c4f283f701f2) (w 0x12ec36786c30c7a 0x1d8443a84670922 0x19c400088af000e 0x1cf44e7842d0066)) (q (w 0x8c1fe802504a6 0x2422f8865013a 0x1f1444788510f4e 0x1043f180ed1106) (w 0x260fb84b28003 0x1a1419e81250675 0x1a144ac82f28047 0x8c36784bc804b)))))) (q (q (q (q (q (w 0x223c3d382bf013a 0x3ac07687c5109e 0x220c43284030fc6 0x40038761114e) (w 0x220c07681b10082 0xce1f485208003 0x261a008c0111925 0x124424140418806)) (q (w 0x16e087894280b3 0x209a040c4c11481 0x26dc09340c380a2 0x117c27884b90d92) (w 0x1782065c5c90b8e 0x165c51740cf8532 0x49626487a881d7 0x1e7209fc237007d))) (q (q (w 0x55e399887f1a1e 0xbea0b3c50107a9 0xb4a0b5c2290442 0x2b4c47d41b1971e) (w 0x2245dd41db829e 0x94649f82fa83db 0x97643e85a31105 0x97e47183371019)) (q (w 0x2cca15fc1990d6d 0x29841a242cd8542 0x124425c42d38636 0xb6e355821485af) (w 0x1e943cd864d0f45 0x1d9c3cc87910f3a 0x51412a8b8885df 0x208c431885910c2)))) (q (q (q (w 0x2d32179c7771016 0xb4419d43138532 0xb441578b1a85a3 0xb46342863d067a) (w 0x12ea18ac2eb092d 0x124c24343378822 0xe6e2cb8c4286f3 0x2f021bcc14506f1)) (q (w 0x9c41a2439d898e 0xe9665d86768747 0xa7414443a983be 0x82c1048c430d9a) (w 0xea619181dd0752 0x19da1d6c27f19b1 0x3ce1d681df01e6 0x56e0ac815b0d99))) (q (q (w 0x2f1a1d9c06f0749 0x20bc48c88a91962 0xb7414e82e11376 0x1e0c45582cb05be) (w 0x1b344398495058a 0x22ac0ef827f0766 0x56c3c183ad0752 0xb22079c1dd01e6)) (q (w 0x9ca079c0f304fe 0x56e0358245013e 0x213416e804b0412 0xaee07982bb057a) (w 0x77c26742bd8586 0xa2c31542bd857a 0x43c366428b857a 0x3ce07982bd821a))))) (q (q (q (q (w 0x299a1d4c2a1191d 0xaec1d443ad8576 0x8241d283ad0516 0x3ce1d681df01e6) (w 0x1d9c3bc8abb0edd 0x21cc0a788168517 0x1d603a88268577 0x27ba1d2cb4b0155)) (q (w 0xb7416943a9927e 0x27bc0a08d5485a7 0x5860b08b7a875b 0xd3c1a985131091) (w 0xee62d180008767 0x4ca1dfc0fb14e1 0x12ea059c1350166 0x2741fd43cd8fa6))) (q (q (w 0xf4e57d879c879f 0x1d20c8c19110e5 0x2a143ab879d0332 0xcec49a8d8280eb) (w 0xce1ef803287ab 0x10aa1ecc4510b91 0x116c27743db887e 0xf4e1e987a487bf)) (q (w 0xf864178de50675 0xf6e21d83db0b91 0xf3a1f3cc5f0f39 0x22021f5c9e5131e) (w 0xe321f7cc311936 0x1e743c987ab07ce 0x269a1c6c7a50f32 0x25ac07089450c1a)))) (q (q (q (w 0xc6c13f8acd058a 0x16f2169c2dd05a6 0x16446cf8297199e 0xf32203c3290bbe) (w 0x63429283cd9862 0x26b463f8265048e 0x122c203832912f2 0x102616e82c3153e)) (q (w 0x28540448c310ed5 0x63420487a5057a 0xb1c07a8c7f04ca 0x25e414b8721135a) (w 0xb0c54f848b0652 0xdac66442bd85ba 0x212161c35b06ae 0x37c06e82a50bb2))) (q (q (w 0xa0408182c5036e 0x6c2de4085802e 0x25e415e81df0a76 0x6e203832905ba) (w 0x278c033817d0709 0x164415184cb0a46 0x4a40db40678bc2 0x19c2ec82a502e6)) (q (w 0x122c1e64067858a 0x6c2a08067153e 0x2140ef8247031a 0x7744bc823b0586) (w 0xb7463f8265057a 0x101c1948525135a 0x25e415e81df099e 0x1ea200dc32905ba))))))) (q (q (q (q (q (q (w 0x19e0c680f5030a 0xb145f182830a61 0xcdc367863d00ce 0x25e413288a90e7e) (w 0x26b416e8c7f031a 0x164433840678036 0x122c54f85e1199e 0x19e19482dd00ce)) (q (w 0x206c033814f0f51 0x6c43b801b05a6 0x53c14688668037 0x6340d9873f0f52) (w 0x206c43b8491141e 0x19e00d88b105a6 0x364218856904f5 0xc4424889930d7e))) (q (q (w 0x2ba4362837e810b 0x3644f088ad0212 0x51418884911122 0x4543b140d984ea) (w 0x18c4162816d05c6 0x35bc5e286bd01ea 0x36443340dd828a 0x37455e876308ce)) (q (w 0x12443d4807904ea 0x206c3c388b10622 0x21430b40d985a6 0xc4415380d91836) (w 0x206c3c381451162 0x6543d4408585a6 0x21dc0338787010a 0x9940d240678036)))) (q (q (q (w 0x7540c682e30696 0x21601f818d141e 0x3662ce809901d9 0x16f206ec0670662) (w 0x3d41628be30506 0x1b3c31e82dd1196 0xa0c66740df8972 0x37c2ce83cb01da)) (q (w 0x2a9206fc2dd0662 0xa3438f8265189e 0x1d443a2814f049e 0xb7403380df08d2) (w 0x37601f808501ba 0x1d040a786d310d1 0x353c0d983410f56 0x37424889b9141e))) (q (q (w 0x265a06ec03f0036 0x13cc020881306ee 0x202c606809109e2 0x25e43948247102e) (w 0x283c19381b3068a 0x12e436489b705ba 0x21406e881d0922 0xb4c01f801b00ce)) (q (w 0xb1407a825e81bf 0x27fc16e82d30506 0x12e4367863d01be 0x21406e881d0922) (w 0xb4c01f801b00ce 0x21616980dd0f22 0x37404280d90379 0xb4c01f80670662))))) (q (q (q (q (w 0x21f407389d0810b 0xa4c1508ccf058a 0x253c42d40d985ba 0x333c43e879d10d6) (w 0x3760c688810506 0x21aa06fc24704ba 0x148426640ed9196 0xc45ed806d07be)) (q (w 0x53c17e81f9048a 0x3b431a893d10d6 0x2f8c13a80f50f3a 0x37406f81df199e) (w 0x91c132818d0e66 0x3644bc8c87068e 0xb4c407884105ba 0x13644cb887c8063))) (q (q (w 0x326c1fc854909e2 0x366399885b0122 0x220206ec2670b35 0x42c0db80dd01b2) (w 0x26dc018852508b6 0x3d407686390d46 0xb4c407879d031a 0xa0c26689bc8063)) (q (w 0x77c66780c9142a 0x35400b40d985ba 0xbec0fc8241013e 0x5045248635127a) (w 0x198c1a2877b060e 0x1e7401882650366 0xb74169880f031a 0xad2018c0f51082)))) (q (q (q (w 0xd1c150833f18aa 0xb7411689c10696 0x2f8c141825c81bb 0xb7406e8031058a) (w 0xa0c64886708063 0xb145f18d65052e 0x21458b40dd85ba 0x37e018822d00ce)) (q (w 0xee2076c49102b9 0x37406f84571572 0x456228821e8213 0x237c3d08d6310dd) (w 0x4540848813113a 0xb4c133826501be 0x63406e80f50062 0x21d461b87dc8213))) (q (q (w 0x2b44033808510f2 0x114408589b9059a 0xc1c19382a108ae 0x8b40848c7f068a) (w 0x63406e82dd0062 0x21608580dc80cf 0x1a41b8806102f9 0x5c00d850d01b2)) (q (w 0x114408789970192 0xa5404281b708b6 0xcfc64e826704ca 0x77c4d08c4f199e) (w 0xb7401880dd00ce 0xcfc62a80de8037 0x27041a583470542 0x6e11682dd0036)))))) (q (q (q (q (q (w 0xfa018cdab10b5 0x21600d80678c1a 0x21aa064c60d0f39 0x9ac033880f02ae) (w 0x26b463f818d048e 0x6345074067807e 0x6ac05e877b0062 0x216c0ff8ce7013a)) (q (w 0x1e74435887f110e 0xb4c01f8085101e 0x1dea018c2dd0036 0x21fc443885b18b6) (w 0x2f64dc880f10d6 0x6c16980670061 0x147c2ab8c868063 0x32642e384cb0562))) (q (q (w 0x1f6467e82dd0942 0xc4169801b010a 0xa0c5ae871280cf 0x6c04287d900ce) (w 0x1f62018c03105ba 0x2740c840678c1a 0x218c45587830f4a 0x53c0e08186810b)) (q (w 0x3760b3884c81b3 0x37e1c3838b0a91 0x42618d82eb0689 0x2922087cda91389) (w 0x6cc1d141298752 0x55e16e8327141e 0x6c01f860d10b5 0x64613f854482e7)))) (q (q (q (w 0x5c34783591449 0x70632b82388357 0x42081c2df0205 0x67c14640118026) (w 0x760cc801c84f7 0x14aa07ec19d01f9 0xd46d941998922 0xcbc3a0824304c6)) (q (w 0xd626b824703c2 0x352a0cec2010311 0x23540984201848e 0x19c2f042638106) (w 0x19e00d8329007e 0xa0c574863519c1 0x32467e809d031e 0x203c43581450622))) (q (q (w 0x26e43bd8757110e 0xfc0ab80070c1a 0x5cc01882d30036 0x116c163406780ce) (w 0x13c446181cf09da 0x26dc32d854b046e 0x1e7404e85b70c72 0x177c0c682470a4a)) (q (w 0xb7419489ad18fe 0x22040ab877b02e6 0xfc306880f0fb2 0x55c25582d30036) (w 0x19e01880670036 0x21dc659804f1145 0x13e45887870e7e 0x62a064c0f50311))))) (q (q (q (q (w 0x10843f3418b8c76 0x63417b8639136e 0xb942cb89ad0652 0x203c440817300ce) (w 0xb4c00d803f0c1a 0xb946ce8712831f 0x55c3bd428d80ce 0x3d43ce809d075a)) (q (w 0x6441638275101e 0x19c17281730a8a 0x63c01f860d110e 0x78c06a894482af) (w 0xfc306828d02ae 0x64600d806705ca 0x2fb2146c4f1024d 0x19c00d877d01ce))) (q (q (w 0x3152073c1910016 0x9945b482a58542 0xac6073806705ca 0x6cc3ce81290ef5) (w 0xb1c087827501ea 0x203c03382e50a8a 0xfc306888703ce 0x63c07382d30562)) (q (w 0x2712073c1910016 0xb94073818d054a 0x1c1460640e780ce 0x1ccc3ab879d10d6) (w 0x55a087c881101e 0x1df42e3401b8036 0x326c049865f09e2 0x19c17288b30e66)))) (q (q (q (w 0x18344408173039e 0x39c00d81df007e 0x27431d85b682af 0x62a0c8c18d0f3a) (w 0x3d43ce809d0282 0x1dec0c889c51292 0x203c0ab82e5081a 0x39c0ef803f0c1a)) (q (w 0x19c0b9801b039e 0x27bc13a82c08317 0x2742db8635127a 0x2da41a5879d031a) (w 0x221c0b9818b048e 0x55c206877b101e 0xfc306806705ca 0x63c073801b03be))) (q (q (w 0x21fa00dc03105a6 0x18bc0ff8077088e 0x18d449e895d05f6 0x315c0424031830e) (w 0x1e42033c9b9017a 0x16c43ed4077842a 0x239417d8ba119ae 0x257c33d893d1312)) (q (w 0x337c67080310c6a 0x2f403b899b03d6 0xfc06184811372 0xb643ae40318036) (w 0x7fc16586491146 0x239417d833908a2 0x244203bc01b0186 0xc1c18585e30a4a)))))))) (q (q (q (q (q (q (q (w 0x27cc33e807780ee 0x18d445e895f127a 0xc16d8cdf19c2 0x21600d80c30902) (w 0x7fc1da849307ad 0x1e8c3b3879119fe 0x2f63cc879b0f3a 0x30c05e80850061)) (q (w 0x19a018c01b007e 0x1b0c01882f300ee 0x257c49e89f30cfa 0x337c6708635117a) (w 0xfc06180bd05b6 0xc600d84810006 0x19e0ea89cb0ead 0x1de3ce8a690f51))) (q (q (w 0xbbc49b86c30992 0x1e8c1da82f106f2 0x1e743b384930f32 0x2a5403b40858f36) (w 0x339205ec79d18ae 0x27ec27887930b66 0x21c3d2879114ba 0x35cc29283070992)) (q (w 0x1d9c24985891532 0x1b244db86cf0d0a 0x25a40fc8a1881cf 0xed40abc5170276) (w 0x38c66a8b5505de 0x1e641e984f30f42 0x1e6c3ce87670926 0x1e943d4871d126e)))) (q (q (q (w 0x1e4c00d878e81c7 0x178c1838d2d0b42 0xed40ab879082e7 0x14dc3d1808516aa) (w 0x11a40b9852501c6 0x24dc38e80e70f52 0x2f436786c30d0a 0x1e743b384930f32)) (q (w 0x11943c940858f36 0x124c3d489690036 0x112c6918790817b 0xb2c2bf85c9010e) (w 0x124c16b861b09f2 0x1e4c18b879b0f3a 0xe7a043c7670036 0x1a144ae8a31163a))) (q (q (w 0x21a071c6cf0d8a 0x2143d580bd014e 0x1e743b381d50006 0x1712043c7450f36) (w 0x315c2bf87a50f1a 0xc5c16780e3138e 0x356c3c940a78f1e 0x1e642498087014e)) (q (w 0xc04287ab017a 0x1e6c3ce876703aa 0x1e42053c45f0e8a 0x54c1bc841f06be) (w 0x1b0c3d18937076a 0x21c05382d702d2 0x124c04287ab017a 0x1e6c3ce876703aa))))) (q (q (q (q (w 0x21600187990e8a 0x28f42f68b730ff5 0x20941328108810f 0x7412f8731007e) (w 0x2edc04e80970136 0x1d543f9891301f6 0x1b3c31e80871076 0x7625c86c3126e)) (q (w 0x23fc2258a7b08c1 0x2574412831701c6 0x44c0b640a78d8a 0x20b418b861b017b) (w 0x28f40a185ed0eba 0x158c00e801b014e 0x1b0c49b86cf0c62 0x7604280670972))) (q (q (w 0x12146b9841f0599 0x1b0c49b814302a2 0x13c45b6805c814f 0xb2c2e48ce516ea) (w 0x35cc29283071612 0x21e43aa88251532 0x214001801b014e 0x26dc367868501a6)) (q (w 0x27ec412405d8d92 0x3ec183825f1a32 0x21e43aa87f31ae6 0xc00e805d010e) (w 0x24dc367863d0d0a 0x21403384b90d86 0x27404d8c22803b 0x328c28989130442)))) (q (q (q (w 0x15dc69184c10eda 0x2efc0a4814d083e 0xed42f2828b1576 0x1dcc3c087430ef2) (w 0x24dc367863d003a 0x19c25c86c30e3a 0x135c33d401d810a 0x107c2f885770c82)) (q (w 0x121400f80f70776 0x2ac0a185ed090e 0x1ee43a9877702ea 0x74430883710b2) (w 0x1b3c31e85ab0ac6 0x19c25c86c3126e 0x77c277401d810a 0x318c54f8c1e803f))) (q (q (w 0x234c00b820d12f6 0x115421385790706 0xc51684c70852 0x318c60f405d81a6) (w 0x5c469820d12f6 0x297c500842908aa 0x131c1c185930b22 0x29e38a8484810f)) (q (w 0xc345be80d10cfd 0xc340fa88fc8157 0x1d5407d87f281c7 0x16c44cd8b6a81cf) (w 0x1e44b981099bea 0x57c031817e80f3 0x274018406382c6 0x2072018c085007e)))))) (q (q (q (q (q (w 0x1eac45288791472 0x7fc48b411390d2 0x12443aa880d05b2 0xa9c54280c30226) (w 0x25ca0a8c44707ce 0x16c43a74153862e 0x25ca0abc7650ec6 0x271c419415f8c32)) (q (w 0x6c40ab815f1162 0x1eac5cd879282af 0x202a0afc79b0f22 0x5b63cc8859029e) (w 0x216442d80ab1015 0x1d4c249861882e7 0x216442d88670eee 0x1c01f80310186))) (q (q (w 0x94467041758036 0x38c417418b99be 0x63e4558873102e 0x6466708735030d) (w 0x79e214828f0af9 0x218a0f5c09d07a1 0x21844348ad7077a 0x84c41b885d10b6)) (q (w 0x1fc0dd4213813a 0x2df40bd817d128e 0x19f40c383f10276 0x8dc32e88d712be) (w 0x8860c78880842b 0x76a034c06902c5 0x21e440e88a5076a 0x20b20edc8690f56)))) (q (q (q (w 0x1e8c438881501c6 0xa2e12a897c84a3 0x13e18b85b1009d 0x20ca147c92710f1) (w 0x27f41a242038406 0x100c52342a58bc6 0x6640e18a368563 0x25545cf8491076a)) (q (w 0x25cc0808df11bea 0xf9c5778dcc8387 0xad41cc84ba856b 0xa3443942b5876a) (w 0x765b8801c851b 0x7e416d8b9d0315 0x62e121823f0112 0x1c7c39c8bd90e51))) (q (q (w 0x53c40a42bd8e4e 0x9ee15e827b02ba 0xed4640840b15dd 0x9ec22384911b9a) (w 0x18d44f98ca2857b 0x203c43f82f703fe 0x208a160c86b10b6 0x5ce3cc886902e6)) (q (w 0x2094416814f0569 0x2292161c1ad100a 0xb4e43c840b056a 0x37c20afc61302bd) (w 0x1cc42fb8873164e 0xb6e438880d104a 0xb7640583c11045 0xad60ae854d0569))))) (q (q (q (q (w 0xb0c15a83c11029 0x124425d86c505ba 0xb4c43442b585b6 0xacc21c42b5856a) (w 0x1f0c44f878319d2 0x205c3fe884b111a 0xabc5bd42b38806 0x1ddc33f86351492)) (q (w 0x1fc4405882305ba 0xed428942b38566 0xb0e6f88955173e 0x1e92169c1c312ed) (w 0xb3c53e42db8442 0xf9c3c887930e8a 0x156c3ce878f0f56 0xa3c15842e38f56))) (q (q (w 0xda147c8690816 0x1d544128189059e 0xde3f9880d01ce 0x1b1438e856105b9) (w 0x38c41142b18d86 0x12441588c571016 0xb761478251006e 0x1d4c172c30d057d)) (q (w 0x1fc40b6880b1046 0x12441588c5685e7 0x1b9a158c80d102a 0x1d9465180fb14ca) (w 0x21e4401881d114a 0x38c60242fb90d2 0xbcc04e8bd31756 0x1f6c651431194b2)))) (q (q (q (w 0x27cc6f88b9f0b42 0xfc04e89130c6a 0x374401143298886 0x1a7c04e80f9030e) (w 0x1a1c3d443318c7a 0xc340cc86190f4a 0x1e443c9874519aa 0x1e6c3ce87ab07ce)) (q (w 0xac219bc0750f32 0x9540b9840311e2 0x84e10982510442 0x19f416288bd0191) (w 0x1d540a88d2d04ea 0x30c18680d90b62 0x32603a82a70226 0x6f416b83310d9d))) (q (q (w 0x1ec440388110e9a 0x3662d5880d1016 0x5462ae851b0655 0x88661b80e30681) (w 0x44a158cd1f0f39 0xb042b1838d0426 0x1fec51c87e88427 0xb063f8878f0fe6)) (q (w 0x1d3c07d83b50339 0x1fac412882d105e 0x6643d5419d8f26 0x1e6c3ce8cd50f4a) (w 0x11413141998f32 0xc190826d02fe 0x98e0d780f1000e 0x256c14e84570af5))))))) (q (q (q (q (q (q (w 0x1c2a136c283199e 0x115c40782c50532 0x15e42bd8043098e 0x9b401f87d90562) (w 0x1d5c16c859f10fa 0xa0c04c882700ea 0x1e7444389770036 0x25da021c88510d6)) (q (w 0x15ec14c8457058a 0x10c2c88a9f0bc2 0x6fc07540438006 0x5f20dfc003153e) (w 0x1b9c041863d1636 0xdd407e85610e66 0x24b4282887f1102 0x1dec2d3887d098e))) (q (q (w 0x1d5c03a80fb074a 0xa6414d82ed0fea 0x17241e288270596 0x112c2138d5b0b8a) (w 0x15e42bd84c1083e 0x163442d879d1082 0x10c0df88870006 0xb9441340fd90d6)) (q (w 0x302c280810e85b3 0x1e743ab80fb09e2 0x4a43bd81b30fea 0x5c41a38247031a) (w 0x53c3ab80fb05b2 0x203c3fa89610b8e 0xa1414182910526 0x6fc44380fd04ea)))) (q (q (q (w 0x21ac42d80430b1a 0x6cc3c440438f3a 0x3ec36985ed0e82 0xd7c3b283470816) (w 0x117c2258475059a 0x1eac43c880310d2 0x10c0df8d5b05d6 0x43e132895081fb)) (q (w 0xc07e89ed1be9 0x16342c88df481fb 0x2bb40c840fd81fa 0x1b3c4ac863d046a) (w 0xfc4dc809d0246 0x63413281b304d6 0xa841a28247068e 0x3fc3fd4129853a))) (q (q (w 0x17440ae8ac10a4a 0x16844ae84910e4e 0x74c36289011be2 0x16342bf85cd0252) (w 0xa741508347031a 0x1fea07fc58d12aa 0x16840b7808709ca 0x24dc48089551be2)) (q (w 0x26e41f784bb0d86 0x1c6a781b512f2 0x3f42e6804301fe 0xa841a3818d0b1a) (w 0x3fe2c68969053a 0x1cfc1f7809103ad 0x353c0da89790f0e 0x5764338347000e))))) (q (q (q (q (w 0x1cfc367863d176d 0x1d8c094817183a6 0x21dc400886702ba 0xd1c0c680ff0f52) (w 0x10c2c6829d0542 0x219a07fc0fd0b9a 0x4a63b1819b02e2 0x9ac01f84351151)) (q (w 0xe920aec7a904ca 0xa443c3857b083e 0x5c61a483450366 0xc9c12f81f51035) (w 0x5740b883070636 0x1d8c0cd80fb0252 0x21dc400886707ba 0x1684094c5cd0f52))) (q (q (w 0xc6c06887e882bb 0x1ec01f4171860e 0x17340688dab173a 0xc045a9857a80f7) (w 0x5c403d87e9050a 0x1b0c362863d126e 0x66c23482d70d9e 0x5743f9874b0922)) (q (w 0x2bfc3f4407b8252 0x2443fd88fb098e 0x24042d0872701da 0x1d545db873082bb) (w 0x1b3c31e815d0fe6 0x173403d81a903a6 0x1ee4b489550252 0xf940d9878d04e1)))) (q (q (q (w 0x13c42e683e7010a 0xd1c0c68345062a 0xbac6ad844b059a 0x10c07e80ff00f6) (w 0x2eac693803e8253 0x326413582671bda 0xc0c2a9886282bb 0x740d9827b07de)) (q (w 0x26dc0ae8509145a 0xb5c36786c90c7a 0x13c4238845f0922 0xd1c0c6835f062a) (w 0x112c1668345048e 0x3fc03d82eb1ab6 0x4a6094804301fa 0x21cc438852715f5))) (q (q (w 0x21645e98c99145a 0xc54278845f0252 0x112c1668347031a 0x3fc03d82eb1ab6) (w 0xe203dc04301fa 0xa1418d81299232 0x2334271818a82bb 0x40411982670abe)) (q (w 0x1b0c25d8c5707fa 0x1745cf8ad9126e 0x25546f8896902de 0x17344dc80431202) (w 0x574174896101fa 0x3fc03d80071a9e 0x634087805e81fb 0x1ec0038d4f01fa)))))) (q (q (q (q (q (w 0x100c02e8c0e80bf 0x17344dc84810566 0x235203dc04300be 0x4cc09780b5816a) (w 0xebc2bd82950522 0x3d45928a4d083e 0x24dc001814315ea 0x3f602184bb0d86)) (q (w 0x3f40b782ed0b8d 0x153c57e852509e2 0x1b2434289b707c2 0x10c03d84bb0d9e) (w 0x26e4500800704d2 0x17c24085cd02e6 0x1c24497407b848e 0x1ec4128779101a))) (q (q (w 0x10c2e689b902be 0x9a4123805f0902 0xc2c387407b800e 0x2034439870913d6) (w 0x3f641288790ef2 0x3fe14c829f11d9 0xc54f85e10af6 0x2b0c0668c568203)) (q (w 0x26e43c488ab103a 0x21a43e48893106a 0xc03d80fd0202 0x91c02f84810086) (w 0xb4a03dc00704d2 0x3362608901098e 0x164447680fd943a 0x1ec2c6829d0546)))) (q (q (q (w 0x1ee003826900be 0x4bc29f83c70169 0x280426d820b0266 0xa8c2c8841d1486) (w 0x1c1348003053a 0x10a407f8038816b 0x1ec14280b50af6 0x112c22b813480f7)) (q (w 0x3fe2f080cc816b 0x17c00182cd0aee 0x17840668578821f 0x43c05a829f052a) (w 0x43e02f800312c2 0xa6417680ff154d 0x3fe02f8003021e 0xa8c2c880b501f9))) (q (q (w 0x2ec07f858d053a 0x1c02f826900f6 0x4bc228813880f7 0x112c22b81368177) (w 0x2ec15182950af6 0x5bc02e804e8177 0x37d44b4890112e6 0x17c240804302e6)) (q (w 0xa7c01c404f9372 0x15ec07ec42911da 0x4044b0804f050a 0x1ec0dc8247000e) (w 0x11cc02440ff80be 0xe426d800d0266 0xa841518297083a 0x5bc18b83d4801b))))) (q (q (q (q (w 0x16446fa8df112e6 0x10c07f857f0b1a 0x12602f82470902 0x15ec02784290071) (w 0xa6414882ed0202 0x1ec0dc8049053a 0x126003805f048e 0xa1414e82990251)) (q (w 0x13c14280fc809f 0x15ec500800c80f7 0xa1402780bb00f6 0x5bc18b86be801b) (w 0x70a027cdf512e6 0x312405183a7098e 0x1304027845f0266 0xa5c15188ed0afa))) (q (q (w 0x1204021857f0b1a 0x2ec4dc8049000e 0x70a03dc05f0372 0x10c05183a700ba) (w 0xac12140fd80be 0x14fc15a402b805a 0xe9c02e83ef05de 0x2ec03d802b0146)) (q (w 0x12400384810086 0x3602f81b9001a 0x115c098802b01f9 0x30a42bd84c10896) (w 0xa74148829b05da 0x6e40248007001a 0x1644080400d80be 0x3602f81b9001a)))) (q (q (q (w 0x12ec361871d0585 0x202c52088148057 0xae01587090ce6 0xac35580c512a9) (w 0x7e41068b6d05de 0x1141208375002e 0x10a405a80b3008e 0x130420f844b08ae)) (q (w 0xc1c1918299053e 0x1a2c2c7857b0a4a 0x2a7c4f585e1037e 0x17c24080430006) (w 0x34c0068049000e 0x138c61580cc8057 0x19ec197801700d6 0x1c02e8900805b))) (q (q (w 0x1ae2148ae2808f 0x1c02f80470059 0xac069800d0092 0xa1403c402d80d6) (w 0x10c016857904ea 0xac4dc805f0902 0xac17689608057 0x1ef41548bc68057)) (q (w 0x37d408488010f0e 0x90a016c97312d2 0x19ec22e80b309ce 0xe421481e7020a) (w 0xa5c0068049005a 0x117c15082a3053a 0x1c2c689b9009e 0x120401585910afe))))))))) (q (q (q (q (q (q (q (q (w 0x90a016c04300be 0x4d4059804503d2 0xb40438a7f09b6 0x28044dc804f08be) (w 0x163414e82a30b22 0x124006802b0afe 0x17c2408043000e 0xd040a98c34801b)) (q (w 0x29a015c157009e 0x50c01f841f013a 0x24040b7805d145a 0x37c4015857f12aa) (w 0x21402f84810086 0x2b62015c9b9001a 0x5bc5cf8a310d6a 0x37c44aa8df512e6))) (q (q (w 0x6c404284810056 0xb0a015c00d00be 0x25cc26383390dbe 0xc1c0d884c11202) (w 0x27ac2f0868b0a4a 0xc0158591153e 0xae006805f0902 0x97c0c8856b01cd)) (q (w 0xe433e88bd126e 0x172416582990672 0x12042bd841f0896 0x1ac006808500be) (w 0xac0df89b90b1a 0x2f4c0688baa805b 0x12e451686c514b2 0x172400e845f0896)))) (q (q (q (w 0x10c01682850522 0x34042805f0902 0xac0df89b90b1a 0x1dbc18b881c803b) (w 0xa1401c402d9336 0x6fc00e8307005a 0x76015858d00d6 0x17b420f845f1589)) (q (w 0x1dc441a80fb074a 0x16343f588250e9e 0x21401581bf003a 0x3602f8043001a) (w 0x13ba00ec5911729 0x131c516802b88aa 0xae0158576805b 0xca416e8c9905b5))) (q (q (w 0xb4160802b0982 0x27414882970ac6 0x8b4003831109ae 0x74142804300be) (w 0x63a015c003001a 0x150c2ae819d055a 0x2dc04180b90582 0x5ec0be839d0376)) (q (w 0x79400587690422 0x1c18884d70056 0x10c2b1822d013a 0xc006801d00be) (w 0x2e1498295050a 0x12442bb841f0149 0x100c260803704a2 0x206a015c2dd051e))))) (q (q (q (q (w 0x16846fa897301c6 0xde01b8878805b 0x37d44b980e30fd1 0xb6c64c8037005a) (w 0x2ac3f4402b8056 0x32c40d402d8fd6 0x2ac2d08815102e 0x2f6441640458922)) (q (w 0xb4022874f100a 0x2f7c45840458922 0xfcc02288030b42 0x91c13480bf0a7e) (w 0x5fc0be801100e2 0x7402182bd00fe 0xa541428003001a 0x34c14382930522))) (q (q (w 0x17c005803f052e 0xb3c0b082b6808b 0x1d540738879101a 0x2eea023c7f3104a) (w 0x11c022801703c2 0x74021802b0112 0xa1413a8003001a 0x17406982870522)) (q (w 0xa5c02f800b007e 0xb407687cc808f 0x91c016cdf504a2 0x2eec11f80890093) (w 0x5c0bd81e1035e 0xa54142821702c6 0xa5c06982870526 0x184034817c809f)))) (q (q (q (w 0x194024824080c3 0x1260bd817d035e 0x18c12381af0059 0x4603080490022) (w 0xb603181af0279 0x1cfc3a08dcd1655 0x5ec0d7872b0e52 0x13c0088091005a)) (q (w 0xa1c1498295050a 0x11c4b08df10023 0x3400e804300ba 0xfc14882970006) (w 0x1b12016c05f0016 0x301416b8bab0782 0x24042e4845f14b2 0x10c0168bd3008f))) (q (q (w 0xc006801d00be 0xb61488285052e 0x7402f80470085 0xa1414b8003001a) (w 0x1140f640478522 0x3400e80430056 0x73c14882850006 0xfc023805d005a)) (q (w 0xae14b805f0016 0x17401589610021 0x3400e8043008e 0xfc14882970006) (w 0x2c82005c05f0016 0x2f4a008c8730e12 0xb3c118801109d6 0x171c3aa803709e2)))))) (q (q (q (q (q (w 0x1fcc4128df112c2 0x10c01681cf0016 0xc006801d00be 0x2e1488285052e) (w 0x21a4179896112a9 0xc006801d00be 0x461488285052e 0x42015c06302f5)) (q (w 0xa1c015818d0016 0x3414282950526 0x5a4171400b8006 0x25a44b085c70f1a) (w 0xa5c14282910016 0xc006801d00be 0x1e8434381988017 0x1e444b4830d0b4e))) (q (q (w 0x461f387ab0f1e 0x107c52081690f45 0x25a45e6835f0982 0x4419082ff03f2) (w 0x1e643cd879307ce 0xb60f788588023 0x179420f898b173d 0x2e7a01bc901090a)) (q (w 0x82c1c1841f0102 0x27422f803f08ba 0x6140c382d701ea 0x1af449b863d0d86) (w 0x37d41c08491006e 0x5c4aa8df11202 0xc00e80111402 0x4ec4b5804300be)))) (q (q (q (w 0xbfc0fc830102b2 0x116005800d0642 0x20b43fd824705a1 0x1af401f820b1496) (w 0x12145208089013a 0x11e26081f9014e 0x2f4c57a892d0e11 0xefc3a9404981ce)) (q (w 0x121402386bd0fe2 0xd7c20f8bcd0092 0x100c01a8b20808f 0x169c263898d0e16) (w 0x13c4401883514b2 0x173c6638872806b 0x61415f892d0c72 0x2094073875517a6))) (q (q (w 0xb401a84910fe6 0xc0409d82ff008e 0x172417682cb179a 0x112c2c685c509e2) (w 0x1145e6835f05ea 0x2c00883210602 0x17c0068003003a 0x25843aa40358086)) (q (w 0x37c468c82cb0b1a 0x21e4406830d16f6 0x2c00887f3104a 0x17c0068003003a) (w 0x542022c0350086 0xed41e1404784d2 0x1265dc84831756 0x205c2d0892d1035))))) (q (q (q (q (w 0x2652027c7e91756 0x16c40f982af0236 0x5ac1868b7b0156 0x53c1618df512e6) (w 0xbb407d875e80bb 0x17242e2892d1b6a 0x130426b84c700ba 0x37b40238c0e80bb)) (q (w 0x36ac01f805d0cf6 0xff4202804f1196 0x1b0c25c84bb18ae 0x24dc31e85fb13d2) (w 0x11e02486bd0d72 0x21a44aa8dc305e5 0x12435a8046809f 0x15ec20f844b009e))) (q (q (w 0x7400580110af2 0x10c02f800d0006 0x25046c14047806a 0x1cc0a7830d006e) (w 0x16344aa8df512e6 0x2c00880470afe 0x17c0068003003a 0x21ca01bc0350086)) (q (w 0x1143438683066a 0x21e44068df117a6 0x10c01b8859104a 0xc006801d00be) (w 0x24b41464037806a 0x131c22584470b8a 0x1a042bc857b136e 0x37c45e980450b1a)))) (q (q (q (w 0xdc016800b10f2 0x10c001800d003a 0xfc47382fa808b 0x22404e82ed09c6) (w 0x112c0ed85c90b8a 0x15ec26084c7083e 0x29646fa858d0af2 0xdc01680450922)) (q (w 0x17c0218011006a 0x2c001800d003a 0x20c50480ba8023 0x15ec0bf8593053a) (w 0x6b40c6800b059a 0x4403a8a0101e2 0x2e001800d00be 0x23b413182990055))) (q (q (w 0x280400584570852 0x6340d6807501e2 0xc02f800d0022 0xf2c0f581c08017) (w 0x774095803f0186 0x1d4050836d03f2 0xf141ac801b0132 0xb240e782cb0896)) (q (w 0xa0c22b82c50532 0x2dec1f8400d8016 0x12e436786850c7a 0x24ac09140118442) (w 0x29fc1238269067a 0x27401f8c13002e 0x26403a84330022 0x19ec165842906b2))))))) (q (q (q (q (q (q (w 0xa642f083d10af2 0xa0c22b82c5053a 0x6c22583c50006 0x242a008c0430016) (w 0x7633d859f03fa 0x17842bc801107ba 0x115c162829d0532 0x112c1e280030506)) (q (w 0x6c0aa80430016 0x46005844b078a 0x91c0b9809d0429 0x30c10989cf0abe) (w 0x131c0f184e3007e 0xa9c00884d704da 0xd6400d809900ea 0x73c14d84270852))) (q (q (w 0xc14c85e10592 0xb1414e85790982 0x34005828308ae 0xde19b83ca806b) (w 0xac01b80350375 0x10a404c801b001a 0x178414d844b078a 0x115c162829d0532)) (q (w 0x36001800b0506 0x5d4018814b0185 0x26413684c7007e 0x15e422583c50036) (w 0xe4001829d0bc2 0x115c1628299001a 0xc6214800b0506 0x5544cd8cdf01ad)))) (q (q (q (w 0xc4008843303a6 0x178400680850072 0xf14162829d0532 0xc22584570852) (w 0x26403a82830086 0x97a006c00b0036 0x74c01586cf0c7a 0x31c2008c0750376)) (q (w 0x30dc0de83410286 0x22f436184b9186a 0xae4dc825f0c6a 0xd44217830f09a1) (w 0x360c1bf8ce90ba2 0x93c1a08547090a 0x48c1c78c37037a 0x25744c48af50972))) (q (q (w 0x61445e86c30c6a 0x27406480d88063 0xfc22380c30226 0x742cf826d098e) (w 0x4ec018802d07ba 0x44015807f02fa 0x15c07a8581006e 0x16445008a77058a)) (q (w 0x15f42bf829d0546 0x34166857b1572 0x6c141809900ea 0xc021800b054e) (w 0x41c00b40038ac6 0xfa005c2df0206 0x8340ad400d84aa 0x761c782248023))))) (q (q (q (q (w 0x1cd2015c0e10071 0xc2c411402d99be 0xa7406740318eee 0x12ec00e84b8806b) (w 0x19f4361833b0672 0xc2c31a88bd0c5a 0xde0018670803b 0xe8201cc2eb188d)) (q (w 0x34f2021cb2707d2 0x120c01080550846 0x24dc61f83f50bca 0x2d5a010c3b51306) (w 0x64c368404584aa 0xc00040479286 0x8da027c5a50093 0x15612b855103e2))) (q (q (w 0x10c564823b0065 0x13410d40338a72 0x15e0f08bf4809b 0x9cc2ab845b132d) (w 0x8fc4ad801b0a42 0x2664036809f03be 0x256c086801b1286 0x174106804a80bb)) (q (w 0x304c00d81df1042 0x25c202fc28300bb 0x32345ed801102ee 0x77c410829116de) (w 0x266400d805f00ba 0xa0402d8b6e80bf 0x77c00d805f041a 0x16e00d87cf00ba)))) (q (q (q (w 0x133400f81df0609 0x16e00d87cf00b6 0x25c202ec1970685 0x1f3c0ef8b6f00b6) (w 0x2dea001c0030036 0x259a02dc30d163e 0x1fc202fc48d091e 0x3132030c7270122)) (q (w 0x2031c35b06ae 0x2dd458c40698afa 0x30c001882a80d7 0x63460b81d480db) (w 0x1014499834280e3 0x1e5c04e883880e7 0x1ee142800080f3 0x132a03fc5630999))) (q (q (w 0x158c1b440818ac6 0x21e2b18670810b 0x8aa04cc56304ed 0x158c67c40a18ac6) (w 0x29650080008147 0xf6a053c56304b9 0x6ac00040ab8ac6 0x841c58c3c8003)) (q (w 0x149c36186cb1306 0x1ff43fd88030976 0x1ebc3fa87f10fe6 0x862d185a50fda) (w 0x178c2f0853d18e9 0x2d667180a28167 0x2de3bf8bd10f41 0x28a05cc40314a9)))))) (q (q (q (q (q (w 0x7443fd40bb88ea 0x117c25c86c3126e 0x314c25540bf8fe2 0x28c3f78b7507da) (w 0x24dc59287f2818b 0x306c35f86c30ace 0x2e044018317093e 0x19c062876d08be)) (q (w 0x28c3fa878f08ea 0x6dc132834480cf 0x1fac18d803905d6 0xe6051847500ce) (w 0x345c12380430ff9 0xc1c18f87eb129a 0x19e25c86cf0d0a 0x19c2f1853b017d))) (q (q (w 0x117c3f9849319e2 0x2dd401c803f018a 0x1d2c3fa81a30fde 0x2f42033c76d08ea) (w 0x1fcc01f878f18de 0x200c60d86cf0c7a 0x1d2c3fa81a300ce 0xe43b6845f08ea)) (q (w 0x124c3f940398146 0x2f409640678eda 0x18c419c878f0282 0x12e436786850c7a) (w 0x28c23a874b00ce 0x1db4185845f034e 0x19e3fa80390fd2 0x2f63f78b750145)))) (q (q (q (w 0x338a05fc36f0ac9 0x1fc2062c04304ce 0x3143fe87f30c9a 0xe43f487fb00fe) (w 0x2dd43b687f50346 0x19c3f580a30fde 0x2abc1bc406799e2 0x1b0c2fd893705fa)) (q (w 0x124c2b684b90d9e 0x14ec3f981451326 0x68c01c87e908be 0x28c5ba876d0fea) (w 0x1fca033c0670fde 0x17ec49b895d0d8e 0x306c36786c30d8a 0x117c0d180671006))) (q (q (w 0x1fd401c87e90eda 0xe405d874a8073 0x19e2528b808073 0x32d401f40c596ea) (w 0x2efc3fe83af1a2e 0x175c3f5856714f6 0x1244183831d09f2 0x1b3c34280a319e2)) (q (w 0x32616b86c512ba 0x1d2c3fa819b0f1d 0x1e3c0ca87f48197 0x1faa066cd4f0eda) (w 0x32e06580cd0556 0x3c0098b0d1081 0x1fc05a87fc801f 0x8a40fb827c8027))))) (q (q (q (q (w 0x2a4c4798d17008a 0x26dc36786850806 0x1ff205acc730d92 0x29141fe84030bba) (w 0x1fc43c78c6f029e 0x1fcc05180cb08be 0x12943e587f50fd2 0x33e05e80391006)) (q (w 0x1b243f589b70549 0x1fdc2018c73016a 0x200c17880cb0f5e 0x1ff458585c10fe2) (w 0xdbc3f783731b8e 0x117c0b287f50f96 0xe425280cf064a 0x33e05180bd1006))) (q (q (w 0x25644c189d507f1 0x1c9c36786c30126 0x2b241fe8415097a 0x10c29c87f1048e) (w 0x117c3fe8db50026 0x1f2c05e87f50196 0x4e67885a30146 0x13b40e78c6f046d)) (q (w 0x1f2c1238b5709e2 0x31cc36789590806 0x10343f540d18196 0x117c27885c3008a) (w 0x1faa069c5470196 0x73c11b8255122a 0x1f2c0688c6f09da 0x32c63986cf12b2)))) (q (q (q (w 0xe420d80d3089e 0x100c2a38cf10f96 0x34622f80130fea 0xbc060890f09d9) (w 0x8f448780c6805f 0x224020837709da 0x954011402f805e 0x6cc3f5878f18de)) (q (w 0x1fdc04180d3005e 0x100c1b787ed0f5e 0x117c0658c730d9e 0x1f43048054805f) (w 0x258c1cb852f00a6 0x12b404980af0162 0xbc393887b04ae 0x18544c189b701a2))) (q (q (w 0x1b3c36186c912b2 0x32c22f840318e6 0xf243fa803902ca 0x16ac06787cb017a) (w 0x33c400980a308ea 0x2ed43fd40138fe2 0x15c17a402f8276 0x36d2020cc4b176a)) (q (w 0x1fc27484f1024e 0x27744db80410ff6 0x168c67880c90d92 0x1fcc3f880cb05ae) (w 0x10403388028083 0x1fd401c845f089e 0x10a020c013017a 0x324017405384d2)))))))) (q (q (q (q (w 0x1fcc39386d301da 0x31402088030fe2 0xe43f780cb08be 0xbe3c780130fea) (w 0xbc05e80bb017d 0x37c4fb82f8805f 0x17ec24480b90ada 0x26dc36189370d9e)) (q (w 0x148201ccc730d92 0x1fec29d85e30302 0x200c01c83af076a 0x1fdc245849100be) (w 0x1b3c2fd87e90fda 0x81201cc0cb18e6 0x15b417c82fd043a 0x194c01c8bb90bca))) (q (q (w 0x17ec49b85e70be2 0x236c36786c301ee 0x14c3fe840318e6 0x1fc4030809b012e) (w 0x53c06587ed0f5e 0x1fa423a874b19e2 0x2f4116878f005e 0x4e009845f0fea)) (q (w 0xb5c401849d13e9 0x291445e83fd0d86 0x53c678801311f6 0x2f43fa80cb08be) (w 0x1fcc01787e90f1e 0x30c00140138146 0xbe03180e48007 0x345a01cc5a50195)))) (q (q (q (w 0x201c541881f14ae 0x4ec28c81f903fe 0x19f451b818710ae 0x197446b89f312be) (w 0x1061a9834f0cb2 0x2b8409d8437106d 0x8d40fc8903100e 0xd3c02c40418082)) (q (w 0x168c422405386a2 0x15e18589de80ab 0x215a02ac0550091 0x954029884b1ae2) (w 0x214c0128989048e 0x2742ce86a70d42 0x1241a7834d079e 0x6c40f87950342))) (w 0x13c3f68055107e 0x12c8371076 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6899906522572792053874),(1,127006479409216),(3,1425561),(4,36271648864101102482980898),(5,873798944769122442),(6,95665095450673),(7,107215269806113),(8,8855495606857878519947),(9,119309226369078),(13,1581239),(14,390660774542806199975480254115423709274138),(15,1040455772025577647),(16,623994323982904481155985834016),(17,71946493676246668789299004826024402958),(18,129202683142191),(20,128450951049373550557331463),(21,846779546229506199),(22,102265050619931),(23,1058449279075877039),(24,864776895597092923),(25,75264524660127113913163943),(26,16980345017),(27,2031846),(28,12214755361),(31,1425454),(32,279806790116250537957490155534),(33,1121528813870227632),(34,279805884528870633537433624608),(35,58034195383254618657267743),(36,114),(37,7158160957199395111050),(38,136129065463146919049809389030130734678022),(39,55),(40,100611824025647),(42,1884227),(43,11584848044704326213661),(45,7708108006276379231926934898696224),(46,10551893411576533925905),(47,117269494288334069109948482),(52,124258908258418),(53,1139547608614191288),(54,105565398024256),(56,1121502420288675873),(57,29319845682366284872990737),(58,12886147105),(59,12987624771178794827801),(60,13086613519),(61,12550824050),(63,15705333875),(64,15436898419),(66,9335137998013805961331),(67,16644882547),(70,91280762078642418556985386),(71,1121528813870317752),(76,15435980878),(80,16643940430),(81,16644489331),(82,1597554),(83,15435980896),(84,792351447766887042228163149856),(85,1121512318041210995),(89,9335137989766931824828),(90,1382800026556064457905028199057750219362140188),(91,86446682307337515455217678),(97,105565397712943),(102,869294793908731937),(106,12349530259),(109,127242468005662085500534803),(110,136904701403248),(111,1657386792527667271),(114,8670843516337842946223),(116,116010826260627),(117,139104932823256),(121,1080966727188471920),(131,828762948495417479),(138,139104932520087),(140,1072082975572320985181528924174),(146,139104395132958),(159,1360182748199043086),(163,127005875363990),(179,136905372786883),(182,12482887707),(187,1121528813870047398),(188,136901479940247),(210,85771571437601),(214,12886081569),(222,9150422813660022513722),(230,1819509227992186914),(235,3579078221848289452046),(236,10847144912193109426215),(253,57491443542417847953778846112267059206),(256,96218407903247),(257,136352327729185),(259,10994736881380184383498),(263,8670843515787013144710),(269,123314123386405014953541657),(271,139104932790455),(279,1059696320886729280101571313679),(293,1121523863920246935),(316,8855139800492855271457),(324,102816686727315),(325,34154552751084675143041038),(344,6442835983),(349,1080966172666748955),(363,12987070831177367224352),(379,10551969999160760197152),(393,16712007869),(416,9298275989428407902297),(435,14794739153262386675778),(445,61146921975063847792725458119232389154),(446,1468229558448218118),(447,12986944727088460570656),(452,517249969260297448407461202620828797698114),(456,111234457600773039487164461),(458,139104396075228),(461,1139547611030438076),(464,1121528813870252208),(469,76171514199765411928932528),(473,199027308986435),(487,12322780866295170981919),(492,136905573728407),(495,127008760971415),(497,72539681625894416395108392),(499,16912195614),(501,23879015370789649801011222),(526,16443203723),(548,29319845722916825407553565),(576,12886179873),(602,1085463728604979342),(609,194620672491619),(626,104576031436796394391986205),(639,13282196222757367775272),(665,307042076882487431396084695084),(682,12214755358),(704,124806851911818),(705,139100435980403),(707,1675407239156768852),(745,136349106462736),(754,12765628834750780792858),(755,14351864145614343323654),(760,14942159955973048975366),(761,15089733908562725388294),(762,1842027226129039394),(765,3547451),(775,3350797),(776,3481873),(777,131947905556510),(778,3547409),(782,3350805),(785,3449113),(793,3023135),(798,3547423),(799,14499591248083033849922),(801,3187043),(802,3187015),(807,3350823),(813,3481903),(826,131956831314032),(828,3350845),(834,3547457),(838,14942313105852063088706),(839,124804368777350),(840,80273610948643),(842,80273610948709),(845,80273610948638),(849,3481935),(855,1035908187906162790),(872,702641815480746012),(873,3579064710499651502097),(886,1080913392954646575),(890,16643940382),(893,3416435),(905,1035929081647349934),(925,136349643333656),(1116,12322934001327489499206),(1118,3383583),(1125,10551947470165694996502),(1127,1292568830941724704),(1132,12986944725439260139551),(1138,1059731987518848873676346228762),(1140,1058448728514674830),(1143,126454038683672),(1145,11806425149669892284448),(1146,1080949679992873053),(1147,14206428078128464511811598),(1148,3732416480631746550397719739105311),(1149,10551947470165694996494),(1165,1044962122311065775),(1166,136904768422041),(1168,1139543212648317130),(1169,19647258394216945615552526),(1172,3514721),(1176,136904768413846),(1179,3383643),(1180,2892123),(1185,864771402066083904),(1186,80273610948704),(1188,12685074582),(1189,1040432131049119914),(1195,819735405792378934),(1196,3547439),(1198,3416445),(1199,3514655),(1201,12322861933837510909966),(1203,14315123807345938333762),(1205,103366643826827),(1206,1058448728581857446),(1217,3383631),(1220,3416411),(1224,24181431293125797785845774),(1227,1044962120432017583),(1232,15503745190),(1236,80273610948686),(1237,85768349671451),(1243,3481969),(1247,1040432681274704047),(1265,129207784136843),(1273,3416427),(1285,16712007896),(1314,29319698112917294823981070),(1325,102816686727318),(1326,13577312604388730871887),(1331,102816686727334),(1344,1589839395724034140),(1358,1121530463808970968),(1369,128108541304966),(1370,56825306493165181198278796),(1381,10551893412126692425745),(1386,123617277192009961460531234),(1406,34155991763780352463994912),(1420,139104932790456),(1427,1121528814205984944),(1430,1878069771875745884),(1437,139104932823228),(1438,1139532215182966941),(1440,1121528814003601438),(1447,132506655146185),(1463,12282282134),(1466,136903761952962),(1469,11806479192865622130720),(1470,11806479192865622065184),(1471,139104932921527),(1474,96218407903275),(1475,136905372786904),(1480,103366643867802),(1481,102816619405466),(1485,309514329630138468605683433504),(1491,122407096840658888262115334),(1492,14905419607257471377442),(1497,1085463728873414798),(1505,29319698112943136232964110),(1512,10551947455322220896270),(1514,1360178899908419598),(1520,102816082509963),(1521,1040432681274695830),(1524,8670987639222433071242),(1528,1139544860371943580),(1534,1121528813870399654),(1544,34155733468823776722681870),(1545,100617260753031),(1566,12322906976431257542726),(1567,12322906976431257542670),(1573,1058470169796796554),(1574,1058470170803527855),(1579,12987016787981905813536),(1582,15435980830),(1583,138544975421470),(1593,12987016787981637378080),(1604,136901480038550),(1627,1012654900665982928595003260938),(1639,1040432681274720431),(1643,136905372786839),(1656,15436529779),(1658,12214755424),(1661,16643940448),(1680,23878056036510077672480790),(1703,12953297049),(1732,1360184397399375886),(1742,1121528264047132851),(1743,16980476089),(1746,13577312602189237706800),(1754,9187527987483609186358),(1772,279807093454708262015361998880),(1779,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1968144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6841a7834d07d5 0x1fb400d881f0f2a 0x3d441b883f009e 0x9540204025804a) (w 0x6c40f87950342 0x10641f804f0fda 0x14940e78d89164d 0x27cc42583b317fa)) (q (w 0x1a84020885312b2 0xf3c04e859d0d4e 0x94424807f106e 0x1e54024834f069a) (w 0x2e142a8402580aa 0x260c4f986ef0a32 0x20dc45c84030d42 0x16744298bfd1096))) (q (q (w 0x20fc1a9834f069a 0x1fc48d84f103be 0x13c3f680490a1e 0x10602a80250fa2) (w 0x18f419e82010311 0x12d439640538d0a 0x24402cc0891096 0x1a9c41b83fb1172)) (q (w 0x1e5441f834f069a 0x1f4402787ed03be 0x162030c055004a 0xfd41fd88b9080a) (w 0x369202cc34f069a 0xc2419e884b0012 0x201c12384b50676 0x24447482430e5a)))) (q (q (q (w 0x6841ae87b50112 0x212426b881f0f2a 0x1bbc03086850082 0x77c02c859d1306) (w 0x20fc01287d100aa 0x12402787ed0036 0x62407a81468083 0x207c3ca81a10082)) (q (w 0x13c3f6883f0036 0x18f402a80250fa2 0x2ad2012c83700c2 0x1b2020c06f00ca) (w 0x13c02487eb0b46 0x25c0a68186809f 0x9407b8cb680ab 0x186467818680b3))) (q (q (w 0x1d12031c0f3102d 0x2a0416b406580ee 0xc4c59d40678922 0x278c5f0406d8a02) (w 0x2e4c3bf406f9896 0x21bc0a781431026 0x1de09d8cf10f42 0x20e47a82790971)) (q (w 0x24e0c2805500b1 0x17ca057c0250be1 0x941b340b9804a 0x2f6012868c8177) (w 0x18fa05fc02512cd 0x942f340c1804a 0x31e0128ba6818b 0xe22064c0250a65))))) (q (q (q (q (w 0x9401140cb804a 0x33e012821a8047 0x17a00ec0250039 0x94026405f804a) (w 0x13600d80c2804b 0x1ca001c01b0005 0x123c0674073833e 0x92a061c8d90976)) (q (w 0x5da068c93105c2 0x25c20940d383be 0x30406286a90116 0x22e246848f00be) (w 0x862052c0a5002d 0x16943f7801f17d2 0x5c1ab83550d1e 0xb5c05a40a5814a))) (q (q (w 0x215422f80dd128a 0x3d4494859d08ba 0x1a4411c88f70cba 0x3c1aa83590d2a) (w 0x26a403c89a1039e 0xfc00d894305e2 0x1a6c3478355003e 0x20f2007c83d02ca)) (q (w 0x8e432e895f17a2 0x11c4d081cf00f2 0x7e434d800f0da2 0xfc05280010036) (w 0x1a3c00b8355003e 0x169403d80688003 0x29400b83590d1e 0x122000c00112ae)))) (q (q (q (w 0x5400086af0b46 0x1ea2000c04b1826 0x265a007c59d05c2 0x1ea400d826f01a2) (w 0x167427885550f42 0x1243d28afd0b46 0x56123879d0f32 0x23c28084511261)) (q (w 0x16743d087a9008f 0xcf416580490b46 0x1554123801b0f26 0x1243678685002a) (w 0x172414b8712802b 0x1942aa800f011e 0x184c3918269000e 0x12e425d845f080a))) (q (q (w 0x1e743cc8049002a 0x5619e8002801f 0x1d9c1968b3b0de9 0x1243ce879b0926) (w 0x3e00783e70916 0x167422f821f0f51 0x3222025c4490aaa 0x167413f87a90056)) (q (w 0xc1c18587910aaa 0x1e6c3b384930096 0x1aa015c0490f3a 0x12e1968b3b094a) (w 0x15542ce87a905c2 0xae02487970056 0xcf463983930011 0x1552004c67d0d86)))))) (q (q (q (q (q (w 0xac032c7930036 0x194024402b8092 0x1ea417089be80cb 0x1554034c59d0f42) (w 0x1e9412a803f0b46 0x3c01580650092 0x1242ce81248057 0xa44000402b8056)) (q (w 0x252c0ef89bf041a 0xeac2d18b4080cb 0x16743d4879705c2 0x1ae015800f0092) (w 0x95401f85a300d1 0x6c3c9806b0f4a 0x2a72034c00f0092 0x1552035c04316ea))) (q (q (w 0x19fa034c04900d2 0xcf42bf8525165a 0x1e84001806b164e 0x1e5c02485a30aaa) (w 0x1eac3ce8c5f001e 0x1e616580690056 0x155434280150f41 0x1e9462b86cf0b46)) (q (w 0x1a43cc82cb00f2 0xac62f859d0f52 0x25aa00ac0490f3a 0x78c00b830704fe) (w 0x1a141448a670676 0x12ec5cd86cf0f22 0x1eac034879b0f2e 0x543ce802b18be)))) (q (q (q (w 0x15542d187a10006 0xe8430940158092 0x168c3d0801507fa 0x1e74007859d0f52) (w 0x138c4b6400f8092 0x2dd4047401580de 0x12a00bc1670086 0xa74035402b806a)) (q (w 0x1fa00bc01702ce 0x2dd427684e90066 0x59c0248b87089e 0xf7c0a340338a02) (w 0x442c0403583be 0x82413f80008023 0x282000c94b03be 0xce02480990066))) (q (q (w 0x10e1968b3d0165 0x16943f8807f0069 0x2f8a034c0490132 0x1ae17080118022) (w 0x6c0ef8069006a 0x2642d280a10fe2 0x6c03540698092 0x12404081df00fe)) (q (w 0x1fc00d801080d7 0x46024808103be 0x12a019c03300d1 0x21a45b78c890572) (w 0x28441c8031061a 0x16943f880510036 0xcc01f80491016 0xb8447c406990b6))))) (q (q (q (q (w 0x1be2d287f10142 0x91c12a83a110c5 0x30c1fe806f00f3 0x16403488e51252) (w 0x2643dc885d01ea 0x16943f880510142 0x1c3a9880b02da 0x25442d804910b2)) (q (w 0x1be019803f001e 0xc34434811500d1 0x1bc0c2895f045e 0x16943f880510142) (w 0x124007880b02da 0x1a642d8033007e 0x1e42fa83fd0185 0x1ee442e824d0492))) (q (q (w 0x21a4165804a80df 0xcec5be833d0062 0x22f433e86c300de 0x6c028806911f6) (w 0x2642d280a10fe2 0x20e400780491016 0x1d4c01f885b10b2 0xf62018c033000e)) (q (w 0x78c4d48a5b083a 0xb840188a670512 0x12405080490132 0xc42d287f08063) (w 0x5e416340318092 0x1460a480c48067 0x1b4423802b0efd 0x1b603f8b4e80d3)))) (q (q (q (w 0x21c02483950086 0x168c03488550f0e 0x24c2021c0490b3a 0x22c4034c50119ae) (w 0x16742d18043113a 0xac45540438092 0x167442688a90106 0x122c24980430092)) (q (w 0xae08884b905ae 0x26c07b808b03f5 0x1dc037c187030a 0x1e620085a30f7e) (w 0x122c24884930085 0x20e04d81fa80f7 0x1b2043c14317a2 0x22c40218b3d010a))) (q (q (w 0x1242ce878710aa 0x2e4c40d404380d2 0x61a036c13b029e 0x1e1c03680838106) (w 0x1a43e3807b010e 0x1242ce8031001e 0x4ec5c982ba80f7 0x10040374085801e)) (q (w 0x2160428de680df 0x1e403d87c300de 0x1b3c361863d126e 0x3c02484010056) (w 0x51c01f402b8062 0x27403cc0f500df 0x1b3c31e8a45030a 0x19d4042807b897a))))))) (q (q (q (q (q (q (w 0x22e0248031001e 0x1dc007806900d9 0x1b6024859d0b46 0x168c2e980d30e6d) (w 0x9fc17e8812812b 0x7e417082c504ea 0x25403d8bb3006e 0x22404e80f5007e)) (q (w 0x3c0368a45030a 0x18f402485a30062 0x25625e86cf0bf6 0xebc62680571025) (w 0x121c44a803f0ada 0x124c272809d090a 0x20403b877f016e 0x1a43c340578b46))) (q (q (w 0x15c2ce807b0286 0x18f42fd86c3126e 0x6c02784bd0d9e 0x254024800f0062) (w 0x1ea015c02b0116 0xb202bc4030286 0x1ec183813b1722 0x1a1420187750152)) (q (w 0x2052016cc730d9e 0x1ac28e408b9726 0x37c0468525007e 0x194c1be8391040e) (w 0x31c05486990dba 0x1ec4404881b00b2 0x3e41d7808b1726 0x62460883f9187e)))) (q (q (q (w 0x13c024859d0b46 0x1a1420185470036 0x26dc361898312b2 0x1b3c31e80550d92) (w 0x53c09d803118e6 0x4401a406b801e 0xfc0ef80530596 0x1ec035809d0306)) (q (w 0x151c00d804f001e 0xc463986cf0806 0x13c0078057005a 0xb12008c0310036) (w 0x61407a82e11b3a 0x18f4008803700ee 0xac2a38c730d9e 0x1242d18031001e))) (q (q (w 0xcf408b80b08023 0xac129806e8057 0x1a1430a807301ea 0x2f0c03b86cf08fe) (w 0x101404886d3097a 0x168c018800f0022 0x4600d804f0092 0x174129807900ed)) (q (w 0x168c31e81191596 0x24400d804f0092 0x1f2015c00f0062 0x184405880ad04b2) (w 0x2b2c1be86390076 0x2fc23f860f0c8a 0xdfc25d80c3076e 0x1a9c367896307f2))))) (q (q (q (q (w 0xac202809103ae 0x168c018800f080a 0x118c00d804f0092 0xc62015c01108ce) (w 0x124424780cf0cf2 0xec432280be805b 0x260c1fc83f706fa 0x96c01684bb0d86)) (q (w 0x3e408d833d0672 0x1a1431e88fb0312 0x100c0eb846708c6 0x13fc0648a5c805b) (w 0x2201ac26104b6 0xcec2a8854f0452 0x22f4002867d006a 0x191436c818706fa))) (q (q (w 0x2fc060849108fe 0xfdc61f837f0976 0x1a9c36786f907f2 0x100c2338463005a) (w 0x30f4064854e800b 0xc62004c6a70df2 0xcec19e811b1196 0x2600486850c7a)) (q (w 0x5242a886330309 0x71c02c80b909fe 0x1b641be8009038a 0x33c06086450cf2) (w 0x1244249848f00be 0x25c201846708c6 0xdea004c0050136 0xb2c16a85cb0f8e)))) (q (q (q (w 0x1a144db833b067a 0x2bf436786c909e2 0x119c22f80090976 0x24e40fd40098806) (w 0x17d4067402d8976 0x1efc03b802d091e 0x98412d824303be 0x26c01f8009048e)) (q (w 0x100c0028089013a 0x16233859d0b46 0x225c44e89211129 0x9d406d40098102) (w 0xcf4165811d199e 0x240ef8243048e 0x19f42448c3d075e 0x18e445e89890d46))) (q (q (w 0x61421186350c6e 0x25c01f8025018a 0x123c2488089013a 0x964c8846700be) (w 0xdf4012814d00a1 0x96233805f0c8a 0x333c2c382750add 0x8dc030803f0596)) (q (w 0x7c032807e805b 0x2ea401f401f8092 0x240168247003e 0xebc23e847f0986) (w 0xfdc61f8377004e 0x1bec32d86a307f2 0x3e40c486350c72 0x16742d180250136)))))) (q (q (q (q (q (w 0xc400d804f000a 0x2f42488049001e 0x2ec37e805f0c86 0x442318467091e) (w 0x1f2407587c6803f 0x16742458491003e 0x7e024801108be 0x23a012c085001d)) (q (w 0x1b43c3802785c2 0x16740418087004a 0x44002846708be 0x3c018801b009e) (w 0x24dc367863d0092 0x9600f84bb0d86 0x943e180270f8d 0x44002845f0b3a))) (q (q (w 0x3c018801b009e 0x1dc04140258092 0x18f449b80250f7e 0x7c25d86cf0d86) (w 0x1242d18031001e 0x2200fc01108ce 0x121c2b383af0196 0x26244ae84850bca)) (q (w 0x168c03b80930c6a 0x35410781bc8013 0x14dc00e85211b3e 0x215445183410086) (w 0x1242ce811100d2 0x22aa00ec01b009e 0x32c00e88a9043e 0x121c00c8567075e)))) (q (q (q (w 0x25740fd84850bca 0x167404986351312 0x33c00483fd08be 0x1400f84af07fe) (w 0x118c233801b009e 0x12400780310022 0x1404134873e8033 0x764cb89bf00c6)) (q (w 0x73449182270bad 0x62431a895d15aa 0xb5401e8120804b 0x188c30e80ef004a) (w 0xc62012c1890c6e 0x9e19e83390446 0x91c5d489bf007d 0x741bb8028805b))) (q (q (w 0x87411a803f03b2 0x47c0e6802d0676 0x9401382cb05aa 0x18e445e865b0cfa) (w 0x16405c809b0312 0x53c0a681490286 0x16942d180090032 0x13c002802b0b3a)) (q (w 0x12bc024800f0036 0x193c2338463017a 0x7c1ff80cf0cf2 0x1f1a004c0110062) (w 0x243e187bf00d2 0x6c0278011000a 0x16742d18031001e 0x36d450540058092))))) (q (q (q (q (w 0x8401787e88013 0x91c2d285cd16f6 0x4619c8307067a 0x1fbc05180e50735) (w 0x3dc05740198b4a 0x23ec46581cd0136 0x4440180190fd2 0x91c130825b060e)) (q (w 0x23cc19e8339007e 0x151c2d287af0596 0xccc008401980aa 0xfc58c88030baa) (w 0x15fc278855104aa 0x257400c85c90b96 0x1b14342863d136e 0x28c25d86cf0d92))) (q (q (w 0x100c2a385a50026 0x124407588028023 0xc400780110916 0x1405180130012) (w 0x2602485a30b4a 0xfc02d80150fd1 0x91c12a868512ba 0x2bf401086cf0d8a)) (q (w 0x33c440184910976 0x151c2d280130146 0x1752008c4f10806 0x91c4ae8345060e) (w 0x124425d8afd0d8a 0x13c42018b191006 0x17242e587fd0afe 0xbac00ac013011e)))) (q (q (q (w 0x33c40518009009e 0x1242d28031000a 0x2f8c022803e800b 0x2dfc22f845109e2) (w 0xc420182e1043e 0x21bc2d287f30006 0x167400288770b46 0x1a443940098092)) (q (w 0x21bc2ce88770012 0x169400287f30b46 0x5e45f140098092 0xa2c439401983be) (w 0x24c44068501061a 0x348200ec2e114b6 0x7407a8cd70dda 0x2740018033039e))) (q (q (w 0xc41708019007e 0x21dc0048879001e 0x168c00287f310de 0x16024859d0b4a) (w 0x376422f808f07c5 0x2fc2004c49100ce 0x165c228846d1292 0x24449821f0096)) (q (w 0xc41708019007e 0xd8c269884309aa 0xd941b081c90396 0xc2ce889110da) (w 0x143fb85a31112 0x62002c0490b4a 0x1b3a004c00705ce 0x1d7c12a8c570046)))))))) (q (q (q (q (q (w 0x1d540018491008e 0x1400487470eb2 0xc400c803f013a 0x12c3a14003801e) (w 0x1d443aa840303ae 0x3c018809d000a 0x74034875e803b 0x6401f80030eca)) (q (w 0xe17080050012 0x2acc22e80e90155 0xb9c083891d08ea 0xc47780070216) (w 0xdc001c0050092 0x1c0858146803b 0x124001873b003a 0x16943a54003800a))) (q (q (w 0x1240028583003b 0x443f5401f8006 0xbb42e580151b6a 0x28c3f98013003e) (w 0x742d185a519e2 0x12401880050006 0x1617080188007 0x168c2ce887d110a)) (q (w 0xc02485a50fea 0x73c16580328023 0x6c413823700c2 0x196c15885a50fea) (w 0x167444282f70c72 0x203c0a78011007e 0x124018800f10d6 0x1a444040138006)))) (q (q (q (w 0x21f4442801304aa 0x4401f85a30b3a 0x16943fa801b104e 0x2202008c0030092) (w 0x21f400b8001001a 0x1242ce85a3110a 0xc00d88270022 0x3c5c989aa8003)) (q (w 0x36008813b0006 0x299c4df81cf027d 0xb2c32d85a310fa 0x340c380610c72) (w 0x4400780490002 0x6001801b104e 0xfc12181df014d 0x1240008089013a))) (q (q (w 0x33d40018031001e 0x299a000c0030092 0x18e4165865b17aa 0x134006818700c2) (w 0xfc15885a50fea 0x44001800f0092 0x21f2000c001048e 0x402485a3000a)) (q (w 0xc0248cfb0006 0x6024800319ea 0xe03a801b0071 0x21f43fa80091109) (w 0xc2d185a50b3a 0x692001c0490002 0x6341a482651a9e 0x1240058554800b))))) (q (q (q (w 0x3172004c797000e 0x9142d2878f03be 0x1240048041013e 0x140d6848101e2) (w 0x260008003000e 0x1400481a1009d 0x160008003000e 0x1724003c59d0405)) (q (w 0x1415080010532 0x11d400340058092 0x16940664005800a 0x402480050036) (w 0x12400d80a2800b 0xc000807500e2 0xa 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h59 h61 h84 h86 h90 h95 h107 h111 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1043,Z2016,Z3352⟩,⟨⟨Z282,(R Z4137 u112 112),Z282,Z282⟩,(R u90 Z1264 90),Z2294,Z3617⟩,⟨(R Z536 u43 43),(R (R Z1496 u95 95) u125 125),Z2678,Z3849⟩,⟨Z726,(R u107 Z1792 107),Z2966,Z3956⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4066,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),Z2070,Z3427⟩,⟨⟨Z332,Z4159,Z332,Z332⟩,(R u90 (R u82 Z1332 82) 90),Z2354,Z3682⟩,⟨Z586,(R u90 Z1532 90),(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨Z787,(R u98 Z1829 98),(R u63 (R u59 Z3025 59) 63),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4086 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3489⟩,⟨Z401,(R Z1388 u95 95),Z2488,Z3756⟩,⟨Z621,Z1646,(R (R Z2802 u86 86) u114 114),Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,Z3113,Z4007⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4109 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1200,Z2235,Z3553⟩,⟨(R u65 Z446 65),(R u90 Z1424 90),Z2623,Z3803⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1721 34),(R Z2911 u128 128),Z3937⟩,⟨Z962,(R u98 Z1936 98),(R (R Z3226 u125 125) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4052,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,Z2025,Z3373⟩,⟨⟨Z300,Z4141,Z300,Z300⟩,Z1273,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨(R u107 Z547 107),Z1502,(R (R Z2696 u84 84) u114 114),Z3860⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1801 34),Z2992,Z3960⟩⟩,⟨⟨⟨Z113,Z4071,Z113,Z113⟩,(R u18 Z1094 18),(R u107 Z2106 107),Z3446⟩,⟨⟨Z353,Z4163,Z353,Z353⟩,(R u59 Z1345 59),(R (R Z2377 u109 109) u112 112),Z3690⟩,⟨Z592,(R u90 Z1539 90),Z2756,Z3902⟩,⟨Z795,(R u98 Z1839 98),(R u59 (R Z3042 u43 43) 59),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4093,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1184,Z2166,Z3496⟩,⟨(R u1 Z408 1),(R (R Z1393 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z3761⟩,⟨Z631,(R (R Z1656 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z3922⟩,⟨(R u18 Z893 18),Z1905,(R (R Z3120 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4113 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1218,Z2242,Z3579⟩,⟨(R u65 Z452 65),(R u90 Z1432 90),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨Z679,(R u98 Z1730 98),Z2922,Z3941⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1943 98),Z3318,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1070 u81 81) u86 86),Z2031,Z3395⟩,⟨⟨Z309,Z4149,Z309,Z309⟩,(R u90 (R u82 Z1316 82) 90),Z2332,Z3639⟩,⟨Z565,Z1510,Z2710,Z3873⟩,⟨Z779,(R u34 Z1811 34),(R u90 Z2998 90),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R u34 Z2125 34),Z3458⟩,⟨⟨Z378,Z4167,Z378,Z378⟩,(R u59 Z1356 59),Z2448,Z3706⟩,⟨Z613,Z1606,Z2776,(R Z3908 u109 109)⟩,⟨Z815,Z1854,(R u59 Z3075 59),Z3985⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4098,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1189,(R u111 (R u107 Z2203 107) 111),Z3521⟩,⟨(R u1 Z420 1),Z1401,(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u55 55) u64 64),Z3927⟩,⟨Z922,(R u34 Z1912 34),(R (R Z3198 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4128 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1231 u84 84) u86 86),(R u107 Z2257 107),Z3594⟩,⟨(R u90 Z497 90),Z1447,Z2647,Z3827⟩,⟨Z701,(R u98 Z1736 98),Z2946,Z3946⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),Z3325,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R Z1075 u81 81),(R (R Z2059 u103 103) u112 112),Z3412⟩,⟨⟨Z317,Z4155,Z317,Z317⟩,(R u90 (R u82 Z1325 82) 90),Z2342,Z3651⟩,⟨Z574,(R Z1525 u26 26),(R (R Z2726 u55 55) u61 61),Z3878⟩,⟨Z783,Z1824,(R u90 Z3007 90),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4080 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3464⟩,⟨Z394,Z1369,(R (R Z2458 u47 47) u64 64),Z3738⟩,⟨Z617,(R (R Z1629 u31 31) u64 64),Z2782,Z3913⟩,⟨(R (R Z827 u79 79) u112 112),Z1868,Z3085,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4104 u103 103) u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1196,(R u107 Z2211 107),Z3538⟩,⟨(R u1 Z426 1),Z1413,(R u59 Z2602 59),Z3794⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),(R (R Z2906 u119 119) u128 128),Z3932⟩,⟨Z939,(R u34 Z1922 34),Z3220,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z261,(R Z4132 u109 109),Z261,Z261⟩,Z1248,Z2269,Z3604⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),Z2664,Z3832⟩,⟨Z718,Z1752,(R (R Z2960 u123 123) u125 125),(R Z3951 u109 109)⟩,⟨Z1023,(R (R Z1983 u47 47) u55 55),Z3337,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1044,Z2019,Z3353⟩,⟨⟨Z288,(R Z4138 u112 112),Z288,Z288⟩,(R u90 Z1265 90),(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),Z2679,Z3854⟩,⟨Z735,(R Z1795 u103 103),Z2977,Z3957⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4067 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),Z2083,Z3434⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4160,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u90 (R u82 Z1334 82) 90),Z2374,Z3684⟩,⟨Z587,(R u90 Z1533 90),(R (R Z2752 u119 119) u125 125),(R Z3897 u79 79)⟩,⟨Z790,(R u98 Z1836 98),(R u63 (R u59 Z3029 59) 63),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4089,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3491⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2511,Z3758⟩,⟨Z622,Z1649,(R (R Z2804 u86 86) u114 114),Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1899 u103 103) u109 109),Z3117,Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4110 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1202,Z2236,Z3560⟩,⟨(R u65 Z447 65),Z1426,Z2624,Z3806⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1724 34),Z2912,Z3938⟩,⟨Z963,(R u98 Z1937 98),(R (R Z3227 u125 125) u128 128),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4053 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,Z2026,Z3375⟩,⟨⟨Z302,Z4143,Z302,Z302⟩,Z1274,Z2329,Z3633⟩,⟨(R u107 Z548 107),Z1503,(R (R Z2697 u84 84) u114 114),Z3861⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1802 34),Z2994,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1095 18),(R Z2115 u109 109),Z3451⟩,⟨⟨Z361,Z4164,Z361,Z361⟩,Z1349,(R (R Z2378 u109 109) u112 112),Z3697⟩,⟨Z598,Z1542,Z2761,Z3903⟩,⟨Z796,(R u98 Z1840 98),Z3071,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4095,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1186,(R u111 (R u107 Z2197 107) 111),Z3498⟩,⟨(R u1 Z411 1),Z1394,(R (R Z2538 u81 81) u114 114),Z3762⟩,⟨Z632,(R (R Z1657 u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z3923⟩,⟨(R u18 Z896 18),(R u34 Z1906 34),(R (R Z3122 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4124 u109 109) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1228,(R Z2247 u43 43),Z3582⟩,⟨Z459,(R u90 Z1433 90),(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨Z681,(R u98 Z1731 98),(R u59 Z2926 59),Z3943⟩,⟨(R u18 Z971 18),(R u98 Z1944 98),Z3319,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4059,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1071 u81 81) u86 86),Z2034,Z3397⟩,⟨⟨Z310,Z4151,Z310,Z310⟩,(R u90 (R u82 Z1319 82) 90),Z2333,Z3641⟩,⟨Z568,Z1514,(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z780,(R u34 Z1813 34),(R u90 Z3001 90),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3460⟩,⟨Z384,(R u59 Z1357 59),Z2450,Z3729⟩,⟨Z614,Z1617,Z2778,(R Z3909 u112 112)⟩,⟨Z817,Z1855,(R u59 Z3079 59),Z3987⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4099,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1190,(R u107 Z2205 107),Z3524⟩,⟨(R u1 Z421 1),Z1404,(R u34 (R u18 Z2560 18) 34),Z3767⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),(R Z2885 u64 64),(R Z3928 u103 103)⟩,⟨Z934,(R u34 Z1916 34),(R (R Z3199 u61 61) u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4129 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1234 u84 84) u86 86),(R u107 Z2258 107),Z3595⟩,⟨Z498,Z1455,Z2652,Z3829⟩,⟨Z710,(R u98 Z1739 98),Z2947,Z3947⟩,⟨(R u18 Z981 18),Z1955,Z3327,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4063,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),(R (R Z2061 u103 103) u112 112),Z3417⟩,⟨⟨Z318,Z4156,Z318,Z318⟩,(R u90 (R u82 Z1328 82) 90),Z2343,Z3654⟩,⟨Z575,(R u90 Z1527 90),Z2733,Z3879⟩,⟨Z784,(R u98 Z1826 98),(R u90 Z3010 90),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨Z146,(R Z4083 u109 109),Z146,Z146⟩,Z1156,(R u98 Z2145 98),Z3465⟩,⟨Z396,Z1370,(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),Z2787,Z3914⟩,⟨(R (R Z828 u79 79) u112 112),Z1872,Z3091,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4105 u103 103) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,(R u111 (R u107 Z2214 107) 111),Z3540⟩,⟨Z429,(R Z1418 u26 26),(R u59 Z2603 59),Z3799⟩,⟨Z652,(R u98 (R u65 Z1695 65) 98),(R (R Z2907 u119 119) u128 128),Z3934⟩,⟨Z941,(R u34 Z1923 34),Z3222,Z4026⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4133 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1259 u26 26),(R Z2275 u112 112),Z3613⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),Z2665,Z3835⟩,⟨Z720,Z1753,(R (R Z2961 u123 123) u125 125),(R Z3952 u112 112)⟩,⟨Z1025,(R (R Z1984 u47 47) u55 55),Z3339,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4050,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1046,Z2020,Z3357⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z4139 u112 112),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u90 Z1268 90),(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨(R u107 Z542 107),(R (R Z1499 u95 95) u125 125),Z2681,Z3856⟩,⟨(R (R Z747 u31 31) u47 47),Z1799,(R Z2989 u26 26),Z3958⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4069 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1088 18),(R Z2088 u43 43),Z3439⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4161,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u90 Z1337 90),Z2375,Z3686⟩,⟨Z588,Z1536,Z2753,Z3900⟩,⟨Z792,(R u98 Z1837 98),(R u63 (R u59 Z3031 59) 63),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z172,Z4091,Z172,Z172⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3493⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),Z2512,Z3759⟩,⟨Z628,(R (R Z1654 u95 95) u128 128),(R (R Z2805 u86 86) u114 114),(R Z3919 u79 79)⟩,⟨(R u18 Z886 18),(R (R Z1900 u103 103) u109 109),(R (R Z3118 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4111 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1216,Z2240,Z3561⟩,⟨(R u65 Z449 65),Z1427,Z2630,Z3808⟩,⟨Z671,(R u34 Z1726 34),(R u59 Z2914 59),Z3939⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1938 98),(R Z3229 u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4055 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,Z2028,Z3378⟩,⟨⟨Z307,Z4145,Z307,Z307⟩,Z1277,Z2330,Z3635⟩,⟨(R u107 Z554 107),Z1504,(R (R Z2699 u84 84) u114 114),Z3866⟩,⟨Z777,(R u34 Z1803 34),(R u90 Z2995 90),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2117,Z3452⟩,⟨⟨Z375,Z4165,Z375,Z375⟩,(R u59 Z1350 59),(R (R Z2379 u109 109) u112 112),Z3703⟩,⟨Z604,(R u90 Z1545 90),Z2762,Z3904⟩,⟨Z797,(R u98 Z1841 98),(R u59 Z3073 59),Z3981⟩⟩,⟨⟨⟨Z194,Z4096,Z194,Z194⟩,Z1187,(R u107 Z2200 107),Z3500⟩,⟨(R u1 Z415 1),Z1399,(R (R Z2539 u81 81) u114 114),Z3763⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R Z2882 u55 55),Z3924⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 Z1910 34),Z3177,Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4125 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1229 u84 84) u86 86),(R u107 Z2252 107),Z3589⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 Z1436 90),(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨Z694,(R u98 Z1732 98),(R u59 Z2928 59),Z3944⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),Z3321,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1072 u81 81) u86 86),Z2053,Z3399⟩,⟨⟨Z314,Z4153,Z314,Z314⟩,(R u90 (R u82 Z1322 82) 90),Z2339,Z3642⟩,⟨Z569,Z1515,(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z781,(R u34 Z1814 34),Z3003,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3462⟩,⟨Z391,(R u59 Z1361 59),Z2453,Z3733⟩,⟨Z615,Z1620,Z2779,Z3910⟩,⟨Z820,Z1866,(R u59 Z3080 59),Z3989⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4100,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1191,(R u111 (R u107 Z2207 107) 111),Z3525⟩,⟨(R u1 Z423 1),Z1411,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z639,(R u98 (R u65 Z1689 65) 98),Z2897,(R Z3930 u109 109)⟩,⟨Z935,(R u34 Z1917 34),(R (R Z3200 u61 61) u64 64),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z244,(R Z4130 u109 109),Z244,Z244⟩,Z1235,(R u107 Z2259 107),Z3596⟩,⟨Z512,(R Z1468 u31 31),Z2653,Z3830⟩,⟨Z713,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2958,Z3948⟩,⟨(R u18 Z983 18),(R (R Z1979 u47 47) u55 55),Z3328,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1081 18),(R (R Z2062 u103 103) u112 112),Z3420⟩,⟨⟨Z320,Z4157,Z320,Z320⟩,(R u90 (R u82 Z1329 82) 90),Z2344,Z3661⟩,⟨Z581,Z1529,(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨Z785,(R u98 Z1827 98),(R u63 (R u59 Z3019 59) 63),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z149,(R Z4084 u109 109),Z149,Z149⟩,Z1161,(R u98 Z2148 98),Z3467⟩,⟨Z398,Z1375,(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨Z619,(R (R Z1631 u31 31) u64 64),Z2793,Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),Z1874,(R Z3097 u64 64),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4106 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1198,(R (R u107 Z2220 107) u123 123),Z3542⟩,⟨(R u65 Z434 65),(R u90 Z1421 90),(R u59 Z2608 59),Z3800⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1714 34),(R (R Z2909 u119 119) u128 128),Z3935⟩,⟨Z960,(R u34 Z1924 34),(R (R Z3224 u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4135 u112 112),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1260 u26 26),Z2281,Z3614⟩,⟨Z524,(R (R Z1473 u31 31) u61 61),Z2666,Z3847⟩,⟨Z722,(R Z1770 u43 43),(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨Z1037,Z2011,Z3341,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4051,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1048,Z2021,Z3366⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R Z4140 u112 112),(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,(R u90 Z1271 90),(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z546,Z1500,Z2690,Z3857⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1800 34),(R Z2991 u26 26),Z3959⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4070 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),(R u107 Z2093 107),Z3445⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4162,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1341,(R (R Z2376 u109 109) u112 112),Z3688⟩,⟨Z590,(R u90 Z1538 90),Z2755,Z3901⟩,⟨Z793,(R u98 Z1838 98),(R u63 (R u59 Z3036 59) 63),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z185,Z4092,Z185,Z185⟩,Z1182,(R u98 Z2163 98),Z3495⟩,⟨Z405,(R (R Z1392 u95 95) u123 123),Z2525,Z3760⟩,⟨Z630,(R (R Z1655 u95 95) u128 128),Z2859,Z3920⟩,⟨(R u18 Z890 18),(R (R Z1904 u103 103) u109 109),(R (R Z3119 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4112 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1217,Z2241,Z3572⟩,⟨(R u65 Z450 65),Z1430,Z2636,Z3809⟩,⟨Z677,(R u34 (R Z1729 u2 2) 34),(R u59 Z2915 59),(R Z3940 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1942 98),Z3317,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4056 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1069,Z2029,Z3380⟩,⟨⟨Z308,Z4147,Z308,Z308⟩,Z1280,Z2331,Z3637⟩,⟨(R u107 Z558 107),Z1509,Z2700,Z3868⟩,⟨Z778,(R u34 Z1810 34),Z2997,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R u34 Z2119 34),Z3456⟩,⟨⟨Z377,Z4166,Z377,Z377⟩,(R u59 Z1351 59),Z2446,Z3704⟩,⟨Z612,(R Z1550 u86 86),Z2768,(R Z3906 u103 103)⟩,⟨Z814,Z1852,(R u59 Z3074 59),Z3983⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4097,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1188,(R u111 (R u107 Z2201 107) 111),Z3506⟩,⟨(R u1 Z417 1),Z1400,(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u55 55) u64 64),Z3925⟩,⟨Z917,(R u34 Z1911 34),Z3197,Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4127 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1230 u84 84) u86 86),(R u107 Z2253 107),Z3591⟩,⟨(R (R Z484 u2 2) u26 26),Z1439,(R (R Z2646 u119 119) u123 123),Z3826⟩,⟨Z695,(R u98 Z1735 98),(R Z2937 u61 61),Z3945⟩,⟨(R u18 Z973 18),(R u98 Z1949 98),Z3323,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4061,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R Z1074 u81 81) u86 86),Z2056,Z3405⟩,⟨⟨Z315,Z4154,Z315,Z315⟩,(R u90 (R u82 Z1323 82) 90),Z2341,Z3644⟩,⟨Z573,Z1516,(R (R Z2724 u55 55) u61 61),Z3877⟩,⟨Z782,(R u34 Z1815 34),(R u90 Z3004 90),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4079 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),Z3463⟩,⟨Z393,(R Z1362 u31 31),(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨Z616,(R (R Z1628 u31 31) u64 64),Z2781,Z3912⟩,⟨(R (R Z825 u79 79) u112 112),Z1867,(R u59 Z3081 59),Z3990⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1192,(R u111 (R u107 Z2209 107) 111),Z3536⟩,⟨(R u1 Z424 1),Z1412,Z2594,Z3774⟩,⟨Z643,(R u98 (R u65 Z1692 65) 98),Z2898,(R Z3931 u112 112)⟩,⟨Z936,(R u34 Z1918 34),(R (R Z3201 u61 61) u64 64),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z249,(R Z4131 u109 109),Z249,Z249⟩,Z1247,Z2265,Z3602⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),Z2654,Z3831⟩,⟨Z715,Z1746,(R (R Z2959 u123 123) u125 125),(R Z3949 u103 103)⟩,⟨(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),Z3335,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4065,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),Z2064,Z3424⟩,⟨⟨Z329,Z4158,Z329,Z329⟩,(R u90 (R u82 Z1331 82) 90),Z2345,Z3680⟩,⟨Z585,Z1530,(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨Z786,(R u98 Z1828 98),(R u63 (R u59 Z3023 59) 63),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z150,(R Z4085 u112 112),Z150,Z150⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3488⟩,⟨Z399,Z1381,(R Z2461 u64 64),Z3745⟩,⟨Z620,Z1643,(R (R Z2801 u86 86) u114 114),Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z3111,Z4005⟩⟩,⟨⟨⟨Z218,(R Z4108 u103 103),Z218,Z218⟩,Z1199,Z2223,Z3543⟩,⟨(R u65 Z443 65),(R u90 Z1423 90),(R u59 Z2614 59),Z3801⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1720 34),(R (R Z2910 u119 119) u128 128),Z3936⟩,⟨Z961,(R u98 Z1932 98),(R (R Z3225 u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨Z275,(R Z4136 u112 112),Z275,Z275⟩,(R u90 Z1262 90),Z2285,Z3615⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),Z2671,Z3848⟩,⟨Z723,(R u107 Z1780 107),Z2965,Z3955⟩,⟨Z1038,Z2013,Z3345,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
