import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 423386199232135190) (lf 3260771)) (node (lf 9731956873) (lf 9150449853405433594024) (lf 1892455) (lf 1597603)) (node (lf 1269911) (lf 106115490054320) (lf 4722875450107926216784) (lf 138551351017536)) (node (lf 102815948431499) (lf 14832738445) (lf 16712016089) (lf 102815948431499))) (node (node (lf 10134610055) (lf 12148170901) (lf 119311441666201) (lf 13087408144)) (node (lf 7748434236364146507923) (lf 102816351084699) (lf 1044962122311188646) (lf 105564793733166)) (node (lf 417827) (lf 1876169) (lf 1990771) (lf 16912449603)) (node (lf 15906349229) (lf 113813011087502) (lf 139104664395965) (lf 15906349229))) (node (node (lf 13624270987) (lf 12416639143) (lf 68725987057741) (lf 13087473688)) (node (lf 100615582834823) (lf 106115557187757) (lf 15906660555) (lf 13087719478)) (node (lf 1026919682631073954) (lf 127007486173319) (lf 2007157) (lf 133055269191766)) (node (lf 96768768655502) (lf 132505178546321) (lf 909375) (lf 96768768655502))) (node (node (lf 9731956871) (lf 66524816023577) (lf 436900847076180048) (lf 13087506460)) (node (lf 10537361555) (lf 4362592315) (lf 16980484269) (lf 15369453626)) (node (lf 1384489) (lf 13893214411) (lf 2039991) (lf 16644874360)) (node (lf 132503030849709) (lf 6241820755) (lf 3350935) (lf 132503030849709)))) (node (node (node (lf 1597575) (lf 102816619602099) (lf 14430036119) (lf 3211631)) (node (lf 7674638247921714299016) (lf 1531963) (lf 495453140528185382) (lf 14362632278)) (node (lf 10335993998) (lf 680003) (lf 4722875450107657584688) (lf 14362894422)) (node (lf 12550791339) (lf 4058707078566841499718) (lf 8389615731) (lf 12550791339))) (node (node (lf 13355901063) (lf 16443187381) (lf 14832787659) (lf 15369109520)) (node (lf 954848893111279762) (lf 103366643761306) (lf 136905372803303) (lf 117659421818926)) (node (lf 1466531) (lf 1026937276964864194) (lf 549502933931802674) (lf 13825253454)) (node (lf 61026184060967) (lf 62128917192783) (lf 139104597278908) (lf 61026184060967))) (node (node (lf 7453250302387237781643) (lf 12282290327) (lf 14832803997) (lf 15369175064)) (node (lf 14429642899) (lf 139100906021045) (lf 15839543498) (lf 15369420854)) (node (lf 96218610196615) (lf 7047159881) (lf 139104664576181) (lf 15435874400)) (node (lf 26941189365777) (lf 1080978823360086160) (lf 8658067569) (lf 26941189365777))) (node (node (lf 13892722831) (lf 106115288719529) (lf 576514084792107088) (lf 15369207836)) (node (lf 12550627475) (lf 4228341807) (lf 132507057627309) (lf 136351925076026)) (node (lf 11342766217) (lf 13893197963) (lf 1892567) (lf 136354877866086)) (node (lf 106114751783057) (lf 16443416787) (lf 3326245) (lf 106114751783057)))) (node (node (node (lf 1335443) (lf 102816619585683) (lf 66526963769431) (lf 3219847)) (node (lf 12013707411) (lf 67623924949035) (lf 128108608643239) (lf 16107044899)) (node (lf 1253521) (lf 1728707) (lf 132507057660081) (lf 15435874371)) (node (lf 7315234859) (lf 4058707078016750108686) (lf 68727732084797) (lf 7315234859))) (node (node (lf 92919001391241) (lf 9002857885867424759956) (lf 14765670602) (lf 136349106503696)) (node (lf 47832447000599) (lf 68723839311931) (lf 136905372803273) (lf 126455514972206)) (node (lf 1417379) (lf 98531217785703672605851654) (lf 16443662515) (lf 133054732320846)) (node (lf 4058562945234340462606) (lf 53331750363153) (lf 1056891) (lf 4058562945234340462606))) (node (node (lf 1171471) (lf 66524279136309) (lf 139103053717661) (lf 136349643374616)) (node (lf 7896026202252887867526) (lf 139101174472885) (lf 129757540335786) (lf 136351656640566)) (node (lf 100617059360903) (lf 13490512009) (lf 9298276040563618513108) (lf 16912449632)) (node (lf 35737416622097) (lf 14430150867) (lf 8658034785) (lf 35737416622097))) (node (node (lf 113811198697611) (lf 136901614297241) (lf 8929260084949279064226) (lf 136349911810076)) (node (lf 1532059) (lf 35738356260921) (lf 7584210991) (lf 113262583201856)) (node (lf 15637815465) (lf 6241787981) (lf 2039929) (lf 138554572243056)) (node (lf 132503030833297) (lf 14564368533) (lf 3162431) (lf 132503030833297)))) (node (node (node (lf 4764917767) (lf 8929061900174174208146) (lf 66526963769369) (lf 95667175669776)) (node (lf 14161207443) (lf 4501275802401721630746) (lf 15504007367) (lf 16644333688)) (node (lf 12953297049) (lf 1679555) (lf 1085497268139327664) (lf 16241279043)) (node (lf 12684992683) (lf 114363102478534) (lf 4722929499901061201980) (lf 12684992683))) (node (node (lf 900812294115631238) (lf 279253966913847318) (lf 14094516378) (lf 100065759117336)) (node (lf 118207768879251) (lf 68723839311901) (lf 9150666052579048063144) (lf 138550143057966)) (node (lf 1876137) (lf 118210990497927) (lf 16309313715) (lf 14362124374)) (node (lf 96218744414351) (lf 132505178595529) (lf 1007727) (lf 96218744414351))) (node (node (lf 43433863536647) (lf 66524279136297) (lf 6510338127) (lf 100066027552796)) (node (lf 1269787) (lf 139100905906333) (lf 16980517101) (lf 13087752250)) (node (lf 6715398561535624495238) (lf 14564270217) (lf 9298276040562678857908) (lf 16108003440)) (node (lf 62126769446957) (lf 14430134419) (lf 8657838145) (lf 62126769446957))) (node (node (lf 13892968591) (lf 106115288604825) (lf 1876195) (lf 12215148598)) (node (lf 14832345229) (lf 106115557171377) (lf 13503521126143398363182) (lf 126456722931776)) (node (lf 32438747504683) (lf 15906480331) (lf 576527279736946744) (lf 32438747504683)) (node (lf 7084346957107568115856) (lf 52232641470487) (lf 3293509) (lf 7084346957107568115856))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 14564384979) (lf 3342691)) (node (lf 11879456911) (lf 9150449853405433594008) (lf 61029808136231) (lf 13825064995)) (node (lf 1269903) (lf 1597507) (lf 4722875450107926216752) (lf 13825065027)) (node (lf 12550774955) (lf 15906480269) (lf 16712016057) (lf 12550774955))) (node (node (lf 11208351879) (lf 16443154611) (lf 136903762026649) (lf 113259361976336)) (node (lf 99516071190675) (lf 846779546229620890) (lf 1908841) (lf 11677491246)) (node (lf 811043) (lf 1745101) (lf 67627817787443) (lf 16913031292)) (node (lf 15906218125) (lf 1712209) (lf 139104127525053) (lf 15906218125))) (node (node (lf 11476885643) (lf 100617327796375) (lf 53332555702301) (lf 113259898847256)) (node (lf 118207768879239) (lf 106115557187741) (lf 15906660523) (lf 113261912113206)) (node (lf 1368103) (lf 8486430125394151096454) (lf 68727597867123) (lf 136353804124246)) (node (lf 96218677297294) (lf 1080978823360118984) (lf 778303) (lf 96218677297294))) (node (node (lf 96216999387271) (lf 66524279021593) (lf 576514084926357592) (lf 113260167282716)) (node (lf 102814874558603) (lf 4362592311) (lf 15906480301) (lf 126456320278586)) (node (lf 7046897705) (lf 13893214411) (lf 1990887) (lf 16913309820)) (node (lf 106114751783081) (lf 6241853525) (lf 3178789) (lf 106114751783081)))) (node (node (node (lf 1204363) (lf 100617462112403) (lf 972895731106496662) (lf 3285391)) (node (lf 1812127763) (lf 67624059232307) (lf 495452590436827174) (lf 1335392)) (node (lf 1286297) (lf 811075) (lf 4722875449008145956912) (lf 786499)) (node (lf 11745452171) (lf 4058644027621966921742) (lf 8389615675) (lf 11745452171))) (node (node (lf 13356032135) (lf 12685058197) (lf 14832787611) (lf 126453501706256)) (node (lf 954862087250813074) (lf 102816283967642) (lf 132506789404873) (lf 11677728814)) (node (lf 1859747) (lf 1630279) (lf 549502383035138098) (lf 15369617486)) (node (lf 4058562945784431853606) (lf 53331750412305) (lf 139104060407996) (lf 4058562945784431853606))) (node (node (lf 918820095555379338) (lf 828762948696850582) (lf 16980353229) (lf 126454038577176)) (node (lf 12282159239) (lf 103916399599773) (lf 15839543466) (lf 126456051843126)) (node (lf 127005338443943) (lf 14027399367) (lf 139104933028053) (lf 16107044960)) (node (lf 62125695688749) (lf 1080978823225868432) (lf 8658067553) (lf 62125695688749))) (node (node (lf 113811198713999) (lf 106115288719513) (lf 1859683) (lf 126454307012636)) (node (lf 1269907) (lf 4228309039) (lf 9298240007367613317292) (lf 138550948364346)) (node (lf 15637749927) (lf 13893197963) (lf 1892535) (lf 138553901154406)) (node (lf 132504104607919) (lf 14295916693) (lf 3244331) (lf 132504104607919)))) (node (node (node (lf 1597587) (lf 133603213631667) (lf 53332287348761) (lf 83572547584016)) (node (lf 14161191059) (lf 4501284810151336230954) (lf 15638257863) (lf 16107462768)) (node (lf 1581209) (lf 1859779) (lf 132506789224625) (lf 15436636262)) (node (lf 7315267629) (lf 114912858300615) (lf 68727731888189) (lf 7315267629))) (node (node (lf 110512261177481) (lf 1499191) (lf 14765670554) (lf 138548129792016)) (node (lf 47832446984199) (lf 68723570860061) (lf 136905372803241) (lf 131953073193006)) (node (lf 1482915) (lf 118211393167559) (lf 134706483716307) (lf 136353267253326)) (node (lf 97318524510375) (lf 62128917192721) (lf 1056879) (lf 97318524510375))) (node (node (lf 25839664226315) (lf 35737953558569) (lf 139103053652125) (lf 138548666662936)) (node (lf 1253401) (lf 139101174472877) (lf 15168258218) (lf 138550679928886)) (node (lf 127005875364007) (lf 14564335817) (lf 9298276040563618513076) (lf 15435874405)) (node (lf 62126769446959) (lf 16309199059) (lf 8658034753) (lf 62126769446959))) (node (node (lf 11745222791) (lf 106115288703129) (lf 827491) (lf 138548935098396)) (node (lf 12550627475) (lf 576496490592567352) (lf 7449927759) (lf 117660629778496)) (node (lf 15637881001) (lf 7315628109) (lf 576527280542384216) (lf 136355683172466)) (node (lf 132504104607913) (lf 16443482325) (lf 3178821) (lf 132504104607913)))) (node (node (node (lf 9597689991) (lf 1482805) (lf 136903762043093) (lf 100065222246416)) (node (lf 12013756563) (lf 4501284809600976371738) (lf 15504007335) (lf 16912769148)) (node (lf 12953297041) (lf 1745091) (lf 132506990543024) (lf 16241942642)) (node (lf 15906218155) (lf 936862535504150670) (lf 4722929499900524331068) (lf 15906218155))) (node (node (lf 2885902347) (lf 279253416822489110) (lf 1810525) (lf 102264782405656)) (node (lf 10268893319) (lf 68723570810909) (lf 8855486620552901755048) (lf 102266795671606)) (node (lf 1482925) (lf 127007083520135) (lf 16309182643) (lf 15369683030)) (node (lf 792729753094504590) (lf 114912858284177) (lf 1007711) (lf 792729753094504590))) (node (node (lf 9731956875) (lf 66524279136281) (lf 6376054863) (lf 102265050841116)) (node (lf 10537361555) (lf 7084401006900703232156) (lf 16175177933) (lf 113262180548666)) (node (lf 8486285992611741450374) (lf 15638012041) (lf 2040051) (lf 16241279077)) (node (lf 62126769446953) (lf 16309182611) (lf 3162371) (lf 62126769446953))) (node (node (lf 7600842263877932630150) (lf 136902151184553) (lf 1908965) (lf 12483584058)) (node (lf 14832607389) (lf 12953559225) (lf 1974385) (lf 131954281152576)) (node (lf 10994466657705893576714) (lf 14832771277) (lf 16712114409) (lf 10994466657705893576714)) (node (lf 8855234388183685070992) (lf 423386749323591750) (lf 3342661) (lf 8855234388183685070992))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 14430134471) (lf 3211625)) (node (lf 14026940559) (lf 9150418326558640242840) (lf 495453140528414790) (lf 13825761358)) (node (lf 1237135) (lf 581699) (lf 4169459615997977296944) (lf 13826023502)) (node (lf 11611234443) (lf 1695823) (lf 136905641238745) (lf 11611234443))) (node (node (lf 13355835527) (lf 12685090997) (lf 136903761928345) (lf 117657408552976)) (node (lf 99516339626131) (lf 103366643826858) (lf 66528037642343) (lf 13087653934)) (node (lf 1368227) (lf 1876173) (lf 67627683438675) (lf 117661569302606)) (node (lf 8707709976289488486540) (lf 53331750412365) (lf 139104597410012) (lf 8707709976289488486540))) (node (node (lf 13624369291) (lf 12282388647) (lf 68725987057693) (lf 117657945423896)) (node (lf 118209782161559) (lf 139101174472891) (lf 15906463915) (lf 117659958689846)) (node (lf 56628540203047) (lf 8486466154191170060422) (lf 139104933028083) (lf 138552827412566)) (node (lf 1450033) (lf 941365585509941392) (lf 576527829895462974) (lf 1450033))) (node (node (lf 113809185431687) (lf 106115288719541) (lf 576514084926357584) (lf 117658213859356)) (node (lf 10537361547) (lf 4362592303) (lf 139104396091597) (lf 131953878499386)) (node (lf 11879653543) (lf 1679563) (lf 1990871) (lf 131956831289446)) (node (lf 97318524493969) (lf 14564368595) (lf 3227941) (lf 97318524493969)))) (node (node (node (lf 1335435) (lf 102816485367955) (lf 1777753) (lf 3252619)) (node (lf 3422740499) (lf 67624059232299) (lf 15638257891) (lf 1876131)) (node (lf 1286289) (lf 1630403) (lf 132507057856721) (lf 1597536)) (node (lf 12550758539) (lf 4058707078566841499662) (lf 8255332411) (lf 12550758539))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 14832722075) (lf 131951059927056)) (node (lf 954862087519248530) (lf 1548349) (lf 132506789404841) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 47834058006599) (lf 16443662563) (lf 126457662455886)) (node (lf 4058562945784431853582) (lf 62127843434513) (lf 1139544861982818492) (lf 4058562945784431853582))) (node (node (lf 918828891648401546) (lf 1515577) (lf 14832738461) (lf 131951596797976)) (node (lf 14429642887) (lf 139100906021037) (lf 129757540335786) (lf 131953610063926)) (node (lf 100616656707719) (lf 14564270279) (lf 139104933028021) (lf 16241279072)) (node (lf 35737416622121) (lf 1728595) (lf 8658067521) (lf 35737416622121))) (node (node (lf 11745222795) (lf 136902151184567) (lf 13060808269526108487714) (lf 131951865233436)) (node (lf 12550627467) (lf 11732417495893935570990) (lf 7584211047) (lf 12885450816)) (node (lf 12416589993) (lf 1663115) (lf 1761463) (lf 133057014022256)) (node (lf 132503030849681) (lf 14832836821) (lf 3309867) (lf 132503030849681)))) (node (node (node (lf 873787397950750854) (lf 133603213598867) (lf 66526426882073) (lf 85771570872336)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 15638257831) (lf 16241279011)) (node (lf 1581201) (lf 11953940565911115726914) (lf 132506990739664) (lf 16107044931)) (node (lf 7315365933) (lf 114912858300559) (lf 4722929499901061333084) (lf 7315365933))) (node (node (lf 110512261243017) (lf 279253966913945638) (lf 14765605018) (lf 10939990040)) (node (lf 10268893331) (lf 35738221977629) (lf 132506789159081) (lf 133052584837166)) (node (lf 1417385) (lf 127007486189767) (lf 134706483585203) (lf 138552290541646)) (node (lf 97318524510351) (lf 132505178595533) (lf 1056863) (lf 97318524510351))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 1135028616360984732) (lf 10940022812)) (node (lf 12416393367) (lf 139101174472861) (lf 1941613) (lf 105565599039546)) (node (lf 127005338427527) (lf 15638077641) (lf 9150688575524852891828) (lf 15436914790)) (node (lf 62125695688721) (lf 14295916691) (lf 8657969249) (lf 62125695688721))) (node (node (lf 13892706439) (lf 136902151184565) (lf 860261) (lf 11677319203)) (node (lf 12550627467) (lf 576496490592567344) (lf 7449927727) (lf 12885688384)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 576527280542384184) (lf 138554706460786)) (node (lf 132503030800529) (lf 14832803989) (lf 3195205) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 12416622771) (lf 119311441764505) (lf 102264245534736)) (node (lf 14161240211) (lf 103916399648939) (lf 127008828350631) (lf 100067235512366)) (node (lf 105563586494608) (lf 1679561) (lf 132506722107568) (lf 16643981379)) (node (lf 12685025453) (lf 114363102478478) (lf 139104664527069) (lf 12685025453))) (node (node (lf 10403045515) (lf 101717107957927) (lf 68725987057749) (lf 105563317338136)) (node (lf 12282175639) (lf 68723570745373) (lf 9150634525732254580904) (lf 105565330604086)) (node (lf 1876141) (lf 127008023109831) (lf 133605898215603) (lf 126458199326806)) (node (lf 96768768688294) (lf 132505178595473) (lf 1007679) (lf 96768768688294))) (node (node (lf 96216999387275) (lf 66524816023605) (lf 53332555800657) (lf 105563585773596)) (node (lf 12550643867) (lf 9298010295745849426076) (lf 16175177901) (lf 117660227125306)) (node (lf 8486322021408760414342) (lf 8560262142083443769480) (lf 2040039) (lf 16242221170)) (node (lf 62126769446929) (lf 8929188018558074372242) (lf 3187075) (lf 62126769446929))) (node (node (lf 1187857) (lf 136901614182553) (lf 1941733) (lf 12886237248)) (node (lf 121508719730837) (lf 12953559217) (lf 62129856946257) (lf 133053792796736)) (node (lf 102816082665643) (lf 15906513101) (lf 16712114393) (lf 102816082665643)) (node (lf 8855301943827363070096) (lf 423386749323591702) (lf 3162439) (lf 8855301943827363070096))))) (node (node (node (node (lf 1335431) (lf 92487031319405306755432466) (lf 14430134423) (lf 3244397)) (node (lf 14027202705) (lf 9150449853405433495704) (lf 495453140528414758) (lf 14362001443)) (node (lf 10403111055) (lf 614467) (lf 4722875450107926020144) (lf 14362001475)) (node (lf 102816082649227) (lf 61028331806791) (lf 1121530463204868280) (lf 102816082649227))) (node (node (lf 11208417415) (lf 12416622741) (lf 1117012018962530504) (lf 9664462864)) (node (lf 117108525703317) (lf 103366643826842) (lf 108807456308923179341512744) (lf 113261375242286)) (node (lf 1400995) (lf 1876181) (lf 549502933931933746) (lf 13825212494)) (node (lf 1433647) (lf 53331750412361) (lf 139104597409980) (lf 1433647))) (node (node (lf 13624500363) (lf 12282388631) (lf 16980353237) (lf 10201333784)) (node (lf 12282159251) (lf 103916399665309) (lf 15235375275) (lf 12214599734)) (node (lf 100617059377319) (lf 1646665) (lf 139104664576213) (lf 1876064)) (node (lf 35737416622125) (lf 1080978823360118928) (lf 8658067577) (lf 35737416622125))) (node (node (lf 11745239183) (lf 101717107974297) (lf 576514084926324816) (lf 10469769244)) (node (lf 12550643867) (lf 4228341815) (lf 139104396091565) (lf 133053390143546)) (node (lf 12416524455) (lf 1695947) (lf 1990839) (lf 133056342933606)) (node (lf 132503030849705) (lf 14832804051) (lf 3309861) (lf 132503030849705)))) (node (node (node (lf 1597579) (lf 133603213615283) (lf 53332287348809) (lf 3187075)) (node (lf 5570224147) (lf 67624059232283) (lf 128108608643271) (lf 15436374118)) (node (lf 1581213) (lf 1663171) (lf 132507057856689) (lf 1876163)) (node (lf 6862972516324592599178) (lf 4058707078566841466894) (lf 2072701) (lf 6862972516324592599178))) (node (node (lf 110511187370119) (lf 16443154581) (lf 14161633435) (lf 133050571571216)) (node (lf 1237015) (lf 35738222026781) (lf 136904835915977) (lf 15369355310)) (node (lf 1384611) (lf 56630687948871) (lf 16443662547) (lf 131955220676686)) (node (lf 4058562945784431820814) (lf 53331750395921) (lf 1139544861982818492) (lf 4058562945784431820814))) (node (node (lf 918828892453707914) (lf 35737953558581) (lf 16980353181) (lf 133051108442136)) (node (lf 14429905047) (lf 139100906021021) (lf 15839346858) (lf 133053121708086)) (node (lf 127004935774343) (lf 15638012103) (lf 139104664330421) (lf 16643981408)) (node (lf 62125695688745) (lf 63227757764691) (lf 8658034801) (lf 62125695688745))) (node (node (lf 13892706443) (lf 101717107875993) (lf 16309346531) (lf 133051376877596)) (node (lf 1269899) (lf 1581121) (lf 7584211023) (lf 13087801408)) (node (lf 11879653513) (lf 6241755211) (lf 1117025763931635894) (lf 136355548954736)) (node (lf 132504104607917) (lf 16443449557) (lf 3277107) (lf 132504104607917)))) (node (node (node (lf 1543626759) (lf 8929043885775664726162) (lf 66526963769417) (lf 10939924496)) (node (lf 12013723795) (lf 4501284810151336165402) (lf 128108608413863) (lf 16241680498)) (node (lf 10537345169) (lf 1646787) (lf 132506990739632) (lf 16107724912)) (node (lf 11879686315) (lf 113813078204559) (lf 4722929499901061333052) (lf 11879686315))) (node (node (lf 756688309946753158) (lf 279253966913945622) (lf 120960373571738) (lf 95667712540696)) (node (lf 100615582834835) (lf 68723839311925) (lf 136904835670185) (lf 136351119769646)) (node (lf 1482921) (lf 113812943986823) (lf 16309313747) (lf 14362083414)) (node (lf 97318524477583) (lf 114912858316945) (lf 1056831) (lf 97318524477583))) (node (node (lf 43433863536651) (lf 66524816023607) (lf 6510338135) (lf 95667980976156)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 13429788191944442740780) (lf 12482797626)) (node (lf 127005875298439) (lf 15638143177) (lf 9298262528114529304756) (lf 16107044965)) (node (lf 35737416605713) (lf 16309215443) (lf 8657969217) (lf 35737416605713))) (node (node (lf 113811198697607) (lf 136901614280857) (lf 893029) (lf 11678277678)) (node (lf 12684861595) (lf 576496490592534576) (lf 7449731119) (lf 15369502784)) (node (lf 1400875) (lf 14832738507) (lf 576527280542253112) (lf 138555109113976)) (node (lf 132504104607889) (lf 1761367) (lf 3227973) (lf 132504104607889)))) (node (node (node (lf 13355786375) (lf 12685058227) (lf 136903762043081) (lf 105562780467216)) (node (lf 14161436819) (lf 103916399583387) (lf 15503777959) (lf 102266258800686)) (node (lf 352291) (lf 1745097) (lf 1085497268139327664) (lf 16644595832)) (node (lf 15906250925) (lf 114363102445710) (lf 139104664527037) (lf 15906250925))) (node (node (lf 11476787339) (lf 12416639155) (lf 53332555767837) (lf 10201096216)) (node (lf 14429659287) (lf 106115557187765) (lf 9150666052578913616040) (lf 12214362166)) (node (lf 1876149) (lf 118211393151111) (lf 1099011914909499570) (lf 131955757547606)) (node (lf 96768768688270) (lf 132505178579089) (lf 909407) (lf 96768768688270))) (node (node (lf 113809185431691) (lf 66524816023593) (lf 4722803383716721393744) (lf 10469531676)) (node (lf 1286299) (lf 9298023808193998979228) (lf 16980484301) (lf 12483035194)) (node (lf 8486322024707295297670) (lf 1663051) (lf 2040023) (lf 16643981413)) (node (lf 106114751783085) (lf 1744981) (lf 3293443) (lf 106114751783085))) (node (node (lf 9731956877) (lf 7084382990303170461848) (lf 2007269) (lf 1335363)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 62129856716849) (lf 136352327729216)) (node (lf 11745468587) (lf 15906611405) (lf 16712114361) (lf 11745468587)) (node (lf 1466419) (lf 423386749323493398) (lf 3318163) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de631381d50d55 0x1dee0ea81dd0d41 0x1dec30c81d30c3d 0x13bc22c83888ef7) (w 0x13bc396477d8752 0xd4c194477f89da 0xe841a5839c8f03 0x1d9427886b08f07)) (q (w 0x13b427a86b28f0b 0x74417b47858f0a 0x1e260a2848a8f0f 0x1e2e3a484a50e9d) (w 0x1da43a484190c95 0x1e3e21083288f1b 0x1a723c8c4a50ae5 0x18aa3c9c2e505c6))) (q (q (w 0x17123cac7650766 0x95c11a479789da 0xd9c218479985c6 0xc3c18984c88f37) (w 0x1e7e1ba87808f3b 0xede1db83bb0651 0x181a1ddc32b07f5 0xc5426b85f70c1a)) (q (w 0x17de0c481c289af 0x119a303c1450355 0x14cc26447a18746 0x74c17b47a38862) (w 0x1e9e157866c8f4b 0x1a823d4c3b308cd 0xb8c35d47ab85d2 0xb8434f47ad85c2)))) (q (q (q (w 0x104423347af85ca 0x4a410a80148f63 0x1ed606781088f67 0x1ede1a784970979) (w 0x133a3dcc4a50911 0x169a3ddc1bf0082 0x14523dec1990336 0x136426447bf89b2)) (q (w 0x1c0416186ea8f83 0x1f1613981408f87 0x1f0c16a82cf0da9 0x1c2434480148f87) (w 0x1a7403c86c28f8f 0x19e403680148f93 0xbd23e5c69d0d82 0x39400a47cd85c2))) (q (q (w 0x176436f47cf81c2 0x17343a847d18daa 0x1a6c39180148fa7 0x1bbc33e80148fab) (w 0x1a2c38680148faf 0x1b6433d80148fb3 0x1f6e1ec80148cf7 0x1bc23e2c2790f89)) (q (w 0xd8421a47dd86d2 0x10743c747df8896 0x1e3e0a981bc883b 0x1f863ec806f0e4d) (w 0x1a24392806f0029 0x1f8e3f084570e12 0x1f9622c845b0e6d 0x1e435547e38fc6))))) (q (q (q (q (w 0x1f6c21c47e78e4e 0x1bd422b86f28fb7 0x1c9403c86a88fd3 0x523f5c7e708ae) (w 0x52346c3290d1a 0x10c23f6c0eb01de 0x1d3a3f7c30f0622 0x11fc2d247f18aee)) (q (w 0xdf42d247f388fa 0x523fac3290aaa 0x1d0a3fbc6c10cf2 0x1fe637986c504ae) (w 0x1b423fdc44b0651 0x1ff636386c50822 0x1b1c37a82570e9d 0x200603c81088fff))) (q (q (w 0x1aa415f81e30281 0x67436e873b0d12 0x1d8c34d87c49007 0x6fa402c2c1058a) (w 0x16242cc480780f2 0x1cec34481409013 0x17ce2f983149017 0x203609381290549)) (q (w 0x203e23e847f0b4d 0x5023e2c80d0f8a 0x1f1434dc7630d36 0x17a2139c27304f2) (w 0x10d213cc12d0bc2 0x26421945e186d2 0x1f1607a82a88bd3 0x422406c2c5054d)))) (q (q (q (w 0x115c36e481181e2 0x1bc3eb48138dbe 0x205e0c481bc902b 0x3b440cc06d0211) (w 0x205640a86f09037 0x1e440ec2eb0d41 0x1f2240fc6f10d7a 0x207e40f82e505c6)) (q (w 0x132a410c1eb0601 0x3ac00a482388de 0x209e22b8464904b 0x20a62e585c70e9d) (w 0x20ae2e785d50e9d 0x20b637a85d10dfd 0x20b42ec85d30e9d 0x1b1c2e886d0905b))) (q (q (w 0xfd407e80ac905f 0xc341a243f58456 0x1c4c27687169063 0x20d60a981c29067) (w 0x20de15882af0ce5 0x19aa41cc5890b89 0x1b9a41dc6e3055e 0x1ae241ec66f055e)) (q (w 0x1bc241fc6570572 0x210e350884189ee 0x211633b86a50029 0x211e39284f30e79) (w 0x212638286850029 0x212e3a485d10ed1 0x56a426c187037d 0xd5425e484f824a)))))) (q (q (q (q (q (w 0x702428c51b0a2e 0x1dba429c14703c6 0x20ae415874b0ba2 0x215615f82090549) (w 0x215e1a983570a39 0x1ada42cc045099d 0x133a42dc6a90822 0x13aa42ec1990342)) (q (w 0xf2a42fc47d06fa 0x1402430c31f0646 0x150c2bb48638f16 0x219e1a0839e90cb) (w 0xa0a434c2b905e5 0xa12141c287026e 0x1e1a143c1350276 0xa52435c5c30b6a))) (q (q (w 0x844153486d840a 0x21c60b681f890df 0x21ce22282b91011 0xd841cb841d0815) (w 0x21d61ec80b90872 0x15da439c5b510e5 0x81429348778832 0x21ee19f83a090f3)) (q (w 0x37c22a487d802a 0xc6418d87ef0872 0x141a43fc30f0622 0x32400a488183aa) (w 0x4241b48883819a 0x15943b348858872 0x158c3a048878ad2 0xa5a443c8870e7a)))) (q (q (q (w 0x89415348898566 0x101c442488b843a 0xacc2cd48858212 0x223e102823a911b) (w 0x176a448c1770361 0x4b400085e30c1e 0x1bfc2af87e89127 0x14a41fc8236912b)) (q (w 0x1d0a1fcc5c30b76 0x1cf42a185298aba 0x191a44bc8870e8a 0x1d3c3ff811304b6) (w 0x44c32147ff8466 0x15a43a148998de2 0x157c39e489b8ed2 0x21d244dc89b0aba))) (q (q (w 0x1d4037801501d6 0x1ccc34c871f0ca2 0x1d0243ac7430ec2 0x1d0a44ec55b0abe) (w 0x227e44e87730aca 0x228636285670e81 0x22842b685650d9d 0x17742ed80009143)) (q (w 0x17761a588308bb7 0x3441d0839d0ad6 0x228e001800b06d2 0x21da452c41908d1) (w 0x150c2cc48a784b6 0x228e45181089153 0x422455c029073d 0x228a2f4c0eb0bd2))))) (q (q (q (q (w 0x16ec14b48a381de 0x3ac3ec48ad8b86 0x22c612d8238915f 0x17761d085dd0739) (w 0x150c43948b386d2 0x8cc2b088a10e86 0x1fe417948b588ae 0x22e61f38454916f)) (q (w 0xbca45dc1c505e9 0x71417b48bd855a 0x49409381c2917f 0x95412b86509183) (w 0x7cc16e83009187 0x231e09a8137118b 0x232634e82570d41 0x116437888730cc5))) (q (q (w 0x116439848738a86 0x116436148cb8e9a 0x116439948cd8d8e 0x11643a848cf8e9e) (w 0x3c421948d18e6a 0x2356023843891a7 0x166246bc25b0aed 0x1dc0c748d9888a)) (q (w 0x1f3e01f80e70f9e 0x13ac46dc3b90651 0x10141e8837f0732 0xa6a46ec439086a) (w 0x237e2e185bb040a 0x1652470c1450361 0xacc2cc48e38876 0x16ec2da844511cb)))) (q (q (q (w 0x1c942af873291cf 0x1fa412a864491d3 0xd9c03a87da91d7 0x198c08786f08fb7) (w 0x1f6c46882b30562 0x21fc0938459007e 0x101c46a801491db 0x42406680c911ab)) (q (w 0x23b6093887f11da 0xac4332810f0fd1 0x36447687450566 0x16ec10288df0526) (w 0x237e0bb84570b86 0x13241cc849908e1 0x3ec22a837f06f6 0xf9c1ee809f054e))) (q (q (w 0xd9c0788439086a 0x1cec38487250dba 0x21ca476c45708b2 0x62403d8115021a) (w 0x1f6c46887330db6 0x1400580c90212 0x237c476855f08b2 0x21ce43f81270a42)) (q (w 0x1cc477c8e10d4d 0x1f6c00a872d11e3 0x16fc0848051007e 0x15a40bb84590b86) (w 0x49c29088df11da 0x2352479c87310fe 0x23b443988f3019a 0x21fc093852111be))))))) (q (q (q (q (q (q (w 0xd9c03a887a90e7 0x10c07586db002a 0x116443f887301e2 0x49c29088df11da) (w 0x21ee03c887a90e7 0x10c075818f002a 0x13240cd88dd01e2 0x1b0c46ac47106ce)) (q (w 0x49c2b685690d92 0x1fa40f5885e91bf 0x54445a839d0382 0x63c3e3866500f2) (w 0x1d1402180eb01be 0x13240cd88ed0512 0x49c362856b08e2 0x237c39283670e76))) (q (q (w 0x115c22c852110fe 0x20040c748b590e6 0xf9c1ee800b018e 0x66c45a8439086a) (w 0xa242b584710992 0x1c9447686c506ce 0x21cc43f88df0e76 0x49c22b84590a42)) (q (w 0xe7403a87e290e7 0xdfc27583290772 0xf4c29b84c90336 0x21fc21c843507b6) (w 0x222433248b586ce 0x36407880df1026 0x1d143928741116a 0x11642e185bb0e76)))) (q (q (q (w 0x222622b887302ee 0x1594398875d11a9 0x49c22c887f1112 0x115c43988870902) (w 0xd9c23884d290e7 0x2226398875d0d2e 0x10ec409888d0cc9 0x10e421880f101be)) (q (w 0x134c267853709aa 0x15943a2872506ce 0x221c240887f1112 0x115c22c85bb0b6a) (w 0x21e4362481390e6 0x11c4240856b112e 0x23b41b384d308d6 0x16ec39d86890e4a))) (q (q (w 0x1484439845708b2 0x11c2444c87f1026 0x1bc2446c12b08f2 0x198c36d810f0562) (w 0x165415684450552 0x13542dd85b50b2e 0x157c39985430996 0x134c1b388d108b2)) (q (w 0x21fc4448569111a 0x235640988730a42 0x37c36d88e70cc5 0x1ccc2a188d501e2) (w 0x2234269836711a2 0x21fc444855f0ad2 0x204c290887308b2 0x21ce44884ca9027))))) (q (q (q (q (w 0x7fc10282ab0dbd 0x10c02284d29113 0x234626a84ca9123 0x23562e185bb10d9) (w 0x1d3c2da84150fe1 0x44c17986f48fe3 0x1cdc3ff87f10c8e 0x23543a685650ab6)) (q (w 0x1fc640985c30b6a 0x63c42f85110381 0x132401588d58336 0x1d41d0839d09a6) (w 0x22343f2872706ce 0x1c342b3856b0ada 0xe8246fc8130d16 0x235426448e786ce))) (q (q (w 0x13542cd48d589a6 0x10ec4568177099e 0x235423885370862 0xe841ce802b0682) (w 0x16d43f2872706ce 0x1d1c345870d0b76 0x22b640986df0ea2 0x15943a785430e99)) (q (w 0x1d445648d58abe 0x1fc446a87e50e4e 0x1f6415988df0d8e 0x37c07786df0cce) (w 0x204c3a880f101d6 0x66c46e466781b2 0x22341b384d30992 0x1bd23f8c5690aca)))) (q (q (q (w 0x43c31386ab10d6 0x1f6422a806100e6 0x13241ec83d106fe 0x15944468439086a) (w 0x1b1c2af87ff0ad2 0x204c38686670ada 0x16ec2da88e2915b 0x2376409875111aa)) (q (w 0x1d342b688890d8d 0x514444c2350aca 0xf643ec80730d56 0x135426288dd0866) (w 0x1ffc2b487490b86 0x199c2b686c70abe 0x1aaa46ec8ad1026 0x81436f81890362))) (q (q (w 0x1442e185bf046a 0x1b1c2af87ff0e9a 0x237426581770ada 0x204c3868565111a) (w 0xd541e248df8ad2 0x15d2476c5170a36 0x6d4476874b0f16 0x237c0a286ab00ce)) (q (w 0x22b41b288dd0996 0x1d4446a85b50ffe 0x157c3a7856d0d8e 0x15a42b2888d0e92) (w 0x1c343a386670fe2 0x10426948ad9026 0x223445688d5807e 0x204c38685690aca)))))) (q (q (q (q (q (w 0x8142a183f8915b 0x1574363874f0ffe 0xaac23886df0ad6 0x1d1c345870d09a6) (w 0x1d3404f87370ea2 0x199c1b3843907b6 0x1f9439380750fc6 0xe6246ec813115a)) (q (w 0xdfc1bd84c90932 0x1b7c15380fb08aa 0x1ffc2a183f9040a 0x15ac2ae86c70e9e) (w 0x27c21a87370ea2 0x10e41ed874d07aa 0x1c9c03a87e306ce 0x22b433388130fca))) (q (q (w 0x115407d82a687f3 0x13240cd837f031e 0xf5446e83f9111a 0x10e421a83db013e) (w 0x1d41b3806f0fc6 0x22b43f2872700f2 0x199c409868b0e1a 0xf7445a872687f3)) (q (w 0x42420380990fca 0xfe440987470e1a 0x199c21c843507ce 0x134c29b83dc915b) (w 0xf9c45684070132 0x204c3868439086a 0x22b633383f90212 0xd9c44187e50e4d)))) (q (q (q (w 0xfe408488ad06da 0x204c386868b0cce 0x1c9c22b872487f3 0x204e3f283670ccf) (w 0x1a9c0ea83b30a15 0x16d403080730c46 0x230c3d2450b88b2 0x1ec08a81110de2)) (q (w 0x22b62e185b50d4e 0x140245ac25705ed 0x19c31188dd8766 0x1cbc252850b115a) (w 0x16d426584d509b2 0x1164396855f0b7e 0x2294321450b8ad2 0x14240ee86f10226))) (q (q (w 0x23b439784a50766 0x16d403381b50c46 0x10ec47784590b7e 0x16fc42483d90866) (w 0x233c2b688cd0b86 0x15a422c872d0abe 0x1314478817700a2 0x424028850b02ee)) (q (w 0x1164342872d1106 0x22341fc85c30b7e 0xd941b68569061e 0x157c467856d119a) (w 0x142e409856506ce 0x7fc102880d0dbd 0x229626c84ca8d0b 0x22b635581450469))))) (q (q (q (q (w 0xeb443148df8b86 0x16d426a84d90e96 0x170c11a48638b7e 0xbec0ba814091df) (w 0x169c1a7835105a2 0x15d420685410816 0x23b43a5878b0af2 0x16d426281b502fe)) (q (w 0x1a2c2af88cf07f2 0x237c47781430e8e 0x15b446685690e92 0x218c26543519026) (w 0x10cc223832906a2 0x237c03987d907b2 0xd9444683f90d0a 0x1c9c3a385651196))) (q (q (w 0x1ffc08485690e92 0xc3c1b6868b1106 0x15b41b388cd0abe 0xd4628586271026) (w 0x14543a583ad0715 0xcac1a7834b10c6 0xca408e84210816 0xf642198447089e)) (q (w 0x21ac35580730fb2 0x16fc31383510dea 0x1d1c1b2835f07f2 0x42402885690e4e) (w 0xdb434588830ffe 0xd9c466855f061e 0xd4628588130ada 0xe2e2e185bf10e5)))) (q (q (q (w 0x5141c584c51111 0x1ffc1a880670d56 0x1d24441810900a2 0xd9c466850b0d16) (w 0x157c2b685c306da 0x15a41878565111a 0x107432343519026 0x9446f840b04b6)) (q (w 0x157c3a7874700e6 0x1a2c44185690e92 0x1f642178365061e 0x1b7c102804501d6) (w 0x15b4363835101e2 0xe2e40985650e9a 0x10860a181770385 0x170c2dd82350536))) (q (q (w 0x1a1601581c08a17 0x1d2406c850b11bd 0x3c436f82050ad2 0x1ffc2b2874d06a2) (w 0x15b4363855f0716 0xabc179438b9026 0x6fa435c5c30b6a 0x142c45648738312)) (q (w 0x141a444c5c3040a 0x81411a48ad83a6 0x23be26285aa91bf 0x1a9c0e081c305fa) (w 0x1bc411a8143028a 0x1b6c331820510d6 0x1cb421680f101be 0xfe42e188cd1196)))))))) (q (q (q (q (q (q (q (w 0x204c2b285690ada 0xd44081838b08b2 0x21ae1d9850886a3 0x21aa285c2050a15) (w 0x13642d2486b894a 0xd461b3835091e3 0x233c12b825b1131 0x11641a88367119a)) (q (w 0x204c2b6855f0716 0x221403787da86a3 0x1f6e25288dc8717 0x132426a84d90c9a) (w 0x192c3208613111a 0x15a42df85b504b6 0x40c43e48138aca 0xe2c448887d81d6))) (q (q (w 0x1a6438f88e9111a 0x15943ff84591026 0xfe41fb855f0ad2 0x115c3a1481386a2) (w 0x13641e548858ffe 0x2266264833706fa 0x1f6444683a1073a 0x156c2ae870d0e4e)) (q (w 0xe74238889891bb 0x1a2438487c70742 0x237422b87250e76 0xfe407780eb0206) (w 0x156c2ae87e506a2 0xc040da818e9133 0x13842d18109054e 0x2c0088099013e)))) (q (q (q (w 0x22341ee84d30992 0x10e421a8311088e 0xfe42ae855b1132 0x191246ec11506a2) (w 0x1ffc442845704b6 0x44c08a881311ba 0x3bc43e4813849a 0x1164378887d8716)) (q (w 0x1ffc3f4867d0dde 0x204c1a8857104ae 0x3ac19f8014910b 0x21d41c583a101de) (w 0x23a42af86990e3e 0x35c1ad858690eb 0xca404c8093084a 0x1f7c223859d07ba))) (q (q (w 0x132446ec439086a 0x1c24088888d1132 0x21d43fc88eb0e76 0x227c47484810a42) (w 0xfe422c84571136 0x954119824d06a2 0x21d64098885112a 0x226426488dd0e4d)) (q (w 0x157c08884710fca 0x1d3c323855d0ab6 0x21d4386868b0e8e 0x204c442889504aa) (w 0x204e126835107f2 0x21d636385610e9d 0x22162b0855f0d89 0x22143a1856d0da1))))) (q (q (q (q (w 0x1cfa44ac87508ae 0x135426c86250fb6 0x11c432284c90222 0x1cec344870904c2) (w 0x15ac2b6873d0fd2 0xd441fc85bf0b6a 0x115c4508521112a 0x21f436147e99026)) (q (w 0x19e636086c50cf2 0xd4422c84570fd2 0x77428147e99026 0x1364313874b0f16) (w 0x191c264811109aa 0x159c2b5826108e2 0x1a2c3a386c70dea 0x16fc2da87e90e1a))) (q (q (w 0x22542b8835107f2 0x5940ad47e99026 0x27c084824b00f2 0xf7418080050132) (w 0x10e421a84470b46 0x56e2b6856b0ace 0xe841ce83370795 0x3ac081801510fb)) (q (w 0x136426f815b01de 0x11c43f284c90e4e 0x1b1c2b3856b0ada 0xfe4386868b0e8e) (w 0x1f1a345c11506a2 0x3bc075810310fa 0x132426c84df02b6 0x1a24384872508e2)))) (q (q (q (w 0x4542b5856d0e76 0x115c45085210cf2 0xfe43f4868b08b2 0x56e409824d06a2) (w 0x1c7a33cc5a30991 0x14aa344c6ef04ae 0x1354283468b840a 0x15742ad84708fd3)) (q (w 0x159c2b584709027 0x223409384d290fb 0xc442b485650716 0x220439f438b8872) (w 0x22062df85b50c4a 0x115c3a587790a0d 0x12641cc83a31102 0x133c44684d509b2))) (q (q (w 0xfe42df85b509a6 0x22061a884390622 0x16fc3a587790359 0x7540d648958b86) (w 0x115c312873f1133 0x12641cc83b9112a 0x16fc23c888d0652 0x10e418887df0b86)) (q (w 0xfe41a88435088e 0x168c153818e912b 0x5dc44a84c909c2 0x441ed809f1102) (w 0x10d41c587eb0fc6 0x1d403c80690872 0xfe4028810300de 0x63a3f1c38506a2)))))) (q (q (q (q (q (w 0x228c07880150d0a 0x44404384350bd2 0x137c19483cb088e 0x49c23e84e109b2) (w 0xd2c18684d30992 0x1fea2f4c3a1073a 0x1fee21887eb888e 0x21f424c856f0a6e)) (q (w 0x17a409584791026 0xe841ce834b061a 0x111c225868c8a6f 0xcfc21880ef01d6) (w 0xd2c29b84050716 0x1f8c1d0839d061a 0x10e21c5c35107f2 0x101419c85378fda))) (q (q (w 0x1cbc3ed86228673 0x16fc2da87270e5a 0x116443186268b6b 0xb40d980890b6a) (w 0x54205835306b2 0x3ac080804f031e 0x233c21c80ef01e2 0x1354227838b0abe)) (q (w 0xca419c84d909c2 0x112c22384c908fa 0x2234269812707f2 0xb61a885650ad2) (w 0xce621584070211 0xd6638684590e09 0xe2c1ac83390059 0x1d2444486de805b)))) (q (q (q (w 0x15b4466815b08b2 0x15942b4838b1196 0xb421a80f101b2 0x142c36d433986a2) (w 0x3bc078818f0672 0x1384016843501b2 0x223426984c9024e 0x15a42b288cd1196)) (q (w 0x56c1a883f90ada 0x199a016c38b06b2 0x4dc10b415b8fca 0x63c1ae82a70972) (w 0x184039801b078e 0xf442d180150652 0x137c202840307b2 0xfc23e84e109b2))) (q (q (w 0x132421c8435024e 0xb4446810309a6 0x15b42af85690aca 0xfe41c5835902b6) (w 0xf6421c402d86a2 0x6ba19cc0f302b7 0x2e42054351828a 0x16a205cc013083a)) (q (w 0x3cc21943598446 0xc3419987ea8717 0x1692199c3a10862 0x6fa1fcc5ab045a) (w 0x6fa201c199033a 0x9c0ae440782ca 0x12e60df81c302ca 0x1fe412d81130c89))))) (q (q (q (q (w 0xf4c218450b8466 0xfa41ee45b5888e 0x199e13483008bd3 0x16aa346c3b9073d) (w 0x14523edc2ad09aa 0xecc23447e38956 0x1f9615682f488d3 0x16aa431c0f10555)) (q (w 0xc4421c488187e6 0x2c411b4889861e 0x232e2a18734912b 0x2112412c71f1049) (w 0x10e2466c07500f2 0x3ac33d48cf86ce 0x23a616285a891bb 0x18b2475c1c50a0d))) (q (q (w 0x74c479c6b303a2 0x1dec47948f5834e 0x23de12d86fe91e7 0x197247cc42f0211) (w 0x1e41ce48fb8566 0x1bc403a881491fb 0x23fe0758108902b 0x2392480c13b03f9)) (q (w 0x5c425e48e58a86 0xb6a481c5150a36 0xddc2194905833a 0x24261be84c8920f) (w 0x1b52485c0750741 0x634154490d854e 0x24461b68438921f 0x1bbc441491381de)))) (q (q (q (w 0xdb421a467d8cfa 0x122248ac0ef1107 0x129428149178946 0x246e0c581c29233) (w 0xe8248ec3670731 0x18d400a491f80f2 0x15042bb46358c82 0x80410188929243)) (q (w 0x168411685588403 0x4be09780148407 0x156631281d5035d 0x1692449c2130555) (w 0x116c35443ef87de 0x15142d249238d4e 0x172c2ec8700924b 0x112c1b28434924f))) (q (q (w 0x24ae15787cc9253 0x24b62de85b105e5 0x16ec2d8841308c5 0x241e48384388b77) (w 0x1712497c49d1119 0x15a423849318b96 0x173443444718aca 0x88c29a855490d3)) (q (w 0x24ce2e982f28a6b 0x171249ac0f1054d 0x131c15549378bae 0x24ee07884391273) (w 0xe3249ec1f30a2d 0x133249fc4ef0752 0xd4c3cf832906fa 0x88c11682a48f3f))))))) (q (q (q (q (q (q (w 0x250e20c85789283 0x101c0e14945894a 0x11401e839c880f 0x252627b85c4928f) (w 0x13224a5c2610af1 0x253e1b1894d89be 0x14024a8c069073d 0xdb426949538752)) (q (w 0x255e05883fe92ab 0xe324acc0af07fd 0x136435c495b8756 0x173c2e386b312bb) (w 0x25860c6889292bf 0x118a4b1c3a708cd 0xeac23349658832 0x25a621d846292cf))) (q (q (w 0x213a4b5c3ab0c31 0xcbc1ff496d82ca 0x25c6222846292df 0xc524b9c4f30b89) (w 0x162c2e245fb8bf6 0x25de23584d292eb 0x1e144bcc4a50909 0x31431b497b8d66)) (q (w 0x25de0cd897692fb 0x4224bdc97b0d61 0x12944a9497f80de 0x19dc29b498189e6) (w 0xcbc1c445378d4a 0x261635384f31307 0x8da4c0c9810d4d 0x19dc3f6498784b6)))) (q (q (q (w 0xb9c4ba47ed8d4a 0x14fc3d989898d3e 0x1aaa4c5c6a507e6 0x1fb4219498d90b6) (w 0x14fa4c5c9231316 0x111c2a384330136 0x54279898b0d72 0x1a741b3836d0d4e)) (q (w 0x14dc26085670aca 0x14de35886a50cee 0x262e1ce80250731 0x12124c7c3a308bd) (w 0xf2c03283a10656 0x1acc4c084a51316 0x105446b49818d56 0x1ae4078898891af))) (q (q (w 0x1a9c49186b109e6 0xfcc218843306ce 0x15942b3869d0a8e 0x26044bb84ea9323) (w 0x1ac426a86af0f0a 0x134c150818e92ef 0xa9434f49818a72 0x1a7a4c9c2ad0566)) (q (w 0x264c2cd858b1276 0x13744c0853f0986 0x112435c865712ee 0x10e421885b50876) (w 0xc19184d50cee 0x14dc4c8855b0d6e 0x1acc3be86aa8a6f 0x159435486a7065e))))) (q (q (q (q (w 0x25de4b484328b6b 0x1a7442d898901e2 0x26260f983009303 0x136435c89810d55) (w 0x1a9c49184f30b6a 0x156c29b835f06ce 0x158c35885670aca 0x257c2ad86b68a6f)) (q (w 0x262c1a245378a6e 0xea428343458732 0xdfc1bc84308b6b 0x1abc35285370652) (w 0x254e2ea89528a6f 0x1a7a4afc32f07f5 0x15043c8499181e2 0x26561e983289327))) (q (q (w 0x117a4cbc85b08c5 0x26344af49998752 0xdf41a286a71246 0x1aa435886a506f2) (w 0xf3435286af132a 0x156c2b285630a6e 0x248e1b183448a6f 0xc524cdc7850b89)) (q (w 0x25ec35b45f98bf2 0x26764c7834492f7 0x15ca4cfc26105e5 0x135a4d0c4a50b9e) (w 0x17342e241938326 0x269607a84389347 0x1a9c4d3c32f0ef9 0x1a7a4d4c35f06ce)))) (q (q (q (w 0x111c2d249ab85ce 0x26be0bb8292935b 0x1a84464826112f9 0x25f607887ae9193) (w 0x13224d8c5d10d55 0xa740c749b386be 0x132429f80470f7a 0xa9a4dac5a70996)) (q (w 0x26e606e89b78586 0x25ea4d4c9a90871 0x1594354832f0ab6 0x260435c497b8d62) (w 0x19dc4bd846b136a 0x159c2b2855b0f0a 0xd9c21d899c8cef 0x1a9433b86a70f36))) (q (q (w 0x156c355885b0a6e 0x216c23346778aca 0xe8c2b2855b12f7 0x1abc35586771206) (w 0x261233bc55b0a6e 0x240c1d1836706be 0x1aac42d89930d66 0x1abc33b852d0992)) (q (w 0x1adc35486b10a6e 0x26c42b2802d0ab6 0x63a29bc55b0d6e 0x14da33bc29d0332) (w 0x12a428a45378ac6 0x261613089329303 0x22324c9c25505ed 0xc34497488d8626)))))) (q (q (q (q (q (w 0x8660948218925f 0x57a0acc12502b1 0x11fc2a8415f824a 0x155623f85548aa3) (w 0x85a2abc47f0aad 0x49c0c742178252 0xf7618883dc831f 0x1eda0aec12502b9)) (q (w 0xc341a147b788f6 0x154e23f85528687 0x12fa25dc47b0975 0x11f427544bf88f6) (w 0x12f623d84bc89d7 0x2332479c2ef11e5 0xc442f448cd80de 0x204e09588128bd3))) (q (q (w 0x14d243ec12b10f9 0xfcc101453588fe 0x11c609584708407 0x5ea33bc1290ced) (w 0x11d4253417b823e 0x486090820688eb 0x11b2103c3050661 0x174445341238246)) (q (w 0x11b6036891a8663 0x9ca253c5d50f51 0x142c3a14273900a 0x12e646084b88a17) (w 0x228a3d4c6991049 0x174c3c8480580de 0x1f3e09387ce8f23 0xffa3f8c8890fe1)))) (q (q (q (w 0x1764231482588ae 0x229e22c84669147 0x20e2460c5d50a01 0x17444a248398b9a) (w 0x251620989569237 0x11a23fac7f30fe9 0x177c00044698baa 0x177e2f1812c8003)) (q (w 0x4b22f1c5e50259 0x17c4176412d8bce 0xc562fa831485db 0x17f227cc60909f1) (w 0x183c17645e58c1e 0xc56308831485db 0x18022f1c60d0bc5 0x17fc00045e78c16))) (q (q (w 0x17c62ff85f88003 0x52092c1250029 0x4ac00a41338266 0x49e09380148257) (w 0x52094c1290029 0x19fc00a41318262 0x17e634780148beb 0x522fec6970029)) (q (w 0x195400a45ff8d26 0x182634c80148c03 0x50200ac6170029 0x340a04007800e) (w 0x460088140801b 0x48a0a0c6810281 0x1eda091c4730616 0xc4c409447382d6))))) (q (q (q (q (w 0x1836189887c8c17 0x80a29ac3e90a69 0xc4c238420388fe 0x4ae189812a88e3) (w 0x502181c3030be9 0x1c4c2fc41418e1e 0x17e638d85fc8beb 0x18022fec7170bfd)) (q (w 0x1c7c30445ff8cc2 0x5631080148c03 0x2162304c459127d 0x1a944ca460f8086) (w 0x1322308c5370d5e 0x1c094461786ca 0xac43e64621801a 0x198605883fc8cab))) (q (q (w 0x146a33fc0dd054d 0x1c4224681917e 0xe32347c00d0022 0xb142d54693875a) (w 0x9d413d868e8d2f 0x135428046998d5e 0x32c06388448f6f 0x21661f485a89027)) (q (w 0x134c43ec19b09d5 0x13bc2e2493f8992 0x2656011812492af 0x3c44cec3670869) (w 0x26ee2a189a0936b 0xe824dec3cd07f5 0xcac47349bf80a2 0x251c4c588449383)))) (q (q (q (w 0xe406b49c3885e 0x27162c685c48073 0x30e05c80c31089 0x1aca4e3c5430d71) (w 0x152c2d249c992ae 0x24fe1b3893e9397 0x145a4e6c29f031d 0xabc17a49cf89ba)) (q (w 0x274e11685aa93a3 0x16942d5822d0aa9 0x1a3e357868e93ab 0x11d24ebc3ab08c1) (w 0x114c194416382c6 0x11ac295445388a2 0x27660ce85aa88eb 0x1a3a1f7c3ed07dd))) (q (q (w 0x14524edc1f503e2 0x145a4eec34f0696 0x14724efc51b06aa 0x7143e649e183ee) (w 0xdc41b7838893c7 0x145c4ed83c486df 0x275418f83230a2a 0x150411685730946)) (q (w 0xdc635b85ab0b4a 0xdc24edc0df0865 0xe141b8c6b909b2 0x15da4f2c85b0876) (w 0xc54302857302c6 0x13ec35186ad02c7 0x276a302c5430882 0x216c35483fb079a))))))))) (q (q (q (q (q (q (q (q (w 0x1aa421d8605065a 0x195c35b86b510b6 0x1ac42b189e5088a 0x158c4ea460592e6) (w 0xf7c21e86b909b2 0x10ec4b986b10c0a 0x150c0b146059392 0x185e26d86169393)) (q (w 0x279627985690d61 0x1712302c5c50c0a 0xdcc0c949e593ca 0x64e25285010a12) (w 0x6641b689cd0865 0x16ac26484cb07d2 0x1acc26c88f113aa 0x1adc35186ad0326))) (q (q (w 0x120444686b90876 0x27241e783fa8327 0x13cc1c383a7074a 0x1ab41b8838788be) (w 0x1acc35b83850d46 0x255c35485c50a42 0x263c3df43718c0a 0x1ac435c87eb0956)) (q (w 0x1abc35284f3070e 0x1aa435b86a30d5a 0xdc430289570d66 0x158c35843718b8a) (w 0x17141b886b509e6 0x1efc25587ea86e3 0x27941b8438791e2 0xdc44f2885a86e3)))) (q (q (q (w 0xa7c0cc818e86e3 0x102a1d2c4330b56 0xe943f589dd0186 0x2752061c6af0d4a) (w 0xdb406183d10852 0x223426484cb06ca 0x234a061c4d90ad2 0x3d448843a78876)) (q (w 0x181607a8882879f 0x1fac347854f13a9 0x244625584ad03e2 0x146a4abc2230aa9) (w 0x13641c387bf1222 0xea41d586b30c32 0x119c35786a50746 0x1ad42c486b910b6))) (q (q (w 0x10b4153438786e2 0x275410489118592 0x7c4264831f0d1e 0x1364481851b03ea) (w 0xea41d586b30c32 0x263e44686af0746 0x132c4ea83e90749 0x257a4e4c4d911e2)) (q (w 0x216c22f83a7079a 0x15bc4c786a90d62 0x1ae42c6869f070e 0xe1e1b886b50b12) (w 0xea423343a78ac6 0x263e16282a892bf 0x132a3bec77d0d65 0x136447883a50a5a))))) (q (q (q (q (w 0xd7c3be843106da 0x1a7c2c586b90862 0xe9c46986b1065e 0xe961b886a9070e) (w 0x216c086896b114d 0x14dc18e831f08aa 0x169a29bc3a5070e 0x7cc347854905a2)) (q (w 0x277c45186a103de 0x1a9429b87eb09b2 0x10ec4cc86b30d5e 0x26f442d8387074a) (w 0x1aa41d386b1065e 0x11c44e4438790b6 0x1edc4ea43a58d5e 0x1acc35884a50752))) (q (q (w 0x234c1e885690d6e 0x1a7c30283a50b72 0x1ad42c486b90b1a 0x85a1d2c371070e) (w 0xaac15483a7843e 0xe1c2b283a48a6f 0x1a844648680874b 0x18641ab81f70816)) (q (w 0x277c1d183ab0f7e 0x1efa3bec4d913ba 0x117a464c35306ae 0x1ad42c486b90efa) (w 0x13242b4888c8efb 0x1adc21d877d0852 0x1abc1d287eb09b2 0x1ad42c486b90d4a)))) (q (q (q (w 0x18dc20c838706e2 0xe1c35b88c90186 0x1ad42c486b90fd6 0x1a9435783a506e2) (w 0x1df61d4846486e3 0xe9421d83710d66 0xe9612d891a86e3 0xdc61c3856506e1)) (q (w 0x38e0c680e30551 0xe1e21a809d07b9 0x134c264818309d5 0xb040c182a892d7) (w 0x272612685789333 0x11921b8c3710d55 0x157435849cd888a 0xca24b9c37112e6))) (q (q (w 0x21f2224c44d0892 0x113626484d306fe 0x178e2f185eb02f5 0x1acc2f5c4b10f7d) (w 0xc0243ec3a30752 0xfa447849e584da 0xea443e86b30652 0x1aa24f3c6af0d4a)) (q (w 0xd7c4f3855f1306 0x3c44948433086a 0x260e1b8855d0d62 0x26a619789bd1351) (w 0xf724f3c5a30551 0x10e431b8109016a 0xe3c1af841300a2 0x1aa419789a71352)))))) (q (q (q (q (q (w 0xe2426c89b29353 0x1aa44d4832f0d66 0x1ac407885b90abe 0x163434f855d111a) (w 0x1abc3f5887d088e 0x1ad42c486b90d4a 0x163435c869f1306 0xdc44b985b90b12)) (q (w 0x132243ec6ab0d6a 0x12c4194497389b6 0x107c20d83289307 0x138c021818e8837) (w 0xca220fc4c909a6 0x1e02211c4250846 0x1a3a212c3ed06f6 0xe1c21844e382da))) (q (q (w 0x138442e85aa870f 0x26a61b2894c8f03 0x26ce27082cd0b55 0x27a62a682c90b51) (w 0xa94154809b042d 0x27b6116855693d7 0x27be27082d90b55 0xca24f8c54d0d1d)) (q (w 0x137427149f386f6 0x169a271c5150a3a 0x139449249f589ce 0x24961e987eb0652) (w 0xdc61b8855b10f9 0xc0243ec0f11331 0x43c32b49f78582 0x1134191838693f3)))) (q (q (q (w 0x103423149fb927e 0xe641a6834493fb 0x28061f2879a93ff 0x63a4fec9fd0d55) (w 0x17c4224a038336 0x152c194406580ca 0x281e27085a6940b 0x28261f983e90f35)) (q (w 0xca2330c4130cc1 0x11924e5c7eb1396 0xd9c4fd4a0b8766 0x28362a0858693f7) (w 0x20c4014801f01ad 0x138c2ab8586803f 0x168c49f8455058e 0x3cc21c809f054e))) (q (q (w 0xfc4228387031e 0x262c18e831f069e 0x1a941a28399073a 0xd9c26984c90336) (w 0x283e1d1846489c7 0x138a508c4490869 0x15741b886a7141e 0x27f4357860b0abe)) (q (w 0x6410344e38d56 0xe7200cc3fd07f6 0xdac2698207807e 0x23241f7842693fb) (w 0xfb45004a0f89b2 0x25ce1b189729403 0x284e3cd83d91199 0x262c0c783391089))))) (q (q (q (q (w 0x1324269819b13fa 0x2744e14a1586ce 0x270e1b3879b086a 0x1a3a404c5431011) (w 0x1aaa50bc2d305a2 0x76c13c4a1988c6 0xe8c3db41d983b2 0x12941b38a150992)) (q (w 0xdc435386b30f0a 0x15a435886af08e2 0x1ede1b384c883b7 0x1adc2a1859509aa) (w 0x11c41b886a70d72 0x18dc20680c30d5e 0x1adc50c81db0832 0x285635586b509c6))) (q (q (w 0x28542c480c30d71 0x103420c863703b6 0x1adc35a86ab1432 0xb1415240c389c6) (w 0x117c27e859483b7 0x30c4cb44fd8a86 0x16a2061c6ab09c6 0xd3c1cc44e3942e)) (q (w 0x28561b5839c8b2b 0x28661ed80f30871 0x236a50dc3630731 0xc7449148db876a) (w 0x23241f783289247 0xc8c21343ef89b2 0x12b449e4427863a 0x287610a82aa9193)))) (q (q (q (w 0x30c2b2855b132d 0x1e844e140c38d56 0x1a9c35580c30876 0x107c49f499786e2) (w 0x10d40738569111a 0x111432b843b06ce 0x1a9c35580c30d72 0xd041d0441f86e2)) (q (w 0x21844228065143f 0xe1c446809d01ca 0x1e6c1b389fb086a 0xdc4353841f1386) (w 0x30c22286570876 0x63a032c6b90d56 0x223426484d309ba 0xf444cb885b0aba))) (q (q (w 0x10d419480e701ca 0x1e6c1b383b50772 0x10ec35786a51386 0x1aac06184450cae) (w 0x15ca20fc3710d4e 0xf5421945738a86 0x1ae420f80649443 0x10ec1eb89da80cb)) (q (w 0x1ae403284450cae 0x1a9a20fc6ab0186 0x18424edc371133a 0x1e144e183b50772) (w 0x276c073869f12ea 0x107c4cb885b0aba 0x1ae4222865700ca 0x10ec35583710d4e))))))) (q (q (q (q (q (q (w 0x36c05040658186 0x17cc2f28018883f 0xc8c27289d48033 0xd9c50983a08bcb) (w 0x1a9c19e80c30876 0x3ac466433d86e2 0xd043d0839e8c23 0x10cc35586110fda)) (q (w 0x1a9c061843b079a 0x10fc00c47ed86e2 0xca432b83470886 0x18dc46683d50216) (w 0x1a9430886610866 0x10ec35186ad0d5e 0x5940ac40198d4e 0x15ac00c869c82b3))) (q (q (w 0x1aac1cf839906c2 0xdc435384810186 0xeec3f6833d0d52 0x1e843f6833d0d52) (w 0x157442d40198d56 0x66355833d0032 0xca42af83470325 0xa7c2d48a090bd2)) (q (w 0x27426c818f0f0a 0x10d426984c91122 0x1e6c1b389a90f02 0x163c21d86af0d4a) (w 0x1ac403283710d4e 0x1aac22e8019111a 0x66061899707c6 0x1e6a032c37d0651)))) (q (q (q (w 0x64061843b07ae 0x1862061c3710d4e 0x156c42d4193894e 0x1aac00c80c3132e) (w 0x30e1a6891c8033 0x12cc2c28a170b4d 0x138a19ec7bf09b2 0x16a21a6c4b30b0a)) (q (w 0x7cc3478a170a9a 0xd3428a851d09ce 0x285c1bf85a6869b 0xd5c25985850652) (w 0xd5e1f686af0d4a 0x16ac2d484e51409 0x1a9425884b3142e 0x15342c343718d5e))) (q (q (w 0x139c0f986990d1e 0x27c21ddc5150a3a 0x285c28d85a703de 0x143c34c830089c7) (w 0x12cc50b84e309ce 0x24f450b43bb8776 0xfcc19444e38b56 0xdc450b837b0b4e)) (q (w 0x1a941aa850d0966 0x15342d343718d5e 0x24f40f78a170d1e 0x15f42d245858a2e) (w 0x167434c85868afb 0x18462a485a68bd3 0x10344f089d70c31 0x175435985d90d42))))) (q (q (q (q (w 0x1a841a6843b06ae 0x1acc2e886b70bb2 0xd362e586b90baa 0xd341b884d90b09) (w 0x1a8435b86b30d72 0x17642e885d50b96 0xd3635586a70032 0x1aca1abc5cb0d55)) (q (w 0x17642ea86a1067a 0x641ab86ab0d72 0x1ae41da83ee867b 0x1aac2ea85cb0d66) (w 0x6435786a5067a 0x26c435b433d869a 0xcf600c833d069b 0x1adc35983bb0d71))) (q (q (w 0x17442ea85cb0d42 0xcf400c86ab0bb2 0x641ab86b88777 0xdc426c84e286af) (w 0x161427385e889c7 0x1a84359837109c6 0x6435585d90baa 0xcf61ab83bb067a)) (q (w 0xd321abc54b11e1 0x119a00cc019067a 0x11ac243433d8b6e 0xdc62db8864869b) (w 0x18621ddc5b71011 0x16dc23144e39416 0x16dc08a84e28b0b 0x138e35586b30032)))) (q (q (q (w 0x1ae4271844513f1 0x25a421a44e38d56 0x1e060c584ce8bd3 0x1aea3d0c1870551) (w 0xf6c21c47ed81e2 0x1114451485b86ce 0x26c613086d0932f 0x1b1a4e1c1890555)) (q (w 0x11bc26949d788ce 0x278620c84a693b7 0x27c6209845708cd 0x1aea4fcc18d0555) (w 0x22ec0df4a058b16 0x284e0e982f49177 0x4b60e381cd0259 0xaaa0e3c0f10871))) (q (q (w 0x285e15481cd843e 0x1b24008800d0fed 0x28961d5861a9447 0x58a513c0e70551) (w 0x5620b1c441087a 0x6f20acc023036e 0x1c5114a2983d6 0x28ae27986c29447)) (q (w 0x6fa031c0630381 0x6241544a2d83da 0x28c628881be945f 0x6fa519c5130381) (w 0x2d40844a3583c2 0x12545194a3781d6 0x101c0ae81c29467 0x28ee10f85a89473)))))) (q (q (q (q (q (w 0x10c251ec02b0385 0x70251fc435013a 0x1e41cf4a4183da 0x29161af83909487) (w 0x229a523c09f1385 0x83c1524a498756 0x3b407487f69497 0x288e3648a22949b)) (q (w 0x1ff2527c215054d 0x1712528c55d0ad2 0x22143684a538bb2 0x702442c4190826) (w 0x127c0ae4a5580d6 0xa420480d094af 0x29660b5815c8813 0xa9252dc14b0379))) (q (q (w 0x1b1a52ec2a90136 0x146a52fc61b0756 0x19c5124a61833a 0x15523e4c69d0f92) (w 0x10ca512c52f07d2 0xee41cc4a638fd6 0x299e111821694cb 0x29a604b80210251)) (q (w 0x29ae09a81e110a1 0xf12536c78b0a11 0x954179437586ea 0x29c610f82de94df) (w 0x90c1554a73833a 0x29de04b812894eb 0x10e421a83e713e5 0x14da53cc34b13e7)))) (q (q (q (w 0x4940e14a7b830e 0xc3c48f4a7d824e 0x7ac08e4a7f861a 0x2a0e19584889503) (w 0x22ba542c1d11255 0xafc10b48af81de 0x1322543c2a90556 0xbda501c4d31406)) (q (w 0x29e41ce4a898ff2 0xd9c2694a798742 0x2a360e989929517 0x1222547c37b0795) (w 0x7bc4fb4a91828a 0x2a4e02a81ae93ef 0x243e10b821f121d 0x13aa2d0c5a113d9))) (q (q (w 0x5bc06b49ed8342 0x3ac04c8108952b 0x37c2278434952f 0xf741f384349533) (w 0x2c06849a5934a 0xf9c1ee40d18006 0x2a760a287489537 0x298a19bc3370d19)) (q (w 0x298a346c32907a6 0x222418f844710b2 0x2a7e028810890b3 0x21da550c3b91061) (w 0x2c445848778a86 0x219e03a88669163 0x20c2551c1d105e9 0x12c428a4aa5869e))))) (q (q (q (q (w 0x132c1bc84d2954f 0x2aa6197838e86f3 0x1af2555c3a90c45 0x1b1a40ec793103a) (w 0x17544af4a9d953a 0x2abe058823a955b 0x132a558c4ef12a5 0xcbc1c84ab389ba)) (q (w 0xaa255ac72f0eca 0x27b41544ab781e2 0x1bf24f6c3790996 0x17e255cc62f03d2) (w 0x2aee3ae800d000e 0x2af60f181df000d 0x1b8400680070cf5 0x26ae17589aa957f))) (q (q (w 0x1c09381250379 0x218a560c141001a 0x16dc2324ac38252 0xf44ca4ac58b86) (w 0x2afa4cac1bf037a 0x29744ca4ac78022 0x2b060088ac09593 0x5f4564cac90551)) (q (w 0x169c1f985549597 0x1f5a567c5ab159b 0x1bdc003800d0022 0x2b4e079899495a3) (w 0xeea56ac0730fad 0x12944a943bb888a 0x2d4074810892a7 0x1b4039813295af)))) (q (q (q (w 0x2b560368ad495b3 0x1f5a56dc4110de5 0x243256ec0e901da 0xa04173821d044a) (w 0x8f4140490d8d7a 0x1b5256fc167043a 0x55c3508add05d2 0x2b7436a415782a6)) (q (w 0x207435e815505ce 0x27c21c415782ae 0x2b8e1d5846495c3 0xa923d5c7ab0da9) (w 0x183411f84cb0342 0x236437a4ae58306 0x197415685bd0b6e 0x150c07882a90596))) (q (q (w 0x9c437f85670dfa 0x9bc1338ad10306 0x1a8417486d5103a 0x111437a4ae78226) (w 0x42c32e86f515c6 0x1e437885c30b6e 0x44c57380670c3e 0x1be419786f295d3)) (q (w 0x100c15486d495d7 0x1af456882e702fe 0x44c138827704fa 0x2ba6574810895db) (w 0x2b4417382670d79 0x5fc0b68aef8daa 0x44c0e181c10312 0x2bce252834c95e3)))))))) (q (q (q (q (q (q (q (w 0x7840cf86fb0996 0x17041338ad115eb 0x55c37c81670286 0x2b9c0d9811315d2) (w 0x89415286d482af 0x55c35e828105ce 0x1bfc0b38ae70366 0x2bba0abc11315be)) (q (w 0x2bbe089818902fe 0x1af417380f10da9 0x6fc574815704e2 0x44c578816715de) (w 0x3ac56a415795ce 0x44c5738ae902ae 0x2436576890c82af 0x2bc436a816715ba))) (q (q (w 0x207435e8ad505ce 0x55c05e80bb016a 0x44c48641578226 0x85a486caf102ce) (w 0x67c15285a70a8a 0x2b9e13b8ad1059a 0xa04574c2250549 0x24340748ae715be)) (q (w 0x1c0435e82e70daa 0x2bbc0df811302ae 0x1be2140caf102ce 0x54c56886ff15ea) (w 0x6fc140826704e2 0x2bc40a1816715de 0x1a4a140c1130b82 0xd7c37885c30b82)))) (q (q (q (w 0x7843c78a6a8d27 0x138426786930df6 0x9c41378ad115de 0x55c38086f704ce) (w 0x19c30f807900a2 0x6f2349c1130502 0x2b443c7c16d02ce 0x62452e8225059a)) (q (w 0x1a4c35e82e70daa 0x55c380828115aa 0x2b344d942818226 0x84c349c2cd09c2) (w 0x2b440c182cd054a 0x99c138826f0daa 0xa04350881d05d2 0x55e08981570e02))) (q (q (w 0x27aa140c3ab0f61 0x22042aa490d859a 0x26ce0bf81c29103 0x1b6c19783ab071d) (w 0x1b74371861d0dbe 0x1d62566c5c30b82 0x1fcc28b843b08d2 0x1d8431487470822)) (q (w 0x202c16f847b08fa 0xaac0be81b50022 0x15b403c8acd10de 0x11a608480510ad6) (w 0x1a3c43781990555 0x42c08884690f5e 0xb941708113047e 0x9bc138826702ae))))) (q (q (q (q (w 0x18a62738a6a88d3 0x2b360bf84e10995 0xaa256fc0730211 0x1f62573c17d0806) (w 0x542b687c70502 0x19c46688490c02 0x16dc084807300da 0x9c40ab82e50b86)) (q (w 0x16dc4bd428188d2 0x1aac1d5856d0b86 0x44430c88cd0d4e 0x55c172846904e2) (w 0x10e2138c1090502 0x17041c6835f148e 0x1f243e580510b86 0x44c0848073103e))) (q (q (w 0x9c435d879305ca 0x1b1c0ab82e105c6 0x3540ab82e304e2 0x9c610e8ae881ab) (w 0xa060b681670375 0x55c17182e10fd9 0x22042a9446981aa 0xeac1d9872e8aa7)) (q (w 0x22060a881c28f27 0x3c433d48cd88d2 0x291e07780eb12f7 0x1b94371886b0c39) (w 0xb842e085b70dd2 0xb844668a4690d7 0x352466c0d502ae 0x1cc036897b01d6)))) (q (q (q (w 0x3540ab82e1119a 0x233606a815712fa 0x25ee07486e10021 0xb844bd80f1157d) (w 0x25f607880d492f7 0x1ebc0a880730381 0x9bc4bd819712fa 0x55c06a846904ce)) (q (w 0xb8446e497d919a 0x23340ab80d50086 0x5f44224a4792fa 0x25ec4be8a4701d2) (w 0x9bc133815705ca 0x354466804308d2 0x129c555846681ab 0x129a0abc5c30b6e))) (q (q (w 0x1ebc3d544698b86 0x23361d6838e8f57 0x25ee2e185b712cd 0x1b924bec91b0d65) (w 0x259c36d4a47894e 0x1ac44be86aa92cf 0x1b924bec6b70c6e 0xb9c35e4aab9236)) (q (w 0x145a3d6c7ad0daa 0x246c3664abf89b2 0x11144044ae98d96 0x1b0c2398a4295db) (w 0x1f241d5851d0382 0x1b34233869d0746 0x10642b486cb1236 0xbfc08a861b0d8e)))))) (q (q (q (q (q (w 0xb9c17486390da2 0x35412685c30b6e 0x11ce2af856d0f5a 0x6f4039816702b9) (w 0x1e44b34aef837e 0x10644d585c30b6e 0x136443286ea92cf 0x259c0e0816710a2)) (q (w 0x1b9c371891b0dca 0x9342db85650ad2 0x15b435d89ab0dc2 0x18ec2af86e90832) (w 0x291a432c0d508e6 0x1eb42e1886503d6 0x10642b686bb1356 0x11cc31d855f0dd2))) (q (q (w 0x3bc33d486581aa 0x11cc43286de92cf 0x26ae08a861c90cb 0x15b43d6847310ca) (w 0x21960668ade88e7 0xa0e2b6855f0505 0x1a523c3ab1589 0x1f2a562c27504f6)) (q (w 0x69c0398ad505c6 0x2bc60c484728f97 0x89415181011021 0x1f2c140827f043a) (w 0x9fe06a847315e2 0x9fa140c0f110c9 0x40c154427f8ada 0x9fc17f82fb037e)))) (q (q (q (w 0x297213fc47315e2 0x9fc2398af105f6 0x1a3a13fc0d50506 0xa0a432cad105ca) (w 0xbac34c428381aa 0x9ec13a826d1446 0x2bc610b82a68d33 0x29dc57ac07b0211)) (q (w 0x1a6443e847295ef 0x2bc234cc27f0506 0x2bc61eb887d9116 0x10e455b8047024d) (w 0x1ed45784af99112 0x2adc57c8127007e 0x2bc623980f11112 0x1ae435b88770d69))) (q (q (w 0x35412685b70c6e 0x1aac17586c690ef 0xa0c17d8af095f3 0x18e457486d095e3) (w 0x5cc55f897d05d6 0x84457c82850ad2 0x354126888b054e 0x25962228964850b)) (q (w 0x18e432c86d10da6 0x3542e185b705d6 0x21be074886e95d3 0x21bc57c8ae910ed) (w 0x2bc40748285149e 0x43c34c827f08e6 0x9fe14182fb05fe 0x18ba142c8cb0e61))))) (q (q (q (q (w 0x15da34cc6330a86 0x10641b8486f8b6e 0x15b42b2887c86e3 0xbec13f800501e2) (w 0x1aca13fc28308e6 0x1aa2141c6cd05d6 0x169a239c6c505d6 0x170c2c248778a8a)) (q (w 0x1864175861a8b0b 0x293e07489c29197 0x1612574c1670381 0xb8c51145858876) (w 0x6242694a2395a2 0x2bee058882495e3 0x259257ec4131049 0x14fa4b2c5c30b6e))) (q (q (w 0x9c0e04aff8856 0x1fac2d54b018042 0x2c160bf8ab29607 0x2c1e1b680e50869) (w 0xf22284c4f10a11 0xf121e3c3c7063a 0x5b428b43c98646 0x13d40e989189613)) (q (w 0x289e1678a269617 0x23c2586c2c50601 0x145a4e9c4d913a6 0xb242d34b0f8952) (w 0x9ec5864b118a9a 0x2c562ec82f29627 0x169258bc4d90b4d 0x17644c9450d8a1a)))) (q (q (q (w 0x2c662a685a49327 0x10ca58dc3c10651 0xd9c1ce4b1d81ce 0x1d442e88776963f) (w 0x1f4c37a48299052 0x105431d47d3924e 0x105435449278dd2 0x18dc2b0856d0d6e)) (q (w 0x15b43224b218d3a 0x106439b4b238c72 0x1b1a592c56d0e86 0x2c8c5928b27910a) (w 0x104c20a874e9647 0x191a592c2e71646 0x2c8c59286510822 0x2c9c31c4b2385ce))) (q (q (w 0x2c8e1738b230ac2 0x1802592c355097d 0x191a593c635082a 0x1d3a594c411082a) (w 0x2cae59486510826 0x2cb639b84190c89 0x1222597caa90de1 0x247c3784489865e)) (q (w 0x3ac07781249663 0x2cac59687429667 0x190c2098724966b 0x2ce62b687c6966f) (w 0x2cee32784130e99 0x2cf60ef82d30601 0x15842b68adb0dfd 0x44c3d686f515b7))))))) (q (q (q (q (q (q (w 0x2c8e59182e10512 0x7023ddc18b0f75 0x42259fc17102d6 0x7742834b418192) (w 0x4240dc82aa9687 0x21325a2c0c70422 0x3b43d0484d80da 0x2d261978824968f)) (q (w 0xa9c154818714ed 0x1b1417186f29697 0x2d3e21d8432969b 0x14225a8c1891281) (w 0x11e43054b538baa 0x183623c860c8c17 0x1682238c47908e1 0xac52b45a187e6))) (q (q (w 0x29462b58a5094af 0x26b2594cb291659 0x173432a49ad8a8e 0x18860088620965b) (w 0x20225aac3b9154d 0x4f431448098b8e 0x1f2e3e5881c8c53 0x138a51ac17f1469)) (q (w 0x4f457244e3805a 0x1df62ea877c95cb 0x2c2a349c13b0d25 0x115c4a24b0b8b9e) (w 0x24961888924928b 0x2a324f9c88913e5 0xc9c42c4a8d85c6 0x2d5e2e385c490b3)))) (q (q (q (w 0x267a5acc5cd0b31 0x172c46c499f8ba2 0x2d7617281ac96b7 0xfea4bac2e112e9) (w 0x17442334b5f88b6 0x264e171899296c3 0x13f25b1c2e50f49 0x50431044fd8b7e)) (q (w 0x188622b86608b7f 0x2ab2330c4590ef9 0x4f4535477d88b2 0x29ee0058a7a94d7) (w 0x2d5a546c5d71519 0x172c4e64aad8b12 0x19562ec8654939b 0x2d8a4bac5cd12e9))) (q (q (w 0x16cc27e4b578bae 0x126c29c888c89fb 0x255e298895696c7 0x2d62563c6e1158d) (w 0x13b44bc4b658572 0x170c2db89d692f3 0xb724ebc2e71646 0xc8c18c837b0fea)) (q (w 0x23b44ef851b026e 0x29e23fac85114d6 0xa1c1804b6786ce 0x2dae1d986c696d3) (w 0x7a40f5861b0d9a 0x1a743d681c116db 0x275c173828905d2 0x1eb408a8a5e96df))))) (q (q (q (q (w 0x297e4eb82e70512 0x125e015849714b1 0x1b3408a8b6b0c35 0xe7c24b87ad0a3a) (w 0x297c36189d70746 0x2db45b7828905ce 0xba434e82890f5a 0x1b1a52fc9d705ce)) (q (w 0xba44eb8a5f0f92 0x2b0434749d785ce 0x147428d847b0342 0x170c2db897094bf) (w 0x1aac32b895d16d7 0xba428d810f1646 0xb44180495d8746 0x2dbe5608b6d84ca))) (q (q (w 0x2dc639a83ab0c65 0x2dce30a83ab0cc5 0x2dd65918b7116d6 0x1e447e84c5037d) (w 0x1d342b9887496ef 0xb9c59185b70ace 0x1474251875113ae 0x13645bb8b750746)) (q (w 0x454087851b12ba 0x2c8c5b542e78746 0x2576132830090eb 0x2dd613482651581) (w 0x2dde00780130fad 0x1bf25bcc2b31011 0x2c8c2db85670ae6 0x146c26c870113ae)))) (q (q (q (w 0x128c17382e10746 0xb9e17082e70dfe 0xb9a2b9c3a30a39 0xb9e4eb85730ac2) (w 0x472052c0a5083d 0x424051841f80ce 0x3ac06380a50142 0x2c140a3824515a2)) (q (w 0x275c14487ab0c1a 0x1e459740a385c2 0x28c0e080a580a2 0x1eac17385c30b82) (w 0x1bcc2b586f90512 0x28e17089d70ada 0x28c04e80a50211 0x15ac2b686f90de6))) (q (q (w 0xb9c17085c30b82 0x275c06382890f56 0x29625184868147 0x170c19789590211) (w 0x1bcc0a986f91646 0x5443eb80430f6a 0x2b544eb81bf0382 0xb8414487ab0146)) (q (w 0x23f4550891e848b 0x15cc12286f08ae7 0x1f5c02180470f6a 0x7040df815302a2) (w 0xa243d580a315aa 0xffa051c9d705c2 0x9240e042458b86 0x21424acc10913ae)))))) (q (q (q (q (w 0x4f40cd840313ca 0x7040a98853037e 0x18644bd86aa93cb 0x2c8c1748959022a) (w 0x21d433149598146 0xb4408787350e4e 0x27945ba8ac10602 0x2564353872b10a6)) (q (w 0x21d605189d705d2 0x199439b89cd0e89 0xb4443f8b3292b3 0x90418081511582) (w 0x297a550c0a313ae 0x4fc1908325078a 0xba412083011542 0x2794051811513ae))) (q (q (w 0x28c4eb81c110a6 0x170c19e424190ea 0x1aac173833d9646 0x906120887585d2) (w 0x15b442884c50ae5 0x6fc16e813f0ac2 0x5440a989e510a6 0x145a52fc1c1021e)) (q (w 0x297a550c47b08fa 0x2dd4560830105a2 0x21d442989e51542 0x28c4eb82890482) (w 0x27961978b5e8483 0xf3419e87e70e92 0xba443f81330142 0x15ac03680731646)))) (q (w 0x8ac2b6895913ae 0x40c08282d1043e 0x170c1328301021e 0x28c12082e713ae) (w 0x5cf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,95663820357678),(15,569517707961641409315949715604),(22,95),(28,4381495706021261461097490666356870),(49,792729752825897095),(50,8744783628215627874498),(81,1085473075124232251),(82,1049399193229869094),(92,68916704763853643288092819),(97,119310971953353),(104,963870386017198219),(106,12416393279),(113,103366643654795),(144,11289920815357093109778),(145,23757471843),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,122105197422654854925770786),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(171,7600707138843593867327),(172,100067437764751),(173,118211057238163),(174,1035927981128999046),(175,1035927981531652230),(177,1427417853996346823380293926303540348698820674),(189,1342097980676988938),(199,837765199746654346),(201,52593586324489687966351406),(227,14094516411),(230,851283146058317978),(236,123616834470152191827386402),(237,1139516821147631786),(256,16616688732438838669006218255830958086),(257,136355885326525),(259,936862535503929483),(267,1089971177462849682),(268,1089973376486105234),(288,1085464276749508667),(290,396364600662548502),(312,102816753819818),(313,7121285487298574753916),(316,15089887040847405711394),(319,14429921343),(320,118210050777223),(321,1080963977804906559),(322,9298248997517256466510),(323,1116994424628682904),(371,8892145891829325750331),(374,14351855154360691900462),(385,80273610948675),(394,14499591248083033849922),(408,544999333096251417),(409,76472970774312289354465422),(411,1085481323139809415),(412,118211057508499),(414,53331683172411),(417,1035941177416278150),(418,69521130771167260737863874),(422,1022377595532795942),(424,33249260347934903160397838),(427,1139547611097432277),(428,1139531664621740211),(439,4058707085713667104838),(440,37783396492990287110930457),(442,941365585442832528),(444,15168282794),(451,1089992070465749194),(453,120960373448851),(466,4464621029226963197977),(467,1089975025887764626),(475,8412670175645416308881),(477,37783396492990287110963229),(483,131955422773392),(484,959381633421082768),(487,14094393483),(494,1089988771796639890),(503,9335137994166119268546),(506,121508719665298),(508,139104060407989),(513,103915594293390),(515,96218677321870),(516,896316391606640786),(525,9187505488733838868674),(526,8412692696941886718105),(527,864787346192793743),(528,96216797241383),(529,9187505488733100589209),(530,1026942225639678146),(531,136354006221005),(548,1026942224498704541),(550,1135039062661112010),(553,9335079443521531822237),(564,508960090112909329),(566,11745411211),(568,1859799),(569,963870387493060671),(570,1022384193340588082),(580,4058752127208035835942),(587,128106460790951),(595,508960090515767313),(604,8486322025257252348046),(605,1080992019110232232),(606,1117020816129196200),(607,1117024664621220008),(619,307042076661085965716877230124),(625,1135039060446134318),(629,1135039063399170220),(636,14462751817976295047214),(638,2535603294400293739227754827317336),(644,4722875446807511826479),(645,1117010361103884343),(646,9335151512112900833489),(660,127007955288150),(666,136355885244595),(667,8929066404872709161106),(680,1135043461982863572),(681,9150688575525389566132),(682,1117027414004367540),(683,1135041812513849524),(684,4340792216068984735397028978540558),(697,72846267097939447437975686),(702,1139547610761887961),(706,121502545150015),(714,1049453076279804105),(720,134706416558269),(730,38689795687284131098124336),(733,553996086655246361),(735,1026919683100868776),(749,14351864145614343323654),(750,8486466158039661658246),(751,14315123789751604543522),(752,120960171851915),(753,247603725590029681966163705866),(754,9335169527061703000269),(755,3285347),(756,7453178230496528416856),(757,1139547611097333961),(760,14942313105852063088706),(761,14315123807345938333762),(762,1035908187906162790),(763,102816082608270),(764,1089951383434608754),(765,15052993570294320398402),(766,1080944184179867760),(767,702641815480746012),(768,1116972981198831736),(770,14765482123),(771,33249260347934903160397866),(772,508960089509019662),(773,2040035),(774,1859767),(775,15838961803),(776,1139544312226742453),(779,16175087821),(784,436896998114123801),(788,9335169526511208620205),(794,684627416971264024),(810,563003284097818672),(816,62128917282895),(819,869298094457880745),(827,851278747542053002),(828,1139534965371388093),(829,837749804301860922),(830,968379483135492160),(831,103366643826845),(832,72846488431803294284234808),(834,896313094615187591),(836,1116999922856960055),(837,4501523521823851372599),(838,76473524235177996792119450),(839,810743601982406702),(841,1139547061408456877),(843,1139540462862344379),(844,9298248963432396005392),(845,1135006073687965820),(956,783705507583754289),(957,864786795631353905),(958,62128917250127),(959,126457662546031),(960,129755929501835),(961,113813011112078),(962,131956831797359),(963,4722659250934043238417),(964,4058747620858488348719),(965,1117019159009239136),(966,1117019161626460249),(967,101716571013289),(968,4464634545523806371905),(969,1080977166776803345),(970,8855473062466563088465),(971,4722915984153504366654),(972,544971292731129894),(973,14765670607),(974,1933507),(975,68917110623752861074866346),(976,846779546028163211),(977,1103515515208040650),(978,4722875425365827190831),(979,8855139778499468304443),(980,1116977929001156728),(981,105565599940671),(982,105565600006207),(983,102266258858047),(984,4722911471757179936848),(985,8965991420966902775942),(986,118209782169742),(987,15839543503),(988,4464621033075656671270),(989,129754184671371),(990,139104596893867),(991,139104396050640),(992,139104396001482),(993,851266649557827642),(994,103366643761291),(995,963850593868234838),(996,6715258910908740976686),(997,864791193812328511),(998,576496490458341424),(999,62569069276470813786333327),(1000,105565599572026),(1001,16913006721),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,139102985756733),(1006,914336286801248320),(1007,139102114128026),(1008,657604169670852686),(1009,1085497268072218825),(1010,851250702679785520),(1011,78621524475950),(1012,8744333213820420489264),(1013,1139536064882999490),(1014,100065960476726),(1015,1802435),(1016,1135032464853033114),(1017,16980418780),(1018,22655974096869436040736346290408909221697967849616),(1019,819735405792378934),(1020,9150548936445525671993),(1021,9335079437474352136386),(1022,1117010367546597430),(1023,136345884762167),(1024,113811198787734),(1025,64684652643872754857623598),(1026,117661636952203),(1027,113811266068650),(1028,563016481593065532),(1029,963869287847886934),(1030,1139516821147631770),(1031,16980418748),(1032,12550586510),(1033,824254399454986286),(1034,864771402401169472),(1035,102816149790886),(1036,96217603424395),(1037,102816082477195),(1038,105565331505215),(1039,864791193610469439),(1040,1085473625686343855),(1041,133606502359210),(1042,436897548205604886),(1043,576514084792098896),(1044,16913465473),(1045,16644964481),(1046,16644571265),(1047,136351656714294),(1048,1035945575462789254),(1049,131956831969391),(1050,1040432130981970062),(1051,1134992872366907451),(1052,4612203992863983804478),(1053,8486340029205837258813),(1054,8929061886975671803965),(1055,9297942725251046023214),(1056,927847083804196911),(1057,927847088032440384),(1058,783706608773414958),(1059,1035945575864721494),(1060,927821796849270862),(1061,136354877939814),(1062,102816149790859),(1063,1035923583082487942),(1064,74962293209726508034556072),(1065,869295345141883022),(1066,869297544702107818),(1067,132505715417264),(1068,139102516641946),(1069,133604555571347),(1070,13557538989),(1071,1135039063399211180),(1072,131955691233424),(1073,12550815914),(1074,7084360467906450227263),(1075,127007553347719),(1076,562985691710423069),(1077,5030631862444568712879144415256624),(1078,36876480528639309231087642),(1079,544999332492337208),(1080,7084382987553988771984),(1081,102816149790862),(1082,1085464278896992315),(1083,1139547611231781052),(1084,4501528034770401321015),(1085,968387732895555719),(1086,73146948904731627220058258),(1087,2064579),(1088,824254950485901447),(1089,14765211787),(1090,819708464468508697),(1091,7651246166),(1092,1597594),(1093,102816753819802),(1094,16242229475),(1095,4243030392569378160662),(1096,15167873163),(1097,1094477526070542490),(1098,3210012722792375926809),(1099,1135024761694109782),(1100,34156212967058508525740046),(1101,8053899350),(1102,16711041110),(1103,8053997654),(1104,7651115062),(1105,436900847076180033),(1106,139104396001450),(1107,576514084523606095),(1108,38690238463192243689455676),(1109,936862532081139847),(1110,38689795687284129957158959),(1111,10402971744),(1112,4464503913093844484121),(1113,8486466158035635101830),(1114,4722911454162846146608),(1115,5030567478077582940749641472786492),(1116,1135028616293875868),(1117,52896777140706607834316860),(1118,851250702679785528),(1119,797207507151339576),(1120,4169459615997977436240),(1121,1116976274834137143),(1122,5111763965556690314089785361506460),(1123,76171218835662161023672476),(1124,1085497268072095913),(1125,819750799357239312),(1126,34156213111191290666688526),(1127,14094557338),(1128,15167996013),(1129,14765670587),(1130,15167774859),(1131,4722911482202070376473),(1132,38690238463189493702164509),(1133,8892357580805304344770),(1134,837754752104185914),(1135,4243030392569445408806),(1136,33249260347934903093248014),(1137,8154037410059590205548),(1138,316950433490470860304020889629),(1139,13893157006),(1140,1139544860908855483),(1141,6530723924975274524752),(1142,8892393606303452627088),(1143,1139531665628430507),(1144,139104597450972),(1145,1080959577744744497),(1146,1080943079768596527),(1147,9150449786876590481433),(1148,116012101058702),(1149,7084252354570109820987),(1150,114363102478511),(1151,10067533966),(1152,8855301946026721869968),(1153,74962293209726508034818248),(1154,7084401006900703273116),(1155,14094540954),(1156,124258841370826),(1157,113813011087495),(1158,76473487157030168680571050),(1159,73146911988722181250105483),(1160,9335047908427663057074),(1161,1720459),(1162,1802379),(1163,1049399193229639718),(1164,38690090848701209583083568),(1165,4464621029226963206169),(1166,13960339654),(1167,113813011087535),(1168,1103452285570842680),(1169,8486466158589753532610),(1170,76473745663681218561597640),(1171,9150422813659485626426),(1172,16980222106),(1173,576496490391142429),(1174,67624327675960),(1175,133056142303399),(1176,4612235518061576962110),(1177,544971293200973880),(1178,12617998514),(1179,4501514521222471753790),(1180,1022428728394137754),(1181,124808664146098),(1182,1085497268139204777),(1183,1135039062660997324),(1184,134702725243050),(1185,4722911475605671706649),(1186,436896997308817433),(1187,114363102093451),(1188,4722915973706533027887),(1189,4722911475605067800601),(1190,139103389196490),(1191,139103389212877),(1192,114363102445713),(1193,36574175502958530445189199),(1194,15167996043),(1195,136355885252787),(1197,33249039131134402605752334),(1198,869298094457921712),(1199,4722875442960160981071),(1200,1094477526070411403),(1201,4722803383716452884553),(1202,4612231007312841777177),(1203,837754752641056826),(1204,995365892903387224),(1205,9298240001318688735419),(1206,1035925232752582790),(1207,3800452665933491200022),(1208,4722929486155689426973),(1209,132506319446221),(1210,563010432869605435),(1211,7748326135675881242712),(1212,544997684231815238),(1213,436897547668676625),(1214,74962256289185971424395310),(1215,113809789468811),(1216,1121528814205984976),(1217,75264524651118265860980930),(1218,544971293200973849),(1219,4464391319254533873686),(1220,1085473625686343849),(1221,114363102478471),(1222,1117010367009726510),(1223,1139516821147566234),(1224,95667913965614),(1225,436884901674221593),(1226,7158129430352400441490),(1227,4612122919274195460125),(1228,106115422855322),(1229,72544035462848368970809406),(1230,14765645978),(1231,4464548950739855573017),(1232,544999334170386520),(1233,4612235518061375397950),(1234,73147908202978552159813771),(1235,4169428084752130891850),(1236,16980394189),(1237,106115354804240),(1238,139104530301141),(1239,6309335946452093329458),(1240,9150404751430072582169),(1241,96218878623886),(1242,14765646011),(1243,869297544366366874),(1244,106115422896285),(1245,4612231017211802476632),(1246,950311204327972934),(1247,113813011087375),(1248,13892698183),(1249,102816284008602),(1250,4722884457306241089595),(1251,9297942706013082640430),(1252,833236307928744024),(1253,76473745632148872733720770),(1254,563003286044147741),(1255,132506721845421),(1256,4722659250934244573213),(1257,139104395952309),(1258,9335169527061367455956),(1259,12214329403),(1260,1139540462862213293),(1261,133606166577322),(1262,132506990485703),(1263,132506990485680),(1264,4464621025928226742289),(1265,797207507151323195),(1266,463919145969926223),(1267,9335119975917305544858),(1268,1139547609687875765),(1269,8929070911221921120426),(1270,9298240001317547622554),(1271,139102986281117),(1272,576514084456497177),(1273,1026935627563204762),(1274,1139544862318100653),(1275,1085473625619234989),(1276,102816283836555),(1277,9298249016216001364175),(1278,124258774278283),(1279,69521241478653850850771138),(1280,14564368591),(1281,1017924578943811722),(1282,837769594638655542),(1283,139104597016749),(1284,16443416783),(1285,4722875442960161013777),(1286,1121523865061097589),(1287,1139547061341593814),(1288,8412625134700467560602),(1289,4722875425365827223599),(1290,114363101986955),(1291,102816485294234),(1292,133604220297363),(1293,114363102503110),(1294,1094477525197996179),(1295,1040445326933213319),(1296,120960574505107),(1297,7084369478404239851583),(1298,136355885244596),(1299,139100771664029),(1300,1085473624813813926),(1301,927841586246377526),(1302,1085463728873414798),(1303,103366643802266),(1304,8892398111550401233038),(1305,8892380109248801398926),(1306,132502896615566),(1307,10268860558),(1308,8486322025257252274310),(1309,1139544860908757171),(1310,896312544523829383),(1311,14765605011),(1312,1085463728604979342),(1313,114363102445743),(1314,7489873541567437389838),(1315,436899746691932177),(1316,576514084523597841),(1317,1094478076094881962),(1318,842273196279382070),(1319,102816284008595),(1320,15502876726),(1321,4501501003276764061758),(1322,932341891634348177),(1323,109413622153383),(1324,1049465169229701254),(1325,1040428282691272873),(1326,103366643761299),(1328,1085497266528559277),(1329,9335079437474217869466),(1330,1085481323207401670),(1331,1103514961828012178),(1332,873796744135172234),(1333,9150670557827942441133),(1334,614087777443051907634631934000),(1335,4722659250934311739417),(1336,9298023808193931870364),(1337,9298023808193931911324),(1338,6899906535768877908119),(1339,873796744135131270),(1340,8412647653798116016270),(1341,8929066404873044705419),(1342,7158124910807975280774),(1343,13893132463),(1344,8892127876879786115216),(1345,896276805966422054),(1346,4722659249284171669521),(1347,73147133372170714242826386),(1348,5030567478077582940749641472786480),(1349,15168299178),(1350,508942495712141337),(1351,1080985420631179408),(1352,4058752127206894788655),(1353,33248374904215516744040465),(1354,65288783458239153595138196),(1355,14161174670),(1356,16980197533),(1357,1089992620221554834),(1358,1035927976296177703),(1359,10335993871),(1360,16175112368),(1361,4722659250934311673873),(1362,1049465171377447046),(1363,1121528814205796553),(1364,33249260492067685570043918),(1365,594267438372170602137740836889),(1366,4612231017211601076286),(1367,3210012722242284470297),(1368,508966138500882511),(1369,132506319167658),(1370,4868347819558284452947349239054350),(1371,12617998506),(1372,8929021365024385925136),(1373,8929034874177625145458),(1374,8412584591307564245127),(1375,139104396050608),(1376,8412526042313250930856),(1377,7158178967197911695494),(1378,9187505475537685807239),(1379,837768498281513018),(1380,7158183480145401471146),(1381,7158183480145401471149),(1382,139103388950701),(1383,9335169527061367193780),(1384,864790096045736000),(1385,7158178970498392998043),(1386,864787345521631296),(1387,102814606057614),(1388,873797845257437327),(1389,864791740279365696),(1390,864793943195304000),(1391,96217603424391),(1392,111062688153747),(1393,4722803383716721319953),(1394,102816753836205),(1395,842269349196808334),(1396,833262699832221838),(1397,8486466149785069477952),(1398,38690238458685344318980125),(1399,8486335539904828006570),(1400,124258371461295),(1401,8375366807148838051878),(1402,62266099870727869073277062),(1403,510089935692546072168654520454),(1404,100067235856447),(1405,3579064714900315496473),(1406,436896997308571670),(1407,9003105606939358675099),(1408,96768768532615),(1409,9335115476166841483452),(1410,132506319184045),(1411,14765236363),(1412,1085497268139139241),(1413,4464621031976145002543),(1414,1139516821147680944),(1415,1121528814205984944),(1416,1139547610761617589),(1417,9335174003719671251113),(1418,436884902144081976),(1419,139104597450940),(1420,1139547610761887925),(1421,72846193301957052991029393),(1422,120960373448861),(1423,13960339598),(1424,783709904019308590),(1425,5973205051),(1426,1117024664621293736),(1427,74959009283906837427200087),(1428,117657945710681),(1429,136349643120727),(1430,68723839295536),(1432,7453376424069739167808),(1433,106663836344454),(1434,136353804386393),(1435,7896134288640320413774),(1436,824239005419749462),(1437,1089954680358510679),(1438,1139516820946280621),(1439,128104850071694),(1440,118207835955342),(1441,38689795687284129957158929),(1442,6899906538517656977555),(1443,103366643802251),(1444,3800466176732373311510),(1445,58639839069350577686372486),(1446,963875885588070463),(1447,14094123101),(1448,134702725243055),(1449,4169432588351288246319),(1450,1121528814205788361),(1451,62126769504303),(1452,4612235521359776063548),(1453,4612235521360111566877),(1454,4058576456583313965070),(1456,544988887534731344),(1457,15235178663),(1458,4612235521359776063517),(1459,1026934527514329230),(1460,74960522106096258035064984),(1461,563003285641355293),(1462,1139516820879220912),(1463,626466575771387920914379538600),(1464,9298086833846011830353),(1465,7600761199081552486428),(1467,107215269707840),(1468,4612231017210392829981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277c0a985610979 0x6640d081bd0a2e 0x2a841738ac113ae 0x25662b58a6a897b) (w 0x297e39a832f0ed5 0xc0413684dd12b1 0x275c1738ac1097a 0x1fd2173c0a31542)) (q (w 0x13642b585670ac2 0x9a4180810f05ba 0x19c1738137026a 0x9044eb828900f2) (w 0x213a051c0a31542 0x21d2120c1370ad6 0x16dc46c40a38146 0x15844eb42e78b7a))) (q (q (w 0x1fd655486f2897b 0x233243ac97b0c3d 0x1e4c31648cd865e 0x170c2db846702ae) (w 0x186425386aa92b3 0x2cbe5bb8b329553 0x229a14cc5bd0531 0x2ddc0944b5f8752)) (q (w 0x7040df81510086 0x2cba04dc09b15aa 0x275c14487ab02a2 0x27241254b2f85c2) (w 0x15ac37c84a5165e 0x26c37f8b230b6e 0x1eac25e80a30df6 0x26e17089d70512)))) (q (q (q (w 0x2ddc3eb80431329 0x275c04d80cb018e 0x26e17082890f56 0x914195832f1661) (w 0x6fc0a980470df2 0x1bcc56a87d70382 0x2bc06580cf018e 0xa243d589d71646)) (q (w 0x26c08489c985c2 0x12262528488965f 0x1fd2598c56b13ad 0x170c2e086f90ada) (w 0x200437883ad13ae 0x2cc417082890f56 0x2cbc02880670c3e 0x1bec3d5809b1392))) (q (q (w 0x26e05182e10512 0x1d2a3fac0c7024d 0x233439b49c992f6 0x170c2e086270fce) (w 0x2564466c05105d2 0x1d224acc0a31646 0x2c8c4ac872d0efa 0x18b44e4872e92b3)) (q (w 0x2c8c033807912b2 0x15b40e08b310146 0x25ec318495993ae 0x2cbe591897a9393) (w 0x290a4b7c5c312dd 0xeb43938a839506 0x17043c587490c4e 0x25640a98143097a))))) (q (q (q (q (w 0xe8c04d811513ae 0x188c2528a828f17 0x1e541d483b30c62 0x12f405185c10f16) (w 0x275c4ac81530286 0x12f61d1809b022a 0x31c3c5c0eb1001 0x23f40df80470bfa)) (q (w 0x1d2c316879300f2 0x54405183a3097a 0x26c08a89d712b2 0x28c233874a897b) (w 0x12f42e185b71646 0x1e0c3da88309507 0x20c602380430742 0x20c409280c711fd))) (q (q (w 0x54403c8a7f037e 0x20c64eb895902a6 0x275c19e856d0e6d 0x22bc0844b75897a) (w 0x23341978245015e 0xfdc19e87490e4e 0x5440a98b2316ea 0x2a0c25e89d712b2)) (q (w 0xcf604d81151062 0x170c25ec1151551 0x28c359809b1646 0x63a04dc2e9067a) (w 0x28e26584c9008e 0x11a217cc2f90b4d 0x45417486191646 0x1acc17482e10d42)))) (q (q (q (w 0x161219ec6ab05d2 0x11a617486ab1646 0x7bc0f989d30d1d 0xba417086a10136) (w 0x25c435c446988d2 0x2c8c2e185b708d2 0x1a8408786570d56 0xba419e82e905c2)) (q (w 0xcf61b388fc85d3 0x11a606380cb14f9 0xba4170833d0de1 0x188c19e82e88b0b) (w 0xecc1d4858503d2 0x16161d182e90136 0x1a3e31383ad0e4d 0xba404d81e9067a))) (q (q (w 0xb8437a85850746 0x1dc45545858b0a 0x22ae1b387829063 0x16a41bd88cd8796) (w 0x16dc5364959878e 0x161404d81c50b82 0x119c4eb85610ad6 0x161459185c30b6e)) (q (w 0x132c1bc84ea8b0b 0x1d9c252877294db 0x2aa60088a7c9507 0x78c0a08abd001a) (w 0x32c1254b7583be 0x129c3a44b7b82a2 0x2af41118b7a96fb 0x443004b7f88fe)))))) (q (q (q (q (q (w 0x2e063b08007001a 0x29e25c1c0031165 0x2df43154b8586d2 0x2e1e195882496fb) (w 0x1d125c4c36d099d 0x9125c5c7410a86 0x1ed4379832f1646 0xb8459886f913ae)) (q (w 0x2e360578108848b 0x15cc3788245848a 0x2cc42c286fb05d2 0x2e3e17089d70f6a) (w 0x42423482450fb9 0x2ddc17489d7171e 0x3ac53e424585c2 0x9141708b7705d2))) (q (q (w 0x282122c24501de 0x89c19780eb137a 0x15b4378824b0de6 0x1e40db80c70416) (w 0x2c8c2e1824515aa 0x2b4459886f913ae 0x161437d81e703c2 0x82e170809b05d2)) (q (w 0x93412581ff0531 0x2c8c159854310de 0x36437e81c302ee 0xb842b086ff0cba) (w 0x5442b380cb0212 0x82c174807313ae 0x91621684c8844f 0x1c0414cc9d309b2)))) (q (q (q (w 0x79c0f08ad1044e 0xb8404d85850df6 0xba403981090c1a 0x89e4eb820b0196) (w 0x89a170c5110991 0x1cc065810901be 0x82e17489d70416 0x27ec1b389591315)) (q (w 0x159c2b68b7f05fa 0x3bc07585fd0c1a 0x1e45ba826503d2 0xba42c281eb0eb2) (w 0x89e10589d70136 0x42406588b308d1 0x1e453f82270f6a 0x89e1748b3113ae))) (q (q (w 0x7a43168b2f0e95 0x82c0f582270e5e 0x26e2c2809b05d2 0x21ba105c29d0495) (w 0x113c2d442278832 0x161604a89c285d3 0x16a23eec5b71285 0xe0c02749438fd6)) (q (w 0xb0415f8ac0809f 0x146c1ca84c88707 0x275e04a82a692b3 0x199a591c4d90d2d) (w 0xeec35c466783e6 0x27d2597c6570d56 0x25ba598c4e70aa6 0x150c3b14b77882a))))) (q (q (q (q (w 0x2aea5bfc7610eba 0x4430087d50a86 0x2dfe5bf8007001a 0x4aa5c7ca5d0c01) (w 0x11e4003800d0022 0x2e4e10485be9723 0x155a5cac0110249 0x150c3b64b9787d2)) (q (w 0x39c5174b998ee2 0x1dc34283a09737 0x2e762a186d08d0b 0x2e7e13d81e30601) (w 0x165625d83550b29 0x27fe4ff830d0731 0x2b860798ae1054d 0x2b2250fc077143d))) (q (q (w 0xc644b54ba18312 0xe6a4b5c313061e 0x10d21cdc85f093a 0x16dc505449d81ce) (w 0x53412545c38b86 0x2e4c16582a8829b 0x84c1524a0b8556 0x2e9659a84629747)) (q (w 0xb040c18ba30d25 0x2e9e0c482a49747 0xa94155803d0805 0x2eae04a82aa9753) (w 0x140a5d6c8d50bed 0x67c265450389aa 0x10544d04baf94da 0x2ec60f18a5a9343)))) (q (q (q (w 0x2ece48e830d0689 0x6245d84bb586ce 0x2ede16482a69763 0x2ee60bb82ad156d) (w 0x18d25ddc54316c9 0x18d25dec0c70196 0x1c324800d0022 0x1c0934bbf8c92)) (q (w 0x1c4244bc18022 0x2f0e3958011001a 0x1b0a5e2c1490379 0xa5a5e3c72d028a) (w 0x26c34f42978136 0x49c4524bc98032 0x4400680071797 0x11fc2a68b910282))) (q (q (w 0xc040f78989162e 0x5045c88bca9313 0x2a825e5c2d105a6 0xb440038bcd85fa) (w 0x325e7c98905a6 0xb4c1688bcb179a 0x425e5cbcf1312 0xb441698bcb179a)) (q (w 0xbac35d49899312 0x16344364bcb8136 0x2f361df832890db 0x12cc5e7c1f3157d) (w 0xbe428b49899312 0x26242c1857f09b2 0x262616285a685f3 0x8da5e8c0550e61))))))) (q (q (q (q (q (q (w 0x1c3ec4bd3840a 0x237a5eac00d0022 0x1d1c5ea48df8136 0x2f5e02a838c97ab) (w 0x3400880070be9 0x4455d4bd98eaa 0x2f6e01685c49577 0x6aa5eec09b0529)) (q (w 0x5144584bdf82ee 0x180c091848697c3 0xa5401d817a97c7 0x20b20bdc09b0526) (w 0x171214ac7d30a9a 0x236c3df4be589ea 0x123c50d4be78aa2 0x13643f1832912e6))) (q (q (w 0x15462a888db17ce 0x286e3a282e90cc9 0x1dee47a877b0df5 0xe3a516c0671459) (w 0x7025f4c32f09e6 0x2e2c2ba4beb8292 0x110421e85fa97db 0x105e20b8962887b)) (q (w 0x94612c825104f1 0x267212cc1871751 0x2e2c43c444181ce 0x17ee3a2858b0e82) (w 0x135a3e2c18d0f89 0x62c0df437386e6 0x258e0aa87c689af 0x28fa4cec071037d)))) (q (q (q (w 0x5440e04ba986ce 0xd9c4c54bef80ee 0x2fc65c585269317 0xf6c29f84c70871) (w 0x2fd62ad88b697e7 0x2fde3a187f91265 0x17345fcc09b05e5 0x7844054bfb8562)) (q (w 0x26c2e24bfd83ce 0x136c1b284ce97ff 0x300e04d8bda9803 0x1fe2602c5cd05e5) (w 0x1bcc5fd8c078ab6 0x132428886849813 0x1e41b38b1f0ae6 0x223442384ed0e7e))) (q (q (w 0x11ac4684c0b8e7a 0xa4c2fd859702ee 0x163c04d889b112e 0x81415885cd0b16) (w 0x302460584810e82 0x25d22e6c6f30d8a 0x17ee37986dd005a 0x17ea468c25717f5)) (q (w 0x1cda2e6c6dd0b9a 0x6fa2fdc02d1262 0x1cf24bac09b135e 0x302627689af8ac6) (w 0x96c605cb350aed 0x226c44b81130c8a 0x17242c786c50aba 0x7ac39f84ed0e7a))))) (q (q (q (q (w 0x17245ed4c0d8b9a 0x1cfc607c58b0136 0x303436e85cd03d6 0x30462b18846981b) (w 0x131448f4c1380f2 0x158c2ad8a5710a2 0x304c0df81c11822 0x302439f873b026e)) (q (w 0x30560bf880a9823 0x4d40b382dd1041 0x304c0df81c1182a 0x3044604873f021e) (w 0xcc2604c5cd0b1e 0x1c94279889b112e 0x1914159897500f2 0x43c08987370cca))) (q (q (w 0x1d04102858b0b1e 0x173436286dd1812 0x26c2fd4331981a 0xcc619886dd0b16) (w 0x19122e6c34b0a39 0x162c4d145fb94de 0x87c10e882092eb 0x29be2568abe9347)) (q (w 0x2c5a604c4d90b55 0x1d12606c80b0a92 0x1faa608c33111e2 0x8c52c4c1393be) (w 0x305e26c851a982b 0x1cf42768abf0e7d 0xbda60cc14b02d6 0x17644e84c1b8bae)))) (q (q (q (w 0x30762c68bfe93a3 0x295c42384c50741 0x70460c81bf0aba 0x17ea60cc3310e8a) (w 0x1b1436e809b0216 0x176439b45fb8de6 0x17ee37985fb183f 0x95460f809b117d)) (q (w 0x302c3a148bf8c8a 0x1d142d485410a8a 0x15044784c0b8662 0x308627785770e7e) (w 0x1e40e0814311bd 0x2cd461087251847 0x308632282550e86 0x308c612c55d108d))) (q (q (w 0x95460587411842 0x17ec15688bf0c8a 0x1d143798c1f0216 0x22fe36e86c50662) (w 0x22fc610c58d1805 0x191412a8c0b0e82 0xab460f86c50216 0x17ee36e86f30bf6)) (q (w 0x22fe2ec81c51255 0x199437986dd0e6e 0x26c4364c0b8bf6 0x308e0ee87cc90db) (w 0x1994157809b17e9 0x309e37986dd0bf6 0x100c60c8b1905b5 0x2fe43fc8c2500f2)))))) (q (q (q (q (q (w 0x199415783310e8a 0x1b7460586f30bf6 0x309c3a0858d0b8a 0x30a636e809b005a) (w 0x309403c8c190b55 0xcc43a28bf90ff2 0x1bcc2fd8665055e 0x308436e8c291816)) (q (w 0x17ee36e8c270e82 0x17ec605cc1f0de5 0xb423287368bf7 0x10ec28d8c198746) (w 0x309e2c68796984b 0x15c404d889d1136 0xcc422787449853 0x24ac3324c2b8bf6))) (q (q (w 0x71437986dd1856 0x2fe61578bf8985b 0x1bcc36e8c2b0cca 0x13646124c2b8ff2) (w 0xcc43a28c290e7e 0x30ac61686dd0bf6 0x17ee3798c1f005a 0xe7260fcb35094d)) (q (w 0x2afa547c783151e 0x24846084c2582e6 0x1744089850b166a 0x1b142fd87430e6e) (w 0x44c60f86249243 0x1cfc39b802d022a 0x2e92490c5fb1242 0x16343a04c118226)))) (q (q (q (w 0x1cdc2e88c10983f 0x10ec3a185fb005a 0x13b444d49219242 0xbe439f85711823) (w 0x2ffc2c6889c9853 0xbe439f85d51852 0x17ec490802d0e6e 0xcc636e83310e8a)) (q (w 0x226a2fdc2d31015 0x24862b886a909ea 0x30a607788d514f1 0x26c3a282b11809) (w 0x301637987f90dba 0x248404d89750e89 0xcc436e802d180a 0x2fdc37949218de6))) (q (q (w 0x215c1bf832892eb 0x26c11a4c058a36 0x6a60d488de9857 0x814149c09b0525) (w 0x30be2c58296985b 0x26c2e284f5135d 0x1b742c583310d52 0x1d1439b85cb005a)) (q (w 0x19941598b5a9863 0x2e2c39b858b021e 0x1b7461887450e86 0x2f9439e49219242) (w 0x1cdc2e5809b0aba 0x1b74490858b005a 0x24863a283310d52 0x2c52618c4f517fd))))) (q (q (q (q (w 0x1bcc39b809b0ff2 0x1cdc2ec8c029867 0x156c3a04c3589ea 0x30cc61a8c378b1a) (w 0x1bcc19886a90dba 0x30ce61986dc9873 0x1cf261dc54b11b5 0x30e46198c3d8aba)) (q (w 0x30e62ec8c309867 0xb439b86f3135e 0x30fe36e83310d52 0x114422984ab17cd) (w 0x1c9426c85ab0b4e 0x1cec27884f70e7e 0x1cf461f85c50e12 0xcc4354809b1872))) (q (q (w 0x1cdc2ec802d1242 0x30cc1578665055a 0x221a228c6f30dba 0x135426c873f1616) (w 0x11442c6844f0b56 0x248419886a90e86 0x30cc1578665055a 0x30f2228c6f30dba)) (q (w 0x15143a04b0b986a 0x1144585858d1436 0x1bcc61982ad055e 0x163c19886a90dba) (w 0x45431244519242 0x17ee16885fa9437 0x16ac2d383f30aa1 0x1c9426c88c90bf6)))) (q (q (q (w 0x13c427b85630e7e 0xcc435487090e76 0x1cf42e284511242 0x1aa436e809b1862) (w 0x1d0c2e8802d0662 0x26b45e645518e6e 0x189426c851b13be 0x1cec0e581c90e7e)) (q (w 0x286a0e4c1c50e12 0x1364428405380a6 0x8040b081cf0e7e 0x5c0e281c900a6) (w 0x1ce438381b10356 0x120404d86870e76 0x2f3c39f4017828a 0x3032029c4a3094a))) (q (q (w 0x1294029873f0bf6 0x1cfc0f78abe80a7 0x14e25184a500a6 0x51404d80170471) (w 0x1634148850b0e82 0x1aa449084510b72 0x5e36286dd0662 0x1aa436281451855)) (q (w 0x154400b86dd0662 0x5861288be2802f 0x1a1c39c81ab0392 0x7260a287410136) (w 0x5c0e4817902c1 0x1a1c39c814500a6 0x248419886a90d8a 0x1d042dc874308a2)))))))) (q (q (q (q (q (q (q (w 0x221c36e85510b1a 0x5e2a886dd0b1a 0x13c40168bff0db9 0x1cfc2ea83310d52) (w 0x1144490801705f2 0x1b7400b8c370e6e 0x14e1f68c04802f 0x294a0b0c28b0f31)) (q (w 0x24cc3a141798b16 0x1b743a282b10136 0x5e604d81788393 0x20220e5c567002d) (w 0x1d0c36e81cf8562 0x29c00f88e68403 0x10d43e7831f1402 0xd9c58284d3070e))) (q (q (w 0x223442384ed0e7e 0x19942b587090e7a 0x1d04100843b088a 0x35a100c0170e6e) (w 0xd0406088e70036 0x280405380e50f8e 0xd9c1c38435147e 0x202421d84450cca)) (q (w 0x13d427b873d0e4a 0x5c0bc82010d52 0x1b741588737005a 0x19140e587410e86) (w 0x1d0c0e4824d04c2 0x29e00b85610e8a 0x3060cb819f099d 0x146c28e84e91305)))) (q (q (q (w 0x7261df8b1a82f3 0x29c379417982f2 0x72e26c87b6814f 0x5c2b5860d108e) (w 0x8a411285a68403 0x8044e288a08453 0xb411986dd0136 0x1cfc00b87370bb2)) (q (w 0x272a053c0a70de6 0x309c39e42018c2e 0x1b7404d856b1142 0x1cdc2ec802d0466) (w 0x29e05386f3002e 0x272a128c3c10fc5 0x10ec330428b877e 0xcc604d87968523))) (q (q (w 0x2d72228c2b1185d 0x150c33944e980aa 0x29cc15445518cde 0x1ccc1d588268bf7) (w 0x1e62343c4630822 0x7406b473983fe 0x209e0e888b48f9f 0xb7a490c0e71415)) (q (w 0x260e15382ab0332 0x1002505c0770381 0x101a50dc3050612 0xcbc3c44a7380e2) (w 0xaa453882aa8f13 0x6745874b0b8312 0x103c4124b1b8342 0x1dc0e1432d865a))))) (q (q (q (q (w 0x118c2088630881f 0x2dcc3d846878d0e 0x2dc43d84bcd8ce2 0x1a1c5e684450eee) (w 0x188c1d4862c8d0f 0x16242fc47938f26 0x2f3627a872c8f63 0x11142e14bcf89ee)) (q (w 0x17262e4874a8b87 0x25262e289491799 0x14725e6c2551259 0x30161de84b303ea) (w 0x18e2606c77d0de1 0x18f24d8c8c31362 0x2aca47bc8c311ee 0xb9431b4c278306))) (q (q (w 0x345e04c2b8c7a 0x9f406b4bc18282 0x13942d54c2f8062 0xd42618c4530652) (w 0x7d42df435189ea 0x95c3d24c3383e2 0x30d602881b08f4b 0x16d255dc75d1575)) (q (w 0x1e4c23345b583a6 0x13a60e884e8986f 0x30e627b84f10e5d 0x30f631882570c35) (w 0x16ac29a84c5086d 0xb3c07385a9054e 0x15430f4437889e 0xb9435545358de2)))) (q (q (q (w 0xb943eb4c3f8dea 0x16243a04845908a 0x310e4ef83749883 0x24ca622c17716b9) (w 0x2e4c5db4c478b26 0x3cc4244c49801a 0x88c2df4c4b81ea 0x1dc42c586e4989b)) (q (w 0x31462c68730989f 0x1e623d2c5d30f49 0x10442bc4c53828a 0x202a62ac5d904ae) (w 0x95c3994c57858e 0x442ff4c598d86 0x2b1a62dc00d000e 0xbd262ec2d905ae))) (q (q (w 0x442fe4c5f85ca 0x21e2630c00d000e 0x1eac2e2487988d6 0x31962c686d498c7) (w 0x2cc2633c1971781 0x10444124c6985a6 0xb445c84c6b865e 0x25c45b94c6d85a6)) (q (w 0x1dc2637c46716e2 0x7ea638c5d50b96 0x1dd2639c1370276 0x1b9a63ac58d0b16) (w 0x31d663a86eb0b12 0x232263bc88d0c2d 0x1d646304c7989b2 0x31ee197876498c3)))))) (q (q (q (q (q (w 0x31f632184190e65 0x184a63fc4190dd1 0x31f41d586310832 0x76a640c46308ca) (w 0x203c5c98c839782 0x31fe63f863a990b 0x1cd2643c4450ce1 0x1d12644c663088a)) (q (w 0x1dda645c6530826 0x246c3964c87990e 0x323632187330e5e 0x28a634c13b18d1) (w 0x31a44468c8f89b2 0x23545c14c918ad6 0x1cc41d5862e9927 0x1dc4556876c992b))) (q (q (w 0x1cc45568734992f 0x321c08d86309933 0x1ccc23384630756 0x326664c87328237) (w 0x326e630895f1785 0xea464ecc970edd 0x6342694c999932 0x5040038b94993f)) (q (w 0xb441ac4b95801a 0x281e1698a0686b3 0x2aae3748aab0dc5 0x281a1acc3590431) (w 0x154e16984e10aa6 0x17120fdc19f03f5 0xd9c5014a0798ea 0x15b45c18a029943)))) (q (q (q (w 0x1b72651c56b06ce 0x2a6c1e74ca5983e 0x49c2694ca78c0a 0x32ae2c4869a9953) (w 0x19a462d4cad9576 0x316e15f83008cd3 0x22e621a88b90871 0x32be1b384d3053e)) (q (w 0xc8c1b2844d070d 0xa9c14c8bc09963 0x27dc659cb9303b6 0x23124fbc2c5101e) (w 0x259437448c5826a 0x26c31d86eb0cb6 0x25244028ca092cb 0x25944468c75034e))) (q (q (w 0x15ac2b68561021e 0x11145b949658ace 0x32d62338b7396e2 0x32de32684130e7d) (w 0x32e61d1839f0f25 0x32ee31d84130db9 0x18ea4b2c11312c9 0xdc43744aab9556)) (q (w 0x26c31d86eb0dce 0x18c402a873286e3 0x2f465e8862e997b 0x1dea027c1a3009d) (w 0x2f45de41a3834e 0x2ef6089881c8ef7 0xa6a62ec2cf18b9 0x26c176429b8136))))) (q (q (q (q (w 0x116e22d8be885db 0x154a5f4c2f918d1 0xc6449145538276 0x275e04b89d69247) (w 0x246220bc459082d 0xb943c344598b9e 0x1e1e27987888b9f 0x21423c4c00b194d)) (q (w 0x4ec59848519542 0x2cc60748b449233 0x16d21b9c47706e5 0xb94413447789ee) (w 0xd4617583508b6b 0x1e92274c4f709d1 0x222450847a585d6 0x15de2e88576904f))) (q (q (w 0x2f9a508c4f70359 0x171c2ba4b4588fe 0x22d617188b48aeb 0x6c20bcc13d02f1) (w 0x10b41544be785d6 0x115e22b8686994f 0x105a343c09b17a5 0x13b422c44178ba2)) (q (w 0x1e263c48c7488b3 0x16d223bc5d708ed 0x16e427e45b58ba6 0x274604d89d089fb) (w 0x14a2e9c5d31169 0x7c40bc40539542 0x22d630b8cb082f3 0x10ec21a83671969)))) (q (q (q (w 0x43c08a80f108c6 0x44c4b28561166a 0x2f4e02089a492cb 0x132c152847d0b7d) (w 0xc7c1e4485590aa 0xdfc1bd851e8793 0x147e2b6896486f7 0x17f23fac0cb0fe9)) (q (w 0x18d400a860113c2 0x259403a8c3692cb 0x6340f982470212 0xa9c0cb82111726) (w 0x147c162880f131e 0x3c40898b35022a 0x25962b0851f161a 0x2adc658c19b1781))) (q (q (w 0x9a4132826d159e 0x147c162880f12ca 0x320e2df8c8292cb 0x10ec21a8367186d) (w 0x147c0d38c9108c6 0x44c59a811512ca 0x8640a6812e996b 0x3bc075843b0fde)) (q (w 0x32e20a6c13708c6 0x15ac125884f0056 0x119c075843b06b2 0x147c0d3814d08c6) (w 0x44c59a811512ca 0x53665a81030202 0x154c5c88ca31935 0x69c0a6826904ca))))))) (q (q (q (q (q (q (w 0x44c59a89650a3e 0x69c6488cb50206 0x328a0a6c9650a3e 0x31cc4ae435980d2) (w 0x15840a6451f85a2 0x1b7a0a6c56d0ace 0x27e43ec495d983a 0x40406580c7048e)) (q (w 0x32bc57087e092cb 0x1f861c2836700ea 0xcbc4de8a450871 0x22d402887e10e4e) (w 0x43c4b280f11022 0x183439b81131656 0x13d44ae856b0e92 0x5343a6856b0e92))) (q (q (w 0x135422c47e18ace 0x1d243a782c5159e 0x1d2c08a87790a3e 0x147e3a6895d0ad6) (w 0x136456782091269 0x13d428f895d058a 0x69c3a6856b0e92 0x147e2b387e1029a)) (q (w 0x18bc3bcc58d0c39 0x25762c6863a8fc3 0x15422d49658c9e 0x147e2b0851e937b) (w 0x1b7211fc23f0549 0x9041254a45924e 0xafc5c04241843e 0xafc55d4c918582)))) (q (q (q (w 0x6845364c9b8582 0x147c0f184e29947 0x32d608782dc995f 0x138c0a381bd0312) (w 0x9a41808135026e 0x32fe0a388169973 0x32be657851f1971 0x2efa65cc2110251)) (q (w 0x21525dfcb7f044e 0x129c36f48558312 0x330604d86e50c3a 0x330e36e84110dbd) (w 0x1cba662c09b1982 0x1dfe3bf876509e6 0x3314663c9fb0b8a 0x1da2662cc75111a))) (q (q (w 0x1ba43b783318662 0x215463a8cc51993 0x223418081df03d2 0x6244b58ac8998b) (w 0x2f5457286de92d7 0x2efc57283709997 0x994126809b1996 0x2234663437184d6)) (q (w 0x25ac1b88ae598ea 0x138c6578cc505fe 0x27ec08d43718a3e 0x9ac59a83710e9e) (w 0x138c657888d198a 0x268208dc56b0a3e 0x1b9c37286e30a86 0x1ba431d86dd0dd6))))) (q (q (q (q (w 0x1a6c17385c484d7 0xb045ea866916fe 0xdc615682c3057e 0x1b9c36f83bb0cb5) (w 0x16f42e083710dd6 0x29b21b8c2ad0136 0x331a1ddc2c10312 0xdc663a888d06e2)) (q (w 0x464135809b15c9 0x2ffc374426b86e2 0x1dbc3b484ed18ea 0x15ac44683bb04d6) (w 0x46c657851f09c6 0x177c13182268237 0x1ab433a86ab0a86 0x98e15d82bd0d6a))) (q (q (w 0x6fc11e81030545 0x2a84560819b037a 0x20840f5826510a2 0xbb4131423d8cce) (w 0x195c2a18b5b0032 0x1ad435c86ab0c6e 0x16f41778233047a 0x43c11e80190d6e)) (q (w 0x1374560423d8226 0x7ac13288511542 0x8f408d42639042 0x98c5e4423d8a3e) (w 0x147c08d8667047a 0x2cbc00c423d8ad6 0x41410542638d6a 0xe0c0a38853037a)))) (q (q (q (w 0x82e17e82fb1542 0x147c10582630d6d 0x8f416182ad0236 0x1b7c5b5865a8417) (w 0x92a135c09b0dd6 0x22ba082c1c1020a 0x13cc39342a398de 0x13cc39a42bb8e92)) (q (w 0xbb663782ba857b 0x15cc12482a30211 0x147c5e481b9098a 0x1e417685c48493) (w 0x2f2463a8249037e 0x4545bd81050a3e 0x268c135851f1792 0xbf442881a105ba))) (q (q (w 0x231c59a851f1792 0x46c11e82fb0416 0x416089856b021e 0x150c08dca3f0bf1) (w 0x82e2cd85970876 0x1d1211ec88d0995 0x412124c7510822 0x16243b841058ace)) (q (w 0xa8e2c4877684d7 0x15b408242dd8ee6 0x1b7c4f0861c820b 0x9a446242ed8c76) (w 0xaf43b54371826e 0x263425e86b2857b 0x27da1ddc56d0a3e 0x223448c8c8504ca)))))) (q (q (q (q (q (w 0xeec2b382c50cce 0x78c65f43bb820a 0x2234162855310aa 0xeee2b381050776) (w 0xeec5e4856d0a3d 0x147e0a88b32897b 0x2c7c5478861070d 0x30dc2efc07906ce)) (q (w 0x12f408a8113166a 0x1b7c60e874c8cd3 0x1b8a1ddc3bb0cd2 0x1d22334c6e509da) (w 0x1dfa33ac74b09da 0x12f408a83bb0bbe 0x10445ea43bb8ace 0x2aea2efc80b1702))) (q (q (w 0x1b8a356cac70b1a 0x21563b386dd8b1a 0x22be36f858d0e99 0x1b92462c43b0f35) (w 0x268e3b689a18b1a 0x1d2a4fbc4ed16f9 0x2b963b7873f0822 0x1dcc597c58d0dd1)) (q (w 0x104460f8cc296fb 0x1ba25bfc8af16fa 0x15b41dd4bbf9986 0x307604283748777) (w 0x305c4ac84c913be 0x2b04446885309b2 0x18a45508b6d0ace 0x4141dd84bd03d6)))) (q (q (q (w 0x13b43b441058ad6 0xbb437243bb8ede 0x17426b42ed8dd2 0x12f60938a6c80bb) (w 0x17ea26bc7890b89 0x2d5a2fdc0ed021a 0x17f431a8c1f84c2 0x98431a4c378fae)) (q (w 0x129c30f4c6f8fae 0x25f2642c2e50df6 0x30ac64286a104c2 0x1c044b8865c92fb) (w 0xb9441f8262995f 0x98e4be810d195e 0x1e262e287890f61 0x1ec638089bb0df9))) (q (q (w 0x20fe1b480ef0869 0x1ec637c87b10df5 0x119a131c10504c5 0x1e1413189fb1932) (w 0x55a131c88d166a 0x55e07889a506d2 0x55c64cc4a70029 0x9842bb4157966a)) (q (w 0x55c37d8b990c9a 0x6ea0abcb35020a 0x61c15582430bf6 0x42423480670212) (w 0x55c03380f11112 0x92a0abc263020a 0x17ee10880c71662 0x15dc34c84a71731))))) (q (q (q (q (w 0x3a4126810900ce 0x2cd40ab85fb018e 0x6244f6415784c6 0x1f52598c88d0d33) (w 0x2ebc4ca47898f12 0x1e225ccc8330312 0x22345988b9901ea 0x2cc60d08a5c8f13)) (q (w 0x55c3c48211149d 0x43432d415784c6 0x26c37582ed12e2 0x22346638157166a) (w 0x17a20abc15718ea 0x159c0ab426386da 0x67c42f41578ada 0x1c40df84cf073a))) (q (q (w 0x17d2176c18b06d6 0x1aca3c4c5fd09da 0x186432b86b90b86 0x170e088810b190a) (w 0x17d43ea85430f21 0x17ec40d87d70bf2 0x1e462e180d5017a 0x2f42fd881b0bf9)) (q (w 0x170c3c8885f81aa 0x26322e1c10502ae 0x1e462b68adb05ca 0x2e6637d82e50d65) (w 0x2f42fd881b1671 0x3542e184110f22 0x1f522e1c157020a 0x26ee2fc85f51376)))) (q (q (q (w 0x84407987e5054d 0x15b43c284d71376 0x6408287b103a6 0x170c3c28c970b86) (w 0x61c44889ec89af 0x2a2a59cc88d0f63 0x3cc34c4c978312 0x135c4468b391376)) (q (w 0x29b459885fc8d33 0x1ec63d881890996 0x135e44684d70d32 0x15b445085890491) (w 0x1e142e286998466 0x2cc626b84110b86 0x1714276856d0e79 0x2cc43d884110d32))) (q (q (w 0x159c44685c309ae 0x4143c28c6289af 0x21aa2e1c4d718ea 0x1a66088861d03ba) (w 0x1ec604d86d50dca 0x26ec27e843b1751 0x13b4176876b0ece 0x1ec463a85c50efe)) (q (w 0x4140ab84d70b86 0xd9c2268a3e89fb 0x1dfc17685fd10d7 0x31d444684fd0b8a) (w 0x55c26b85c30f62 0x15b40534157820a 0x4140ab82ed8822 0x444660415789ae))))))))) (q (q (q (q (q (q (q (q (w 0x13f621d88a289af 0x159c0ab45c38f36 0x30dc40286f082af 0x1be405780c71692) (w 0x1bc23d8c56d0de6 0x42403489bb92be 0x414350897d0f62 0x32123d8c10515ba)) (q (w 0x41435087b10222 0x30aa3d8c1050f22 0x1ac425281051296 0x64a358c7b105ca) (w 0x1ec417286b10222 0x31220c9c1050f22 0x70a358c2a9059a 0x3b403682ab0486))) (q (q (w 0x29f23c8c1871036 0x246c2fa47b194fe 0x107a31ac63518de 0x3a41538109059e) (w 0x18d410880c71297 0x44464c46358f22 0x35405e85fb1036 0x206c3e346358c6a)) (q (w 0x2cd406a80bd0bf6 0x64c31a856d0822 0x2aaa0c9c157020a 0x135c04d863b04c2) (w 0x41404d81930daa 0x26c34c8c7e89af 0x4140c986d509ae 0x7940dd41938136)))) (q (q (q (w 0x1ac41678243023a 0x3b40368b4b0556 0x31c2fe800f030e 0x8444a541bb8eb2) (w 0x217c0dd881b0bfa 0x1bec37282e50d66 0x55c082809b0326 0x26941b489ba8327)) (q (w 0x17a226bc9610377 0x279c2674635808e 0x18d4302836d0d33 0x3d431e84190fae) (w 0x19e451f47918fae 0x3cc153885f86ce 0x1e44108895f0de2 0x18f420c8567111a))) (q (q (w 0x1f5c07a84d68f23 0x35a062c0c5016e 0x1f7c21a841d07ea 0x9bc01889bb06d2) (w 0x6ec31a82a90d62 0x31437786f70fae 0x1bc2018c4a70c3e 0x844153895f10be)) (q (w 0x2b742b3888d0062 0x1ac40c08c488063 0x1e4456d8030818b 0x2692018c157020a) (w 0x6ee005818186da 0x15b40dd426f92c2 0x84409343f58ace 0x1f9420ec2a9054e))))) (q (q (q (q (w 0xc40e983f51112 0xc607881930032 0x193408888f518bd 0x4c20e82ad133e) (w 0x64c00c83f50bfa 0xfd601881050df6 0x3d426bc0f30bf9 0xc601883f50c6b)) (q (w 0x118c378843b0bc1 0x10ec44143f592be 0x17c50a45e19146 0x15944e286fc80bf) (w 0x1b541fa8411014e 0x1ac662886da87eb 0x1cb22f0c2ed0bc1 0x17841fa47918efa))) (q (q (w 0xc40c98785020a 0x163442d86fc87eb 0x1b5456d8c0d0b8a 0x1e140c981050fae) (w 0x1f822f0c3f50062 0x44432147df8ace 0x1dec08487df00d2 0x129c28482610752)) (q (w 0xbb425281d316ae 0xd9c2f4477b8b8a 0x4143bd801890b7 0x10cc17684fc8ef7) (w 0x17142c6876707b6 0x4143bd86e30bea 0x17841fa80310f0a 0x159c37e43f58326)))) (q (q (q (w 0x1e1436a85c50b1a 0x1dee07587d68bc3 0x266a42fc0ef07e9 0xd6442448838326) (w 0xea407587df0256 0x74c25284a70a12 0x2743cd879086b3 0x641ac85f509fa)) (q (w 0x178442f888305da 0x4140c9803107ea 0x16342b3876c86b3 0x1e1437285c507eb) (w 0xc61ac80310326 0x3121acc8b30efd 0x2eb4265814708fa 0xaac109888d030e))) (q (q (w 0x62c4aa40c5830e 0x314176826289fb 0x98e0188157020a 0xf41acc56d06b1) (w 0x71428184ce8bc3 0x2c00784a5132a 0x98c2f08043008a 0x20ec4f140458062)) (q (w 0x1b8c37c80e5132a 0x98c02180f5008a 0xc4082800f0016 0x3960c985c4808b) (w 0x98e0c482110555 0xd9c53c806b13ed 0x13b43aa877f1066 0x119c27f82f68a07)))))) (q (q (q (q (q (w 0x98c176850289ff 0xc408280e50f12 0x49c15540e5808a 0x17e2281c8890252) (w 0x178633d858d0ace 0xecc46047918a06 0x132403584d50fc2 0x22342dc83670bba)) (q (w 0x20ce2c686da8fbf 0x1f7e3ef8b5f0d61 0x98c05384110ace 0x159c3b3485f894a) (w 0x98c441c6e30b1a 0x3943c8856d10be 0x3960228031020a 0x3cc3c4c7890b89))) (q (q (w 0x1e460728193008a 0xbb452985c30efd 0x1be40728789013a 0x4140c980450f2e) (w 0x13fc2e245c38f22 0x134c1b38c4a89ff 0x1f1c208818916be 0x17862b685e10256)) (q (w 0x12942b3856d0fbd 0x1784079888305da 0x41402280e50b86 0x113c21940458062) (w 0x171442d877e81cb 0x15b457245c38326 0x170e02285c30bc3 0x3141fac3f50dc9)))) (q (q (q (w 0xfd413185fc818b 0xc40ab85c3018a 0xd642e24031808a 0x3160188193007a) (w 0x1dfc0abc9690f35 0x17f404e85e10b8a 0xc40228193018a 0x31431a83f4818b)) (q (w 0x1e5a018c0450062 0x1bfc3b786b705ca 0x1160188769020a 0xda459a8b490e65) (w 0x1d0c4d280af017a 0x84c005856d1036 0xc43b481870556 0x19c4e440c5808a))) (q (q (w 0x20040848b350e66 0x15b42fd80c701aa 0x13b406286010b8a 0x114018876f0ed2) (w 0x1ed2022c0311992 0xd2c1a140c580da 0x18c402e86b68327 0x27440e281dd03a6)) (q (w 0x1ddc21a844f0ce2 0x9bc374858b06da 0x284c35b42138dfe 0x1c7c20e82ad04c6) (w 0x11410986010b7a 0xc43b781050dfe 0xd9c330873286b3 0xf6c21984390876))))) (q (q (q (q (w 0x84c300835916fa 0x11408280310ede 0x84e07a80458ada 0x1dbc10983310dd1) (w 0x3a430042138062 0x84e02280310426 0x84e10980311991 0xcc607480ed0c01)) (q (w 0x2df2022c0450062 0xc410980450ace 0x11619787308063 0x902103c047040d) (w 0xc3c09442139116 0x98c0c482ab09a6 0x11602287668483 0x1c41ce8a310999))) (q (q (w 0x1daa1acc18b06d6 0x66448c43f597ca 0x21ba266cc8f114a 0x51c0de42f185e2) (w 0x66464745c383ce 0x2c4d245e1914a 0x222455b841d008e 0x1e263d0841c8bf7)) (q (w 0x1e461b3807b152d 0x43430284350fae 0x166432e843b163a 0x1e5e2fd82ad05ce) (w 0x60613181810481 0x604350879717c9 0x22342b686fd0a86 0x41438081050df2)))) (q (q (q (w 0x4343c888448f2f 0x195c3028433086a 0xab42cc82e70876 0x1ad435c85fb0a86) (w 0x2f942fa42e785ca 0x5ac4b685168f23 0x264262824b109e 0x93421d8433086a)) (q (w 0xaac2a189330b32 0x2f943b347a18422 0xfd400c87910f42 0x642fd82ad0376) (w 0xc4082818105ce 0x6ee2b68797111a 0xb9e120818912a9 0x1ec0428083182d))) (q (q (w 0x6343fa83671022 0x223426c88a50992 0x6ec01883f59112 0x1e5e2d18c128377) (w 0x22340dd856d0301 0xd9c6498a028377 0x171427a84f70e5a 0x1e863d58bc9111a)) (q (w 0x10d41ec836d0f21 0x2f243d089690866 0xbb408281bb0f56 0x238a3c8c1050376) (w 0x1e86264843509aa 0x171427986f106ce 0x150c36a809b0df2 0x1eae44686fd0e02))))))) (q (q (q (q (q (q (w 0xbc62a182f11151 0x43445383ab0c39 0x10d432d83670db6 0x1bac178843b088a) (w 0x1b6a178c09b0dce 0x188a3efc6e309e6 0x9e459681d7022e 0xf541948347087a)) (q (w 0x1cac34186431092 0x13cc39487031912 0xca41a38162822f 0x1d4c3aa85f507aa) (w 0x150c27d81170e22 0x2d3c3ef82b11152 0x24cc12e825f04c2 0xd9c3ef82b11152))) (q (q (w 0x150c2e287a106da 0x82a08bc6171112 0xd9c1ac84c909aa 0xac42e284f30e62) (w 0x223408b86e70ece 0x147208bc7ab05e2 0xf6446d8399154a 0x10d43ea81b507ce)) (q (w 0xd6453c843909a6 0x1714279873506ce 0xbc408b876b0ec6 0x1e443d5888d1112) (w 0xbb408280310376 0x28ea08bc1bb020a 0x10444bb41638446 0x23c44e98a248417)))) (q (q (q (w 0x1044105896904bf 0xc408b856d014e 0x10ca08bc1bb020a 0x2bac37841bb84be) (w 0x45e2b381168417 0x277c4b6816d0495 0x131465681390652 0xf5415582130332)) (q (w 0x107428182110132 0x222421984350c0a 0x97e446861718ea 0x28410980fd05bd) (w 0x28610882ab0332 0x140c05080b71749 0x22241e7841d0ada 0x45c12f843b18ea))) (q (q (w 0x112050c1050062 0xcac5328a5f0b12 0x31043a2404587f6 0x2dc2088044816f) (w 0x115423e88270ada 0xf3421483e70992 0x45c30b825f0142 0x31d4173888d0062)) (q (w 0xfd4022c88d022e 0x223401884cd0062 0x25a40dd40a1808a 0x2842b6818116fe) (w 0x45c018888d008a 0x28646d8398808b 0x1972022c5670089 0x237207ec701088a))))) (q (q (q (q (w 0x11145ac41178136 0x1f5c15c8aec8303 0x3cc2ff85f90faa 0x114082889101ce) (w 0x1fbc65441bb911a 0x212421d836704bf 0x150c5ff84f30b32 0x1f543eb85f50562)) (q (w 0x31d4446867b0bf2 0x197407e88e484f3 0x31d436a86fd0e02 0xbc615c88d885cf) (w 0x20dc33188c50b31 0xbc4335865b09e6 0xbc44b8855085e3 0x55c39a42f198ea))) (q (q (w 0xb9c178876b09e6 0x9e404e80e1140e 0xbb44468891022e 0x45e02281050376) (w 0x2244264830f024d 0x11407984d9114a 0x55e0188117111a 0x274c2d580e105b5)) (q (w 0x29ac187842d024e 0x229426688910992 0x223408b815709b2 0x1160228031020a) (w 0x3861e6843b0861 0x11208bc58b0e69 0xef402f40458ace 0xd9c4f9891c80bf)))) (q (q (q (w 0x6ee13085ce82af 0x239c50183411119 0x25fa13cc00306ce 0x1e43d842e781de) (w 0x2c07a89a485db 0xc34187839885e3 0xd660758a20868f 0x14521e7c1c516b9)) (q (w 0xd0a1fac47b08fa 0x251c21a443d869e 0x1bc50a450386d2 0x16661ec838a8aa3) (w 0xbc22e2c1d118bd 0x157444645ff86d2 0x1b3462987648ea7 0x12f609884bc8ec7))) (q (q (w 0xa9c5db82cd1781 0x1efc26688a5096a 0x271c35a47918642 0x12f609584bc8f43) (w 0x14741ae816f006d 0x5be5f98a1c806f 0x1aca3d5ca770211 0x26c417b47638ec6)) (q (w 0x173e12a85ce8f63 0x28e2427c0ed0bf9 0x1c5c194485b830e 0x2c4343485f8eb2) (w 0x2aa441c25b10df 0x1d408440ab8126 0x280a454c0cd114f 0x23dc35e48c194fe)))))) (q (q (q (q (q (w 0x23660f6861e918b 0x2b8a231c02d08c5 0x2f5c31948dd805a 0x238e016873516e2) (w 0x239637884f30df1 0x18aa47ac02d1261 0xb423248f783ba 0x24c602a801488cb)) (q (w 0x277a4a3c1c51541 0x176437d494b89b2 0x174439949558baa 0x17445c0495f8e4e) (w 0x7cc0f7896997aa 0x1e9e3d386fa92db 0x18a4bbc2e51425 0x7d4563406382aa))) (q (q (w 0x79c5f5497d83e2 0x1c9c2e587349337 0x26ee0bb8a10934b 0x49a25fcb3f097d) (w 0xab456449c5830e 0x25224e3c2f3038a 0x7145ef4949805a 0x1d940a286cc9393)) (q (w 0x31c42e4875093c7 0x187c0d18a928b93 0x271e4e382f693cf 0x1c9a4fbc7a50e95) (w 0x78c2df4a07991a 0x6240ed8ac9041e 0x422509c2c5101e 0xa14399441f883e)))) (q (q (q (w 0xfee01683fa850b 0x129a233c02d08cd 0xb423044a7805a 0x117e016845e88c3) (w 0x10021ffc02d07fd 0xb41fe4401805a 0xe36016838c87fb 0xe221c7c02d071d)) (q (w 0xb41c84389805a 0x20e601688388723 0x2ab2451c02d1145 0xb41b74a15805a) (w 0x273601689cc86df 0x2ad200cc02d0031 0xb44cb4a1d805a 0x28860168b60932f))) (q (q (w 0x2f224f0c02d13c1 0xb450d4a25805a 0x28c60168c809437 0x53249bc02d126d) (w 0xb464e414d805a 0x256e016895a9477 0x4124b8c02d12e1 0xb40224105805a)) (q (w 0xc60168030808b 0x17a227fc02d09fd 0x840e1402d805a 0x17a610882430252) (w 0x1dd2440c0211101 0x17542e5876d05f2 0x2a840f5801894a7 0x2a4e05883fe94d7))))) (q (q (q (q (w 0xd72555c35f0711 0xe321aec0250036 0x6645594aad86be 0x2ad6011815c9567) (w 0x116a563c32f1525 0x9d45604ae380a2 0x30540df4aed84f6 0x11142324b1d837a)) (q (w 0x10ec2324b318cde 0x2d6659687749673 0x1cc25aecb570d69 0x27443374b5f8efa) (w 0x2e961d1846696c3 0x2d92530c4e714c1 0x2f445084b65888a 0x10342334bad8e62))) (q (q (w 0x117e1d1845e9793 0x2a625ebc4f117b5 0x2f6a5f2cc7506da 0x2d42fc4beb89ee) (w 0x13bc5ed4bf38176 0x27e2606c73117ff 0x43402649f981da 0x267c37e404d81fe)) (q (w 0x24de172893681ff 0x10c41e8894d0651 0x25363ae871b0fd6 0x25da609c3a90e99) (w 0x13c449b4c158572 0x30e1a980c29857 0x17544ff840d1749 0x136420d876d0e9a)))) (q (q (q (w 0x1c6c3ae84c909be 0x1dca20dc55d111a 0xe4226fc5d114a6 0x3c421a4a5380a2) (w 0x2b7413787d6974b 0x9be06780c70196 0x1403088751029 0x2b6c2b086ff008a)) (q (w 0x9bc2db856b0212 0x2b6e1088baa90eb 0x1bfa5d5c0210bed 0x3cc0924c37808a) (w 0x207404b8a4e9883 0x312604d86d5018e 0x234a625c41316d5 0x101c0064c5187a6))) (q (q (w 0x32629c18715ce 0x9c09283a7041e 0x28bc4e18ae7080e 0x1f2c08081890bee) (w 0x1b5437786f7103a 0xbc2080cc490136 0x14841784c498082 0x1b54137810085e3)) (q (w 0x21d437a41018136 0x9be04d86d501e2 0xe2c21d8a470de9 0x207c3e589c3013e) (w 0x9bc40e80670c3e 0x26c36a80f10212 0x118c37a41018202 0x132c26e89ec84df)))))))) (q (q (q (q (q (q (q (w 0xa2e1e0828a8f97 0x202a40fc8d90d41 0xf7243ac0a713d2 0x36414d48d9952e) (w 0x2aae5558430948f 0x3600680071551 0x17645ea4a35946a 0x175c37a4aa995a2)) (q (w 0x2aa24aac9550e96 0x318e09f8139027a 0x31be38685d90ddd 0x1be2638c55f1059) (w 0x2f02640c7490bb2 0x248a642c27d04ee 0x2d5446d83291302 0x323613889ea9913))) (q (q (w 0x3266259816d0a39 0x327636385d90d79 0x16ac1fc8a611551 0xd5c4164ca98fa6) (w 0x161a1abc7d312aa 0x2a52656c29504ee 0x14746568aa91932 0xdc1cb88d8952b)) (q (w 0x24c0028099152a 0x12c446d843307ba 0xd841948b5509ce 0x318c638855b070e) (w 0x1f4c4168c6f06ae 0x176437e403792aa 0xd7419b4a958e9a 0x4cc0978aa8866f)))) (q (q (q (w 0x139c01b80eb066e 0xda41948b550962 0xd5c1c388db06c2 0x31bc631882d0ab6) (w 0xde63887d312aa 0xdc3f584d916a9 0x20b44aa8c6318de 0xcde06180378fa6)) (q (w 0x28fc1f2892507b9 0x31c463787eb0ff6 0xd9c3e98337006e 0xde416895518c6) (w 0x30143e984d91951 0xcde416803712aa 0xde01b83bd12a9 0xdc3e985eb0fd5))) (q (q (w 0x25546378c63105a 0x1c9a01bc037066e 0xcde01b86f10bb2 0x20b43e985810f7d) (w 0x1764313435792aa 0xcdc01b80550a6a 0x1094288857c86c3 0x25543e98c6318de)) (q (w 0xfba1f2c357105a 0xd5c4aa87d3077e 0xf121dfcc6318de 0x22344aa80370c2e) (w 0xf142ad837d161e 0x20b401b83e5077e 0xd5e1ab835312aa 0x7840f38b191551))))) (q (q (q (q (w 0xefe4aa882d0fa6 0xf9631e80b10d79 0x310a2bec9b11189 0xb6c530819d02f2) (w 0x16941fc85ab0a96 0x136463780370fa6 0x10c421988d301be 0xd8422d40378fa6)) (q (w 0xa54114858682f3 0x320214ac3570fa6 0x157c2ae8c0b02f2 0x16dc0f381798032) (w 0x60c55b435792aa 0x21e22c0c2cd06c3 0x169c3e888a50a82 0x2aa40ce8581032e))) (q (q (w 0xe8c1e08c9d06ae 0x1efc4a582950ac2 0x156c54a85b109b2 0x318c01b87eb0962) (w 0x1f4c416895518de 0x1f4c26c8954806f 0x272c4928c76852b 0x318c41684b10952)) (q (w 0x13221abc7d318de 0xefc0bc43c18c16 0x145428b83a30392 0x31bc63189550b6e) (w 0x20b43e985a50a96 0xa544aa803706ae 0x5e421483c082f3 0xde4168037052a)))) (q (q (q (w 0x8020bccae91581 0x14342c3420189b2 0xde01b8336852b 0x7441a8433797b6) (w 0x17d43eb87f7002a 0xca43f58358802b 0x13645aa89ca86af 0x15741fa855f1246)) (q (w 0x119437a4347868e 0xefe23f8c3a86b3 0xdc3f98b390e8d 0x12cc58485868783) (w 0xe8c01b84648a1b 0x160438687ea8b03 0x16061d183c10772 0x4c18789bf0029))) (q (q (w 0x56004830d001e 0x17ae26c879d1605 0xefc53f80150d49 0x1a961de85610b52) (w 0x5e23e8c81d0031 0x15fc2d284e70a22 0x1e41df8295044a 0xefc478417994fe)) (q (w 0xa562c084d90f3a 0x23c41de8015077d 0x10ec35281790fa2 0xe8c2b083c1052a) (w 0x1a9a00ac55d068e 0x2b2a0bccbcf160a 0x1c14100429583c2 0xb8c5ed43478e56)))))) (q (q (q (q (q (w 0x542b086c30de2 0x12c42c343bf806e 0x14345e182010452 0xf0626c872b0e0a) (w 0x2f0c25981e7157d 0x182c0bc83c10a9a 0x541df8bcf0d4e 0x2f1c0d541798aba)) (q (w 0x71436d81890d4e 0x1cc40bb894b0b1a 0xb8c2ad88a5068e 0x182c2dc86f10d86) (w 0x5e42ae80150ac2 0x5e62b38c06802b 0x6f20d5c5d91671 0x202a1a3c5130922))) (q (q (w 0x6f452d8491139e 0x1c921dfc18917fa 0xb2c62b43c197d6 0x143601b84628923) (w 0x19122c0c10b0c89 0xecc23246a5951a 0xb040ef8ac88fa7 0xb04405482d82fa)) (q (w 0x2ad40de4879857e 0x2b4c4e148c5837e 0x1f1c59c883e924b 0x1c9407881090176) (w 0x44431283b300aa 0x1aa436286a515ae 0x1a9600b85d500a2 0x111426a86970e89)))) (q (q (q (w 0xecc23285070876 0x199408a862503aa 0x1bcc2ea84f1021e 0x1cdc35480170d4a) (w 0x1bcc0e9835083ab 0x75408a86a90d8a 0x1b140a281d50ab2 0x75635484f108e6)) (q (w 0x1d0a2acc58917b5 0x1894322855d13c2 0x75439e81150226 0x1e943a146a58e6e) (w 0x1a9437986a90aba 0x7560ea873d0d8a 0x160633282550b01 0x1912352c09f042d))) (q (q (w 0x6244e3483f9326 0x5e44c9c70912ab 0xdc00b81d50e82 0x132a4dfc6f3169a) (w 0xb2465349c78c16 0x6fc0b2880b10ea 0x62430584d30bee 0x182439b4875802e)) (q (w 0x134c1af887500a2 0x6244e384e10c16 0x21d600b87f903aa 0x7540c4860b1515) (w 0x1fe443a8725002e 0x2dc6088bda90eb 0x14845a6803710ea 0x26fc37986c504ae))))) (q (q (q (q (w 0x26fe0aa840e90eb 0x2d3437988751325 0x21d600b81d5006e 0x29b444f84ed15e5) (w 0x14842b18a130e7a 0x754416818909f6 0x264e00b870910ea 0x21e45368bb11119)) (q (w 0x1c244168189058a 0x11ac44b85269427 0x29b415281ff0902 0x1c24416818909f6) (w 0x20b405b8a6d111a 0x284c0c487410e12 0x5c27d81d51326 0x258c0e1489790ea))) (q (q (w 0x28bc52e80ed0206 0x10b426949638312 0x225c0b18963111a 0x284c51782a513d6) (w 0x13ec43a81891326 0x2b6243ac01703aa 0x78c401880b14ba 0x6242fb882d037a)) (q (w 0x7540d382890e12 0x200e43a8143002e 0x27a42ad87e513d5 0x200c3798b4d006e) (w 0x5c0c481bd038a 0x225e0ea88750286 0x6f427d860b175d 0x21d40a180170312)))) (q (q (q (w 0x10b4517487583aa 0x62426584d30b46 0x75443a88970c16 0x1fe44aa4875802e) (w 0xdc5a686f310ea 0x1c2400b81d51006 0xb244a085a683ab 0x21d60c488a49007)) (q (w 0x225e0ea873f002e 0x1bca44dc4811135 0x7ac5a689559512 0x1fe42ba4963838a) (w 0x128c2878ac910f2 0x75439f8709002e 0x10b41c549938ae2 0x87c3e389c3013a))) (q (q (w 0x205c564802311aa 0x134c384851110e6 0x258a04ec1890996 0x75439f85c70ae2) (w 0x264c04e851c92c7 0x132c4b18a5b1016 0x1cfc00b8b050312 0x174c379409d83aa)) (q (w 0x1cfc36281c503d6 0x1fe4434496383aa 0x2724c9c5710de6 0x225c3a2889b1716) (w 0x225e0c48016813b 0x226e04e85710add 0x161c39b8423107d 0x132c13889410a1e))))))) (q (q (q (q (q (w 0x71439d870906f2 0x1d0c39f818917fa 0x1c94423838c907f 0x134c1d1839506be) (w 0x2c740df851d00a2 0x6240ea873f072b 0x5c36286f3107e 0x20fe44d809d03aa)) (q (w 0x20fc0f581890729 0x2740ea873f002e 0xe564b18742813b 0xe54564821f1249) (w 0x22341df855d0e12 0x2740c481d50e7e 0xbd4379409d802e 0x232415681c5006e))) (q (q (w 0x243440589eb14de 0x223404e84731006 0x75439f84d9002e 0x7240fc894a872b) (w 0x15343fc86811606 0x11cc39d87091016 0x16ac1f986f3006e 0x75439f84d90b4e)) (q (w 0x13642ae8ace877f 0xdc3f2888d026e 0xefa401c1c50de6 0xefe00b880b0592) (w 0x11cc1df880314dd 0x22340ea873f013a 0xe5600b83950306 0x24ea401c48d0a29)))) (q (q (q (w 0x2b3c1118bb70856 0xbe416286971312 0x1cfc00b84d9072a 0x200c39f439583aa) (w 0x1d0a215c88d03aa 0xa942ae81ff17e2 0x223423587410986 0x1a5e00b8395016e)) (q (w 0x2cd4401c25b0aed 0x111433281190c8a 0x1cdc23285710e6e 0xe8c3a28b8b0b8e) (w 0x1b1434b842b0a52 0x165a215c395111a 0x13543a18b8b0b8e 0xab443c88c90aba))) (q (q (w 0x75439f80170856 0xe5405b8745111a 0x14a612b89328857 0x2ca22e3c5b50c49) (w 0x95c39b85770216 0x2e2c21586f30d8a 0x1cdc5b28665072a 0x10ac37980b70e8a)) (q (w 0xe563a183951716 0xbd417b82b90b01 0x22342ae83948857 0x1aa423983c0872b) (w 0x127433243c1813a 0x110224ec43b088a 0xd9c1e044418892 0x306424e87448783))))) (q (q (q (q (w 0x1cdc1e084c909b2 0xe540ea873f002e 0x18941458bf68783 0x16ac37982ad09d2) (w 0x1cec38480171646 0x1cfc26c86a908e6 0x1892224c17703aa 0x111c0e4873711ba)) (q (w 0xd9c39284490876 0x2dc45284d90992 0x1cfc39d87090782 0xf061ca809d03aa) (w 0x1fac21682230f21 0xefc1fc8b111312 0x60c26481711016 0x229426c8c170f7e))) (q (q (w 0x1cfc39d8709016e 0x5c1ca809d03aa 0x112623980b797b6 0x1aa439284f70782) (w 0x5641cf449d813a 0x3a415341598942 0x5641a087c7041a 0xf0404e844882b3)) (q (w 0x21e44fe81588893 0x67c1ca81f31016 0x75439f851d0a2a 0x11cc5444159802e) (w 0x5642ae86f3013a 0x71422484f50e7a 0x1aa40ea873f0a3a 0x56624e83c1013a)))) (w 0x1fe434084d917d9 0xf0404e84730de6 0x56425487430946 0xcfc1d50e7e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,68915929865478614002499726),(8,1026919682631073939),(10,9335174030109896605774),(11,117660227911766),(12,11677450286),(15,569517707961641409315949715604),(22,909811795714908248),(24,74962256289190918019350625),(27,1572993),(28,4381495706021261461097490666356870),(34,74961887142613322904313953),(38,544755279439118144216222564490),(39,130302598029450),(41,8892326058356624605360),(46,96768768483467),(47,132505043869835),(49,1040428282691068039),(50,8744783628215627874498),(77,516155),(78,1089988769783078998),(80,72846193301955953345216706),(81,1062973769357050028),(82,1049399193229869094),(83,117660630597718),(85,954879131560116373),(91,599227664220138695883504664638),(92,68916704763853643288092819),(96,13557440685),(97,14564319433),(98,968374536943911051),(104,963870386017198219),(106,12416393279),(112,13556752467),(113,103366643654795),(114,139102315061402),(126,9298023790046486437952),(127,599221011918091084777268936729),(128,12885426239),(130,136352395354240),(139,1135020364050055227),(141,8929215034653381017714),(144,11289920815357093109778),(145,23757471843),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,122105197422654854925770786),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(166,869295341987176495),(171,1026934527917342874),(172,8929269084448931971158),(173,118211057238163),(174,1035927981128999046),(175,1035927981531652230),(176,37178933357983199677308966),(177,139102986346675),(183,9003105585495996055699),(188,1094492370080809017),(189,90069474837092275237273644),(192,37783433390982034291654685),(199,837765199746654346),(201,1035942827086372998),(207,73148535446323004470984790),(209,1080969473349263407),(212,34760712756848120325087279),(213,121502545084481),(221,4722911454161839267857),(227,14094516411),(228,8892357580805304238225),(229,139104396001487),(230,851283146058317978),(231,4612231017210392879163),(234,117659958911062),(236,123616834470152191827386402),(237,1139516821147631786),(253,8855504605810728960144),(256,76473745654666872346968258),(257,136355885326525),(259,114363102224523),(261,8486466157489234174016),(265,467997858884264306003884032134),(267,1089971177462849682),(268,1089973376486105234),(275,4464634536725028732953),(276,139104060121269),(286,133056746537130),(287,846779546699489450),(288,68311208714765065155330182),(290,129757540491419),(292,1135024762164027481),(296,1085497268072161425),(300,842270998598623371),(303,8338919224295212269702),(305,842273747377537171),(309,1135039055748030576),(311,864761503374049344),(312,102816753819818),(313,7121285487298574753916),(316,8929156479064548163719),(319,14429921343),(320,118210050777223),(321,1080963977804906559),(322,9298276038911934242894),(323,1116994424628682904),(325,626472924403067048163498541201),(328,121503618965583),(329,549472143847866410),(330,8892204445222357557421),(331,549472143847800858),(332,1139543212043968667),(333,549471593488007194),(337,1135043453794582643),(349,126457662529632),(350,1135033563760001135),(366,1135043461780562040),(368,1085491769037635761),(371,13892763787),(372,139104597016733),(374,932341339932147846),(376,963881383482187891),(380,139104932995265),(385,80273610948675),(394,14499591248083033849922),(406,436896997912944662),(408,1116995522328051832),(409,76472970774312289354465422),(411,105561304449086),(412,118211057508499),(414,13960339631),(417,1035941177416278150),(418,69521130771167260737863874),(419,72846377854976078946623658),(422,1022377595532795942),(424,463901001410535438),(427,9335079434175682986131),(428,864761503373983808),(430,8560262142083443318919),(432,12617998509),(439,495447091603677254),(440,76171218835662160956563612),(441,37480722217142522764345388),(442,941365585442832528),(444,15168282794),(445,1085495068377850032),(449,68915893012529460567990440),(451,1089992070465749194),(452,495439944778072134),(453,120960373448851),(454,495439944778072078),(455,495439944778039310),(456,495439394686681102),(458,1089995918756200534),(461,41875550232383128860478830525384286350),(466,4464621029226963197977),(467,1089975025887764626),(475,8412670175645416308881),(477,1117024664419237999),(479,626462344494121276865508606038),(480,8929188016906860232790),(483,131955422773392),(484,117112015798416),(487,6530642833789474390030),(494,1089988771796639890),(498,7084369463005371957271),(503,9335137994166119268546),(506,16175112400),(508,139104060407989),(509,48384350765126),(510,48384350765078),(511,48384350666774),(512,47834259308566),(513,103915594293390),(515,96218677321870),(516,896316391606640786),(519,932341341542989959),(523,66526963687497),(525,76473745659164423385333874),(526,58639839069354975732777094),(527,7084337940011500634262),(528,96216797241383),(529,9187505488733100589209),(530,1026942225639678146),(531,136354006221005),(533,529877027052443789524046635056),(539,1139547057717338269),(542,1049465170840576134),(544,8412647652698604658845),(550,1135039062661112010),(552,562985691508981786),(553,9335079443521531822237),(555,623996740801408964641623384151),(556,544997684567400496),(557,463918595744325646),(559,941322697374924888),(560,53332488683600),(561,70375254491224),(562,70375254491216),(563,70375254458448),(564,7158160955548516860042),(566,11745411211),(568,1859799),(569,963870387493060671),(570,1022384193340588082),(571,4169450602749730758703),(580,36574175502955780592230438),(584,7896057746692873887830),(587,128106460790951),(590,8929188015257592791126),(595,62128917250065),(604,8486322025257252348046),(605,1080992019110232232),(606,9298239983722609852550),(607,9150666052577034363022),(614,76473708765689471380701358),(619,8855279413732316332144),(623,1089977221353717857),(625,1135039060446134318),(629,1135039063399170220),(636,14462751817976295047214),(638,15168037003),(639,316949526463956654769092149304),(641,120960239394955),(644,4722875446807511826479),(645,1117010361103884343),(646,105559626580056),(655,873798944769237147),(660,544971293200973879),(666,7600923328665922953231),(667,8929066404872709161106),(680,13960339595),(681,1139547061408506029),(682,1117027414004367540),(683,1135041812513849524),(684,576529479498580030),(697,72846267097939447437975686),(698,563016481660272696),(699,544999333096521784),(702,1116998272919207993),(706,842270998598443155),(714,8855486620551492485288),(716,120960708993171),(720,134706416558269),(730,544971292731105297),(733,553996086655246361),(735,1026919683100868776),(737,1085468127255675049),(738,576496490458243089),(739,64682844556658727471996975),(740,16913399937),(742,1085495067035623600),(743,4722659247085148381201),(745,66524816007216),(749,14351864145614343323654),(750,8486466158039661658246),(751,9150548929847785488473),(752,9335137993064728445102),(753,247603725590029681966163705866),(754,9335169527061703000269),(755,3285347),(756,480377259277109102104450097290),(757,1139543212178342076),(760,14942313105852063088706),(761,14315123807345938333762),(762,1035908187906162790),(763,102816082608270),(764,1089951383434608754),(765,73147908139928159322849414),(766,1080944184179867760),(767,1089988771460898955),(768,1116972981198831736),(770,14765482123),(771,33249260347934903160397866),(772,508960089509019662),(773,2040035),(774,1859767),(775,15838961803),(776,1139544312226742453),(779,16175087821),(784,436896998114123801),(788,9335169526511208620205),(794,1080966725309087856),(810,563003284097818672),(816,62128917282895),(819,1085473625686335657),(820,1080990366889271354),(826,131956831281248),(827,851278747542053002),(828,1139534965371388093),(829,837749804301860922),(830,968379483135492160),(831,103366643826845),(832,72846488431803294284234808),(834,932356185352691847),(835,517946396499173398),(836,1116999922856960055),(837,4501523521823851372599),(838,76473524235177996792119450),(839,927820695659610193),(841,1139547061408456877),(844,9335047907877907153050),(845,1135006073687965820),(850,1089987120515678387),(854,8929061900173704495227),(856,1089984372004577358),(878,1035930177131929702),(924,806210858115325990),(937,16712089827),(945,594280738807008908822534692914),(956,837748703783444496),(957,864776349868408896),(958,62128917250127),(959,131956832059503),(960,129755929501835),(961,113813011112078),(962,131956831797359),(963,3800470679781707800623),(964,58639839069354977142194310),(965,113811198754963),(966,1117019161626460249),(967,101716571013289),(969,1080977169931051089),(970,8855473062466563088465),(971,76473450448211047400054960),(972,544971292731129894),(973,14765670607),(974,1933507),(975,68917110623752861074866346),(976,9298248979925070422062),(977,1103515515208040650),(978,544997681681326127),(979,8855301932278463569979),(980,1116977929001156728),(981,7158142929604531273862),(982,105565600006207),(983,102266258858047),(984,74960116115567355575648304),(985,8965991420966902775942),(986,118209782169742),(987,15839543503),(988,4464621033075656671270),(989,129754184671371),(990,139104596893867),(991,139104396050640),(992,139104396001482),(993,851266649557827642),(994,12617998475),(996,6715258910908740976686),(997,9298176929481348169882),(998,576496490458341424),(999,65288783413194361027068039),(1000,105565331505198),(1001,576522881220706321),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,139102985756733),(1006,4464580493529500287001),(1007,1035941176476033082),(1008,1089973374069727248),(1009,1085497268072218825),(1010,851250702679785520),(1011,78621524475950),(1012,8744333213820420489264),(1013,1139536064882999490),(1014,100065960476726),(1015,1802435),(1016,1135032464853033114),(1017,16980418780),(1018,873798944500670602),(1019,819735405792378934),(1020,9150548936445525671993),(1021,9335079437474352136386),(1022,1117010367546597430),(1023,136345884762167),(1024,113811198787734),(1025,4464634536726706446361),(1026,117661636952203),(1027,113811266068650),(1028,563016481593065532),(1029,963869287847886934),(1030,1139516821147631770),(1031,16980418748),(1032,12550586510),(1033,824254399454986286),(1034,864771402401169472),(1035,102816149790886),(1036,96217603424395),(1037,102816082477195),(1038,105565331505215),(1039,8892195431967533416464),(1040,1085473625686343855),(1041,133606502359210),(1042,436897548205604886),(1043,1026931779137937562),(1044,16913465473),(1045,16644964481),(1046,873804443132747949),(1047,136351656714294),(1048,936862533691826311),(1049,927843786075037774),(1050,1040432130981970062),(1051,1134992872366907451),(1052,563013182722416702),(1053,8486340029205837258813),(1054,8929061886975671803965),(1056,927847083804196911),(1057,927847088032440384),(1058,7084333430913241235519),(1060,927821796849270862),(1061,136354877939814),(1062,102816149790859),(1063,8855279413732853203056),(1064,9150670557827942449320),(1065,869295345141883022),(1066,1089997566144110694),(1067,132505715417264),(1068,139102516641946),(1069,69520134529876093897367686),(1070,13557538989),(1071,1080980472493310064),(1072,131955691233424),(1073,12550815914),(1074,7084360467906450227263),(1075,127007553347719),(1076,562985691710423069),(1077,1135039062660997267),(1078,517946946456313882),(1079,4243142982560129671193),(1080,7084382987553988771984),(1081,102816149790862),(1082,1139543212044017839),(1083,1139547611231781052),(1084,7896075762192170156118),(1085,968387732895555719),(1086,73146948904731627220058258),(1087,2064579),(1088,824254950485975175),(1089,4464630027627574779929),(1090,819708464468508697),(1091,7651246166),(1092,1597594),(1093,102816753819802),(1094,16242229475),(1095,4243030392569378160662),(1096,15167873163),(1097,1094477526070542490),(1098,3210012722792375926809),(1099,963870387560865878),(1100,34156212967058508525740046),(1102,16711041110),(1103,8053997654),(1104,7651115062),(1105,53332488683585),(1106,139104396001450),(1107,113809789468807),(1108,118211392782471),(1109,13893181582),(1110,38689795687284129957158959),(1111,133053390217312),(1112,4464503913093844484121),(1113,8486466158035635101830),(1114,1135040162172682445),(1115,5030567478077582940749641472786492),(1116,1135019269840666778),(1117,52896777140706607834316860),(1118,851250702679785528),(1119,797190464721084445),(1120,8338860677503345180810),(1121,1116976274834137143),(1122,8486322025807343861928),(1123,76171218835662161023672476),(1125,819750799357239312),(1126,8855378521515850072206),(1127,14094557338),(1128,563016478237351991),(1129,14765670587),(1130,15167774859),(1131,4722911482202070376473),(1132,1089988771796639886),(1133,8892357580805304344770),(1134,576514084792033297),(1135,517946396499173414),(1136,33249260347934903093248014),(1137,623984044792762612013450477615),(1138,1035941176878686272),(1139,13893157006),(1140,1139544860908855483),(1141,6530723924975274524752),(1142,8892393606303452627088),(1143,1139531665628430507),(1144,139104597450972),(1145,1080959577744744497),(1146,563017031013376062),(1147,8486150854381987700785),(1148,116012101058702),(1149,7084252354570109820987),(1150,114363102478511),(1151,10067533966),(1152,8855301946026721869968),(1153,74962293209726508034818248),(1154,7084401006900703273116),(1155,14094540954),(1156,124258841370826),(1157,113813011087495),(1158,76473487157030168680571050),(1159,73146911988722181250105483),(1160,9335047908427663057074),(1161,1720459),(1162,1802379),(1163,1049399193229639718),(1164,9335169527061702738093),(1165,4464621029226963206169),(1166,13960339654),(1167,113813011087535),(1168,8412557571358597644445),(1169,1035945575999725773),(1171,9150422813659485626426),(1172,16980222106),(1173,576496490391142429),(1174,67624327675960),(1175,133056142303399),(1176,44131105699797614385815567),(1177,544971293200973880),(1178,12617998514),(1179,549501284328677423),(1180,1022428728394137754),(1181,124808664146098),(1182,1085497268139204777),(1183,1135039062660997324),(1185,9335151504963860447420),(1186,436896997308817433),(1187,16175112241),(1188,8486430085806564032559),(1189,139104395796656),(1190,76473487332688697566494834),(1191,139103389212877),(1192,114363102445713),(1193,36574175502958530445189199),(1194,614082944101267448821977694256),(1195,136355885252787),(1196,8892393617298770231439),(1197,4058720588815631785998),(1198,837753101829955608),(1199,136353267327054),(1200,1094477526070411403),(1202,1089973374606598168),(1203,837754752641056826),(1204,1116991675178483841),(1205,9298239980426826743983),(1206,9150670534185087017089),(1207,3800425643785434161174),(1208,576529478290440221),(1209,132506319446221),(1210,74961296887361746305007676),(1211,576522879072960559),(1212,544997684231815238),(1213,436897547668676625),(1214,8892168412026620747834),(1215,113809789468811),(1216,1121528814205984976),(1217,76169411027718040785748122),(1218,544971293200973849),(1219,4464391319254533873686),(1220,1139544861982597307),(1221,13960339591),(1222,1117010367009726510),(1223,1139516821147566234),(1224,95667913965614),(1225,529896371968662119167134515229),(1226,7158129430352400441490),(1227,563003285641371677),(1228,106115422855322),(1229,1085463728806281351),(1230,932341891634380939),(1231,4464548950739855573017),(1232,1080966173405634672),(1233,1090003063702249584),(1234,138552290582606),(1235,4169428084752130891850),(1236,16980394189),(1237,106115354804240),(1238,139104530301141),(1239,133605024907350),(1240,1116992773347090489),(1241,96218878623886),(1242,14765646011),(1243,869297544366366874),(1244,106115422896285),(1245,6309142291667310993422),(1246,3800421136337515962385),(1247,1040445325121503367),(1248,13892698183),(1249,102816284008602),(1250,7158178969948368552070),(1251,16712040618),(1252,6530917578106762289190),(1253,76473745632148872733720770),(1254,68725986951197),(1255,132506721845421),(1256,436884901942657053),(1257,139104395952309),(1258,9335169527061367455956),(1259,103366643605651),(1260,1139540462862213293),(1261,133606166577322),(1262,132506990485703),(1263,132506990485680),(1264,544997683828563985),(1265,8855473083357954695207),(1266,463919145969926223),(1267,4868253717376874633415327058616358),(1269,8929070911221921120426),(1270,9298240001317547622554),(1271,139102986281117),(1272,576514084456497177),(1273,1026935627563204762),(1274,1139544862318100653),(1275,8854982143716417265711),(1276,12550815883),(1277,9298249016216001364175),(1279,8486479672687237652682),(1280,14564368591),(1281,1017924578943811722),(1282,837769594638655542),(1283,74962256289203563610619960),(1284,16443416783),(1285,932341891634348167),(1286,1121523865061097589),(1287,1139547061341593814),(1288,2914864813214439653390),(1290,563016481593212990),(1291,102816485294234),(1292,133604220297363),(1293,5839020054),(1294,594280739692173395134704599054),(1295,1040445326933483655),(1296,66526963761232),(1297,7084369478404239851583),(1298,12483674158),(1299,139100771664029),(1300,1085473624813813926),(1301,927841586246377526),(1302,132502896590993),(1303,103366643802266),(1304,74961001559291693955293276),(1305,8892380109248801398926),(1306,72846193220876314833387662),(1307,10268860558),(1308,8486322025257252274310),(1309,76171477310785256680177726),(1310,896312544523829383),(1311,14765605011),(1312,1085463728604979342),(1313,114363102445743),(1314,9150548933144977547322),(1315,698125016411553834),(1316,576514084523597841),(1317,1094478076094881962),(1318,842273196279382070),(1319,102816284008595),(1320,15502876726),(1321,644075225155715142),(1322,932341891634348177),(1323,109413622153383),(1324,1049465169229701254),(1325,1040428282691272873),(1326,103366643761299),(1327,9298194954321929101383),(1328,1139543210836074669),(1329,9335079437474217869466),(1330,1085481323207401670),(1331,1103514961828012178),(1332,873796744135172234),(1333,1085493417230188590),(1334,1135039062660710570),(1335,1139543212379472041),(1336,9298023808193931870364),(1337,932341341543014539),(1338,6899906535768877908119),(1339,873796744135131270),(1340,8412647653798116016270),(1341,8929066404873044705419),(1342,7158124910807975280774),(1343,13893132463),(1344,8892127876879786115216),(1345,9150675058121249792105),(1346,4722659249284171669521),(1347,73147133372170714242826386),(1349,15168299178),(1351,8855432564711244300430),(1352,4058752127206894788655),(1353,396364600662482969),(1355,14161174670),(1356,16980197533),(1357,1089992620221554834),(1358,1035927976296177703),(1359,10335993871),(1360,16175112368),(1361,4722659250934311673873),(1362,1049465171377447046),(1363,1121528814205796553),(1365,8117513208832459399238),(1366,914291202865094670),(1367,3210012722242284470297),(1368,508966138500882511),(1369,132506319298733),(1371,12617998506),(1372,8929021365024385925136),(1373,1089970077414260850),(1374,8412584591307564245127),(1375,139104396050608),(1376,8412526042313250930856),(1377,7158178967197911695494),(1378,9187505475537685807239),(1379,3800425643785434095641),(1380,7158183480145401471146),(1382,139103388950701),(1383,9335169527061367193780),(1384,864790096045736000),(1385,7158178970498392998043),(1386,864787345521631296),(1387,102814606057614),(1389,842273747041968275),(1390,864793943195304000),(1391,96217603424391),(1392,111063292403859),(1393,644071377401937999),(1394,1117024663345430617),(1395,842269349196808334),(1397,8486466149785069477952),(1398,75264044855604722401665196),(1399,8486335539904828006570),(1400,124258371461295),(1402,62266099870727869073277062),(1403,510089935692546072168654520454),(1404,100067235856447),(1405,3579064714900315496473),(1406,436896997308571670),(1407,9003105606939358675099),(1408,96768768532615),(1409,9335115476166841483452),(1410,132506319184045),(1411,14765236363),(1413,76169411027715291604025498),(1414,1139516821147680944),(1415,1121528814205984944),(1416,1139547610761617589),(1417,9335174003719671251113),(1418,436884902144081976),(1419,139104597450940),(1421,1121528813870096557),(1422,8597218666330316988586),(1423,13960339598),(1424,783709904019308590),(1425,1139543211641413819),(1426,1117024664621293736),(1427,74959009283906837427200087),(1428,117657945710681),(1429,136349643120727),(1430,68723839295536),(1431,1116994970424639603),(1432,73145768047365541881192528),(1433,106663836344454),(1434,136353804386393),(1435,7896134288640320413774),(1436,121504625598544),(1437,1089954680358510679),(1438,1139516820946280621),(1439,128104850071694),(1440,118207835955342),(1441,38689795687284129957158929),(1442,614092315121309639130113237186),(1443,103366643802251),(1444,3800466176732373311510),(1445,58639839069350577686372486),(1446,963875885588070463),(1447,14094123101),(1448,134702725243055),(1449,4169432588351288246319),(1451,62126769504303),(1452,9298248946935963017264),(1453,4612235521360111566877),(1454,8929007820690332065848),(1455,8929151935878408183896),(1456,73145767984299750646571056),(1457,15235178663),(1459,1026934527514329230),(1460,74960522106096258035064984),(1461,563003285641355293),(1462,1139516820879220912),(1463,626466575771387920914379538600),(1464,9298086833846011830353),(1465,76169927396920719559073873),(1466,8412584591307564245134),(1467,36573806464478319221088278),(1468,4612231017210392829981),(1469,828762948696924295),(1470,1117025760978100344),(1471,9150675049329988690009),(1472,1116991675178483832),(1473,1035945575932084363),(1474,8412647649397385052299),(1475,896269658066968598),(1476,15839084683),(1478,10335928343),(1479,74960337634145321691955320),(1480,124806650757288),(1481,8412557571359201657000),(1482,1026919682631073959),(1483,1135041812513841332),(1484,1080969475363045439),(1485,103366643802269),(1486,9150404784419448447030),(1487,1121502422705234089),(1488,873801694353686703),(1489,9335169500120043937965),(1490,14765605051),(1491,103366643826863),(1492,14765645971),(1493,842269348727021703),(1494,599225244007009944127626666026),(1495,1135039062660751530),(1496,1040437629345456297),(1497,8486466158589753508040),(1498,1035945575999725768),(1499,1139513522210095258),(1500,12549857323),(1501,37783433413509929845137437),(1502,100067236323391),(1503,1117010367815032890),(1504,1026919682631098536),(1505,927840490828922958),(1506,792729753094529159),(1508,119305602342992),(1509,102266795712559),(1510,553978492321456153),(1511,126457662529583),(1512,8929151952371149299727),(1513,73147908135406415270502539),(1514,98967590600800),(1515,576527830096527407),(1516,1035926881885814886),(1517,70376932360254),(1518,549472143847866394),(1519,6309281903255759478822),(1520,36573806464468972835561497),(1521,15053056634984634048550),(1522,1089973374942273659),(1523,4058531420036948869134),(1524,1139543762806513837),(1525,576527827814826031),(1526,623994927707701334441653354552),(1527,932345739992227975),(1529,1089955232597753970),(1530,4929155430059324588629905216356412),(1532,576496490391207965),(1533,68723839295544),(1534,8892294512816187367510),(1535,576527830096666686),(1536,16174915754),(1537,70376932360251),(1539,8966081495708430155833),(1540,139104395952316),(1542,73147612721771263569043518),(1543,68727060938811),(1545,1089933789570408527),(1546,4722929494949835956253),(1547,139104395854000),(1549,508942496181977136),(1550,941365585442832527),(1551,544997681681260569),(1552,70376462598203),(1553,4722875425365692997649),(1554,1139543209292464297),(1555,132506319282349),(1556,8412733224940352323723),(1557,67077793128495),(1558,4501523500931586908202),(1559,75263602025642968384438417),(1560,626470506071704371203474423965),(1561,8892357563211104788625),(1562,5276264235127957438502),(1563,614087779804550414239657631808),(1564,131955220668463),(1566,9150404794861318774800),(1567,105564793995327),(1568,7158178965549248233606),(1570,6309281904905026920462),(1571,37783470306985980824371256),(1572,1089988770118361227),(1573,4612122915424226746393),(1574,1103507265045233832),(1575,1135039059975954544),(1576,133605428469947),(1577,68915671611061580860604555),(1578,4464580493531110973495),(1580,9150512902143969075257),(1581,869297544769216688),(1582,1139514620849135674),(1583,576496490458251311),(1584,1080962878159519856),(1586,864793391291850816),(1587,1026919682966642856),(1588,9335169527061702779053),(1589,4464575989931483717654),(1590,1139535513248047272),(1593,1080963428250927248),(1594,138554706968699),(1596,1139543212379611305),(1597,8855473044873370263623),(1598,9150512885652569923662),(1599,9150422813660022513722),(1601,76472970675220451356410024),(1602,9187505471138766872729),(1603,9298275991627162722397),(1604,616566986052641299475461693634),(1605,9298122867041077305433),(1606,8929070911222122463402),(1607,9335137993064527020204),(1608,9150454359204419666040),(1609,1035952173472145547),(1610,8929151952371149709393),(1611,124258707005615),(1613,8929093430319905046642),(1615,124258371461259),(1616,1017927327722881162),(1617,9298240007367478976682),(1618,1089988770051088470),(1619,995407130697097386),(1621,9297969755651815989363),(1624,1067478468093370536),(1625,42041723991981413877386693469749477544),(1626,9298028311794029068460),(1627,8855401009271242760281),(1628,7158178974346951868550),(1629,7896044216647773003834),(1630,9150512881256066572303),(1633,963872582959571002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a43a184a317d9 0x12b443c8301049a 0x5c0ea873f02b2 0x75439f851b09b2) (w 0x143c3db44498782 0x12740ac819f0892 0x5660ea873f072a 0x67e60b89c91149)) (q (w 0x56439e84f5016d 0x27435484730782 0x2de2e58736813b 0xbe43a185d10e6d) (w 0x75439f80b70e8a 0xc0204ec09d006e 0x7cc00b82c5184a 0x56640581d50e7e))) (q (q (w 0x139c0f7856310a1 0x1cfc17c809d026a 0x13644c4439583aa 0x1cfc1ca81590a92) (w 0x56600b809d03aa 0x1c242a48bfd1741 0x1cfc00b809d162e 0x2fd404e439583aa)) (q (w 0x5643798b4d006e 0x171a1cac395055a 0x1cec38486810392 0x7140e4851c8783) (w 0x12d42da82f70c4a 0xf0427284498652 0x15142a387430ff2 0x1cfc39d86c50e12)))) (q (q (q (w 0x2d3401b809d03aa 0xe5435481590de6 0x1cec3848448893b 0x1aa42d385a906fe) (w 0x227c12b85a9088e 0x2d3437988bd0a42 0x1cfc04e8159006e 0x127460386c503aa)) (q (w 0xe540ac809d1016 0xdfc09b83be86ff 0xf021bfc39502b2 0x151c35487430ff2) (w 0x139c4fa829510ee 0x1b14384837f059a 0x5c04e81d50e7e 0x5643798b4d006e))) (q (q (w 0x2dc25988b682b3 0x75439f81590e8a 0x179c2f742958de6 0x121c04681210246) (w 0x2360a282350472 0x199437988690e89 0x27414a81790922 0x486156801702b2)) (q (w 0x44c39b8b3512e1 0x12cc0ac8745016e 0xb0c33281d50e7e 0x48600b812110f2) (w 0x1cdc3a1850b0fb9 0x21e408984b30c8a 0x5c3628121169a 0x48625181d50e7e))))) (q (q (q (q (w 0x2e820bcc9930cc9 0x1c245a6847303d6 0x48400b81d50e7e 0x2cd44b88664846b) (w 0x2dc089810f0e6e 0x5e211cc1590e8a 0x1d1400b82a701ba 0x5e611a812102b2)) (q (w 0x5e410783611015 0x1d0c0908017013a 0x2b2211cc23902f3 0x48400b8709112e) (w 0x2dc27a8bda852b 0x1aa411a81590e8a 0x1cfc256873d052a 0x23214ac23903aa))) (q (q (w 0x2e843548975056e 0x1bcc3fc82950b72 0x12b40b9873d0602 0xa2436287090472) (w 0x5643a2809d0a42 0x128c00b81d50e7e 0x272046c2350242 0x23604681738ab6)) (q (w 0x8e65fe820f174d 0x26bc14ac4f50c0d 0x202c10782a502ee 0x274362817903de) (w 0x48400b81d50e7e 0x2340b881c5046a 0x7ac4aa412182e6 0x7140b981210032)))) (q (q (q (w 0x1d1405b8235011a 0x2360ea873f02b2 0x5643a280b70fc9 0x7ac3798b4d038a) (w 0x1cfc11c81d50e7e 0x48600b809d03aa 0xa940bb8295110d 0x7bc43c880b041e)) (q (w 0x27429086c503e6 0x71400b81d50e7e 0x5ce09086a908e6 0x11cc0b9842b0de5) (w 0x2dc36281c50242 0x10aa090c1590e8a 0x5643a282eb016e 0x6ac62841738d8a))) (q (q (w 0x14741d181c90e6e 0x5e6312873b0e12 0x1cfc00b817303a2 0x484046809d03aa) (w 0x2cd456287b282e7 0xb0c08c80e30602 0x119423384450cca 0x14741d1851709ba)) (q (w 0x1c240b986f30e6e 0x1d1405b809d0e76 0x5c0ea873f02b2 0x5e2071c121011a) (w 0x39c4db86f30b8a 0x11942c984450cca 0x2745ed851d0746 0x1cfc0ac8745016e)))))) (q (q (q (q (q (w 0x484046801703aa 0x1cdc36284f505d6 0x1484443408d81c6 0x2352046c09d011a) (w 0x2b4c4e187b30a72 0x6240de81bf0046 0x1aa40908709013a 0x2b0200bc017011a)) (q (w 0xd12046c2cb058e 0x11e418989030982 0x85a04ec4710c16 0x29da05bc3d907ae) (w 0x38e2fb89c3004e 0x25c2073c4c511d9 0xbe436941198b96 0x4862e5882f0d9a))) (q (q (w 0x5664428463094e 0x3340648a7b0fed 0x158c25c41738aca 0x239a0bcc18714f6) (w 0x1e40d5c8010052 0x144c59f8b2483ab 0x1af211ac55d0942 0x8c211cc0371256)) (q (w 0x2364054852f0a76 0xbfc54788610862 0x7ac17e8113157a 0x196419f80870472) (w 0xd9c06f88e7163e 0x7042fb81c50d76 0x1e40ea80050d92 0x2a401588e68153)))) (q (q (q (w 0x127c0e140a980f2 0x1e447380791472 0x3ac3fb41d58152 0x2a605481d50316) (w 0x2d9a0eac03708cd 0x1e436086c90152 0x8e62498aa48153 0x1b2c15bc4f317b5)) (q (w 0xd865b181bc868b 0x48601b85d50241 0x10e421a83e711b1 0x1aec1af805101e2) (w 0x1484610838908b6 0xeac19784f307ee 0x1b2c31c81110c36 0x2a43618a51110a))) (q (q (w 0x27521bfc6c70242 0x2924361439589b2 0xdfc36381210152 0xefe5fc865886ff) (w 0x3c44088a7b01c5 0x1af42be83be8783 0xefc2ae8344877f 0xf0435d87ad0b1a)) (q (w 0x44408a8067021a 0x1b0c360837f0c36 0x148436381210152 0x13cc0908c20868b) (w 0x1b2c36387ed06ff 0x42405486c30ad2 0x1cc1a28017019a 0xf061d58a20877f))))) (q (q (q (q (w 0x1f24232843b0b31 0x29ec0b987f70212 0xefc1bf86bb149a 0xd1400b85690d96) (w 0x2a436181a70a42 0x245a0b9c6c70242 0x7b40e0851d0286 0xeac1d4861b0d9a)) (q (w 0x1b1c0d383a30f92 0x158c365832f09e6 0x228405486c30d9e 0x48423340a982e6) (w 0x15942ad87fd0d8e 0x2a605481730d9e 0x213a090cc730601 0x54438b878914ba))) (q (q (w 0x5cc0c384d682e7 0x54438b878902e7 0xb241668c60868b 0x29b21a2c147068a) (w 0x2e4c30689c3053e 0x51e1a281470eb2 0x8f214fc1510c69 0x6840cc829f1126)) (q (w 0x1e220a3c153028e 0x8f60a381510e2e 0x54411e814702e5 0x70c01e8bd2828f) (w 0x2c0a385670ada 0x6746304173830e 0x8f611281bd0f1e 0x41211fc23f0495)))) (q (q (q (w 0x1cc2fb429f8ac2 0x5cc10885fd028e 0x92c11e823e82e7 0x51e0c4814702e6) (w 0x70c440803d0bf9 0x5444274173828e 0x51c56d82ab02e6 0x70c03685e882e7)) (q (w 0x51c38b81730486 0x95c36a41478312 0x243c4fc41738dd2 0xa9c1018432847b) (w 0x80e2ad85310a5e 0x8fe09a84e710a1 0x296a121c33b0941 0x1054549433b83ce))) (q (q (w 0x262426181da868b 0x521bfc52d0a72 0x113c1ca43bf87de 0xf9e26d8c8887af) (w 0x1d32215c41108c5 0x1dca224c44f16c2 0x134a239c2570aba 0xbda243c36b0316)) (q (w 0x2824478447388e6 0x12461dc88db0fd6 0x140c0128a3f025d 0x9648e8b1f06ce) (w 0x1db2249c3671851 0x1d9c44684ed114a 0x7bc0f98aba893b 0x1c6c4948328893f))))))) (q (q (q (q (q (q (w 0x43464a44a98eba 0x1c6c63a8441096b 0x2cec23344418eba 0x1d042d884410216) (w 0x1df2220c4a90e9a 0x114c21944a98822 0x13225cc71b0eba 0xb3c51385ad0336)) (q (w 0x16b4270804c8337 0x1cc0a481c28983 0x130e26289770d6a 0x130c4e58b7f0ef9) (w 0xb5c16c86fd0d5a 0x1cc426082ad05aa 0x66c47883670eda 0x1d341f585b10bf2))) (q (q (w 0xfa454c832306ae 0x1d7422984b90882 0x289c5f2419b8e36 0x11e54c819b008e) (w 0x1402017c02f01ad 0x13543b68c131506 0x15a42af89d507ae 0x1cc422785b90b62)) (q (w 0x37c07283d106ce 0x2dfc233419b9532 0x4344ad862e85b3 0x16e446c80510e9a) (w 0x394023831f0e62 0x2a641af83670336 0x66e1978aaa808f 0x305a023c0df008d)))) (q (q (q (w 0xea437289d312fa 0xf5e1d1844f115e 0xf5c3f083ab115d 0x26a4238838687af) (w 0x16a21f5c32306ca 0x1b6c504802518ba 0xfac19483a307ae 0xf5e22787ef0dc2)) (q (w 0x282421a80f70b51 0x1b841f5832906ce 0xf0a220c44f0fde 0x110422783eb11e2) (w 0xfa407b84328973 0xfac19484b90983 0x17ac22787ef0dc2 0x113c37083eb0786))) (q (q (w 0x5c43df44418882 0x113c26044b9982e 0x13043f485a48983 0x1b9422785b90b62) (w 0x130662e81c50972 0x62261c8ad0031 0x19ec2628977178a 0x10d41f483d50b4a)) (q (w 0x1b9426080f701ca 0xab43e18c5d0972 0xca42c785bd0b62 0x113c3f786e107d6) (w 0x11c2c6844107ae 0xf5c06f885887af 0x113c3f783eb0652 0xf5e023858d0dc2))))) (q (q (q (q (w 0xf7404c809301ad 0xd4211827d0abe 0x275401ac31f063a 0xf72220c31f0dc2) (w 0x25121eec31f0abe 0x1aec45784c1865e 0x32942ae85610dc6 0xc7c4ea83dd07b2)) (q (w 0x259421a83670db6 0x317406f80e50882 0x1fbc023858d07ae 0x37c02643dd889e) (w 0x113c1ee85aa809b 0x27bc18e804c87bb 0x8bc1ee859f089e 0x8be1eb831f0aaa))) (q (q (w 0xc7c1b3855f070d 0x13405580e48883 0xc7c4f7831d01be 0xf742cf844f07ae) (w 0x3292026c22f0a9a 0x15742af86e30336 0x1b6c1d4804d006a 0x153435688af0882)) (q (w 0x1b843f785b9045e 0x1b9422783d713de 0x11c2c683dd09b2 0x2d0c3f0404d85d2) (w 0x16e42d8840700ce 0x2ac23b80188157 0x1f0c62e88af0752 0xd9c26286db009a)))) (q (q (q (w 0x135426c86e51532 0x16f4023858d07ba 0x53453340478b1e 0x5942fb404d9312) (w 0x1b3a055c189037e 0x26fc2fc40e58e72 0x1364639821682cb 0x19fa026c04d029a)) (q (w 0x148c46b414d859e 0x16c417b419b8b62 0x1094029422f8b7a 0xba60f085be80a7) (w 0xf5e10485c3037a 0xf761878311038d 0x184a220c78517b5 0x162432744778826))) (q (q (w 0xb9408044d78ca6 0x136e01b8bdb05cb 0x1ad2272ccb70e95 0x13a63b686fd126e) (w 0x142e3b881d30e01 0x148e3c9868f0e95 0x1daa297c1890995 0x2692298c6e30b16)) (q (w 0x2f022a3c95f05f2 0x2a3a2c0c1671116 0xac0e0811503d6 0x10c407780eb0cf6) (w 0x247c04d8439038e 0x32ec57d459380f2 0x5c08986df0c76 0x29e4077867b067e)))))) (q (q (q (q (q (w 0x404119809b0dc2 0x20022d6c32b05c6 0x16b407881130812 0x29fc1198593152e) (w 0x1e41718101123e 0x5f457683008813 0x14720bec1bf0706 0xd9c2044497892e)) (q (w 0x2dac0648b368813 0x52439a88491022 0x5f442681c11626 0x5f604d86db0e56) (w 0x27b22c9c189156d 0x5f416281030c16 0x198c08987051742 0x1b6c0c48727021e))) (q (q (w 0xbf42c9417d8136 0x1b6c171810102fa 0xafc2c9417d8136 0x1c145d8882d1786) (w 0x119a2d6c09b0db6 0x16dc3c9817d18fa 0x4040898727022a 0x11541c5417d85c6)) (q (w 0x270c1e4837d013e 0x40c28e85171092 0x6fc58e82c50046 0x6242d68ba1037a) (w 0x43c0be81eb109a 0x102438286db022a 0xb8c08082330136 0x28424c809c82fb)))) (q (q (q (w 0xc8c4b98363076a 0x25c432b409d863a 0xb8c08086ab021e 0x89a050c5b705d6) (w 0x157c35b825b0f42 0x8cc5de86370aca 0x28435c43b585d6 0xed400b841305d6)) (q (w 0x8cc3558bbd0c6e 0x96c11340a185d6 0xbe458b86b70a82 0x2ef431b80a1058a) (w 0xb8c08082330d56 0x28604d82eb0d3e 0x1f4c113c43b1369 0x18642db80a10d66))) (q (q (w 0x26c34f86ab022a 0x1a9c17582e30202 0xa7a050c2eb02fa 0x26c4c8417d8b6e) (w 0x1ed406585fa876b 0x14842ff44098212 0x204c067809b0d3e 0x258435a45ad8d3a)) (q (w 0x26c34f88130b5a 0x15ac02245ad8d3a 0x1d461f85610d6e 0x1a742db85ad0212) (w 0x1a7435383b502fa 0x44c17243b58142 0x5f60be82e48b5b 0x45430d822702b1))))) (q (q (q (q (w 0x1aec36385ad0c72 0x5f436182e50136 0x2a20acc0a1076a 0x22ca050c1590142) (w 0x33c0658187106a 0x1e453f80a108d2 0xda4234417d82b2 0x247a113c07914fe)) (q (w 0x29c65d8227170e 0x33c05e817d0dbe 0x564050809b015e 0x4dc28881fc82fb) (w 0x2c7c1b382190992 0x5445bd81c11366 0x18343748045000a 0x3542b585670ac2))) (q (q (w 0x86603c85b70136 0x200410c80df0239 0x2dea10cc09b0dbe 0x54420780d50542) (w 0x3a406e8a7d023a 0x5f440082191036 0x56403c8a7f0142 0x35605085b7053e)) (q (w 0x54c10380870381 0x33c23488b3106a 0x37603c8a7f0196 0x7020bec0870679) (w 0x374400817d0a3e 0x56453f807901aa 0x204436d40d58142 0x1f9a06ec0d50136)))) (q (q (q (w 0x15ac2b08733008a 0x69c2db80dd00e6 0x376050815901aa 0x32c063846d1091) (w 0x3540ac80a101ba 0x2124076818714ea 0x1b6c06e80cb018e 0x26c0ac80a101aa)) (q (w 0x76c65381628143 0x2845ed40d5858a 0xa7c2b0882a81bb 0x58e414829e82b3) (w 0x1744318417d8ac2 0x183426642078c4e 0x5f410cc2f90ace 0x151c14f422782b2))) (q (q (w 0x159c634429f82b2 0x9a40828ac11052 0x7ac550826504da 0x5f459e8b6e84cb) (w 0x5f60f582651542 0x41441484d912b1 0x214c2b38561111a 0x5f60f5856b02fa)) (q (w 0xa7a132c4d906e1 0x5f60ac822702fa 0x199c407888d1965 0x58c162856b17d2) (w 0x159c2b0815902fa 0x5f6208846682b3 0x270a113cc1f0e65 0xf6405c426d81e2)))))))) (q (q (q (q (q (q (q (w 0xa7e09d890c8173 0x298a19ec2cd1575 0x14721b8c31f07a2 0x10a420543b58966) (w 0x1cc065810887a3 0x4222d6c0f10a3f 0x11f465845c593ae 0x179e20885768b8f)) (q (w 0x5226fc4df006d 0x151c01b401585f2 0x179622585e48a8f 0xa522f4c5d712ed) (w 0x17543e9429585d6 0x17ee4bd80a08bdf 0x1ee2303c4f51521 0x1744022461389da))) (q (q (w 0x175e2eb8c14808b 0xdc2029caa100a5 0xfd44814371864e 0x19163bf8a1c8c4b) (w 0x282332c80f1605 0x25bc050467f9692 0x1a5e5bb80a08d03 0x238234ec9a91169)) (q (w 0xdc61b469f89ea 0x360a0800c8d4f 0xefa08fc11f0bc5 0x4e401a414185f2) (w 0x276192809c806b 0x8f2192c0ed18a5 0x176427f423d8016 0x13fe08089e6877f)))) (q (q (q (w 0x1766177803705e9 0x1a7a022c5710089 0x3c249457185d6 0xd618b80348927) (w 0x13fa192c06d0649 0x6243e544ff89ee 0x14fe101853e8bc7 0x2bfa34fc0bb15bd)) (q (w 0xb1415388e906fe 0xb341648b9086ff 0x1e0c032839c8d67 0x1b163338bd480cb) (w 0xf22384c0d9052d 0x159c2aa8853010a 0x2f544788219182e 0xb4416282d305fa))) (q (q (w 0xe1441585d11812 0x1ce60b1810502b2 0x12e44a58c1d0991 0x214c58682d504ca) (w 0x2db456082690cce 0xe140f586290c1a 0x5660b1856b02b2 0x9960b187610432)) (q (w 0x159c5db888d0531 0x199c5d18b811726 0x58c2b58265058a 0x20ac08242658ec2) (w 0x862132c26504d3 0x1d1c0ac81630512 0x9a408282650ba2 0x136444682448533))))) (q (q (q (q (w 0x1b7c1048bb70ace 0x15ac0b187390532 0x9a413281050ba2 0xb145d186c48533) (w 0x9a408285d102c6 0x56410c829904ca 0x4140b185d10e8e 0x320a082c26504d2)) (q (w 0x18b20acc2c5101e 0x1584082416380aa 0x119c47a8c8a820b 0x1d442c586de8433) (w 0x119c5b9846284cb 0x75608281d484d3 0x1ba214ccbaf037d 0x231216ac63b04c2))) (q (q (w 0x5cc35d466782fe 0x1bec12b876e82e7 0x1df43b746c58d9a 0x1a3a39cc7330e9e) (w 0x190a39dc38d0c12 0x1baa113c72f044e 0x1d0e41b865b0572 0x1da2174c1e705d1)) (q (w 0x5ba3c8c73309e6 0x10e20b7c0f3042a 0x134a10ac4351536 0x1dea3d0c4c90b8e) (w 0x40419b477b81de 0xe7441888f8866f 0x10ec1ac439d80f2 0xdc58f879b0746)))) (q (q (q (w 0x6ac3eb435980f2 0x6ae1ac8079152e 0x5b40568bc9003d 0xdc43081fd026e) (w 0x223200fc6f50746 0x144446d84c907a6 0x26cc043811d003e 0xcfc1a0802b0382)) (q (w 0x10bc1ce87830742 0x3ac06f877b06b2 0x7e03c86f70dde 0x1bbc00f8b850355) (w 0x1be200fc0790dee 0x145a0b6c6fb09da 0x8d20d5c807098a 0x132a0d9c4c70366))) (q (q (w 0x14440d981c30936 0x290c519891f0356 0xe4c17041ab80f2 0x8d663d872e8367) (w 0x108c1ff80b112c9 0x9ec16d42e1881a 0x1b3a19fc2250d5a 0xb821acc6bb0b1a)) (q (w 0xc3c1ac860b0d3a 0x5c1b386b1065e 0x157442a85610abe 0x4e409e86ac8727) (w 0x1b64170439d827e 0x182c1ce83590d3a 0x15842af8017065e 0xb82217c55d10aa)))))) (q (q (q (q (q (w 0xcbc217858d0e36 0x163436c842485c3 0x28044ff841b070e 0xe4c2af855d18ea) (w 0xb843584393873a 0x21541ac80170726 0x1584305855f0d3a 0x11a170c39d0aba)) (q (w 0xe4e63a844f160e 0x106e63a844b07d5 0x10be36c858d0e35 0xd3c330891d0d61) (w 0x16ec4b2435586aa 0x268c1aa858704ee 0x16a44a18b170876 0xb842a6842f073a))) (q (q (w 0x9de63a855f194a 0x1ac400a83670b29 0x157409b82e118ea 0x806258820086ab) (w 0x48c30181d905e9 0x16e42de85b1090a 0x1a543ad86fd065e 0x100429284848247)) (q (w 0x25144b280d7015e 0x268c25d835b0246 0x128c1aa832f0402 0xb4411582250b0e) (w 0xe742dc8277055a 0x153410d8137085e 0xb8463a856106b2 0x32942ae88550c16)))) (q (q (q (w 0x3282091c8af0abe 0xf0c1e58c9314aa 0x9455886b08403 0x5c4305855f0402) (w 0x1384356855d02d6 0x31d43f589cb09aa 0x48c217841b073a 0x9645784a31346)) (q (w 0x13842bd87bd0995 0x12bc25b888d0d5a 0x960918c75004a 0x1ac44d18291115d) (w 0x1ab427081990b56 0x32820b8cc750246 0x6140bf81710ea6 0x22ba0b8c1230d5a))) (q (q (w 0xd9c358835f134e 0x1b542c686fc830b 0x13840b889c68403 0x5c60918c750d5a) (w 0x4d419f857f0b51 0x8960b88c750726 0x22bc2af85bb1949 0x9f44b282250876)) (q (w 0x614264417182e2 0xe1a112cc750b3a 0x21546528225030a 0x1574305855f0a96) (w 0x268c01281710b0e 0x16aa012c2e118ea 0xe8c45789051672 0x13644e58aa713be))))) (q (q (q (q (w 0xe4c091802505f2 0x31d41ce841b085e 0x281436940258b62 0x29c08280168247) (w 0x5c622782da814f 0x616329858b0c75 0x89637d83a90de1 0x2c7a08bc1170db5)) (q (w 0x79c1da42778746 0x18742c5863284fb 0x962ad80248523 0xb86397845b0ec9) (w 0x29a19fc52308cd 0x23da1aac4110aca 0x13b43aa435b89da 0xf0e2798642876b))) (q (q (w 0x2d5a200c1e714dd 0xc8c1f3445b8afa 0xd261a4837287cf 0xca21b9c5e507dd) (w 0x7e2061ca010186 0x233a242cc170972 0x1bc440a83db01d6 0x82c26c8250895f)) (q (w 0xe1430483910df6 0xdc46e861e8977 0x14fa292c6f50876 0x12ea2a5c7b31276) (w 0x162c38087eb0aca 0x10e41af854b0daa 0x16c3eb877b07b6 0x1bdc2dc852500c2)))) (q (q (q (w 0x12ee37a80510dde 0x1442b18aeb0721 0x2392292c35f095e 0x12bc1c285250ac6) (w 0x159c2b886bc8a4b 0x6402884d302ee 0x158c37c810115aa 0x1496292843907b6)) (q (w 0x1be42b387870d79 0x205408080730032 0x1494235846f000a 0x210c19b454b8de6) (w 0x12bc3bd8073070a 0x149623785248b2b 0x14942cec8e5066d 0x149625783850b2a))) (q (q (w 0x12bc02084bb0869 0x10ca2cac5650a4a 0x16543eb83db0976 0x159429284af0a96) (w 0x1ecc4e144af8206 0x1be427a83368977 0x51427a848a866f 0xcde2b483368a4b)) (q (w 0x1c040cf877d0df5 0x40419b85890dea 0x13d42b286fd08e2 0x1af42b486f9028a) (w 0x20420cfc6f10ada 0x6c42a5c0510cfa 0x132c0d8c177031a 0x40401b850109aa))))))) (q (q (q (q (q (q (w 0x1be40a284f508e2 0x8042b686bd0ad2 0x6c445245018aca 0x11c408085010df6) (w 0x15a437c814509ea 0x67c1d1856d0d7a 0x1bf42c487010402 0x152c508419f8aca)) (q (w 0x2afc0bb818d038a 0x128c25286fb114a 0x16241008701033e 0x157c37f84710202) (w 0x159437e85690df2 0x3c45b3419f8de2 0x9ba0d8c6ef0dee 0xe5c205843b081a))) (q (q (w 0x2b740ad83d90716 0x1bc03a88150cfa 0x56e1c280370362 0x44431e84190de9) (w 0x1bfc27f8337033e 0x15a437c81450abe 0x67e378856d0d7a 0xca41ca89dd07a1)) (q (w 0x13240c683710cfa 0xfbc45284d901e2 0x157c37786f7099a 0x11c430b81a70aca) (w 0xcdc2c48701033e 0x1b520cfc5650dfa 0x13d40cf815b1842 0x1bf42b486f9006e)))) (q (q (q (w 0xafc525415b8aca 0xdc0be86fe833f 0x9be20c84668363 0x288219bc4191441) (w 0x32c45343718822 0xe5e06c8b66872b 0x1d221cac0f10729 0x5f639e876902fa)) (q (w 0x319c5c982670495 0xf460e98b5284cf 0x22bc2b08b7f03a9 0x7561d185670ada) (w 0x35e06b81370159 0x7561ca81d51315 0x1d321cac56d0bfd 0x15ac02287510b12))) (q (q (w 0x183426485a305ba 0x222421a841d0ac2 0x159c0ea8367072a 0x117c48e439581e2) (w 0x1142b4833516fe 0x28fc21d87eb115e 0x2df42178367024e 0x41401b8c75073a)) (q (w 0x159c1ca802503aa 0x134c2b5888c83ab 0x7560ea856706ce 0x22ac01e85690429) (w 0x268a1f7c3690016 0x124441a84d50986 0x10c01e860f0746 0xfbc3f584350a06))))) (q (q (q (q (w 0xe741008493111a 0xdc1c280a118ea 0x3c1ca85b9020a 0x10e2b381d506d2) (w 0x233a0eac36b0f01 0x216a04ac099012a 0x136a100c00300e2 0x13dc26d43959872)) (q (w 0xfbe09b8900873b 0x740b4804502b9 0x57665184ca803b 0x2d2c19281870399) (w 0x17dc039812882d3 0x61e4e1826308da 0xe0a0e6cbcb1449 0x67c446426385fa))) (q (q (w 0x21cc0f58b750532 0x2c434042998312 0x191c458874e88bf 0x23743a644c38d8e) (w 0x13fe2d881150c5e 0x13fc222810f0cdd 0x3c43f844ff8eea 0x1d7463a84ff0e62)) (q (w 0x2b3c111891089ff 0x136416289891646 0x21440428b3e8a03 0x7ac4768c17157e) (w 0xdb41b38501031e 0x154c26c88a50992 0x185c2b4855f09fe 0x25aa27fc74d08e2)))) (q (q (q (w 0x14060c4815d175e 0x140e0aa80730385 0xaa428180ed0255 0x6245d88c9b14ba) (w 0x17e22a5c501111a 0x2004606459581d2 0x29a407145ff806e 0x28bc10f83250bfe)) (q (w 0x38e38d875d1386 0x1bf417184090d9d 0x16f44e184e88813 0x26c37384fb0b82) (w 0xbac4e184e289d3 0x13ec27481050d9e 0x1ad2274c09b0dce 0xb142ffc2e51386))) (q (q (w 0x26c37382a709d2 0x1e24039840889d3 0xb9417186b50d9e 0x26c373871b0dfa) (w 0x62417586b48c07 0xa7430181050d9e 0x180e274809b0dce 0x183e039806d0bf1)) (q (w 0x2f43b986970c9d 0x183c4088561015e 0x8443a0856b0ece 0xb8c35a86cf0ada) (w 0x263c05ec6fd05ca 0x13a404d86e70c06 0x26c05e86e68c07 0x152c35a40bd89d2)))))) (q (q (q (q (q (w 0x2f408286cf05d6 0x26c37384fb0c06 0x26c07886e6817b 0x1ad205ec0bd09d3) (w 0x41436782eb04da 0x1b9c2ff809b0dce 0x26c37380f10136 0x102414e81be84db)) (q (w 0x844104860f05d2 0x26c373875d020a 0x2f43b684e904da 0x826058867e817b) (w 0x9b604d81890dcd 0x263c3ba844511b9 0x1d34337862f04da 0xb8c37e810f022a))) (q (q (w 0x2842db80bd0d9e 0x2f6274809b0dce 0xbac17281050d9d 0x1ea05ec0bd0d6a) (w 0x140e3811506ce 0x3a404b81090016 0x9b608286a5042e 0x9b613682bf156d)) (q (w 0x2f4204c4df17b5 0x17fe05e8bda89d3 0x1442b88895110d 0x93443e80970212) (w 0x41436786b5017a 0x193c150817703fe 0x180e136829d0226 0x221c3ba8b2b0231)))) (q (q (q (w 0x13d43b3804d0aba 0x4543a684df0d6a 0x834087866f0226 0xa743018301093e) (w 0x2374398467d84da 0x8543ba8367088a 0x19f42ff84ff009a 0x180c180849f041a)) (q (w 0x43c08a866f0c5e 0xa8414e874d09be 0x2262026c6b504da 0x13c405e862f17a2) (w 0x13635a804d0eda 0x1340028177150d 0x414078823d15ee 0x17e2026c71b022a))) (q (q (w 0x233c5b3809f00ea 0x1d74078823d009a 0x1d32026c1050e36 0x27c467426d8812) (w 0x127e2ae87668813 0x11142f781150c5d 0x3c4337880d0eea 0x1db4026874d1372)) (q (w 0x2cec20c889e8c07 0x19fe3a6867d8c9e 0x10ec2228b230ee9 0x180c3a6867f08c6) (w 0x1344dc866f0226 0x180e26f874c809b 0x2f45f5404d809a 0x193a33fc4df0d6a))))) (q (q (q (q (w 0x4540898c9504de 0x943b984df070a 0x1df2137c04d0cfe 0x9bc3a6467f8832) (w 0x124e2498ca084df 0xee43a6882b0059 0x17e4075841502ae 0x2014473891d00ea)) (q (w 0x11c424c87730e82 0xd9c249888d0c16 0x9bc398804d0eba 0x2f4136404d81a6) (w 0x9be089864e84db 0x9845ae404d809a 0x46a20ac04d0dfa 0x118c21d83671316))) (q (q (w 0x13401b83bd00be 0x17e20a876d0832 0x1dd208dc0370bfd 0x15041568591162e) (w 0x13dc08d8577133e 0x10543b6805f0e62 0x1ad405e82610832 0x17e02686fd0c9e)) (q (w 0x227208dc04d0a19 0x17c3b9811b1676 0x2f6c27a849e8237 0x13401b86b5017a) (w 0x227a20ac05f0ee6 0x10ec46983cd0c42 0x10542b086cf004a 0x193c02f87730236)))) (q (q (q (w 0x46e2b086ce80bf 0x13401b85cf0df9 0x6ec3b9811b0d6a 0x13401b86fd0c5e) (w 0x1d34327805f0d6a 0x46e556843880bf 0x136460b89d90909 0x121453089188377)) (q (w 0xdc05e82f4882b 0x17a242c04d0dfa 0x2ee45d6449f8222 0x2f454286e7090a) (w 0x127c31781d1006e 0x19bc35a804d0dfa 0x17e2242c05f0216 0x2b840788bf3114e))) (q (q (w 0x1bf4156883d0f8a 0x17a41b3805f009a 0x1d7424284910eda 0x13437e87750e36) (w 0x121602f810b0d6a 0x1bf415c810b0cdd 0x17a15cc05f009a 0x1d3401b8b310216)) (q (w 0x17e24283a3009a 0x2f424f8aa30c5d 0x13437e80370d6a 0x105215cc2b9090b) (w 0x6ec3df87eb0962 0xf8c0ca83488377 0x17bc25388ad0a12 0x6561d984f103a2))))))))) (q (q (q (q (q (q (q (q (w 0x1db21a4c3931079 0x1d7438c81bb032a 0x17c3a680370e36 0x18bc15c8775090a) (w 0x1ad402686fd093e 0x141c21d87da809b 0x11940ee83b309be 0x20f202fc3b309be)) (q (w 0x219c2fc8ad70216 0x1cc43b380790aa2 0x13402f84ef09da 0x65608986fd0e9a) (w 0x62456b81650939 0x20f402f80790f8a 0x134085874d078e 0x65415681130dfa))) (q (q (w 0x596088876d0c5e 0xab408687c51079 0x3444488818832b 0x41451c85690936) (w 0x1b40c5846d0006 0x75427787308377 0xe4c270874d09d2 0x1bf40ca883d03fa)) (q (w 0x1f140df84070376 0xab4026818b00da 0xefa0cac1650eda 0x1dcc4d885691652) (w 0x17c24e855d02a6 0x11c086874d0c5e 0x5943b680bd107a 0x164c02681c3032a)))) (q (q (q (w 0xefa02fc2ad009a 0x15743b982610832 0x1d3427484ed0ece 0x11e05e883d008e) (w 0x624517810300bd 0x1db4156804d008e 0x11e0ca81650c9e 0x1cc202fc5930099)) (q (w 0x6563b684ef11ce 0x1cc40ddc67f0ee5 0x65413688e7004a 0x193c0e1840714ae) (w 0x17c082804d02ca 0x11c37e874d0eda 0x2cec3be405f855a 0x13bc08d83d90e82))) (q (q (w 0x1e430781030e62 0x594026805f00a2 0x18bc3b6874d0766 0x17e02386fd022a) (w 0x2bb43b984191491 0x1e40da87310602 0x65626f804d0eba 0x9b40ddc0250375)) (q (w 0xf2a136c74d0c9e 0x2c7c4558a8f07d6 0x654136873106ce 0x1d3402f817f0312) (w 0x11c37e81150c5e 0xab43b681650c9e 0x2704412426d809a 0x1cc444380b11676))))) (q (q (q (q (w 0x65413684ef09da 0x18bc3a6805f02fe 0x1bf408281150d9e 0x1340b2864f008e) (w 0x1d02023c76d055a 0xb202fc4110ad2 0x28bc373416586ce 0x2bc406a89ea832b)) (q (w 0x1dca06ac1050312 0x2904540426d874a 0xbd437e42b98382 0xfae0f6876c87c7) (w 0x1612013c0271755 0x9c38d85f914ee 0x1d740b4446d809a 0x11b402680270e36))) (q (q (w 0x17dc24d888c82d3 0x11b40b4803d1122 0x126c582403d809a 0x11b60f583e282d3) (w 0x19bc3ba84450e99 0xa5c0bb88ba890b 0xe5c02682b3017a 0x31d4301871b0eba)) (q (w 0x1e43ba86e70cde 0x125c1cf449f809a 0x1d3424284650746 0x1bf408281eb0382) (w 0x13403c8603093e 0x71423644858eda 0x1c6c3ae839688db 0x70c4df8b32872f)))) (q (q (q (w 0x1d7414b817716ce 0x13403c83970e36 0x180c2ff84ed0ece 0x12143ba866f0566) (w 0x1dca242c6e718ea 0x32544c0811501fe 0x135423280bd0746 0x19bc3a684450b36)) (q (w 0x1db45ed84f30ece 0x3fe3278731017a 0x119224bc4ef11e9 0x125c07f8111192a) (w 0xacc05e874d088a 0x1b9c24287310cde 0x3fe63a86030eea 0x23c219ec2c90679))) (q (q (w 0x91447844978f2e 0x1f3437e424589b2 0xab40e282fd006e 0x7645f1449f8dce) (w 0x50c276875b0d2a 0x300c0128a830f9a 0x1db427681030382 0x8b401b86fd048a)) (q (w 0x1b9c156821b05a2 0x3fc026888d0ece 0x17e20ecc49f01ee 0xbf40e0814901d6) (w 0x2b344488abb05b6 0x3dc07f804d111a 0x10b42d540f783b2 0x1364264810301ee)))))) (q (q (q (q (q (w 0x43c07f40f7911a 0x114437e858f0512 0x76609a86668293 0x86e02680bd08d9) (w 0x1d74122c94b0bd5 0x153c2d74451855a 0x11b61dc88db08a6 0x1d9c2b584730d9d)) (q (w 0x1444236873109e6 0x71405e871b0eba 0x78455d81eb0dfa 0x30c2236c04d03ce) (w 0x2c5c3b387e30a9e 0x1d7439884f309b2 0x6d41cf44738e36 0x114c3f189dd093a))) (q (q (w 0x11cc38d875d13a6 0x1340f381e11576 0x20f423684d908a7 0xab422881eb0dfa) (w 0x1dd4144804d052e 0x180c60184518292 0x12b407b843288e7 0x274c55f8be91576)) (q (w 0x91424b83e90fd6 0x1c6c3ae894b0652 0x223455684c881ef 0x13459f84ad00a2) (w 0x6641a3449f8b72 0x127c4288abb159a 0x12443f5873113a6 0x305c4a583a3048a)))) (q (q (q (w 0x13438d875d157e 0x274a1a3c02509b2 0x79c37e8abb0892 0xd1c0e281eb03c2) (w 0x1dd4144804d08e6 0x11c17a44498292 0x1bf401b8449017a 0x11ce0e281490eea)) (q (w 0x23aa24fc43b0bdd 0x11243b683b309be 0xfe426a82ef1572 0x11cc0f181df1576) (w 0x12b60a48775009a 0x13b43b3805f094d 0x16a42a68773095a 0x78c0ef8abb05a2))) (q (q (w 0x11243b681490eea 0x13423982ef1572 0x11243b6874d093e 0x13423982ef1572) (w 0x1d9c012826c80bf 0xa3c0ca426d8d9e 0x65615680d9009a 0x270c52d821f1575)) (q (w 0x112147c04d0312 0x14720a9c15102a6 0x2b4a11cc91d0472 0xee463a89f30312) (w 0x13fc34282390922 0xd9c026871b0eba 0xbbe1628ba08473 0x11ce026871b0a96))))) (q (q (q (q (w 0xb6601284df05b1 0x193c2fc834b0171 0x11c413684fd129a 0x1d741d182d90ad2) (w 0x1341b3868518ea 0x1db423988fd0836 0x41402683670472 0x31d420d80f68173)) (q (w 0x14741d1811a81ef 0x144155816b0d4a 0xe0c40b8ad3057e 0x3dc5d088730312) (w 0x414026871b0eba 0x3de27480b90e62 0x11cc0ddc1bb04dd 0x2e439880f70eda))) (q (q (w 0x95c45040b989d2 0x1dcc1fb84df17f2 0x1b9c1c980250cde 0x3de05c86fd09d2) (w 0x8e602186a5119d 0xea408d856d0d49 0x270c10f82390e62 0x21cc0c48ad300a2)) (q (w 0x13a438d80f71742 0x54c07240f7809a 0x2b4c0de89c30286 0x396026871b0312) (w 0x1dcc072834718e9 0xfdc07b876d113a 0x39605c86fd09d2 0x95c367804316bd)))) (q (q (q (w 0xd241a3876d125a 0x1dcc63a80b90dfa 0x13a4072802516fe 0x46c0338c948173) (w 0x8e42fc8731013e 0x6f41558023043e 0x6246248ad300a2 0x39405c8ba110e6)) (q (w 0x2e602684e90e36 0x13464a83a907d5 0xbd455c40e5870a 0x137c02680bd00fa) (w 0x1f615680b9038a 0x67409b82bf03f9 0x2aec0f183e281ef 0x13405e84fb01ee))) (q (q (w 0x67415681c509be 0x1db203ec0b900fa 0xab426f807d0436 0xd9c43d407d8172) (w 0x62403e8ab681ef 0x6ec3b6407d809a 0x2f417a821b0dfa 0x1f405c81c509be)) (q (w 0x13a40ca815389d2 0x54c146805e832b 0x1b9c05c84e9032a 0xac207415380fa) (w 0x3ac02f85f902ee 0x247c5b3839701de 0x54c398836700f2 0x1d7405c807d0dce))))))) (q (q (q (q (q (q (w 0x134a03ec04d0e36 0x70c1b3891f125e 0x1bf205cc04d00f2 0x13bc3b681eb13a2) (w 0x1f402680b90e62 0x12640d540b9838a 0x26c41df4153914a 0x20d40a9855d0eda)) (q (w 0x2cb43ba849d0cfa 0x1e403e85b9017a 0x43c37e4153809a 0x19bc08581c502a6) (w 0x54e02f81770172 0x136416b846d08a5 0x78455d807d09be 0x6565ac804d03ce))) (q (q (w 0x1db40d5c1eb0dfa 0x19bc0a9873109de 0x13402f81770172 0x2e6a02fc1c500fa) (w 0x10343e74153858e 0x183c08e89970bee 0x297411087750bf2 0xf440d82a5162e)) (q (w 0x6241388b510dfa 0x6ee02681530cde 0x6ec19e80f11615 0x7840f68abb02a6) (w 0x54e02681eb03ce 0x1d9c40089bf0b29 0x1db427784ed0e62 0x206c03e818902a6)))) (q (q (q (w 0xe5a0a9c04d007a 0x1b9c02f804d00f2 0x39423341bb82a6 0x1d0459d81bb0e62) (w 0x2d626f80b50192 0x2e43b681ab0cdd 0x42439881b509de 0x1f402680b51002)) (q (w 0x1b9c02f80d9038a 0x65408e40b582a6 0x7ac37e81ed038a 0x13403e84ef0eda) (w 0x62c05c866e81cb 0x183c0848bf30216 0x1b9c02f80d9016a 0x1cc205cc04d02a6))) (q (q (w 0x183c05c80e5072e 0x54c373805f016a 0x11c14b405f809a 0xe5c0a484510eea) (w 0x16e426f81890dce 0x1f403c880702ee 0x2afa05ac05f009a 0x12d423240b9892a)) (q (w 0x18843a040e589be 0x10cc2fc83cd07b2 0x193c072843b160e 0x15ac3b340e5816a) (w 0x52603e873109e6 0x2cd4016836501cd 0x704033855d0ad2 0x17c26f804d037a))))) (q (q (q (q (w 0x13bc3b684f30ece 0x54e03e80b50e62 0x3940a980b901fd 0x1d9c277876d00be) (w 0xa2403e873109e6 0x39605a81490d9e 0x1340728b0115bd 0x273433740e580be)) (q (w 0x2e464a80db0eea 0x5dc0de8a2d132a 0x1c6c07280d908a2 0x17c2dc84df009a) (w 0x13cc3b384ef0eda 0x2e603e80b50e62 0x2b4c1c1808d083d 0xf45d0818914b6))) (q (q (w 0x13cc3b380b90dce 0x1c6c3ae80b50e62 0x2d602f807d009a 0xa3c05cc1690379) (w 0x2e840c4876d0ece 0x44c39880e309e6 0x16e405e871b1002 0x1f402f803d016a)) (q (w 0x1bf201ec0f1009a 0x44c3b680471846 0x201c0bb8449090a 0xf4373810b09be) (w 0x13402f81110c5e 0x2652023c0d9016a 0x1db4228817701d6 0x364023873109de)))) (q (q (q (w 0x16e426f804d0e36 0xf4373805f00fa 0x24a426c88ec808f 0x13bc3b6811101fe) (w 0x42c02f807d0e62 0xf6023803d016a 0x201c400818b17e5 0x2d402f804d007a)) (q (w 0xcd4532403d808e 0x5fc0f080b8808f 0xf601e874c809b 0x2c7202fc2c501a9) (w 0x156c01e407d8a1e 0x194417c864c816b 0x192a05cc5d10baa 0x2e432940bd8786))) (q (q (w 0x15241bf40b98b96 0x16040b382a102b2 0x16fa06ac2c5101e 0x38e152878f033e) (w 0x1e43828b490e19 0x3540e085630e26 0x190459380b101c6 0xc04407858f04e6)) (q (w 0x4c0078009058a 0x156c08280170d82 0x44c14340d585de 0xc042ad80d5020a) (w 0x6240cf40d5858a 0x3540f181df02b2 0xc4c1878af081ab 0x3961628b4681c7)))))) (q (q (q (q (q (w 0x4a40aa81030bed 0x38c02f888d01ca 0x28bc0c482a514ba 0x1b1a02fc0d5058a) (w 0x191a06ac6cd0baa 0x60c14f40b98172 0x15145b440e5820a 0xb1408287bd032e)) (q (w 0xb140728113156e 0x3fe13a823081cb 0x71a0a4c2c51269 0x4144f586a5098a) (w 0x7ea0a9c2c51312 0x4dc10e8b0d022a 0xbe44c4814902a6 0x54e4678af68293))) (q (q (w 0xa8400280130016 0x45449a8a670d4a 0x4140a4854d13d6 0x5262ad805f058a) (w 0x1d2431389bd0e4d 0x2c320b3c5230d56 0x4144f58c8d18e6 0x83c1bf4169858a)) (q (w 0x2a7426141958a92 0x2cd40788164833f 0x17c00c819f1056 0x59608280170292) (w 0xb9c45384090251 0x6ae07889351112 0x6ee32680b10d99 0x67c08a8165067d)))) (q (q (q (w 0x2cd408280170032 0x59602f81491056 0x28457c877d0505 0x2cd402f810502ca) (w 0x17ec46541658292 0x4140e1caf9022a 0x5640f9824483f7 0x203c082856f032a)) (q (w 0x5240b280e5058a 0x3c4570821482cb 0x87626289888437 0x24d455b821b0446) (w 0x5620cac2c5032a 0x594072819518f2 0x13144ab85a681cb 0x3c449a821b10b2))) (q (q (w 0x52402f82c502d2 0x5942b180e5022a 0x154170405f8226 0x1a6a072c3850c5a) (w 0x1daa0a4cbd50b96 0xf20b2c7490b96 0x172c31341698ac6 0xafc0a441958c66)) (q (w 0xda10dc0370582 0x172c36940b98172 0x88601b81050d8e 0xdc05881130171) (w 0x16dc11d42238442 0x8e623f8c4c8463 0x9b636f85d10dd1 0x9be36f85cb0dd5))))) (q (q (q (q (w 0xa52139c5b11859 0x174438f4287838a 0xb444b442898e1a 0x81a146c03705a6) (w 0x81e01b8055022a 0xa3e37285d50dbd 0xa5663085d517a9 0x1d9214bcc2d051d)) (q (w 0x1cba150c7490baa 0x1c32160c7270baa 0xda16cc7170baa 0x26ec26542e198b6) (w 0xbd62b4805e85df 0x2c7c2a3433d806e 0x16cc0d7805100aa 0x172c39141af8b6e))) (q (q (w 0x7bc4e7433f8e1a 0x32d401b4347806e 0x8b42d08b9711a6 0x522116c03705f2) (w 0xd2601b827b04ea 0x6540e28511035d 0x65601b82f903ee 0x8e40ca89350145)) (q (w 0x182c0d3830103e6 0xd242ae8165028a 0xbe4110857b068e 0x156c1164195806e) (w 0x6562bd8347032a 0x5142db888f04dd 0x7fc07f41af8442 0xca411183f10462)))) (q (q (q (w 0x5241a9821b027e 0x69c49e85150146 0x8842ae8165028a 0x1a7408280170b0e) (w 0xd242af855b0c16 0xdc17c833f032a 0x2b1c06185468147 0x28c23e84230172)) (q (w 0x156c30580170d3a 0x4142c3840d0abe 0xd242ae8165067e 0xdc17c8221032a) (w 0x143c5ef89c68147 0x88c0d782e1038a 0x156c2af803d002e 0x51405184b30292))) (q (q (w 0x16cc1a4855d02ca 0xbe411081050b6e 0x2acc18040a3806e 0xd3401b80a303de) (w 0x5141a384a30b66 0x13740f78b0f02ca 0xdc17c82210146 0x3fe2d9834c8187)) (q (w 0x156c13788df0079 0x30c12680ff184e 0x2c3c2518165028a 0x28c0f784dd068e) (w 0x28e01b82f90442 0x2e2061c0e50e5d 0x5c08980e5955e 0x156c01e82050b6e)))))))) (q (q (q (q (q (q (w 0x17242af805f051e 0x28c06a82a1028a 0x28e2ae8037020a 0x203c2d582890fd5) (w 0x20ac63c828d09b2 0x3fe0518829006e 0x149c102833d04d9 0x1504082882f0b62)) (q (w 0x25a4308803d162e 0xa34407824503de 0x20a426c803718f2 0xbba0a4c0a31056) (w 0x151c103814908d6 0x184407f84ab168a 0x7140f783f312d2 0x203c2d58245162e))) (q (q (w 0xdc2db8c79051a 0x20ac41484d90512 0xa1c12240ff8146 0xdc082882f101e) (w 0x22940bb80ff1096 0x52605188291056 0xdc0a482c50bc1 0x28c414882b034e)) (q (w 0x31b4052893c8293 0x20ac41484d90b66 0x28c417884b028a 0x5242358037020a) (w 0x18444b640a581fe 0x11e444680a5048a 0x20a426c80ff0292 0x28e01b80a31056)))) (q (q (q (w 0x7ac052caa10489 0x28c00c882b01ff 0x2bb20a4c0370b6e 0x6401b814905fe) (w 0x59640785b70146 0x6562d985050e95 0x6be2ea8cb708c1 0x44c0d74195832a)) (q (w 0x6d458f41af806e 0xe8c3c981ef9516 0x28c00c81e9035e 0x6be30580370b6e) (w 0x7be1d181ef0d1d 0x2a2c1b381b50f05 0x161c20683fe83e7 0x2e40ca80b10946))) (q (q (w 0x7cc160832f0226 0xa840d7874b03de 0x157c00b855d0c16 0xb6426a843b0fd6) (w 0x15342d385a901aa 0xc040f481c5101e 0x5942db80a30032 0xdc082814905f2)) (q (w 0x52417c8b9f052a 0x16dc0518019006e 0x1fc1bb804a8173 0x1eec26785ab01f2) (w 0x5fc27081bf034a 0x28c00c80b903be 0x20aa025c0370b6e 0x35203fc04b0f2e))))) (q (q (q (q (w 0xbe42ad803d052e 0xb1415681050b62 0x2e60bb80370096 0xb4c03f813912d1) (w 0x1fe01b804b05a2 0x25a44158b3f157d 0xdc02582d105a6 0x3562db80a30032)) (q (w 0x168c3ce80b900fd 0x182c03f40b98096 0x12c2d1879d0996 0x14b401e407f8172) (w 0xdd43d185e48173 0xa243f98491078a 0x21441584d911e2 0x3544158c171296))) (q (q (w 0x5dc14940d580fe 0xab42d881bd01f3 0x12c2db80a30032 0x3542ad803d040a) (w 0x161c21180e48293 0xde4269859f061e 0x50c0dc816b138e 0xb4456082050292)) (q (w 0xb4c03f87f315da 0x16dc05180190096 0x4142af80170c16 0x3542ad803d006e) (w 0x12c17c82c5051e 0x41405480d5006e 0xdc2db80a30032 0xab4139828e80ff)))) (q (q (q (w 0x1fc0df8177058a 0xbe4025855b007a 0x28c00c803701aa 0x6408280a90b6e) (w 0xbf401b85b70146 0x20a4025c0370096 0x640f585c880ff 0x12c01b85b70146)) (q (w 0x39602585c881ab 0x161a0a4c55d00fd 0x12ec2ab83c510ae 0x4dc46383c906fa) (w 0x2314577851d0a2e 0x201c0368149163a 0xcfc08781150206 0x3940de81bf0046))) (q (q (w 0x28c00c810501aa 0x1fc02580370b6e 0x5262ad807e81ab 0x28c00c818901a9) (w 0x9cc13741658b6e 0xab40a4803d02ca 0x12c11080d502ee 0x171c2c185168097)) (q (w 0x12c4108b9f04ea 0x6401b80e503d6 0x35403f85b70146 0x12e5c88500806f) (w 0x2f6a03fc1e3057e 0x1e420340a3806e 0xaac53b880081ab 0x1c7c002800b01e6)))))) (q (q (q (w 0x267403b813081cb 0xaa45c0819d0806 0x39406a871f142e 0x1d8419240d581e2) (w 0x2f1464840e5942e 0x24b20a4c761157a 0xb8c5ed869f0afa 0x52401b86d10dfe)) (q (w 0xaa415680e50f66 0x1c7c44982ab142e 0xe9a072c0d50f22 0xaa400280e50a3e) (w 0x2f6a0b2cb8f0293 0x5ae01b80d50f22 0xb7426585a311a5 0x27c072888d02d6))) (w 0x5ae0b281490c02 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,1139547611097399374),(11,14362787926),(12,11677450286),(14,1035919732711039073),(15,113812339810368),(18,16711630971),(19,102816082485383),(22,909811795714908248),(23,65289410679054060817121415),(24,74962256289190918019350625),(26,9187568535829147361433),(27,129),(28,4381495706021261461097490666356870),(30,1982578),(33,13893034107),(34,1035928528602734689),(35,1085494517682487497),(37,76171181915149116701507752),(38,132506654728365),(39,130302598029450),(41,1085489020795371696),(46,96768768483467),(47,139102583791803),(49,1040428282691068039),(50,71637267482341324170477710),(62,72846525437937515333279914),(63,623994322470303031897317826732),(70,68915745429563624255717533),(74,13892771987),(77,516155),(78,132505044361410),(80,639039),(81,8188182590),(82,139104395690160),(83,14362820694),(84,12215246902),(85,102816082632846),(90,2039922),(91,968389930576674995),(92,16443531378),(94,1035941174194331672),(96,13557440685),(97,594280739692317511422292131887),(98,968374536943911051),(104,963870386017198219),(106,9150517408498885935224),(107,4381525416582241217224683948228744),(110,70376932360270),(112,13556752467),(113,13087760559),(114,614091710215434748327718240376),(115,72845381609185712337674384),(123,118211392954503),(124,770182610516664370),(126,9298023790046486437952),(127,1139543209829433519),(128,12885426239),(130,1581239),(139,1135020368278282318),(140,68725987016733),(141,7748326125779135619086),(143,30225064158939170161885194),(144,72542670466868099532832912),(145,1135009372893569078),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,122105197422654854925770786),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,76473745654666870870523982),(163,1080966727188471920),(164,5030607090647572329651077467136120),(166,139100771729565),(169,519993456006829114367847514246),(171,1026934527917342874),(172,9334921798841533825192),(173,118210385412143),(174,1135039062660849834),(175,1035927981531652230),(176,37178933357983199677308966),(177,8855085735304879267855),(178,41210733289063210602308095804108259448),(179,72544035606988847290515543),(180,1892466),(181,41210733286584912524501626610980421694),(182,1080990367291924544),(183,134156727574675),(184,76472712416300919709663404),(185,9150449853955188408377),(188,56523997470041351514079371),(189,90069474837092275237273644),(190,9150621006130567757904),(192,37783433390982034291654685),(194,1135009370880303128),(195,7158178974346683662490),(199,837765199746654346),(201,1035942827086372998),(205,37178933583177474428526617),(207,614087779435475900283545436207),(209,1080969473349263407),(212,34760712756848120325087279),(213,113812071473302),(216,9150449805020545810496),(217,8892348571956647878833),(221,8855256894083166822423),(225,869294795318296639),(227,14094516411),(228,8892357580805304238225),(229,139104396001487),(230,102266796621887),(231,4612231017210392879163),(234,129756265046155),(236,1035927981665935533),(237,1139516821147631786),(253,106114549743679),(256,8486434621845811880075),(257,134706483388570),(260,31133418919791601094418457),(261,8486466157489234174016),(265,467997858884264306003884032134),(266,1089988771125084306),(267,1089971177462849682),(268,5111697104400939150930776622235710),(270,9335151491219495280811),(274,8855365002463449587776),(275,74962256181087480773615663),(276,139104060121269),(279,67624327643184),(282,8855473096552094556231),(286,1089973926375932043),(287,9335169526511208628397),(288,68311208714765065155330182),(289,8560329705973458714759),(292,1135024762164027481),(296,1085497268072161425),(300,842270998598623371),(303,8338919224295212269702),(305,8412584596256037658792),(306,138550948356192),(307,37886791143605540932545076570524688534),(308,76169927396920721639481432),(309,1135039055748030576),(312,102816753819818),(315,13892698193),(316,8929156479064548163719),(318,1121528812326477993),(319,14429921343),(320,118210050777223),(321,1080963977804906559),(322,9298276038911934242894),(325,626472924403067048163498541201),(328,1135009370343432208),(329,549472143847866410),(332,76170813164922374863577230),(333,549471593488007194),(335,9335142475223409205418),(337,1135043453794582643),(347,576527829425578046),(348,8892118864732729049230),(349,126457662529632),(350,1135033563760001135),(362,9150422813657874776121),(366,1135043461780562040),(370,12885418031),(371,13892763787),(372,8892357563211104788655),(374,932341339932147846),(376,963881383482187891),(378,139103724642491),(380,139104932995265),(385,80273610948675),(394,14499591248083033849922),(402,1026923531458699403),(406,436896997912944662),(408,1116995522328051832),(409,76472970774312289354465422),(411,66526963695641),(412,118211057508499),(413,1085494515534741673),(417,1035941177416278150),(418,544983388365709337),(424,463901001410535438),(426,1094476972153380953),(427,9335079434175682986131),(428,1089973376619864118),(429,8486150854382591680561),(430,8560262142083443318919),(432,1022415533516382378),(439,495447091603677254),(440,66526963753040),(441,76473708765689471515173058),(442,941365585442832528),(444,15168282794),(445,1085495068377850032),(449,68915893012529460567990440),(451,1089992070465749194),(452,495439944778072134),(453,120960373448851),(454,495439944778072078),(455,495439944778039310),(456,495439394686681102),(458,1080977173152481327),(461,41875550232383128860478830525384286350),(462,105561304195119),(466,4464621029226963197977),(474,126459206049903),(475,8412670175645416308881),(477,1117024664419237999),(479,36876406899304394916347960),(480,544988887132004369),(483,131955422773392),(484,117112015798416),(487,6530642833789474390030),(488,4169432588351288385583),(491,596756014607177867081553363110),(494,1597627),(498,7084369463005371957271),(499,75264524628592570807197890),(503,1080969475833340048),(506,16175112400),(508,139104060407989),(509,48384350765126),(510,48384350765078),(511,48384350666774),(512,1139543212379463849),(516,113811467223187),(522,626472622208528139655503528080),(523,66526963687497),(526,58639839069354975732777094),(528,96216797241383),(529,9187505488733100589209),(530,1026942225639678146),(531,136354006221005),(533,576527279267217495),(535,133053994713211),(539,1139547057717338269),(542,1049465170840576134),(544,8855473078960982540350),(550,1135039062661112010),(555,623996740801408964641623384151),(556,544997684567400496),(557,74960485185570015948578863),(559,3800425643784360353817),(561,70375254491224),(562,70375254491216),(563,70375254458448),(564,7158160955548516860042),(568,1859799),(570,1022384193340588082),(571,5608458770086332391440),(579,124258706907275),(580,36574175502955780592230438),(584,9335137994165582422210),(585,1026944973747470510),(587,76473561187226133103878320),(595,62128917250065),(596,544997683829071951),(599,133603548848192),(604,139104395853993),(605,73449401720558669591036038),(606,9298239983722609852550),(607,9150666052577034363022),(608,3800466176182080430105),(614,76473708765689471380701358),(619,1135040157205880856),(621,105561304449071),(625,1135039060446134318),(626,1080981568514555993),(629,1135039063399170220),(636,14462751817976295047214),(638,15168037003),(640,1135039062660833455),(641,127005338452103),(645,9298239982621621100591),(646,105559626580056),(657,131955220938833),(658,463924642386993199),(660,544971293200973879),(663,129757540212911),(664,1135033562417815654),(666,7600923328665922953231),(667,8929066404872709161106),(671,8966135548799899549850),(680,13960339595),(681,1139547061408506029),(682,1117027414004367540),(683,1135041812513849524),(684,576529479498580030),(696,463901001343385614),(697,72846267097939447437975686),(698,563016481660272696),(699,544999333096521784),(702,1116998272919207993),(716,120960708993171),(718,1035941176878776384),(720,134706416558269),(726,102816619552903),(730,544971292731105297),(733,553996086655246361),(735,1026919683100868776),(737,1085468127255675049),(738,846779544618819726),(742,1085495067035623600),(745,66524816007216),(747,563012080190742557),(748,35738289143856),(749,14351864145614343323654),(750,8486466158039661658246),(751,9150548929847785488473),(752,9335137993064728445102),(753,9298176929481482412186),(754,1139547061408899277),(755,544999333096513592),(756,62126769537071),(760,14942313105852063088706),(761,14315123807345938333762),(762,1035908187906162790),(763,102816082608270),(765,53332220043281),(766,1080944184179867760),(768,1116972981198831736),(770,14765482123),(771,468430990793433135),(772,508960089509019662),(773,2040035),(774,1859767),(776,1139544312226742453),(777,544997684231585830),(779,16175087821),(786,9150670557827942711496),(788,9335169526511208620205),(794,1080966725309087856),(802,72544035606954758604668942),(810,563003284097818672),(816,62128917282895),(818,1139540461520175292),(820,1080990366889271354),(826,131956831281248),(827,851278747542053002),(828,1139534965371388093),(829,837749804301860922),(834,932356185352691847),(835,517946396499173398),(836,1116999922856960055),(837,4501523521823851372599),(838,76473524235177996792119450),(841,1139547061408456877),(844,9335047907877907153050),(845,1135006073687965820),(846,133056075317453),(847,96217603448967),(850,1089987120515678387),(851,74961887183172657987985472),(857,1139535512979595432),(866,9150666030035837517881),(878,1035930177131929702),(900,698125016478736426),(924,1117024662808625240),(925,62264992881413867182833678),(929,1135009371148263485),(945,594280738807008908822534692914),(956,837748703783444496),(958,62128917250127),(959,131956832059503),(962,131956831797359),(963,3800470679781707800623),(965,113811198754963),(966,1117019161626460249),(968,1117019165250486383),(970,8855473062466563088465),(971,76473450448211047400054960),(972,544971292731129894),(973,14765670607),(974,1933507),(975,68917110623752861074866346),(976,124258371403944),(977,1103515515208040650),(978,544997681681326127),(979,8855301932278463569979),(980,1116977929001156728),(981,7158142929604531273862),(982,105565600006207),(983,102266258858047),(984,74960116115567355575648304),(985,8965991420966902775942),(991,139104396050640),(992,139104396001482),(994,12617998475),(1000,105565331505198),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1007,1035941176476033082),(1011,78621524475950),(1013,1139536064882999490),(1015,1802435),(1016,1135032464853033114),(1017,16980418780),(1018,873798944500670602),(1019,819735405792378934),(1021,9335079437474352136386),(1022,1117010367546597430),(1023,136345884762167),(1024,113811198787734),(1025,4464634536726706446361),(1027,113811266068650),(1028,563016481593065532),(1029,963869287847886934),(1030,1139516821147631770),(1032,12550586510),(1033,824254399454986286),(1034,864771402401169472),(1035,102816149790886),(1037,102816082477195),(1038,105565331505215),(1039,8892195431967533416464),(1040,1085473625686343855),(1041,133606502359210),(1043,1026931779137937562),(1046,873804443132747949),(1049,927843786075037774),(1052,563013182722416702),(1053,8486340029205837258813),(1056,927847083804196911),(1058,7084333430913241235519),(1060,927821796849270862),(1062,102816149790859),(1070,13557538989),(1071,1080980472493310064),(1073,12550815914),(1074,7084360467906450227263),(1075,127007553347719),(1077,1135039062660997267),(1078,517946946456313882),(1079,4243142982560129671193),(1080,7084382987553988771984),(1081,102816149790862),(1082,1139543212044017839),(1086,73146948904731627220058258),(1087,2064579),(1089,4464630027627574779929),(1090,819708464468508697),(1092,1597594),(1093,102816753819802),(1094,16242229475),(1097,1094477526070542490),(1105,53332488683585),(1106,139104396001450),(1107,113809789468807),(1108,118211392782471),(1109,13893181582),(1111,133053390217312),(1112,4464503913093844484121),(1116,1135019269840666778),(1119,797190464721084445),(1120,8338860677503345180810),(1121,1116976274834137143),(1122,8486322025807343861928),(1123,76171218835662161023672476),(1125,819750799357239312),(1126,8855378521515850072206),(1127,14094557338),(1128,563016478237351991),(1129,14765670587),(1133,8892357580805304344770),(1134,576514084792033297),(1137,623984044792762612013450477615),(1138,1035941176878686272),(1139,13893157006),(1142,8892393606303452627088),(1143,1139531665628430507),(1144,139104597450972),(1145,1080959577744744497),(1149,7084252354570109820987),(1150,114363102478511),(1151,10067533966),(1155,14094540954),(1156,124258841370826),(1157,113813011087495),(1161,1720459),(1162,1802379),(1164,9335169527061702738093),(1165,4464621029226963206169),(1166,13960339654),(1167,113813011087535),(1168,8412557571358597644445),(1169,1035945575999725773),(1171,9150422813659485626426),(1172,16980222106),(1173,576496490391142429),(1176,44131105699797614385815567),(1177,544971293200973880),(1178,12617998514),(1180,1022428728394137754),(1183,1135039062660997324),(1186,436896997308817433),(1187,16175112241),(1188,8486430085806564032559),(1189,139104395796656),(1191,139103389212877),(1192,114363102445713),(1193,36574175502958530445189199),(1195,136355885252787),(1198,837753101829955608),(1200,1094477526070411403),(1203,837754752641056826),(1212,544997684231815238),(1215,113809789468811),(1217,76169411027718040785748122),(1218,544971293200973849),(1219,4464391319254533873686),(1220,1139544861982597307),(1221,13960339591),(1222,1117010367009726510),(1223,1139516821147566234),(1226,7158129430352400441490),(1227,563003285641371677),(1228,106115422855322),(1229,1085463728806281351),(1231,4464548950739855573017),(1232,1080966173405634672),(1236,16980394189),(1237,106115354804240),(1238,139104530301141),(1245,6309142291667310993422),(1246,3800421136337515962385),(1247,1040445325121503367),(1248,13892698183),(1249,102816284008602),(1250,7158178969948368552070),(1253,76473745632148872733720770),(1254,68725986951197),(1257,139104395952309),(1259,103366643605651),(1261,133606166577322),(1262,132506990485703),(1263,132506990485680),(1264,544997683828563985),(1265,8855473083357954695207),(1266,463919145969926223),(1269,8929070911221921120426),(1272,576514084456497177),(1275,8854982143716417265711),(1276,12550815883),(1277,9298249016216001364175),(1281,1017924578943811722),(1283,74962256289203563610619960),(1285,932341891634348167),(1286,1121523865061097589),(1287,1139547061341593814),(1288,2914864813214439653390),(1290,563016481593212990),(1291,102816485294234),(1292,133604220297363),(1293,5839020054),(1295,1040445326933483655),(1296,66526963761232),(1297,7084369478404239851583),(1299,139100771664029),(1300,1085473624813813926),(1301,927841586246377526),(1302,132502896590993),(1303,103366643802266),(1304,74961001559291693955293276),(1306,72846193220876314833387662),(1307,10268860558),(1308,8486322025257252274310),(1309,76171477310785256680177726),(1310,896312544523829383),(1311,14765605011),(1312,1085463728604979342),(1313,114363102445743),(1314,9150548933144977547322),(1315,698125016411553834),(1319,102816284008595),(1321,644075225155715142),(1324,1049465169229701254),(1325,1040428282691272873),(1326,103366643761299),(1327,9298194954321929101383),(1329,9335079437474217869466),(1330,1085481323207401670),(1331,1103514961828012178),(1333,1085493417230188590),(1334,1135039062660710570),(1336,9298023808193931870364),(1337,932341341543014539),(1339,873796744135131270),(1341,8929066404873044705419),(1342,7158124910807975280774),(1343,13893132463),(1349,15168299178),(1351,8855432564711244300430),(1353,396364600662482969),(1355,14161174670),(1356,16980197533),(1359,10335993871),(1360,16175112368),(1366,914291202865094670),(1371,12617998506),(1375,139104396050608),(1377,7158178967197911695494),(1382,139103388950701),(1384,864790096045736000),(1385,7158178970498392998043),(1386,864787345521631296),(1390,864793943195304000),(1392,111063292403859),(1393,644071377401937999),(1394,1117024663345430617),(1395,842269349196808334),(1398,75264044855604722401665196),(1400,124258371461295),(1402,62266099870727869073277062),(1403,510089935692546072168654520454),(1404,100067235856447),(1405,3579064714900315496473),(1406,436896997308571670),(1413,76169411027715291604025498),(1416,1139547610761617589),(1418,436884902144081976),(1419,139104597450940),(1421,1121528813870096557),(1423,13960339598),(1424,783709904019308590),(1429,136349643120727),(1430,68723839295536),(1431,1116994970424639603),(1434,136353804386393),(1435,7896134288640320413774),(1439,128104850071694),(1440,118207835955342),(1444,3800466176732373311510),(1447,14094123101),(1451,62126769504303),(1453,4612235521360111566877),(1459,1026934527514329230),(1464,9298086833846011830353),(1468,4612231017210392829981),(1471,9150675049329988690009),(1472,1116991675178483832),(1473,1035945575932084363),(1476,15839084683),(1478,10335928343),(1480,124806650757288),(1481,8412557571359201657000),(1482,1026919682631073959),(1484,1080969475363045439),(1486,9150404784419448447030),(1488,873801694353686703),(1490,14765605051),(1492,14765645971),(1496,1040437629345456297),(1497,8486466158589753508040),(1498,1035945575999725768),(1499,1139513522210095258),(1501,37783433413509929845137437),(1502,100067236323391),(1503,1117010367815032890),(1504,1026919682631098536),(1506,792729753094529159),(1509,102266795712559),(1510,553978492321456153),(1511,126457662529583),(1515,576527830096527407),(1516,1035926881885814886),(1518,549472143847866394),(1520,36573806464468972835561497),(1523,4058531420036948869134),(1524,1139543762806513837),(1527,932345739992227975),(1532,576496490391207965),(1533,68723839295544),(1535,576527830096666686),(1536,16174915754),(1537,70376932360251),(1543,68727060938811),(1547,139104395854000),(1549,508942496181977136),(1552,70376462598203),(1555,132506319282349),(1557,67077793128495),(1559,75263602025642968384438417),(1561,8892357563211104788625),(1562,5276264235127957438502),(1564,131955220668463),(1566,9150404794861318774800),(1567,105564793995327),(1568,7158178965549248233606),(1570,6309281904905026920462),(1571,37783470306985980824371256),(1573,4612122915424226746393),(1575,1135039059975954544),(1578,4464580493531110973495),(1580,9150512902143969075257),(1583,576496490458251311),(1584,1080962878159519856),(1586,864793391291850816),(1587,1026919682966642856),(1589,4464575989931483717654),(1593,1080963428250927248),(1594,138554706968699),(1596,1139543212379611305),(1599,9150422813660022513722),(1602,9187505471138766872729),(1603,9298275991627162722397),(1605,9298122867041077305433),(1607,9335137993064527020204),(1611,124258707005615),(1615,124258371461259),(1616,1017927327722881162),(1621,9297969755651815989363),(1628,7158178974346951868550),(1629,7896044216647773003834),(1630,9150512881256066572303),(1633,963872582959571002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c3a78c871461 0x40408a82c3058a 0x1b440b2816b05c6 0x52406a86010422) (w 0x39444684fd006e 0xb345c040e58556 0x1dba0a4ca170552 0x354399833b17fe)) (q (w 0x59601b818901ca 0xaa45c0819d06c1 0x5ae0c48a170556 0x1bfc171856b0da1) (w 0xb740b58bb102ca 0x5960c480e508de 0x2e020b5c0670211 0x62450b80ab15ce))) (q (q (w 0x2e040b285e2832b 0x5260c48a170292 0x1c7c0c386a50235 0x6540288a170556) (w 0xeb4277814b0ac6 0x794318833b0ede 0x1ccc0a480e514b6 0xcc206ac18901aa)) (q (w 0x6206ac0d500e6 0xdc60140e59386 0x1b6c02a89aa8293 0x61e498884882cb) (w 0xf20b1c1630e5d 0xdc61041959046 0x6be01b8558834b 0x252206ec03701b9)))) (q (q (q (w 0xa142bb41bf806e 0x7962b3803c83c7 0xf20f4c5650079 0x11bc01e41ef841e) (w 0x7de290855483e7 0xf2103c5210aad 0x14f401e420f8f66 0x88629c803c8437)) (q (w 0xbda111c5330079 0x148410b422d806e 0x8c601b8466842f 0x15e211cc03708c5) (w 0xf4c01e4245806e 0x9be1ed803c84db 0x165a139c53b0079 0xdc2324275806e))) (q (q (w 0xa1e290856e850b 0x2232144c03705e5 0x258401e428d8a42 0xa564d6803c851f) (w 0xf214bc521070d 0x14844fd42a19432 0xb0e346803c8583 0x24aa169c52114f5)) (q (w 0x14842d042d9806e 0xb86290887c85bb 0x2462177c5210d25 0x276c01e42f38a42) (w 0xbfe01b845685ef 0x317a198c0371461 0x14844f5433b806e 0xcfe2908a3a867b))))) (q (q (q (q (w 0x31d21a3c5210aa5 0x14845f443498a42 0xd4e290869c869b 0xc21b0c521115d) (w 0x14842664031806e 0xb601b802c86ef 0x9e21bfc5210bc9 0x14845bf42798a42)) (q (w 0xe4e01b88dc870f 0xf21cbc0370f61 0x148453343a79126 0xf4e01b8bf88787) (w 0xf21edc03713e1 0xdc15b42038406 0x8f6290823c856f 0x10aa01ac5210069))) (q (q (w 0xdc10c43e3806e 0xfae29085368433 0x9a21f8c52109ad 0x14fc01e4269806e) (w 0xa7e290829e8807 0xd6210ac5210429 0x1e8c01e43598a42 0xd561aa803c880f)) (q (w 0x10ba0b7c16f0079 0x12bc01e440f8a42 0x5f601b817c8837 0x110220fc03717ad) (w 0x148420a4037806e 0x10ae25d803c882b 0xdca217c5210d49 0x184401e43738a42)))) (q (q (q (w 0x78e29081e2807b 0x28a220cc3d0c3d 0xed419444499872 0x1dfc3d0836310be) (w 0xb8e1718100876b 0x76c28044518146 0x2654094812b03d6 0x38c0c480e901da)) (q (w 0x2ec4146842a8253 0x20b423c8b91064a 0x6240948a1701c6 0x16641e4845483b7) (w 0x15a40928a590a3a 0x28b45148325100e 0xde4280847d03d6 0x263c50b81db0a5e))) (q (q (w 0x624071810f0252 0xf12094c1050502 0x1dfc051432580f2 0x38c1f5842a86f3) (w 0x10f42e644538312 0x2a222bc40b0686 0x68458544618ada 0x3ec146852f0b46)) (q (w 0x10ac51785990ad2 0x3c409482810026 0xa04230823308a6 0x1b40bc41a181e2) (w 0x3c40d080c51036 0x1b40c58a38818b 0x10ec11c41798006 0xa063be86de8343)))))) (q (q (q (q (q (w 0x114e35d83590291 0xa5a230c44516f1 0xa5e19183650896 0x372191c1230145) (w 0x7cc36540dd870a 0x67405c85a68897 0x4f43f584e713be 0x4ec63388a488c7)) (q (w 0x1fac4a5813d026a 0x139c3ce8463027a 0x16ac0ce823e88c7 0x6640ca84e708c6) (w 0x2d427384630b56 0x6541a68450832b 0x8fc6138024847f 0x8fe2ae8195051a))) (q (q (w 0x10943e884f70029 0x8fc4ef851503c2 0x8cc3ce87eb0962 0x6541a684e7027a) (w 0x66414688a4802b 0x139c00a85ab1636 0x18a41bb4015832a 0x5417982cd051a)) (q (w 0x1234265423f832a 0x8fc27385170332 0x65400a82f3033a 0x65663f8238802b) (w 0x17a11fc2eb0145 0x26c37182cd8252 0xd36224801885e7 0x3c42b68aad0429)))) (q (q (q (w 0x1a8427b805103ca 0x18430f83ad15aa 0x26ec1f543ad902a 0x14420d80f10202) (w 0x2b5435084fb0346 0xeb61d6881500c2 0x2b742b682f1074d 0x1041f582f685e3)) (q (w 0xfc1788add007e 0xbde1d687d70082 0x1af417b83510df1 0x10401f81a305e2) (w 0x1a841d687d700b6 0xfe02884fb15aa 0x1bd2020c5a30715 0x2cfc006405b8c12))) (q (q (w 0xbde59a823885e3 0xeb6363886f0dbd 0xb4a20dc4ef0d99 0x2cdc39340ed81da) (w 0x109623b862685a7 0x112602f856b0fa1 0x3a452e81b90b89 0x3a450b8b9488a3)) (q (w 0x38c297812508fa 0x52c0aa849b0312 0x2292231c56b01da 0x14ba0fec1fd0d66) (w 0x16c37d40418082 0x71c1af85d90de2 0xab404f81fd03ce 0xb8c0748a5d1386))))) (q (q (q (q (w 0x1e40288189038a 0x17dc2818ac300ce 0x3b440b818901c6 0x1124231856b0152) (w 0x44c068405b80be 0x1fa074c81b01a3 0x140c25e407f83d6 0x62407185f708a2)) (q (w 0x7ac03f810501d2 0x28ba03fc87300b6 0x2ec41c140e98206 0x3a60f58aa101d2) (w 0xafc0748bb10095 0x3a40ed85008097 0x1fe02d807f00e6 0x3a640b81b5156d))) (q (q (w 0xb7c21780fb0865 0x15ac0788a170556 0x624074807f00b6 0x2a840468b0a81d3) (w 0x2adc071850115a6 0x6dc0dc814b0936 0x3b60718ba0811b 0x1fc02d808d01d1)) (q (w 0x3a617180a8811b 0x27e458585031881 0x176437781890bee 0xb1c10f8873038a) (w 0x19220a5c0e9055a 0x2b445c0800d130a 0x52c16f810b0156 0x4920a5c0e9055a)))) (q (q (q (w 0x17dc3e284510a06 0x2340a5818901c6 0x157403fc05b00fe 0x104c08c41258ad6) (w 0x18dc35586570233 0x15ac3e88bbd021e 0x49400c86a90d72 0xf0430e412580b6)) (q (w 0x249c0a5c1150dbe 0x1ba405080a70226 0x4943d6855d0136 0x7f60758966836f) (w 0x87e3a188fb0e01 0x1d62163ccab0145 0x13d45354383928e 0xc9c1908479076a))) (q (q (w 0x4e409e8bd90e1e 0x177c11c43c1827e 0x4e409f80b503d2 0x202a11cc747027a) (w 0x15742b4876107c6 0x4fc11c81a50782 0x10ec3a3813d0272 0x4fc0b886e10fe6)) (q (w 0x11f423f85a7027a 0xe0c19d41718fe6 0x1d1c21d82ad0cc2 0x6409e815915a2) (w 0x1e841b3872b0a5e 0x5c423c8139027e 0x1fcc23e847f0b4e 0x14bc32a86e082b3))))))) (q (q (q (q (q (q (w 0x13d45508019038a 0xc9c1908479076a 0x1a6c3a3870f08fa 0x4e409e8bd902b2) (w 0x32ac0518171827e 0x4f42ae8159016a 0xb1a11cc13f0272 0x4f409c813f02b2)) (q (w 0x8e437b83c10707 0x2ed211cc0b50aba 0x1cac190838303d2 0xe8c1fa87590752) (w 0xb1c0b443f58e8e 0x4f409c815907ea 0xdc440542c7827e 0x1d1c163838303d2))) (q (q (w 0x1d8409f813d0272 0xb0439542c78472 0xed427781690ad2 0xc9c19084790eb2) (w 0xb0609f81390e1e 0x4f409f85df1441 0xb0428a83a30272 0x1d1c3b0847d08f6)) (q (w 0xf040b88ad08583 0xb1c09e8139027e 0x5c42b482c082e3 0x5660ac8239058e) (w 0x1b24175852f0d5d 0x1b8423e8479020a 0x1120b8c1590136 0x15ac2b087610b5a)))) (q (q (q (w 0x1b840b88a2310ca 0x4fc3a381590136 0xefa09cc13d0272 0x124a09ec2570822) (w 0x29dc093812b0556 0xc44010807900de 0x372010c1390132 0x23cc2ec40dd8086)) (q (w 0x5661248776827f 0x5c610f87430da9 0x8409c831116cd 0x8408388e68043) (w 0xbb40958492820f 0x3c407781070052 0x8609c80990042 0x1fc2083c1390651))) (q (q (w 0x4e43f5421f8272 0x92609c83328473 0x42160c1390f3d 0x4e400340118272) (w 0xb1e09c89ca800f 0x16fa190c1390845 0x4e416143278272 0xca609c87fa8587)) (q (w 0x236a199c13914c5 0x4e45c943838272 0xefe09c8bc0876b 0x1e5a1e0c139104d) (w 0x4e40ab43f58272 0x108e09c8c3282af 0x28d2145c1390515 0x4e464244498272))))) (q (q (q (q (w 0x72609c81c888a3 0x2bb2006c1390019 0x4e449044638272 0xd5e09c835688cb) (w 0xeda233c13918cd 0x4e424843b78272 0x50609c814088db 0x1921ebc13907ad)) (q (w 0x4e417440658272 0xf9e09c83e685d3 0x98a237c13916cd 0x4e414c42638272) (w 0x99e09c82668533 0x125a239c1390925 0x4e41b944778272 0x4e609c82f086e7))) (q (q (w 0x292178c2b10a51 0x8b429481c5055a 0x1634345447984ae 0x1c2a23dc3090616) (w 0xc1423ec3fb0822 0x121638e847f8612 0x12362b487070aba 0x7a438380b50909)) (q (w 0x1c0a248c47b090b 0x1c842c48367056e 0x124436b8af110ea 0x1234242828d0e22) (w 0x125623d86d68927 0xc1424985250d45 0x124e24687110616 0x125e18583050a49)))) (q (q (q (w 0x1c1c38584c10c7d 0x1b5c35181290226 0x26c05082eb05c6 0x4a624687110926) (w 0x1c8431f8c4b0cbd 0x44c087870b0e0e 0x1c72246c0c5059a 0x1276388849392f2)) (q (w 0x1c5211fc4f1047d 0x1c7412b812916ae 0x157424b8710893f 0x125e35186ed093e) (w 0x4a438a823f0d45 0x157c17a849c847f 0x1c54185830500be 0x6bc242449d8252))) (q (q (w 0x4a438a84f105d6 0x125c351849d0e42 0x1b5c23d81e8835f 0x11fc383447b835e) (w 0x11ec11f80250e3a 0x7cc23941af835e 0x20040578a1a83e7 0x8fe0d781e90e0e)) (q (w 0xc1423dc0250925 0x28c09487150616 0x1c44276823f01e2 0xe1405081290e2a) (w 0x125464b81ae847f 0x52211fc23f051a 0x4a438a871109da 0xc2c18286d708f6)))))) (q (q (q (q (q (w 0x11ee09487150e22 0x6bc1838a530bed 0x50c23d823f0e06 0x4a438a84ed0916) (w 0x8fe38883050616 0xc1e0d7848d05c5 0xa7c11f81a700b5 0x8fc2b481af0466)) (q (w 0x1b5c0c485890e42 0x8fc0b481af0b1a 0x26c18386d680b7 0x14ac0ff8a4e860f) (w 0xc24185823f02d2 0x6bc24886d700b6 0x17dc359839a88f7 0x754243836b14e6))) (q (q (w 0x11ec181807104b2 0x26fc29581ff054a 0x124436b818902d2 0xc2c05184ef0e06) (w 0xc1c09487150612 0x16e02d81af047e 0x1c602d85610d7d 0xc142b6847d0e0d)) (q (w 0x1c7402d86bf0612 0x3104120405b80e2 0x1c60a884fd01c6 0x15b45978489014d) (w 0x50c03880251066 0x4a6240828d0b72 0x941b083870ef9 0x3520d7c56d1066)))) (q (q (q (w 0x13542fb856108b2 0x714240828d0a5e 0x4a40d78189037a 0xcd41b1810681ab) (w 0x72428d4129861a 0x7560a386e4835f 0x8fe07a818d07d5 0x3242c480cd0fa9)) (q (w 0x157c30982a284b3 0x1dac206840b0656 0xc0e2b4826b0b12 0xfac08481771869) (w 0xc0c1ec85b9060b 0xa342808019028a 0x15a43b585bd0692 0x96612c85890da6))) (q (q (w 0x24fc1b389091315 0xd2407882588607 0xc1e078834884b3 0x16e42de81450609) (w 0x1b4c2b4876b0692 0xfaa182c3070b12 0x33418243098312 0x1f5418383090032)) (q (w 0xc162c483490b7a 0x285c185c42315ed 0x277428e84c50556 0x102c1a1843d0696) (w 0x103439181a70192 0x233c00285690b12 0xd2407983d90872 0xcd40628018866b))))) (q (q (q (q (w 0xd242de8259060a 0x964005823e84b3 0x102a11fc56d0692 0xba4029851d0326) (w 0xa34265850100fa 0x142cc83d90ad2 0x270c1848a17012e 0x15b42c487230692)) (q (w 0x14c22b419386ce 0x142cc85690616 0x285c1f58097085e 0x15b439183490556) (w 0x64c1b3836d0b12 0x14c238815c80a7 0xd2455b834901e2 0x15b418383ea80a7))) (q (q (w 0x14e1a480530672 0x25e0a285690ed5 0x334084805117cd 0x640bb85b901e2) (w 0xce409385bd0312 0x14c1a4818d0e46 0x5762c4856d0da6 0x334030c0610211)) (q (w 0x6404b815c8327 0x14c1a485bd0312 0x25e2c4856d0da6 0xe8c5b880830a35) (w 0x16e43be838d04d6 0x14c262835f047e 0x42404b83670e6a 0x1d442c4834901e2)))) (q (q (q (w 0x3243ea40978b12 0x14404b415d819a 0x634078815d0212 0x14e2c4834900a6) (w 0x14c1bb85690519 0x2d5c6324097804a 0x319430e811105aa 0x20cc0b289a100aa)) (q (w 0x16f400c8279012e 0x204454f81fd004a 0x257204bc0510b1a 0x4440b2c6dd074a) (w 0x7740e0861d02aa 0x31940b9822d038a 0x16342b683590b7a 0x5920aac025165e))) (q (q (w 0x2cbc0aa85690226 0x1b7c2b68359004a 0xfe20aac8110b1a 0x1f042248165885a) (w 0x1b9426c84711336 0x2a7c0fe809702aa 0x14c2c68811081e 0x1014124409780a2)) (q (w 0xcea0aac3670742 0x49c1f5423f855a 0x33c06480f11112 0x32433d4249812e) (w 0x33404b82490b1a 0x6541b04249812e 0x25c05f89150876 0x25e124858d004a)))))))) (q (q (q (q (q (q (q (w 0x63407a86990c09 0x14c124836d012e 0x2fe4ab8988812f 0x2ac5738a170019) (w 0x2fc40640ab8312 0x1b344f18be6817f 0x2fc0ad822f03a6 0x16e42b685690abe)) (q (w 0x1b8c1d286e4817f 0x1b7c35d863b0dd2 0x174c36641958136 0x2bd2117c76f0df6) (w 0x36c0058005021a 0xbc437240db818e 0x1dc437d86cd0ede 0x16402b85da8493))) (q (q (w 0x69c01b405780b6 0x4140ea8b98806f 0x83c15540598136 0x6241318bc515a6) (w 0x75642680ed01c6 0x31fc374814b0141 0x1b7c04d82f90226 0xeac4e6414b8136)) (q (w 0x454087861d0cb6 0x26c0a586eb0dbe 0x81c2c3414b8142 0x6241e4860b0582) (w 0x12cc13e81d501c6 0xb340f580a1070a 0x38e09b814b022a 0x69c0828125050d)))) (q (q (q (w 0x38c0ea8135018a 0x3b2071c14b03d6 0x52c0f580e305f6 0x38c13180ec81c7) (w 0x18e2071c1eb0296 0x3b65de863705d6 0x2be400b841303f5 0x4d608280e301da)) (q (w 0x52e08280e30385 0x1ada0e1c2eb0da1 0x10642af888505d6 0x3b457c81350296) (w 0x1962071c10501c6 0x138c17586d3139a 0x2841c28523021e 0x41457c811501c6))) (q (q (w 0x46c02885c4826b 0xb1440680b7042e 0x73407885c1026a 0x2841c281150a46) (w 0x48205bc10501c6 0x9fc08a80b7057e 0x3140718105039a 0x44c2af8194816f)) (q (w 0x2dc08280e30ad2 0x4862a18802816f 0x44c31d8a4508bd 0x5c1a381b705e6) (w 0x17c35d81cd1796 0x4d6082809b016e 0x18ec36f84130411 0x1aec00b82f30226))))) (q (q (q (q (w 0x41402f81cd0136 0x4d605b81350aba 0x1b7c2918cbb0461 0x38c0508385022a) (w 0x52e089809b016e 0x2664055804b0519 0x4d40718501145e 0x129a025c14b01e2)) (q (w 0x3b44658af90826 0x5c071804b0506 0x12e05b8105022a 0x1cc0ed40b782d2) (w 0x2dc16685010532 0x70c35b413581c6 0xa0c02580b513c2 0x45446580ed01c6))) (q (q (w 0x3b6082813515f2 0x2dc05a81130329 0x414076804b01c6 0x5ac0a881fc8097) (w 0x26c35d80671482 0x12c08087af05c6 0x2dc2fd861c816f 0xcbc36f83ff015e)) (q (w 0x2be050809b0dc6 0x284057828100b1 0x26c02582e30d76 0x26c2b686ba80b3) (w 0x2efa050c04b05c6 0x29c02c85610136 0x26c17186bb0142 0x26c35d856b0096)))) (q (q (q (w 0x1aaa02cc04b05c6 0x15ac001809b808a 0x12c17285610d6e 0x18642fd86aa8007) (w 0xc422881300c2 0x12c17282e31642 0x30fa001c05901e2 0x44430c898d0bf6)) (q (w 0xb942b0856d0006 0x26c35b40038096 0xb9400180050ac2 0x902001c56b0096) (w 0x16440d860d0206 0x164408800300e6 0x1644e180028137 0x164078809b048e))) (q (q (w 0x12c074881c8007 0x12e15b80038006 0x109202cc0030145 0xc10c82690756) (w 0x2861b887328137 0x1d2c1fb84e50059 0x2de0018236815f 0x38e16581830679)) (q (w 0x3a602886351681 0x28a076c4f500b1 0xca2080c0031342 0x5a43bf413586ce) (w 0x3ac01280a3119e 0x1dba0a5c00304de 0x10ec1f1416b87c6 0x1cfc13780eb0866)))))) (q (q (q (q (q (w 0x52c0f4874b0ede 0x83c49c84028297 0x10e40a58013000a 0x52e00580eb04de) (w 0x5aa0cac00306f1 0x46c21d877f0aba 0x148c028872f0866 0x44407581090e96)) (q (w 0x14005801314ee 0x1dba0b5c73f013e 0x1643bf855d130e 0x6ec001864d1342) (w 0x1cfc0a581ff0d9a 0x15ac3bf416b82d6 0x52c4d080a3036f 0x620b5c00302d6))) (q (q (w 0xc19f41c3872a 0x7562b4877e839b 0x52c4d0816b0146 0x27c07588cf0006) (w 0x76e075840882d7 0x9ac3b18041145d 0x52c2b4828d00b2 0x106075855f0ede)) (q (w 0x15c20fdc21d131d 0x29b400c817701d2 0x1bec4cc81fb0a02 0x15a43b2828d0082) (w 0x140ff814b03aa 0x76c10886cd0872 0xc0b580eb013e 0x4c08a81528083)))) (q (q (q (w 0x3a604f80050016 0x75600181890699 0xa32074c0eb01d1 0x75407484cb1762) (w 0x52c4cc8c6109d6 0x3ac04f8907041a 0x2eec2ae876e81d3 0x1bec3b8843b0cda)) (q (w 0x38c04641d5851a 0x2ac280828d03aa 0xe2c0a581c3034e 0x1040748211041a) (w 0x3ac04f816b03b6 0x444272408d8006 0x14009850d02a6 0x27c005838b0876))) (q (q (w 0x1dba071c74b01d6 0x168c29484cb0c16 0x38c5178189055a 0xe2c046805f0df6) (w 0x3ac04f82110d9a 0x236001804102d6 0x19343b78321185d 0xab46308bcd0a52)) (q (w 0x9ac366833d053e 0x13142d340e98006 0x10e448380e9053a 0xe4c316826b0df6) (w 0x234135805f0e96 0x10ec0ed872f0082 0x5ac1c58211041a 0x140488a77013e))))) (q (q (q (q (w 0x52c075800b0026 0x11444a2864c8083 0x57c19d81c502ea 0x157425b86cd046a) (w 0xc39f80190ac2 0x1b342b58044811b 0x2343b780918a52 0x60c1568c610066)) (q (w 0x1415582a7176e 0xe4c31686fb0666 0xe2c21d826b0e96 0x233c39780131386) (w 0xce001814b01d6 0xaac0bb84c5017d 0x15b404b855f0d8a 0x10e40fd84470066))) (q (q (w 0x640a5826b0716 0xc07580411386 0x23600180908067 0x2343b78035015d) (w 0x169201ac2ad0852 0x1401a8435098a 0x41c1ec873f0296 0x3ac494801307aa)) (q (w 0x2edc0c18c610e96 0x1bec02082ab054e 0x3ac01983d900be 0x392019c14b04d6) (w 0x328201ac00309ee 0x52c4d0800b08ea 0x81407588cf079a 0x1e2a046c14b0dca)))) (q (q (q (w 0xab409f80918132 0x2fe001809f126a 0x2fc37d8113015d 0xf6439f80eb06ce) (w 0x2640348810815f 0x24404640af815e 0x15ac366408d815e 0x2c650808d051a)) (q (w 0x233c0a580af0122 0x17c071408d81d6 0x52c1c583f3040e 0x2461068041013e) (w 0x16641f9855f12ad 0x2bc5178090815f 0x3ac15380eb0082 0x1cbc01a80a28123))) (q (q (w 0x2be00180eb011a 0xcc05fc2dd0865 0x3ac048814b015e 0x1441af8644815f) (w 0x23454b8ba50aba 0x7dc16e83d90e7e 0xb2405783d50066 0x28c048814b04d6)) (q (w 0x23439780eb006a 0x2fc02040338006 0x3ac0488033013e 0x52c08080338296) (w 0x6ec2b4873e806b 0x10604680350efe 0x52c06982550d0e 0x24636680330dca))))))) (q (q (q (q (q (q (w 0x19b41e9855d0d89 0x1b94048864d0216 0x23401a877f0066 0x6dc01a40918df6) (w 0x96c34340a3811a 0x1b940a5864d0082 0x15743b786cd0066 0x23401a877f0146)) (q (w 0xce05180910226 0x2f8201ac3db0c99 0xc29440418006 0x24600181ac811b) (w 0x1762051c0030459 0xc14440af8006 0x38e001823a817f 0x24ca072c0031071))) (q (q (w 0xc50a40e98006 0x602d80008203 0x17ca09fc05b0be1 0x16c18a414b80b6) (w 0x54e001899e80b7 0x2c5200cc0030031 0xc458416b8006 0x70e0018a10835b)) (q (w 0xe5a0eac0031835 0xc20f41db8006 0x7ee0018c4683ef 0x6fa0cfc003033d) (w 0xc09e41bf8006 0x81e0018322827b 0x922104c00308f1 0xc01b42118006)))) (q (q (q (w 0xde0ff80b68007 0x1cea0ffcacd0bc5 0x31403f4219870a 0x876277805880ff) (w 0x3bc17380210871 0xa34239422d86d2 0x8b45d4825e846f 0x8ee51f822d0256)) (q (w 0x2d22120c02500b1 0x194c05887451916 0x271402442478e8a 0x1a7c45c83810faa) (w 0x28dc39180f1174a 0x13cc12081588093 0xe241af80490462 0x6408584f3065e))) (q (q (w 0x1d141d58247137a 0x1263a283ab15c6 0x1d141b885610eed 0x12602486d30756) (w 0x162123ca651765 0x1f7c02c4249857a 0x1f7c59682bc84b3 0x98e262862484bf)) (q (w 0xee149803b17b9 0x9ae399825b0c85 0x9fe4c583670475 0xa0642484ef0bf9) (w 0xa0e250855d097d 0x2e32144c5890095 0x5dc0a180e3148e 0x143c26440e3840a))))) (q (q (q (q (w 0xc5c14184a10382 0x4ac071830f061a 0x1fdc0b48127081e 0x44c32040e38cf6) (w 0x15d438f825b0d12 0x128c3e087d50a86 0xa0e095830f0e3e 0xe62140c28100b1)) (q (w 0xc5c140806b0796 0x103c18c830f061a 0x6e4250855d0506 0x49c186812b01c6) (w 0xc3c0958a030466 0x15ac360406b824e 0x71c0b4812700d6 0x1ae093830f0622))) (q (q (w 0x280a071c58900b1 0x4ac093830f07ba 0x6e453f81268373 0x17f20dcc1270e0a) (w 0x1f0438f84d512a6 0xc3c09580250f3a 0x37c22a805909e6 0x71c3ec88890fde)) (q (w 0xc64187831b0622 0x17d40dc84f3024e 0x8d41a2406b80d6 0x62c5c442818c9a) (w 0x1e64210829a8317 0x3a615880e88507 0x1ba463f88030c75 0x7560e281d48533)))) (q (q (q (w 0x16214dcc3900b1 0x14c02c429d84ca 0xb0627881a4856f 0x162164ca2d0031) (w 0xb363a582cb89da 0xffa16ac1ed0031 0xe8c22e839f0656 0xb8e2a185e685bb)) (q (w 0x15da05bc0b1016d 0x78400c42e58a86 0xb9e21d85ba83c3 0x9840a985910bcd) (w 0x120c0d6415380b2 0x2ae055801885d3 0x76206ac0d50031 0x620ecc10503be))) (q (q (w 0x2bc400c41df84fa 0xbae3be883284fb 0x4c187806b09a5 0xbce51586ca85e3) (w 0x1d2217dc2bb00b1 0x7b40d742cd859a 0xc1615680ae83db 0xc1e33083e30e65)) (q (w 0x2fea184c43b07f1 0x874372426184c2 0x15a45df421d8db6 0x4a61ef81288617) (w 0xb62186c1dd0145 0xd1431e42d983ba 0x11dc1f48332862b 0xdfc052894b020e)))))) (q (q (q (q (q (w 0xc5e11c89d2820f 0xf8a18cc34900b1 0x9fa0fdc05903f6 0x23218dc46d0472) (w 0x106c361432382e2 0xf8c183876e8667 0xcd64688750860f 0x1ba219cc1f70edd)) (q (w 0xa340e5433f8412 0xd0e59780588397 0x1621a3c0490c65 0xd6c057434b8776) (w 0x73e21d81ce815f 0xd36494894b0585 0x23c42d582230bc1 0xd3c312422389b2))) (q (q (w 0x10c21a7c4d90f7e 0x6bc11c83750446 0x136414a894b182e 0xf8c07089e4835f) (w 0x7b400c40e186aa 0x10ec1d1827e83db 0x62111c3e306e2 0x1644046435b97de)) (q (w 0x13b441d43638aee 0x277412343698f4e 0x7a426c831b08da 0x13cc331424786ce) (w 0x12e414a81c886d7 0x162c3bb41c989b2 0x303c38043758dd2 0x323c0cb80a486ef)))) (q (q (q (w 0x305a052c5e1114a 0x23b20cbc4d90516 0x1d2a1bcc4d91352 0x1cca1c0c72709de) (w 0x28e21c4c76f09de 0x25121c5c3a1147a 0x3b436542e985d2 0xe5e1238122872b)) (q (w 0xbc212dc25b0489 0x2472178c009001e 0x11b418d84d913ba 0xd841c080588637) (w 0x3bc1b682148733 0x9ac0f140ef8016 0xe6e1a2864684d7 0x31fa1cfc1050151))) (q (q (w 0xecc1188cbb0abe 0x5521d0c6e50c3a 0xa34143847300f2 0x1e446688fc82ab) (w 0x182c14b84730777 0x9e21e5c3670abe 0x6941d043dd80ea 0x23f21d0c1150226)) (q (w 0x11cc264893f06fa 0xd9c1dd437d86ce 0xcc48585fc8777 0x6423984f10932) (w 0x5542b482970776 0xd9c11681050796 0x287c547823a852f 0x17f21efc36700f2))))) (q (q (q (q (w 0x64278803307ba 0xa5c1be828d07be 0xf7608a822d0742 0xa5e1b0829700b1) (w 0x1d3c00c84f10201 0xdf4146855d07be 0x1d2c08a82970ea2 0x23f400c429787ba)) (q (w 0xf7659a823086c3 0xe843bf855d0ad2 0xa5c08a85230226 0x239a14bc2970732) (w 0x2514016832b0206 0x7a41ee402d86ce 0xf7e08982970743 0x129419586070031))) (q (q (w 0xecc318891d0776 0x262c2fe432b8746 0x1544491832b0066 0x7a41ef83a30f2a) (w 0x90414b811502d2 0x1e413b82308657 0x7a405a8785166a 0xa5c195811302d2)) (q (w 0x148c08983a084ef 0x90414b8277022a 0xa5c13b81690efe 0x22ac1e6813484ef) (w 0x67c05887e707fa 0xe140f480a7166a 0xd1209ac6470e1a 0x281c0f480a7065e)))) (q (q (q (w 0x44c3238105026a 0xa743a487ff0e9e 0x19d209ac24102d2 0xa5c13b813502d2) (w 0x10440d089d2826b 0x3e607c88c4833f 0x2afc09c86170649 0x7ac1688c171296)) (q (w 0x1ba207fc0a501fe 0x68209cc63b04b6 0x2e423888f1166a 0x5417c80ff051a) (w 0x68608a8113026a 0x9a402c802d0309 0xc640f480a7166a 0x68408781150226))) (q (q (w 0x1ba42a18298805b 0x3ac0dc425b8dd6 0x87c2398a8b01ee 0xa3407bc385045a) (w 0x6e60d08105050e 0x87e230836b0cd5 0x96c0dc82bd0f22 0xb40d0810f0226)) (q (w 0x7a408982f6805b 0x9b41c141b9805a 0x10ec3f7827f0f36 0xbfc01681350372) (w 0x45401681e9014e 0xae2016c1a1021e 0x15cc01581b980f2 0x96e1b38473123e))))))))) (q (q (q (q (q (q (q (q (w 0x44c09a82778abe 0x9fe146802d021e 0xb4a14bc55f0059 0x3e204dc2690136) (w 0x118c41088c7055a 0x6410281eb03b2 0x29c04d8bcf0fbe 0x4d4082827f052e)) (q (w 0x68408781150226 0xb405a802d004a 0x13643ce831a805b 0x126453e847281f3) (w 0x3ac08188e70682 0x8b443f809d1172 0x43c01680f906ce 0x10ec198409d826a))) (q (q (w 0x31e407f8b9113a6 0x454089801505f2 0x3e604e8135005a 0x40e32988830eed) (w 0x4542b482ff014d 0xb407c809d021e 0x29a016c02d0aba 0xbf41fa409d835a)) (q (w 0xa3405c88f1162e 0x454386801501fe 0xa3407b825a8173 0x3e40f4809c81f3) (w 0x13d400c81b90286 0x1d24323874f053a 0x2d41468276813b 0x43c05c8113013a)))) (q (q (q (w 0x27605c826505f6 0x1ffc2b483ad014d 0x191c04e855d02d2 0x41409a802d0226) (w 0x3c18788c0805b 0x1294140409d8626 0x3e60d3815e8173 0x6207fc17f0031)) (q (w 0x54400c41358312 0x1de03b80188287 0x1ea039c0730031 0x6f400c407b834e) (w 0x57e0e0801882a3 0x63a0bfc1e70031 0x69c0fc4189834e 0x6860d38784831f))) (q (q (w 0x62036c06d0031 0x1e400c406780ce 0x6b60da801880f3 0x19da0dac1a710e1) (w 0x69c50141b9834e 0x70653e8018837b 0x620ecca7f0031 0x200400c41e78c52)) (q (w 0x7e6234801883d7 0x6212dc6850031 0x15cc00c42699486 0x9fe569801884ef) (w 0x11ca140c1a718e5 0x170c00c4297834e 0x9e60d38278853b 0x84a052c1a70149))))) (q (q (q (q (w 0x17400c4213834e 0x18e031801880bb 0x62006c00d0031 0x270c00c42b9945e) (w 0x7fe0ff801885a3 0x62054c0a90031 0x14bc00c4147828e 0xbde4cd801885a7)) (q (w 0x6217cc5ad0031 0x7c00c42fb87ae 0x1360268018803f 0x62192c1a70829) (w 0x10ac00c432b9482 0x80610080188663 0x621a0c5010031 0x9c00c436b9416))) (q (q (w 0x1f603e8018804f 0x620b3c1a702cd 0x140c00c417982f2 0xbb617680188707) (w 0x62062c0c50031 0x1c400c407f80fe 0x36e0d380da80e3 0x620c5c18b0031)) (q (w 0x100400c439f873e 0x6be0d381ae8743 0x8da0f9c1a703e5 0x287c00c41a7834e) (w 0xe2e1c58018846f 0x621d6c3bb0031 0x1bc5c140198506 0xa0e18982f080df)))) (q (q (q (w 0xc6c3668885094d 0x18e408a861b0d8e 0xb408286c10226 0x44c19b863885e3) (w 0x186c17886c30756 0x41401686c7022a 0xc4c12086d08627 0xe7c17886c309ee)) (q (w 0x112a178c02d020a 0x2d6c30584f5173a 0xd9c05481bd00b2 0xacc09186c7045a) (w 0x48e32c86bb0da6 0x111409183930d85 0x196436382f10da6 0x41408a861b021e))) (q (q (w 0x13d4054402d805a 0x5a091c1050d96 0xac1b541bd98aa 0x55611981548567) (w 0xbc601681a50da9 0x4443bc43138efe 0xb2c1d2830d12ba 0x95c36f86e30dca)) (q (w 0x5543bf81a50626 0xb2e0aa877f0686 0x1b5463288e50291 0x55419f8313805a) (w 0x82418943378596 0x522165c2cb02aa 0xcdc2c682cb0f22 0x88c00b415582aa)))))) (q (q (q (q (q (w 0x31fc09c42cb83d2 0xc3430e86df0222 0xb411981730daa 0x1b9437186e9094a) (w 0x1bfc16586f48273 0xc4e0aa8233005a 0xcde11981550595 0xd9c2ee81d504b5)) (q (w 0x55419b874b03d2 0x75603c831304ae 0x754189833713ed 0x101c16d85ae83ab) (w 0x57c1db806507de 0xca407f802b04da 0x2a641c585dd0472 0xd9c4558b1f11ce))) (q (q (w 0x1e404e802d03d2 0xcea015c1550466 0xd9c54c8671055e 0x754015876f03a6) (w 0x187a015c1390626 0x18f41aa8111094e 0x1be437a86fb074a 0x7a40de4065805a)) (q (w 0x4e6252809d8466 0xea40aa81e902f9 0x19409c802b0e5a 0xc34313413982aa) (w 0x4441cd8736837b 0x7a439b832f037a 0x95c09c87490e4e 0x4e60aa802b00ca)))) (q (q (q (w 0x8c429181110171 0x2741aa81e9002e 0x19409c874b0eca 0x196119802b02aa) (w 0xf7408583d30ce1 0xea401686ff03d2 0xac3b7874f0e66 0xae03286e902aa)) (q (w 0x9bc51b80510235 0x19c204ec7a90c02 0x444085863105b2 0x1bfc374802b1186) (w 0xae032876f005a 0x1bd2032c34f04d1 0xab4046802d06e2 0x1941d183b90cca))) (q (q (w 0x7a400b828309b2 0x19611981550056 0xe8c1d5881f182d 0x1bd437884110462) (w 0x5c0328209005a 0x8cc0aa802b03d2 0x2e6141824680cb 0x8a4115802f0471)) (q (w 0x2ec00689d3007a 0x2cac04e807305ee 0x7b431883ab0462 0x2e43998791052a) (w 0x5c50780650e9e 0x554119817903d2 0xac14184d9002a 0x1963c38016807b))))) (q (q (q (q (w 0x1be405c86f102b6 0x11ac0aa8233005a 0x276015803d014a 0x27604e82090055) (w 0x2e439981e900c9 0x554119809d0ed2 0xac01e80a508d6 0x1bec0b683768057)) (q (w 0xdf201ec02d0daa 0x842032c02b051a 0x7a400b803d027a 0x8cc015802d00ca) (w 0x21c1484065859a 0x2c7c18685dd04b6 0xd2462781e906ce 0xf412b807900ca))) (q (q (w 0x2d5c62740658056 0xf412b80650006 0xddc37d403d8056 0x1dfc015802d0daa) (w 0x4441484065807a 0x14c448d830d030a 0x95c0ca8265189e 0xf6015803d00ca)) (q (w 0xac01e83750695 0x1c042c58058807b 0x19601686d50056 0x1be403284f5003d) (w 0x1c042c5859d005a 0x7e015802d0daa 0x5740f580d90031 0x66375820500f2)))) (q (q (q (w 0x19612b83d30ce5 0x2c41ed82dd07c5 0x5c032810b0ca6 0x1bac03c82330032) (w 0x76406f846e8033 0xba4329409d80f2 0x7a400b80650216 0xac375876b0032)) (q (w 0x1641198179003e 0x7f40d982b28033 0xa342378b1f11ce 0x196a032c07903b2) (w 0x7a46618997013a 0x6400f803d00ca 0x6600f801911a2 0x1b8a032c0ed0ed5))) (q (q (w 0x6403288d101da 0xd8a00cc01f0056 0x95c37581e91986 0xd2416540658692) (w 0x6601582330032 0x964468802b0492 0x7a204ec01f0032 0x19400f40b98692)) (q (w 0x1462032c02b013a 0x224251810d009e 0x19c195801d048a 0x8c414883a305aa) (w 0x5e405c81590092 0x762c58531022e 0x740a281610119 0x6404e853100ca))))))) (q (q (q (q (q (q (w 0x95c01e802b0466 0x5dc3844019803e 0x761b3846f0716 0x7c00c83350dbd) (w 0x2fec3bb40198056 0x1e4403c801c803f 0xac438f823300b2 0xac37483750eee)) (q (w 0x3b401680190dfe 0xac00c83750ed2 0x761e9866c8033 0x62015c20b0629) (w 0x444057403d8482 0x5b4334810b06d2 0x21ba024c03d005a 0x124325804f84aa))) (q (q (w 0x157c00b80b509da 0x5b433482330032 0xf2a024c03d005a 0x2a4a032c0b50222) (w 0x19432684e51382 0xf43bf80790092 0x8cc00c855f002e 0x12600c80250006)) (q (w 0xd9c181844d0475 0x12401e877f00cb 0xf600c80b5051a 0xa0c1c2894f0281) (w 0x9d403e8a0c8093 0x1324288825a80fb 0xd9c07b8b1f04ee 0xa34024808980f2)))) (q (q (q (w 0x6405a8019007a 0x12600c80b5034e 0x119c156854d162d 0x5dc4a5829302fe) (w 0x185c26c88a5058e 0x64403e408d8506 0xa4c0bb811f0996 0x1ca432183210076)) (q (w 0xa0c14686170466 0x94c12682b1040a 0x96203ec687049e 0x27600c8049004a) (w 0x17b412f81d702f5 0x1f404580b30002 0x157c00b886d0076 0x23415e82b10466))) (q (q (w 0x64012828d040a 0x34c341802d11ca 0x12401e81110c46 0x27400c802500b2) (w 0x164472804f0c86 0x2740168049004a 0x8cc00c855f002e 0x2734085866a8003)) (q (w 0x192c088862b0756 0xaf4027800109e6 0x16415d88e5011a 0x157c00b809d040a) (w 0x640128233005a 0x2d41468049007a 0x9402481bf0032 0x95405f40018032))))) (q (q (q (q (w 0xbb4075846e8033 0xd9c141823700f2 0x10ca01dc001045a 0x2a5c4ae801705ce) (w 0x7040fe81110ad2 0x1de4033805d00c6 0x87405181c503ba 0x1b7c36a81730dca)) (q (w 0x69401ec02d0db2 0x126000803b0466 0x1bc2027c5690001 0x1bfc37a86fb0952) (w 0xe041b8838880c7 0xec08685230092 0x95c09e801c80fb 0x1f402483810712))) (q (q (w 0xf42c6801700c6 0xb4000803b0466 0x66c05b401d809e 0x1b7c08582988077) (w 0x5c40c0865a807b 0x1bac2a1803d0692 0x1b7c37486d50412 0x179a01ec01d005a)) (q (w 0x5c16b8b170a82 0x541d0856915a2 0xb8c00b40498466 0x8cc02485690e02) (w 0x124085857c8093 0x5a024c6ff0466 0xe842b48ad1033e 0x4119802d002a)))) (q (q (q (w 0x13c2308700809f 0x1bfc37a80490cba 0xf400e802d0002 0x3a408581028093) (w 0x8242b4801704ae 0x824191404f8466 0x740168001009e 0x274a027c049007a)) (q (w 0x541d08b81089e 0x7c08588c2802b 0x22fc4764015802a 0x13643a7831b06fe) (w 0x19c41e988c30222 0x9a4094805a803f 0xec439984f906c2 0xa141d183af0756))) (q (q (w 0x2fec46181110c62 0x5400f8777190e 0x694027875f0e9e 0x4240803d0092) (w 0x56141801d09f6 0x1ba436a87a50dc9 0x1bea00ec02d002a 0x7401680150582)) (q (w 0xf60d1822e803f 0x163405181a90291 0x74024c01504ae 0x163400a8339003e) (w 0xd9c10a401d803a 0x11c1e0401f81be 0x118432e836701be 0xbc4420831b0e02)))))) (q (q (q (q (q (w 0x1b5400e80150dea 0x13e01680010dfe 0x69437482090631 0x1b6a02dc04f003a) (w 0xb94375407d8636 0x5cc36f830b00fa 0x1cca03ec02d0dd2 0x13dc02782090636)) (q (w 0x22e00a801d00b6 0xf02046c3bd12a1 0x1d413c409d81be 0xdec06081888147) (w 0x55c45c848f1802 0x274051823b0f52 0x8b41b38297008e 0x1f404580490e66))) (q (q (w 0x13c00e80010466 0xa0c00a805b09ee 0x42ae800102d2 0x5607581ea8003) (w 0xd6a00ec1c503b5 0xeb458f85dd010e 0x253c2b6807906ce 0x19400080a9051a)) (q (w 0x7940544047851a 0x11e02380498002 0x15ac027c0010151 0x114a023c04700b7) (w 0x540e0407d8002 0x76403c822d03f2 0x1e60e58046802b 0x1e41468089008d)))) (q (q (q (w 0x11e02d804f03ca 0x436882cb0d8d 0x1e602381a100fa 0x11c03c80430005) (w 0x11c00083948007 0x1b041ac83968087 0xe00180430002 0x1143a4404381ba)) (q (w 0x11c02184f50ed2 0xe8c0be40798006 0x11c02184f50ada 0xe03c898b0006) (w 0xb435e83591855 0x1b3402381f30002 0xa021c0030002 0x10e02180798ad6))) (q (q (w 0xc6c11d81cf0da5 0x1af402380a306ce 0x1b4436086bb005a 0xc02381f30002) (w 0xe52001c0790086 0x401280470aba 0xe00185610006 0xc000833308a5)) (q (w 0x1641c382ea8087 0x6dc021856d0006 0x652023c0430006 0x10c02389a10ad6) (w 0xe6402185610006 0x1ec51b40438006 0x1260218048808f 0x6c203cc04303d1))))) (q (q (q (q (w 0x21e001802d044a 0x1294088852307a1 0x22639982270e5a 0x104459a81111979) (w 0xea4197838f0462 0x21c04483a902fa 0x29c00180491872 0x940fb407980f2)) (q (w 0x5a203cc04900f2 0x79203cc0790086 0x15c0a540878086 0xdbc04783e10722) (w 0x31ac18383fb06be 0x29c572823501c2 0x1a443b284170ada 0x4366872f0eae))) (q (q (w 0xc0248c390086 0x10c0b480790ede 0xc14d80488087 0x1b1a021c043004a) (w 0x10e0218001010e 0x126001800105e5 0x1aa02bc00108a6 0xb2402e87f511fe)) (q (w 0x19c0af80570286 0x42202ec04305aa 0x1fd40bf800d02ca 0x22940c58379035a) (w 0xc0f384d90f82 0x87c15e400d8086 0xc643ef87910576 0x1f62035c0030216)))) (q (q (q (w 0x98405e4079808a 0x23943ef8791057a 0xd2402c8003005a 0x15c146800d00d6) (w 0xd2426d400d80ba 0xa34021802d014a 0x360068003179e 0x4fc096405780b6)) (q (w 0x1b0c1ac839c80b7 0x15c0018001005a 0x15c2b5800c80af 0x342b0807c801b) (w 0x15c2b0804880af 0x17d2006c00d0aba 0x228a025c8490096 0x7240f88b910612))) (q (q (w 0x186c0d784d9014a 0x7a43fe82310756 0x13c00186c30086 0x401686bd0d8e) (w 0x1240008207001a 0xb400681e4805b 0x1bd407e83e2805b 0x340b440438dfe)) (q (w 0x3600680b5005a 0x12a016c3470ed5 0x9400780130006 0x1b0400480450e3e) (w 0x34386800d0002 0x3400086c10ad6 0x9f403b812a8003 0x8041b3838b0542)))))))) (q (q (q (q (q (q (q (w 0xa340f28001026a 0xe000836704fa 0x2004c4370001 0x7bc000400d841a) (w 0x4e15f8000801f 0x2012c1830001 0x4d40004045831a 0x12e10780008093)) (q (w 0x2027c0f50001 0x3c4000405781e6 0x1ae152800080bb 0x203bc2a90001) (w 0xb3c000407d854e 0x2261558000810f 0x2045c2c50001 0xa84000408f851e))) (q (q (w 0x28e4cc8000813b 0x2052cab70001 0xbbc00040a785c2 0x2be58880008153) (w 0x2059ca270001 0x9c400040b79116 0x2f61da80008173 0x2060c9d70001)) (q (w 0x262400040d395c2 0x37e5db800081b3 0x2070c27f0001 0x107400040e98426) (w 0x3b64c1800081d7 0x2078cc9f0001 0xcf400040f3874e 0x3de15c800081eb)))) (q (q (q (w 0x207ec9f90001 0x234c000410385a2 0x46e0ff8000822f 0x208fc4650001) (w 0x51c0004129974a 0x4d61018000825b 0x209cc2d30001 0x1f14000413d847a)) (q (w 0x5160e38000827f 0x20a3c6b30001 0xbec000414985f2 0x5561f580008297) (w 0x20a6c14d0001 0x24d40004159984e 0x57e14f800082bb 0x20b0c16f0001))) (q (q (w 0xcc40004165901a 0x5be1a0800082db 0x20b8c2670001 0x17c0004027804e) (w 0x5ce50b800080bf 0x20bdc8630001 0x314000417d8356 0x1fe03f8000818b)) (q (w 0x2092c1250001 0xbd4000403f807e 0x1c6038800082ff 0x20c0ccb90001) (w 0x2ac00041839022 0x2a6422788ee8003 0x51c4524087810e 0x1d4401687348157))))) (q (q (q (q (w 0x52c1468070805b 0x1c6024810301e6 0x4cc01381430495 0x1ac05582df0172) (w 0x15c07081e1017a 0xa7408f8071009e 0x1802013c1050092 0x314143406b80f2)) (q (w 0x5b4039800080e3 0x1c402e807982f2 0x354047816c80e3 0xc43bf874900b2) (w 0x17400a8027025a 0x60200ac0710292 0x4081807300da 0x29b41e481de804f))) (q (q (w 0xc9c2d180fb08aa 0x10bc08d81390866 0x5cc146835300ce 0x1e4000810301ee) (w 0x17400a80c50092 0xc604380b28003 0x422000c0030001 0x158400040038fea)) (q (w 0x5cc0084001802a 0x3e00780de802b 0x5a015c02b0dfd 0x1fc0b4404986e2) (w 0x1b600080ff00cf 0x3d40ce849b02a1 0x314092815f02de 0x40b4800100da)))) (q (q (q (w 0x1b409d806680db 0xe0c09840678002 0x15c027800101fe 0x1b61c6872680af) (w 0x19e000855d00cd 0x4062804d0249 0x136000816900ce 0x3140928057004d)) (q (w 0x40b48001009a 0xa1c1e7815a8003 0x4452810702ee 0x7140e14027851a) (w 0x50416381771296 0x13600088a509b2 0x15e1b68045099d 0x1da004c0090165))) (q (q (w 0x245402780570b46 0xad405f404f808a 0x2f3c071405784ba 0x41435386f480cf) (w 0x1ce093815480e3 0x1de2b0855f002d 0x1e6000807b0f55 0x82c31e83e515f9)) (q (w 0x21e1fb807f8dea 0x40e983050181 0x2ae622817a811f 0x2ce0e9823f01e9) (w 0x169c25b857f02e9 0x940dc84c5077e 0x4f421781450166 0x2ac00681d30156)))))) (q (q (q (q (q (w 0x42402880810106 0xd5c04381d3011e 0x3e403980330222 0x4f42ae80770002) (w 0x64366400d9252 0x1f415685e90c9a 0x21c26280af042e 0x140888155042a)) (q (w 0x1dc1fb8001001a 0x472006c05d0aba 0x1ec039814d146e 0xefa040c00100f2) (w 0xb1c084835d096e 0x131405d8321015e 0xc44948215023a 0x2040028155004a))) (q (q (w 0xf1c03b83f7027a 0x362b0805d001a 0x403d8b4100e5 0x322c57d4077827a) (w 0x1d44047ca5f0da6 0x2ce00b858907e2 0xadc00b80871856 0x162043c0330222)) (q (w 0x1cc08881930166 0x34000813d010e 0x19c01640878aba 0x157400682b700cf) (w 0x158402e8001010e 0x27c02880aa801b 0x27e09e8072810f 0xd9c5d4867902f9)))) (q (q (q (w 0x27c43580b9812a 0x2f62ae828d001a 0x864538021119d 0x158402e800d017a) (w 0x342ae81a0801b 0x116c0ad400d8002 0x2f600080770222 0x76a031c00d00c5)) (q (w 0x44402340bf83a6 0x2fc03140478016 0x40238033001a 0x18c05e801680c7) (w 0x18e006809f0066 0xfc08480cd0091 0x1bec37a82250dfe 0x144048403f800a))) (q (q (w 0x74c05f80bb0212 0x5dc0068001007e 0x126031800502aa 0x18c00081930079) (w 0x16a01ec049001a 0x110c21f81db00ae 0x193419680590b76 0x1dbc34887570376)) (q (w 0x68c0b181c280af 0x2433680570222 0x1d2c01e8017039a 0x5540bb80490e5e) (w 0x18c01f80050002 0x56c0004009801a 0x5c1118008807b 0x1bd400686ff007a))))) (q (q (q (q (w 0x233c043846e807b 0x1cc01981d30002 0x2401e8001045a 0x2602e80090042) (w 0x24006856b00e1 0x13c0c080aa8043 0xf60008053012e 0x2ac0bd80510005)) (q (w 0x401e80ef0302 0xcc02785fc8007 0x162400181d30a16 0x2401080590002) (w 0x1ccc20887248007 0xd7c036838d0462 0x229c002856d042a 0x148c065810900a2))) (q (q (w 0xc06588a700c2 0x1aa001c009001a 0x17400140098ad6 0xe8c05d80348007) (w 0x49c00b8867114e 0x15ac0aa813d0ad2 0xcc0d0805d0e96 0x400184f11872)) (q (w 0x3603f80168007 0x65c06f81f508cd 0xfc400c86d28043 0x3040bd82ad0042) (w 0x662c4800b14ee 0x22e426281731955 0x14740cb851b0966 0x42408680850106)))) (q (q (q (w 0xd4c0ac80470032 0xb200cc0010c16 0x2c2c480190102 0x119a00cc0030aba) (w 0x229414580af0972 0x52010c19709b2 0x147428d84b3098a 0x43404280831172)) (q (w 0x42430581590042 0x2c000810900f6 0x3400c8058802b 0x27c2af80470aba) (w 0x305c15b400d8002 0x42403d80850106 0xd5a00cc00b0192 0x20426c892904a2))) (q (q (w 0x1b4a005c00b0006 0x162415183f10076 0x2c019c0590afa 0x340018019002e) (w 0xa1c000809f008e 0x27c00680030032 0x8408e400b8002 0xfc2006c60b0062)) (q (w 0x16400b8589011e 0xc2af855d001a 0x13410b80ec801b 0x4240c78051026e) (w 0x44405d810b11da 0x85430b84c5001a 0x140aa80250002 0xc305855f0016))))))) (q (q (q (q (w 0x1442b48026801b 0x6606682b70212 0x7d41288317000d 0xf140a78242800f) (w 0x1c192818f0a26 0xc0008107050e 0x13142638365004a 0x1e0028155042a)) (q (w 0x9600b81110065 0x94013c0e311c5 0x1c002821506be 0xc00580010032) (w 0x16d43a7400d801a 0x40c9855f0c4e 0x13200cc6c70dea 0x4010862700aa))) (q (q (w 0x8414487508043 0x1d42010c55d0e92 0x843a780070202 0x6410a8365098e) (w 0x55400687270006 0x15b4003c00b000a 0x3b404284b88017 0x664084811d077e)) (q (w 0x36c023817b01d2 0x240c080eb018e 0x35a006c5610002 0x132c0b881b50792) (w 0x41c192811d0c1a 0xc426c83730152 0x6600185610002 0xd7c00d8023004e)))) (q (w 0x32c03082150212 0x2c077800d000a 0x2e00380030002 0xc006856d01dd) (w 0x1b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,131954416025715),(3,62266837911645196152365166),(4,1116993322700849286),(5,62266837911629800372289633),(6,62266837911645745908334707),(7,139100368879730),(8,98967590600851),(9,12953559221),(10,5050916740675408344373843115270278),(11,14362787926),(12,2821324692522140254262503703041243236048896115),(14,1116992775025524801),(15,963884130248048755),(21,5030607098808817812781098275962935),(22,9298194958725479006332),(23,65289410679054060817121415),(27,98410049232918),(28,4381495706021261461097490666356870),(32,4464575984431777832985),(33,9298276011420787859520),(34,1400971),(35,927825645743947823),(37,873796743262683250),(44,999534),(46,155),(47,16980295873),(48,84672462856327),(50,138554573078735),(51,76170813101879124019798063),(55,126458200187019),(59,532376483730580112012668354675),(60,62266837853083007162859654),(61,7600707155339020124207),(62,12617924762),(68,11946770586),(69,16980123837),(70,132505044304017),(74,13892771987),(77,41875022812958481354941074738495889495),(78,13557194866),(79,7158156440403681788019),(80,9150512855415328997454),(81,12953428122),(82,1540266),(83,6936809037711749038195),(85,6567536321936960643086),(89,623991300930593804863390310515),(90,2039922),(91,12416622746),(92,139103389212819),(96,12617703571),(97,594280739692317511422292131887),(104,963876435344416907),(105,13557530771),(108,139104597409985),(110,13893034094),(114,68727195156545),(115,72845381609185712337674384),(120,15168258187),(126,1458315),(130,1581239),(139,1802450),(140,563003285573967897),(144,37783396492990288788643865),(145,126456790114358),(147,873792345753075846),(148,1802442),(149,124804368777350),(151,873791246241448070),(154,16442933362),(158,100065894031475),(159,1540235),(162,1720522),(169,37783396470472290584764441),(171,113812876869786),(172,16175087789),(174,1540274),(176,16375767154),(178,139101174382746),(179,72544035606972351394799663),(180,1892466),(181,53330676514872),(191,16980435137),(193,1228942),(195,62265066808017147323080719),(199,7084346956007787855919),(201,118207835938951),(208,131956831281199),(209,1080969473349263407),(218,7084382987553854324783),(241,5111781300643850835637586866323512),(242,1499250),(244,1761394),(253,37783396470472290584764472),(260,1139543204996587575),(266,963881381267652723),(267,819754100241612915),(268,5313171260464685465614),(269,124808731189362),(272,15235178610),(278,1695883),(282,8855473096552094556231),(305,74962293182692813964902571),(309,41875712414883795442087123611307065399),(313,14161436786),(320,1080963428250681391),(322,6510313552),(323,1117019165787865203),(326,15436898419),(330,139104060350578),(347,138552894447726),(353,9334971345585199857778),(383,76171477148609492753850455),(397,139104395845826),(418,544983388365709337),(422,9335137975471669723250),(424,463901001410535438),(425,124259176915059),(433,309522188754847181956343857207),(481,1103481976277581939),(484,117112015798416),(499,9187564033879190380738),(531,136354006221005),(544,9150449851753615007760),(567,113812473856142),(657,131955220938833),(666,7600923328665922953231),(702,1116998272919207993),(747,563012080190742557),(779,16175087821),(924,1117024662808625240),(966,1117019161626460249),(1028,563016481593065532),(1056,927847083804196911),(1070,13557538989),(1107,113809789468807),(1108,118211392782471),(1116,1135019269840666778),(1127,14094557338),(1137,623984044792762612013450477615),(1155,14094540954),(1161,1720459),(1162,1802379),(1172,16980222106),(1215,113809789468811),(1287,1139547061341593814),(1336,9298023808193931870364),(1349,15168299178),(1355,14161174670),(1434,136353804386393),(1447,14094123101),(1451,62126769504303),(1492,14765645971),(1511,126457662529583),(1564,131955220668463),(1570,6309281904905026920462),(1580,9150512902143969075257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8c00c80e50ea1 0x32c03081090036 0x2c37a800d000a 0x2dc01c4007800e) (w 0xc741f38427026e 0x47418d845505be 0xf54049885d01f6 0x2ea4069806907b2)) (q (w 0x11bc467809506ce 0x1c006c09f0017 0x1d423740198006 0x1ba00cc0070032) (w 0x33c06380090ad6 0x374003401b8ac2 0x78a003c05d0032 0x1ccc3618c590412))) (q (q (w 0x1c94208856b0aba 0x157439988410ad2 0x13dc3938bcf0006 0xa003c001000e) (w 0x22006c007001a 0x6c2b0897f0016 0x2600680070006 0xa4046801f0239)) (q (w 0x1445388a90176 0x17400380030012 0x41408a80768007 0x264718750800f) (w 0xd7c00488090e71 0x2a5c1568b4f028a 0x45403c807b00fa 0x2cd40bf813d1872)))) (q (q (q (w 0x41404f8047000e 0x2e001855d0002 0xbf448380e70289 0x1ec03e8089152e) (w 0x4f4005811500f2 0xc0008105013e 0x45404d81668017 0x5c02f810f0166)) (q (w 0x45e78003020a 0x12cc13d8586801b 0x4422a83ed07e6 0x30404c8013022e) (w 0x43c0518617002a 0x17c146800d050e 0x27c02380070016 0x1e00181050002))) (q (q (w 0x29c1808281042d 0xadc082808b02ca 0x400281931872 0x362005c003000e) (w 0x41426c81650786 0x15a40058bcf056e 0x1c00280030002 0x16e42c480088017)) (q (w 0x1b0c13587328013 0x2402c84f70e4e 0x157459a821506be 0x14033810500be) (w 0x454089800b00be 0x1740018001000e 0x5fc14680b8800b 0x1e34090864a800f))))) (q (q (q (q (w 0x48c3a4876b0ed2 0x1c2b482b709ea 0x414000809f0abe 0x1445480030226) (w 0x1264146400780ba 0x22e418e835302ae 0x14003805f06ce 0x25fa001c003021e)) (q (w 0xa002c10501a2 0x1e0f4800380ba 0x2d2004c00302d1 0x5a4015400b8006) (w 0xc00380170016 0x14d41a8400d8d7a 0xc0f240118346 0x4a2006c00d0027))) (q (q (w 0x14462240158876 0x6600081090112 0x193411a83450edd 0x240008b570d9a) (w 0x5c005857d001a 0x741a6401b800e 0x6c005800d0006 0xdc0ae401b80ba)) (q (w 0x76058816b055a 0x7432983630ca1 0x1d3c0208748803b 0x7400fc0010c8e) (w 0x2cd400b857d001a 0x6c00580070012 0x1b440a986d2803b 0x6c00e86390d8e)))) (q (q (q (w 0x245e78017001a 0x164000800b000e 0x4c0008009179e 0x27403a812a801b) (w 0x8b41b3806508de 0x2a2a009c00300ba 0x27403a812b024e 0xc02e836708de)) (q (w 0x24003806f0037 0xbfa006c00d003b 0x17c006810f022a 0x1c0068105002e) (w 0x5c004801f0016 0x2c003800d020a 0x7c002801a803f 0x16003800d00ba))) (q (q (w 0x17c00b81190da5 0x196431c86c7000e 0x34082810f000a 0x361b680f0800b) (w 0x864142835f0029 0x6e1d98055002b 0x1be200fc1110009 0x2aa008c6bd0022)) (q (w 0x11c00181870096 0x1342010c001000a 0x2454022821b0b46 0x3f409f891306da) (w 0x14400a80a08047 0x8c01080bb0306 0x68c0d080050006 0x5c0b380110a46)))))) (q (q (q (q (w 0x7c000800b000e 0x42c002400b8012 0x5c00580c2802b 0x400f8523000e) (w 0x1852005c01d0012 0x1408586630036 0x59c06180010bae 0x440038017005a)) (q (w 0x2400581a10a46 0x2c0098001003e 0x4bc05d802e8017 0x2b40ce818f036a) (w 0x3c16185a702c2 0x8c09a8295069a 0xc000805d1252 0x283c26c8015000a))) (q (q (w 0x3e00180b5000e 0x189c318844103f5 0x244c10d800c8023 0xf24131400d81fa) (w 0x29c422a80a5063e 0x56430b8145022e 0x6405a822104e6 0x440e880210176)) (q (w 0x45e780050086 0x1c0168017016a 0x17400f8009001e 0x42c001800b001a) (w 0xc0f2801d000a 0xc44000c0050226 0x51418780008007 0x6)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h112 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,(R (R Z2196 u59 59) u171 171),Z3771⟩,⟨(R u80 Z384 80),Z1442,Z2594,Z3992⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z1654 u95 95) u128 128),(R Z2880 u184 184),Z4078⟩,⟨Z1057,(R u98 Z1949 98),(R u123 Z3105 123),Z1057⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1322 82),Z2258,Z3905⟩,⟨Z455,Z1490,(R Z2643 u119 119),Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2912,Z4101⟩,⟨(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),Z3222,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u123 Z1376 123),Z2343,Z3927⟩,⟨Z546,Z1528,(R u117 Z2732 117),Z4037⟩,⟨(R u82 (R Z916 u66 66) 82),Z1791,Z2965,Z4121⟩,⟨(R (R Z1180 u95 95) u119 119),Z2056,(R u63 Z3245 63),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1413,(R (R Z2457 u16 16) u176 176),Z3948⟩,⟨(R u109 Z651 109),(R u63 Z1557 63),(R u117 Z2788 117),Z4058⟩,⟨Z970,(R u109 Z1880 109),(R u127 (R u123 Z3051 123) 127),Z4150⟩,⟨Z1212,(R u34 Z2122 34),Z3328,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1262,(R u123 Z2216 123),Z3820⟩,⟨Z402,Z1447,(R (R Z2619 u59 59) u179 179),Z3996⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R Z2884 u184 184),Z4082⟩,⟨(R u117 Z1064 117),(R Z1979 u167 167),(R u63 Z3125 63),(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),(R u109 Z2307 109),Z3911⟩,⟨(R Z507 u66 66),(R (R Z1497 u95 95) u125 125),Z2678,Z4023⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2935 u59 59) u185 185),Z4106⟩,⟨Z1136,Z2019,(R (R Z3226 u125 125) u128 128),Z1136⟩⟩,⟨⟨Z244,(R u123 Z1387 123),(R u109 Z2362 109),Z3933⟩,⟨(R u79 Z551 79),Z1533,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4043⟩,⟨Z949,(R u34 Z1813 34),Z2998,(R Z4135 u112 112)⟩,⟨Z1185,(R Z2062 u112 112),(R u63 Z3266 63),Z1185⟩⟩,⟨⟨(R u79 Z335 79),Z1425,(R (R Z2461 u16 16) u176 176),Z3954⟩,⟨(R u79 Z656 79),(R u63 Z1568 63),Z2795,Z4063⟩,⟨(R u82 Z999 82),(R u109 Z1893 109),(R u127 (R u123 Z3061 123) 127),Z4156⟩,⟨Z1216,(R u98 Z2151 98),Z3496,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1273,Z2229,Z3868⟩,⟨(R u65 Z440 65),Z1465,Z2624,Z4009⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 (R u65 Z1694 65) 98),Z2901,Z4091⟩,⟨(R u18 Z1083 18),(R Z1984 u167 167),Z3184,(R u18 Z1083 18)⟩⟩,⟨⟨Z184,Z1337,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3916⟩,⟨Z522,Z1504,Z2690,Z4028⟩,⟨(R u82 Z902 82),Z1769,(R u123 Z2942 123),Z4111⟩,⟨(R Z1155 u151 151),Z2029,(R u63 Z3232 63),(R Z1155 u151 151)⟩⟩,⟨⟨Z300,Z1398,Z2374,Z3938⟩,⟨Z562,Z1539,(R (R u117 Z2751 117) u125 125),Z4048⟩,⟨Z960,(R u98 Z1829 98),Z3012,(R Z4140 u112 112)⟩,⟨Z1190,(R u109 Z2091 109),(R u63 Z3270 63),Z1190⟩⟩,⟨⟨Z342,Z1430,Z2538,Z3959⟩,⟨(R u109 (R u79 Z660 79) 109),Z1607,(R u63 Z2815 63),Z4067⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z3071,Z4164⟩,⟨Z1224,(R u98 Z2158 98),Z3606,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1286,Z2242,Z3900⟩,⟨(R u65 Z447 65),(R Z1472 u157 157),(R u123 Z2634 123),Z4014⟩,⟨(R u80 Z815 80),(R u98 Z1731 98),(R Z2908 u119 119),Z4097⟩,⟨(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),(R Z3200 u190 190),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1366 u59 59) u155 155),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3923⟩,⟨Z542,Z1516,Z2695,Z4033⟩,⟨(R u82 Z909 82),Z1781,(R u123 Z2953 123),Z4116⟩,⟨Z1167,Z2043,(R u63 Z3238 63),Z1167⟩⟩,⟨⟨Z319,Z1403,(R u63 Z2390 63),Z3944⟩,⟨Z618,Z1546,(R u117 Z2781 117),Z4052⟩,⟨Z964,(R u98 Z1840 98),Z3017,Z4146⟩,⟨Z1197,(R u109 Z2103 109),(R u63 Z3274 63),Z1197⟩⟩,⟨⟨(R u79 Z346 79),Z1437,(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨(R u80 Z712 80),Z1643,(R Z2829 u53 53),Z4073⟩,⟨Z1025,(R u98 Z1937 98),(R (R Z3096 u59 59) u188 188),Z1025⟩,⟨Z1229,Z2183,Z3639,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,(R u123 Z2199 123),Z3774⟩,⟨(R u80 Z387 80),Z1443,Z2613,Z3993⟩,⟨(R u80 (R u79 Z752 79) 80),Z1659,(R Z2881 u184 184),Z4079⟩,⟨(R u117 Z1058 117),(R u98 Z1950 98),(R u123 Z3106 123),(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1323 82),Z2265,Z3906⟩,⟨Z488,(R Z1494 u95 95),Z2647,Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2919,Z4102⟩,⟨(R u82 Z1121 82),Z2011,Z3223,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1381,Z2344,Z3928⟩,⟨Z547,Z1529,(R u117 Z2733 117),Z4038⟩,⟨Z917,Z1795,Z2966,Z4122⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2058 u112 112),(R u63 Z3246 63),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1414,(R (R Z2458 u16 16) u176 176),Z3949⟩,⟨Z652,(R u63 Z1560 63),(R u117 Z2789 117),Z4059⟩,⟨(R u18 Z985 18),(R u117 Z1881 117),(R u127 (R u123 Z3055 123) 127),Z4152⟩,⟨Z1213,(R u34 Z2128 34),Z3488,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1264,(R Z2218 u111 111),Z3823⟩,⟨(R u1 Z417 1),Z1454,(R (R Z2620 u59 59) u179 179),(R Z4000 u112 112)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 (R u1 Z1669 1) 34),(R Z2885 u184 184),(R Z4085 u112 112)⟩,⟨(R u117 Z1065 117),(R Z1981 u167 167),(R u63 Z3128 63),(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1331 82),(R u109 Z2309 109),Z3912⟩,⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),Z2679,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R (R Z2938 u59 59) u185 185),Z4107⟩,⟨(R Z1151 u151 151),Z2020,(R (R Z3227 u125 125) u128 128),(R Z1151 u151 151)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1388 u95 95),(R u109 Z2363 109),Z3934⟩,⟨(R u79 Z555 79),Z1534,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4044⟩,⟨Z950,(R u98 Z1826 98),Z3003,(R Z4137 u112 112)⟩,⟨Z1186,(R Z2063 u112 112),(R u63 Z3267 63),Z1186⟩⟩,⟨⟨Z336,Z1426,Z2488,Z3955⟩,⟨(R u109 (R u79 Z657 79) 109),(R u63 Z1571 63),Z2805,Z4064⟩,⟨(R u82 Z1000 82),(R u117 Z1894 117),(R u127 (R u123 Z3062 123) 127),Z4157⟩,⟨Z1217,(R u98 Z2152 98),Z3521,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1274,Z2230,Z3895⟩,⟨(R u65 Z441 65),(R Z1469 u157 157),(R u123 Z2628 123),Z4010⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 (R u65 Z1695 65) 98),Z2904,Z4092⟩,⟨(R u18 Z1089 18),Z1985,Z3187,(R u18 Z1089 18)⟩⟩,⟨⟨Z186,Z1341,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3917⟩,⟨Z532,Z1510,Z2691,Z4030⟩,⟨(R u82 Z903 82),Z1777,Z2946,Z4112⟩,⟨Z1156,Z2031,(R u63 Z3234 63),Z1156⟩⟩,⟨⟨Z303,Z1399,Z2375,Z3939⟩,⟨Z565,Z1541,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4049⟩,⟨Z961,(R u98 Z1836 98),Z3013,Z4141⟩,⟨Z1191,(R u109 Z2096 109),(R u63 Z3271 63),Z1191⟩⟩,⟨⟨(R u79 Z343 79),Z1432,(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨(R u109 Z663 109),(R (R Z1629 u16 16) u160 160),(R u63 Z2823 63),Z4068⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),(R (R Z3092 u59 59) u188 188),Z4165⟩,⟨Z1226,(R u98 Z2160 98),Z3632,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1288,Z2252,Z3901⟩,⟨(R u65 Z449 65),(R Z1473 u157 157),(R u123 Z2635 123),Z4016⟩,⟨(R u80 Z817 80),(R u98 Z1732 98),(R (R Z2909 u119 119) u128 128),Z4098⟩,⟨(R u82 Z1109 82),(R Z2006 u111 111),(R Z3201 u190 190),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u59 59) u155 155),Z2329,Z3924⟩,⟨(R u79 Z543 79),Z1519,Z2696,Z4034⟩,⟨(R u82 Z910 82),Z1782,(R u123 Z2954 123),Z4117⟩,⟨(R Z1176 u95 95),Z2044,(R u63 Z3239 63),(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z328 79),Z1404,(R u63 Z2399 63),Z3945⟩,⟨(R u79 Z645 79),Z1547,(R u117 Z2782 117),Z4053⟩,⟨Z966,(R u98 Z1841 98),(R u127 (R u123 Z3045 123) 127),Z4147⟩,⟨Z1200,(R u109 Z2109 109),Z3317,Z1200⟩⟩,⟨⟨Z349,Z1438,(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨(R u80 Z713 80),(R u80 Z1644 80),Z2859,Z4075⟩,⟨(R Z1046 u53 53),(R u98 Z1942 98),(R u123 Z3099 123),(R Z1046 u53 53)⟩,⟨Z1231,(R (R Z2191 u59 59) u171 171),Z3641,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,(R u123 Z2210 123),Z3794⟩,⟨(R u80 Z388 80),Z1444,(R (R Z2615 u59 59) u179 179),Z3994⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 (R u1 Z1663 1) 34),(R Z2882 u184 184),Z4080⟩,⟨(R u117 Z1059 117),Z1958,Z3111,(R u117 Z1059 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1325 82),Z2269,Z3907⟩,⟨Z491,(R (R Z1495 u95 95) u125 125),Z2652,Z4021⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2929,Z4103⟩,⟨Z1126,Z2013,(R (R Z3224 u125 125) u128 128),Z1126⟩⟩,⟨⟨(R u65 Z238 65),(R u123 Z1382 123),Z2345,Z3929⟩,⟨Z548,Z1530,(R u117 Z2736 117),Z4039⟩,⟨Z935,Z1796,Z2992,Z4123⟩,⟨Z1182,(R Z2059 u112 112),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1182⟩⟩,⟨⟨Z333,Z1421,(R (R Z2459 u16 16) u176 176),Z3950⟩,⟨(R u109 Z653 109),(R u63 Z1562 63),Z2793,Z4061⟩,⟨(R u82 Z997 82),(R u117 (R u109 Z1886 109) 117),(R u127 (R u123 Z3056 123) 127),Z4154⟩,⟨Z1214,(R u98 Z2145 98),Z3491,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1267,Z2223,Z3854⟩,⟨(R u1 Z420 1),Z1456,(R u123 Z2622 123),Z4004⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 (R u65 Z1689 65) 98),Z2897,(R Z4086 u112 112)⟩,⟨(R u117 Z1069 117),(R Z1982 u167 167),(R u63 Z3137 63),(R u117 Z1069 117)⟩⟩,⟨⟨Z139,(R u82 Z1332 82),(R u109 Z2311 109),Z3914⟩,⟨(R Z510 u66 66),Z1500,Z2680,Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),Z1751,(R u123 Z2940 123),Z4108⟩,⟨(R Z1153 u151 151),Z2021,(R Z3228 u125 125),(R Z1153 u151 151)⟩⟩,⟨⟨(R Z296 u66 66),Z1394,(R u109 Z2364 109),Z3936⟩,⟨(R u79 Z556 79),Z1535,(R (R u117 Z2749 117) u119 119),Z4046⟩,⟨Z951,(R u98 Z1827 98),Z3004,(R Z4138 u112 112)⟩,⟨Z1187,Z2064,(R u63 Z3268 63),Z1187⟩⟩,⟨⟨(R u79 Z340 79),Z1427,(R Z2513 u53 53),Z3957⟩,⟨(R u79 Z658 79),(R Z1574 u15 15),(R u63 Z2811 63),Z4065⟩,⟨(R u82 Z1007 82),(R u117 (R u109 Z1898 109) 117),(R u127 (R u123 Z3063 123) 127),Z4162⟩,⟨Z1218,(R u98 Z2154 98),Z3524,Z1218⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1280,Z2233,Z3896⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),(R u123 Z2629 123),Z4011⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u119 119) u128 128),Z4095⟩,⟨(R u18 Z1094 18),Z1988,(R Z3198 u190 190),(R u18 Z1094 18)⟩⟩,⟨⟨Z187,(R (R Z1363 u59 59) u155 155),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3921⟩,⟨(R u79 Z539 79),Z1512,Z2692,Z4031⟩,⟨(R u82 Z906 82),Z1778,Z2948,Z4113⟩,⟨Z1158,Z2040,(R u63 Z3235 63),Z1158⟩⟩,⟨⟨Z310,Z1400,(R Z2381 u112 112),Z3942⟩,⟨(R u80 Z597 80),Z1542,Z2753,Z4050⟩,⟨Z962,(R u98 Z1837 98),Z3015,Z4142⟩,⟨Z1192,(R u109 Z2097 109),(R u63 Z3272 63),Z1192⟩⟩,⟨⟨(R u79 Z344 79),Z1433,(R u34 (R u18 Z2557 18) 34),Z3981⟩,⟨(R u109 Z664 109),(R (R Z1630 u16 16) u160 160),(R u63 Z2824 63),(R Z4070 u112 112)⟩,⟨Z1021,(R u98 Z1932 98),(R (R Z3093 u59 59) u188 188),Z4166⟩,⟨Z1227,(R u98 Z2161 98),Z3633,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1316 82),Z2253,Z3902⟩,⟨(R u65 Z450 65),Z1478,Z2636,Z4017⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),Z4099⟩,⟨(R u82 Z1113 82),(R (R Z2008 u111 111) u119 119),Z3220,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1369,Z2341,Z3925⟩,⟨(R u79 Z544 79),Z1520,Z2697,Z4035⟩,⟨(R u82 Z912 82),Z1789,Z2958,Z4118⟩,⟨(R (R Z1177 u95 95) u119 119),Z2047,(R u63 Z3240 63),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1407,Z2446,Z3946⟩,⟨(R u79 Z647 79),Z1551,(R u117 Z2783 117),Z4054⟩,⟨Z967,Z1850,(R u127 (R u123 Z3049 123) 127),Z4148⟩,⟨Z1202,Z2114,Z3318,Z1202⟩⟩,⟨⟨Z353,Z1440,(R u98 (R u82 Z2586 82) 98),Z3988⟩,⟨Z716,(R u80 Z1646 80),Z2862,Z4076⟩,⟨Z1051,(R u98 Z1943 98),(R u123 Z3100 123),Z1051⟩,⟨Z1234,(R (R Z2193 u59 59) u171 171),Z3642,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1260,(R u123 Z2212 123),Z3813⟩,⟨(R u80 Z399 80),Z1445,(R (R Z2616 u59 59) u179 179),Z3995⟩,⟨(R u79 Z761 79),(R u34 (R u1 Z1666 1) 34),(R Z2883 u184 184),Z4081⟩,⟨Z1063,Z1964,(R Z3123 u128 128),Z1063⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1328 82),(R Z2270 u112 112),(R Z3909 u112 112)⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),Z2670,Z4022⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R (R Z2934 u59 59) u185 185),(R Z4105 u112 112)⟩,⟨Z1129,Z2016,(R (R Z3225 u125 125) u128 128),Z1129⟩⟩,⟨⟨(R u65 Z239 65),(R u123 Z1383 123),(R u109 Z2361 109),(R Z3931 u112 112)⟩,⟨(R u79 Z550 79),Z1532,(R u117 Z2745 117),(R Z4041 u112 112)⟩,⟨Z948,Z1799,Z2997,(R Z4134 u112 112)⟩,⟨Z1184,(R Z2061 u112 112),(R u63 Z3265 63),Z1184⟩⟩,⟨⟨(R u79 Z334 79),Z1423,(R (R Z2460 u16 16) u176 176),(R Z3952 u112 112)⟩,⟨(R u109 Z654 109),(R u63 Z1566 63),Z2794,Z4062⟩,⟨(R u82 Z998 82),(R u117 (R u109 Z1892 109) 117),(R u127 (R u123 Z3057 123) 127),Z4155⟩,⟨Z1215,(R u98 Z2148 98),Z3495,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1268,Z2228,Z3866⟩,⟨(R u1 Z421 1),Z1457,Z2623,Z4006⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 (R u65 Z1692 65) 98),Z2898,Z4090⟩,⟨Z1070,(R Z1983 u167 167),Z3177,Z1070⟩⟩,⟨⟨Z176,(R u82 Z1334 82),(R u109 Z2320 109),Z3915⟩,⟨Z512,Z1503,Z2681,Z4027⟩,⟨(R u82 Z901 82),Z1763,(R u123 Z2941 123),Z4110⟩,⟨(R Z1154 u151 151),Z2026,(R Z3229 u128 128),(R Z1154 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1395,(R u109 Z2365 109),Z3937⟩,⟨(R u79 Z557 79),Z1536,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4047⟩,⟨Z953,(R u98 Z1828 98),Z3010,(R Z4139 u112 112)⟩,⟨Z1189,Z2067,(R u63 Z3269 63),Z1189⟩⟩,⟨⟨(R u79 Z341 79),Z1428,(R u117 Z2525 117),Z3958⟩,⟨(R u109 (R u79 Z659 79) 109),Z1606,(R u63 Z2814 63),Z4066⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),(R u123 Z3068 123),Z4163⟩,⟨Z1223,(R u98 Z2157 98),Z3559,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1285,Z2240,Z3899⟩,⟨(R u65 Z446 65),(R Z1471 u157 157),Z2630,Z4012⟩,⟨(R u80 Z814 80),(R u98 Z1730 98),(R (R Z2907 u119 119) u128 128),Z4096⟩,⟨(R u82 Z1103 82),Z1997,(R Z3199 u190 190),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1364 u59 59) u155 155),(R (R u109 Z2327 109) u125 125),Z3922⟩,⟨Z541,Z1513,Z2693,Z4032⟩,⟨(R u82 Z907 82),Z1779,(R u123 Z2952 123),(R Z4115 u112 112)⟩,⟨Z1161,Z2041,(R u63 Z3236 63),Z1161⟩⟩,⟨⟨Z316,Z1401,(R u63 Z2388 63),Z3943⟩,⟨Z615,Z1545,(R Z2778 u53 53),Z4051⟩,⟨Z963,(R u98 Z1839 98),Z3016,Z4145⟩,⟨Z1196,(R u109 Z2102 109),(R u63 Z3273 63),Z1196⟩⟩,⟨⟨Z345,Z1436,(R u34 (R u18 Z2560 18) 34),Z3982⟩,⟨(R u80 Z700 80),(R (R Z1631 u16 16) u160 160),(R u63 Z2826 63),Z4072⟩,⟨Z1023,(R u98 Z1936 98),(R (R Z3094 u59 59) u188 188),Z4167⟩,⟨Z1228,Z2170,Z3635,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1319 82),Z2257,Z3903⟩,⟨(R u65 Z452 65),Z1481,(R u123 Z2640 123),Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R Z2911 u128 128),Z4100⟩,⟨(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),Z3221,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u123 Z1371 123),Z2342,Z3926⟩,⟨(R u79 Z545 79),Z1527,Z2699,Z4036⟩,⟨(R u82 Z914 82),Z1790,(R Z2963 u125 125),Z4120⟩,⟨(R (R Z1179 u95 95) u119 119),Z2053,(R u63 Z3244 63),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1412,(R Z2456 u176 176),Z3947⟩,⟨(R u109 (R u79 Z648 79) 109),Z1552,(R u117 Z2787 117),(R Z4056 u112 112)⟩,⟨Z969,Z1852,(R u127 (R u123 Z3050 123) 127),Z4149⟩,⟨Z1210,Z2117,Z3325,Z1210⟩⟩,⟨⟨(R u80 Z381 80),Z1441,(R u98 (R u82 Z2587 82) 98),Z3991⟩,⟨Z722,(R u80 Z1649 80),Z2869,Z4077⟩,⟨(R u117 Z1053 117),(R u98 Z1948 98),(R u123 Z3101 123),(R u117 Z1053 117)⟩,⟨Z1235,(R (R Z2195 u59 59) u171 171),Z3756,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
