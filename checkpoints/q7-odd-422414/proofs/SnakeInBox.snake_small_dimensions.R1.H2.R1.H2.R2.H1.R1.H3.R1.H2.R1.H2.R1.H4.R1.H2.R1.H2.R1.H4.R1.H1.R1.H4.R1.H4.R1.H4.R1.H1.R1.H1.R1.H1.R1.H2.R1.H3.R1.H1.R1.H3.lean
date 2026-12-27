import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751766673) (lf 136904835915977) (lf 15436636262)) (node (lf 792713258540826760) (lf 1531963) (lf 136905641107641) (lf 792713258540826760)) (node (lf 102814874558611) (lf 62128917192721) (lf 3424633) (lf 102814874558611)) (node (lf 1876149) (lf 14832787611) (lf 136350046027806) (lf 1876149))) (node (node (lf 11208351879) (lf 133603213631667) (lf 139104396091565) (lf 16242221170)) (node (lf 99516339658901) (lf 1728707) (lf 16980476124) (lf 99516339658901)) (node (lf 121506572230797) (lf 133605092909203) (lf 9664544784) (lf 121506572230797)) (node (lf 12416524455) (lf 14832738461) (lf 100067235512366) (lf 12416524455))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 1085498367919587504) (lf 10403045515)) (node (lf 118207768879239) (lf 127008023044231) (lf 3473719) (lf 118207768879239)) (node (lf 2080612369) (lf 1540279456911376406) (lf 10201415704) (lf 2080612369)) (node (lf 11879686315) (lf 123710025212121) (lf 105565330604086) (lf 11879686315))) (node (node (lf 3154255887) (lf 106115288719513) (lf 136905641320629) (lf 3154255887)) (node (lf 119307280507029) (lf 14832738507) (lf 3473761) (lf 119307280507029)) (node (lf 6509764625) (lf 136904298930391) (lf 10469851164) (lf 6509764625)) (node (lf 1071953480082866318) (lf 2007269) (lf 133053390143546) (lf 1071953480082866318)))) (node (node (node (lf 1597575) (lf 132504104607913) (lf 136904835670185) (lf 16913031292)) (node (lf 5570224147) (lf 12550815898) (lf 136904768684216) (lf 5570224147)) (node (lf 12550643867) (lf 132506252353737) (lf 85771570872336) (lf 12550643867)) (node (lf 100617059377319) (lf 122060556353690) (lf 12215148598) (lf 100617059377319))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 16175194287) (lf 136354877866086)) (node (lf 1237015) (lf 1679555) (lf 3326211) (lf 1237015)) (node (lf 120956816408716) (lf 14564368595) (lf 138548129792016) (lf 120956816408716)) (node (lf 12416524425) (lf 139103322218701) (lf 13087653934) (lf 12416524425))) (node (node (lf 13624369291) (lf 100617327796375) (lf 1990771) (lf 13624369291)) (node (lf 118209782145171) (lf 15638012103) (lf 3547567) (lf 118209782145171)) (node (lf 4362330137) (lf 999917878962176150) (lf 138548666662936) (lf 4362330137)) (node (lf 15906218125) (lf 1013431976714764496) (lf 15369420854) (lf 15906218125))) (node (node (lf 87420906365063) (lf 136901614297241) (lf 139104933028021) (lf 87420906365063)) (node (lf 119309428007061) (lf 15906513101) (lf 3359079) (lf 119309428007061)) (node (lf 1400995) (lf 136903762043033) (lf 10940039198) (lf 1400995)) (node (lf 35737416622097) (lf 128108608643239) (lf 117660629778496) (lf 35737416622097)))) (node (node (node (lf 1335443) (lf 8855234388183685070992) (lf 7315742819) (lf 15369764960)) (node (lf 10403111059) (lf 12953518256) (lf 942187) (lf 10403111059)) (node (lf 10671579275) (lf 1728595) (lf 100065222246416) (lf 10671579275)) (node (lf 127005875314855) (lf 1810525) (lf 14362632278) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 12148170901) (lf 1657386792527921232) (lf 16912449642)) (node (lf 47832447049751) (lf 1876169) (lf 3440927) (lf 47832447049751)) (node (lf 122606218076311) (lf 16443449557) (lf 95667712540696) (lf 122606218076311)) (node (lf 1400875) (lf 1843423) (lf 15369355310) (lf 1400875))) (node (node (lf 112710479093899) (lf 100617260679318) (lf 134156727894226) (lf 112710479093899)) (node (lf 118209782145159) (lf 14027399305) (lf 3490127) (lf 118209782145159)) (node (lf 6510092319) (lf 66526963769431) (lf 100066027552796) (lf 6510092319)) (node (lf 1360112928808026126) (lf 123709823844560) (lf 105565599039546) (lf 1360112928808026126))) (node (node (lf 96217938911367) (lf 106115288604825) (lf 9298262528114529304756) (lf 96217938911367)) (node (lf 7969822186296669536392) (lf 15906480269) (lf 3539303) (lf 7969822186296669536392)) (node (lf 1384611) (lf 136904298930377) (lf 105563719991326) (lf 1384611)) (node (lf 106114751783085) (lf 1071984270166999238) (lf 12885770304) (lf 106114751783085)))) (node (node (node (lf 9597689991) (lf 133602945179827) (lf 7181262891) (lf 133055940280416)) (node (lf 14161240211) (lf 12953518256) (lf 139104664527069) (lf 14161240211)) (node (lf 6862900449933387776138) (lf 118211795902611) (lf 117657408552976) (lf 6862900449933387776138)) (node (lf 6715398561535624495238) (lf 15101304989) (lf 1335402) (lf 6715398561535624495238))) (node (node (lf 900812294115631238) (lf 1098979476296319124) (lf 132507191877809) (lf 900812294115631238)) (node (lf 87421443301511) (lf 1630279) (lf 3457327) (lf 87421443301511)) (node (lf 122056462254222) (lf 16443416725) (lf 13087473688) (lf 122056462254222)) (node (lf 783720904639398026) (lf 1826975) (lf 133052584837166) (lf 783720904639398026))) (node (node (lf 918828891648401546) (lf 106115288719541) (lf 2007157) (lf 918828891648401546)) (node (lf 7896026205551422750854) (lf 1663051) (lf 3490135) (lf 7896026205551422750854)) (node (lf 4362313745) (lf 123709622509781) (lf 117658213859356) (lf 4362313745)) (node (lf 97318524477583) (lf 958565) (lf 15369453626) (lf 97318524477583))) (node (node (lf 97316511015053) (lf 7084382990303170461848) (lf 1693419988130136120) (lf 97316511015053)) (node (lf 87421711769747) (lf 1712209) (lf 3482023) (lf 87421711769747)) (node (lf 1482921) (lf 8265118743802991411352) (lf 15369224222) (lf 1482921)) (node (lf 97318524493969) (lf 1071983720075411622) (lf 138551351017536) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 132504104607917) (lf 136904835915945) (lf 1597546)) (node (lf 936828446616682632) (lf 102816351084699) (lf 136905574121688) (lf 936828446616682632)) (node (lf 10537361555) (lf 132506252353741) (lf 3449251) (lf 10537361555)) (node (lf 1026919682631073954) (lf 14967005339) (lf 138549069316126) (lf 1026919682631073954))) (node (node (lf 13355835527) (lf 133602945163411) (lf 139104127393965) (lf 16644874360)) (node (lf 117108525703317) (lf 1859779) (lf 139104597410012) (lf 117108525703317)) (node (lf 86321998758028) (lf 16309182611) (lf 131951059927056) (lf 86321998758028)) (node (lf 15637749927) (lf 16980353181) (lf 102266258800686) (lf 15637749927))) (node (node (lf 11476787339) (lf 101717107957927) (lf 1085498367919390896) (lf 11476787339)) (node (lf 118209782161559) (lf 963880284776317062) (lf 3506487) (lf 118209782161559)) (node (lf 4362330141) (lf 1540278906820018198) (lf 131951596797976) (lf 4362330141)) (node (lf 15906218155) (lf 123710025212113) (lf 13087719478) (lf 15906218155))) (node (node (lf 3154370575) (lf 136902151184567) (lf 139104664576213) (lf 3154370575)) (node (lf 101715094462601) (lf 15906480331) (lf 3490145) (lf 101715094462601)) (node (lf 6510092313) (lf 123709622509721) (lf 131951865233436) (lf 6510092313)) (node (lf 1071953480082833550) (lf 1612345848116297798) (lf 136351925076026) (lf 1071953480082833550)))) (node (node (node (lf 1204363) (lf 132503030800529) (lf 8855486620552901755048) (lf 123159664394326)) (node (lf 10134659219) (lf 12550750362) (lf 1024115) (lf 10134659219)) (node (lf 102815008776339) (lf 123709085524113) (lf 86871082516496) (lf 102815008776339)) (node (lf 96218610196615) (lf 122060556288154) (lf 12483584058) (lf 96218610196615))) (node (node (lf 84122371432583) (lf 8929061901273685835922) (lf 16040911023) (lf 16107044970)) (node (lf 30238650343447) (lf 1745091) (lf 3350935) (lf 30238650343447)) (node (lf 120956816359564) (lf 14832804051) (lf 85772107743256) (lf 120956816359564)) (node (lf 15637881001) (lf 123709890863261) (lf 117659421818926) (lf 15637881001))) (node (node (lf 13624500363) (lf 101167352135846) (lf 134706483716307) (lf 13624500363)) (node (lf 100615985488007) (lf 13490512009) (lf 3359055) (lf 100615985488007)) (node (lf 6509813785) (lf 999917878962077846) (lf 86871887822876) (lf 6509813785)) (node (lf 1433647) (lf 123709958095064) (lf 12214681654) (lf 1433647))) (node (node (lf 96216999387271) (lf 106115288703129) (lf 9298276040563618513108) (lf 96216999387271)) (node (lf 828746454143238280) (lf 14027432077) (lf 3424615) (lf 828746454143238280)) (node (lf 1466531) (lf 136904298930389) (lf 95668115193886) (lf 1466531)) (node (lf 62126769446959) (lf 131407277777063) (lf 123158187999296) (lf 62126769446959)))) (node (node (node (lf 1597587) (lf 8855301943827363070096) (lf 7315742795) (lf 126458870415456)) (node (lf 12013723795) (lf 12953518256) (lf 942139) (lf 12013723795)) (node (lf 12550660251) (lf 12470512450370236071954) (lf 102264245534736) (lf 12550660251)) (node (lf 127005875364007) (lf 15101305045) (lf 15033720928) (lf 127005875364007))) (node (node (lf 110511187435657) (lf 16443154611) (lf 1657386792527724592) (lf 133057014022256)) (node (lf 87421443301523) (lf 1745101) (lf 3473695) (lf 87421443301523)) (node (lf 87421510402190) (lf 14564368533) (lf 100065759117336) (lf 87421510402190)) (node (lf 102816082665643) (lf 15101321431) (lf 126455514972206) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 1515577) (lf 134156727894194) (lf 95118293082253)) (node (lf 6715326495144419672198) (lf 15638143177) (lf 3342675) (lf 6715326495144419672198)) (node (lf 1946361873) (lf 53332287348761) (lf 102265050841116) (lf 1946361873)) (node (lf 97318524510375) (lf 1035953273856082082) (lf 13087752250) (lf 97318524510375))) (node (node (lf 711647915559436422) (lf 136902151184553) (lf 9298276040562678857908) (lf 711647915559436422)) (node (lf 972878684850667656) (lf 183623811153990) (lf 3342701) (lf 972878684850667656)) (node (lf 1417379) (lf 123709622395033) (lf 13087522846) (lf 1417379)) (node (lf 97318524526737) (lf 1071984270166999206) (lf 131954281152576) (lf 97318524526737)))) (node (node (node (lf 10134560903) (lf 102816485367955) (lf 1941613) (lf 136354475212896)) (node (lf 14161436819) (lf 680003) (lf 139104597410012) (lf 14161436819)) (node (lf 1286173) (lf 16309199059) (lf 123154966773776) (lf 1286173)) (node (lf 8486285992611741450374) (lf 16980353237) (lf 16107462768) (lf 8486285992611741450374))) (node (node (lf 5033287691) (lf 1499191) (lf 132507057856689) (lf 5033287691)) (node (lf 100615985504407) (lf 6912925767) (lf 3506479) (lf 100615985504407)) (node (lf 122056462221454) (lf 1761367) (lf 117657945423896) (lf 122056462221454)) (node (lf 837764100167843978) (lf 14967038111) (lf 136351119769646) (lf 837764100167843978))) (node (node (lf 918828892453707914) (lf 101717107974297) (lf 112434676543674628493180980) (lf 918828892453707914)) (node (lf 1253401) (lf 13758980235) (lf 3539287) (lf 1253401)) (node (lf 6509797393) (lf 136903762043093) (lf 123155772080156) (lf 6509797393)) (node (lf 131403519221927) (lf 1876195) (lf 126456320278586) (lf 131403519221927))) (node (node (lf 114908697059469) (lf 9150449853405433594024) (lf 1693419987324829752) (lf 114908697059469)) (node (lf 87421711769739) (lf 7584096337) (lf 3506545) (lf 87421711769739)) (node (lf 1876137) (lf 9150562459341049888920) (lf 10604068894) (lf 1876137)) (node (lf 132503030849705) (lf 1908841) (lf 14362894422) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132503030833297) (lf 136905372803273) (lf 16107724912)) (node (lf 936845489248256136) (lf 102816283967642) (lf 136905574121656) (lf 936845489248256136)) (node (lf 102814874558603) (lf 123709085556881) (lf 3383707) (lf 102814874558603)) (node (lf 1368103) (lf 122060556353738) (lf 11677319203) (lf 1368103))) (node (node (lf 11208417415) (lf 133603213598867) (lf 1080994217999302828) (lf 16913309820)) (node (lf 954862087250813074) (lf 696397) (lf 1958111) (lf 954862087250813074)) (node (lf 990878240020267148) (lf 8929188018558074372242) (lf 133050571571216) (lf 990878240020267148)) (node (lf 12416589993) (lf 139103322218709) (lf 105564793733166) (lf 12416589993))) (node (node (lf 13624270987) (lf 101717107957911) (lf 1085498367650955440) (lf 13624270987)) (node (lf 100615985488019) (lf 14027399367) (lf 3522871) (lf 100615985488019)) (node (lf 6509813789) (lf 999917878962176198) (lf 133051108442136) (lf 6509813789)) (node (lf 11879686285) (lf 123710025179345) (lf 117659958689846) (lf 11879686285))) (node (node (lf 87420906365067) (lf 101717107875993) (lf 139104664576181) (lf 87420906365067)) (node (lf 119307280507017) (lf 13758980237) (lf 3514795) (lf 119307280507017)) (node (lf 6510092305) (lf 136903762043081) (lf 133051376877596) (lf 6510092305)) (node (lf 1071952929991475342) (lf 1612345848116068390) (lf 138550948364346) (lf 1071952929991475342)))) (node (node (node (lf 1335435) (lf 132504104607889) (lf 9150634525732254580904) (lf 15369683030)) (node (lf 10403094675) (lf 102816283967642) (lf 1024107) (lf 10403094675)) (node (lf 10671579283) (lf 132505178546321) (lf 10939924496) (lf 10671579283)) (node (lf 127005338443943) (lf 120960373571738) (lf 12886237248) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 7852204085) (lf 131957436235950) (lf 16241279082)) (node (lf 47830836387863) (lf 1679561) (lf 3449251) (lf 47830836387863)) (node (lf 1302559) (lf 16443416787) (lf 86871619387416) (lf 1302559)) (node (lf 15637749897) (lf 139103322218653) (lf 123156980039726) (lf 15637749897))) (node (node (lf 86321394720907) (lf 101167352135830) (lf 134706483716275) (lf 86321394720907)) (node (lf 118208171532423) (lf 14564335817) (lf 3440975) (lf 118208171532423)) (node (lf 4362330129) (lf 999917328870719638) (lf 10940022812) (lf 4362330129)) (node (lf 1360113478899417102) (lf 123709958095056) (lf 136351656640566) (lf 1360113478899417102))) (node (node (lf 96217938927759) (lf 136902151184565) (lf 9298276040563618513076) (lf 96217938927759)) (node (lf 972861642219094152) (lf 15906611405) (lf 3457383) (lf 972861642219094152)) (node (lf 1859747) (lf 123709622493337) (lf 100066161770526) (lf 1859747)) (node (lf 62125695688721) (lf 131407143526567) (lf 15369502784) (lf 62125695688721)))) (node (node (node (lf 873787397950750854) (lf 1466419) (lf 7315742763) (lf 15033253984)) (node (lf 14161207443) (lf 1581240) (lf 876603) (lf 14161207443)) (node (lf 12550627475) (lf 14430150867) (lf 105562780467216) (lf 12550627475)) (node (lf 127005338427527) (lf 15101305037) (lf 1876131) (lf 127005338427527))) (node (node (lf 110512261177481) (lf 12416622741) (lf 1657386792259289136) (lf 138554706460786)) (node (lf 100615582834835) (lf 1876181) (lf 3326245) (lf 100615582834835)) (node (lf 999886538786652302) (lf 16443482325) (lf 102264782405656) (lf 999886538786652302)) (node (lf 102815948431499) (lf 15101321375) (lf 11677810734) (lf 102815948431499))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 134156727763122) (lf 112710479126669)) (node (lf 7895918115861830975622) (lf 14564270217) (lf 3359063) (lf 7895918115861830975622)) (node (lf 4362313753) (lf 66526426882073) (lf 105563585773596) (lf 4362313753)) (node (lf 97318524510351) (lf 1089996469384528034) (lf 117660227125306) (lf 97318524510351))) (node (node (lf 783705509597364358) (lf 136902151184537) (lf 2039929) (lf 783705509597364358)) (node (lf 972878684850651272) (lf 183623811153934) (lf 3375473) (lf 972878684850651272)) (node (lf 1482915) (lf 136904298930329) (lf 117658348077086) (lf 1482915)) (node (lf 132503030849709) (lf 1044962122311188646) (lf 133053792796736) (lf 132503030849709)))) (node (node (node (lf 13355786375) (lf 133603213615283) (lf 110016824868412175078228012) (lf 138553498501216)) (node (lf 86321931657363) (lf 1630403) (lf 16980541676) (lf 86321931657363)) (node (lf 86322065875085) (lf 16309215443) (lf 15369109520) (lf 86322065875085)) (node (lf 3825606697) (lf 14832803997) (lf 16241680498) (lf 3825606697))) (node (node (lf 9597722763) (lf 1396146674501828646) (lf 132507057660081) (lf 9597722763)) (node (lf 118208171548823) (lf 127008023060679) (lf 3359031) (lf 118208171548823)) (node (lf 999886538786652302) (lf 1540279456911474758) (lf 123155503644696) (lf 999886538786652302)) (node (lf 837765199679471754) (lf 1843297) (lf 138550143057966) (lf 837765199679471754))) (node (node (lf 1171471) (lf 136901614297269) (lf 139104933028083) (lf 1171471)) (node (lf 84122774184073) (lf 112163810721930) (lf 3375457) (lf 84122774184073)) (node (lf 6510092317) (lf 119311441764505) (lf 15369207836) (lf 6510092317)) (node (lf 131403384971431) (lf 1908965) (lf 12483117114) (lf 131403384971431))) (node (node (lf 97316510998665) (lf 9150418326558640242840) (lf 136905641238745) (lf 97316510998665)) (node (lf 102815008792731) (lf 6510223377) (lf 3342709) (lf 102815008792731)) (node (lf 1482925) (lf 14967087315) (lf 131951999451166) (lf 1482925)) (node (lf 106114751783057) (lf 66528037642343) (lf 15033983072) (lf 106114751783057))))) (node (node (node (node (lf 1335431) (lf 106114751733905) (lf 136905372803241) (lf 16241942642)) (node (lf 936845489248239752) (lf 12550815914) (lf 136905573990584) (lf 936845489248239752)) (node (lf 10537361547) (lf 132505178579089) (lf 83572547584016) (lf 10537361547)) (node (lf 56628540203047) (lf 999920077649821850) (lf 11678277678) (lf 56628540203047))) (node (node (lf 13355901063) (lf 6863008549520194945170) (lf 16175194343) (lf 15435907174)) (node (lf 954862087519248530) (lf 1646787) (lf 1949918) (lf 954862087519248530)) (node (lf 120956816408724) (lf 7852433491) (lf 136349106503696) (lf 120956816408724)) (node (lf 11879653513) (lf 123709890928797) (lf 11677491246) (lf 11879653513))) (node (node (lf 11476885643) (lf 101717107859607) (lf 1085497268139327664) (lf 11476885643)) (node (lf 118208171532435) (lf 14564270279) (lf 3350935) (lf 118208171532435)) (node (lf 2080579601) (lf 8191327264458147414166) (lf 136349643374616) (lf 2080579601)) (node (lf 15906250925) (lf 123709890961617) (lf 123157516910646) (lf 15906250925))) (node (node (lf 96216999387275) (lf 136901614297257) (lf 139104933028053) (lf 96216999387275)) (node (lf 101715094446217) (lf 14832771277) (lf 3539297) (lf 101715094446217)) (node (lf 1368227) (lf 119311441666201) (lf 138548935098396) (lf 1368227)) (node (lf 1450033) (lf 1612345298024710182) (lf 13087801408) (lf 1450033)))) (node (node (node (lf 1597579) (lf 8855301943827497320616) (lf 9150666052578913616040) (lf 14362165334)) (node (lf 12013707411) (lf 1581121) (lf 1024059) (lf 12013707411)) (node (lf 102815008776331) (lf 1080978823225868432) (lf 95667175669776) (lf 102815008776331)) (node (lf 100616656707719) (lf 122059885199514) (lf 1597603) (lf 100616656707719))) (node (node (lf 110511187370119) (lf 12416622771) (lf 1974385) (lf 16643981418)) (node (lf 47832447000599) (lf 1745097) (lf 3482023) (lf 47832447000599)) (node (lf 1288046537603203086) (lf 14832836821) (lf 10939990040) (lf 1288046537603203086)) (node (lf 8560118009301034123400) (lf 139103053717661) (lf 11677769774) (lf 8560118009301034123400))) (node (node (lf 95118293049483) (lf 101167352037526) (lf 134706483585203) (lf 95118293049483)) (node (lf 118209782210711) (lf 15638077641) (lf 3457359) (lf 118209782210711)) (node (lf 6509813777) (lf 1777753) (lf 95667980976156) (lf 6509813777)) (node (lf 1360113478899384334) (lf 123709958062288) (lf 138550679928886) (lf 1360113478899384334))) (node (node (lf 96217938911371) (lf 136901614280857) (lf 9150688575524852891828) (lf 96217938911371)) (node (lf 972878684850667668) (lf 14832738445) (lf 3506535) (lf 972878684850667668)) (node (lf 10773348927599370633250) (lf 136903762026649) (lf 102265185058846) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 127008828350631) (lf 126456722931776) (lf 62126769446929)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 7181459531) (lf 131956428636256)) (node (lf 12013756563) (lf 1581232) (lf 2072701) (lf 12013756563)) (node (lf 12550627467) (lf 133605092925651) (lf 13087408144) (lf 12550627467)) (node (lf 127005875298439) (lf 16980386013) (lf 15436374118) (lf 127005875298439))) (node (node (lf 900803498022609030) (lf 16443187381) (lf 132507192107217) (lf 900803498022609030)) (node (lf 118207768879251) (lf 1026937276964864194) (lf 3440943) (lf 118207768879251)) (node (lf 122056462254230) (lf 14832803989) (lf 105563317338136) (lf 122056462254230)) (node (lf 102816082649227) (lf 1827031) (lf 131953073193006) (lf 102816082649227))) (node (node (lf 112711552966797) (lf 66524816023577) (lf 133605831098546) (lf 112711552966797)) (node (lf 7896026202252887867526) (lf 15638012041) (lf 3473751) (lf 7896026202252887867526)) (node (lf 6509797401) (lf 66526963769369) (lf 13087506460) (lf 6509797401)) (node (lf 131403519221931) (lf 893029) (lf 123157785346106) (lf 131403519221931))) (node (node (lf 1187857) (lf 136901614182553) (lf 1693419988130267224) (lf 1187857)) (node (lf 1269787) (lf 183623811121166) (lf 3457393) (lf 1269787)) (node (lf 1417385) (lf 136903761928345) (lf 123155906297886) (lf 1417385)) (node (lf 106114751783081) (lf 1071984270166769830) (lf 136352327729216) (lf 106114751783081)))) (node (node (node (lf 10134610055) (lf 102816619585683) (lf 139104396091597) (lf 1876074)) (node (lf 99516339626131) (lf 1663171) (lf 16980541660) (lf 99516339626131)) (node (lf 121506572230805) (lf 14430134419) (lf 126453501706256) (lf 121506572230805)) (node (lf 11879653543) (lf 16980353229) (lf 16912769148) (lf 11879653543))) (node (node (lf 10403029131) (lf 1396146674501828630) (lf 1085498367919587536) (lf 10403029131)) (node (lf 100615582834823) (lf 118210990497927) (lf 3424567) (lf 100615582834823)) (node (lf 2080612377) (lf 1540279456911474710) (lf 15369175064) (lf 2080612377)) (node (lf 7315267629) (lf 1585320401323098192) (lf 102266795671606) (lf 7315267629))) (node (node (lf 25840603766799) (lf 106115288719529) (lf 136905641320661) (lf 25840603766799)) (node (lf 101715094462613) (lf 14027432139) (lf 3440993) (lf 101715094462613)) (node (lf 4362280977) (lf 123709622509769) (lf 126454307012636) (lf 4362280977)) (node (lf 1071953480082866342) (lf 1941733) (lf 131953878499386) (lf 1071953480082866342))) (node (node (lf 114910844559501) (lf 9150449853405299277976) (lf 136905641238713) (lf 114910844559501)) (node (lf 10671595675) (lf 7583965201) (lf 3375481) (lf 10671595675)) (node (lf 1876141) (lf 14967087259) (lf 133051511095326) (lf 1876141)) (node (lf 132504104607919) (lf 136905372803303) (lf 1876163) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107231bc31d0689 0x7bc2d243d787ae 0x7ac28a41ed83da 0xbca0f6c1ed0a1e) (w 0xb3415b41ef85f6 0x13a628284e8883b 0x140225bc503096d 0xd9c15b46398a06)) (q (w 0x140428184de8c77 0x18f61fe84768a03 0x13fa31fc50509fd 0xc0428544e989d2) (w 0x12bc27643018afa 0x12f631f84bc89db 0x13d231fc2df0839 0x140423c44f58a0a))) (q (q (w 0x12e427c84b28a03 0x5440a6851a8c83 0x5ac11280148c87 0x191e12a823c8c8b) (w 0xd2a324c23708e5 0x89a325c2c5059a 0x70c24e464d845e 0x19461da813a8c9f)) (q (w 0x194e2f583970bf1 0xf2c1e683290c7d 0x19561d8838b0712 0x4ea32bc26b0305) (w 0x164400a4659817a 0x1394271465b8bf6 0x133e27c84ce8cbb 0xf3a27cc2090531)))) (q (q (q (w 0x1394268465f8612 0x73c17b84bb8976 0x12b625684be839f 0x13462cf86090029) (w 0x16362f3858d0029 0x164e2c985fd0029 0x162e2e9858b0029 0x174e1d483a5056d)) (q (w 0x198625081c7052d 0x18ea32bc2710cad 0xe5c32a463b86ba 0x12e625784b88cc7) (w 0xf7c332c3e10939 0x3c00981188ccf 0x16562ca80148233 0x19a614f82a10709))) (q (q (w 0x19ae1ef83e10935 0x12c226ac50509a9 0x162400a44ad895a 0x7c414b44b18b86) (w 0x19b60c982508b13 0x186a337c39f056d 0x19c62e385eb04aa 0x167c2de81f10305)) (q (w 0x7dc2de46738c4a 0x16440c146738ce6 0x5ac14345918c1a 0x199c32b467582d2) (w 0x167c0c146578cea 0x9c432b859f8c4a 0x12ac25a467584d6 0x1bc09c416f82de))))) (q (q (q (q (w 0x12d605981368957 0x117424346778216 0xa4c0e082868cf3 0x19f61f084528cf7) (w 0x19fe1448047050d 0x1a060b3816b04a1 0x1a0e087806f0279 0x1a1614e82a10699)) (q (w 0x114a343c1ff0525 0x43409b468988ba 0x141628284ca8d17 0x174c15b83030791) (w 0x121c2448467080a 0x12de25b84be8d1b 0xa5225fc203052d 0x140c266468f84c2))) (q (q (w 0x64c21583f6899b 0x1a460c981e48a07 0x161e2c385a90029 0x1a0634286810029) (w 0x23419b811f014d 0x8c611880a6823f 0x1142349c3a10249 0x78234ac3db07c2)) (q (w 0xc641a44697836e 0x59c0cd431986ba 0x1104167840c8337 0x85c143435d8886) (w 0xf741f084848d33 0x2d410f824c8d37 0x12be25784f68d3b 0x13de2d583510b75)))) (q (q (q (w 0xd1a34fc0bd026d 0x5f413d46a1862a 0x8bc14446a382ee 0x12de25b81d08d4b) (w 0x164a353c333014d 0x61c1f346a9821a 0x132e27a84ca87cf 0xe1427ac39b0cdd)) (q (w 0x1aae04a81368cdf 0xc92356c33108dd 0x97c14946af865a 0x10f621e84248d63) (w 0xe3a359c3350941 0x148a35ac29f0542 0x72c0f585b703d2 0x1ae618e838e8d6f))) (q (q (w 0xada35dc395056d 0xcc415b46bd865e 0xcc416a82b68d7f 0xd641af82b68d83) (w 0x1b161b882b68d87 0x11c2363c17704fd 0x1b262418489046e 0x11e2365c3930d75)) (q (w 0x6ac20546cd86aa 0x66a367c483090e 0x1b4e12686d18342 0x4dc04b86d584a2) (w 0x14bc00a46d7818a 0x193414a452f8a72 0x1b6e21583d28db3 0x52027c04f0245)))))) (q (q (q (q (q (w 0x69413e417182e2 0xada13ec297052a 0x19409c46dd8612 0x1b8611082508dbf) (w 0x1b8e1e782e70795 0x1b9615682b306f6 0x1b9e1e682cd0795 0xada1e9c3db07a5)) (q (w 0x13ea01ac17b006a 0xc741a444fb89ca 0x1bae00280748dd3 0x127a376c3b50ced) (w 0x6ac24346ef872e 0xb1c1a446f18906 0xb841c446f3869a 0x88422b42e1871e))) (q (q (w 0x1bde18283cc8deb 0xe241c2804905b9 0x8cc227846e8df3 0x1bf608982888df7) (w 0x1bfe1b9836d056d 0x1b72362c36b0d89 0x8cc14346dd8606 0x141c0a0852a8e03)) (q (w 0x138e27d84e28e07 0x4e227dc22108a5 0x194099470581fe 0x1c2617d84308e0f) (w 0x153a385c2070531 0xac075470d828a 0x1c36084870c8e1f 0x131226cc4e509b1)))) (q (q (q (w 0x9c1a444c58992 0x138c1df44c9868a 0x6ac14c44e38862 0x139613384888357) (w 0x92c12680250335 0xbb417483c88337 0x1c4e1fe83e28e23 0x122238ac25f0495)) (q (w 0x1c5e20183f30342 0xfc41f980290585 0x1c6e22e849a8e33 0x8cc239471d89ea) (w 0x14c238fc45108ae 0xd3c1ab8349016e 0x1c8608b838e86af 0x126a391c0b1047d))) (q (q (w 0x1c4c2db47258736 0x133427547138b66 0x13362db871303de 0x13ae1e6832f079d) (w 0x1c4e04b8093026d 0x129409b80410275 0x934012824a8e4f 0x23e04782308e53)) (q (w 0x662118c16d07a5 0xf84235419982ce 0x11ae1f0846e87a7 0xf52237c3e108e1) (w 0xa7416143d582da 0x8a60b582288587 0x6e20ddc1690375 0xa8419241b982d2))))) (q (q (q (q (w 0x8ae0b5822a864b 0x89a236c3e108d9 0xf84324422782d6 0x11ce1f0847288e3) (w 0x10920dec1690379 0xa7c16e442587be 0x18fe14f863e85bb 0x103a205c3dd0815)) (q (w 0xf74206440f87ba 0x19260b5864c881b 0x1b02326c3b70d71 0xa8435746b987c2) (w 0x1ab61f086ac8d5f 0x1bea360c16d0db5 0xed437146db87c2 0xf661ec845a8df7))) (q (q (w 0xc6214dc29b0625 0xf7c21e4313816e 0x10f61da86de8633 0x1a3222dc16b0db1) (w 0x12a4000468d8d36 0x59c00a4001898e 0x5d60ba801482cf 0x520b6c16d0029)) (q (w 0x5ac00a416982d2 0x5ce0b9801482d7 0x52254c5690029 0x167400a44c78b2e) (w 0x165e2cd80148ad3 0x522a6c54d0029 0x143400a45998b32 0x1e0038182802b)))) (q (q (q (w 0x60a006c00d0305 0x163c0c140118022 0x14362ff85948307 0xf522c7c2a30461) (w 0xf6c36043d587b6 0x166e19686da8b2b 0x60a0b6c2a302d9 0xba418c41838bfe)) (q (w 0x12a62b984a88633 0x15a2263c601098d 0x18142cb45698c0e 0x15362ab854c8b2f) (w 0x522ccc6030b31 0xe4c37c40158a2e 0x16a42d882b70636 0x34003816a8b3b))) (q (q (w 0x180600f80d68bff 0xa22302c0470371 0x12342de46c18132 0x1b6e16d838a8db3) (w 0x1cae229832d08ad 0x492396c427094d 0x1cbe07d8139007a 0x11522cec3b10b39)) (q (w 0x65c127473188e6 0x1cd61d586f68e67 0x3400880070b0d 0x9c413582030e6f) (w 0x1ce62d88295052e 0x6161fd818507ed 0x1cee11180c50499 0x16f21f4c3e90495))))))) (q (q (q (q (q (q (w 0x16d4246873d8942 0x1674174859d072a 0x1d061ca83cc8e7f 0x1b642da47438762) (w 0x1d1617184a08db3 0x1d0a3a3c41f0941 0xa222cec59d0e7e 0x132c179473f8442)) (q (w 0xcb424f44318862 0x1d0e057833e865b 0x4ea3a4c02102cd 0x2442c3474b80d2) (w 0xe2402483490992 0x12442da474d870a 0x1d461d883ca8e9f 0x16e23a9c467093d))) (q (q (w 0x16762ce85b98e9e 0x1cda3a7c0230699 0x83414b47378b62 0x58c0b085a50a1e) (w 0x110c16784408eab 0x11ec11683d88883 0x118c18b845087b3 0xf661ec84768eaf)) (q (w 0x223bc46508a5 0xbdc179803b002e 0x57439c85a48003 0x134a00bc7550a62) (w 0xd04044829b0002 0xb8c16e4001867a 0x2261db84a68077 0x1d3214dc2e50105)))) (q (q (q (w 0xfca172c3b7063a 0x1be21f9c3f90592 0x16f42d483850e8a 0xb72269c5b5091a) (w 0x1c341c647398e8a 0x168c24685bd0e72 0xee42b585b5092a 0x12c14544d389a6)) (q (w 0x134c08b838d0e1b 0x134e2da84950b46 0x153c3a6c1450ad5 0x1ce41c581090226) (w 0x12542d1848d0b7a 0x1c341c547398b6a 0x12542d18739022e 0x113c14447398b6a))) (q (q (w 0x1ce41c18759893e 0x12342de85b909a6 0x134e2da84950b46 0x1d32280c501077d) (w 0x4e43a647398226 0x1ce41c782dd008a 0x153c1cf84950b46 0x12342de84d30746)) (q (w 0xee43a647398b6a 0x134c1d1854f0e72 0x16f62da848d0b7a 0x2a405881370ad5) (w 0xefc26e84d5067e 0x1cb42d085b705f6 0xc441be83810e7e 0x168c26983910b7a))))) (q (q (q (q (w 0x13dc2d585b5092a 0x12542da45bd8b72 0x1d3602581b88e73 0x419e83270c79) (w 0x137c28284d50c72 0xaec17d83bf09ba 0xc9e08482888003 0x1b641d180170a9d)) (q (w 0x134c1c880010b6e 0x16e422485bd0b66 0x16ac2dd85850b4e 0x113424e400189ee) (w 0xafc1a540178512 0x1234171873c89a7 0xc741c285b50df2 0x41db85a90b72))) (q (q (w 0xf5c15283d889ef 0x8b40b784f309fa 0x18f423d81bf033a 0x137c2578639086a) (w 0xff41df84e309c2 0xd9c3aa853082df 0x1c34326419d868a 0x8c422b8645022e)) (q (w 0x67418e82bf057a 0x16c42d486d909ea 0x14c20cec31d076e 0x6fe1a2836702ae) (w 0x138c20984110999 0xbec2c285af02de 0x5be2db85b307fa 0x133421884110b69)))) (q (q (q (w 0x161c08b864d05b2 0x16cc1fe816f06ae 0x6fc15c82bf057a 0x125c27a83a30a9e) (w 0x6742db82fb0db2 0x168c2dc8449063a 0xedc27b83910e72 0x42dd85b10b52)) (q (w 0x119410e84528003 0x676082828a82df 0xf320dfc0970499 0x26c360422d8dba) (w 0x8b41ac83ca854b 0x1b9c2ce42bd8766 0x16b436c82bf872e 0xb741c543578002))) (q (q (w 0xc94005809907af 0x88412543d98df2 0x3d404580a68823 0xec41ab408b81e6) (w 0x129a000c0010b5a 0xe7415b40a78772 0x98c14943578742 0xd941ad82b6873b)) (q (w 0xfc4163871886b7 0xddc1b782b686cb 0x10c613a829886df 0x107619782e70839) (w 0x127a224c1030711 0x25c11444cd88d2 0x138614384df8516 0x13ce15782cf0d91)))))) (q (q (q (q (q (w 0xa2227bc21f04a1 0xc407944fd842e 0x14c405785a08a0b 0xd122c2c26704ee) (w 0x10b4253459d8592 0xbb417183848b4f 0x16f61cf871a8b5f 0x1c6c17d841b09c5)) (q (w 0xb4c1ff84f50b6e 0xd3c2d885a907f6 0x18f605f87328c73 0xc741db85af06b5) (w 0xedc2ce84f48d83 0x16c42d482e5063a 0xd6c36085bc85cb 0x16f6089828a8b3b))) (q (q (w 0x2c439b856b0c9e 0x8842d0823f0b0a 0x94c22e8215045e 0x13342118736847f) (w 0x16a427a82b70e36 0xfb425346c18b62 0x1b84386c3b90d93 0x2bc05685a10ad6)) (q (w 0x161436083770a62 0xc44194833f0152 0x135411f845308aa 0xd3c27384dd098a) (w 0x16c42ce85ab08ba 0x9bc39b43778b52 0x111429884210416 0x143c2138755087e)))) (q (q (q (w 0xbe417d82fd0b6e 0x12542d18377077e 0xd3c2d68639090a 0x42dc86d908ba) (w 0xe4424f43778b6a 0x1b6422e837709bb 0x16da1bbc0010b72 0x105c38d841f03de)) (q (w 0xb4c1f184f5056e 0x168c11f848507f6 0x131426784ed092a 0xca419e84db09ae) (w 0xaec22884530622 0x16ac1bb85b30462 0x1b6422e85b50b3a 0x16e42d885a9069e))) (q (q (w 0x2020f7c5ad0002 0xee409c423f80a6 0x138c20d849c86ef 0xe8c0ae854e87c7) (w 0x14c413a85a5093e 0xb942d583e306a6 0xfec24385ad05f6 0x16e40f7845d0906)) (q (w 0x1272172c0010db2 0x107c38d43e38842 0x114418d84f5056e 0x16dc1ff84050462) (w 0x120c2d885a905ca 0x16e40f786d908ba 0x1b6422e84dd0002 0x66a000c0010b72))))) (q (q (q (q (w 0xafc00041ef8442 0xec400042bf8db2 0x119c3674001857e 0xd4c3a142bf855e) (w 0x106e3a982b685cb 0x128a26bc3570715 0x98c14a44db8b36 0xefe17c83be89bb)) (q (w 0xa5414b82010ce9 0xc84064834889c7 0x139e19083488193 0x1122287c463093d) (w 0xba415b44498646 0x153e15984248a63 0x4da2b5c6450511 0xdc42e94585818a))) (q (q (w 0x10fa2cec3cf079a 0x126e20f849b08fa 0x11ba2d0c1c70939 0x2ec09d45a38662) (w 0x16b6074812a8b53 0x16c6012809502cd 0x8c60f181950461 0x12c22d9c1b70515)) (q (w 0x72c03a45b581f2 0x16e602381688b6f 0x172a2dac0fb0b69 0xe9c15b4639891a) (w 0x44c1c746c18756 0x4400684b08d9f 0x42414546d98b92 0x1b6600386d88e33)))) (q (q (q (w 0x1aea38dc06b03c5 0x3f409c46bb865e 0xb741c74733876a 0x25604a873785c2) (w 0x1b6239cc21d050d 0x9c414c46d98b92 0xa523a1c2070e7b 0x80414b475384d6)) (q (w 0x11ec27483e48eab 0x874230845288f7 0xa2c04b828688c3 0x9ac13886d889d3) (w 0x1d760ad854a8eb7 0x5aa3afc4f50711 0xd723b0c093003e 0x164a0fac17703ea))) (q (q (w 0x24c0b5435d819a 0x114411982268ec7 0x31c345476588ae 0x1d9e18e84568d17) (w 0xc74228823308ad 0x1da411384568ed3 0x64c1274769863a 0x5a40b381e48ed7)) (q (w 0xfe40d181988edb 0x444354419987e2 0x1dbe06381368d53 0x1dc629d80c70a5d) (w 0x188a3b9c3a30251 0x80c14946238d36 0xb4c164834a8eeb 0x8401183f88eef)))))))) (q (q (q (q (q (q (q (w 0x1dee3a2838a8ef3 0x1df607f83a30715 0x1dfe06580c50cb5 0x1c84192832b0715) (w 0xc00580d68e43 0x92c06587628f03 0x61c3094783849e 0xadc18d875e8f0b)) (q (w 0xe6c196875e8f0f 0x1282196c6b5055e 0x117427d44238846 0x1e2615d82f68ebf) (w 0x146a3c2c7850b8d 0x2c419f478b85fe 0x15c40a785148f1b 0x123c30e478f8bd6))) (q (q (w 0xc7422847918bae 0x1e5617d82f48f27 0x15c23cbc15d0a95 0x1c2b4479980c6) (w 0x1a3cdc621001a 0x17fa3cec1f703e2 0x162a3cfc1f703e2 0x1e862ec800d000e)) (q (w 0x4ea3d1c1130519 0x43425a47a580e2 0x5a40b381de8f4f 0x1ea60c1800d000e) (w 0x7840ef80410e91 0x1e8600887a08e93 0x1d223d5c10f0515 0x443d444e989d2)))) (q (q (q (w 0x1ea6274828a8e93 0x3425447ad8366 0x15e40088579000e 0x34008858c8f5f) (w 0x7d23d8c5ed000e 0x1cac23841f58852 0x1c42c6447188a6 0x1bc03881748f67)) (q (w 0x1ece03787b28f6b 0x1ede085810f0b19 0x17a23dcc3f30585 0x11aa3ddc5ef0576) (w 0xbc07646b38d66 0xbb421484248f7b 0x193c24f849d0372 0x1efe04b82508c9f))) (q (q (w 0xa2a0fac42103e9 0x8bc14347c18366 0x11b6359846c8f87 0x175c087810b0b25) (w 0x1f162ca84528d67 0x1dba222c6dd0889 0xbac09547c781f2 0x1dba3e4c3ab079a)) (q (w 0x523b7c3bb0216 0x1f2e038806d00de 0x1f3606680710279 0xc7c39b47cf8776) (w 0x44c35a87cf02d2 0x1a3e7c1b70776 0xa2a3e8c26d04e6 0x1f4e08781390086))))) (q (q (q (q (w 0x1d8609c87610511 0x16a3eac45d0939 0x1f5e040808505d6 0x3aa3b0c7d30ec1) (w 0x2e401680f30d4e 0x1274176842481e7 0x1a9e11b82ed893e 0x1620d3c1a701d5)) (q (w 0xbbe091812705de 0x2c1dc86ab0e6d 0x1f6613982988d57 0x34a353c6a70529) (w 0x78a3edc3490992 0x1c6a3eec779032a 0x5a43d7818b8316 0x1f7e2b981b3036e))) (q (q (w 0x77c035806702cd 0x1f7e2b987df03c2 0xc16182830b056d 0x1f8600f802503c5) (w 0x13d425047e3894a 0x1f9e246857a8fcb 0x1fa62bc85730d95 0x1be23f5c4930afd)) (q (w 0x12542bd47ed8762 0x10323f8c56f0fdf 0x10362218447084e 0x110e3e186050d49) (w 0x15c23f9c4910afd 0x14b23fac52d02c6 0x12442bd47f782c6 0x1fee36e83c88ff3)))) (q (q (q (w 0x73a3fcc7f90afd 0x73e15d818703d2 0x127a0f4c5d3093d 0xc3415b47fd89ea) (w 0x200608483888fff 0x160a401c2d3081d 0xab42074805891e 0x2016402856e900f)) (q (w 0x14d2404c2630495 0x103a405c5e306aa 0x7dc358440f859e 0x3143df8584901b) (w 0x203e15d83e48f7f 0x204615782b3061d 0x204e086811102cd 0x1a4240ac6810cb5))) (q (q (w 0xb6c1c346918856 0x7c41494817872a 0x206e02181de9033 0x78a01cc2d10071) (w 0xbc402c481b9036 0x49c09584a1007e 0xab437f865e903b 0x9cc13687ae903f)) (q (w 0x3400885989043 0x9cc136861f0fa2 0x208e10d82888fa3 0xa2414581b70ec5) (w 0x209e21584a6904b 0x15da414c2750529 0x190e321850b02ca 0x20ae10082070db1)))))) (q (q (q (q (q (w 0xf3a416c3990ca9 0x28407a482f8d86 0x20ce07f87729063 0x20d61b7826f1061) (w 0x12c235dc35f0d75 0xf5241bc0b30172 0xa8c2ca43d58546 0xc660e383188b2b)) (q (w 0x18da2d8c2a10b61 0x33c3bf4637876e 0x1d6e130875a8eff 0x1df2321c6430f1d) (w 0x2ec41b477d8772 0x19661dd86588f1f 0x1c12392c4630e49 0xeec34547058772))) (q (q (w 0x17fe00885fe8d17 0x1e9a41bc0b90e95 0x5fc0fa47a78772 0x205e1d8881683eb) (w 0x1c7a37cc6690df1 0xad415f471f8d2a 0xcb615a832c857f 0x3ca353c17d0d4d)) (q (w 0x43435540f382f2 0x20d60c088348d57 0xf62118c5950461 0x60c2ff43d98cd2) (w 0x3ce00280f28bff 0x1092118c0090461 0x5142b348398386 0x17643d0483b8c3a)))) (q (q (q (w 0x1cac23984528bb3 0x1d3e00f874e8e57 0x2c04f80f905dd 0xbbe12c8292813f) (w 0x77c40d81c30375 0xbbe17787488377 0x9423d0c0f90b09 0x20f63d980c50446)) (q (w 0x4da41fc1570aa9 0x6fc2c24841876a 0x13d436d41bf818a 0x4da36dc00f0f0e) (w 0xfb422947878176 0x1db6008876c9087 0xe2a3dcc7b907f1 0x24414448458762))) (q (q (w 0x18163028288908f 0x1ac2424c17d0d32 0x884238484b8412 0x213e21084a0909b) (w 0x214639581910b1d 0xf8e210846d07c5 0x1b0a429c1c3050d 0x67c20848558756)) (q (w 0x440b641ef83de 0x215e1ed8007001a 0x59a42cc2170bfd 0x74c149485b8022) (w 0x7dc14946998d32 0x132242fc27310bb 0x4241c54861863a 0xd0e26c834290c7))))) (q (q (q (q (w 0x2196100820710b1 0xa5a433c221050d 0x9412648698382 0x114a012c2210822) (w 0x11b424e486b846e 0x1a1416386bc88db 0x11aa436c349069a 0x153e176846d0a9e)) (q (w 0xb3e16782cd0911 0x11be110821708dd 0x21be2a781c708d9 0x160a438c1930495) (w 0x168c24447e78fce 0x3343b845a3890a 0x32c29747718676 0x442974873818a))) (q (q (w 0x14fc003853f001a 0x34003859890eb 0x5a243bc61f0022 0x1caa43cc011000e) (w 0x21ee131825f10ae 0x21f624e843b0909 0x21fe2ec849510ed 0x21da43ec87d0525)) (q (w 0x2206008879b0922 0x21f41f0845d08d2 0x21f6149820309f2 0x1782441c45d0909) (w 0x1772442c4950922 0x2216442862d0926 0x129a443c47f0939 0xf3a1e1c43f0786)))) (q (q (q (w 0xf0c14b84a50872 0x221c24e84810942 0x1b741e843c390fa 0x1b1424184670932) (w 0x10840c183df083e 0x21f413682730786 0x11fc20281e88873 0xf7c21081830872)) (q (w 0x21f4139826d0786 0x17fc344888083d3 0x9cc210885707be 0x1f421e1c87d04da) (w 0x5ac344879b0922 0x9b4139818310ae 0x1994003440590fa 0x21f4139826d080a))) (q (q (w 0x199400644058786 0x9b413983c3080a 0x1e4c31043c390fa 0xde442b88770922) (w 0xac41ee8483056a 0x441f0827503d2 0x21f413682730786 0x2ac29d41e9897e)) (q (w 0x1c2c940ab8162 0x141a15ac00d0022 0x1621e1c15b02ae 0xfe0958127007e) (w 0x2ac29980ad0b89 0x51c0a5851a80b3 0x2b600680148157 0x1e6a15ac6110569))))))) (q (q (q (q (q (q (w 0x12ec17a44058022 0x61c3144439839a 0x21b41c4443f8b9a 0x11fe1db831d05c2) (w 0xb2616482d30c6d 0xb1616282cd0c6d 0x186224cc01f026d 0x120a25dc61d0916)) (q (w 0x17ca2e2c3e107ba 0x1bfa2e6c6b703da 0x18342ac83ab0bf6 0x7f414b463786c6) (w 0xa1c12181de8ccb 0xa84155871e83bf 0x6d443342438546 0x1ade11084548557))) (q (q (w 0x6e21a4c0930691 0x5f436347938b2a 0x4e407d865a8d8f 0x1d863b081368f37) (w 0x40432d47d181fa 0x2206080828890fb 0x4e225ac0f90969 0x1de4161488780da)) (q (w 0x1a5a1f9c3f307f2 0x3ec36f469780ce 0xffe1ff84848ef3 0xc12444c375090d) (w 0xf3c445c3cb074e 0x223e39a86ff111b 0x50c30585190ab2 0x17ec3068151029a)))) (q (q (q (w 0x4ca448c1490a76 0x129a449c0b301f2 0x7c42c848958852 0x225e14b875303ee) (w 0x183a44cc26d0529 0x48a44dc5d5092a 0xba437f489d838a 0x101c1b78488913f)) (q (w 0xe22450c277083e 0xe7c1b748a38762 0x229e04e8126914b 0xdae116836b0795) (w 0xc12454c3330255 0x22ae1e583cd06da 0x127a456c45d093d 0x11043f248af846e))) (q (q (w 0x197e362865e8fcb 0xf341e783ab0d89 0x22c604d82268757 0x1282459c0590ae9) (w 0xe5c1e683cb113e 0x22d613a8888913f 0x73245bc3d507e9 0xc1c3ff41cd8c82)) (q (w 0x3c605480f08c83 0x173a3ffc6c50795 0x12342f846398c72 0x6760db819c9173) (w 0x77a45dc8590511 0x22e42fc41df8366 0x22f60e1828a9173 0x18d445fc4910c61))))) (q (q (q (q (w 0x230e24686149183 0x122c31648c58c3a 0xaec1f348c7891a 0x1e3626a878c87cf) (w 0x148a464c3b90a95 0xfda465c2fd05f6 0x123429048cd8806 0x23461bf8288919f)) (q (w 0x11ba2e7c48d0b9d 0x7cc0f04335866a 0x12342a041e18366 0x14b246ac54911a7) (w 0x235e19d8059015e 0x23662a4848b0a89 0x21e60c1800d10f1 0x9be234826f090d))) (q (q (w 0x127c46dc37f0515 0x70c26f48dd8386 0x26c1c644df82fa 0x1816302828691bf) (w 0x1012468c8d10941 0x12442f844058c42 0x124430a48e18bea 0x7043f248e38c32)) (q (w 0x1f9625288bd0516 0x1f963f2837f109d 0x9be26688a504dd 0x166c45e874d0719) (w 0x42424f82890942 0xea266c7190746 0x1abc1c6803b8096 0x42424f88ad0942)))) (q (q (q (w 0x1662357c7190746 0x92a3a6c5690922 0x1c00688a582ce 0x19fc11088e0917b) (w 0x239e11088e291cb 0x23a474c4910c3d 0xee42b743398672 0x23b624a85ca91d7)) (q (w 0x17c2477c3b90aed 0x1852478c5d1092a 0x23d62eb88f3892a 0x158247bc4950a41) (w 0x125431748f9892a 0xa1c42988788c5f 0x23ec26f85fe91f7 0xa741f844df8cce))) (q (q (w 0x229c35743f18546 0x6d414546af8746 0x66e42c819a914f 0x4a243ec10510f9) (w 0x12342cc48fb80a6 0x4405648fd89a2 0x8cc2ff40ad800e 0x230646388c091ff)) (q (w 0xce407a48c78442 0x240620384888673 0x3c00987650e99 0x240e15180090542) (w 0x22f2482c0a101d5 0x28409348bd8bfe 0x162c24784d0920f 0x1346004800f0026)))))) (q (q (q (q (q (w 0x1662452c16b1149 0x4c2c5c58b092a 0x1782484c009001e 0x134040490b8916) (w 0x14161328504921b 0x164a440c21f1101 0x902487c1050202 0x1abc30e44b7896e)) (q (w 0x2312357c1091186 0x50c2ad86af099a 0x13404146af82a2 0x7360e6812e9223) (w 0x1abe0a886af11e9 0x1aba237c46f090d 0xee43f346af876e 0x12941f949138d5e))) (q (q (w 0x2456084879687e7 0xbb4450800d0371 0x9bc22e87d511ba 0x245414548a18cce) (w 0x1e5a450c5731142 0x22843f94797899a 0x1abc1dc87970af6 0x5740b285088f2f)) (q (w 0x244c3cb88ea8fe7 0x65c0b947978d5e 0x214e42988d09143 0x5b2468c0b50951) (w 0x2402475c58f032e 0x61c407490184ee 0xcbc19b80ec901f 0x245610e82889227)))) (q (q (q (w 0x3400380110a99 0x1c1e07d8706922f 0x1fba48cc3a30941 0x1e5e1dc87970d5e) (w 0x1144229809b0c91 0x114445884528c93 0x1e5c35788ee8fdf 0xc441a184c28d5f)) (q (w 0x117410a84510482 0x5142aa43438d12 0xd0c266c4cd0f2f 0xedc2f480b10f76) (w 0x12442e885f90bea 0x17c42c78495091a 0x16942f781870ae2 0x4bc07b80168687))) (q (q (w 0xee41a185ea802f 0x1d621a1c6af0b82 0x1174228838306fa 0x125424885d10bea) (w 0x9dc3d847bb8d5e 0x179c13783ff0fca 0x2374176426f8bda 0xedc2f480b1002e)) (q (w 0x5e2e883d508ba 0xae40e881850e11 0x1e5417b84190826 0x12cc25784b9099e) (w 0x9bc2f982fb002e 0xf5422e84950ba2 0x17042f584a50f76 0x1e642f883430ae2))))) (q (q (q (q (w 0x5e35785a50772 0x15c424a84cd0ba1 0xee42f880170bd6 0x12342fc40178d5e) (w 0x1abc2f88017030b 0x17443af85f8802f 0x12442fa8495091a 0x1abc2c785f1002e)) (q (w 0x174426685f883a3 0xee42b88495091a 0x1abc2f881d10bd6 0x9be35788e083a3) (w 0x163424a88e50ba1 0x174213bc63d016a 0x9dc1268221092a 0x17c40e8801704de))) (q (q (w 0x88442941d18d5e 0x1ec447084950ba2 0x5c0e8826504b6 0x17c40c286af0be2) (w 0x4142c640178d5e 0x7460e08878830b 0x17fa137c295002d 0x9de333854f0412)) (q (w 0x9ac44284df08d9 0x5c137827504e2 0xbee24588be85ef 0xd0e316848d0c69) (w 0xbdc1a182f705f5 0xbee25f887e85ef 0xe8c138866110fd 0x15821a1c753052a)))) (q (q (q (w 0xffe2bd83d5828a 0x104e2a981450add 0xee41a183ff092a 0x18bc2f14343802e) (w 0x5140a7850887ff 0x236a257c7f10833 0xa5c33a86610382 0x1812259c497052a)) (q (w 0x237424e44b98bfe 0x5c2598342899b 0x19241f085fe8687 0x144a238c85708e2) (w 0x12342f244df91ee 0x20a400b462f892a 0x192613584708c7b 0xdfe091837f0255))) (q (q (w 0x1cc41c1837d0251 0xdfc051809d044e 0x9bc1388471038a 0x28e00b8753052e) (w 0x16fa137c83b0b05 0x192414a437f91da 0x12bc3a182970402 0xbdc00b83b90146)) (q (w 0x21da051c3430c7a 0x12342cf42f7891a 0x9c414a447190ee 0xd0c3a98471095f) (w 0x10643f34471802e 0x8040e0828b0212 0x5c1dc829708e2 0x175a051c3430146))))))))) (q (q (q (q (q (q (q (q (w 0x28c47a4343892a 0x12cc246861c88e3 0x11c40518615002e 0x60c00888bc8147) (w 0x28c347801688e3 0x17742478630802f 0x1d7428540a38c5e 0x123c31a44198832)) (q (w 0x242c2f244b38926 0x5042ad44b38966 0x177623282ec8b7f 0x52c29b45e582fa) (w 0x5443fb462f82a2 0x18f607e86a48c63 0x52c283820110e9 0x5142954649829e))) (q (q (w 0x55c2a546758296 0x18aa33ac6750a5a 0x15ba2efc5df092a 0x97c324462b8fd6) (w 0x5c14a829704b2 0x1eba357c3bd0396 0x142c12c825f0402 0x1c260b08295052e)) (q (w 0x72c00b86af0a5a 0x18bc2b846af877a 0xef40e580170d5e 0x1cc643c82868d5f) (w 0xa523aec66710b2 0x58428c475f84be 0x147405647958a76 0x14ac0b085088f33)))) (q (q (q (w 0x55c48b43c38786 0xee435747bb90ea 0x122e24584048d5f 0x14b23ecc2070fb1) (w 0x141a3f2c14f02c2 0x1f963f2850b0296 0x15723f5c0fd0515 0x1eee3dd887502ae)) (q (w 0x48c09483370149 0x1fde31185fe814b 0xf8a414c2010521 0x7c37043e382fa) (w 0x176c24a86269077 0xfb422b45db8576 0x17fc43d46278496 0xfbc1a6485384b2))) (q (q (w 0x5e4428871487df 0x21ee12c887a90a3 0x167a458c3ed0b1d 0x85c42448bd8916) (w 0x236e0e5842c917f 0x23962ff80070da9 0x216a476c3810941 0x216e0068183000e)) (q (w 0x16e22d0c5a105d9 0xa24143824d0122 0x16e62b98221004a 0x1fe2477c58f1099) (w 0x21a443345b98b72 0xa240e188ec90d3 0x23b611088670dea 0x1522384c14b0e11))))) (q (q (q (q (w 0x2b247bc535091e 0x2b60a7851d0ea6 0x150228ec1c70421 0x1c24485c535092a) (w 0x342d8468f8d1e 0x129c33d88bf0c4e 0x644110824d0c46 0x7bc14c41918822)) (q (w 0x1cac155885683df 0x90c428884902ce 0x245a311c2210822 0x12442a046278aba) (w 0x1dd40cd48498a8a 0x1d54283419b8cce 0x98412f8875029e 0x1dd6384829504b2))) (q (q (w 0x1c2429682610b71 0x29a2dcc7750d1e 0x44409c468f9086 0x65c3c1470980ca) (w 0x32c3a54775914a 0x44434a847e8f07 0x10403a4695863a 0x90c0b988529087)) (q (w 0x1436286825f04c6 0x149a428c10d0b09 0xedc430406180c2 0x17360e585cc90a7) (w 0x21ca3b8c0bd0ee1 0x8ec46b48618176 0x235e0f483e290e7 0x211a384c3b90e11)))) (q (q (q (w 0x5f404f48478126 0xa9e153881e813f 0x127a324c6490c5d 0xac4279481f874a) (w 0x135e35a84d689e7 0xa9a44fc3b1113d 0x118c40f42a78562 0x13ce16684f28563)) (q (w 0x1c8234cc2590d31 0x3140b4481f808a 0xacc1eb49178196 0xcae39b83250656) (w 0x207c48b816b0519 0x4e409b8585003e 0x16e405181130d6a 0x188a1ebc28f0d5e))) (q (q (w 0x7ba311c73b004a 0xf5c31184750322 0x16e414786af0396 0x21a443d41918146) (w 0x28c0c883d70442 0x65c085850c8323 0x98c15588ef0512 0x884370824d10f6)) (q (w 0x28c0c880cf1182 0x9dc14341918b72 0x22fc23681c70372 0x9de0e1887883df) (w 0x7ba155c5ff0e61 0x72c3e9829709ba 0x6442dc828f0d5e 0x7040dc41ef910a)))))) (q (q (q (q (q (w 0x219c14b87d307af 0x188e10386b08a1b 0x20ca358c2590529 0xf0c14b8211038a) (w 0x64414a825f04c2 0x21fa0c8c1cb0b72 0x1ac40c884bf1096 0x1abc2dc81ef0a1a)) (q (w 0x21fa0c8c1cb051e 0x14340c887550c46 0x1abc0f785b90396 0x1d3a0c8c6b1051e) (w 0x132c3c441c5863a 0x64425d41ef886a 0x10d646785288423 0x114225dc5af0941))) (q (q (w 0x6fc3ba450d8542 0x1abe3bc8592837f 0xdee1e784eb06f5 0x1752275c6e5061e) (w 0x22a41e547319016 0x51c28443a7874e 0x1c0e381852c8e77 0x1d3e2c1813f0acd)) (q (w 0x1cee381813f0e75 0x1dd61e5836d0459 0x1e2632888431081 0xe5c1e586ad093d) (w 0x1ac443782968d5b 0xad2405c8c10fa7 0x212c25f81910d5a 0x1374460880b0d62)))) (q (q (q (w 0x219c0e0887a8d5b 0xa5c14a80a30442 0xd542a0480b8d5a 0x7043ae43558c1e) (w 0x183e3588867052e 0x21fc40fc3970cc1 0x183c358819111ea 0x1ab640586ad0ebe)) (q (w 0x175a405c3970799 0x22f22eac5d506a2 0x16fc2bb484384be 0x104220cc4190a36) (w 0x1654426872b0d32 0x28c25382210002 0x156a2dfc8c10d5a 0x8440004699827e))) (q (q (w 0xe1618e83848423 0x21a62a2813f0ac9 0xf8c3ae82590335 0x23b40dc419b9096) (w 0x219c2c78289008e 0x16fc2d3819b0442 0xf8e3e985be8337 0x7fc21481f505dd)) (q (w 0x1c543ae41f59096 0x163c23b81dd0366 0xf8c253822110ce 0x16fc333819b03ea) (w 0x152c0a9850a8337 0x1eba0fac73b0e06 0x80443a8627027e 0x17542f142ef83ea))))) (q (q (q (q (w 0xffc24a835487c7 0x203443f43558e62 0x169c0cd86b10b12 0x40c888f48b7f) (w 0x212c35882fa8bab 0x183a0cdc5bf0336 0xa5c14a886f04be 0x1ab400042fb8d62)) (q (w 0xa1a0cdc19b104e 0x21e20e9c24b03a6 0x21640e945bf8366 0x178e31787f483a7) (w 0x1612307c1610a29 0x5943e546ad8216 0x58c29747038f66 0x4e408787b70e2b))) (q (q (w 0x178c35685e30e06 0x17440b185348d5b 0x10440ee87008a6b 0x16543e2884d0e56) (w 0x1caa0eec2430442 0x13f6110858f09fa 0x1b4e11086d30dc1 0x1632398c10f09f9)) (q (w 0x314398886102c6 0x28c2f186ad0da6 0x13f2369c19b1182 0x1c0c09d44fd822e) (w 0x1b4427b47318176 0x1cc205ac0b50d3a 0x213445244f78cee 0x2d427e824302da)))) (q (q (q (w 0x1b4c46084a703ba 0x22042c641dd8146 0x13dc35644fd833a 0xa2c0da88ba8d3b) (w 0x15540808184836b 0x6163db8571028a 0xa2c144821f02d1 0x1b4e47486208da3)) (q (w 0x153239dc0bb11a1 0xa22085c10b01fa 0x124c2fa475d843e 0x183e30785368927) (w 0x3aa3dbc7870dbe 0x1cec09b47c5813a 0x112239dc52f0952 0x1f2e2c2862b0746))) (q (q (w 0x155405d81570a6d 0x1f4e02080fb0276 0x1a023cbc7970ae1 0x14aa3bfc10d0efe) (w 0x11523fac0fb0176 0x5a41464317862e 0x162c35a828d82d6 0x5740a8854a9097)) (q (w 0x54439d47978f2e 0x36c3cb84fd033a 0xe2227bc6ad09ee 0x58c39d44fd8746) (w 0x5740b1852a8d5b 0x2c39887d301f6 0x21360a884a88e77 0x21663cb81850202))))))) (q (q (q (q (q (q (w 0x162a426c84d0b19 0x1c52437c5850956 0x1cec086858d0e62 0x1fc234ec69d10de) (w 0x13dc38ac8f102a2 0x54447844f78016 0x212c00986d10f96 0x213227bc79709ee)) (q (w 0x13dc398c1070206 0x7740cd869d0f2e 0x2c39041dd8b4e 0x16f436884f78096) (w 0x16cc36845a78d6a 0x1b4427b828a8b67 0xbe422344f78d6a 0x1a76119849e85f3))) (q (q (w 0x1b4619d81110efd 0x26604b809908ad 0x1c860b281630a0d 0x1cee3db80bb0dbe) (w 0x4dc39d86ad0b19 0x1ec22c2c12d0b0a 0x57408546ad82a2 0x1fd2085c185021e)) (q (w 0x1f4c09d815d02c6 0x41442c41858082 0x5742a6473b8f2e 0x6142c680ff0eff) (w 0x135a0c2c8510b0a 0x3c1b3863b05b6 0x141445388e489af 0x30c36a821709ae)))) (q (q (q (w 0x14162f684d789ee 0x14140a8857909ad 0x178c1de8643109a 0x174226bc1850f2e) (w 0x66c26b84938926 0x16160a8862a8a0b 0x66c0c284d70a0a 0x61405a85e289af)) (q (w 0x66c26b8493016b 0x61426b80b50b0a 0x1cfc38a40b58336 0x1cc40cd8185016a) (w 0x2d60cd81850f2e 0x1fcc2aa815b0a29 0x77444a80b4830b 0x7940d285be816b))) (q (q (w 0xb6c422449383c6 0xc5e231831685b7 0xd16150829d0689 0x229412880bb04fd) (w 0x5d40b8816702d6 0x135e279830e82cf 0x128216dc11105b5 0x21cc45944f385d2)) (q (w 0x161608987608a0b 0x1d2a2dfc1590a0d 0xc6c37c462b819a 0x57c28446d58566) (w 0x31c273471582aa 0x16fe2df852a89cf 0x150e291815f0a85 0x10f2328c0b90ca1))))) (q (q (q (q (w 0x1c542df4731821e 0x8c00f834a8b7f 0x5340a185088697 0x14f405585768a13) (w 0x5442f840ab8fca 0x594290474b8c2a 0x1ede3a5857a8ec3 0x155429b813f0ae1)) (q (w 0x1f4e0a4852a8f97 0x1f962f881630a81 0x179a3b1c0cd0ec5 0x1d8430a47f38292) (w 0x14f40af851a8ec3 0x101c27247218e42 0x212e18583ce8feb 0x21663a187530b3d))) (q (q (w 0x21723e9c1430fa5 0x162442b885d84e2 0x1f9430a486f8ea6 0x156c0a185768fcb) (w 0x3b2439c7970bd6 0x134a43dc09d016e 0x183c2f544d381a2 0x50400a460f8e42)) (q (w 0x229610184469103 0x2292453c6650155 0x5542a548a58842 0x1f2e3e587d30a5a) (w 0x159c3e9c1430bf1 0x10340d584469153 0x8740d985fe8357 0xd261a487da881b)))) (q (q (q (w 0xa223edc19d0ad5 0x1c6a206c28b081a 0x14c0dc471b832a 0xeec34f48b3809a) (w 0x1de429748bb81fa 0x10ac0c688cc917f 0x4040b48286919b 0x6760ce87db0c8a)) (q (w 0x48a3edc1b702d1 0x56428548cf81be 0x5442b6454b8a96 0x1eb432b48d18b8e) (w 0x219a3d6c68703fe 0x152a023c73f008e 0x126c36245098a12 0x1436151850c8937))) (q (q (w 0x16602c85050ad9 0x111208cc1190d69 0x7a42338279034a 0x45c0da4445846e) (w 0x152e07e81368a0b 0x20dc09b80f90ad1 0x1942b447078e0e 0x1c1c29248e580d2)) (q (w 0x15140ae856502ca 0x1c1e0a8857f02c6 0x2cc05c87790ad1 0x15142b285250e0e) (w 0x58c0ae81650afe 0x1f44442470782a2 0x2cc2b448e98c0e 0x151429287090172)))))) (q (q (q (q (q (w 0x23a42b2815702b6 0x20a4103840491d3 0x37406f80a10102 0x23b6135840481bb) (w 0x1074100820701ea 0x37404180810256 0x1012040c6070c42 0x14c10388ef8ea6)) (q (w 0x9c447649178aca 0x245c48dc29111db 0x7c00d808100a6 0x17d404881070ad2) (w 0x6e2b285250a8a 0xa2a040c0531235 0x8e4049822b1166 0x49c19783a307a6))) (q (q (w 0x28441a88310b72 0x7f4103807d080a 0x14c02a88ed0102 0x48a040c5650c0e) (w 0x2062b2808101ba 0x81c20280a10245 0x20a203cc91b00f2 0x20403c8053119e)) (q (w 0x151429285650036 0x15fc0a5814f028a 0x6e38385f511d2 0x14e050870b0809) (w 0x48c3aa807991da 0x3ac03e82908103 0x1d54476808100f2 0x53c0a285250aca)))) (q (q (q (w 0x1c1c2fa81370afe 0xc447740798036 0x23b402988ed01d6 0x51429285650eaa) (w 0x6c38385f5029e 0x149408688e480a7 0x4ec07f856502b6 0x6c03c80530afe)) (q (w 0x3e4472813a80a7 0x15fc2928565026e 0x15140a5816102ae 0x20a00dc01b00a6) (w 0x4aa029c3c70242 0x14a03cc3cd00fe 0xa5a029c6c105aa 0xf34182833300f2))) (q (q (w 0x181c00d8619111a 0x186444680530c42 0x14e31086070036 0xc1403cc333024d) (w 0x1884303888d079a 0x14c1cc801b0c32 0xf32029c01b0c32 0x1f600d86190732)) (q (w 0x1f4182807b074d 0x1864310860700a6 0x200425940538036 0xbac07f812880ff) (w 0x15fc00d86190d86 0x1f420e8545028e 0x14c29286210c0e 0x6c27586188103))))) (q (q (q (q (w 0x14c03e82cd085e 0x125431640818102 0xbac09480fd0bc2 0x15fc00d86190d8a) (w 0x1f420e8545028e 0x14c29286210c0e 0x3fc093407d8102 0x181c310822d0666)) (q (w 0x6c30c807d0c66 0x14c29281470afe 0x6c30c83990a8a 0x6c1cc861880a7) (w 0x6c30c80530796 0x181c2c284b280a7 0x125c02988690afe 0xf2c198849e80fb))) (q (q (w 0x181c3108305074a 0x54c292801b0c32 0x202c02985450aca 0x6c30c807d0c6a) (w 0x1f636583cc80a7 0x2061e5811f01d9 0x181c310889f1181 0x14c048c01b0c32)) (q (w 0x5541cc856480a7 0x14c2fa80910a8a 0x13f206ec01b0c32 0xc14194807f01fe) (w 0x159444680dd079a 0x57c0aa857f0a4a 0x17d404885450292 0x188400d861900a6)))) (q (q (q (w 0xa5c2fa401b8c0e 0x44c1c5405382a2 0xc4426a833e80ff 0x19c0f0409189fe) (w 0x87c141832a80cf 0x48626582f481bb 0x122209dc19307f1 0x101c2728483088a)) (q (w 0xf041e2849a8457 0x2402115c4a50456 0x1db2115c22b06ea 0x1382116c00d000e) (w 0xe5c1ec42398f86 0xca618283cc85eb 0x17ea195c3ad0795 0x74c1494333868a))) (q (q (w 0x74e0c08819101a 0x54c2f487530a75 0xed4447429382b2 0x1de433b865a867f) (w 0x17ec19f8017106e 0x1cc432d433f8c1a 0x15d41da86ed106e 0x1ac42c843a58c16)) (q (w 0x16121d3c7550c46 0xf062fd889b076a 0x1f0c0d880630399 0x15d402c86a501ee) (w 0x7f42d581e70782 0x226c14a826b052e 0x18f42ba41cd874e 0x182c0ab814b0ab2)))))))) (q (q (q (q (q (q (q (w 0xa54135853b039a 0x81c14b41cd9136 0x7363aa81cd0b22 0x5740a183a50a75) (w 0x7342f4889b02aa 0x1a4423865a83cf 0xed4399843d0a96 0xe960f385591136)) (q (w 0xe942ba83b11121 0x226c08481cd0bd2 0x20921d2c1e70ab2 0x3f403681330172) (w 0x54429d8575067e 0x15641d2860b02c6 0x73444d85e903ce 0x224c3cd41cd8bf6))) (q (q (w 0x225c00b814f0aea 0x5942f4815b0ab2 0x73430587950a32 0x10c145889a83cf) (w 0x12d40f3865b0082 0x53c2ba8897002e 0x5942f4815b0ab2 0x73430587950a32)) (q (w 0x4dc07e889a8087 0x5c02181e78172 0x17a42ac8575112e 0x5940ad8795029e) (w 0x10e0e685190c16 0xf3417585ad0529 0x18342fd86ff0c6e 0xf2a08dc11b0086)))) (q (q (q (w 0x17a408d833f8732 0x14640f38575029a 0x10c1d88043039a 0x4dc089889a8237) (w 0x5042ba83b50172 0x73428c811b0ab2 0x1264399411b8086 0x66a0f3c3b501fa)) (q (w 0x79c44d43a589ba 0x156402181470aea 0x146408d853b02a6 0x1fac2ba411b839a) (w 0x7440a981470ab2 0x183413a826d0a76 0x69444d81cd0a32 0x196a0f3c297052a))) (q (q (w 0x226c08d86770f56 0x156443e828a874f 0x7441d385750282 0x73428c860d04fa) (w 0x6941d2889b0236 0x79e0f38297052a 0x15d409b809f01ad 0x14ec2ac814710fa)) (q (w 0xa540f3826b0526 0x226c08d81cd0a32 0x27e02183b1074a 0xed431b80e10e5d) (w 0x19dc09b865b067e 0x15642ba887d076a 0x57c0ac814d0a76 0x46c04f889b0bd2))))) (q (q (q (q (w 0x10e0e685190086 0x27e240823704f5 0x1ea206bc09d0249 0xb0a08dc1b303e2) (w 0x5c1bc41258046 0xb1c0928492839b 0x79e22e82ec824b 0x8a2149c1130cc5)) (q (w 0xdcc42542c38136 0xe9645585d306f3 0x7040e387d50471 0x1b5437382b68473) (w 0x11a417643a78dee 0xec41d243c182fa 0x10341c08454874b 0xf2a1e2c179043a))) (q (q (w 0xc7411443d38d96 0x6940e843d9863e 0x4da20ec297052a 0xc2436544458b6a) (w 0x16c42c786f48613 0x11a60db84110326 0x126e2b081430be1 0x83e0b98171041d)) (q (w 0x1d62259c62f0bd5 0x12d61d188010212 0x77a0e9c25903a5 0x77e252881903e2) (w 0x1be2265c2d30815 0xf402d4315862a 0x1466042808709d7 0xa6a090c1210865)))) (q (q (q (w 0x8dc202429b85be 0x10ce14b8295034a 0x1072292c3a310c5 0x14ee14582950d4a) (w 0x1c0427040fd81fa 0xb5435e4545893e 0x11ba2a5c0eb01de 0x168c20582af05a6)) (q (w 0x1d32157c2170442 0x352205c21f0442 0xa62237c017076e 0x524259455990ca) (w 0x15a62f1853d0aee 0xec42acc0ab0ab2 0x91406580bf0d36 0x52c42445758816))) (q (q (w 0x8842c8c7f90aff 0x239c20580cb017e 0x1b0439a87fe8b57 0x174c211841a8b5b) (w 0x22dc2018401000e 0xea425d441b8012 0xbd2192c2b3064a 0x106c19286c5057e)) (q (w 0x85c10f8221118e 0x9c06880090492 0x9142d5869b0aea 0x174c3a340d18816) (w 0x1a6c34683710d8a 0x15d42d580d1118e 0x346122840b0012 0xafe34d81770a09)))))) (q (q (q (q (q (w 0x190c36e822b0b39 0x8ae007820b03d2 0xdc20f8307088d 0x6bc16a80e50d72) (w 0x1fd424283310456 0x85c15f85ff080e 0x34400780030492 0x35201bc2450d36)) (q (w 0x230206ac35b06de 0x169a01bc221006e 0x396067810f0772 0x3440018221006e) (w 0xc11080e4806f 0x45c2d940e581a2 0x4068800f0006 0x1a6c28280d0835f))) (q (q (w 0x6b4045422b848a 0x22241ba84670912 0xbc441c42498f96 0x41425081290516) (w 0x85c1158249075a 0xa54072803701a2 0x135c1e8422b848a 0x4a4028804d01aa)) (q (w 0x3c00181050d82 0x22241ba833881ab 0x10240d680d50f96 0xcd43a841ad8d36) (w 0x3543e5888906ea 0x168c0d682af0802 0x85c10f82210456 0xdc072869b01a2)))) (q (q (q (w 0x13da01bc245052a 0x21cc0618017020a 0x88414a80370ab2 0x1a6c07280d10006) (w 0xde0d781cb048a 0x30e465878b0c2d 0x3460ef82210421 0x88446b826305f5)) (q (w 0x17fa068c0d1052a 0x34410b86670ebe 0x884421829481ab 0x34606a80d1042e) (w 0x3560e9818908e1 0x211c2c981910b0d 0x344394824d0cfe 0x344125867b01aa))) (q (q (w 0xf6c27d848a81ab 0x18940bd867b0302 0x3541f083df093a 0x127445e40d581a2) (w 0xf840bf83df09f6 0x35412f825907b6 0xa1c12c841c81cb 0x34606a80d101ca)) (q (w 0x35624e84651109 0x229a072c81908e1 0x35407282610772 0x3560688667101a) (w 0x21d2072c37d08a1 0x7f4130879902c2 0x626252874908e2 0x96434385e51109))))) (q (q (q (q (w 0x3441ef880d0312 0x344051858901aa 0x175206ac0d111ea 0xd0206ac0d501a2) (w 0x93a057c353015e 0x98c4048189806e 0xa401386e08323 0x86010883a804f)) (q (w 0x1bd2014c8570cf9 0x6b60b4816d0542 0x21aa0d7c867108e 0x74e363827f0f26) (w 0x5542bd87870a81 0x6d440a41df8286 0xd6c3bb84d309ca 0x6d619d84a5056e))) (q (q (w 0x846252839f0ef5 0xde10f80370369 0xc21380b511c5 0x11b432786ef1072) (w 0xa2410b828b08d6 0x230410884a5065a 0xc06e40b58e7e 0x84405a803709ee)) (q (w 0x230436986b5065a 0x1294145873f0512 0xee400b8590806f 0x1c0425c40b58c32) (w 0x168410083d7040e 0x7ec02940dd841a 0x213c3fc8619080a 0x230444a83b90762)))) (q (q (q (w 0xec4343887280a7 0x44c0848895046e 0x14c34e8289093e 0x1fe2029c8851182) (w 0x18641dc81b5828a 0x14c1d18565072e 0x2d2029c8951182 0x14e02984a70762)) (q (w 0xa94144869d0451 0x5f427040b58712 0x14c252801a8423 0x20e4108842480a7) (w 0x85e08a875c8423 0x181c08d843305d9 0x22144608053094a 0x5c2bf40538036))) (q (q (w 0x18641dc87f900a6 0x2382029c01b0762 0x1fe430c805302a2 0x6e00d83b90762) (w 0x63c13381890495 0x21dc08b88a080a7 0x67c01b8217085a 0xe7425383c103b6)) (q (w 0x23040cd819103d2 0x6c2488603110a 0x6260848560806f 0x1d2c0a183970caa) (w 0xdc47085850ff2 0x180c44286d31182 0x158201bc01b0922 0x44c08487f90286))))))) (q (q (q (q (q (q (w 0x63e00d8491110a 0x18520c8c7cf0b79 0xe8c2b0839702ba 0x2d400d84911182) (w 0xdc44288c1031e 0xa241618388816b 0x217c44a854e831f 0x9dc0c781170372)) (q (w 0x63e25084e10386 0x127c0c782370529 0x17c401b86d31182 0x221400d8491016a) (w 0x221408981b4831f 0xe8c2b083970c2a 0x6c24888c1031e 0x63c3528294831f))) (q (q (w 0x124444280b50be2 0x1074270418f8036 0x2d42f8818f033f 0x124444286d3006e) (w 0xe8c1ea40378036 0x1fe446084a1016b 0xdc1d886150772 0x237a0c7c01b0922)) (q (w 0x6d634e82290506 0x6d4144810907a9 0x8441cf82e30a8a 0xec430a88851182) (w 0xee43fc801b0922 0x1eb445341c3806e 0x129430188850c0a 0x235c01b83b90762)))) (q (q (q (w 0x76e00d84911182 0x8a40da800b05b9 0x76c05a85450d3a 0x23040c781c3083e) (w 0x12441d88615110a 0xdc1dc87f90036 0xec41dc87f90e96 0x2d600d8491006e)) (q (w 0x221405a80d10e95 0x1fe400d84910762 0x129a00dc0370772 0x8dc0e986b70706) (w 0x5e412c825d04b6 0x6c43380470e7e 0xdc234824c806f 0x5f400d88670c0a))) (q (q (w 0xe2c1dc846e806f 0x50c0c440b5908a 0x1cfc30f841d0be2 0xde00d803710ce) (w 0x1cfc01b81130af5 0x11c0d740378036 0x6c012824d008f 0x626433801a804b)) (q (w 0x98c0cd83b101a1 0x1524084874e81a3 0x32c05f8037091a 0x10ec4038424831f) (w 0xf1411885030946 0x11dc12e81b90b1e 0x5e40be818108ca 0x840138003004a))))) (q (q (q (q (w 0xa424940278036 0x1f2a014c1d7034a 0xa43f1819b0212 0xc01282470372) (w 0x32c05f801b0042 0xa60c4818f004e 0x9401480d10d8d 0xf7c13b4029817e)) (q (w 0x9c01480530faa 0x1cfc0c4801b031e 0x9e00d80470036 0x3442b387d30fcd) (w 0xdc24681090226 0xa600d873f004a 0xf8443382770941 0x1bd4229816f0702))) (q (q (w 0x1cfc08b811511d6 0x6c01386e10342 0x132a012c029004a 0x220c0f481a307d6) (w 0x66c13188090cf2 0x129a013c3b9014e 0x6c34480299162 0xde01283b90146)) (q (w 0x116422b80910d99 0x29c34783ed008f 0x33c1aa889b0152 0x28c01388f104ae) (w 0xffc12680bb1216 0x9400d824b006e 0x11e023845280a7 0xd5412b80530b1e)))) (q (q (q (w 0x226c485803707fe 0x93405480cf0176 0x28c01388f10496 0x11da029c0250036) (w 0xee40d0827f0052 0x9400d80a3004e 0x24606d847500a6 0x1f942b083ad0dcd)) (q (w 0x23c41dc80a303be 0x1b7c28940a781b6 0xee4053849502be 0x44436d811111e2) (w 0x32c1dc83db02da 0x9c0488251018a 0x11c012801b0146 0x24412880cf1136))) (q (q (w 0x14c129801b004a 0x65c4098136808f 0x11dc286858f0123 0x9440d0827f08ca) (w 0x9405180270772 0x11a053c0530036 0x29c05480cf06aa 0x11e23a802501b6)) (q (w 0xf2a053c8f307c5 0x29a054c3b9072e 0x29e23a889b06a2 0xc7406484c90d01) (w 0xd3c05480a70d2a 0x2ec1dc80a30036 0xc741f7858e814f 0x1c342c740a98ece)))))) (q (q (q (q (q (w 0x114a05fc01b08ae 0x13fc23c84590052 0x14c12983b909aa 0x242c05d8251014e) (w 0xa600d8025008e 0x2ec12883b90121 0xc44014833d0bb6 0x2a444d80bf0542)) (q (w 0x242c05d8251014e 0x9400d83b9008e 0x5b436f87148053 0xc8c1c083a30196) (w 0x242c22a849f04a2 0x9a4344845d006e 0x23c4029802907fe 0x28c00d83b9004e))) (q (q (w 0x5244784027804a 0x242c01387f10053 0xec406a4037804a 0xdc13180478336) (w 0x1a241f4858e806f 0x28c00d80539106 0xa201bc037004a 0x9c3f88037008e)) (q (w 0x14a014c0251216 0x94051801b04d2 0xc6c22a40378052 0x21c400b405388c6) (w 0x1b2412540918762 0x2462c780290122 0x23c43a581510685 0x127c22587ec814f)))) (q (q (q (w 0xe5c151801b055a 0xa8c21182b68153 0x29c054839707b6 0x984132825b10fe) (w 0xa401387f10122 0x6c01280a300a6 0x137c0a688f08053 0x2461d883050336)) (q (w 0x2a605380d50335 0x2a41d880911015 0x114c22b83e10542 0x1fc401b80530052) (w 0x6c01280a3004e 0x28c029801a804b 0x9c27982b6804f 0x19ac1d886690dce))) (q (q (w 0x6a014c0a3072e 0x28a01bc0a3115a 0x10dc2534053893e 0x58c045890a8123) (w 0x20cc33088f10d46 0xc443c6408b8146 0x94c23c86f909fe 0x22c3f880a70522)) (q (w 0x119404884250392 0x10c1a8805308b2 0xadc16682d1058a 0xdfc00d82e90632) (w 0x28c33583ff11ea 0x162a029c0a30942 0x24641b808b8e12 0x9401b802700a5))))) (q (q (q (q (w 0x23e42a940278052 0x242c3d38090806f 0x1fc40ad84df02ae 0x19a40134053828a) (w 0x28c02980370746 0x5a013c02911ea 0x53c48584df0cca 0x1fc4048c0a70296)) (q (w 0xa447a80270772 0x1fc404888f4804f 0x4aa014c3b90762 0x724414808701ce) (w 0x11943a1887f0402 0xe8c00d84a1093e 0x13416e40918146 0x194107405580aa))) (q (q (w 0x20c0fc820b00d2 0x21fc0188055010e 0x3fc3be88fb120e 0xef404880a70fe2) (w 0xe8c334801b0892 0xa40518053006e 0x207406f81368123 0x1fc414a866101fe)) (q (w 0x137c0b2814f11e2 0x14c01b83a30122 0x9f2048c0a30052 0xa5424f88ad046e) (w 0x244485816311e2 0x6c02980370746 0x23d2048c0290146 0x9c01480911016)))) (q (q (q (w 0x1812012c0250146 0x106443986650eaa 0x202c2fe83270b0a 0x199406e8296804f) (w 0x45c089841910e6 0xc9c048c6670512 0x9401383bd0153 0x2a61d880a8804f)) (q (w 0x15542b881410a29 0x118c29840bf8a12 0x1b9c37784a10cd2 0xc9c3338091072e) (w 0x9405480270036 0x181433281f4804f 0x704084811304d6 0xa5c1448287083a))) (q (q (w 0x7dc17b4091852a 0x221a054c1cb0ce6 0x2a430240c58772 0xa1c04881c10302) (w 0x2460128027052e 0x1872064c7090b31 0x1d2c24685f902a2 0x3461dc8850819f)) (q (w 0x139a06ac3b70709 0xee403f40db8776 0x3761ca82da80ff 0x1c6a073c3bb0da1) (w 0xee42c241158856 0x6261d8880a82df 0x1b3a0c7c3b50dcd 0xbbc3e5419b8772)))))))))) (q (q (q (q (w 0x6d61f88364835f 0x8b20e1c0050dad 0xed419441c98306 0x75e1d9882e83a7) (w 0xcaa0edc17d0885 0xec41d341df876a 0x83e14480248417 0x424454848d0935)) (q (w 0x24437e87e7041e 0x1a012c025004e 0x4da013c27104d6 0x1072048c3b901fe) (w 0x199c155420f8ea6 0x29601e80a4842f 0x175a023c4dd008d 0x1a6429e421f8a6a))) (q (q (w 0x2c03942298cea 0x5c0554073800a 0x8b609488728457 0x8aa118c33108e5) (w 0x62a115c7550b12 0x1f120c5c1f9094a 0x1d4c0554245816e 0x444086858c848f)) (q (w 0x92633384f4821b 0xe5c47a8053006d 0x56428d40378746 0x14e0c2855b0bd6) (w 0xde01480370145 0x920c2c02b01d9 0xdc456424b8d3a 0x1eba01bc01b0146)))) (q (q (q (w 0x2002126c1f303f2 0xec41cb86ef089e 0x199400d80250f96 0x12d4439424f8fce) (w 0x8943ef84a510ba 0x15e400d8025074a 0x1fc43f3824d0ae6 0x93c332856884af)) (q (w 0x95e3f88257049f 0x95a12cc1091059 0xc2c2d6425782f2 0x87400d425d8756) (w 0x22ac1bc87e884bf 0x21cc1d885730af2 0x1f2127c24f0cca 0x6a03ec3b106f2))) (q (q (w 0x15e40848261881a 0xbb4119802484c7 0x98c127423382fa 0x1b0c445424f84ae) (w 0x1afa12bc73503ae 0x98e1d6832b0dce 0x15320f7c3fd03dd 0x3c00985731102)) (w 0x2678012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,123160269013145),(13,242),(16,1094477526070321287),(18,178),(19,8412584594056007590023),(20,1827002),(26,7822338328240803946633),(27,2039994),(28,941344690761965702),(29,15906463915),(31,8117486221324723585168),(33,1753174),(35,1581239),(39,779209057533853835),(41,123158188490896),(42,111610967498893),(44,963870386419859479),(48,1116971880478531599),(51,8781492448434943303819),(57,86871284777103),(60,990911229328597146),(62,8412728721889943560337),(63,120959836577951),(64,557140121031213908621675118728),(68,1949911),(69,837756951664402566),(71,116560246309013),(72,10671595670),(74,999883789806231690),(76,133605830647955),(79,9039881982802352586920),(81,2064570),(82,54407454853935372958818443),(83,123158188736543),(84,9298028306845622722732),(85,123155906756752),(86,58337017233056073467568159),(87,12618009843414642122777),(90,66498373347121390960132230),(95,105563720745104),(97,131956428898385),(98,96217939001489),(100,716152614832619626),(103,138553499058207),(104,12282224787),(106,133605428486346),(107,8117274542246364078220),(109,1094493471136538771),(110,123708816744587),(114,1099011914909606109),(115,968374535870177414),(120,7969822186296535220247),(121,6789163014883785252999),(126,1026926830463213725),(133,7084391984856363483233),(134,864778550032515136),(138,1040428282691068039),(140,999906332143501468),(141,8781523983528879317165),(143,121508115734677),(144,4169450593403546238990),(146,39549157801321541723595758167326580902),(157,8781690634857772146863),(179,614076899472173896322188918918),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(183,13020651679),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(194,7969682573058819367047),(196,16980386000),(197,1004398935513636999),(199,123709823721631),(200,118210050777247),(204,71939609680754869359984774),(205,115462278439071),(206,8965991420966634496134),(207,8929251058505886384308),(211,6789199049178161004692),(213,74962293209714411527741616),(214,73449143448125039587704966),(215,6641625096039064371352),(218,8781695141208057913558),(220,95669055742090),(221,8781717634463827353766),(222,102266259726474),(223,69823657310913056942055562),(225,8486502173640662179987),(226,1094496769671291015),(228,71939498793112199188775054),(230,67708074123674889355853998),(231,255041945181136770822800809998),(232,1026919682966642856),(233,68917073743775511530954897),(235,8412728725739174199490),(237,102816753819822),(238,74962256289212361784475745),(239,1139534415279677597),(240,8781492448434943303822),(243,1139547611231813804),(244,139104932995265),(246,864786795631353905),(247,36574175471421786637598734),(250,86871888822416),(261,8966144564247706222737),(263,125357278978201),(264,8929305125891811532982),(267,1139513522142937256),(271,1008911882130751546),(275,837769598330101906),(276,1008893188419813407),(277,1008928925030916254),(278,8265132242503621361804),(280,1135043461982658740),(281,16980508853),(284,76473745411448850015985837),(287,6494033123002691993736),(289,138555110088899),(290,7932928700348475007112),(291,1008912431551070352),(292,139103053611202),(293,16980345013),(294,6641625099887354978334),(295,842269348190101534),(299,68917073752784360053121169),(300,1026944423119249565),(302,75264044999740252650446993),(303,12550840499),(304,1026923531123097754),(305,626471714997582544723103989917),(307,107212988186768),(311,1135030262004154492),(318,1116998822675251352),(326,7158178958401818673286),(329,9335079445720152367263),(333,923349533773119624),(339,1085491220154228889),(344,139104530211029),(346,1008905284121591904),(350,8892357587952868188354),(354,133605092892873),(356,133606300901577),(359,136903225057464),(368,122059885224090),(370,12618009843415447429145),(374,139104597442732),(380,1085497268139065425),(384,8855148803293056737310),(386,8412728724089973784721),(388,8892357587952935248066),(393,999917329071677587),(394,999920077985456332),(395,1139544310817661106),(403,12550815901),(405,1139534415682797725),(409,122060287795286),(415,123709958062237),(418,122060287959235),(420,549710667370013839715072196760),(421,999917878961627271),(427,1026942224498704541),(430,67707778714526292569571424),(437,75264524628598619127906498),(443,10671571086),(444,1013431975439179921),(445,74961702850856957110714520),(466,9335079445720152088721),(479,1585381974309830744),(480,139104932987061),(481,85772108693601),(489,8412728729588001734850),(492,968389930576674995),(499,13208332681419566800943),(504,130857454854339),(505,8523413698179507732623),(511,16644522104),(518,8966144543353965183130),(519,1117024664621293736),(520,1094477526137757862),(521,837756402579284026),(524,123155906789520),(526,125357279051947),(536,136902151110809),(538,16912613392),(540,2951812344557387202574),(542,1013397337668722827),(543,9150620988537844391975),(544,1085498367919333552),(546,67102098319613411955097654),(548,1094496770006950035),(557,869296994879168658),(560,1121529913046163637),(573,36573843430029008950460454),(575,1094500068206264470),(588,999886538786594951),(596,711649014735487006),(597,999895335215251595),(598,2547999),(599,12953395353),(600,819735405792378934),(601,1008911879848329247),(603,16624574905800796888285198),(605,1139532766281089229),(606,3088695),(607,16174817453),(610,3547447),(611,1035908187906162790),(614,1139544861110132909),(615,3481935),(616,16913031354),(620,3514711),(621,9335169523761758757043),(625,869297542688546940),(628,71938244446040934288015515),(629,918828892453724301),(630,3481959),(633,139102986576077),(634,1139536064882999490),(636,132504104665257),(638,1139532765609566362),(640,36574286124867380446887992),(647,139104530170069),(652,62871669684270893469147272),(654,8855504605810728960144),(658,1139532765072941213),(663,684627416971264024),(669,125357279109274),(673,1080947483117224001),(677,564567458592812495182448738452),(678,702641815480746012),(692,123158188507288),(693,8965991420965225054342),(708,12953444525),(709,102264380407942),(710,864771402066083904),(711,1884387),(713,1008886590141939808),(714,16040878255),(715,1080944184179867760),(716,80273610948714),(717,136355885244595),(719,1135006073687965820),(724,999899733261754510),(727,130307027779789),(730,6715331001493094449206),(731,648596970684858415),(735,85772108693569),(738,16711983320),(742,1080969473349263407),(743,138550679789622),(745,9335079445721964413122),(748,837768498281513018),(750,1139544312495120556),(751,16107651184),(767,1026919683100868776),(768,7896026202252887867535),(770,102816284000428),(775,123158188458128),(787,810742502202245148),(789,999917325447733383),(792,86871619936321),(796,16912924726),(797,8412692696941886718105),(799,1026940026280878283),(800,8892357580805304238225),(801,123158188507280),(802,8965991420966902775942),(803,11437526296992653131814),(804,6641625096038661234719),(805,999917328803635350),(806,133605092835482),(808,1013397337601589383),(809,995401079087431744),(811,9334921798841869369497),(812,118208171548814),(814,3514721),(815,616566985757479887894736347330),(816,139102986444973),(818,12953444497),(819,2072805),(820,14899970243),(822,1040432131183337622),(823,76472970805837486410498242),(824,9150593972441799458873),(826,86871888822369),(833,8191196638075298168971),(834,122060220686486),(835,132504104665263),(837,14429708435),(840,1040432130981970062),(841,923324245609709708),(842,1094492917622554763),(843,8781492448984833335435),(846,139102986346675),(847,999917325447807129),(848,8191327264458348740758),(851,139104328622261),(852,1008893738108371040),(853,1302675),(854,7084360466806669582367),(855,554664238849610735929219137632),(857,8264857502583775559738),(858,14899765402),(861,8412728729038313152706),(863,9039931536143424225474),(865,8412728726839155589314),(866,9187505493132019597506),(869,1026944424931295426),(874,133605562745045),(876,819754099772031030),(879,999886538786611339),(881,123709958062285),(882,9150598492536249622680),(883,123709958095049),(884,1094496769738989718),(885,783707158931955850),(886,1013412731167121555),(887,16980541665),(888,136905573990569),(889,999917328870744214),(891,1013431976714674321),(892,122060556353740),(893,123709555318943),(895,8412728726838417309849),(897,7084337941660231131233),(898,10671595662),(900,10671497355),(903,6789090952341408063623),(904,1067476821644869837),(905,122057804472467),(907,9187550532427432263849),(908,12550750365),(910,76473745663678469782438082),(911,9298276039463033012434),(912,123155504037953),(913,11437373169657520209951),(914,139104530301141),(915,131402311057547),(917,9298276039463032750258),(918,16175128798),(922,1013431975707648145),(923,122059884806282),(924,133603213615274),(925,7084391984306607669345),(926,106114684625049),(928,123709957996749),(929,106114214731921),(930,139102986543307),(935,1134993977985957913),(936,15101296856),(937,12953493657),(938,12953428113),(939,1139544311555875029),(941,869296444452053046),(944,123154966855745),(945,7932973748439779303562),(946,8966135548799832473746),(947,133605831139506),(948,8966135551548611543186),(949,1040432681274695830),(951,118210050646163),(952,968361341193633816),(953,139098758267020),(954,72846193360510996046168217),(956,999886538987937931),(958,139101778206877),(959,5756041752418271895617),(960,963870386017198219),(961,999899733261688967),(962,8486511180284925698087),(963,999899733261762713),(964,8301818546925702611078),(967,716156463526002742),(968,138553499009120),(971,105563720745057),(972,810742502202146832),(974,8412584591307564245127),(975,564559297937638673671957897362),(976,999899733261787283),(977,102816283967647),(978,999895335215218823),(979,10671562899),(983,810742502202261534),(984,864790096045736000),(985,7084337941660231131200),(986,7158151948349799022735),(987,123158188507242),(988,8781690634858845749382),(989,6641602578040793268321),(990,7969898747490334834823),(991,999899733731565715),(992,102816082665626),(995,999917325447831699),(996,1013431975707648148),(997,105563720745112),(998,8191322738864864575623),(1000,999905782454804637),(1002,139104933011692),(1003,53199082445646305766228104),(1004,136902151053457),(1005,7158178969948368552070),(1006,8781690634856295686279),(1008,1071953480082710663),(1010,123158188458090),(1011,16912728094),(1012,1013431425616298014),(1013,102815747006621),(1015,9003105606937009897652),(1016,12483543070),(1017,107215268864025),(1019,6789212565475876470904),(1021,596756016009306079611686912194),(1022,1139544861445783746),(1025,1117024664621359272),(1026,138550948642846),(1031,13208337187767973240879),(1032,131955691233424),(1035,1013425378637856907),(1037,1071953480082833547),(1039,139103321989293),(1040,9187347845151808798750),(1041,102816485163155),(1042,7158178969947227742342),(1043,15503966383),(1045,7121262966551994310710),(1046,1026944423119003802),(1051,999886538719502471),(1052,131957301805227),(1054,601696894284332867983982583872),(1055,864776896872185881),(1056,123705729695894),(1061,1013431976446206097),(1062,7084261373319203307617),(1065,133605160050823),(1066,68917073748281861346967709),(1067,124806650757288),(1068,9298028302445965353084),(1069,1026919682631073959),(1070,106114617516185),(1071,136902151102633),(1072,824246153117777944),(1075,133603213631658),(1078,68916963067816319242567830),(1079,124807523197081),(1081,123158188507292),(1082,810742502202212376),(1083,98967590600810),(1084,1026919682631098536),(1085,7969961800084342595720),(1094,68917073752784909808935057),(1098,16175055023),(1100,16711688373),(1102,797232252337733780),(1105,123709823795354),(1106,9335137996364538454189),(1109,68917073752787108832157841),(1110,139104933011676),(1111,139102986379445),(1113,783720353943920781),(1114,1121530462734917785),(1116,16913006656),(1117,968376734893449369),(1119,549693438037000790127145959448),(1121,15033409632),(1122,16913268832),(1124,122606015725596),(1126,1121523314097250473),(1128,1008906382692851766),(1129,10201571352),(1130,16912678936),(1132,138554706690072),(1133,131957436235823),(1134,9335151509913206218925),(1144,12886425664),(1146,15033909344),(1147,138550948593688),(1149,990887036314665105),(1150,138548264124550),(1151,1103507265045233832),(1153,13087752374),(1154,6789217056979600720008),(1155,990891434361176217),(1156,1597626),(1157,12483493912),(1158,6493961058811382947976),(1159,8264983604474263158880),(1160,7674552679528794251400),(1161,995412625906122888),(1162,133603213615258),(1164,16980476061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a134c3050a0d 0x1d0c0c14277876a 0x14840a085608307 0xa96275808484ff) (w 0xd610380350a31 0xaae2ab81430bcd 0x1442157c04704f9 0x4ba15fc5c1029a)) (q (w 0x103c1e7412f895a 0x5bc3cb42c39006 0x186c0b28526859b 0xa2c10e841c85a3) (w 0x87401242898512 0xebc28742db8036 0x14f40ae853685bb 0x5542ad42e38a56))) (q (q (w 0x1234329807e85d3 0x1942c642ef91e2 0x15540ad851500d2 0x89416c82ef0efa) (w 0x17e400d88f1004a 0x127c2fc42d9891a 0x14a177c5f1091a 0xe5c1d1887300ca)) (q (w 0x123422785f905de 0x712177c5f1004a 0xde436541c5876e 0xafe15f856c85e3) (w 0x3fc1dc84990e09 0x15e40a1855c85eb 0x50c2a642f78bda 0xde41e941438b1a)))) (q (q (q (w 0x1c242a642fb8762 0x3ec0328134860f 0x4ee215813a8617 0x1f1a18cc3b50f41) (w 0xc240eb43258776 0x83c1454309857a 0x83e10782848653 0xa161e586f70d89)) (q (w 0x48a196c8990839 0x1b2c3ba4331846a 0x1b2a153c3b1054e 0xec41b583950cbe) (w 0xce61408036866b 0x20f219ec22f0cd9 0x12742fc4343808e 0x17440dd844d091e))) (q (q (w 0x1f843ee80210cda 0x10ac0c9881b0b1a 0x86023801b0b4a 0x6c0ea886711e1) (w 0x1cc01080470b4a 0x16940c9801b0686 0x10444784021808e 0x70400d8213034a)) (q (w 0x64c01081e30d22 0x1ce02385a50856 0x6ee3d882190049 0x1a440e0807303f6) (w 0x10ac0c9802103c6 0x8602385a50036 0x16940f981f90375 0x1ce010801b008e))))) (q (q (q (q (w 0x4542c682230049 0x6c01080731036 0x11c2d281930856 0x1ce05281388043) (w 0xb6c11083d90975 0x1b0c1d980251216 0xd7c29f85390ba6 0x29600d88d30a92)) (q (w 0xf243fd83030629 0xecc29c853f072e 0x209208ac8d5014a 0xecc0018683021e) (w 0x36e06d801a8377 0x2941d987cd0a5e 0x6ee08985390376 0x4f203fc39700fd))) (q (q (w 0x1dc403b81130dd6 0x14ba03bc3b30376 0x44c09e80770696 0x1de3b880a50766) (w 0x141c315876f0a5d 0x152203bc3b300ee 0x12c2a0848d00fe 0x242c03b810f0516)) (q (w 0x1de16286ca8097 0x9a203fc39711a9 0x14fc1a48317029a 0x12c29685370a72) (w 0x29403f83b30792 0x127c2cd80248097 0x12e03f88ad0096 0x219c25087111071)))) (q (q (q (w 0x29448581150096 0x235400d83b300fe 0x14fc03b88d88097 0x2941e783cb0a72) (w 0x1a9c13e407f8766 0x12c023811500fe 0x22b4388821080ff 0xecc1cb80470942)) (q (w 0x1fc0258115014a 0x18c2025c90b11aa 0x14ba03fc53d0772 0x2963bc862b064a) (w 0x22fa08ac7810615 0x14ba09ec7830f42 0x4f408a82f5012a 0x18c407f81370e42))) (q (q (w 0xa3c171807f0a7a 0x18c4171807f014a 0x1fe29e828f0e42 0x192204ac7670035) (w 0x127c08ac237040e 0x4f61d18295052e 0x14b414a8115052d 0x1fc29b83b7014a)) (q (w 0x87447b41158a7a 0x4f446c831d08aa 0x14f41db80a50a5a 0x45603f8537022a) (w 0x9f43ec8649052d 0x2942968047022a 0x14f403f8537076e 0x1dcc32688d8814b)))))) (q (q (q (q (q (w 0x3fc297803d008a 0x2ac17a868b0e0a 0x1a2c29740a5814a 0x19d41e187090c56) (w 0x29629e83b7014a 0x7dc0f885dd042d 0x45600d829703fe 0xa5414b823904f9)) (q (w 0xa2209ec17d008e 0x6ee00d86670226 0x1604293814f0c35 0x11e425e87228383) (w 0x7560a783510a22 0x1c8c058805f025d 0x17e0ea85c70a36 0x15dc18083510a01))) (q (q (w 0x85422c81c100be 0x3dc1c88287093a 0x10741298275038e 0x12fc14487550cc2) (w 0x199c0218295052e 0x440f801b02fa 0x4f40dd8115008e 0x3de0f481e700bf)) (q (w 0x199c07b8047033d 0x4bc1178294825f 0x4bc1968286825f 0x76c13e412f8cce) (w 0x45414a812f008e 0x4bc32b8294825f 0x26c451405f80be 0xe5c34e8227012e)))) (q (q (q (w 0xf8447f412f804a 0x67e22b801a827b 0x6ee1d883970cd1 0x6a0e0c1110955) (w 0x1401281c78c8a 0xd8c17d40058016 0x75619d83b30666 0x1f2c43982ab05f5)) (q (w 0xbea0edc2f7017e 0x2fc17b81db0ae6 0x1f20edc8730f96 0xbdc2b9807d860a) (w 0x21cc0ed836d017e 0xaac03e41e78f96 0xbdc0ed836d03ce 0x1f643987cb017e))) (q (q (w 0xdc3f388dd0e39 0x117407288ac83b7 0x17fc3e081cc81cb 0x6d41ee84030802) (w 0x5c46a41cd894a 0x130c26c82e5081a 0x121c38b82530e46 0xe0c18d81cd0b8a)) (q (w 0x85425284510622 0xee43f383b1118a 0x39431c83b70086 0x9401b822105b6) (w 0x5c0a588d4839b 0x7ee3f388c503cf 0x1f040ca811711f9 0x6560d984a503ca))))) (q (q (q (q (w 0xfcc0ec8297019d 0x1c5c2ff81fb032a 0xec41db8225094a 0xb6c07283b90fce) (w 0x7341f08025006e 0x65423e81b4832b 0x6561db84a5039a 0xec4252811b019d)) (q (w 0x6d60f383b90fce 0xae41fb81a110ae 0x1c8c26184d90682 0x1f9c46286390162) (w 0x9410a82db094a 0xec41dc82a30086 0xb1c3fe40b184a6 0x5c13c81a107ee))) (q (q (w 0x68624283b1094a 0x4960c681251199 0x68409284cd10ad 0x129424280b101ee) (w 0xdc11082db076e 0x65422683db0546 0x1ff2058c34f004a 0x231207bc3db0546)) (q (w 0x215c0ed80f7036a 0x2c420180f78802 0xf6c151803705b6 0xee40128195089a) (w 0x1bc407b40b18762 0xee41d880b10906 0xf6c151803705b6 0x2c60128195089a)))) (q (q (q (w 0x5c21881f10151 0x2314067814b11aa 0xee41d880e50fce 0xdc16d80b10b1e) (w 0x3962c484b28163 0x1eba07bc07f0a6d 0x1ab41264125815a 0x7220c6c1f303f2)) (q (w 0x65625281f903e6 0x68628581490a0d 0x6840af814d0a59 0x18e03185728343) (w 0x6a0dac31d0035 0x113400d41c988aa 0x76622e801a839b 0x6a0edc3230035))) (q (q (w 0x113c00d41e78642 0x7fe110801a83f7 0x6a108c45f0035 0x193400d4213844a) (w 0x87638f801a8433 0x6a110c2b10035 0x1c9400d42238eae 0x8be224801a844b)) (q (w 0x6a11cc7690035 0x1cac00d424d88c2 0x9a6429801a84a7 0x6a13cc7d50035) (w 0x1d9400d42438486 0xa26162801a84fb 0x6a145c47f0035 0x1fbc00d42ab8592))))))) (q (q (q (q (q (q (w 0xae634a801a8563 0x6a04cc0990035 0x35400d42c58daa 0xb1e2b5801a81ab) (w 0x6a105c20b0035 0x67400d41ad835a 0xb2616e801a833b 0x6a16ec9150035)) (q (w 0xbbc00d42e38e72 0xbbe374801a85cb 0x6a0e2c1c50035 0x2c400d407780ee) (w 0x2c617888aa8037 0x1aba178c0130009 0x1e3c22242f78c56 0xc061d2851085f7))) (q (q (w 0x4a615b82eb0251 0xe640c783cd00f2 0x1d6a03cc3b501fe 0x1542175c2950eaa) (w 0xc2e0ab83038746 0xc2c188c3970b8d 0x56c188430b8a66 0xc4618582eb0a22)) (q (w 0x5740ac83010b8d 0x1702180c5c30b92 0xc0c18583010622 0x20c026878e8607) (w 0xbac2e04135826a 0x17241d288d10617 0x35c25843118b86 0x1ec03280690b6a)))) (q (q (q (w 0x20dc2da407b8272 0x69404f407b80f6 0x1e3c0c280eb093e 0x4d402685b5023a) (w 0x1ec17580850106 0x19403482fa80f7 0x241c36c407b80f6 0xac01885b511f6)) (q (w 0x654486878e8063 0x20e03689070266 0x17240ca823f0db1 0x2144578904810b) (w 0x20c2da81310316 0xc403d801700da 0x17241d283030622 0xc0418540318b86))) (q (q (w 0x74a018c0310aa2 0x55c2b685c70442 0x170c2e48551027e 0x1ee01885330606) (w 0xa5414b88af1055 0xec403c832a8107 0x20c2e081630b8e 0x14cc18185c30b92)) (q (w 0x127a041c07b0062 0x171c1d8873504c6 0x1ec041856d0296 0x170c2e480310a66) (w 0x3a43e440318606 0x1d4414a83b10dfe 0x51c0a785330b8e 0x170c2e4856d057e))))) (q (q (q (q (w 0x1ee01885110606 0x120411b80e9055d 0x20e1e5849f0f92 0x21629986610eb5) (w 0x5842e383b10105 0xc42888303010a 0x1afc24f4083852a 0x27e1d886e70796)) (q (w 0x27c2e381610109 0x170c2e482950106 0x20e01885110606 0x77c1b6863f0ef9) (w 0x171c29983b1079a 0x20c2e0816502be 0x144418185c900f6 0x3743c7407b8062))) (q (q (w 0x1b6442e80f30f12 0x1bfc3a986610eb6 0x15b42e385c104ee 0x5040ad81590a66) (w 0x144403d855102a6 0x170c2e483030062 0x1ee2e585cf0063 0x20b2041c3b10799)) (q (w 0x80c029408581fe 0x27e1cb83a3040a 0x149c03082fd039d 0x23c078824080c3) (w 0x2bc0128547042a 0x13c427784c509b2 0xfec16982d7101e 0x17dc030830d088e)))) (q (q (q (w 0x18615d823b04f6 0x10fc030805f07fd 0x5f430d85bb0c52 0x10a411d804302ee) (w 0x1862108441084e 0x105c1fd82f905e5 0x133c27683e707ca 0x9410a823d0982)) (q (w 0x18543c286130576 0x111a047c23b0ce2 0x130c1fd865d077e 0x2be12a864708f6) (w 0x85405782cd11e1 0xd441d18391004a 0x11042148001030e 0xaec0bf84f50842))) (q (q (w 0x157c0ae85ee815f 0x12fc000808f015e 0x1104214842700c2 0x10841128043013e) (w 0x5fc27a83970746 0x111c102805280c3 0x1841558289114a 0xe8c210817f09ea)) (q (w 0x12fc03e4061872e 0xe8c11d82390336 0xa7c00982a10546 0x66c03e408f80c2) (w 0xa7c047890900be 0x12841d180610542 0x18621082790842 0x175a047c2d10bed)))))) (q (q (q (q (q (w 0x27e2e8855302ba 0x179c2ab81550a71 0x35e1238642815f 0x24007884d0bf9) (w 0x15e40a2855c81bb 0xcc04340e98c22 0x3c61068641056e 0x4c02d80f38736)) (q (w 0xb9c0d5411d8016 0x8340f482ad083e 0x3a408e82288263 0xc403084190262) (w 0x4761d18873008e 0x4742bb80f30ce9 0x184074813100b6 0x21cc20c80470062))) (q (q (w 0x3ce009800b0746 0x476013802b01e9 0x4ce13582710019 0x47425481358522) (w 0xa9208ec32f066e 0x190415b80f10066 0x15cc2bb8675023a 0x4c410680e901e6)) (q (w 0x11c01880610832 0x5142a6411d90e6 0x7c3eb41558b26 0x2401580f11226) (w 0x8a409a805b02aa 0x4c40188061023a 0x10640748047041a 0x5200fc0f310e6)))) (q (q (q (w 0x7a018c593029e 0x21743d7401f8746 0x69411a800c80c3 0x1632074c297052a) (w 0xeec19287790c56 0x31e063835c81e3 0x17aa079c16305d1 0x3ce07b80f3107e)) (q (w 0x164a08ec6750aed 0xeec31587090d16 0x1e640ad86268263 0x15840ad8520826b) (w 0x4c0aa857282b7 0x138a0afc009001e 0x20dc2c6417d892e 0x6160e581eb03da))) (q (q (w 0xb6421c84150241 0x10bc2e6805d0be2 0x145417f87b30b4a 0xb940cd406980d2) (w 0x1a6034858d008a 0x25404c80930515 0xeec31540938472 0x1c438185928243)) (q (w 0x1dfc2c6419580de 0xb601680ea8357 0x199c2cf848d0c3d 0x3ae0bf818102f6) (w 0x12a20bdc84d0b25 0x1a74113417f8062 0xca20c0c0250146 0x14434941cf81d6))))) (q (q (q (q (w 0x41c075800f0c76 0xc06980d901c2 0x38c14a4051808e 0x366023800301a6) (w 0x36407a804f0265 0x144023800301a6 0x37c14a404f81d6 0x11c00180d3009e)) (q (w 0x3ac12b404f820e 0x36613884f880a3 0xada06fc1070245 0x3ac31f40e181d6) (w 0x3d607585d281c7 0x1b0a0efc0eb0c75 0x3ac00841e981d6 0x36075800c8023))) (q (q (w 0xaf2003c0eb000d 0x3ac1ab41eb81d6 0x81607585fe83db 0x1e7a106c0eb0cdd) (w 0x3ac3ce422181d6 0x8de0758304844b 0xa2a11cc0eb10d9 0x3ac43c423d81d6)) (q (w 0x9060758260847f 0x2152123c0eb0d95 0x3ac0e9425581d6 0x3f607580fc83a7) (w 0x82a0ebc0eb03ad 0x3ac149420b81d6 0x98607583a484af 0x152a0e8c0eb03a1)))) (q (q (q (w 0x3ac42d426381d6 0x9ee075882c84f3 0x14ea013c0eb004d 0x3ac12c428b81d6) (w 0x976075825c84b3 0xa9a107c0eb041d 0x3ac19a429381d6 0xa9e0758308854b)) (q (w 0x2c2142c0eb0509 0x3ac0ea40b181d6 0x1de075807683ab 0x1e2094c0eb0251) (w 0x3ac446407981d6 0x21607580848557 0x3a2099c0eb0265 0x3ac04940e981d6))) (q (q (w 0x3ae07586ba8127 0x45647a81151189 0x1862c4875300c1 0x12343d783c10b05) (w 0x10a42bd829703e2 0xf043f342ad90be 0x46c41087af0d0e 0x15bc156885f0ae6)) (q (w 0x7b408181268237 0xade05d8090855b 0xaa4028c3b300a1 0xaf60a5861c8577) (w 0x4b430482590e9d 0x14540a38570857f 0x14e20d0c1a10a6e 0x372166c5730fe6)))))))) (q (q (q (q (q (q (q (w 0x1bdc0f440dd8026 0x18243e880a285a3 0x187415f80a285a7 0xafe16985830296) (w 0x1d3c051860902dd 0xaf42c142bf857e 0xaf615f83b90762 0x45c024820d0145)) (q (w 0xd3404b82c102d6 0x940da823d0de6 0x3ba024c3b70d0a 0x2741b1887b0352) (w 0x3be3368000813b 0x92058c3b10161 0x2c39b41a9812e 0xbc42ef42bf8352))) (q (q (w 0x8e605b823885a7 0xf2a04dc09b057d 0xea41e642bf80ee 0xc3a16bc3b103ae) (w 0x1b8c1678211046e 0xdd413a88b5079e 0xafe15f83ce8423 0x33442042cf86c6)) (q (w 0xb961d886e685b3 0xbba114c12d0451 0xed43c342e7876e 0x13e005804e85d3) (w 0x116a08ec2290239 0x6ec12b4229808e 0x42e085873a84af 0xd20b3c04702cd)))) (q (q (q (w 0x2c039403582ee 0x1ce0a885f88017 0x15242fc822b10b1 0x53c0a581510a52) (w 0xee41d8861d0b06 0x8ae0da838882ef 0x492015c02b0535 0x2ac25f875301b2)) (q (w 0x5442b740d9877a 0x1cc2c141258ba2 0xa6e481816880e7 0x5b414d813b0379) (w 0x6b409dc169053a 0xbae16d813a8537 0xfe40d981a304f1 0x66614e819907e2))) (q (q (w 0x12a4252852502a9 0xbac0dd81990336 0x5a414f82a102da 0x34a09dc29b0276) (w 0x34e342834506c6 0x18a0ccc13b11f9 0x5c02c40638336 0x6ec25b86b50432)) (q (w 0x23f410a82830336 0x61c15081b1004a 0xa7c0de81ad0962 0x40cc84c702d2) (w 0x6f400082a100c6 0x34a02cc169053e 0x6ec2684063876e 0x61e0dd88fc81a7))))) (q (q (q (q (w 0xa7c150819b0b15 0xe8c08c419982d2 0xe8c0af41198cd2 0x940dd8283071a) (w 0xa840cc858b11fa 0x1daa0afc169053e 0x7c43214169867a 0x2b4030419983e6)) (q (w 0x217414b81fd0332 0xe8c12582ae80c3 0xa2a0ccc675015b 0x6b640281a38212) (w 0x6660a586750332 0xe3c049804502d9 0x3fc38282f50fa2 0x1a2c0da8047076e))) (q (q (w 0x48434583068363 0x6ee0cc81570786 0x6ec07e89030361 0x1eea0ccc199008e) (w 0x6ee3ec87551132 0x1d5411f87eb0bb1 0x6643ec81bb1132 0x6c20ddc1990672)) (q (w 0x5840dd83c30a2e 0x1d54410829482c3 0x52c0cc81610156 0x2961de80a5077a) (w 0xbda025c04b0a79 0x2a0b0c325076e 0x4e4063803d0662 0x3fc14a83b7026e)))) (q (q (q (w 0x1b7c2c9400b814a 0xedc140876f0d66 0x4c428d403d8242 0x12c005855b02a6) (w 0x5b4049400b814a 0x484023868b018f 0x210435a87628263 0x6661db81130f46)) (q (w 0x4843b781cb00b2 0x166384800b0262 0x4c629181530ac5 0x6c61db874103ad) (w 0x20441e380e301a9 0x9da071c42f0362 0x2c0d880e300ee 0x1bec15340e380b2))) (q (q (w 0x38c09881eb01d6 0x16400580a50096 0x145c0a9855681c7 0x164052804b01c6) (w 0xa8c150827c80b3 0xcfa071c325008e 0xedc02c80e300f2 0x57c0cc40598016)) (q (w 0x862071c11305b2 0x4e40718131808a 0x38e3b783b70226 0x28a02cc00b00b2) (w 0x11c0c8812f825e 0x2e00580590002 0x1662b981470a2d 0x8d43e48399007d)))))) (q (q (q (q (q (w 0xa540fb8799007f 0x16241db8147052e 0x19940fa80a50096 0xfc3d741478016) (w 0xedc14b829503ee 0x19940fa81470b12 0xfe05281150016 0x144004801300c5)) (q (w 0x3a40914063808e 0x208c2c940e9809a 0x81c15a890f01d2 0x6e417141238402) (w 0x18c15a81230006 0x18c47a8201040e 0xfc00580a5052e 0x7a43f486f68007))) (q (q (w 0xfe2b983b706be 0xfc1e5884b0fd1 0xd7c425403f876e 0xb441e54063876e) (w 0x4fc2ab8247076e 0xc08e8063007e 0xe00580a50096 0xc055839903e9)) (q (w 0xb7c06a403f8016 0xf2c1e681e900c7 0xc0558059007e 0xedc052804b0016) (w 0xedc1b1833e8007 0xfe1db82ce8017 0x754001800b04ce 0x60a005c00306c6)))) (q (q (q (w 0xa025c7530eaa 0x81414340598e86 0x1c3a052c20103a2 0x41407440ab8182) (w 0x9ac05080ab02ea 0x80402c804b014a 0x83a052c003052e 0x29408080110436)) (q (w 0xa5c10080590006 0x91401982ac814b 0x13406f40e98142 0x28405580e902ea) (w 0x11c049404d84d6 0x12c052804d10ae 0xa5c10080590006 0x1ebc0a282b48097))) (q (q (w 0xc3a187550c4e 0xc3a9804b0016 0x4c01885728097 0xa018c009001e) (w 0xb4003404d8ea6 0x5fa016c0c1004e 0x106400180b7009e 0x5fa027c00b0096)) (q (w 0x16620c81070206 0xbc00e86a101c1 0xb402b81df01da 0x49c09580590182) (w 0xc420c8003076e 0x76026800b0096 0xb61b380c10f79 0xa5c0bf889d0265))))) (q (q (q (q (w 0x3b41658347063e 0xb4027805904c6 0xedc0f683a106ce 0x12c01884190006) (w 0xad200ec01d0016 0xb6104820301b2 0xbe003800d02fd 0x12c026802d052d)) (q (w 0x53c2c1402d8016 0x1482018c61d0a52 0x125c24687e7029e 0x13e00588c30096) (w 0x85c0e7811f0cc1 0x13c01888f5095e 0x12c001804d003a 0x147448c401d8016))) (q (q (w 0xb414a829704e2 0xc420c801d00c2 0xc005804b009e 0x760e280748017) (w 0x7408985950125 0x1a7c32c8041008e 0x2c0448003076e 0x1cf413881a6803b)) (q (w 0x252016c08d0022 0x1d54016816d044e 0x1d4c00e812102fa 0x196402080bd008e) (w 0xc1db800b0d3e 0x5b40b58094803b 0x94a016c041005a 0x1962025c16d02d6)))) (q (q (q (w 0xb432c404f838a 0xedc05e86850d3e 0xb6001800b009e 0x36c1b482310391) (w 0xb40b981e7012e 0x1a7c32c8041009e 0x2c05e8685003a 0xe02683b70006)) (q (w 0x17bc28f81650c25 0x7606680488017 0x16fc28a81530aa9 0x192c031830e805b) (w 0x33403b81eb076e 0x24001804f0c1e 0x163c10e40498242 0xb9c0da836106b2))) (q (q (w 0x484307804905ae 0xc066804f003a 0xaec0d0401d8012 0x9a4004836303d2) (w 0x12600e800300fa 0x15a4321802b03bd 0x2400180d50092 0xae0e28269003a)) (q (w 0x9540f683670ad1 0xc03e82690056 0x175a00ec01d0012 0x1440d0402b824a) (w 0x6940e840498f96 0x1872026c1e303ca 0xedc09b404f80e6 0xa7c03c83ca80af))))))) (q (q (q (q (q (q (w 0xafa02cc399070e 0x18600180af076e 0x74c40b85bf0b19 0x1841ac81e901d6) (w 0x164057868b003a 0xc02b80bd076e 0x44407380c680af 0x6d4345801d00ae)) (q (w 0x3fc0d586a880af 0x1a1437980e080b3 0x3c0284061876e 0x21ec04e803880c7) (w 0xe61b1801d016e 0x12a400a814d0b19 0x1261668048802b 0x15c039c0030ad2))) (q (q (w 0x8ac1d182bc80eb 0x3cc10f80ff091e 0xedc039807501ee 0xae402c40738006) (w 0x74001868b047a 0x15e02b8073017a 0xedc03e832b0145 0x1cc1b180570006)) (q (w 0xac24a87b680b3 0xae001805700b2 0xcc14480451221 0xb8411c81ed02f6) (w 0x4240da822b0432 0x21cc2b4801d076e 0xac00180dd0c86 0x13e246804e8067)))) (q (q (q (w 0xccc1898237079d 0x15e1b183b70676 0x15c25482ab0285 0xc1db833b0666) (w 0x15e0198363003a 0x2fc00a8039079d 0xc1db836300ae 0xc0248033003a)) (q (w 0xcc03180158066 0x2fa01cc00300fa 0x3c019803904b2 0x56001802b002a) (w 0xedc08781310271 0x52019c02b002a 0x4da01cc02b01c6 0x14c05e803d0216))) (q (q (w 0x7400183b701e6 0x7601c802b002a 0x183c0b0816301e1 0xe400e88bb01ee) (w 0xe001802b002a 0x56a00ac1750095 0x150200ec0fd0e12 0x55c2cc81370172)) (q (w 0x15841dc801d0226 0x76012821301fa 0x7401487130451 0x1d0c43b401d804a) (w 0x14842a087550ea6 0x742bd814f0296 0xae1178180803b 0xe63d382f50115))))) (q (q (q (q (w 0xe410982f50191 0x1f943b0815d0ac2 0x9400e85f10f6e 0x6cc000401d877a) (w 0x15a405681ac8073 0x55c0a583b91192 0x2b40d18790807b 0xf41dc8569023a)) (q (w 0xec403f403d8762 0x242a024c03d0a6e 0xf402488d500be 0x1ee200dc01b076e) (w 0xba01ec00704f2 0x129401e40118022 0x1343b5402f876e 0x1260bc8240807b))) (q (q (w 0xb1a017c857005d 0x7840f9806b09d2 0x5c25281b300ce 0x62c0ce404b8036) (w 0x374321804b005e 0xee403e81090092 0xbe00d80170052 0x1a5c0c580050b19)) (q (w 0x12940a8818d0f62 0x374321804b049e 0xa403e81090092 0x1361dc801b002e) (w 0x71c0ed858f033d 0x7e40c5869702f6 0x124017804d056a 0x190c06e81090096)))) (q (q (q (w 0x5c252802900fa 0x72014c3b90036 0x4f4012402f891a 0x162443782b110ba) (w 0x11c00d80170ea6 0xbc08a40498052 0x17c0bb801b002e 0xec41db80290092)) (q (w 0x64c0b4803c802f 0xa600b872c8037 0x129a00dc42b0035 0x5c413402f802e) (w 0x5c08c8242807b 0xb9427980e08093 0x28c03e83990312 0x12403e8399058a))) (q (q (w 0x12600b80a7025a 0x14411b82e506f5 0x12e00b83ad04c2 0xaa026c0171129) (w 0x122028c0170746 0x212c1234057806e 0x11c09740598796 0x16600b805880c7)) (q (w 0x23d2033c1150001 0x42035c495003a 0x7dc0fe81f101ae 0xdc412340118532) (w 0x1ce00b8059050a 0x5c1e686e7061d 0x9e013829080eb 0x21d200ec01d0c29)))))) (q (q (q (q (q (w 0x9d4139826d01ca 0x460968011051e 0x94119809b044d 0x1de00b80470146) (w 0x28c209801f0055 0x11c03585d700ee 0x11c0978017025a 0xae00b81c0803f)) (q (w 0xd3203bc7090b2d 0x5c09b4079802e 0x22600b86e480ff 0x16ba045c0170df1) (w 0x5c106408d802e 0x25e00b88368127 0x1e8204dc0170f7d 0x5c0df409d802e))) (q (q (w 0x29600b87788143 0x772053c0170f05 0x5c0e140ab802e 0x2be00b8786815b) (w 0x1f4205bc01709f9 0x5c04040b9802e 0x2f600b82c28103 0x16a205fc01704b9)) (q (w 0x5c0c240c7802e 0x33600b85248193 0x84206ac0170de5 0x5c3d240d7802e) (w 0x1c60388000802f 0x206cc1cb0371 0x64c00040db836e 0x1be037800081bb)))) (q (q (q (w 0x2036c06d0001 0x89400040df8442 0xf601e800081c7 0x2b2072c7b50001) (w 0x13400040ad8396 0x39e3328000809b 0x2074c1cb1165 0x72c30240c5818a)) (q (w 0x2d60e580b481d7 0x2054c0a90001 0x65400040ed8fb6 0x3de08d800081e3) (w 0x200bc0170001 0x44000401b8036 0xae01580008023 0x10a000c85f0001))) (q (q (w 0x1ac2b740438006 0x8a4012401f803e 0x1fa00fc01f0d56 0x18041bb406b8166) (w 0x7a059c00300fe 0x3e4035401f80c6 0x564294406380a6 0x18c307406b8ace)) (q (w 0x23c2031c06d01e2 0x5642b0406d803e 0x1243f840f18a42 0x8ec02840f9803e) (w 0x14424a809e80a3 0x8ec097801d003e 0x31c07940518146 0x1fc400f8056813f))))) (q (q (q (q (w 0x1c4037816a81e7 0xba00dc01b01de 0xaa4094406f91b6 0x1d40c780830566) (w 0x59a03ac39901fe 0x5a041c02b05ea 0xc6404140178196 0x1c2405381668107)) (q (w 0x1142db40cb81a2 0x1c1417a807f016a 0x282022c39901fe 0x1fe17480c70082) (w 0x27a050c6a90189 0x2b40b38065014a 0x7c05380ab0142 0x27e028807b01f2))) (q (q (w 0x17403180c903dd 0x27405780c701f6 0x183c047800b0186 0x1ec021801f00a6) (w 0x2e07c809f00a2 0x14403d80cb01f1 0x1c9c04c81668087 0x16fc05d82e9005e)) (q (w 0x5c2c7808300da 0x2c07c805100f6 0x183a005c06f0086 0x1ec00f8053056e) (w 0x5e02180f900a2 0x26c2df80bb0035 0x6e06e80210106 0xfd407a81cd093d)))) (q (q (q (w 0x28c04080bd06e6 0x65c011801904a2 0x1042db826504b6 0x2ec17480c700fe) (w 0x3e400580170036 0x66021805100f6 0x7c29b80750059 0x16fc18c80448043)) (q (w 0x5c00d80190042 0x1ec07c800b0086 0x29c03b400b80a2 0x7c024857d05a6) (w 0x158a00cc05100f6 0x148c05d81590122 0x15f42f980190a86 0x14403d801f0092))) (q (q (w 0x14da005c0370016 0x15ca00cc5bf005a 0x6e005801f00ae 0x58c0d588610121) (w 0x4c00780090bfa 0x2c00d80d30bce 0x2e00f805100f6 0x21406582930031)) (q (w 0x3cc005801f002e 0x242401b805100f6 0x136a009c2810017 0xc9c1d180b70076) (w 0x5e0058109019a 0x4200cc7190015 0x97c00540118296 0x7e0e3800a8037))))))))) (q (q (q (q (q (w 0x2a010c1170015 0x44c00540238212 0xde143800a805b 0x2a01dc1ff0015) (w 0x36c00540398072 0x10e376800a8083 0x2a024c24d0015 0x2e40054051851a)) (q (w 0x1760b7800a80af 0x2a031c2570015 0xbc4005406d81d6 0x1d60cd800a80df) (w 0x2a03bc2db0015 0x964005407b8516 0x20616e800a80ff 0x2a041c2e30015))) (q (q (w 0x14005405f80be 0x216085800a800b 0x2a047c0ed0015 0x4c07b406980d2) (w 0x246066800a8027 0xbb2005c1a30015 0x1d14049409983b2 0x18606a80610492)) (q (w 0xc02f801700f9 0x2a40138548802f 0x1dc24688fd057a 0x10401c801d000a) (w 0x7400b804f002e 0x64246826e800b 0x5e00e800300be 0x5c013c01900f9)))) (q (q (q (w 0x40274005800a 0x7401c823f0132 0x4403340018092 0x1400080270026) (w 0xec01240018b1e 0x60268000800b 0x5c40b980190269 0x1c4072815f0b26)) (q (w 0xac06283770d56 0x1aa2000c001005a 0x1d4c0714011810a 0x7ec046808a8027) (w 0x941cb86ef0942 0x1f413d8000802f 0x4c0fa402780f6 0x8c047829701ce))) (q (q (w 0x37c14b40138352 0x6a40098083004a 0x8c03e4013804e 0x7d2009c0270026) (w 0x1fc03e807301ae 0x1aac03888fc804f 0xb4031802b06ee 0x601e80130002)) (q (w 0x4e1bb806500a1 0x12a015c0690be5 0xe603e81a10592 0xe445c814911a9) (w 0x15a403e81a1017e 0xe400b87e68073 0x4341bb40178ad2 0x1bc05940398056))))) (q (q (q (q (w 0x5e00b803b805a 0x5a01ec48d0acd 0x20c0034005800a 0x14005811c800f) (w 0x5c0148026802f 0x236c1528016804f 0x9e000802f004e 0x340d7805b010d)) (q (w 0x8dc070803505aa 0x16400180270112 0x5c00581f50eaa 0x6c0364003800a) (w 0x1d5410583930006 0x5c000800b03ea 0x11c01d4003800a 0x62001c003000a))) (q (q (w 0x8c1d1822d01d2 0x190c03e8001019e 0x24402a822c800b 0x1f401186430746) (w 0x1f2002c0050fce 0x4a002c00500fe 0x15c02980970022 0x4600280030f4e)) (q (w 0x10c01c802b0ca1 0x1403180108027 0x4ec00f8036802f 0x1ac24680f08033) (w 0xc0218001008a 0xb421e80508037 0x8e0018043012e 0x8c001801b0025)))) (q (q (q (w 0x160028011002e 0x4400282930005 0x14019805e800b 0x30416080788023) (w 0x1bc0da80110032 0x4e002805f0006 0x25403080c1003d 0x88c00181b50022)) (q (w 0x4c2c7800500be 0x1d543fb80248023 0x11d413a88990fb2 0x32009c003000a) (w 0x1a006c0210102 0x1d54006801501b2 0xc00280010e86 0x603780110026))) (q (q (w 0x74000848d0061 0x2c00240018022 0x602e8000800f 0x1f9c0a0803d04fd) (w 0x2c401f805f086a 0xc0008005000e 0xe004800180ba 0x2002c2a10001)) (q (w 0xa7c0004007801e 0x23f404881548013 0x24003806f0006 0x2005c0010ae6) (w 0x1bc0018007030e 0x1400480750016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h39 h55 h59 h61 h94 h95 h109 h117 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1222,Z2681,Z4092⟩,⟨(R Z400 u80 80),Z1447,Z3113,(R Z400 u80 80)⟩,⟨Z650,Z2031,Z3860,Z650⟩,⟨(R u82 Z914 82),(R u109 Z2309 109),Z3979,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1274,Z2794,Z4148⟩,⟨Z497,(R u98 (R u65 Z1694 65) 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z497⟩,⟨Z706,Z2106,(R Z3913 u117 117),Z706⟩,⟨(R u82 Z998 82),(R u109 Z2364 109),Z4017,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),(R Z2907 u128 128),(R u65 Z231 65)⟩,⟨Z547,Z1792,Z3577,Z547⟩,⟨(R u16 Z779 16),(R (R Z2195 u47 47) u59 59),(R Z3935 u117 117),(R u16 Z779 16)⟩,⟨(R u82 Z1103 82),Z2462,Z4035,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1426,Z2995,(R u39 Z310 39)⟩,⟨Z595,(R u98 Z1936 98),Z3761,Z595⟩,⟨(R u16 Z795 16),Z2255,(R Z3956 u117 117),(R u16 Z795 16)⟩,⟨(R Z1179 u95 95),(R u98 (R u82 Z2587 82) 98),Z4062,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1226,Z2693,Z4102⟩,⟨(R u1 Z421 1),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z3122 u123 123) u128 128),(R u1 Z421 1)⟩,⟨(R u109 Z654 109),Z2054,Z3896,(R u109 Z654 109)⟩,⟨Z948,(R (R u109 Z2325 109) u125 125),Z3984,Z948⟩⟩,⟨⟨(R u65 Z130 65),Z1285,(R u127 Z2841 127),Z4156⟩,⟨Z512,(R u98 Z1731 98),Z3327,Z512⟩,⟨(R (R Z721 u80 80) u94 94),(R u98 Z2145 98),Z3917,(R (R Z721 u80 80) u94 94)⟩,⟨(R u82 Z1010 82),Z2369,Z4021,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1381,Z2912,(R u65 Z238 65)⟩,⟨Z554,(R u98 Z1828 98),Z3620,Z554⟩,⟨(R u16 Z783 16),(R Z2219 u123 123),Z3939,(R u16 Z783 16)⟩,⟨(R u82 Z1121 82),(R Z2482 u128 128),Z4043,(R u82 Z1121 82)⟩⟩,⟨⟨Z331,Z1430,Z3004,Z331⟩,⟨Z607,(R u98 Z1943 98),Z3784,Z607⟩,⟨(R u82 (R u65 Z862 65) 82),Z2259,Z3962,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,Z2624,Z4068,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1231,(R u61 Z2705 61),Z4134⟩,⟨(R u65 Z443 65),(R (R (R Z1653 u80 80) u94 94) u95 95),(R u63 (R u61 Z3135 61) 63),(R u65 Z443 65)⟩,⟨(R u109 Z659 109),Z2064,Z3901,(R u109 Z659 109)⟩,⟨Z952,Z2329,Z3996,Z952⟩⟩,⟨⟨Z184,(R u82 Z1322 82),(R (R Z2880 u55 55) u64 64),(R Z4161 u117 117)⟩,⟨Z531,(R u98 Z1737 98),Z3463,Z531⟩,⟨Z763,(R u98 Z2157 98),Z3922,Z763⟩,⟨Z1023,(R u127 (R u109 Z2411 109) 127),Z4027,Z1023⟩⟩,⟨⟨Z282,(R (R Z1393 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),Z282⟩,⟨Z558,(R u98 Z1838 98),Z3686,Z558⟩,⟨(R u16 Z787 16),Z2229,Z3944,(R u16 Z787 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2487 u80 80) u128 128),Z4050,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z343,Z1437,Z3016,Z343⟩,⟨Z615,(R u98 Z1950 98),Z3792,Z615⟩,⟨(R u82 Z901 82),Z2266,Z3966,(R u82 Z901 82)⟩,⟨Z1210,(R Z2641 u123 123),(R Z4074 u117 117),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1265,(R u61 Z2720 61),Z4138⟩,⟨(R u65 Z450 65),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3220,(R u65 Z450 65)⟩,⟨Z665,Z2094,Z3907,Z665⟩,⟨Z964,(R u109 Z2359 109),(R Z4008 u117 117),Z964⟩⟩,⟨⟨(R Z190 u66 66),(R Z1337 u94 94),Z2895,(R Z190 u66 66)⟩,⟨Z543,Z1746,Z3540,Z543⟩,⟨(R (R Z774 u80 80) u95 95),(R u98 Z2163 98),Z3927,(R (R Z774 u80 80) u95 95)⟩,⟨(R Z1072 u117 117),(R u127 (R u109 Z2424 109) 127),Z4031,(R Z1072 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1421,Z2965,(R Z296 u66 66)⟩,⟨Z564,Z1852,Z3722,Z564⟩,⟨(R u16 Z791 16),Z2250,Z3950,(R u16 Z791 16)⟩,⟨Z1161,(R u34 (R u18 Z2561 18) 34),Z4058,Z1161⟩⟩,⟨⟨Z382,Z1441,(R (R Z3094 u59 59) u64 64),Z382⟩,⟨Z645,Z2011,Z3830,Z645⟩,⟨(R u82 Z907 82),Z2271,Z3974,(R u82 Z907 82)⟩,⟨Z1214,(R Z2646 u123 123),Z4078,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1223,Z2682,(R Z4094 u117 117)⟩,⟨(R Z401 u80 80),Z1490,(R (R Z3118 u123 123) u128 128),(R Z401 u80 80)⟩,⟨(R u109 Z651 109),Z2051,Z3861,(R u109 Z651 109)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2315 109),Z3980,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1277,Z2799,Z4150⟩,⟨Z498,(R u98 (R u65 Z1695 65) 98),(R (R Z3228 u94 94) u125 125),Z498⟩,⟨(R (R Z718 u80 80) u94 94),(R u109 Z2109 109),Z3914,(R (R Z718 u80 80) u94 94)⟩,⟨(R u82 Z1000 82),(R u109 Z2365 109),Z4018,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1369,(R Z2909 u128 128),(R u65 Z232 65)⟩,⟨Z548,(R Z1794 u103 103),Z3578,Z548⟩,⟨(R u16 Z780 16),(R (R Z2196 u47 47) u59 59),Z3936,(R u16 Z780 16)⟩,⟨(R u82 Z1109 82),Z2463,Z4037,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 Z320 39),Z1427,Z2997,(R u39 Z320 39)⟩,⟨Z599,(R u98 Z1937 98),Z3762,Z599⟩,⟨(R u16 Z796 16),Z2256,Z3957,(R u16 Z796 16)⟩,⟨(R Z1180 u95 95),(R (R Z2615 u55 55) u59 59),Z4063,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1227,Z2696,Z4115⟩,⟨(R u65 Z434 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 (R u61 Z3125 61) 63),(R u65 Z434 65)⟩,⟨Z656,Z2055,Z3897,Z656⟩,⟨Z949,(R (R u109 Z2326 109) u125 125),Z3986,Z949⟩⟩,⟨⟨Z172,Z1287,(R u127 Z2850 127),(R Z4158 u117 117)⟩,⟨Z518,(R u98 Z1732 98),Z3328,Z518⟩,⟨(R (R Z723 u80 80) u94 94),(R u98 Z2148 98),Z3918,(R (R Z723 u80 80) u94 94)⟩,⟨(R u82 Z1011 82),Z2370,Z4023,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1389 u95 95) u123 123),Z2946,(R u65 Z239 65)⟩,⟨Z555,(R u98 Z1829 98),Z3680,Z555⟩,⟨(R u16 Z784 16),(R Z2221 u123 123),Z3940,(R u16 Z784 16)⟩,⟨Z1129,(R (R Z2484 u80 80) u128 128),(R Z4045 u117 117),Z1129⟩⟩,⟨⟨Z332,Z1432,Z3012,Z332⟩,⟨(R Z612 u80 80),(R u98 Z1944 98),Z3787,(R Z612 u80 80)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2261,Z3963,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,Z2627,Z4070,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1234,(R u61 Z2708 61),Z4135⟩,⟨(R u65 Z446 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 (R u61 Z3137 61) 63),(R u65 Z446 65)⟩,⟨(R u109 Z660 109),(R Z2089 u45 45),Z3902,(R u109 Z660 109)⟩,⟨Z961,(R u109 Z2356 109),Z4000,Z961⟩⟩,⟨⟨Z185,(R u82 Z1323 82),(R (R Z2883 u55 55) u64 64),Z4162⟩,⟨Z539,(R u98 Z1739 98),Z3464,Z539⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z2158 98),Z3923,(R (R Z771 u80 80) u95 95)⟩,⟨Z1051,(R u127 Z2414 127),Z4028,Z1051⟩⟩,⟨⟨Z287,Z1394,(R (R Z2960 u123 123) u125 125),Z287⟩,⟨Z559,(R u98 Z1839 98),Z3706,Z559⟩,⟨(R u16 Z788 16),Z2230,Z3945,(R u16 Z788 16)⟩,⟨Z1156,(R Z2537 u117 117),Z4052,Z1156⟩⟩,⟨⟨(R Z348 u103 103),Z1438,Z3017,(R Z348 u103 103)⟩,⟨(R Z616 u80 80),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3817,(R Z616 u80 80)⟩,⟨(R u82 Z902 82),Z2267,Z3968,(R u82 Z902 82)⟩,⟨Z1211,(R Z2642 u123 123),Z4075,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1267,Z2753,Z4139⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R (R Z3224 u125 125) u128 128),(R u65 Z452 65)⟩,⟨Z671,(R u109 Z2096 109),Z3909,Z671⟩,⟨Z966,(R u109 Z2361 109),Z4010,Z966⟩⟩,⟨⟨(R u1 Z207 1),Z1341,Z2898,(R u1 Z207 1)⟩,⟨Z544,(R u39 Z1763 39),Z3542,Z544⟩,⟨(R (R Z775 u80 80) u95 95),Z2170,Z3929,(R (R Z775 u80 80) u95 95)⟩,⟨(R Z1074 u117 117),(R u127 Z2427 127),Z4032,(R Z1074 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1423,Z2990,(R Z298 u66 66)⟩,⟨Z565,(R u109 Z1887 109),Z3724,Z565⟩,⟨(R u16 Z792 16),Z2252,Z3952,(R u16 Z792 16)⟩,⟨Z1162,(R u98 (R u82 Z2577 82) 98),Z4059,Z1162⟩⟩,⟨⟨Z383,Z1442,(R (R Z3096 u59 59) u64 64),Z383⟩,⟨Z646,(R u39 Z2019 39),Z3831,Z646⟩,⟨(R u82 Z909 82),Z2273,(R Z3976 u117 117),(R u82 Z909 82)⟩,⟨Z1215,Z2647,Z4082,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1224,Z2690,Z4096⟩,⟨(R Z404 u80 80),(R (R Z1494 u94 94) u95 95),(R (R Z3119 u123 123) u128 128),(R Z404 u80 80)⟩,⟨Z652,Z2052,Z3881,Z652⟩,⟨Z917,(R (R u109 Z2323 109) u125 125),Z3981,Z917⟩⟩,⟨⟨(R u65 Z128 65),Z1280,(R Z2802 u117 117),Z4152⟩,⟨(R Z509 u66 66),(R u34 Z1723 34),(R u127 Z3260 127),(R Z509 u66 66)⟩,⟨(R Z719 u80 80),Z2114,Z3915,(R Z719 u80 80)⟩,⟨(R u82 Z1007 82),Z2367,Z4019,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R Z2910 u128 128),(R u65 Z233 65)⟩,⟨Z550,(R u98 Z1826 98),Z3579,Z550⟩,⟨(R u16 Z781 16),(R Z2217 u123 123),Z3937,(R u16 Z781 16)⟩,⟨(R u82 Z1114 82),Z2466,Z4039,(R u82 Z1114 82)⟩⟩,⟨⟨Z328,Z1428,Z2998,Z328⟩,⟨Z600,(R u98 Z1938 98),Z3763,Z600⟩,⟨(R u16 Z797 16),Z2257,Z3958,(R u16 Z797 16)⟩,⟨(R Z1181 u95 95),(R (R Z2619 u55 55) u59 59),Z4064,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1228,Z2697,Z4117⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R u63 (R u61 Z3126 61) 63),(R u65 Z437 65)⟩,⟨(R u109 Z657 109),Z2056,Z3899,(R u109 Z657 109)⟩,⟨Z950,(R (R u109 Z2327 109) u125 125),Z3988,Z950⟩⟩,⟨⟨Z175,(R u18 Z1303 18),(R (R Z2855 u103 103) u117 117),(R Z4159 u117 117)⟩,⟨Z519,(R u98 Z1735 98),Z3333,Z519⟩,⟨Z724,(R u98 Z2151 98),Z3919,Z724⟩,⟨(R u82 Z1012 82),Z2371,Z4025,(R u82 Z1012 82)⟩⟩,⟨⟨Z275,(R (R Z1390 u95 95) u123 123),Z2947,Z275⟩,⟨Z556,(R u98 Z1836 98),Z3683,Z556⟩,⟨(R u16 Z785 16),(R Z2222 u123 123),Z3942,(R u16 Z785 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2485 u80 80) u128 128),Z4048,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z334,Z1433,Z3013,Z334⟩,⟨(R Z613 u80 80),(R u98 Z1948 98),Z3789,(R Z613 u80 80)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2262,Z3964,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,Z2633,Z4072,Z1192⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1235,(R u61 Z2709 61),(R Z4136 u117 117)⟩,⟨(R u65 Z447 65),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R u63 (R u61 Z3139 61) 63),(R u65 Z447 65)⟩,⟨(R u109 Z663 109),(R u109 Z2091 109),Z3903,(R u109 Z663 109)⟩,⟨Z962,(R u109 Z2357 109),Z4004,Z962⟩⟩,⟨⟨Z186,(R u82 Z1328 82),(R (R Z2884 u55 55) u64 64),Z4166⟩,⟨Z541,(R u98 Z1742 98),Z3496,Z541⟩,⟨(R Z772 u80 80),(R u98 Z2160 98),Z3924,(R Z772 u80 80)⟩,⟨Z1057,(R u127 Z2418 127),(R Z4029 u117 117),Z1057⟩⟩,⟨⟨Z288,Z1401,(R (R Z2961 u123 123) u125 125),Z288⟩,⟨Z560,(R u98 Z1840 98),Z3716,Z560⟩,⟨(R u16 Z789 16),Z2233,Z3946,(R u16 Z789 16)⟩,⟨Z1158,(R Z2539 u117 117),Z4054,Z1158⟩⟩,⟨⟨(R Z349 u103 103),Z1439,Z3071,(R Z349 u103 103)⟩,⟨(R Z617 u80 80),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3826,(R Z617 u80 80)⟩,⟨(R u82 Z903 82),Z2268,Z3970,(R u82 Z903 82)⟩,⟨Z1212,(R Z2644 u123 123),Z4076,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1268,Z2778,Z4140⟩,⟨Z486,(R u98 (R u65 Z1689 65) 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z486⟩,⟨Z702,(R u109 Z2102 109),Z3911,Z702⟩,⟨(R u18 Z981 18),(R u109 Z2362 109),Z4012,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1363 u31 31) u59 59),Z2901,(R u65 Z221 65)⟩,⟨Z545,Z1780,Z3572,Z545⟩,⟨(R Z776 u95 95),(R (R Z2191 u47 47) u59 59),Z3931,(R Z776 u95 95)⟩,⟨(R Z1075 u117 117),Z2435,Z4033,(R Z1075 u117 117)⟩⟩,⟨⟨Z300,Z1424,Z2992,Z300⟩,⟨Z593,(R (R Z1901 u103 103) u117 117),Z3758,Z593⟩,⟨(R u16 Z793 16),Z2253,Z3954,(R u16 Z793 16)⟩,⟨Z1168,(R u98 (R u82 Z2583 82) 98),(R Z4060 u117 117),Z1168⟩⟩,⟨⟨Z391,Z1444,Z3111,Z391⟩,⟨Z647,(R u39 Z2020 39),Z3849,Z647⟩,⟨(R u82 Z910 82),(R u109 Z2303 109),Z3977,(R u82 Z910 82)⟩,⟨Z1216,Z2652,Z4086,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1225,Z2691,Z4098⟩,⟨(R Z405 u80 80),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R Z405 u80 80)⟩,⟨(R u109 Z653 109),Z2053,Z3895,(R u109 Z653 109)⟩,⟨Z935,(R u109 Z2324 109),Z3982,Z935⟩⟩,⟨⟨(R u65 Z129 65),Z1282,(R u127 Z2837 127),(R Z4153 u117 117)⟩,⟨(R Z510 u66 66),(R u98 Z1730 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z510 u66 66)⟩,⟨(R (R Z720 u80 80) u94 94),(R u34 Z2125 34),Z3916,(R (R Z720 u80 80) u94 94)⟩,⟨(R u82 Z1008 82),Z2368,Z4020,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R Z2911 u128 128),(R u65 Z237 65)⟩,⟨Z551,(R u98 Z1827 98),Z3613,Z551⟩,⟨(R u16 Z782 16),Z2218,Z3938,(R u16 Z782 16)⟩,⟨(R u82 Z1115 82),Z2472,Z4041,(R u82 Z1115 82)⟩⟩,⟨⟨Z329,Z1429,Z3003,Z329⟩,⟨Z605,(R u98 Z1942 98),Z3764,Z605⟩,⟨(R u82 (R u65 Z859 65) 82),Z2258,Z3960,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,(R (R Z2620 u55 55) u59 59),Z4066,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1230,Z2699,(R Z4119 u117 117)⟩,⟨(R u65 Z440 65),Z1606,(R u63 (R u61 Z3128 61) 63),(R u65 Z440 65)⟩,⟨Z658,(R Z2060 u103 103),Z3900,Z658⟩,⟨Z951,(R (R u109 Z2328 109) u125 125),Z3992,Z951⟩⟩,⟨⟨Z176,(R u82 Z1316 82),Z2859,(R Z4160 u117 117)⟩,⟨Z522,(R u98 Z1736 98),Z3335,Z522⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z2154 98),Z3921,(R (R Z750 u31 31) u47 47)⟩,⟨Z1021,Z2374,Z4026,Z1021⟩⟩,⟨⟨Z281,(R (R Z1392 u95 95) u123 123),Z2948,Z281⟩,⟨Z557,(R u98 Z1837 98),Z3684,Z557⟩,⟨(R u16 Z786 16),Z2223,Z3943,(R u16 Z786 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2486 u80 80) u128 128),Z4049,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z340,Z1436,Z3015,Z340⟩,⟨(R Z614 u80 80),(R u98 Z1949 98),Z3791,(R Z614 u80 80)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2265,Z3965,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,Z2636,Z4073,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,(R u61 Z2717 61),Z4137⟩,⟨(R u65 Z449 65),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z3177,(R u65 Z449 65)⟩,⟨(R u109 Z664 109),Z2093,Z3905,(R u109 Z664 109)⟩,⟨Z963,(R u109 Z2358 109),Z4006,Z963⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1329 82),Z2888,(R Z189 u66 66)⟩,⟨Z542,(R u98 (R Z1745 u66 66) 98),Z3539,Z542⟩,⟨(R (R Z773 u80 80) u95 95),(R u98 Z2161 98),Z3925,(R (R Z773 u80 80) u95 95)⟩,⟨Z1063,(R u127 (R u109 Z2420 109) 127),Z4030,Z1063⟩⟩,⟨⟨Z293,Z1413,(R (R Z2964 u123 123) u125 125),Z293⟩,⟨Z562,(R u98 Z1841 98),Z3721,Z562⟩,⟨(R u16 Z790 16),Z2242,Z3948,(R u16 Z790 16)⟩,⟨Z1159,(R u34 (R u18 Z2560 18) 34),Z4056,Z1159⟩⟩,⟨⟨Z353,Z1440,(R (R Z3092 u59 59) u64 64),Z353⟩,⟨Z618,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3829,Z618⟩,⟨(R u82 Z906 82),Z2269,Z3972,(R u82 Z906 82)⟩,⟨Z1213,(R Z2645 u123 123),Z4077,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1273,Z2793,(R Z4144 u117 117)⟩,⟨Z491,(R u98 (R u65 Z1692 65) 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z491⟩,⟨Z704,(R u109 Z2103 109),Z3912,Z704⟩,⟨(R u82 Z997 82),(R u109 Z2363 109),Z4016,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1364 u31 31) u59 59),(R Z2906 u128 128),(R u65 Z225 65)⟩,⟨Z546,Z1781,Z3575,Z546⟩,⟨(R u16 Z778 16),(R (R Z2193 u47 47) u59 59),Z3933,(R u16 Z778 16)⟩,⟨(R u18 Z1089 18),(R (R Z2456 u47 47) u64 64),Z4034,(R u18 Z1089 18)⟩⟩,⟨⟨Z308,Z1425,Z2994,Z308⟩,⟨Z594,(R u98 Z1932 98),Z3760,Z594⟩,⟨(R u16 Z794 16),Z2254,Z3955,(R u16 Z794 16)⟩,⟨(R Z1177 u95 95),(R u98 (R u82 Z2586 82) 98),Z4061,(R Z1177 u95 95)⟩⟩,⟨⟨Z395,Z1446,Z3112,Z395⟩,⟨(R u109 Z648 109),(R u39 Z2021 39),Z3858,(R u109 Z648 109)⟩,⟨(R u82 Z912 82),(R u109 Z2306 109),Z3978,(R u82 Z912 82)⟩,⟨Z1217,Z2678,Z4090,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
