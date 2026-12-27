import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3309923) (lf 141838208024582) (lf 141838208024582)) (lf 1053944578930204810) (lf 1053962173398212746) (lf 1630362445917470794)) (node (node (lf 113809185431687) (lf 100065222246416) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 1744981) (lf 133605898215603)) (node (node (lf 84628054252200188107194376) (lf 133053121708086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 94300641405253634983526424) (lf 119311441666201) (lf 139104597278908)) (node (lf 160532187676712) (lf 696393) (lf 6376087639) (lf 3309875))) (node (node (node (lf 11208351879) (lf 3506539) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 5302214671) (lf 68726792478765)) (node (node (lf 6493974569610265067656) (lf 113259898847256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 16443482325) (lf 134706483601589)) (node (node (lf 50031738707979) (lf 128656685744206) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648923) (lf 12765570287955624935450) (lf 1056881)) (node (lf 96218610196615) (lf 127007486189767) (lf 15101264032) (lf 3408193))) (node (node (node (lf 1138699) (lf 3473779) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 7584096335) (lf 1080994218401956012)) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 12617996333166656798742) (lf 1990839)) (node (node (lf 85837127663781805736280076) (lf 131956025983066) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4094074909) (lf 53332555816989) (lf 3547567)) (node (lf 7046766601) (lf 860233) (lf 1612345848116068390) (lf 3244363))) (node (node (node (lf 86321394720907) (lf 3375485) (lf 86321394720907) (lf 86321394720907)) (lf 3288670225) (lf 63227757748243) (lf 1990771)) (node (node (lf 47832447000599) (lf 2031736) (lf 47832447000599) (lf 47832447000599)) (lf 12416639155) (lf 66526963769429) (lf 16712016057)) (node (node (lf 2214830105) (lf 133056611369066) (lf 2214830105) (lf 2214830105)) (lf 516155) (lf 121510733455517) (lf 3309861)) (node (lf 58827026554891) (lf 58829979607051) (lf 13282160193960348811304) (lf 3359067)))) (node (node (node (node (lf 9799024774) (lf 3424615) (lf 9799024774) (lf 9799024774)) (lf 7315234859) (lf 7315497035) (lf 130307900334283)) (node (node (lf 783705509597364358) (lf 119856431841296) (lf 783705509597364358) (lf 783705509597364358)) (lf 63225475784723) (lf 5704933397) (lf 66528306159701)) (node (node (lf 6789122479188201341064) (lf 119859250413626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 136903762026649) (lf 1056863)) (node (lf 12081004712) (lf 1745101) (lf 1843297) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 113813078204559) (lf 13429788191944845393964)) (node (node (lf 792721505079378056) (lf 126454038577176) (lf 792721505079378056) (lf 792721505079378056)) (lf 1089971177462849682) (lf 1761367) (lf 139104664330421)) (node (node (lf 102814874558603) (lf 138552290541646) (lf 102814874558603) (lf 102814874558603)) (lf 103366643826858) (lf 121510733373595) (lf 3195139)) (node (lf 127005875364007) (lf 127007083520135) (lf 194620672491619) (lf 3522881))) (node (node (node (lf 2885902347) (lf 3228021) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 6510190609) (lf 7584194665)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 12685058197) (lf 14564384967) (lf 1117025763931635894)) (node (node (lf 121508719763613) (lf 126458870415456) (lf 121508719763613) (lf 121508719763613)) (lf 8389107741) (lf 53332555767837) (lf 3211543)) (node (lf 15637749927) (lf 13490512009) (lf 15504007335) (lf 3244369))) (node (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526737) (lf 12470512453668838203410) (lf 63228563054643)) (node (node (lf 10256777027746147745798) (lf 119858445107246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 828762948696850582) (lf 53332287234073) (lf 68727329366109)) (node (node (lf 2214797329) (lf 136355548954736) (lf 2214797329) (lf 2214797329)) (lf 4228309039) (lf 139103322218709) (lf 3309863)) (node (lf 10994736881380184383498) (lf 129206509478091) (lf 132506789404841) (lf 3490139)))) (node (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 7315628109) (lf 129758144315562)) (node (node (lf 2214731791) (lf 131951059927056) (lf 2214731791) (lf 2214731791)) (lf 63225878437907) (lf 7852499029) (lf 68727597867093)) (node (node (lf 7969822190145161576584) (lf 131953878499386) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 136903761928345) (lf 8658067577)) (node (lf 30239724199943) (lf 56630687899719) (lf 6510321697) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 3408241) (lf 92918464454791) (lf 92918464454791)) (lf 25841409253391) (lf 13893189774) (lf 132507057873069)) (node (node (lf 3422740499) (lf 138548666662936) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 52232775721031) (lf 1135041812513849524)) (node (node (lf 120409073868939) (lf 128657222615126) (lf 120409073868939) (lf 120409073868939)) (lf 102816283967642) (lf 120960977617050) (lf 3285391)) (node (lf 1035927981128999046) (lf 1035945575865450695) (lf 15705358563) (lf 3227973))) (node (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (lf 3288719405) (lf 12396644405983100600336) (lf 13577380161132188991536)) (node (node (lf 86321931657363) (lf 1687630) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 1777753) (lf 66527500640313)) (node (node (lf 6936696433977169445004) (lf 136354475212896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 68725718556701) (lf 3244315)) (node (lf 15637881001) (lf 1044953874296258696) (lf 1908841) (lf 3408215))) (node (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 120410819158163) (lf 1666395090623021106)) (node (node (lf 118207768879239) (lf 102266795671606) (lf 118207768879239) (lf 118207768879239)) (lf 3825655849) (lf 103972048106303450790821912) (lf 14020102025498824769596)) (node (lf 123705863938201) (lf 4094107681) (lf 139103322218653) (lf 3359023)) (node (lf 129205167038635) (lf 129206375243915) (lf 1117024664621465800) (lf 3318163)))) (node (node (node (node (lf 9597689991) (lf 3359083) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 15906611405) (lf 68727060930667)) (node (node (lf 88520417992841) (lf 85772107743256) (lf 88520417992841) (lf 88520417992841)) (lf 102816619602099) (lf 14295916693) (lf 13724936103172250435636)) (node (node (lf 32437539397643) (lf 117661569302606) (lf 32437539397643) (lf 32437539397643)) (lf 11584834534455804051482) (lf 51133398278171) (lf 8658034801)) (node (lf 10846928735012546469894) (lf 56630687883271) (lf 15101296856) (lf 3522875))) (node (node (node (lf 110511187435657) (lf 3539313) (lf 110511187435657) (lf 110511187435657)) (lf 11142112669538808283150) (lf 7583948877) (lf 139104396091565)) (node (node (lf 5570453523) (lf 117658213859356) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 52232641470487) (lf 2040023)) (node (node (lf 981886983818403978) (lf 138552827412566) (lf 981886983818403978) (lf 981886983818403978)) (lf 4094124061) (lf 1810525) (lf 3416479)) (node (lf 7046766631) (lf 598087) (lf 57731273482311) (lf 3162439))) (node (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (lf 7583703087) (lf 63228026200147) (lf 132506990739632)) (node (node (lf 117108525703317) (lf 1884262) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835947542) (lf 66526963769431) (lf 13872528070709319761976)) (node (node (lf 8117414155484147122316) (lf 133056342933606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905906333) (lf 123709890977997) (lf 3178789)) (node (lf 58827026571307) (lf 58829040082955) (lf 66527500755017) (lf 3539287))) (node (node (node (lf 9961593089371192508422) (lf 83572547584016) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1080961229026328744) (lf 981902380739747986) (lf 134706483585203)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 123709622509769) (lf 139104664395965)) (node (lf 123156108116120) (lf 11806492702015303909408) (lf 9298154428528259072156) (lf 3522863)) (node (lf 129205167022219) (lf 129207314768011) (lf 1925227) (lf 3490145))))) (node (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 1679437) (lf 1630362445917470762)) (node (node (lf 113811198713999) (lf 102264245534736) (lf 113811198713999) (lf 113811198713999)) (lf 32439284441139) (lf 5973385299) (lf 1099011914909499570)) (node (node (lf 84122774184073) (lf 136351656640566) (lf 84122774184073) (lf 84122774184073)) (lf 101717107974297) (lf 136903762043033) (lf 139104060407996)) (node (lf 1417385) (lf 178126521466952) (lf 6376087631) (lf 3326259))) (node (node (node (lf 13355835527) (lf 3539307) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 5302181903) (lf 68727060930637)) (node (node (lf 720655664502898824) (lf 117657945423896) (lf 720655664502898824) (lf 720655664502898824)) (lf 133603213631667) (lf 14832803989) (lf 139104933028053)) (node (node (lf 10404368996933625331722) (lf 131955220676686) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 103916399583387) (lf 12765570287405265141786) (lf 1056865)) (node (lf 127005338443943) (lf 113812943986823) (lf 123709823844512) (lf 3440961))) (node (node (node (lf 1812062219) (lf 3506547) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 6510206993) (lf 1135037413930401964)) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 12617996332616565440534) (lf 1892567)) (node (node (lf 103914654638235) (lf 133055537627226) (lf 103914654638235) (lf 103914654638235)) (lf 8389107765) (lf 68725718605909) (lf 3383707)) (node (lf 11879653543) (lf 7047159881) (lf 1612345298024710182) (lf 3342667))) (node (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (lf 7583703081) (lf 63228026183699) (lf 64329148555347)) (node (node (lf 47832446984211) (lf 2064508) (lf 47832446984211) (lf 47832446984211)) (lf 12416639143) (lf 53332287332377) (lf 136905641238745)) (node (node (lf 2214830097) (lf 136355146301546) (lf 2214830097) (lf 2214830097)) (lf 516151) (lf 139103053766861) (lf 3326245)) (node (lf 58827831861259) (lf 12175256455500821782538) (lf 13282196226605859799080) (lf 3391835)))) (node (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 761933) (lf 130307900137643)) (node (node (lf 927820697673220230) (lf 123154966773776) (lf 927820697673220230) (lf 927820697673220230)) (lf 32439284424723) (lf 6241853525) (lf 66528306159669)) (node (node (lf 7969714099905612644488) (lf 123157785346106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 136904298930377) (lf 1056831)) (node (lf 1368103) (lf 14228750536) (lf 6510338141) (lf 3473719))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349415) (lf 13893189830) (lf 13429788193594314162220)) (node (node (lf 792721505079361672) (lf 131951596797976) (lf 792721505079361672) (lf 792721505079361672)) (lf 1089973376486105234) (lf 52232775721043) (lf 1135043461982863572)) (node (node (lf 120407060603019) (lf 119861129461846) (lf 120407060603019) (lf 120407060603019)) (lf 103366643826842) (lf 120410684874907) (lf 3219847)) (node (lf 127005338427527) (lf 127008023109831) (lf 194621209362531) (lf 3547567))) (node (node (node (lf 5033385995) (lf 3277173) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 7584096329) (lf 62129722695729)) (node (node (lf 14161436819) (lf 1425454) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 14430134471) (lf 2039929)) (node (node (lf 121506572181645) (lf 128657893703776) (lf 121506572181645) (lf 121506572181645)) (lf 95509714816837451367415836) (lf 68725987057741) (lf 3277079)) (node (lf 12416589993) (lf 15638143177) (lf 127008828350631) (lf 3162451))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 120410953392339) (lf 1666395641519816786)) (node (node (lf 100615582834835) (lf 123156980039726) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 66526963769369) (lf 68727329366077)) (node (node (lf 6509830169) (lf 138554572243056) (lf 6509830169) (lf 6509830169)) (lf 4228358201) (lf 123709890928797) (lf 3162411)) (node (lf 102816082665643) (lf 113813212455051) (lf 136905372803273) (lf 3539291)))) (node (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 3288473615) (lf 133050571571216) (lf 3288473615) (lf 3288473615)) (lf 11289668611578937106450) (lf 14564368595) (lf 68727597867061)) (node (node (lf 7969822190145161560200) (lf 133053390143546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 9150593986187843240136) (lf 8658067569)) (node (lf 56628540203047) (lf 56630687948871) (lf 6510288929) (lf 3391803))) (node (node (node (lf 92919001325703) (lf 3441009) (lf 92919001325703) (lf 92919001325703)) (lf 11142112670088899674150) (lf 13893157006) (lf 139104127639757)) (node (node (lf 5570224147) (lf 1277980) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 52232775720983) (lf 1135043461982617780)) (node (node (lf 837755303000948874) (lf 131955757547606) (lf 837755303000948874) (lf 837755303000948874)) (lf 1548349) (lf 120960977551514) (lf 3293443)) (node (lf 1384489) (lf 1035941177416278150) (lf 16242229475) (lf 3260741))) (node (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (lf 3288719401) (lf 1728595) (lf 132507057856689)) (node (node (lf 99516071190675) (lf 1753174) (lf 99516071190675) (lf 99516071190675)) (lf 31339772796967) (lf 53332287348821) (lf 13872528070710125199448)) (node (node (lf 8117288054694580748428) (lf 138553498501216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 68725718491165) (lf 3277083)) (node (lf 8560118009301034123400) (lf 1663051) (lf 66528037642343) (lf 3424599))) (node (node (node (lf 43433863553039) (lf 3473791) (lf 43433863553039) (lf 43433863553039)) (lf 132503030833297) (lf 120410953375891) (lf 16443662563)) (node (node (lf 118209782161559) (lf 113261912113206) (lf 118209782161559) (lf 118209782161559)) (lf 3825655833) (lf 123709622509781) (lf 14020102025498287898684)) (node (lf 123705863938193) (lf 4094042145) (lf 139103053717661) (lf 3408175)) (node (lf 102816082649227) (lf 129207314800843) (lf 1117024664621465768) (lf 3375457)))) (node (node (node (node (lf 11208302727) (lf 3391851) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 15906480269) (lf 62129722712141)) (node (node (lf 97317584773263) (lf 1245208) (lf 97317584773263) (lf 97317584773263)) (lf 102816485367955) (lf 14832836821) (lf 139104933028083)) (node (node (lf 50029725442059) (lf 119860592590926) (lf 50029725442059) (lf 50029725442059)) (lf 11584834534455803985946) (lf 51133398212635) (lf 8658034785)) (node (lf 10847144907794660253702) (lf 12027664488512367419398) (lf 123709823844512) (lf 3277117))) (node (node (node (lf 110512261177481) (lf 3359091) (lf 110512261177481) (lf 110512261177481)) (lf 97318524510375) (lf 6510207049) (lf 132507057627309)) (node (node (lf 10403094675) (lf 119857237147676) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 47834326425623) (lf 2039991)) (node (node (lf 981886983751221386) (lf 123159932829786) (lf 981886983751221386) (lf 981886983751221386)) (lf 8389107771) (lf 53332555817045) (lf 3449251)) (node (lf 3825606697) (lf 5973286983) (lf 57731273252903) (lf 3211591))) (node (node (node (lf 13624369291) (lf 3539321) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 63227623530515) (lf 16175169712)) (node (node (lf 954862087250813074) (lf 1917034) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437260579666835849238) (lf 53332287348761) (lf 16712114409)) (node (node (lf 8117414157133615890572) (lf 136354877866086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 851282596235411612) (lf 139103322218715) (lf 3195173)) (node (lf 58827831877675) (lf 58829979639883) (lf 66527500754985) (lf 3211609))) (node (node (node (lf 96216999387275) (lf 85771570872336) (lf 96216999387275) (lf 96216999387275)) (lf 1080961229026328720) (lf 1089988771796639890) (lf 16309313747)) (node (node (lf 48930482233367) (lf 126456051843126) (lf 48930482233367) (lf 48930482233367)) (lf 8120639541) (lf 136904298930391) (lf 139104127525053)) (node (lf 123156108116112) (lf 11806492702015303843872) (lf 6510338139) (lf 3211569)) (node (lf 837765199746654346) (lf 981897982156300426) (lf 59930565173323) (lf 3514795))))) (node (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 630859) (lf 1630362445917274154)) (node (node (lf 113811198697611) (lf 113259361976336) (lf 113811198697611) (lf 113811198697611)) (lf 63225610018867) (lf 6241820755) (lf 2007157)) (node (node (lf 119309428072601) (lf 138550679928886) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297269) (lf 136904298930389) (lf 1139544861982818492)) (node (lf 1482921) (lf 1679561) (lf 6376054863) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 43435743043599) (lf 68727060930605)) (node (node (lf 792713258540826760) (lf 119856968712216) (lf 792713258540826760) (lf 792713258540826760)) (lf 133602945163411) (lf 16443416725) (lf 139104933028021)) (node (node (lf 102814874558611) (lf 133054732320846) (lf 102814874558611) (lf 102814874558611)) (lf 102816351084699) (lf 121510733439179) (lf 3162371)) (node (lf 100616656707719) (lf 127008023060679) (lf 1859683) (lf 3473729))) (node (node (node (lf 2885804043) (lf 3539315) (lf 2885804043) (lf 2885804043)) (lf 96768768688294) (lf 7583948817) (lf 1135039063399170220)) (node (node (lf 14161207443) (lf 133051376877596) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 119311441748167) (lf 1892535)) (node (node (lf 121506840682651) (lf 136354072559706) (lf 121506840682651) (lf 121506840682651)) (lf 4094009373) (lf 68725718605853) (lf 3211535)) (node (lf 12416524455) (lf 14564270279) (lf 15638257863) (lf 3457359))) (node (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (lf 7583703057) (lf 12470404365078758055954) (lf 64329148555315)) (node (node (lf 47832446984199) (lf 102266258800686) (lf 47832446984199) (lf 47832446984199)) (lf 12282388647) (lf 66526426865689) (lf 1121530463204868280)) (node (node (lf 53328528777233) (lf 138554169589866) (lf 53328528777233) (lf 53328528777233)) (lf 516143) (lf 121510733389981) (lf 3162407)) (node (lf 10994520702001000833034) (lf 12175328513094859710474) (lf 136905372803303) (lf 3440987)))) (node (node (node (node (lf 1543626759) (lf 3506535) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 893005) (lf 129758144512202)) (node (node (lf 927837190347636870) (lf 126453501706256) (lf 927837190347636870) (lf 927837190347636870)) (lf 63225878470707) (lf 7852466261) (lf 68727329415253)) (node (node (lf 7969822190145161576596) (lf 126456320278586) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116994424628740264) (lf 123709622395033) (lf 778303)) (node (lf 30239724216359) (lf 1630279) (lf 53332555800609) (lf 3522871))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 26941189349391) (lf 113813011087502) (lf 139104396091627)) (node (node (lf 1204243) (lf 133051108442136) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 48934106587207) (lf 1135043461982863540)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 120960977617098) (lf 3227907)) (node (lf 819750800968704134) (lf 118211393151111) (lf 194621209395299) (lf 3178821))) (node (node (node (lf 5033517067) (lf 3309941) (lf 5033517067) (lf 5033517067)) (lf 96218677297294) (lf 6510157841) (lf 7584194609)) (node (node (lf 7748434236364146507923) (lf 1490998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 14430134423) (lf 66528306077753)) (node (node (lf 121508719730837) (lf 131956428636256) (lf 121508719730837) (lf 121508719730837)) (lf 103916399665309) (lf 53332555702301) (lf 3375385)) (node (lf 11879653513) (lf 14564270217) (lf 15503777959) (lf 3293523))) (node (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524493969) (lf 118211795902611) (lf 1666395641519816754)) (node (node (lf 118207768879251) (lf 131953073193006) (lf 118207768879251) (lf 118207768879251)) (lf 3825655861) (lf 66526426767385) (lf 14020102025498824900700)) (node (node (lf 6509830161) (lf 138554706460786) (lf 6509830161) (lf 6509830161)) (lf 4228325425) (lf 139103322218701) (lf 3244331)) (node (lf 129204361732267) (lf 129207314784459) (lf 136905372803241) (lf 3244381)))) (node (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 15906480331) (lf 129207784521898)) (node (node (lf 3288604689) (lf 136349106503696) (lf 3288604689) (lf 3288604689)) (lf 11289920813158069854226) (lf 14832804051) (lf 13724918087124272185396)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 32439015923739) (lf 9150562459341049888920) (lf 8658067553)) (node (lf 56628003266567) (lf 47834057990151) (lf 106390194929471084095537184) (lf 3473723))) (node (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (lf 11142112670088899674126) (lf 113813011087502) (lf 139104127639725)) (node (node (lf 3422773267) (lf 102265050841116) (lf 3422773267) (lf 3422773267)) (lf 3825639445) (lf 48934106488855) (lf 2040051)) (node (node (lf 981870491076804746) (lf 133055269191766) (lf 981870491076804746) (lf 981870491076804746)) (lf 4094124085) (lf 990912328639266970) (lf 3326211)) (node (lf 3288670247) (lf 1035945575462789254) (lf 16242262243) (lf 3293509))) (node (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (lf 26941189333009) (lf 50033618231379) (lf 16175169768)) (node (node (lf 117108257235091) (lf 1785946) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 66526426882133) (lf 13872528070710125199416)) (node (node (lf 8117414157133615939732) (lf 128658296356966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 105180088500219139439820828) (lf 3293467)) (node (lf 1400875) (lf 50033081294923) (lf 62129454243913) (lf 3473751))) (node (node (node (lf 43433863536651) (lf 3506559) (lf 43433863536651) (lf 43433863536651)) (lf 132503030800529) (lf 133605361344659) (lf 16443662547)) (node (node (lf 963853893275631750) (lf 117659958689846) (lf 963853893275631750) (lf 963853893275631750)) (lf 8120639543) (lf 136903762043093) (lf 139104664527069)) (node (lf 123705863905425) (lf 3825606689) (lf 139103053652125) (lf 3440943)) (node (lf 129205167055019) (lf 120410416439435) (lf 1117020816129196200) (lf 3408225)))) (node (node (node (node (lf 13355786375) (lf 3441003) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 1062970472097464460) (lf 62129722712109)) (node (node (lf 97316510998665) (lf 100065759117336) (lf 97316510998665) (lf 97316510998665)) (lf 133603213615283) (lf 16443449557) (lf 139104664576213)) (node (node (lf 50031738724379) (lf 123159127523406) (lf 50031738724379) (lf 50031738724379)) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 1056889)) (node (lf 10847144912192706764806) (lf 12027736546106405347334) (lf 123709823844512) (lf 3350935))) (node (node (node (lf 900812294115631238) (lf 3391859) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510351) (lf 7583948873) (lf 1135039063399416012)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 12617996333166656897094) (lf 1990887)) (node (node (lf 1286173) (lf 126458467762266) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 53332555817037) (lf 3482023)) (node (lf 7046832169) (lf 7047028807) (lf 1612345848116297798) (lf 3260743))) (node (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (lf 3288702993) (lf 63228026216531) (lf 16175136944)) (node (node (lf 954862087519248530) (lf 1966192) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579116744491030) (lf 66526426882121) (lf 16712114393)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 1135011022429913260) (lf 123709890977949) (lf 3227941)) (node (lf 32438747488267) (lf 50033081278475) (lf 66528037642313) (lf 3277145))) (node (node (node (lf 113809185431691) (lf 1179664) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026295952) (lf 1089990970819895442) (lf 16309313715)) (node (node (lf 84628054252200188107210772) (lf 128655075131446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8120639529) (lf 123709622509721) (lf 139104597410012)) (node (lf 123156108083344) (lf 11806492702015035408416) (lf 6510338135) (lf 3162419)) (node (lf 1053944579064430763) (lf 1053955576194228362) (lf 59930564976683) (lf 3539297))))) (node (node (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 6241755211) (lf 1630361895557480490)) (node (node (lf 113811198697607) (lf 117657408552976) (lf 113811198697607) (lf 113811198697607)) (lf 63225878454323) (lf 7852433491) (lf 68727597867123)) (node (node (lf 119309428007049) (lf 113262180548666) (lf 119309428007049) (lf 119309428007049)) (lf 101717107875993) (lf 123709622493337) (lf 1139544861982818492)) (node (lf 1482925) (lf 1745097) (lf 12913153249393756520526) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 12322848423038629232654) (lf 13429734148749316948012)) (node (node (lf 792721505079378060) (lf 123155503644696) (lf 792721505079378060) (lf 792721505079378060)) (lf 133603213598867) (lf 9003002018649834406036) (lf 136905641074869)) (node (node (lf 120407060603027) (lf 136353267253326) (lf 120407060603027) (lf 120407060603027)) (lf 846779546229620890) (lf 121510733439131) (lf 3187075)) (node (lf 100617059360903) (lf 118210990497927) (lf 63229100089443) (lf 3506497))) (node (node (node (lf 5033287691) (lf 3195253) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 7584096333) (lf 1974385)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 14564384979) (lf 1761463)) (node (node (lf 103914386186389) (lf 138553095848026) (lf 103914386186389) (lf 103914386186389)) (lf 8389107757) (lf 68725987057749) (lf 3162391)) (node (lf 11342766217) (lf 15638012103) (lf 128108608413863) (lf 3490127))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 91882494582086001678942224) (lf 12470512451469814947858) (lf 64329148424243)) (node (node (lf 10256632912558071889926) (lf 117659421818926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12282290327) (lf 66526963769417) (lf 2072701)) (node (node (lf 6509830173) (lf 133057014022256) (lf 6509830173) (lf 6509830173)) (lf 4228341815) (lf 139103053766813) (lf 3211559)) (node (lf 10994736874783114616842) (lf 120410416455883) (lf 132506789404873) (lf 3473755)))) (node (node (node (node (lf 2617368583) (lf 3539303) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 630797) (lf 129758144512170)) (node (node (lf 1187857) (lf 128652524994576) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 5973385237) (lf 68727329415221)) (node (node (lf 7969822186296669536392) (lf 128655343566906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424494424216) (lf 136904298930329) (lf 210015311609918)) (node (lf 56628540153895) (lf 56630151028807) (lf 8657838173) (lf 3211577))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (lf 26941189316623) (lf 113813011087502) (lf 132507057873101)) (node (node (lf 1812127763) (lf 136349643374616) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 48934106587159) (lf 1117027414004367540)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 846779546229620890) (lf 990912328639266970) (lf 3260675)) (node (lf 1035923583082487942) (lf 127007486173319) (lf 133606435250403) (lf 3195205))) (node (node (node (lf 10403029131) (lf 3342709) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 7584096273) (lf 7584161841)) (node (node (lf 1220629) (lf 1523770) (lf 1220629) (lf 1220629)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 66528305946681)) (node (node (lf 121508719730829) (lf 133055940280416) (lf 121508719730829) (lf 121508719730829)) (lf 139100906021045) (lf 68725987057693) (lf 3162395)) (node (lf 15637815465) (lf 15638012041) (lf 1044962122311188646) (lf 3359063))) (node (node (node (lf 918828892453707914) (lf 3408255) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849705) (lf 133605361361107) (lf 1666395641519685682)) (node (node (lf 100615582834823) (lf 136351119769646) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136309) (lf 103971162662587912732344344) (lf 14020102025498824900668)) (node (node (lf 88521223381137) (lf 138555109113976) (lf 88521223381137) (lf 88521223381137)) (lf 4094107697) (lf 123709890863261) (lf 3309867)) (node (lf 102815948431499) (lf 120410282221707) (lf 132506789159081) (lf 3293535)))) (node (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 13758980237) (lf 1941613)) (node (node (lf 97316511015053) (lf 138548129792016) (lf 97316511015053) (lf 97316511015053)) (lf 11289920815357093109778) (lf 16443416787) (lf 13724936101522781667380)) (node (node (lf 32437539397651) (lf 138550948364346) (lf 32437539397651) (lf 32437539397651)) (lf 11584834534455804051498) (lf 1794139) (lf 1056893)) (node (lf 56628540137479) (lf 56630151012359) (lf 123709890961569) (lf 3506491))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 11142112670088899641358) (lf 6510207053) (lf 139104396091597)) (node (node (lf 5570256915) (lf 113260167282716) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 52232641470535) (lf 2040039)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124077) (lf 120410617757850) (lf 3350935)) (node (lf 3825541159) (lf 1646665) (lf 1892455) (lf 3342661))) (node (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (lf 3288719377) (lf 63227757764691) (lf 132506990739632)) (node (node (lf 99516339658901) (lf 1835104) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835947558) (lf 53332287348809) (lf 13872528070710125068344)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971869) (lf 123709890978005) (lf 3490077)) (node (lf 32438747504683) (lf 58829174317131) (lf 62129454243881) (lf 3490135))) (node (node (node (lf 43433863536647) (lf 3539327) (lf 43433863536647) (lf 43433863536647)) (lf 797232803100295312) (lf 1089990970954121427) (lf 16443662515)) (node (node (lf 963870385950048390) (lf 119858981978166) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279136297) (lf 119311441764505) (lf 139104664527037)) (node (lf 88521156264080) (lf 11806492702015303909424) (lf 8265136760400524181660) (lf 3457327)) (node (lf 129204361715851) (lf 129206509461643) (lf 1117024664621220008) (lf 3440993)))) (node (node (node (node (lf 10134610055) (lf 3457387) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 1695823) (lf 68726792478797)) (node (node (lf 97317584773257) (lf 102264782405656) (lf 97317584773257) (lf 97317584773257)) (lf 133602810945683) (lf 14564368533) (lf 139104664576181)) (node (node (lf 50031738707987) (lf 126457662455886) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 12765570287955625000986) (lf 8657969249)) (node (lf 100617059377319) (lf 118211393167559) (lf 15101296800) (lf 3375425))) (node (node (node (lf 900812294652502150) (lf 3424627) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 5302198289) (lf 1135039063399415980)) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 12617996333166656897046) (lf 1990871)) (node (node (lf 85837127663781805736280084) (lf 128657491050586) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 68725987057755) (lf 3514795)) (node (lf 7046897705) (lf 729161) (lf 1612345848116297766) (lf 3162443))) (node (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7583703085) (lf 50033618214931) (lf 132506990739632)) (node (node (lf 1237015) (lf 1982578) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 66526426882073) (lf 16712016089)) (node (node (lf 18143888220177) (lf 131957099724906) (lf 18143888220177) (lf 18143888220177)) (lf 1135011022027194524) (lf 139103053766869) (lf 3260709)) (node (lf 58827831894059) (lf 58829174300683) (lf 66528037642281) (lf 3342681))) (node (node (node (lf 96216999387271) (lf 95667175669776) (lf 96216999387271) (lf 96216999387271)) (lf 1080961228892078224) (lf 1089990970954113170) (lf 16309182643)) (node (node (lf 84628054252200188107210760) (lf 131953610063926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8120639513) (lf 136903762043081) (lf 139104597409980)) (node (lf 368681) (lf 11806492700915523780640) (lf 6510338127) (lf 3277107)) (node (lf 1053937981860438154) (lf 1053962173263995018) (lf 58830516477995) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21fe132825910fd 0x20124b8c441124d 0x21643ba480590da 0x25d602a843092e7) (w 0x25de4a485d312a1 0x22aa4bcc86d0f3d 0x25ee4b4894d09d6 0x1ea24bec0830861)) (q (w 0x25fe1be87a98e82 0x1e8c4c0c85910ad 0x26161be86d51307 0x20ce42b88591065) (w 0xe2a4c3c26506f9 0x21643fb49898a02 0x1b4a4c6c8571317 0x21ac387498f8ba6))) (q (q (w 0x21b442949918e86 0x2656436886a9327 0x214a4cbc70f0fe6 0x263c2de8999900a) (w 0x21b43c8499b8ba6 0x255c227888c933b 0x2374227887c933f 0x1ed43f887609343)) (q (w 0x26961c189a38302 0x170c405c73d1015 0x26564ca8852934f 0x26ae4c789a98e1e) (w 0x1e124d6c9790ee1 0xfcc29649939326 0x26c60fa8328935f 0x10aa4d9c38d0855)))) (q (q (q (w 0xeb421549b58756 0x26e6436882e936f 0x14cc4ddc0530861 0xfa421849bd87ea) (w 0x1d744288826937f 0x7d412649c18c52 0x27160c982329387 0x10ca4e3c1d50659)) (q (w 0xa8c19449c98042 0x273612c837c9397 0x230a4e7c8750e1d 0xe3421949d18672) (w 0x233a4eac08313a7 0x274a4ebc8cb03ea 0x15ec46a49d980e2 0x77c11a49db91ae))) (q (q (w 0x277e46588cf13bb 0x23961b2836111c9 0x1df24f0c2a70011 0xa543ac877d90ba) (w 0xbd416b42958302 0xf1c2e385f493c7 0x279e19d837693cb 0x19424f4c2c70d65)) (q (w 0x174c4f5c6d91066 0x1bfa4f6c7110c32 0x1e7a4f7c2150432 0x18b432a49f1933a) (w 0x27d642887b093e7 0x15562aa83830fda 0x16823f6c62d0c19 0x21943fa49f78a1a))))) (q (q (q (q (w 0x143c2d047f590c6 0x27ee1aa832a93f3 0x4224fec74310c1 0xd841bd49ff860e) (w 0x1fe63fd87f89403 0x20dc3e24a038f4e 0x281639188d68f8b 0x1e223e3c7fb0f8d)) (q (w 0x21943d04a078e76 0x160446a4a0990c6 0x28361b388ce9417 0x283e093812b0011) (w 0x284609281290011 0x1fcc509c86d0fc1 0x1cfe39f8796942b 0x1fa23c9c8650f25))) (q (q (w 0x1c8c485473f8e7e 0x285e38b89528f2f 0x242250cc7231275 0x218250dca11141e) (w 0x21c43874a1d9426 0xe2c2b6859e90e3 0x287e2d0850d0a0e 0x28862b685690715)) (q (w 0x288e2b183e70a65 0x167a4c4c4f71311 0x1cf43bb4a258ab6 0x28a63d28237144f) (w 0x4de09c8007026d 0x4e6468858511a5 0x1b5a515c86d0f09 0x28ac3cf4a2d9306)))) (q (q (q (w 0x217c3d74a2f85b6 0x28c627783830fb6 0x1f3a519c8590fa5 0x30407b47cf90da) (w 0x1ddc41b8872946b 0x28de11b87778e1e 0xe2a3bcc7410ef1 0x21944314a398ac6)) (q (w 0x23e417a89509477 0x1e3c42f875a947b 0x1cc43bf4a3f8302 0xe0a520c75f052e) (w 0xda44664a438f5a 0x1cdc3b14a459196 0xad44d147378302 0x14c12642b58706))) (q (q (w 0xca406382df0012 0x14ca16fc1eb065a 0xd8c466476387ea 0x291e2be88d69347) (w 0x22524ca0306f5 0x7d41224a4b83e6 0x293e0fa8610949b 0x183a4e0c9c10301)) (q (w 0x21943f14a518b5e 0x294e28f87d10fc7 0x238252ac71111c5 0x28842cc4a578e3a) (w 0x296e1cf843294b3 0x238252ec71d126d 0x254252fc8d70e36 0x196a38fc7190e3e)))))) (q (q (q (q (q (w 0x117446a4a618c6e 0x2996042843294c7 0x3724b9c9730f11 0x53616484a3029a) (w 0x10cc21580570111 0x10ac209838a94cf 0x282c4694a698b3e 0x29b61fa852c94d7)) (q (w 0x2322537c1a90499 0x21aa538c33b0672 0x21ae387837b12f2 0xce445f4a738692) (w 0xd944654a75921a 0x29e62e985c094ef 0x234a51fca3f0601 0x169c46d4a7b948e))) (q (q (w 0x252a53fc8df14fb 0xafc06e4a818b4e 0x2a160f982489507 0x1fec43a4a87810a) (w 0x253438d896890eb 0xa64194471f8e3e 0x2a2e1e5865c9513 0x23ba546c73d1069)) (q (w 0x24ea473c8e709b2 0x23be45e89530a8a 0x206249dc5e707a1 0x2a464298a8f90da) (w 0x1972549c3af0865 0x95c1be4a958ba2 0x95c514837c952f 0x133a514c70d0e12)))) (q (q (q (w 0x2a6e1c68a9988a6 0xca419680c70551 0x2a7e42c883e953b 0x26e632889b91031) (w 0x21b441d4aa18c06 0x196a551c79f10db 0x185c32b4aa58c2e 0x2aa60e8865c954f)) (q (w 0x2062555c3ad0865 0x10d24bcc37912f2 0x276c46885370996 0x72c13b4aad8afe) (w 0x2ac61d6802a955f 0x2ace3788a0906f1 0x133a55ac1931451 0x14dc1f384291312))) (q (q (w 0x234255bc47301da 0x218255cc57f1556 0x2af63008abb951e 0x158452dca5b0715) (w 0xf9c00484730a62 0x2ae45078aad07ea 0x29ec2bf88d113b6 0xa3419888ce957f)) (q (w 0x181c33681d50502 0x214c3a188191076 0x2adc44d84eb0dae 0x1c241e983f50012) (w 0x1b1c466857f11a2 0x299a560c6bf11be 0x2403e80850996 0x283c560853708e6))))) (q (q (q (q (w 0x237c343857f11a2 0x21b44174ac38d7e 0x185c32d88dc958b 0x8dc300824f04b6) (w 0x96e38687711032 0x133c1e8846b0715 0x1b5c36a84d10ba2 0xf9c12d874310a6)) (q (w 0x10ac038870907a6 0x7c465887d0326 0xeb404380810032 0x23444ed8abf1586) (w 0x236436388cd0afe 0x1afc46f86870d86 0x26dc044425b94f6 0x14da55fca7b00a6))) (q (q (w 0x20ea561c42b0996 0xcfc33686f113fa 0x2afa4fec709051a 0x14c00480870102) (w 0x22cc4fe88cf025e 0x1b1c46686bf11be 0x2afe4ed88e314f6 0x4c400483ad0869)) (q (w 0x276c561812f157e 0x1a1c45989fd119e 0x1b1c46686bf11be 0x237255fc8e314f6) (w 0x2b02563c6170caa 0xf42564c005025e 0x214c36c4acb83a2 0x1bc439d8866959b)))) (q (q (q (w 0x9c219485790ae 0xaec161832a959f 0x2b4e51d885495a3 0x2b561bc89f10631) (w 0xb5a514c16d1451 0xa340ef823912e6 0x8540ff49738e1a 0x2b66195833115af)) (q (w 0xcac198805515ad 0x2b6e42e872495af 0x2b760c080010eb2 0x1b5a56fc1d903c2) (w 0x18742f14ae18d12 0x5ac0804ae38302 0x18ac346866b0912 0x2b8c0bf81c10bae))) (q (q (w 0xf641c184e315c2 0x3a40f086030c0e 0x2094394874b0002 0x1cc43ac87ad1022) (w 0x1eec3de87270e56 0xef400a839b0f72 0x202416d85bf0b86 0x214c40d883d0f12)) (q (w 0x1d0c39c873b0e9a 0x1c243b887730eea 0x169c2be857f0e1a 0x4bc04080088203) (w 0x14c4ed88d110fa 0x7062bf88cf0662 0x8a4044800b15bd 0x754140833100a6))))))) (q (q (q (q (q (q (w 0x7040478255119e 0x40411c823703aa 0x1c344b9828f050a 0x235c46f828100e2) (w 0x1afc53d41c191b6 0x23820e0c1c104ab 0x1ae4336839b8d0e 0x29ec4718a7f11be)) (q (w 0x1e1c39c883d04aa 0x70638681c105ae 0x27f455f8ac9119d 0x1a1c00488b30a9e) (w 0x237c043808504b6 0x238c46d88cb11c2 0x1ae44ed857f11a2 0x20f212aca7b0d7e))) (q (q (w 0x95446b425b90ca 0x95653d86bf14fe 0x21b442941c18382 0x64c12a43d98cda) (w 0x12cc16c41c18382 0x1ce442987870dae 0x1c2441d883d0e86 0x264c36b42558e1a)) (q (w 0x19bc25c84ab05b2 0x956386870904aa 0x29ec244c6c311b1 0x1b1c46641c18382) (w 0x8e20e0c1c10967 0x70453d44b983be 0x20f443288068383 0x70617a81c08e57)))) (q (q (q (w 0x29ec398c6b911c1 0xbd44b141c18382 0xe6e1cd88e28eeb 0x18023c4c5ed0cb9) (w 0x1afc46f47b987a6 0x23d436089348f7b 0x1b1c35f89009023 0x26b41bd48119022)) (q (w 0x12cc53d48f5846a 0x1c9400041c18382 0xfd421847258e4e 0x240601484328e4f) (w 0x8024d6c6870cdd 0x21943b949fd8426 0x9344fe824a8ee7 0xbcc17a88ae957f))) (q (q (w 0x1bc455d860695c7 0xcac198833303aa 0xccc4e34abb8e12 0x218440e86f10c0e) (w 0x20ec41f87430e76 0xf4c55d82810cda 0x1c2429885370a72 0x2aee2658432938f)) (q (w 0x10ca572c3e70869 0x2b9e2bf88d10992 0x22cc199854f0de1 0x233c4e3812d0652) (w 0x2ba63848281051a 0x64c575c24d1195 0xe342674aed8316 0x201c16e85c301be))))) (q (q (q (q (w 0x20f439c8aed0f0e 0x23343868ae90cda 0x1ae447086870d8e 0x233a574c6bf11be) (w 0x1bc4459812f067e 0x16429c8a0f0012 0x10d4556852d075a 0x2ba40ea860707a6)) (q (w 0x276c384881d10ce 0x15fc46886c311b2 0x237c35c88e10d0e 0x22556cae70d7e) (w 0x271c09781311572 0x20fc336828d119e 0x23344ed8aad0e76 0x1ae447086870d8e))) (q (q (w 0x236c55d86bf11be 0x235c2bf88d111c6 0x1b0c35f88d914fe 0x1bb20e0c1c114f6) (w 0x1a1c38488610b16 0x237c47186b911c2 0x276c1f9860d0c2e 0x1afc2d9857f11a2)) (q (w 0x162e0e08a7b0d86 0x1cee386828d0639 0x275c4e3c1930471 0x1d0c3b887910e76) (w 0x233438680710b16 0x75446f88d90d8e 0x16cc30a8ac3022a 0x7041f986c30d7e)))) (q (q (q (w 0x29ec4ed857f11a2 0x1d063a087988b17 0x1bb446788690e76 0x14b40048539025e) (w 0x16421a84cb075a 0x75456181150b16 0x183430a86870c2e 0x16cc46688e111be)) (q (w 0x1ae436186bf07e6 0x276c46888e30d8e 0x15fc0e0870914f6 0x162e34386f08383) (w 0x1bb23b8c1930b85 0x16c30a47918a9e 0x70446b479980b2 0x15402b86148383))) (q (q (w 0xa343438254955b 0x2b0e17a837c9573 0x2b32573c44f1245 0xbd45144acd8ba6) (w 0x2ba62e986d89453 0x1e92576c62d0c1d 0x15fc468473d8e7a 0x276c1f9857f91ae)) (q (w 0x2bbe34286fc8f4b 0x1c34384833915a9 0xdf439e883495ab 0x20d619987008e7b) (w 0x18b437e4af18d0a 0x2bd617a88e095e7 0x16ca57bca7b0d72 0x16ca57cc6b70d6a)))))) (q (q (q (q (q (w 0x28e257dc6c10d8a 0x2bf62968a398abe 0x2bfe09784730a6d 0xe2a4e3c70d138d) (w 0xe7c319852d0abe 0x16cc21a860d0996 0x29ec2bf86c30d7e 0x2c064ed87a50382)) (q (w 0x1e9453d89b70afd 0x2c0e1cf842a936f 0x14b42af8b058716 0x18cc4db800908e6) (w 0x16cc30a860d00aa 0x29ec2bf86c30d7e 0x7043d289db1602 0x61c35789ee8f4b))) (q (q (w 0x4bc2af8201136f 0x1aba580c5370a5a 0x61c4f78b07893a 0x4bc0608201099e) (w 0x2c2623986bf0d72 0x2a2c18f86410dfd 0x25e2585c4cf019a 0x22cc3038af702ce)) (q (w 0x1c3438488db119a 0x1b0c46c8a7f0d8e 0x235c53d86bf0f4a 0x276c0e085670666) (w 0xa6c3578b0a92f3 0x25e419580c3017a 0x26dc10081ff047a 0x2c24298855f0716)))) (q (q (q (w 0x2c041e983e70852 0x15fc3d281c103aa 0x276c23986bf0d72 0x1a2c080497994f6) (w 0x2bdc0c98ac9046e 0x233447088df1196 0x2ac12788d711b6 0x1ae4363870d0112)) (q (w 0x1e9436188d914fe 0xf3405680710d7e 0x10a419880c3099e 0xd4c037855f0716) (w 0x7042b3817907ce 0x25e4196857f156e 0x24239812f0a62 0x235a080c9db14f6))) (q (q (w 0x4040418ab79342 0xe2c26783cb0caa 0xcb42af80c30df6 0x70409785310662) (w 0x244bc8a7b08e6 0x15fc21489db07ce 0x159c50785308203 0x262407684ce9593)) (q (w 0xb42e883d095ef 0x1d3442980ff0db2 0xa3416c87850e86 0x233c17c84eb02ca) (w 0x238446f88b310fa 0x157c1c588d7119a 0x133c06f80c10a62 0x1b1c0e0870d0e12))))) (q (q (q (q (w 0x2bdc44d86bf0d72 0x1e1653d89db08e6 0x206c300844f158d 0xdf239cc7870e72) (w 0x1c343848ac78f3e 0x21743ac4b01849e 0x76c23281810f96 0x206441d86070ce2)) (q (w 0x63c1228b010e86 0xf2c39c82d70316 0x157c34586890716 0x145c38685311582) (w 0x59435c88e107a6 0x23341468ac91166 0x1ce635f88df0d8e 0xa3439c811515a9))) (q (q (w 0x21f446782f902ca 0x233447088df1166 0x1ae43638a4711b6 0x1e9436188d914fe) (w 0x7045648a7b0d7e 0x15fc04189db07ce 0x25ca0b2c89b11ae 0x5943c247398326)) (q (w 0xbe439c88cb0106 0x233447088df119e 0x40457b889b11b6 0x15fc3d283e70852) (w 0x236435f86b90d8e 0x25e405680710d86 0x2453d84731592 0x2c12080c1c113b6)))) (q (q (q (w 0x404296855f0ac6 0x29ec0e0800908e6 0x1c02080c57f13b6 0x5961948a9d0582) (w 0x19c44e387731079 0x233c465828d03be 0x29fc46d88cd11be 0x19ac30b8aee8e73)) (q (w 0x20664db81fe8f0b 0x21f446581931451 0x21c46b88cd11c2 0x1b1c2bf81010102) (w 0x29ec36188d90d72 0xd3c154410180e2 0x1ce456b832d107b 0x21402b853708a6))) (q (q (w 0x404003805300aa 0x276c3d281c100e2 0x236435f86c70afe 0x592080ca7b0d86) (w 0x149456c8819107a 0x11ac21a83f50a56 0x1ae436384cb08e6 0x157c52d41658d7e)) (q (w 0x206651185310e73 0x20640978aab0011 0x15fc08081651033 0x7043d28a7b13b6) (w 0x14e43428700907b 0x25e6097853092e7 0x276c53d88190381 0x14da40cc1010afe)))))))) (q (q (q (q (q (q (q (w 0x59441e813107ea 0x276c53d87a50382 0x29b20b2c1010afe 0x10d4265839f1472) (w 0xe7c51c483d87ea 0x1ce24dbc4350a5a 0x29ec08089b707ce 0x28a62bf89db0382)) (q (w 0x1e54523c837103d 0x77c39d86070f2b 0x14c408a88df119e 0x7044db83d31452) (w 0x236453f857f13b6 0x233408086bf0d86 0x1e9446d8a7b0d8e 0x40455d81651196))) (q (q (w 0x1bf20b2ca7b0afe 0x92239dc7030596 0x922514c219043e 0x1c0c560c2150436) (w 0x70c1244ac99452 0x2afc10081b115ab 0x2b242198819075a 0x2aec41e86c30d8e)) (q (w 0x276c2bf810102ca 0x1ce40e087a514f6 0x276c2bf810107ce 0x26da0b2c1c114f6) (w 0x4040b284350996 0x70453d89db0afe 0x59614683188203 0x70630287950635)))) (q (q (q (w 0x1e1c2bfc8651035 0x1e5624b847a8e73 0x180441f88591039 0x1d0418b47a58cd6) (w 0x20f62f386549033 0x8d43b9c7731035 0x197240dc70d0c0e 0x1284381483f849e)) (q (w 0x1f2e42e87ca936f 0x17442de49db8f5a 0x1efe42e87be94f7 0x166255dc6871251) (w 0xfcc29b4ac98ab6 0x1c34384898695af 0xf241e381d2930f 0x174c32e88dc95df))) (q (q (w 0x23b412b88909603 0x2c1626f86d891db 0x2c26114825911d9 0x2ba243fc87f11d9) (w 0x186437948ed8e12 0x2c2e0ea833095d3 0x2c3624984950b31 0xe2a404c8591011)) (q (w 0x156429648598ab2 0x2c4624d838a961f 0x2c4e01080290859 0x17d258ac18704fd) (w 0x2c5e32a865b039e 0x2c6627984f90715 0xe2a58dc50b0715 0x2c642cc4b1d878a))))) (q (q (q (q (w 0x1d0c41d866a963f 0x155c42c483b8b4e 0x2c8e26f86d69643 0x60c13d4b258d0e) (w 0x17440e9427b84fa 0x1e163c2860084fb 0x2af63848abd0de5 0x1bca593ca470c09)) (q (w 0x1eb23a1c74310c2 0x1eb61c1800115b6 0x2b6e141828b15b9 0x1ace37c82cb0d65) (w 0xe141c485150b41 0x2cae15183309653 0x14b2596c49d0df9 0x2bbc1da4b2f8926))) (q (q (w 0xee01d838a9663 0x10aa524ca490b29 0x156c3804b3387e6 0x29065208180966b) (w 0x2cde29b84130a61 0x2ce606383210265 0x1b5a2e5c5cb0b65 0x1a1c4cac70f132a)) (q (w 0x2cf64cb85949677 0x147459fc7e310dd 0x1c5429f8b418e1e 0x1b0c2d94b438af6) (w 0xf743d64b458d7e 0x16c1fe4b4787aa 0xde25a4c5310a5a 0x1aba5a5c7170692)))) (q (q (q (w 0xde25a6c2c10cf2 0x190a516c71d145a 0x1d0c3f04b4f8832 0x1a1436947438a3a) (w 0x186430047e18ba2 0x2d4e2f2865c96a3 0x11441c189f50f91 0x117c22a87ac88a3)) (q (w 0x1434283838a88bf 0x27d61278a948f93 0x2d5617f837d0db2 0x2d3a58dc5051635) (w 0x2d5e32e8655043e 0x147440f88370fcd 0x207e1ed87e78c0e 0x20de16082cb0651))) (q (q (w 0x9325acc53f0a41 0x845334ad595aa 0x16c4dd4b5b8866 0x147c50a85949377) (w 0xfa4319860c96bb 0x2d86199832c96bf 0x1f4e3e9898b0b29 0xe0a217c071085d)) (q (w 0x2cf24c5c7b70876 0x70c0d74b638a72 0x1c3c43a87d696cb 0x21be437870e90eb) (w 0x21ba5b3c54f1679 0x1bb4431c86310ca 0x2da629f8b3c90cb 0x1b623dbc7b70705)))))) (q (q (q (q (q (w 0x2dae2e985bd1332 0x10c2504ca090de5 0x1fec3eb4b6d80fa 0x2dc60ba85a096df) (w 0xc745b9c74110ed 0x1eac3c64b758e1e 0x1c3c16c88770f1b 0x2dde0b58b3c8f57)) (q (w 0x2de621880230855 0x16625bdc33f0631 0x2de41da4b7d89a2 0x13ec2cc4b7f8856) (w 0x2e0e20c85989703 0x1a5c3da87f11099 0x1b6422382b70706 0x174c2de4b858da6))) (q (q (w 0x1fdc51984be970f 0x1ec63d883828fef 0x18425c4c69b0df9 0x2dfa5c5c1d507a6) (w 0x2e3e1c58b8d87d2 0x16f2587c3ed161d 0x1ed41c14b918c92 0x2e4e0b083788f6b)) (q (w 0x178a439c8730e1d 0x2e562de85c30372 0x19524edc9db0705 0x1fec3f44b978ba2) (w 0x2e6609885368fd3 0x29ea5b9cb730e1d 0x1f5c3fd8655101a 0x183402e83fa8faf)))) (q (q (q (w 0x2dcc18c4a7b8c1e 0x1c3c59f851e96e7 0x167c24d85a0967f 0x2e762e886569737) (w 0x7ea5cfca210df9 0x19525d0c31f042a 0x2f45414ba38bca 0x1ace25086b29507)) (q (w 0x24ea4c7c719131d 0x15ec5ac493b8742 0x279e1b089e696b3 0x278a4cdc7191335) (w 0x23944ef49e386c6 0x29263918a4893bf 0x2d725b4c57b16d1 0xe145344b5d8af6))) (q (q (w 0x29ce38b8a7294d3 0x2399c7330001 0x1ca400047358e6a 0x1cb639680008e53) (w 0x602000c72f0001 0x1d6c0c0472f8eb2 0x1d6e3ae81808eb3 0x6023aec75f0301)) (q (w 0x1ebc1c141818ec2 0xe0e3d983828ebf 0x1c3a2c3c7ef0b0d 0x1fec3ab470f90ee) (w 0x1d8642e87fe8eaf 0x1d3a3a3c85d0e8d 0x21743b2474f90ba 0x1dae42e876a8ecb))))) (q (q (q (q (w 0x1ca23d7c85f108d 0x217c3ac472990be 0x1d7e42f875e8eb3 0x1cb23d9c8511091) (w 0x21443ad472d90a2 0x1ec642887b08eb7 0x1d72000c82d0001 0x20b41c1475d905a)) (q (w 0x1d563f887548707 0x1cca3e6c7f10f99 0x1fc43da47338fe2 0x161e3f885868f6b) (w 0x1cd23c1c79d0f05 0x7244f247358f3a 0x1fbe24b8b4c8f3b 0x2da23f8c71713cd))) (q (q (w 0x13543da47fb8e2a 0x17d432e47ff89ba 0x190c10f8183105b 0x2dea424cb17108f) (w 0x185c58b4851823a 0x1bbc1b786d490bb 0x2a3451d88530ca2 0x217e439886f1322)) (q (w 0xde243bc5390b3d 0xf6c5a049e58672 0x2d0620c865a93cf 0x26925a6c3bf1349) (w 0x7fa5b4c5d90bb6 0x32456c4b7b80b2 0x26443cf4ba5800e 0x1e063998780974f)))) (q (q (q (w 0x2c5a5d4c3e716fd 0x15c1ff4bab8c6e 0x2ebe219842b175b 0x195432e821f0c85) (w 0x1c0411186409763 0x2ed61a387369767 0x167a5dbc3d30861 0x2eee2b78bb982e6)) (q (w 0xdf25dec05503fd 0x260c36c4bbf974e 0x93c2e88bc186fa 0x26925e1c65b0caa) (w 0x17945ab4bc583b6 0x17a410d82768bcb 0x18dc32a865b0e06 0x2f262298530978f))) (q (q (w 0xde25e5ca3b0de1 0x287428f4bcd8f52 0x2f465d38378979f 0x28ec1278aa50de5) (w 0x2f2e5e5886e97a7 0x147433585fb0dd9 0xed421945fb9476 0xffc5eac0570006)) (q (w 0x147a5eccb7f17af 0x214637888510cce 0x1c025edc4970e01 0x8643224bdd86aa) (w 0x2f86306861517bf 0x1b5a5f1c0210011 0x1ed440a485790ae 0x2f9639a8816902b))))))) (q (q (q (q (q (q (w 0x2f9e31387b51051 0x2fa63ac88130bc1 0x12f43008a470fa9 0x11741ed83930b4e) (w 0x263c5488b5097d7 0x22548c6870b4e 0x14ac4dd8bed96f2 0xf601e810e8a57)) (q (w 0x188e31286231349 0x1bf2312cbb30df9 0xf4c2964bb38d46 0x2f861f98be097df) (w 0x21462a2811d10a1 0x1c0a5f8c3930b79 0xb2c3574bf38596 0x2fde54f87e497eb))) (q (q (w 0x2fd637e8bf50e05 0x29225fcc4130c19 0x276c2334bfb82ce 0x276e0df85e088cf) (w 0x2ff62b985750715 0x2ffe32d821b0e05 0x2cb2600c7371055 0x300e5fa8b2d8936)) (q (w 0x1bb2602c16b06f1 0x8443134c078c32 0x189a604c6ed0de2 0x1b0c58b4627904e) (w 0x30361c38bf49817 0x109a607c3c70ca9 0xe561ca84c1001a 0x1a5a608c5af0c19)))) (q (q (q (w 0x304e36986d9056e 0x11a260ac2fd0301 0x11a625e84c10166 0x1b5a60bc41507f9) (w 0x11924edc6d313b6 0x1196336866b0172 0x306631783ed0c19 0x180260dc4170145)) (q (w 0x205a203c411080e 0x1fd42ca4c1d8e6e 0x1ed44148c088feb 0x301e3438c069053) (w 0x3026198835303fd 0x307e38086790655 0x183a3fbc7f70b29 0x4b41954c218ce6))) (q (q (w 0x2fee19c8bfa9847 0xaa2612c7650331 0xcc41968c27857a 0x30ae1e589f29853) (w 0xcb2616c3cb0ca9 0x7e60fc8c2f8252 0x30c607880ed0011 0x30ce29980c908f5)) (q (w 0xe242ac83ed161e 0x30de1e58bb0986b 0x30e613182fd0fe1 0x30ee19d8ba71401) (w 0x1bc261ec3930979 0x32c5d24c3f8d9e 0xbf41318376974b 0x1bc434986910c46))))) (q (q (q (q (w 0x13f42cd4c418de6 0x2a9e2e88aa69887 0x2ec2622c4f90b31 0x1682623c3850bce) (w 0x18dc5fa4c499856 0x31361fe85329897 0x2d2423d80070192 0x29ec2f385b2989f)) (q (w 0xde2628c62d13e6 0xe2a578c99515e2 0x2f7a629c5650ac2 0x2f7e30686150832) (w 0x1db63ad876d03cd 0x1e1262ac6370df9 0x14c4299845307a6 0x315e31786548f0b))) (q (q (w 0xe2a62cc62f0c19 0x13d41c54c5b8bd6 0x14241c544f589fe 0x30cc29645098a22) (w 0x317619d83789867 0x280262fc1270a61 0xd4c3814c618676 0xd3c3804c638c6a)) (q (w 0x1dac0f24c658d4a 0x2a7c33541e58e5e 0x72c32e4c6790e2 0x31ae2e885c098d3) (w 0x1c0a165c2cb0d61 0x442358c63506b2 0x31be1858c6d806e 0x9da638c5d113e5)))) (q (q (q (w 0x16cc3064c738426 0x30f622e8c3c98eb 0x2a7c4384c7790ea 0x31ee139865e98f3) (w 0x14b263ec2230e01 0x28263fc419082a 0x18e437f4c8180ce 0xe2c31b8b889907)) (q (w 0x10aa5c4c46f1472 0xf4c4d94c8587d2 0x214619f88509367 0x2f845ef83891865) (w 0x26bc2498c32990f 0x322e5d4838a9913 0x323621583c516fd 0x30ca647c493135d))) (q (q (w 0x8640fd4c9187ce 0x99c3ac877a9927 0x1dee03e800884cf 0x1efc1f24c958102) (w 0xac434c43e59486 0x10aa3dfc66b0ce2 0xe246484c9787ea 0x28e45d9838a9933)) (q (w 0x321e1f98c869767 0xed4013801d021d 0x327662985329937 0x327e34782850cd9) (w 0x12fc25e80150739 0xe2c3198bf4873b 0x1bb420688289943 0x25d64ba86149053)))))) (q (q (q (q (q (w 0x126c6474ca387ee 0x32961d0842a991f 0x3162653c7ef0e09 0x3242954c5987d2) (w 0x14ae1f989af0a66 0x16524d7c0d50199 0x111c3af498d931a 0x98c39b47bb8f76)) (q (w 0x63c2df4ca984be 0x2b4c3694cab8bb6 0x32be1c685bc995b 0x32c63da884d0d29) (w 0x2c42659c0710865 0x12346584cb58826 0xfdc2184cb78572 0x1bcc65b86ec9973))) (q (q (w 0x11d40978536996f 0x32f620a86549977 0x32fe1c585eb1761 0xe2a5c6c3851719) (w 0x33063168c2b165a 0xeac4da8bad0865 0xe141c485128757 0x330e1cf8bae975b)) (q (w 0x2ec2423c415108d 0x211c58b4cbd997a 0x33161538330908f 0x1b62663c62d0cb5) (w 0xc8429849a99352 0x11bc38086831993 0xa043384ccb8d3a 0x333e3da884c999b)))) (q (q (q (w 0x181a668c5390a55 0x11d462f4cd383c6 0x312e1c48c4a98bf 0x19020d6c1c30359) (w 0x193c1be4cd58712 0x26444c0879f0db2 0xe8c2194cd790e2 0x336e22e84be99b3)) (q (w 0x28b266ec45d0979 0x27841954cdf8d0e 0x2b364c88acc99c3 0x1400f847d099d) (w 0x198463a4ce394ce 0x1cfe39f831a98eb 0x2c6c27d85591865 0x32865108ca099cb))) (q (q (w 0x2eba673c3c5175d 0x33a61c283c51856 0x1e0e14987830f6d 0x16842cf850b1441) (w 0x33b634f86fe99d7 0xb6a677c7410635 0x1b8c37e4cf18f1a 0x2d22679c6370caa)) (q (w 0x11ea67ac38b0926 0x1a443114cf78196 0x105c0364cf98d26 0x33f608e851e99f7) (w 0x7a267fca3d0da9 0xcb2680c72f0ed6 0x123c15a4d0383e6 0x4fc0dd820d081e))))) (q (q (q (q (w 0xbfc481413f8282 0x8360fa83308283 0x1bca15ac6191541 0x177c311440f867e) (w 0xd0c1bc448f8bba 0xadc3784aa185f6 0x1cba682c34306f2 0xe2a683c25104a6)) (q (w 0x1664684c56f0ad6 0x3436206862a9a17 0x6025fdc54117f5 0x25f2687c25104a6) (w 0xaf41984d1187d2 0x25fc4344d13865a 0x3456096832c92ff 0x6b6010823f0359))) (q (q (w 0x92a68bc3d3085d 0x7d41964d1980fe 0x34760e485f49a37 0x93268fc49308f1) (w 0x1c02690cad50362 0x11745294d23857a 0xa41264a5399ba 0x172e33085ca9a4b)) (q (w 0x2162693c3f31911 0x32429648598936 0xcec66f4d298a66 0x124c2984d2b85fe) (w 0x1a0c3644d2d8936 0x285428e4d2f8b62 0x10541fd4a158b2a 0x304a698c6150c1e)))) (q (q (q (w 0x307c2984c13999e 0x307e2b3812d06aa 0xcaa667c2711515 0x104c58e4d33854e) (w 0x1f2258ec4310866 0x4940aa4d359776 0x20c1254d3786aa 0x2dfc35c85f49a73)) (q (w 0x2f0269dc5c5078e 0x6c25e0c2590ba6 0x26642e04d3d8b9a 0x2ec0ad49998db2) (w 0x7240d84d3f82ae 0x350e0d182449a83 0x351619680c70651 0x2cf26a3c7f30b29))) (q (q (w 0x8840364d498e2a 0xe2a6a5c15302aa 0x353e5118d4d8742 0x354633a84970d5d) (w 0xbcc51e8503114d 0x355651c85309aa7 0x355e2bf825b0f09 0x211a6acc3491165)) (q (w 0xa343364d5b986e 0x357e30b86029abb 0xaa2395c72b0cd5 0x1d6c3e04d618582) (w 0x358e135865a8f83 0xd7a6b2cb5112a5 0x28bc1be4d67857a 0x35a60618008945f))))))))) (q (q (q (q (q (q (q (q (w 0x222a6b5c9810da9 0x81c56e4d6d888a 0x35c60f98c289adf 0x28ba6b9c1a7157d) (w 0x3440864a2f85e6 0x354e6a988f89aeb 0x18326bbc4190c89 0x1812649c6151926)) (q (w 0xf2408547738ee6 0x35ee1c685c29af3 0x19aa6bec3f30c29 0x1dac3974d7f8b4e) (w 0x360612d866e8ed7 0xb5a6c1c7790465 0xf4c3034d85851a 0x2b4e56986d49b0f))) (q (q (w 0x1702165c6f90595 0x88c32246f98772 0x362e12d86709b13 0x363612b833b06f5) (w 0x14ca604cc090655 0x363e5cc847b092a 0x10ca6c8c49508f5 0x35526c9cbb1078e)) (q (w 0x2f6e1c3855f17b6 0xd9c141833d062d 0xd9e3438946867b 0x24fa6cac3a11441) (w 0x1c245824d978b4e 0x36661e383b4960b 0x23b26cdc3c50769 0xbfc26f837d1306)))) (q (q (q (w 0x19b26cec70d0e12 0x17ac32a4d9f8b4e 0x183c20a86149b43 0x3696039887c9b47) (w 0x1ddc11c4da791a2 0x28de0c98a368eef 0x2aa6d4c3491179 0x110446b4dab80d2)) (q (w 0x18c43074dad91a2 0x36b66d688dc9b5f 0x16642d081450af1 0x36ce22088d09b63) (w 0x36241964db591ba 0x1c3a6c4cda30c1e 0x36de19d88199032 0x23326dcc7330edd))) (q (q (w 0x35140044a0d941a 0x924122802100a6 0x36f60f58dbb865a 0x924122805317c5) (w 0x36fe220890697c7 0x21c6e0c44511a1 0x149c24a847c9b87 0x69c6e1824c88fb)) (q (w 0x1bfc25086ae9b87 0xb7a6e3c7031b8b 0x9ac43e88dd1b86 0x233c109821b04d2) (w 0xb8c12242df8312 0x233c0c481eb05be 0xf661ec86d485bf 0xb7a6e1c44510f9))))) (q (q (q (q (w 0xc1c1818a7706c2 0x7ac0c442df9346 0x219c2e98d6a9b93 0x26364c686d69ad7) (w 0xca26e5c0cb0a6d 0x2bec170860f0446 0x2bec6984dcd83e2 0x374616183289b9f)) (q (w 0x374e0e581c50489 0xd4c31a8dc518c5 0x37161a98a9c98c7 0x1aba23cc49508f1) (w 0xd408549b7936e 0x31f663e86fc9bab 0x375e12681ed157d 0x183a6ecc6391ac5))) (q (q (w 0xcb26edc1ed0c6a 0x3742560c1eb1582 0x26dc3564dd18576 0x26de2218ae68d5b) (w 0x2b9e29f85411191 0x377646384eb1131 0x16aa6efc62d0cad 0x16826f0c7371006)) (q (w 0x11044484de39632 0x14dc59b83fc9bcb 0x379e5478d5e966f 0x37a656882a90655) (w 0x2b9c45d854f128d 0x2aee55d892495cf 0x1a1c3458b6912b9 0x1c34385898c9bd7)))) (q (q (q (w 0x37be34d86fe9bdb 0x23ea3e9c7d319b5 0x1cc4404df18b4e 0xf741ea845e9be7) (w 0x37d620c864087ab 0x2a26fbc34f0651 0xa6c1934df9806e 0x34c60fa8d309bf7)) (q (w 0x34ba6fec1f50c29 0x35b44a64dff8d7a 0x173c3644d6d923a 0x26dc6f288849c03) (w 0x374c0c448859ada 0xe141c38578936f 0x23be57388ee9adb 0x234a6f2cd6d0b3d))) (q (q (w 0x1af42d84e0389be 0x3246a2868303ea 0x186446d4e059a66 0x1bfc6fa87009c0f) (w 0x11e2704c2c71beb 0x11e634186bf0a4e 0x624293c1a11a31 0x382e0f581f30012)) (q (w 0x383603f807b0011 0x90a705ce0b0492 0x383e13681a100fe 0x384600f80250495) (w 0x9bc709c26b0311 0x88c10f8dbc9c2b 0xacc2058b4c9c2f 0x1bbc376820b0376)))))) (q (q (q (q (q (w 0x14ca5a6c7130ca2 0x386e1fc8e198256 0x194270ec15d0b41 0x388612c8e1f8ba6) (w 0x388e13982750311 0x3452712c0390215 0x2fcc5794e2786aa 0xd3c37f4bf38c5a)) (q (w 0x2a7c3384e298d4a 0x268c140872310e2 0x237c53f82cf08ba 0x1ae435a86e111a6) (w 0x1adc46c865d0d76 0x40428b85770946 0x235a251c13d0b12 0x235445984a31442))) (q (q (w 0x19742f58a3917fa 0x319420c834f0d4a 0x351a251ce290c5a 0x1c8c4c8816b09b6) (w 0x40418489a31136 0xd8c5bb45778b12 0x1b862c481010e46 0x226a6a3cbeb11a1)) (q (w 0x1344370c5090dc2 0x233446985770dca 0x14e435286bb0d72 0x16413881fe8aef) (w 0x2b442d08dd102ee 0x142c2b886e50612 0x194c2bb88d71442 0x38a420c862d0946)))) (q (q (q (w 0x1b92251c6a518ca 0x195432e86f50396 0x28842858e2b8bda 0x195431b86e09c5b) (w 0x235c29c85ed09a2 0x1aec4668e2b1c5a 0xf444058d7a8dc3 0x29fc31b838b10e6)) (q (w 0x235c39189f30caa 0x64c35185990202 0x7344658a450dca 0x17b43c48e150396) (w 0x1aec46686b50dc2 0x2f42522c6b711b2 0x235c0b382f30e46 0x22cc4d1889b0202))) (q (q (w 0xccc1aa85091636 0x1b7437e87010c6e 0x1b8435d88cd148a 0x29fc63c866c948b) (w 0x38ae137865c98f3 0x128e2518a450311 0x7ea522cc7911bd 0x18346ef805d1c2a)) (q (w 0xa34522862d0c1e 0x2be435b88cd11b2 0x1a142f681850d76 0x128c467869b11be) (w 0x128c35d8a0d0e46 0x1eaa522c5890202 0x226c146872301c2 0xbac18588d311be))))) (q (q (q (q (w 0x291437286b90d6a 0x1aec50688cd119e 0x162408084a30bda 0x235c7168598948b) (w 0x2cd45314a45948a 0x15dc12d88d70ce2 0x18dc16c8a7f0f0e 0x226c070828d0c5a)) (q (w 0x234c46f86ff0e02 0xb0c18488cd141a 0x1aec35c86b505d6 0x1adc46c88cf0dca) (w 0x18b437f4a638d4a 0x19c41998a7f18f3 0x1f943a08a9f0632 0x117408e8cfd0fd6))) (q (q (w 0x28e45fe88d51166 0x362a3f2c8df0a72 0x1c8c253886f08a6 0x29fc16486370716) (w 0x1f9457987010dfa 0x235a3f2c8df0afa 0x237c14687e514b2 0x1ad44668a0d11a6)) (q (w 0x298c2f586bb0d72 0x62435286b711b2 0x1f9625188cf148a 0x1bec32a47eb8dbe) (w 0x15dc58d88d6948b 0x291435286ff0c6e 0x15dc37081888aef 0x28ba2bbc7eb0fca)))) (q (q (q (w 0x232c0b681930e46 0x388c70a80e110fa 0x19744668a0d049e 0x235c35b86bb11b2) (w 0x142458d88d31136 0x1b7437e863709ea 0x15dc3f587e50946 0x1b8635286fc8dbb)) (q (w 0x38414682f30f55 0x1ad439188cd11be 0x235c08083610d76 0x142458d88d31136) (w 0x1b74370863709ea 0x128c46787e50aee 0x59c17f8bd08947 0xccc1ab83611166))) (q (q (w 0x15de38d88cf0e02 0x1c6c26f836116ed 0x233c44d85770a72 0x1b760b08bd08aef) (w 0xd8452b82ff0672 0x233c47085711166 0x295c17f86dc8dc3 0xccc1ab83611166)) (q (w 0x15dc46b86e10e02 0x234c44d88e1119e 0x22cc0b08b548aef 0x214c5bb88d70ae2) (w 0x234c26f89910f3e 0x238452b87010a72 0x38140ff46dd869e 0xca41958059026a))))))) (q (q (q (q (q (q (w 0x1b7444d46e1853a 0x235236ec4a30aee 0x1a0c46f47e587b6 0x1b0453f88d88fd7) (w 0x1fcc54786030d8a 0x14e426f816b0b2a 0x2362506c70b11b6 0xe343628baf1a8e)) (q (w 0x235437088df14a6 0x283446b8b350ae2 0xca419581d5022a 0x236c36e89a30532) (w 0x14e430b862d0c6e 0x15dc1a787010dfe 0x128c47088d309be 0x5dc2d045779136))) (q (q (w 0x2c642b8865d04e2 0x1640ff86370e02 0x1bfc31683290656 0x1b861ed85208dbb) (w 0xdf2506c6c71345 0x1ff43d48a2f907e 0xd3c38085390b2a 0x297c17f816b09d6)) (q (w 0x226c25188e111ae 0x15dc36e8577141a 0x4b42984577869e 0x1cae39585bc8dbb) (w 0x17da3fec3570e01 0x77c30145f78796 0x291629f88d4941b 0x4ea529c84f0d2d)))) (q (q (q (w 0x1aec4704a5980b6 0x285e3918a1694c7 0x5ac39182f3177d 0x169c4d3887299fb) (w 0x239e47388ea934f 0x2382475c2df0219 0x234a6a3c89b09be 0x88c32d4d8b8d8e)) (q (w 0x136426f88a69c5b 0x22bc26d89509c5f 0x13ac4514e2f9c5e 0x13ac44d4e31925a) (w 0x38bc71889369c67 0x38d66e088dc9c63 0x91271bc44511b9 0x110446e4e3980aa))) (q (q (w 0x38f60cf81889c77 0x234a71fc44311a1 0x1b1c4708e4189b2 0x38e41254e438d76) (w 0x39163e485a09c73 0x92a723c6bd11bd 0x364a724c1cf0392 0xffc2184d93870a)) (q (w 0x9041984e4b870a 0x21f40b688d69c9b 0x3946028806e9c9f 0x3912729c55d0b3d) (w 0x35c0894e558ade 0x396634282ce9caf 0x395a72dc6a90715 0x44a72ec5090612))))) (q (q (q (q (w 0x397e2fa83cb079e 0x11f2165c4a10595 0x14467d447d8192 0x34f60148d3c99f7) (w 0x162a630c71718c1 0x1c4c574458b8e22 0x336e2c08cda95d3 0x2a8261ec5831879)) (q (w 0x61c6314aa18e22 0x388638c8e2098c7 0x29a2602c7231809 0x1ae46054a698712) (w 0x31de2c18c769817 0x36325fdc36117f5 0x126c58e4d8d86ca 0x215e3858856963b))) (q (q (w 0x2cea4d5c7191355 0x160c40f4b3b8e22 0xe562c28394903f 0x2aca5d4c3851751) (w 0x1c5c6824ab38e2e 0x332e2af8cca9a0b 0x30ea47ac36511e9 0xd846db4c3b86c2)) (q (w 0x33f61b18cfc9b6f 0x33926f5c6891bd5 0xd945e04ce58a0a 0x2dde3918b769783) (w 0x2f0a42fc71110bd 0x1c745aa4bc38e3a 0x16062c08cdc96ab 0x301a153c2a71c09)))) (q (q (q (w 0x15ec5fd4c078e32 0x337638b8d8c97f7 0x279a6b8c0071ae1 0xe1462849e78b06) (w 0x30ee38b8c3a98a3 0x2faa6c6c7171b6d 0x1c845e04beb8b0a 0x36de19c886a9783)) (q (w 0x4ca702c2190c81 0x2aca730c003000a 0x2692731c9170692 0x169c2df4e658422) (w 0x39a61f984309ccf 0x171e01485c71a81 0x39ae4948443112d 0x39b643d8443116d))) (q (q (w 0x174737c2190401 0x38e47374e718c16 0xe143214e6f848a 0x24a41c9895c9ce7) (w 0x39ce73985f49ceb 0x10c273bce4b0769 0x38d443e4e7980ba 0x39ee22189269c6b)) (q (w 0x237a73eccb50b3d 0x20c2194e7f8d82 0x183402e81fa9d03 0x1d9c0cc4e838c1e) (w 0xfcc6b980089d0b 0x226b9c43107ea 0x3a260438e87810a 0x1912745c087159d)))))) (q (q (q (q (q (w 0x258a746c60f1b46 0x24e2747c9550ba6 0x181a748c9350d0e 0xe1c1d94e9387b6) (w 0x3a5e1f98b789d2b 0x43a74cc4c90855 0x35606a80cd0926 0x196a74dc1f51b75)) (q (w 0x34ec2154e9d8c72 0x3a8606081349d3f 0x235a751cb4f0cb5 0x91271fc87d1c7e) (w 0x106c0374ea583da 0x3aa604180a49d4f 0x22a755c1250655 0x67c1744ead80a6))) (q (q (w 0x3ac6060832a9d5f 0xba25bdcb7b0655 0x3ace00280c1035e 0x1c0a75aca8b0b31) (w 0x11743354eb78c72 0x3aee2f7865c9d73 0x1ab631c86ad1905 0x183a641c55b0e05)) (q (w 0xa640c44ebd83ea 0x25ac34389669d7f 0x19b456286509d83 0x2b1638585a70ba6) (w 0x1e6a761c20703c9 0x2c6c2cc479b8eba 0x37066e0887c9d8b 0xcaa763c39b11bd)))) (q (q (q (w 0x3b2609789790196 0xb3c0f980bb0269 0x4d2765c3290656 0x3b366a2832d00b6) (w 0x2fc2767c5a7170d 0x2fc646988d914fe 0x1b52768c23d0861 0x372c1954ed38ba6)) (q (w 0x6ac2d94dcb825e 0x1d4e00087529dab 0x39a76bc12d0a65 0x3b1a3a4c7290e92) (w 0x2e62763c6c10d76 0x9c41244b9987f2 0xcb41a88ebe9db3 0x1fc1264edb8662))) (q (q (w 0x92c1368ebe9dbb 0x3bc0d3807f05d2 0x3b860d380089dbf 0x7d470b8afb0c1d) (w 0x29da70bc361119e 0x1fc0044ee39c2a 0x3b9e02980089dcb 0x38da774c01f0182)) (q (w 0x3a22775ca7704de 0x233c0fa89c31a8a 0x1aec3574eed86c2 0x19041c484190e02) (w 0x61477588d11dda 0x268c0cf86c10306 0x3a32775ca7704de 0x3bac31f81f515f6))))) (q (q (q (q (w 0x268c0c18361119e 0x2d32775ca7704de 0x1b4c36a866b0906 0x260454f882f10c2) (w 0x174c301881d151e 0x236c30c870b14fe 0x3844004448391be 0x3b1c24188e09ddb)) (q (w 0x235a241c8e30d76 0x15dc46e4eef8886 0x1b5c36c839b0ba6 0xd84467870d0e16) (w 0xb1c47082df05d6 0x195c24188dc8aef 0x2a3c30186170dfe 0xb8446d857710a6))) (q (q (w 0x1b1446c8a7f11be 0x1aec47084df0d82 0x1b1c46982df1136 0x214a778c2c3058e) (w 0x17cc36c865b1bce 0x236c3858ef10ba2 0x1b1446c8a7f05d6 0x1aec47084df0d82)) (q (w 0x1b1c46982df1136 0x2fc44684de78312 0xf1c4298433100a 0x1c2c2e885f50db2) (w 0xe441c14ef191c2 0xa4c5b4877f0b7a 0x19ac33680b908ae 0x1bfc471839b0c42)))) (q (q (q (w 0x181c30186170812 0x214c4028a8f10da 0x379c11e8ef10aee 0x62415682c70586) (w 0x236c0f581d506c6 0x29fc46f82e105d6 0x233c0fa86c511b2 0x137c3608a7706c2)) (q (w 0xb7c44d86bb11c2 0xb864d186c711a6 0x2fc41c6842b11a1 0x195c46e85d316d6) (w 0x181c30183d30c2e 0x236c3858805151e 0xd844678a4d14fe 0x2c0436c457791b2))) (q (q (w 0x72c53b857710a6 0xb8c175870b03a2 0x137c36086c511b2 0xb7c44d86c711a6) (w 0xb860ea82e111c2 0x29da171c1871c11 0xb846e8830f1ba6 0xd8446789a30d76)) (q (w 0x1c2c1ec42df85be 0xf662a288b285c3 0x22ca2bbc4390f6d 0x137c66d46579422) (w 0x2c061a981888eff 0x1aba6f3c5150b31 0x1abe6fa8dc719aa 0x91266ac5291d99)))))))) (q (q (q (q (q (q (q (w 0x1ec6e04ef19c2a 0x9b46e04ef39d12 0x370612682451d12 0x162a77ac6bb1345) (w 0x2f3e3868545179e 0x238c77bc34f1601 0x67c46f845d179e 0x22cc46a86c111a6)) (q (w 0x49409786c705d2 0xcc419981150182 0x3bd447082df1a8a 0xd8446789a30542) (w 0x2f3e22e8bce9df3 0x29da77ccef914ed 0x233c0948ee19dc2 0x3b8277dc9a306c2))) (q (q (w 0x238c5e788d50262 0x4541998ef511c2 0x1b1c46986c111be 0xcc477d88b31346) (w 0x2f3e77c8361119e 0x29dc1a783531c79 0x268c1b088cf179e 0x38f600f8ee6979f)) (q (w 0xba471e824d14ed 0x3be44d182df179e 0x2f3e1b088cf0662 0x67c7788dc111b9) (w 0xa6477c83531d7e 0xd844678bcf1346 0x38f677c8ef29b83 0x38f40048e0f1b85)))) (q (q (q (w 0x2f3c14c8ef111ba 0x23441b088cf1346 0x91271ecef91d12 0x2f3c71e8ebf0436) (w 0x38f61b088cf1346 0x93c46d86191589 0x29bc12189c311b2 0x238477888dd1c7a)) (q (w 0xe6c47182990502 0x2f3c15188df1b82 0x3bd41b088cf1346 0x174c6b188dc94df) (w 0x19b4420880b0b7e 0x236470b822314fe 0x62c0cf81a91d7e 0x23846e0839b14de))) (q (q (w 0xa8c46f82811dea 0xd8446789a3179e 0x2f3e36289a294df 0x36ea537ca6f14ed) (w 0x29bc1b088cf1c2a 0x2a244674dc194ee 0x370453789a306c2 0x23842e988dd1513)) (q (w 0x29bc1944dc19dea 0x371a71ec361119e 0x183a770c6af043e 0x21f2773ce8d043e) (w 0x183c5f1826d1dd6 0x3be44d18e171d7e 0x29bc1b088cf065a 0x1d647424e1794ee))))) (q (q (q (q (w 0x2e1c30e80171d0b 0xbf44058ac50b7e 0xb84420836d05f6 0x385c46d8a7f0cda) (w 0x237471e828106ca 0x16dc2d98dc11512 0x237c77a88e105a2 0x233c4d18a6f1396)) (q (w 0x1b1446c42e186c2 0xb864d182e106db 0x2f8a544c6c311a5 0x2f3c2d98e171dc2) (w 0xcb477c864714ee 0xb841cd83290532 0x29bc77a89cb11be 0xb861b088cf1346))) (q (q (w 0x23747718be314ed 0xca4196829905c2 0xd844678ef914de 0x14dc46a42e19346) (w 0x1abc24149cb87a6 0x7d40f581d511ba 0x1aec1708361119e 0x29be4d186c511b2)) (q (w 0x3b8c125801903a5 0x3afc172800914de 0x268c16f82990542 0x233c17081f303d6) (w 0x3ba41744ac586c2 0x3b8c0cf824b179f 0x7ac4d182df0312 0x37061b088cf05c2)))) (q (q (q (w 0x268c16f8241179d 0x10d44684e1785c2 0x1304303839307a6 0x75438687cf151e) (w 0x33c72c4e3d85c2 0x1d3442980fd0dae 0xbfc26f81691c7a 0x3bc138889b10fa)) (q (w 0xba412580df004e 0x268c16f870b034e 0x233c53b81f511b6 0x1972067c2e106c2) (w 0x2406082e90476 0x268c16f8dc1019e 0xcac70b82e103e6 0x3f653b8361119e))) (q (q (w 0x4bc12d8eb911a9 0x69c2df8009100e 0xb840f989a30316 0x214a6e0c361119e) (w 0xbfc26f86d71c7a 0x2476f80271136 0x92c06f80c104fe 0x37d43428dc105d2)) (q (w 0x29bc24185d3030a 0xcac70b80fd11ba 0x75416f870b158a 0x237c46d81f303d6) (w 0x1b1c46986bb11c2 0x268c36288d914fe 0xd844678a7703ea 0x1a146e040fd85c2)))))) (q (q (q (q (q (w 0x49409782e91d96 0x62406780090182 0xcac70b8e490be6 0x7cc0f589a305be) (w 0xd8446782e114ee 0x33e2e888e111b2 0x201c2bf885d0c05 0x17bc04388d117e2)) (q (w 0x3afc53780091c92 0x174406782990542 0x23644698a7f01fa 0x268c36286bb0d8e) (w 0x236c0f981eb03aa 0xd844678a7703ea 0x22ca067c8df05c2 0x1b5c0b0839b06aa))) (q (q (w 0x38f43cf885306fe 0x226c53f82ff09be 0x3bc46c88e1049e 0x37c708801f004e) (w 0xba446986c50d76 0xb7c38581a70d8e 0x29dc0fa88db1346 0x33c18f833311be)) (q (w 0x3f61b088cf05c2 0x2dac3cf838d1c79 0x3b8c0b088dd06fe 0x1c2c1aa834f1166) (w 0x233c53b81f511b6 0x93c19982e106c2 0x1aec47084df05fe 0x1dfc46a437f9346)))) (q (q (q (w 0x14e442989790f9e 0x238c76388570dae 0xbfc26f837f10af 0x314075824b1136) (w 0x237c38580df05ce 0x3f400480cf0666 0x29dc0fa8a7f03e6 0x23841708361119e)) (q (w 0x1972173c9a30d76 0x23741bfc65b1ce6 0x8ec0c4834f0906 0x7d40f581d5033e) (w 0x16dc1708361119e 0x215a241c9a30d76 0x137c1b088cf0e16 0x215e4d186bb11c2))) (q (q (w 0x181a537c3d30a6d 0x1f3c547877f1396 0x9f23e7c2e103aa 0x214c07f86d9005a) (w 0x6240b087cf0e9a 0x215c1aa834f1166 0x226c11e82ff09be 0x37c06280eb05ce)) (q (w 0x1aec470848305d2 0x7ac4d182df0e16 0xc7c19988df11b6 0x3f400480cf0646) (w 0x29dc0fa8a7f03e6 0xdb41708361119e 0x1b044d186c711a6 0x15473c402d9346))))) (q (q (q (q (w 0x1c44431858a819f 0x29fc2e985be81fb 0x235443a8cda81ff 0xb7e2f4865c84fb) (w 0x2342170c12f17c5 0x165c37242e78726 0xa3416c42cb8596 0x120e6e889b686db)) (q (w 0x109a2cbc34f0655 0x35123a6c9cf0f8e 0x1dcc4ee47cf83d6 0x7023b9c36103be) (w 0x24f20e0c36103be 0x1ce416b48578b4e 0xda42d38193141a 0x121c40a4739851a))) (q (q (w 0xef40de85e30812 0x170c30386710cda 0x77c39c82330b7e 0x291c4058a270b4e) (w 0xb5c3c3825b0f16 0x1ce61b48193051a 0x1e2e0c581d50489 0x92240ac3611b09)) (q (w 0x218e00180210402 0x234243ac11d1165 0x360c38749a38b06 0x240c0c9895a936f) (w 0x2b1620587ac9397 0x2dae1b0871310e5 0x8dc11980451add 0x2dce1b08b7297e3)))) (q (q (q (w 0x1cf612c873d1c41 0xb726b7c25906f5 0x1240f34d838516 0x79e1b083170632) (w 0x6026c2c41b0c89 0x297a6e0c1b7056e 0x1aaa50bca170d4a 0x1c5c50446ab893a)) (q (w 0x1c744b44a098fe2 0x18645064e178e42 0x28c0e682789c7b 0xbd45df4e49814e) (w 0x396624e8514977f 0x29a39fc73f0a41 0x92a739c225043e 0x83c3774eb98342))) (q (q (w 0x3b7e2a387b49d97 0x2ed2602c2ff1809 0x7d47134bb58686 0x3ba6654884e9dc7) (w 0x622775c04503d1 0x3bce1348ef184da 0x3bd62a585470f6d 0xade15b8ee90d29)) (q (w 0x8da774c3f90c29 0x3b7a775c2331dd6 0x1a4c6f04edf8a96 0x17743db4de18d0e) (w 0x8d4007819c9df3 0xa6c195419d8466 0x3bf6009819a9df7 0x119a77fc1250011))))))) (q (q (q (q (q (q (w 0x1b343774467816e 0x1840a84f018ca2 0x1b5437586509e07 0x1cbc3b2819c9e0b) (w 0x2db61fa8b6c833b 0x361a783c0811525 0x20c09c4d8783aa 0x2a1603d8a849e13)) (q (w 0x34a2785ca470c05 0x26ec0044f0d87e6 0x3c460d3824a9e1f 0x30fc59e4f13810e) (w 0x1cdc77a899110c2 0x1e7c55083790876 0x361c2994c3f9322 0xd844c84d878662))) (q (q (w 0x189e3ad86269e2b 0x180a3adc60b0861 0x33bc3874f17954a 0x3c660b8859e99df) (w 0x1842553caa70ddd 0x3c763178f1b87d2 0x3c7e31783ed0c21 0x29aa790c15d1401)) (q (w 0x1682791c13907e6 0xe41c54d359a6a 0xe242ac8c909e4b 0x3c9e43b8ae89923) (w 0x377a794c5e70cb9 0x1bec32d4ddf8bd2 0x3cb606880f69e57 0x3502797c7c90b31)))) (q (q (q (w 0x3aec1c54d418042 0x3cce2b88f189e63 0x21aa79ac1710b39 0x121c34c4f3786c2) (w 0x3ce63b2872e8d33 0x3cd279dc18b05ad 0x156c5354f3d8a1e 0x17ac32e4f3f8202)) (q (w 0x3cde19c8f369e83 0x1c020b2c36102c9 0xa345b9469b8d36 0x3d1638c8ed29e87) (w 0x324a7a3c2591875 0x178a4bac3f312ea 0x3d262df85c3077a 0x196c54584190715))) (q (q (w 0xbdc0c682d69e97 0x3d3e58d85a09e9b 0x20627a8c53f0de1 0x3d3a40cc36103be) (w 0x3d3a7a9c59f0ab2 0x19c27aac59f0ade 0x16a434cc66d0d32 0x1cbc39b8761109e)) (q (w 0x16a4345866c9eaf 0x1c022d4c8010302 0x75c11948019472 0x3d6e34e87009eb3) (w 0x11e27aec49b1e95 0x3cf223cc6830192 0x15c42cf4f3d8ae2 0x3cd27b0c1731ebf))))) (q (q (q (q (w 0x3b7c6874f358ae2 0x3d96138865a9ec7 0x13c63af87db09e1 0x1f6e109821f0c21) (w 0x196c32e863b18b5 0x316e03380a68c77 0x3d9e16382c30dfd 0x180a7b4c5a70ce1)) (q (w 0x912686c3131a1a 0x67c7b5ce390402 0x14e419987069edb 0x3dc607580089edf) (w 0x18aa7b9c1cf13e5 0x3dd617e8c019802 0x2e8a7bbc24f198d 0x1a946fa4f798c72))) (q (q (w 0x21bc2bf86069ef7 0x205c7a44f7d8b4e 0x3d2c2d04f7f8e6e 0x3d527a5c59f1736) (w 0x17bc1c54f8182e6 0x31466288a209f07 0x2d527c2cce917ad 0x208c40e87a91302)) (q (w 0x2c1c2cc4f878c02 0x16727c5cb351f13 0x5d42cf4f8d9636 0x3e461818e569f1f) (w 0x232646286871191 0x26b273dc4d91cf5 0x1e0414b4f9388ba 0x2b0e12b8ac29f2b)))) (q (q (q (w 0x1652617c1f3185d 0x8541af4e7b9cf6 0x1bca7cbc32b0662 0xbb468787b5081a) (w 0x3e6e043824a9f33 0x8bc7cec24b1195 0x3e7e12780710316 0xdf205ac0b51f29)) (q (w 0x3e861788f9584c2 0x2b521a5c79b0695 0xd2445b479b810a 0x2484220895e9f47) (w 0x3e9e1c987709f4b 0xcc27d4c2750f11 0x359e0fa832d1ace 0x93276ec1f51db9))) (q (q (w 0x136444a4fab810e 0x39aa73dce7b0b2a 0x39ec7d6ce6d0a9e 0x249422188929cf7) (w 0x3ec6127886a9f5f 0x3ece4c8879f152d 0x9225e5c53f1795 0x22727dac1eb04d2)) (q (w 0x226a0a0cae30282 0x7c46d7489d81c2 0x9b40cf824a9b5f 0x3ee612c886a9f6f) (w 0x1c0a78dc6331e35 0x3eee5fe838b0c6e 0x3ef60c98393134d 0x19525bdcb7b0651)))))) (q (q (q (q (q (w 0xbd44404fbf8bda 0xde412b8fc1912a 0x182c60b4fc386f6 0x129406e4c1780ba) (w 0x14fc4444fc58176 0x29144714fc7912e 0x230c1a4896a948b 0x3f2e02981349f93)) (q (w 0x343a7e6c7251049 0x15243db4fcf8f6a 0x351409a45498a9a 0xbd45e8454d865a) (w 0x24b25e8c8cd11c2 0xbec7e74fd18e46 0x3f561a480fc9fa7 0x148428e80b70e49))) (q (q (w 0x108603b80750842 0x3ada180c78f0601 0x73c13b478f86b2 0x11a61dc84689d6f) (w 0x3f5e4918cc71241 0x3f664618cc71181 0x148262dc27318b5 0x14f443787e3080a)) (q (w 0x3f7603380a29fb7 0x55a7efc1ef0659 0x1f40514fe180ce 0x1409a4fe380c2) (w 0x27347e44fe58006 0x3afc2cb4fe786f2 0x1540514fe98312 0x3fae5da8ef480ab)))) (q (q (q (w 0x3f827f6c06902a5 0x34fc52c4fe186b2 0x3adc32a4a59883a 0x3640a94eb78cb6) (w 0x35c08445618ac2 0x31b61838c6c9fdf 0x4327f8c33910f5 0x10ec77a4ff381ae)) (q (w 0x32c61e08cb09feb 0x3aea755c2a11d55 0xab46874ff784ea 0x4241e68bfc9ff3) (w 0x1c847dc4ffb821a 0x7c431882269f73 0x29640ab4ffd80ce 0x59c0b6887a94b3))) (q (q (w 0x3ffe0778f7090f7 0x1c8c17a84d90db1 0xd441a68188a003 0x248430c8922a007) (w 0x23cc17a8926a00b 0x36de0b38db691e7 0x19c2803c5670e05 0x36da804c28d08ba)) (q (w 0x1c40534db78e46 0x14fc49f500b849e 0x8840a9500d92ca 0x388c32d435d86ba) (w 0x404610d8e9ca01f 0x117a809c6371745 0x117e21d89e7086e 0x1d2229ac4530a69))))) (q (q (q (q (w 0x1d2626084bd0166 0xe5430381e108bd 0x28cc26c83db0a7e 0x1f14437857f10e2) (w 0x84c0c4439590e6 0x399a80ac1cf08bf 0x30f44aa50178326 0x2d9c73650199242)) (q (w 0x77c4af4e6d9cd6 0xfe4004501b9222 0x5ae0b5889aa03b 0x249a80fc3570311) (w 0x1104810c8a109d6 0x13ac43c497b92f6 0x16548108443112a 0x21e605e80da8887))) (q (q (w 0x408645884eb12dd 0x408e2c488ef1679 0x39ae2ca853f1cd5 0x409645884db1271) (w 0x1652813c65b1b69 0x25ee4cb858912f6 0x24e449b8e910de1 0x40a61f98c92926f)) (q (w 0x102c4c084911825 0x21c42e989ab0896 0x18b47414c13967a 0xcac5ed8cf6a057) (w 0x2f6e09685670dba 0x29a67bc07d0865 0x2cec4b3502d80c2 0x77c4b2502f92d6)))) (q (q (q (w 0x40bc4b45031922e 0x30366068b16a05f 0x6ba819c2c10555 0x186470f50358052) (w 0x224644b888f1122 0x259c4af8ec11b3d 0x43c54182e8a06f 0xf1c1e583cf16b6)) (q (w 0x2a0e5d88849070e 0x2d6e1f98cb91925 0x1e12649c441123d 0x186443247858b4e) (w 0xfb45ef8c32a073 0x1aec6e3503b8712 0x40842a78ddca07b 0x226426d88b89bbb))) (q (q (w 0x18fe739863e9133 0x3612739c2251d4d 0xb347e24225844a 0xc661b08318859b) (w 0xc7218dc3610635 0xd8418b431d86c2 0x27761b089dc862f 0x3ac2171c2c305c5)) (q (w 0x1c844e64d858186 0x1e4638a8790939b 0x2a5a70fc7191c3d 0xd8c7d04a9786ca) (w 0x3ac61398ffc9d4f 0x3aca356c1870d59 0xd8439f4eb3818e 0x34d60b78d348e7f)))))))))) (q (q (q (q (q (q (w 0x28da561c3651585 0xd845ba4a3786d2 0x1cf6390873c96eb 0x2f2a5dfc363177d) (w 0xd846774bcb8e2a 0x1f4e2bd87d299df 0x2f6a2c2c5851f79 0x33541964bdb86aa)) (q (w 0x21461b0885099ab 0x39ea3a6c5830e99 0x3a246b9457d8afa 0x10862c184209ae7) (w 0x31025e8c02d17a1 0xd841b64c418e42 0x27361b289cc86db 0x3d4273dc3691e99))) (q (q (w 0xd447584f4d8e2a 0x160e2c186e09d63 0x2b0a370c33b1411 0xd9439e4a098e3a) (w 0x2b0e38e8bbe8e7b 0x2f2a31dc2730c75 0xda42c2457b8af6 0x2efe60c903a8b0b)) (q (w 0x6225e5c7171f31 0x40dc4ab4dcd9b9a 0xe246264f5192d2 0x313659b847b092a) (w 0x25a44998ec11645 0x387c4a04b239156 0x3e8610c81889f33 0x396a7dec6891349)))) (q (q (q (w 0x3f1651c87011896 0x7fa7fec18b05d1 0x18644a550218426 0x40ee1048316a06f) (w 0x17ee3f1825b0bf5 0x188422b828716d1 0x2834633866d0c3e 0x21cc52386870b4e)) (q (w 0x236222bc871153e 0x156c7c542e785ce 0x16845cd85149f17 0x3e3c2ac8e44a07f) (w 0x336c1c9893ca083 0x300c2ce50438982 0x339c81f50458ab6 0x3a32673cb290b42))) (q (q (w 0x47449e50478446 0x20cc4c75049917e 0x67c52648339c3e 0x412e1508008949b) (w 0x4136471868711bd 0x2322827c8d91356 0x232637986ef0a9e 0x32e243dc87b11ad)) (q (w 0x2d9c45a5051810a 0x24e2829c9171216 0xdfa82ac95309b2 0x3fc46c4e2d9c5a) (w 0x169c4b240ff91ba 0x41667688610a0af 0x25125a6c6231699 0x26aa7ccc93d1f32))))) (q (q (q (q (w 0x237447088d9005a 0x277e4ef88daa0b7 0x226c459815f10f9 0x2fb66948bec82bf) (w 0x1a1438186171065 0x242e6df890aa0bb 0x23526dfc68b16d1 0x113c448505f90ea)) (q (w 0x41860cf8e389123 0x2f02831c0670155 0x291459e506585fe 0x41a612c8232a0cf) (w 0x21aa73bce770865 0x3bd476f8bb51a1e 0x13646c5506b967a 0x3cc26088d2a0db))) (q (q (w 0xb4827506f81be 0x14fc3fa8f4ca09f 0x41b482788dc8feb 0x32e603e8cb8a09f) (w 0x413a816c07b2059 0xd4c7f4504f8d82 0x3aac0045071865a 0x3fa2755c355185e)) (q (w 0x1aba7f4d07103de 0xa8c00481f903de 0xcb419582a10532 0x185c38241ef86aa) (w 0x14e419990719c42 0x2cf4435882f0d0a 0x41ce12c89911356 0xe2a83ac3331f71)))) (q (q (q (w 0x234a83bc39f1446 0xcaa13ec8df04fa 0x14e48385079a096 0x26ac59e882f0d0a) (w 0x236483a88cb1322 0x41c6827802d1196 0x41c283ac12f0011 0x7bc4595071a0da)) (q (w 0x195c8388167209e 0x7be46e907102ce 0x226a32bca751f71 0x23647198bc105fe) (w 0x114c29c87f6a0f7 0x232a3fbc5370a66 0xbec732507ba0f6 0x38842238e6585fa))) (q (q (w 0x3ee43cf882f139a 0x1384273907d9322 0x2ff47f0507fa0e6 0x42060518e490072) (w 0x267c03e816f00c2 0x2fec45f8441123e 0x24f483688cb04b2 0x232c83d907f121a)) (q (w 0x2fee82781ef005a 0x41ce465906d20e5 0x14e42b38a751491 0x14cc1fa8c929493) (w 0x41cc83682591492 0xb4465904f17f6 0x1f48404a4983de 0x393c4598db300c2)))))) (q (q (w 0x5742c4816702d6 0x552524d04f1492 0xe45fe8fe1203e 0x1a244d54a75806e) (w 0x112c83e84e11826 0x3440b7810897f7 0x3f860688a749827 0x393c45980eb1826)) (q (w 0x26a4175800902d6 0x164c2e9815d0b12 0x2924838816711b2 0x1c12524c02d209e) (w 0x392410d803917fa 0x387c30b80a70146 0x382c991105e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,63),(29,954875282531164297),(30,4381495706021261461097490666356870),(42,6309507128873035325576),(90,34456525915544701768908806),(103,13892935819),(106,527418073891008798754985894024),(126,37783396492988639789695036),(127,108207790160633555424583718),(128,1835103),(155,119859250954395),(156,14362984543),(159,47189460052423139313180927008348282906),(160,136351656902713),(166,121508719665298),(175,85772108693537),(178,11585073225236054728730),(181,10201341985),(192,222104838832168),(206,50180425800181033961131493015947657256),(214,100067437764751),(224,32644945066126123295170586),(242,17531343052985563827470346),(243,777516413555760094553181634604),(247,337599989490861756961207972374465143906398),(252,1058449279075721355),(262,1058448728716075162),(274,138554573168781),(298,299616552599009877521965965362),(301,3416435),(307,33851841631294956146851856),(317,131953275027600),(318,599228873367076026324141719574),(330,34456378341592113233592338),(339,9003105586046356021395),(346,316950433158366410535554383914),(347,36272091640024608841080881),(357,616567288136508743590943850657),(358,134700644655253),(367,132506654736553),(368,8080516174183870578843),(369,1139542662825058485),(371,126457662332999),(384,118479157797546218477649944),(395,1414163272303001642),(396,1414163272303001626),(397,1414163272302936090),(398,1414162721943142426),(414,11585118260682304167978),(421,37478951172067865624117276),(430,5111711970866114490478215791067284),(435,9298140864396686942298),(438,11437499272096421175318),(447,623996742093032377854448730280),(449,220457719136328),(458,1427417853996164247030028582616605058375598127),(461,138555109056627),(462,6937391252185562137352696987500616),(469,8634116677871190270156),(490,27506272503543844001349638),(492,85770296336475),(498,32039633624114613744893962),(515,1630361895557636173),(519,114852675792881974466011165),(528,117580801518802893049028623),(535,113813011087375),(545,58491062362195244701993486051009331232),(552,3542153207406987378704),(555,1427417853996326528592196686810974967432699951),(559,98967926169768),(562,916177787583101432530488442964),(563,34457559077345613054541851),(564,6937420966373282454330931436748873),(572,9003105606939358675099),(574,133055739748507),(577,842274846889312426),(580,1761382),(583,37783396483989687744757812),(593,139104932995244),(601,1761334),(604,91277847263391892178780174),(632,36271058496239748084465688),(634,136903762043084),(644,136903761952921),(659,792729753027223687),(661,129207382008015),(666,990912328102002771),(676,1837521980522823709),(678,8043627195683057139850),(682,29017651170518961222123548),(688,66196547657538609962229900),(699,1837530776011923528),(701,4612208489316584243260),(702,58491143595836943550005854831098126368),(703,3416427),(704,12618090910408166268998),(705,12765628834750780792858),(706,316947410622438421332469669935),(707,14942295097501807198286),(709,14020088512500852293692),(715,1139513522210095258),(724,8195009592078595304595239553302568),(739,128106460790951),(741,124807925784691),(754,9298280541963685781725),(763,1117024664621359272),(765,69288605738238080202272175032671887442),(785,37783101318056363772248104),(786,9335151511563212128460),(787,33853944816841031007174696),(797,1121528812594897041),(799,76171182140358783877128334),(811,4665414769686774747520169641631776),(844,921139219441970303187357696050),(845,1139547611231649980),(853,1135043461982863577),(854,9335169527061702738093),(855,626472622208523650349258932396),(856,1139539913106366621),(857,136355885326525),(878,990912328639144093),(880,4612172457768638677040),(892,1612345848116092966),(898,104090417624479693073039837844914126183901860251625904155876900912),(903,237503102304318),(911,136355549806721),(914,213856219643910),(915,120410415939723),(916,216055242899462),(917,35063091988392191936053318),(918,218254266155014),(919,213308745809960),(920,1761400),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,2434173912501107104681488659439663),(925,139104060407989),(926,36574175493948579256852512),(927,232760536037143348928926007322),(928,3547451),(929,2596457946921700691196017059119164),(931,3186967),(932,6936816843775835016753970621267974),(934,38688983890914605919617038),(935,3186971),(937,155582103371782),(938,3318043),(939,3514653),(940,216057524879400),(941,1067482318196007054),(942,220455571390504),(943,216059672625224),(944,3187043),(945,990912328437547147),(946,3186983),(949,164380478373928),(950,32038452888361113923944458),(952,13208332681418425950255),(953,32644945066125572801159182),(954,1117021357562339383),(955,38689094494803009225408526),(956,3547439),(957,932325396946477190),(958,3186995),(959,103367622207080622914215958),(960,168776242905094),(961,207996898847108949220239237138),(962,7505387898412236316570225952514151),(964,136905372336297),(965,96768767647783),(966,3547447),(967,1139543211641249949),(968,14020088509751603503133),(969,3416379),(970,1103514963975757970),(971,123157785616442),(972,129207784136843),(973,932341341543014539),(974,136355079839911),(978,35063092006408789468790858),(980,3547457),(981,38689094494807957900247062),(982,3099395317538511470598),(983,3219829),(984,218258695880776),(985,3252597),(986,222656742391880),(987,224306009833544),(988,1630414672786972770),(989,1472739207067369544),(990,1761394),(991,921139219441970303187357958226),(992,181972664418344),(994,3481935),(995,3514703),(996,123709622419609),(997,3187027),(998,3318099),(999,846779546028318867),(1001,2596433184796295188168745448374294),(1003,12655551931824233791558),(1005,129206173704365),(1008,13873055053439984148568),(1009,3416411),(1010,119853948723275),(1011,264948790558054204299589271594),(1012,3514715),(1013,1099002567986659442),(1014,1139543212648317130),(1015,136355885244595),(1016,1441220604195176496),(1018,2596457949339663019896917323120672),(1019,36391713812676230963383885471431262230),(1020,3514721),(1021,4612122917624927993888),(1022,1139544860908757149),(1023,1824024375511933004),(1024,1139544860841803964),(1026,3383655),(1028,3449191),(1029,3481959),(1032,7651115062),(1034,11437499272096421175334),(1036,38689574254271261716135983),(1037,264948790594866604011866636302),(1039,32342381650910976496230442),(1044,7707632599820903830494030546501704),(1046,9150670554527394300072),(1049,36574286196933771584536624),(1050,139104597278781),(1051,134702725243050),(1053,15237533085669964701778),(1054,132506990731465),(1055,16175136817),(1059,76171477306278366437531848),(1060,76171477306278366437540040),(1064,63145348290971402350547985950191345693),(1067,8486484121854260568154),(1068,1013431426891849928),(1070,1117025214175707245),(1071,309521584107542002496432750654),(1073,70729023428980979902242951),(1074,38690238436163497690366014),(1077,4722789855323505426464),(1078,3383667),(1079,228707009282110),(1080,230906032537662),(1081,233105055793214),(1082,85768014356507),(1083,15100805213),(1084,954862089062776981),(1085,123155772473377),(1087,131953073455153),(1090,131956429406352),(1096,500937519657846347408922769385158903341104),(1100,7895909108658951888924),(1102,83568722632727),(1124,63143441566213756027896193010398666812),(1138,12483674175),(1139,9150593984535890436142),(1141,7969714099905612644415),(1142,113643491664804369251631160),(1143,1135030266030686301),(1145,1117005969499996217),(1146,38687840053155602192662542),(1152,113810661818503),(1157,1008919578711826490),(1179,7707939646129764596837884078243900),(1181,8892371093803075444872),(1208,1117005965339533409),(1209,139100838338653),(1210,8670987648569691291822),(1211,9150621011627119288416),(1212,990912328639144083),(1213,41210936157714508550445179092798521376),(1214,113813010899089),(1215,14056995479007600705568),(1216,3449209),(1217,3088705),(1218,316949224343213726457192120352),(1219,11806425166162566578193),(1220,119311441690777),(1221,1837521979918901324),(1222,2596448045819348736855267885908000),(1223,13872496542763753201752),(1224,227057741840446),(1225,3088695),(1226,38690090862203211029659704),(1227,194072393007166),(1228,316949223900487379383126261798),(1229,36574286196931022469922886),(1230,3383611),(1231,1080990364070625377),(1232,16107307105),(1233,13825204315),(1234,3099395317540793450536),(1235,316947410622438425180156444710),(1236,38690090808160015501213752),(1237,36574286196931022201487422),(1238,13651153631026661179442),(1239,64383048328715367900954771),(1240,1058449279075893423),(1241,13892149319),(1242,127008023109834),(1243,38689094494803559316799526),(1244,13392912720395093475376),(1245,13892804747),(1246,120960977592459),(1247,129206509478030),(1248,37480722275684918531293224),(1249,1058448728514674830),(1250,91277699689437103546294314),(1251,91277699838055891182370830),(1252,113812742398087),(1253,9150620988537844391975),(1254,1441214006924009504),(1255,235304079048766),(1256,1080949679992578107),(1257,13892698183),(1258,113811198713927),(1259,129204092354606),(1260,13892116495),(1261,7627077366491404415415201427030088),(1262,11142315338119512449038),(1263,11142887365099632590862),(1264,1094477525801844870),(1265,1396182408629731366),(1266,96718788214908819870056477),(1267,38689574245281106435366974),(1268,1135043461982617785),(1269,316949224232551299505336025136),(1270,309521583996834513706558095408),(1271,139104596893867),(1272,2629947),(1273,139104396075240),(1274,16174096433),(1275,123708548317337),(1276,136904298463385),(1277,1139513522008596634),(1278,1053944579265749130),(1279,55314591967526261657600136),(1280,11806492700915725107232),(1281,2892097),(1282,1835137),(1283,3449143),(1284,11806461172968749006865),(1285,14630510679),(1286,13355929156955920621615),(1287,120407060603014),(1288,102814874558598),(1289,3383643),(1290,2596388618048186549767876863672352),(1291,134705208270977),(1292,123159933100122),(1293,707150362641645626),(1294,3121499),(1295,139103321718937),(1296,139103322218696),(1297,1139531116141191322),(1298,139103322202272),(1299,3481903),(1300,130303873360014),(1301,3383607),(1302,36574286084318489246892064),(1303,96722957944719348435714080),(1304,29017503578551973036228632),(1305,3449175),(1306,963870386218524806),(1307,38689426680315922522431502),(1308,139103053766856),(1309,3416445),(1310,1117015865104793657),(1311,36269877760486248263516184),(1312,34456525915544702910005266),(1313,213310893555784),(1314,138553095626845),(1315,3481963),(1316,2765619113909058361098835766775004576892067934),(1317,842269349062525062),(1318,8670811988390934077609),(1319,1062978718233223343),(1320,1094504467595583658),(1321,15053101674829869383732),(1322,16912490617),(1323,2031745),(1324,4787193425973100968219013121548428),(1325,968390482010407054),(1326,136353804197974),(1327,16644833409),(1328,139104395829424),(1329,1499256),(1330,113812742463627),(1331,932353986194964614),(1332,1013423729370775712),(1333,14631485535),(1334,990912328639307915),(1335,120410617364555),(1336,138548934582331),(1337,4612109390880442679325),(1338,626446022704158281875932192905),(1339,1425471),(1340,13208413754460270542886),(1341,8707921672962785788108),(1342,128650578813027),(1343,133056611278947),(1344,8634085096041432768608),(1345,188591443217919386051426318667589183393253653885403280),(1346,842269899086766219),(1347,932347939015483531),(1348,1892438),(1349,132505715417264),(1350,3481969),(1351,3383659),(1352,309521584070648513799190675530),(1353,127007485706375),(1354,16174678121),(1355,11806492698715896414225),(1356,972895730300797011),(1357,972895727079022663),(1358,8929070911221921120426),(1359,3449203),(1360,11806479223652149010464),(1361,3039553),(1362,16174678125),(1363,940907274131351233756438274108),(1364,132503567728809),(1365,118211392684167),(1366,129207784038539),(1367,833263249520951440),(1368,64987400504012844940984455),(1369,37783211921947516931080224),(1370,255044362147287244147764895758),(1371,16107962512),(1372,309521584070567438007828676663),(1373,9298248997517256466510),(1374,309517654766519300482801418300),(1375,8633913992245169733770),(1376,842269349196808334),(1377,544987235649716256),(1378,3431472739662302363654),(1379,15200693611577592905760),(1380,139103322202328),(1381,7969898772231695442056),(1382,316949224232528776009641082936),(1383,113809588076679),(1384,102816753819802),(1385,14056995511447220715576),(1386,96218677321870),(1387,1058466323049865370),(1388,8633918497494601515146),(1389,17833685210871661313736710),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1392,113643749955256794804297784),(1393,136349642858551),(1394,986402131606552718),(1395,1135026963334570077),(1396,14020088508102268911676),(1397,93469629595694),(1398,1139543212648317098),(1399,7416487435123968778406),(1400,53174251825758666165099982740351549472),(1401,1139544862318485724),(1402,16643465271),(1403,7933045819780329840787),(1404,2040035),(1405,1859767),(1406,1139531116342493384),(1407,986406529451647123),(1408,1139514622124392616),(1409,118211393175753),(1410,113643491624267574021652505),(1411,1117027414004408500),(1412,131951059410991),(1413,102816283836459),(1414,15101239507),(1415,1058469622188753101),(1416,121510599164104),(1417,113813010833543),(1418,1080963428250878096),(1419,1117025214578606280),(1420,123709622509772),(1421,136904298930380),(1422,121510599188622),(1423,123709823836364),(1424,123709890977992),(1425,62478827583202574600462077227852234808),(1426,930969599781064652067789275161),(1427,1914089222441615402),(1428,9150598488137598763160),(1429,1094477526070542490),(1430,139104060383445),(1431,990912329109119178),(1432,569517102945257209550647640198),(1433,129207314800838),(1434,1139544861244612796),(1435,8634062630277010899082),(1436,851278746333962378),(1437,37783396492988639521259576),(1438,38689205319407381657403424),(1439,38689094629935189986885658),(1440,132505983885488),(1441,4612122917624525439038),(1442,1859799),(1443,27506161805062804009533446),(1444,8634067138824709456076),(1445,11806479191216153165853),(1446,4237642504136466491769222900821201007961079848),(1447,1135037413930541228),(1448,13356005721448725102666),(1449,136905372786864),(1450,931027632500050764523706253337),(1451,1135039612953886941),(1452,12765709902292852490266),(1453,71032730817082911062605966),(1454,316941969902793790644325449754),(1455,1139539913509298381),(1456,102815746965565),(1457,66797874337091978355261472),(1458,1035925232752582790),(1459,316950432568012044583183843357),(1460,36573880323514957748928556),(1461,1909594969065898043),(1462,120410415964299),(1463,3514711),(1464,123709554892945),(1465,4722789854223926706202),(1466,4722789853673566847002),(1467,3579091739248066805785),(1468,13893189767),(1469,8633923006042299809964),(1470,15101296729),(1471,1035945575932575944),(1472,136904298954967),(1473,130307229155533),(1474,511805950012342414503751356691611927609416),(1475,13208413754460270772294),(1476,76473745663681217957617864),(1477,129758143275051),(1478,1058472370632253645),(1479,8671005660219757420744),(1480,13208377723464228552774),(1481,96718788214909369625845785),(1482,891425031574052344718489616454),(1483,16175169641),(1484,1058466323049701515),(1485,15101239456),(1486,132506990280809),(1487,1139544861982859464),(1488,851278747542053002),(1489,136905372827879),(1490,1053958323832209555),(1491,176480206962750),(1492,1035948325181448397),(1493,9335169526511208865992),(1494,1117015867454570701),(1495,1053962173465329862),(1496,1135039612953886924),(1497,9335174027361318961352),(1498,224858516987944),(1499,13892698187),(1500,123709823361169),(1501,123708816728209),(1502,1053937981860438159),(1503,76171255918323485374070989),(1504,36574175471422334782791712),(1505,72846488039968136269070368),(1506,264944558653512676857186967592),(1507,76473450461721297264427152),(1508,120960977158227),(1509,63140865328790317749057100495425249327),(1510,15975456862673662574624),(1511,6789226075724600008847),(1512,9150404786067171934240),(1513,126039408601998097421664305),(1514,8486466158039729242251),(1515,579425459663930110101102878920),(1516,70730646931632093518201032),(1517,9335142492817742848157),(1518,1139544860908806301),(1519,9298240006267967611082),(1520,76171182131347190535807180),(1521,792729753094414482),(1522,198463056855046),(1523,33853944816845430664527916),(1524,33853797224871843798024232),(1525,284758853980834210783664201807),(1526,990912328437940362),(1527,120960977616971),(1528,50179614501320403205255507223513284614),(1529,1139543212648267957),(1530,9335169527061367455956),(1531,3039579),(1532,1062978719844114637),(1533,21270163250965152235525802252648701984),(1534,139103053611165),(1535,1139543212715376813),(1536,37480832969660159670714408),(1537,9335169527061367455961),(1538,11806461196059500052505),(1539,114852565094406983399596124),(1540,76473192009122789901680778),(1541,132506990600392),(1542,76473708765689472052150492),(1543,132506990485703),(1544,1094504467595583690),(1545,55616380669045303061651592),(1546,1819520773736792108),(1547,130305953980587),(1548,1085496717980950733),(1549,7564079388915934544008),(1550,198465338834984),(1551,1139544311085883549),(1552,1103515515208163498),(1553,986391685037965469),(1554,14351810109017361276934),(1555,1089975025887764626),(1556,8929066404872709161106),(1557,1139543212648243401),(1558,132506990616777),(1559,846779546028187787),(1560,118207768879242),(1561,8929215044004330766538),(1562,8929282601297611768013),(1563,9298244509317235048649),(1564,11806479223655571611689),(1565,563001634427633696),(1566,103367400792108542938767439),(1567,174245343505366383425907031824926954029088),(1568,7708107968796173888456230609338428),(1569,1013430876867133593),(1570,123709823836361),(1571,1135039612953878729),(1572,9335137998014946812064),(1573,9335169527061703000269),(1574,599233709255209296722970951818),(1575,599233709292125307270466224332),(1576,626470808782878217314353496270),(1577,121510733349021),(1578,1139544862318362829),(1579,132506923630797),(1580,1085496717980852429),(1581,8892109854235006476430),(1582,96718788498637245863362592),(1583,1094495670428213395),(1584,1441220604195110944),(1585,9335169527061300076717),(1586,1139547609687875765),(1587,38689906390261073732845630),(1588,132506721919145),(1589,1612416766616059942),(1590,65288746528717261354746001),(1591,75263602025646816876478609),(1592,139104396075113),(1593,797232803033186448),(1594,1062978720112394355),(1595,316947410474810426097557692478),(1596,1139544862318485692),(1597,1085497268139040913),(1598,139104597278893),(1599,130306826453197),(1600,53199119357155448965939336),(1601,1139540463198101692),(1602,129206509478086),(1603,623994928667413969166757707983),(1604,599234011523580212577161568458),(1605,8486488679886760829128),(1606,1035947225669820618),(1607,1058466323519676623),(1608,8929237562002467578061),(1609,1035941171577012321),(1610,113809252556943),(1611,120410416398475),(1612,8929215044004330725581),(1613,569517707961641409315949715604),(1614,986399382491603098),(1615,13651153627726985224245),(1616,76473708765686172778922184),(1617,129207784562827),(1618,127007486197961),(1619,76473708738656327737770163),(1620,224857711607857),(1621,13208413748962376736809),(1622,14056995511447220715608),(1623,1612398074985767010),(1624,36272091640020210794725428),(1625,13893156879),(1626,121510599155912),(1627,63140926257734053179022696360545189960),(1628,129206508986507),(1629,1094495119531794579),(1630,1135039612953886923),(1631,9298280541963685626060),(1632,1139543212648243404),(1633,8634058129426230116553),(1634,1094477525197996179),(1635,139104396075184),(1636,8117553796212002873523),(1637,9335147000265996673211),(1638,1666430276136091730),(1639,1085486820698218641),(1640,129207314800733),(1641,13355924648406880313355),(1642,8154375214670621786268),(1643,316949224232488240312714985504),(1644,113812943519879),(1645,12618090910408166268950),(1646,11806479189566281744401),(1647,309521584070535899066608844832),(1648,8965964399367460831366),(1649,40213568972642385775932990387867746447),(1650,9187568543526937108682),(1651,614088989948012807706387939480),(1652,9335137988668561154249),(1653,139104932864160),(1654,1139544312226742453),(1655,4722789854223926640666),(1656,15975159621799385546774),(1657,9335174030110165246157),(1658,70730278001255868154872008),(1659,113812742217867),(1660,37783396502006285545832488),(1661,111611974123661),(1662,436900844592824345),(1663,7626800096939074717809861051875424),(1664,32038674276311596202786826),(1665,846779546028163211),(1666,114859759342597480827494432),(1667,213308745850927),(1668,123709890822301),(1669,123709555277981),(1670,60487216347533177735584826015986638892),(1671,222104838873135),(1672,1058459725644292241),(1673,102816485294234),(1674,986391685037899933),(1675,113812741644303),(1676,792729752825897095),(1677,1058449279075868826),(1678,1117020816129196199),(1679,981904030141407378),(1680,8486322025257252274310),(1681,1139544860908757171),(1682,896312544523829383),(1683,73148683047312037668110543),(1684,120960977551507),(1685,309521584070535899066541539353),(1686,120411087610010),(1687,614092012594657280801826586802),(1688,71032730812578761746538634),(1689,1094478076094660755),(1690,123705595469969),(1691,76472675500278829288685715),(1692,932341891634348177),(1693,1049452526188421288),(1694,109413622153383),(1695,8117414157133615882380),(1696,1049465169229701263),(1697,1040428282691272873),(1698,103366643761299),(1699,136349643120727),(1700,37782510954696409776373792),(1701,544755278406032920444406988938),(1702,1040448076048335047),(1703,76473081472792229632860314),(1704,136355885244596),(1705,8265118744350733107257),(1706,1139531116342476954),(1707,1032518465439651539981880352866),(1708,10470006845),(1709,623996742093032377857200455883),(1710,13651113095330338922551),(1711,1630433364417462314),(1712,1103514961828012178),(1713,132506990272685),(1714,896344759033901351275193958474),(1715,76170997447705630625464474),(1716,98416425255046),(1717,115154907229775632706363448),(1718,1135028616763613340),(1719,96718788444594050401951776),(1720,8929066404873044705419),(1721,8080606251674513039506),(1722,65288783381671362860073107),(1723,1135039063399309484),(1724,65289410746611903719719060),(1725,1612398074918617126),(1726,1058470171944542378),(1727,13651113095330943262802),(1728,1878064824006098994),(1729,93694038682141518159069203),(1730,103366643605651),(1731,896335087443210298913547182178),(1732,76171182131347188388020378),(1733,1499222),(1734,563001634427650090),(1735,599229175598864247485581377675),(1736,1089992620221554834),(1737,9298244509316563935374),(1738,9335092956520846581959),(1739,8634058074443668545626),(1740,1049465171377447046),(1741,1035947225669755014),(1742,299615645461923308780518637593),(1743,13651113095330943262770),(1744,136905372827849),(1745,129207784546474),(1746,79170139185167),(1747,113259361722383),(1748,1008892086827352125),(1749,7563957791726800871560),(1750,16107962574),(1751,1085496717980688557),(1752,76170628652458287556034715),(1753,13825351777),(1754,16107815009),(1755,3579091722753446117405),(1756,164378196393990),(1757,846779546095444138),(1758,846779546095444141),(1759,299616854830509825973505589292),(1760,1819518574713471015),(1761,9664602191),(1762,76473487157030168680571050),(1763,9335169527061367193780),(1764,842272098110234792),(1765,986399381686542483),(1766,8670811989490915508392),(1767,8670951612624236003466),(1768,102816753819818),(1769,101716571013289),(1770,65289410570967669760229511),(1771,6862977020473640075402),(1772,139104395583661),(1773,1139539913509036205),(1774,76171476923427309207920729),(1775,9335137998015349260457),(1776,37783396502000237560561704),(1777,123709488201888),(1778,9298172442926029996188),(1779,74961702841849758124408984),(1780,73146948904731627220058258),(1781,623991297499098549949783703596),(1782,299616551934913580619765579808),(1783,1139547611231781052),(1784,8486321992267675230262),(1785,6715263404610951700495),(1786,9335151511563211866284),(1787,1139513522210095274),(1788,6494015110253986848910),(1789,6936818044362321772691),(1790,1058470170803527855),(1791,614092012926716688527107997874),(1792,614091408057942482793086238886),(1793,117655865073689),(1794,1080994218401956011),(1795,128651249983597),(1796,76473413581726355199271084),(1797,6899893028269067485329),(1798,96217066512527),(1799,788223404620783751),(1800,96768768532615),(1801,1085466478122492072),(1802,132503232192687),(1803,16644964481),(1804,990912328102027403),(1805,1058466873409249419),(1806,15101263905),(1807,13577348635934797389872),(1808,13577348635934797389871),(1809,132503232192657),(1810,65289410570967669760229521),(1811,1139531114798727325),(1812,1139547610761617589),(1813,132506721837225),(1814,623996742093032377855321178280),(1815,1117015863091470423),(1816,1117015867252736089),(1817,83571004678233),(1818,16107815056),(1819,16106774545),(1820,96768768655499),(1821,16106922063),(1822,109412398870107956040917039),(1823,15034073232),(1824,117655865139289),(1825,12281716825),(1826,123708749643929),(1827,1892466),(1828,72541969418522507976229004),(1829,8634058125027780444298),(1830,6899884020519520125071),(1831,15033565217),(1832,918845935957803149),(1833,123709756276893),(1834,1013431422931935385),(1835,65288783476248604570755208),(1836,9150688561780017922200),(1837,1139545409590984885),(1838,75263159357832243644145800),(1839,614088687900872197106937569428),(1840,102265051635847),(1841,5111627768877078357285844914798621),(1842,36574027811894756190429241),(1843,13208386729564038815782),(1844,129207314800782),(1845,58491143491831240866600528985042124832),(1846,41874860429884020549925411667864698912),(1847,8744810635517526139046),(1848,130305752514731),(1849,130302598029450),(1850,9298194954321929101383),(1851,579425459663930110096941596806),(1852,113810930253963),(1853,11437526291494759424041),(1854,1013429226794713248),(1855,1499250),(1856,113812742463633),(1857,8707921672960638042284),(1858,16322417233370934451429382),(1859,932341339932188806),(1860,113811198722191),(1861,113811198763143),(1862,9298240006267967209642),(1863,9150639029324163661929),(1864,9298249001915302977622),(1865,13355924648408021327914),(1866,1035945026109628550),(1867,129207314800775),(1868,119311441715402),(1869,1058449279075877039),(1870,139104395591853),(1871,128106997825704),(1872,981870491076845706),(1873,9298244509317503254700),(1874,1058442681200779430),(1875,11806492698165737947153),(1876,7637744776267170939016),(1877,9334894775044410679430),(1878,927826745054322822),(1879,6789226075725204103318),(1880,8892389092256384262289),(1881,69520023853914703256576147),(1882,1085491220020011184),(1883,1085497264246718608),(1884,792729753027199111),(1885,132504641470633),(1886,1062978719843836079),(1887,842273747646120104),(1888,9298249016208954138736),(1889,18438258805648117498970122),(1890,136904298954956),(1891,16912932981),(1892,990912327162749075),(1893,114852675792886370364956717),(1894,8043694750228364476572),(1895,108203325485551235583762502),(1896,932356185419800747),(1897,113643749955257346237980728),(1898,1089995916138832007),(1899,990912328102273181),(1900,1085463728873414798),(1901,6899906535768945041562),(1902,8670811983992216232071),(1903,1824026575072108616),(1904,626472622208523650349258932401),(1905,9335110967618539217053),(1906,788210208870621322),(1907,9298240006267967250602),(1908,1058470171944239243),(1909,6126025544605040431963892701560870),(1910,792729751819272330),(1911,15033032721),(1912,810745251451207825),(1913,98967926202513),(1914,1837537373954220104),(1915,139100906021032),(1916,15053088161831360036940),(1917,846779546430816403),(1918,10847144907794660253719),(1919,842259452384067718),(1920,63145794043468081231188187460934246448),(1921,56825417187140972093513867),(1922,62481180045575623294736281731837919280),(1923,127007485730951),(1924,963866537256673375),(1925,1914089222441812010),(1926,1058466873409659027),(1927,113809856544902),(1928,824255500577259655),(1929,932345739992227975),(1930,227057741840443),(1931,13356528173640116355114),(1932,123709823361177),(1933,1139539912234213546),(1934,1085496716705767594),(1935,1085496717511073962),(1936,11806641357086890876976),(1937,129206979223647),(1938,954875281457422473),(1939,114856254618867608335507516),(1940,132506654941360),(1941,1139543211708489904),(1942,64684246671374755394920582),(1943,123709823746201),(1944,1085484072120484009),(1945,139103321694361),(1946,1139534415279661209),(1947,4722789853673432547357),(1948,162181455118376),(1949,11437733460926311882802),(1950,1139547610023174297),(1951,139103053725791),(1952,136905372541104),(1953,38689869402176441069002778),(1954,13872496542763753201720),(1955,4612194976866287083552),(1956,891425031574052344718489354278),(1957,132506252083360),(1958,14020088509750865256508),(1959,136904298823840),(1960,7505115550093248009750285254524978),(1961,136904298946720),(1962,136904298463389),(1963,61479310120983581885907971940762877992),(1964,91276187042908412123127846),(1965,1139544311153205436),(1966,132505983983792),(1967,139103321718941),(1968,139103321694353),(1969,37782510950181812616699951),(1970,132506990272657),(1971,139104060121269),(1972,13651108587333000773682),(1973,8633913992795529773222),(1974,70729023460506727251017897),(1975,1139544861981777981),(1976,824242854582894726),(1977,1139543212647915689),(1978,307045703881379257363108102188),(1979,139104396075057),(1980,1139547611097522349),(1981,76473745650166568704188588),(1982,316947410622438425180424880170),(1983,7261399777570449922909246547361830),(1984,136904298438801),(1985,1085495617529675945),(1986,42041724006837904197098694317402849483),(1987,40045447812010023390623511917357170713),(1988,9150688575524651630772),(1989,76473708765680674817933492),(1990,1121520017038999712),(1991,123709823328401),(1992,65288746582760457151651976),(1993,111830250545370408986271794),(1994,96718788214907169595981841),(1995,9298001285247925452954),(1996,911198831170329092483483123760),(1997,932341891634348167),(1998,96768164479022),(1999,3288653839),(2000,130304208887976),(2001,927827293534535741),(2002,1080992567254663265),(2003,108202661326189092844003375),(2004,136905372278929),(2005,932341341542989959),(2006,9298086840444423774301),(2007,1089984369185931361),(2008,6530723914526692442144),(2009,38689094494807957363228689),(2010,842269349196734606),(2011,824254950418817166),(2012,4169387533112218869792),(2013,9335137985368885264541),(2014,299616854830379204539733868584),(2015,136905372827817),(2016,1116992772810154000),(2017,6490985146439458115533167367938080),(2018,626472622208528145703354466485),(2019,9298140877039728304144),(2020,1135039057962598461),(2021,981870491076804751),(2022,200662080110598),(2023,3099395317540793491503),(2024,123159664664662),(2025,36573105438660073663897647),(2026,37783396492988639789695005),(2027,9334980339584811745358),(2028,9334845220600874352668),(2029,38689205319406831163392026),(2030,6383294111765278867592),(2031,846779545893945483),(2032,626446022704158281875865084041),(2033,7637672708777528352904),(2034,119857237680263),(2035,6490995067489639504845258354974752),(2036,9334894775043940892811),(2037,4612122918723365871656),(2038,66498483964537087903039633),(2039,55617266144289887205113992),(2040,702640710801121296),(2041,65288783476248604570755222),(2042,1837537373954220111),(2043,132504641413265),(2044,222113495916591),(2045,626464459819058608748285313172),(2046,828762948696719399),(2047,100615582834826),(2048,13872496536165609562167),(2049,103916399558813),(2050,8855491110951476633678),(2051,1139540462795194525),(2052,111829881506892948957519927),(2053,720655664367935503),(2054,9298212975316300472413),(2055,132506990313617),(2056,139104395698349),(2057,1139547611097522381),(2058,128105185681579),(2059,108203104088588605979025455),(2060,6937163509908092047330395982331991),(2061,8855491099955487432747),(2062,1058466322579603590),(2063,1139514621117661341),(2064,1053939631262097546),(2065,5111707009130179140988817608523808),(2066,9298122867041077305433),(2067,129756197945441),(2068,71032730817082911062605962),(2069,76473450479738993033724076),(2070,6494042131852019507339),(2071,5111781311528573523746344162279480),(2072,9298212957725321977899),(2073,1103514962096447634),(2074,1035937327380496551),(2075,8634085101539662078048),(2076,316950433269073898224575283262),(2077,11585046203638290464813),(2078,9335142502161846821044),(2079,9150598488137263218840),(2080,1013430323420274833),(2081,6937153602757642903437406078885910),(2082,76473708765686722534793376),(2083,76171182140359338062487722),(2084,8486484144393913065499),(2085,842273747645841542),(2086,138554706436213),(2087,76171182108805546321387614),(2088,129206509232267),(2089,41875225587536915414561189000697561120),(2090,9298167937122211668057),(2091,9298212923639857995875),(2092,8707921662516351344815),(2093,9150666050922129113176),(2094,5132056286840979053167358778212400),(2095,119857236893723),(2096,824255500577480843),(2097,6494033124652764766344),(2098,36574175471422334178689049),(2099,623987670979804039555632840736),(2100,11142342361366476963878),(2101,174245343018581123484384245525169987452960),(2102,100613434908761),(2103,103369909774515534557806662),(2106,986391133134340230),(2107,76472638732920062094139546),(2108,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c3da8c151399 0x1e7c19b83350a76 0x26447dc8b3d1fb6 0x243408a893d182b) (w 0xb44658a4917f6 0x3f6e0f7904f0dce 0x2fec7ed812b0cad 0xb446581ef1492)) (q (w 0x3f6e836904f0dce 0x232c5fd8c151219 0x49c32b4c158dce 0x248368c15127a) (w 0x292408a86e717f6 0xb4465904f03de 0x1a1438246579fb6 0x393c09b88d920b6))) (q (q (w 0x232c12c858902d6 0xb40f7865702ba 0x2924029804f209e 0x4dc09588b2826f) (w 0x292432b859302ce 0x147c24383e4826f 0x49c46a43e58a42 0x77c1f280091166)) (q (w 0x112c3f48cef03ba 0xdc42c88441088e 0x233c82d8acd139e 0x4542c9813711b2) (w 0x292432b81671196 0x4de46e802d03de 0x1cdc43582111c3d 0xbec24887b71952)))) (q (q (q (w 0x20bc56689ab05fa 0x7dc77441ef9322 0x111c22581ee87cb 0x3aba0f7d06d167a) (w 0xd4c1bc818905d6 0x41e47b885970666 0x164e00488a30542 0x236232bc16f02a1)) (q (w 0xcc20f7c02d03de 0x22ca382c1f50542 0x2fee7558a4982ce 0xafc0ae8f031491) (w 0x9f260ac2ab057a 0x328c468427d89b2 0x62c2e0839301fe 0x14c22e0c5b305d2))) (q (q (w 0x9f42298eab8ace 0x30542e080df097e 0x136452485891c9e 0x121c5c24c1591a6) (w 0x37c83784bf0722 0x121e33084d90ba6 0x273c5b786c11829 0xbac2e988711012)) (q (w 0x1b1c46984d9159a 0x2e1600488d917f6 0x304a5fdc35520f1 0x136456682eb14ea) (w 0x393c36380d111a6 0x5ac0758a490b12 0x413c5c288d902ba 0x4de0f78137005a))))) (q (q (q (q (w 0x9f253ac1291491 0x5ac37380df090e 0x273c5b7899110a6 0x121e46984d91356) (w 0xaf415f8ffb02b5 0x1c0ae85c10556 0x1b044698a4902d6 0x136456682eb090e)) (q (w 0x21c440485d311a6 0x292409588d90d8e 0x2922027c04f14ea 0x18d480f44879dfe) (w 0x2ff4596870101fe 0xe4360818b0a26 0x304c174810d006e 0x26ac17586850d8e))) (q (q (w 0x5744388809159a 0x29242c48e4f02d6 0x30405d906d11b2 0x4dc0278009018e) (w 0x13e0f7802d209e 0x237209bc0390145 0x1c9a027c8e1009e 0xd947d941ef810a)) (q (w 0x328c6258bae8b83 0x14e45228581071a 0x23444e78b3d16de 0x234c46f84d918ee) (w 0x16cc01688d911aa 0x29d6363804f0d82 0x1e0a5c2c1d51abd 0x21943368463081a)))) (q (q (q (w 0x415474883430bf6 0x21c454f886f126e 0x17ee49a899110c2 0xcb40c28b851b8d) (w 0x2e162d38fe906aa 0x29260ac07b1db1 0x23bc7ea4d5f806e 0x17ea757c9471176)) (q (w 0x24bc49885fb8b4e 0x2cf426c84e109ce 0x24d2781c58911de 0x23bc7818b3d09b2) (w 0xb4400482a11812 0x1e0a7b8c3110b12 0x319c33883b90d16 0x169c22e84bd015a))) (q (q (w 0x24e44b6895d0012 0x1fec29d853d201a 0x2a7c4e78b6f167a 0x14fc2fd4fb390e2) (w 0x415449789351262 0x3ecc26c84e109ce 0x3ece2c482d10bf7 0x3eca7b4c45d1ed1)) (q (w 0x1b1c1888f7117f6 0xde27b8ca7514ee 0xccc1dc886b1fa6 0x25b483c845d097a) (w 0x1fec29d853d1272 0x1e7c4e78b6f167a 0x14fc4144fb39322 0x139c82a8e911053)))))) (q (q (q (q (q (w 0x16247d984d909c2 0x3ece4c888611196 0x1504435824f1fb1 0x41e41998e41167a) (w 0x3dc42fc8fb317f6 0x1b1c53b804f0c8e 0x1c140044f7194ea 0x17ee2c485fa9f67)) (q (w 0x67c5d782eb1661 0x1ea445b837904de 0x1c3c63b83330312 0x231445f90790b2e) (w 0x150462582a11172 0x376459e85390012 0xb416883110bf6 0x3dc453a804f1f66))) (q (q (w 0x3ecc01685fb17f6 0x3dc4168831114ea 0x13ac5d38592916f 0xb442fd88b709b2) (w 0x3dc47d9802d0622 0x82c1bc459394ea 0x14f44b68deb06fa 0x1fec4d489950f3e)) (q (w 0x164a45bc991167a 0x41aa2c9c6c10d8e 0x2a8436982fd0bb2 0x21c44c086871676) (w 0x3032598c9910f3e 0x2cc44a38c090c5a 0x24ac26c8b3d0a72 0xa8402788e90d8e)))) (q (q (q (w 0x29d4004893d005a 0x1e0a474c5931286 0x151c369866d0bb2 0xba23c1c6871542) (w 0x22940cf830701d6 0x37642cb8b550312 0x2cf42038783128e 0xa84056831105a2)) (q (w 0x21c454f89810b4e 0x21bc2bf89910f3e 0x1b1c4954783927a 0x3ecc49f878309b2) (w 0xb4027894311d2 0x1b042c98a750012 0x1e0e61e88d08b27 0x312c5d788e991b2))) (q (q (w 0x2dbc46f8581071a 0x2cf447189cf0a72 0xb446984d90ff6 0x146c6774a75809e) (w 0x28343038c010422 0x257417d82fd0b4e 0x40c44b688b7201a 0x1fec437857f122e)) (q (w 0x29d228dcb3d0a7a 0x1ac481548b78d8e 0x328c474896d118a 0x14e42a084d90b66) (w 0x273c3fd8b3d16de 0x22dc36388d309b2 0x164e0278593005a 0x269c3c1838d14c9))))) (q (q (q (q (w 0x932358c8db11be 0x1e0c0c58085019e 0x273c5b788df0d62 0x1ac646984d911b2) (w 0x1ac245bc2fd1f29 0x1ac62c9802d0d8e 0x136482889971cd5 0x1fec47148e991a6)) (q (w 0x305436388e8932f 0x164c35881f715da 0x164e02785b3005a 0x1ac646889e711b5) (w 0xe2a2c9c6c10b25 0x1f844f948e99756 0x2cf44c0853915e6 0x9bc83047e190e2))) (q (q (w 0x29962c088de941b 0x1ab253acbaf071a 0x2e9e8158aed042a 0x14fc3fa836b1bd9) (w 0xd8448989170d0e 0xe1420a8b1686d7 0x39a3facbaf0856 0xee4521874716aa)) (q (w 0xb4466d8581002a 0x14f400488df015a 0x1e7c4298b6f0a76 0x13c4c889cf167a) (w 0x164c46984d9005a 0x164e137865a8a7b 0x20a64c888611051 0x14f636086c70a79)))) (q (q (q (w 0x1b4c377820f16d1 0x1a1c19d8c3b1542 0x2184429879f0a8e 0xd8459e840b1322) (w 0x9bc0cf8244981b 0x14f629e88d49bd7 0x343c83587cd08d1 0x30ec2a38aa104a6)) (q (w 0x26443cf84d9167a 0x11a61b089cf16de 0x1f364c8879f15e1 0x2bc602e80071b1d) (w 0x363a681cd0320f1 0x1c163828fb307f2 0x41aa55dcc3f1575 0x214c55d86d30782))) (q (q (w 0xbec435825304a2 0x30fe4c8879f06f2 0x24e46f6ce750979 0xcb41998c3f1cd7) (w 0x273c5b783f500ba 0x14cc2298ba50012 0x232c59e85390a62 0x1747d88248987f)) (q (w 0x3dc60038d8f00ae 0x2c2a553caa70da5 0x258400486050542 0x93c55386870dd2) (w 0x21ac42988610afe 0xf4c59e899110de 0x340c199804f0a66 0x361a585cb630a7a))))))) (q (q (q (q (q (q (w 0xa842d385390afe 0x25b44b28b3d10de 0x3dc4585800912ba 0xb461f8d030666) (w 0x2bc41964b0b8a7a 0xfcc55d4af1a0f2 0x9441298533154e 0x14e44298861049e)) (q (w 0x232c59e899110d6 0x114c1f98dec9577 0x14e45b785310a66 0x2aec49c8b3d139e) (w 0x1c1453b8af10666 0x1b1c29e804f1616 0x1bc47b1886a8e0b 0x2bc47488aa10666))) (q (q (w 0x139c26c858920aa 0x1b1c4c888610f3e 0x1c1429e8a771196 0x14e45e48c669577) (w 0x3a4449880fd0b4e 0x1b1c82a892f126a 0x2aec6818333005a 0x1c1426c853d0b12)) (q (w 0x3ecc0fa8ee88e0b 0x14f42d987051576 0x2aee8258c088e0b 0x169c39b898b1fad) (w 0xa0446c88df0ce2 0x12041fa805d0662 0x22b24c5c45308f6 0x19ba585c8931abe)))) (q (q (q (w 0xe2c1db8b0b1f7a 0x94412b898b08d6 0xccc140886b049e 0x174028832d0662) (w 0xbfc0048fe900ae 0x114c5d282fb05fa 0x14c42998c4b0f9a 0x21c429c840b153e)) (q (w 0x29dc4658647167a 0x1f84027853d0e0a 0x262e382804f14ee 0x11942d38cc71261) (w 0x1b3c17d8d070f96 0x93c3cf8a9f06f2 0xccc435899110e2 0x145c578892f126a))) (q (q (w 0x232c36384e109b2 0x1c1429e898b14ee 0x11c47984465809e 0x2479585311896) (w 0xd3c0c4826f141a 0x1c142328dd91a06 0x22232c04f0a7a 0xe1c423470588e6)) (q (w 0x13c00386c708f6 0x40c47be89648f97 0x2a847b1498b9662 0x2836486895d18c2) (w 0x262c489846912d9 0x234c25e83b9141a 0x273c5b7879f167a 0xf4c3e587051322))))) (q (q (q (q (w 0x14e4298853308a6 0x23944658517167a 0x2492234c53d08ca 0xee450683931662) (w 0x114c1f984bd1cea 0x2dbc29c85310a66 0x26444e78b3d0f3e 0x1c1647288cb11a6)) (q (w 0x14c429984732039 0x2394234870516c6 0x11a6836853d08ca 0x2ed439b8ecb10d5) (w 0xbf436983c11dea 0x2cec429886105f6 0x1c163438991167a 0x1be476f47cb805a))) (q (q (w 0x76c12281810316 0x1b341e9860503aa 0x2a9c29982fd0dd2 0x15fc29c8aa106f2) (w 0x1e7c42988611012 0x21c44378b3d049e 0x258419d8c3b1322 0xb43e5891312b2)) (q (w 0x76c7ba83788df3 0x181c300868b0626 0x114c1e98c670ce2 0x14e420585310a66) (w 0x169c3cf8a9f0afe 0x2644438886f167a 0x25744b6891712ca 0x1be6323802d0df2)))) (q (q (q (w 0x3142388f251825 0xfe41f980091f5e 0x14c429988ad05d6 0x14e44628c0506f2) (w 0x264459e8b670f3e 0x306438289130676 0x1c1637c802d0b66 0xfcc00484731cd5)) (q (w 0x14c4299845307f2 0x273c59e8b6f0a72 0x11a437c802d0e0a 0x41b4027853d08ca) (w 0x11961608d2287f3 0x236a234c35702b1 0x236446f86f98f0a 0x2cf454f857f0a72))) (q (q (w 0xb4438886f0fc2 0xfe436388d309b2 0xfe6360853d009e 0xee2f7803b07a1) (w 0x29dc573906d1679 0x29dc811453d8252 0x3c0a382c009024a 0x2844495893506ca)) (q (w 0x1b1c38284d911ce 0xc441fc858905a2 0x251a29ec3f90a7a 0x146c49e89431662) (w 0x14f447288cb20da 0x39b228dc04f0c8e 0x4a460a8431005a 0xfe402d805300b2)))))) (q (q (q (q (q (w 0x3aba29ec04f0a36 0xb42fd89431436 0x17ee36383110b12 0x14f61fc82d10a7a) (w 0x415445c802d14e5 0x93c36384d90b12 0x1c02c812917c6 0x17ec29e851b07f2)) (q (w 0x242228dc3f905a2 0x265c1b5c36106d6 0x3034484453d8a36 0x14f449e8943128e) (w 0x2228dd06d0a36 0x230229ec12f0262 0x33bc0ef903116ce 0x17ee2c4905314e2))) (q (q (w 0x232c60a89bb1cd9 0x164095802d0bf6 0x1a1c5534059822a 0x6ec102829511c6) (w 0x33bc1bc82af049e 0x21845388b7310d6 0x2644829879f10a6 0x2405681270b12)) (q (w 0x4541688059005a 0x13c28d906d0a7a 0x494811405987f2 0xa562d987990012) (w 0x139c4958e911051 0xa5482a84d909c2 0x191c2c486c7005a 0xfe402c804f0bf2)))) (q (q (q (w 0x16cc1fc879920ea 0xdac833429580b2 0x238a1b5d06d052a 0xabc17e86271192) (w 0x21ac5b98379040a 0x21842058a7119de 0x264459e90530f3e 0x2409385f90b12)) (q (w 0x16cc3cc802d022a 0x16414a836b20da 0x1661fc804f0c8e 0x2cf446a85411165) (w 0x240948295805a 0x49414a436b87f2 0x14f483683f906d6 0xf6c48f429587f2))) (q (q (w 0x117480c87830a46 0xe1453a436b91be 0x2dbc1b587f5076a 0x45446a89cf0fd2) (w 0x13c1fc802d20da 0xba21b5c6c711a6 0x196c11d81891ece 0x2406380c10b26)) (q (w 0x2bb45d387991ac6 0x16cc1fc836b0c5a 0xdae14a804f00b2 0xd6c3da8ff910d5) (w 0x1c041dc86390666 0x1e5424084bd0dfa 0x4ac2968c3308a6 0x14e4469800900b6))))) (q (q (q (q (w 0x2cf420589cf16de 0x197468e8e6e8773 0x1c04199886b049e 0x2d241c38497162e) (w 0xee44658d73189e 0xb459e85391896 0x1641b5804f07f2 0x2d9432e43b9852a)) (q (w 0x31c75982e90392 0x1f3417584978182 0x36dc1078c008a37 0x29fc46d88b30c02) (w 0x1f3417e88cf11b2 0x8046f58189055a 0x34a41e9851b1bb2 0x21bc29c857f0816))) (q (q (w 0x1c093802d167a 0x1b9c1fc86470772 0xa5402c836b009e 0xd6a1dcd06d0d8e) (w 0x245f98703024e 0x1e643068d630a52 0xdac1dc862d174e 0x13c2d98059052a)) (q (w 0x234202cc6c107f2 0x236453f88db072a 0x234214ac8d511c6 0x234a1b5c8db0b06) (w 0xe45ea4295852a 0x33c03e80a300be 0x393c5248061052a 0x232c0ae858902d6)))) (q (q (q (w 0xa5602c800914ee 0x236446f8b8511b5 0x29dc437857f1492 0xa5602c82951576) (w 0x1fd405183c90769 0x31dc468439580fa 0xee646a88d911be 0x393c5248061072a)) (q (w 0x164027815d0b12 0xa5447288d309b2 0x2e9406642958012 0xe6c63343958542) (w 0xed41e28d7887f3 0x34426c83b90fea 0x292453b88d301d6 0x574027829502d6))) (q (q (w 0x31b40c4429580b2 0x3341a684770926 0x3ac75882a120f2 0xcec2bd447781a2) (w 0x237c47188cf0736 0x11dc5d3851b91aa 0x13641dc8cb90012 0x574027829511a6)) (q (w 0x1624727816b0b66 0x1b1c02c8a771492 0x29240948486852b 0xf2405d810a88ef) (w 0x1fd400483b5078a 0x37c28d8ba71376 0x234c13e84d90772 0x11dc0b585b302ba)))))))) (q (q (q (q (q (q (q (w 0x13c14a86c714ee 0x238a13ec6c100b2 0xccc1aa853901fa 0x237c23d8af10dba) (w 0x1842b08a770d8e 0x5ac2c48e4f0012 0x234214aca4902ba 0x121e1c68393192e)) (q (w 0x170c1ba86630dad 0x1d240068195046e 0x136424384c1097a 0x20243bc8d8b0082) (w 0x21c438788531466 0xa5446f88cf1e2a 0x5ac07c82d10012 0x9f453b88cb11b2))) (q (q (w 0x2a2c636404180b2 0x3ac0c4838b04ea 0x3ac45df834d08e2 0xe545fd9079019a) (w 0x393c0ae82a10d8e 0x3ac00385b30b12 0xa56524816b01a2 0x185c5f382031d05)) (q (w 0x1bbc46d85470a96 0xcec2ec845701fa 0x191c1cd88e30da6 0x232c78a886110a6) (w 0x1be21cac4d9119e 0x115e46f8567174e 0x15fc22b83951b15 0x237c438886f153e)))) (q (q (q (w 0x13c2d98041052a 0x9f453b88d91492 0x292450786c100b2 0x3a4a020c05904fa) (w 0x124c1c5427d8b4e 0x23ac3638ccf175a 0x29fc1fc429581d6 0x334229829511be)) (q (w 0x5747d982a117f6 0x3ac46c85891c9e 0x29240b5800901a2 0xee44ea8580852b) (w 0x162472788d31c82 0x21c451986c7005a 0x10446f88d5005a 0x3b621cac6c100b2))) (q (q (w 0x9c481643b98106 0xfe4360829487f3 0x1042c48e4f1492 0xa56027805902ba) (w 0xe6c471833b154d 0x218442982711d56 0x292446788df1e2a 0x13c02085891c9e)) (q (w 0xa5602c8395052a 0xe341c98e8111a1 0x114c23988d3097a 0x244388a33052a) (w 0x292446c815d07f2 0x13c02085891c9e 0x41b402c8395005a 0x11d415280cc852b))))) (q (q (q (q (w 0x2407580d1052a 0x1040ae804f07f2 0x29242c48e4f02d6 0x29245078059072a) (w 0x3ff2020c059072a 0xf9c58d405985d6 0x38f430c89b8852b 0x268c46a42a58e12)) (q (w 0x115e0e5827e872b 0x226a243c2c305d1 0x4040ae81711b3a 0x14f60ae8a248a37) (w 0x11ea2a3d05d0e01 0x2c742d045938926 0xce43d08f208bf7 0x39844598d570b3e))) (q (q (w 0x198e46781010e12 0x134432082230a8d 0x198c28d85a1208a 0x174c15288e31e7e) (w 0x324447088dd04b2 0x169c46781390202 0x226a152c8db11be 0x260426887c916aa)) (q (w 0x20742cc815d0f52 0x181c79f8b9b1046 0x33641e9884711d2 0x77c2d382a516f2) (w 0x234c46788df11b2 0x23843868b5b11b6 0x32443628afb0d76 0x232c09c81010d82)))) (q (q (q (w 0x2de41e9881a854b 0x21f40ef85a704ae 0x236c46788df11b2 0xa9403880812052) (w 0x2bec09c80031196 0x2afa152c6c50d82 0xa940d380871cd2 0x1caa152c1390006)) (q (w 0x226a255c4ab0962 0x5746ce84b19e5e 0xd4c2a3451b8202 0x198e25588328a8f) (w 0x151c32046f98c32 0x146c2d0904509a2 0x96447081011e7e 0x238a28dc8cb11ba))) (q (q (w 0x29fc28d8ec70df2 0x236446f82590ba6 0xa9435d88e111ba 0x1b145d486c111b6) (w 0x146e46988cb0272 0x226c2a3c6171f0d 0x13443e48c0302ba 0x1c3479f85990b3e)) (q (w 0x2de41e986bb11c2 0x19aa37cc1010272 0x201443685bd096e 0x174425586d310a6) (w 0x29fc37c8ec7197a 0x238438488d911be 0x1b1436088db0d76 0x228a37cc13916f2)))))) (q (q (q (q (q (w 0x1f24601815d0a8e 0x3cfc2cc859f09a2 0xf4c35d88e10e1a 0x151e080813916f2) (w 0xd2454182eb1565 0x14e42ae88b902ee 0x7c2d0859902ba 0x3a4466c83cb0102)) (q (w 0x151c4718849197a 0x1be4408892f0b4e 0xb44386851b16f2 0x1b0446d86bb11c2) (w 0x40409c86c51752 0x35441c38d548a37 0x1bf45fa8323069e 0x198a2a3cf3f0e06))) (q (q (w 0x3b1c30c85d314fe 0x1b0446e88d911be 0x174c15a46638d8a 0x204449789330b4e) (w 0x38142a388e30cc6 0x1aec47082d10e12 0x1b145d486c111b6 0x92c1278fab03aa)) (q (w 0x146c04382a5034e 0xd3c7e242b58272 0x336413788490312 0x3eac12581eb056a) (w 0x2ea428d81a7010e 0x4e435d86c10d8a 0xa9609c8e97054a 0xad60d38087157d)))) (q (q (q (w 0x92c12681cb1b91 0x198e09681588a37 0xa9653586c70549 0x1be61c28633173d) (w 0x22d2152c6c70549 0x2aca382c70d1cc6 0xdda382c70514e2 0x1ea441788531e0a)) (q (w 0x220a395c80f100a 0x1d261bc89871fe2 0x237c3c1ca9111b9 0x2a4449a478591b2) (w 0x234c26f87848f97 0x226c47186bb11c2 0x14dc29883d30ab6 0x40406080c501d6))) (q (q (w 0xa940048a6b0d82 0x12dc41d47e191b6 0x12ac4c7899b10a6 0x237c53f839b096f) (w 0x3fa408c8e10ba6 0x201c0658b0500b2 0x237c6ab853110aa 0x5844f240ff8d82)) (q (w 0x49c42d88b30f52 0x1c2417f80ff160a 0x324446784b10e1a 0x174c46d81010272) (w 0x3cfc46e86bb11c2 0x1b0446c8a7f14d6 0x3fe15280090fc2 0xa841988e050a8d))))) (q (q (q (q (w 0x40409c8c91025e 0x234a258c6bb14d6 0x2436084b101fe 0x3b1c25b40ff854a) (w 0x12c62e988df14fe 0x21841c68805170d 0x34a429c8c070856 0xdbc37744b78b4e)) (q (w 0x20bc43086d51c3e 0x2d4440e8a8f1302 0x3a442d384b707a6 0x238c30c84b1126a) (w 0x1aec47085d301fe 0x1b0409c870911b6 0x2446e88d914d6 0x3cfc69440ff854a))) (q (q (w 0x2407f83f3190e 0x29ac36085b3054a 0x4c46c740ff8272 0x204446d44b1800e) (w 0x14cc2ab847a896f 0x26ec2a3c1010a6e 0x1b04535800707ea 0x40207fc13901fe)) (q (w 0x5d444d47e19702 0x3fe36380fe9023 0x1c1240dc55b0c89 0x266a382c70d05fe) (w 0x2c1c59a48299366 0x156c60181870446 0x20cc69386409067 0x404648855b1806)))) (q (q (q (w 0xe2420a8c329077 0x1c3438487489107 0x26ec36085468e93 0x29ac152800907ea) (w 0x34b40e884968a8f 0x197454588e90bea 0x125e2198a670136 0x37ac05f84690311)) (q (w 0x2f6c09382011d56 0x125c784806d02ee 0x1b044198d9b0866 0x167c58d87c91982) (w 0x2ea4152855b0b32 0x1c53580ff0202 0x3c8c6ad44698a8e 0x4045d48b1b191a))) (q (q (w 0x2044044449794d6 0x40a41cd8d930e0a 0x14e40ae85b311be 0x30da382c1010aba) (w 0x167c64688591e46 0x29ac0808ba90b42 0x86466a87049023 0x26c32d837f0446)) (q (w 0x36642f780890856 0x15744718bb11b26 0x125c2cc85570716 0x29ac0808ba91022) (w 0x26c32e470591c2 0x39a459980891b32 0xa9435d86c10e0a 0x11a44088547000e))))))) (q (q (q (q (q (q (w 0x32b2382ca6b01fe 0x29fc19d86f10956 0x234c4678ec711be 0x1aec47088e30e12) (w 0x7ac06981888957 0x12ac1508331019a 0x1494294817701d6 0x36642f78f090856)) (q (w 0xa945d88d930ba2 0x157429c854711b2 0x125c2cc85570716 0x1b045d484691022) (w 0x3fc0808a6b0e0a 0x366411e865c81a7 0x3c8c7348b330c2a 0xa943828afb01a6))) (q (q (w 0x23a2069ca6b01fe 0x14b207fc4f309f2 0x3fa152c42b098a 0x106442440ff89f6) (w 0x11a63fa839f162e 0x32f2069c6c701a5 0x32341f988470796 0x13160fa82768957)) (q (w 0x34e36380d30271 0x233c46f8d2b1135 0x1b1406945478e1a 0x1c16239897881a7) (w 0x14b242cc0d31199 0x21b46bf8453108e 0x238c34386d710a6 0x13e426887091896)))) (q (q (q (w 0x13f444d82f91632 0x4045c088e10b32 0x237c46d88590272 0xbd442c48b991b2) (w 0x23745f78a90918b 0x166445c84d1098e 0x1ae447088df0202 0x236c09c86c311b2)) (q (w 0x300c2638c7e9173 0x166435c81011632 0x4e408088b911c6 0x2c642638b0e9173) (w 0x40409c88b90b32 0x23261f38b189173 0x34c46682f51571 0x40446482a491cb))) (q (q (w 0xa9608085991172 0x161a2a3c15d0a8d 0xab456f818108c2 0xa0415489ad1cf6) (w 0xccc0ea82070652 0x162438486ef0c0a 0x161e34380d30202 0x2424b8f0702ed)) (q (w 0x28ec2c388ac892f 0xbe43c68a8f10da 0x27ac41c882f1062 0x173c58485d10ca2) (w 0xebc04380211196 0x107c3848a931e0e 0x186400585b510b2 0x1f2a2c3c8db11ba))))) (q (q (q (q (w 0x23742c388d9096e 0x242a386dd092e 0x23843e484d10a2e 0x236c4718c911636) (w 0x29b4080859f054a 0x125e29683d31172 0x234c46788e511bd 0x12dc4bc8496896f)) (q (w 0x324458d88e111c6 0x125e15281011172 0x173c2198e4d1749 0xf141e580c90196) (w 0x151c25587848a8f 0x11ec619851507a6 0x134425b84970926 0x324458d88e10f92))) (q (q (w 0x16d447181011172 0x322224bc2a511b6 0x39822a3c8b91e46 0x6247e28357069e) (w 0x842e785e70bd2 0x34c3648a93075e 0x125c41d88330b6a 0x4046488b1b0a8e)) (q (w 0xebe29888b9054a 0x1c043c9833302c9 0x95416c86850f0e 0x237c44d828d05f2) (w 0x25e446988cf113a 0x14c408a83af0012 0x23843e488590e1a 0x2c6c2a38497137a)))) (q (q (q (w 0x22e415281011922 0x10cc0d68e0084ab 0x14541e583c51516 0x125c41d82550926) (w 0x1f2458d85470b6a 0x22e41528c9101a6 0x6b608085990202 0x3b0a12ac3f50961)) (q (w 0x1bbc300804d0326 0x180c14682850b86 0x367c1c686171956 0x23643fa8b170b4e) (w 0x2a3c4368a3b0d86 0x1b5c4298855100a 0x13f427c889b05f2 0x404384859909a2))) (q (q (w 0x1a1c42c839514d6 0x6b446d88df11c2 0xe544148784854b 0x23642d388dd0d0e) (w 0xa943618b7d11be 0x236c4708a6b0202 0xfa458c42a5835a 0x2c5c3178b18875f)) (q (w 0x166427c83af136a 0x4041d78e98892f 0x4042cc839514d6 0x2e040d688e3054a) (w 0xa960d68a6b0202 0xdf22a3c0ff0201 0x7541228587849e 0x232c21583d30c0e)))))) (q (q (q (q (q (w 0x2e1c0c58193071a 0x1ea44028a8f0b7e 0x23b42e9885b10a6 0x23642d3854711ba) (w 0x13440ae88c50d86 0x1c3438485990b3e 0x21641ca88df14d6 0x238446d8101054a)) (q (w 0x29ac0808b81035a 0x13e46504547835a 0x4045c0859909e6 0x6b453582a50a8e) (w 0x1cf2152c6bf035b 0x13ce46e88c502ba 0x4e42a3c9bd17d9 0x1e1644e88d28e7b))) (q (q (w 0x754122818b05b6 0x232c3c68a8f0c0a 0x93c279885b10a6 0x1f2430c89ed11da) (w 0x2ea446283d311ba 0x167c39e88d90956 0x6b4080870d0d7a 0x238446d88590272)) (q (w 0x166426882a511c6 0x2ad446544ab8202 0x13ce43e815d10b2 0x21c0bb8c5f0011) (w 0x10cc04d807109e6 0x231447483c51516 0x23644de88e10b3e 0x4e435e8ba90f92)))) (q (q (q (w 0x12ac2cc81ad054a 0x50c59c44f38202 0x1a7469687011a5e 0x21f234ec6bd08de) (w 0x216c3d4815d130e 0x1e1e46e88c511da 0x1e1c0418bc11195 0x13cc1e288dd0866)) (q (w 0x23645d4869d0716 0x57446286bd137a 0x34c2cc859f09a2 0x4e408084ab035a) (w 0x1cf2255c2a511c2 0x1f8409c8599052a 0x1cf2255c1010956 0xa9625582a51e46))) (q (q (w 0xa940d686bf14d5 0xa964628730835b 0x1bb430b85870cb5 0x216c42a87a91476) (w 0x1c245ab85d10daa 0x238c0d685390e1a 0x23746b58c068957 0x1a1c36188d90956)) (q (w 0x156c47185390e12 0x2c642d0815d11b6 0x1cc408081ad0ab2 0x1bb2255c2a511be) (w 0x1954127861712fe 0x13ce38687090cba 0x161e0ae81ad0a72 0x133c42d80df19e1))))) (q (q (q (q (w 0x161c2e883c70daa 0x216438687090326 0x26c22c3c1010b42 0x1bc414088cf0666) (w 0x1e3451d82d906da 0x133c42d885501be 0x13cc2e883c70daa 0x1c3438485871196)) (q (w 0x57442c81ad0a72 0x161e34381010b42 0x260436a85d109e5 0x183430b86ed10ce) (w 0x14e438485870a4a 0x16840ae85570716 0x238c34385591632 0x13ce0d681010ab6))) (q (q (w 0x2164386819320d1 0x233c19f88b28b0f 0x7542c388cb03ea 0x1bc437686170c1e) (w 0x216c42a87791476 0x13cc46e85d30daa 0x1a1c5a286c311b2 0x237c2ae85390e12)) (q (w 0xa94255855b11c6 0x1afc3988101035a 0x4042ae88b2854b 0xa0479d44ab835a) (w 0x12dc2e883310b9e 0x18140ea88c50daa 0x219c3c68a8f1302 0x1864376886910c2)))) (q (q (q (w 0x311c1e9852911ba 0x2ccc21585b511b6 0x2384364904d0742 0x14e4069870d0e12) (w 0x4e42ad88e310b2 0x6b42ab85590716 0x222069c2a50202 0x185404d84b7847a)) (q (w 0xfcc7348b791946 0xe2c2ad8cbf1e82 0x2c6c2d08af90aae 0x4e40d6855901a6) (w 0x10aa279c101054a 0x19b41e982d31af6 0x2014547886d16a2 0x169c38486ed10c2))) (q (q (w 0xd2455e45878c32 0x1b941e3842b07a6 0x169c17585870d0a 0x914465469d8c32) (w 0x1e1e3d48b4a8e7b 0x5743e5c70d10d2 0x321c46d869d0b42 0x236427988dd15f2)) (q (w 0x238c25588df0d6e 0x14e409c88590ab6 0x156458d85570716 0x34c1528101035a) (w 0x1f861a48ae88d3b 0x2be464388db0d3a 0x12ac06984f311ba 0x4e4080855b11c6))))))))) (q (q (q (q (q (q (q (q (w 0x34e0d68539054a 0x1c24279c3490de5 0x156c25588e30a72 0x238a34ec101035a) (w 0x6b4080855b0f96 0x1f2e47088c50956 0x4042ad834911c5 0x622414c4ab035a)) (q (w 0x21c1358009053e 0x1a143418ab51196 0x26c43e88290de2 0x1f2c34e86170cb6) (w 0x1c4215852507ea 0x364c0ae83c70bde 0x14e4384881116ae 0x4e42ad88e310b2))) (q (q (w 0x6b42ab85590716 0x236447088c50202 0x34c35e85b1054a 0x1ea41a48b928a4b) (w 0x1f24476889b10b6 0x404386870909a2 0x5743e587e08d3b 0x149446e869d0b42)) (q (w 0x238c2ac853911b6 0x12ac08081ad0ab6 0x1af446c88e1118a 0x12dc30a452581a6) (w 0x1b8446744b79946 0x14dc4dd80091976 0x93c04d84b70cf6 0x14e4607865d0c2e)))) (q (q (q (w 0x2384462855b11c6 0x2ccc1e38b791cd2 0x16842ab85590716 0x1af429283f3191a) (w 0xa9409c81ad01a6 0x1e1c40744b78202 0x2f842e985a50b7a 0x16840ae84b711ba)) (q (w 0xfcc5998c8d071a 0x231435e88d90a4a 0x238c2ac870d11c2 0xa9409c81ad0ab6) (w 0x1ad406984ab0202 0x104c1d540d381a6 0x29ac0d68469136a 0x288209cc0d3072a))) (q (q (w 0x4e43fa82a5873e 0x1b0c1ca81ad0202 0x2b4a09cc0d314d6 0x1c243438c070b0e) (w 0x21641ca81ad0a72 0x330a1d5c5d301a6 0xeac4718a210ada 0xe5453581ad0202)) (q (w 0x4e446e80d311b6 0x1b0c46c88df11c2 0x185209cc0d314d6 0x174451743ab9d9a) (w 0x219c3d489810daa 0x185c34386ed10d2 0x1c245108c0b11c6 0x5740d685390e1a))))) (q (q (q (q (w 0x316458c85a1118a 0x4041ca8a6b168a 0x7d475b446981a6 0x233c196860b03e2) (w 0x5240b98ab30676 0x238c6d88d6d0d0e 0x5740d685390e1a 0x40458c85a1118a)) (q (w 0xe545358b03070e 0x26c67141f181a6 0x7c46638aed047a 0x11a41c3839f0866) (w 0x40462c8b190b42 0x29ac5a288df072a 0x21d445d41f181a6 0xc76146831d067e))) (q (q (w 0x64c4e389d914f1 0xc7446781f51196 0x1bb430b860f03aa 0x1d044028a3b0b16) (w 0x216c42988550ef2 0x32d468588c50daa 0x28844718bdf0d0e 0x6b429c81010e12)) (q (w 0x23742e98859072a 0x7d443f431d81a6 0x1ea4467837d1b12 0x1b5442d8ab30676) (w 0x35b46d8868702e6 0x14e4386870911c6 0x5741c38385035a 0x29ac27c85a1118a)))) (q (q (q (w 0x2732234c0d30202 0x37c54c44ab8f52 0x29ac146836d0cde 0x3b3225bc0d310b2) (w 0x14960fa860f0df6 0x12ac46584b7119e 0x216c429878d10da 0x34c46f87090daa)) (q (w 0x6b408085710ba6 0x28ac3cf89cc896f 0x21640c988150b0f 0x1942337c15d11ba) (w 0x1f7c1c18ca9081a 0x5dc07c84ef0fba 0x1c2441c885b11da 0x15c41db8a0b0b12))) (q (q (w 0x12dc3458689035a 0x10ac0ae85d308d2 0x19bc465808311ba 0x40427c85a1118a) (w 0x7c418e839f0866 0x2d1436188d90272 0xe5453588e111be 0x1ea43a4438381a6)) (q (w 0x19bc46580830706 0x1684462815d119e 0xe541cf843309f2 0x174c18e84690ae2) (w 0x7c436188d911ba 0x237c5358b450272 0x6b408080d311c2 0x19942c382d68707)))))) (q (q (q (q (q (w 0x64c255880f0b7e 0x57446e88590e1a 0x12ac29288ca8957 0x11a42b884b70706) (w 0x1684215815d118a 0x40418e84f9073e 0x2d1446f8395035a 0x4e40f888dd0ba6)) (q (w 0x238453586c311b2 0x34c53586bf01a6 0x34e0698a6b0d72 0x4061a486871565) (w 0x28c054821d00dd 0x73c10984c48273 0x6b632d860f0caa 0x2a720f8c1f31a41))) (q (q (w 0xb1406e431d8d6a 0x29ea06ec10b0222 0x34c4c843838c5a 0x1c64388896a872b) (w 0x12ae0698bd088d3 0x12de388871312d1 0x2352262cdc311b9 0x5a444d44ef8d62)) (q (w 0x13e61b08c5c82d3 0x1dda292c0d31875 0x2c5a2c3c0d30326 0x1f6c5a0466f8832) (w 0x28742c1469d8826 0x34c78a46b195d2 0x1bc670388dc8dc3 0x2532234c46912dd)))) (q (q (q (w 0x1c744934709a06e 0x1d2638e89448e1b 0x92a3bbca4911ad 0x9c4794478784e2) (w 0x344076810a8f97 0x1f7617d872e8fb7 0xdda3efc62d162d 0x2e1c46c480584b2)) (q (w 0x204643a8318901f 0x21aa414c14106f9 0x584459483181a6 0x356447148339136) (w 0x21567d189289077 0x35ba42cc4fd0b41 0x12dc234486b86ca 0x12de14e8dc888d3))) (q (q (w 0xcaa436cc2f19c1 0x119a25bc32d096e 0x6ac68c446789c2 0x24848028602915b) (w 0x3bfc43648b99252 0x1c244a9486d985e 0x93c1998dba8e13 0x104c52748c586f2)) (q (w 0x64c47f48e58832 0x34c43848e792ae 0x23ae0698ac290e3 0x23b6459816310f9) (w 0x25ea462c8c506f9 0x34c59f491381a6 0x1f963f288da924f 0x12f2494c0d31319))))) (q (q (q (q (w 0x34c2ca44bd81a6 0x148606985208b2b 0x147228fc0d30a3d 0x34c260451d81a6) (w 0x130e06984c28983 0x148a25fc0d3097d 0x34c213452381a6 0x24be0698a72884f)) (q (w 0x2cf23a1c0d30e85 0x34c59d494381a6 0x1eae06987aa92b3 0x217a4b0c0d31329) (w 0x34c387485f81a6 0x21be069886e8e1f 0x21ca4b6c0d3139d 0x34c5ba487381a6))) (q (q (w 0x2146069885092f7 0xe723f3c0d30fcd 0x34c6c6439d81a6 0x261e06989a692ff) (w 0x2dda4c5c0d318cd 0x34c67e498d81a6 0x26560698f369323 0x21924cbc0d31355)) (q (w 0x34c07e486581a6 0x266e0698b7281fb 0x2daa39fc0d30e7d 0x34c40c49a381a6) (w 0x269e0698f469033 0x35224d5c0d31ef9 0x34c4db49b181a6 0x26d60698a369367)))) (q (q (q (w 0x110a4dbc0d319dd 0x34c7dc444381a6 0x26f60698f429373 0x40ba4e3c0d31599) (w 0x34c81c49cf81a6 0x2766069904293ab 0x2d9a4d4c0d31351 0x34c02049eb81a6)) (q (w 0x170606985c08083 0x335a027c0d3009d 0x34c3fb49ed81a6 0x1f3606987cc8fef) (w 0x2f5a069c0d31429 0x282e32d8b7f082a 0x2dfa506ccf31635 0x2dbc2604a159746))) (q (q (w 0x1e163c288cc9437 0xa5627d82951919 0x237a50ec71711c5 0x47439f4a2f8d6a) (w 0x28de59085988e7f 0x28da535c0210361 0x22c1254a37852a 0x922536c1b11c72)) (q (w 0x1e12539c2451a82 0x7d41d54a758d76 0x29de03081528757 0x138e27184e90f6d) (w 0x5620adcbfd02b5 0x4b476d44e9817e 0xc00380f49507 0x121405b87ac951f))))))) (q (q (q (q (q (q (w 0x6740db8232816f 0xbb419a8376833b 0x75c0ee87330302 0x8dc11a818d0322) (w 0x1eb61b187a90ef2 0x1bcc548c39510c1 0x2a9e72a859e9533 0xe543d488611881)) (q (w 0x1c5c1b0833b0e1e 0xddc1ca879e956b 0x2aee0ae8f5e9573 0xfa4dcc3651371) (w 0x77c4bd403f879a 0x1f3638e87cc957b 0x270a55fc3c51665 0x8840554ac3834e))) (q (q (w 0xc3e568830e959b 0x3a1a569c1770b3d 0x3aec5054af19f56 0x4bc0628b36960b) (w 0x19c45fb8522960f 0x2c3e75f83309617 0x18c630786311b11 0x27ca598c45d124d)) (q (w 0x11742914b3b9f06 0x2cfe1618700967b 0x2382566c21b1599 0x169c4b14b5b8946) (w 0x2d967e6862a96c7 0xfea5b3c23d18e5 0x1447394b6b8826 0x3aa25b9c431014a)))) (q (q (q (w 0xc240bb4b7584e2 0x1c844a64b778136 0x40440c44b818e46 0x23e25c9c2c3170b) (w 0x25244a5894f0e72 0x404413b47398e46 0x38a458086fe973f 0x2d9c3074b01943a)) (q (w 0x1fd43168b3b198e 0x15b4510839f0866 0x3fc2cc855b0ad2 0x1b0c35c8a5f1c2e) (w 0x24522b4ca1d168a 0x26ec09a4b3b8e3a 0x7fa5b3c32d1a8a 0x84c06783ff1da2))) (q (q (w 0x2efe50e856d174b 0xe1431b84131429 0x28745df8b81174a 0x195436d8c54942b) (w 0x16645d28b810c6e 0x295c2b48a15143a 0x8040428e78977f 0x2ef473c41fd83fa)) (q (w 0x1c8c4a44bc983fe 0x17ac1ff8b7e97a3 0x196c32e80cf0c6e 0x1c844b34be196a6) (w 0x624185817697db 0x295c37282e313de 0x2e042cc85710b42 0x11744a049ef943a))))) (q (q (q (q (w 0x2f925f7c7211266 0x170c5ca84c30026 0x210c1f0880b16de 0x169c33587e71082) (w 0x24cc4a0895f12ae 0x27bc3428bef0e42 0xedc05686b517da 0x2de45bf8d990012)) (q (w 0x33c5d783ff071a 0x15b429c81d50d96 0x2efc5f08b810b32 0x1f9e50e856914ae) (w 0x1f9a420cd95175d 0x23723f3ca570d6e 0x2e8c5c648438e42 0x1e5a499cda10716))) (q (q (w 0x18341e9873f035a 0xccc45e8a1915f2 0x1bfc29c8bfd1442 0x75449986a315e6) (w 0x15a452b87231b42 0x1f9c50e88430c5a 0x1f9e391894a8e7f 0x1e5c45ecdd11539)) (q (w 0x1b2c35d86b50e72 0x17b4634473985d6 0x18dc2f58bd893df 0x331c32d8b530cba) (w 0x2d4e5c98a1c95e7 0x1aec6908b771c29 0x9dc5d786b70746 0x28846d086390c5a)))) (q (q (q (w 0x16642d085710ada 0x2bcc39f89ef140a 0x2dde50e856914ae 0x169c5c9c723129d) (w 0x1f9c0ef8bd10c06 0x1c8c47c4bbf8f2e 0x208c3bc82330326 0x9bc46581df177e)) (q (w 0x1e5c0c487e717a2 0x1bd437b8a9d0b32 0x1b9435d86b70d4a 0x185c31c862d0ca6) (w 0x287435a824f0e16 0x1c0c39d8b848467 0xffc20986f7943a 0x16cc2f68bd515da))) (q (q (w 0x36845d1865516fe 0x2bcc5bb86b50466 0x1cfc52b8569143a 0x2be430742339086) (w 0x8cc5648a048e7f 0xc243724233943a 0x385c2858b8096ef 0x28742ad8ad2970b)) (q (w 0x258a569c2330a1a 0xd543314ba38e3a 0x1406d87731676 0x232c13b8089030a) (w 0x36e038824f143a 0x13a609384e90a61 0x21c0c483570012 0x2b4c5d180db04de)))))) (q (q (q (q (q (w 0x2a2c285855b0a1a 0x2ccc30b83870866 0x33ec1fa83d3078a 0x28741e586550c72) (w 0x36e5028233170a 0x198e52f89ef16a5 0x2e1421580db19d1 0x36e1198a1d078a)) (q (w 0x36c1c585051409 0x2e4a4f7c23307ce 0x50c0bb4ad38d6a 0x297c2cf87c90287) (w 0x28e424e870113de 0xf9c1c584931aaa 0x27be50e80db0466 0x30cc2cf81430d35))) (q (q (w 0x143c2ad85050a66 0x8cc2b48e171702 0x11ea0a1c9ef143a 0x2bf469484931712) (w 0x36c11985691472 0x50e0a189ef143a 0x50c52f855b0a8d 0x2dfa0a1ca1d13de)) (q (w 0x15a406d8a570d6e 0x17b45cf87068a8f 0x18dc57986550dc6 0x50c1198569143a) (w 0x27be5d58bd68d37 0xe2c70b85051701 0x8cc50e83e91982 0xffa5a9c54701b6)))) (q (q (q (w 0x27ba5c2cbd519e6 0x15a450e8e1716a6 0x27be2a3814301b6 0x1c1c0c4835702ed) (w 0x1954135826f0dc6 0x143c0a18af30d36 0x33ac06d8cb50ad2 0x8cc58d8415143a)) (q (w 0x1c8446e854713de 0x32d45a98b848d37 0x28744f7869b1702 0x50c06d82330ad2) (w 0x1adc52f41438a8e 0x141452b469b8286 0x2d4e34d823313df 0x2e1670b8bc71439))) (q (q (w 0x2e14135873b0311 0x105432d86550bd2 0x385c28a87c9196a 0x36c1198569143a) (w 0x2d4c34d81430a8e 0x210a06dc1430d6e 0x166450e8b1b2026 0x26e04d84328287)) (q (w 0xf4c0e08b751195 0x185c5b6852d1ce6 0x50e0a18a568467 0x39841198185007d) (w 0x5d40b98b3b06b6 0x2e8c596863901b6 0x45424e87010666 0x32345ea83ff1aaa))))) (q (q (q (q (w 0x33040a1859f01fe 0x166424983870712 0x2dca1adce17143a 0x624040803104ea) (w 0xd6c4bc834f0012 0x3304380863907fe 0x12742498b2d17aa 0x36c0b983870712)) (q (w 0x385c50e80ff191a 0xc60a1859f0b32 0x14541e2809b1515 0x287470b80ff0062) (w 0x36c2cf81750b32 0x283442140318286 0xc650e85990062 0x6c0418271048d))) (q (q (w 0x70411988cb007e 0xfe30b8531022a 0x13442298a75097d 0x3fc01f8f8481ff) (w 0xf4c300881d1466 0x13d47e88c8d03fa 0x1e5c31b86170a12 0x169c1ab833318ca)) (q (w 0x18b43f386b51726 0x285c38086b717a2 0x287437b86390312 0x297c06d8b811f52) (w 0x74219403f8062 0x240408b7301ff 0x2bcc2538bd508e2 0x194c35c838b16fe)))) (q (q (q (w 0x1adc01f86e50bd6 0x1c0433183570592 0x18e431b8189142e 0x297c5c08fa90dee) (w 0xc650e80db0062 0x1b944658bc90e71 0x27cc37d86f504e2 0x368431d86b70cba)) (q (w 0x287451c855f0bd6 0x2e043238a5f01b6 0x285439c86e4807f 0x191c31686fb0ca6) (w 0x285c35b82711196 0xfc57982730312 0x2e0406d8fa9143a 0x7ec576414394be))) (q (q (w 0x2f5420985b307fe 0x36847148b7f0d6a 0x9c40c486b70286 0x287401f8af304e6) (w 0x36c5c08fa90062 0xfe52f86b914be 0x243b98dfb0f2d 0x14a40388081177a)) (q (w 0x10ac2198cf707a6 0xe2c3f383c519d2 0x185c31b862d0df6 0x18ec0c4824f143a) (w 0x232c52f8fa90936 0xc401f8f5d04e2 0x19520a1cb8101b6 0x2e0401f81430dbe)))))))) (q (q (q (q (q (w 0x303c04d403f94be 0x128c52b409b8cb6 0x33a42d0809b0c72 0xc401f8a210ab6) (w 0xc64218a1d01b6 0x160a01fc3c7175d 0x1c8c48e409b8fd2 0x185c3eb40db8062)) (q (w 0x169c1c98beb187a 0x1ec421f888a8287 0x160c29184850b1e 0x6241568699062a) (w 0x209c138826b0f66 0x76c0ef862b1196 0x1fa42bf825b1d26 0x1b9c2de880d100e))) (q (q (w 0x191c52f86cb143a 0x169c06d83db1702 0x118c1488b0a8383 0x78c0ed8b6483f7) (w 0xc6c7b7858283fb 0x20843a087e90467 0x7ec0fe8e931046 0x19aa123c3db0dce)) (q (w 0x207440f8a9f0922 0x7f45218e9308b2 0x91c090811f0e4a 0x1b9c0e0838f072e) (w 0x36c5c08647143a 0x12443d241c18b4e 0x207454f85190f7e 0x78c11941fd8c02)))) (q (q (q (w 0x47c0fd41e38242 0x148c0fe851c823f 0x1cd442787b708b2 0x5c1c781e3023e) (w 0x20243f485bf0b7a 0x208c40e88210e82 0x1b8c2f681c10c02 0x18dc32d86550ba2)) (q (w 0x50c7e884f50806 0x134450e86e70b4e 0xf6c52f86cb1702 0x297c50c8ad301b6) (w 0x28e46798cf4823f 0x27747d38df28287 0x208c40e87791012 0x9d413788cb177e))) (q (q (w 0x169c18880db1702 0x93c3f38bd11726 0x204c0ed87588383 0x170c5ca86030372) (w 0x1f544058a470b7a 0x62415687850982 0x191c36586bb0382 0x1f9c5c985a71702)) (q (w 0x36c5e883930a22 0xedc52f84ff1fa2 0x368430b863909a2 0x47c35a81431516) (w 0x297c0188a1d0fce 0x27ca08fcbd11702 0x297c50e811f0dbe 0x1b8c580411f9702))))) (q (q (w 0x18b44f981b99f7e 0x7065c08a5f143a 0x2e0452f81b90ca9 0x28645f58ad28373) (w 0x3f4406d8a5f09a2 0xca4140869883c7 0x180c40981d50f5e 0x202c523825b172a)) (q (w 0x1e1426087d50fa2 0x1b2c26886e7055a 0x3f441c98b810c8e 0x287435d83b701b6) (w 0x297c35a8b930b4e 0xdb8fce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(22,63),(24,1695873),(29,596752388752150814567853006993),(30,4381495706021261461097490666356870),(31,8634125685069908115657),(32,74961887142613322904313953),(39,74962256289190918019350625),(42,6309507128873035325576),(44,824256598410469415),(77,15827788350986566361114),(90,34456525915544701768908806),(91,28110587807869520008265734),(103,13892935819),(105,316941969902793790644325793824),(106,527418073891008798754985894024),(109,2609492117288494387452688937676885134523859047),(110,534854175943384603354314457224),(126,4612231017210392854588),(127,113808984055943),(128,309521584070553913464849694749),(143,1035951074161205307),(155,7416311777693990502540),(156,61661120461090940959932552),(159,47189460052423139313180927008348282906),(160,136351656902713),(161,626472924403058036016978444488),(166,121508719665298),(173,76471937635019480533991564),(175,85772108693537),(178,11585073225236054728730),(180,10200817681),(181,10201341985),(192,222104838832168),(206,50180425800181940729301195231133532202),(214,8892393622247847714960),(220,1062972671925903489),(224,1058469072298532993),(241,554663032063870129680780451943),(242,17531343052985563827470346),(243,777516413555760094553181634604),(247,120410416210059),(248,69520134529876093897367686),(252,1058449279075721355),(262,1058448728716075162),(274,138554573168781),(298,8929210537655454359691),(301,3416435),(307,33851841631294956146851856),(317,131953275027600),(318,109412029908202684592807978),(330,9187514500331408662735),(338,9335065932723656450247),(339,9003105586046356021395),(346,70729798237272470224715911),(347,36272091640024608841080881),(357,616567288136508743590943850657),(358,134700644655253),(367,132506654736553),(368,8080516174183870578843),(369,1139542662825058485),(371,126457662332999),(384,118479157797546218477649944),(391,9150427335406357004440),(395,1414163272303001642),(396,1414163272303001626),(397,1414163272302936090),(398,9187325328253854843050),(414,11585118260682304167978),(421,37478951172067865624117276),(430,5111711970866114490478215791067284),(435,9298140864396686942298),(437,12766200854575686836250),(438,11437499272096421175318),(447,623996742093032377854448730280),(449,76473450479738995181469900),(458,27717009470),(461,138555109056627),(462,846849518089030855946956030024),(469,71032730812568866141888668),(471,8670983143871089336523),(476,1085481321395208337),(490,27506272503543844001349638),(492,85770296336475),(498,1058470171944280203),(508,8892118861434261217419),(515,1630361895557636173),(519,114852675792881974466011165),(528,117580801518802893049028623),(531,1504245711217672206),(535,113813011087375),(545,7140022261010161706786314215194656),(552,3542153207406987378704),(555,1080965627274166416),(559,98967926169768),(562,139102986346675),(563,2454453841690544221455374980022299),(564,138555110064257),(571,842258351462817825),(572,9003105606939358675099),(574,133055739748507),(577,842274846889312426),(579,6973693518111768363158),(580,1761382),(583,37783396483989687744757812),(587,74962293205220159091564751),(593,139104932995244),(597,1116992771736436768),(600,8929210537655118815371),(601,1761334),(603,8965964399368870363290),(604,91277847263391892178780174),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,16107307087),(625,1837521980254421017),(628,8117553784115227156620),(631,70730204155683842242003006),(632,36271058496239748084465688),(633,14020102025498287898653),(634,136903762043084),(636,11806492736649853075488),(644,136903761952921),(653,6899915548466227757198),(654,1558296054712647754),(655,1558296054712647706),(656,1558296054712582170),(657,1558295504352788506),(658,68723436552224),(659,792729753027223687),(661,129207382008015),(666,990912328102002771),(670,139103322202145),(676,1837521980522823709),(678,8043627195683057139850),(682,29017651170518961222123548),(688,66196547657538609962229900),(699,1837530776011923528),(701,4612208489316584243260),(702,58491143595836943550005854831098126368),(703,3416427),(704,12618090910408166268998),(705,12765628834750780792858),(706,316947410622438421332469669935),(707,38689426536200734379425806),(709,14020088512500852293692),(713,1089990421198299282),(714,12987084341976316444704),(715,1139513522210095258),(724,8195009592078595304595239553302568),(736,576491541783379985),(739,128106460790951),(741,124807925784691),(754,9298280541963685781725),(763,1117024664621359272),(765,1013431426086076558),(785,37783101318056363772248104),(786,9335151511563212128460),(787,33853944816841031007174696),(792,76170997623352613229904026),(797,1121528812594897041),(799,76171182140358783877128334),(811,56825306493165181198278796),(823,9150670554528803823816),(844,921139219441970303187357696050),(846,1085496717645291693),(853,1135043461982863577),(854,9335169527061702738093),(855,626472622208523650349258932396),(856,309519165923766794971609792538),(857,136355885326525),(878,990912328639144093),(880,27717009467),(888,131957099831405),(892,1139544861915750605),(898,990912328974688403),(900,9298240005718076661856),(902,136353267327054),(903,28992077886),(911,136355549806721),(914,213856219643910),(915,120410415939723),(916,216055242899462),(917,7281701998144403223534373467258928),(918,218254266155014),(919,213308745809960),(920,1761400),(921,222652312666118),(922,224851335921670),(923,224853617901608),(925,139104060407989),(926,96768433111086),(927,136905037275306),(928,3547451),(929,316950432973831408656149200956),(931,3186967),(932,136354072633434),(934,38688983890914605919617038),(935,3186971),(937,155582103371782),(938,3318043),(939,3514653),(940,216057524879400),(941,1067482318196007054),(942,220455571390504),(943,216059672625224),(944,3187043),(945,990912328437547147),(946,3186983),(949,164380478373928),(950,32038452888361113923944458),(952,13208332681418425950255),(954,1117021357562339383),(955,15033663521),(956,3547439),(957,932325396946477190),(958,3186995),(959,103367622207080622914215958),(960,168776242905094),(961,594249002253475527738933313610),(962,117659959230487),(963,1085463728604979342),(964,136905372336297),(965,96768767647783),(966,3547447),(967,1139543211641249949),(968,14020088509751603503133),(969,3416379),(970,1103514963975757970),(971,123157785616442),(972,129207784136843),(973,932341341543014539),(974,136355079839911),(980,3547457),(981,4722645736836559159318),(982,1072094761824330511264897974286),(984,218258695880776),(986,222656742391880),(987,224306009833544),(988,1630414672786972770),(989,1472739207067369544),(990,1761394),(992,181972664418344),(994,3481935),(995,3514703),(996,123709622419609),(997,1085494517279613073),(998,76472675203001665087537184),(999,846779546028318867),(1001,2596433184796295188168745448374294),(1005,65289927079803932852248712),(1006,1747463179698798632),(1007,9335169526511544615112),(1008,14020088508102268911645),(1009,3416411),(1010,128657490829387),(1011,128657893892202),(1012,3514715),(1013,1099002567986659442),(1014,1139543212648317130),(1015,136355885244595),(1016,1441220604195176496),(1018,74962293200719308108980422),(1019,4442347877523953975019148354519062),(1020,3514721),(1021,4612122917624927993888),(1022,1139544860908757149),(1023,1824024375511933004),(1024,1139544860841803964),(1026,96718788444594050402025519),(1028,3449191),(1029,3481959),(1031,13208904651218371756102),(1032,11585257889863274291250),(1034,11437499272096421175334),(1036,4722848401019082522671),(1037,72544293947000115701579948),(1044,792356585258758943290813710368),(1046,9150670554527394300072),(1048,576494841190809632),(1049,10470228001),(1050,139104597278781),(1051,134702725243050),(1053,16912711741),(1054,132506990731465),(1055,16175136817),(1056,626468390562259068386314674380),(1057,1966209),(1059,76171477306278366437531848),(1060,76171477306278366437540040),(1064,7708172398800220013494626989596701),(1066,1135020366264647741),(1067,8486484121854260568154),(1068,123709487841433),(1070,1117025214175707245),(1071,37783396497502685851615294),(1073,70729023428980979902242951),(1074,4722929496601989447742),(1077,11806492730052850343968),(1078,8965964399368870273158),(1079,27918336062),(1080,28186771518),(1081,28455206974),(1082,85768014356507),(1083,15100805213),(1084,954862089062776981),(1085,123155772473377),(1087,131953073455153),(1089,8929291605748087439565),(1090,131956429406352),(1096,500937519657846347408922769385158903341104),(1100,7895909108658951888924),(1102,83568722632727),(1110,1040428282691068039),(1115,96718788480622846145724433),(1116,896344759624742151614636867626),(1118,8929070911222122463402),(1122,792338148881836467957258453024),(1124,8302021240799134081227),(1138,1058467422225785007),(1139,8855473083357954695207),(1140,9335169526511208923336),(1141,66524144861216),(1142,10470162465),(1143,1135030266030686301),(1145,1117005969499996217),(1146,38687840053155602192662542),(1152,113810661818503),(1157,1008919578711826490),(1161,5030631855189759344536764891512864),(1171,4722780864068645797914),(1172,316949224343182217754622492704),(1175,562984041503260701),(1177,75264524664632913168072911),(1179,7707939646129764596837884078243900),(1181,8892371093803075444872),(1185,4722803382616941117472),(1196,4612231017210124419128),(1200,4722911482202137542712),(1206,28723642430),(1208,1117005965339533409),(1209,139100838338653),(1210,8670987648569691291822),(1211,9150621011627119288416),(1212,990912328639144083),(1213,576493191252230170),(1214,113813010899089),(1215,68723436568618),(1216,3449209),(1217,3088705),(1218,316949224343213726457192120352),(1219,38689869460746876463071270),(1220,119311441690777),(1221,4722888963654916128830),(1222,436899747295903769),(1223,13872496542763753201752),(1224,53330005327897),(1225,3088695),(1226,576493191117930525),(1227,4464634545523806371902),(1228,316949223900487379383126261798),(1229,576493741612089370),(1230,3383611),(1231,1080990364070625377),(1232,16107307105),(1233,233104854622267),(1234,3099395317540793450536),(1235,563012079788089376),(1236,4722911475605067776056),(1237,38689869460746876731506730),(1238,13651153631026661179442),(1239,64383048328715367900954771),(1240,4612122918174683807776),(1241,4722645732437975711782),(1242,4722830383871055749134),(1243,576493741612023834),(1244,62126433886240),(1245,13892804747),(1246,4722884429816101527578),(1247,129206509478030),(1248,37480722275684918531293224),(1249,1058448728514674830),(1250,91277699689437103546294314),(1251,38690090848697359949873208),(1252,113812742398087),(1253,9150620988537844391975),(1254,1441214006924009504),(1255,623996742129952822722539536440),(1256,1080949679992578107),(1257,13892698183),(1258,38690238436166247341850686),(1259,129204092354606),(1260,846820508149126327687409426454),(1261,7627077366491404415415201427030088),(1262,11142315338119512449038),(1263,11142887365099632590862),(1264,1094477525801844870),(1265,1396182408629731366),(1266,96718788214908819870056477),(1267,38689574245281106435366974),(1268,1135043461982617785),(1269,38690238350584107506073629),(1270,38690090848689111867785248),(1271,123709622493313),(1272,2629947),(1273,139104396075240),(1274,16174096433),(1275,123708548317337),(1276,136904298463385),(1277,1139513522008596634),(1278,1053944579265749130),(1279,55314591967526261657600136),(1280,11806492700915725107232),(1281,2892097),(1282,1835137),(1283,3449143),(1284,11806461172968749006865),(1285,596757829582484924594896044208),(1287,120407060603014),(1288,102814874558598),(1289,3383643),(1293,1932092624492609558),(1294,2064513),(1295,139103321718937),(1296,139103322218696),(1297,1139531116141191322),(1298,139103322202272),(1299,3481903),(1300,130303873360014),(1301,3383607),(1302,36574286084318489246892064),(1303,2039922),(1304,29017503578551973036228632),(1305,3449175),(1306,963870386218524806),(1307,9187514500331408580808),(1308,139103053766856),(1309,3416445),(1310,1117015865104793657),(1311,36269877760486248263516184),(1312,34456525915544702910005266),(1313,213310893555784),(1314,138553095626845),(1315,3481963),(1316,10469777441),(1317,842269349062525062),(1318,8670811988390934077609),(1319,1062978718233223343),(1320,1094504467595583658),(1321,15053101674829869383732),(1322,16912490617),(1323,2031745),(1324,4787193425973100968219013121548428),(1325,968390482010407054),(1326,136353804197974),(1327,16644833409),(1328,139104395829424),(1329,1499256),(1330,12618662867560842321990),(1331,932353986194964614),(1332,1013423729370775712),(1333,1035927981128999055),(1334,569514684466392652439331405958),(1335,120410617364555),(1336,138548934582331),(1337,8597218666330316988586),(1339,66496823744058005491163275),(1340,13208413754460270542886),(1341,8707921672962785788108),(1342,128650578813027),(1343,133056611278947),(1344,8634085096041432768608),(1345,8080516178031825715357),(1346,842269899086766219),(1347,932347939015483531),(1348,1892438),(1349,132505715417264),(1350,3481969),(1351,117657945956491),(1352,25569525822),(1353,127007485706375),(1354,16174678121),(1355,11806492698715896414225),(1356,4722929492202868949052),(1357,972895727079022663),(1358,8929070911221921120426),(1359,3449203),(1360,11806479223652149010464),(1361,3039553),(1362,16174678125),(1363,123705796829337),(1364,132503567728809),(1365,118211392684167),(1366,129207784038539),(1367,833263249520951440),(1368,64987400504012844940984455),(1369,37783211921947516931080224),(1370,4612231016110881308731),(1371,16107962512),(1372,576494841190875184),(1373,139103321694241),(1374,4722848400468722704410),(1375,1058466323519627465),(1376,842269349196808334),(1377,8670811988390866698375),(1378,3431472739662302363654),(1379,15200693611577592905760),(1380,139103322202328),(1381,7969898772231695442056),(1382,851275448067432584),(1383,113809588076679),(1384,102816753819802),(1386,96218677321870),(1387,1058466323049865370),(1388,8633918497494601515146),(1389,17833685210871661313736710),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1392,113643749955256794804297784),(1393,136349642858551),(1394,986402131606552718),(1395,1135026963334570077),(1396,14020088508102268911676),(1397,93469629595694),(1398,1139543212648317098),(1399,7416487435123968778406),(1400,7637740269920173834383),(1401,76473745654661373983580336),(1402,16643465271),(1403,7933045819780329840787),(1404,2040035),(1405,1859767),(1406,1139531116342493384),(1407,986406529451647123),(1409,118211393175753),(1410,596757829582484924594895847593),(1411,70730241049204429214081162),(1412,131951059410991),(1414,15101239507),(1415,6899906536868590977178),(1416,121510599164104),(1417,113813010833543),(1418,1080963428250878096),(1419,1117025214578606280),(1420,123709622509772),(1421,136904298930380),(1422,121510599188622),(1423,123709823836364),(1424,123709890977992),(1425,62478827583202574600462077227852234808),(1426,930969599781064652067789275161),(1427,1914089222441615402),(1428,9150598488137598763160),(1429,1094477526070542490),(1430,139104060383445),(1431,990912329109119178),(1432,38689869393186286123597850),(1433,129207314800838),(1434,1139544861244612796),(1435,8634062630277010899082),(1436,851278746333962378),(1438,12765664862997775466522),(1439,1139544860908789941),(1440,132505983885488),(1441,4612122917624525439038),(1442,1859799),(1443,27506161805062804009533446),(1444,8634067138824709456076),(1445,11806479191216153165853),(1446,4237642504136466491769222900821201007961079848),(1447,1135037413930541228),(1448,13356005721448725102666),(1450,931027632500050764523706253337),(1451,1135039612953886941),(1452,12765709902292852490266),(1453,139104395559032),(1454,316941969902793790644325449754),(1455,1139539913509298381),(1456,102815746965565),(1457,9150638968851158327395),(1459,8043712764626873958556),(1460,36573880323514957748928556),(1461,995415378242396298),(1463,3514711),(1464,123709554892945),(1465,71636492556932600411832456),(1467,9187577554574280925337),(1468,13893189767),(1469,8633923006042299809964),(1470,15101296729),(1471,1035945575932575944),(1472,16107962497),(1473,130307229155533),(1475,13208413754460270772294),(1477,129758143275051),(1478,1058472370632253645),(1479,8671005660219757420744),(1480,13208377723464228552774),(1483,16175169641),(1484,1058466323049701515),(1485,15101239456),(1486,132506990280809),(1488,851278747542053002),(1489,136355146375274),(1490,8634058125027982057643),(1491,626472622208528154501192302766),(1492,1035948325181448397),(1493,9335169526511208865992),(1494,1117015867454570701),(1495,1053962173465329862),(1496,1135039612953886924),(1497,9335174027361318961352),(1498,224858516987944),(1499,13892698187),(1500,123709823361169),(1501,123708816728209),(1504,36574175471422334782791712),(1505,72846488039968136269070368),(1506,264944558653512676857186967592),(1508,1053956123936522411),(1509,63140865328790317749057100495425249327),(1510,15975456862673662574624),(1511,6789226075724600008847),(1512,126458870636646),(1513,126039408601998097421664305),(1514,8486466158039729242251),(1515,579425459663930110101102878920),(1517,9335142492817742848157),(1518,1139544860908806301),(1519,9298240006267967611082),(1521,792729753094414482),(1523,33853944816845430664527916),(1524,33853797224871843798024232),(1525,284758853980834210783664201807),(1528,50179614501320403205255507223513284614),(1529,1139543212648267957),(1530,9335169527061367455956),(1532,1062978719844114637),(1534,139103053611165),(1535,1139543212715376813),(1536,37480832969660159670714408),(1537,9335169527061367455961),(1538,11806461196059500052505),(1539,114852565094406983399596124),(1543,132506990485703),(1544,1094504467595583690),(1545,55616380669045303061651592),(1546,1085463728873414795),(1547,130305953980587),(1549,7564079388915934544008),(1550,198465338834984),(1551,1139544311085883549),(1552,1103515515208163498),(1553,986391685037965469),(1554,14351810109017361276934),(1555,1089975025887764626),(1556,8929066404872709161106),(1557,1139543212648243401),(1558,132506990616777),(1559,846779546028187787),(1560,118207768879242),(1561,8929215044004330766538),(1562,8929282601297611768013),(1564,11806479223655571611689),(1566,103367400792108542938767439),(1569,1013430876867133593),(1570,123709823836361),(1572,9335137998014946812064),(1573,9335169527061703000269),(1574,599233709255209296722970951818),(1575,599233709292125307270466224332),(1576,626470808782878217314353496270),(1577,121510733349021),(1579,132506923630797),(1580,1085496717980852429),(1581,8892109854235006476430),(1584,1441220604195110944),(1585,9335169527061300076717),(1589,1612416766616059942),(1590,65288746528717261354746001),(1591,75263602025646816876478609),(1592,139104396075113),(1594,1062978720112394355),(1595,316947410474810426097557692478),(1596,1139544862318485692),(1597,1085497268139040913),(1598,139104597278893),(1599,130306826453197),(1600,53199119357155448965939336),(1601,1139540463198101692),(1602,129206509478086),(1605,8486488679886760829128),(1606,1035947225669820618),(1607,1058466323519676623),(1608,8929237562002467578061),(1609,1035941171577012321),(1610,113809252556943),(1611,120410416398475),(1612,8929215044004330725581),(1613,569517707961641409315949715604),(1614,986399382491603098),(1615,13651153627726985224245),(1616,76473708765686172778922184),(1617,129207784562827),(1618,127007486197961),(1619,76473708738656327737770163),(1620,224857711607857),(1621,13208413748962376736809),(1623,1612398074985767010),(1624,36272091640020210794725428),(1625,13893156879),(1626,121510599155912),(1627,63140926257734053179022696360545189960),(1628,129206508986507),(1629,1094495119531794579),(1630,1135039612953886923),(1631,9298280541963685626060),(1632,1139543212648243404),(1634,1094477525197996179),(1635,139104396075184),(1636,8117553796212002873523),(1637,9335147000265996673211),(1638,1666430276136091730),(1640,129207314800733),(1641,13355924648406880313355),(1642,8154375214670621786268),(1644,113812943519879),(1645,12618090910408166268950),(1646,11806479189566281744401),(1647,309521584070535899066608844832),(1650,9187568543526937108682),(1651,614088989948012807706387939480),(1652,9335137988668561154249),(1653,139104932864160),(1654,1139544312226742453),(1657,9335174030110165246157),(1659,113812742217867),(1660,37783396502006285545832488),(1663,7626800096939074717809861051875424),(1664,32038674276311596202786826),(1665,6936818045462168944774),(1666,114859759342597480827494432),(1667,213308745850927),(1668,123709890822301),(1670,60487216347533177735584826015986638892),(1671,222104838873135),(1672,1058459725644292241),(1673,102816485294234),(1674,986391685037899933),(1675,113812741644303),(1677,1058449279075868826),(1679,981904030141407378),(1680,8486322025257252274310),(1682,896312544523829383),(1684,120960977551507),(1686,120411087610010),(1688,71032730812578761746538634),(1689,1094478076094660755),(1690,123705595469969),(1691,76472675500278829288685715),(1692,932341891634348177),(1693,1049452526188421288),(1694,109413622153383),(1695,8117414157133615882380),(1697,1040428282691272873),(1698,103366643761299),(1699,136349643120727),(1701,544755278406032920444406988938),(1702,1040448076048335047),(1703,76473081472792229632860314),(1705,8265118744350733107257),(1706,1139531116342476954),(1710,13651113095330338922551),(1712,1103514961828012178),(1713,132506990272685),(1714,896344759033901351275193958474),(1715,76170997447705630625464474),(1716,98416425255046),(1718,1135028616763613340),(1720,8929066404873044705419),(1722,65288783381671362860073107),(1723,1135039063399309484),(1726,1058470171944542378),(1727,13651113095330943262802),(1728,1878064824006098994),(1729,93694038682141518159069203),(1730,103366643605651),(1732,76171182131347188388020378),(1733,1499222),(1736,1089992620221554834),(1737,9298244509316563935374),(1739,8634058074443668545626),(1740,1049465171377447046),(1741,1035947225669755014),(1743,13651113095330943262770),(1744,136905372827849),(1745,129207784546474),(1746,79170139185167),(1747,113259361722383),(1748,1008892086827352125),(1749,7563957791726800871560),(1750,16107962574),(1751,1085496717980688557),(1752,76170628652458287556034715),(1753,13825351777),(1754,16107815009),(1756,164378196393990),(1757,846779546095444138),(1758,846779546095444141),(1759,299616854830509825973505589292),(1760,1819518574713471015),(1762,76473487157030168680571050),(1763,9335169527061367193780),(1765,986399381686542483),(1766,8670811989490915508392),(1767,8670951612624236003466),(1768,102816753819818),(1769,101716571013289),(1770,65289410570967669760229511),(1771,6862977020473640075402),(1772,139104395583661),(1773,1139539913509036205),(1774,76171476923427309207920729),(1775,9335137998015349260457),(1776,37783396502000237560561704),(1777,123709488201888),(1778,9298172442926029996188),(1779,74961702841849758124408984),(1780,73146948904731627220058258),(1781,1085468127255675049),(1783,1139547611231781052),(1784,8486321992267675230262),(1786,9335151511563211866284),(1787,1139513522210095274),(1788,6494015110253986848910),(1790,1058470170803527855),(1791,614092012926716688527107997874),(1793,117655865073689),(1794,1080994218401956011),(1796,76473413581726355199271084),(1797,6899893028269067485329),(1798,96217066512527),(1799,788223404620783751),(1800,96768768532615),(1801,1085466478122492072),(1802,132503232192687),(1804,990912328102027403),(1805,1058466873409249419),(1806,15101263905),(1807,13577348635934797389872),(1808,13577348635934797389871),(1809,132503232192657),(1810,65289410570967669760229521),(1811,1139531114798727325),(1812,1139547610761617589),(1813,132506721837225),(1814,623996742093032377855321178280),(1815,1117015863091470423),(1816,1117015867252736089),(1817,83571004678233),(1818,16107815056),(1819,16106774545),(1821,16106922063),(1823,15034073232),(1824,117655865139289),(1825,12281716825),(1826,123708749643929),(1827,1892466),(1828,72541969418522507976229004),(1829,8634058125027780444298),(1831,15033565217),(1832,918845935957803149),(1833,123709756276893),(1835,65288783476248604570755208),(1836,9150688561780017922200),(1837,1139545409590984885),(1838,75263159357832243644145800),(1839,614088687900872197106937569428),(1840,102265051635847),(1842,36574027811894756190429241),(1843,13208386729564038815782),(1844,129207314800782),(1848,130305752514731),(1849,130302598029450),(1850,9298194954321929101383),(1851,579425459663930110096941596806),(1853,11437526291494759424041),(1854,1013429226794713248),(1855,1499250),(1856,113812742463633),(1857,8707921672960638042284),(1858,16322417233370934451429382),(1860,113811198722191),(1861,113811198763143),(1862,9298240006267967209642),(1863,9150639029324163661929),(1865,13355924648408021327914),(1866,1035945026109628550),(1867,129207314800775),(1869,1058449279075877039),(1870,139104395591853),(1871,128106997825704),(1872,981870491076845706),(1873,9298244509317503254700),(1874,1058442681200779430),(1875,11806492698165737947153),(1877,1139531116342124698),(1878,927826745054322822),(1882,1085491220020011184),(1884,792729753027199111),(1886,1062978719843836079),(1887,842273747646120104),(1888,9298249016208954138736),(1889,18438258805648117498970122),(1890,136904298954956),(1891,16912932981),(1892,990912327162749075),(1894,8043694750228364476572),(1895,108203325485551235583762502),(1897,113643749955257346237980728),(1898,1089995916138832007),(1899,990912328102273181),(1900,1085463728873414798),(1901,6899906535768945041562),(1902,8670811983992216232071),(1904,626472622208523650349258932401),(1905,9335110967618539217053),(1906,788210208870621322),(1907,9298240006267967250602),(1909,6126025544605040431963892701560870),(1910,792729751819272330),(1911,15033032721),(1912,810745251451207825),(1913,98967926202513),(1915,139100906021032),(1916,15053088161831360036940),(1917,846779546430816403),(1918,10847144907794660253719),(1920,63145794043468081231188187460934246448),(1925,1914089222441812010),(1926,1058466873409659027),(1927,113809856544902),(1928,824255500577259655),(1929,932345739992227975),(1931,13356528173640116355114),(1932,123709823361177),(1933,1139539912234213546),(1934,1085496716705767594),(1935,1085496717511073962),(1939,114856254618867608335507516),(1940,132506654941360),(1941,1139543211708489904),(1942,64684246671374755394920582),(1944,1085484072120484009),(1945,139103321694361),(1946,1139534415279661209),(1948,162181455118376),(1950,1139547610023174297),(1952,136905372541104),(1954,13872496542763753201720),(1956,891425031574052344718489354278),(1957,132506252083360),(1958,14020088509750865256508),(1959,136904298823840),(1960,7505115550093248009750285254524978),(1961,136904298946720),(1962,136904298463389),(1963,61479310120983581885907971940762877992),(1964,91276187042908412123127846),(1965,1139544311153205436),(1966,132505983983792),(1967,139103321718941),(1968,139103321694353),(1970,132506990272657),(1971,139104060121269),(1972,111829881547431942942285874),(1973,8633913992795529773222),(1974,70729023460506727251017897),(1977,1139543212647915689),(1979,139104396075057),(1980,1139547611097522349),(1981,76473745650166568704188588),(1983,7261399777570449922909246547361830),(1984,136904298438801),(1985,1085495617529675945),(1988,9150688575524651630772),(1989,76473708765680674817933492),(1990,1121520017038999712),(1991,123709823328401),(1992,65288746582760457151651976),(1993,111830250545370408986271794),(1995,9298001285247925452954),(1996,911198831170329092483483123760),(1997,932341891634348167),(1998,96768164479022),(1999,3288653839),(2000,130304208887976),(2002,1080992567254663265),(2003,108202661326189092844003375),(2004,136905372278929),(2005,932341341542989959),(2006,9298086840444423774301),(2009,71031291808897980798419078),(2010,842269349196734606),(2011,824254950418817166),(2013,9335137985368885264541),(2014,299616854830379204539733868584),(2016,1116992772810154000),(2017,6490985146439458115533167367938080),(2018,626472622208528145703354466485),(2019,9298140877039728304144),(2020,1135039057962598461),(2021,981870491076804751),(2023,3099395317540793491503),(2030,6383294111765278867592),(2031,846779545893945483),(2032,626446022704158281875865084041),(2033,7637672708777528352904),(2034,119857237680263),(2035,6490995067489639504845258354974752),(2037,4612122918723365871656),(2038,66498483964537087903039633),(2039,55617266144289887205113992),(2041,65288783476248604570755222),(2042,1837537373954220111),(2043,132504641413265),(2047,100615582834826),(2048,13872496536165609562167),(2049,103916399558813),(2051,1139540462795194525),(2052,111829881506892948957519927),(2053,720655664367935503),(2055,132506990313617),(2056,139104395698349),(2058,128105185681579),(2059,108203104088588605979025455),(2061,8855491099955487432747),(2064,1053939631262097546),(2066,9298122867041077305433),(2067,129756197945441),(2069,76473450479738993033724076),(2073,1103514962096447634),(2074,1035937327380496551),(2077,11585046203638290464813),(2078,9335142502161846821044),(2079,9150598488137263218840),(2080,1013430323420274833),(2083,76171182140359338062487722),(2084,8486484144393913065499),(2085,842273747645841542),(2090,9298167937122211668057),(2091,9298212923639857995875),(2092,8707921662516351344815),(2095,119857236893723),(2097,6494033124652764766344),(2098,36574175471422334178689049),(2100,11142342361366476963878),(2106,986391133134340230),(2107,76472638732920062094139546),(2108,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc0ff805d0961 0x1bec06d8189153a 0xc435d86b5189e 0x13d428486390c2e) (w 0x297c50e8b810c6e 0x78c0a18a8b070e 0x6e430b863709ea 0x47c3cb81c10fce)) (q (w 0x297c0188a1d17a2 0x17652f86b71702 0x17438e8b1b12b5 0x1a0c57d8dfe81b7) (w 0x22bc0708902823f 0x27bc02e41438e3a 0x844104831a8373 0x78e2ad8c4e8383))) (q (q (w 0x1f8c60185390a39 0x2fac22e87d10c2e 0x78c3a483db187a 0x287458c80db14ba) (w 0xc4386805d09a2 0x15b462540db9746 0xb6c38e890283f7 0x50c66d87d90f1a)) (q (w 0x1d24362818b0282 0xf1452e81e30b9e 0x2c643e485b50796 0x7ec66080db0716) (w 0x13440188a1d0e16 0xc602e88df0372 0x33ca06dc05d1636 0xc450e80db0ada)))) (q (q (q (w 0x28bc52b403180ba 0xc642180310cc2 0x1762b881730b39 0x36e31b862d1691) (w 0x36820a1c55b18a1 0x2d6c51081b98c72 0x295c3658843143a 0xc650280310b32)) (q (w 0x3cb20f1c6b911a5 0x74c0898111004a 0x9d418580370d72 0x24c20fec5ed0d76) (w 0xe54563423388ba 0xc5622e851e848f 0x194c37f90110945 0xc6e35c8af30db6))) (q (q (w 0x19541adc6390945 0x1174261431b8636 0xd6c6d08bb2872f 0x1adc35c831b1752) (w 0xd6e1358dbc8637 0x2bb434e82150e05 0xc6c46843cb8c72 0x118e1c28a7a887f)) (q (w 0x17ca242c05b16d5 0x1e343874493839e 0x129e54886ee893b 0x237a258c259048d) (w 0x249c3f185830466 0x8ce016803110de 0x3b5227acd8110dd 0x20c227fcedd053a))))) (q (q (q (q (w 0x2f3438745118062 0x1fc01780a88a2b 0x151e59388728a33 0x27fa2afc56f1fd9) (w 0x1652019c03301de 0x7c08545698a7e 0x160e0e580aa8adf 0x163e199853902a9)) (q (w 0x9e209bc1370715 0x21ca2f4c185030e 0x1c4c2534663948e 0xccc28a44a78c32) (w 0x1a763c287aa8d37 0x1b6e19986851be9 0x1b8e1248a6b0489 0x1bde2df880b10e5))) (q (q (w 0x10c421983e71a99 0x1c3606582a88e17 0x288439cc50d16e1 0x12c23b9cf8f0e93) (w 0x127416b44b18e42 0x29023cbc281093b 0x7d446247a58162 0x18cc1f68a4e8f5f)) (q (w 0x16762b8859c87db 0x3dea3d9c1ab1f55 0x20dc37f47bf830e 0x7d457647d1869e) (w 0x17362e684348fab 0x3c5a3ebc1bd17d1 0x5c455347e783aa 0x201e1698f4882e3)))) (q (q (q (w 0x195412785d11309 0xbe44b0480d8cb6 0x151e1ed8546903b 0x148a40fca5511c1) (w 0x236c46f845d07b6 0xfa410c8d111aa 0x13243fa403f870a 0x104c5eb48238d86)) (q (w 0x104c215484396fe 0x222e20283e28827 0x134e26984d70f6d 0x249e3cf885316a9) (w 0x173a2bbc43d0aed 0x26da498c6bd0b6a 0x14424c2c11d0672 0x25b24f7c1630672))) (q (q (w 0x28161c989ff9436 0x27601c809d02b5 0x21920adc33b1531 0x18b452748658d0e) (w 0x97413087dc941b 0x32d2130c37b06f2 0x10cc2cf85a1078a 0x6542e147dd8862)) (q (w 0x114c6bf41958b5a 0x285617283308b5b 0x1aba50bc24f048d 0xb443742e385c6) (w 0x20c2fd4a198062 0x151446045fb8b3e 0x198c3034a1b92ca 0x28762c088d48cc7)))))) (q (q (q (q (q (w 0x91a52ac2f51229 0x29760168a578062 0x297e2d0850d1cf9 0x25b45b78a1d11bd) (w 0x234c268802d0062 0x2e346088c85071a 0x106427e904114be 0x29ae7c785a10f92)) (q (w 0x238447185fd10c9 0x237c469845d0a3a 0x1de43f1823511aa 0xc446d870f10de) (w 0x23322fec02d0a72 0xddc17a8a758d82 0x22cc1a4870f0f52 0x238c016803111c2))) (q (q (w 0x287c53585fd0a1e 0x13f469a9041049e 0x1c47c785a10a1e 0x297c21885fb1196) (w 0x17f660f8bda8bf7 0x19d419586b30a61 0x2862359c6b50cee 0x232a52fc66d04b6)) (q (w 0x1a1c3364a6b84d6 0x25ee146897a954f 0x25b21d4c3a90b9d 0x9bc6a14ac78e26) (w 0x24ce317893295a7 0x56c37784910d29 0x1a561ca88610676 0x2bb48158213198d)))) (q (q (q (w 0xfdc0fb861495e7 0x2c062ad8b1e83ef 0x3892585c035021d 0x3dcc6634b2782de) (w 0x2d4e1aa90069677 0x7d412481c31385 0x2b6056873496ab 0x2c425b2c0c71f95)) (q (w 0x2c46084810d079a 0x26608780990219 0x32825b6c12502a1 0x9125b8c5070a1a) (w 0x2dd614c8deb1c26 0x248448f8f691231 0x235a5c0c91b124a 0x2a044a44b8582d6))) (q (q (w 0x2eec0b98f8c9503 0x1bc43284b899a12 0xe5a5c9c8dd11c6 0x105c7284b958726) (w 0x29410b81fe973f 0x2ece6cf88c09747 0x2ef6018836512d9 0xdea4ecc9d91235)) (q (w 0xfc43084bbf9f92 0x2f1e52288d68c23 0x1ddc727812914ed 0x29fc52f4a7782ba) (w 0x24a252fc8df11b2 0x126423d49298e36 0x1ea44e688dc979b 0x2f5e07084c097a3))))) (q (q (q (q (w 0x2e3a5ecc5c70cb9 0x3db40c44bdb99b2 0x6bc81a89c897c3 0x167c6748a20835f) (w 0x1c024e4c5a1144a 0x2a25f2c6c71cb2 0x158c64c4be980e2 0x17b62f68e2a97d7)) (q (w 0xb7a5f6c32305c1 0x61c6e24bef84de 0x2fee75a838a97ef 0x30267028bf70c81) (w 0x2b9604383ad15c9 0x20061c386a31001 0x3552605c4d90b29 0xba2606c38708d6))) (q (q (w 0x304607781a5060e 0x29c052802f02f1 0x307e0408cd89833 0x406a533ccf714cd) (w 0x3aac3bb4c3784b2 0x6be0d281ae9877 0x312a611c3551845 0x1c5c27c4c3d8ac6)) (q (w 0x1c86390886a89f3 0x15a2435c3691389 0x5cc2af45698e2a 0x10638d80408abf) (w 0x2c9220cc4191105 0x1c58348838e22 0x17ee0ba85fa938b 0x41a24f2c36113c9)))) (q (q (q (w 0x1c7445b4b0786ca 0xc7635d831c916f 0x19ba592cbd516fd 0xd844f7466f870a) (w 0x56e1b0815a93df 0x2dc2411c6b91045 0x302431e4b718a1e 0x299e0018a668c7b)) (q (w 0x2752234c4691645 0x1c544f549d58e26 0xee1c3803a8e2b 0x7f2277c02d09dd) (w 0xd947e141fd82de 0x2c8e0188bbe93d7 0x27b25dfc3651fcd 0x5bc1fc47238e46))) (q (q (w 0x1c6e38d889087f3 0x2f2a38ec71d1019 0xc41bd480d86de 0x22460fa824886f7) (w 0x271a020c6cb0081 0xda42c347198e32 0x161e388886486d3 0x18c20adc71702b5)) (q (w 0xe8c1c5463183ea 0x1c5e11186428e23 0x3ae2341c6b30d05 0x136449446b3810e) (w 0xbd4466486591ae 0x1f5e12887d69253 0x235c1bc8a031815 0x27b62cc88d6938f))))))) (q (q (q (q (q (q (w 0x237446c82e714f1 0x2382501c8d311c2 0x1bda5e5c8d51f26 0x1bde4a4894f1502) (w 0x6224a7cfad1285 0x191453d4bd588ca 0x196c80a86548c8b 0x552604cda30c5e)) (q (w 0xbfc48a435d86ba 0xd544364c3f913e 0x311e051827a9883 0x1b8a628c63917fd) (w 0x15c2004c5583da 0x14003808a8803 0xb6c15780b498bb 0xb441840b585ba))) (q (q (w 0x5740ab8776855f 0x25444bb8cfe98bf 0x238238fc71f129a 0x29544784c659252) (w 0x23fc17a896894ab 0x31a6479844118cf 0x31ce46c8ed311c1 0xe0a643c875136d)) (q (w 0xbd427c4c899812 0x2374132887c9943 0x330e0768c12995b 0x332667c9890fb5) (w 0xd2448b40cd81da 0x1ff245aca71116a 0xe4c25e47fd8d3e 0x2bc6578824c94e3)))) (q (q (q (w 0x14da66bc0871555 0x2c5a670c5331b22 0x3e8430a4ce3878e 0x311458b4cef8c1a) (w 0x12f617384bc988b 0x1db22cacff50b29 0xc6418b8049040a 0x226c17f88e0840b)) (q (w 0x22cc19c88108edb 0x4fe1df813e99e3 0x21e2679c3551065 0x21e60aa832b094a) (w 0x2f7443c81251c15 0x33cc5c288330ae2 0x1c0a43ccef302ba 0x374c0844cf59ce6))) (q (q (w 0x33de06180bd063e 0x234c22e808309dd 0x15d44c488d50152 0x42c46f85390ace) (w 0x3446c28c411a6e 0x33ee1aa8e9b000a 0x33ec67ec5190011 0xc43bb8355185e)) (q (w 0x21e43b980371de6 0x3be44d4487982ba 0xddc2a5858d1952 0x1a4451d879f15d2) (w 0x129c50c83950d26 0x2374018802d11b6 0x152c4eb82448a97 0x7140e888e10cba))))) (q (q (q (q (w 0xc4411482eb0616 0x33dc10641c591c6 0x224403f8e0b08ee 0x33de0ae8ef3006e) (w 0xb7c4708c650a95 0x134450288d90d6e 0x44c06f8fff11a6 0xb40e28c131986)) (q (w 0x235c018803711c6 0x5743bb80d1000e 0xdc054808311a2 0x383405441c582ba) (w 0x21e41998cf7038a 0x57477988d7006e 0x20c81388d6838b 0x240688155169e))) (q (q (w 0x60c03f807b08ee 0x3a6c0ae877711ae 0xdc43c81c50152 0x23820e2c15d1de6) (w 0x3e3c29c80fd13f2 0xb7e471802d11be 0x424283850f13d1 0xa9c6c280bb0216)) (q (w 0x22cc1a482df1a66 0x382c01b88e31a6a 0x34d41af42df9de6 0x5740e2818305be) (w 0x378c34e41c590f2 0x2f4466855f05e6 0xb419590790502 0x49401880071136)))) (q (q (q (w 0xb7e002815d1066 0x62c17987970419 0x1fc12288cd1422 0x8a444889d7149a) (w 0x2a2283c311005a 0x3bcc50883310482 0xd3480181c70342 0x21c450382d70502)) (q (w 0x62c0cf88cd05e6 0x226c0189003005a 0x234c4418e468343 0x2384016839510a6) (w 0x157e6f086028a97 0x238417f86c30a95 0x15522a5c8e30d6e 0x3a4c27684e50822))) (q (q (w 0x29fc4ac858b0c06 0x139646d802d11be 0x234c3c284df1409 0x139435f86c10aab) (w 0x75444d802d05fe 0x1bc42a388d489cb 0x139447087891ca6 0x15fc51d854b11b2)) (q (w 0x75404188d110de 0x236c0d082450496 0xd348018ef30a0e 0x1624018883302c2) (w 0xccc67988e3170a 0x68644d802d02ba 0x1fc0ae801b0151 0xb7c004807f0496)))))) (q (q (q (q (q (w 0x2382272c1a1185e 0x13945c245078e32 0x2e140d082de89cb 0xc9c15f815085bf) (w 0xc9e09481f300c2 0x1b0c7aa850711b1 0xbcc3d5878501f6 0xb41408299119a)) (q (w 0xc413888dd1136 0x5742728ef3170a 0x238c2b8873a81f7 0x40fa283c6170de2) (w 0x236436183a90d6e 0x180c3288a7f0ba2 0x21bc439857f151a 0x152e46d802d0b6a))) (q (q (w 0x23646328e030e31 0x1af436088e10d7e 0x141c2a5802d1eaa 0x3ec19481d50476) (w 0x2e1416f83270012 0x9c477988dd0062 0x226c0ae84e5049e 0xbcc24e40fb8342)) (q (w 0xa6476e88cd0316 0xca400480310502 0x346c0fc8ef3024a 0x8a407d89d71d36) (w 0x68444d8311005a 0x23947c740fb9066 0x15143e486b111b6 0x30405d88d50132)))) (q (q (q (w 0x382c4718115025e 0x3ed404188dd11a2 0x143c47041a18312 0x30c05e80fd0132) (w 0x21dc662833111be 0x238c0f5802d0342 0x2660c48fb51c16 0x26456681070b41)) (q (w 0xd4c11183330cb6 0x2a4457440998312 0x1ddc04c88b2820f 0x32d204cc15d01f6) (w 0x25f42d08f8f0e72 0x196c52786f08343 0x21bc51d86f30c2e 0x1ce429c8b2116d6))) (q (q (w 0xccc542802d1f1e 0xb7e01881a111c6 0xb7a193cb9f014d 0x3ec3bb8099069e) (w 0x3ed4193409982ba 0xff216fc97d0106 0x18e5cf806b00c6 0x10045908ec90011)) (q (w 0x2ac053803900f6 0xb7c0318e9b0a32 0xb408340639d36 0x196c30b8a9880d7) (w 0xd242a2806b11ba 0x3a6c46a88db005a 0xb7c3b988e285bf 0x2a1400442df8062))))) (q (q (q (q (w 0x18c28c82df1b96 0x3ec3bb88b30132 0x6140e2406382ba 0x1514035409981f6) (w 0x1ac82088d480d7 0xd2446e803111b6 0x1adc1cd406b91c6 0x16cc437825b0cda)) (q (w 0x1694140829d11be 0x1ac4eb8e8d0652 0xc4188802d0452 0x3bcc13482710ee6) (w 0xb443b810680d7 0xd3c47180310666 0x9c477988db11ba 0x2bec6328ab8820f))) (q (q (w 0x3a3457c8031005a 0xccc1a7810713ae 0x9c41348ef300d6 0x22cc3bb8063049e) (w 0x57407d83110452 0x13fc77340638132 0x9c477983290012 0x275c74d81f91a8a)) (q (w 0x235a035c3110452 0x143c57481078b22 0x37c16c8c6506e2 0x28ec5038e570212) (w 0x244378871005e 0xa6414d82bb119a 0xc4016815d0502 0xf4c4be41c581ae)))) (q (q (q (w 0x151c2bf88d10c0a 0x236c018802d10de 0x400c03588e30de2 0x4b446a80630132) (w 0x714194832b03aa 0x1ac46d88e311ba 0x18c04c9003185e 0x146450841c581f6)) (q (w 0x3bb458841f984e2 0x2b440aa80690536 0x9c40fc81510656 0x3ec0ae80d7038a) (w 0x2640319003185e 0xd6c772863e838b 0x7ac03382270f9e 0x30bc0e28ef30312))) (q (q (w 0x264801806b02ba 0x3445b6406b80c6 0x3bc6328960838b 0x44c084868509a2) (w 0x2384018802d059e 0x1efc0c38e0903f3 0x42406f87aa844f 0xaec16fc8cd18ca)) (q (w 0x2411382810532 0x30bc018802d024a 0x89e80187bf01ae 0x2b44140829905bd) (w 0xb43df82270b2e 0x89e06b90030062 0x2408480251db9 0x8a44eb8d451ba2)))))))) (q (q (q (q (q (q (q (w 0x9c404e82270622 0x27606b9003185e 0x165c508802f03f1 0x1efc06b82c1058e) (w 0x3a6c0c38df51d36 0x33ec61880f683f3 0xe45938f910a32 0x35c0188bfd1eba)) (q (w 0x89c69b8cfc844f 0x30bc06b809d03f2 0xbc640409da006 0x6243e7800900fe) (w 0x1ac617809d1de6 0x3ec04c80632006 0xb42aa406382ba 0x2eec6f1406b9136))) (q (q (w 0x27665688308133 0x286207dca2f103d 0x23743f081f99476 0x22cc51088e30a72) (w 0xb407e42279a12 0x5744fc88328583 0x14e416088de85bf 0x238c35e86b711c2)) (q (w 0x288447183491442 0x3f2193cd091166 0x238c29c802d0692 0x28844708d091166) (w 0x3234468435b91be 0x13ec65a88d318ee 0x2c8446a802d09a2 0xd6c46f832711b2)))) (q (q (q (w 0x139635d835a893b 0x9644358b8b0a39 0x3af446988cb08ba 0x1bcc46d86170d72) (w 0x1de42d983490fc2 0x2b1c3f48851119e 0x1d041ca886111be 0x2374389802d0e1e)) (q (w 0xd6c27288cd11b2 0x238c59088d50a72 0x342445983271442 0xc424e85a086b7) (w 0x21bc5e9892e893b 0xc424e815d0692 0x238c29c802d06b6 0xd6e68488b31442))) (q (q (w 0x14e4279449d8d6a 0x3ec68488b311c6 0x2c5c30b835b0cc2 0x2a445108327093a) (w 0x2884016866101f6 0x1afc1ad40fb86b6 0x3a244808af0893b 0x275c1068cc513c2)) (q (w 0x2382272c8cf1196 0x2d2279ca790d6a 0x64c27983990976 0x46c36088cd09ca) (w 0x1474290811510ea 0x14e45bf8b2507a6 0x34244598b2111aa 0x236456387e90cc2))))) (q (q (q (q (w 0x202c387878d064e 0x238c46e871310e6 0xd6c07d802d1442 0x13ca05ac49d11a6) (w 0xc9c46c8a750326 0x237438988731016 0x3ec0168a2111c6 0x2b4706411b86b6)) (q (w 0x109c43e857707ba 0xe2c0388481088a 0x2b6a056c8e51386 0x103c0e08521009a) (w 0xcfc43a8c871022 0x63c0cb80ad119e 0x1b0446684f30316 0x2344173811b1196))) (q (q (w 0x14e424e88d3016a 0x34244598b2111aa 0x236456387e90f8e 0x1d041ca8861064e) (w 0x1c4c439880b0e1e 0xb451088e311ba 0x236a056c35b01f6 0x2b607d80ad044e)) (q (w 0x15b42b88e4502bd 0x46e6f788de816b 0x42a0afc3931d9d 0xca20e0c111058a) (w 0x249a113c32d16ca 0x77c4db42c589be 0xd6e17988a4864f 0x235446f82e7072d)))) (q (q (q (w 0xf761378dde872f 0x27601680310139 0x237447082e7101d 0x61c35d8f88881f) (w 0xd4c5b3449d98fa 0x12742b8855b0432 0x13961a98187207a 0x40f2279c6bb18c5)) (q (w 0x3e6227fc353030e 0x2a3446e82590466 0x1aec51488731196 0x45429c80310d8e) (w 0x1534016832d00a6 0x13cc27f86170432 0xd4c24e85710ab6 0x24ac0af893c8467))) (q (q (w 0x2462279c945127e 0x246c4928b310d8e 0xcb408a802d0466 0xd4c01884ff0432) (w 0x139424e855b0a72 0x1aec35642198d8a 0x86636083530432 0x168210ec21d188d)) (q (w 0x315c58c42338bee 0x13961638b3e893b 0x22bc44a877312a1 0x58e0b0816302ce) (w 0xbc46838f590e5d 0x1d41b4416785da 0x38c6c144ff83ba 0x142c35b8b8e8a0f)))))) (q (q (q (q (q (w 0x103430045058a0a 0x6dc2df4405880a 0x167c727450b837e 0xe24499454b82ba) (w 0x15562b98f5a8a9b 0x26cc3cf82d30fe1 0xcec0ef83951032 0x243c2d3890c8aef)) (q (w 0x18fe6f888fc8bef 0xe2a34ec1df10d5 0x1852358cc8f157e 0x1f1c21346b5968a) (w 0x331c59d82768d7b 0x1cee4f0820c8e27 0xe0a3cbc7391641 0x405a3dfc62d17f2))) (q (q (w 0x1ee4216480f8ba6 0x19260c58e670c92 0x32ba3dcc1731735 0x21c56148118ba2) (w 0x4b44768246903f 0xc4175851b15a2 0xba228dc24b049e 0x21460d382991d16)) (q (w 0x10d4192802705d1 0x3eac04386c119c2 0x18644ae4877834e 0x3b8446d86051356) (w 0xc401682e9063e 0x3a2c36286bb03aa 0x9bc46e8873148e 0xc401688510312)))) (q (q (q (w 0x21c1258fab03d6 0x237c0d386c1103e 0xb428d887707a6 0x146e3608087034e) (w 0x102410887c107c5 0x6741a288be87c7 0x6dc1f186030b4e 0x1de411a89b3008e)) (q (w 0xb44398a470e1e 0x1f0c44541b78566 0xa0433884610e6a 0x7542ff81e10652) (w 0x91c437825b036e 0x237c01688310666 0x118466641b791da 0x142c0ea8adf0652))) (q (q (w 0x21cc40585a71356 0x23641f1c86f04b6 0x20c419982470566 0x23b40db88d311be) (w 0xb428b812d11a6 0x6741f188de836f 0x7540ff820311a6 0x20c41598333065a)) (q (w 0x1de446582d1048e 0x352a0cec0310e1e 0x23b42ae8531179a 0xf9c0ce815d1c9e) (w 0xb440db8ce107a6 0x232c362800b0062 0x107c360802d0a36 0x185c5ce85be833b))))) (q (q (q (q (w 0xf4c4d586010456 0x224c44685a716f2 0x6741278b0904ae 0x1b144398a471016) (w 0xc4016851b1196 0x67674b88db0d82 0x23720dbc0811cd1 0xf4c5238e2316a2)) (q (w 0x338405488730532 0x236c53f88e315b2 0x2364096802f00c6 0x5740188a4902d6) (w 0x252c5408d6483ff 0x164c29843e3929a 0xf8a28bc55d0b36 0x7545238a8304ea))) (q (q (w 0xbc4d580a910e6 0x145c5c2894b1292 0xb40968ce107a6 0x6dc36280810062) (w 0xf8e36088df02ba 0x20cc648802f0271 0x5740ff83e30eee 0x6dc3628081005a)) (q (w 0x3fa0ffc19d0d82 0x2e4430040ff8102 0x21cc523880b0b4e 0xc446c88db11be) (w 0x40845d143e387a6 0xe34324802a8a2f 0x21cc523880b07c6 0x236c46f85a716f2)))) (q (q (q (w 0x1b14016803111b2 0x3fc04088dd0d82 0xba207fc081159e 0xf8e12382eb1d7e) (w 0x1aec28dc84716f1 0x1b1407f8593983e 0x408207fc19d036e 0xba419682991de2)) (q (w 0x91c41882eb0666 0x2a4051824f00ce 0xc4014801d004e 0x166e01680810866) (w 0x232c28b8b611371 0x92c7da8ef08bff 0xa0414c8f510bfe 0x1b14437825b0102))) (q (q (w 0xc3a324c031005a 0x2b64174824b04da 0xa400e80270c92 0x166c0b786bb0866) (w 0x211a187c6c10102 0x33841878c1f0d76 0x1b040db86c5025a 0x10c2187c1ff033a)) (q (w 0x1b142c9459b908e 0x25741a488be8b27 0xc00280fe8c93 0x371c7708b7281ff) (w 0x17fe32385ff0642 0x1f0658b8e2316e5 0x17fe11485ff11b9 0x3eac125831f1dc1))))))) (q (q (q (q (q (q (w 0x5743e085ff1196 0xa6407f85fd0272 0x7401386bb05d2 0x6dc36083a30052) (w 0xbac5bc83e71526 0xc002819d0102 0x140ce80810866 0x3c4446540ff8006)) (q (w 0x1ea41278bbf0bff 0xc3c2c9870f048e 0x204018802d03fe 0x1400181b701fe) (w 0x3eac5e888ca83ff 0x93c60c806f042e 0x3fc0408777048e 0x1c3c0ff8beb0006))) (q (q (w 0xc3e360802d0062 0xc3c7138e0516a5 0x1b040ff8beb036e 0x1ddc50b8c18861f) (w 0x1aec58b85fd1ce6 0xc4016830f183e 0xc36280ff0102 0x1a6c5f2430f83fe)) (q (w 0x16640ae8b1b183e 0xc3c2ad8a2502ea 0x2fac07f8031005a 0x33d2187c6c103fe) (w 0x93c19980a519aa 0x1ea40ae837d06f2 0x145c713870f0272 0xc3c0d3801b1626)))) (q (q (q (w 0x6dc07f81ff17d6 0xc018802d0102 0x14001819d0d82 0x19b422e836681ff) (w 0x182c6e8419d8ce2 0xffc6d781ad0312 0xc1c283a30856 0x6b435d85f4835b)) (q (w 0x74436085b301fe 0x1aec2f941ad8d8a 0x6b636281d1035a 0x183c30b865111b9) (w 0x1de4417823503aa 0x2ebc387839500e2 0xe8c465887f0866 0x17c424986b3070a))) (q (q (w 0xc401686bb0be6 0x6de2e886c10b66 0x392c2fa81cf1415 0xc36281b70d76) (w 0x8c3fa41ff81fe 0x1b140db86bb03fe 0x3e4c44b41ff81fe 0x238a187c889112a)) (q (w 0x96c46f83679796 0x164e469849390de 0x7c01082e90502 0x1aec01887130866) (w 0x3fc0d681b71b5e 0x207c36086c50b66 0x124a2f8c02d03fe 0xa043ef88d3005a))))) (q (q (q (q (w 0xe8c014802705d2 0x6dc35d81ff0be2 0x1b0436280ff0062 0xe6c6394029835a) (w 0x6de0ae8f54835b 0x6dc0d680b50a95 0x237c72788dd11da 0xe54123885302ba)) (q (w 0x1b04018802d1612 0x115a05ac2eb0d8a 0x69c7d5824b03d6 0x2d605a88cb010e) (w 0xc7c7708ec714bd 0x9c0c282e90502 0x1aec0f5843304fe 0x69c7d5881f0496))) (q (q (w 0x2d436286c1010e 0x23547b488da83ff 0x96c469845791b2 0x1b14018802d10de) (w 0x124e36088df01fe 0x24022a5c01f159d 0xa042a582e90042 0xba2249c0b50926)) (q (w 0x287c67941af835e 0x20c46c4815d1c9e 0xb41998ba10642 0x17c643f80030062) (w 0xcb41e981151679 0x740e945f38c2a 0xd9a0e9ccef086a 0x237c0e9860b1b8e)))) (q (q (q (w 0x75411a807111a6 0x21bc12d870f0ef2 0x17cc46f41d3805a 0x183c30b88d31f32) (w 0x232c05a802903a6 0x25b43f4827b10fe 0xc40168395105e 0xb9414c82810d76)) (q (w 0x16cc0ff84930be2 0x74e07f86c10d8a 0x7fc0e9854b035d 0x164a05ac6c5016a) (w 0x6be360802d0062 0x5c40b4c16910f9 0xa040d741d391da 0x1aec0e18b3b05d2))) (q (q (w 0x1054557827707fe 0x2de432e8655043e 0xa407f80030a96 0x1b1428d4029816a) (w 0xa440f808719b2 0x2eac5d241af816a 0x3eac66c86c5035e 0x21c07f81a70496)) (q (w 0x1aec05a8029103e 0x25445e0894c8053 0x2d64a888a705fe 0x259c10584911b7d) (w 0x419460282470dae 0x1c3c3d482ff0db2 0x250c205839510a6 0x6be016803111c2)))))) (q (q (q (q (q (w 0x3884391844b1cc9 0x22bc455853b1372 0x250c20581af114a 0xb41ca882f016a) (w 0x38c45c280ff0062 0x22a417f8722816b 0x2d44ad89571292 0x2d60168b851c62)) (q (w 0xe44206868908a1 0x6be2c08e21131e 0x1354710840d08a1 0x7fe45188ab09ba) (w 0x137c17f871911b9 0x22ac0ff81ae843f 0x2364470821f114a 0x2d42c488d311be))) (q (q (w 0xe545b7882f10a6 0xa40478031177a 0x1b0420f802d1196 0xe5449340b581fe) (w 0xc40168b851c62 0x9d458741af9136 0x3f945b98daf0c16 0x7420a817307fe)) (q (w 0x33642198b17207e 0x20407f800316f2 0x6bc47041ff8052 0x1b042d980b503fe) (w 0x235c26c8a64816b 0xe344708bbd16de 0x235401480810866 0x14fc2c341af81fe)))) (q (q (q (w 0x10541ff862d1272 0x24ac4968b170c2e 0x2de447081af126a 0x20407f800319b2) (w 0xa4360802d1196 0x5c460d8138835f 0xc0d7817516f2 0xa405a802f0102)) (q (w 0x5d42fd80a88273 0x2eb424f8710835f 0x70c0198c6d0056 0x3bc054821d04f2) (w 0x7fe040802f035e 0x20ac2258da90c51 0x8440c087370f6a 0x2c8c3248e21081a))) (q (q (w 0x182c1c58dc70902 0x238428b85f9137e 0x70c01583a31d9a 0x3bc46582790366) (w 0x17a40b78395105e 0x2de441882b30666 0x1ea4001824f06fa 0xb407f86c10e1e)) (q (w 0x6bc0ff815d0062 0xa4040802f0272 0x84c76641af816a 0x20c41998b79035e) (w 0xb401880ff049e 0x4e40ff816f02ba 0x2de20d7c0b50052 0x85c19641b3973e))))) (q (q (q (q (w 0x6bc05281b30442 0x3fc0ff816f1fca 0xa4040802f0272 0xf8a05ac6c5016a) (w 0x3ed4018802d170a 0x9c7db824b049e 0x20405a81a70866 0xe246f341398052)) (q (w 0x392c09c8ba51086 0x1b141258fab0006 0x20405a81a71dba 0xba207fc0ff0052) (w 0x4e622f8ebf0606 0x92c7da80ff01de 0x2d40d38fab1f6e 0xa635d80290102))) (q (q (w 0xaaa05ac3031fdd 0xe8c28940ff8d82 0x31b401580d9035f 0x3f740c481a50066) (w 0xbc3638777016a 0x1aec0ae8e4f0102 0x3fc174403381de 0x69600182b481ff)) (q (w 0x6ce1d1803507a1 0x7c2019c0331709 0x9120e1c003010a 0x7c60d381eb04d6) (w 0x1dda0ffc4fd1c39 0x33c02f42139c3a 0x1f44dd83eb00ca 0x1494326815a80bf)))) (q (q (q (w 0x85e0c28b1480cb 0x1a444b0848b0dd9 0x1e7c1bb8bb50f6e 0x19442ee839510c2) (w 0x1bba10ec395105e 0x2d3210fc3770c96 0x88617d82fd0da2 0x1a52123d0470c1d)) (q (w 0x25fc6548665109e 0x291c30c833d0c06 0x129c38787411346 0x194213bc3610676) (w 0x25fc13b86651962 0x291c546833d0c06 0x124438787411346 0x102c1b0833b094e))) (q (q (w 0x2f1213bc61902b6 0xbc420582770782 0x268c54687f10ca2 0x129c248870f0f52) (w 0x18640ad83610676 0x2660b9809884ef 0x7d41238ee71d35 0x9ee2b38ed684f3)) (q (w 0x3e3c2d085fb1eb9 0x4044356417582ea 0x1d5c09f42b58e26 0x153c4b687150a2a) (w 0xb960438a92827f 0x270a1b0c40d1381 0xb6a012c025003e 0x2f64219439185f2))))))))) (q (q (q (q (q (q (q (q (w 0x137c5eb43a38496 0xfae0fa883687c7 0x10360f5821917ed 0x11465da82f50a29) (w 0xefc27082b91349 0xde44d486d50416 0xe543cf88711302 0x69c0d480408927)) (q (w 0x127e0d58edc8353 0xf1c2cc84330285 0x2bb44f98c2b047a 0x194c5394143998e) (w 0x50c35d8b168a27 0x1f320a1c5b30c5a 0x2eaa26fc2ff09be 0x116c3384517870a))) (q (q (w 0x209c39287b10512 0x192c3158c01104a 0x11c008820f037a 0x399c11c89b3077a) (w 0x21cc405870f0ef2 0x198c204886f04b6 0xb44cb42898b4e 0x3f619f80fc88b7)) (q (w 0x145219fc687094d 0xc5a28dc0310282 0x1e343a088150f16 0x6541ea453b851a) (w 0x1d84210842707b6 0x10ec21b85911486 0x2ef443987e91016 0xe4c22a845d06ca)))) (q (q (q (w 0xd960b588a6832b 0xa3440a822b062d 0x108630b815a87ab 0x160645580e111fd) (w 0x35822c9c55b1081 0x622063c0c70cee 0x156c29845e98396 0x237c35f88d28be3)) (q (w 0x17d41e387f48be7 0x17f656d83168beb 0x237a315c669145d 0x308437e46498ce6) (w 0x19364118b828c97 0x262a332c4150855 0x291c30089e70dd2 0xc41ed802d10e6))) (q (q (w 0x2d5456081888cd3 0x237a339c1f51a26 0x32b452e4677998a 0x164a34dcc650d2b) (w 0x574820456d8ada 0x1dda2c9c83311da 0x2b47c746bf8b42 0x84c28688ed0d83)) (q (w 0x1ba641987770427 0xbec17e86231e01 0x1edc654803106ee 0x1c464fb86c08c47) (w 0x56a109c2131065 0x1fc446747138b22 0xc4402471591c6 0x1d86747895e8eaf))))) (q (q (q (q (w 0x6ec14682ed0409 0x1e2e1358ea4840b 0x23823d8ca5111bd 0x198415547c19c66) (w 0xa7614e88de8557 0x237a14fc29f11bd 0x1a7c46f46a18d42 0x16be2d788de8d3f)) (q (w 0x16d23e1c9e111bd 0x1a0446f45b58cc2 0x19ee33d88de8d03 0xdf233ec67d11bd) (w 0xc41bb437d8062 0xaa633082a886ef 0x1b6236bc0310dad 0xc436946d98062))) (q (q (w 0x1b5601886d48da7 0x11ea237c46f11bd 0x198423f447b8cc2 0x11d623a88de88ff) (w 0x237a33fc67f11bd 0xc437646798cf2 0x1bce01886f28ddb 0x1bba328c0310ca1)) (q (w 0x198436446ef8062 0x19d633a88de8d93 0xde2151c2a311bd 0xc450043798062) (w 0x1e5633087948fbf 0x2b822d9c6610b65 0xc43a148058062 0x207e01889428e87)))) (q (q (q (w 0x2d723d5c0310f55 0x19845fa48258062 0xe560188394904f 0x276a418c03112c1) (w 0xc438748418062 0x214601888708e1f 0x25b2437c03110dd 0xc443948718062)) (q (w 0x21de0188cb690e7 0x30ca43cc661189d 0x32ec46f487f8cc2 0x222e3308c349113) (w 0x300a448c03118ed 0xc437048938cc2 0x228e3308c4a8dc3 0x237a452c66119c9))) (q (q (w 0xc447a48a79996 0x23963308d70915f 0x237a23ec66108f9 0xc44c3447988f2) (w 0x246669988de91eb 0x262a492c6611bd1 0xa9c46f49278062 0x24ae0188994854f)) (q (w 0x3b02356c6610d59 0x19846e349338cc2 0xb2e33082ca926b 0x266a357c6610d5d) (w 0xc43a6493f8062 0x206601888188e9b 0x26aa4a1c6611921 0xc44d949618062)))))) (q (q (q (q (q (w 0x12ae01884aa92cf 0x26d24b6c031152d 0xc44db49878062 0x26560188ea69317) (w 0x15f23e9c0310fa5 0xc42c2457d8062 0x110e01884428b0b 0x24de3308031126d)) (q (w 0x26624cbc6611539 0xc44de49998062 0x11a633084689337 0x3e2a4d5c661139d) (w 0x19847e249b38cc2 0x26de3308f50936b 0x17024d4c0311351 0xc402745c18062))) (q (q (w 0x26f63308ba6809f 0x10623fbc0310fed 0x198461e44198cc2 0x34e01880d29383) (w 0x237a12ac66104a9 0xc41b4486d90da 0x20a6018882886d3 0x237a462c0311189)) (q (w 0x198461344b7896e 0x13be01884ee939f 0x2cc20fdc66103f5 0x2cac46f49d78062) (w 0x27863308c4c93b7 0x1eb245ec6611179 0x47c46f47ad8062 0x279e3308d60823f)))) (q (q (q (w 0x27924bdc03112f5 0xc44f549e58062 0x986018826093d3 0x198a4f5c0311409) (w 0xc42a346638062 0x1ebe01887ae8a8f 0x3262410c6611041 0xc460549f78cc2)) (q (w 0x18f6330863c9403 0x1aaa4ffc03113fd 0xc44e346ab8cc2 0x28163308b80938f) (w 0x2faa505c0311725 0x19846144a298cc2 0xc433086f69487 0x29363308b708def))) (q (q (w 0x253a528c66114bd 0xc427a494f8062 0x1a0e34188de89eb 0x338252fc66117ed) (w 0xc44894a658cc2 0x29d662088de9227 0x26123fec7fd11bd 0xc428a49858062)) (q (w 0x1ae018806a8a2b 0x31ca53fc0311579 0xc440e4a858062 0xabe01882ae903b) (w 0xe5a2cac0310b29 0xc427f43978cc2 0x285e0188a1689ff 0xc9a2aac55511bd))))) (q (q (q (q (w 0xc413b43278062 0xad633082b484ef 0x87a0d6c0310359 0x1cec46f421f8062) (w 0x876018821c8e77 0x1c32548c6612065 0xc42bb470d8cc2 0x4fe018813e8aef)) (q (w 0x1032395c0310e55 0xc4228440d8cc2 0x124e018849288a3 0xa220a1c6610285) (w 0xc40ca42898062 0x65633082e28063 0x237a171cced11bd 0x1e5c7c7464b8c96))) (q (q (w 0x1e5e4e889108cc3 0xcb246fca0710a1 0x21c248cc9191496 0x26e01685450136) (w 0x4024e8c7e310dd 0x1a1c36a410185ea 0x2a5e17985149527 0x2a663cf8a2b06d9)) (q (w 0x396a52bc14114ad 0x2a7638187010c6e 0x2abe43985a71e15 0x247e016891f1242) (w 0x291c2a388570c05 0xe543cf485790e6 0x243c47a890c9243 0x34fc09d81569573)))) (q (q (q (w 0x2af62e98e668277 0x243c486901711e1 0x2b0e4258698957f 0x1ef253fc28d14fd) (w 0x21fa563c4cf08fa 0x28cc428487f965e 0x2772567ccdb159b 0xb0c0c44adb849e)) (q (w 0x1e8451d86ee95c3 0x2c3e01688708f43 0x171c32184150859 0x20c125865d0cb6) (w 0x21ec47588e08b8f 0x156c2b3824f04e6 0x2c46405887290f7 0x2ffc31c887b0cb5))) (q (q (w 0x261a43dca2f0c72 0x93c13588cb00e6 0x31440dc8a389627 0x2c8e80886ac962b) (w 0x196a43dc87b162a 0x58c4634b1584e6 0x231e1ac86ac82c7 0x2c960c383531269)) (q (w 0x2cae72782731d39 0x58c2d084d11061 0x1a141b18b2b0ae2 0x57431c87030dfe) (w 0x2cbc10d865a965f 0x287c5954b2f8c72 0x287e597815d15c6 0x31ea571c15d19d5))))))) (q (q (q (q (q (q (w 0x2ff43c74b2b8bd6 0x393c595c6391656 0x287c5718a1f0eee 0x1e3c0dc8bfc943f) (w 0x17ca3c7c8c70373 0x285c5ce48c79402 0x21444c082f50daa 0xd6437f8685143e)) (q (w 0xd2a1acc3630c72 0x95c4ca82ed0d3a 0x2c544f4889512da 0x256c38787a90ef2) (w 0x3764465835912c6 0x287c10182d10dce 0xd8c31c81b9027a 0xd643c78e4686b3))) (q (q (w 0x174458885be86b3 0x23ac4ad89cb0caa 0x232c57687b10b4a 0x331c127826b08be) (w 0x61c168836306b2 0x1e3c0dc8a1f0306 0x205446741b98c72 0x16fe19c899a86b3)) (q (w 0x212c40b88070d31 0xbb4178875d0e6e 0x1e3c50b865a8f1f 0x18e410186e70c8e) (w 0x214454f8809143e 0x94c7bf47b186c6 0x60c0f586e2900f 0xf2c18d838292db)))) (q (q (q (w 0x18ec589888e8797 0x1a8c21f86390cb6 0x169c2fb83530dfe 0xf2c36586390f62) (w 0x145221fc87b0b66 0x1ab45928a550666 0x10fc46c463b8c72 0xd8c50f82d10c76)) (q (w 0x41242df88be887f 0x2bb46cb878e8b7f 0xc5c17a811d03aa 0x191c19c89e502ca) (w 0x16cc50f82030dce 0x1c3c3a087a9051a 0xd8c4288a9f1012 0x21ec0dc843f0b7e))) (q (q (w 0x18ee2d388c0823b 0x1ab434283cb1765 0x1e3a1e5c6390dfe 0x145457682f50c76) (w 0x4741e58333042a 0x21444048a9f0b7e 0x191c2d9843f051a 0x6e450f82030dce)) (q (w 0x2c8a08ec87b06c6 0x144208ec11d1ef2 0x3a741278363143e 0x8565cb86d48373) (w 0x85458a85c11129 0xd8c50f88511302 0x1bfc6ec88cb0d0a 0x18e40dc83330236))))) (q (q (q (q (w 0x46c1688c65023a 0x18e40dc8333023a 0xb6477e82d68237 0x134406f8ace823b) (w 0x330c72b8c1311a6 0xe40ae8f6705c6 0xa7c08f41b986ae 0x1bd4277845308ba)) (q (w 0xb429c81b90c5a 0x333c469856711aa 0x393c5fe80391cba 0x6e62ba8b8502ba) (w 0x10c42fa80970cb9 0x70449d80c102a2 0xffc0c48e5d19d2 0x1c31686390df6))) (q (q (w 0x15d401c80d10ace 0x62204bcbfd1fee 0x36841398e5f1ece 0x25c41e865b0caa) (w 0x393c5fe815d1fee 0x25e0dc8b8501a2 0x6220dcc27320c5 0xe404b81b91fee)) (q (w 0x5747278b8517fa 0x64c46c40978eee 0x1e3407b82db074a 0x194c1e8870f004e) (w 0x210210acf6701be 0x1ed4409884d0d2e 0x117422a80310ebe 0x23442778853086e)))) (q (q (q (w 0x2ef467483950f8e 0x9c471188cb055a 0x235c01686470dce 0x134472783b711aa) (w 0x2e1428088d31856 0x2d6c2b385391516 0xe2c5c280390372 0x1ddc72785730aea)) (q (w 0x15bc046403182ba 0x52c0308c951c1a 0x852046c0ab0152 0x70472b88cd18ca) (w 0x9c471188cb1f22 0x6e42518031011a 0x5747278b850072 0x15d41c58097005a))) (q (q (w 0x1c62018c7770ae6 0x15c45c2408d89b2 0x23b43a480979066 0x17c461d40a98eee) (w 0xa7e22e839c842b 0xaa2090c12112f5 0xcac0aa82bf017a 0xd8e2a0882485c7)) (q (w 0xde21cec49f0011 0x24841bb43b785ea 0x2ba451d886e86ef 0xf461ca87f28797) (w 0x7a221fc619155d 0x157436e44558412 0x6960d280408adf 0x1c8a2b9c28112fd)))))) (q (q (q (q (q (w 0x393a2bac2f509b2 0x5c445945bf8ef6 0x232c12b89ef0c73 0x325474480f510fa) (w 0x351a07ac0c5003e 0x11fa31dcfff0d76 0x130a12ace7f04aa 0xb44288a3313a6)) (q (w 0x11fe06f845311a6 0x3bc46b804114c5 0x194c07a847e8ca7 0x3147ff8255119e) (w 0x18ec56684be81eb 0x37c01680f5151e 0x133436288d308a6 0x9562d08e4e81eb))) (q (q (w 0x244223fc5a11709 0x16c0a9463b8962 0x347c2cc405180a2 0x3142a580f680b7) (w 0x41544b740f581ea 0x3d626680f482a7 0x152e52289d511c5 0x1460ae80510eed)) (q (w 0x194e46e8c650961 0x23343a4c98711b1 0x1dee14084568ebf 0x1e1446889eb11b1) (w 0x3841c847b1805a 0x204e554837e8723 0x14542888491056d 0x236215bc4a70796)))) (q (q (q (w 0x1dfc4d485bb1c8e 0x1e1417c839107c6 0x1c3c3c682d11136 0xbe6016887116de) (w 0xbe21e5ccad0fbd 0xbe636588d31a8e 0x23b2288c0631c9d 0x81463045bb80c6)) (q (w 0xdf23bfc33b09f2 0x2c5a412c2f51eee 0x19fc298483d981e 0x159c05448418ab6) (w 0x21be1038d00909b 0x69c1f290751f65 0x21ee586847a90e3 0x3bea44ac6f50b31))) (q (q (w 0x2a6c33848c1869a 0x121c19449218b7a 0x14cc6948132890f 0x270c5aa81b08267) (w 0x24ee23282a88363 0x26ba4cac5290e05 0x1f044c649af88da 0x31524c6c5391136)) (q (w 0x94c60041838306 0x2792107c20f04b2 0x1d4392416182c2 0xeec36949cb80ee) (w 0x2fca1ddc5d90b7a 0x305c41345d98f7e 0x244049837c8f7f 0x21cc3e283db084e))))) (q (q (q (q (w 0x24e016870f0f52 0x147429180431589 0x137426a8b470e9a 0x237a291c02d08ba) (w 0xb41e8474d805a 0x1c3e016870e87a3 0x13a23e2c5d91911 0x37da274c56706ae)) (q (w 0x2d0a46fc1891d7e 0xb41ca49d3805a 0xf461e88a00872b 0x1eaa4eac8170bc1) (w 0x1a432b47ab805a 0xb463389aa8caf 0x23d416a84c29357 0x1aec02742d5805a))) (q (q (w 0x285e0168a9693d3 0x279250fc5a712bd 0xb440f4a559532 0x275e01689d6903f) (w 0xe4601681930721 0x8da531c38d14d1 0xb411a4237805a 0x8e60168238846b)) (q (w 0xdea1bec02d06f9 0xb416c437b805a 0xb6e01682da85b3 0xb5a1bcc02d06f1) (w 0xb416e42d7805a 0x24be016892e85bb 0x2d2a516c02d1459 0xb44ac4a69805a)))) (q (q (q (w 0x1fee01687fa92b3 0x217a418c02d1061 0xb4428485f805a 0x21ce016887290a3) (w 0x2aca547c02d1785 0xb44484a97805a 0x2a660168d049123 0x337a54dc02d1541)) (q (w 0xb447a4aa1805a 0x249e016892691eb 0x2fc2554c02d1dd5 0xb44b04ab3805a) (w 0x26c601689b092c3 0x15ea4b3c02d12cd 0xb438c457b805a 0x26a601689a88e33))) (q (q (w 0x1f32391c02d0e45 0xb441447cd805a 0x231601688c49053 0x161a38ec02d0e39) (w 0xb445b4587805a 0x9860168260916f 0x129a4f5c02d13d5 0xb433144a7805a)) (q (w 0x151e01685468cc7 0x27fa3d7c02d0f5d 0xb44e349ff805a 0x1bde01686f6938f) (w 0x13d24a7c02d129d 0xb448944f5805a 0x145601685149227 0x141a40ec02d1039)))))))) (q (q (q (q (q (q (q (w 0xb40b34507805a 0x12c601684b082cf 0x87210fc02d043d 0xb42bb421d805a) (w 0x4fe016813e8aef 0x137a395c02d0e55 0xb424944df805a 0xa2601682888927)) (q (w 0x146a311c02d0c45 0xb419f451b805a 0x1d5e0168756867f 0x1142162c02d0589) (w 0xb43294451805a 0x295e0168a568ca7 0xeda2bac02d0ae9 0xb404643b7805a))) (q (q (w 0x10fe016843e811b 0x4022a5c02d0a95 0xb407e4101805a 0x2b160168ace81fb) (w 0x215a557c02d155d 0xb425c4857805a 0x2ae60168ab88973 0x4721bbc02d06ed)) (q (w 0xb431d411d805a 0xade01682b68c77 0x2742412c02d1049 0xb44c649d1805a) (w 0x1c3c3c682da805b 0x263647f88cb11ce 0x1412566c3950f3d 0x218c7b545058d72)))) (q (q (q (w 0x18c66ed863090c7 0x299a38dc6470e35 0x26ec53243a18742 0x39fc1fa80070952) (w 0x21f412b89de94cf 0x299c6c549df9196 0x2b3e029872694cf 0x1ddc47681a11065)) (q (w 0x22d415741a182ba 0x31944e388e0961b 0x243c6508962938f 0x258a588c96511fa) (w 0x2dbc5874b138582 0xc00385be962b 0x5747294b238e4e 0x7bc1d08b20964b))) (q (q (w 0x167c2ae88ec8743 0x1c9c03e815d1646 0x233458487489647 0x1c9c03883a100fa) (w 0x1d8c53381ef1196 0xe8633d8ca283df 0x325c1e381ef1762 0x15642ab8b2108f6)) (q (w 0x14dc00387630ab6 0x1d8c5908b0307ea 0x132c64b41ef87ea 0x235a1e3c3f50a6e) (w 0x3743c28e2f0fee 0x353c6cd83c9145e 0x3dc46981ef1646 0x1c5328a670006))))) (q (q (q (q (w 0x28e429b8495078e 0x10ac1fa85330ace 0x1c9c03e856702f6 0x3761fa853303de) (w 0x185c2f28c0f0769 0x112443b88e10856 0x218426b84d91342 0x21f447183951362)) (q (w 0x1f400180dd11ae 0x234c0f78b230e4e 0x14e41e3800714ca 0x29941d083f50a66) (w 0xfd400383c70a6e 0x3c34004407d959e 0x1cc11a40dd80fa 0x202c439407384ae))) (q (q (w 0x199c16c40f79cce 0x1c520f7c2f50dae 0x17fa16cc3950f3e 0xb6616c824f04b2) (w 0x1fc21d0ccad0e29 0x351c3b689a913ea 0xf1e1ca879f11c2 0x29741a382fd0e5d)) (q (w 0xe543cf8a9b055e 0xe5e1cb88d28793 0x34c21fac07f0f0d 0x1256043800315f6) (w 0x15c44678cf111a9 0x1c3c3a0828117aa 0x15660b4869489af 0x135c17482eb0606)))) (q (q (q (w 0xe8617583a089af 0x238c4bf8e37120d 0x17964288a9f061e 0x5740b480b511d9) (w 0xba414085e48bff 0x1fc0c484d70742 0x75436388d30d76 0x1e7c0018dcf03da)) (q (w 0x7c0d38087072a 0xc1c2ac43a1892a 0xe840c280ff05d6 0x1400f81a700fe) (w 0x13e446743a1892a 0x135e1ca879f11c6 0x3fc175830702d2 0x15cc1744307830a))) (q (q (w 0x135e26b82eb187e 0x5c445a8ec70ddd 0x218435d88e309ae 0x196c30b85ff072a) (w 0xe843e283070312 0x373c0ea81ed047a 0x69c00280030b66 0x1b14043807f0032)) (q (w 0xc1e73f801f092a 0x1db426f888311c5 0x5c40b4889b11c2 0xe861ca88530aba) (w 0xf4c46882e7084d 0x1f1c1d08e6114ca 0xc1c4698005161e 0x39fc36286bb0d8e)))))) (q (q (q (q (q (w 0xe86038807f010e 0x37ac5ba84870311 0x37320f8c1a703e2 0x7c0f882171ba6) (w 0xe840fa824500fe 0x33244d94427834e 0x1b1c13c887b0ab6 0x1b1417486bb0b66)) (q (w 0x9140f88217084e 0xc1c1d081f51cfe 0x69c002801f00fe 0x92c2f480fe803f) (w 0x214c16c846881ff 0x1b1c73f81f1872a 0xc1416182c7166a 0x375c07f82eb0606))) (q (q (w 0x9160d380050006 0x30fc17f897f1161 0x198459a81f111c2 0x39fc1408a91057a) (w 0x91417486bb0d8e 0x3fc10b824d03aa 0x144e180031bae 0x9160d3801f0496)) (q (w 0xac04f802f1651 0x27e32283850762 0x17ec3dc88331619 0x85c127809f17b6) (w 0x140018dd701fe 0x2bec35d86c50496 0x69c00f89c30d8e 0x351c448409f848a)))) (q (q (q (w 0x20bc7cc88d911a2 0x185c7388431072a 0x234c04f87730dfe 0x1b1c73f8a91057a) (w 0x93c12682e90d76 0xc6eb80ff042e 0x914362824b000a 0x27e0d3801f1386)) (q (w 0xbac272809714b9 0xc143638e7f03e2 0x93c04f82eb0606 0xc6eb80ff0496) (w 0x140d3801f1386 0xf341e2802a813f 0x238a0f8c5a1207e 0x57412681d509ae))) (q (q (w 0x270c35d86c703e2 0x2c5a122c1a7003e 0xb0e2188cd90c16 0x9140b888ed1619) (w 0x270c12583f5049e 0x176400f81a7013e 0x375c07f824d0586 0x1aec36285b30006)) (q (w 0x270c002809f1cfe 0x2c5a122c1a7003e 0x166443f860b185a 0x1b1c35d86c5049a) (w 0x39fc0d3801f048a 0xafc58542c3813e 0x69c18187c905d2 0xb1c0bb81f0858f))))) (q (q (q (q (w 0x222c1618b210aba 0x39fc35d86c7048a 0x1407f809f07ea 0x7c00189c31bae) (w 0x1494471409f834e 0x3fc35d8c3e81ff 0x3bc125824f14ba 0x69c00f89c3013e)) (q (w 0x1e7c3b6871481ff 0x5744198f55072a 0x3bc125824f01fe 0x69c00f89c3013e) (w 0x57404b859e81ff 0x7c63b68a5c812f 0x7c2122c333055d 0x3bc07f86bb012e))) (q (q (w 0x7c04f824b049e 0xf7c669401f834e 0xc5c0248318812f 0xc2c2848112813f) (w 0x7c6030800881ff 0x5ac0ae80a70a32 0x16247278e0d1492 0x30c106835c8587)) (q (w 0x126c66080eb146a 0x3ae06c81131826 0x5ac2c48df91c9d 0x3832163c26f02ba) (w 0x744163807f01d6 0x5ac01b8dab030a 0x1624727826f1492 0x282075ce2b02ba)))) (q (q (q (w 0x42c70680f103e2 0x36407584f7199e 0x29240b580371b56 0x5742c48e4f04de) (w 0x292401b8dab1e62 0x5741378e4f02d6 0xdc418b40a18b12 0x1c3c503874106da)) (q (w 0x25ea075c28d10a2 0xa24557416b822a 0x7c62c689d683a3 0x4fe1a4813f055d) (w 0x2c3a144c43709a5 0x238a163c3930d7a 0x27c41db42d992b2 0x14e43e6416582ca))) (q (q (w 0xc1629f85868607 0x393a183c2691c9d 0xbc0e0430b84da 0xb04470431981e2) (w 0xb0e13882c28743 0x37521d8c3d90581 0x32721e2c50101e2 0x2a544d443cd87de)) (q (w 0x6241d38aca87b3 0x109e03480670716 0x1ae40e586c70619 0xbc18c81110156) (w 0x57412a80f102ba 0x11fa12ac15d08fe 0x52c1e2430d82ba 0x109a0a5c5a31a12))))))) (q (q (q (q (q (w 0xc64088810b01b2 0x3c40a58e4f005e 0x1afc0ae8255061a 0x1b1c3af40f182ba) (w 0x1fc12788cb0d86 0x1a405180ab00e2 0x26243bb8e4f005e 0x3c6078815d09fa)) (q (w 0x20cc085c09902d1 0x3c6078814b970a 0xcfa12ac1ad11b9 0x4ac46d81570666) (w 0x1ddc0ae80611c36 0x49c297412b9c9e 0x3864004415788e6 0x55e3bb80f102ae))) (q (q (w 0x1c412789870911 0xb0c05180ab1196 0x3c4004806102ba 0x393c5c280390eee) (w 0x12cc46888d71c76 0x240ab807d18a6 0x2c9a161c77701e2 0x3b40688c531312)) (q (w 0x2e140ab85650586 0x238a0abce4f0eee 0x1ddc2398127042a 0xfbc06c8136824f) (w 0x159c030805100ae 0x57409388e30012 0x393c3bb8b8501e2 0x158409b405182ae)))) (q (q (q (w 0x574030805707de 0x49e7278777170a 0x15946298039199d 0x55415e835c826f) (w 0x34423980cd026e 0x3c40ae81270012 0x1b9c7278777170a 0x1ddc0ab8051141e)) (q (w 0x574621405181e2 0x14408580510aba 0x266a028c0510b26 0x3247f0410ba0be) (w 0x90c46541278fb6 0x5a442c8e4e826f 0xee4465415782ba 0x90e3638a3c842b))) (q (q (w 0x3b6215ec0831195 0xb0e0418b171ce2 0x233415d816b0199 0x1ef408686c708da) (w 0x2468880d70716 0x33c61889fd08be 0x92c126826d03aa 0x233c3bb80f102ba)) (q (w 0x29e40c581570106 0x10cc1c682c311ba 0x214440480830862 0x387446c88e102ae) (w 0x64c40a87bc819f 0x43417586c7119a 0x16fc086c0ed01a2 0x1e343bb80f102ba))))) (q (q (q (q (w 0x5ae46588d90e1e 0x436465815d0219 0x236c127869d0965 0x240308cb9014e) (w 0x33c465816b021a 0x57438787790f1a 0x233c3bb815701e2 0x22067ce1d11b2)) (q (w 0xe1401c8fe3199e 0x57470e8777019e 0x368a067c15701e2 0xda42e181d50b4a) (w 0x26fc6428071071a 0x4360c988511012 0x236c34e900b0971 0x1b1c4668193021a))) (q (q (w 0x574465870f0ef2 0xe2c03488d9119e 0x1ddc0ab850109ee 0x238a086c0cf09fa) (w 0x6241ab87bd0f06 0xdc13883070276 0x29c58e88db07a6 0x20c688897d0146)) (q (w 0x1440ae805f021a 0x1a447088d909a2 0x55c28084f70716 0x17e06784fd0eee) (w 0x17c5c280991065 0x7fc0a5405f82ae 0x436343885e819f 0xfc40048c311ae9)))) (q (w 0x43430b860d14f6 0x5742e98f4505d6 0x1ddc2d9814b01e2 0x2364028839510a6) (w 0x33c470868700be 0x21b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(15,1058469619772547207),(18,1058448728514551943),(20,963884132261617799),(22,136354274148449),(24,1139543211910078497),(25,1008920128266493985),(29,72845750544066088493457553),(30,4381495706021261461097490666356870),(31,1053970420540760265),(32,1035928528602734689),(39,9150666050926625734753),(40,120410953170977),(42,6309507128873035325576),(44,824256598410469415),(45,8302025744948450189458),(46,1139534415279661201),(47,9150621006685625860129),(49,102816082436129),(50,563012082002780192),(53,7896026202250874249295),(57,1360130521329647633),(62,14698537099),(70,4464621029226963460152),(73,3948013102775342137361),(75,13355924648407215857675),(76,123709487816849),(77,4612167953620597448730),(78,131951059501088),(79,1414163272303001611),(80,8892389085659045568545),(84,139103053250593),(86,15101305032),(90,55315034689386229911437448),(91,28110587807869520008265734),(99,134702389682331),(102,64987511238522682488291475),(103,15101255713),(105,29319845736440270149992480),(106,527418073891008798754985894024),(109,76473450488742895968469198),(110,1058466873409659014),(117,4243016879570600337430),(120,14429511713),(122,14161666199),(123,517972787999858726),(125,132506252452040),(126,4612231017210392829981),(127,75263159303789047847223432),(128,37783396492987537794793501),(131,15033147425),(133,8043483040905179914295),(134,41210834805106958201039452854767460385),(141,139104395567159),(142,767611684168065468537604784168),(143,74962403881174953736159346),(144,4243160996958571937803),(147,5131984484808391952485096879186065),(149,4543804511029077124055060066476065),(153,8117553791813754781834),(155,792727004046802990),(156,3793263735438554786575352534868118),(159,563003281882980378),(160,136351656902713),(161,626470506330039866771857858675),(165,14429650977),(166,121508719665298),(169,9298276029016866521177),(173,68726725247035),(175,886401642377635721902182555727),(176,1441184320109912089),(177,1139547055636545569),(178,36574249064727902658232346),(179,117276946601783268303298598),(180,10201727009),(184,15100780697),(186,1085491219147202705),(192,222104838832168),(193,8671005642625155195053),(202,626472622134709627167687671923),(206,916151799441142539984130727986),(208,113811198804001),(210,579425459257975626493840007265),(212,824254950284402785),(214,113648325319807451179917368),(215,614085967338297850456077557895),(216,71032878246906568029356166),(217,8560262141533687586951),(219,136904298438689),(220,8892109854235006476424),(224,7969808679346279465096),(225,8486434621845811880075),(226,56826413324833400894414988),(232,307043890308155370335036063782),(233,15100674081),(241,2039894),(242,17531343052985563827470346),(243,777516413555760094553181634604),(247,931024605758256128664122351638),(248,34760196392147388622708762),(251,1058470171138973835),(252,381),(253,9335169526510873321587),(254,75264524574524632911257745),(258,6368961373794408245402899765927982),(262,1058448728716075162),(263,4575283464424284102703),(265,15100772385),(266,1085481321059459118),(267,131953543487632),(268,1139534413333717165),(270,309521583996839002460630941736),(271,940931148534666677370927677496),(272,63145794036039231885188840001519550521),(274,138554573168781),(275,8043627195683057139855),(281,9150666052578712027296),(282,1360113478899417102),(283,1360113478899384334),(284,1360112928808026126),(289,1117015867319386169),(290,12683968544),(291,9298240006267967348906),(298,113648325319812956455591992),(301,3416435),(304,14316114619603850887185),(307,33851841631294956146851856),(315,309521281765379585857793982512),(316,9298240006267967332527),(317,1139531115805499549),(318,109412029908202684592807978),(324,1837521980254511183),(330,9187514500331408662735),(334,102816485367922),(335,6937391256114866212516770131591240),(337,102816619585650),(338,9335065932723656450247),(339,9002857887516289294450),(340,819754100241612915),(341,837768498751094899),(343,4026925088),(346,76473708761182569728442483),(347,37783359595007339110301728),(350,113809185431598),(352,563016481593065532),(354,15201202550773159034905),(355,463918595677175822),(357,616564265563687257995042103411),(358,134700644655253),(362,6936868843000473018281953585455155),(363,1396146674501828646),(364,1134973634269085752),(365,1396146674501730326),(366,1396146124410372118),(367,136904298430497),(368,8080516174183870578843),(369,544750443698991235197847158899),(370,127007485976711),(371,126457662332999),(380,963853891261915191),(384,118479157797546218477649944),(385,9334597487985141678112),(386,4612231017211466883163),(389,1008903635055484961),(391,7505115550092362133623752429551632),(394,12765664863547799822362),(395,1414163272303001642),(397,139104932995279),(398,1121499673859096746),(403,481918149437284378),(414,11585118260682304167978),(415,4612231017211802509372),(421,37478951172067865624117276),(428,11437819058456290058278),(429,981868287690743863),(432,4575283480916958478376),(433,29319808829438021958082586),(434,123155503128600),(435,111834936590378910347878450),(436,463901001343385614),(437,12766200854575686836250),(438,11437499272096421175318),(443,4026990640),(444,175925887434784),(445,175925887369248),(446,175925618933792),(447,623996742093032377854448730280),(449,76473450479738995181469900),(456,93696215596118192817561625),(458,413),(459,103371644061227081167429654),(461,138555109056627),(462,71032915140390865211629706),(464,1116961434782892092),(465,8892262988718240293006),(468,8560329705973458714759),(469,71032730812568866141888668),(471,8670983143871089336523),(472,5755947167478973161532),(475,1441218405239021600),(477,113652235457531251960594505),(483,9150670511641406922811),(484,1747465383017054240),(485,11806997150253546168352),(486,8080597252170094690443),(488,544988887400505376),(490,6369444173129812637842476311650351),(492,1085464275340427320),(494,9335137998015349252265),(497,12618117929805699014681),(498,1058470171944280203),(501,1103511113872875695),(502,9335110967619747274927),(506,1085463728604979335),(508,8892118859784725340299),(512,1053962173398212751),(514,199018786078797),(515,1630361895557636173),(518,9335065914029274144883),(519,108208011521560239305146455),(521,121509928083654),(524,1067473522573025395),(528,130300517253179),(535,113813011087375),(543,4612203994514123972650),(545,871584748658467005220858331168),(552,15089999668771979329568),(554,10994750418568285085706),(555,111834272426527463511351346),(557,544999334170386520),(559,98967926169768),(561,8707921672962785788105),(562,139102986346675),(563,2454453841690544221455374980022299),(567,120410819158130),(570,120410684416114),(571,842258351462817825),(572,9003029042994028437618),(573,963886882650996851),(574,121510196109427),(577,842274846889312426),(578,995415378242396315),(583,37783396483989687744757812),(585,299612925157382661545077833760),(587,74962293205220159091564751),(590,8892389116998886039767),(591,8671010148973494280327),(593,139104932995244),(595,563013732679901244),(597,136351656149024),(600,62126165450784),(603,6936818041063652671602),(606,12618608887587232473170),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,16107307087),(617,1837521980254511180),(623,9335043359741346840601),(625,1837521980254421017),(628,9335038889131766866060),(631,1053962173397303378),(632,36271058496239748084465688),(633,59487983428382150590640564383324520527),(634,63779392602162),(636,1441220604195176480),(639,3800385095994014294027),(642,1121525514932789455),(643,11437373171306787553299),(644,136903761952921),(645,1612345298024603689),(648,123157853102113),(649,72846525437937515333279914),(650,4026990624),(651,1139547061341700301),(653,1116992773347049504),(654,1558296054712647754),(655,1558296054712647706),(656,1558296054712582170),(657,57491565274013368737156950738342133766),(658,68723436552224),(659,792729753027223687),(661,129207382008015),(666,990912328102002771),(669,1072109273214080734491128037431),(670,139103322202145),(675,486447589735653418),(676,1837521980522823709),(677,9298140861647639371873),(678,9187564045424532250829),(682,1139527816330846322),(687,60150102410084754279964678472482504744),(692,12987070831177367224352),(694,9335106470618532126927),(695,1013430326775996573),(698,4464621025927757226016),(699,4612167936026800947247),(701,563013731606028348),(702,7140032177226189398194071995605024),(703,3416427),(704,8855256894083166822423),(705,6826056503580221866120),(706,34760565381070958293868591),(707,563016481593196636),(709,14020088512500852293692),(711,5903665253400881897533),(713,123709756244001),(714,123323420671523352985853984),(715,1139513522210095258),(717,623996742093032377856529334414),(718,1139534415279685789),(724,8195009592078595304595239553302568),(726,13651540937845836177511),(727,129208120270962),(729,15436898419),(730,15705333875),(733,102816082526241),(736,30789479956497),(739,5111763977948954719381432126767249),(741,124807925784691),(742,1040445326933418126),(758,136905372328105),(760,1139534415481421978),(761,933974),(762,614091105900306089425457766568),(763,8634112156672665083962),(766,6368825186185023938097789209231366),(776,1062978718434410635),(785,517290348698313165347014245000251636678708),(786,9335151511563212128460),(787,33853944816841031007174696),(789,136895842115635),(792,8670987630975357657242),(796,15100747804),(797,8855274856800871374880),(798,72544293987523164351414387),(799,8634112154473641828406),(804,16443531378),(805,9335115480016474161266),(806,596758736424455115553405264077),(808,1657386792527921200),(809,1117024661197414432),(811,61964384938171274156474513),(816,123709756219537),(817,58830449360938),(818,130306021105862),(820,37783175096033157212422223),(823,1117025214175879373),(825,1058448728514576526),(826,16443400306),(827,842266599142613106),(828,134704335839346),(829,15235440754),(830,15235178610),(831,14161436786),(832,124808731189362),(833,68312389427989571186147442),(842,131951059468320),(844,921139219441970303187357696050),(845,1117024661198209056),(846,91277847448039477437923375),(847,139104664068210),(848,134704470073458),(853,1135043461982658675),(854,9335169526508390031475),(855,626472622134709627167352127603),(856,1058466323519627468),(857,932341891634372743),(858,129207046324394),(864,123708481151121),(868,1117019165787865203),(873,1693419988130267224),(874,1693419988130267192),(875,1693419988130136120),(876,1693419987324829752),(877,9335133493862006169661),(878,990912328639144093),(880,3383355),(881,8486322025807343861928),(884,1277985),(886,1711436585663037532),(887,1711436585663037500),(888,131957099831405),(889,1711436585126035516),(891,70730646958599258543751206),(892,1139544861915750605),(898,990912328974688403),(900,9298240005718076661856),(901,1040451924674601102),(902,950359589014364275),(903,432),(904,123705796796561),(905,563009333559255073),(906,1441290431706366000),(907,1135037413930401981),(908,544997684231733304),(909,7464550726651088202417856934846512),(910,8892393559568301883424),(911,931005871798895180185370263648),(912,1441214007192444960),(913,4464621025927824343072),(914,213856219643910),(916,216055242899462),(917,108505704541429080116363312),(918,218254266155014),(919,213308745809960),(920,1761400),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,123708548259985),(925,71031291772857637833588850),(926,96768433111086),(927,136905037275306),(928,3547451),(929,37782916774058281973399612),(931,3186967),(934,311),(935,3186971),(937,155582103371782),(938,3318043),(939,1441214007192518703),(940,216057524879400),(941,1067482318196007054),(942,220455571390504),(944,9150666053128802877545),(946,3186983),(949,164380478373928),(950,16644243513),(952,13208332681418425950255),(953,139103321661585),(954,1117021357562339383),(955,15033663521),(956,3547439),(957,111834272426527467806548055),(958,3186995),(959,6491148537296380845983871753633824),(960,168776242905094),(962,117659959230487),(964,136905372336297),(965,1085496714558021798),(966,3547447),(967,503677388511116232134092336718140674596908),(968,14020088509751603503133),(969,3416379),(970,1103499570611110003),(971,1080966175620202557),(972,129207784136843),(973,932341341543014539),(974,136355079839911),(976,1445724207648178236),(978,34456525915544702910005271),(980,3547457),(981,30790016974870),(982,130868396936808676827742222),(983,11806974655902626807840),(984,69521130762146314231414871),(985,1040445325121503367),(986,222656742391880),(987,224306009833544),(989,1472739207067369544),(990,1761394),(991,626472621396740794924316057715),(992,136349643186265),(993,842271545871089778),(994,9335137998015014060238),(996,123709622419609),(997,1085494517279613073),(999,846779546028318867),(1000,1139540460647653546),(1001,284755528881373903497283764246),(1002,9335137998015013806255),(1003,33853797224871843798065199),(1006,123708950970510),(1007,1441184870067208224),(1008,14020088508102268911645),(1009,3416411),(1010,128657490829387),(1011,13356528173644411396194),(1012,3514715),(1013,1099002567986659442),(1014,1139543212648317130),(1015,136355885244595),(1016,1441220604195176496),(1018,74962293200719308108980422),(1020,3514721),(1021,563003285842886688),(1022,1139531664151781490),(1023,1824024375511933004),(1024,1139547609620979900),(1026,13872496542212319518776),(1027,59485386977857125768472550465236992038),(1028,3449191),(1029,3481959),(1030,7707625162205849334600047436111919),(1031,886401642377635721902182293551),(1032,1612416773058781282),(1033,623996742093032377855052742828),(1034,11437499272096421175334),(1036,481918149437308975),(1037,72544293947000115701579948),(1038,544999332492271641),(1039,53332488683552),(1040,104580717454789895864901658),(1041,8892384605702140387535),(1042,96723400707168341942788128),(1043,9335169523761758765171),(1044,11807033199947459985440),(1046,9150670554527394300072),(1048,66528238829624),(1049,10470228001),(1050,139104597278781),(1051,134702725243050),(1053,16912711741),(1054,1117025214578606279),(1055,16175136817),(1056,9335065931621728469106),(1057,70730646945145091893354696),(1059,76171477306278366437531848),(1060,76171477306278366437540040),(1062,139103053766689),(1064,420),(1066,1135020366264647741),(1067,69521277926230652866912298),(1070,1117025214175707245),(1073,8633913992795529773191),(1074,67704310532953211643822112),(1077,11142297321521979711530),(1078,6936818041062914310258),(1079,32038784983802034270830602),(1080,71032730817071915745009831),(1081,424),(1082,85768014356507),(1084,579422437386274564424498511987),(1085,1013427578063700083),(1090,131956429406352),(1092,986399381619105906),(1093,8670983144970533838963),(1096,4243215057748501389391),(1097,9335169523761758806131),(1098,1139545411805782232),(1100,7895909108658951888924),(1102,83568722632727),(1105,9335169526510537777267),(1106,9187491979034602586227),(1107,9335070435223637811314),(1110,1040428282691068039),(1111,2213825487468602064910),(1114,138550948626493),(1115,1441218403963764753),(1116,896344759624742151614636867626),(1118,6936818046562150465651),(1120,842272646657949843),(1122,11806758476523107713056),(1123,12987052826125109264416),(1124,8302021240799134081227),(1135,9334894775044209459368),(1138,6899902034917157068915),(1139,8855473083357954695207),(1140,9335169526511208923336),(1141,66524144861216),(1142,10470162465),(1143,1135030266030686301),(1145,1117005969499996217),(1146,517972787932479526),(1152,113810661818503),(1157,1008919578711826490),(1161,74962256181087482048905248),(1164,6936818041062712983666),(1167,70730646877534465519370282),(1168,61484056442545548688442607980019204146),(1170,56826413437437135541125235),(1171,63779392733266),(1172,12214804537),(1173,32438814507037),(1175,68722698223645),(1176,1053969871657287846),(1177,9298239943588489093232),(1178,9335169523759611019379),(1179,940910601334073624669629104188),(1181,9335043393282626437235),(1183,32989308665882),(1185,8302021239149329752179),(1191,76169927396920719559032864),(1196,563016481593032760),(1200,517972787932512298),(1203,26391433527334),(1206,8486344547104082747565),(1208,1117005965339533409),(1209,139100838338653),(1210,8670987648569691291822),(1211,9150621011627119288416),(1212,990912328639144083),(1213,517946396431958042),(1214,113813010899089),(1215,68723436568618),(1216,3449209),(1217,3088705),(1218,50031738830877),(1219,463901001410535438),(1220,119311441690777),(1221,32989308600346),(1222,72544035498902454085812246),(1223,13872496542763753201752),(1224,53330005327897),(1225,3088695),(1226,9335115471219240435867),(1227,6936818044912748806259),(1228,36573843430029008950460454),(1229,517946946456313882),(1230,3383611),(1231,1080990364070625377),(1232,16107307105),(1233,233104854622267),(1234,3099395317540793450536),(1235,563012079788089376),(1236,66527433523256),(1237,76171477301746171789574232),(1238,13651153631026661179442),(1239,64987621918987124745617555),(1242,626472622171535567917967384691),(1243,7505115550093174195750185911320626),(1244,62126433886240),(1245,13892804747),(1246,626472622171607639805522198643),(1247,129206509478030),(1248,9335169526510470668403),(1249,1058448728514674830),(1250,8634062628076712550547),(1251,74961665777157746266177568),(1252,1139543211977072800),(1253,1751943688910684175),(1254,1441214006924009504),(1255,851280397144834163),(1256,347),(1257,563003285842837578),(1258,15053047625036465766440),(1259,517964540790104090),(1260,6937153602761000305435512970862614),(1261,842273747041992818),(1262,11142315338119512449038),(1263,11142887365099633377294),(1264,579422134970316159343226077299),(1265,1396182408629731366),(1266,1441184320109936669),(1267,1103481976277581939),(1268,1080990366688133217),(1269,463919145969901590),(1270,14765719648),(1271,32438814482449),(1273,139104396075240),(1274,16174096433),(1275,8117553798412234236019),(1276,136904298463385),(1277,1139513522008596634),(1279,48384350666774),(1280,12987052816778924843040),(1281,108208011521560239842902054),(1282,7505070978810781986970028349177906),(1283,3449143),(1284,11806461172968749006865),(1285,13577938677313427013680),(1286,9335137998013403193519),(1288,102814874558598),(1289,3383643),(1290,842273747042099354),(1291,32989040082969),(1292,416),(1293,9298212941231439978587),(1294,12618554794363924963398),(1295,8855491060922825105507),(1296,139103322218696),(1297,1139531116141191322),(1298,139103322202272),(1299,3481903),(1300,9335038907277064642675),(1301,3383607),(1302,4464634531777025081376),(1303,2039922),(1304,29017503578551973036228632),(1305,3449175),(1307,9187514500331408580808),(1309,3416445),(1310,1117015865104793657),(1311,36269877760486248263516184),(1312,34456525915544702910005266),(1313,6899902032168378056819),(1314,138553095626845),(1315,3481963),(1316,10469777441),(1317,842269349062525062),(1318,9335110970919087186035),(1319,1062978718233223343),(1320,1053968764427460658),(1321,15053101674829869383732),(1322,34758794281953104350126102),(1323,1116992773346951200),(1324,4787193425973100968219013121548428),(1325,968390482010407054),(1326,3758489632),(1327,9334894774494520754291),(1328,139104395829424),(1329,1013423729370464327),(1330,8080637785666051260531),(1332,1441220603993653277),(1333,132503030833198),(1334,569514684466392652439331405958),(1335,120410617364555),(1336,12618036865563303231567),(1337,8597218666330316988586),(1338,9334894770645156020338),(1339,8265132239754171080737),(1341,8707921672962785788108),(1342,128650578813027),(1343,4243233054552609906714),(1344,8634112177563386011744),(1345,8080516178031825715357),(1346,13873068562588793446456),(1347,932347939015483531),(1348,1892438),(1349,132505715417264),(1350,3481969),(1351,8892393559566422835232),(1353,13872514559911175979064),(1354,16174678121),(1355,4612208486565724749856),(1356,14020966716625668972576),(1357,1441220608355901472),(1358,9335137989766931775669),(1359,3449203),(1360,37783396492985339107278880),(1361,3039553),(1362,16174678125),(1363,13651153631026661310514),(1364,747805852612901954708832616486),(1365,118211392684167),(1366,129207784038539),(1367,517973337956999210),(1368,64987400504012844940984455),(1369,6125438744705404038538038238920710),(1370,4612231016110881308731),(1371,16107962512),(1372,70730646787462470421659686),(1373,139103321694241),(1374,108203325485551235583762470),(1375,7261682063565781206096727329161263),(1376,842269349196808334),(1377,990463861641951598581708652594),(1378,517963990832963606),(1379,8154433776309922652310),(1380,139103322202328),(1382,321),(1384,102816753819802),(1385,1085494515534741673),(1386,96218677321870),(1387,1058466323049865370),(1388,8633918497494601515146),(1389,11142630616482445647886),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1392,103916265373864),(1393,139104932864033),(1394,8080642292017880490119),(1395,1135026963334570077),(1396,14020088508102268911676),(1397,93469629595694),(1398,1139543212648317098),(1399,7416487435123968778406),(1400,932341341542989970),(1401,9335137998015013798062),(1402,16643465271),(1403,7933045819780329840787),(1404,2040035),(1405,1859767),(1406,1139531116342493384),(1407,986406529451647123),(1408,1139534415481462988),(1410,596757829582484924594895847593),(1411,1360149213027319846),(1413,65289410679054060817121415),(1415,428),(1416,792357796619918102712984354848),(1417,74962034455346687356141628),(1418,343),(1419,1117025214578606280),(1420,123709622509772),(1421,136904298930380),(1423,123709823836364),(1424,123709890977992),(1426,123709756252193),(1427,65289410557456870878118033),(1429,9335174030107010637969),(1430,139104060383445),(1433,129207314800838),(1434,1139544861244612796),(1435,8634062630277010899082),(1436,851278746333962378),(1437,139104396075177),(1438,12765664862997775466522),(1440,132505983885488),(1444,8634067138824709456076),(1447,1135037413930541228),(1448,13356005721448725102666),(1450,1058448728514699406),(1451,1135039612953886941),(1452,12765709902292852490266),(1453,139104395559032),(1455,1139539913509298381),(1457,9150638968851158327395),(1460,36573880323514957748928556),(1463,3514711),(1466,72844680538322124993282214),(1467,9187577554574280925337),(1468,13893189767),(1469,8633923006042299809964),(1470,15101296729),(1473,130307229155533),(1474,15033630753),(1475,13208413754460270772294),(1476,1121520015696437393),(1478,1058472370632253645),(1482,103367400792108542871592982),(1484,1058466323049701515),(1485,15101239456),(1492,1035948325181448397),(1495,1053962173465329862),(1498,224858516987944),(1499,13892698187),(1500,123709823361169),(1502,3506223),(1504,36574175471422334782791712),(1507,138553499271261),(1508,1053956123936522411),(1509,111834788881267204559659058),(1511,6789226075724600008847),(1514,1139531664017686696),(1518,1139544860908806301),(1519,9298240006267967611082),(1520,70729023460508926341406892),(1521,792729753094414482),(1523,33853944816845430664527916),(1524,792721505079328783),(1526,8080525187430506422427),(1527,132506654728361),(1529,1139543212648267957),(1533,8892344074404670046384),(1534,139103053611165),(1536,37480832969660159670714408),(1539,114852565094406983399596124),(1540,1085496717980836020),(1542,1139531116678127770),(1543,132506990485703),(1544,824256599686324359),(1546,1085463728873414795),(1547,130305953980587),(1550,198465338834984),(1553,1139531114798792861),(1554,14351810109017361276934),(1560,118207768879242),(1563,8855491099951259574315),(1564,11806479223655571611689),(1570,74962293209726507833589975),(1572,9335137998014946812064),(1577,121510733349021),(1580,1085496717980852429),(1581,8892109854235006476430),(1582,113259563843727),(1583,8265132240304329556001),(1584,1441220604195110944),(1586,16644489273),(1587,1117024661197946937),(1588,9150666037732418789433),(1589,1612416766616059942),(1590,65288746528717261354746001),(1591,75263602025646816876478609),(1592,139104396075113),(1594,1062978720112394355),(1596,1139544862318485692),(1599,130306826453197),(1601,1139540463198101692),(1605,8486488679886760829128),(1606,1035947225669820618),(1609,1035941171577012321),(1610,113809252556943),(1613,569517707961641409315949715604),(1614,986399382491603098),(1615,13651153627726985224245),(1616,11806479223651947700256),(1617,129207784562827),(1618,127007486197961),(1619,76473708738656327737770163),(1620,224857711607857),(1621,13208413748962376736809),(1622,16107307057),(1625,13893156879),(1630,1135039612953886923),(1631,9298280541963685626060),(1633,64986551913254707258335368),(1635,139104396075184),(1639,64987289796530653948436616),(1640,129207314800733),(1642,8154375214670621786268),(1643,118211392954503),(1644,113812943519879),(1645,12618090910408166268950),(1646,11806479189566281744401),(1649,9150670557828144218311),(1651,614088989948012807706387939480),(1656,1414216051008692274),(1660,37783396502006285545832488),(1665,6936818045462168944774),(1667,213308745850927),(1668,123709890822301),(1670,60487216347533177735584826015986638892),(1671,222104838873135),(1673,102816485294234),(1674,986391685037899933),(1675,113812741644303),(1677,1058449279075868826),(1680,8486322025257252274310),(1682,896312544523829383),(1684,120960977551507),(1686,120411087610010),(1688,71032730812578761746538634),(1692,932341891634348177),(1693,1049452526188421288),(1694,109413622153383),(1697,1040428282691272873),(1698,103366643761299),(1699,136349643120727),(1701,544755278406032920444406988938),(1705,8265118744350733107257),(1710,13651113095330338922551),(1713,132506990272685),(1715,76170997447705630625464474),(1716,98416425255046),(1718,1135028616763613340),(1723,1135039063399309484),(1726,1058470171944542378),(1727,13651113095330943262802),(1730,103366643605651),(1733,1499222),(1737,9298244509316563935374),(1740,1049465171377447046),(1745,129207784546474),(1746,79170139185167),(1747,113259361722383),(1748,1008892086827352125),(1749,7563957791726800871560),(1750,16107962574),(1751,1085496717980688557),(1752,76170628652458287556034715),(1753,13825351777),(1754,16107815009),(1756,164378196393990),(1757,846779546095444138),(1760,1819518574713471015),(1765,986399381686542483),(1768,102816753819818),(1769,101716571013289),(1772,139104395583661),(1773,1139539913509036205),(1774,76171476923427309207920729),(1776,37783396502000237560561704),(1777,123709488201888),(1778,9298172442926029996188),(1779,74961702841849758124408984),(1781,1085468127255675049),(1786,9335151511563211866284),(1790,1058470170803527855),(1794,1080994218401956011),(1799,788223404620783751),(1800,96768768532615),(1802,132503232192687),(1806,15101263905),(1807,13577348635934797389872),(1809,132503232192657),(1811,1139531114798727325),(1812,1139547610761617589),(1813,132506721837225),(1814,623996742093032377855321178280),(1818,16107815056),(1823,15034073232),(1824,117655865139289),(1825,12281716825),(1827,1892466),(1828,72541969418522507976229004),(1829,8634058125027780444298),(1831,15033565217),(1833,123709756276893),(1843,13208386729564038815782),(1844,129207314800782),(1849,130302598029450),(1850,9298194954321929101383),(1851,579425459663930110096941596806),(1853,11437526291494759424041),(1855,1499250),(1856,113812742463633),(1857,8707921672960638042284),(1858,16322417233370934451429382),(1860,113811198722191),(1866,1035945026109628550),(1867,129207314800775),(1869,1058449279075877039),(1870,139104395591853),(1871,128106997825704),(1872,981870491076845706),(1873,9298244509317503254700),(1877,1139531116342124698),(1878,927826745054322822),(1884,792729753027199111),(1886,1062978719843836079),(1887,842273747646120104),(1889,18438258805648117498970122),(1890,136904298954956),(1894,8043694750228364476572),(1900,1085463728873414798),(1901,6899906535768945041562),(1905,9335110967618539217053),(1911,15033032721),(1913,98967926202513),(1915,139100906021032),(1927,113809856544902),(1929,932345739992227975),(1932,123709823361177),(1933,1139539912234213546),(1934,1085496716705767594),(1935,1085496717511073962),(1939,114856254618867608335507516),(1940,132506654941360),(1941,1139543211708489904),(1944,1085484072120484009),(1945,139103321694361),(1946,1139534415279661209),(1948,162181455118376),(1950,1139547610023174297),(1952,136905372541104),(1954,13872496542763753201720),(1957,132506252083360),(1958,14020088509750865256508),(1959,136904298823840),(1961,136904298946720),(1962,136904298463389),(1963,61479310120983581885907971940762877992),(1966,132505983983792),(1967,139103321718941),(1968,139103321694353),(1970,132506990272657),(1972,111829881547431942942285874),(1973,8633913992795529773222),(1979,139104396075057),(1983,7261399777570449922909246547361830),(1984,136904298438801),(1985,1085495617529675945),(1991,123709823328401),(1995,9298001285247925452954),(1997,932341891634348167),(1998,96768164479022),(1999,3288653839),(2002,1080992567254663265),(2003,108202661326189092844003375),(2004,136905372278929),(2005,932341341542989959),(2009,71031291808897980798419078),(2013,9335137985368885264541),(2014,299616854830379204539733868584),(2016,1116992772810154000),(2019,9298140877039728304144),(2023,3099395317540793491503),(2031,846779545893945483),(2034,119857237680263),(2037,4612122918723365871656),(2041,65288783476248604570755222),(2047,100615582834826),(2048,13872496536165609562167),(2049,103916399558813),(2052,111829881506892948957519927),(2055,132506990313617),(2059,108203104088588605979025455),(2066,9298122867041077305433),(2077,11585046203638290464813),(2079,9150598488137263218840),(2085,842273747645841542),(2091,9298212923639857995875),(2092,8707921662516351344815),(2107,76472638732920062094139546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bba09dc463162d 0x23720abc6870676 0x185c2d9810d0276 0xe5443088e302ae) (w 0x233c02888e100be 0x15ec12186d4821b 0x1164143831316d2 0x188413e86690cda)) (q (w 0x15fc46d85a70c3e 0x23843438a1904b6 0x9c41398e828277 0x116c2e888dd0cbe) (w 0x16cc08684d10da6 0x4ec30b86871c9e 0x238c470886102ae 0x234446c839510a6))) (q (q (w 0x233c02888d500be 0x1a2c7de410d819e 0x23341468cab0cda 0x18745c3838f0d8e) (w 0x214440485a70c36 0xecc09384ce8277 0xfc41c280091862 0x3c40ae860d14f6)) (q (w 0x1802093ce4f0eee 0x4ee2d383db0276 0x1c6436a848d1461 0x387c1ba8439087a) (w 0x236c09386170882 0x3e425485d30276 0x20bc47088d50b66 0x96c2bf839510a6)))) (q (q (q (w 0x43446888d91432 0x17c0a580cf119e 0x2c5a093c8dd00a2 0x180430b8827070e) (w 0xe0c46d85a707b6 0x23542d980311146 0x234446c8a190afe 0x100477980a68277)) (q (w 0x232c52c841d06ae 0x9f430081df0c2e 0x57446d85a707b6 0x1a446888d5119e) (w 0x209a0abc7771c9e 0x26245fe81570c66 0x4ec09384f70a02 0x236450c857f021a))) (q (q (w 0x17c02880cf0eee 0x261c46540518296 0x28c1278ef300e2 0x18406b81030156) (w 0x1ae402887bc80bf 0x305446540518d86 0x40e13888ca8147 0xdc05581cb0221)) (q (w 0x54202fc8d900be 0x3f7a086c0d7069a 0xd440e280090252 0x144078815d00ce) (w 0x19e7278777170a 0x36aa093c32d00a1 0x354c4ac413b84ea 0x235430b84d1060a))))) (q (q (q (q (w 0xcfc46d83cd0c22 0x2384363813b11ba 0x57428085031312 0x62401b81290f7a) (w 0xccc7278b8500ce 0x1ddc028835511c6 0x185c0fc86ee8297 0x1a1c19f88db0c22)) (q (w 0x4ec46e87bd0e62 0x19c0c48b85006e 0x4ee0ae87771c9e 0x238a079c0f318d9) (w 0x14e41d0413b8276 0xdc0ae8a7701fe 0x17a07fce4f170a 0x3641c588cd074a))) (q (q (w 0x4ec47180f301fe 0x49c19983550296 0x393c3de80670312 0x2e143bb8129021a) (w 0x1c7a02fc15d00a2 0xb0446a86c30a7e 0x1ef436586870256 0xe54429873111ba)) (q (w 0x5341c5805f0076 0x3cc09d80ff01b2 0xccc1aa88e30296 0x1c3de8e4f024e) (w 0x1ddc094810d0312 0x19c0ae8051170a 0x4340c4803700aa 0x2e14028815d0252)))) (q (q (q (w 0x1e0338e4f0eee 0x62401b85831985 0x1c0048125021a 0x2e1402880f102ba) (w 0x1e0338e4f0eee 0xe2c0c4829b135d 0x3b40688b27006e 0x244c48ccf024a)) (q (w 0x19c003806100d2 0x5745c287771c9e 0x1b52003c05101e2 0x33c003403b843e) (w 0x164410586f2800f 0x33e43da86510302 0x1b4c2258691088e 0x20bc42982f705de))) (q (q (w 0x28641ca89a91476 0xb4c18b405189b2 0x272c397816703ae 0xbc417683710f5a) (w 0x23d202ac77906ea 0x198a007c00f0022 0x232a024c0490096 0x2b04465405f83d6)) (q (w 0x19e5aa88ca80c3 0x285a034cbef1195 0x18ac16e40cf8676 0x251206cc1931f4e) (w 0xc0c40f40ed99b6 0x3ce19d8aa081e3 0x232a07fc4370f69 0x19cc465410d918a)))))) (q (q (q (q (q (w 0x4ae3d788ce824f 0x4ee46682f911a9 0x281c51981ef097d 0x1ebc465414b9302) (w 0x234444888d4829b 0x27620abc8d311b2 0x17b4465416b958a 0x72e6fe88ca838b)) (q (w 0x3fca0f5c36f0409 0x52c07641ef8612 0x2fcc0c440ed9466 0x7e609288c08297) (w 0x23720ffc24f07b1 0x8164708c650e46 0x82e5e3806511c5 0xf2210fc26b12d9))) (q (q (w 0x117433442439a0e 0x29f446a88e311b6 0x1e7c3bf424b91a6 0x93650c8793072a) (w 0x3284095426b934e 0x9ce19d82b68257 0x31e2028c5d300a1 0x12aa143c69f06ae)) (q (w 0x110447942b78676 0xde41328fc08577 0x3ce408e42c386f6 0xade15b88e285a7) (w 0x8da124c2491195 0x58211cc239186e 0x13843db416185fe 0x26604c88d28607)))) (q (q (q (w 0x1452183c413175d 0x260c369430991e6 0x195412785d118c2 0x1b4a186c6870cb6) (w 0x1ea44c08c6113ea 0x185c377886910ce 0xc36343833b061a 0x166418cc5390581)) (q (w 0x14521abc30d09a2 0x5c4673435d8676 0x9c462d85c68707 0x2c942c942718106) (w 0x1edc2708594871f 0x23321d0c4370876 0x76c18b43a58d8a 0x5dc1f387c88773))) (q (q (w 0x1c2a099c07d0266 0x215c48f43c58106 0xd0407f81808793 0xf36555804081ff) (w 0xd1c270840516d1 0x188430143e78daa 0x69446541db83b6 0xfbe2d383ba834b)) (q (w 0x20ac4278d0d0d31 0x2a7c19a83370e6e 0x6d407b43f190a2 0x145452e83f1037a) (w 0x3ddc15740f78b4e 0x104e3e4810e8803 0x27aa20ec9c11601 0x16f40cc86d10026))))) (q (q (q (q (w 0x6662d3839311ea 0x15c45fd83871059 0xd82213c637030a 0xbf41b78e1f0422) (w 0x22ac454821185f6 0x293479a42ff85fe 0x1e5a21cc8bf06c3 0xbfc21c83610422)) (q (w 0x2df436c42ff8bf2 0x174c1bc87a31302 0x10e63d0837886c3 0x19743ce8aef1a75) (w 0x2ccc30a823d1642 0x10f61f98e690a56 0xd5a186cb7d0619 0x336458b43578676))) (q (q (w 0x338c4f944638082 0x335c46544698c5a 0x121e3b9814088ff 0x2802244cf651195) (w 0x1fc465448d99a2 0x125678988ca80ff 0x62224dcd930b35 0x136454744a99676)) (q (w 0x10404383cc8967 0x137426a82208973 0xbec349803a897f 0x135e74088ca8077) (w 0x1396178826306f9 0x257227bc24d12c9 0x138c180450392fe 0x31fc37e43018eb2)))) (q (q (q (w 0x19c434284530c4a 0x277446d44e38cda 0x10d46928d208a33 0x1c02888d28a57) (w 0x20e04183a28a5f 0x2b7a2acc43f03a1 0xa3c14285590732 0x2afc16e8ab90bae)) (q (w 0x243c478890d0326 0x15664288809140e 0x24344848b95120d 0x1e439487448ac3) (w 0x1596237853080f3 0x23822b9c0d10011 0x10aa2c1c8d3091a 0x1dc42e8838d197a))) (q (q (w 0x16262fb8abf121a 0x166e4a78ddd0885 0x19c42298a6f0cc5 0x24822d1c851153e) (w 0x29f4146836d01be 0x2a7c404870f0f1a 0x3842b045bf90a2 0xe6c6ae40e1913e)) (q (w 0x158646788d914fa 0x3d3a2e1c851153e 0xf4c29a45c79116 0x266c5a88671022a) (w 0x214454f8a7d051a 0x14d646d8a190afe 0x1aa2ecc24f1e95 0x379405645e58f7a))))))) (q (q (q (q (q (q (w 0x2b67aa859f1ea6 0x2d5a2a6c54d1e9d 0xa5451b85990bd6 0x67e0cf88ca852b) (w 0x232a0f6c1ed1195 0x69c46541f583ea 0x21e04388ca834f 0x2220d5c1ab1195)) (q (w 0x9bc46540898452 0x7ce0f988ca84df 0x232a120c2411195 0x214465423f847e) (w 0x8f611e88ca810b 0x232a03dc07b1195 0x9b446541a38346 0x9a613488ca84db))) (q (q (w 0x232a11dc23b1195 0x2b5446545e9950e 0x17ee52788ca8bdb 0x232a2ffcd211195) (w 0x34e446546039ac6 0x184647288ca8c17 0x232a312cd431195 0x36ec465462b9bb2)) (q (w 0x18de70a88ca8c67 0x232a322ce0f1195 0x374c465465f97c6 0x19a669888ca8ccf) (w 0x232a153c2a71195 0x25f446546739386 0x1af674488ca8d23 0x232a35fced91195)))) (q (q (q (w 0x3ae446546d19c22 0x1c2e43188ca8da7 0x232a393cee31195 0x8a472447318f9e) (w 0x120e24188ca8e8b 0x232a170c2e11195 0x3eac46547498f36 0x1d8e82c88ca8ebf)) (q (w 0x25d23bfc2291379 0x37ac46547838452 0x1e5e68188ca8f0f 0x232a3cdc22915e5) (w 0x3ecc46543e587ca 0xfe61fc88ca8f3b 0x232a3d0c86d1195 0x8a456c44b7896e))) (q (q (w 0x1ee645688ca8f5f 0x232a3e3c7cb1195 0x8a45e447cb94e6 0x1f3e53688ca8f9b) (w 0x232a1d5c3ab1195 0x83446547db9a36 0x18c631888ca841b 0x232a3fbc22916f5)) (q (w 0x376c465482d9d7a 0x1f563ea88ca90af 0x232a0fbc1f71195 0x1b8c46548599d36) (w 0x217e50688ca8dc7 0x232a431cad31195 0xfb446547b38f66 0x219e5f688ca87db))))) (q (q (q (q (w 0x232a436cbe11195 0x2b94465487796ea 0x1ace35988ca90ff 0x232a031c0631195) (w 0x149c465488395e2 0xfae1f588ca8a4f 0x232a15ac2290569 0x1cec46542e585ca)) (q (w 0x70e0e188ca8e77 0x232a13cc2791195 0x3e6c46548919ace 0x9601288ca913f) (w 0x232a206c40d1195 0x144c46541438286 0x127e24f88ca8a27 0x232a29dc53b1195))) (q (q (w 0x29d446543a38746 0x1e2e3c588ca9147 0x232a0d4c1a91195 0x87c46548a99496) (w 0xe761ce88ca843f 0x232a455c9191195 0x144446548ad9ed6 0x16ee2dd88ca8a23)) (q (w 0x232a438c8711195 0x60c46541b18362 0x22c671588ca8307 0x232a45fc2291319) (w 0x8a44ef41a18342 0x4ae09588ca8453 0x232a185c30b1195 0x7c46543f587ea)))) (q (q (q (w 0x28605088ca803f 0x232a1eec3dd1195 0x10f446540838106 0x14ae29588ca887b) (w 0x232a25cc4b91195 0xf14465427184e2 0x230600388d2878b 0x8da297c52f11c5)) (q (w 0x180a048c0950122 0x216c36b40958446 0x40242d7453b8a76 0x29845fd45af8b4a) (w 0x97c15c81808c07 0x1b541db84470f6a 0x1384273837d09ca 0x1c643cf88531182))) (q (q (w 0x174c46786e1011a 0x23641688c6511ba 0x393a3dac8d711c2 0x1e7c4128cc70206) (w 0x233c2d9877f0dc2 0x20923bfc7b511c2 0xa1c80748c5959a 0x18b446b8a491c9e)) (q (w 0x1dfc1ca879f104a 0x1452143c8e10f6a 0x233c471833b0a5e 0x164421086588a5f) (w 0x230412790010ba2 0xe5428a837710a6 0x238c19d852f11ba 0x238446c8c65050e)))))) (q (q (q (q (q (w 0xa1e16888cf11ae 0x108626c8c711351 0x152234c4690865 0x9441bb452f8a0e) (w 0x1744594659868e 0x1c6434a833909a2 0x236446288dd0a2a 0xa1c15b82d118ca)) (q (w 0x1ba202ec2d1119e 0x23a215bc15d0b3a 0x23743168c49165a 0x236415b84d10e32) (w 0x102c311459d82ba 0x1e7c4298ab50076 0x135426e8a8d1476 0x1c644d18a19072a))) (q (q (w 0xdda311c33b11b2 0x1dfe19d815d0bb2 0x1674471862311ba 0x17446082d118ca) (w 0x1ba202ec8cf050e 0x62c575428782e2 0x19bc35885788b3b 0x15e62d0859f1736)) (q (w 0x32b202ec05d11c1 0x93c1ac818b0c16 0x19be387878d14ba 0xaf42dc8e691439) (w 0x1a643148ab70ca2 0x1cdc425882b09a6 0x111c15783370eba 0x235c46c88dd03d6)))) (q (q (q (w 0xbc417688cf051a 0x17e435c88d30cde 0x96c3c986e70d96 0x2dbc1ca882f1432) (w 0x174517805d161e 0x16e635c805c89a7 0x622269c4d31b59 0x1672314c1ef18de)) (q (w 0x37c07582dd03aa 0xaf44df85090c52 0xa34387878d02ba 0x16cc46b8db510ae) (w 0x1ddc4678b851c9e 0x174517805d09a6 0x141c0728ab289a7 0xc4c314c19305ba))) (q (q (w 0x26e458388cf0cdf 0x1c3c3c6877904b2 0xbc417688dd0326 0x234c46c819306b2) (w 0x1c3c3c68a2f0d72 0x21ba34cc05d09a6 0x24344c3886b008a 0xcdc3148f568d63)) (q (w 0x12c415986b1051a 0x1e7c12c89b909ca 0x1c3c3c68779072a 0x1ae44698851153e) (w 0x20ae07287248c53 0x64c1ac484b8a0e 0x2c46dc486f91b2 0x114006820703d2))))) (q (q (q (q (w 0x21ac40a82d705b6 0x3d5a0f4c193130e 0xcdc40a8335031a 0x1d5c0f4890d051a) (w 0x15cc08948cb84b2 0x1d1401c81b31ce6 0x1b943518e4f0716 0x185c31a86510ba2)) (q (w 0x21ac03881d50c1e 0x142412c815d130e 0x75c7ab411396be 0x243414681b3862e) (w 0xbc417683650226 0x232c17582f306e2 0x20bc3cf86e70bf2 0x1d043c68779072a))) (q (q (w 0x328c4288a9f0e1e 0x1b2c26985b30d32 0x17451788dd00ba 0x9640f487568227) (w 0xb74415872e83d3 0x242c146850703ae 0x1140f482f105da 0x17e40c9898710d6)) (q (w 0xbb40d9436584b2 0xa34465837105e2 0x1b2c2fc8365121a 0x6ce46086e700ba) (w 0x239c491852f1029 0x1e7c16881b31222 0x1d043c68779072a 0x134c4288a9f0e1e)))) (q (q (q (w 0x44e08986991182 0x28ba0d9ca2f00b9 0x2272089c05d0226 0x1e341b686950ee6) (w 0x3cf444d43658e1e 0x7ac15783391166 0x1c3c3a0836505e6 0x17e42dc88d3119e)) (q (w 0x174571811300ba 0x7ae02e8a2f0226 0x1b9c36585f90c51 0x7ae0f588dd00ba) (w 0x26e427282ed0d61 0x1e7c488863b04b2 0xd963878779072a 0x141c16e800d0e49))) (q (q (w 0x3d5c3978193130e 0xbb404f831703ae 0x964465837105e2 0x7aa269c28d1182) (w 0x28bc02e811315c6 0x934471411380ba 0x44c126c5f903d7 0x2f7c06e452f919e)) (q (w 0x238a06ec3f31d2e 0x44c2b9c8dd134e 0xd962fc852f06ca 0x14be36589a70c51) (w 0x7541e986170c25 0x2f1c4bf89d302b6 0x230446a845d11ae 0x317a2dcc28d11c6)))))))) (q (q (q (q (q (q (q (w 0x185c112815b0a72 0x75408a860f048e 0x238c19d897f1336 0x16cc08988cf051a) (w 0x5742e3422586ca 0x3d5408545c7800e 0x233c2e388e30676 0x57402e82250226)) (q (w 0x39404f87248227 0x8960b382dd0a0e 0x174517811306c9 0x44c18d824c8227) (w 0x1a34406424d80ba 0x29143fd857b077e 0x4f43a7812311ae 0x27c16e872f015e))) (q (q (w 0x94c176899b0216 0x13e419d819304a2 0x1e0c47188d90a4a 0x1e7c467828d049a) (w 0x1d043c6839510c2 0x44c2d9831b0e1e 0x774090436580ba 0x234c28380e50e4a)) (q (w 0x205416e81670d72 0x1de44ae89470326 0x486146870f0f1a 0x19ba0d9c3650365) (w 0x297443582b305e2 0x1c3c3c68779055e 0xfa43b1865a8567 0x8f432e43658c5e)))) (q (q (q (w 0x2f9c4ce903a877f 0xf4c30b874287d3 0x1f4a2bdc6150c1e 0x234c26885090f0a) (w 0x20e08180828b8f 0x16e446746139c9e 0x16cc18d87830b66 0x44c02e81b30c26)) (q (w 0x6ce02e8a2f05a2 0x3d3c0ae824d119d 0x17408981b306ca 0x21f2126c05d145e) (w 0x95c0858f411712 0x484292833b049e 0x44c18d81b3119e 0x9342d9878300ba))) (q (q (w 0x574003854c8243 0x17408981b30242 0x31e2090c05d145e 0x9bc22f83330d4a) (w 0x2bb40ea8cc7062e 0x17e4387874103d6 0x174467828d0b66 0x41c0ad41b38226)) (q (w 0x25fc0ea860f0c2e 0xa340818cc711c6 0x44c0d988cf1c9e 0x41e02e8a2f0b66) (w 0x38c07287530245 0x1d043d5893f013e 0x212c16e415b8e1e 0x64c27c84ff02ce))))) (q (q (q (q (w 0x1e7c46c88e311a2 0x1c3c3c68779072a 0x233c14686b911a6 0x16cc3cd805d0242) (w 0x93608381eb8226 0x234402a81930a0d 0x1d043c6886f11b2 0x41c46788c10e1e)) (q (w 0x241a02ac24d0242 0x28ba083c90d1f4e 0x6ca02ac05d00aa 0x6ce02e8a2f03d6) (w 0x1747a989f901c1 0x23040ae80550242 0x22d408540e18366 0x1f145878b6f01c2))) (q (q (w 0x57409085b31ea6 0x17408980550366 0x1540d9815d1eaa 0x15602e8a2f00ba) (w 0x238446b84d90409 0x235a070c8d300bb 0xb44070410b840a 0x22ca089c0550d86)) (q (w 0xce447181219ec2 0x233c255869504d6 0xb44470892911ba 0xb4a089c1130bf2) (w 0x205419b8335036a 0x1c3c3c6851514ba 0xcdc04f41b3851a 0x66c3b387290eb2)))) (q (q (q (w 0x38c2ef868b06b2 0x20c43c9878d01ca 0x286438787ab1352 0x6d626c819b851a) (w 0x44c46085b711ae 0x237416888e11252 0x238a0f5c055119e 0x134425789ad056e)) (q (w 0x28643d5819b04b6 0xa3416889291182 0x23740f5819b919e 0x44c02a85b711c2) (w 0x238c31684b28227 0x24a454484d901e6 0x7ae46b82d111c2 0x81626c842105b1))) (q (q (w 0x93608d80310295 0x238c1cd833b0a75 0x28426c8103049a 0x235c0f588c11c9e) (w 0x28616888e11252 0x46c2b883dd0295 0x13b420883e88297 0x10e454b879f0916)) (q (w 0xe6c650833b01e6 0x5c444d814b11c6 0xa3447086470bf2 0x4740bf81e681e7) (w 0x4c39987690ede 0x45c515899d13c6 0x29540b2879f0232 0x3cc459833913ca)))))) (q (q (q (q (q (w 0xa3447085b70bf2 0x5a43e3903e81e7 0x23b208bc00702ba 0x45e08b81710e22) (w 0x233c05080f302ba 0x15416888e11252 0x10c4bd40a18226 0x1eb40c082310e66)) (q (w 0xcdc19a88151cf6 0xddc3c680e501c6 0xa3438787ab1182 0x237446784b104b2) (w 0x3ce16888e11252 0x1e343a083d50fe1 0x282089c33b0f52 0x328447140f381e6))) (q (q (w 0x1b843cf88e1104a 0xb7208cc0f3119e 0x16a208ec0e50322 0x48c09e81631cf6) (w 0x47439687330ea2 0x24fc18b809f03ae 0x11843428c790666 0x2a7c33885af0cda)) (q (w 0x1c3c428878d0e82 0xa3446085b70bf2 0x28402a879b0b4a 0x3ce467811901e6) (w 0x466387811311c5 0x28416880f318ca 0x391c02a40a1919e 0x96432840a18142)))) (q (q (q (w 0x28435b805481e7 0x2860db81a080ab 0x234c26885d30b7d 0x319402e810b11ba) (w 0xb4447088d9119e 0x193c2de410b80aa 0x207c45984ad1256 0x202427185390ace)) (q (w 0x2a7c53e867111ba 0x14e429a414b90a2 0x52c471833b00ca 0xa3446c88d711ba) (w 0x1ae44698055119e 0xaf45db40658216 0x58e22b81e28297 0x233c14680650216))) (q (q (w 0x19602a8851153e 0xcec13b837502b5 0x4024343868f11ba 0x214454f85a70cda) (w 0x138a085c8c1051a 0x235408588e3109a 0x169c146813d2012 0x236c46c88cf0eee)) (q (w 0x214454f80651182 0x3e944a5406580aa 0x59602a88da8217 0x5fe0b285a711b1) (w 0x138a0ebca1f12ad 0x214454f855b02fe 0x233c146806500aa 0x238c067889a82ff))))) (q (q (q (q (w 0x198445a809c819f 0x5fc03280cf02e2 0xcec1e540cf919e 0x3da40f1417f91c6) (w 0x23547b08cf083cf 0x23520f5c2d10d36 0x5940f581e783ce 0x2a7c387874111b2)) (q (w 0xa34067806510a2 0x79c1cd4165919e 0x2a7c46c85a70cda 0x33c14684f710a2) (w 0x33e467805502ca 0xe543cf83b711c1 0x233c146845683cf 0x2a7c0ae8a251182))) (q (q (w 0x33c032805510a2 0x154050856083d7 0x65c2ea80b6849b 0x16f44cd8ae907ae) (w 0x25c19d8b5111ea 0x19c446888e305ce 0x20241ca88610b4e 0xa344608a190afe)) (q (w 0x236446e8851153e 0x2a7c032824d11b6 0x33c0f588cf10a2 0xa3c561406580aa) (w 0x205205bcadf0eba 0x20640c9869d06de 0xac449340cf851a 0x2c1c25d8adf0ce2)))) (q (q (q (w 0x1dc42eb80e501c6 0x243c48885590326 0xb4448685f7157e 0x2a7c404870f0ef2) (w 0x65e032805510a2 0x255426982f503d1 0x1de41ca879f12be 0x2a7c38787410f1a)) (q (w 0x1b9c032805510a2 0x7ae0b288c1032e 0x65c0f580cf11b1 0x1e343bc81651182) (w 0x241a0b2c0650e1e 0xf4c2128071085a 0x1dc45a88239071a 0x243c48889170326))) (q (q (w 0x1c3c3bc890d0bee 0x28642bf88511012 0x65e0b2806500aa 0xb444af852f1621) (w 0x19402a83950f3e 0x140a0f5c19702ca 0x33e14681df019e 0xcec0c982251181)) (q (w 0x25944aa81eb0226 0x5940cb828d019e 0x1de43c6874100ca 0x6ca032c0550e1e) (w 0x1adc0b2c5b715ea 0x23720cbc065119e 0x238463288d7036a 0x230403285b705a2))))))) (q (q (q (q (q (q (w 0x23820d9c197119e 0x6ca0cdc8dd0336 0x66a0d9c0650d6e 0x1942db81b315c6) (w 0xcec793419b832e 0x6cc46d88dd11c6 0x65c0ae819b119e 0x65e02a839510c2)) (q (w 0x1940cdc6b70ca5 0x11ea032c19705a2 0x3aac0aa849901a2 0x63456e41558ace) (w 0x2c1c19a833701c6 0x29fc40c804301d6 0x1de446d851903be 0x1c3c3c6828d023a))) (q (q (w 0x237412c88c100aa 0x1960328197119e 0x80c6fa40eb945e 0x65e19986e70696) (w 0x2da20d9c4470439 0x319404641b58922 0x230446b88d911c2 0x391c3da41eb91ba)) (q (w 0x80e0328a2f00ca 0x22ca0c8c19105b5 0x1a6c2558f610672 0x3ac10182d1119e) (w 0x8761ae88e281d7 0x233c075822595ea 0x237413988da8473 0x3ac11c86cb11c6)))) (q (q (q (w 0x19602a8065119e 0x574075cf5f0dd1 0x93610180650473 0x1ffc3db85dd1351) (w 0x6042488de1080e 0x16dc12f84a71952 0x30e419d803b15d2 0x236c47186230e2a)) (q (w 0xb4463288e111ba 0x286451d857f119e 0x23041ca88530f3e 0x1ba40db805500ca) (w 0xee12680650406 0x3a2032c0e50321 0x1cbc1ec874709b2 0x79c4758337049e))) (q (q (w 0x1c3c3c689e30026 0x3a601d828d0f56 0x393c80081031529 0x19c405980e91182) (w 0x236434585a7031e 0x1eac46d88d714a2 0xe5442982d118ca 0x1e344f18851153e)) (q (w 0x238402a803b0e1e 0x22b20c0c8cf051a 0x62c0b28e4f0206 0xec387878d13c6) (w 0x63e14688e100aa 0x6044c884eb03fd 0x233c01d811b031e 0x23841688c6511ae))))) (q (q (q (q (w 0x62c12788ac8303 0x63e02a89e311d6 0x256c2d3878f01ed 0x79c19b818f12c6) (w 0x1e3408d86e70c8e 0x28642bf88090e1e 0x233c1468851153e 0x233c0b2803b00aa)) (q (w 0x1d040b88cf081ef 0x289446a870f05f2 0x238407b815d000e 0x3de0c088cf051a) (w 0x59607884d90be5 0x235c0c0cc6511c2 0xf620c7c0f705a2 0x238472784d90206))) (q (q (w 0x63c46088d718ca 0x2fea0c7c03b05a2 0x298445985710aaa 0x29741998339049e) (w 0x3dc4678c650956 0x3de01d82d1031e 0x1ba446a817105f1 0x574512800711c2)) (q (w 0x3a207bc18f01ee 0xdb405783d909d6 0x1c3c3c688e114fe 0x93c4678515066a) (w 0xb446328a5d04a6 0x3dc02a803b11b6 0xda40b78be8815f 0x3eec46c87c10072)))) (q (q (q (w 0x2bc2aa8e4701e2 0x21f44598333049e 0x28244f2851514ba 0x77c47082d118ca) (w 0x236c1ca879f119e 0xe602a803b01ee 0x236c14688351031 0x1ff4711865c815f)) (q (w 0x20c42e88685015e 0x393c01884d92002 0x235c01c88c10eee 0x233c47082d118ca) (w 0xec07b839510a6 0x48443e403980aa 0x3a650489e5015f 0x23444c28073015d))) (q (q (w 0x57451289c911aa 0x1e7c3bc803901d2 0x236c0ef83950e1e 0xb444678c6511c2) (w 0xe607b803b00aa 0x178a039c4d901e1 0x94443540af983a 0x46c25140e983b2)) (q (w 0x1e3a01cc03b0072 0x46c5ad40f78772 0x169c1f880f68243 0x15fc404870f0e82) (w 0x214454f828d1432 0xdbc04f40f785e2 0x39428382b30e4a 0xb740b386b911a6)))))) (q (q (q (q (q (w 0x1d043c687790326 0x170a0c7c28d0e1e 0x2aba0c8c0550072 0x1e2437181d5154a) (w 0x25720f3ca5d049e 0x1e2437140f781ee 0x14944bf824f03aa 0xb4427b821d01ee)) (q (w 0x233c14686cb0c8e 0x15401d80390322 0x29741a1880681ef 0x20241ca879f06f2) (w 0xbc47bf41ff90a2 0x64c07481ff05da 0x243c2fb890d122e 0x1c3c3bc803b0c8e))) (q (q (w 0x15401c88511012 0x25540c7811283ff 0x3dc0ff80cf12ca 0x1de43c681910d96) (w 0x63e02a80390e1e 0x266c6e087550245 0xe4c19d815b11ea 0x19c44688461012e)) (q (w 0x4f413881db0cda 0x1ddc72785a71ed2 0xec16888e311b2 0x63c46d88c102ba) (w 0x28642bf8851153e 0x233c14680550072 0x1de43c688cf019e 0x15446d80390e1e)))) (q (q (q (w 0x15401c8560812f 0x214454f8097015a 0x25e07b815d0072 0xb442fb8589020d) (w 0xe442888090076 0x63c460809700aa 0x27c283872481ef 0x44c19d819302ce)) (q (w 0x474067896512aa 0x63c46080f7051a 0x1de43c68741012e 0x25e02a80390e1e) (w 0xb6c1a182530f49 0x1e7c1bc8a5d05ae 0x27e387878d072a 0x10c41c68c6b1979))) (q (q (w 0xe411240cf8866 0x233c04b8a2f01ef 0x44e04b8a2e820f 0x1c4a08ecba9197d) (w 0x20c434982670c42 0x400426c87f1037a 0x235c4708c65011e 0x191c1688e4f11c6)) (q (w 0x23041ca88530f3e 0x15401c803b11b6 0x1c92091c8cf020e 0x341c16d800d0086) (w 0x64c1b483270516 0xcec2bb897f067a 0xb4447188d918ca 0x77c38787410f1a))))) (q (q (q (q (w 0x236c01c88cf0246 0x238a006c11300aa 0xe41688c650efe 0x3408388cf0076) (w 0x10e0818f4a801b 0x3604b8a2f0019 0x400204bc0f7119d 0x23041ca8853152a)) (q (w 0x5c447640f7849e 0x3dc08b88d6820f 0xb4463288e10e2a 0xec1ca879f001a) (w 0x3de04b815d0072 0x6344d481bd12cd 0x2ed44ea411385ee 0x1cdc1c08a52822f))) (q (q (w 0xddc14182510fae 0xe0434b41239032 0x1cdc40b884f0bc2 0x44c0918337066a) (w 0x254c0a990010dae 0x77c17a839510a6 0x12403285fc8247 0xc9c39b88030b56)) (q (w 0xcec19e825104a6 0x77c08c81230aee 0x16dc32382f5119e 0x1c3c3a0878d001a) (w 0x230400380390076 0x25c02a88db01ee 0x464723404991c2 0x3407b82f5119e)))) (q (q (q (w 0x17642bb40658072 0x19448a896f12c6 0x25c0ae80f70092 0xe601d80550072) (w 0x3601c86b70019 0x93c0468211055d 0x1b8424a88d3105e 0x233c46b804f0d8e)) (q (w 0x233446e88d911c2 0x274459e4039801a 0x17e437380388077 0x237410588ce8073) (w 0xe62d9803901ba 0x233447081a511ad 0xe601c8049801a 0x1560068e7f1199))) (q (q (w 0x341d240398072 0x268201cc03900cb 0x34466408d857a 0x25c35d8038812f) (w 0xcc02788d68073 0x1aec01c800d119a 0xe6032800d119a 0x5c43b68d470db1)) (q (w 0xfcc46a8b3d10ea 0x1b1c469843107a6 0x23842e988cf0072 0x2c3c3f488d911ba) (w 0x37604b839510a6 0x1a5429289ef05fd 0x32b443e817f0796 0x1ea441780dd057a))))))))) (q (q (q (q (q (q (q (q (w 0x2384467870f072a 0x39fc04b86bb0072 0x137411040dd812e 0x238c0d6898f0a86) (w 0x147443a8abb0736 0xfcc46a845d167a 0x20bc47088c107a6 0x2364370886110a6)) (q (w 0x74a07bcb0f0fd2 0x28446e80f70d22 0x39fc01c80dd119e 0x1db206ec00d119a) (w 0x27434a83390c72 0x16f41c68433057a 0x21442e985a71012 0x233c46d88d911ba))) (q (q (w 0x1aec06e803911c2 0x46604b8e7f012e 0x23b46568abb1415 0x1f72091c8dd0ba6) (w 0xe544178123057a 0x57405088e111b2 0xe406e81190143 0x18b4231403980ca)) (q (w 0x3764708041010e 0x238c3fd8e6911a9 0x234c04384d901ba 0x25c01c84b90082) (w 0x5c46b640dd91c2 0x2a5c175876d087a 0xcec186853901f6 0x235c0a188e30736)))) (q (q (q (w 0xe447088cf01ba 0x25a06ec5b3012e 0x37606e81198d76 0xf4c30086171079) (w 0x4ca0a1c4310866 0x2724564855b09d2 0xc4c3668a508267 0x185c3ef837d155e)) (q (w 0x197432a85bd049e 0x4cc3fa85f5071a 0x1b410087870312 0x1e7c470862b0a2e) (w 0x214440488cf0dc2 0x50c35e8085057a 0x23642d38a190afe 0x25c06e804911b6))) (q (q (w 0xd5c47140858072 0x238402488cf010a 0x25c35d80dd0072 0x21603280971cfe) (w 0xcc06ec04111ad 0x2e343e481688267 0x238409980430b42 0x3ea0a9c00702ba)) (q (w 0x16842cf81690a1a 0x54c02480fb8086 0x214466815d0072 0x3446686c5001a) (w 0xe600688cd0d76 0x12c41ca882f0421 0x233c46c89a71372 0xe42fc88dd11c2))))) (q (q (q (q (w 0x233c07b8c748093 0x387c09986171cfe 0x237447088d904b2 0xe40248395105e) (w 0x12040d74049812e 0x5bc3db802b0222 0x112c01780ef1562 0x1c446b804f1342)) (q (w 0x62c4ee861b1e66 0x1de407988b30e6e 0x1db417e8967105e 0x24ac19a833705d6) (w 0x77c1ca870f0ba6 0x9644dc84b10ae6 0x238446788db11b2 0x25c024803911ba))) (q (q (w 0x12c402c8b06810b 0x174c0758a0a80b3 0x238446c82590266 0xe54417815d11ba) (w 0xe40248097010a 0xb1404c887c8093 0x5c43b6889b0b82 0x21f2042c39511c2)) (q (w 0xdec44d825702ea 0x214459833902c2 0x1e7c46788e10072 0x11a45224085872a) (w 0xf344698a01091a 0x233458787f911c2 0x12404288d7001a 0x238c57d879a8133)))) (q (q (q (w 0x264040887d19ba 0x1041ca879f119e 0x12401c808511ae 0x26600688cd11c2) (w 0x2de41e9885d0c09 0x10450c857f19b2 0x2384024808511ae 0x236c0ef800d119a)) (q (w 0x3ae46780390132 0x3ac03880810451 0x21446b80410132 0x2334470870f0ef2) (w 0x2060248039001a 0x2e343e483c711c5 0x233c09985a11392 0x23040ae804911c2))) (q (q (w 0x3404088cd000e 0x3d2c0388ada810b 0x233c46d81330fba 0x1de40ae804911c2) (w 0x233401c80850e1e 0x464032800d0102 0x1260db82de8073 0x36b2040ccbd0861)) (q (w 0x206c69440858072 0xb1c0f683d30c1a 0x62c1278f9f0e7a 0xabc1088a5c8133) (w 0x280c44580990a4a 0xf9400486c711a6 0x16cc04285f9003e 0x20bc46e88d111c2)))))) (q (q (q (q (q (w 0x202c46788d90dc2 0x26601c809710e6 0x26446d815f1b15 0x237446c88e111a2) (w 0xe404b88731016 0x1dcc14883668133 0x4c1c98d470a46 0xe5c4698a0302ae)) (q (w 0x21404c88d50d8e 0x202c50c825b0fc6 0x25c5878b6f10e6 0x2344470844510fa) (w 0x237401c88cf11b2 0x1c62009c0550232 0x156470876d1a8e 0x15404bc7390d81))) (q (q (w 0x1db404b887c80ab 0x237404cc4b1088a 0x4c042803911a2 0x22cc7c084c481d7) (w 0x234446e89b90672 0xe404280eb119e 0x3446686c50026 0x236402a88c08027)) (q (w 0x234426280850026 0x46446e80650072 0x1560d483f48027 0x4c60881b90311) (w 0x3bc05a80050556 0x10400688cd005e 0x5c446b800d119a 0x344668e7f11c2)))) (q (q (q (w 0x15c410e402f80ca 0x6d2042c8cf1772 0x26a41288335086e 0x297428a881f1062) (w 0x10402a88d711c2 0x21446b87c1016b 0x2334470801311b2 0xe446888cf001a)) (q (w 0xf62042c02f0eda 0x2ff45dc88d70f82 0x93c19d88e31e52 0x1db44708a5d0a2a) (w 0x4c017808501d7 0x2d446c402f919e 0x3446688e10026 0x1db401c88d1119e))) (q (q (w 0x5bc0b988d70f82 0xbc0b780eb005e 0x3bba017c8cf0026 0x21f401c88d102e2) (w 0x109c46b4085805e 0x1c2c43680410cb6 0x93c4718e9d198e 0x2143b68a5d09f2)) (q (w 0x238400983950f3e 0x216467800d119a 0x170205ac0391c7d 0x21405a81710eda) (w 0xbe032802f10fa 0x235a02ac0550081 0x15602a8085812e 0x100446d81991b15))))) (q (q (q (q (w 0x21cc40588d911a2 0x21f4130876505fa 0x4c00688cd00aa 0x1db41ca879f11c2) (w 0x1eda05ac0390a2a 0x154c2a8862707de 0x238c1cd80fd0dde 0x28ec46c8647016a)) (q (w 0x2604439880b1432 0x21f412e873710a2 0x34466876d00aa 0xbf417d82af0026) (w 0x238446783390a2a 0x1b1400688cd1cfe 0x34466802f1166 0x207c21b8302816b))) (q (q (w 0x25c46b843b0a92 0x95c128887d0e6e 0x145415782fb05fa 0x2344467833911c2) (w 0xce428a876d0072 0x2d4467802f1166 0x1540838e4e805f 0x3446688e10026)) (q (w 0x10c0b44055805e 0x4e0ae8013170a 0x233400986c500a9 0x262a009c02f001a) (w 0x8d416383730096 0x1d2c00081dd00ea 0x1de453880b301ce 0x2ef438789eb16de)))) (q (q (q (w 0x136400588c1001a 0x233447088d70082 0xe446888cf001a 0x2364009802f1182) (w 0x6017828701f2 0x2ee42ae81571cfd 0x2e140b488331a8e 0x230400688cd0002)) (q (w 0x19401c802f000e 0x2cac25140018232 0x4e17d820e801b 0xbe5878b6f02d5) (w 0x25744b28e7511e9 0x10e18880008073 0x28f2025c5291275 0x53463388f30882))) (q (q (w 0x1ddc00083950f3e 0x9e430a8e2707e6 0x15600081f50b66 0x28f415d87bd0b05) (w 0x389c3bb814d18ce 0xe543f9879f03ea 0x1ddc15740658002 0xccc433812d049e)) (q (w 0x40fa83290662 0x19602a8064816b 0x2d4032867d04f1 0x2202ac00100aa) (w 0x14ac4448065810e 0x40fa81c307e6 0x3afc136888481cf 0x1cf41f98001016a))))))) (q (q (q (q (q (q (w 0x21c413c861510ae 0x402a81f50b66 0x39a02ac0551cfe 0xfcc0e585b31cfe) (w 0x12c52140b58002 0x1bec4bc404b8002 0x40258d450196 0x2432281888097)) (q (w 0x4bc00081f5110a 0x12c1948331069e 0x9e41f2861510ae 0x2d40fa85b3105a) (w 0x1fc44240e78002 0x1540738a2e81d7 0x37d202ac0550d76 0x119435740e793ce))) (q (q (w 0x41aa8c230ace 0x267c4b0888e81e7 0x113c21584d707a6 0x3de3648c0d20ee) (w 0x10d431e8529104d 0x1aa41d6808710fe 0x4bc6fa86af0012 0x40f9805f0646)) (q (w 0x10241a08c0081fb 0x2abc1db83450cc6 0x230c4af81d71956 0x1e7c47f895712d2) (w 0x41e439880b072a 0x3f408380f711ad 0x17c37386c901e6 0x3de000805503aa)))) (q (q (q (w 0x288c3f7863d0e0d 0xd5461185671d56 0xc22088c001025a 0xa0419583330882) (w 0x324c00085a70b46 0x30c44c48b0a8233 0x2bf429c85631226 0x185c1e98453104e)) (q (w 0x169c55786630cd6 0x324c0ea8851153e 0x2434286a9059a 0x4bc0ca8df50d5e) (w 0x3cc08381190646 0x3ce00086e703aa 0x254438f86db076d 0x466429879f11f2))) (q (q (w 0xe5408c80f301c1 0x305c65340f38216 0x9ec61185671d56 0x54e000812d06aa) (w 0x17c02a80f701e5 0x54a079c00103e6 0x15407987770222 0x2af415e859c81e7)) (q (w 0x113c47d88fd1102 0x4346338a3d05ea 0x202c1ca879f11c2 0x3de000877710e6) (w 0xedc13182fb1d09 0x265c19982af0a2a 0x1e7c30b861d0fa2 0x124a088c001072a))))) (q (q (q (q (w 0x387c220826311e6 0x2e1c20280170222 0xe5441785d3157a 0x169c4398a471016) (w 0x3fa00bc9711926 0x10ec078834509c2 0x319c0eb83b71956 0x248c4ab89691186)) (q (w 0x1e7c08c801711fe 0x297c439880b072a 0x471387770216 0x1540798e2701ee) (w 0x2bfc03240178002 0x2e1c1e9838d086a 0x21cc40585a70cc6 0x19600081f303aa))) (q (q (w 0x3c64ad843f12dd 0x25943b087751525 0xe5442988fd12c6 0x112c7f58c0681e7) (w 0x25244ae84e5076e 0x1e7c078806511f6 0x1960ea839510c2 0x32ac1a3861f1349)) (q (w 0x13842738aaf1536 0x25a44b581d7076e 0x23fc4d58957129a 0x1e7c36480f300ca) (w 0x754439880b072a 0x3fe00386c880cb 0x110445c406580ca 0x324c4398a470b4e)))) (q (q (q (w 0x3c44b4410b91ba 0x236c08588d681e3 0x2aba032c06503aa 0x1c6a088c9490e12) (w 0x2bac39e82bd049e 0x22ca08ccabd0316 0xcfc3c883331a2a 0x4644ae86190d0e)) (q (w 0x20bc46e800111c2 0x21cc405839510c2 0x19446d88d71b6a 0x241200bc055002e) (w 0x2cda032c33f076e 0x344c19886110e1a 0x234218415b8002 0x236c46c896107a6))) (q (q (w 0x58646b805503aa 0x59e46c843f11c5 0x23720b5c5a712b9 0x252a0b3c8db02ce) (w 0xa6400041118222 0x5ce14d800082df 0x20bfc29d0001 0xd34000418f869e)) (q (w 0x6660fa80008323 0x20d2c7c30001 0x4bc00041318262 0x4b60968000825f) (w 0x20d6c3250001 0x4a400041af8642 0x49609280008253 0x20dac3290001)))))) (q (q (q (q (q (w 0xcbc00041b7865a 0x72e19580008373 0x20e9c3550001 0x10c14b41db8662) (w 0x77e021829283bb 0x20f6c2a30001 0x7cc000405f80be 0x7d6150800083e7)) (q (w 0x20ffc31f0001 0xd44000420186a6 0x82e19180008407 0x2107c5e90001) (w 0x20dc000421195a2 0x8862fd8000843b 0x2112c8a70001 0x19dc000422992f2))) (q (q (w 0x9366a28000846b 0x212ec6110001 0x249400042638c66 0x9ae334800084cf) (w 0x2138c2a70001 0x18400042738ce6 0x9de714800080c3 0x213dc6dd0001)) (q (w 0x374400042839c4e 0xa3675f80008517 0x2148cedb0001 0x361400042939732) (w 0xa667668000852f 0x3b0a0f2c04303c9 0x372c000429b8086 0xa860218aa8853b)))) (q (q (q (w 0x2151c7270001 0x1cc400042a78b2e 0xac624180008557 0x2159c2e10001) (w 0x400c00042b79422 0xb3666a80008577 0x2169c7970001 0x11dc00042d98f3a)) (q (w 0xbde3d0800085c3 0x2086c10d0001 0x3e5c00042fb896e 0xc0e3d7800085ff) (w 0x2184c9db0001 0x265c000430d917a 0xc4e1d580008623 0x218bc7db0001))) (q (q (w 0x18c4000420d841a 0xc864e28000863f 0x2191ca830001 0x1fdc00043258fa2) (w 0xca64168000864f 0x2195c7d50001 0x217c000432d90b2 0x19e0338000865f)) (q (w 0x20a6c14d0001 0xc740004331942a 0xcd61f68000863b 0x219bc63d0001) (w 0x308c00043398e0a 0xcf677b80008677 0x21a0c8670001 0x290c000434590ee))))) (q (q (q (q (w 0xd360218a408697 0x21a7cdaf0001 0x297c00043518d06 0x18e031800086a7) (w 0x210cc2190001 0x2f740004227844e 0xd5e1f5800086ab 0x21acc73b0001)) (q (w 0x9e400041c38386 0x4e609c800084f3 0x21aec8910001 0x9400040298052) (w 0xd962068000804b 0x21b3c49f0001 0x228c000436d9a26 0xdce454800086df))) (q (q (w 0x1152171c2e30001 0x87c00043818086 0xe5e1ce8000843f 0x21cec8ab0001) (w 0x144400043a58ade 0xee62dd80008757 0x21e3c8710001 0x7e400043cba096)) (q (w 0xf3657f800083f3 0x20d8c1b10001 0x237c0004127824e 0x64fd800087ab) (w 0x27a0cbc043032d 0x5846d940438086 0x62204fc8dd11ae 0xaf404e41618bda)))) (q (q (q (w 0xc44199816107af 0x1ae4514833704ee 0xa0c3bb8dad06a6 0x186030816084ef) (w 0xf4c295428386da 0x169c43e8b51057a 0x235c47188db089e 0x21cc52388dd11b2)) (q (w 0x15400b809f04ee 0x11d41a840179b5a 0x38204fc373034a 0x28bc00b82778f7a) (w 0x9b42934017802e 0x237402888e287b3 0x233446088e111b2 0x5e1d5801680a3))) (q (q (w 0xba21eec47f0051 0x145429b82eb01ea 0x198c0c5833307a6 0x25dc54086f70396) (w 0x13c1e5812f1296 0x237473f83dd06e6 0xba207ac1f303aa 0x1b1c4964195832a)) (q (w 0x252c4a483e982be 0x247473f88731016 0x15407a8db512a2 0x76a07ac01711ba) (w 0xf741e58009025e 0x3ac57543eb80fa 0x252a075c04f034e 0x25444a4891d07d2)))))))) (q (q (q (q (q (q (w 0x2374439880b01d6 0x5c07a83eb1cfe 0x3ae00b86bb00aa 0x238c199833f1cfd) (w 0x4b446e833b0396 0xfaa07ac8e10eee 0x57c2d188d103aa 0x3d414081ed0b4e)) (q (w 0x4b446d88dd11c2 0x2304439880b0eee 0x15400b80eb11b2 0x3caa00bc0170d76) (w 0x1b240c4833904de 0x22c202ac21f031e 0x3ae19c8c530bde 0x3d645884711f05))) (q (q (w 0x280429c822913ee 0x62407588d311c2 0x1fcc1b9821f0322 0x33428d40eb872a) (w 0xbfc16486c908e6 0xdcc02a833301d6 0x1aca02ac0170396 0x2aac36440cd84de)) (q (w 0x15602a80eb810e 0x234c25e84d911c1 0x9bc795853282bf 0x63c4e0818907fa) (w 0x32720f6c1f30332 0x9bc32e85ef108e 0x7b40cc81910312 0xaba19dc21f0396)))) (q (q (q (w 0xfae1bf83e9849e 0xd7a1f6c1990666 0xcec1f683ef830a 0x72c46b805503da) (w 0x70202ac017043e 0x5ec61880350a02 0x7cc127810314ae 0x23646bf88da806b)) (q (w 0x133c38084530d0a 0xd43688a8b158e 0x214454f89b5074e 0x4b40f9812f0012) (w 0x5c36481990416 0x236455788da82f7 0x7540bd89350c2e 0x236a0bdc1990416))) (q (q (w 0x133c46c839b0b5a 0x253c01188d309a2 0xf6436986d10afa 0x2a7c1ca87f304de) (w 0x31941be41c190a2 0x7041bf833b849e 0x1e7c00b821f02f6 0x4bc00480eb072a)) (q (w 0x235c0cc812d03e6 0x3364645405580aa 0x2c540af417b810e 0x11bc46b800902f6) (w 0x7cc1a8845308ea 0x6642d880550f7a 0x11bc35087ea8383 0x1ef4066817b0312))))) (q (q (q (q (w 0x196c37a80da86a3 0x36e34f818904de 0x15f408183d906fd 0x57c22987eb01b6) (w 0x1fcc09687bd11a6 0xd445878b6f072a 0x7cc0e0812f0012 0x5c10f85b100aa)) (q (w 0xe8a02ac8d70332 0x1b247ae84cf0852 0xa741148b370c6e 0xdcc6b480cb02e6) (w 0x7fc0d681f3002e 0x3ac06dc19900aa 0x252c54085a28383 0x110c03f80a68747))) (q (q (w 0x14e401a8b0b02f2 0x26d426384cd00de 0x99c0a98bd51382 0xaa415f818503fe) (w 0x7cc00289e1166e 0x6641ca87f3035a 0x1be5b1895a806b 0x1bc343905712b9)) (q (w 0x13d454f8671006a 0x70459b845310a2 0x5c10f80db0746 0xa040f9819903aa) (w 0x235a01ac055035a 0x1ef42298b1502be 0x69417d80cd166e 0x1540d681ff006a)))) (q (q (q (w 0xd600b819903e6 0xd7c0a781490155 0x624114873d038e 0xdb462e80cb0c6e) (w 0x15609383170696 0x22c2053c7a906f5 0xdb431b81890f96 0x1e7c19d40ab843e)) (q (w 0x36e15980cd872a 0xd601a80170156 0x76c19983e90681 0x1541ac4149836a) (w 0xfe435f807f041a 0x1ddc727812d0546 0x87c0cc80b5170a 0xeac01a414f802e))) (q (q (w 0x66402a820c806b 0x1e1417384c082a7 0x1f6437284d10a12 0xd7c053821d0516) (w 0x57e0cc88d30666 0x1b9426885090f61 0x57c18681b513ce 0x4b409782b3049e)) (q (w 0x53c195851302a6 0x66405a8f1f0e7e 0x2be435c88d3043e 0x53e01a8017145e) (w 0x27fc812892f1131 0x43c3c2817d02a2 0x72c14082bf0746 0x3664013801d048a)))))) (q (q (q (q (q (w 0x1a9c3728433071a 0x9bc11e845f0422 0x190c036865b049e 0xc6c08e83891a5a) (w 0x234c10f80ab03aa 0x1f4517814f0d72 0x7600b80350106 0x9e471813f1165)) (q (w 0x29c0138da912a5 0x196c127806d8e1e 0x5ec1c488010c86 0x1ae410f820b0012) (w 0x1f401a8017029e 0x74097812d022a 0x47610f84a2821f 0x43c159824f00da))) (q (q (w 0x5c00e8115025a 0x5c0418e4f006a 0x122420c838a803b 0x1e2432e87cf0bd6) (w 0x278459b8471000a 0x1b651786b904ba 0x32c0e5833307d2 0x1ae412e8b3713c2)) (q (w 0x7401a8017145e 0x128c013410f829e 0x43c08a812d11ae 0x9e01a8017043e) (w 0x393c096810300d9 0x53c00e80270eee 0xf1a00ec017006a 0x83418483450b66)))) (q (q (q (w 0x69c17440278332 0xd7c1458009004a 0x29ac14681b5067a 0x9c098812f0566) (w 0x9e0cc87870646 0xd61ee80dd11c1 0x278206ec01d0d76 0x7cc0f683fd053a)) (q (w 0xcc439e410f9382 0x1aec31586c7021e 0x67c174410f804e 0xc8409fc37f1026) (w 0x7cc36389e103ea 0x43c35d802700be 0x2a045538952829f 0x76c39e81a90502))) (q (q (w 0x2a7c087814f11c2 0x53e01386bb10a2 0x9bc14682450395 0x39fc0a7824f14d6) (w 0x238c3438926829f 0x169c59b810f08a6 0x393c46c83f90206 0x238446d8b850eee)) (q (w 0x1aec06e8e7f029e 0x37600e8017004e 0x234a087c3dd0011 0xbac40988d700e6) (w 0x1b1c36882e911c2 0x17c0d68373034e 0x4bc09687770cbe 0x7401386bb01ba))))) (w 0x14f802e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(3,1761313),(6,1139547611096916113),(7,517972787932028935),(9,37481165011053486778228783),(11,1080990369440292910),(14,1035951074295857198),(15,1058469619772219438),(18,129202750808110),(19,8892389115898971480110),(20,117661637206151),(22,136354274148449),(23,69521278336062065973321750),(24,1139543211910078497),(25,1008920128266493985),(26,9150621011633428160558),(28,623992510446709197962950139942),(29,517963990765748250),(30,4381495706021261461097490666356870),(31,1053970420540760265),(32,1035928528602734689),(33,309519466273487145732711694368),(36,16711950369),(37,626469296813802820954270023795),(39,9150666050926625734753),(40,76171477301772564564811809),(42,2810221966267085034483691592925664496715718702),(44,747771098652333547634081218592),(45,8302025744948450189458),(46,9150666047628023357472),(47,11611234350),(48,810741401750978606),(49,9731162145),(50,6490995049958923789829221466472480),(51,129203958825006),(52,132506654679086),(53,7896026202250874249295),(54,41377110008945446297490721744513876014),(55,9150639029324633497699),(57,9334597490184097824800),(60,2877773149089082458118),(61,79724190720046),(62,14698537099),(63,79724190687278),(64,9298244509318241706126),(65,1085481321864765486),(66,10268844128),(67,113809051148334),(68,648596970684858415),(70,1080977719619756078),(72,1360112928539549713),(73,3948013102775342137361),(74,132503836139566),(75,15100747921),(76,9150598432603804917792),(77,4612167953620597448730),(78,131951059501088),(79,559615092755095888628296859694),(80,72544183289055869797777441),(81,1085460978416574510),(83,238048294338592),(84,139103053250593),(85,8892366571509266989102),(86,138555177050272),(87,36271907132028932963270696),(90,1058472370967797806),(91,33798608172834084827045338062267115496124772057094),(99,134702389682331),(102,136351657107488),(103,886441239347352598115571785766),(105,29319845736440270149992480),(106,527418073891008798754985894024),(108,59489240974877389944358554225391034390),(109,74961481309759894687432736),(110,1035951074295627822),(112,9150666047630171619360),(115,5132043911671826842771677682745459),(116,11142315362309238022189),(117,74961887250726102709985326),(118,1042420474522404676952757035030),(120,623996742056120814831286444074),(121,623996742056138889707431813226),(122,72845861256057375463465006),(123,337599989572097870611900549128583551803438),(125,1085491215992209441),(126,2821381867603695898037479314666647900323209262),(127,1117019163639832609),(128,37783396492987537794793501),(129,132503030603822),(131,337599989572097857916297614040440932483104),(133,5111761502069724806901124356120618),(134,1441245343005392928),(135,932345737978658862),(136,623994323983120713863026966570),(137,4464508412844644319273),(139,37783064406563713448386600),(140,33618529835044814074289490149911464652152704344110),(141,139104395567159),(142,9335174030110836047918),(143,74962403881174953736159346),(144,139104395132983),(145,911196413097306375661424533537),(146,10537361555),(147,129202952192046),(148,10537361547),(149,792352654146776720171770167328),(150,14698127515),(151,14698111123),(152,14698111115),(153,8486511194034660122657),(155,792727004046802990),(156,453139555692417297216544383126),(157,981902378725998713),(159,343045836812815443501566690359688878538798),(160,136351656902713),(161,896343550735798011287080624226),(164,986386186337894432),(165,113809184874542),(166,1441281077133295648),(167,1035951074295808046),(170,5131991912145547659635698408038515),(171,8486484176286730051672),(173,579422134675060176569446064174),(176,810742502336348206),(177,111834825846870677289590834),(178,9334597499530617749536),(179,9298240005718479364138),(180,10201727009),(181,9298194909241348546659),(183,12282405043),(184,15100780697),(185,12148170899),(186,1085491219147202705),(189,69521315265632344711684142),(191,12148170866),(192,9335169494067830333472),(193,8671005642625155178542),(199,16980091061),(200,12685058205),(202,344406966260216775058047412409662939775091),(203,626471413208889942710598041628),(204,15771983918),(205,1080990916376125472),(206,916151799441142539984130727986),(207,100616656707630),(208,113809922834465),(209,127004935774254),(211,100616522227758),(213,127004801294382),(214,12013887643),(215,12685041819),(216,8671005642622873157678),(217,309521583996839014005503033384),(218,12617924778),(219,12617859226),(220,103366039781530),(225,1035941725963640878),(226,136905372278830),(229,12617924762),(232,307043890308155370335036063782),(233,16980091037),(235,8855491124144945102947),(237,11946770586),(238,1378164161628233746),(239,1378131176279400466),(241,2039894),(242,1918668573440794230794),(243,41377109999027415036003636861764747296),(244,53175408126124311449108911534423597103),(245,9150666050929377591329),(247,75263602079690012673384598),(248,34760196392147388622708762),(249,11476754478),(250,12282388627),(251,1058470171138678830),(252,12147990675),(253,9335169526510873321587),(254,75264524574524632911257745),(255,12685041835),(256,16980091053),(257,12684992669),(258,72846451146494834606006328),(261,12684976283),(262,129204562903086),(263,113811265773614),(264,12416622746),(265,15100772385),(266,1085481321059459118),(267,131953543487632),(268,139103321907373),(270,16443154602),(271,1085493966248714286),(272,129758144315438),(274,1139534965237260402),(275,981888084269564047),(281,9150666052578712027296),(282,93468824330354),(283,1360113478899384334),(284,16980385825),(285,97318256042030),(286,97318255845422),(287,97317987409966),(288,94019452526638),(289,14315236417675976892448),(290,12683968544),(291,9298240006267967348906),(292,96768432914478),(293,76170960693850508305948751),(294,12617859219),(298,113648325319812956455591992),(301,3416435),(302,819739803905843246),(304,14316114619603850887185),(305,103365905563694),(308,97318390079534),(309,8670987648019867975726),(310,97318121644078),(311,132503030800430),(312,1098981673037348910),(313,129203757498414),(315,9150666047628023578656),(316,1135039063265132590),(317,120960977617053),(318,109412029908202684592807978),(321,93468824289326),(323,15100747809),(324,1837521980254511183),(325,12416622762),(326,100617327837352),(328,824252201572737178),(329,129207314825355),(330,623997044324487281515031126223),(331,12617703571),(332,981896331814846620),(333,2250736989464842010634),(335,6937391256114866212516770131591240),(336,91284894117780385517895718),(338,9335065932723656450247),(339,139100369076378),(340,819754100241612915),(341,103365704048686),(343,4026925088),(344,101716369686574),(345,986385086827159598),(346,76473708761182567714938927),(347,10537361542),(349,12684951709),(350,113809185431598),(352,563016481593065532),(353,96723215973965198516518944),(354,15201202550773159034905),(355,463918595677175822),(357,616564265563687257995042103411),(358,995407130696958108),(361,846777345595457582),(362,6936868843000473018281953585455155),(363,1396146674501828646),(364,8670793958046955520046),(365,1396146674501730326),(366,1396146124410372118),(367,136904298430497),(368,85221144535073),(369,66497856874319423049252979),(370,127007485648942),(371,126457662332999),(379,846763050601955374),(380,963853891261915191),(381,846769099258085422),(383,1135006074090520730),(384,67793061914370416743557066646935142440),(385,1053940179675463727),(386,4612231017211466883163),(387,1053963823470993606),(388,100616723710066),(389,1008903634651824161),(391,7505115550092362133623752429551632),(392,846776797584769139),(393,8670987648018660163630),(394,12765664863547799822362),(395,129205233991726),(396,995364245246730300),(397,139104932995279),(398,136901815599274),(399,1058470168857100334),(400,1053962723153600659),(402,139104060088490),(403,1053945678844493871),(404,129758144512046),(406,129205234171950),(407,1139543212648120366),(410,1139539913039519790),(411,8855504637148823732339),(412,120960977658003),(413,1441288232415666208),(414,16980091048),(415,4612231017211802509372),(421,819748601005752435),(422,4206091864026900660242),(423,132506923581613),(424,40047658886844524638794262576947413038),(425,1139510772894089331),(426,139104597278877),(427,134705946468398),(428,8670663344861400154158),(429,981868287690743863),(430,9298217453630516314158),(432,557139513063120957533694918688),(433,29319808829438021958082586),(434,1139534412393635886),(435,1058472915756965934),(436,463901001343385614),(437,12766200854575686836250),(438,12148097178),(439,1139497026381037614),(441,94018043166766),(443,4026990640),(444,175925887434784),(445,175925887369248),(446,175925618933792),(447,623996742093032377854448730280),(448,1342132619454013450),(449,614088989948012807706387939485),(455,15101288481),(456,93696215596118192817561625),(458,413),(459,8671010126431492587566),(461,138555109056627),(462,846761401334513710),(464,123323420671536547729367072),(466,123709756686493),(468,8560329705973458714759),(469,15032762401),(471,8670983143871089336523),(472,5755947167478973161532),(475,1441218405239021600),(476,10469359649),(477,113652235457531251960594505),(479,1085495065021898798),(482,8523382166934332252206),(484,579425459663894030720105799722),(485,100617327558790),(486,120410953302163),(488,544988887400505376),(490,1139511322582794408),(491,8855369479122558763040),(492,92918464438318),(494,113811735502894),(497,12618117929805699014681),(498,1058470171943985198),(499,34349325082318443007505154443561668482971942191156),(500,11878760480),(501,5111781311226121239381444705878048),(503,1135011021490299036),(506,1085458779393286190),(519,108208011521560239305146455),(521,68009604453651418717520008),(524,1067473522573025395),(526,76473708761177075190784115),(535,113813011087375),(552,15089999668771979329568),(555,111834272426527463511351346),(557,544999334170386520),(559,98967926169768),(563,2454453841690544221455374980022299),(572,9003029042994028437618),(574,121510196109427),(575,118211392626734),(578,995415378242396315),(579,9335169517711894126649),(583,37783396483989687744757812),(587,74962293205220159091564751),(589,76171477306278366437564558),(590,8892389116998886039767),(593,139104932995244),(596,1139543212647940268),(597,136351656149024),(600,62126165450784),(601,72846488039973085749116960),(606,12618608887587232473170),(607,7708226811039945298484965820522553),(609,1540278906820018198),(623,9335043359741346840601),(626,1441214006856851488),(631,1053962173397303378),(632,36271058496239748084465688),(633,59487983428382150590640564383324520527),(642,1121525514932789455),(644,136903761952921),(645,1612345298024603689),(649,72846525437937515333238830),(650,4026990624),(651,1139547061341700301),(655,1558296054712647706),(656,1558296054712582170),(670,139103322202145),(675,486447589735653418),(677,9298140861647639371873),(682,1139527816330846322),(687,60150102410084754279964678472482504744),(690,990912328840200306),(692,12987070831177367224352),(694,9335106470618532126927),(698,4464621025927757226016),(700,5111781311226158132898731801182364),(701,581900129045392941349270601788),(703,3416427),(704,8855256894083166822423),(706,34760565381070958293868591),(707,563016481593196636),(709,14020088512500852293692),(711,5903665253400881897533),(713,123709756244001),(714,123323420671523352985853984),(717,7140032177226189398198473196314656),(721,66194370739048437453832234),(729,15436898419),(730,15705333875),(739,41376623181589497702688905169403076640),(741,124807925784691),(742,1040445326933418126),(754,6715299456501741838415),(760,1139534415481421978),(762,614091105900306089425457766568),(767,8486322022506594091054),(769,9335137992517053218992),(773,932341891030196270),(786,1040428282355720238),(795,132503232192558),(796,15100747804),(799,8634112154473641828406),(802,765704855117422638),(804,16443531378),(805,9335115480016474161266),(806,596758736424455115553405264077),(811,61964384938171274156474513),(812,68723235217453),(815,792727003308638254),(816,123709756219537),(817,58830449360938),(818,130306021105862),(819,101716235460654),(826,16443400306),(828,134704335839346),(829,15235440754),(830,15235178610),(831,14161436786),(832,124808731189362),(840,113813010653230),(845,1117024661198209056),(853,1135043461982658675),(854,9335169526508390031475),(855,626472622134709627167352127603),(858,129207046324394),(863,1085460978416599086),(868,1117019165787865203),(874,1693419988130267192),(875,1693419988130136120),(876,1693419987324829752),(881,8486322025807008301102),(884,1277985),(886,1711436585663037532),(888,131957099831405),(889,1711436585126035516),(892,1139544861915750605),(902,950359589014364275),(903,432),(907,1135037413930401981),(910,8892393559568301883424),(912,1441214007192444960),(913,4464621025927824343072),(917,108505704541429080116363312),(921,222652312666118),(922,224851335921670),(923,224853617901608),(926,96768433111086),(927,136905037275306),(932,932338592696590382),(934,311),(939,1441214007192518703),(941,1067482318196007054),(943,932338592495231022),(949,164380478373928),(950,16644243513),(952,13208332681418425950255),(953,139103321661585),(955,15033663521),(956,3547439),(957,111834272426527467806548055),(958,3186995),(960,168776242905094),(962,117659959230487),(963,1085468126920122414),(965,1085496714423746606),(966,3547447),(970,1103499570611110003),(972,129207784136843),(980,3547457),(981,30790016974870),(985,1040445324785672238),(987,224306009833544),(988,1040428280677720110),(989,1472739207067369544),(990,1761394),(991,626472621396740794924316057715),(994,9335137998015014060238),(996,123709622419609),(997,8597218666330316947502),(998,1053956123802296367),(1003,33853797224871843798065199),(1008,14020088508102268911645),(1009,3416411),(1010,128657490829387),(1011,13356528173644411396194),(1012,3514715),(1014,1139543212648317130),(1018,74962293200719308108980422),(1020,3514721),(1021,563003285842886688),(1026,13872496542212319518776),(1027,59485386977857125768472550465236992038),(1028,3449191),(1029,3481959),(1031,886401642377635721902182293551),(1032,1612416773058781282),(1038,544999332492271641),(1039,53332488683552),(1040,104580717454789895864901658),(1041,8892384605702140387535),(1042,96723400707168341942788128),(1043,9335169523761758765171),(1044,11807033199947459985440),(1048,66528238829624),(1049,10470228001),(1053,16912711741),(1055,16175136817),(1056,9335065931621728469106),(1057,70730646945145091893354696),(1060,76171477306278366437540040),(1064,420),(1066,1135020366264647741),(1073,1085494515199189038),(1074,67704310532953211643822112),(1077,11142297321521979711530),(1081,424),(1084,579422437386274564424498511987),(1085,1013427578063700083),(1089,932338592495321134),(1090,131956429406352),(1097,9335169523761758806131),(1098,1139545411805782232),(1102,83568722632727),(1103,932341891030114350),(1106,9187491979034602586227),(1111,2213825487468602064910),(1115,1441218403963764753),(1119,72544035498868365467181078),(1120,704545),(1122,9335137998007966294048),(1123,12987052826125109264416),(1124,8302021240799134081227),(1141,66524144861216),(1142,10470162465),(1143,1135030266030686301),(1146,517972787932479526),(1152,113810661818503),(1171,63779392733266),(1172,12214804537),(1175,68722698223645),(1176,1053969871657287846),(1177,9298239943588489093232),(1178,9335169523759611019379),(1179,940910601334073624669629104188),(1185,8302021239149329752179),(1196,563016481593032760),(1203,26391433527334),(1209,139100838338653),(1219,463901001410535438),(1225,3088695),(1226,9335115471219240435867),(1228,36573843430029008950460454),(1232,16107307105),(1236,66527433523256),(1237,76171477301746171789574232),(1238,13651153631026661179442),(1242,626472622171535567917967384691),(1243,7505115550093174195750185911320626),(1244,62126433886240),(1245,13892804747),(1248,9335169526510470668403),(1251,74961665777157746266177568),(1252,1139543211977072800),(1253,1751943688910684175),(1254,1441214006924009504),(1255,851280397144834163),(1256,347),(1257,563003285842837578),(1259,517964540790104090),(1264,579422134970316159343226077299),(1265,1396182408629731366),(1267,1103481976277581939),(1268,1080990366688133217),(1270,14765719648),(1274,16174096433),(1279,48384350666774),(1280,12987052816778924843040),(1281,108208011521560239842902054),(1282,7505070978810781986970028349177906),(1283,3449143),(1284,11806461172968749006865),(1289,3383643),(1291,32989040082969),(1292,416),(1293,9298212941231439978587),(1294,12618554794363924963398),(1296,139103322218696),(1299,3481903),(1301,3383607),(1302,4464634531777025081376),(1303,2039922),(1309,3416445),(1310,1117015865104793657),(1311,36269877760486248263516184),(1314,138553095626845),(1315,3481963),(1320,1053968764427460658),(1323,1116992773346951200),(1325,968390482010407054),(1326,3758489632),(1329,1013423729370464327),(1330,8080637785666051260531),(1332,1441220603993653277),(1333,132503030833198),(1336,12618036865563303231567),(1342,128650578813027),(1346,13873068562588793446456),(1355,4612208486565724749856),(1356,14020966716625668972576),(1357,1441220608355901472),(1358,9335137989766931775669),(1359,3449203),(1361,3039553),(1365,118211392684167),(1366,129207784038539),(1367,517973337956999210),(1371,16107962512),(1374,108203325485551235583762470),(1380,139103322202328),(1382,321),(1387,1058466323049865370),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1392,103916265373864),(1393,139104932864033),(1395,1135026963334570077),(1397,93469629595694),(1398,1139543212648317098),(1403,7933045819780329840787),(1404,2040035),(1410,596757829582484924594895847593),(1411,1360149213027319846),(1415,428),(1417,74962034455346687356141628),(1418,343),(1420,123709622509772),(1421,136904298930380),(1423,123709823836364),(1424,123709890977992),(1434,1139544861244612796),(1435,8634062630277010899082),(1436,851278746333962378),(1437,139104396075177),(1438,12765664862997775466522),(1440,132505983885488),(1444,8634067138824709456076),(1447,1135037413930541228),(1448,13356005721448725102666),(1451,1135039612953886941),(1452,12765709902292852490266),(1453,139104395559032),(1463,3514711),(1467,9187577554574280925337),(1468,13893189767),(1470,15101296729),(1473,130307229155533),(1474,15033630753),(1492,1035948325181448397),(1495,1053962173465329862),(1498,224858516987944),(1502,3506223),(1504,36574175471422334782791712),(1507,138553499271261),(1509,111834788881267204559659058),(1511,6789226075724600008847),(1514,1139531664017686696),(1534,139103053611165),(1539,114852565094406983399596124),(1540,1085496717980836020),(1543,132506990485703),(1547,130305953980587),(1554,14351810109017361276934),(1560,118207768879242),(1570,74962293209726507833589975),(1580,1085496717980852429),(1582,113259563843727),(1586,16644489273),(1587,1117024661197946937),(1588,9150666037732418789433),(1599,130306826453197),(1601,1139540463198101692),(1606,1035947225669820618),(1610,113809252556943),(1613,569517707961641409315949715604),(1615,13651153627726985224245),(1617,129207784562827),(1618,127007486197961),(1621,13208413748962376736809),(1622,16107307057),(1625,13893156879),(1630,1135039612953886923),(1635,139104396075184),(1644,113812943519879),(1645,12618090910408166268950),(1667,213308745850927),(1668,123709890822301),(1671,222104838873135),(1675,113812741644303),(1694,109413622153383),(1699,136349643120727),(1701,544755278406032920444406988938),(1716,98416425255046),(1718,1135028616763613340),(1723,1135039063399309484),(1726,1058470171944542378),(1733,1499222),(1740,1049465171377447046),(1745,129207784546474),(1746,79170139185167),(1747,113259361722383),(1750,16107962574),(1752,76170628652458287556034715),(1754,16107815009),(1777,123709488201888),(1779,74961702841849758124408984),(1786,9335151511563211866284),(1794,1080994218401956011),(1806,15101263905),(1807,13577348635934797389872),(1809,132503232192657),(1814,623996742093032377855321178280),(1818,16107815056),(1823,15034073232),(1824,117655865139289),(1825,12281716825),(1827,1892466),(1829,8634058125027780444298),(1831,15033565217),(1833,123709756276893),(1843,13208386729564038815782),(1851,579425459663930110096941596806),(1853,11437526291494759424041),(1855,1499250),(1866,1035945026109628550),(1871,128106997825704),(1872,981870491076845706),(1873,9298244509317503254700),(1878,927826745054322822),(1890,136904298954956),(1927,113809856544902),(1932,123709823361177),(1933,1139539912234213546),(1934,1085496716705767594),(1935,1085496717511073962),(1944,1085484072120484009),(1954,13872496542763753201720),(1958,14020088509750865256508),(1961,136904298946720),(1962,136904298463389),(1983,7261399777570449922909246547361830),(1984,136904298438801),(1991,123709823328401),(1998,96768164479022),(2004,136905372278929),(2013,9335137985368885264541),(2016,1116992772810154000),(2019,9298140877039728304144),(2023,3099395317540793491503),(2034,119857237680263),(2047,100615582834826),(2048,13872496536165609562167),(2059,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba4077802d11ad 0xe1c43c8a5d05d6 0x8ec22f8373136a 0x43c09687770416) (w 0x9c06e8131025e 0x9bc535828d049e 0x1b1c35d89c1029e 0x29ac1ea801d002e)) (q (w 0x5c00e814f04de 0x166c7ff8138804f 0x6d2016c3950fe6 0xfa401680ef8666) (w 0x9bc146802711ae 0x1ddc0a78a6b0206 0x240d3810f025a 0x1aec06e8131025e))) (q (q (w 0x7473f801d002e 0x49c15e8ab6802f 0x296c20b80a4803b 0x30c401b80d50862) (w 0xb0c1758141057a 0xccc083818906f2 0x1b9c0e58001054e 0x75438787a904ba)) (q (w 0x5cc357402780be 0x9c01bc1ff005b 0x3841b9801d00be 0x21c480889e804f) (w 0x393c15e8e76814b 0x9740528027000e 0x3f02013c017003a 0x5cc22f826d089e)))) (q (q (q (w 0x134464d40d586e6 0xaa446982bf143a 0x72c06a8005075a 0xbac6338a3d0666) (w 0x1ea452b837d055e 0x93c3878b0f16de 0x8f4219838d1c96 0x97400b801d004e)) (q (w 0x74c5fe82e281ab 0x392c06a815d0eee 0x7412e8027047a 0x74c07b4027802e) (w 0x7600e8027036e 0x234446c827d11a9 0x291c0ea802791b6 0x7413580d590e6))) (q (q (w 0x37600b825d0b66 0x1ddc46b8c6906f1 0x3740db833303a6 0x7600e870f0f52) (w 0x19603283b711fd 0x37655e89e311f5 0x3de7e38c07112d 0xeb40c4817306e5)) (q (w 0xaf4305843304da 0x113c06e818b01ee 0xccc0e58281136e 0x3cc07886c900ca) (w 0x2184387878d0f52 0x2a7c439880b072a 0x44402f801710a2 0x16cc00e827903aa))))) (q (q (q (q (w 0x257430c830481bb 0xa141f340f7927a 0x26dc4d581d712d6 0x255c47f893318ce) (w 0x21cc523839510a6 0x3cc0328851153e 0x393a087c70f0f52 0x28741c68433057a)) (q (w 0x230446d80f109b2 0x5c5878b6f01ba 0x7413c81d50222 0x9e408540dd8b66) (w 0x9e408888db0b66 0x740ea80dd0b66 0x3de08c80f681bb 0x3d3414083330371))) (q (q (w 0x250449989b712d6 0x9e446d88d701ee 0x214454f88e10b66 0x20bc43088731016) (w 0x7406e8dad072a 0xccc255401d802e 0xbec1ec869a81bb 0xbea07bc0dd073a)) (q (w 0x393c1b781d307b2 0x3de00e80f70eee 0x3dc028801d04ed 0x240438060803b) (w 0x235a028c23506da 0x182c446401d803a 0x6143428d3d1e8a 0x32426786af1bea)))) (q (q (q (w 0x29415b83731d42 0x23ac391824f09a2 0x82c02f81c305ea 0x6641ca844f10a6) (w 0x186466857511a6 0x23ac15b824f0149 0x75403088ff020e 0x5c47086e70332)) (q (w 0xe6c2a5401d803a 0x7407980f1021e 0x9dc0cc81d5002e 0x8fc480401d83d6) (w 0x93413188830012 0x7ac00e81c301ba 0x1e64135401d9b6a 0x3de47588cc80c3))) (q (q (w 0x41e12680e70369 0x42e48d84f31281 0x49a00ec01d11ad 0xec46a408d811a) (w 0x18541e9808d022a 0xee46985b30332 0xe3419983d70865 0x117414082d50396)) (q (w 0x233446d88d508ae 0x2c3c5b788d311b2 0x23601d8851153e 0x150434283551165) (w 0x11744eb89270a72 0x23408a88d514fa 0x1ae4469803b11b2 0x974135403b945e)))))) (q (q (q (q (q (w 0xec6da408d80c2 0x180201dc017003a 0x1bc44d08a7d0296 0x291c46c88e311b6) (w 0xec2d9827910e6 0x3a8401282b68077 0x7401d8a2e821f 0x7646b83ab1b6a)) (q (w 0x66431683250951 0x4463e5865c8077 0x21a463287a90255 0x183c1cd86170dda) (w 0x23340cc88e10b66 0x46610f803b11c6 0x28041e986b511a5 0x1e9c50987f916b2))) (q (q (w 0x454632812b0f3e 0x2914471811900a2 0x66447088cd11aa 0x7410f803b0386) (w 0xd5c5bb4119802e 0xccc26d831d1136 0x11742e3857b01a6 0xf4c46a8a4511c6)) (q (w 0x1cfc30a88d30a26 0x4645178af90d72 0x87c01d81991e3a 0x34e46b8017003a) (w 0x7406982151c9d 0x121410640d38332 0xcbc2d9867d0c96 0x4660cc8aed0c5a)))) (q (q (q (w 0x532046c5b30119 0x4e638782f50f52 0x4aa0a5c90512de 0x23344708c65159a) (w 0x7406981190296 0x34c0468a2f002e 0xadc1ac412b802e 0x393c05186bf00fe)) (q (w 0x34c046812b0eee 0x28e00e80170332 0x291c12787e70219 0x1c3c43988eb0f52) (w 0x238446d8c6514fa 0x7405188cd11b2 0x21c66c8fba81a7 0x4ae0e9836f0aaa))) (q (q (w 0x235c069c0d30301 0x1eda0a5c01d0636 0x32ac1dd84e108a2 0x29f42b486ed0c3e) (w 0x235452288e30736 0x202c46c88e111b6 0x21cc3f9885310c2 0x5c051814b072a)) (q (w 0x2b9c463414f919a 0x93c19980a505ee 0x1c3c3d488eb076e 0x52c47083950fe6) (w 0x53e466814f002e 0x54621988110101 0x196c32184151d3d 0x54e0e2821f0cba))))) (q (q (q (q (w 0x57e22e845909e1 0xf4c1ff89d30806 0xccc09281b882f3 0xabc11e81731166) (w 0x2de42188009125e 0x54c0bc8189049e 0x207c22682f3038a 0x2914471887d03ce)) (q (w 0x70c46a88d911b6 0x53c36580170106 0x7410f80a30296 0xd1c5da830082f3) (w 0x2a640a9824f055e 0x1fec29f84490a16 0x18fc482888103ce 0x5e447d88fd11ee))) (q (q (w 0x21cc3d488611016 0x5c041870f072a 0x28c0a5814f0d96 0x52e0a78a2f003a) (w 0x235a0a7c2810395 0x740418e4f0296 0xe8465584508297 0x238447188d114fa)) (q (w 0xe543f988cd11b2 0x52c06988731016 0x10dc23341538146 0xdac40f8a010876) (w 0x235452288d109de 0x1fcc3f4815311c2 0x5c0698395161e 0x34e46b80a30296)))) (q (q (q (w 0x10dc21d82f302bd 0x23440f384ef103e 0x236446d88d5148a 0x47451786cb119a) (w 0x7400b80d311ae 0x761d580a30296 0x39040ab4035806a 0x7400b88e10d8e)) (q (w 0x7473f88d7006a 0x54200bc01d0d76 0x804155401d8b4e 0xbd40a640358312) (w 0xccc16088e28147 0xe7c26788e1052e 0x17c446485391642 0x5c23983cd0672))) (q (q (w 0x476494825481a7 0x34e1b980d30d91 0x218429c858b11c5 0x1c341ca85310be2) (w 0xdb418881db0666 0x3ac00b80d311c2 0xdcc2398b3681a7 0x9b479840eb8332)) (q (w 0x22c2f885571aee 0xc7c23983390312 0xdb40938da30652 0x974075815b0696) (w 0x34c2d980170d92 0x156c3df853281d7 0x168c4d6816a8297 0x19419981cb0502))))))) (q (q (q (q (q (q (w 0x1e7c0ea80f301e2 0x5c235814b072a 0x2cdc4288a9f08a6 0x9741a5819913c2) (w 0x3c6075800501a6 0xf3c11e823b0055 0x2c845a78b570cb6 0x131c26580f10b32)) (q (w 0x11ac0a5805f099a 0x9740cc89e1166e 0x34c07580050696 0x155c2b2402b802e) (w 0x1ef40bd809e81a7 0x1f405a80510b62 0xf92069c01701a6 0xe92075c2930cf6))) (q (q (w 0x18dc1ae82790d02 0xd64010873d0436 0xc5c1b6884101d6 0x5c0cc8127041a) (w 0x27e0f9809e8043 0x3ae0a087850f55 0x27c078c67f03b5 0x52e01580210b62)) (q (w 0x14dc02bc0570505 0x27c11a80090296 0x52e01580210b62 0x2c3c2688b6f0979) (w 0x2cdc229855b0b32 0x3e740c58a02829b 0xfac1f488731016 0x16642ae82ff030a)))) (q (q (q (w 0x2c3c5b784bd09a2 0x2cdc22981cb0666 0x234c0108003029a 0x17c00b80d30f7a) (w 0x2cdc33f802b0296 0x34c010814b0006 0x3a8c2cc41518056 0x2c5425e84d10d36)) (q (w 0x114c0a8823d00fe 0xc0a6805f166e 0x1ef446980210296 0x3c400b802b01a6) (w 0x840a58003166e 0x1b22001c02b01a6 0xae37d8599075e 0xac13c86370221))) (q (q (w 0xc5c30a832906da 0x34e2d98199011a 0x10cc51084c90b31 0x52e0f980f19c96) (w 0x52c0a6c2bd0d35 0xc00b80d30d92 0x5460ff86ae8297 0x7ec58f82a5175d)) (q (w 0x34c364814b02a7 0xde20a5c0170006 0xccc0afc2c3090e 0xdc1ca879f0396) (w 0xecc57b403791ba 0xde41c3846d0282 0xccc0c4826f1e62 0xe543cf81cb054e))))) (q (q (q (q (w 0xdcc01b86c903f6 0x5ae00b80d300be 0x18dc2678e951e61 0x5cc0658d690312) (w 0x7ec3648b1902d6 0x5c0698373006e 0x72a01bc1f300be 0xf2446d416b81ba)) (q (w 0x273c4f386ff0c2e 0x52c01b800502d6 0x75400b800301a6 0x52e0ea8166806f) (w 0xc00b80d3006e 0x3664326864282f3 0x21c11e865d0cb6 0x34c0bc849b0fea))) (q (q (w 0xdc02f80170006 0xdfc0e48f9c806f 0x291c01341798cba 0x75401b817b90e6) (w 0xde00b800301a6 0x21c0bec9010ebd 0xe543cf815e810f 0xdc0db88dd0666)) (q (w 0xccc0db415f802e 0x1e7c0af80f300ca 0x5c00180d3072a 0x3da032c03711c2) (w 0x57e08880f3849e 0xde01b88e100ca 0x1963de813b11c1 0xc03287730d35)))) (q (q (q (w 0xa9a032c037002e 0x1dcc2f2413b82fe 0x2364470869b11a2 0x1ef40a68e768303) (w 0xc0cc81f3006e 0x69e07b88e0834b 0x2960d280cd0149 0x234446a86f10a8d)) (q (w 0x2940d2c8db11c6 0x6640ea800300ca 0x24c3b9887c80cb 0x234446a82e700d6) (w 0x236447088db1252 0x4ec0c4826f160a 0x234c02f81990006 0xdc00b80650f7a))) (q (q (w 0x23443f282c68127 0x5e4582807111b2 0xbea052c8d306fe 0x294127826f048a) (w 0x17c03287bd0126 0xe01b80030332 0x6da01bc1c300a1 0xcda001c00301ba)) (q (w 0x156c38180fd0832 0x5c0b3820b0332 0x1460cc81d50006 0x5340f9819901e1) (w 0x59c02880170d92 0x2122028c19903aa 0xe7c2cc823d1682 0x54c3fa88230936)))))) (q (q (q (q (q (w 0x1b2423f8373025e 0xc0cc801700a2 0x226c40e806e80a3 0x134446684fd0cd6) (w 0x106463f8b8308a6 0x37d43818685066e 0x59c4288a9f0ab6 0xa141ef8adc80cb)) (q (w 0x198c65586210172 0x29f455789270cda 0x236c471839b11a2 0x107446c88cd11c2) (w 0xdcc00580650d92 0x17c0ea8017025e 0x21cc40580030416 0x6640288851153e))) (q (q (w 0x1444398a47004e 0x23fa028c1d50332 0x240c47e8905067e 0x1be08e88e080cb) (w 0x24e02880db0005 0xac2cc85710625 0x185413c86c9075e 0x133a015c5b30652)) (q (w 0x11f40a284291d42 0x11fc24e84970bfe 0xac28986c91bc6 0x5c30a8da30652) (w 0x17fa015c1c30b66 0x3c6364814d1556 0x3c207ec17d0bfd 0x3c602888e102be)))) (q (q (q (w 0x5c1b280dd020d 0x24c078808d00a2 0x1461ca885300de 0x14e400b8c450d91) (w 0x2c3c3f488d506d6 0x1f943008617022a 0x291c46c8a7d11a2 0x14404688db10e6)) (q (w 0x146001809301e2 0x1be0e681c70e79 0x4d4063857106a9 0xd7a049c24d036a) (w 0x4e446640dd842e 0x24a454240f191c2 0x47634288dd11c2 0x214c105805f1bea))) (q (q (w 0x1a4434d4139872a 0x238c378860507a6 0x21cc523813911b6 0x4e6078800303aa) (w 0x17c097835106e5 0x2254607413b835a 0x4d43e483b504e2 0x4ac28b81771fca)) (q (w 0x4ae00b87bd1392 0x4ac24d823d0149 0x20c3de813b0fea 0xc02f820b0272) (w 0x3c42d881c300a2 0x2940a680fc814b 0x11e4064805a8257 0x5fc10e8149023e))))) (q (q (q (q (w 0x4ac08887bd0c6e 0x5c07885b1014a 0x2cd202dc0510006 0x2382052c1b5018e) (w 0x29c41c88d91c3e 0x192c30b80a50666 0x14400b855b11ba 0xc0cc82b3049e)) (q (w 0x238c2e9872a814b 0x2364470840f1252 0x1ef446e88d3018f 0x93c05282790b4a) (w 0x66402880030566 0xd8446c40a580b6 0x1dcc11081410df6 0x2384029808b07f6))) (q (q (w 0x74c19e8fe500ce 0x19240da86f90666 0x14400b88dd0cfa 0xc05280610332) (w 0x1443de40a580b6 0x1b8c09283ee8193 0x6640c1832d0cbe 0xc05280cd01e3)) (q (w 0x167c3e48176814b 0x4b430a85290b32 0x66415981031e3e 0x6400d82728223) (w 0xb9c1f1889a8033 0x104c3ec88cd11c2 0xb241998019014e 0x240c481b5004a)))) (q (q (q (w 0x9bc08882b10cfa 0x4bc1598f1f049e 0x66402d80030262 0x2943de88d3043e) (w 0x6c200dc051002e 0x6240c88fe51d5a 0x3c40da810304de 0x6c03081190cfa)) (q (w 0xc0cc80a5043e 0x2cd200dc05b00a2 0x2961ca8853023a 0x24a44718a691165) (w 0x1ea405280f191c2 0x4b400b820b0e1e 0x31fc5a440a58006 0x2ce459a87030cf2))) (q (q (w 0x4662ad8131025a 0x238446e892906c1 0x4640da833311b2 0xd2428a41198ab6) (w 0x238449488e31166 0x4b40528119023b 0xc028805b0036 0x89430140a5802e)) (q (w 0x1ea4078833b0ab6 0x6c2d8812d0e1e 0x5c052800300a2 0x60428b87c8814b) (w 0x238403580510b32 0x2c3c3f4836b0a72 0x29446a88d111b2 0x5c001811500b6)))))))) (q (q (q (q (q (q (q (w 0x22ca028c0c90036 0x144471809b1e32 0x23541b5806b0a72 0x236447088db11a2) (w 0x29458787e90192 0xc08a805b0036 0x4b43744003802e 0x1c36480210037)) (q (w 0xac06940218006 0x840cc8017011a 0x19f4556826a8057 0x664093820d006e) (w 0xada01bc02b0042 0xc3748051810e 0x5a202dc0370332 0xac40c4810904da))) (q (q (w 0x5740c881470406 0x230406388dc80d7 0x5fc31b80610b4a 0x93c11c806b036a) (w 0x49401280190cbe 0xdc02d86e9056e 0x5c0cc80210056 0x5741c140218006)) (q (w 0x57407d402b800e 0x16e0968592806f 0x236447080630245 0xdcc1ec8188810f) (w 0x20bc043409b80be 0xc0108037072a 0x92c4684003802e 0x12c13c402191b2)))) (q (q (q (w 0x66410686150652 0x198441d809c8097 0x2ea458d8ac902e2 0x29600b80030d72) (w 0x226c0ea82f30219 0x2b2405288cd02ce 0x1ea435c8ba91636 0xc2d9804b0e1e)) (q (w 0x12f446940a5802e 0x59a063c4d109f6 0x75406385990ab6 0x29459b815b08a6) (w 0xc0258b0f16de 0x12e12e85b3002e 0x2d4052c31b0529 0x152064c0170006))) (q (q (w 0x16cc0cc820d15da 0x2c8202ac0c9043e 0x8442cc82cb0bd6 0x6245b780c70396) (w 0x9bc58784530196 0x1540368b3713c2 0x87c7a986b90192 0x5c001825d0096)) (q (w 0x2c6c564814a8097 0xc05a86b91752 0x20ec0534055802e 0x2b2402a865f049e) (w 0x1ae45d4870f1636 0x4bc09680170006 0x14a476240558096 0x1b60cc86151b46))))) (q (q (q (q (w 0xcdc60b88a51705 0x29c6418166814f 0x15403681d50416 0x5c00185b30096) (w 0x274322800880ab 0x41c199818f0312 0x1b4098812f06ca 0x5c00185b30096)) (q (w 0x1340f2405580aa 0x24bc5a882ed04be 0x22cc53e84e514d2 0x236c0b388dd11c6) (w 0x1ea402a88d9119a 0x1b450c870f0afe 0x4b42d98003002e 0x27d42de404d8096))) (q (q (w 0xb9c4058a7d125e 0x23645ad88e31166 0x1ae446980a510e6 0x4b4026821f0222) (w 0x5c00186cb0096 0x1bec2cc404b8b66 0x24a02ac317009b 0xfdc58d8055009a)) (q (w 0x368c194808d04f2 0x5c00181990c2a 0x2df450e404d8b66 0x10cc725838d1442) (w 0x53a02ac6b911a6 0xaf404e84570666 0xc35c88d300aa 0x2dbc50c825b002e)))) (q (q (q (w 0x70c025804d161e 0x7543bd81da80db 0x1b435c88d302ce 0x13450c825b0006) (w 0x13406a406d8096 0x58a036c06d0096 0xc03681db0502 0x12c0268a1904b6)) (q (w 0x24e35c802080db 0x147c1228973124d 0x23546568a7d08ba 0x1ae415e88d311b2) (w 0x5c00181c300aa 0x2c3c5b78a190fc6 0x1b408a804b009a 0x29641088d280ab))) (q (q (w 0xc02a80a78d72 0x12c0268a190fc6 0x27202ac06d022a 0xa1415e83e10536) (w 0x115c07e8b3d09ca 0x233446d88d511ba 0x1ae4469816703aa 0x1ea450c825b0fc6)) (q (w 0x15405381150e1e 0x28643f1806d022a 0x1360258003009a 0x13410f84a30005) (w 0x1b635c800280ab 0x2d5a04ec1990155 0x32f201fc843007e 0xfc2cc8c8d0dbe)))))) (q (q (q (q (q (w 0x5c00180550096 0xb3201fc06d009a 0x15ac25086e515c2 0x2746d885130b32) (w 0x18546d183290a0a 0xc0e2803f0332 0x87c02585b3002e 0x24a01fc055009a)) (q (w 0x12c02a803f011a 0x7540db403f8006 0x28ba026c3330097 0xb7a01fc003007e) (w 0xfa02ac15d1ca6 0x27fa036c0171c3a 0x2c6c3c2802f14c6 0x1b402a84d10a1e))) (q (q (w 0x23040ae80170006 0x5a2017c03f000e 0x28ba01fc8331f02 0x2282001c003005e) (w 0x286a017c855142e 0x1564eb8b3d07b6 0x251c45d835b14d1 0x2c3c3f4802f00aa)) (q (w 0xba2017c70f0f52 0x3a840c4819f0cce 0x6640da81d3031e 0xa2c6b6803c80ab) (w 0x4d40c485990176 0x5c43e481751d42 0xaec0bb8578807b 0x9e43c3803d042a)))) (q (q (q (w 0xb640da822300aa 0xca46d181f70796 0x2d473f85b30d76 0x6640018017003e) (w 0xf2c2d98aac807b 0x7c093820d0612 0x1560cc8003002e 0x1b609781310011)) (q (w 0x1540018017003e 0x1842d98e7e803f 0x15401e8003003e 0x17c42388826803f) (w 0x38140ea81670ab6 0xdcc36380171752 0xf7403e83cb03b6 0x1aec00f80031cfe))) (q (q (w 0xf5c73b403d8006 0x15619983dd03e6 0x1540ed87490795 0x8640c781890d8e) (w 0xb4c01e801f002e 0x76a01ec00307ba 0x93c10783cb0296 0xb4c199803d055e)) (q (w 0xc73f801f07ba 0xf600f80170142 0x17c40c780f50069 0x1c5c11e865a80ab) (w 0x2ea41b980550936 0xb4c1e586c703b6 0x5c00183dd00fa 0x236363800280ab))))) (q (q (q (q (w 0x23473b8d99077d 0x1fd400183dd03e6 0x27614681da8127 0x1e1c2fa865d14d6) (w 0x15600180550126 0x154050c6bb0005 0x19d201ec01f007a 0x166460b86fd1126)) (q (w 0x2cdc00b855b0a66 0xcfc447405583e6 0x3e43308a3f112e 0x2ae5908de6814f) (w 0x24dc01c87e11625 0x2ac1c288790a72 0x62445982ad014e 0xba40c5819f0576))) (q (q (w 0xbac0dd825f04ca 0xb4400b8515055e 0x2341ca886111ba 0x11c419083cb00be) (w 0xccc0f98b3706e6 0x27c02a800305a6 0xf400b838f0b62 0x278473f409f803e)) (q (w 0xc0f9809f000a 0x27e00f803d011a 0x7d4532805713c1 0x23404f830903b6) (w 0x15e001801f007a 0xf4001817b1cfd 0x27e0ea8057003e 0x5a053c30f110d)))) (q (q (q (w 0x1cf2055c01f010e 0x67c05582af049e 0x6dc0ed8333051a 0xe5441780170432) (w 0x24e2055c003013e 0x67c14883b10072 0x6dc19983090316 0x9b4134828c8073)) (q (w 0x1fc03d83ca816b 0x29c05a8039026e 0x76c1408a05088a 0x2a7c05586c70216) (w 0x238443988511016 0xf402b809f0612 0xe600188dd003e 0xe202bc2190139))) (q (q (w 0x9a01cc0030d76 0x39fc4398a4700aa 0x75400f803d0006 0x62410882e880ab) (w 0x7d409f823b04de 0x23459b89e1018a 0x7cc02f80031cfe 0x67c11d837e80f7)) (q (w 0x1ec013408d80be 0x21cc52381d500aa 0xf400180391cfe 0x93c716403d803e) (w 0x6dc02ac333055e 0x7c01e878700ae 0xc00b8039006e 0x39fa01cc0030d76))))))) (q (q (q (q (q (q (w 0x320c32086c70832 0x82c02f801f0006 0x65201ec0170072 0x1b1c0608e770482) (w 0x7c00183dd06e6 0x82c0d681f300be 0x291c013803d0072 0xf400f81d510e6)) (q (w 0x52a013c0031cfe 0xc73f8027003e 0x1e541ee8b48804f 0x4bc2ad8b3506e6) (w 0x82c00f8003002e 0x24c0bd403d8072 0x75400f81fb007a 0x5c01386c71cfe))) (q (q (w 0x3094130403d8006 0x21f41a488f5116e 0x234c47182e711b6 0x1ea446c88e11166) (w 0x2c1ee83f50e1e 0xb44096812f06e6 0xe43638e7f006e 0x9c00b803d011a)) (q (w 0x8202bc003003e 0x1b1c01e80570126 0xc00f80271cfe 0xabc12782b2804f) (w 0xe401381b50666 0x5bc0d786ae807b 0x5843338bce80af 0x6d40c78189033e)))) (q (q (q (w 0x7c013803900ae 0x39fc00b80030432 0x16c01e40578006 0x92201ec039002e) (w 0x3bc157824f07ae 0x20bc00b8087004e 0x8202dc01f072a 0x15c01e805b0d8e)) (q (w 0x2942010c003003e 0x84140803d8736 0xc73f8057003e 0x15e0c781888043) (w 0x15202dc219036a 0x1e1c02d81b50f0e 0x7c0138021006e 0x197a00bc0170006))) (q (q (w 0x5c0b781f50c6e 0xe400180270042 0x1b0c07040038142 0x7e00183ab002f) (w 0x860ae8e530341 0x11c405f83c51a95 0xee4001855d074a 0x57400186c31286)) (q (w 0xae01581a0804f 0x7cc00f816b004e 0xb941b9401f841a 0x391c001801f004f) (w 0x26c34d401f8006 0x27840ea81a5054e 0x83436181f3003e 0x26c47640398006))))) (q (q (q (q (w 0xe40d282a70002 0x75400186c313c2 0xe6106801f03e6 0x237419f858f180d) (w 0x2384068800111c6 0x83446d8b850eee 0x3e3c476405582ba 0x600080a91066)) (q (w 0x8340ea838f0349 0xe40b580550002 0x600f839510c2 0x391a00fc24f0f71) (w 0x60ed80030002 0x692013c0270005 0x156361803993c2 0x16e0658b370349))) (q (q (w 0x9c0b9819902a1 0x3aa03dc05f0002 0x1b0c07888cd02e2 0x1ec00b870f0f52) (w 0x5e00180010502 0x6640ff805f01cd 0x6640ff805f005a 0x7cc00b8055005b)) (q (w 0xc00081d50332 0x75400b802d00b6 0x5e0cc800103e6 0x182a016c02d0001) (w 0xaa02ace4f0616 0x4240b440218042 0x68c01080548057 0xc01381730312)))) (q (q (q (w 0xe2010c19900be 0x66400381f303aa 0x5c016802100b6 0x40f9819903aa) (w 0xeda00bc0031c8e 0x134446680ed0f46 0x104c0bb87850b42 0x1b0c78d88d301c2)) (q (w 0x1bc1368c5d15ae 0x74c01a86250cce 0xccc09388e10006 0x2f41b6870d062e) (w 0x400b834b0186 0xedc5518bca8043 0x1b0c46988cd11c6 0xccc470828115ae))) (q (q (w 0x9e1b6870d062e 0x86c016c5c90e79 0x9e41b683170312 0xd600180170042) (w 0x22c01a826d0c49 0xd2c0028021004e 0x4001812704ba 0x5341414021802e)) (q (w 0xdb40c44027802e 0xedc032403586a6 0xd40db833311c2 0x8438787a9002e) (w 0x2bac1368c5c8043 0x6140d186250552 0x400180270042 0x80c4764021802e)))))) (q (q (q (q (q (w 0xdb41418189057a 0x9e00b8021036e 0xa0c1a5806318b9 0x9e0108017004e) (w 0x9b405e80c30055 0x1894333806f0552 0x840ae8027030a 0x391c00b80010006)) (q (w 0x199438b40018006 0x5e32e865b0b8a 0x8f421985c50101 0x62415381cb002e) (w 0x40cc800300d2 0xb941b9817300be 0x400180690312 0x1a1c38e401780be))) (q (q (w 0x860b8814111c6 0x235a013c5e70751 0x9c51088e107a2 0x5cc29c83730356) (w 0x234c034818917aa 0x17c00080030d86 0xae0b581990b6a 0x840ac841b0c85)) (q (w 0xafc0ff8e3f1a12 0x23840d5802707ea 0x1a40c4817306e6 0x17c00180010b6a) (w 0x66400b802b02d6 0x62200bc02b023a 0x1ee4034837303f2 0xdc3bb8e4f0206)))) (q (q (q (w 0x4001805f002e 0x22cc2a28a96802f 0x319446a88e30736 0xdb404a81888043) (w 0xc0008863036e 0x60018e47002e 0x1a6c46a877305f1 0x1b0c46988cd00ba)) (q (w 0x41728373025e 0x15144eb40178006 0xae45988d511c6 0xdcc092812f002e) (w 0x1b0c46988e105ca 0x5e00081150006 0x238434d801f01ed 0x4001812f06e6))) (q (q (w 0xd63618002803f 0x2c3c3f4801f014a 0x6640008115002e 0xac11c8776802f) (w 0xb941b9812f024a 0x7e46081150006 0x2c3c3f4801b1041 0x45400b88c1003e)) (q (w 0x47200bc1990002 0x9c0348189136a 0x4b409783730356 0x4105805f0006) (w 0x6e00b81990b6a 0xffc2b68ca51539 0x13641b1401f83f6 0x235445988d708ba))))) (q (q (q (q (w 0x7cc08a801f11c2 0x17c03481890416 0x49400d86c311a6 0x5c0cc82e506e6) (w 0x2d5a00fc0010006 0xb3a013c3070b8a 0x167c3558177020a 0x271a013c0270b32)) (q (w 0x7c01388ef1076 0xdcc46981250176 0x1a417286c30312 0x82c02f80030106) (w 0x5c0cc8001035a 0x2744410401f8036 0xc013c6c311a6 0x6c0cc8001022a))) (q (q (w 0x2f1c432401b803e 0x2384471868718ca 0x40c3dc8372803f 0xdc3bb8e4f024a) (w 0x400180170036 0x10d200bc0031c8e 0x89c14c88830b96 0x233200dc313049a)) (q (w 0x16843d184d101da 0x104c3c281771052 0x1b0c05d88d301c2 0x1bc0048ea1049e) (w 0x14c15e86250cce 0x3c6c0c781610312 0x1b415b801b06a6 0x5c00080030f66)))) (q (q (q (w 0x14e10d80dc8073 0x1724575873d057a 0xadc00d8039048e 0x400187b300da) (w 0x4bc0044039802e 0x16e036800080ab 0x1bf441384a50825 0x14b42cf860902ee)) (q (w 0x1b0c442855b10f6 0x9fc33381cf0b9e 0x4bc0968353066a 0x941b380010566) (w 0x6ac57580230032 0xe402d8003002e 0x14c10b8310804b 0xacc02d8367004a))) (q (q (w 0x5c0008003025a 0x9b47568066804b 0x172413940538c4a 0xcf402ec22700b7) (w 0x14c15b802500c2 0xc00080170072 0x86199802080a7 0x14c00082b7004a)) (q (w 0x5c00182b700ba 0x401c802500c2 0x941b3869a804b 0x1ecc00440258006) (w 0x2bac03f8e348073 0x4c401c80090356 0x5c0008003025e 0x63c0a6816080a7))))))))) (q (q (q (q (q (q (q (q (w 0x4a401c405d86a6 0x1740154039824a 0x98a015c6c311a6 0xe401588e101e6) (w 0x408a801700a6 0x9402980270006 0x9600081150006 0x6a013c3530075)) (q (w 0x1b401380510042 0x5c01280010f66 0xc940c4401b8006 0x13444f640278c5a) (w 0xd2451685390a9e 0xe6c4598c650202 0x9c47088cd11c6 0x409682b314d6))) (q (q (w 0xc00b802510c6 0x9e1a980268057 0x6c015802d00c1 0xb60018001002e) (w 0xb40818ead00b5 0x400d802b00c2 0x2332016c0250006 0x67442287a90146)) (q (w 0x234c0c881b50502 0x1e2c47086c30312 0x9c01681ab1fca 0x6c01580610b4a) (w 0x5c01288630002 0x1ecc036401b8006 0x15c13140278006 0x63c1268f0e8057)))) (q (q (q (w 0x218c1a9802b0c6e 0x2baa016c0030f66 0x8411382990b9a 0x1ecc013802d056e) (w 0xc00b80250002 0x5c06d80008043 0xd4c066802a804f 0xc00b802510c6)) (q (w 0x7c04b802e804b 0x3174466803511a6 0x454124865f024a 0x8400d80170002) (w 0x6e0668025004e 0x6410b806b0621 0xadc32f8397021e 0xc09681250252))) (q (q (w 0x6c00b80010772 0x7e15b83b88033 0x24c472781cf0465 0x197c575802300fe) (w 0x6400f80050356 0x57400b80010006 0xdc72740058036 0x40c092865e8033)) (q (w 0x1401b80190eee 0x391c00b80010036 0x1adc00186c50006 0x24a40f440018006) (w 0x289c50388d911c2 0xe5443988510f3e 0x2382001c8cd0002 0x237400188d9101e))))) (q (q (q (q (w 0x446688731016 0x1614081b88007 0x81c00bc76b0541 0x2334025886a8033) (w 0x26e412c833311b2 0x6e0008873144e 0x7e104876b0701 0x234200dc01b11b9)) (q (w 0xbb416b4021885e 0x12c5834023850a 0x74c4398a2711ba 0x2b8c46c81930eee) (w 0x21443e4025919a 0x7c37980910b22 0xdc417880451136 0x8c583823705e6))) (q (q (w 0x238c0c981e904b2 0x237446685f911b2 0xe543cf8a191476 0x21445038873144e) (w 0x345c173401f8002 0x9645a88237071a 0x238c53e819311ea 0x9400f88d911b6)) (q (w 0x2864439857f144e 0x237446688c10002 0x552001c0030036 0xd3c254401b83a6) (w 0xde200fc0030b66 0x24d419982af0026 0x2abc33186170812 0x4e1ca879f0dce)))) (q (q (q (w 0xb5c19981d50009 0x12ac53e81930026 0x233447088db1252 0x7c4288a0711b2) (w 0x48446640058002 0x1600180050d96 0x1b5436b83c3022d 0xbd43cf8853076e)) (q (w 0x281c0a789e2803f 0x64c28a88510666 0x446c88e11252 0xbbc16b4025919a) (w 0x202c0674027850a 0x11c56e402b90e6 0x2abc331800f0c42 0x20fc4c3402d86d2))) (q (q (w 0xa3c0168adf0022 0x1dc433680270ba2 0x29f40c990171956 0xe6c47088db11c6) (w 0x281c439880b11b2 0x460008851153e 0x95c1bd804d12cd 0x3ea443e83950f3e)) (q (w 0xd3c46c81890326 0xc01285b30002 0x6f40ec80ae805b 0x2362017c98706d2) (w 0x2342015c0710056 0x327c017802b0846 0x64c80b8771077a 0x236446d88e314fa)))))) (q (q (q (q (q (w 0x21cc428880b153e 0x143238001005a 0x233400180250d96 0x2e1428481fc800b) (w 0x30240568e4f0eee 0xd3c0c480ff0946 0x742012c15d0b66 0x38c25a8adf12b2)) (q (w 0x9c655892905b6 0x214450388731016 0x9e0c988f50732 0x9c0118cb3005d) (w 0x23d41de88d1071a 0x236c53e90170b0a 0x21444058a07004a 0x233446c819310e6))) (q (q (w 0x191c00080051182 0x7541b640058006 0xbc400c8b06804b 0x6612c89b9139a) (w 0xab446c88dd0326 0x289c1ca879f000a 0x23342fc800110e6 0xb740598670805b)) (q (w 0x261c0078adf051e 0x405c2eb8259160e 0x237446d8a7d0326 0x202c51382ad11b2) (w 0x214454f8a0710e6 0x14000802d119a 0xd60c98966805b 0xde0008025804a)))) (q (q (q (w 0x78a01cc75b0cb5 0x272c14782dd01c6 0xda4038803911a2 0x93c683836d03aa) (w 0xb400282ad006e 0x23644288a070326 0x6440a740378002 0xdc47080f113c6)) (q (w 0xe543cf8193000a 0x446c8851140e 0x7541278034806f 0x236401b8aed198e) (w 0x233401685b30002 0xac17381e2806f 0x64c4c388db11ea 0xdc008800111b2))) (q (q (w 0x9447bf402b805a 0x1b2c0158a7d04a6 0x191c00282ad0022 0xdc439880b005a) (w 0x4600088d90326 0x3194015c1870945 0x7540dc828105ae 0x64c4288a07006a)) (q (w 0x5456f403b831e 0x278c16d81d1051e 0x236c5ad8c6511ea 0x1b9c01d802b04a6) (w 0x61c46c81930022 0x281c0168005055a 0x2334000803710a2 0x401288d88023))))) (q (q (q (q (w 0x7ba012c005119a 0x35c47086570a12 0x235c3bb82050322 0xb6c06f8785012e) (w 0xdd4428887d140e 0x446c819304ae 0x2304003815d000a 0xae0128011119a)) (q (w 0x64c0748027100d 0x202c46c88db14fa 0x940158873144e 0x230400282ad0002) (w 0x163238011119a 0x4601885710151 0x7a001c0050005 0x2c7c5e340258d0e))) (q (q (w 0x2cf429088d30a72 0x18546be83d311aa 0x16cc62c8003022a 0x93c0388038804f) (w 0x9c0ea803506d2 0x3c2013c8d90002 0xb1c09688d30d72 0x368c30a83d307f6)) (q (w 0xc3cc836903aa 0x23441ca879f0b66 0x23645de87e9004e 0x364261402b8002) (w 0x235c1448594805b 0x227407180970e6a 0xb6c0168c64806f 0x23640c982e7006e)))) (q (q (q (w 0xa3c399402d91a2 0x69c6328d0f05ae 0x1dc01688d30d72 0x23440158da500ea) (w 0x202c5038023004e 0x21445b787e90ff2 0x238c0c98bbd10e6 0xae466800111b2)) (q (w 0x9642728347002d 0x23740c980230e42 0x1e7c2fc88d911c6 0x281c4398a27072a) (w 0x2334000802b10a2 0x1fb41058994802f 0xae3e28aed0c5a 0x23741a7882516b5))) (q (q (w 0x289c50380230032 0xe5443988510f3e 0x446c81930bf2 0x5e46680170b66) (w 0x32ac336828f15bd 0x327c1b4802f0d0e 0x23d41de8851153e 0x21cc40590170326)) (q (w 0x24a400a82da8033 0x327c503802f0032 0x23d41de8851153e 0x21cc40590170326) (w 0x8b435c81a68033 0xb9c21288d30c0e 0x64038843311a2 0x238c53e8a470c8e))))))) (q (q (q (q (q (q (w 0x236c47a838d10e6 0x8200cc8d90326 0x2d444c383d3084a 0xe3400c88dd04b2) (w 0x29f4471819311ea 0x21cc52388d911b6 0x23d200cc001002e 0x6fc05b402183a2)) (q (w 0x3c11688eb14ba 0x21444049017153e 0x64c011802103b2 0x1cca007c70f0f1a) (w 0x278c16d828f002a 0x964687802f05ea 0x1de4011800f046e 0x840f0870f0f1a))) (q (q (w 0x21444049017077a 0x236c53e819311ea 0x400c86e711b2 0x66c007c8cd002e) (w 0x1cc04240158002 0x319436188d30f0a 0x2d6c504887d0d6e 0x41ca879f0236)) (q (w 0xc9a00bc015001e 0x319400b87ab0502 0x46c35b84ab0666 0x233400a800f0002) (w 0x46c4628b5a802f 0x3c000819b002e 0x6635b800e802f 0x9200bc0171199)))) (q (q (q (w 0x23841ca81a704a6 0x238c00a86470032 0x5c00785b70002 0x56362800f919a) (w 0x1aba00bc6bb001d 0x26200cc32702de 0x23744688dad002e 0xa340e540238002)) (q (w 0x93c45783331676 0x2bb40158cc703aa 0x3f3a012c34f0002 0xa9a016c68b0d12) (w 0x8bc010402f851a 0xbc7114021845a 0x946638da704ea 0xd3c000800f0056))) (q (q (w 0x9601180150b66 0x25c46982c51135 0x1cdc1d088d70d8e 0x94412b825310fa) (w 0x1cdc1d088d68057 0xd1c3b682fd02e2 0x24bc1578a5d1166 0x944718a9b0056)) (q (w 0x1c3c1ca87f90f52 0x23440078023161e 0x9600b88e10002 0x156c46b8e43103d) (w 0x249c2298b490a72 0xb2015c8d914fa 0x234a016c43b086e 0x10742ad889b09be))))) (q (q (q (q (w 0x21f401688d70ee6 0xac46888e104ae 0x5c01280231382 0xb6000800f002a) (w 0x2cd429c881f11ad 0x297419986cf0e02 0xac342802d055e 0x238400a800f1382)) (q (w 0xae0118025002e 0xac3f282c71b15 0x23644688025001e 0x8c4733402b802a) (w 0x5bc52880130d9a 0xccc35683270502 0xac01082af14ba 0x2384007802311c6))) (q (q (w 0x202453e88db002e 0x2364000802510a2 0x1df41214013802a 0xf449380b903be) (w 0x4c37386871536 0x943878a7d0f52 0x5446c801711c2 0x4e00782d10002)) (q (w 0x403e83cb0605 0x2414b8058802f 0x26e419981b503aa 0xa2004c3cb0002) (w 0x86400c40218d8e 0x2601080088033 0x22cc12b892f11c5 0x5d40b8887d056a)))) (q (q (q (w 0x10446b82c51136 0x238436388d30052 0x1de400488dd0d76 0x16cc651870f072a) (w 0x3c0098001002a 0x1f402a80168013 0xe6c00c88d6802f 0x117433586bb009e)) (q (w 0x234c014801711aa 0x23744dc83330d8e 0x23644288a9f14fa 0x4c0008009002a) (w 0x26ec0444019801e 0x1f3444d81db02ea 0x235c0a18219058a 0x1aec470839b0082))) (q (q (w 0x115c22e82810cd6 0x234c014801711aa 0x2a7c2bf80190d8e 0x29f41ca88511432) (w 0x2446d801511b2 0x26000800f0026 0x22007c12d0035 0x3c5c240138a7a)) (q (w 0x1c0ae80130eee 0x7c40ab400f8012 0x1c08a812d11aa 0x1eec14f40139182) (w 0x1774471800f11aa 0x31948008959100a 0x214c5878b6f119a 0x238426c841f072a)))))) (q (q (q (q (q (w 0x1b1446b80091182 0x23742db8dad0d6e 0x16340718cda802b 0x2354005831500f2) (w 0x45409682e1008a 0x23340018987006a 0x96446b816d0eee 0x237458787e916de)) (q (w 0x236400488c10002 0x2e6d6841f002a 0x36b4005803313d1 0x2e46b8009002a) (w 0x238c342801106a9 0x24a2008c9590dae 0x136400880158d8a 0xe5442986b711c2))) (q (q (w 0x214c00840179182 0x5c3bb4019872a 0x5e46b80090016 0x114c471831904f5) (w 0x55c5388371001e 0x1aec47084d90022 0x1c46880130006 0x2dbc005877711ae)) (q (w 0x23641ca8853161e 0xe00488c1002e 0x49446d8c950039 0x344668005004e) (w 0x2c3c3f487770d76 0x5c46c88511012 0x24727800b0006 0x4cc6328010800b)))) (q (q (q (w 0xc00288e109b2 0x2c00b839510a6 0x2446088d70eee 0x1edc20585868007) (w 0x13542ef848f0e6e 0x1b541a1834709ba 0x238400a875712b2 0x8e402488e30736)) (q (w 0x214c38787a90006 0x230400088dd072a 0x12fc22d40058012 0x238c1cd825511c2) (w 0x1446c82390092 0xe54417885310c2 0xc00488c111ba 0x1db46a38018800b))) (q (q (w 0x84c7aa817111c2 0x23040ae8003000a 0x1651780038012 0x1ef2003c0031cfd) (w 0xc72340098006 0x3612880428017 0x238c0c9800f94ba 0x12c42c088be8023)) (q (w 0x5608b83768027 0x234c00281410025 0xc73f80010012 0x12cc47040138016) (w 0xe4200bc62d11ae 0x236447082c51456 0x4c469889b119a 0xc73f800b0002))))) (q (q (q (q (w 0x3da009c0050012 0x23340018001001a 0x23643a68390801b 0xfc470889b1c8e) (w 0x4c4608b85119a 0x4e0018e7f0002 0x237447084d91781 0x234c63288d711b2)) (q (w 0x1400580010012 0x236400b80108033 0x234c000800318ca 0x2c00280190012) (w 0x260018e7f119a 0x69a005c3490c71 0x1dcc43e8257000a 0x400480130023))) (q (q (w 0x3c5178c648013 0x23640c9800911c6 0xc00088cd1c8e 0xb6a004c0031cfe) (w 0x1c0a007c6d91326 0x1e200bc62d0062 0x1de411b886b008a 0x216c07280e30726)) (q (w 0x174c800800f1332 0x319412c84d90326 0x237472388d711b2 0x74c00288e1002e) (w 0x23c00186e90002 0x2446088cd1c9e 0x2c432c834c801f 0x176c34989e305b6)))) (q (q (q (w 0x21444d48831140e 0x144708c6509b2 0x391c46b88d90326 0x4466800f11c6) (w 0x3e00488c10006 0x1c00781710025 0x157a004c0090dd2 0x9442bf801f0dd6)) (q (w 0x12c40c681930456 0x3dc2558a19072a 0x233400088e3001a 0x2446d88e118ca) (w 0x235c63288e102ca 0x1e0038003000a 0x1d5c2ef82b9032d 0x1e7c374813d11ba))) (q (q (w 0x26a44188685072a 0x1364004800118ca 0x230400288e111ae 0xc41aa400d800e) (w 0x1ba44188685001a 0x238446b84d918ca 0x3600388c1000a 0x1bc412c85df0365)) (q (w 0x235c26c89a911ba 0x3943c0400f9182 0xb6c05881dd03c2 0x40c68e7b0226) (w 0x5e4288a070006 0x26a41e087d70029 0x1a4c00b800f0c8e 0x136400688e31062)))))))) (q (q (q (w 0x144708c6511ae 0x2446d8001119a 0xd32007c0071182 0x3a44f182db0162) (w 0x1a4c00b800f0326 0x21cc4188a07144e 0x136400688e310a2 0x1447088d718ca)) (q (w 0x236c4608003119a 0x39fc0048001000e 0x4400040058006 0xaba003c0050026) (w 0x25c43e82570016 0x4c000800711c6 0x140098287000a 0x31cfe))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h40 h55 h59 h61 h79 h95 h96 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3773,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1074 u81 81),(R Z1904 u97 97),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z333,Z3901,Z333,Z333⟩,Z1235,Z2117,Z2958⟩,⟨⟨Z591,Z4047,Z591,Z591⟩,Z1418,Z2258,(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1720 34),(R u63 Z2394 63),Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3808,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),(R u40 Z1962 40),Z2762⟩,⟨⟨Z400,Z3928,Z400,Z400⟩,Z1273,(R u98 Z2160 98),Z3001⟩,⟨⟨Z638,Z4109,Z638,Z638⟩,Z1479,(R Z2300 u61 61),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z949,Z1778,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3615⟩⟩,⟨⟨⟨Z194,Z3839,Z194,Z194⟩,Z1167,(R u40 Z2019 40),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z443 65),Z3956,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),(R Z2195 u59 59),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z695,Z4129,Z695,Z695⟩,(R u32 Z1512 32),Z2333,Z3339⟩,⟨(R u18 Z986 18),(R u40 (R u34 Z1811 34) 40),(R (R Z2619 u55 55) u59 59),Z3665⟩⟩,⟨⟨⟨Z275,Z3873,Z275,Z275⟩,(R u32 Z1199 32),Z2080,Z2912⟩,⟨⟨Z522,(R (R Z3979 u15 15) u79 79),Z522,Z522⟩,(R u123 Z1371 123),Z2235,(R u123 Z3106 123)⟩,⟨⟨(R u32 Z789 32),Z4159,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u63 (R u32 Z1557 32) 63),Z2362,Z3495⟩,⟨Z1039,Z1872,(R Z2670 u50 50),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3787,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1083 18),(R u34 Z1911 34),Z2732⟩,⟨⟨(R Z347 u79 79),Z3908,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1245,(R u34 Z2126 34),Z2968⟩,⟨⟨Z612,Z4055,Z612,Z612⟩,Z1436,Z2265,(R u63 Z3235 63)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1739 98),Z2435,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z1997,(R Z2778 u50 50)⟩,⟨⟨(R Z404 u104 104),Z3934,(R Z404 u104 104),(R Z404 u104 104)⟩,(R Z1285 u81 81),Z2170,Z3010⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,(R (R Z1495 u95 95) u125 125),Z2311,Z3319⟩,⟨Z961,Z1782,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3619⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3845,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),(R u40 Z2026 40),(R u40 Z2871 40)⟩,⟨⟨(R u65 Z450 65),Z3960,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1331 82),(R u123 Z2204 123),(R u123 Z3068 123)⟩,⟨⟨Z713,Z4135,Z713,Z713⟩,(R u32 Z1516 32),Z2342,Z3424⟩,⟨(R u82 Z1000 82),(R u98 Z1829 98),(R u123 Z2635 123),Z3691⟩⟩,⟨⟨⟨Z288,Z3879,Z288,Z288⟩,Z1211,(R Z2089 u33 33),Z2932⟩,⟨⟨(R Z534 u15 15),Z4024,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1388 u95 95),Z2241,Z3194⟩,⟨⟨(R u32 Z794 32),Z4163,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u63 Z1571 63),Z2367,Z3505⟩,⟨(R Z1048 u17 17),Z1881,Z2680,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R u34 Z1922 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u40 Z362 40),Z3914,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1254,(R u34 Z2134 34),Z2977⟩,⟨⟨Z616,Z4061,Z616,Z616⟩,Z1447,Z2269,(R u63 Z3265 63)⟩,⟨Z934,Z1754,(R u40 Z2450 40),Z3589⟩⟩,⟨⟨⟨Z173,Z3827,Z173,Z173⟩,Z1141,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2783⟩,⟨⟨(R u1 Z420 1),Z3939,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),Z2175,(R Z3016 u114 114)⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3324⟩,⟨(R Z967 u81 81),(R Z1793 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3635⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1184 32),(R u40 Z2033 40),(R Z2881 u55 55)⟩,⟨⟨Z486,(R (R Z3969 u15 15) u79 79),Z486,Z486⟩,Z1341,Z2223,Z3091⟩,⟨⟨Z718,Z4139,Z718,Z718⟩,Z1534,Z2348,Z3445⟩,⟨(R u82 Z1011 82),(R Z1850 u104 104),Z2647,Z3718⟩⟩,⟨⟨⟨Z300,Z3883,Z300,Z300⟩,Z1218,Z2097,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z547,Z4034,Z547,Z547⟩,(R u32 Z1399 32),Z2247,(R Z3200 u61 61)⟩,⟨Z816,(R u32 Z1618 32),Z2371,Z3536⟩,⟨Z1058,Z1888,(R Z2694 u114 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3801,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),(R u98 Z1948 98),Z2755⟩,⟨⟨Z384,Z3918,Z384,Z384⟩,Z1262,(R u98 Z2152 98),(R Z2991 u50 50)⟩,⟨⟨Z626,Z4103,Z626,Z626⟩,(R Z1470 u61 61),Z2283,(R u63 Z3269 63)⟩,⟨(R Z938 u17 17),Z1766,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3596⟩⟩,⟨⟨⟨Z185,Z3832,Z185,Z185⟩,(R Z1155 u55 55),(R u40 Z2014 40),Z2794⟩,⟨⟨(R u1 Z426 1),Z3950,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),Z2183,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z668 u79 79),Z4123,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u32 Z1503 32),Z2329,Z3331⟩,⟨(R u18 Z974 18),(R u40 (R u34 Z1800 34) 40),Z2597,Z3642⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1191 32),Z2070,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z498,(R (R Z3975 u15 15) u79 79),Z498,Z498⟩,(R Z1364 u59 59),Z2229,(R Z3096 u59 59)⟩,⟨⟨Z722,Z4155,Z722,Z722⟩,Z1546,Z2357,Z3488⟩,⟨Z1027,Z1862,Z2655,Z3724⟩⟩,⟨⟨⟨(R Z322 u15 15),Z3895,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1230 u96 96),(R Z2112 u97 97),Z2948⟩,⟨⟨Z565,Z4041,Z565,Z565⟩,Z1404,Z2254,Z3222⟩,⟨(R (R Z826 u79 79) u96 96),(R u32 Z1629 32),Z2380,Z3543⟩,⟨Z1069,Z1898,Z2700,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z1905,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z336,Z3902,Z336,Z336⟩,Z1236,(R u34 Z2119 34),(R Z2963 u125 125)⟩,⟨⟨Z593,Z4048,Z593,Z593⟩,Z1423,Z2259,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u82 Z906 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2396 63),Z3561⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3809,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u40 Z1965 40),Z2767⟩,⟨⟨(R Z401 u104 104),Z3929,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1274,(R u98 Z2161 98),Z3003⟩,⟨⟨(R Z640 u15 15),Z4110,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1481,(R Z2302 u61 61),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z950,Z1779,(R (R Z2487 u104 104) u128 128),Z3616⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3840,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),(R u40 Z2020 40),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z446 65),Z3957,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),(R Z2196 u59 59),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z700,Z4130,Z700,Z700⟩,(R u32 Z1513 32),Z2335,Z3341⟩,⟨(R u82 Z997 82),(R u34 Z1813 34),(R (R Z2620 u55 55) u59 59),Z3670⟩⟩,⟨⟨⟨Z276,Z3874,Z276,Z276⟩,(R u32 Z1200 32),Z2083,Z2920⟩,⟨⟨Z528,(R (R Z3980 u15 15) u79 79),Z528,Z528⟩,(R u123 Z1376 123),Z2236,Z3111⟩,⟨⟨(R u32 Z791 32),Z4160,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u63 (R u32 Z1560 32) 63),Z2363,Z3496⟩,⟨Z1043,(R Z1874 u33 33),(R Z2673 u50 50),Z3735⟩⟩⟩,⟨⟨⟨⟨Z88,Z3789,Z88,Z88⟩,(R u18 Z1087 18),(R u40 (R u34 Z1916 34) 40),Z2736⟩,⟨⟨(R Z348 u79 79),Z3909,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1247,(R u34 Z2128 34),Z2969⟩,⟨⟨Z613,Z4056,Z613,Z613⟩,Z1440,Z2266,(R u63 Z3236 63)⟩,⟨Z917,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u40 Z2437 40),Z3577⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,Z1130,(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z2779 u50 50)⟩,⟨⟨(R Z405 u104 104),Z3936,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1286 u81 81),Z2171,(R Z3012 u114 114)⟩,⟨⟨Z653,Z4114,Z653,Z653⟩,(R (R Z1496 u95 95) u125 125),Z2320,Z3320⟩,⟨Z962,Z1789,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3620⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3847,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),(R u40 Z2028 40),Z2872⟩,⟨⟨(R u65 Z452 65),(R (R Z3963 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),(R u123 Z2210 123),Z3071⟩,⟨⟨Z715,Z4136,Z715,Z715⟩,Z1525,Z2343,Z3427⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),Z2636,Z3697⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,Z1212,Z2091,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z541,Z4025,Z541,Z541⟩,Z1394,Z2242,Z3195⟩,⟨⟨(R u32 Z796 32),Z4164,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u32 Z1607 32),Z2368,Z3517⟩,⟨Z1051,Z1882,Z2690,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),(R u98 Z1936 98),(R Z2751 u125 125)⟩,⟨⟨(R u40 Z363 40),Z3915,(R u40 Z363 40),(R u40 Z363 40)⟩,(R Z1256 u17 17),(R u98 Z2145 98),Z2978⟩,⟨⟨Z617,Z4062,Z617,Z617⟩,Z1452,Z2270,(R u63 Z3266 63)⟩,⟨Z935,Z1763,(R u40 Z2453 40),Z3591⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,(R Z1151 u55 55),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2787⟩,⟨⟨(R u1 Z421 1),(R (R Z3940 u15 15) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2177,(R Z3017 u114 114)⟩,⟨⟨(R Z665 u79 79),Z4120,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1500,(R (R Z2326 u111 111) u125 125),Z3325⟩,⟨Z970,(R Z1795 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3637⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3858,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1187 32),Z2064,Z2898⟩,⟨⟨Z488,(R (R Z3970 u15 15) u79 79),Z488,Z488⟩,Z1343,Z2224,(R Z3092 u59 59)⟩,⟨⟨Z719,Z4140,Z719,Z719⟩,Z1535,Z2349,Z3446⟩,⟨Z1021,Z1852,Z2652,Z3719⟩⟩,⟨⟨⟨Z310,Z3884,Z310,Z310⟩,Z1224,Z2103,(R u123 Z2940 123)⟩,⟨⟨Z548,Z4038,Z548,Z548⟩,(R u32 Z1400 32),Z2250,(R Z3201 u61 61)⟩,⟨Z818,(R u32 Z1620 32),Z2374,Z3538⟩,⟨Z1063,Z1892,(R Z2695 u114 114),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3803,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1113 82),(R u98 Z1950 98),Z2756⟩,⟨⟨Z387,(R (R Z3919 u15 15) u79 79),Z387,Z387⟩,Z1267,(R u98 Z2154 98),Z2992⟩,⟨⟨Z627,Z4104,Z627,Z627⟩,(R Z1471 u61 61),Z2285,(R u63 Z3270 63)⟩,⟨(R Z940 u17 17),(R Z1768 u33 33),(R (R Z2483 u104 104) u111 111),Z3602⟩⟩,⟨⟨⟨Z186,Z3833,Z186,Z186⟩,Z1156,(R u40 Z2016 40),Z2795⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2185,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R Z670 u79 79),Z4124,(R Z670 u79 79),(R Z670 u79 79)⟩,(R u32 Z1504 32),Z2330,Z3333⟩,⟨(R u18 Z981 18),(R u34 Z1801 34),Z2604,Z3644⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3864,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,Z2074,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),(R (R Z3976 u15 15) u79 79),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1366 u59 59),Z2230,(R u123 Z3099 123)⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,(R Z1547 u96 96),Z2358,Z3489⟩,⟨Z1032,Z1866,Z2656,Z3726⟩⟩,⟨⟨⟨Z329,Z3896,Z329,Z329⟩,(R Z1232 u96 96),(R Z2114 u97 97),(R u123 Z2952 123)⟩,⟨⟨Z572,Z4044,Z572,Z572⟩,(R u32 Z1407 32),Z2255,Z3223⟩,⟨(R (R Z827 u79 79) u96 96),(R u32 Z1630 32),(R u63 Z2385 63),Z3546⟩,⟨(R Z1070 u81 81),(R Z1900 u97 97),Z2706,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R u40 (R u34 Z1906 34) 40),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z342,Z3906,Z342,Z342⟩,Z1239,(R u34 Z2122 34),Z2965⟩,⟨⟨Z610,Z4049,Z610,Z610⟩,Z1424,Z2261,(R Z3228 u125 125)⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R u63 Z2399 63),Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z1971,Z2768⟩,⟨⟨(R Z402 u104 104),Z3930,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1277,(R u98 Z2163 98),Z3004⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,Z1490,Z2307,Z3317⟩,⟨Z951,Z1780,Z2488,Z3617⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3841,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1177 u95 95) u119 119),(R u40 Z2021 40),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z447 65),Z3958,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),Z2198,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z701,Z4131,Z701,Z701⟩,(R u32 Z1514 32),Z2339,Z3384⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),(R u123 Z2628 123),Z3684⟩⟩,⟨⟨⟨Z277,Z3875,Z277,Z277⟩,(R u32 Z1202 32),(R Z2086 u33 33),Z2921⟩,⟨⟨Z532,Z4018,Z532,Z532⟩,(R u123 Z1382 123),Z2239,(R Z3123 u128 128)⟩,⟨⟨Z792,Z4161,Z792,Z792⟩,(R u63 (R u32 Z1562 32) 63),Z2364,Z3498⟩,⟨(R Z1044 u17 17),(R Z1875 u33 33),Z2678,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3791,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),(R u40 (R u34 Z1917 34) 40),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z352 u79 79),Z3912,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1248,(R u34 Z2131 34),Z2971⟩,⟨⟨Z614,Z4059,Z614,Z614⟩,(R Z1442 u96 96),Z2267,(R u63 Z3246 63)⟩,⟨Z922,Z1746,Z2448,Z3579⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z1132,(R (R Z2006 u104 104) u111 111),Z2781⟩,⟨⟨Z406,Z3937,Z406,Z406⟩,Z1288,Z2172,(R Z3013 u114 114)⟩,⟨⟨Z654,Z4115,Z654,Z654⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3321⟩,⟨(R Z964 u81 81),Z1790,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3632⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u95 95) u119 119),(R u40 Z2029 40),(R u40 Z2875 40)⟩,⟨⟨Z455,(R (R Z3964 u15 15) u79 79),Z455,Z455⟩,(R u82 Z1334 82),(R u123 Z2212 123),Z3086⟩,⟨⟨Z716,Z4137,Z716,Z716⟩,Z1532,Z2344,Z3432⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),(R u123 Z2640 123),Z3704⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3881,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1214,Z2094,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z542,Z4030,Z542,Z542⟩,(R u32 Z1395 32),Z2243,(R Z3198 u61 61)⟩,⟨⟨(R u32 Z797 32),Z4166,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u32 Z1611 32),Z2369,Z3521⟩,⟨Z1053,Z1886,Z2691,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),(R u98 Z1937 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u40 Z373 40),Z3916,(R u40 Z373 40),(R u40 Z373 40)⟩,(R Z1259 u17 17),(R u98 Z2148 98),(R Z2989 u50 50)⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,Z1464,Z2273,(R u63 Z3267 63)⟩,⟨Z936,Z1764,Z2458,Z3594⟩⟩,⟨⟨⟨Z176,Z3829,Z176,Z176⟩,(R Z1153 u55 55),(R (R Z2010 u111 111) u119 119),Z2788⟩,⟨⟨(R u1 Z423 1),Z3945,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1302 18),Z2179,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z666 u79 79),Z4121,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u32 Z1501 32),(R Z2327 u125 125),Z3327⟩,⟨(R u18 Z971 18),(R Z1796 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3639⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1188,Z2065,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z489,(R (R Z3971 u15 15) u79 79),Z489,Z489⟩,Z1355,Z2226,(R Z3093 u59 59)⟩,⟨⟨Z720,Z4153,Z720,Z720⟩,Z1536,Z2351,Z3447⟩,⟨Z1023,Z1854,Z2653,Z3721⟩⟩,⟨⟨⟨Z316,Z3885,Z316,Z316⟩,Z1227,Z2109,(R u123 Z2941 123)⟩,⟨⟨(R Z560 u79 79),Z4039,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u32 Z1401 32),Z2252,Z3220⟩,⟨Z821,(R u32 Z1623 32),Z2375,Z3539⟩,⟨Z1064,Z1893,(R Z2697 u114 114),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3805,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),(R Z1955 u104 104),Z2757⟩,⟨⟨Z391,Z3923,Z391,Z391⟩,Z1268,(R u98 Z2157 98),Z2997⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,(R Z1473 u61 61),(R Z2297 u61 61),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R Z941 u17 17),(R Z1769 u33 33),(R (R Z2484 u111 111) u128 128),Z3613⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3835,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1158,(R u40 Z2017 40),(R Z2800 u114 114)⟩,⟨⟨(R u65 Z440 65),Z3952,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),(R Z2191 u59 59),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,Z1507,Z2331,Z3335⟩,⟨(R u18 Z983 18),(R u34 Z1802 34),(R (R Z2615 u55 55) u59 59),Z3647⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1196 32),Z2076,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),(R (R Z3977 u15 15) u79 79),(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1367 u59 59),Z2231,(R u123 Z3100 123)⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,(R Z1548 u96 96),Z2359,Z3491⟩,⟨Z1037,Z1867,Z2664,Z3729⟩⟩,⟨⟨⟨Z330,(R (R Z3897 u15 15) u79 79),Z330,Z330⟩,(R Z1233 u96 96),(R Z2115 u97 97),(R u123 Z2953 123)⟩,⟨⟨Z588,Z4045,Z588,Z588⟩,(R u32 Z1412 32),Z2256,(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z828 u79 79) u96 96),(R u32 Z1631 32),(R u63 Z2388 63),Z3553⟩,⟨(R Z1071 u81 81),(R Z1901 u97 97),Z2710,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),(R u34 Z1910 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z345,Z3907,Z345,Z345⟩,Z1242,(R u34 Z2125 34),Z2966⟩,⟨⟨Z611,Z4053,Z611,Z611⟩,Z1428,Z2262,(R Z3229 u128 128)⟩,⟨(R u82 Z910 82),(R u98 Z1736 98),(R Z2404 u15 15),Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R Z1984 u55 55),(R Z2776 u50 50)⟩,⟨⟨(R Z403 u104 104),Z3931,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1280,Z2166,Z3007⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,(R Z1494 u95 95),Z2309,Z3318⟩,⟨Z960,Z1781,Z2499,Z3618⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3843,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1178 u119 119),(R u40 Z2025 40),Z2859⟩,⟨⟨(R u65 Z449 65),Z3959,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),(R u123 Z2199 123),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z703,Z4132,Z703,Z703⟩,(R u32 Z1515 32),Z2341,Z3422⟩,⟨(R u82 Z999 82),(R u98 Z1828 98),Z2630,Z3686⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,Z1205,(R Z2088 u33 33),Z2922⟩,⟨⟨(R Z533 u15 15),Z4023,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u123 Z1387 123),Z2240,Z3177⟩,⟨⟨(R u32 Z793 32),Z4162,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u63 Z1566 63),Z2365,Z3500⟩,⟨(R Z1046 u17 17),Z1880,Z2679,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3792,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),(R u40 (R u34 Z1918 34) 40),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z353,Z3913,Z353,Z353⟩,Z1251,(R u34 Z2132 34),Z2972⟩,⟨⟨Z615,Z4060,Z615,Z615⟩,(R Z1446 u96 96),Z2268,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z926,Z1752,(R u40 Z2449 40),Z3582⟩⟩,⟨⟨⟨Z172,Z3826,Z172,Z172⟩,Z1135,(R (R Z2007 u104 104) u119 119),Z2782⟩,⟨⟨(R u1 Z417 1),Z3938,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),Z2174,(R Z3015 u114 114)⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,(R Z1498 u125 125),(R Z2324 u111 111),Z3323⟩,⟨(R Z966 u81 81),Z1791,Z2525,Z3633⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3849,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,(R u40 Z2031 40),(R u40 Z2878 40)⟩,⟨⟨Z459,(R (R Z3965 u15 15) u79 79),Z459,Z459⟩,Z1337,(R Z2218 u111 111),Z3087⟩,⟨⟨Z717,Z4138,Z717,Z717⟩,Z1533,Z2345,Z3441⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),(R Z2643 u119 119),Z3716⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3882,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1215,Z2096,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z546,Z4032,Z546,Z546⟩,Z1398,Z2245,(R Z3199 u61 61)⟩,⟨⟨Z814,Z4167,Z814,Z814⟩,(R u32 Z1617 32),Z2370,Z3524⟩,⟨Z1057,Z1887,Z2692,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),(R u98 Z1938 98),Z2753⟩,⟨⟨Z382,Z3917,Z382,Z382⟩,(R Z1260 u17 17),(R u98 Z2151 98),(R Z2990 u50 50)⟩,⟨⟨Z624,Z4064,Z624,Z624⟩,(R Z1469 u61 61),Z2276,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z937,Z1765,Z2474,Z3595⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,(R Z1154 u55 55),(R u40 Z2013 40),Z2793⟩,⟨⟨(R u1 Z424 1),Z3949,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2181,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z667 u79 79),Z4122,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u32 Z1502 32),(R (R Z2328 u111 111) u125 125),Z3328⟩,⟨(R u18 Z972 18),Z1799,Z2594,Z3641⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1190 32),Z2067,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z497,(R (R Z3972 u15 15) u79 79),Z497,Z497⟩,(R Z1363 u59 59),Z2228,(R Z3094 u59 59)⟩,⟨⟨Z721,Z4154,Z721,Z721⟩,Z1545,Z2356,Z3456⟩,⟨Z1025,Z1855,Z2654,Z3722⟩⟩,⟨⟨⟨Z319,Z3886,Z319,Z319⟩,(R Z1229 u96 96),(R Z2111 u97 97),(R u123 Z2942 123)⟩,⟨⟨(R Z564 u79 79),Z4040,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1403,Z2253,Z3221⟩,⟨(R (R Z824 u79 79) u96 96),(R u32 Z1628 32),Z2377,Z3540⟩,⟨Z1065,Z1894,(R Z2699 u114 114),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3806,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z1958,Z2761⟩,⟨⟨Z396,Z3924,Z396,Z396⟩,Z1271,(R u98 Z2158 98),Z2998⟩,⟨⟨Z637,Z4108,Z637,Z637⟩,Z1478,(R Z2299 u61 61),(R u63 Z3272 63)⟩,⟨Z948,Z1777,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3614⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3837,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1161,(R u40 Z2018 40),(R Z2801 u114 114)⟩,⟨⟨(R u65 Z441 65),Z3955,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),(R Z2193 u59 59),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z694,Z4128,Z694,Z694⟩,Z1510,Z2332,Z3337⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1810 34) 40),(R (R Z2616 u55 55) u59 59),Z3661⟩⟩,⟨⟨⟨Z244,Z3868,Z244,Z244⟩,(R u32 Z1197 32),Z2077,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z512,(R (R Z3978 u15 15) u79 79),Z512,Z512⟩,Z1369,Z2233,(R u123 Z3105 123)⟩,⟨⟨Z788,Z4158,Z788,Z788⟩,(R Z1552 u96 96),Z2361,Z3493⟩,⟨Z1038,Z1868,Z2665,Z3732⟩⟩,⟨⟨⟨Z332,Z3900,Z332,Z332⟩,(R Z1234 u96 96),(R Z2116 u97 97),(R u123 Z2954 123)⟩,⟨⟨Z590,Z4046,Z590,Z590⟩,(R u32 Z1413 32),Z2257,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u18 Z890 18),(R u32 Z1632 32),(R u63 Z2390 63),Z3559⟩,⟨(R Z1072 u81 81),(R Z1903 u97 97),Z2719,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
