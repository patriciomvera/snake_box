import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816351084699) (lf 3309867) (lf 141838208024582)) (node (lf 5570256915) (lf 44535523139599) (lf 3383707) (lf 5570256915)) (node (lf 1302559) (lf 729175) (lf 119861129461846) (lf 1302559)) (node (lf 4094042157) (lf 127008761233574) (lf 4094042157) (lf 4094042157))) (node (node (lf 13356032135) (lf 118210990497927) (lf 3547567) (lf 13356032135)) (node (lf 47830836371475) (lf 663625) (lf 1179664) (lf 47830836371475)) (node (lf 160532187676712) (lf 12765570287405265141786) (lf 160532187676712) (lf 160532187676712)) (node (lf 3288719401) (lf 7315742765) (lf 3288719401) (lf 3288719401))) (node (node (lf 13624500363) (lf 15638077641) (lf 3359067) (lf 13624500363)) (node (lf 6715326495144419672198) (lf 133605092909203) (lf 119857237147676) (lf 6715326495144419672198)) (node (lf 127005338427527) (lf 121510666338508) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213598867) (lf 134156727894194) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 113809185431687) (lf 1053955576194228362) (lf 3457387) (lf 113809185431687)) (node (lf 85232590957988797898440714) (lf 16443482325) (lf 113261912113206) (lf 85232590957988797898440714)) (node (lf 58827831894059) (lf 194621209395299) (lf 58827831894059) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 3293443) (lf 1396146674501828630) (lf 1396146674501828630)))) (node (node (node (lf 9799024774) (lf 102816283967642) (lf 3457327) (lf 9799024774)) (node (lf 12013723795) (lf 12322848423588720590862) (lf 3506559) (lf 12013723795)) (node (lf 1288081172555022350) (lf 5973385241) (lf 1753174) (lf 1288081172555022350)) (node (lf 1433647) (lf 15638003880) (lf 1433647) (lf 1433647))) (node (node (lf 900812294652502150) (lf 127008023044231) (lf 3342661) (lf 900812294652502150)) (node (lf 100615582834835) (lf 114912858284177) (lf 113259898847256) (lf 100615582834835)) (node (lf 12081004712) (lf 120960977617050) (lf 12081004712) (lf 12081004712)) (node (lf 32439284424723) (lf 7047094321) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 1171471) (lf 58829979639883) (lf 3318163) (lf 1171471)) (node (lf 972861642219094152) (lf 1089990970819895442) (lf 102265185058846) (lf 972861642219094152)) (node (lf 1035927981128999046) (lf 778319) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1482805) (lf 7852679253) (lf 1482805) (lf 1482805))) (node (node (lf 96217938911371) (lf 6241755211) (lf 3482023) (lf 96217938911371)) (node (lf 102814874558603) (lf 12617996333166656798742) (lf 128655075131446) (lf 102814874558603)) (node (lf 96218878664843) (lf 16242262243) (lf 96218878664843) (lf 96218878664843)) (node (lf 12282380454) (lf 3514795) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 4764852231) (lf 1745101) (lf 3424567) (lf 4764852231)) (node (lf 14161436819) (lf 114363102478478) (lf 86871082516496) (lf 14161436819)) (node (lf 87421510402190) (lf 119311441764505) (lf 1785946) (lf 87421510402190)) (node (lf 1360113478899384334) (lf 1630361895557480490) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 5033287691) (lf 1646665) (lf 3359055) (lf 5033287691)) (node (lf 118209782161559) (lf 63228026183699) (lf 128653061865496) (lf 118209782161559)) (node (lf 10847144907794660253702) (lf 6241869909) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11289920815357093109778) (lf 1990771) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 25840603750411) (lf 113813212455051) (lf 3490145) (lf 25840603750411)) (node (lf 32437673631771) (lf 6241853525) (lf 126454441230366) (lf 32437673631771)) (node (lf 11342766217) (lf 6375989279) (lf 11342766217) (lf 11342766217)) (node (lf 4094107701) (lf 206715971371064) (lf 4094107701) (lf 4094107701))) (node (node (lf 113810124955783) (lf 14832738507) (lf 3252619) (lf 113810124955783)) (node (lf 120407194820755) (lf 118211661586583) (lf 119859250413626) (lf 120407194820755)) (node (lf 102816082649227) (lf 1612345848116068390) (lf 102816082649227) (lf 102816082649227)) (node (lf 3825655861) (lf 3244315) (lf 3825655861) (lf 3825655861)))) (node (node (node (lf 11208351879) (lf 12027664488512367419398) (lf 3391803) (lf 11208351879)) (node (lf 30238650343447) (lf 5436465229) (lf 117657408552976) (lf 30238650343447)) (node (lf 10537345169) (lf 1794139) (lf 10537345169) (lf 10537345169)) (node (lf 11745443982) (lf 129758144315562) (lf 11745443982) (lf 11745443982))) (node (node (lf 11476787339) (lf 14564270279) (lf 3277139) (lf 11476787339)) (node (lf 100615985488007) (lf 133605092925651) (lf 100066027552796) (lf 100615985488007)) (node (lf 100616656707719) (lf 6241755165) (lf 100616656707719) (lf 100616656707719)) (node (lf 133603213615283) (lf 1666395641519685682) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 81605370723237347941498886) (lf 120410416439435) (lf 3424615) (lf 81605370723237347941498886)) (node (lf 50029859659795) (lf 16443416787) (lf 100067235512366) (lf 50029859659795)) (node (lf 1400875) (lf 193520355442768) (lf 1400875) (lf 1400875)) (node (lf 16443154581) (lf 3187075) (lf 16443154581) (lf 16443154581))) (node (node (lf 7600770206283894702214) (lf 15906513101) (lf 3187075) (lf 7600770206283894702214)) (node (lf 120409073868947) (lf 118211594469526) (lf 117661569302606) (lf 120409073868947)) (node (lf 837765199746654346) (lf 127558852821190) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 32439015923739) (lf 3522847) (lf 32439015923739) (lf 32439015923739))))) (node (node (node (node (lf 1138823) (lf 12550815914) (lf 3359023) (lf 1138823)) (node (lf 12013707411) (lf 44535523106831) (lf 3408255) (lf 12013707411)) (node (lf 17044242358287) (lf 5973401625) (lf 126458199326806) (lf 17044242358287)) (node (lf 15906218155) (lf 860263) (lf 15906218155) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 127008023109831) (lf 3178821) (lf 7305658333200028598407)) (node (lf 30238650327047) (lf 5436416017) (lf 85772107743256) (lf 30238650327047)) (node (lf 1417385) (lf 120410684874907) (lf 1417385) (lf 1417385)) (node (lf 3288719377) (lf 130307900154029) (lf 3288719377) (lf 3288719377))) (node (node (lf 95117487743115) (lf 15638143177) (lf 3391835) (lf 95117487743115)) (node (lf 7895918115861830975622) (lf 133605361344659) (lf 126454307012636) (lf 7895918115861830975622)) (node (lf 127005875298439) (lf 121510263619740) (lf 127005875298439) (lf 127005875298439)) (node (lf 837769598330101906) (lf 134156727763122) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 96217938927759) (lf 1053962173263995018) (lf 3285391) (lf 96217938927759)) (node (lf 102815008792731) (lf 16443416725) (lf 117659958689846) (lf 102815008792731)) (node (lf 58827831861259) (lf 133606435250403) (lf 58827831861259) (lf 58827831861259)) (node (lf 1396146674501730326) (lf 3326211) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 1105927) (lf 178126521466952) (lf 3522863) (lf 1105927)) (node (lf 14161207443) (lf 113813078204559) (lf 3539327) (lf 14161207443)) (node (lf 10671579287) (lf 729161) (lf 126458467762266) (lf 10671579287)) (node (lf 25841409253391) (lf 1925227) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 1138699) (lf 963883583378350214) (lf 3211591) (lf 1138699)) (node (lf 118207768879251) (lf 114912656949392) (lf 117657945423896) (lf 118207768879251)) (node (lf 1368103) (lf 120960977551514) (lf 1368103) (lf 1368103)) (node (lf 63225878470707) (lf 202317388120144) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 25840603766799) (lf 12175256455500821782538) (lf 3375457) (lf 25840603766799)) (node (lf 1269787) (lf 5973385299) (lf 113260301500446) (lf 1269787)) (node (lf 1035927981531652230) (lf 778271) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 3825639475) (lf 1675403390463148084) (lf 3825639475) (lf 3825639475))) (node (node (lf 113810124955787) (lf 6241787981) (lf 3391859) (lf 113810124955787)) (node (lf 120407060603019) (lf 12617996332616565440534) (lf 1490998) (lf 120407060603019)) (node (lf 102815948431499) (lf 1892455) (lf 102815948431499) (lf 102815948431499)) (node (lf 12282380438) (lf 3547567) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 4765048839) (lf 14228750536) (lf 3473719) (lf 4765048839)) (node (lf 954862087250813074) (lf 114363102445710) (lf 100065222246416) (lf 954862087250813074)) (node (lf 1302685) (lf 119311441666201) (lf 1884262) (lf 1302685)) (node (lf 1360112928808026126) (lf 129207851638955) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 10403029131) (lf 5436416071) (lf 3490127) (lf 10403029131)) (node (lf 100615985488019) (lf 12470404365078758055954) (lf 133051108442136) (lf 100615985488019)) (node (lf 100617059377319) (lf 6241869901) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816619602099) (lf 64329148424243) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 43432789794827) (lf 129207314784459) (lf 3514795) (lf 43432789794827)) (node (lf 50029859676187) (lf 7852499029) (lf 128653464518686) (lf 50029859676187)) (node (lf 15637749927) (lf 1585318752055656528) (lf 15637749927) (lf 15637749927)) (node (lf 7852204085) (lf 206715166064696) (lf 7852204085) (lf 7852204085))) (node (node (lf 113811198697607) (lf 15906480331) (lf 3375481) (lf 113811198697607)) (node (lf 102815008776331) (lf 118761685926086) (lf 126456320278586) (lf 102815008776331)) (node (lf 129205167055019) (lf 1612345298024710182) (lf 129205167055019) (lf 129205167055019)) (node (lf 3825655849) (lf 3359007) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 13355835527) (lf 118211393167559) (lf 3473723) (lf 13355835527)) (node (lf 47830836387863) (lf 5436465225) (lf 119856431841296) (lf 47830836387863)) (node (lf 1286297) (lf 12765570287955625001034) (lf 1286297) (lf 1286297)) (node (lf 11745411214) (lf 129207784521898) (lf 11745411214) (lf 11745411214))) (node (node (lf 13624270987) (lf 15638012103) (lf 3342675) (lf 13624270987)) (node (lf 118208171532423) (lf 133605361361107) (lf 102265050841116) (lf 118208171532423)) (node (lf 127005875314855) (lf 12839352759550854397980) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816619585683) (lf 1666395090623021106) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 129206509461643) (lf 3457383) (lf 96216999387275)) (node (lf 32437673615371) (lf 14295916693) (lf 119858445107246) (lf 32437673615371)) (node (lf 32438747504683) (lf 1859683) (lf 32438747504683) (lf 32438747504683)) (node (lf 1499191) (lf 3195139) (lf 1499191) (lf 1499191))) (node (node (lf 936828446616682632) (lf 15906611405) (lf 3219847) (lf 936828446616682632)) (node (lf 120409073868939) (lf 1777753) (lf 119860592590926) (lf 120409073868939)) (node (lf 1053937981860438154) (lf 127558852821158) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1414163272303001626) (lf 3178789) (lf 1414163272303001626) (lf 1414163272303001626))))) (node (node (node (node (lf 1204359) (lf 12550815898) (lf 3408175) (lf 1204359)) (node (lf 14161191059) (lf 43435743043599) (lf 3441023) (lf 14161191059)) (node (lf 1288081172555055126) (lf 5973401625) (lf 128657222615126) (lf 1288081172555055126)) (node (lf 15906218125) (lf 7047274569) (lf 15906218125) (lf 15906218125))) (node (node (lf 900803498022609030) (lf 118211393151111) (lf 3195205) (lf 900803498022609030)) (node (lf 47830836371463) (lf 663569) (lf 86871619387416) (lf 47830836371463)) (node (lf 1482921) (lf 120960977617098) (lf 1482921) (lf 1482921)) (node (lf 1466419) (lf 15906717900) (lf 1466419) (lf 1466419))) (node (node (lf 95118293049483) (lf 15638012041) (lf 3490139) (lf 95118293049483)) (node (lf 7896026202252887867526) (lf 981902380739747986) (lf 1277980) (lf 7896026202252887867526)) (node (lf 819750800968704134) (lf 778331) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1089971177462849682) (lf 133605831098546) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 113810124972175) (lf 1053962173398212746) (lf 3375473) (lf 113810124972175)) (node (lf 102814874558611) (lf 1761367) (lf 119858981978166) (lf 102814874558611)) (node (lf 10994736874783114616842) (lf 15705358563) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1396146124410372118) (lf 3449251) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 1543626759) (lf 1679561) (lf 3277107) (lf 1543626759)) (node (lf 12013756563) (lf 114363102478534) (lf 83572547584016) (lf 12013756563)) (node (lf 10671579279) (lf 5973286937) (lf 128657491050586) (lf 10671579279)) (node (lf 1360113478899417126) (lf 1630362445917470794) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 1812062219) (lf 1035941177416278150) (lf 3342663) (lf 1812062219)) (node (lf 100615582834823) (lf 1728595) (lf 119856968712216) (lf 100615582834823)) (node (lf 30239724216359) (lf 120410617757850) (lf 30239724216359) (lf 30239724216359)) (node (lf 63225610002451) (lf 202317387923504) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 43432789811215) (lf 120410416455883) (lf 3440993) (lf 43432789811215)) (node (lf 17044376608787) (lf 6241820755) (lf 117658348077086) (lf 17044376608787)) (node (lf 3825541159) (lf 6376087583) (lf 3825541159) (lf 3825541159)) (node (lf 4094074931) (lf 16443408564) (lf 4094074931) (lf 4094074931))) (node (node (lf 113811198697611) (lf 7315628109) (lf 3424627) (lf 113811198697611)) (node (lf 120409073885339) (lf 119311441748167) (lf 113262180548666) (lf 120409073885339)) (node (lf 129205167038635) (lf 1612345848116297798) (lf 129205167038635) (lf 129205167038635)) (node (lf 12282282134) (lf 3383707) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 13355786375) (lf 1630279) (lf 3522871) (lf 13355786375)) (node (lf 954862087519248530) (lf 113813011087502) (lf 102264245534736) (lf 954862087519248530)) (node (lf 1302681) (lf 119311374647496) (lf 1917034) (lf 1302681)) (node (lf 96218744414351) (lf 129758144512202) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13624254603) (lf 5973352521) (lf 3539279) (lf 13624254603)) (node (lf 118208171532435) (lf 12470512453668838203410) (lf 1245208) (lf 118208171532435)) (node (lf 96218610196615) (lf 6241869853) (lf 96218610196615) (lf 96218610196615)) (node (lf 133602945179827) (lf 1666395641519816786) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 25840603750407) (lf 120410282221707) (lf 3539297) (lf 25840603750407)) (node (lf 50031738724379) (lf 14564368595) (lf 133051511095326) (lf 50031738724379)) (node (lf 15637749897) (lf 193520355475544) (lf 15637749897) (lf 15637749897)) (node (lf 12148170901) (lf 3129438) (lf 12148170901) (lf 12148170901))) (node (node (lf 113811198828687) (lf 13758980237) (lf 3424633) (lf 113811198828687)) (node (lf 120407194820747) (lf 118761685926038) (lf 128655343566906) (lf 120407194820747)) (node (lf 129204361715851) (lf 128108608643271) (lf 129204361715851) (lf 129204361715851)) (node (lf 3825655833) (lf 3473695) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 11208417415) (lf 127007486189767) (lf 3522875) (lf 11208417415)) (node (lf 47832447000599) (lf 663631) (lf 126453501706256) (lf 47832447000599)) (node (lf 1286289) (lf 12765570287955625000986) (lf 1286289) (lf 1286289)) (node (lf 96218677297294) (lf 1941613) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476885643) (lf 13490512009) (lf 3424599) (lf 11476885643)) (node (lf 118209782210711) (lf 133605361377491) (lf 113260167282716) (lf 118209782210711)) (node (lf 100617059360903) (lf 121510733455517) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213631667) (lf 133605898215603) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 113809185431691) (lf 129207314768011) (lf 3539303) (lf 113809185431691)) (node (lf 50029859659787) (lf 14832836821) (lf 1425454) (lf 50029859659787)) (node (lf 58827831877675) (lf 63229100089443) (lf 58827831877675) (lf 58827831877675)) (node (lf 30239992635415) (lf 3227907) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 5570224147) (lf 15906480269) (lf 3416479) (lf 5570224147)) (node (lf 6862900449933387776138) (lf 5973401685) (lf 126457662455886) (lf 6862900449933387776138)) (node (lf 1053944578930204810) (lf 1044962122311188646) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1414163272302936090) (lf 3309861) (lf 1414163272302936090) (lf 1414163272302936090))))) (node (node (node (node (lf 1204363) (lf 12550750362) (lf 3440943) (lf 1204363)) (node (lf 10403111059) (lf 12322848423588720623630) (lf 3473791) (lf 10403111059)) (node (lf 1288081172555055118) (lf 729173) (lf 133055269191766) (lf 1288081172555055118)) (node (lf 129753983303820) (lf 15638249672) (lf 129753983303820) (lf 129753983303820))) (node (node (lf 900812294115631238) (lf 127007486173319) (lf 3293509) (lf 900812294115631238)) (node (lf 47832447049751) (lf 114912858316945) (lf 102264782405656) (lf 47832447049751)) (node (lf 1482925) (lf 990912328639266970) (lf 1482925) (lf 1482925)) (node (lf 32439284441139) (lf 15906472108) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 918828891648401546) (lf 1663051) (lf 3342685) (lf 918828891648401546)) (node (lf 1253401) (lf 1089988771796639890) (lf 100066161770526) (lf 1253401)) (node (lf 1035923583082487942) (lf 778327) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1089973376486105234) (lf 2007157) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 113811198713999) (lf 5436448843) (lf 3457393) (lf 113811198713999)) (node (lf 120407060603027) (lf 12617996333166656897046) (lf 126456051843126) (lf 120407060603027)) (node (lf 102816082665643) (lf 16242229475) (lf 102816082665643) (lf 102816082665643)) (node (lf 100617327796375) (lf 3482023) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2617368583) (lf 1745097) (lf 3309875) (lf 2617368583)) (node (lf 14161240211) (lf 936862535504150670) (lf 85771570872336) (lf 14161240211)) (node (lf 10671546511) (lf 729113) (lf 133055537627226) (lf 10671546511)) (node (lf 1360113478899417102) (lf 1630362445917470762) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 2885804043) (lf 1035945575462789254) (lf 3342667) (lf 2885804043)) (node (lf 118207768879239) (lf 63228026216531) (lf 126454038577176) (lf 118207768879239)) (node (lf 56628540203047) (lf 1810525) (lf 56628540203047) (lf 56628540203047)) (node (lf 11289668611578937106450) (lf 202317119488048) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 43433863553039) (lf 129206509478091) (lf 3473761) (lf 43433863553039)) (node (lf 17044376608779) (lf 7852433491) (lf 119857371365406) (lf 17044376608779)) (node (lf 3825606697) (lf 6376054815) (lf 3825606697) (lf 3825606697)) (node (lf 7852171315) (lf 206715971502168) (lf 7852171315) (lf 7852171315))) (node (node (lf 96217938911367) (lf 14027432139) (lf 3309941) (lf 96217938911367)) (node (lf 102815008776339) (lf 119311441748119) (lf 117660227125306) (lf 102815008776339)) (node (lf 129204227498123) (lf 1612345848116297766) (lf 129204227498123) (lf 129204227498123)) (node (lf 100617260679318) (lf 3244303) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 10134610055) (lf 56630687883271) (lf 3359035) (lf 10134610055)) (node (lf 1237015) (lf 1712209) (lf 113259361976336) (lf 1237015)) (node (lf 1302673) (lf 119311240331416) (lf 1982578) (lf 1302673)) (node (lf 11745444006) (lf 129758144512170) (lf 11745444006) (lf 11745444006))) (node (node (lf 10403045515) (lf 14027399367) (lf 3162451) (lf 10403045515)) (node (lf 118209782145171) (lf 120410953392339) (lf 86871887822876) (lf 118209782145171)) (node (lf 127005338443943) (lf 6241820701) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816485367955) (lf 1666395641519816754) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 43433863667727) (lf 129207314800843) (lf 3342691) (lf 43433863667727)) (node (lf 32437673615379) (lf 14832804051) (lf 1294366) (lf 32437673615379)) (node (lf 127554691580040) (lf 193520355475536) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443154611) (lf 3162371) (lf 16443154611) (lf 16443154611))) (node (node (lf 6420178585566483398790) (lf 14832771277) (lf 3449251) (lf 6420178585566483398790)) (node (lf 120409073901723) (lf 118761685827734) (lf 1523770) (lf 120409073901723)) (node (lf 129205167022219) (lf 127008828350631) (lf 129205167022219) (lf 129205167022219)) (node (lf 1531963) (lf 3490079) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355901063) (lf 127008023060679) (lf 3350935) (lf 13355901063)) (node (lf 30238650327059) (lf 5436465169) (lf 128652524994576) (lf 30238650327059)) (node (lf 1253521) (lf 12765570287955624935450) (lf 1253521) (lf 1253521)) (node (lf 3288719405) (lf 7315742797) (lf 3288719405) (lf 3288719405))) (node (node (lf 13624369291) (lf 14564335817) (lf 3490135) (lf 13624369291)) (node (lf 118209782145159) (lf 120410953375891) (lf 117658213859356) (lf 118209782145159)) (node (lf 127005875364007) (lf 121510733389981) (lf 127005875364007) (lf 127005875364007)) (node (lf 133602945163411) (lf 134156727894226) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 96216999387271) (lf 981897982156300426) (lf 3391851) (lf 96216999387271)) (node (lf 50031738740763) (lf 16443449557) (lf 102266795671606) (lf 50031738740763)) (node (lf 32438747488267) (lf 194620672491619) (lf 32438747488267) (lf 32438747488267)) (node (lf 1396146674501828646) (lf 3260675) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 3422773267) (lf 1695823) (lf 3359103) (lf 3422773267)) (node (lf 990878240020267148) (lf 5973401673) (lf 1687630) (lf 990878240020267148)) (node (lf 4094009387) (lf 127558852591782) (lf 4094009387) (lf 4094009387)) (node (lf 1414162721943142426) (lf 3309863) (lf 1414162721943142426) (lf 1414162721943142426))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a28cc2bd05e5 0x8dc148451b847e 0x12c0c7451d852a 0xfce24083f28a3f) (w 0x1da290c30f095d 0x21c10245238072 0x149e15382908a4b 0xc5a294c47708e9)) (q (w 0xd8c1bc452b847e 0xc4e18982128a5b 0x1132201c4810805 0x11d61ac847508ee) (w 0xf3a297c34b06b1 0x37c27945318706 0xfcc22545338a16 0x14be29781090a6b))) (q (q (w 0xfa429bc48907a9 0x14ee084853987ee 0xfb61f6847f07a9 0x120423f453d88e6) (w 0xd6423fc3d50896 0x105e24084168a7f 0xf422a0c2a50921 0xf9c22d45438a7a)) (q (w 0x14c22a3c3730a8b 0x95c19245498a7a 0x15360a983888a97 0xa4a2a7c2bd0649) (w 0x9bc28d4551802e 0x84a2aac2930aa7 0xfe22abc2a70552 0x5cc0ce43f987d6)))) (q (q (q (w 0x156e097818c8ab3 0x80a2aec1bd03d5 0x854149455f837a 0x158e15283588ac3) (w 0x41a2b2c0af05ed 0x155414a456781be 0xd141a584ce8aab 0x15ae0a0837e8ad3)) (q (w 0x142a2b6c1c10011 0xefa2b7c5010446 0x15c615c82f505be 0x15ce11b823f05ed) (w 0x6422bac11b0989 0x4241fa83e70812 0x114c22845778696 0x10ce229843288a3))) (q (q (w 0xd5a1f2c3e50821 0x3ac00444118a6a 0x120422040e781ce 0xa322bcc44b0883) (w 0x12141ea457b8446 0xc4e1888312890b 0x15f6004806b09f5 0x14422bfc3e70811)) (q (w 0x11dc21e4581868a 0x10242348486887b 0x160e0c8840987aa 0x662205c3eb0815) (w 0xc04271416982d2 0xfa61f483f68b0b 0x82a1fbc0750331 0xf410145878846))))) (q (q (q (q (w 0x11fc1ab4589840a 0x644201844a8b17 0x163607b81108807 0x222c7c34709dd) (w 0x4422c8c0f301de 0x4422c9c0f300d2 0x1204218459580ea 0x110a240c44b0863)) (q (w 0x86c149444388fa 0xa3401d80768b2f 0x96419245998526 0x16761c183708b37) (w 0x2522cfc35d09a5 0x5c40cc45a183aa 0x130a2d2c06d0b47 0x169e27984d101a2))) (q (q (w 0x80a244c4530911 0x6ec0f545a98366 0xaaa054c0a90b57 0xa4c14a823f04de) (w 0x119e1f384668b5b 0xaaa2d7c279074d 0x11b22d8c20f0422 0x1c4004446d88ee)) (q (w 0x1394097850a8b67 0x16de13b83428b6b 0xa4a20bc41708e5 0x11e41eb4473852e) (w 0x48400083fb0b73 0xf4618783d08b77 0x2235c47d08d5 0x8ba1ebc3d907ae)))) (q (q (q (w 0xf6614a8291046e 0xca22dec34909fd 0xd2427d45bf81ee 0x1cc0bc45c1868a) (w 0x39e01c80ed01ce 0x10722e1c1ab03fd 0x7d41e843eb87d6 0x1076097837287a3)) (q (w 0xe6a1f3c3e70825 0xa52209c03d007e 0xec1cd45c584ae 0x68c1d745c78072) (w 0xe0c1e943af854a 0x172e0ac819c8b93 0xcb22e6c1730331 0xca22e7c0f9057e))) (q (q (w 0x11a423045d181f2 0x170c1c8841b08c3 0xf9e1f3845a88d3 0x16ca22dc47d08bd) (w 0xd142be445f80d6 0x15f62e0827f00e2 0x142a2e0c34509e1 0xd1428645d3868a)) (q (w 0x10de23c84368bab 0x116223cc2bd0659 0x88c14a445988ee 0x175e01b829088ef) (w 0x176600e802105f1 0xa422edc2dd0425 0x9c419445dd80ea 0x178607881108bbf)))))) (q (q (q (q (q (w 0xbe2234c35d08d1 0xb7419445e3844a 0x1d414a45e58426 0x42dc84228bcf) (w 0x6a42dd44238416 0x105c2e441a7834e 0x16e601f8294882f 0x15922e4c2bd05e9)) (q (w 0xb841df45658626 0x17ae15d83290bd3 0x124a2f6c2570519 0xd5226cc4d90096) (w 0x177c19645ef8a6a 0x17c60de83c48bbf 0xd522f9c37706cd 0x110c24145f588fe))) (q (q (w 0xc9401f82608bef 0x7e41dd45f98652 0x8f401445fb8722 0x37c0824015802a) (w 0x17f60eb82028053 0x4122ffc53506b1 0x11d41e9460181a2 0xbe223ac383061e)) (q (w 0x642cc46038446 0xfc2eb46058526 0xc742bc83548baf 0x181e0de83c08af3) (w 0x14ea29cc5390209 0xa6c1ac4609809a 0x183618783548c17 0x10fa307c0490a75)))) (q (q (q (w 0x122617483d50912 0x82a241c48307a9 0x1ac08844298852 0x121e24383d48c23) (w 0x122221fc453087d 0xfac2454489814e 0x1052309c3d503fe 0x78424584158842)) (q (w 0x7c17a442187aa 0x6c146461585e6 0x5c14a46178522 0x186e2f182250c33) (w 0x187630a822d05e5 0xf3230fc29d06ad 0x18861df83c503ae 0x51a23ec47d0905))) (q (q (w 0x188e0f481eb003a 0x412312c3630c41 0xe0c1b64627814e 0x18ae11383808c53) (w 0x15361bc854d0701 0x7f420cc47d0831 0x7fe06f81fe83fb 0x82a23ec0df063d)) (q (w 0x94c1924427884e 0x1116229844484a7 0x7ea229c0fb0659 0x17dc18e41fb8832) (w 0x88c179441987aa 0x168604185a08bef 0xa22b4c57d0ad1 0xd142bc4029869a))))) (q (q (q (q (w 0xf861f080008af3 0x21f1c3e30001 0xf7400043db87b6 0x61ef800087bb) (w 0x4821efc3fb0241 0x1094105412187fa 0xf5624583d48417 0x82a1edc47b07b5)) (q (w 0x11c41ee420b88f6 0x6231800087bb 0x109a1f0c44907c1 0x107c1f143fb8892) (w 0xff61a7862687c7 0x5ea20fc34f0911 0x22c0f54425807a 0x11260478204884f))) (q (q (w 0x17a2207c3e1081d 0xb641e2446385ae 0xec13144718782 0xf0a23dc293051a) (w 0x8a417c4489879a 0x15f60c183a68917 0x222f4c3950736 0xec00446278032)) (q (w 0x18be07b832a8c5b 0x158617480490ac1 0x18c607a80f10011 0xbd22f4c2570bd1) (w 0x2442134633855a 0x18d600d82f8884f 0xbdc179808b0591 0x18e61b183948c6f)))) (q (q (q (w 0xf3c1e981d30795 0xf3e14e853e8797 0x122a31dc29d06b1 0x85417b463d817e) (w 0xe32320c36d0c7f 0x322136c26d04d2 0x8ec1bd438d8b42 0x8a417b46438702)) (q (w 0x104620881048c8b 0x1122074c0e9040d 0x5b410344498122 0x83c10f86368c8f) (w 0x18ce04b8632841f 0xcaa324c0970a75 0x6f40f4464b84c2 0xcfc19e82128c9b))) (q (q (w 0xe6c13d857c867f 0x2ec17b427b872a 0xde401081448afb 0xb542a9464f86f6) (w 0xe8c01e81788aa7 0x1912328c3950736 0x9dc28d4645817e 0x11b41da451b85ba)) (q (w 0x9dc10943b5890a 0x194e07b820684ef 0xde232ac1030639 0xb542a546578446) (w 0x196e0c181788cb3 0x197610a835d06d9 0x1546112855105ed 0x162a32fc05d0529))))))) (q (q (q (q (q (q (w 0x1740044661852e 0x152a332c0610cc7 0xa4a16cc2e105b2 0x88c2bd85510c5a) (w 0x154404582f68aa3 0xa422a8c5f70446 0x18b612d839b0072 0x10aa32cc2dd0cb1)) (q (w 0x29c084420b8416 0x9c613885da8ccf 0xa422edc08d0651 0x3e4196466984b6) (w 0x93c293466b8586 0x19b616082f48a4f 0xc5610682110629 0x6ba337c21b08f5))) (q (q (w 0xfec23741af881a 0x1036180835887f7 0x17da237c2d50591 0x19c611182f70116) (w 0x19ce04780870c05 0x19d61bc82430a99 0x81233bc2790425 0x14f41e946798ada)) (q (w 0x11e13a80468a7b 0x153213ac0d50639 0x22c004467b86c6 0x5041b2467d803a) (w 0x81a33fc1730336 0xdc103468182e2 0xbe4145832c8d07 0xd8c1cd4685857e)))) (q (q (q (w 0x1a260ac81988d0f 0x89417b82d50aa9 0x1a3605d868b8bc6 0x1a3e06b80db07c5) (w 0x1a4616f82d5077d 0x81a349c05f0335 0xd8c348469582e6 0x1a6603682948d2f)) (q (w 0xc9213cc2790731 0x98a34dc32b011e 0x9cc12f469d84de 0xf2a12fc39b072e) (w 0x70410243cb87f6 0x81c046820287f7 0x34c1a681068407 0xd2e1a584d68d3f))) (q (q (w 0x18611280610525 0x1a8605b80bf0011 0xa5428d8037064d 0xbda193c259051a) (w 0xdca351c2f30cfa 0x102c0c743e787ce 0x8e42ef85e48d4b 0x17822f2c2f905ea)) (q (w 0x1040cc45e1816a 0x1aa623782f68d4f 0x9da355c0890011 0x9de196832b05ae) (w 0x179c2ee8237846e 0x1abe00e819a8d5b 0x6640a4812302f9 0x75c0e146b18336))))) (q (q (q (q (w 0x1ac2359c3c5077e 0x662358c199007a 0x1a7414946b5807a 0xbda35bc5e70d3b) (w 0x179c2a9c2930aa6 0xc5a35cc2250bc6 0x8e411646bb822a 0xf12116c2f905ea)) (q (w 0x75c1e246bd857a 0xf120ebc2bd077e 0x1afe15e81d70386 0x66a360c1750331) (w 0x4fc0f646c3827a 0x16f412c86ac8d8b 0xd1c28446ad8696 0x1b1c2f080088d8f))) (q (q (w 0xd2c2de80750d5a 0xd2c03a81110d5e 0x11a428346ad8b7a 0x5f409381c3078a) (w 0x66428284e302b2 0x91c12b832306ca 0x840a085e70a06 0xd1c2c7819b027a)) (q (w 0x3d407880090196 0x16f403a86ad01ee 0xc8c2f3417d8696 0x1abc0be82250bc6) (w 0x1ab407a80f10012 0x3c61a585bd00ea 0x5f603a80bb0d71 0x11a61a583f70b79)))) (q (q (q (w 0x143c0fa84170b85 0xe4c18983c5095a 0x7ac27286b1049e 0x13c4065846902b2) (w 0x19cc2e9808d0b22 0x2404782f505f6 0x1d4088817d007e 0x3c4280834b0b7a)) (q (w 0xeaa127c347068a 0x106c1ce84670706 0x143c1b385c3072a 0xa5c2c884f10196) (w 0xf0c16f83cc8757 0x1ac40a481250756 0x17742c8807509ca 0x23c04685e70446))) (q (q (w 0x5640f5817d0012 0x23c17a819b08d2 0x1d40888009011a 0x179c2b7850102fa) (w 0x3c41a3834b049e 0x44435a85bd068a 0x93e1a585bd00ea 0x6ac1ae83e703c9)) (q (w 0x4940e183c50a1e 0x88c178814906ca 0x14342f382150ade 0x13c409581750082) (w 0x1d42d2819b0332 0x2405e84e5012e 0x14040be824f016a 0x16f41a280f1068e)))))) (q (q (q (q (q (w 0x2d400440f18696 0x5120bec0bb0293 0x93e1bc838102a6 0x8942f182d505ed) (w 0xeae1ad839086f3 0xf9e1cd865b0729 0xe0220bc24306fd 0x8541b9441b8446)) (q (w 0xa5411b829088d3 0x138e10f8212846f 0x7aa282c223049d 0x7b40a38125038e) (w 0xd2c31885808a0f 0x42e1a5810b0d16 0xa3a105c20b0431 0xcb417882b70b6e))) (q (q (w 0x964004450d8656 0x2d4089850d0adf 0xd2c08581110176 0x1436205818c8217) (w 0x12b22c7c3450935 0xd1426d45b7868a 0x170e0d581de89b7 0x1392085c10b0b01)) (q (w 0x3c426d4581868a 0x11dc2a9860289b7 0xbb42aa45538446 0xd1428742ed85aa) (w 0x94612882908a1f 0xbda2eec22306fd 0x16f22f3c2430476 0x564103410b8216)))) (q (q (q (w 0x196e08682068c63 0x7b2356c27b0655 0x18fa358c5070032 0x6c1c0463f85f6) (w 0x87c17b401b8032 0x179e2f386ba8d6b 0x117a35cc2c106d1 0x16f4087810d0d0a)) (q (w 0x136a22fc34b0216 0x18fc1e946bb8346 0x16dc1c181f506e2 0x1164294810f022a) (w 0x163c35d8191080e 0x4bc1a585bd00ca 0x117c085804909b6 0xbe414583e687a7))) (q (q (w 0x6ec0df809106ce 0x174c1e984eb03d6 0x16f4035810f01e2 0x42c22f85690696) (w 0xdfc16a85e6880f 0x101c11186030ce2 0x15a42de834b021e 0xe02203c45f0216)) (q (w 0x16de11186030d72 0x174c1e981ed09d5 0x117c2b484070b6e 0xd2c08585bd021e) (w 0x101e18b82f487a7 0x117e10685730cdd 0x42c03286bb0b1d 0x17022b4c5bd0696))))) (q (q (q (q (w 0xd6c1dd81ab040a 0x43407881db049e 0x143c04882ad0446 0x1ac00486030582) (w 0xd2c08785bd00e2 0x15a40c8840508d6 0x12426d83d30256 0x7ac2c041db8216)) (q (w 0x24301809103b6 0x16f4087807100d6 0x17520edc34b0216 0x4ac1b9835d07ce) (w 0x143c1b381bb0ba6 0xbe41458215037e 0x76c0a581eb0122 0x1ac1e9800901e2))) (q (q (w 0x16f41a5810f00e2 0x1aec0c840f18216 0x163c078845d0816 0x4ac032804909b6) (w 0xd2c08585bd07a6 0x1ac03880090d0a 0x42c086810f0b7a 0x1961a385090696)) (q (w 0x312078c01f0701 0x42e0018007022a 0xcaa0edc09103d5 0x93e2f4827b0ca2) (w 0x7b40f480b90d55 0xa2e04583c28173 0x7ba10ec21d082d 0xe6a0f7c19d0402)))) (q (q (q (w 0x12421a5c39704e6 0x125a1b9c04f00ae 0xdce1b984cb0096 0x14ea1e9c4090325) (w 0x4bc2c143e780ae 0x132c06884bc880b 0xf84200440989da 0x65c01b86268803)) (q (w 0x81c10184178332 0x8ae321822a88d7 0xdea25ec3630701 0x1d413044db86c6) (w 0x442287c32d0bbe 0xcd4262456980de 0x128e18784a28ae7 0x8b22c0c30f0959))) (q (q (w 0x177c13045838582 0x2ec2b44261865a 0xafc28785e08ad3 0x5c407b85690012) (w 0xb24203450f82e6 0x1442203c20d0422 0xd7427345738ae6 0x97e0b9825e8b1f)) (q (w 0x6c2dbc1410335 0x170609a86928b7b 0x8122e9c0170d5d 0x90c1c445d5807a) (w 0x17a60b0838e8bcf 0x189e12182390a59 0xf32328c25d0011 0xa42337c3c108e2)))))))) (q (q (q (q (q (q (q (w 0x17c355467184ae 0x17e0cd81ed03d2 0x151e1ae8547090d 0x12aa349c2410711) (w 0x13e2255c301061e 0x187227cc4a90606 0x65a30ec2f30476 0x2240e346af8072)) (q (w 0x129235cc1ed03d2 0xf420b46bb861e 0x1abe357819a8d8f 0x1472364c1530335) (w 0x16aa365c20d04c6 0x1a42d140b38166 0x81c0b886aa80d3 0xca42b945a3840a))) (q (q (w 0x1441f145ab865e 0xd402346cd8852 0x11f61a6847c808f 0x199a1a6c34d0acd) (w 0xd2431d434f869e 0x187e1a4861e8acf 0x16231dc0750d6d 0x18d202cc3dd07de)) (q (w 0xcbc19443ef802e 0x199e1ae836e8c6b 0x1ade27f829f0941 0x7b2367c12b0335) (w 0x1b2c11746d1802e 0xdec32183888d97 0xe5402081788da7 0x4f40044179872e)))) (q (q (q (w 0xd2c1d340b98172 0x8ac1c04397872e 0xc12d83d88457 0x16a4212820487b3) (w 0x2c40f54425824e 0x19bc09d83648dab 0x1b660d981288daf 0xf1236dc17308d5)) (q (w 0x8414946dd811e 0x1b8615e83be8dbf 0xf8a371c2bd0c29 0x114a066c0cf019a) (w 0x5c407440cf84ba 0x193400e81ea81d3 0x1b640f54453837a 0x1b42372c01d0272))) (q (q (w 0x68c24846d18032 0x1ba6123832c8dcf 0x18d2375c0b703d5 0x4ec36c4635855a) (w 0x782376c1eb03da 0x10423c41e18356 0x4bc27046ef807a 0x34426046f189fa)) (q (w 0x1bd6083834d0de7 0x13a2379c0df0de5 0x12da37bc4df02c2 0x12ea06ac0d501be) (w 0x14341ea44b781a6 0x179615e85e48a1b 0x8ee11d82430a31 0x22400482590c39))))) (q (q (q (q (w 0x1b8c28c83c306ea 0x84c13882e108c6 0x177c2f284790476 0xbd211dc2bd0652) (w 0x1b940f642438d56 0x6fc14581ea84e3 0x9f613e83a68517 0x74e0a681d30241)) (q (w 0x4221bac0af0011 0x5ac2af461d80ae 0x24404482f48abf 0x1a405980b88dcb) (w 0x2e609a819a8167 0xfb209ac04b020d 0x45425546f980ca 0x19f40bb85fc8df7))) (q (q (w 0x17c42ae864d0cde 0x182a2aec607037a 0x2b40f645f18616 0x50431540ad8286) (w 0xdec36486d28bfb 0x181e024829286f7 0x1b022e8c2c30ba1 0x1abc02f460b8b8e)) (q (w 0x5a602d816880bf 0x6621c7c461071d 0x95c34d462b80da 0x1b06039819a8c9b) (w 0x19f2361c6d10d85 0x95c30b46fd84b2 0x1bfe06d83d68c2f 0xb1225fc0d1097d)))) (q (q (q (w 0x1a22162c3c508e2 0x28c1eb46898092 0x7ee0d581fa87af 0x4b60f9812d03bd) (w 0x7ce0c9810303c9 0xf5a37fc0d70dfd 0x1441f043d7813e 0xf411b470180aa)) (q (w 0x1aaa381c39b0b8e 0x1b140f486af0ba6 0x15c1a6413f827e 0x6c620781b08ba7) (w 0x3861ee83f101c1 0x6c21eec19b09b9 0x1cc2db41b180fe 0xe8e1d1839887e3))) (q (q (w 0x672207c5730b15 0x12c24745b780e6 0x103635b840c8d8b 0x1b3230ec09b0c39) (w 0xac4165826700aa 0xfe418e831f0d3e 0xf542fa8443046a 0x34c19a84830b16)) (q (w 0x1986330807a8563 0x10a2366c2e30b41 0x1ae219bc339066e 0x29c27243398276) (w 0xfa434f45018a02 0x110c133831e8d73 0x99e19984830b16 0x812208c2970821)))))) (q (q (q (q (q (w 0x5840ff44438372 0x1c16097866683ff 0x13ec26780570de9 0x514369470789e2) (w 0x64408386e6828b 0x1c1a384c40b07f2 0xd3426b470b8d3e 0xe3436a470d89ee)) (q (w 0x15c264438d8162 0x68c24b470f89da 0x1c2e38584ba8e23 0x12fc27747138dea) (w 0x187414e85fe897f 0x187618784a88bff 0x174e24a85d30935 0x12d238ac04b0929))) (q (q (w 0x1c3c3854717861e 0x15cc2fa470b8992 0x1c6618784a68e1f 0xd6238dc09b0c01) (w 0x133238ec7170d6e 0x187209ac499026a 0x18761aa8357053a 0x10f42b0471f88fe)) (q (w 0x13fa2b0c4850a76 0xa5c2b045ff8bfe 0x1adc29745618a7e 0x12c24d452f86e6) (w 0x14a416983ca8e43 0xe0c2a482a104d6 0xb4e29f85f5090a 0x17fa1e5c3630ab9)))) (q (q (q (w 0x26c18185610606 0xcb41de827a8137 0x79c35e43038656 0xd8c36986250ae2) (w 0x841164549857a 0x18722aec1ed05f2 0x32c19781050a6a 0xc0e1818535864a)) (q (w 0x2fc181825d0d55 0x1524311855d012e 0xc0e29a832c84bb 0x14bc08e82dd0685) (w 0x146412a85f905f6 0x25c1bb80090606 0x7ac37581e9078a 0x102216ec2bd0c7a))) (q (q (w 0xfe4084810500ae 0x187410f8455067e 0x8ec19781e706fe 0x95401f85f90bca) (w 0xaf431e80090606 0x1a44310423b837e 0x172417c83770687 0xb7411d809703da)) (q (w 0x1a4418b423b857a 0x97615e825c85bb 0x1aac2f5803f0605 0x14d63108097017e) (w 0x8ec1b286230aba 0x62428482bd04ba 0x142212ec09b018e 0x1bbc1cb45ff8136))))) (q (q (q (q (w 0xd8c0f481ed0d56 0xaf4091813b0c7a 0x2dc3288302872f 0xe5c2ae8097017e) (w 0x14d41e24303857a 0xc0c11d83650aba 0x31c12e85ff057a 0x25c20885d68477)) (q (w 0x51c31181ed0d56 0x11e42a4832f0196 0xaf412b854b0c36 0x2dc193800884bb) (w 0x18f430182230bee 0x166c35586bc8607 0x1a442b884630dc6 0xc0c193c3650c42))) (q (q (w 0xf3212ec2bd04ba 0x16bc1cc42d985b2 0xa2c00486ef0bae 0x95c23c861b05b2) (w 0x48c1818327057a 0x142415e825d024a 0x8ee04d81890476 0xfe438580290e0d)) (q (w 0x9762b9861d08aa 0x1c1a16cc1a30ba5 0xfe422087130caa 0x97430e84550896) (w 0x112c38e43038ae6 0x4741b9810707e6 0x14ba193c0ff0196 0x9741cbc11d0e2e)))) (q (q (q (w 0xfcc225860c84bb 0x1c3428844118ae6 0x152614487108a6b 0xe5e0f58097072d) (w 0xdcc35b85490321 0x102c2188215023a 0x83422a844b0a9a 0xc9c19783410c3a)) (q (w 0x4ac0a18009008a 0xef409480930da6 0xae41608397036a 0xab4181809b0a12) (w 0xbe2022c0c70476 0xb72049c1ed06ee 0xbe417a8093043e 0x31c022825d012e))) (q (q (w 0x11604d823b0a12 0x1c7422a83f90a69 0x31c181811d06e6 0x97604b825c85bb) (w 0x31c16e82ad0aba 0x11404d823b0a12 0xef41788380808b 0x4ec12e81ec85bb)) (q (w 0x64416c8710864f 0x1c7422a840b07f2 0xab4181811d06e6 0x9740f6855d0256) (w 0x31c2848045064e 0x1282022c23b0136 0xb661ac825d854a 0x126c24a81ff093d))))))) (q (q (q (q (q (q (w 0xfe41f581090096 0x14420ffc2d908aa 0x7fa181c4f701be 0x128a0ffc0c70e2e) (w 0x17d4193c7190c02 0x12821a0c5730822 0x15fc1bbc1930096 0xa4390439787ea)) (q (w 0x13dc0b083970212 0x1814349852d0a2a 0x188c0f482230256 0xef417943978312) (w 0xa542d885c70a56 0x1c5a179c25b0b32 0x183c33443eb818e 0x4a40b783a30556))) (q (q (w 0x7fc12d82f30436 0xe5c0d281b50012 0x2fc04b80c70312 0x8ec0228509016e) (w 0xb7c2fb416f8136 0xaa410982b90786 0x17423b829304de 0x17da154c2230012)) (q (w 0x79c16e837f0bce 0x2dc05f82230552 0x4a41d281868553 0x96c1378041006a) (w 0xaae02e82950526 0x47402185730cc1 0x17415580150252 0xaa431181b50012)))) (q (q (q (w 0x62405f80b702de 0x8ec0228509018e 0x19d417b40158136 0x180c11183bd02df) (w 0x1a8c29582928553 0xc11286d106f2 0x7ac0f682a9028e 0x31c0c48509002a)) (q (w 0xd0200ac0450136 0xfac16c42ab818e 0x1a2a1a0c47f05bb 0x37c24a437f8032) (w 0x424082804b0936 0x16c41788488872f 0x183c12d8669052a 0x2fc0048097024a))) (q (q (w 0xe1c0ab43a3816e 0xbcc10d8223004a 0x31c0c483a303ce 0x5405f8009008a) (w 0x9604d8509016e 0x19a414b811d081d 0x24012815780ba 0x11411d80bf016e)) (q (w 0xbd2012c09b0a12 0x16bc18b8179077a 0x84418b41798b62 0xef41cc82f5074e) (w 0x5e4334862d0a46 0x55c12d82f30436 0x7b40df81390012 0x31c0c4802503d6))))) (q (q (q (q (w 0x5409180450476 0x7a2012c09b0a12 0xaaa0abc1250dae 0x8ec04b81ff023a) (w 0x540128157034a 0x84c153825082f3 0xd941a0857100ba 0xaa422f81390012)) (q (w 0x55c0bc81bf03da 0x11400a8509004a 0x2200ac09b0476 0x142437580258b12) (w 0x26c00a81bd08a6 0x11623f82d8802b 0x13fa09cc70f023a 0x7a61ac8179853a))) (q (q (w 0xa4a0b7c22302dd 0x96c32f41ff8cc6 0x8ee23f81e88437 0x17dc10786fd0af5) (w 0x195c33a854d0d26 0x8ea107c6d30446 0x95c1274251861e 0x16ac08e82dc849f)) (q (w 0x32c228829305e2 0x14e429b82970092 0x8ec29f85f50a76 0x26c2848097061e) (w 0xaa608e85aa854f 0x14ac2f681db0591 0x180c11182f705aa 0x142400a80c704a2)))) (q (q (q (w 0x9420edc2a70136 0x540ed836902de 0x76e153809b0a12 0x7b435886df0a0d) (w 0x109c2ed81ea84a3 0xa5c197813904a2 0x5411d853f0bea 0x4e60c481db054e)) (q (w 0x109c0f680210a0d 0x4e417d82f505ee 0x62428482a703b6 0xce209cc0150136) (w 0x6cc21241db824a 0x16a42ea800884a3 0x15cc2f742a78366 0x191c06580fb020a))) (q (q (w 0x25c3508129023a 0x1b4c0f380248557 0x2fc15382aa804b 0xda401242a7816e) (w 0x14bc05b80bf054e 0x1aa40494025812e 0x3ec01f839b0be6 0x50c0048177040e)) (q (w 0x24e0f581bb03da 0x1c240c980cb0c61 0x1adc1ac84550816 0x2de0f6812b06e6) (w 0x61c07d84070749 0x4a40b58043040e 0x50c0048093016e 0x7ac0f681b30376)))))) (q (q (q (q (q (w 0x5409c8509004a 0x11da012c0c70136 0x1a8412d81770d06 0x10e284820f06d2) (w 0x14240b7809306d1 0x5404d80250086 0x5ac00440158272 0x2fc29c80cb040e)) (q (w 0xdfc0a34025812e 0x6ec36c802503da 0x5411d85090c46 0x5609c809b0312) (w 0xa4c25082f10551 0xa5c06580490096 0x14fc2fa85390a76 0xd403d4025812e))) (q (q (w 0x12402582910942 0x18c40c94035852e 0xa5c20585d7006a 0x6ec004853f07aa) (w 0x7ac138812b02a2 0x142411d802503da 0x4e404d80150246 0x9611182f6802b)) (q (w 0x5201ac1770735 0xe0c29e4015861e 0x26e11185548087 0x135a05bc19f0241) (w 0x68c2014015802a 0x12d205fc04b0ac6 0x4ac05f40c7802a 0x1284025864903da)))) (q (q (q (w 0x486063811f017f 0x13c209ac4bf0269 0x12d209cc4bb01a6 0x3220a1c0150236) (w 0x87c0e3802703aa 0x2c436a82f70dca 0x61e05683010a12 0x87c08d80270719)) (q (w 0x7b417b82b90276 0x1424058864505ea 0x9e17d8301096a 0x9c0d9c11f018d) (w 0x12d2013c121002a 0x61e0ed82fb030e 0x61c0e3c11f0969 0x9e00a8121004e))) (q (q (w 0x1194090c383075d 0x5424684af07da 0x840488506802b 0x1b5417b82f503da) (w 0x46c00a41878162 0x840a341d5804e 0x2c40a3c2f703da 0x76e17d83010a12)) (q (w 0x7b415c81510719 0x1422138c0b105ea 0x76c13882a78602 0x6240ea80bf05f6) (w 0x4d20eac027002a 0xbec0c3811b0602 0x75429b83e9017e 0x6cc01380150312))))) (q (q (q (q (w 0xa4260401589ae 0x157c09440278c02 0xf2c0ab84250012 0x24c24c40bf837a) (w 0x25c1528301023e 0x15cc29c858b0bea 0x5dc10380cb01f6 0x2a405f811b0012)) (q (w 0x5406380ad0312 0xc040b784988127 0x12c08f82d906e6 0x81c0f380cb020e) (w 0x4a4004816b0b12 0x14dc369844b07d2 0x24c128836907da 0x2b40c480a9017e))) (q (q (w 0x8ea049c015018e 0x2c428483010ac2 0x24c09186ed012e 0x11200ac0c7002a) (w 0xbec0a34093854e 0x5404980450162 0x32200ac189018e 0xbd40a8838d05b6)) (q (w 0x11405882fb03da 0x31c00a81430126 0x5626b80c7023e 0x112056c06b0cd1) (w 0x45400a81170e2e 0x61413e4015802a 0x31e0448524817f 0xf9a09ac3490be1)))) (q (q (q (w 0xd1c206414386a2 0x55e1a282b0828f 0x192a0b5c041040d 0x98416382d70422) (w 0x60e0c18128830b 0x1a7a0c3c3050919 0x128428884c50096 0xc0427741b389ae)) (q (w 0x6be00081ae837b 0x131426b871b0969 0x13420eac53707d2 0x13cc25784c30e36) (w 0x68c24e41db8a06 0x9c6216821884a3 0x9f618782a50919 0x106c0b78153041d))) (q (q (w 0x197425841538cae 0x2f408a82f70966 0xd7404b8640817b 0x129425984b10c02) (w 0x16720b7c2fb0946 0xbdc0f682150256 0x182410540b18162 0x162c17b826d012e)) (q (w 0x9f424682150026 0xd7408e836d06de 0x129425984b102de 0xb941c180bd0162) (w 0xc2c183830f05f6 0x120c22d853707d2 0x1372009c48508b2 0x6ec3754015802a))))))))) (q (q (q (q (q (q (q (q (w 0x2f60b880088163 0x168a0b7c6c308d6 0x2a40f580c3010e 0x1b0c059816f0376) (w 0x2c40b740a9802a 0x12ba054c0150152 0x4c28940b18236 0x112009c093008a)) (q (w 0x182c00486e505f6 0x13dc1b386c30026 0x11605480150126 0x2ce28481d509ed) (w 0x8ec29586650525 0xbe417d82d50122 0x11641b8821505ee 0x17c09581e7090a))) (q (q (w 0x47c28983830166 0x54022811d022e 0x4c27b40458152 0x24c37580090c16) (w 0xd9c05480150d86 0x8dc2b94013808a 0x1144193835503d2 0xf4020853707d2)) (q (w 0x1bac004805b0332 0x45c08f84d70166 0x7ac04b8013023a 0x5436180a9008a) (w 0x1b435382908027 0x1c5a022c2970d6e 0xbec2e485730236 0x24c0f3853f0b16)))) (q (q (q (w 0x6fc00480450d5e 0x2ce00a80130d86 0x2402287170a7d 0x2cc04986d50dd6) (w 0x4a2022c0150d86 0x6fc0da800902d2 0x14a429881da8127 0xd5422a844d07f2)) (q (w 0x22c04383c70b56 0x47c25580c30516 0x17c099809303d6 0x4c022811d022e) (w 0x2a600a80a90d86 0xf1417882950e3d 0x1bbc02083650ae6 0x2402d819902ea))) (q (q (w 0x24c0f580a90dd6 0x47408f805f0266 0x543618013008a 0x4c09f80148027) (w 0x560ba862a8027 0x1a6a022c2e10785 0x142202dc25704f6 0x17e17d830105ea)) (q (w 0x1b72049c3350985 0x9dc2f6408d811a 0x95c11b40a984ae 0xde416485e28167) (w 0x95419240c3800a 0x2d433641338bf2 0x5a62718518827f 0x4420b7c2250af9))))) (q (q (q (q (w 0x6fe05d81bb80e2 0x1aaa0eac06506ad 0x4bc1e941db8176 0x19430e41e780ca) (w 0x7ae032858a83d3 0x13ea0f6c0650be9 0x8842b2420b853a 0x1942c085f4841f)) (q (w 0x8ee08d80c08443 0xd5212ac1610755 0x4bc249426d80ca 0x3a433c4277893a) (w 0x11616b804484fb 0x15aa145c0990285 0x5041c042a98452 0x39400442ab8452))) (q (q (w 0x15a2074c0e904fa 0x19438f427d81c6 0xb1e03284848563 0x1062164c6f90895) (w 0x19408242d780ca 0x4260328108820b 0x41a16cc06506b1 0x1942b1410780ca)) (q (w 0xb76032831e85b7 0xc6a170c0650639 0x1941a942e580ca 0xba603282e885e7) (w 0xb9a175c06505d5 0x19419042e780ca 0xa1e0328286862f 0x14ea144c0650511)))) (q (q (q (w 0x19423a431b80ca 0xc7e0328420863b 0xf52190c0650a85 0x194241432780ca) (w 0xd0603285368673 0x184a1a2c065090d 0x19429c434780ca 0xd46032853e8693)) (q (w 0x151a13ac06504e9 0x1941da435380ca 0xd5e03286f486ab 0x10121acc0650a19) (w 0x194133436d80ca 0x7f603281fc84cf 0x7ea1bcc0650e11 0x19416941fb80ca))) (q (q (w 0x10e032804285a7 0xe5a013c065004d 0x194009437f80ca 0x19603283ce8027) (w 0x15da1c0c6b90681 0x10fc1744387825e 0x41401484b6871b 0xc2418684288053)) (q (w 0xc3602e82928613 0xe5e14c833303a9 0x108a1d1c0d1020d 0x180a040c2cd0102) (w 0x12040ea42cd857e 0xd0422882f2874b 0xfe419342f38602 0xeae00386c6874f)))))) (q (q (q (q (q (w 0xd1a1d7c1250711 0xc3c13643b582c2 0x8fc11c85ec8797 0x8fe0d1851e8473) (w 0xb5a1e7c69d0529 0xabc18b43d3855e 0x10d41fc810687ab 0x12c08343e7850e)) (q (w 0x9c01484f087d7 0xa619781d4804f 0xbac1f6c43f0681 0x100e20a832687eb) (w 0x41a202c0a70691 0x101e02b834107d2 0x752206c4610689 0x5042db42a5854a))) (q (q (w 0xc860fa8320881f 0x41c08480a30199 0xabc1248316819b 0x139427084e90493) (w 0x134c12484d4855f 0x108a124c4cb099e 0x11f403e82cb0062 0x34222826704ea)) (q (w 0xd241a083e9020e 0x7ac0f6823501a2 0xbf417f8428846b 0xbf61c6834084eb) (w 0xd1a17fc40d0721 0xb2c15a438d8356 0xd3215ac2e905d6 0x95c38142cb874e)))) (q (q (q (w 0x3e4224826085d3 0xa7418e42eb800e 0x7b431a82e6863b 0x9e21a6c2c7087a) (w 0x47c257426f84de 0xe9e180826c84f3 0x4ca063c0c70221 0x83410741338b36)) (q (w 0x103608f84a0841f 0x182208c0730171 0x19dc14844198aae 0x12ac1a842918a3a) (w 0x109635b83508843 0x109e256809909c9 0x41a216c57303d5 0xf1209cc3570272))) (q (q (w 0x9921abc2c10382 0x72c0d842658076 0x8d20d8c1e503c6 0x7d418e41cb866a) (w 0xe540c1839a846b 0xa3c10a83708307 0x156c09780490752 0x12ea18ec29703ce)) (q (w 0x1bcc27880d301aa 0x7f60b081fc81ab 0x160a06ac0d50691 0xc4417a4371800a) (w 0x1a8c32143118572 0x87e1b1821f0c4e 0xae423886910485 0xe6e2c784e88487))))) (q (q (q (q (w 0x156a218c30106a1 0x8e4109443582c2 0xaf41f742398cb2 0x114e12d8698889b) (w 0x117e34b86270425 0x11e02380bf0729 0x188205fc43f05cd 0xe5604682c30bd6)) (q (w 0x3c21a1c3430c29 0x5541c440f1803a 0x1a6c2b94155848a 0x7bc0884245865e) (w 0x180a09ec06f027a 0x1ac00482c1016a 0x1a5204dc09b00e2 0x812086c5cd021a))) (q (q (w 0x1f418b41ef81da 0xd0422280d90692 0xcbc1d2828680fb 0x3661968329048e) (w 0x91c22580290649 0x32c08383e707e6 0x5c2ac402981b2 0x7d40f140d9803a)) (q (w 0xa5402083ce862f 0xcb625e8516864b 0xe9619883330b0d 0x12ba1f3c6bd0a2d) (w 0x1c521f9c48d0242 0x1b141a4831b01a2 0x68c1c344618636 0x145a1c3c04b0a26)))) (q (q (q (w 0x19bc28b43c5878a 0xf061e0851688d7 0x442238c5d90339 0xdc428b447580c6) (w 0x9dc02786f086e3 0xaf615e8516809f 0x145a0dac1b50a2d 0xefc28b41b98372)) (q (w 0xf0e1e18516877f 0x145a1b1c3630a2d 0xec41b4447d8ada 0xef61de851686d3) (w 0x145a0e2c3b10389 0xaec28b42b98572 0xb0e16185168577 0x145a160c2c10a2d))) (q (q (w 0x11e428b41c18382 0xd9e1d8836688f3 0x145a23fc5eb0a2d 0x189428b44818c42) (w 0x12161d886368907 0x145a231c4630a2d 0x19ac28b44878c72 0x123633d85168913)) (q (w 0x145a24cc6bf0a2d 0xfec28b41d783ae 0x12ce371851687f7 0x145a25bc6e10a2d) (w 0x1bbc28b44bb8d66 0x12fe2e48516897b 0x145a260c5e50a2d 0x1a1c28b42c5858a))))))) (q (q (q (q (q (q (w 0x133e2e885168987 0x30a0a9c3b102a5 0x23428b40c38762 0x3a60748516811b) (w 0x145a26ac54f0a2d 0x4fc28b416982d2 0x138e33c8516827f 0x145a0c2c3b10309)) (q (w 0xec412444db89b6 0xec61d8846e8493 0x145a1abc3570a2d 0x110c28b421f843e) (w 0x117e22f85168887 0x145a04dc09b0a2d 0xc4428b42438486 0xd0e1a185168623))) (q (q (w 0x145a1cac3950a2d 0x11428b444d889a 0x12b411a850a808b 0x112c22082e109ca) (w 0x2ec09e423583d2 0xc112863a827b 0x15f41d885d8844b 0xb8601080f7000a)) (q (w 0xbec2bc823509f5 0xf1435182ad0ae6 0xc20b820105c2 0x9f408a813d0196) (w 0x14010814106ca 0x66c2b480f7044a 0x52209ec6db00de 0x52609e85950b4a)))) (q (q (q (w 0xac2112c50f040d 0x44c0a482250ae6 0x3cc0044149822a 0x4f60a480ef027a) (w 0xe3a0a4c2bd04c1 0xeb2112c34506ba 0xe0c33342358a82 0xb86024847284fb)) (q (w 0x13d4279870509bd 0x11060d583b4871f 0x18e09b80630335 0xf12237c04b06d9) (w 0x7643668095010a 0x224260408585c6 0x22624c83e7011a 0x1382046c3e30611))) (q (q (w 0x5cc1b4409580ca 0x1bc0a0819c83b3 0x80c0ca80c685c7 0x7642fe420381de) (w 0x42c2c941d9881e 0x2407780c68613 0x1d4009830903b2 0x7662c88110818f)) (q (w 0x5040ec82030189 0x31608a80130336 0x196a086c10d06d1 0x1bc086822b032a) (w 0x11ba062c0c7018a 0xfb417340c78346 0x6562ab830c821b 0x68e02e8557051d))))) (q (q (q (q (w 0xc6a0ecc04b0635 0x12ac17342038c0e 0x25c28482c7087a 0xab41fa422b855a) (w 0xbc404b8509042a 0xc361c384a0851f 0xab404b83010219 0xc34275410d8a12)) (q (w 0x155c20c81fe861b 0x43415c82f10116 0xeb418d86e683ff 0xe641ce86f908ca) (w 0xe414684dd052e 0x124004825b00da 0x2bc0ff808b012e 0x22146c10d05e2))) (q (q (w 0x2bc146829504b6 0xa3608682f10116 0x137404b830d09ad 0xbc400e832d03fe) (w 0x22c009828d0182 0xc0c1a441ff821a 0x36404b84d7061b 0x4c14680c103fe)) (q (w 0x16c410140d98116 0x36404b84d7090a 0x36608682ef05e2 0x7fe086808b06e9) (w 0x12d2146c58106a1 0xb941a88333011a 0x1114016828d00fa 0x25c1a0831b0692)))) (q (q (q (w 0x36403082970016 0xbc400b8295048e 0x4c0ff80c109ae 0x86c156810d0116) (w 0x18608682f101b2 0x119c08486e70469 0x75422a844f07f2 0xcac1cc832f073a)) (q (w 0x114c01b803909ba 0xa5c2e2804904ae 0x5c2ab80090bda 0x18415b85c50bda) (w 0x434178808b012e 0x22c00b800880c3 0x434178829500fb 0x124409084d0811b))) (q (q (w 0x31c13e849e81b3 0x48609782c708b2 0xc6a0eac1d90939 0x4860ea812109b2) (w 0x141437c846501b2 0xc0d1869909ba 0xbc40098097011a 0x43415e8369056e)) (q (w 0x48426e408d80c2 0x1fc0d740d9812e 0xeec2fd802d039e 0x2c18d834906aa) (w 0x11b400484e90736 0x1fe19c845b058e 0xa92090c5cb0721 0x127c07083e3066e)))))) (q (q (q (q (q (w 0xeec0d681ab0242 0xb1c23686f90896 0x12c2070c33908b6 0xd742904121861e) (w 0xb407082d90242 0x2c057831b0692 0x106c37c844b012e 0xa5c03f800906d2)) (q (w 0x25c03e80d90526 0xc64178808b055a 0x9341098231048e 0x96433e841b056e) (w 0x4c0308369011a 0xa4a005c10d057a 0xbc4005855700fa 0x4340468259056e))) (q (q (w 0x56410384c88017 0x116c1dd83910356 0xb1c19c859f08da 0x2c26384d309a2) (w 0xc8c12c867d0836 0xaf41b4808d048e 0x1840868013055a 0x2400b83ce8017)) (q (w 0x43400582f10116 0xc940ce401780c2 0x1fe192819880fb 0x7434085050295) (w 0xa5401f811901aa 0x30423d85b100ba 0x4c04b86a3003a 0x1841b4808b09ae)))) (q (q (q (w 0xbbc17884850422 0x1f200ec00b021a 0x464013407d80da 0x13741a083e906fe) (w 0x25c00180c100fa 0x2c178808b09ae 0x4c030810d003a 0x98c30c8008803b)) (q (w 0x1214108808b003a 0x43400582ef05e2 0x32c0b5401d80c2 0xc6c02482950692) (w 0xbc404b801d002e 0x6c200bc4d7021a 0x1364025805504ee 0x7dc01585a509ba))) (q (q (w 0xc9c1a4831b082a 0x14141de8208803b 0x9e001806d0072 0x9e013816b0529) (w 0x7401380370b71 0xae426b8097032a 0x4c08682f1002e 0x9e04b8202803b)) (q (w 0x1241bf807f09b9 0x155c1a0831b07d2 0x25c00e80270572 0x5c26b80610016) (w 0xf3a00bc10d05e2 0xbc404b831b0092 0x5c26b80610016 0x22c2b7400b821a))))) (q (q (q (q (w 0x2a00bc00b0176 0xf441f9401d82fa 0x14a41b283c1078e 0x9e37c8465058e) (w 0x16d4097809305c9 0x111401381a503ca 0x9e16383e50682 0x139425c83350549)) (q (w 0x114401380398926 0x9e0cc834109ba 0x9c2a882970859 0x1ac02081170226) (w 0x4c1568097003a 0xbbc1788485048e 0x76005822b002e 0x84408b85b108f5))) (q (q (w 0xbc40058017003a 0x96c0be40178456 0x454005822b002e 0x43c14a40178016) (w 0x2e0058017051e 0x5e00980030475 0xd64193804f0d49 0x9e04e8316803b)) (q (w 0x92027c2c304c1 0x1a2a012c5f70016 0x1b6c044406180e6 0x146c2bd407d86c6) (w 0x6d4327407f804a 0x70a046c363024a 0x136c04681830276 0x374083408d86c6)))) (q (q (q (w 0x1a6c07e405380a6 0x47c25440938656 0x95c23c40c1892e 0x3661e584a481ab) (w 0xb62070c08105cd 0x107c28440fd84ba 0x1ad2086c2150446 0x1232087c21308be)) (q (w 0x4660018229043e 0x7b41a883350415 0xb0412184828243 0x23209dc363000e) (w 0x512046c1c3075e 0x5d4046846b024a 0x43c106834b04e6 0x241b184bb0572))) (q (q (w 0xbd2046c1190276 0x43e22f810f0572 0x2413980350119 0x46409d810f06c6) (w 0x2402084870026 0x43c1a581190276 0x25c2a9403586c6 0xa7c0c3408d8a12)) (q (w 0xe92087c421084a 0xa6c029812587ae 0xd041a881ed07d2 0x130c01f82068277) (w 0xb241d3403f82ee 0xbf41418350828b 0x9e09780268297 0x1372074c0e909b9)))))))) (q (q (q (q (q (q (q (w 0x1c00b416b8286 0x5d60098308802f 0x180a062c13d0189 0x8da0bec0250762) (w 0xeac11b418384b2 0x124a036c25900da 0x9740f54195854a 0xcbc0c1805d033b)) (q (w 0x16ba02ec2590656 0x135402281c3024e 0x19c41ec83670522 0x96400382e90732) (w 0x3ec01b803d0026 0x110424a403d80ba 0x41c1f584d9093e 0x11626e834107d2))) (q (q (w 0xfa405384d9020d 0x224284834108c2 0x3ac0658013008a 0xf41b2805d01f6) (w 0x1ea022c06d09ba 0x155c0d1822f047a 0xc04484bb0576 0xcc01b8259000e)) (q (w 0x3ec01e8365008a 0x92a001c01300ba 0x17a417f842f073e 0x13a437b84df07c6) (w 0x116c05380a10736 0x4c27540338672 0xe14138835280f7 0x13cc1c7812f07c6)))) (q (q (q (w 0x47c25840eb8882 0x1ec04f809901d6 0x1164083800d0066 0xd04163834907d2) (w 0xc6413f80450006 0x1b426e80cb0056 0x4c02e80fb007a 0x85c00682b48007)) (q (w 0x14241ef81a7086e 0x6a40c0843f0342 0x79c1ac8089039a 0x11041a381fd0682) (w 0x13442648161025e 0xd9418c84c709a6 0x4c015803d0006 0x3ec065806d09ba))) (q (q (w 0x135a001c05d01ea 0x13aa015c05d01ea 0x142401580cb080a 0xdc12c800308ee) (w 0x22001c01300ba 0xca2015c0030c9a 0xd5c0444033857a 0x10c31f859c806f)) (q (w 0x10e2188508807b 0xecc05f4045853e 0x274190831f0682 0x185c015405d83ea) (w 0xa614e80288057 0x492036c32f03d5 0xfa42288053026a 0xa1c13481ea813b))))) (q (q (q (q (w 0x2fe1a084330532 0xf5c09d83070b0d 0x14e1a083e900a6 0x1372075c57303d9) (w 0x57c2dd40f587e2 0xf6c21540fb82b6 0xf404b81e2824b 0x2ac1b8403d825e)) (q (w 0xbdc17682f88157 0xd2431982d68277 0x60605785e282bf 0xbd20c1c0cb0699) (w 0x7920d1c2bf016a 0xa5c1a841a98d9e 0x53c0a6818c835b 0x59e0b384dc831b))) (q (q (w 0x13720a5c14b0635 0x1a5426e41af8b7a 0x70e36d84dc836b 0x44016826b01c1) (w 0xc6c0f6843f0466 0xd441a082fd0692 0x4c41f083fe8023 0x4c6150835081c3)) (q (w 0xaba04ac5850129 0x29c27541cd87fa 0xd841f18456839f 0x6660cc84dc83ab) (w 0x7660f5828105b9 0xe5c26f813500a5 0x13aa029c34108a2 0x41c1a481d9013a)))) (q (q (q (w 0x142204ec34107d2 0xd604b80a7006a 0xca09ac40102c9 0x7b41a4832f0196) (w 0x766260850882cb 0xc040c1c1830691 0x60a0ffc0a703fb 0x7fc2844183814e)) (q (w 0x82637f83de8407 0xd0422280df0139 0x11602284a0813b 0x76604b80a703b1) (w 0xc442ab85970425 0x127404c8527095e 0xaa105c09709ce 0xa74276402b852e))) (q (q (w 0x3860a680e0841b 0x4c04ec09d0a21 0x14c276414d89fe 0x4c186814d09e2) (w 0x53608f84a680a7 0xfa41c68689020d 0x161a108c4dd0682 0xa2437f829b0792)) (q (w 0xbdc15682150772 0x11b41a0843305ea 0xf241dc4213858e 0xa6c34780810852) (w 0x84c17d835103da 0x84406d8103017e 0x11b40d580a3012e 0xb4419d4081858e)))))) (q (q (q (q (q (w 0x1a3c22380650c3e 0x15c20380bf0746 0xd0422583e90102 0x13dc05183190df2) (w 0x20602980a70a12 0xf9402481a909b9 0x6ac163831b0286 0x78c0fa814c817f)) (q (w 0x137424a819b0256 0x50c1f28049009a 0x20405f82c70636 0xbec032404d89fe) (w 0x1340298097097e 0x20627f80a70a12 0x130403e801704c1 0x52a03ec013057a))) (q (q (w 0x131403e85090602 0x4041a480cb01a2 0xcc0de407d80a6 0x7ac1a880cb065e) (w 0x14c03e820d0692 0x1f6040804d02d6 0x177c17d833d02d1 0x142415e81650066)) (q (w 0xd24065840903fa 0x134040807d0202 0x3840f2404d80a6 0x14e0d581e101ae) (w 0x109a026c04d00f5 0x12400982cb0236 0x108a03ec0970aa6 0x125406e83310546)))) (q (q (q (w 0x27c033807d09e2 0xd440f6826b0146 0xd041f481070272 0xbec04b85530092) (w 0x1340538509004a 0x19c08e807680cf 0xd0400383e90272 0x124080817d0186)) (q (w 0x25c05385090aa6 0x48c0734007809a 0x2a403f809304de 0x95c2f682390712) (w 0x641b485dd043a 0xc16680090036 0x941118553000e 0x40404b80a70a12))) (q (q (w 0x6b41494007809a 0x66012822305f6 0x6428483010021 0x1c026831b0092) (w 0xc6c1708350800f 0x1c03d4011821a 0x1341808010800f 0x66284807b014e)) (q (w 0x18400d825509b9 0xb04123803b0012 0x154c30185150af6 0x116c04b8035052e) (w 0x1c19c801106a2 0x6401282fb00f6 0x117a003c4f7009a 0x4bc2894019862a))))) (q (q (q (q (w 0x6ac22081f30037 0xb1c1f2816109d6 0x4c00383270816 0x69c0f240358a2a) (w 0x10d409781a1033e 0xf9428a80db0a26 0x29c193840b058e 0xfa41a7805507fa)) (q (w 0x69a01dc4dd0682 0x1ea026c1a1033e 0xd404485090076 0x1c009836509ba) (w 0x5840268358806b 0x41c05181dd00a2 0xfa41818349076a 0x137428a807b0682))) (q (q (w 0x2c42d34035806a 0xaca01dc0070202 0x19e1dd83b7059e 0x1a3c21d803b06ba) (w 0x11b405380a30132 0x6ac06b80df058e 0xe840ae82248077 0x14c1ae83b703a6)) (q (w 0x7840f2800f07c2 0xf940c4803b0636 0x35c06d82c708da 0xa9c1a6400f8356) (w 0x22428480cb014e 0x14541b28013001e 0xc0c003807b006a 0xd61ae8512801f)))) (q (q (q (w 0x58c000843900ce 0xc6404481ab071a 0x1424163846d0026 0x12d40e585748003) (w 0x41a480990a22 0xff41a4809f0146 0xfa428a8365001e 0x6003807b0682)) (q (w 0x1adc007c71706a1 0x131408d811d0077 0x32c356825701a2 0x1444000800706ce) (w 0x2ac004405381be 0xcbc19f82b1041e 0x130401984c5002e 0x1c101810101aa))) (q (q (w 0x14c06880cb0606 0x5e00984eb0002 0x27c017817f0269 0x13ac00681fb071a) (w 0xd241a083e9020e 0x41c58189002e 0x11c4116400d8026 0xcbc26a854b0726)) (q (w 0xaf425f82fb03da 0x73c284402f8112 0x25c0838049005e 0x341a0834907d2) (w 0x400b80070026 0x541608008805f 0xb4c27f805f00c2 0x2742898349012e))))))) (q (q (q (q (q (q (w 0xd2401780a70a12 0x1c0098001001a 0x792006c07b002e 0x16ea00ac1430de2) (w 0x170c0ad814f03e2 0xd7c09781e706da 0x1a3c22b843b00ce 0xe2c06d80d70206)) (q (w 0x29c051831908da 0x41b3824f002a 0x137416383e50356 0x5e0098007001a) (w 0x5c20383eb0181 0x4c12780150132 0xd041f484dd0002 0xd9c00682c707ca))) (q (q (w 0x109a00bc1ab000e 0x31c0f2849b023e 0x4c06f85330b6a 0x1c16383e509ba) (w 0x4b407d402f8356 0x28c0c585c303a2 0x41c0fd838d013e 0x6ac00b802f0692)) (q (w 0xf941a083e909ba 0x156a00bc00d058e 0x13f4017c1f9009a 0x12402a80b3002a) (w 0x36c0ec831b0286 0x102c16383e50196 0xc4c2544015864e 0x7b4197854b04a6)))) (q (q (q (w 0x142425f82bd05f6 0xd241fe80970132 0xd041f48015080e 0x77c0f88208802b) (w 0xdb40fc815b0342 0xf9408180a303ce 0x1c2da8533058e 0xba019c0df0026)) (q (w 0xcc18d81e500aa 0x37c06d85330b6a 0x102c16383e50026 0xdba017c007064e) (w 0x116427e86f10706 0x11a2019c407058e 0xcc105813b025e 0x124028850903aa))) (q (q (w 0xff404b809f0146 0xbc1f58349020e 0xe2c0098017002a 0xd041f484dd0002) (w 0x1c00682c708b2 0x1e18581308003 0x627b800100f5 0x28c04f81250431)) (q (w 0x1540d8400d814e 0x414084802d025e 0xb6a00ac3f9082a 0x19200bc4a1054e) (w 0x135a016c4ff0602 0x114400b40018002 0x15cc0ce40178682 0xbec0128520805f))))) (q (q (q (q (w 0x68c0b780088067 0xbec07e404d8006 0x1361a08451009a 0xbc026825d0841) (w 0x40898117022a 0x45c08a803a805f 0x601780010077 0xd44197802b0ae5)) (q (w 0xae1a0845104da 0xbe212810f09f1 0xeec15686e905fd 0x12aa026c2c708da) (w 0xc1402e40338066 0x1560b984dc80a7 0x137202ec07309b9 0x1bc26e405f8282))) (q (q (w 0x1960cb84dc80c3 0x1372033c18902f5 0x1d426e406f82e2 0x1d609b84dc80e7) (w 0x137203bc1890c9d 0x18ec26e407b8cfe 0x1fe34084dc80fb 0x1372040c1890a09)) (q (w 0x97c26e4089882e 0x2762ca84dc8127 0x1372051c6c909b9 0x164c26e40a98172) (w 0x2e615584dc8163 0x137205fc2a909b9 0x104426e40c387ee 0x3462e084dc818f)))) (q (q (q (w 0x137206ac5a509b9 0x11d426e40d78d82 0x2f605e84dc81b7 0x137206ec37b09b9) (w 0xb8c26e406380c6 0x38609e84dc81bf 0x1372073c17509b9 0x1a426e40c5818a)) (q (w 0x136c0a8807680d3 0xf1203bc36302aa 0x26c01240fb8586 0x3f636583ce8137) (w 0x2038c0710d19 0x70c000410183ee 0xa1406683368207 0xd402640cd8c3e))) (q (q (w 0x3b40f781a5006b 0x174004404d8002 0x91c10a82950b9e 0x15141ae82ff0c52) (w 0x40378159068a 0x60c26b40ed8a26 0x3b4284830109d6 0x33426b40ed8a2a)) (q (w 0x13fc17f862909d6 0xfe437c844b06ba 0x1c1a28545064e 0x145402684c50a26) (w 0x192003c0ed02b2 0x1514289827d0256 0x40c0038515068a 0x1360db8000800f)))))) (q (q (q (q (q (w 0x2032c1b90001 0x5dc00040cd82da 0x15602a800081db 0x2086c47d0001) (w 0x3dc00040f981f2 0x3ce079800081ef 0x2087c2010001 0x3bc00040e381c6)) (q (w 0x396072800081df 0x2091c2070001 0x59c0004125840a 0x1be03780008257) (w 0x2096c1c10001 0x112400041318b22 0x4de2448000826b 0x203dc07b0001))) (q (q (w 0x194c000407f80fe 0x24e04980008273 0x2067c0cf0001 0x2c4000413b899e) (w 0x3a607480008163 0x209ec4e30001 0x16fc0004141836a 0x52e31780008287)) (q (w 0x20a6c2eb0001 0x354000414f8886 0x2f605e800081ab 0x20a8c3fb0001) (w 0x39c00040e181c2 0x316062800081cf 0x2034c0690001 0x1634000415b8b9e)))) (q (q (q (w 0x601f800082bb 0x66200ac1010029 0x43407d403f8092 0x53c09480c7017a) (w 0x135a063c06f0256 0x142427580fb87fa 0x31c065810f07ce 0x40c1b2832707f2)) (q (w 0x43c0a440c7800e 0x7fc26b410187ce 0x1bc0808509012a 0x40c00380c706ca) (w 0xdc1a18008818f 0x1740cc4037857a 0xcbc09d80030012 0x112c01b8509074e))) (q (q (w 0x1c08183650df2 0x4ca080c003018e 0xaf401b83cd08c6 0xd9409dc1d7096e) (w 0x3ea003c0070206 0x2541fc81230196 0x4040038509064e 0x13fa003c013018e)) (q (w 0x841e74045808a 0x972010c05d01ae 0x46c38b8351023a 0xa942068716812b) (w 0x112c04a857303da 0x24a003c0070df2 0xf5428040958826 0x14241a08349088a))))) (q (q (q (q (w 0x99c13a82da818f 0x284052805907c6 0x41408380310a02 0xc9c1fc8509018e) (w 0x24a018c6f90896 0x1661b3809500fe 0xd3203fc0f70281 0x27404b80f70df6)) (q (w 0x1c07080f70a12 0x112c06d81468127 0x9840c286f90116 0x1a407b85090126) (w 0x1a600380e100fe 0x16602a80c300b1 0x1cc06a802101f9 0x1c070806900b2))) (q (q (w 0xb601685088043 0x86003802101c2 0x57405880610011 0xb0c180834d012e) (w 0x384284847f0902 0x1c07b814106ca 0x3bc04440598042 0x1a600380550282)) (q (w 0x141b2810f0589 0x1cc07e801f013a 0x354061807d01c2 0x1c010805900d2) (w 0x4a2003c0070076 0x109a00fc14f0152 0xd041f481090702 0x2f406881288043)))) (q (q (q (w 0x28c1c440598256 0x174149837d0482 0x135a02ec05f044e 0x1d406e8049069e) (w 0x6bc05e804d0252 0x54c284812b024a 0xd041f48369000e 0x2f2034c4eb00aa)) (q (w 0xda4003807d835e 0x474262407f80aa 0x1e408f80210113 0x135c03a83dd0092) (w 0x24402682610252 0x154034807f000a 0x1c092806f0256 0xef41f78042800b))) (q (w 0x6bc00f80590d6e 0x434032812d01ea 0x1bc0958007000a 0x135a002c123024a) (w 0x2f407c827f0062 0xda4003815300ba 0x7e00280cb00aa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,129208119550066),(1,14698537099),(2,100066162589742),(3,1884206),(5,14161666199),(6,23576710133417695275835402),(7,1245264),(8,8523328055558881402902),(9,183),(10,130870426294833415283007510),(11,1753232),(12,1058472920589451378),(13,126447528566823),(14,69520835506133846121111594),(15,7637771795666784116782),(18,127008090284239),(19,11437445244293988343833),(20,986403772416909326),(21,129206509076568),(22,1753294),(23,963883580156674135),(25,113809654857817),(26,69521314995363034043924522),(27,8338914727844826398834),(28,12987489712676319395894),(29,1687711),(30,108210298805165559550238767),(31,11408883727),(34,14362984592),(35,1058470168789909645),(39,70730241049186287003713650),(41,63227757518873),(42,15771983918),(45,1058470171944542355),(47,127004801294382),(48,87420772081710),(49,1040424433326628910),(51,1053936882281431087),(54,1810512),(56,118211392823431),(57,113810124955694),(58,127004935774254),(59,8671010146222164820015),(61,1022411133187842094),(62,1040455770213335086),(64,69823804979453883109654575),(66,1103506163989913714),(68,1187868),(70,1040445322906222615),(77,8523364152535822884978),(81,128104447197230),(85,8486470661086244921458),(86,1058460275534192779),(89,1058466322848104590),(91,1819482840048721960),(92,1040455773166034990),(94,94018043166766),(95,1044962121572474926),(96,113254932348944),(98,127004264259630),(102,15772000427),(103,129207314825355),(108,1585353940454309918),(111,1040424983082360878),(112,14429708334),(113,10671595675),(114,10537361555),(115,117658415620142),(116,86320656302126),(117,14631010392),(118,15771984011),(119,10671579283),(120,127008760848519),(121,10671579275),(122,127007485648942),(123,14698143899),(124,14698111123),(130,157232243359766),(131,157232243359758),(133,963870386486960267),(134,98415552807026),(140,1058472920454586482),(144,119860592574493),(145,1392794),(146,1458330),(149,11611234350),(152,10671579270),(153,1053963273782313099),(154,1728659),(155,120410080436338),(156,14698234015),(157,8634094160422809026674),(158,84671657459826),(159,972895727683526770),(161,120960977617055),(162,753751),(164,70730241089747271422132338),(165,120960977551519),(166,128657558978707),(167,12147966066),(168,10335969394),(169,1040455773166624883),(170,1908873),(171,517963988081041437),(173,120410953302163),(175,7969961764346052993050),(188,1687633),(192,968389382498361479),(195,684626314170916880),(198,1360118426701742121),(202,1585367134056972342),(206,1179740),(215,127008760717358),(217,10552519481752519049263),(221,932332544376094855),(223,968387730009702535),(226,819754100241612915),(227,1187864),(230,57494912166266088324436146942078345242),(237,968372336846889098),(243,463901001343385614),(244,193527872159836),(245,753744),(246,753752),(249,6288294709540321106910483858055195),(272,119856968728666),(287,1360112928807968785),(290,111061144592477),(292,7018293144695921463842028973703194),(296,1035907085977919535),(306,1053962173398212751),(315,8486322008206566809616),(316,126453568815128),(317,129207784677578),(318,1612351895698726950),(324,1504246261309030414),(325,355814610286403609),(338,23623073809),(349,120410819158130),(350,120410953375858),(355,420),(366,1558296054712582170),(377,6174728272),(393,119311441690777),(397,2080555022),(398,7261850416460390495037289012781098),(403,432),(416,428),(418,424),(420,2080587798),(423,1288077325875011598),(424,720976),(425,517972787932479526),(428,26391433527334),(433,129208120270962),(435,15436898419),(436,15705333875),(441,927828394320977935),(443,11142481964708252663839),(444,130872049792955087795208206),(458,124259511984242),(479,134155586912370),(480,134155586650226),(481,134154512908402),(489,517964540790104090),(494,11141234734),(498,3449143),(499,1017933926738837618),(500,3514655),(501,1288055334031802385),(508,3547423),(510,1288077325875011610),(513,311),(515,43433863667738),(517,3547439),(521,129207784136843),(526,13208332681418425950255),(534,14631010384),(537,3514703),(546,3514715),(550,986406525491798130),(552,3514721),(556,3449191),(566,3449203),(581,1040449725516660871),(593,85772108242972),(597,14362542169),(601,986407080079450226),(606,986406527370879090),(608,986406526230118514),(674,3481959),(691,23623041103),(697,14631010397),(703,3481903),(704,119856968712281),(720,116560246309013),(725,115459191160925),(726,977394931881607310),(729,932332543839166602),(751,120410617782426),(752,986406526565638286),(755,15638143144),(769,1040449725517127830),(776,932332544376094859),(825,1040449725315375251),(834,66196621656182437750923407),(837,968387729405624455),(853,98416425255046),(859,13825605713),(861,86871619870750),(883,711647909250457630),(892,413),(896,1823983689688825871),(898,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xda400380f900f9 0x482010c055000a 0x23c26282f505f6 0x2f404380e50063) (w 0xda400280070172 0x10e0108055003e 0x10c28481cd0491 0xd041f484450042)) (q (w 0x15400280cb003e 0x14242b98144803f 0x2f407480f90ce6 0x1c00f800501ea) (w 0x2fc05185e68043 0x8a021c4b3089a 0xfa404b81070092 0x2f2011c3410692))) (q (q (w 0x10e00380f90086 0x8a40aa802309ad 0xc2011c05f017e 0x8c05e80e9010e) (w 0x1c00280cb0086 0x84016801f0042 0x32c01f8106803f 0xd041f4801f000a)) (q (w 0x57a002c01309ae 0x1200fc2fb01a6 0x91417940218226 0x1adc05e804f04ca) (w 0x1d41ee806100e6 0x4ac062812900c6 0x39c284800700aa 0x48c010800501c2)))) (q (q (q (w 0x84062814e8043 0x6ba010c005000e 0x2406f806100f6 0x1c01080f301de) (w 0xcd42c04005800a 0x1e0f583510946 0x64c373823f04ed 0xd142bf8373003a)) (q (w 0x860e28124803b 0x135c275801b06ed 0x882011c3450afe 0x13142b980d902ae) (w 0x47c1a08451023a 0xb72018c36700b6 0x884123801b03e6 0xcbc13d84d7032a))) (q (q (w 0x114422280ff0236 0xf941a2857f0682 0x6cc09281a5058e 0x20c1a083e906ce) (w 0x16c0188047024a 0xc60ac8367019a 0x144201ac0350a29 0x474262803502ae)) (q (w 0x8c0ac8125034a 0x14010803109ae 0x5e4007402182b2 0x840ac801d023e) (w 0x2da007c123000a 0x79c1ac818d0e02 0x27c09783450afe 0xf9409781df03ca))))) (q (q (q (q (w 0x135c0e48513058e 0x48c0928159034a 0x3e2758005001e 0x761a2857f031d) (w 0xfac04c82790939 0xbec0154021820a 0x24072808f05ea 0xd9c20980490d16)) (q (w 0xff404c85090182 0xfac1a48097080e 0x32c1a083e9020e 0x135c2758005001e) (w 0xd041f480208047 0x32010c0cb000a 0x127c3828353070a 0x9f4258400d825e))) (q (q (w 0xd142a2800d023e 0xd2404c83eb080e 0xd041f4810700a2 0x8c010812f0196) (w 0x13ac26b8005001e 0xd241fe808c801b 0x22007c32707f2 0x13fa010c12301da)) (q (w 0xbec1a084510ace 0x10cc14e82888047 0x69409240318682 0x85401884fe806b) (w 0xc6c04b802305ee 0x135c18d80a70a12 0x1402b84fe8047 0xeea011c4d70046)))) (q (q (q (w 0x54c156835b006a 0x25c28480cb0c06 0xfa418d834f020e 0xc6163846d0682) (w 0x2cc28880d30111 0x12c00784a10196 0x3e00280310092 0x12c2508053038d)) (q (w 0xda40a98509069e 0x141a083e9001e 0x13ac26b800d0046 0x49c033400d8026) (w 0x3e0928123038a 0x492011c6850bc1 0x32018c0030d56 0x1adc21640358076))) (q (q (w 0x180c04881248077 0x10e12b815a807f 0x7401c81e704a1 0x48c1a0815908a2) (w 0x45c024803f0086 0x8408980b50222 0xd40df8013000a 0x8c004401d801a)) (q (w 0x860df80030062 0xd640f5831d04a1 0xe402081590036 0x44c00481230ae6) (w 0xc9c205834108a2 0x4c00282c708b2 0x8401a800d022e 0x4c00283690102)))))) (q (q (q (q (q (w 0x3401a81bf003a 0x7ac1d487048047 0xe400d819104a2 0xc9c205834108a2) (w 0x1242b982c708b2 0x8c08980b50222 0x14540408021022e 0x140df801d06d2)) (q (w 0x6e01a8013001a 0xd403881310019 0xaa00dc00d0036 0xd400d81150956) (w 0x184200ec00d0226 0x12010c0130216 0x84009801d001e 0x3e00680350036))) (q (q (w 0x112c0f682a5030d 0x4d42d585090df2 0x45400d81170226 0x1442007c00d001e) (w 0x3dc071857307a6 0x6c284800f0196 0x2ec004400d801a 0xaf40a884c1019e)) (q (w 0x12f40a4400f81ee 0x12d200dc0f70272 0x4dc2d9401d8132 0x3407b82570166) (w 0x9e20180268047 0x134427e80570051 0xa2c25a4029800a 0x4c27584ff000a)))) (q (q (q (w 0x112c35d85668057 0xae01584cb0df2 0xdac01980990021 0x13ac26b84b50056) (w 0x7400a40118026 0x3400283270a26 0xf426640158022 0x9c0fa83e508b2)) (q (w 0x5425284d1058e 0x4c2758011000a 0x5601080228023 0x2200ec1170075) (w 0xbec14b813f015a 0x3c08981ed000e 0x74006801100e2 0x34089800f0ae6))) (q (q (w 0x45c01740078022 0x54007c0110a12 0x12ac075801101ee 0x1e0088113000e) (w 0x44c2b981170339 0x6c2b981e8802b 0x1be422580110226 0x45c2d6401b801a)) (q (w 0xb7c1e181db00d6 0x88c04d82d505f2 0x34008801b004a 0xd9409d80148037) (w 0x44009800d0036 0x6ec09e4007800e 0x3dc007800b04b2 0xcbc2b981430296))))) (q (q (q (q (w 0x44c00384ab03da 0x432003c00d0022 0xaf41f38119019e 0x22005c00d06c6) (w 0x3415e80cf0966 0x46057848a801f 0x126c247801f03d9 0x47c00340158922)) (q (w 0xefc15d85a08037 0x46c06480850782 0x1dc0788007001a 0x2c1ca80090032) (w 0x4c00283630002 0x1b40994001801a 0x1c15e80110012 0x6c35b8001029a))) (q (q (w 0x600d8045001a 0x8541bc845d0839 0x2bc2ef82f90196 0x24097831306b6) (w 0x33c014800f006e 0x3427582bd0156 0x1400d8373000e 0x6c02280130002)) (q (w 0xd9409d802c800b 0x4c002800d0002 0x1c08d842c8003 0x454000801b0d6e) (w 0x3e40044001800e 0xaf40c0800d027a 0x5c0018007001a 0xa92000c01b0002)))) (q (w 0x6c1a0801508a2 0x6c00b80010ae6 0x1c08a80070236 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u56 := (R (R (R Z4164 u62 62) u120 120) u126 126)
  have u60 := (R (R (R Z4167 u62 62) u124 124) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1490,Z3524,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z424 1),Z1962,Z3881,(R u1 Z424 1)⟩,⟨Z724,(R u60 (R u48 Z2229 48) 60),Z4114,Z724⟩,⟨(R u18 Z1087 18),(R (R Z2646 u119 119) u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1781,Z3620,(R u65 Z130 65)⟩,⟨Z525,(R u56 (R u48 Z2028 48) 56),(R (R Z3917 u62 62) u126 126),Z525⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2302 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u56 Z1189 56),(R u56 Z2757 56),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1837 98),Z3733,(R u65 Z239 65)⟩,⟨Z559,Z2106,Z3951,Z559⟩,⟨Z962,(R (R Z2376 u112 112) u126 126),Z962,Z962⟩,⟨Z1280,(R (R Z2960 u123 123) u125 125),Z1280,Z1280⟩⟩,⟨⟨Z333,(R Z1901 u97 97),Z3806,Z333⟩,⟨Z643,(R u98 Z2160 98),Z4038,Z643⟩,⟨Z1038,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1038,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),Z3325,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1499 u95 95) u125 125),Z3540,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R Z1983 u55 55),Z3885,(R u65 Z446 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R u48 Z2236 48),(R (R Z4123 u62 62) u126 126),(R (R Z749 u16 16) u31 31)⟩,⟨Z1129,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1129,Z1129⟩⟩,⟨⟨(R Z191 u66 66),Z1792,Z3641,(R Z191 u66 66)⟩,⟨Z541,Z2044,Z3928,Z541⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2325 u111 111) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1247,(R u56 Z2878 56),Z1247,Z1247⟩⟩,⟨⟨Z300,Z1866,Z3756,Z300⟩,⟨(R Z615 u92 92),(R Z2115 u97 97),Z3965,(R Z615 u92 92)⟩,⟨(R Z967 u81 81),(R u63 (R u48 Z2390 48) 63),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1288,(R u60 Z2968 60),Z1288,Z1288⟩⟩,⟨⟨Z340,(R u34 Z1910 34),Z3830,Z340⟩,⟨Z652,(R Z2195 u59 59),Z4045,Z652⟩,⟨Z1052,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1052,Z1052⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3337,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1739 98),Z3575,(R u1 Z101 1)⟩,⟨(R u65 Z452 65),(R (R Z2008 u111 111) u119 119),Z3897,(R u65 Z452 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2253,(R (R Z4132 u62 62) u126 126),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1799,Z3680,(R u1 Z207 1)⟩,⟨Z548,Z2083,Z3935,Z548⟩,⟨(R Z940 u17 17),(R u48 Z2330 48),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1260 u17 17),Z2912,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z314,Z1882,Z3762,Z314⟩,⟨Z621,(R u34 Z2128 34),Z3975,Z621⟩,⟨(R u82 Z999 82),(R u63 Z2402 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u18 Z1299 18),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z344,(R u98 Z1936 98),Z3854,Z344⟩,⟨Z657,Z2211,Z4055,Z657⟩,⟨Z1063,(R (R Z2619 u55 55) u59 59),Z1063,Z1063⟩,⟨(R u60 Z1398 60),Z3445,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1768 u33 33),Z3591,(R u65 Z126 65)⟩,⟨Z518,(R u48 Z2013 48),Z3907,Z518⟩,⟨(R u80 Z814 80),Z2276,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1827 98),Z3703,(R u65 Z232 65)⟩,⟨Z555,Z2093,Z3944,Z555⟩,⟨Z951,(R u48 Z2344 48),Z951,Z951⟩,⟨Z1268,(R (R Z2935 u59 59) u61 61),Z1268,Z1268⟩⟩,⟨⟨Z323,Z1893,Z3787,Z323⟩,⟨Z631,(R u98 Z2151 98),Z4017,Z631⟩,⟨Z1023,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z1023,Z1023⟩,⟨(R u82 Z1334 82),Z3318,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z348,(R u98 Z1943 98),Z3866,Z348⟩,⟨Z663,(R (R Z2222 u111 111) u123 123),Z4103,Z663⟩,⟨(R Z1070 u81 81),(R (R Z2641 u119 119) u123 123),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1464,Z3467,Z1464,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3536,(R u65 Z24 65)⟩,⟨(R u65 Z440 65),Z1965,Z3882,(R u65 Z440 65)⟩,⟨Z735,(R u48 Z2230 48),Z4118,Z735⟩,⟨(R u82 Z1109 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z139,Z1789,Z3632,Z139⟩,⟨Z529,(R u48 Z2029 48),Z3918,Z529⟩,⟨(R u82 Z906 82),Z2320,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u56 Z1192 56),Z2789,(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z276,(R u98 Z1839 98),Z3735,Z276⟩,⟨Z560,Z2109,Z3955,Z560⟩,⟨Z963,(R (R Z2381 u112 112) u126 126),Z963,Z963⟩,⟨(R Z1282 u81 81),(R (R Z2961 u123 123) u125 125),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z334,(R Z1903 u97 97),Z3823,Z334⟩,⟨Z647,(R u98 Z2163 98),Z4039,Z647⟩,⟨Z1043,Z2525,Z1043,Z1043⟩,⟨(R (R Z1366 u31 31) u59 59),Z3327,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3543,Z88⟩,⟨(R u65 Z447 65),Z1997,Z3886,(R u65 Z447 65)⟩,⟨(R u80 Z751 80),(R u60 (R u48 Z2240 48) 60),Z4127,(R u80 Z751 80)⟩,⟨Z1141,Z2700,Z1141,Z1141⟩⟩,⟨⟨Z194,(R Z1794 u97 97),Z3644,Z194⟩,⟨Z542,(R (R Z2063 u112 112) u120 120),Z3929,Z542⟩,⟨Z917,(R (R Z2326 u111 111) u125 125),Z917,Z917⟩,⟨Z1248,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1248,Z1248⟩⟩,⟨⟨Z308,(R Z1874 u33 33),Z3758,Z308⟩,⟨Z618,(R u34 Z2119 34),Z3969,Z618⟩,⟨(R Z969 u81 81),(R u63 (R u48 Z2392 48) 63),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u18 Z1290 18),(R (R Z2990 u50 50) u62 62),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z341,(R u34 Z1916 34),Z3835,Z341⟩,⟨Z653,(R Z2196 u59 59),(R (R Z4049 u62 62) u126 126),Z653⟩,⟨Z1057,Z2594,Z1057,Z1057⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3339,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3577,(R u1 Z104 1)⟩,⟨(R Z509 u66 66),(R (R Z2009 u111 111) u119 119),Z3901,(R Z509 u66 66)⟩,⟨(R u96 (R u80 Z806 80) 96),Z2258,(R (R Z4157 u62 62) u126 126),(R u96 (R u80 Z806 80) 96)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2745,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1800 34),Z3686,(R u65 Z225 65)⟩,⟨Z550,(R Z2086 u33 33),Z3937,Z550⟩,⟨Z948,(R u48 Z2331 48),Z948,Z948⟩,⟨Z1262,Z2922,Z1262,Z1262⟩⟩,⟨⟨Z315,Z1886,Z3763,Z315⟩,⟨Z622,(R u34 Z2134 34),Z3976,Z622⟩,⟨(R u82 Z1000 82),(R u48 (R Z2457 u16 16) 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1303 18),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z345,(R u98 Z1937 98),Z3858,Z345⟩,⟨Z658,(R (R Z2217 u111 111) u123 123),Z4059,Z658⟩,⟨Z1064,(R (R Z2620 u55 55) u59 59),Z1064,Z1064⟩,⟨(R u60 Z1403 60),Z3460,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1777,Z3594,(R u65 Z127 65)⟩,⟨Z519,(R u48 Z2016 48),Z3908,Z519⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2297 u61 61),(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1828 98),Z3706,(R u65 Z233 65)⟩,⟨Z556,Z2096,Z3945,Z556⟩,⟨Z952,(R Z2354 u62 62),Z952,Z952⟩,⟨Z1273,(R (R Z2938 u59 59) u61 61),Z1273,Z1273⟩⟩,⟨⟨Z329,Z1894,Z3789,Z329⟩,⟨Z632,(R u98 Z2152 98),Z4024,Z632⟩,⟨Z1025,Z2488,Z1025,Z1025⟩,⟨Z1341,Z3319,Z1341,Z1341⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z1948 98),Z3868,(R Z402 u88 88)⟩,⟨Z664,Z2223,Z4104,Z664⟩,⟨(R Z1072 u81 81),(R (R Z2642 u119 119) u123 123),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3488,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3538,(R u65 Z25 65)⟩,⟨(R u65 Z441 65),Z1971,Z3883,(R u65 Z441 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R u60 Z2233 60),Z4119,(R (R Z747 u16 16) u31 31)⟩,⟨(R u82 Z1121 82),(R u56 Z2653 56),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1790,Z3633,(R Z189 u66 66)⟩,⟨Z530,(R u56 (R u48 Z2031 48) 56),Z3919,Z530⟩,⟨(R u82 Z907 82),(R (R Z2323 u111 111) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1235,(R (R (R Z2800 u114 114) u120 120) u126 126),Z1235,Z1235⟩⟩,⟨⟨Z281,(R u98 Z1841 98),Z3739,Z281⟩,⟨Z562,(R Z2112 u97 97),(R (R Z3960 u62 62) u126 126),Z562⟩,⟨(R Z964 u81 81),(R u63 (R u48 Z2385 48) 63),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1285 u81 81),(R (R Z2964 u123 123) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z335,(R Z1904 u97 97),Z3826,Z335⟩,⟨Z650,Z2170,Z4040,Z650⟩,⟨(R Z1046 u17 17),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3333,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1735 98),Z3559,(R u1 Z99 1)⟩,⟨(R u65 Z449 65),(R (R Z2005 u111 111) u119 119),Z3895,(R u65 Z449 65)⟩,⟨(R u80 Z752 80),(R u48 Z2241 48),Z4128,(R u80 Z752 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2721 u55 55) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1795 u97 97),Z3651,(R u1 Z205 1)⟩,⟨Z546,Z2064,Z3930,Z546⟩,⟨Z922,(R (R Z2328 u111 111) u125 125),Z922,Z922⟩,⟨Z1251,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1251,Z1251⟩⟩,⟨⟨Z309,Z1880,Z3760,Z309⟩,⟨Z619,(R u34 Z2122 34),Z3970,Z619⟩,⟨(R u18 Z972 18),(R u63 Z2398 63),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u18 Z1293 18),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z342,(R u34 Z1922 34),Z3837,Z342⟩,⟨Z654,Z2198,Z4053,Z654⟩,⟨Z1058,(R (R Z2615 u55 55) u59 59),Z1058,Z1058⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3341,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1746,Z3579,(R u65 Z118 65)⟩,⟨(R Z510 u66 66),(R (R Z2010 u111 111) u119 119),Z3902,(R Z510 u66 66)⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R Z2270 u112 112) u124 124),(R (R Z4161 u62 62) u126 126),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1167,(R (R Z2747 u119 119) u125 125),Z1167,Z1167⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1810 34),Z3688,(R u65 Z227 65)⟩,⟨Z551,(R Z2089 u33 33),(R (R Z3939 u62 62) u126 126),Z551⟩,⟨Z949,(R u48 Z2333 48),Z949,Z949⟩,⟨Z1265,(R (R Z2933 u59 59) u61 61),Z1265,Z1265⟩⟩,⟨⟨Z317,Z1887,Z3764,Z317⟩,⟨Z628,(R u98 Z2145 98),Z3978,Z628⟩,⟨(R u82 Z1012 82),(R (R u48 (R Z2458 u16 16) 48) u64 64),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z346,(R u98 Z1938 98),Z3860,Z346⟩,⟨Z659,(R (R Z2219 u111 111) u123 123),Z4060,Z659⟩,⟨Z1065,Z2623,Z1065,Z1065⟩,⟨(R u60 Z1404 60),Z3464,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1778,Z3596,(R u65 Z128 65)⟩,⟨Z522,(R u56 (R u48 Z2019 48) 56),Z3912,Z522⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z2299 u61 61),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1829 98),Z3719,(R u65 Z237 65)⟩,⟨Z557,Z2102,Z3949,Z557⟩,⟨Z960,Z2362,Z960,Z960⟩,⟨Z1274,Z2958,Z1274,Z1274⟩⟩,⟨⟨Z330,Z1898,Z3792,Z330⟩,⟨Z633,(R u98 Z2154 98),(R (R Z4033 u62 62) u126 126),Z633⟩,⟨Z1032,Z2499,Z1032,Z1032⟩,⟨Z1355,Z3321,Z1355,Z1355⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1950 98),Z3875,(R u1 Z421 1)⟩,⟨Z665,(R u48 Z2224 48),Z4108,Z665⟩,⟨(R Z1074 u81 81),(R Z2643 u119 119),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3495,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3539,(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R Z1982 u55 55),Z3884,(R u65 Z443 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R u60 (R u48 Z2235 48) 60),Z4121,(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨(R Z190 u66 66),Z1791,Z3639,(R Z190 u66 66)⟩,⟨Z531,Z2041,Z3924,Z531⟩,⟨(R u82 Z910 82),(R Z2324 u111 111),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1236,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1236,Z1236⟩⟩,⟨⟨(R Z296 u66 66),Z1852,Z3749,(R Z296 u66 66)⟩,⟨Z565,(R Z2114 u97 97),Z3964,Z565⟩,⟨(R Z966 u81 81),(R u63 (R u48 Z2388 48) 63),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1286 u81 81),Z2965,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z336,(R u34 Z1906 34),Z3829,Z336⟩,⟨Z651,(R Z2193 u59 59),Z4044,Z651⟩,⟨Z1051,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1051,Z1051⟩,⟨Z1381,Z3335,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1736 98),Z3560,(R u1 Z100 1)⟩,⟨(R u65 Z450 65),(R Z2006 u111 111),Z3896,(R u65 Z450 65)⟩,⟨(R u80 Z755 80),(R u60 (R u48 Z2242 48) 60),Z4130,(R u80 Z755 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1796 u97 97),Z3670,(R u1 Z206 1)⟩,⟨Z547,Z2076,Z3934,Z547⟩,⟨Z935,Z2329,Z935,Z935⟩,⟨(R Z1256 u17 17),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z310,Z1881,Z3761,Z310⟩,⟨Z620,(R u34 Z2125 34),Z3971,Z620⟩,⟨(R u18 Z981 18),(R u63 Z2401 63),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z343,(R u98 Z1932 98),Z3848,Z343⟩,⟨Z656,Z2200,Z4054,Z656⟩,⟨Z1059,(R (R Z2616 u55 55) u59 59),Z1059,Z1059⟩,⟨(R (R Z1393 u95 95) u123 123),Z3385,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1766,Z3589,(R u65 Z125 65)⟩,⟨Z512,Z2011,Z3906,Z512⟩,⟨(R u96 (R u80 Z811 80) 96),(R (R Z2275 u112 112) u124 124),(R (R Z4166 u62 62) u126 126),(R u96 (R u80 Z811 80) 96)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1826 98),Z3697,(R u65 Z231 65)⟩,⟨Z554,Z2091,Z3940,Z554⟩,⟨Z950,(R u48 Z2342 48),Z950,Z950⟩,⟨Z1267,(R (R Z2934 u59 59) u61 61),Z1267,Z1267⟩⟩,⟨⟨Z320,Z1892,Z3774,Z320⟩,⟨Z630,(R u98 Z2148 98),(R (R Z3980 u62 62) u126 126),Z630⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R u48 (R Z2459 u16 16) 48) u64 64),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u82 Z1323 82),Z3317,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z347,(R u98 Z1942 98),Z3861,Z347⟩,⟨Z660,(R (R Z2221 u111 111) u123 123),(R (R Z4064 u62 62) u126 126),Z660⟩,⟨Z1069,Z2636,Z1069,Z1069⟩,⟨Z1447,Z3465,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1780,Z3613,(R u65 Z129 65)⟩,⟨Z524,(R u48 Z2020 48),Z3913,Z524⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z2300 u61 61),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨(R u56 Z1186 56),(R u56 Z2756 56),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1836 98),Z3722,(R u65 Z238 65)⟩,⟨Z558,Z2103,Z3950,Z558⟩,⟨Z961,Z2364,Z961,Z961⟩,⟨Z1277,(R (R Z2959 u123 123) u125 125),Z1277,Z1277⟩⟩,⟨⟨Z332,(R Z1900 u97 97),Z3803,Z332⟩,⟨Z634,(R u98 Z2157 98),Z4034,Z634⟩,⟨Z1037,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1037,Z1037⟩,⟨(R (R Z1363 u31 31) u59 59),Z3323,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),Z1958,Z3880,(R u1 Z423 1)⟩,⟨(R Z722 u94 94),(R u48 Z2228 48),(R (R Z4113 u62 62) u126 126),(R Z722 u94 94)⟩,⟨(R u18 Z1081 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3505,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
