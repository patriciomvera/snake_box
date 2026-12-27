import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1872088 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876082) (lf 90119) (lf 90119)) (lf 3288703019) (lf 941365585509941392) (lf 3440975)) (node (lf 113809185431691) (lf 12282388627) (lf 6241869853) (lf 3219847)) (node (lf 963857191810515078) (lf 103366039781530) (lf 7584194667) (lf 95668115193886)) (node (lf 88521357631633) (lf 1035941177416278150) (lf 3227907) (lf 12214681654))) (node (node (lf 11208351879) (lf 3154468903) (lf 14564368595) (lf 3318163)) (node (lf 7600842263877932630150) (lf 3825655859) (lf 1876069) (lf 105562780467216)) (node (lf 10671595675) (lf 532511) (lf 132507057856721) (lf 11678277678)) (node (lf 1384611) (lf 58829174317131) (lf 3473689) (lf 13825065027))) (node (node (lf 9597722763) (lf 35737416605713) (lf 119311441649815) (lf 3211625)) (node (lf 5570256915) (lf 1515577) (lf 127558852821190) (lf 11677319192)) (node (lf 1302559) (lf 106115489988768) (lf 66528306159701) (lf 15436374118)) (node (lf 100617059360903) (lf 100344827939109294114947084) (lf 3244331) (lf 13825294414))) (node (node (lf 95118293049483) (lf 132504104607917) (lf 66526963769369) (lf 3359091)) (node (lf 116560313417877) (lf 136902151184565) (lf 136905372803303) (lf 95667980976156)) (node (lf 53328528793629) (lf 47834058006599) (lf 136905641238745) (lf 11677769774)) (node (lf 12416589993) (lf 114363102445710) (lf 3277119) (lf 15435874394)))) (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 63227757764691) (lf 3359063)) (node (lf 96217938927759) (lf 4094107701) (lf 14832795804) (lf 3441021)) (node (lf 84628054144109948558278664) (lf 4094009373) (lf 7584194605) (lf 113260301500446)) (node (lf 88521290514576) (lf 5973352521) (lf 3350935) (lf 12885450816))) (node (node (lf 13356032135) (lf 97318524477583) (lf 14832836821) (lf 3473761)) (node (lf 26939175837705) (lf 3691405335) (lf 958565) (lf 9664413712)) (node (lf 10671579275) (lf 1432179869500162078) (lf 132506990739632) (lf 12886237248)) (node (lf 1482921) (lf 58829174300683) (lf 3522845) (lf 1876035))) (node (node (lf 10403045515) (lf 62126769446929) (lf 118761685926038) (lf 3391851)) (node (lf 14161207443) (lf 31339772715033) (lf 127008761233574) (lf 14362001432)) (node (lf 10551681742394114621454) (lf 680003) (lf 8121131061) (lf 16107462768)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 3440943) (lf 14362034262))) (node (node (lf 918828892453732493) (lf 132503030800529) (lf 119311374647496) (lf 3506547)) (node (lf 47830836387863) (lf 1116994424628740264) (lf 136904835915945) (lf 113260167282716)) (node (lf 53328528793617) (lf 47834057990151) (lf 136905574121688) (lf 131953073193006)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 3522881) (lf 16643981402)))) (node (node (node (node (lf 1335435) (lf 933994) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 63228026216531) (lf 3490135)) (node (lf 113810124955787) (lf 16443154611) (lf 1585320401323098144) (lf 3383707)) (node (lf 1269787) (lf 12953559197) (lf 131957302001836) (lf 10604027934)) (node (lf 417827) (lf 14564270279) (lf 3547567) (lf 12885688384))) (node (node (lf 92918464454791) (lf 96768768688270) (lf 14832803989) (lf 3162467)) (node (lf 97316511015053) (lf 101717107957911) (lf 2007269) (lf 126453501706256)) (node (lf 51131384569869) (lf 11806208974138999439392) (lf 64329148555315) (lf 14362632278)) (node (lf 1876149) (lf 13691871370) (lf 3522847) (lf 933955))) (node (node (lf 13624369291) (lf 132503030849709) (lf 53332287348809) (lf 3285391)) (node (lf 7748434236364146507923) (lf 35737953443865) (lf 62129454243881) (lf 15435874328)) (node (lf 87421577519247) (lf 1679561) (lf 136355885383892) (lf 16644333688)) (node (lf 3825541159) (lf 1504246261309063182) (lf 3162419) (lf 126458199326806))) (node (node (lf 43431850270727) (lf 8855301943827497320592) (lf 1558296054712647706) (lf 3252619)) (node (lf 100615985488019) (lf 1548467) (lf 9150634525732254580904) (lf 15369207836)) (node (lf 53328528777241) (lf 118211393167559) (lf 7852630077) (lf 12214362166)) (node (lf 10994466657705893576714) (lf 62127843434513) (lf 3227973) (lf 16107044960)))) (node (node (node (node (lf 1543626759) (lf 16643981426) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 1744981) (lf 3440987)) (node (lf 113811198697607) (lf 16443220149) (lf 1859683) (lf 9663963152)) (node (lf 50029859659787) (lf 106115557073053) (lf 1657386792527921232) (lf 131951999451166)) (node (lf 1466531) (lf 15638143177) (lf 3211535) (lf 12885770304))) (node (node (lf 2885804043) (lf 26941189333009) (lf 1540279456911474758) (lf 3424615)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 103914654638221) (lf 106115288670369) (lf 1666395641519685682) (lf 1335392)) (node (lf 96218610196615) (lf 5167996941) (lf 3260709) (lf 13825212494))) (node (node (lf 24740957921293) (lf 106114751783057) (lf 66526426882073) (lf 3457393)) (node (lf 117110136348821) (lf 136901614297269) (lf 66528037642281) (lf 16643981336)) (node (lf 87421510402190) (lf 1876173) (lf 1693419988130267224) (lf 113261375242286)) (node (lf 7046897705) (lf 114912858267791) (lf 3522871) (lf 136353804124246))) (node (node (lf 43433863667727) (lf 11289650596080848748562) (lf 6510321755) (lf 3449251)) (node (lf 118208171532423) (lf 12013887643) (lf 1630362445917470762) (lf 10469916700)) (node (lf 35736342700049) (lf 118211393151111) (lf 208914457788476) (lf 12214599734)) (node (lf 11611234443) (lf 62128917192721) (lf 3391821) (lf 868453))))) (node (node (node (node (node (lf 286727) (lf 16643981413) (lf 286727) (lf 286727)) (lf 4094009387) (lf 1080978823225868432) (lf 3457359)) (node (lf 87420906365063) (lf 819754100241744018) (lf 6510321749) (lf 3375485)) (node (lf 963870385950048390) (lf 1548349) (lf 7315742797) (lf 100066161770526)) (node (lf 106113677910173) (lf 1035945575462789254) (lf 3260675) (lf 131953610063926))) (node (node (lf 13355835527) (lf 11142049619144025096206) (lf 14832804051) (lf 3375457)) (node (lf 7600842271574581174410) (lf 3825655847) (lf 827491) (lf 9664225296)) (node (lf 10537361555) (lf 450607) (lf 132507057856689) (lf 12214255651)) (node (lf 1417379) (lf 58829979623499) (lf 3522841) (lf 14362001475))) (node (node (lf 10403029131) (lf 62125695672337) (lf 118211661586583) (lf 3309929)) (node (lf 10134659219) (lf 31339772813337) (lf 127558852821158) (lf 12214255640)) (node (lf 2080595991) (lf 106115221553312) (lf 7852679253) (lf 868387)) (node (lf 127005875364007) (lf 14027432139) (lf 3309867) (lf 131955220676686))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 66526426767385) (lf 3391859)) (node (lf 1237015) (lf 136902151184553) (lf 132506789404873) (lf 100066027552796)) (node (lf 18144022437905) (lf 56630151028807) (lf 136905641238713) (lf 15369355310)) (node (lf 15637815465) (lf 113813011087502) (lf 3350935) (lf 868442)))) (node (node (node (node (lf 1204359) (lf 15435972710) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 63228026200147) (lf 3408215)) (node (lf 113810124972175) (lf 7852236853) (lf 14832730268) (lf 3473789)) (node (lf 84628054252200188107210772) (lf 11658630518499183001628) (lf 7315497005) (lf 117658348077086)) (node (lf 105563922071696) (lf 7047094345) (lf 3449251) (lf 113262583201856))) (node (node (lf 13745036271623) (lf 96218744414351) (lf 16443449557) (lf 3490145)) (node (lf 82209907429036952849072140) (lf 3691307031) (lf 1876195) (lf 9664462864)) (node (lf 711654513434574986) (lf 1581121) (lf 132506990543024) (lf 13825064995)) (node (lf 1876137) (lf 58829979607051) (lf 3359007) (lf 15435874371))) (node (node (lf 11476787339) (lf 91880723694654925561987088) (lf 118761685827734) (lf 3441003)) (node (lf 12013756563) (lf 66524279136281) (lf 1908841) (lf 737304)) (node (lf 88521357615255) (lf 811075) (lf 7852433461) (lf 933923)) (node (lf 8486285992611741450374) (lf 8707854109071898132620) (lf 3506479) (lf 14362083414))) (node (node (lf 1171471) (lf 132504104607889) (lf 136354006204616) (lf 3277173)) (node (lf 30238247673863) (lf 1116998273120780456) (lf 136905372803273) (lf 117658213859356)) (node (lf 53330676293663) (lf 56630151012359) (lf 136905574121656) (lf 11677876270)) (node (lf 1400875) (lf 44535523123217) (lf 3547567) (lf 1876064)))) (node (node (node (node (lf 1335443) (lf 16643981418) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 63228026183699) (lf 3539287)) (node (lf 113811198697611) (lf 12685090997) (lf 1585320401323032608) (lf 9663873040)) (node (lf 50029859676187) (lf 12685058205) (lf 130307430383788) (lf 15369224222)) (node (lf 811043) (lf 15638012103) (lf 3383707) (lf 12885729344))) (node (node (lf 109962438189190) (lf 96768768655502) (lf 16443416725) (lf 3342691)) (node (lf 114908697059469) (lf 101717107859607) (lf 1892455) (lf 9664544784)) (node (lf 85837127663781805736280084) (lf 106115557171377) (lf 64329148424243) (lf 737315)) (node (lf 1026919682631073954) (lf 13826089098) (lf 3178789) (lf 16643981379))) (node (node (lf 13624500363) (lf 106114751783081) (lf 66526963769431) (lf 3375473)) (node (lf 15944596496403) (lf 66524816023577) (lf 66527500755017) (lf 868376)) (node (lf 87971601793174) (lf 1745097) (lf 136355885383860) (lf 100067235512366)) (node (lf 7046766631) (lf 1504246261309030414) (lf 3277107) (lf 14362165334))) (node (node (lf 25840603766799) (lf 8855301943827497287824) (lf 1558296054712582170) (lf 3375481)) (node (lf 118208171532435) (lf 12684976283) (lf 9150666052578913616040) (lf 126454307012636)) (node (lf 35736342732817) (lf 113812943986823) (lf 208914994790492) (lf 113261912113206)) (node (lf 10994736874783114616866) (lf 62128917192781) (lf 3293509) (lf 933984)))) (node (node (node (lf 4764852231) (lf 8707709976289488486540) (lf 5973385299) (lf 3473755)) (node (lf 113811198828687) (lf 16443154581) (lf 63229100089443) (lf 10939924496)) (node (lf 10404098780955983101962) (lf 864795044384964764) (lf 1657386792527921200) (lf 10604134430)) (node (lf 1859747) (lf 15638012041) (lf 3375377) (lf 131954281152576))) (node (node (lf 5033385995) (lf 35737416622097) (lf 1540279456911474710) (lf 3457383)) (node (lf 1204243) (lf 101167352135830) (lf 1612345848116068390) (lf 10469212184)) (node (lf 6936696433977169445004) (lf 869298094524989600) (lf 1666395090623021106) (lf 1876003)) (node (lf 127005338443943) (lf 6241787981) (lf 3309861) (lf 13825253454))) (node (node (lf 42333143965709) (lf 132504104607919) (lf 53332287332377) (lf 3482023)) (node (lf 98966516703378) (lf 106115288719529) (lf 62129453998121) (lf 86871887822876)) (node (lf 1318945) (lf 1876181) (lf 1693419988130267192) (lf 117659421818926)) (node (lf 11879653543) (lf 113813078204559) (lf 3244349) (lf 786522))) (node (node (lf 81604190059559036492267526) (lf 12282405043) (lf 53332555816989) (lf 3473785)) (node (lf 118209782210711) (lf 1466539) (lf 1630362445917274154) (lf 136349911810076)) (node (lf 53328528744465) (lf 127007486173319) (lf 3162371) (lf 12214640694)) (node (lf 11745452171) (lf 132505178595533) (lf 3457357) (lf 1876074))))) (node (node (node (node (node (lf 548871) (lf 16644874360) (lf 548871) (lf 548871)) (lf 3020251149) (lf 1728595) (lf 3490127)) (node (lf 96216999387271) (lf 1482805) (lf 6510321741) (lf 3391869)) (node (lf 48929945346069) (lf 4362575901) (lf 7315742765) (lf 105563719991326)) (node (lf 106113677910161) (lf 7047028807) (lf 3293443) (lf 12214747190))) (node (node (lf 11208417415) (lf 97318524510375) (lf 16443416787) (lf 3408225)) (node (lf 7600842271574581174406) (lf 3825655831) (lf 860261) (lf 113259361976336)) (node (lf 10537361547) (lf 450591) (lf 132506789224625) (lf 12215148598)) (node (lf 1482915) (lf 58829979639883) (lf 3244315) (lf 737347))) (node (node (lf 11476770955) (lf 35737416572945) (lf 118761685926086) (lf 3342697)) (node (lf 10403111059) (lf 35737953558553) (lf 1044962122311188646) (lf 12885426200)) (node (lf 2080595983) (lf 581699) (lf 7852679221) (lf 1335402)) (node (lf 127005338427527) (lf 15906480331) (lf 3326251) (lf 13825359950))) (node (node (lf 774704907479523466) (lf 106114751733905) (lf 136903762043093) (lf 3424627)) (node (lf 30238247673875) (lf 864792845495992488) (lf 132506789404841) (lf 105563585773596)) (node (lf 53328528793625) (lf 56630687899719) (lf 136905641107641) (lf 126455514972206)) (node (lf 15637881001) (lf 1712209) (lf 3408193) (lf 16107044954)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 50033483997203) (lf 3424599)) (node (lf 113811198713999) (lf 12416622771) (lf 1585320401323098192) (lf 3506557)) (node (lf 84628054252200188107210760) (lf 12953559221) (lf 132507057627309) (lf 10603937822)) (node (lf 1335331) (lf 7047028745) (lf 3482023) (lf 117660629778496))) (node (node (lf 22541666230281) (lf 792729753094504590) (lf 14564368533) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 11437233557518980268054) (lf 1908965) (lf 9664503824)) (node (lf 1286173) (lf 4362575929) (lf 132506722107568) (lf 13825761358)) (node (lf 1482925) (lf 113813212455051) (lf 3408159) (lf 868419))) (node (node (lf 13624270987) (lf 106114751783085) (lf 118211594469526) (lf 3457387)) (node (lf 14161240211) (lf 35737953542169) (lf 66528037642343) (lf 786456)) (node (lf 88521357615247) (lf 827469) (lf 112434528969722038816768052) (lf 1335410)) (node (lf 8486322021408760414342) (lf 1695823) (lf 3522863) (lf 14362124374))) (node (node (lf 43431850270731) (lf 7084346957107568115856) (lf 51133398278219) (lf 3309941)) (node (lf 47830433718279) (lf 1116998273120764072) (lf 136905372803241) (lf 10469720092)) (node (lf 18143888220177) (lf 56630687883271) (lf 136905573990584) (lf 136351119769646)) (node (lf 58827026571307) (lf 62128917192783) (lf 3178821) (lf 15435874400)))) (node (node (node (node (lf 89070240874630) (lf 16107061360) (lf 89070240874630) (lf 89070240874630)) (lf 11879686285) (lf 118211795902611) (lf 3359067)) (node (lf 96217938911367) (lf 12416622741) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 50029725442067) (lf 12684992669) (lf 1974385) (lf 126454441230366)) (node (lf 1368227) (lf 14564335817) (lf 3424519) (lf 15369502784))) (node (node (lf 1138699) (lf 96218677297294) (lf 9003002018649834406036) (lf 3359079)) (node (lf 114909770817679) (lf 100617327796375) (lf 57731273252903) (lf 131951059927056)) (node (lf 85837127663781805736280076) (lf 106115557171361) (lf 1666395641519816786) (lf 1335386)) (node (lf 1368103) (lf 1679437) (lf 3195173) (lf 117661569302606))) (node (node (lf 7453250302387237781643) (lf 97318524493969) (lf 53332287348761) (lf 3408241)) (node (lf 29139004497941) (lf 66524279021593) (lf 66527500754985) (lf 16107044888)) (node (lf 87971601793166) (lf 1876169) (lf 134705476960436) (lf 105564793733166)) (node (lf 3825606697) (lf 1504245711217672206) (lf 3309875) (lf 131955757547606))) (node (node (lf 43432789811215) (lf 8855301943827363070096) (lf 1558295504352788506) (lf 3408249)) (node (lf 118209782145171) (lf 1548459) (lf 59930565173323) (lf 10469851164)) (node (lf 53328528777233) (lf 127008023060679) (lf 208914994790460) (lf 117659958689846)) (node (lf 11745468587) (lf 62127843418129) (lf 3342661) (lf 16643981408)))) (node (node (node (lf 79187223900077411688054791) (lf 1433647) (lf 7852433491) (lf 3490139)) (node (lf 6420178585566483398790) (lf 9002857885867424759956) (lf 106993846205060452603936802) (lf 95667175669776)) (node (lf 87421711769747) (lf 532535) (lf 1657386792527724592) (lf 136350046027806)) (node (lf 335907) (lf 1663051) (lf 3490065) (lf 12885835840))) (node (node (lf 5033517067) (lf 62126769446959) (lf 1540279456911376406) (lf 3506535)) (node (lf 3422724115) (lf 101167352037526) (lf 1612345298024710182) (lf 10603446296)) (node (lf 8117414157133615939724) (lf 106115490054320) (lf 2007157) (lf 1876131)) (node (lf 100616656707719) (lf 7315628109) (lf 3326245) (lf 15369617486))) (node (node (lf 86321394720907) (lf 132503030849681) (lf 66526426865689) (lf 3506545)) (node (lf 116558702747794) (lf 136902151184567) (lf 108807751456828358694338600) (lf 10469269532)) (node (lf 18144022470673) (lf 125358554317000) (lf 1693419988130136120) (lf 11677679662)) (node (lf 12416524455) (lf 114363102478534) (lf 3277117) (lf 827482))) (node (node (lf 87420906365067) (lf 100617462112403) (lf 6241869909) (lf 3506553)) (node (lf 118209782145159) (lf 1466523) (lf 1630361895557480490) (lf 10603487262)) (node (lf 53330676293657) (lf 127008023044231) (lf 3187075) (lf 15369420854)) (node (lf 783720904639398026) (lf 132505178595529) (lf 3359055) (lf 16107044965))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435907174) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 50033618231379) (lf 3539279)) (node (lf 113809185431687) (lf 7852171315) (lf 6510321693) (lf 3416479)) (node (lf 84626873552489231146975240) (lf 4094074909) (lf 7584194637) (lf 10603749406)) (node (lf 106113677893777) (lf 4899528713) (lf 3326211) (lf 136351656640566))) (node (node (lf 13355901063) (lf 97318524510351) (lf 14295916693) (lf 3440993)) (node (lf 1187857) (lf 3691405351) (lf 893029) (lf 117657408552976)) (node (lf 10671579283) (lf 385055) (lf 132506990739664) (lf 12885426211)) (node (lf 1417385) (lf 50033081278475) (lf 3277083) (lf 786499))) (node (node (lf 13624254603) (lf 62125695639569) (lf 972895731106496662) (lf 3359083)) (node (lf 12013723795) (lf 66524816023607) (lf 127558852591782) (lf 13825064984)) (node (lf 2080563215) (lf 614467) (lf 8121131093) (lf 16107044899)) (node (lf 127005875298439) (lf 15906513101) (lf 3408175) (lf 136353267253326))) (node (node (lf 918820095555379338) (lf 132504104607913) (lf 136903762043081) (lf 3473779)) (node (lf 47830433718291) (lf 1116998273120780468) (lf 136904835915977) (lf 10469531676)) (node (lf 35736342749201) (lf 56630687948871) (lf 136904835801273) (lf 11677810734)) (node (lf 15637749897) (lf 53331750412365) (lf 3473729) (lf 933978)))) (node (node (node (node (lf 1204363) (lf 16107044970) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 63227623530515) (lf 3473751)) (node (lf 96217938911371) (lf 12685058227) (lf 12986944727638820388896) (lf 3539325)) (node (lf 84628054252200188107194376) (lf 12953559213) (lf 131957302001868) (lf 10603986974)) (node (lf 352291) (lf 14027399367) (lf 3514795) (lf 12885639232))) (node (node (lf 40133852274697) (lf 96768768688294) (lf 16443482325) (lf 3539297)) (node (lf 88520417992845) (lf 101717107957927) (lf 1941733) (lf 15369109520)) (node (lf 33537051025429) (lf 4362543153) (lf 64329148555347) (lf 14362001443)) (node (lf 1876141) (lf 13826097355) (lf 3440927) (lf 16107044931))) (node (node (lf 11476885643) (lf 97318524526737) (lf 1777753) (lf 3506539)) (node (lf 14161436819) (lf 66524279119897) (lf 62129454243913) (lf 1875992)) (node (lf 88521357582479) (lf 11953940565911115726914) (lf 136905641074869) (lf 16643981347)) (node (lf 1384489) (lf 1504246261309063238) (lf 3211569) (lf 15369683030))) (node (node (lf 25839664226311) (lf 8855234388183685070992) (lf 1558296054712647754) (lf 3342709)) (node (lf 47832447000599) (lf 12685041835) (lf 8855486620552901755048) (lf 10469769244)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 136904768684216) (lf 105565330604086)) (node (lf 58827026554891) (lf 53331750412305) (lf 3195205) (lf 868448)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 14228807826) (lf 3391835)) (node (lf 113810124955783) (lf 16443187381) (lf 12986944727638820388896) (lf 86871082516496)) (node (lf 50029725442059) (lf 106115557138589) (lf 62129722695729) (lf 10604068894)) (node (lf 1400995) (lf 15638077641) (lf 3358987) (lf 126456722931776))) (node (node (lf 1812062219) (lf 1450033) (lf 1761367) (lf 3408231)) (node (lf 114910844690577) (lf 828762948696850582) (lf 1612345848116297798) (lf 9664610320)) (node (lf 85837127663781805736230924) (lf 106115557105825) (lf 1666395641519816754) (lf 786467)) (node (lf 100617059377319) (lf 6241755211) (lf 3227941) (lf 13825163342))) (node (node (lf 15944059559947) (lf 132503030849705) (lf 48934106505241) (lf 3441009)) (node (lf 46731190542357) (lf 106115288719541) (lf 66528037642313) (lf 933912)) (node (lf 87971601760398) (lf 1745101) (lf 2039929) (lf 11677491246)) (node (lf 7046832169) (lf 114912858300615) (lf 3326259) (lf 14362230870))) (node (node (lf 43433863553039) (lf 1466419) (lf 53332555817045) (lf 3424633)) (node (lf 100615985488007) (lf 1548443) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 53330676293661) (lf 127008023109831) (lf 208914994659388) (lf 12214550582)) (node (lf 96218878664843) (lf 62128917192777) (lf 3211591) (lf 15436914790)))) (node (node (node (lf 10134610055) (lf 26941189349391) (lf 5704933397) (lf 3539291)) (node (lf 7600770206283894702214) (lf 1499191) (lf 15302680738) (lf 100065222246416)) (node (lf 87421711769739) (lf 532527) (lf 1657386792259289136) (lf 11677319203)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 3522833) (lf 136352327729216))) (node (node (lf 80396297311661228071944203) (lf 62125695688721) (lf 1540278906820018198) (lf 3539303)) (node (lf 1812127763) (lf 100617260679318) (lf 128108608413863) (lf 1335320)) (node (lf 8117414155484147122316) (lf 106115490054304) (lf 8121131123) (lf 15435874339)) (node (lf 127005875314855) (lf 7315496973) (lf 3162411) (lf 126457662455886))) (node (node (lf 95117487743115) (lf 106114751766673) (lf 53332287234073) (lf 3539313)) (node (lf 116560313360530) (lf 136901614297257) (lf 108807751488355205353373736) (lf 10940022812)) (node (lf 35736342749213) (lf 1630279) (lf 1693419987324829752) (lf 11677728814)) (node (lf 15637749927) (lf 114363102478478) (lf 3162431) (lf 1876058))) (node (node (lf 96216999387275) (lf 12148170899) (lf 6241869901) (lf 3187075)) (node (lf 819742003734659206) (lf 1400987) (lf 1941613) (lf 10940039198)) (node (lf 53330676293649) (lf 963883583378350214) (lf 3195139) (lf 126456051843126)) (node (lf 1417261) (lf 132505178595473) (lf 3408207) (lf 16108003440))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206e355823f0ebd 0x207611f82490ea9 0x207434e823d0d41 0x20761ca835c847b) (w 0xf7a40fc3e507bd 0x18d2410c3e3071e 0x1a442d548238d22 0x1fb426687f48b57)) (q (w 0x209e23086d0904b 0x118436a4829899a 0x272415c8170fe2 0x163433d409d8096) (w 0x17a233dc63b0ab6 0x209c3f645e98b22 0x19e433b4827901a 0x19dc33c8656905b))) (q (q (w 0xc7c18e8752905f 0x20ce33c86269063 0x20de24a88358cee 0x13342ac48398aba) (w 0x16ae2d586229077 0x19ca41ec6910ce5 0x133441d84b71046 0x20241fc86b0907f)) (q (w 0x18ee2c6863a9083 0x11843644843897a 0x19ee33d84b8908b 0xf82423c1df09e5) (w 0xf0c40e4849803e 0x194a425c3e1103b 0x163c33e484d8d22 0x16c62c885b08b1f)))) (q (q (q (w 0x1b322cec62d0b39 0x11ec37b484f88b2 0xd7c1f048518fca 0xfe40bd849490a7) (w 0x1dbc192870490ab 0x212e42583e290af 0x59e0b581670d55 0x5622e8c67f0ba1)) (q (w 0x12fc278485981f6 0xeb41ee485b8726 0x14b41e3852890bb 0xe3c1ca844a90bf) (w 0x18d6426863490c3 0x20bc28d48638a32 0x219628084cd0abe 0xe3c1c083fb06b9))) (q (q (w 0x21a6270852890cf 0x130a40ec4211039 0x1a1c312486b8386 0x26c0aa486d8d0a) (w 0x21c6398801490df 0x21ce3a9809b0ee5 0x1d4c392808f0029 0x21de2c9868290eb)) (q (w 0x180a43cc62d0c55 0x99c1a146038cb6 0x1816316860490f7 0x16ae0a485ab0925) (w 0x188c43ec6910c29 0x1cd639a801490ff 0x1a0a440c123024a 0x1ca400a488390fa))))) (q (q (q (q (w 0x1ce639c8014910b 0x16f41a785890be9 0x22261bb83dc910f 0x1e42445c1c3045d) (w 0x26c3db45ab8b56 0x2443dc488d8eba 0x26c3af488f8e72 0x1cf400a48918f72)) (q (w 0x163e2c7855c8e7b 0x1822449c6790c19 0x225633986098d22 0x173244bc7250029) (w 0x163c30845918b22 0x173644986008b1f 0xafa0fbc1f70461 0x182431148998386))) (q (q (w 0x1a1634386849137 0x1d4c18682530365 0x1c96109877d0e4a 0x6ca44ec09b0461) (w 0x16f2398c7cf0e62 0x8d22c4c19f0b12 0xc7438145bd8092 0x22860478154913f)) (q (w 0x1d62451c0911109 0xafa452c091011e 0x1cd2453c1950332 0x562454c129024e) (w 0x22b609488ab811e 0x1d52451c8a30f15 0x1dbc04d88af8646 0xc7443948b18f16)))) (q (q (q (w 0x225a458c8b1063e 0x49c459c885063a 0x49c00a48b58252 0xc743bc48b78252) (w 0x26c0ac48b98f22 0x22f612d833c9177 0x125a45fc25b0da9 0x126c36848c190da)) (q (w 0x231634885fc9187 0x23261e988c78c46 0x182c30bc6870c2d 0x1c32466c4711197) (w 0x183a467c71b0822 0x10f425d88d18c76 0x23560e184c691a7 0x1f8246bc1c30469))) (q (q (w 0x8d246cc80b0822 0x10443ce48db83f6 0xc1437048dd8f1e 0x1c1418f870091bf) (w 0xc84193875491c3 0x1c8400a48e191c2 0x229e45380148e43 0x1c5a396c72d0029)) (q (w 0x1fba471c71b0936 0x7ec11848e58936 0x14b2474c09311cf 0x94442f486790ce) (w 0x72e0ca81ca91d7 0x14ac294839709e1 0x6dc129823291db 0x12b4258856a91df)))))) (q (q (q (q (q (w 0x23ce14082ba91e3 0x23d61ca83990a59 0xf8c1ca83c30805 0x163432c48f787c2) (w 0x1d6c229876c8b1b 0x1bbc24087da8cb3 0xd4c1ab840291f3 0x23f6348864691f7)) (q (w 0x6a417348ff8ce6 0x6b417442e785d6 0x19e433242eb834e 0x24061e183b08ccb) (w 0x191a481c3e107c6 0x1a443304647909a 0x241e27f8528920b 0x14b429483c70a25))) (q (q (w 0x1a0a484c1ab03ca 0x2414329490b91fa 0x198643b8660921b 0x157a43bc835092d) (w 0x191c27d490f8ce6 0x162c34446478a3a 0x144a2c5c6770aee 0x1a1433a4513895e)) (q (w 0x5f436449118ae6 0x245633f857a9227 0x245e0cf80070b66 0x15720f6c1ed03de) (w 0x11842ae41ef8a82 0x246e29f871c9233 0x19ca48ec6870cc5 0x248629b891f920a)))) (q (q (q (w 0x198e33186870c6d 0x1a491c53b097a 0xe0a2bdc57d0af6 0x1a1432a457d871e) (w 0xf8c2be83de924b 0xb1416386d88afb 0xb1e1fe835c858b 0x2462493c53f0aed)) (q (w 0x118443b89198596 0x24a6071815890ef 0x15ca495c09702ad 0x20d42af492d890e) (w 0x17f2498c497125f 0x4840c5484d909a 0x24d632d864c9267 0x24de10682130461))) (q (q (w 0x192249cc1db0461 0xb6c19e46498d0e 0x24f61fe83e09277 0x24c61fc84cd1261) (w 0x24fe04b809b0e41 0x1ad24a0c4cb0abd 0x8ee11e87690476 0x1e7a11ec5010af1)) (q (w 0x10b407049438596 0xe02070c0d1052a 0x113422489458722 0x2526280851c928f) (w 0xaea31cc6790c71 0xf8a4a5c1cb03ba 0xa4226494d86ee 0x26c1ef494f804a))))) (q (q (q (q (w 0x1e2c04b88a292a3 0x254e01483e29147 0x14f429f85690f3d 0x17f641e85fc92ab) (w 0x13c240ec81d0895 0x20f6293852b03c6 0x15724abc3790899 0xbb24acc535123e)) (q (w 0xa5c2aa495b834e 0x1e6a4aec5690ade 0x11642ae495f8a02 0x9cc0d3827092c3) (w 0x9ce39488b684e3 0x1ca629a84cb12a9 0x22de265853d0ad1 0x15a42b681e509dd))) (q (q (w 0x258e0f1856e92ab 0x72a4b2c09b07c5 0x252c15f496783ba 0x3c40a980cb1297) (w 0x1afe35f801492d3 0x25ae1a182930681 0x164e2c986830af1 0xd3c00389150bd9)) (q (w 0x34c017802b0bdb 0x5b4085810d01ae 0x6860d08014922b 0x25b62b484b112b9) (w 0x15aa4b7c07d02a9 0x221c0cf49718996 0x25ce1c8837e910f 0x122624483570915)))) (q (q (q (w 0x1972245c3f90929 0xb5408649758c5a 0xe9c2f64977805a 0x164c30a4979873e) (w 0x110421a459388de 0x99c29444358886 0x1856463848c8887 0x13da4bdc3ed07a2)) (q (w 0x1384296497d8a02 0x10f444d849492ff 0xe9408984729303 0x193432d861a9307) (w 0xe94326c4fd08de 0x14a4286835c930b 0x20dc2af498791ea 0x2626266883788c2))) (q (q (w 0x8d24c5c3770899 0x1241ef49399272 0x21fc248498d80a2 0x25d4315498f88e2) (w 0x133c1fb851892eb 0x264e0b286c09323 0x265624a88c7079d 0x183630688330921)) (q (w 0x72a419c3ed0a31 0x5ec360499783b6 0x266e23086c09333 0x1d4a2fac5f5069d) (w 0x2440ac499d864a 0x218e43184b6933f 0x18424d0c5210ad1 0x17ac2ec46118c5a))))))) (q (q (q (q (q (q (w 0x111401384488bb3 0x26961f283dc9347 0x269e1ef802307b9 0x18624d4c1e50685) (w 0x15e233bc6770cf2 0x18ae315862d0d1a 0x26ae1af844f0889 0x269e1ee89a70705)) (q (w 0xa44d6c0270579 0xaec01281ca935f 0x21fc24949b18572 0x189c449843a9367) (w 0x26de0df84c2936b 0x17c41a749b989d2 0x26ee49285728be3 0x1304261802906fd))) (q (q (w 0x130442384c8937b 0x26fe2708568908f 0x12324e0c1df09dd 0x11124e1c43d1136) (w 0x11ac22449c588d6 0x17ce2f9834e938f 0x137a4e4c8350ab1 0x74e25b84bd03a6)) (q (w 0x272e1e888c70925 0x232424a49cd80ea 0x1876316861c9193 0x18b647080fb1061) (w 0xcf24cec99d0e01 0xd9c1e749cf8606 0x274e1bb844493a3 0x12e24eac4e10a4d)))) (q (q (q (w 0xb742b649d7836a 0x7260ca81c893b3 0x15522a8c4b10aa1 0x66c24f45558962) (w 0xa0e0cc8282893f 0x7320fec19703f9 0x12b442d41cd832a 0x154e258855290b7)) (q (w 0x13ca277c4ad09dd 0x12bc28744f3895a 0x144625785108a1f 0x8ea278c4ad09e1) (w 0x24449f423b8656 0x18b6195862c927f 0x13720f9c18f03e5 0x129426f44dd894a))) (q (q (w 0x1536254854c89bf 0x7c20c8c19104f1 0xd141b741f1831e 0xdbe0c9849c84f3) (w 0x25e20f6c18f03d9 0x1614003449d868e 0x161e2c380068b0b 0x1a2bfc57f000d)) (q (w 0x160c00345818b02 0x762ca801c800f 0x67a01fc597007d 0x16d40cf45838b66) (w 0x165e2db819e8b2b 0x67a2d9c5b9033d 0x1784194419f8b76 0xca62ef83288b6b))))) (q (q (q (q (w 0xf021a7c5ef069d 0x17e41e045b78bf6 0x19e400e43c18d0e 0x16de32d85b6803b) (w 0x167a01fc691007d 0x17ac2d1459f8bd6 0x16a62f585a88b47 0x16fa2dcc67f0c61)) (q (w 0x19fc19445bb8cfe 0x15fe340857e8653 0xd3a2cac6810b29 0x19c42c0434f8d02) (w 0x165e33885968b03 0x1a2dfc6710be1 0x19442d940078ca2 0x161631085848b67))) (q (q (w 0x17122efc6210be5 0x178c2eb45c58bc6 0x161e2f185868baf 0x520cac1950029) (w 0x66c00a41a5834a 0x6360c680148337 0x520cbc1970029 0x68c00a41998332)) (q (w 0x178637f80148347 0x522f1c7410029 0x1d2400a45eb8e9a 0x17c636f80148bdf) (w 0x522f9c7510029 0x1a6c00a45f98e8a 0x3600681b2802b 0x6ca008c0110365)))) (q (q (q (w 0xd2c1b740138026 0x12ac24f41b38946 0x127e0ef885a86df 0x27422fdc35f07b9) (w 0x185c2ff4621874a 0x69c278852c8c63 0x20f4328c513042e 0x19c616e87528cb7)) (q (w 0x19e6008800d0331 0x221a1c4c389110d 0x252a26ac4d309aa 0x175233fc00b0192) (w 0x225421d46818b0a 0x17341ea46878aba 0x1a6e46584748d23 0xf841ee804d0761))) (q (q (w 0x14b410b85128dbf 0x242c4be46ff8a4e 0x1d1644184728e83 0x15d23a4c4811305) (w 0x1d4628e874d924a 0x44009800d0e41 0x242e07882ba90b7 0x11324bcc1db0571)) (q (w 0x3cc0cb49d186fa 0x1c41b583d293b7 0x277e318846e93bb 0x15ca4f0c6850c6d) (w 0x220c23849e389fe 0x11c4465843a9107 0x104422c80e913cb 0x1a1e077868693cf)))))) (q (q (q (q (q (w 0x164a4f4c61d0cb9 0x18f24f5c501074a 0xd9c25b846f0c3a 0xc9433849ed874a) (w 0xb84171885a8ce3 0x14043b349ef8ec6 0x15ca4f9c57313e3 0x1a14237853509ea)) (q (w 0x27d630183d489eb 0x27de34785e90661 0x27e628c884d079d 0x27ee07b80f10e41) (w 0x6524fec0ef0875 0xb2c34349ff8042 0x162e2c5855c8d0f 0x280629f8481060a))) (q (q (w 0x1c82501c91d0a69 0x20c0ab404d809a 0x20ec47f897c940b 0x1c8247fc53f0936) (w 0x78c4d44a07818a 0x142428388869353 0xcfc109826e9413 0x9dc29b4a0b8686)) (q (w 0x9841878340941b 0x28462808518941f 0x15b2509c4e11379 0xb742b74a158a7a) (w 0x44c2408470942f 0x286e33286189433 0x216a50ec35f0899 0x7542ad485b8ec6)))) (q (q (q (w 0x15ca50fc4d90a3e 0x10142224a218a02 0x32420b4a2386be 0x1302512c44b088a) (w 0x1db2513c37509c6 0xdd4260499b9336 0x28ae1af84c09453 0x2742516c1710d81)) (q (w 0xedc27b49d181fa 0x21b424843b7877a 0x2882517c577077b 0x28b43704a218a7e) (w 0x13241c984c29463 0x26d64da84909467 0x112a4a0c2c11281 0x32c15d437d86fa))) (q (q (w 0x28de1b38438946b 0x28e61a9838f1449 0xdd61a983751449 0x138e1a884e30dfd) (w 0xdf251dc53d0ad5 0xb7419e4a3d81f2 0x130401481c8947f 0x113c2b64a418986)) (q (w 0x2916275835c9487 0x291e233846506b9 0x26f2514c4e71451 0x2572524c4c10722) (w 0x15b2525c35309d6 0xe5c4ae4a4d8aaa 0x16ec0f84a4f86a6 0x132c26045bb8b06))))) (q (q (q (q (w 0x294e14082be94a3 0x16342b988b70a31 0x22de31286850c52 0x9b252ac2990aa9) (w 0x6a42aa426d8416 0x14bc2b94a5789de 0x124443f847294b3 0x28de2088a3694b7)) (q (w 0x138a52ec3e50a55 0xfb450844e3872a 0x2986187833c94bf 0x298e37081830e01) (w 0x10e4237839d0bf5 0x13ba2fdc60910fa 0xddc2604a6583c6 0xf741c889a694cf))) (q (q (w 0x29a62a7856c934f 0x112a2cac5950b9d 0x72a2e7c3791092 0x27f2424c4ed09c2) (w 0x5d424949fd88aa 0x1341f04a6b87f2 0x1361bb88890b9e 0x124c536c9750a39)) (q (w 0x134064844a94df 0x2892026c9d306ee 0x1242538c35306e2 0xd3c2fb4835906a) (w 0x17de20885fa869f 0x15322fdc2dd067d 0x149a336c5df0cda 0xfec1634a73878a)))) (q (q (q (w 0xff427586fe858f 0xdc436f4a7586ba 0xf161e2865086e3 0x20f2328ca730dfd) (w 0x174c0c843c5878a 0x14644ba84948ba7 0x29ce23c875c907b 0x274a53bc421082d)) (q (w 0x29e61bb844b0192 0x29ee06680c51315 0x29f62608399108d 0x135c4e4c9c90929) (w 0x18443344a7f87ee 0x2a0601581088cd3 0x147a541c1db0391 0xfe42458a8592ea))) (q (q (w 0x2a26208843a950f 0x156a545c4110871 0x3c40a946778cee 0x14fc2088686951b) (w 0x11bc465843e8d0f 0x2a3e22c876c9197 0x17d2548c2770571 0xc3c4f745d78bae)) (q (w 0xe944ef86209527 0x2a5e302864e952b 0x1302501ca030c15 0xc3442d4a9989c2) (w 0xcfc0f182131537 0x15e254ec5670686 0x1244312868513e2 0x113c3b48479153f)))))))) (q (q (q (q (q (q (q (w 0xc0c11b833c9543 0x146c2b889f29547 0x15c6181833d046e 0x18942c686851542) (w 0x1d7423c84910c52 0x159c265844f0ed2 0x18ac2484aa182b6 0x2a8454e462b890e)) (q (w 0x298454d4a9d8ebe 0x1b842438a9e9537 0x56c1818a9f8622 0x78c0f28343067a) (w 0x113c3af876909e6 0x27ca54eca9d0732 0x15524f9c56b0a7a 0x2a962b58aa18856))) (q (q (w 0xcf40c3826f035a 0x27cc3b44aa7867e 0x121c24886250d0a 0x56c2278aa70dc2) (w 0x27c428e4aa7867e 0xfe424586290b1a 0x2a9c132869d1553 0xcf411b844f0ed2)) (q (w 0x122a553c33f02b6 0x1d7a536c3f914da 0x15aa553ca9d154e 0x1a144f94aab8532) (w 0x121c4f9c4910c4a 0x1da40ad83110dc2 0x121c0ba89f2955b 0x99434e83110dc2)))) (q (q (q (w 0x2ab41a1821310b6 0x27ce555844f0ed2 0x28ba556c487145d 0x1b82517c48702ea) (w 0x27cc5534aaf8622 0x16124f9ca9d0ebe 0x265406980eb0752 0xe341c2810f021a)) (q (w 0xe8402d83c08753 0x17d21d0c3a90bea 0x299c1da87651322 0x1d5c3b08763148e) (w 0xab425a84dc8753 0x4344c08533070e 0xea43ad80ef13fa 0xdbc2a183a10eb2))) (q (q (w 0x1c7c3ab87610ed6 0x18bc2ec85a30aae 0x15cc28c86230c12 0x91c24386250d0a) (w 0x16343b385010a3a 0xfe422788550c52 0xc1c2c4819f0c8a 0x140428e8579048e)) (q (w 0x18942c686850ece 0xfe442a84870c52 0x6140c1869d0dc2 0x113c38f876102b6) (w 0x1b044f781ff0582 0xb743a983250e02 0x1a740bd8aa8870f 0xd0411b825f0743))))) (q (q (q (q (w 0x27bc18786c1070e 0x113c3af876913e6 0xc244434387953a 0xfcc1fb84d90a8e) (w 0x147428d85730af2 0x18a4312858d0d0a 0x216c24382850922 0x9940c3825f0dc2)) (q (w 0x1d5c3b08a6d0d3a 0x27c40ad82370e3e 0x113c3af833d067e 0x28b424843a98eda) (w 0x1a744cc8a6c8783 0x8dc18b885b04ca 0x263450343f38426 0xf840aa815706f6))) (q (q (w 0x1d6434e87010116 0xfb41fc81610eca 0x147424884cd07ca 0x1a342c688790a36) (w 0x1b8424385790d16 0x8dc3b3850107e6 0xfce181844f0686 0xc0c1f9815b153d)) (q (w 0x1db4227875f0752 0x120c18585768753 0xb3c2d98a090bba 0x1a14416855d143e) (w 0x18a431286270b1a 0x1a7436083f90916 0x1d5c3b0812d030e 0x29fc284832b0e3e)))) (q (q (q (w 0x642167c15b0a7e 0x14d429b840f0542 0x160c31985d10366 0x13641f9ca090b12) (w 0x156441d855d060e 0x2414342882d0aee 0x124431186250c4e 0x29fc16786e1090e)) (q (w 0x1c7c3ab87610a7e 0xb3e284850102b6 0xfdc50482d50d81 0xea61d48768881f) (w 0x19d43428a731441 0x1d9c160853f0aba 0x162a241c76b089e 0x14fc3b544b58a7e))) (q (q (w 0x189c416855d0a67 0x15e2319c4910b17 0x17742fa830b090a 0x7fc2d985891412) (w 0x136426b85490a8e 0xb6c2af855d10b6 0x1d4c342882d05ae 0x122c19286250c4e)) (q (w 0x61c0c1869d0e02 0x1c7c3ab8761025a 0x12160ad82c10656 0xe1c3b684830751) (w 0x28221c3c75f0ed2 0xfca1d4c5490a8e 0xc2418384d909ae 0x15cc2ae85591076)))))) (q (q (q (q (q (w 0x241429f85771442 0x20b431286850c46 0x103c2af43f38c4e 0x1d5c3b0851f0a36) (w 0x13642af81d50e3e 0x14fc1678572881f 0x136416a855e859f 0xfdc26b851e8907)) (q (w 0xfdc20783a887ef 0x15b43b685490a8e 0x20b42bb85790a7a 0x1894313858d0d0a) (w 0x1c7c3ab87610c52 0xcfc1818343046e 0x216c18b8a30881f 0x12341fc869d04ca))) (q (q (w 0xd0c109840f0922 0x121c557440f867e 0xa644b1885a89b3 0xcfc1a182130ada) (w 0xcfc26c840f1336 0x15c42bb440f8ed2 0x15b4265853d09b3 0x1a14314858d0ade)) (q (w 0x151e0ad84910c4a 0x151c3b682cf0ed5 0x56c24886250d0a 0x1d7c1c3840f0ed2) (w 0x151e22a875a859f 0x18942c6868509b1 0x1340e544d98c52 0x1d6c15d82b901fa)))) (q (q (q (w 0x1b0442d845504f6 0xfe43ac869d04be 0x136424983e507da 0x15b426581e30a7a) (w 0x1c0419287530ade 0x132c28f404d82b6 0x124c314856f0b1a 0x1340c2869d07f2)) (q (w 0xcf44cd823702b6 0x136650a8576809b 0x77c2b8c2f10571 0xc9454d87530ade) (w 0xfe434e81850e02 0x136434688790926 0x13419b830302b6 0x103c3b482cf1336))) (q (q (w 0x1d7c539875f070e 0x97c1d086c0809b 0x29b2167c23713de 0xfdc2ae869d0752) (w 0x1634416825f0906 0x18a4313885b0d82 0x264c3a9849105ae 0x1c7c3ab8761064a)) (q (w 0xe860f082370582 0x1b040b881210dc1 0x1d6434e808b02aa 0x124424683ed07f2) (w 0x1db41d087010b16 0xb3e1608341059e 0x2a4c3b6858b0781 0xb0416783110dc2))))) (q (q (q (q (w 0x22da167c76914e6 0x5ec1d0c49313e2 0x97c360869d07f2 0x2a4c1a08a7313de) (w 0xb3e3b482cf1336 0x61434e83f90741 0xb743a983250e02 0xb0431943a182b6)) (q (w 0x1da41d0876d02b6 0x1d7c1c3804d059e 0x1c04338876c8753 0x121c3708183090a) (w 0x13416787690752 0x298a1d4c75f070e 0xe843a98487064a 0xea4230876d05ba))) (q (q (w 0x1da402682cf0d82 0x652026c3870ebe 0x1b0a064c0250192 0x1b0a167c78708c2) (w 0x1e1a1c3c78708b2 0x7ac11843a185a6 0x112c210884a8753 0x1e1a1e0c95706f2)) (q (w 0x23411843f788c2 0x4c0088896881f 0x8a454144838efa 0x11ec4c744858042) (w 0x120e0068482891b 0x8ca24cc49914a1 0x97411844d9810a 0x177612882308b17)))) (q (q (q (w 0x191607c80f3112d 0x8d2338c09307c5 0x233242ac939039a 0xd02466ca8b0822) (w 0x13fc52e499182b6 0x1a1443c8573092e 0xf824c9c6750cfa 0x182448749998136)) (q (w 0x266e1f78994921f 0x27c6248887f08dd 0x1a461b38691146d 0x1a6e208869b146d) (w 0x27ce0948127112d 0x732241c77d0905 0x6ec1174a0783be 0xc3c1868482942b))) (q (q (w 0x2641e88772943f 0x3c0814a2d80d6 0xde404383e09463 0xfe4460823c810f) (w 0xf2c10a80649183 0x295c4aa40658a56 0x198c29a4a5192ba 0xa0a52ec4bd14af)) (q (w 0x3242254a638522 0x7c0cc40c9888a 0x9444764a73818e 0x198c29b4a7f834e) (w 0x2a0e29282308cc7 0x247e41d891f0a69 0x255c54dca770895 0xeb42014a9d86f2))))))) (q (q (q (q (q (q (w 0x2a9e0638198953f 0x24064b2890107c1 0x259440ec81d07c1 0x2152554c37912ae) (w 0x13845034aaf86ee 0x2ace0e182bc9563 0x2ad60cb81950469 0x2aa604d80f91551)) (q (w 0xf7c1bb805310a9 0x7ec42a4ab787c2 0x3e407987349573 0x13240ef81c89577) (w 0x3cc0a94abd8982 0x2b061bb84c8957f 0x2af2561c35f0979 0x25d424b4ac586ee))) (q (q (w 0x1d3428d44979292 0x15bc2b684cb0a7a 0x2b264788804958f 0x9e61a2834f04f1) (w 0x1fda1a7c4cb0971 0x2b2e25584ad14ce 0x2b3607c836f1579 0xddc4a6881d1315)) (q (w 0xd2c2518916903b 0x2b3e1308a608947 0x2b461cc83930895 0x12f427e86490c6d) (w 0x1124011894495a7 0xd3c2b54945889a 0x8401184c8869f 0xd44430837095ab)))) (q (q (q (w 0x21861b784c886e3 0x252a1b8c37108d5 0x3c44384ad78502 0x245184ad981ee) (w 0x2b6e56c81589463 0xaf415c80f7154d 0xdce1b9893c95bb 0xff437f839307c1)) (q (w 0x11844c9855c87fb 0xa1c0c846ff8a7e 0x24f624d853b0a6a 0x4256fc3930705) (w 0xe441c14ae18436 0x2b9617f823495c7 0x16448b4ae78052 0x34c099405780ae))) (q (q (w 0x1e434b4917822a 0x1cc352407980ee 0xf4a039c0790e12 0xfc428f407986ce) (w 0x20c4457876e95d3 0x20f61f6883c9063 0x22be19383230e05 0xf42575c4870921)) (q (w 0x26cc2394aed87da 0x16142e149b388f6 0x342f545c383e2 0x32577c8010022) (w 0x19e2578c253049a 0x1e0a579c253049a 0x2bd61f283f10a56 0x11cc318c63107a1))))) (q (q (q (q (w 0x2be61d283f115ef 0x65c57dc195045d 0x263a57ec011001a 0x1244ff4aff88a6) (w 0x263a4ffc231045e 0xc8c42d4b018822 0x1cb2581ca1f061e 0x17e4035809b15f2)) (q (w 0x542f88481156a 0x4a408888a90bde 0xe944d94af98242 0x2676457899c960b) (w 0x2bf2583c2830601 0xc8444f4afd8026 0x442f0485790ae 0xf4244fc713001a))) (q (q (w 0xe944a48b09909a 0x4c44f4b0b87e2 0x27dc11e489f8e26 0x5ce18281730902) (w 0xc1438588cf0b25 0x25142808481074a 0x33438b870d0db6 0x7d411883010246)) (q (w 0x19ea586c709113e 0x1c7438d88e31236 0xe943a2823c8cf7 0x246c490855a8e8b) (w 0x1c7413b871b11c6 0x2c3e00988849243 0x1e540fa81fb001a 0x340088b0e9623)))) (q (q (q (w 0x9444ff4b0f8f2a 0x8bc15783009627 0x2c5e04a8884962b 0x14a429683c70a25) (w 0x2c6e17a822e9633 0x2c761d283ef1365 0x65a58bc08f162d 0x104452e4b1f812a)) (q (w 0x20d42ae4b2186ce 0x8404d81ca9647 0x2c9e0ba8b1c964b 0x9ca594c1c704e5) (w 0x2ca65948831038a 0x272e1f783a51395 0x1e321bfca3306fd 0x8ba595c79706ce))) (q (q (w 0x2bfa596c1e103ba 0x210c30d4aff8822 0x1ac4e588b09087 0x2cc623d89ca965f) (w 0x2cce0f081dd0459 0x2cd61f783f90f85 0x1cb42f88b1d1151 0x4a409380150bf2)) (q (w 0x49c39c4b378222 0x27444a24b398252 0x2cee04a88a693a3 0x28259ec23f14d9) (w 0x2c9259fc9450386 0x118435d4b259316 0x11843654b418df6 0x2c743b34b438fd2)))))) (q (q (q (q (q (w 0x2d1e56884f0968b 0x23224fbc9f7124d 0x46c4c748c987de 0x127400384770b4e) (w 0xd8c46283d1074e 0x1254464862306d6 0x118446445a787de 0x2d2e1fc89889693)) (q (w 0x1d943af876902f6 0x2d363b686c10d3a 0x1dcc3bc89cb0d3d 0xd7c4644b4f8f02) (w 0x2d46224844d089e 0x7325a9c8c507a1 0x8c4117809503ba 0x2d5e075891496ab))) (q (q (w 0xf425acc3a5079d 0x65c1184b5b874a 0x5418e827304b2 0x3cc07c812913e6) (w 0x2afa5aec15702aa 0x23c00a4abf824e 0x2d725afc0950112 0x2afc5af815701f6)) (q (w 0xc740c2888496bb 0xc025b0c897002a 0xce4172828d0526 0x7ec5b1cb330462) (w 0x3e407d814b16c2 0x2a6a5b2cb5f16ba 0x8d45b3c94f0052 0x2dae1f68b0496d3)))) (q (q (q (w 0x4a45b082ff16d1 0x2d745af8b6502b2 0xafc17c823496c3 0x2d8445381c116db) (w 0x2d7c5b281590252 0x62c18a801296c3 0x8ac18083350526 0x2d9614082bf03ba)) (q (w 0xe9424888c707a9 0x1aa41af844f0902 0x33c22684490d66 0x3842244b6f8602) (w 0x13241af83d481c3 0x126c30d86b10c06 0x384202864d08de 0x1adc1b78481074a))) (q (q (w 0x7ac34a82fb0d52 0x1aac5b7822b0d66 0x1a840c183350d2a 0x1a945b2869f063a) (w 0x1ac04d80890d5e 0x2d8409380f302b2 0x5625aecb5d02b6 0x2dbe07c8b61812a)) (q (w 0x1be43f98b310f89 0x241c27c4b718fce 0x188c5a588fd0fca 0x272c24986cb0fd2) (w 0x382483c3ef0582 0x2dce0cb80f305f6 0x203a5bac1fb16de 0x204c36987ef1696))))) (q (q (q (q (w 0x14fc40b4b77900e 0x2de627c85350a02 0x1f843df8b310de5 0x23f44828b790936) (w 0x2de659a84950c46 0x1f6c47c849b1309 0x2de44c2c7b90fda 0x11ac47a8b7716e2)) (q (w 0x1f1a47ac2c1089e 0x140448388631052 0x2d04415849b090e 0x261459a8b79104e) (w 0xd7c4338b7716e2 0x79426188f50896 0x56c16082e90356 0x1f7c59886f0904f))) (q (q (w 0x62c17180130f7a 0x4a414c15b014e 0x218e45c87eb05c6 0xb8c41487fb0025) (w 0x29c413818b10c6 0xc743c0482781e6 0xb840c548298f32 0x121c5a748f5814e)) (q (w 0x241e37187770ef2 0x2d06230853f1645 0x272c3638b778f8e 0x186a5bcc2c108f2) (w 0x11bc1af89f593ea 0x23e44c283a50992 0x21da4c2cb790f72 0x121c1f78b7b8a7e)))) (q (q (q (w 0x223436587e90fb6 0x2dc403589850dda 0x121c43b498580d6 0x204429f87ef07de) (w 0x1f0437a88130da6 0x209c47a8907130a 0x7ac5ae80a7043a 0x26c035815b03ea)) (q (w 0x8ac15f822b044e 0x33c20280f302b2 0x65c5ba836f082a 0x229a413c1fb16de) (w 0xc744f9487781f6 0x23d609388a7110a 0x209a4c2c1c1057d 0xb8c006482785fe))) (q (q (w 0xfc43f84b7185c2 0x2df61f7849496eb 0x1ddc3c08b1d0ee5 0x22ca58ec7790dc6) (w 0x22ce42c815901e6 0x2dfe3c784791395 0xc743bb8479169d 0x294c45c88b116fe)) (q (w 0x294c414806b014e 0x26c0a7822b032e 0x4840c18b6f1166 0x7ec5ae815b104e) (w 0x2c5c18e8874904f 0x22d243ac21d012a 0x21d40ab815501f2 0x2cec0ab48b3957e))))))))) (q (q (q (q (q (q (q (q (w 0x2afc58f48b581f6 0x3e40cb4b1f83f6 0x209c55f8b1f02ae 0x4a455a482783f6) (w 0x2afc0ab815501f2 0xd0412d8af8963f 0x2545ae80a705ee 0x17ba57ccabf163e)) (q (w 0x2bec11b825b1616 0x209c5ae85f91576 0x25404d872d00d6 0x54c55f8b1f011e) (w 0x4a40a94af995f2 0x2be445980fb116a 0x21645b148b3957e 0x23d245ac129011e))) (q (q (w 0xa4c180814b16d2 0x21d459982e5051a 0x23d641388b3116a 0x25457cc1c10469) (w 0x22d447a80fb114e 0x8b247ac8271166 0x3ec45380950382 0x2bdc1d287ee95f7)) (q (w 0x263a58fc481091a 0x1ba259dc6ef08f2 0x2d3e3dc87b7091a 0x2d8e180828d160d) (w 0xcd457d8231029a 0x22cc45a88f50672 0x261c3f848f5904e 0x2c7c43187eb07e2)))) (q (q (q (w 0x113c5a78b3b16a2 0x2bda57dc44908ca 0x23e41d2898716ea 0x2d443f788630fd6) (w 0x15ea57bc44908ca 0xab458fc58301d6 0x17641d58247060e 0x18bc4d984971182)) (q (w 0x7fc2488b350f86 0x291c009847b10be 0x1b1c44886e90f82 0x2bdc39587bd0f76) (w 0x8741608afb0692 0x26c48382770176 0x60c0ad815900d6 0x113c0da8b5d014e))) (q (q (w 0x33c22684bf0892 0x2854174822f01e6 0xa04146833916aa 0x49c45983350602) (w 0x245257bc8f5104e 0x168c1238307163e 0x1f0c31784971182 0x217c0ff8491166a)) (q (w 0x4c23d8117076a 0x224437487c1148e 0x1ef43d087bb0d8e 0x2ec10e82c10e56) (w 0x564035809b120e 0x2d74053818302b6 0x113425f8449089e 0xba411780f3019e))))) (q (q (q (q (w 0xa3419c8b55142a 0x22cc19a83010502 0x2bdc47a8827024e 0x11bc52c897c8f43) (w 0x140430b86490d0a 0x261c1ea87f10bfe 0x1fac3f988f9074a 0x1e845a887ef10c6)) (q (w 0x56c0c1815900d6 0x113425f835f16ba 0x28541748465045e 0xa04146833916aa) (w 0x49c18080cf0892 0x209c459833501e6 0x2d443ed47a191ea 0xc0406787a1111a))) (q (q (w 0x209c5ae821d066a 0x56403588b302b6 0x1e8647a80f3024e 0x2d94431c31d0eed) (w 0x22e2446c7df0f1e 0x224603588b116a2 0x22440058b3f14a5 0x22d40ad8b5d014e)) (q (w 0x56404d88271166 0x1e8447a80f3024e 0x113c2d387ea9123 0x1fdc18d8569025a) (w 0x12b439d87a90f7a 0x2d940e181af0942 0x2cb417282ed14a6 0x105418082930aaa)))) (q (q (q (w 0x22344488405019e 0x564035809b0f42 0x23d405d812701e6 0x29c41388b302b6) (w 0x299a250c14116ba 0xd722d3ca790ace 0x8641e580e1082a 0x2d418d8489035e)) (q (w 0x2841d98181015e 0x5641808a290b4e 0x3c0938abf0396 0x774176836f0016) (w 0x2c3c18f885a8637 0x65403e818a8e77 0xc540a981590042 0x2d9c45347a185ee))) (q (q (w 0x1e8418081290f53 0x77407d831b0e76 0xc6e2508831055e 0xc0409481270f51) (w 0xabc07d831b0526 0x12d218dc4a11062 0x1dac3af846108f2 0xb043b686c10eba)) (q (w 0x20c453473b8606 0xafa3d0c0fb00fa 0x128441880fb05e2 0x8c54d89d08f53) (w 0x209e09488a7012e 0xc6c15f82fd10b1 0x2236250883101f6 0x1040a9813f0315)))))) (q (q (q (q (q (w 0x112c01188a70252 0x3ec21084270846 0xbb2211c4170f42 0xdbc26181e50ace) (w 0x8c4538091128a 0x22342118449089a 0xafc529828d0f52 0x128441880fb0636)) (q (w 0x12c01188a68637 0x229c4a782be8847 0x108c42c812905f2 0x2cfa211c0fb089a) (w 0x5640ee8b250302 0x2afc1408a5301c2 0x108c005800f024e 0x12241e5442381f6))) (q (q (w 0x2841d98181016a 0x28a41ae820f0b4e 0x6b40d7821105da 0x5640ee836f03fa) (w 0xa0452984150cfe 0x2c0078127157e 0x20c418d842301f6 0xbec15f420f8942)) (q (w 0x12c45380210767 0x20c418d80fb02b2 0xc6c17f820f0942 0x120c19189ee841f) (w 0xc6e17182e105ba 0x2c1a213c077120d 0x2cf2067c301019e 0x1de43c185a78a02)))) (q (q (q (w 0x134191869f0f02 0x159c523885f0cff 0xc6c0d782dd089e 0x61419c815b0942) (w 0x1941ae47a9841e 0x29c41ec83db12aa 0x28456285550912 0x1054225815906de)) (q (w 0x562032c00b01e6 0x3e422583db8046 0x8440fc8065032e 0x1dca032c1af019e) (w 0x109e191869f084e 0x1d643708b450ebd 0x1a7a446c69d0eba 0x22364468323163a))) (q (q (w 0x49c22581a306f2 0x194088814b0252 0xc6c17082dd0f52 0xcd40c2815b0942) (w 0x3e41ed4065841e 0x2c1c0fc819687b7 0x19422680f301f2 0xb74170831b066a)) (q (w 0x3823d4c4a1041e 0x7e45b940e181e6 0x159c4c3867e9123 0x3cc224844f08ca) (w 0x1ea41ed8891160e 0xc6c0d782e105ba 0x61419c815b0942 0x1196032820f066a))))) (q (q (q (q (w 0x49c0d189571119 0x1194088814b0252 0xb740ad818500ca 0x196250820f0636) (w 0x8c232ca9b0899 0x2afc07c81570cff 0x27cc19187208f53 0x82c58381290f52)) (q (w 0xb8416e8abf0682 0x83c250831b061e 0x22340c18064911b 0x105c4e34065841e) (w 0x22461a88357111b 0x22ce3e08b790f89 0x264a45acb510f6e 0x1ae423c855f0a7e))) (q (q (w 0xb0445a86a90d6e 0xf5245ac449089e 0x1fd41d2855f0bfa 0x22d43f787b90fb6) (w 0x113c1af84c30996 0xb04224844d128a 0xf522fec36f00d6 0x23d61d288b593be)) (q (w 0x1fbc3dc87db11f2 0x1b4c5a48812920f 0x253e45a83a50d66 0x11e44a788b30d49) (w 0x1aa45a487e89167 0x241c45987b70d96 0x105c210844b06be 0x224428785fd080a)))) (q (q (q (w 0x10404882af0436 0x7e442c830100d6 0xbac07d88a70252 0xce40c1815b00ca) (w 0x17f61078335030a 0x22ce3ae83230eed 0x22cc16d82d70021 0x83c25087350fbe)) (q (w 0xd541ad888c920f 0xb5c4538011111b 0x33a4a7c0fb05b6 0x1e0a067c301051a) (w 0xf8c5a5843510ce 0x1a7c36187870efe 0x12241608323084e 0x217c2898442886b))) (q (q (w 0x7742618435009a 0xba42a981ab03ca 0x1bfc3b540db81b6 0xb04360876d009a) (w 0x2b1427884348357 0x6a40d88297052a 0x6ac213882101b6 0x12c029815906de)) (q (w 0x61419c815b0942 0x241c23c8065129e 0x4a410781830bfa 0xcd44a7812916c6) (w 0x36e10780650bfa 0x10d63908323112d 0x20b42ae853f0f09 0x10d2221c4910c4e))))))) (q (q (q (q (q (q (w 0x1942fe894f01b6 0x1de206dc4a1041e 0x36c2a9c75f0646 0x19425085fd129e) (w 0x118422140db841e 0x1b0c3718787090e 0x110e0ad82c10646 0x17f637084870355)) (q (w 0x38453c841506e1 0x3cc09382811296 0x154c22185fc81c3 0x3cc0ac80a101c2) (w 0x128406d800f024e 0xce40c1815b00ca 0x18ca06dc20f030a 0x1b843b6848708c2))) (q (q (w 0x19425082c10d82 0x386107818302b6 0xdc623c84870dd9 0x2de2221c53f0f89) (w 0x1ae440c85fd80ee 0x2042319c7e91026 0x1dc4e586ff8a7e 0x14fc35b485f86e2)) (q (w 0x217c29f87e690cf 0x17f4349485f90ce 0x118436586d30dae 0xb04319885f1646) (w 0x2ddc3e245fd86e2 0xb041b885fd0d8e 0x60c070818502b6 0x2c54e8065041e)))) (q (q (q (w 0x14e2070c0db01f2 0x11c413b86190cca 0xf6c0148111057e 0x101420b84210896) (w 0x24421edc0f90016 0x113c10d855d09fe 0x19c1ed89a30846 0x14fc44887db11f2)) (q (w 0xb6c16b800d0fe6 0x3843f587f50aa6 0x60c03284a10582 0x83c19a81850672) (w 0x36c07c800b0012 0x38643b843481b7 0x1dac1edc4810969 0x1ea2211c6e10eda))) (q (q (w 0xf6c3c244b581b6 0x108c19186e30f0e 0x17f6167855287b7 0xf6c2fe83230e75) (w 0x83c16083030622 0x54c07d88b300ca 0x2afc25a80e10252 0x12c5b184a101b6)) (q (w 0x4a40a9815501f6 0x36c55f84b501c2 0x7f418040658942 0x83e14681ad01b7) (w 0x1da225ac4590d0d 0x1d6a2fec7830646 0x2792319c7750646 0x1e1422c84810822))))) (q (q (q (q (w 0x1a1e36186e30f0e 0x1b043b684b50ed5 0x48445986870646 0x20c4170820f0222) (w 0x19451880e30c66 0x55453983008d0f 0x216c507804c8e77 0x154a3d4c34103c2)) (q (w 0x44442fc9e508aa 0x21de09086e10902 0x1ea634387a91061 0x1e14240841110bd) (w 0x1cec08881210dc6 0x784241820b1166 0x1ea419186c30682 0x38c31988310d0e))) (q (q (w 0x15ca343c0651462 0x19ac2fa854d0a06 0xbc01685b30b12 0x42c08680d501ae) (w 0x18bc31285a30d0a 0x1e0422a84870922 0x1c8c36186e30d3e 0x1ea616087710ef6)) (q (w 0x217e18080c7160d 0x1154306c60d1511 0x2446360876b120f 0xc8c36189070f51) (w 0x7fc17585571222 0x22cc1b8885f03fa 0x6140a58553041e 0x28c4343815b0306)))) (q (q (q (w 0x194319883101c6 0x1dfc2ea893c841f 0x25c0768abd0b0a 0x17dc0ac843b07b2) (w 0x45c08a8609120a 0x124424686230222 0xdbc22a84270822 0x1d4c37187810f0a)) (q (w 0x56c3b887230d86 0x154c1b888b3030a 0x2442213c8310306 0x109c19186c101de) (w 0x60c0ad88b306e2 0x1dfa213c8310aa6 0x83c21345d58936 0x22d2213c0650c66))) (q (q (w 0x1044240877f06ce 0x1e043c284c9074a 0x84011877306de 0x83c0ab892b00d6) (w 0x1b8c4f980650c66 0xbdc4ce87770242 0xc0c16083da8d0f 0xc6c3c384590622)) (q (w 0x1a1c0a9820f061e 0x19431986c31062 0x21da18dc8b3133a 0x1b04077876b0822) (w 0x267403286330646 0x108a1edc31b1166 0x2a4c188876d08b2 0x20c40a9820f0606)))))) (q (q (q (q (q (w 0x267403286330582 0xf6c18d83230d82 0x83e18d83230eba 0xc6e418830d1605) (w 0x14d41b6854503d9 0x23f4482843f09f2 0x104424d86830c12 0x1dfc2408501047a)) (q (w 0x1dec37187810f0a 0x1320f6c7530ee2 0x17f426181ed0646 0xc6c0e7826703c6) (w 0xdbc24283030622 0x20c40718343067e 0x18cc05d88b3041e 0x54c4ce8435157e))) (q (q (w 0x5544ce41ed933a 0x54c4ce41ed83da 0xf6c00f815487b7 0x2c2c3c043db933a) (w 0x1ac2fe869f0ee6 0x99c13281550122 0x83c1a182370636 0xf6c0f688b31062)) (q (w 0x2c2c3b34423933a 0x108c191869d0eb2 0x17f40aa806b0122 0xd0c11b826704ca) (w 0x7b4459820f133a 0xcfc18d883107b6 0x147a0f6c20f1062 0x231432e83d3070a)))) (q (q (q (w 0xbc056859b0b3a 0xc8c34f431b87e2 0xbdc0f643db8d3a 0x7b6418820f067e) (w 0x83e1a082f30459 0x1472211c30d067d 0x14041f8847313d2 0x240436986c7074a)) (q (w 0x8dc12c88bf0d26 0x9c0128481041e 0x44436586c50d76 0x254004815502ae) (w 0xd0a107c31d03da 0x1b0a21ac33f0e4a 0xc9435e420f841e 0x83e107859b8d86))) (q (q (w 0x1cd22cec12902a9 0x17bc03585f91616 0x1cb45af823704b6 0xc02343c08f0136) (w 0x4c186872584fe 0x1ea6113824d04a6 0x2cc242fc2f51659 0x217c009487782ea)) (q (w 0xd0c1a08293061e 0x1afc36781270f52 0xc7436281ed011e 0x22fe107859b0d86) (w 0x1afa483c12702a9 0x22fc107859b0b3a 0x83e2cd88bf120e 0x23c35f87a90681))))) (q (q (q (q (w 0x4841888155012a 0xc9418e86bd0d8a 0x83c0f686c30d9e 0x166e1b388c8841f) (w 0x167644b83250bc1 0x22fe44f83250905 0xd0a488c87502a9 0x54c08184a10d0e)) (q (w 0x12860aa81ed012a 0x1a1e587831d0905 0x24f6371831d0dc9 0x12860f684a11221) (w 0x24460ab802515c9 0x7b24a7c1ed13e6 0x253c18e88851222 0x128409481ed10ea))) (q (q (w 0x17e404a8910929f 0x2556250812903da 0x191e1d283f10c8d 0x7b404a89110941) (w 0x255e07789809223 0x1ac04d8b0b0e59 0x96c00a85ef156a 0x253c0f6823704b2)) (q (w 0x4a4488873512aa 0x2cb457e49558942 0xd04179830f061a 0x2554094873d0686) (w 0x7b4250894f1222 0xd5425689bc85e7 0x73439ec4ab0943 0xc341a181dd0026)))) (q (q (q (w 0xc743c749118016 0xc74350494f8eee 0x241c17949558d3e 0x2dfc5978862920f) (w 0x22e4458806b02f6 0x241c0448955041e 0x2dfa4d1c82903da 0x22e40bd847910c6)) (q (w 0x1ac10788291346 0x241c04489551162 0x89c1a0482983da 0x23e61b888f890c7) (w 0x1fea488c911045d 0x1f7c3de86af1616 0x8dc12d87a90ffe 0x1cec187891100d6))) (q (q (w 0x26c0448abf001e 0x54c41481ed120e 0x218a179c2f3024e 0x241c41482f305ea) (w 0xc943bc42f383da 0xc9438c473b8e1e 0x246c59147a98f06 0x1b6c38d846102e2)) (q (w 0x140438b48298e3a 0x7b410e843490c7 0x241e19282f310ae 0x14043bc846114d9) (w 0xb843c3820f0f02 0x1ea412c869f046e 0xbcc0f6885704b6 0x7b412c869f02c6)))))))) (q (q (q (q (q (q (q (w 0x215c4838325041e 0x215c186834105e6 0x217c50f490785e6 0xbcc42b81ed0682) (w 0x7b410e8435064a 0x10d619282f310ae 0x10d41268253117d 0xbcc42b81ed120e)) (q (w 0x11840bd8a6c886b 0x1c5c280870f120f 0x96434b8237041e 0xb8438e825b0f52) (w 0x94c45f830d067e 0xbcc42b81ed049a 0x6e426c420f886a 0x7d40fd8197113e))) (q (q (w 0x21403f819489b3 0x136626c8231045e 0xc3c186885f113d 0x10d410783410686) (w 0x7b60f682f310ae 0x9540dc80850459 0xbce1b784c2841f 0x8ca488c9490e2d)) (q (w 0x227a4d1c01f004a 0x27024e3c25704a2 0x277e2b5856d0732 0x10ac1a989c10add) (w 0xe224e0c9df0aaa 0x8240ea82890776 0x146c2ba85730a32 0xe2625c871483ab)))) (q (q (q (w 0x10021ddc4610d79 0x89415c49e986ae 0x2966181823c93df 0x2642549c3ed0925) (w 0x21e428e8a93046e 0xfb4345868d0b1a 0x2a6e266851a9323 0x173621c85cd079d)) (q (w 0x62254ec17d0d79 0x22f44ce4abd87fe 0x1c32562c27b051a 0xe942394af7874a) (w 0x295e52b84b695f7 0x130a581c4790e19 0x17442c14b1d89d2 0xbc01688868ba3))) (q (q (w 0x2c9604683de963f 0x2cbe12f81e3113d 0xbd415c822f1339 0x227c598c1df05e2) (w 0x13ba59dc5630532 0x15541a9842513a6 0x14ac38c8a930e12 0x1c2c59d81a70432)) (q (w 0x124c24883e508aa 0x121c2bb868d10f2 0x56c0c3870f0db6 0x14f41818b2f0686) (w 0x1af42b185610532 0x2cf616e8a609677 0x232a59fc2dd0571 0x19643af4b458822))))) (q (q (q (q (w 0x213e229884e8cb3 0x213c36c84550fe9 0x211642287ca9697 0x13ba5a7c2b50469) (w 0x1f62541c3971506 0x1c725a8cb4b108a 0x11543da4b5d85ba 0xa4415c4b638d8e)) (q (w 0x2da6066844896cb 0x15d25b7c0f50bc1 0x70408046618cc2 0x2dd631d84b896e7) (w 0x278425c4b778cce 0x1fbc22a86d293c3 0x1b5c22a87f296f3 0xfe459d869696ff))) (q (q (w 0x12c1174b3b8926 0xc6418b889e9703 0x2ade0498ab69707 0x227a5c0cb810465) (w 0x227a5c2c26704c2 0x12e25c3c2e305c2 0x38c0da8a8911a2 0x132c2b382bb0572)) (q (w 0x2e2642b88e3089e 0x104454486690a75 0x78c0ef82328cd3 0x2e360798ab49717) (w 0x21640948127114d 0x2a0c1f04b8f81f6 0xd441fe4b9195be 0xd441d8882087fb)))) (q (q (q (w 0x2e562768b189727 0x2e5e22283930add 0xb5c57e81f51629 0x23ca58ac33d05b6) (w 0x23c47348f381e2 0x2e66093815891cf 0x2e640ca812902b1 0x2e6e1b389809733)) (q (w 0x2e7609481270329 0xe9424d884308e9 0x12b423485689087 0xd6e1aa84b106b6) (w 0x104425e88d1087d 0x116446144b18936 0x18244828a890a6a 0x104429f89270d06))) (q (q (w 0x2e7e18e878c9187 0x5fc3874ba18eea 0x120a0b3c1670d2e 0x215a241c26704c2) (w 0x3ec56c48b19162 0x2116427884495b3 0x20c233cc0130cf1 0x3f44c2484f90ea)) (q (w 0x28e61ca8a3890eb 0x2b6a525c3551495 0x64c2514adb90b2 0x2e5e2338b968947) (w 0x2ada254c4a90cd9 0x63c2e1466d8012 0x277e47889de8b87 0x2e524e8c01f13a1)))))) (q (q (q (q (q (w 0x6bc4c34ab7834e 0x129e2538a08930f 0x29226ac4a509a9 0x215a051c0a30012) (w 0x119c53840a5909e 0x213e0d78a7e88cf 0x2402504c28f1589 0x9240b949018136)) (q (w 0x29c649c8b9082e7 0xd9c1f7807707a5 0x64401d868094ff 0x11bc05f80ed050e) (w 0x2a2429d853508e2 0x298201dc49b0822 0x14fc2c740bf85d6 0x1044246458f9516))) (q (q (w 0x2b1603589288d03 0xcf25c8c9270f0d 0x12fc5034b9585d6 0xfe43bc4ba38052) (w 0x216a5d2c1850d3e 0x14ac256821915fa 0xb5c19e4ba78a5a 0xb6c16b8afc9753)) (q (w 0x2eb61a885129757 0x2c625d7c47915fd 0xa3c15d4bb18996 0x2ece5d58afd067a) (w 0x84449b8a3f11d9 0x70c4778231035e 0xb5c42d4bb58466 0x12bc2944bb785b6)))) (q (q (q (w 0x2d42954bb9895a 0x2ef61c0844a9777 0x864106888b109d 0x70c0db88ec909f) (w 0x2efe00f82bc9117 0x6225d6cbad09e1 0x4745464bc1816a 0x2f160e189de9787)) (q (w 0x2f1e4808b930705 0x13ca5e4cbc50579 0xae2279c4c31466 0x166c35c4a3394e6) (w 0x29ce04a85ee8b37 0x2e6a487c90f0879 0xfb43874bcb87da 0x3c451a8a8c979b))) (q (q (w 0x43c0548136979f 0x2f4603685848153 0xcfa5e9c0710159 0x76c2b84bd5976e) (w 0x2f66270856a97af 0x2f6e56e81c10329 0x2ad252dc47b14b5 0x1ee25eec0f101ee)) (q (w 0x17825efc6ab07e2 0xae25f0c0990126 0x9f415c4be3954e 0x15ac14882ba84fb) (w 0x202c266881897cb 0x2fa60098ab497cf 0x9341298af10022 0x4400985e297d7))))) (q (q (q (q (w 0x2bc6129824d15e2 0x2fb63fb879705ae 0x3400880130be5 0xb5c16e8bef900a) (w 0x13225f8c1e1049a 0x3c451a437f86fe 0x26c5ed8bdd1176 0x2fce2808a6c946b)) (q (w 0x2fd63ed8a890f95 0xe9423a4bf78fe6 0x2fee29f87d697f3 0x13f25fec8fb08d1) (w 0x19415d4bff874a 0x1204414870e9803 0x178438681230db6 0x2c5411780210092))) (q (q (w 0xb7435e81f5176a 0x2ee41608bab066a 0x2c6c45e4c0384b6 0x77c58c4c0584b6) (w 0xc3457e8c05180f 0x96c5dc88bd14c2 0x1c244e58696980b 0x302603588e900fe)) (q (w 0x7d41758ab1045d 0x302e2308b229563 0x11e438d871d1236 0xf6404f4c0d8e1a) (w 0x8c405a84c11812 0x8bc29682e3039a 0x30345c381f51562 0x56c1b7870d08f2)))) (q (q (q (w 0x96c38b86bd0582 0x2c4c5834c0f8e76 0x304600581ad03ea 0x303c6088b871819) (w 0xcd435e82c102b6 0x20d42af4c0f8e76 0xd0c5078baa906b 0x304e12d8bb903da)) (q (w 0x303a60ac0c50255 0x8ba601cc131806 0x3012607c2f5180e 0x303c0094c039806) (w 0x2ee458a830f061a 0x287a602c0c504b6 0x96c45e8a61181e 0x1ddc0898b04981f))) (q (q (w 0x6241ff87730f02 0xc943bc86e302b6 0x2c166018c0507ca 0x287c27683f70c55) (w 0x1e1a1fbc8bd0606 0xb841b88c179682 0x79455888bf0f0a 0x13fc36183f70582)) (q (w 0x1de4582852d0a56 0x268c60183250dc6 0x2ac6602815b04b6 0x11e445f82e1182d) (w 0x7d458c877703ca 0x1b0c3bc82c10f0a 0x2ac418888bd0602 0xc9412d815b180a))))))) (q (q (q (q (q (q (w 0x2ac606380c51806 0x10d45d582dd109d 0x96c5dc83430682 0x213e0fa822e886b) (w 0x96c5dc8bab0566 0xc645e08ba6960b 0x8740d681a7176a 0x10d458288bd04b6)) (q (w 0xe6c0194bb59806 0x6dc5c081a08067 0x22f45da830d15fa 0x96c4d18bb9160a) (w 0x3fc60184351562 0x10d412d89a31562 0x96c58d40ff9806 0x2ac648488bc8737))) (q (q (w 0x96c0d381b90736 0xe6e1f788368373 0x2c1c384650ee9 0x1e041d28776870f) (w 0x28b427f8af4906f 0x231447e883709f6 0x132c1c3855f0ce6 0x8c3c0869f1632)) (q (w 0x8bc11981eb010a 0x2dc43c382c101fe 0x22f412d8bb91822 0x300c19281b9143e) (w 0x2ee45d688ec870f 0x71412d8b1904b6 0x2ee46088b71070e 0x6e450f88bd04b6)))) (q (q (q (w 0x13c21c3cc03064a 0x8cc0e28b1906e6 0x2dc41c387730132 0x6e450f88bd1822) (w 0x300c192825b1772 0x1ddc23c89928373 0x132c230855f0a7e 0x1e1c3c28b190ef2)) (q (w 0x4c45e82e10582 0x56c12d8bb9143e 0x300c19286c3086a 0x6e40fd859d03ea) (w 0x96c1888ab086e7 0x794607438783ea 0xdcc1c38abd0a5a 0x300c192843504b6))) (q (q (w 0x14fc33b874886e7 0x1e1c3c283250eee 0xb040f2801305c2 0x2e2a33bc4cb064a) (w 0xfdc50f84ff1776 0x1de40c48677117a 0x10d40ad825b1772 0x1dcc0dc859d0d86)) (q (w 0xfde60183250dc6 0x7d43c0825b1632 0x300c192837303f6 0x1e1c5d8839a8cef) (w 0x1de400982c105c2 0x61c1c388bd0d3e 0xdcc3b986770622 0x2ee40fd81f50b3a))))) (q (q (q (q (w 0x1b0c21a815b04b6 0xdce0dc8c03064a 0x1245838a090601 0x11544da4387801e) (w 0x1dd423c841101d2 0x33c4c587850eee 0xe1c2ce809f0246 0x22f43bc8b2d039a)) (q (w 0x10d40ad8311030e 0x300c19286c301fe 0x96c118822f0372 0x19de0468188819f) (w 0xe1c50f830f180d 0x8c41178c03064a 0x2fa1c3c25b06e6 0x14b41fb8a0709c2))) (q (q (w 0x19dc1c3809f016a 0xdcc1178231019e 0x10d4192825b0f02 0x2e9a05fc1b91806) (w 0x33e12d821d061a 0x13c424f83510dbd 0x6dc12d80cf147e 0x2cf45d941b98386)) (q (w 0x2c54024809e86e7 0x2ee429080cf0372 0x33e0e081b704b6 0x229a0dccbaf0bd5) (w 0x12404f8abd0246 0x7046018435162a 0xdcc44580cf0a5a 0x8c45dc80ff036e)))) (q (q (q (w 0x33e12d80bf045e 0xe1e187830d15f9 0x1f1c3f48a370fb1 0x20b42af880d1032) (w 0xfde31186270c12 0x1fcc3fa89e70fb5 0xfdc24886cd0f96 0x132c56888f916a2)) (q (w 0x2d4286852d0cb6 0x2eac0888187011a 0x22f458a80cf0582 0x70c1b9888b070e) (w 0x2ee41178231036e 0x300c21a815b04b6 0xada067c0bf01fe 0x22f41778387036e))) (q (q (w 0x2ee406781f51756 0x2fe05f80ff04b6 0x2952067c2611679 0x28fc50b856b0856) (w 0x19e407fc26709da 0x33c16e88f11412 0x285a1b9c0bf133a 0x10d616e83f7954a)) (q (w 0x216a24fca3f061a 0x33c278cb85064e 0x94424849f04ce 0xb741b982bb0572) (w 0x36a290c0bf133a 0x130206dc00f018a 0x36c080844106de 0x99c0e58521061a)))))) (q (q (q (q (w 0x944248a17093e 0x33c1b982bb0572 0xdce05f899d05ba 0x62224fc3270bc1) (w 0xa6c2a8842f027e 0x36606c81888537 0x27143af835f1691 0xa6c14e80d9082e)) (q (w 0x1a743b6875900ea 0x3660ad83270d82 0x156c22e82d5110d 0xfac29384cb0ab2) (w 0x13fc282850307ca 0x20b430284fb07a2 0x171c2e485cb0c92 0x1cc48d83a50446))) (q (q (w 0x1c5c34b871d0e1a 0x1c0438d87090d7a 0x36438386fd0e22 0x14c0278045129a) (w 0x6d414281eb013a 0x36c080836f144e 0xaec01281cb035a 0x1ce0d4899d0572)) (q (w 0x1cc18081250311 0x27624f872080e7 0x8dc19f837300e5 0x9404e833d04d6) (w 0xb5c15d80db0572 0x6b4504830d133a 0x99c49d4073817e 0xa6e230862a81b3)))) (w 0x2fc130826709e1 0x3eb80e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,127242025229758921382625287),(25,128104380047494),(29,276898478962457506218146157910980581873304172648218649),(31,124824321182498850242396171),(38,131954348769326),(43,16616688715103144019930474951534026758),(50,14429921439),(57,132504104640670),(60,12322888959833724805134),(67,968388282986668167),(78,783713206380085382),(81,927837191354318991),(82,105565331275919),(84,3167086949730206889318536343312767618132377617),(95,132504104591518),(100,972895730300936330),(103,1121528811319910573),(108,1085473625686335657),(109,6936777508117518934163),(112,7932883665451243094150),(127,9187564022332774604969),(179,86871082803233),(185,34156102417208352006447121),(198,80273610948643),(200,1378131176279400466),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(213,5030515482480091616695242124017696),(217,194620672491619),(220,2961573514087466152907283382927386),(228,819750800968704134),(229,1035923583082487942),(230,1035927981128999046),(233,7302553858654636807934968194465862),(234,4237642502641024136902981601790237691821367330),(246,1491104),(247,13872496542212319518776),(248,1342097980676988938),(249,1342130966160048171),(251,792729753295634571),(254,95669055742090),(263,788223404620783751),(285,1080959577744744497),(286,1711429987989159996),(310,7084346957107501006992),(312,1080969475564880016),(313,864778550032515136),(316,247614002861602096447494873094),(318,828762948898177171),(321,100067639189650),(333,36573990976944605149503513),(354,136343804387383),(355,1085492868750647503),(359,1116992769656299574),(371,136352328261814),(373,136351858475181),(377,15571148966),(397,279798327856874156190974746638),(404,1751935443043467294),(423,108208048433037489554079782),(429,16711983318),(439,227),(440,10469777501),(441,136905372475550),(442,127008090284233),(446,1040450275608019079),(447,8523413693231168536710),(451,8412584596255299461288),(452,108207347069409139836108830),(461,299612925157396172342818971665),(464,9150404751430072582169),(468,96768768458795),(473,100616790917270),(475,1630361895557636173),(477,711635268088307742),(478,1715924790516842528),(480,8412683685340961161351),(482,74962293182703809416749256),(493,100067236249616),(501,132504104607902),(505,58654639770331819623806554943829327901),(507,9187523489936128270516),(510,132505044328590),(519,932341891634380945),(529,106115221594272),(531,6936809037713091338399),(538,1121523863517585588),(545,113257818792014),(562,118210788769938),(563,136903627759817),(577,8892199938323725557814),(578,100067437764751),(580,1810588),(581,12987016787981636993041),(582,29319808829438021958082586),(587,279806791223253363306877288480),(588,127006881423459),(590,2028466290842674116885172300431366),(592,1040457423172321486),(593,29922832695026112912244742),(595,279807395206457740615961870370),(596,297140974714950986839901093940),(600,284758551601751309140934049814),(602,4464630029828477083673),(618,2454431560583041301546289728946210),(620,54408155924789064631459870),(622,13282196222757367775272),(623,13282196226605859799080),(625,132506655072457),(631,1080992019110232232),(633,9150666051479267508390),(634,8458680984928181307452740560707666),(647,16108069068),(648,16108069036),(649,15906472108),(665,95665632747566),(675,7895990143215137570841),(678,13724918087124272185396),(681,12215238752),(682,16443408564),(696,103916198355110),(701,14351864145614343323654),(702,8486466158039661658246),(703,14499438098204019736582),(704,14647012050793696149510),(705,14315123789751604543522),(706,14942159955973048975366),(707,15089733908562725388294),(708,15089887040847405711394),(709,1085463728873414798),(710,3481969),(711,36574249204355436173115448),(712,3547439),(713,3984911101120263831612),(714,11252964273515818975266),(715,14647165183078376472610),(717,41208988833452060747970124850833653774),(718,819742003399049350),(719,3547409),(721,3547417),(723,34156102444242593550434321),(724,3547421),(725,3894450449049226951034704253599758),(728,3547423),(729,14794739135668052885538),(730,1801475038944542750),(731,128452353245149422426865676),(732,3187043),(733,247603725590029681966163705866),(734,788223404419539083),(735,14647165200672710262850),(737,19948973322278186973741062),(738,3350827),(742,26599578134329822517215302),(743,972895730972352647),(744,11326751249810657181730),(745,1801469541252227090),(746,8486321992267675230262),(747,11326751267404990971970),(748,3547447),(750,1085463729074946190),(751,14942313105852063088706),(752,711649014735487006),(753,1035908187906162790),(756,3547457),(757,80273610948722),(758,2028448957264014187361744988487686),(759,1080944184179867760),(760,702641815480746012),(761,1116972981198831736),(762,15052993570294320398402),(763,1022601344229814078840305811543),(764,80273610948714),(765,1121502422705299616),(766,131953610571888),(769,3481935),(772,3383639),(774,284755528881373903497283764246),(776,3514711),(778,1508759207657799760),(779,3416411),(782,3514715),(784,100949254004974105169363023),(789,3984933617467656503325),(790,118209178165313),(792,1562793056464879630),(793,117659959410774),(794,3023207),(796,3449191),(797,3481959),(802,7932919694248597602358),(803,279807093823638639888784769041),(804,3416427),(806,32342381650910976496189482),(808,132506722107595),(812,1117010367009726510),(816,203967192465468),(817,1616856045618741298),(818,3449203),(820,34760233285634986286137366),(822,7933036814229268979851),(824,932356186829086859),(828,1026919683100868776),(829,74959230455665290903863326),(831,968356393055805575),(832,284755528844466903997535723546),(834,3416445),(835,864791196094267560),(840,284757342233196325944452268046),(845,284757342233196325944452268058),(863,80273610948632),(879,114363102494918),(895,8121131114),(912,783706608773414958),(914,846776247157735571),(916,916140918149508289393339285568),(918,927821796849270862),(920,963869287847886934),(922,80273610948698),(924,80273610948704),(925,12215107680),(926,127008962691278),(928,1715933587616579658),(930,34156102421726246828736538),(932,12765628834200219279389),(934,202867680837692),(936,4280153591237505941552),(976,7932924197847889485967),(980,131953610440816),(1037,783705507583754289),(1038,8523422700980246069390),(1039,113813010628689),(1040,113813011112078),(1041,3383655),(1042,1117019159009239136),(1043,64986515028774858806935695),(1044,614066017811244444944894771225),(1045,136355548889177),(1046,3449209),(1047,3088753),(1048,12886393006),(1049,13577312604388730871887),(1050,36573843403009611417452576),(1052,36574286124865180886564896),(1053,13872496542763753201752),(1054,34156139369260888915304480),(1055,36574286196931022469922886),(1056,8855473062466563088465),(1057,2332742054721546701969483549163546),(1058,14362288217),(1059,74962256293719262832951494),(1060,9187564044322335940742),(1061,8412692695292820635790),(1062,3023183),(1063,96768768712870),(1064,1080949679992873053),(1065,114363101986887),(1066,8486322025257252274310),(1067,12886392990),(1068,968374535870169230),(1069,810743601982406702),(1070,936862535705477259),(1071,103916265398441),(1072,15503769766),(1073,86869002788894),(1074,36574175489444981777039408),(1075,79172958330896),(1076,1121528814205984944),(1077,1044962122311065775),(1078,3121505),(1079,932341340871843994),(1080,963850593868234838),(1081,6715330993791345016878),(1082,968374537145409671),(1083,32342344752912628822712334),(1084,3514721),(1085,1085473625417785504),(1086,3383643),(1087,2892123),(1088,86322065752154),(1089,1715922041670615066),(1090,864771402066083904),(1092,1040449725382910154),(1093,614091105974070521880817033383),(1094,1117018616098898066),(1095,5866722219609308266574),(1096,1117010918846414994),(1097,3449175),(1098,3088727),(1099,819735405792378934),(1100,1040432131183337622),(1101,2892119),(1102,932341891634380959),(1103,810742502202261534),(1104,788217906391629963),(1105,7084265876919165763648),(1106,716150965162065966),(1107,824241204979908742),(1108,87421577379930),(1109,788217356300238987),(1110,96217938968715),(1111,12215107631),(1112,105565331251278),(1113,12215238746),(1114,27808651527896491276943374),(1115,106696891032379381192032336),(1116,12886392928),(1117,932341340804694166),(1118,1085473625686343855),(1119,819754099772031134),(1120,279806791223253363305534980113),(1121,4665253825089956591067955336806422),(1122,3383631),(1123,2892111),(1124,29319698108434585984573454),(1125,27808651550416138681237526),(1126,34760011924706101771681818),(1127,86867257745438),(1128,2941271),(1129,31435871735624143372337174),(1130,1044962120432017583),(1131,1040432130981970062),(1132,126450683011155),(1133,96218408665227),(1134,105558955417664),(1135,783712101432008750),(1136,12886327454),(1137,86868331618334),(1138,63228831621216),(1139,96768768598155),(1140,113811266068619),(1141,1085495067303862445),(1142,74962293209726508034556072),(1143,869295345141883022),(1144,16711983288),(1145,101167351980179),(1146,32342160285473544350515214),(1147,8855414550312466382990),(1148,1278045),(1149,131955691233424),(1150,3383659),(1151,36574249303445074409619530),(1152,932353986262196362),(1153,113812742193290),(1154,3383667),(1155,36574175493945280184918033),(1156,1085469226834428073),(1157,828762948696793235),(1158,3039601),(1159,36573843362474464784089110),(1160,13577515269119130599454),(1161,963823652343128097),(1162,3122240455364105195389349438561857214248787978),(1163,703177750965524787600633831443),(1164,13872496542762679066649),(1165,1116979576859156510),(1166,3416435),(1167,299616552599090951114170499154),(1168,74960005462111319493115934),(1169,34760417784597621097512998),(1170,3121521),(1171,1711434386572542012),(1172,87421510336535),(1173,932333094467453063),(1174,1711431637323751453),(1175,1589837195895308344),(1176,2454451367624149555046293497446417),(1177,864779649812750480),(1178,3481963),(1179,103915594293390),(1180,96218677321870),(1182,105565331357724),(1183,932332543839166510),(1184,1693481565412073560),(1185,9150449786876590481433),(1186,8486470663288824971407),(1187,8486470663288824971398),(1188,1657386792460615728),(1189,8486326530506415587462),(1190,1040449725315760270),(1191,12886392922),(1192,936862535503962271),(1193,932356184748441735),(1194,105565331259408),(1195,240186967199489090454523478041),(1196,36574286205935472274456632),(1197,1116998273120764077),(1198,1121523865866666196),(1199,1080969471000928320),(1200,13872496542762007986201),(1201,1121515066820534441),(1202,932356186829086879),(1203,1035929630799093894),(1204,69519986919886462005698694),(1205,106115020226720),(1206,136904768684244),(1207,720663361889640587),(1208,136905573728361),(1209,977398780709625990),(1210,3023201),(1211,693282995252667918627511648273),(1212,828762948696940713),(1213,34155733486843123370377230),(1214,1630365194696540234),(1215,1121528813870252208),(1216,29319698144468883111936022),(1217,104576031414278396255133725),(1218,824256600088952967),(1219,8892375597952793968813),(1220,299615645461932312132019552281),(1222,114363102093451),(1223,29319845736440270149648410),(1224,943368647542740913183634718799),(1226,29319698112943136233275424),(1227,1035925232752582790),(1228,936862535235526815),(1229,29319698108436787558088721),(1230,12215238814),(1231,932332544376094859),(1232,9187577559523492823249),(1233,96768768532615),(1234,113813011087441),(1235,8486479672687237652682),(1236,128106058031264),(1237,118211593576519),(1238,896317493198766215),(1239,109413756493959),(1240,8486331036855090659496),(1241,29319808793404826892607514),(1242,29319845722928921511723030),(1243,1044962122311065769),(1244,1121523315976364201),(1245,202867680837724),(1246,8560329705974331457736),(1247,1121530463808970968),(1248,75264487744119317680521383),(1249,29319845722928921377816598),(1251,8892141388779454971934),(1252,36574286156395326617550880),(1253,264948488252807814147404341262),(1254,240188175867049786649616834577),(1255,106115221553213),(1256,7933045820878834753671),(1257,1040450275608510671),(1258,1121528814205984976),(1259,1612380482799722594),(1260,1121530462130938039),(1261,7932870154652696526982),(1262,12322888955985366491143),(1263,9187577558973266985127),(1264,1715928639545819174),(1265,208923115028572),(1266,27808651554922487624187926),(1267,299616249518986732073845473305),(1268,959381633421082768),(1269,34156102421726247030218812),(1270,2170475350252355925755882562535503),(1271,6789226075725338370219),(1272,29319845736440270149992480),(1273,819742553758810166),(1274,1562792506373488654),(1275,299616249518869623641804767264),(1276,34156139369251542462447686),(1277,6752292044734167334958),(1278,12618009843415447429145),(1279,792729753094414482),(1280,36574249204355434696605725),(1281,1544798451580813394),(1282,720663361621205127),(1283,1049465169229701254),(1285,72542670448848202592682128),(1286,1666430276203339874),(1287,132504104575136),(1288,1657386792460812368),(1289,75264524642109967228846280),(1290,1040428282691272873),(1291,1121523865061171383),(1292,1558295504352436253),(1293,3039579),(1294,118211594076231),(1295,869298644146520118),(1296,14020070494803673833564),(1297,118761684885575),(1298,118761685942470),(1300,1121523315976626377),(1301,127558852821063),(1303,4280081522647009304593),(1304,117659959222411),(1305,6789226069126523510922),(1306,7637780809464249835658),(1307,103367400792108542938767439),(1308,14430118089),(1309,136904768422005),(1310,1040450275608092807),(1311,1121502422705299632),(1312,8560329705972183711912),(1313,136905573728345),(1314,9187564044325960188108),(1315,1121521666105204940),(1316,8560329705974532849870),(1317,136905372664009),(1318,1121515068699639988),(1319,1121521666038046921),(1320,75264487744119319828267208),(1321,100616455241875),(1323,35063091988392191936053318),(1324,1711471769833791580),(1325,29319808829433623911571482),(1326,35063091983885842455773222),(1327,13577312603838975057999),(1328,106115221553325),(1329,134702389682322),(1330,1080992019110232241),(1331,1044962122311327951),(1332,1121515068766748853),(1333,12987016787981905403921),(1334,34156139337730741036646417),(1335,34156139337732942207516704),(1336,576949579437753854169768378502),(1337,72542006253456163523870832),(1338,9187564041576107335884),(1339,14564352146),(1340,1040450275608486035),(1341,1040449725315375251),(1342,74962256293719262833090758),(1343,100949106403997718168330257),(1344,693273019548548698589418889223),(1345,70428415436174596618125454),(1346,1589832797848731696),(1347,34155991763778151360233489),(1348,12618090910408166268950),(1349,12618090910408166268998),(1350,824246703410593939),(1351,9150368735829206351897),(1352,101167352037427),(1353,12987016787981905813536),(1354,264950301641537240492568870991),(1355,2974031),(1356,1121528813870399686),(1357,13577348635934797389872),(1358,711622071800832030),(1359,72543260848257297793810571),(1360,16443449524),(1361,106115220611121),(1363,98416425255046),(1364,8412683685342639022215),(1365,1121523863249158325),(1366,4280081522647009329181),(1367,532376786146502467953674535046),(1369,1040432681274695830),(1370,788210208669253766),(1371,136905372336297),(1372,8486322025255373201542),(1373,968361341193633882),(1375,118208238706835),(1376,1040455773166624934),(1377,1612398074918617126),(1378,87421509361679),(1379,75263602093174969743147056),(1380,15369437304),(1381,125908511481958),(1382,69823399074509323402207383),(1383,132504104665261),(1384,128107534688406),(1385,32342566145363964701524006),(1386,127008760782983),(1387,8486326528305781694598),(1388,824246153117778006),(1389,6752224487990373728342),(1390,828762947891486858),(1391,1049465171377447046),(1392,4787213223945863495938016134922379),(1393,1035947225669755014),(1394,96218408771726),(1395,896312543517196423),(1396,13577312602188029493265),(1397,1585320401054203933),(1398,12322934001327489499150),(1399,810742502202163314),(1400,69521647212432485109850214),(1401,68915892971992665942253714),(1403,711627570298839070),(1404,824254950485901447),(1405,12765628834750780792858),(1406,8412526042313250930856),(1407,299616249703458678613349761050),(1408,284755528881373903497283764250),(1409,86867928915998),(1412,1661872248267030542),(1413,34156102417216048050872334),(1414,172125251742182844567692492975357188142838046574256158),(1415,864790096045736000),(1416,7084360468456138932288),(1417,8892118868581959295122),(1419,7084337941660231131200),(1420,132506721845420),(1421,103915661418662),(1422,1121523315976249510),(1423,16617053857904990317674203731435069449),(1424,287236849531992826346637746214),(1425,36574286124867380446691360),(1426,936862535503962257),(1427,32342344752912628822786065),(1428,8523260545002160480320),(1429,8486466149785069477952),(1430,101716571013289),(1431,70427050246509851623694366),(1432,8597034019845106376862),(1433,833262149740863630),(1434,1080977166776803345),(1435,510079356742988642881586864160),(1436,87421577379936),(1437,3925270116891176577872578122796649318992576542),(1438,1121502422369697965),(1439,1121502422369714342),(1440,36574249231379230879907865),(1441,136345952141401),(1442,34760011924705551143452694),(1443,9150634525731381903510),(1445,16643727447),(1446,74962256289185970887524398),(1447,6752314571529672384654),(1448,16644751449),(1449,1860030631871332366),(1450,69520060742900351029821599),(1451,25577393810342749760629556947743772732714110763015),(1452,12322906976431257542726),(1453,12322906976431257542670),(1454,7121276478998868590622),(1455,788217355763310608),(1456,788217356300238983),(1457,963883576465236046),(1458,1103483076057931942),(1459,968365739173101703),(1460,972895727415115923),(1461,279806791223248854756226211866),(1462,6752296552182353936526),(1463,64986515024269059350904862),(1465,64684283645935393157865618),(1466,1914087023150120998),(1467,1670892643272114214),(1468,7114268759),(1469,299616249703458672563888324633),(1470,12986944725439192760337),(1471,7651139671),(1472,96768768655499),(1473,7121294485151041167390),(1475,9187347845151808798750),(1476,338959955620390252054846162353665193205790),(1477,128104850071694),(1478,64986219880867479893917830),(1479,968374535870070918),(1480,114857103268168691809222710),(1481,113812943519882),(1482,9150454358654328373421),(1483,1121514518809747640),(1484,752188559012774022),(1485,255044967790932805512935505942),(1486,91819892498566),(1487,117660629778487),(1488,117660630564950),(1489,128106460790951),(1490,58337386136415646721384502),(1491,72845455328595368381579310),(1492,869298094457921712),(1494,9150652541780165492904),(1499,7121276478999942758446),(1500,16175112368),(1502,69521204589668203077222534),(1503,828762947891355783),(1505,824246703410618515),(1506,75264635363083714307678375),(1507,569517103240364572985693126790),(1508,75264635363083714307678358),(1509,279805582297415733729370046486),(1510,711630868967972894),(1511,828762947488833683),(1512,1002755310541218761608228102150),(1513,673463562802440916150167601159),(1514,58337607596431973335433262),(1515,851281496925151401),(1516,1121530463808970936),(1517,6789226074074862731402),(1518,6752296548333794738314),(1519,927820695659610193),(1520,7637740263321761865758),(1521,6789226069126523469958),(1522,9187523484988258820246),(1523,1117019159076413545),(1524,564555066033151200969620537478),(1525,8412584591307564245134),(1526,69520060747404500412448832),(1527,1116991675178483832),(1528,7121276479000144109688),(1529,34156102444242593617543185),(1530,12618536779965952360470),(1531,1540348726748053526),(1532,12765628834200420999194),(1533,117655865303126),(1534,8855414554161495736464),(1535,13355924648408021327914),(1536,968374537145278614),(1540,239587866379723283555255311893580468191262),(1541,36574286124867378299011097),(1542,74959230424114253378338841),(1545,132504104591520),(1546,711654513434615946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872088,get4 s1872088 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872088 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6c48d83bb1559 0xeee38e86db0e1e 0x2edc22ec327113d 0x26741a18a0f05b6) (w 0x127e1f58073017e 0x56c3af84790355 0xdcc05f83270eba 0x1c3a0d5c49f07d6)) (q (w 0xb040d586bd181a 0x6ae24f815b06e6 0x6ac530845d10b5 0x1ce1f58073017e) (w 0xcf40d38b311631 0x2fc4ce807305b6 0x121c591407387d6 0xf944a440bf88c2))) (q (q (w 0x126c4f085748357 0x12044f343738a02 0xc240cf43eb8226 0x201429f880088bb) (w 0x17cc29f8aee893f 0x127c00680110026 0x44009819a89e3 0x13ca255c4ab001a)) (q (w 0x9ec33c45218386 0x171e00981948aa3 0x93453045c98022 0x181621285548b97) (w 0x1fa232dc53f1029 0x1a3a33bc6fb0902 0x16411e81350b52 0x89419e40598612)))) (q (q (q (w 0x1c6c25a871c906f 0x221e192870d0d7a 0x133429b890d0a35 0x80c2dd490d8936) (w 0x165c2ed830a9277 0x1b6c19286e28617 0x21e458184928bb7 0x1a5c1fc851d0cba)) (q (w 0x61c03987a902b6 0x262e0f688570e76 0x264e24984790eed 0xfe428e865d10f2) (w 0x1cec4c583250d3e 0x142418485db030e 0x1ea40f6815b0412 0x264a104c85700e6))) (q (q (w 0x264e1fc81ed02b6 0x15cc123828b0615 0x11e4145c5011292 0x1dec39187810eee) (w 0x18942c6868507f2 0xcac34f89930c52 0x61c10480730f52 0x7b442b85db0e76)) (q (w 0x1a1414587168617 0x124c31486250b1a 0x1bf4104815b0656 0xc9434b83f90e22) (w 0x176c39d81870616 0x215c03987a903da 0x1cec18583251606 0x1c3419287768517))))) (q (q (q (q (w 0xa2c4c9c4810617 0x1e1429f8786938b 0xc9448d871a93c3 0x94c19e49e793c2) (w 0xc943844a0985c6 0x221c3854a278ee6 0xc943bf4887864a 0x4b40c44a2d8e2a)) (q (w 0x92a52ac1ed0516 0x1474125c1d70b2a 0x1e022cac3ed1066 0x295405385950a02) (w 0x22bc19287230ef6 0xa2c18382090656 0x56c54986290b1a 0x1cc3d489c503da))) (q (q (w 0x1652552c73b10ae 0x82419588af10c6 0x18a42c6828b060e 0x27140f6815b1526) (w 0x1cec42b80730f52 0x165655287110dfa 0x7b42ca80a70311 0x103a2cac28b025a)) (q (w 0xcf45c3818903ea 0x2a964ce81ed10ae 0x4b42ca8a2713ce 0x1af24f3c3030516) (w 0x15cc344882d1232 0xc0c552871d13ce 0x1cec4e2828b025a 0x24663818595144e)))) (q (q (q (w 0x267448c82590311 0xa2c096885703da 0x1a7c1fc8a6e9233 0x14624f3c23704b2) (w 0xe7440f851d0496 0x8c40f5878109f6 0x163452a80a7011a 0x22bc311862911fa)) (q (w 0xa2c18382090656 0xc944f3877b0e46 0x1ea44e2873b1232 0x215c0f6815b00e6) (w 0x8262ca8a27133a 0x28242ce8a790399 0x11843ba8787010e 0x23411986c308aa))) (q (q (w 0x113c1f283f90d3e 0x23a410484910926 0x56c48c832513ce 0x215c03987a903da) (w 0x289c39d89c50606 0x1e02043c99d0b2a 0x1404104c717064a 0x1cc3d480870497)) (q (w 0x92c3d4408790ae 0x1cea125c85700e6 0x215c03987a915da 0x1ea41f6873a8517) (w 0x17d22cac85700e6 0x81420f81f10b8a 0xd1c09a813308e2 0xc9434b4205807a)))))) (q (q (q (q (q (w 0x21e424983f90d3e 0x1cec23c823d0d1a 0x56c118808d0616 0x215c03987a903da) (w 0x107e4ce8209010e 0x11842278ac70f0d 0xc9434f86c314da 0x1ea40ad898b0e76)) (q (w 0x8dc125808700e6 0x7b44ce833904b2 0x1344516481f90ae 0x1dd42fa858914ce) (w 0x44c208840b00b2 0xdbc3c2830b1432 0x1c8c3b881ed02b6 0x1a0c43e83250ef6))) (q (q (w 0x1ea40438209047a 0xfd4265885700e6 0x163428e851b0716 0x824043823d0d16) (w 0x93445f8285046e 0x176c12c869f04a6 0x1ea4125841f103e 0xc9442b899d00e6)) (q (w 0x107c40f85db1326 0x207c4c985da80b3 0xa42ce4919883e 0x26745f0823507c2) (w 0x13e44718a2c8b3b 0xe74102870b1112 0x22bc2388473119e 0x1c4410481ed02b6)))) (q (q (q (w 0x19b444348898616 0x9fc148859d0ad6 0x132c44481110602 0x146c1f2838b07ea) (w 0x21f447e858d0a3a 0x1a3c341868b0b52 0x1c0c34b8919047a 0x22fc40f85db00b2)) (q (w 0xce41268253066e 0x267420f823704b2 0x215c03987a903da 0x166104824b010e) (w 0x147400d82010b85 0x163414583cf09f6 0x45c08a88c511fa 0x8f43a286830d16))) (q (q (w 0x1cc3d488af0902 0x1654125808710ae 0x82402c8a27074a 0x8f418889908517) (w 0xa2c2ed873b08f2 0x215c03987a90616 0x289c104824b010e 0xa2e383805980b2)) (q (w 0xa2c192877100b1 0xfe4592869e80b3 0x124c1ce8a2707ca 0x23f443c84fb1526) (w 0x56c11e86830d1a 0x215c03987a903da 0x8240f5824b010e 0xc2a145c99d00b2))))) (q (q (q (q (w 0x1cec145830b88f2 0xc2e185873a8517 0x2a4c1f28b25144d 0x56c4ce873b0926) (w 0x215c03987a903da 0xf3e1fc84928717 0xe741c586970e76 0x8f434188fd09f6)) (q (w 0x1cc3d481ed02b6 0x7ac125808710ae 0xa2c19280590412 0x1c745c3833c8497) (w 0x1a5c39d848b08c2 0x56c1888187103e 0x215c03987a903da 0xc944ce805903ea))) (q (q (w 0x264c12540598516 0x8f202cc0590bb6 0x16431286850616 0x21c42b80730f52) (w 0xa2c19286bd0412 0xc34132889e80b3 0x21e19f8343061e 0x82626c824f113d)) (q (w 0xaec15e827b036e 0x1a5c04387048497 0x2ab4517815b02ee 0x5d404386968517) (w 0xc2e0bb870502b6 0xe2e0fd8c090461 0x8f41fac9251291 0xc4c13d8300883f)))) (q (q (q (w 0x1c5c1c5870c8b2b 0x18a42c689108717 0xfe40bd84930b3b 0x1cc38c8701047e) (w 0x9942a845db91c2 0x61c19d870384be 0x1c4c18885db0d2e 0x124239dc05911c2)) (q (w 0xd9421e47a987e6 0x151431184a70c12 0xa2c248862b0812 0x1c2c38a8455136a) (w 0x38c07e83bb09d2 0x6f401882bd03d2 0xc0c1878551039e 0x1c1c3898703067a))) (q (q (w 0x1c6c03987190dfa 0x1c3c36d817100b2 0x28ec38e40318d7a 0x7a618189270aee) (w 0x1a1428f84cb067e 0xfe431486250b1a 0x1a5c0c48a6b047e 0x1c3c39d86db0062)) (q (w 0x1cc38c87010d7a 0x86a018c71b11c2 0x1c0c031868513c6 0x11842ae86970cea) (w 0x246c5c185510bb6 0xb7416d88290e3a 0x16438d80310582 0x238435e870f0e26))))))) (q (q (q (q (q (q (w 0x176c0c386968063 0xa2e47083110682 0xae2095c12b0601 0xc3c00682db037a) (w 0x1c4c02c812b061a 0xb5c44f412b8bc2 0x61c12f8265010e 0x4ac14585db0d2e)) (q (w 0x1c3c02c85e10062 0x1a5a018c8e10d7a 0x49418087030bb6 0x238438980590622) (w 0x29ac1fc859c8257 0x1c4c02c87030d2e 0xd9611b80730e32 0x6244838b5d067d))) (q (q (w 0x1cc38c870f0d2e 0x25345b587088777 0xaec15c81010396 0x97c132889f05ae) (w 0x1c3438b85010776 0xc0408880510092 0x1cc38c805906ca 0x5c411b800911c2)) (q (w 0x1c3c018812b0db6 0x1a140f443658d7a 0x1a5c535871b0c4a 0xcdc44f808703c6) (w 0xd94186830f0666 0x1af4387812b0db6 0xc447080730e32 0x1cc43187188063)))) (q (q (q (w 0x2cec2b6408791c2 0x118443c871d142e 0x15e4315868d089e 0xc3c44f82db010e) (w 0x1c6402c8303061a 0x1b6c0b888e100e6 0x1c6a043c6bd0e1e 0x1c74230849107e6)) (q (w 0x1b6c0b88087147e 0x1c4437e870700b2 0x1cc38c86bd0e1e 0xc4145803111c2) (w 0xc02018c6bd0e1e 0x4ae18880878246 0xaec16082dd1819 0x1b6c0b88301018a))) (q (q (w 0x7a602c82810256 0x1c2c22a88cf1369 0xb6c15d80e301ea 0x7a4186830f113e) (w 0xa0409586db02e2 0x1af438780590062 0x56c606403191c2 0x298459e83410582)) (q (w 0x3c17a81fd0416 0x238435e870f00b2 0xef451041e98062 0x22dc549428b88c2) (w 0xf2c3848a4707da 0x61c05b894d0912 0x9bc029804b008a 0x72c0fe85110202))))) (q (q (q (q (w 0xae4105802503b6 0xb7451f833f0576 0x1c4c02c828b0e3a 0xbd40f486bd0e1e) (w 0x140438d803105f6 0x238403987190e2e 0xb5c16d889e808b 0x56c1a0833f0416)) (q (w 0x238402c82f5008a 0x154415d40318062 0x2522022c025037a 0x17040f841bd92ea) (w 0x154416c82b883d3 0x21820f8c713113e 0x8d403583d306be 0x2f3438c428b83ea))) (q (q (w 0x13a4104433380e6 0xae42b5827b0502 0x93c42742098386 0x1a5c10482df03e2) (w 0x271a104c1c307e2 0x1384296856b05b2 0xccc47082090e32 0x70c179420987ca)) (q (w 0x2ba4426828a8667 0x93c34b82370412 0x8260fa81c3045e 0xa0452980c50601) (w 0x824384828b97c2 0x84c38c83330996 0x70c46b822f138e 0xb7c16c889f03ea)))) (q (q (q (w 0x8d4109828a8413 0x1c32145c1f5045e 0x8d403587171616 0x7d414587090d2e) (w 0x3740c3826e8517 0xcfc19e80db085a 0x1cc44f830d053a 0x56c536870e81bb)) (q (w 0xcfc11b83658d2e 0x6b41878b3d165e 0x113c38c82bb01ba 0x1cc2b581df13b2) (w 0x8dc12f836481bb 0x15441878b3d067e 0x1c6438981df01ba 0x15ac4ec844f00e6))) (q (q (w 0xd96467843a81bb 0xeee03989c711c1 0x9c204c4410201 0xeec277836f0992) (w 0xaf4140827b03c6 0xcf415c856d0732 0x1446470830f05ba 0x8bc11b824f0515)) (q (w 0x1c6428881f50517 0x14d420d81d48a23 0x194c34185590ab6 0x192c47e882d0cca) (w 0x1c1c47184cd09f2 0x1c5c28087110dfa 0xa0415c41d58e36 0x2b540f281a10837)))))) (q (q (q (q (q (w 0x1164487459d8986 0x3d438e80e30e16 0x17841af81f114a6 0x2b54264859d0996) (w 0x167635e82c10986 0x116421d891b1405 0x178407a870b119e 0x154415f80e31346)) (q (w 0x238c38d86bd0e26 0x8cc1b7859d0e2a 0x238442b81f503f6 0x14a438c45db8e3a) (w 0x13e42af84ff099a 0x183c30489350ce6 0x1c2c22c83650e3a 0x7ac52980f501c6))) (q (q (w 0x238c35e82c10e2e 0x8cc1b7859d0e2a 0x238442b81f503f6 0xd962ed81e50e3a) (w 0x7ec2f082fb10e9 0x15722cec85711c2 0x1bf638e82c11236 0x14d40c885410bad)) (q (w 0xf8c38445418a76 0x13f41af839d15ee 0x19cc41188fd097a 0xd940da822b0dfa) (w 0x238438b81eb0b3a 0x175c43587148baf 0x175e470836f10ae 0x6d40e188230711)))) (q (q (q (w 0x7942af85db0ce6 0xb0447088570996 0x227c16c85d70e3a 0x1c5447181f5036e) (w 0xe2647088570386 0x18dc1d1891d0a81 0x101425e8ad30e1a 0x118c225844906be)) (q (w 0x238c38e8389089e 0x1c5405d828505b2 0x70c15985e1113e 0x1c1c0da81c1036e) (w 0x7ac382831d0e22 0x238438b81fb03ea 0x16721c4c8570d7a 0x7c2231c38906ca))) (q (q (w 0xe24231854185be 0xe2647081f510ae 0xd942f089a30765 0x7ec0fa88570a82) (w 0x222c38c436591c2 0x12e427c84cd09fe 0x1bf4339882311fa 0xb64471871d08b2)) (q (w 0x6dc0e1889f0e2a 0x215c3898365036a 0x238438b81f503d6 0xd961c4870b0d7a) (w 0xe2616d8b2d11c1 0x1c3a231c4130af5 0x19d43428a2108f2 0x1c3a2a0c0730e32))))) (q (q (q (q (w 0x1c342a0855d08c2 0xb0438d87171236 0x150616e871d0d7a 0x61c36d84870e1d) (w 0x75648d81d48b3b 0x29622ebc4810e89 0x1c3424083a50e82 0x176e18a86db11c6)) (q (w 0x23434b81730e19 0x238438285db0e12 0x1c3a2edc3150db6 0x120431e88790926) (w 0xf94471870d0972 0x1c642948ba70996 0x70c38a87170bb6 0x1b6c117816f036a))) (q (q (w 0xc541098219126e 0xb04149889f03ea 0x1c1418f88e10d7a 0x48c03345db8a82) (w 0x2cc1e483010bc2 0x86c0e082af0082 0x271c117852b0462 0x1a5a033c1f5035a)) (q (w 0x2c3436d808d02e6 0x8a402485e10246 0x2ce38687170582 0x1b6c09181250bc1) (w 0x8c4127869702e6 0xabc15983010166 0x176c38282c10382 0x150447081f5035a)))) (q (q (q (w 0x1c64145870d0e2e 0x150447081f500ce 0xe1410240678bb6 0x12e425e84f90772) (w 0x208c47e813508e6 0x1a3c34185a910fa 0x5bc18284810af2 0x1242f081230db6)) (q (w 0x70415783010222 0x85c1178231036a 0x1c54471806709fe 0x1c1418f86bd0e22) (w 0x176c2a088e103ea 0x822033c70d0e2e 0xbb403383330ac6 0x19e2a088e1035a))) (q (q (w 0x235a059c4591511 0x17840fd83010092 0x1824059870b01ea 0x132c013855b0ce6) (w 0xafc26184c901c6 0x4d635e82c10386 0x17840fd85bd0601 0x81643a82b301ea)) (q (w 0xafc22681b51585 0x1014467870b040a 0x1c6c41189050a6a 0x101452e420991c6) (w 0xafc224835f036a 0x116438582050896 0x824339855d089e 0x246c09a871511c6)))))))) (q (q (q (q (q (q (q (w 0x1c7438d836f0e1a 0x19c2a8889f05b2 0x1af416087130bb6 0x1c6a033c54111c2) (w 0x7840ee822f06ca 0x19e03382db11c2 0x20e209ac87516dd 0x162102c46107f2)) (q (w 0x845df406780ce 0xe5c1ca856e8413 0x1c3c5818030842f 0xcce13d85548517) (w 0x11041b2c84b0e11 0xc2c52d8101074a 0x44409280490db6 0xa6418087170e1a))) (q (q (w 0x10ac19982bb1542 0x178422787130ad6 0xc2e03380590e1e 0xccc0d680450571) (w 0xc2c2b5842b1542 0xc2e02c80670e26 0x71c4ef807311c1 0x15c419e43978382)) (q (w 0x1cc288889f03c6 0xe5c15c827b11c2 0xee602c80670ac2 0x235c11683bb14c9) (w 0xe5c15c827b0772 0x158402c80670412 0x8ba1cbc30b0732 0x78c11743b9938e)))) (q (q (q (w 0x227a1e4c39909de 0xee428883c909d2 0xae413d830b0ac2 0xf26145805900ce) (w 0x212438c886301b9 0x158402c806711c2 0x37618583c9072e 0x21e4387816716f9)) (q (w 0x238c38484b90c7a 0x9ec34b89c711d2 0x16403382bb0496 0x92e0398705089e) (w 0xc5436d88770e19 0xc0403587090d2e 0x8c447484d90e2e 0x112e44f89c71626))) (q (q (w 0x59c36d84870715 0x8c44ff807f0b2a 0x16521c5c70f00b2 0x238c25c44d9824a) (w 0x121c24886231046 0x9740b384d90db6 0x113c387844b0716 0x92c15a80730e0a)) (q (w 0x19c5e281c30e2a 0x6d40ef80dd0ac2 0xc2c26583970bc2 0x12e206ec3c900b2) (w 0x9dc38d88e30cc6 0x59e1dc844b036a 0x122402880430795 0xc041ae85250a46))))) (q (q (q (q (w 0xa642a7838b09b2 0x1784387816704f6 0x132c03987050e26 0x1c542b6853d09d6) (w 0x19c06e856f09c2 0x82457c404380b2 0x164033804302cf 0x16403381668087)) (q (w 0x1a5c11b8b0a82cf 0x2f8403f8b810e12 0x13bc46b81c300d6 0x1c642aa870d06a6) (w 0x6b402181670bc2 0x3742b780590e2e 0x19c06e856d00ce 0xc2e033856c8497))) (q (q (w 0xf743858b210e11 0x14410b8393172e 0x238c20b856f0e1a 0x153c180871b14a2) (w 0x1c54185853d0532 0x7c42a881b50386 0x59c2f0824b113e 0x16403387130086)) (q (w 0x258c117404381ba 0x1640db806701ba 0x15c451f40438086 0x19c0b3c1df03c6) (w 0x16402188e1142e 0x12044dd421781ba 0x4fc28086db0a36 0x85417e87170e1a)))) (q (q (q (w 0xc3c2178433046e 0xae40f8833314c2 0x14f4039871900ce 0x238450b84cb13b2) (w 0x85c06e80590086 0x2414467853883e3 0xad422386530e16 0x109425f851b04ee)) (q (w 0x15544e082370602 0x1c4c0d68a61061e 0x14f4039871900ce 0x238450b84cb13b2) (w 0x1c6c06e80590086 0x154418683008497 0x164389824b113e 0x85e10b804311c2))) (q (q (w 0x1a1436d84810ae5 0x146c2f08655024a 0xcf415d8237004a 0x140410b82f705fa) (w 0x1c6403387170e1a 0x132c4ec853d00e6 0x16402188e1142e 0x227a021c1f101ba)) (q (w 0xc3c18689c1037e 0x164033871300e6 0x15b45c4856a81bb 0x23840e187150e1a) (w 0x7c603380590572 0x15bc33384cb16e9 0x14f414c8aa10a6a 0x70c38a88e303e2)))))) (q (q (q (q (q (w 0x233c38d80dd11c2 0x3d4062870b0602 0xa0415c82bb036a 0x10e02c80670086) (w 0x238c4678a030165 0x3d448d87150e16 0x1c3435e81c301c6 0x19c15c82bb0e36)) (q (w 0x85e02c82810e3a 0x92e2408883124d 0xaea185c043042d 0xe2e1408301018a) (w 0x3d424088c30e15 0x1c6c38681bf01c6 0x19c2b882bb0e2e 0x227c18180590502))) (q (q (w 0x1b6c1c5830f061a 0xa0418588e10256 0x10c38e805900ce 0xe4e16986bc8617) (w 0xdca1cbc5011219 0x6fc38a8373899a 0xc3c1868719113e 0x6d4181805900e6)) (q (w 0x14fc1b943c98a7e 0x6d41c9867a86e7 0x1c7403380590572 0x16fc0f484fc8727) (w 0x15d41db846d0a0a 0x14fc3248685124e 0x26ac25e41e98816 0x7a433a86370aba)))) (q (q (q (w 0x233c38586bd05a6 0x1c5c3888707080a 0x16415c81b50e1a 0xc7c38d853f00ce) (w 0xc4c1dd41e991c6 0x120427f86db1116 0x241434189270aea 0xe4c26981e90a6a)) (q (w 0x1c5447183730e32 0xf2438288e10386 0x9429f85e1006a 0x1c5c38d870d036a) (w 0xc0c17882b90576 0x1c7402c80670e26 0xada1dbc30b0086 0xee411a827b003e))) (q (q (w 0x238402c80670382 0x92c38643bb80e6 0xc0436d8111060a 0x10c38e827b09b2) (w 0x1c1402c83b70e36 0xc2c1dd85e100e6 0xd7c232870a8497 0xc0425e8367056a)) (q (w 0x23a44ff81b50e12 0xedc02c89c70772 0xeec2f0807311c2 0xc140f443cb8616) (w 0x9ec26c86db0496 0x1cc38284d300b2 0x1c641dd85e1006a 0xc2c021871d099a))))) (q (q (q (q (w 0xf2c13b866283d3 0x271c4ff88e30602 0x1cc47081e90497 0x10c38e84cd0e32) (w 0x7a61db871b0616 0xedc38d830b0495 0xe4a125c07311c2 0x1cc382824b04f6)) (q (w 0x92e0f4804300b2 0x208c11b86530a35 0x6d428084b9067a 0xae438b88e30e0a) (w 0xedc02180670726 0xcf4382430b80b2 0x14044868237065e 0x1c7403387171242))) (q (q (w 0x9dc1db871b0086 0x7a412587190616 0x8bc0f184f283d3 0x145414581c310d6) (w 0xdbc0f487150086 0x9ec15c424b80b2 0x1cc47081c30772 0x1c62145c05900ce)) (q (w 0x7a438a828b0496 0x92e20889ec83d3 0x10c38d891b03d1 0xae45c585508087) (w 0x14d20f4c1c10412 0x233c471853d16ee 0x85c385871503e2 0xaec09a81b50386)))) (q (q (q (w 0x7a42f082810572 0x16403387130996 0x10c47081fb03ea 0xd9c1b241e98e36) (w 0x15ac258842b06be 0x85c385870d0ade 0x4d40da822b01c6 0x1c4c14082b90576)) (q (w 0x1c5c0fd805900ce 0xbec15c41358086 0x1c5409a85e10382 0x16403381e910d6) (w 0x23841b7871b03f6 0x2eb458c41358086 0x7c607a82ba83d3 0x7f206ec0dd0269))) (q (q (w 0x85e19e820b044a 0x4d4021806701ba 0x10c033821681bb 0xf2438b4217826a) (w 0x4d406e871d042e 0x167401840dd8e36 0x37415c403184de 0x10c17d805900ce)) (q (w 0x12c02983de81bb 0xaf40df8550842f 0xbbc19e428b8576 0xcbe0df837e8617) (w 0x1640df81d50e29 0x4d4039871903d6 0x75638d85570086 0xcfa1b2c2fb0085))))))) (q (q (q (q (q (q (w 0xbd40ea833d0062 0x16403383650572 0x7e40fd813500e6 0xc20eac04301ba) (w 0xae451f833f03b6 0x1cc03382fb05ea 0x10c06e81f903f6 0x4d40ea871d00b2)) (q (w 0x124443689268063 0x19e550856e8087 0xb8c27480dd8ad6 0x75607d8ab2826b) (w 0x1afa1b2c6610a6d 0x1afa1c9c0f101ee 0x3436780110026 0x342fc43b78d9e))) (q (q (w 0xee63fd80130022 0xeee009800d032d 0x4c008800d0e59 0x126c12543c98f7a) (w 0xf2e2708a408497 0xf763dc83a50fb5 0x123a212cbb915f9 0x3bc22a8a891136)) (q (w 0x112e03b87c4888f 0x17c439c847b0e69 0x4c006873888db 0x5d400a44898022) (w 0x44009800d0be2 0x5d40b88692802b 0x1e045ad8772891f 0x12263f584888963)))) (q (q (q (w 0x44009800d0bc5 0x4c57744d38fee 0x148e0c283408a23 0xc22a0c0f117b5) (w 0xc9c01845618642 0x12c0208ae08ac7 0xd9c1d288068b3b 0x2f6a2dec3d307a2)) (q (w 0x176e47385bf91e6 0xd022f0c0890b15 0x6b44ad466184be 0x130c5c584f28cc7) (w 0x6462e881908ccf 0x5522e8c9130f95 0x121c375467b8112 0x1a5e1818311047a))) (q (q (w 0xafa35ec11f12dd 0x1bf656c8adb0456 0x18aa380c1711559 0x6ec58e470782e2) (w 0x21a41088b188e13 0x95c12887308e1b 0x38c08888ba8e23 0x1c5608881588e27)) (q (w 0x22f21d4c06b0751 0x1b2238bc28f051a 0x281a38dc6a702f6 0x140c26a473b8042) (w 0x1d16280851a8e83 0x15da40fc23f083d 0x1dc3da482988f2 0x14b42868a449093))))) (q (q (q (q (w 0x268c553484d8a56 0x70c55982b91702 0x277c14889c0909f 0x221e24d853a90c7) (w 0xae2444c1e5136d 0x275a445c28f0526 0x104429c489f8996 0xd141a4843e915f)) (q (w 0x22fe0498938916f 0xd8422883e91301 0x114604c823487d3 0x230e3bf84e10f05) (w 0x2cd435283ed0d69 0x131e27484c6919f 0x1b12217c42f0665 0xfbc3db44e988aa))) (q (q (w 0x238e248849508f2 0x15ac214839908d1 0x11e430644298ada 0x7d41278230920f) (w 0xb141d086c2849f 0xb144a186c48743 0x15bc2158332858b 0x1b02487c4e117b2)) (q (w 0x8ca488c6c5063e 0xeea489c255036e 0x9a433c43bb8022 0x77c15c426384c6) (w 0x1446400851084d3 0x1d7a48cc1950571 0x221248dc791063e 0x1d92490c721063e)))) (q (q (q (w 0x1d743ac876b146e 0x2a4c4ba8832924b 0xfb45428a929067 0x256e23c87e49287) (w 0x15ba4b1c4790d51 0x15444d8498b89c2 0x24660cc89189323 0x264e09281230e71)) (q (w 0x16624d5c3330ad9 0x169408d45998afe 0x1606060811b8b02 0x16960bb817f0d29) (w 0x1f0a4dbca7f1019 0xf224ddc7c10a02 0x17c24e2c6e90626 0x271e008800d0026))) (q (q (w 0x4400680130bdd 0x14a410c8b1893af 0x279e23c87e293c7 0x248e1b3849b1245) (w 0x11d20b0c1610dc9 0xeea08cc1190756 0x29fc35949ed8416 0x6b41374a07900e)) (q (w 0x1cc0264a278352 0x19861878660945b 0x28de0b581650d89 0x1cd251dc16b1539) (w 0x29060098011001a 0xcfc19e826b0311 0x275e3ff89d6948b 0x295636384610f8d)))))) (q (q (q (q (q (w 0x1a4a520c7df1481 0x29541f786b908c2 0x1a5252cc4910926 0x123e24786bb02f6) (w 0x29761db8171138d 0x1ba2532c4870df5 0x11e452c4a6f890e 0x6a40f183f694f3)) (q (w 0xfb44154a8585b6 0x2a76248849314aa 0x204a43dc2db10f5 0x230635c88171182) (w 0x2a9640b84971025 0x1aa2558c4550da1 0x1b2a55ec7b700ee 0x5c43784ac388f2))) (q (q (w 0x1f1252eca5d076e 0x1ed437487b70d02 0x1f941f987e695c3 0x1e943f486ed0e66) (w 0x1ae44db87d88e67 0x2ba64dd8578936f 0x2bb63ec8bfb0aed 0x4ec09e843101bd)) (q (w 0x4f6564867881bf 0x10f212fc25f0675 0x169c3f2433b90a6 0x10c623c896313ce) (w 0x169e3f289071029 0xaf42268029128d 0x258c5a188e2889b 0x2ada429ca5914f2)))) (q (q (q (w 0x10c424848e384ce 0x2a642208a168863 0xfbc35b4a5989c2 0xdd44234aef8f8a) (w 0x12cc1bb8acb14fa 0xe4452c846886eb 0x2a6415d8a170856 0xe4648784e117b2)) (q (w 0xb7447880cf1321 0xd4c1cc8a4c908f 0x26c413d83f709de 0x20ec3fb490f85ba) (w 0x275c5f7855109e2 0x219c41d499184f6 0x210635c88410d6a 0x99c19e81bf0ae1))) (q (q (w 0xb6c07f4a4d85b6 0x2966178833c81ff 0x29f631183ef16a5 0x171e008800d0b8d) (w 0xae44d881db0679 0x2bde2728b1895eb 0x211a581c1a704ce 0x11044b9484781fe)) (q (w 0x138450b4973804e 0x289c14c8a3e960b 0x1bfe28086fe944f 0x130a543c23f150d) (w 0x2882583c1bf03c6 0x17ac2f885f9090e 0x1bc44e34b0d8bde 0x97e187825e8de3))))) (q (q (q (q (w 0xd7c1f180911231 0x110423449c7887a 0xdbc1c84b158856 0x1b5422a87d48723) (w 0x2c8611e87e4963b 0x1baa592cb790fa5 0x15aa597c6bb08aa 0x1c1a1fbc3f7144e)) (q (w 0x71c56e4b318a02 0x3dc5024b359232 0x1e8407d8156940b 0x2076048881c9677) (w 0x1bdc37d89890de5 0x29ec45349898d76 0x211a53dc0490142 0x1cd21c8c2dd0722))) (q (q (w 0x38c2f58ad90c1a 0x28ac21e4b4381e2 0x2c8c2af8bfb0996 0x189c41686230c12) (w 0x18343f44a2b8922 0x28ac40c87d91693 0x112e22586b69457 0x112c30688490d4d)) (q (w 0x4544c7444b957a 0xc240cf85850826 0x1f24576897700de 0x1cbc3d187cd0fb2) (w 0x1b2435387d70dd6 0x14c111844b138e 0xc040da823703d6 0x9ec18682b9067a)))) (q (q (q (w 0x18bc2d18591050a 0x189434286230c12 0x52c07880e30922 0x2d4407b8b43006a) (w 0x56c0c188f90722 0x2902037c563043a 0x14443988bef0166 0x38c0378849876e)) (q (w 0x12443118609149a 0x56c10e839116a2 0x2b3c2b1818311f2 0x127c13b88ae80df) (w 0xaec40087df0f9e 0x2414567806f0516 0xe445a884910c46 0x60c47c815b043a))) (q (q (w 0x7e41dd406f8ac6 0xabc0ac83010142 0x302a457c37f166e 0x271e1db8bef09e2) (w 0x17ac35f8b410be5 0x15141838aac957b 0x1a0408b8585033e 0x200c3f4823901da)) (q (w 0x1bec40c87b30e9e 0x132c2af86b90db2 0x84403585290446 0xc040ac81b503d6) (w 0x2ec140812714a6 0x267a11cc1ff01c6 0xdbc4578abd0252 0xbf40ac474f8582))))))))) (q (q (q (q (q (q (q (q (w 0x1ece0e38ad5057e 0x1b243ec8bfb1815 0x271c3d9874f0472 0xce45158bb901c6) (w 0x1bc16082d7066a 0x18bc3138591105a 0xe440ad8b510922 0x23e410e836f149a)) (q (w 0x2232037c5630306 0x2b3c15d828b0502 0x1bc11cc0fb00ca 0x1be10e85630722) (w 0x1b1c395803b0f6d 0x23641b387c10f8a 0x200e4da843d116e 0x1f4c3e488770f69))) (q (q (w 0x112c40186a70dd6 0x188c482887d0c12 0x79c019444b8922 0x79e07d8c008067) (w 0x2bc204ec0e10139 0x60435e40e18fee 0x200e16c8be48d7b 0x4d206dc0c701b5)) (q (w 0x2ee447641358352 0x22be1aa8a4e911b 0x24ea2ddc18f0b75 0x5c405f48b7831e) (w 0xe6e0bd839a817f 0x2672102c17b0409 0x6bc4264427884e 0x23b647889c0909b)))) (q (q (q (w 0x1cca431c8f110c5 0xe5445747338fba 0x109e21381ec8fbb 0x1be2b1818500dd) (w 0x290439880e30c19 0x54c24788f90a22 0x22be17b8311061a 0x132409082b302a5)) (q (w 0x163c05f835f0de2 0x2fbc52084f10e62 0xb0416b83b70a22 0x2d44507836f149a) (w 0x22ba2c7c21d0722 0x163c19f834304d6 0x158c526839116a2 0x163e0378a0f043a))) (q (q (w 0x54c3d98129114d 0x1bc2c780fb157e 0x2122037c56306de 0xcf4180826704f6) (w 0x9a4446458f959e 0x163c19b82f11632 0x182402983ad0a26 0x124422586230afa)) (q (w 0xa7c56788f91686 0x6140c1815b00de 0x38c10e839116a2 0x158c07b814b029e) (w 0x23e410889c684d3 0xcd41588301111a 0xb0416d82d70672 0x56c037814b04d2))))) (q (q (q (q (w 0x158c10e83910306 0x112e4db87c684d3 0x27a209bc0d5026d 0x29fc3f0451386a6) (w 0x281c03b858f9396 0x112c5918bfb10ce 0x72a424c8f915c2 0x56419e820904ce)) (q (w 0xaf415d82fd05e2 0x110c2c78a06915f 0x112c5918bfb10ce 0x25c0488abc8897) (w 0xc0403582810896 0xafa225cb5102b2 0x212455e83b112a6 0x534094812705fa))) (q (q (w 0x1434108844b0222 0xce419a888d138e 0x22bc16082db05ae 0x23e42488623118a) (w 0xe440378b5104d2 0x6140c1815b043a 0x19445742698ac6 0x158c037826901f6)) (q (w 0x54556406f843a 0x1cc42298a2f0d5e 0x9ac5f784f10de2 0xc0c188830d04ce) (w 0x56507833f0686 0x9a63788a5d15d5 0xac402081970601 0x5540a980df003e)))) (q (q (q (w 0x9a409083111786 0x2d442ae867d10f2 0xb6c16b8bef09e2 0x158c1c880150582) (w 0x560378a0f043a 0x2afc0a9882702ad 0x54135c0fb04d3 0x2d0a00ac56300de)) (q (w 0x3dc1c98adb08aa 0x112e2d387d480df 0x13c437885011259 0x65a286c3b913ae) (w 0x196a2c7c0f701e2 0x23042bb85790dfe 0x1ae41fc8aa48b4f 0x209e1fc88408dff))) (q (q (w 0x252428f84cd100d 0x203a37fc6ff104e 0x1d1c3ea88090076 0x205436a87af0077) (w 0xc0c19e82370dfe 0x1634342882d0b4e 0x1ccc304887d120a 0x188c31486250c4e)) (q (w 0x169e47c8b510922 0x59e1fb8167121d 0x60c0ad829f0b4e 0x8742b18015030a) (w 0x15c40df850c8b4f 0x26ea286c30f061a 0x132c260835f07a6 0x1f0a3a3c51f0a3a)))))) (q (q (q (q (q (w 0x1d1c35a880f1396 0x2c342f94841919e 0x56403588410122 0x71c1c58301056a) (w 0x2c1c13784f30416 0x1a14286833d046e 0x189439988c50b1a 0x2d4424886230c52)) (q (w 0x23e41b7818502b6 0x1404359450d8306 0x112c543851b1093 0x230624886290b1a) (w 0x146c424c3f91091 0x21242b9451f8a3e 0x195443c86850926 0x276429e851f0cba))) (q (q (w 0x56c460844f163a 0x60c47c8015030a 0xc3400848498ac6 0x212411b8a61147e) (w 0x56c071814f00de 0x26e41ad818311f2 0x14341fb84cb06de 0x158c0c280150b4e)) (q (w 0x244420406f843a 0x163428f87e50bde 0x12443118629118a 0x23ec36f451f80d6) (w 0x250c2aa8b6306ae 0x147c2278b1d13b2 0xa0425f8a61046e 0xaf43d9828b04f6)))) (q (q (q (w 0x132c03781590576 0x56c286835b07ee 0x87400a836f030a 0x169c2b1818311f2) (w 0xd6e17e82ba80df 0x1be2b1806f0296 0x1ab435c869907e5 0x1bfc11f89890d6e)) (q (w 0x20b4314858d104e 0xec36a43f38c4e 0x18245a883f3102a 0xee311890510fa) (w 0xd143d88a8b0f45 0x1ae451086b28a1b 0x258211fc23f0d6e 0x1b5440b87d50cb6))) (q (q (w 0x1ac0f582228a3f 0x49c11f81590602 0xabc0e3874f0a3e 0xec27981b50566) (w 0x1a1441681af0a1a 0x1ccc4e385910c12 0x18bc31186250c4e 0x2d441b788f90862)) (q (w 0xb6c16b82dd066a 0x60c0c2806f0582 0x158c14f821d02b6 0x2f5c505403b802a) (w 0x5410e833f0686 0x2d445a1406f8076 0x28140aa815300fa 0x21c457f85ea8447))))) (q (q (q (q (w 0x4a409388a90be6 0x2814111823f8222 0xe4c0b885f08aab 0x5540a98a8d00fa) (w 0x10444414393940a 0x17cc43885eb161a 0x44409481271152 0x155647c85550726)) (q (w 0xc441c988f90445 0x2cd2111c33f05ee 0xc34542890f0022 0x23c42fd8bcf0686) (w 0x874037825f0446 0x1be01d80150ac6 0xacc0e3823f02a5 0x143428f83f309e6))) (q (q (w 0x188c3138609105a 0x123c47c84310e66 0x88e1b78b510582 0x37c1a0821504dd) (w 0xb6c09083111786 0x874111823f85ae 0x1bc16e82db002a 0x1552111c5630076)) (q (w 0x2c41a0425f940a 0xc445e1815501be 0x158c111825f0242 0xb7416b803b002a) (w 0x1d1c3e1403b80de 0x8dc0ed83d30396 0xbc4232833d06be 0x188c31488c50b1a)))) (q (q (q (w 0x244467806b06de 0xaec1408209032a 0x61442c80fb057a 0x8240ca809110a6) (w 0xaf40c2815b10b2 0x1be07d82bb0502 0x3ec0a68b67171d 0xaec140806f0163)) (q (w 0x1192037c0fb057a 0x1bc1fb88ed097e 0xaec15e827b0502 0x874032818501f6) (w 0x9a401d80150ac6 0x562b1803b01f6 0x17aa01dc2110775 0x22a423688711602))) (q (q (w 0x1bda037c1290222 0x20543f287d50d02 0x88e2668a8681bf 0x229a12fc20b03f9) (w 0x55c0248bcf0412 0x1fba134c0fb02a6 0x4c451042f78a02 0x19542cf86850156)) (q (w 0x1dc28e87510cbe 0x206c35587b917be 0x4c6280853f043a 0x1a2c2fb858d0355) (w 0x1f6c47c8a210d06 0x206c37787ef0262 0x56c0d5c7f5043a 0x1f2c5a587f3030a))))))) (q (q (q (q (q (q (w 0x543f880150306 0x2fdc2088a028727 0x126c3e580e30fb6 0x1a421f9c7f30fde) (w 0x10c63dc87db07ba 0x1f6c160841112b1 0x1fbc24d83f3115e 0x1fb43f987cb043a)) (q (w 0x543f9853f002a 0x185c48e84f487e7 0x38c567828a88db 0x182c2ae8bf70582) (w 0x23e4208846d0cea 0x1f2c3f587ef0fb6 0xfcc247c7f30a7e 0x2d2c3fa80150306))) (q (q (w 0x158c1c980150f96 0x13e411084b88727 0x23ec2fb42218936 0xf742b6844f08d2) (w 0x10442b9846f0a7a 0x1fb427387db11f2 0x208c47e86850442 0x146c329865510fa)) (q (w 0xfdc280881b0996 0x1f2c16e83910fe2 0x543f7821d0fe6 0x158c1c98183030a) (w 0x208c47e82208723 0x8862808a9b0ca6 0x1aac377816d0355 0xc4411f833e8357)))) (q (q (q (w 0x543f8821d0356 0x1f2c1c88b510d9a 0x6ae00a87f3002a 0x554546807d0e71) (w 0x8fe5028b39140a 0x283c24482d70845 0x8fc0d5839390f6 0x19a20d5c391002a)) (q (w 0xfd4510423f8936 0x4ae140812a87e7 0xc5e18b831917dd 0x2fba0d5c1ab0ac5) (w 0x122218cc30f061a 0x54109830d150a 0x6ac2fd82dd0686 0x65459f41ab8722))) (q (q (w 0x4f400680110026 0x23c42ab830d150a 0x1321c8c21305ba 0x53c08043f584a6) (w 0xa04177822d0412 0x1340db82b9057a 0xb6c0d583f5067a 0xd96548836487eb)) (q (w 0xfde54d882f1075 0x1fcc3f784310fd9 0xbe445d44238f96 0x8940fd858f056e) (w 0x13d615a830089cf 0x7040ca8b990252 0x26c27382350716 0xadc17c815889cf))))) (q (q (q (q (w 0x8940fd822717ba 0x2e640a584f4844f 0x272a15bc2350382 0x1cb42fc873900d6) (w 0x23c5af80950e6a 0x139c113838b056e 0x60c47c833902b6 0xade4e38488844f)) (q (w 0xc04273c2810331 0x8c4047814d012a 0xb0415b44f583ea 0x2ea419e84f50a1b) (w 0x1341fa815b044e 0x89e0c188f90356 0xe2c15c8b730575 0x20b44c884f593de))) (q (q (w 0x147e5a884910c4e 0x20043ff83970fed 0xe5e13b8551093e 0x8dc28f89e709ea) (w 0x140429f83f6893f 0x1fcc3f887ef0fda 0xfde11b8b51093e 0x205c4098bf30d71)) (q (w 0x9645a883f70fea 0x56c11b824d0672 0x2fec46285bc87ef 0x37c1f686230e66) (w 0x108c57084911646 0x68c14083010222 0x1ac046807f010a 0xb040ad81f50462)))) (q (q (q (w 0x183206fcb5111f2 0x1c7436c87e901d2 0x37c40c87f50fb2 0x56c47c81890a1a) (w 0x14fc40540df96a2 0x2c8c433865b1262 0x275c10283b68347 0x14fc5f3420589e2)) (q (w 0x189c41c882d0abe 0x256c245c48b07f2 0x247a0d1c1a312c6 0x1f6c29f84110936) (w 0x1fcc3f887ef0fda 0x26d224fc1a30f96 0x1fa420880e908f2 0x1fd43ec871d0db2))) (q (q (w 0x37c0c3849f1032 0x2ea419e82c116a2 0xfd40ad822707ee 0x1fea06fc1ab009a) (w 0x1bc2113c551072e 0xe5e27883b7017e 0xfd41b7852101bd 0x174a06fc1ab009a)) (q (w 0x114c55643f7800e 0x1224378873109e2 0xc0c188830d061e 0x2d2c315449f82b6) (w 0xc5c3fa815b0df6 0x1f6440b88130a02 0x37c1fa8303093e 0x20b441d84d281bf)))))) (q (q (q (q (q (w 0x140422c85750d12 0x1cc427889d7076e 0xc0c186830f0772 0xc34187885a862f) (w 0x160c16a80be87eb 0x1d8438f875f0a7e 0xb5618383090ed6 0x8c4157814d0601)) (q (w 0x2ee457e8211045e 0x22f412d82d7111a 0xca416a449f81b2 0x1b04370853f145e) (w 0x127c3b5875f0d3a 0xcac14f8141030a 0x23e441a842289a7 0x23405a852d0996))) (q (q (w 0x2ee457e824f00d6 0x291412d82c105ae 0x6ac2698a2d0312 0x2d4406f80d902b6) (w 0x1db424f8072816b 0x2d606f81ab016a 0x60c24f84d30ed9 0x4ac4ff83008847)) (q (w 0x84411780b5055e 0xb5c4468bb915fa 0x108c51688bd04b6 0x6ac06f8b5101b2) (w 0x1b8416a8926816b 0x21aa108c76b0d82 0x842211c8bd1282 0x1a1441684230652)))) (q (q (q (w 0x123c24886250c4e 0x2bf2108c32b053e 0xb5c117842383ea 0x1db445e81c304b6) (w 0x23e4108448f900a 0x8460ad81410306 0xb5c1178bb90845 0x28b445e81c304b6)) (q (w 0x3641b7848f0422 0x37c05a81ab16a2 0x1b8429f8700816b 0x3663b5875f0d82) (w 0x6dc2b842118eda 0x2d441088bb9070e 0xcd418180df0356 0x2d605a8311066e))) (q (q (w 0x2b5206fc1e91119 0xe5c24441e986de 0xb0416b8bf10423 0x123e1268253067e) (w 0x94c24783170631 0x12241cb8bee862f 0xd0c18782c105b6 0x13418b896b0682)) (q (w 0xbcc4d484f2862f 0xee2179c1c306de 0x2fb45a889d710ca 0x7845f88237049a) (w 0xcfc1a082c105ae 0xcac17983170622 0xc5e0d5804d016a 0xee4280874d1535))))) (q (q (q (q (w 0x275c181823701c2 0x386109830d04a6 0x1092247c3f517a9 0x21ec247825b12d6) (w 0x2d418b8a0f084b 0x209411040b58356 0x1fc43f687f50fde 0x8dc0d5c0150fe6)) (q (w 0xf414488b68443 0x13e42ba855b03a2 0x1a1441684b909ee 0x195432b882311fa) (w 0x126c29f851b0ca6 0x1dac3b384cd0a02 0x1da43b0876d0eca 0x1fc201ec2370442))) (q (q (w 0x6ac2b181851036 0x1942b141ab802a 0x2d40d583430443 0x2e3a01ec04d007a) (w 0xaf45ed81c1011e 0x3ec0f380650502 0xc5e01e80b50357 0x89418081251231)) (q (w 0x123e43a81f10572 0x123c13d82270279 0x94c12c83370312 0x103c0c4448f846e) (w 0x123c19e831105ea 0x11e41f9440f8b96 0x233c2fc85eb0bde 0xc044c981251102)))) (q (q (q (w 0x21d40f882b9044a 0x2c2a113c237044e 0x1f1c35c87e900ea 0x62411388171026) (w 0x8dc1298259066e 0x89e20785cb0062 0xfce28084610e0d 0x1fc2f885f90d7e)) (q (w 0x83e0db820f045a 0xee41db83f30de1 0xa04177820e87e7 0xc0c1f981b70572) (w 0x1c02107c311061a 0x196c36a86f71056 0x83e1888303041e 0x126c28081b706c9))) (q (q (w 0x1fb43f784890a7e 0xc0c10787f30fe2 0x21b454e420f861a 0x205c4098a65047a) (w 0xc440c4820f0fea 0x103c113833d0606 0xf42e58317016a 0x18d425e420f82b6)) (q (w 0xf8c1f2835f1292 0x13c4070422787be 0xd0c18682530632 0xf42e5820f067e) (w 0x1224230886481c3 0x2fc41dc89d7076e 0xcac11b824d17da 0x83e16d82d70582)))))))) (q (q (q (q (q (w 0x81423c81870d51 0x56c24482b7072e 0x8bc15988a6840b 0x167215bc8e90132) (w 0xacc448809f0a1e 0x4ac15b822f0382 0xd0416d82d70312 0x4ae0fa8231035e)) (q (w 0xd5c1c0846b1449 0x21410d850f06a2 0x8c4095808d015e 0xb041a0820503ea) (w 0x21610782db05ae 0x21418783110421 0x21616d82d70582 0x1f1c54e887f1305))) (q (q (w 0x23433b87e90df6 0x7d40958231030e 0x204c5f781650682 0x2143fa86d90632) (w 0x38416b82db041e 0xc5c01e80b50062 0x2cd440e8130807b 0x1fbc37787eb0fe6)) (q (w 0x3ec0f381850502 0xf400a815b0ac6 0x132042c04d016a 0x2d404280af8442) (w 0x1da400a87f0810b 0x2c1c4274085810a 0xdbc042852105b6 0x158c0264085807a)))) (q (q (q (w 0x21405a826901c3 0x274453b837c8257 0x54c0ab8b3b14f6 0x4aa098c0fb157e) (w 0x21417980b5015e 0x60c0704085807a 0x1340988562815f 0x2d41b78375015e)) (q (w 0x213a042c085007a 0x1482057c2db04a6 0xf4095c0af06de 0x543fa4085810a) (w 0x4ac04281318eda 0x3ec457403d807a 0x21605a803d0442 0x14fc23082d5145d))) (q (q (w 0x1a743af86c10652 0xa7c04286e10ed6 0x2160c481410656 0xf4042818300e5) (w 0x2140c28072810b 0x541c94085807a 0xf40428a0f084a 0x8e403940858262)) (q (w 0x21601e8085016a 0x2bf41c3849f141d 0x2ee42ed82d705b6 0xf4042807304b6) (w 0x213c16b8422816b 0x2d40e1822f015e 0xf4042825b1772 0x2164bc89b0807b))))) (q (q (q (q (w 0x1ea2057c28103e1 0x7d41dd40b5890e 0x4c602982308257 0x1afa0c3c1b71701) (w 0x1c120d7c88505a6 0x1a820f8ca371476 0xc7c3cb879b0446 0x1d541698b4c840b)) (q (w 0x1b92102c911040a 0x1c9c3cd879d016a 0x36205ac7890f26 0x1af405a831f11be) (w 0x1a8206cc8e1040a 0x5ec0be815500fa 0x238409480d902b6 0x1a8206cc9211222))) (q (q (w 0xf406c417b82f6 0x242c470420596a2 0x8161028281007a 0x294a107c1271519) (w 0x238406c821181e2 0x2d441028967007a 0x88618a8300840b 0x24e411a8275056a)) (q (w 0x4a404781fb11ce 0x5640aa818b0447 0x68c0d7808f0252 0x68e1028b51007a) (w 0xb4c19689270dad 0x2fec5448be6835f 0x20b40d7855d0abe 0x189c39986090d0a)))) (q (q (q (w 0x23e424886230c4a 0x5540718181016a 0x1ba05acb5102b2 0x38c225406f8242) (w 0x2d440378159016a 0x81401e81a30112 0xe7447f879880df 0x2f2c3c580930afa)) (q (w 0x1e5c3cd879d01d2 0xc843c688850d8a 0x2d4401e806f0062 0x23419d406f840a) (w 0xfe433986a10c12 0x1e2c4e4883b07ca 0x3a45e584cd0a7e 0x1b143cb879b0f3a))) (w 0x5ac3210f1a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,106115153797167),(14,127242025229758921382625287),(24,1294366),(25,15637487750),(29,1067478468093370536),(30,16644579511),(31,124824321182498850242396171),(33,36574249231379233027620896),(34,8412544060559849742471),(38,131954348769326),(43,16616688715103144019930474951534026758),(44,1491102),(50,14429921439),(51,1121531012960420020),(55,41210936217154370815710005522135261216),(57,16174817438),(60,12322888959833724805134),(66,8486331036855090684078),(67,846774597890318483),(78,968369587195297926),(81,927837191354318991),(82,105565331275919),(84,3167086949730206889318536343312767618132377617),(87,118209849516179),(88,64986515064806954964836498),(89,103367622207080622914215958),(90,39881505357652687781701394218891870239),(95,4464634536724558749721),(100,972895730300936330),(103,1121528811319910573),(108,41210936217147721391660731734902448216),(109,846772399001231507),(110,136904768422068),(111,9150670554525783654568),(112,131954348769438),(127,1121528811319910569),(140,12765628834200420605963),(141,163418362162067680691423887366),(149,1026919682832425128),(152,914327493124669579),(154,136904701386921),(155,703177749821795129833250037772),(158,6789212565475876470904),(176,7084252339176946802719),(179,616566683599667824452074586256),(185,34156102417208352006447121),(189,7084198295981418356761),(195,824255500577480843),(198,80273610948643),(200,247604330274331943912413085714),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,92918531571846),(210,99515601338502),(213,118209782341791),(215,1711434385028816953),(217,194620672491619),(220,2961573514087466152907283382927386),(222,1589832798050058288),(228,819750800968704134),(229,1035923583082487942),(230,1035927981128999046),(233,7302553858654636807934968194465862),(234,8523364137141049614495),(243,118209782366367),(244,15503319175),(246,1491104),(247,13872496542212319518776),(248,105563720261665),(249,1342130966160048171),(251,792729753295634571),(254,95669055742090),(258,5030631862445601906229993446252641),(260,101167351849095),(263,100616052662419),(264,100616455315603),(267,114363102224523),(272,801735852837544090),(273,4868253729166299811726647207526539),(275,4198958958652803113809925877661734),(285,1080959577744744497),(286,1711429987989159996),(287,284758551601751309691830812694),(293,284758551638698843234070356047),(295,96218878451854),(303,97318457401482),(305,8892357563211104788625),(308,968375087236645023),(309,118209782218911),(310,7084346957107501006992),(312,1080969475564880016),(313,864778550032515136),(316,247614002861602096447494873094),(318,828762948898177171),(321,100067639189650),(325,8523422683936205406358),(333,36573990976944605149503513),(354,136352327213111),(355,1085492868750647503),(359,1116992769656299574),(371,136352328261814),(373,136351858475181),(379,7584194656),(389,869295895166189739),(397,279798327856874156190974746638),(404,1751935443043467294),(407,69823804974949733793865862),(409,134704402981043),(423,108208048433037489554079782),(429,101167351947414),(439,227),(440,10469777501),(441,36574249303445074409390118),(442,9150666051479267893455),(447,8523413693231168536710),(451,8412584596255299461288),(452,833266547787374750),(453,846777897297723539),(456,1121502422772408497),(461,36573843403002462444134417),(464,136351656190009),(468,96768767647759),(473,100616790917270),(475,98967590600728),(476,98967590600810),(478,1715924790516842528),(480,8412683685340961161351),(482,74962293182703809416749256),(484,927840490828922958),(485,75264524642109965081100456),(487,12987016787981905428497),(493,100067236249616),(494,113256879095883),(500,3579060206902842753046),(501,36574249204354882658869273),(506,869298643609649198),(507,163424407602926079720237907974),(510,132505044328590),(516,8006783231187345358982),(525,101167352037523),(527,4169446096401391386672),(531,103366509641902),(532,1121530462466654392),(535,134705006960819),(536,510066056750957749165139615758),(538,1121523863517585588),(545,113257818792014),(547,2332717292596215012942302222221337),(550,69521167673662056447795350),(552,932341341542989959),(558,122105197404640455812202525),(561,963152110539021030930667094022),(562,118210788769938),(563,136903627759817),(566,126034796857422979273547858),(577,8892199938323725557814),(578,100067437764751),(580,98967590600800),(581,5030607070697860984466108934520849),(582,29319808829438021958082586),(587,279806791223253363306877288480),(588,127006881423459),(590,2028466290842674116885172300431366),(592,1040457423172321486),(593,29922832695026112912244742),(595,279807395206457740615961870370),(596,297140974714950986839901093940),(597,124806650757288),(600,100952906816085069752877070),(602,4464630029828477083673),(611,1121523314097201318),(618,2454431560583041301546289728946210),(620,824258249020907659),(622,13282196222757367775272),(623,13282196226605859799080),(625,132506655072457),(627,100617327558790),(628,864744460742484032),(631,1080992019110232232),(647,16108069068),(648,98967590600818),(649,117112015798416),(657,869298093987979409),(665,95665632747566),(672,6789226074074862772362),(675,7895990143215137570841),(678,13724918087124272185396),(680,1026921332368310440),(681,12215238752),(688,1294401),(689,1294383),(696,103916198355110),(701,14351864145614343323654),(702,8486466158039661658246),(703,14499438098204019736582),(704,205517995051910487410682707974),(705,14315123789751604543522),(706,14942159955973048975366),(707,15089733908562725388294),(708,15089887040847405711394),(709,1085463728873414798),(710,3481969),(711,824252750724522122),(713,3984911101120263831612),(714,824258249020907674),(715,14647165183078376472610),(716,9998432544218889142278),(717,41208988833452060747970124850833653774),(719,3547409),(721,3547417),(722,702640713217089569),(724,3547421),(725,3894450449049226951034704253599758),(728,3547423),(729,14794739135668052885538),(730,1801475038944542750),(731,128452353245149422426865676),(732,3187043),(733,30225064158939170161885194),(734,100953791849970842697588750),(735,828762948495466634),(737,19948973322278186973741062),(738,3350827),(739,1026919682631073959),(740,8412526040113757872262),(741,106115221545133),(742,26599578134329822517215302),(743,972895730972352647),(744,117653516066849),(746,8486321992267675230262),(747,34156102417216048856277018),(748,3547447),(749,828762948562706591),(750,1085463729074946190),(751,14942313105852063088706),(752,1085463728873529489),(753,1035908187906162790),(756,3547457),(757,80273610948722),(758,2028448957264014187361744988487686),(759,1080944184179867760),(760,702641815480746012),(761,1116972981198831736),(762,15052993570294320398402),(763,1022601344229814078840305811543),(764,80273610948714),(765,1121502422705299616),(766,131953610571888),(769,3481935),(770,16443400372),(772,3383639),(774,284755528881373903497283764246),(776,3514711),(778,1508759207657799760),(779,3416411),(782,3514715),(784,100949254004974105169363023),(789,3984933617467656503325),(790,118209178165313),(792,1562793056464879630),(793,117659959410774),(796,3449191),(797,3481959),(802,7932919694248597602358),(803,279807093823638639888784769041),(804,3416427),(806,32342381650910976496189482),(808,132506722107595),(812,1117010367009726510),(813,131949516464240),(816,106114483224721),(817,136352328261805),(818,3449203),(819,74962256293718159898493070),(820,34760233285634986286137366),(822,7933036814229268979851),(824,932356186829086859),(828,1026919683100868776),(829,788217906391629969),(831,968356393055805575),(832,284755528844466903997535723546),(834,3416445),(835,864791196094267560),(840,284757342233196325944452268046),(843,940899114509532846495229550678),(845,284757342233196325944452268058),(862,87421711687819),(863,80273610948632),(879,114363102494918),(894,453139858034552660367487615062),(897,8412584592956965920913),(899,3984933617467656478745),(900,1121523315976298665),(902,9187564043776405405867),(904,8892294512816187367510),(905,932341340803653655),(906,87421241901083),(907,1085473625216540847),(909,963849491604750369),(912,783706608773414958),(914,846776247157735571),(916,916140918149508289393339285568),(918,927821796849270862),(920,963869287847886934),(921,106696854247001263256059992),(922,80273610948698),(924,80273610948704),(925,1049465169229701263),(926,127008962691278),(928,20106784483844557119990172721619501090),(930,1657386792460812336),(932,12765628834200219279389),(976,7932924197847889485967),(1006,16711819465),(1025,1121523862846480534),(1037,783705507583754289),(1039,34156102421720198239608849),(1040,113813011112078),(1041,3383655),(1042,1117019159009239136),(1044,1711431636585504828),(1046,3449209),(1048,12886393006),(1049,34156139369260889183739936),(1051,7121289990348647784615),(1052,36574286124865180886564896),(1054,34156139369260888915304480),(1055,36574286196931022469922886),(1057,2332742054721546701969483549163546),(1058,14362288217),(1059,9187564042674343698606),(1061,8412692695292820635790),(1062,9187564032779745624237),(1063,1040432681274704047),(1064,1080949679992873053),(1065,12987624833858474352672),(1066,8486322025257252274310),(1067,12886392990),(1068,968374535870169230),(1069,810743601982406702),(1070,936862535705477259),(1071,103916265398441),(1072,15503769766),(1073,9187559539074112315559),(1075,79172958330896),(1076,1121528814205984944),(1077,1044962122311065775),(1079,932341340871843994),(1080,963850593868234838),(1081,6715330993791345016878),(1082,968374537145409671),(1083,32342344752912628822712334),(1084,3514721),(1086,3383643),(1090,864771402066083904),(1091,13651108587333000773682),(1092,1040455771153162409),(1093,103916131229862),(1095,5866722219609308266574),(1097,3449175),(1098,3088727),(1099,819735405792378934),(1100,1040432131183337622),(1101,2892119),(1102,932341891634380959),(1103,1612416770911297634),(1104,788217906391629963),(1105,7084265876919165763648),(1106,716150965162065966),(1108,87421577379930),(1109,788217356300238987),(1110,96217938968715),(1112,105565331251278),(1113,12215238746),(1114,27808651527896491276943374),(1115,30225396227355194209665034),(1116,12886392928),(1117,932341340804694166),(1118,1085473625686343855),(1119,932341341543014539),(1121,9187527987483609186358),(1122,3383631),(1123,2892111),(1124,29319698108434585984573454),(1125,27808651550416138681237526),(1126,34760011924706101771681818),(1127,1080977169931051089),(1128,2941271),(1129,31435871735624143372337174),(1130,1044962120432017583),(1131,1040432130981970062),(1132,126450683011155),(1133,96218408665227),(1134,105558955417664),(1135,783712101432008750),(1136,12886327454),(1137,136905372475561),(1138,63228831621216),(1139,96768768598155),(1140,113811266068619),(1141,1085495067303862445),(1142,9187559539074112323751),(1143,869295345141883022),(1144,16711983288),(1145,101167351980179),(1146,32342160285473544350515214),(1147,8855414550312466382990),(1148,1278045),(1150,3383659),(1151,36574249303445074409619530),(1152,932353986262196362),(1153,113812742193290),(1154,3383667),(1155,34760196392146838866886678),(1156,1085469226834428073),(1158,2454458798891753094050231674617904),(1159,75264487744100076159877288),(1160,12886327320),(1161,824254950418817166),(1162,3122240455364105195389349438561857214248787978),(1163,703177750965524787600633831443),(1164,828762946549137542),(1165,12886327392),(1166,3416435),(1168,864786795765776518),(1169,284758551601733291994249576486),(1170,103371644007161887487352878),(1171,1711434386572542012),(1172,87421510336535),(1173,932333094467453063),(1174,1711431637323751453),(1175,1589837195895308344),(1177,864779649812750480),(1178,3481963),(1179,103915594293390),(1180,96218677321870),(1182,105565331357724),(1183,932332543839166510),(1185,34155991763780352463994912),(1186,8486470663288824971407),(1187,8486470663288824971398),(1188,1657386792460615728),(1189,8486326530506415587462),(1190,1040449725315760270),(1191,12886392922),(1192,936862535503962271),(1194,105565331259408),(1195,240186967199489090454523478041),(1196,36574286205935472274456632),(1198,1121523865866666196),(1199,1080969471000928320),(1200,13872496542762007986201),(1202,932356186829086879),(1203,1035929630799093894),(1204,69519986919886462005698694),(1205,106115020226720),(1206,136904768684244),(1207,720663361889640587),(1208,136905573728361),(1209,119310837670039),(1210,3023201),(1211,693282995252667918627511648273),(1213,34155733486843123370377230),(1214,1630365194696540234),(1215,1121528813870252208),(1216,29319698144468883111936022),(1218,824256600088952967),(1219,8892375597952793968813),(1221,1121528813870317752),(1222,114363102093451),(1223,29319845736440270149648410),(1226,29319698112943136233275424),(1227,1035925232752582790),(1228,936862535235526815),(1229,29319698108436787558088721),(1231,932332544376094859),(1232,9187577559523492823249),(1233,96768768532615),(1234,113813011087441),(1235,8486479672687237652682),(1237,9187451442787450806451),(1238,896317493198766215),(1239,109413756493959),(1240,8486331036855090659496),(1241,29319808793404826892607514),(1244,1121523315976364201),(1245,131955220652110),(1246,8560329705974331457736),(1247,1121530463808970968),(1249,29319845722928921377816598),(1250,7600909833267183206428),(1252,36574286156395326617550880),(1253,264948488252807814147404341262),(1254,240188175867049786649616834577),(1255,106115221553213),(1257,1040450275608510671),(1258,1121528814205984976),(1259,1080962878159519856),(1260,1121530462130938039),(1261,7932870154652696526982),(1262,12322888955985366491143),(1263,9187577558973266985127),(1264,136351656615990),(1265,132506721951920),(1266,27808651554922487624187926),(1269,34156102421726247030218812),(1270,1026919682966642856),(1272,29319845736440270149992480),(1273,819742553758810166),(1274,1562792506373488654),(1275,299616249518869623641804767264),(1276,34156139369251542462447686),(1277,6752292044734167334958),(1278,12618009843415447429145),(1280,36574249204355434696605725),(1282,824246703410520199),(1284,1121502422705234089),(1286,1666430276203339874),(1288,1657386792460812368),(1289,75264524642109967228846280),(1290,1040428282691272873),(1291,1121523865061171383),(1292,1558295504352436253),(1293,3039579),(1294,118211594076231),(1295,869298644146520118),(1296,14020070494803673833564),(1297,118761684885575),(1298,118761685942470),(1299,616568195125877223662843969680),(1300,1121523315976626377),(1302,106114550317102),(1304,117659959222411),(1305,6789226069126523510922),(1306,7637780809464249835658),(1308,14430118089),(1310,1040450275608092807),(1311,1121502422705299632),(1312,98967590600794),(1313,136905573728345),(1315,1121521666105204940),(1316,8560329705974532849870),(1317,136905372664009),(1320,75264487744119319828267208),(1321,100616455241875),(1322,1117005963795832910),(1323,35063091988392191936053318),(1324,106115221577904),(1325,29319808829433623911571482),(1327,13577312603838975057999),(1328,106115221553325),(1329,134702389682322),(1331,1044962122311327951),(1332,1121515068766748853),(1333,12987016787981905403921),(1334,34156139337730741036646417),(1335,927827291655610446),(1336,576949579437753854169768378502),(1337,72542006253456163523870832),(1338,9187564041576107335884),(1340,106394622638968621897572384),(1342,13023838208638473871374),(1343,100949106403997718168330257),(1344,693273019548548698589418889223),(1345,70428415436174596618125454),(1346,1121502422369706153),(1348,12618090910408166268950),(1349,12618090910408166268998),(1350,824246703410593939),(1351,9150368735829206351897),(1353,12987016787981905813536),(1354,264950301641537240492568870991),(1355,2974031),(1356,1121528813870399686),(1359,72543260848257297793810571),(1360,16443449524),(1361,106115220611121),(1363,98416425255046),(1364,8412683685342639022215),(1365,1121523863249158325),(1366,4280081522647009329181),(1367,532376786146502467953674535046),(1368,1035883995898519639),(1369,1040432681274695830),(1370,788210208669253766),(1371,136905372336297),(1372,8486322025255373201542),(1373,968361341193633882),(1376,1040455773166624934),(1377,6510321688),(1378,87421509361679),(1379,75263602093174969743147056),(1380,15369437304),(1381,125908511481958),(1382,69823399074509323402207383),(1383,132504104665261),(1384,128107534688406),(1385,32342566145363964701524006),(1386,127008760782983),(1387,8486326528305781694598),(1388,824246153117778006),(1390,828762947891486858),(1391,1049465171377447046),(1393,1035947225669755014),(1394,96218408771726),(1395,896312543517196423),(1396,14020606473185700462652),(1397,1585320401054203933),(1398,14020642506380766003260),(1399,927820695726727249),(1401,68915892971992665942253714),(1402,69520355917831526730317998),(1403,1085494515601866921),(1404,824254950485901447),(1405,12765628834750780792858),(1406,8412526042313250930856),(1409,132506654875817),(1410,9187564043225643098295),(1411,1040455771018895529),(1412,1661872248267030542),(1413,34156102417216048050872334),(1415,864790096045736000),(1416,7084360468456138932288),(1417,8892118868581959295122),(1418,1103501219140788375),(1419,7084337941660231131200),(1420,132506721845420),(1421,103915661418662),(1423,16617053857904990317674203731435069449),(1424,14020606418759874986044),(1425,36574286124867380446691360),(1426,14362165337),(1427,32342344752912628822786065),(1428,8523260545002160480320),(1429,8486466149785069477952),(1430,101716571013289),(1431,963856088674541596),(1432,34156102444242594422824985),(1433,833262149740863630),(1436,87421577379936),(1438,1121502422369697965),(1439,1121502422369714342),(1440,36574249231379230879907865),(1441,3712074668042790033862042644578336),(1442,34760011924705551143452694),(1443,9150634525731381903510),(1444,5030334722075239153055332603002902),(1447,6752314571529672384654),(1448,16644751449),(1450,69520060742900351029821599),(1451,25577393810342749760629556947743772732714110763015),(1452,12322906976431257542726),(1453,12322906976431257542670),(1455,788217355763310608),(1456,788217356300238983),(1457,963883576465236046),(1458,1103483076057931942),(1459,968365739173101703),(1460,972895727415115923),(1462,6752296552182353936526),(1469,299616249703458672563888324633),(1471,7651139671),(1472,96768768655499),(1477,128104850071694),(1478,64986219880867479893917830),(1479,968374535870070918),(1480,114857103268168691809222710),(1481,113812943519882),(1482,9150454358654328373421),(1484,752188559012774022),(1485,255044967790932805512935505942),(1486,91819892498566),(1487,117660629778487),(1488,117660630564950),(1489,128106460790951),(1490,58337386136415646721384502),(1492,869298094457921712),(1500,16175112368),(1502,69521204589668203077222534),(1505,824246703410618515),(1506,75264635363083714307678375),(1507,569517103240364572985693126790),(1508,75264635363083714307678358),(1512,1002755310541218761608228102150),(1513,673463562802440916150167601159),(1516,1121530463808970936),(1517,6789226074074862731402),(1518,6752296548333794738314),(1519,927820695659610193),(1521,6789226069126523469958),(1524,564555066033151200969620537478),(1525,8412584591307564245134),(1530,12618536779965952360470),(1531,1540348726748053526),(1532,12765628834200420999194),(1533,117655865303126),(1534,8855414554161495736464),(1535,13355924648408021327914),(1545,132504104591520),(1546,711654513434615946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872088 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e4433848b0cb5 0x56445d8089119e 0x23cc07881270582 0xf405a803100de) (w 0x2d7a037c20516a2 0x1afa05acb1702fe 0x4a413981a382fa 0x7c40ad80b502aa)) (q (w 0x2d60ad81f1041e 0x1be102803d00de 0x11840f3828101b1 0x1bc01e891111c2) (w 0x27244d2878a81b3 0xe741af80b5107a 0x14fc47f849b107e 0x1e6423084cd0a02))) (q (q (w 0x1b143cb879b0f3a 0x3640d580310642 0x252a037c06f007a 0x17ba05ac28101ea) (w 0x129a06cc8f3115a 0x20a2102c7430f5a 0x1b12107c479077a 0x11ec306423988c2)) (q (w 0xb56044818a856f 0x562179c1ab16a1 0x17c218bc27300fa 0x1b1218cc1270242) (w 0x5ee0ad896f02f6 0x47c37281710d89 0x5860b08704865b 0x24640d081a505d9)))) (q (q (q (w 0x5dc0b586da8343 0x68c442416182c2 0x5dc0be86ba8347 0x1e2a08fc32d023e) (w 0xcb63cc878f17f2 0x1db203cc8c700f1 0xcee01e879f063e 0xadc40c435180de)) (q (w 0x22b43ec80e316a2 0x1e7c190871d0356 0xd961a8806f007a 0x1c7445686bd0445) (w 0xd9437d879f0642 0x1fa41a8806f007a 0x2242cd422380de 0x5645a887c700d6))) (q (q (w 0x6ac07887d91176 0x17cc1b2c3210e3a 0x203401e879f0446 0x21621a8c35100de) (w 0x3c445d437d811e 0x49c190871c8703 0x88c2f9803d0f3e 0x17ca111c35100de)) (q (w 0x1ae438e8bc30d7a 0x5dc0bf816b0df6 0x1bc3cf822302b6 0x29fc492406f807a) (w 0x182435080911146 0xc5c0ac88ad118a 0xadc24880e30c46 0x1e743cb800f08f6))))) (q (q (q (q (w 0x38c483416b8f1e 0x17320bbc09102b2 0x1e2c59583ef074a 0x1a843c6841102ee) (w 0x5ac37287990d7a 0x1e743c7878d08a6 0x10f418f875a82d7 0x188c1f0860906be)) (q (w 0x2d440c5849107fe 0x2440aa815901c6 0x226c4924177807a 0xc7c32c875b0922) (w 0x17840c5417782ee 0x5da111c1fb1142 0x5de01e822306e2 0xc7c3b589070eb5))) (q (q (w 0x2440ac80e316a2 0xd9c1d2899a8447 0x1d9c3ad87590d3a 0xc5e18f87650cb2) (w 0x14421a8c433027d 0x38c26c8731120e 0x56402988bf04a2 0x2442be822311ce)) (q (w 0xf40b5817716a2 0x1004293422380de 0xd541ac84ad095e 0x136449c82510022) (w 0xc5c0fd808f11ce 0x5ac0bb86bd0446 0x1f12111c06f007a 0x944520431786ce)))) (q (q (q (w 0x23c473893909b2 0xc7c3ae435583f6 0x5ac0bb822306aa 0x5ae018806f007a) (w 0x105c1a984211779 0x3ec048894502ef 0x5ac018800f10b2 0x114c089868082d7)) (q (w 0xc843ce878d0dca 0xd56190878e8447 0x5041c9c03d11c1 0x1a61fd8068872f) (w 0xc021cbc39702d5 0x188c1818905141a 0x8e423c8491041e 0x1e743cc849b0a7e))) (q (q (w 0x162a1ddc3210f2e 0xf41dd43bd80fe 0xe5e1cb81fb02d6 0x5ac1cb803d06a9) (w 0x1244236862482d7 0x1e6411c84110a7e 0x2b5a1aac79d0f1a 0x2384490839781e2)) (q (w 0x104444343bb807a 0xeee0b583ba87e7 0xb560a982d502b1 0x16f21aac47906a9) (w 0x2fec221886707de 0x1ac04481af1646 0x56445d88c50d0a 0x12445a186230c4a)))))) (q (q (q (q (q (w 0xd5423c83210062 0xc8401882f3007a 0xeec0b5803d06aa 0x8e41798560835f) (w 0xc0411280de8473 0x198c1908b0f0526 0xa040578031036e 0x68407a81ab14a6)) (q (w 0xeec0b5803d035e 0x232435441af80de 0x5641b3806b0112 0xe0407887c90f6e) (w 0xc43ae81ab05e6 0x1cd43f08321063e 0x6bc01e878f02d6 0x10f418b880a82d7))) (q (q (w 0x5dc4a341af9512 0x1c14451885882ef 0x61e12b818685e7 0xc5e12b81b7045d) (w 0xf4490812711c1 0x4a41c9435582d6 0x1e3a1aac16b06aa 0x88e2b080310446)) (q (w 0xc2420583a309a9 0x263c23982850ab2 0x2c3c372853f124e 0x1e5c3ce878f0f32) (w 0x188c43e87890e4e 0x189c41686250d0a 0xc841c0c3710922 0x4940c38b130062)))) (q (q (q (w 0xf4007804f0252 0x1bc1aa816b0222 0x1cd40dc887080df 0x49c0918222830f) (w 0xe020c3c111030e 0xafc0db85610cc6 0x3140938123015e 0x1bc0c381a10196)) (q (w 0xd540b58111007a 0x1be1aa803d0472 0x32e02880490af9 0x25bc0bf817d0d25) (w 0x2a340d1815b02f6 0xf40f8816b82b6 0x25a40d0417b80de 0x7c40ad803d023e))) (q (q (w 0x61e037803d02f6 0x1e643c5849b17fd 0x1a820d0c79d0f1e 0x2242d286e502ea) (w 0x68c062811d02ae 0x5ec0f8815b023e 0x1be0c3806f007a 0x241c40c411d8676)) (q (w 0x22ac3ec80e316a2 0x5ac2f9811d06fa 0x47603787e9007a 0xd943cf411f872e) (w 0x47c037880d007a 0x158401e816b023a 0x47601e806f0f3e 0x8cc11a81e10255))))) (q (q (q (q (w 0x4ae005867e823f 0x5ae5f581f70021 0x5ee1e284ad0ca1 0x149a0c3c2d31401) (w 0x17d20d1c4ad095e 0x8120dcc10f01ae 0x45ab41f18a02 0x5bc0bc86948003)) (q (w 0x7de00483b082f3 0x42a102c249083d 0x35458f422381aa 0x29d211cc10b021a) (w 0x4a42f741a38346 0xc141024249824e 0xb16162876e840b 0x148a190cb210fc5))) (q (q (w 0x3e4553433b84b2 0xd9653e849286ab 0x12621bec3ef00ee 0x2d6427b8a5f06be) (w 0x1a2c46288fd0b1a 0x8f428083ed0d06 0xbdc3f8423d874a 0xe061d2897c85ef)) (q (w 0x1e44377815f0e1d 0xfc4102415f82c2 0x8164dd857282c3 0x27321bec3a506f9) (w 0x69c57b439387de 0xdc0388580872f 0x21f41e8846f15f6 0xfbc2498623118a)))) (q (q (q (w 0xdf43504037874a 0x7f21bec78b0f32 0xe0202ec05d00c6 0x203a031c61b126a) (w 0x6ec26341fd87da 0xf4c1d281fc8763 0x48c39641fd87aa 0x5a41c943bb824a)) (q (w 0xe4e1d185ec82d3 0x11ba0b4c3a502d1 0x1f1a1e2c3a50c62 0x3d40cb43d38886) (w 0x19a07ac2bf10ea 0x2be2033cbd909c2 0xb8453443fb803e 0x8601081cc881f))) (q (q (w 0xb8e17182e115f9 0x105e117873b0461 0x4c18688bd01b5 0xaec59f80450202) (w 0x33c07f88f10aa2 0x7c095442185ba 0x116c22f85f48847 0x10ce14b82e4884b)) (q (w 0x112e16c8b650ad9 0x71c1bdc37b10c1 0x15441b7888888a7 0x70c55982bf0cc6) (w 0x20604083e088d7 0x13ba245c3d91099 0xa04043448f95a2 0xb645b28bd8810f))))))) (q (q (q (q (q (q (w 0x4840c081528933 0x12be50b803c893f 0xcb2263c4e90f21 0xf340a1814713ea) (w 0xf540a2832c8287 0x183c30586030c2e 0x50e1e68143087e 0x10e20a2c4790f21)) (q (w 0x11bc30c8893098e 0x51e1b383a5028a 0x1a02196c3a50f31 0x2814350443989d2) (w 0x1a020bac15b02ea 0x10e43c844d388aa 0x1e34088815b0f3a 0x2a243c744d58f1e))) (q (q (w 0x13342af86730c12 0x1b1407482c10f36 0x2f41c944e98e0a 0x4640f7802f0056) (w 0x19cc086810b09fa 0x18242d189350c2e 0x19a4309860f0c16 0x58c07484111512)) (q (w 0x7ac12e86a10f1e 0x126c27482350466 0x1e4c16c879f0f3a 0x1e6442b87890e4e) (w 0x1b1447087970582 0x23843ca811f0e0a 0x1e7c16c811e817b 0x23843ca80bd08b2)))) (q (q (q (w 0x123a05ec6c510ae 0x2574064809f0916 0x105418089370426 0x70c3ca8449019a) (w 0xb645888b0f0502 0x6dc0e08195015e 0x1e2a04fc85711c2 0xd7c20281131086)) (q (w 0x1e3c3cc86e5011a 0x24dc3ce80c90892 0x6d43828301062a 0x2c3c14081c30f2e) (w 0x65405782d91622 0x215c47081b70382 0x7040ca8b69013e 0x295a046c85711c2))) (q (q (w 0x14fc24d879b099a 0xc0411287991632 0x2d1c1af8405019a 0xa4c3ce80c90892) (w 0x2343cf866305da 0x70c3cb81b7089e 0x7040ca80af0502 0x20fa04fc85711c2)) (q (w 0x14fc1af879b0936 0x3245a38b190f32 0xa4c180879d044a 0x2343cf866305da) (w 0x27c05781c30f2e 0x6dc0e081950502 0x2562046c8e110ae 0x10143cc853f0936))))) (q (q (q (q (w 0xa543cf80d10f3a 0xb0442b828105b2 0x1b9459887988193 0x1e4418183150f36) (w 0x291c2b3830111d6 0x32458782ed1622 0x1e5c0db8795011a 0x2bc36282810386)) (q (w 0x215c47081c1032a 0x287425e408d813e 0x188c41187990936 0x1e443ce847b0922) (w 0x27c0e18797036a 0x48c0af86e50f1e 0x7040ca808d019a 0x1e42046c8e110ae))) (q (q (w 0x27e16c879f00de 0x2caa066c5b10291 0x213a068c35f11aa 0x34659580d103c6) (w 0x3443cc83a50285 0x1e743c684110e0a 0xe2a068c85711c2 0x114445f88850ae2)) (q (w 0x50e42b88e1036e 0x215c04c841b1109 0xe0a0f7c8e103f6 0x2e4c481886b135a) (w 0x7ec1b781ef1716 0x6dc068878b0286 0x3463c7885711c2 0xac060841d0bd9)))) (q (q (q (w 0x14ec29b851d077e 0x194c0a480ab015a 0x23142d8859f123a 0x2ae0b186070bfe) (w 0x2ac1e883a50f1d 0xfc40b1849b0636 0x2c1c03586a10f2e 0x8bc11a823704aa)) (q (w 0x1c143c487270f26 0x22fc3c58035036e 0x23840fd83170f36 0x1b143cc836f10ae) (w 0x9dc07180fd110a 0x34405782b9057a 0x215c47081b70f3a 0x52403a86a08157))) (q (q (w 0x187c3cd85b1077a 0x7ec38287490bae 0x170a068c30311c2 0x14ec1b582070826) (w 0x199425e8bff09ee 0x186c30c863b126a 0x1b943cb81b50e92 0x12409288d7046a)) (q (w 0x215c2b187050f12 0xe9447081fb006a 0x1e6c1de86a08287 0x44c06885d702ba) (w 0x24dc58784d90dca 0x8d415a83010606 0x23840fd88570e0a 0x33430f40d181c6)))))) (q (q (q (q (q (w 0x336089874902ba 0x9440aecb0b0f35 0xad41178163846e 0x136458783150602) (w 0x1fc35080cd0dca 0x1e3c0a180d100d6 0x7ec05588570e0a 0x346071879d11c2)) (q (w 0x13640928221161d 0x1a8403a80cc8287 0x24d41c0879b077a 0x1b943c787490c36) (w 0x1c1406882770286 0x23840fd80ab10ae 0x5743c740d181c6 0x1fc2a886a104a2))) (q (q (w 0x235c15c823700d6 0x126c3cb81c3109e 0x2ac42b879501a2 0x1e643ce88e103f6) (w 0x18e031874881a3 0x1014208844d0f19 0x14ec50d847482bb 0x1e340ae892283df)) (q (w 0x5dc3c78799036a 0x1e5c15d8277057a 0x215c3ce80d11566 0x23840078009079a) (w 0x576208814681a3 0x2bc3c682218f32 0x7040e188850f2e 0x1e74068885711c2)))) (q (q (q (w 0x2bc07e888484ab 0x57426487968727 0x1e74013879906de 0x9541c9878d17c6) (w 0x1e32068c0d110ae 0x95415e43bf82ba 0x3463c7885701a2 0x11440fa85510571)) (q (w 0x1e2c05587950382 0x956470885701a2 0x2c4442b822504f9 0x240a13ec0ab11c2) (w 0x2c6415c8adf0456 0x213c0fa80d10f16 0xfda1f8c85711c2 0x46421f853b06da))) (q (q (w 0x199430e878f0822 0x13e4325864f1126 0x126c1f8879b0a02 0xa1413e884f0f2e) (w 0x1e2439381eb1622 0x1e74382832510ae 0x221405d87990f1a 0x23b208cc8e10156)) (q (w 0xdcc3cf89df0532 0x6d4181879d0f36 0x290c4f2427d8f2e 0xfac08984810f3e) (w 0x1c142ca82990dca 0xf942d5436d90ae 0x57c29581130902 0x84c10c806b0dca))))) (q (q (q (q (w 0xdb458785dd062a 0xae43c781c304fa 0x1b1408c838b11ba 0x9544428aa7018a) (w 0x38c05587050f32 0xe4c3c688e10f3a 0x144180411990ae 0x6d43cd827d044e)) (q (w 0x57e3cb879d0936 0x1e442b7806f0f3d 0x26341f18a830882 0x2ac00480510196) (w 0x7ec049885711ae 0x3443c5811911c2 0xf7c034805484ab 0x132c2b5879e80d3))) (q (q (w 0x18ec34184b9124e 0xe74239861b10fa 0xc04181829900d2 0xef41288b0f04aa) (w 0x126c089848102be 0x1b943cc879d0f1e 0x6d415a87970286 0x24c11b823511ae)) (q (w 0x1c1408c81fb11d2 0x1e2c055885711c2 0x14fc486406981a2 0x1e6443185010f3e) (w 0x9dc2a885dd0f36 0x2ac3ca879d0576 0x215c0348ab30f2e 0x24c11a88e9046e)))) (q (q (q (w 0x34447081fb0f16 0x70414081948157 0x2ac068c2bd0576 0x1a642b88e100d2) (w 0x1e7c22c82ff0191 0x1a43628b1105b2 0x23840e18797036e 0xfac37240ab90ae)) (q (w 0xa4c043879d0f1e 0x215c382855705da 0x12e2064c0690d8a 0x113c31d86650e52) (w 0x28644f2861b0c32 0x1e3c46e81130902 0x44e3cc879d0936 0x1b92043c315010d))) (q (q (w 0xb6458780870226 0x3a405580c90f3e 0x2340ca87970f1a 0x6d40e081c3036e) (w 0x215c4708705057e 0x2582046c0690d8a 0x51c3cc40ab912a 0x1e2a064c8dd0f1e)) (q (w 0x3243c540e98442 0x23843cb80bd0132 0xa040cc8069055e 0x7a408f40bd90ae) (w 0xabc1408199017a 0x215c034808d04f6 0x66205ec79511c2 0x215c04682810256)))))))) (q (q (q (q (q (q (q (w 0x1e5408f80bd0f1a 0x1a4157827b11c2 0xefa046c857011a 0x11ac3cb878f02ee) (w 0x3c00488570f2a 0x23447080930f16 0x1e3205ec7990f3a 0x70c3cb81770192)) (q (w 0x1e3c3cc81631702 0x2f416c82df161e 0x24c03f878b0d42 0x24034885700d6) (w 0x2f6470808d001e 0x126c03182270f15 0x1e6c180879d00a2 0x1e5c38285dd126e))) (q (q (w 0x8c411b81b511ae 0x8d415781430dca 0x1a405e8b3310ae 0x18e470808d03f6) (w 0x1e3c031809f0021 0x215c46b80090f2a 0x7ec03480bd1666 0x18e3cc88e1011a)) (q (w 0x1a82046c213161d 0x1fc372878b019a 0x238438281430126 0x18c158806b01c6) (w 0x23204fc06910ae 0x221406283010526 0x8d4117878f013e 0xacc47083fb0712)))) (q (q (q (w 0x1a442b80630562 0x2254544408d8f32 0x14fc22c878f12c2 0x2c4416c879f0f3a) (w 0x1e3407186c50582 0x1a415882b301ea 0x18c47081fb10ae 0x2ae29f80aa813f)) (q (w 0xb0446e879d0876 0x1b1422c806301c6 0x2ac05940bd80d2 0xb7c05e879e8157) (w 0xacc07a878d013e 0x215c03480630562 0x18e470808d03f6 0x18c3cb8bc701d1))) (q (q (w 0x1a63c78831086e 0x132c27087450f35 0x23611984c3046e 0x13e4298814508d9) (w 0xab458c879b0a02 0x2340da84bf044a 0x182c2ec858d126a 0xd7c21f86130c1e)) (q (w 0x7ac3c784111206 0x27f43c8409f8f32 0x2f632588930167 0x13fc28088690f35) (w 0xe9411280bd09f6 0x1e6404f878b06fe 0x6b4149830103d6 0x10dc034870905ca))))) (q (q (q (q (w 0xb0436288310ede 0xdbc3c7841105ce 0x3c00580e30f3a 0x7b40a780c7024e) (w 0x257a04fc06301e2 0x62c22a870704ba 0x2f637286c50f22 0x2f2066c455056d)) (q (w 0x24e41188b0f0626 0x7b418182f5126e 0x2ca05ec8310f32 0x14f40a2846d0c16) (w 0x1e7c3848b0f053a 0x23743ce8069096a 0x2f418081f506de 0x53c04f878f0f32))) (q (q (w 0x1dbc41881ed0d8a 0x49c07880c70186 0x1a6031800b001e 0x1e7c30d858d0119) (w 0x12d41b7846f0f2e 0x1e641d2841102ba 0x2943b781450f3a 0x1e2c36280250f1e)) (q (w 0x1a444280271202 0x10dc518883100c6 0x27e22a8790811b 0x296305861708dd) (w 0x2a240a28411074a 0x1e743c5879901c6 0x1e42059c78f098e 0xf7c1af83e51302)))) (q (q (q (w 0x38c26380b307c6 0x2ce031814f02b6 0x182c30b814508dd 0x2cc1ce80e31512) (w 0x1b1404f879d0822 0x120437240b38f1e 0xad430b814308de 0xe94197837f0c16)) (q (w 0x1e3c46e87971512 0x12c3ce836f0192 0x10dc0aa80911146 0x3dc442827301c6) (w 0x18c046879900d2 0x12e362809f0166 0x1154575889b0879 0x14d4143819080d3))) (q (q (w 0xb7c15d408d8a76 0x2ce1f78364813f 0x11dc24e80e70d89 0x2f63c787270f26) (w 0x1e5a061c1c30991 0x31e1e6878f01d2 0x562064c1c51731 0x44e06480f595ca)) (q (w 0x263c07683ab0235 0x11e43cc860d13e2 0x1b140c58455025a 0x56c451808b0176) (w 0x1e24393815302b2 0x104402580630282 0x4661e687910f1e 0x4641398b2906f5)))))) (q (q (q (q (q (w 0x5d421c412b80c6 0x44413981210dca 0x51e3c780630287 0x576073811b131d) (w 0xf4454483a7017a 0x188c1b088c50c12 0x115409684951192 0x1a84362818b07de)) (q (w 0x1e2439380170106 0x1e3c20880630282 0x5e035815b0f22 0x11e41b4815d0c19) (w 0x1b1401a84551192 0x4b424f86a10142 0x10440a087890e4e 0x54c0ad878b0f1e))) (q (q (w 0x12c3c8815900d6 0xcb44f8408380c6 0x54c0ad86c508aa 0x1b9423d80630096) (w 0x5c04187910f1e 0x1e2c0a3815302b2 0x104402580630256 0x5e41887910f1e)) (q (w 0x1e5c3c7811901d1 0x18c4188143002e 0x7b200bc7910f1e 0x31c26a80c916da) (w 0x484372804b086e 0x20e0318127162e 0x1e2c495815b0871 0x9cc09086e50106)))) (q (q (q (w 0x1e3c02580630222 0xf12041c0170f22 0x1ac3c78799028a 0x18c04486a107de) (w 0x1e443c784110f16 0x12c03180831176 0x18c0418159002e 0xa448140178096)) (q (w 0x1e72041cae50097 0x296c3724017802e 0x28603181110242 0x2f61bc814d07c1) (w 0x3e409380b10579 0x3a613581ec818f 0x18c07c80f31109 0x2d0208cc0170f1a))) (q (q (w 0x3a40ad879f058a 0x1e4403180170f1a 0x2043c5412b8d8a 0x132c5d180b71286) (w 0x2f642b5879b04ea 0x7340d684790256 0x298c141878f046e 0x8c411a89390f3a)) (q (w 0x53c1aa883103f6 0x19407d80f901e6 0x5c3c680e902b6 0x1a82040c79100c6) (w 0x127c03588b11396 0xbf43cc82d502b2 0x5c3c680e902b6 0x20c4040879100c6))))) (q (q (q (q (w 0x4ae3c7879108f2 0xf343c7847906f9 0x2c40ac82f30f42 0x6ac0578755057a) (w 0x56c03281410256 0x18c00b878d01d2 0x26ca040c0810f22 0x1e3c4b283e5073a)) (q (w 0x4841bc80bd0dca 0x3a40ad811104e6 0x2040f388310f22 0x2f603180170f1a) (w 0x2dc34383130315 0x23a433683010426 0x56408c81fb117e 0x3a43c588b1017a))) (q (q (w 0x1e3404081e71062 0xda05ec063002e 0x5043c48727028a 0x1e6405e879102b6) (w 0x3a40c086a1025a 0x4ae03180170f1a 0x1ac04488770d41 0x1b943cc80bd0f22)) (q (w 0x79c418878f0256 0x18c00b878d0102 0x8d411e81cc8287 0xc043cd83031272) (w 0x4640c581fb077a 0x11ec0a1815901f2 0x1e643c7812b0dca 0x79c418879101d2)))) (q (q (q (w 0x18c00b878d0102 0x7ac0d04119817a 0x28f43cd87970bc2 0x186c22783ed126a) (w 0x2bec35080a11366 0x20c40ad8b27074a 0x2f41e6808103ce 0x1e3407482730222)) (q (w 0x484372847b002e 0x1e4403181190f1e 0x104423a40178f32 0x440068be880c7) (w 0x2b8c0fb89a6801b 0x6ba040c6df148e 0x6d407184b911a2 0x286147888b0576))) (q (q (w 0x1a4434d806b0e29 0x46650986b0817b 0x1302095c561002d 0x13f20a1c9bd071e) (w 0xc020a2c18f0326 0xa54146813b00ba 0x594375870b0242 0xcfc36487cb02e2)) (q (w 0x56c4b5830d04b2 0x1b240b887ca80bb 0x9941a083110dd6 0x56c330805d0e62) (w 0x1742e8878c80bb 0x17438d87ca80bb 0x4ee23c849080bb 0x2aaa041c0990105))))))) (q (q (q (q (q (q (w 0xc3c39840998526 0x10cc2b74147861a 0x84117415d8ad2 0x25d41e740218462) (w 0x17411b84871292 0xfe40c186eb0fa6 0x1c2c3e581850d4e 0x2274524415f864a)) (q (w 0x1cc40fa856916aa 0x14f43ec8a0905c2 0x14644968a210996 0x18a4312858d0d0a) (w 0x1742808487079e 0x1f4c319833d07f2 0x1a9c0c186eb06de 0xc9438587cb030a))) (q (q (w 0x57e3ba81ed02be 0x121c3468879079d 0x1a9c3e5815f0d2e 0x1c2c0c181850dd6) (w 0x1dd402e81ed064a 0x57e3eb87d31742 0x8cc29683d90989 0x1cc438884e50376)) (q (w 0x5961708b9e82c7 0x25fc0fa83d90461 0x1384260871102c6 0x29240b281638fb2) (w 0x1f64270856b137e 0x292c0b18a1282cb 0x58e3ec8565052e 0x2c64328848507bd)))) (q (q (q (w 0x2a8421581ad058e 0x5940b1898b1492 0x138426187cf0eea 0x58e0af87d50fb2) (w 0x1f2a0b2c25b173d 0x1cc2f0809b14f2 0xb042ad867d10f2 0x1745d08147117a)) (q (w 0x57c3ea82310aae 0x13041ec814282e3 0x28540b884cb0a5a 0x5940af87d50462) (w 0x57c3ea87750f92 0x2d4423c8b228287 0x17445e82c10f96 0x2e8417a87c90aae))) (q (q (w 0x1f540b18bfb0286 0x2c6c19e414382be 0x37c58c81e503be 0x58e12d855703ea) (w 0x8420b81a71631 0x1f540b1816584b6 0x58e0a18ba102be 0x2adc17181470679)) (q (w 0x59412d87cf03ea 0x1f540b187d91742 0x18cc1b7814302be 0x51e4978aea8287) (w 0x57e18a831315f9 0x115424a889b1511 0x59630a862082c7 0x5c618383090b05))))) (q (q (q (q (w 0x15444eb82930575 0x4aa0bac1b70ffe 0xc3c0e081918492 0x104447a41a182ea) (w 0x1f0c3f283670902 0x56445d87d500d6 0x2054407812b0356 0xc3c18a86f70342)) (q (w 0x5d60e1880902ea 0xabc06c85cb0255 0x5d40e081f50602 0x8ac0ac812a81b3) (w 0x275c15d830105ae 0x6dc3ff80d90aa2 0x4942f740d982ea 0x20dc1c541238246))) (q (q (w 0x5d616e803c824b 0x5d401e88630575 0x70406c82490256 0x68615e80d98386) (w 0x8bc596821313ad 0x5d409541af8526 0x275a0d0c1a1115a 0x73614982db061e)) (q (w 0x8341168a5314e5 0x68406c89d70426 0xe9405e41e58526 0x4ac42f81e4817b) (w 0x7360d080d1039a 0x203c1d2849b03dd 0x5643e188090222 0x17bc04a845111ae)))) (q (q (q (w 0x10440d082770502 0x20540d587d50fca 0x79606c82bf01b2 0xa0417c8b610bdd) (w 0x4ac0f282bf0342 0x28fc01e41a181b2 0xafc140827b15e6 0x3643ff81cd0342)) (q (w 0x68656a88d681b3 0x17ba0e6c2db0255 0x36407880f711ce 0x7364eb81e1039a) (w 0x2e0411a807f04e9 0x3c4095407f83f6 0x12418041e181b2 0x7c0f081a503f6))) (q (q (w 0xb5c14980d90562 0x1fe0d4807e834b 0x1fc11a858f0255 0xacc0e682d7034a) (w 0x12460a407f81b2 0xfec18081510246 0xacc3ff811f035e 0x7d40d680d90562)) (q (w 0x644180404980fe 0x3641fd8235056a 0x47e047812a80ff 0x1241c585ef00fe) (w 0x1fc203fc0d907f6 0xbc415c81c300de 0x3641fd803d00fe 0xbd403fc8170092)))))) (q (q (q (q (q (w 0x1241158a328247 0x4aa0a8c0d903f6 0xa0413d819195e6 0x163c3ff82330572) (w 0x54406c804903f6 0x494095415180fe 0x48c0a881c10bde 0x36402481fb0b1e)) (q (w 0xa644eb407f80fe 0xae40db8bc5024a 0x172c06c8aa70bde 0x8b2091c04900fe) (w 0x15445798a0905de 0x9400f82b904f6 0x1ffc2e581230016 0x48e03f804901b2))) (q (q (w 0x36409185410255 0xa645e241238092 0x36415a830111da 0x24124807f0092) (w 0x48c0fd808f11ae 0x48c0fd808f046a 0x1ffc0c8822e82a3 0x54409181fb001e)) (q (w 0x64602482b904f6 0x19c20d2c1510255 0x1d2425e87c306be 0x16b42d786170c72) (w 0x20842208a50835f 0x1d43e180cb0ce2 0x1ad424d81af0292 0x444028815b0fca)))) (q (q (q (w 0x1bdc1148259101e 0x2ea418085fb102a 0x275c186854f09b2 0x20240d285cb178a) (w 0x6d415a81c3036e 0x7ec0a887190322 0x12403f81230012 0x1263ff80d901c6)) (q (w 0x14616b89df0079 0x1d654584110149 0x299c4a685250261 0x1fe04780fb0cda) (w 0xb742fd83910685 0x26340278a82814b 0x7ec53840d98136 0x28d400480d910b2))) (q (q (w 0x3660d4809b05b2 0xd1c1a584f70f59 0x4c6584851c8247 0x285c15881e314b1) (w 0x243c4e9810082a3 0x2b3c38180a30c0a 0x54433c8a610b96 0x7c13d828113b2)) (q (w 0x243a051c2b111e2 0x2b3c080844110c2 0x9ec14086790b96 0xac4478801f056a) (w 0x2a1452c401f8146 0x7e00f80a38562 0x13bc1a983991355 0x47a080c27b01ba))))) (q (q (q (q (w 0x19e200fc08f003e 0x9ec18b822f04a2 0x54647287ec823f 0x1f6a0c8c42f0851) (w 0x6963f987cb0cd2 0x4aa0d7c3270e1d 0x8b20e6c4e701ee 0x23c40708af30616)) (q (w 0x9ec14081cd0842 0xac410480f7056a 0x47a070c4e701fa 0x211c09540fd83f6) (w 0x38447880fd00ce 0x47e13d82b50562 0x73621783510665 0x11a40c8842d027d))) (q (q (w 0x4a407d831500c2 0x19e427580e1023e 0xac447880dd09da 0xffc1d7413f84f6) (w 0x15413180b90323 0x1d720f0c14f0316 0xc7c3b5875b0c1a 0x244400b891b02f2)) (q (w 0x9ec47c81e112de 0x4a415a80fd01c6 0xcc1ab817981f6 0x2415a80fd108e) (w 0x19e407081f9023e 0x19c47880dd09da 0x4fc22782b104f6 0x1d9411f875c83c3)))) (q (q (q (w 0x78e3b5875b0ece 0x5520f2c31f002d 0x784020805f0316 0x13ac094813f08d2) (w 0x3ec15a80fd108e 0x13b433c80e1023e 0x9ec03388f101ba 0x1040aa413f8562)) (q (w 0x246c0f285468083 0xcc0bc81e19222 0xd5c15a80fd108e 0x7e409f856d0666) (w 0x23c427686790082 0x37400480670252 0x47c07d827b0562 0x3f4423818b01c2))) (q (q (w 0x19c47880e1056a 0x732020c2b104f6 0x152033c31500c2 0x1f402f80b90322) (w 0x24019812904c6 0x10413d867903f2 0x15b4199835700ce 0x3742768679027e)) (q (w 0x4a415888f104f6 0x692020c0e1023e 0x54033c7f302a2 0x236a03ec27703ca) (w 0x1f40f140fd8122 0xad407080fd01f6 0x2b1a03ec27701c6 0x1fc417b83031036))))))))) (q (q (q (q (q (q (q (q (w 0x4045428015067a 0x2440aa82b1030a 0xad407080fd0252 0x1f422781e50082) (w 0x1d6c22a875e823f 0x3ec03e811f0d82 0x1f615a80e101fa 0x1dac3ad80750eb9)) (q (w 0x1af447c81e103ca 0x2d143e5407584e2 0x5447c87db0fe6 0x86c03a8183009a) (w 0xe7402383ad0a1e 0x7e4094809102aa 0x17c59e818a808f 0x2e202fc21500c2))) (q (q (w 0xcc0aa818b00ea 0x4a402a839d0012 0x15418a80468067 0x244094815500be) (w 0xc3c023406183f2 0x1541eb80610066 0x12b433c81f900be 0x132426189b906be)) (q (w 0x2440aa80fd00fa 0x10415a80e304f6 0xdbc070812901f6 0xac41bf81008067) (w 0x3ec0208009056a 0x11e1b780a301c2 0xdfc0f081e503c5 0x3ec00480e306de)))) (q (q (q (w 0xad40708033008e 0x23c11a403384ee 0xad4019804783f6 0x5f4483403381c2) (w 0x1b043ad875f03c2 0x3840fd8b4e80bf 0x13200fc0e1003e 0x7c01988e10082)) (q (w 0x10401985628083 0x233c5ef87f08083 0x1d6220838280c3 0x1f616f84ed01b9) (w 0x1f415e828b10c5 0x10413d867905be 0x28e4ba849280fb 0x22ea034c0ef00d1))) (q (q (w 0x215445481fb1576 0x2e604d837706f2 0x2e40a1845512ad 0x7b40ad87db0d96) (w 0xf944b2835f053e 0x2abc51840b992a2 0x10fa070c02703f6 0x2dfc31184110c12)) (q (w 0x2604597847b0926 0x38455a80f30286 0xd7c04d80e3004e 0xa7c0f6818302b6) (w 0x47e18e80170062 0x22b40938ae71569 0x259404d811f02b2 0xc405c895107ca))))) (q (q (q (q (w 0x26c5738b38823f 0xb8c19e413f92ca 0x546118838703ea 0x8dc12d89490fe1) (w 0x183c09a858d02a2 0x104425a843f0fea 0x2f1c3f781430fe6 0x9c0708ab501e6)) (q (w 0x1fac09f88bb01c6 0xf9405c811f0d9a 0xa7c4b2895106be 0xc404d831d002e) (w 0x1f6c1af8b448173 0x60c3f988f91202 0xe740a1800f01c6 0x5c14f81ed01e6))) (q (q (w 0x28e4201411f863a 0x239c1d6866d04b6 0x4fe04d8ab50206 0x4fc00480271205) (w 0x47c09fc1850136 0xc7400b829f03da 0x23a44d18194823f 0x1b2a0bcc09b0466)) (q (w 0x1be20c8c6ed00d2 0x6445a286d700d2 0x56c48088f906be 0x38c18e80170306) (w 0x3cc0a181ed001e 0xe7408f813f053e 0xc7400b829f03da 0x49c0418ab480d3)))) (q (q (q (w 0x26c0348159115a 0x2522034c0310172 0x28e53780838146 0x1f043e1815b046e) (w 0x1edc223854c8173 0x19ac0a189fd083a 0xc1c19e85b300ca 0x1a1457482050606)) (q (w 0x90c31186250c12 0x29bc0518493048e 0x1cac3dd87c10172 0x60c37486a502b6) (w 0x61446787c30d8e 0x155c14f81ed0f72 0x20e2051c31d002e 0x1f1c52a82cb0886))) (q (q (w 0x6140ad88cf0146 0xa7c0f686c70f72 0x51a051c31d002e 0xc3c05ccb190996) (w 0x22f417580b8823f 0x1f1c52a82cb023e 0x1ee40c186e902b6 0x96c14f81ed0d8e)) (q (w 0x2e6051831d002e 0x1f14077860d0f6d 0x22f4032814316c6 0x2e45378ab7070e) (w 0x1ee40c1815b0f7a 0x96c14f81ed0d8e 0x1a4051831d002e 0xa6c3b640698062)))))) (q (q (q (q (q (w 0x14b429584ed09fe 0x51a051c3f50606 0x13b43b682cb08c2 0x15e427f85290996) (w 0xf9424986250d0a 0x1b0418183f50146 0xa7c19181ed02b6 0x28e243831d002e)) (q (w 0x1b8405184270679 0xa7c0f6875f0306 0x28e18e80170646 0x1b041658533017d) (w 0x7b43af81830dc2 0xc8c18e8017053e 0x9e4017810c8173 0xaac151802f8002))) (q (q (w 0x208c2fb84b9096e 0xed431786230b46 0x1494227808115d6 0x150c2b5856d0996) (w 0x12f2040c4870a7a 0xa841548503005e 0x24b4208840b054e 0x2414342846d0a6e)) (q (w 0x188c31285a31046 0x126c2438aeb0c5e 0xf7c1d6809c805f 0x1014224814f01e6) (w 0x28942e7835f14ae 0x18cc26585250346 0x113c22a856f081e 0x126c3ae8081005e)))) (q (q (q (w 0xdbc3b583cb0eca 0x98419c826710b6 0x2e43b6804d0146 0x1d843ab87630e3e) (w 0x61434e815b0d82 0x7b43af81830dc2 0x1d9c18e8017053e 0xc403483230eb2)) (q (w 0xbf402582be805f 0x49c4fd8721127e 0x12e01887530252 0x56404b8ad7127d) (w 0x1da41b9876c80d3 0xc0458c80dd0606 0xad40d481a703be 0x6d44cb81cb12ce))) (q (q (w 0x2063b287670ed6 0xae419a805f002d 0x38c3ae876b0602 0x15f4029808102aa) (w 0x27ec078893f01f6 0x19a202fc06901ee 0x17c13b8033151e 0x38c07d875b0d82)) (q (w 0x1dac3b2849b00d2 0x2aa02fc75d0ece 0xf43b6801705a6 0x38c019875b0d82) (w 0x66449f899f10b2 0x11e448d40338502 0x258433a846d00d3 0x14cc00b841105a6))))) (q (q (q (q (w 0xfe424b40818ed6 0x21a40f087690476 0x246c136803b08f2 0xb64009818b010e) (w 0x1d8c00b80810eda 0x1b040f3875b0eba 0x5d434e815302b6 0xafc390808b03ba)) (q (w 0x1d9c4cf81590576 0x1d7402f84530066 0x33437040138ed6 0xee0ad81830ebe) (w 0xec48d81e1120d 0x3c449f815502b6 0x1d6c360801301c6 0x17c229803303ce))) (q (q (w 0x1d64025876b0eba 0x4e01780310ea6 0xce01e82dd06b5 0xce01980f71671) (w 0xc3424481df01b9 0xee01e82dd061e 0x2c14163842b17b1 0x7e40df821704de)) (q (w 0xec1808af5067a 0x2940c287b90e72 0x3dc07880410572 0xf416e85571592) (w 0xa04447403b8066 0xec0ac82bb0412 0x5401e82dd0066 0x23e4041403383ca)))) (q (q (q (w 0x8dc2418783174a 0x1de40c1815b067a 0x9fc178803b8f02 0x2e9440f404b83da) (w 0x287c471878300bf 0x121c0c2869f0606 0x2063bc81830dc6 0x204180825f0679)) (q (w 0x3c0f681e50096 0xcd4213404b8f02 0x7940f6804b0103 0xec12f87248097) (w 0xee00781ed067a 0x121c041c0430f09 0x1e1c230803b0606 0x1de40ad86c30096))) (q (q (w 0x7b404081830dc6 0x7940188033005e 0x17c34f403b8026 0x60c3718487030a) (w 0xb3c041404b8ef2 0x12c2fe8ab70f0e 0xc0c50f8337090e 0x60c371877902b6)) (q (w 0x17e3c081e503da 0x2172021c4610085 0x15ac52380750a4a 0x85c18040758ada) (w 0x1d42a78291058e 0xdbc56080430f0e 0x120c13381c90f0a 0x1df402585fd07fa))))))) (q (q (q (q (q (q (w 0x2443bc815b0d86 0x267c02f833d0f02 0x40c0f281ed0102 0x29aa021c897133e) (w 0x1a7c3bc8ba5037a 0x7b40c186e3030a 0x85c14883008097 0x113c16783e50ada)) (q (w 0x7b40ad8aeb0926 0x298c03a4083890e 0x85c1ef830102f6 0x153c03a408b87fa) (w 0x27243a0857280eb 0x1d43c382cf13c2 0x22c1f282c70832 0x1dfc04186250d0a))) (q (q (w 0x99c0e4836f1582 0x12c2fe83fd0906 0x8dc02183070612 0x1df43c0805f067a) (w 0x2040ad87230ee2 0x121c4cf81030122 0x1de40c186e3112e 0x1dcc01d81e503da)) (q (w 0xc401780130066 0x1ddc15b87848077 0x38c07c877508aa 0x1b0c01d809702b2) (w 0x1b8c3bc815b0ee6 0xbc0f281ed0306 0xee01880130066 0xf043c284d30ee9)))) (q (q (q (w 0x1b8c0f6815b0efa 0x7940f687790306 0x27cc0a6814b0eee 0x7b4361803b0222) (w 0xc400980330ee6 0x1c4c4c74013805e 0xce22a84110c1a 0x2dc51c807f153d)) (q (w 0x384336885512ca 0x3cc44b817903f6 0x50c55489f31176 0x874439877d0066) (w 0xdbc3c281ed02b6 0x1dcc009877708f2 0x9d2019c02f0062 0x1b0a01dc301126e))) (q (q (w 0xbc3bc802f0066 0x24e415a803a8067 0x5e409481fb01fa 0x3e007809b115a) (w 0x122201dc1c115c9 0x62c26c80dd023a 0x24e446b8a710566 0x3f4007886f04a2)) (q (w 0x3dc09488e703f6 0x26c0198bdd01f6 0x212a007c0130062 0x10e2b58ae30856) (w 0x3c45d893302ad 0x3e00980310136 0x12e4018ab301b1 0x26c06c8043095d))))) (q (q (q (q (w 0xb7451a800911e2 0x20845fe4043807a 0x14c10b844b0932 0x3ec02188d70386) (w 0x23c451a816b0096 0x3c477803d05ba 0x4c018809b0066 0x13c46b80ca801f)) (q (w 0x85c05b82328087 0x234a025c8d70386 0x1f2c3f687f1104a 0x2b8c2b78b51023a) (w 0x6d4159899906be 0x8d453885e1016e 0x12c2be8053113a 0x3ec5ee804310de))) (q (q (w 0x10e04d80e301ee 0x22ec5b681c11731 0xc400780430136 0x2ad2007c0330026) (w 0x4c01981270076 0xee01881590062 0x247419882450119 0x12e431f86370bd2)) (q (w 0x10443e185290996 0x5b40ff821902e6 0x1ba400b83c90f6e 0x57c1c382930936) (w 0x8ac18087c50606 0xbc0da81b70452 0x1ed439587bd0f76 0x22435280330356)))) (q (q (q (w 0x4c3e082c10062 0x1efc15f800f0d8e 0x49c14088f31132 0xec04a872d0176) (w 0xcc0098031001e 0xbe0098031115a 0x3c439688a511b5 0x874019802f01ee)) (q (w 0xee00780310026 0x113c22c856d0f8d 0x11b404c83d28087 0x2a24050860b0996) (w 0x104414c84810086 0x126c3db83c9138a 0xacc18087c1126e 0x1efc01d81b7056a))) (q (q (w 0x4a40fd88d70f8a 0x3c439686c7114a 0x1ed401780e301ee 0x874019800f0356) (w 0x9e2007c0310026 0x104420583a3099e 0x11cc25c84bd0036 0x21f4411814908e2)) (q (w 0x81434786830b62 0xeec24d86e90902 0x56c3e287b70222 0x17ec3e083010a7a) (w 0xf2401e830d00a2 0x70c0db85cb0f7e 0xc9c3dd87590f86 0x50409581b500e6)))))) (q (q (q (q (q (w 0x102447b4013801e 0x29442338a70805f 0x8a412c802f095e 0x153c01e80250386) (w 0xcf401e804d178a 0xacc03981b1061a 0x70c026402f8256 0x314017803d11da)) (q (w 0x5040958073064e 0xad41598013001e 0xfd2009c0e3004a 0x10d447681df0386) (w 0x4c180830d007a 0x5040958073064e 0x4e15982b5001e 0x2dc10b402f85ea))) (q (q (w 0x1d6406d826f1232 0xcf40ed82250416 0xacc009802f067e 0x4ac0398327004a) (w 0xf2009c00f0282 0x3c0a0812b167e 0x4ac020803c804b 0x92017c00f0282)) (q (w 0x50402c802f0026 0x50402c4013801e 0xa444764025801e 0x2f2455982bd0576) (w 0x4c039803d05ba 0x3c0a0812b004a 0x5040958327145a 0xf0c1f0400f801e)))) (q (q (q (w 0x2a14080401387c6 0x9616e8a3f15ea 0x122415c81df0869 0xb7418782f1061a) (w 0x10415e402f807a 0xce16e8b3f0063 0x2f6454c84e31629 0x22f4042836f160a)) (q (w 0x3fc2e4830d1752 0x33c03e80450576 0xee16e88f10066 0x14b2018c0310571) (w 0x3dc0ac404389da 0x1cc0954045812a 0x13e09483188097 0x3a028c00b0169))) (q (q (w 0x21dc0074053964e 0x1ce45a800e80bf 0x2b5a03ac39b001d 0x2cc007407d8016) (w 0x206323800e80ff 0x3a041c31b001d 0x272c00740859616 0x2465ce812a8117)) (q (w 0x204bcb9b001d 0x5b411c40018006 0x1be2ab806e8007 0x2c204ec0c704d1) (w 0x1400040a1824e 0x1623c823c8003 0xae201bc169006d 0x155c564813d0b8e))))) (q (q (q (q (w 0xc34051c03d05ba 0x2ae01e8b3d147e 0xf416e88631361 0x2c40d488ec8163) (w 0x6ba058c03d05ba 0xf416e80b115ba 0xf2058c04d002a 0x3c40d740b38066)) (q (w 0x71c39c82810576 0x13400a80b10166 0xca058c03d05ba 0x652019c03d0386) (w 0x277c4768299024a 0x70401e803305ba 0x23b2019c0b10166 0xb740b340b1944e))) (q (q (w 0x13640c440b5807a 0x7ec2e581b70146 0xc40528033016a 0x2aa051c03d05ba) (w 0x7c0db8301066e 0xb7401888ad03f6 0xcc094803d014a 0xc44ef80a30162)) (q (w 0xba00fc03d05ba 0xf40268025002a 0x6dc12c80aa804b 0xf416e8031004a) (w 0x1dc098401f803e 0x6143558bdf07ba 0x2943f8800f079a 0x13400a87ef05ee)))) (q (q (q (w 0x6fc05582370386 0x158c01e801f0166 0x7c05981c3009a 0x5401d803c802b) (w 0x124c22a8ac2802b 0x5402c401f892a 0x6c2bd40258256 0x2ffc54b83d4805f)) (q (w 0xee144845c8067 0x4aa01ec2570085 0x87c2e1404380ca 0x6c08b81150402) (w 0x2d6457d84fb1292 0x231443e88fd0b1a 0x140454986230c52 0xf3435186b500c2))) (q (q (w 0x1361d286ab090e 0x188c02688c516b5 0xf3435a80611526 0x1ea026c6ab090e) (w 0xf445ac801b0b32 0x45c08a8623118a 0x1ee1d289b30926 0x13dc2b9852f0d6d)) (q (w 0x21f447e868508de 0x28e1d286230c4a 0x1a9c052c0651179 0x124401e8455070e) (w 0x14ac27f80a314f2 0x96c349807b07ca 0xc8c1ed8059064a 0x1a8c35780150d3e)))))))) (q (q (q (q (w 0x1aac24383cd0d32 0x1ada01ec15b009a 0x92c358404d8822 0x16629389d50996) (w 0xf943ee8a950231 0x1a0c49386b900b2 0x11bc2c9887d09fe 0xf3435b836f0822)) (q (w 0x27aa02cc6a7074a 0x1a9c02c86b5009a 0x944aa869d0356 0x1a84182848103ca) (w 0x5401e81ec809b 0x7640e884b8807b 0x21a41e3897e80b3 0x2ae2ea87808147))) (q (q (w 0x2ae2058c3cd001d 0x17c2049c0090126 0x20a2059c0f101ee 0x4c1ae40b58a7a) (w 0xeca009c3771596 0xdbc430837f004e 0x2e655887ec816f 0x1b8436081870ed9)) (q (w 0x1a0c493876c8177 0x11bc3b4887d09c2 0x237c1d2848113d6 0x3d205fc7670dc2) (w 0x30c1bf8023004e 0xc743c240c58386 0x7943b540c7802e 0x33602181d48197)))) (q (q (q (w 0x8cc44c828d13d9 0x68401180271112 0x12b4066837f135e 0x8e0e180c310d6) (w 0x94063836f0196 0x8a061c00f079a 0x2ea011c00f079a 0x26f43b48a4b16a2)) (q (w 0x1d9c05f89eb1492 0x12043ad8411079a 0x8c00b88df0dc2 0x3c0f280250186) (w 0x1204045875e8177 0x3a40ad81e50dc2 0x1e8434e8767004a 0xaf40e38b8f00d6))) (q (w 0x2ec02180fb015e 0xdbc0f280250046 0x25540458778815f 0x12040ad806b0112) (w 0x7b44188781127a 0x2bc00b831d004a 0x2bc01288310226 0x177))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,25577393810344079191474197003519500690074068238353),(2,69819635528843985748090940),(3,14794586003383372562438),(6,8412526041763293757582),(7,78),(8,1026919682631073931),(9,69823399137573463825432678),(10,1581239),(11,1572928),(14,127242025229758921382625287),(15,1585320400987488288),(16,8486322025807343861928),(17,8523413681134997201055),(18,158),(23,117570655692437422308712458),(24,136901547188390),(25,264948790447315183715521740814),(27,17780392065163277217908565625148768273),(29,122105197404643204591271965),(30,58335983940634279239983120),(31,124824321182498850242396171),(32,136901480046743),(33,14429978809),(34,824254949747802247),(35,96218408804491),(36,131953677688944),(37,1974430),(38,58033752485730621946306576),(39,87421577379868),(40,1035946124077547667),(41,3948040130967424417809),(43,16616688715103144019930474951534026758),(44,1612345298024603689),(46,14362001441),(47,3948040130967424344078),(48,131955220938833),(49,12765664862997775466522),(50,14429921439),(51,8486466097009115152406),(52,105564793970779),(55,1035928528602734689),(57,3394610782213591580686),(58,4464580493529030270993),(60,13023865234634687766542),(61,9774873911031574618855297541016503715041835720720),(62,1035928531287326867),(63,3579082722149448949774),(64,34156139382768386577874961),(65,34154847844938411757674510),(66,4169446095849487736846),(67,824253850974396563),(69,32342344757422825721176078),(70,61479127529774408629065690526653890578),(72,105564324716678),(73,1035941725963935883),(75,31133418919791602235080726),(76,136904768463029),(78,7932928714642528886919),(79,1121496924475957398),(80,7932924202246942744731),(81,1121528813870227632),(82,8892299023563378516127),(84,3167086949730206889318536343312767618132377617),(85,1035927977571672118),(87,1040437079321051227),(88,207),(89,6752224489090489335836),(90,1711502555085496380),(91,8523359645636050116774),(92,126450683027543),(93,1040437077509062747),(94,3225274543752966592563240613109839),(97,15503720562),(98,69823804974949733793915039),(100,8523183983808495141006),(101,12886327410),(104,828762948495392906),(111,9150670554525783654568),(116,14429716639),(122,788221204926480526),(141,163418362162067680691423887366),(142,9150620989089882620001),(145,24294293571),(149,1573022),(154,136904701386921),(155,703177749821795129833250037772),(157,1585320401255989280),(161,14362787926),(162,199018785882147),(163,36573843403007410246516765),(168,75264044855599774532173966),(174,9187523502581048852648),(175,8412566574709897232541),(176,34156102421719648819191825),(177,284755528844462396549617623062),(178,2170472872558667260139255592779855),(181,68915892971990466314748043),(184,14315123794699138383901),(187,8486470661086043586694),(198,80273610948643),(203,94018043199622),(205,124804368777350),(207,14905419600110310195234),(213,118209782341791),(217,194620672491619),(220,4549733153368333559497584336828786951971872776),(233,7302553858654636807934968194465862),(240,117660630499417),(242,1572911),(246,1491104),(248,4169455099202062680104),(249,1342130966160048171),(254,100954160811876113608917006),(260,101167351849095),(263,4280081524298156048416),(264,100616455315603),(273,693273020434118520415205924886),(293,284758551638698843234070356047),(295,96218878451854),(309,118209782218911),(347,284755528844466903997535723542),(362,7084337941660902310038),(369,75264044855604722401665196),(373,136351858475181),(379,16107020384),(400,1711499805970874428),(404,1751935443043467294),(413,869298093920870545),(423,108208048433037489554079782),(439,227),(440,10469777501),(442,9150666051479267893455),(447,8523413693231168536710),(448,13355951674954057736271),(451,8412584596255299461288),(459,132506654736553),(464,136351656190009),(468,96768767647759),(472,1121523314097250473),(475,98967590600728),(476,98967590600810),(493,100067236249616),(500,3579060206902842753046),(505,111829881547431942942285874),(507,163424407602926079720237907974),(519,1121515068766822581),(523,8597218666330316988586),(527,4169446096401391386672),(529,14429577351),(530,123314123386405014953541657),(536,510066056750957749165139615758),(547,2332717292596215012942302222221337),(550,69521167673662056447795350),(561,963152110539021030930667094022),(562,118210788769938),(582,29319808829438021958082586),(591,87421711728785),(592,1040457423172321486),(593,29922832695026112912244742),(595,279807395206457740615961870370),(596,297140974714950986839901093940),(597,124806650757288),(600,100952906816085069752877070),(602,4464630029828477083673),(622,13282196222757367775272),(623,13282196226605859799080),(648,98967590600818),(649,117112015798416),(678,13724918087124272185396),(681,12215238752),(701,14351864145614343323654),(703,14499438098204019736582),(705,14315123789751604543522),(706,14942159955973048975366),(707,15089733908562725388294),(708,15089887040847405711394),(710,3481969),(713,3984911101120263831612),(714,824258249020907674),(715,14647165183078376472610),(719,3547409),(721,3547417),(724,3547421),(730,1801475038944542750),(731,128452353245149422426865676),(732,3187043),(733,30225064158939170161885194),(735,828762948495466634),(737,19948973322278186973741062),(738,3350827),(739,1026919682631073959),(741,106115221545133),(749,828762948562706591),(751,14942313105852063088706),(752,1085463728873529489),(753,1035908187906162790),(756,3547457),(757,80273610948722),(758,2028448957264014187361744988487686),(762,15052993570294320398402),(764,80273610948714),(769,3481935),(774,284755528881373903497283764246),(776,3514711),(789,3984933617467656503325),(790,118209178165313),(796,3449191),(797,3481959),(802,7932919694248597602358),(804,3416427),(806,32342381650910976496189482),(818,3449203),(819,74962256293718159898493070),(829,788217906391629969),(834,3416445),(863,80273610948632),(894,453139858034552660367487615062),(899,3984933617467656478745),(902,9187564043776405405867),(904,8892294512816187367510),(907,1085473625216540847),(912,783706608773414958),(914,846776247157735571),(918,927821796849270862),(921,106696854247001263256059992),(922,80273610948698),(924,80273610948704),(926,127008962691278),(1006,16711819465),(1046,3449209),(1048,12886393006),(1049,34156139369260889183739936),(1054,34156139369260888915304480),(1058,14362288217),(1064,1080949679992873053),(1065,12987624833858474352672),(1068,968374535870169230),(1079,932341340871843994),(1084,3514721),(1086,3383643),(1093,103916131229862),(1097,3449175),(1099,819735405792378934),(1100,1040432131183337622),(1103,1612416770911297634),(1104,788217906391629963),(1108,87421577379930),(1109,788217356300238987),(1110,96217938968715),(1113,12215238746),(1115,30225396227355194209665034),(1116,12886392928),(1117,932341340804694166),(1118,1085473625686343855),(1121,9187527987483609186358),(1122,3383631),(1125,27808651550416138681237526),(1126,34760011924706101771681818),(1127,1080977169931051089),(1131,1040432130981970062),(1132,126450683011155),(1135,783712101432008750),(1139,96768768598155),(1145,101167351980179),(1147,8855414550312466382990),(1148,1278045),(1150,3383659),(1154,3383667),(1156,1085469226834428073),(1160,12886327320),(1161,824254950418817166),(1162,3122240455364105195389349438561857214248787978),(1163,703177750965524787600633831443),(1165,12886327392),(1169,284758551601733291994249576486),(1170,103371644007161887487352878),(1171,1711434386572542012),(1172,87421510336535),(1178,3481963),(1179,103915594293390),(1180,96218677321870),(1182,105565331357724),(1185,34155991763780352463994912),(1188,1657386792460615728),(1191,12886392922),(1194,105565331259408),(1206,136904768684244),(1208,136905573728361),(1209,119310837670039),(1211,693282995252667918627511648273),(1213,34155733486843123370377230),(1218,824256600088952967),(1219,8892375597952793968813),(1223,29319845736440270149648410),(1226,29319698112943136233275424),(1232,9187577559523492823249),(1241,29319808793404826892607514),(1249,29319845722928921377816598),(1255,106115221553213),(1261,7932870154652696526982),(1262,12322888955985366491143),(1265,132506721951920),(1269,34156102421726247030218812),(1272,29319845736440270149992480),(1273,819742553758810166),(1275,299616249518869623641804767264),(1276,34156139369251542462447686),(1277,6752292044734167334958),(1288,1657386792460812368),(1295,869298644146520118),(1297,118761684885575),(1300,1121523315976626377),(1312,98967590600794),(1313,136905573728345),(1315,1121521666105204940),(1321,100616455241875),(1325,29319808829433623911571482),(1333,12987016787981905403921),(1334,34156139337730741036646417),(1344,693273019548548698589418889223),(1353,12987016787981905813536),(1356,1121528813870399686),(1361,106115220611121),(1366,4280081522647009329181),(1370,788210208669253766),(1371,136905372336297),(1372,8486322025255373201542),(1378,87421509361679),(1381,125908511481958),(1382,69823399074509323402207383),(1383,132504104665261),(1385,32342566145363964701524006),(1388,824246153117778006),(1398,14020642506380766003260),(1399,927820695726727249),(1405,12765628834750780792858),(1406,8412526042313250930856),(1409,132506654875817),(1420,132506721845420),(1421,103915661418662),(1426,14362165337),(1442,34760011924705551143452694),(1444,5030334722075239153055332603002902),(1448,16644751449),(1452,12322906976431257542726),(1453,12322906976431257542670),(1459,968365739173101703),(1469,299616249703458672563888324633),(1471,7651139671),(1477,128104850071694),(1478,64986219880867479893917830),(1480,114857103268168691809222710),(1482,9150454358654328373421),(1484,752188559012774022),(1500,16175112368),(1512,1002755310541218761608228102150),(1513,673463562802440916150167601159),(1517,6789226074074862731402),(1530,12618536779965952360470),(1531,1540348726748053526),(1535,13355924648408021327914),(1545,132504104591520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872088 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9c0fd89db06fd 0x27da013c4c9046a 0x57205fc7870742 0x1de2063c4c112e6) (w 0x2fc06388c3000a 0x3cc44b88e7046e 0xc14240815b0966 0x6ec0e28781127a)) (q (w 0xdbc05d814f004e 0x5c18e80c303da 0x20c4012800f079a 0x1a0c5c84005815e) (w 0xd7c3c1887d1532 0x104446589eb08de 0x2ec07180050286 0xc143c0836f074a))) (q (q (w 0x30c057893d0902 0x1600b831d001e 0x255423c80370f01 0x1dc40ad81811172) (w 0x9400781ed0e46 0x2be0968017063a 0xdbc01140bb800a 0x3b41d3811a8047)) (q (w 0x18344f8898f01ce 0x7844f840bf8822 0x104448d817d1236 0x79436080170eb6) (w 0x1a72061c00f074a 0x604035891b00fe 0x30c074885902b6 0x3c3b383a50ed6)))) (q (q (q (w 0x30e011812103ca 0x56c48d81e1017d 0x50400781530ed6 0x1b0438f8757025a) (w 0x31e0f2875b0242 0x2ec00280c30049 0x11e4011891a800b 0x1601280bb000a)) (q (w 0xfbc0bf80790925 0x19a03cc00f08f2 0x9dc0208b51023a 0xd641d7404181c6) (w 0x8d449c80550b8e 0x10418083150272 0x7ec2ca88a11156 0x3c1e68009011e))) (q (q (w 0x1ce2020c1ab0242 0x10441d288cb08f2 0x2b642f585f906ce 0x3c07180f101ee) (w 0x21c2e34055804a 0x2d4404f82d90456 0x10c414088f314a6 0x1fbc3e587f30fd6)) (q (w 0x19e04a806b0e72 0x1a8c043c455017d 0x1e435b86930d32 0x11e40128141001e) (w 0x1f4c04586a680f3 0x56c033847900f2 0x127c0ac815300d6 0x4b400783cd00aa))))) (q (q (q (q (w 0x5c01281210356 0x10601280050082 0x11e40be80871015 0x1eac39f86d10fda) (w 0x2bc0d580410fa2 0x940a0800f025a 0x27c2020c005002e 0x1b440b787ed08aa)) (q (w 0x201c46c8481074a 0x5c00787d10de6 0x940d58041000a 0x1cc56288ca80ab) (w 0x204c4b884ba80cf 0x249c0da82b30a7a 0x18ec34282350aee 0x183c305808f03f6))) (q (q (w 0x3c407b843f0bf2 0x3c1b3802501c6 0x164122833080e7 0x19940268917011a) (w 0x17842f485a90c76 0x81c30f861b0c32 0x11bc2c9804903d6 0xc7401289eb0c9a)) (q (w 0x5c0b783050902 0x13600783a50936 0x166117889f0a51 0xa6457681b5069d) (w 0xc04342888b0526 0x1c44198827b0bca 0x13dc27f8059046e 0x1f5c24d863b126a)))) (q (q (q (w 0x2b4a02cc0250356 0x16ec0da857b06d6 0x45c2a2822f0b06 0x2bec2bb8237048a) (w 0x179c30d868b0662 0x1f3418281e500b2 0x1f5c24d872f0f46 0x58402483a500aa)) (q (w 0x6ac3e980170902 0x1bf203cc00f004a 0xcc2043c1fb05f6 0x16403c85e70482) (w 0x21c1d2830500aa 0x5c24081610092 0x3c01281ab0fa6 0x13dc28285ba80b3))) (q (q (w 0x12e431b864917fe 0x6d418080990996 0x1c44018803504f6 0x23cc2ed87d917b6) (w 0xb0416982cd05a2 0x7940b0804900b2 0x126c00b816f0902 0x134209800f074a)) (q (w 0x1543e6872f0fa6 0x940d580870fae 0x940d586a70d92 0x10441d280668063) (w 0x18e41c081d2806b 0x17fc30086430c92 0x115c22c83d50bbe 0x126c0ac80bd00d6)))))) (q (q (q (q (q (w 0x1044033847d08fe 0x9400783a506ce 0x1ec1f687d48093 0xc404380a70bc2) (w 0x1e8c39787d30f96 0x50400786eb00ba 0x23e401281ab03ca 0xf9c25440318082)) (q (w 0xfa40378aad050a 0x1d2c5bf851100f6 0x2d141a484070fe6 0x50400783a500ce) (w 0xc1400281e5004a 0x2c9415b404d802e 0x3dc02687ef1022 0x93c489815b01c6))) (q (q (w 0x29c044867b02b2 0x10447c80250356 0x3c02a803106ce 0x104403982d4809b) (w 0x23e402a80251022 0x59202cc0310082 0x10443f98aef16fe 0x13402c83a500ce)) (q (w 0x5c1e68025060a 0xc41b3804111f2 0x1be2026c00f00aa 0xd9c02686f5006a) (w 0x9400788f90062 0x2612018c0550082 0xd6094804f0166 0x13615f81c10121)))) (q (q (q (w 0x2b64027c3671689 0x3dc2fc85eb074a 0xd4240804d01c6 0xc4093812905fa) (w 0x104012800f00aa 0x11941b381428063 0x3d40da8029097a 0x2ac57d861b0c76)) (q (w 0x1dfc00787850f02 0x10449e8481000a 0xc744f981270222 0xc40f6814d002e) (w 0x17c3bc4029804a 0x564035808912aa 0x5c18e80290f02 0x104018893d004a))) (q (q (w 0x53c0048ab88053 0x50a004c1ed004a 0xe943c2804f0c8a 0xa407180090f02) (w 0xc43bf893d0902 0x5c18e8025001e 0x67a004c041000a 0x133c26885f50a96)) (q (w 0x4cc082843e8053 0x187c30c85a91126 0xc620888cd08e2 0x1014208844d0eb5) (w 0x1d9a01ac00f079a 0x6d40bb875b1246 0xaf403e820904ee 0x940ac80350576))))) (q (q (q (q (w 0x1d94418800f079a 0xe943b3403583ca 0xd9c20880670083 0x94007862d0eb6) (w 0x1b8424080170eca 0x136002800903ca 0x10c3ad80490ecd 0x143b2804d006a)) (q (w 0x79436087570ec2 0xd600480cb0012 0xc2024c0090195 0x272018c00f06ce) (w 0x124018875b0086 0x44409381290e42 0x1204360816f006a 0x5c01286e111be))) (q (q (w 0x140f287651062 0x108c42c40318012 0x1d6c07d805102ee 0x794418800f079a) (w 0x10e0048068806b 0x1d940718041009d 0x32c01a800f03ca 0x1400480310242)) (q (w 0x10c0638043004a 0xc40908035086e 0x1601280050012 0xf3419180770961) (w 0xfbc2498623118a 0x23e4007818507b6 0x56c01285530306 0x26002801503da)))) (q (q (q (w 0x245402b85030b6d 0xb2c2ae854912ee 0xb2401d85768063 0xed42fa8915083a) (w 0x113c018876d148e 0x161c0ac844501c6 0xd7c1b184050b0a 0x44408b811500d6)) (q (w 0x2bec5ad8b5908de 0x18a44ee8767074a 0x21f4462862f0b46 0x1d8c31286850c46) (w 0x1b8438f87570ec2 0x20b400487530d82 0xf6c1f784930c4e 0x60c47c800f030a))) (q (q (w 0x940f6855302b6 0x56201dc005002a 0x444035835f159a 0x1d9c57d8b5b16b2) (w 0x124c311887d118a 0x3c0c283db07de 0x154c0ad818311f2 0xec3b2802503da)) (q (w 0x2400280150286 0xec223876a8077 0xfbc00487530d82 0x6142a988f907b6) (w 0x940f6815b0306 0x260028015001e 0x11ca01dc337070d 0x21f42e1846f0182))))))) (q (q (q (q (q (q (w 0x80c329807100da 0x107c4a480850102 0xbdc35587a7074a 0x23e4004821d0fde) (w 0x61428a80610306 0x540f6800f079a 0x6e2020c005004a 0x1094164802d09b6)) (q (w 0x12942e085c50b2e 0x39406b85ec8087 0x2b4086810f00da 0x1294000802d09b6) (w 0x20c0728bd08093 0x400781f10006 0xe284819f0a0e 0xe9c08b806d007d))) (q (q (w 0x42c072858500ae 0x1240cf800301ae 0x167c31184a50002 0xee4142804303e6) (w 0x1acc3698253049a 0x1e043a187ad0dea 0x250c31785a30a0e 0x2410e851d0a12)) (q (w 0x124c314858d1292 0x56c0c188f90082 0x61428a8061046e 0x540f6800f079a) (w 0x7c2001c005004a 0x14e40d9840b099e 0x20442b5853d0a6e 0xb2c2c188130b72)))) (q (q (q (w 0x129419c82a10592 0x188c48289430996 0x1d0c3c0851d0a12 0x25241dc82850da6) (w 0x10424986290b1a 0x8dc0ad818311f2 0xf340c2851500c2 0x9400a81ed001e)) (q (w 0x240028253049a 0x10e2b78812807f 0xfc001844f08c2 0x18a42c689490da6) (w 0x1044a184930996 0x23e40ad82370672 0x61428a80610306 0x540f6800f079a))) (q (q (w 0x10a001c005004a 0x1fbc592846100ca 0xc1c45b403f889e 0xe4060811b03ae) (w 0x13ec28e85790036 0x2bec23781450246 0x16343428b5916b6 0x1894462887d11fa)) (q (w 0x8740a086230c52 0x1840c188f90012 0x7b41e681850a2a 0x12940028025002a) (w 0x10e280800f074a 0x24d45ad83a909f5 0x145403080090c06 0xe9400183cd030a))))) (q (q (q (q (w 0x7b4012800f0a02 0x41a026c005002a 0x5c42bd80eb0056 0x15e40608117025e) (w 0x186c3458afb08de 0x104123804d0b42 0x1bbc3bc87370f4e 0x14040218a930d56)) (q (w 0x1294265803f074a 0x23e40c2815b001e 0x9400a81ed0306 0x3042e1404f800a) (w 0x11bc27d801b0072 0x23f41218b5b15f6 0x1aac02088c510fa 0x27e44198653068a))) (q (q (w 0x8741d285011422 0x60c47c815b0012 0xf340c2851500c2 0x9400a81ed001e) (w 0x2d42b64051800a 0x204c0f88685060e 0x20cc12380650c4a 0x250c230845b08be)) (q (w 0x1fbc3598b2514d6 0x56c00780510dea 0x7b40c188f9030a 0x113c0028025002a) (w 0x1a2c4e7857880ab 0xfc1608501009a 0x23e402a84cb009e 0x9400a81ed0306)))) (q (q (q (w 0x142027c003000a 0x1b3436984930086 0x1840c188f902b6 0x3c1e681850a2a) (w 0x14012801503da 0x15ec0758a8080ab 0x45c097817100af 0x11bc2bc81d70182)) (q (w 0x1cdc3d3804115f6 0x1a2c35586ef0ef2 0x13454985a10c36 0x3c1d285010086) (w 0x60c47c818502b6 0x14012801503da 0x1062528055009e 0x27c40608117005d))) (q (q (w 0x3c4d9899512f6 0x15340388462805f 0x17d41c284d703fa 0x19bc2528515083a) (w 0x45409780568087 0xe7c1d38043091a 0x75c2c18589005e 0x29b42b98309060e)) (q (w 0x1454030815b0c56 0x154027800f079a 0x1eb43a18781094a 0x188c462862f0b46) (w 0x1bd453586250d0a 0x1043f781850d66 0x540f6818311f2 0x2f4a017c005004a)))))) (q (q (q (q (q (w 0xe3426e40438056 0x83c08780290a92 0x160c0b882c301aa 0x15ec2c285870c82) (w 0x129a014c4a50afe 0xc1c084840d071a 0x245c06980e508e2 0x154027815b022a)) (q (w 0x168c3d687430f02 0x188c43e862f0b52 0x61435986f514d6 0x60c47c80410fde) (w 0x14012801503da 0x45c4d9404d805e 0xa202bc00f074e 0x1d0c3c0804f009a))) (q (q (w 0x141c28485a30f5a 0x167c01785170086 0x1acc47c8a6b0c5e 0x1bd43f7805700aa) (w 0x145403081830082 0x9400783cd030a 0x1400a81ed02b6 0xa416480488053)) (q (w 0x168c01785070a2e 0x1acc535862f0b3e 0x1d0c3d686f50fde 0x23e40ad80410f02) (w 0x61428a80610306 0x540f6800f079a 0x1540278005004a 0x5c406a80a88053)))) (q (q (q (w 0x2454072857b0b06 0xd7c1d840018002 0x1c44ee801d100e 0xee448b857b0056) (w 0xcf42e58303061a 0xb0c16585831026 0x416082a3054a 0x91c2d185a9118a)) (q (w 0x188c31385090a0e 0x20f402b89430c5e 0x1bd43f786b314d6 0x1e043a187ad0ff2) (w 0x154027802900a2 0xf3428a80610006 0x6140ad8009001e 0x540f6818311f2))) (q (q (w 0xea000c005004a 0xb2c45e8813156e 0xe12d87fb0582 0x2adc0a1803b0149) (w 0x1d448a881301de 0x1acc407825b0006 0x7b40c287f90ff6 0x3200ec025002a)) (q (w 0x14142518b8b050a 0x7d427d8bff1632 0x96c5dc823103d6 0x3c1d28009000a) (w 0x24a416182228053 0x5c438385050b06 0x4542bd80290ffa 0x2bec035801b0222))))) (q (q (q (q (w 0x15c00e8b5916b6 0x60c47c8009001e 0x18bc2d18001004a 0x188c47e887d118a) (w 0x540f6815b0276 0xf4359402b800a 0x540f68185001e 0xa2017c005004a)) (q (w 0x2d64035801b122e 0x1e0c3c084b102e2 0x23f401583290ef6 0x18bc31185a9118a) (w 0xcac0a083cd0276 0x60c47c8009043a 0xfbc02b8001004a 0x7b40ad800f005e))) (q (q (w 0x11ba014c005002a 0xae1d28b591446 0x204c276803b1179 0xac3fd803f101e) (w 0x118422a814300ca 0x21f4462800f089e 0x7b40ad84930c46 0x5c409b402b802a)) (q (w 0x6c285857b0b06 0x265403f85b7022a 0xd341cf805b1366 0x16a431480570052) (w 0xac0ad84930c5e 0x4007802f07de 0x540f6818311f2 0xa601280050012)))) (q (q (q (w 0x63c0c98bff0e85 0xd145ac87ac807b 0x23f401e8029007f 0xfbc2498623118a) (w 0x23e40ad800f005e 0x9400a81ed0306 0xdc37a4029800a 0xde36e86e70d2a)) (q (w 0x16d449482c90219 0x6c0888115000e 0x2d645ad8afb00d6 0x1e0ce8141001e) (w 0x204c03f806b02a1 0x7412d8075073e 0x1e043fd880f0006 0x73c10e832b000e))) (q (q (w 0xdc02b802d033a 0x231431785a3030a 0xfbc249862310fa 0x940c188f9001e) (w 0xfc00a81ed02b6 0x124c0158623118a 0xdc017802907de 0x6140ad8009001e)) (q (w 0x540f6818311f2 0xe0008005004a 0x1fb43fa835f1531 0x1fcc12584b5168a) (w 0x60c47c80ef06de 0x3c3f783a50ef2 0x540f680030fe2 0x6e0028001004a)))))))) (q (q (q (q (q (q (w 0xec00ec1df1635 0x19456788bd1632 0x1fc412d801b0286 0x7b400480030fd6) (w 0x40028025002a 0x19442281468007 0x54445e86d90582 0x7d458c8b8b0076)) (q (w 0x17c12d806b0462 0x1b4c34986d50d76 0x2400186cd0d9e 0x7b40c2818302b6) (w 0x40028025002a 0x14f41ca89a08007 0x172c2b9840105d2 0x13fc1e381ad034e))) (q (q (w 0x54294852d1632 0x137c01680068037 0x15fc49486410062 0x1c40888115070a) (w 0x14c5ac802b00d6 0x1e0c36a83a500be 0x87419587af101e 0xc25280010012)) (q (w 0x18bc2d1862900ae 0x189c416887d118a 0x124c31188fd007a 0x61401b802f07de) (w 0x56c012818311f2 0x3c002801503da 0x1c12d801a800f 0xfbc24986250d0a)))) (q (q (q (w 0x3c1e68037005e 0x23e40c2815b0012 0x9400a81ed0306 0x1e00184cb000a) (w 0x172c4c3896d05d1 0x2c6428981ad034e 0x1c3f8825b0a5a 0x61400080030996)) (q (w 0x1400a800903da 0x60078025079a 0x138438640038fce 0x1e04d837e800b) (w 0x2c62004c0010d95 0x5412d89e3172a 0x1f9442884468037 0x11643f440298f06))) (q (q (w 0x10f421f84110d96 0x1b340778bf68057 0xbe146833c805b 0x1fa2018c7dd0801) (w 0x2d9c07a40378002 0x253a005c0f90016 0x43ed403d8002 0x2e04a800a807f)) (q (w 0x278a020c31d002d 0x96c5dc8387003a 0x10e0d38908803b 0x138417181f5082d) (w 0x12612d8bb9002a 0x1dda00ec01d0149 0x24c5c6404d8002 0x13e005809b1176))))) (q (q (q (q (w 0x1340048b7b006d 0x18447c8037807e 0x56c00e8015009e 0x14600181850306) (w 0x18400a815b006d 0x1441ba88f9030a 0x60c001801d06de 0x7b201bc01503da)) (q (w 0x2a8c4a44051802a 0x19400087e50642 0x189434286290b1a 0x60c47c803f0926) (w 0x56c00e818500c2 0x43f1405380a2 0x5aa029c05300ab 0x2b2c00988f7081e))) (q (q (w 0x28a409a8377156a 0x3cc1b781850966 0x26c45d886f009e 0x2c00e803700a6) (w 0x44544013802a 0xf4009800b003b 0x4459400b8356 0x21e44298bf48027)) (q (w 0x1d7201bcb510c22 0x14e0f2804f8002 0xfda02bc22b06fd 0x7d40104059850e) (w 0x132c5084021834e 0x226417c88d680b7 0x21e4248802c80bb 0x1c333402d8c22)))) (q (q (q (w 0x17e41d2872c800f 0x44409388a900c6 0x18e19b81ec80bf 0x9c07a4067802a) (w 0x40a013c36f038a 0x894064814b0e4a 0x5439e837f0b8e 0x144013836f04a6)) (q (w 0x1cca013c0b100ce 0x240a8844708aa 0x7c1b8873d009a 0x55401f815b0306) (w 0x6ec0818061024e 0x50c11981c50192 0xeda00fc33b002a 0x233c1b88a41088e))) (q (q (w 0xc3450f815b030a 0x7c0aa803f0622 0x3240dd8103024e 0x540a18233038a) (w 0x157c5a4401f8162 0x23e4160867d007e 0xec26588bd006e 0x6145a88bb91632)) (q (w 0x304c002815b0306 0x6ec06480e3003e 0x2c401382330462 0xc02002c0150286) (w 0xe5c57e871700ae 0x2c41a0814d06de 0x7e12d8bb9012a 0x2ee400f8b03070d)))))) (q (q (q (q (q (w 0xdbc003401f84b6 0x1e04a81350376 0x1c57e84ab0941 0x18c186801f0162) (w 0xc02003c005002a 0x171c1a0814d005e 0xdfc0dd822b0452 0x1c04a836f0e7a)) (q (w 0x1601e80b1000a 0x2c4002836f0189 0x43ef4007809e 0x32008c011003f) (w 0x7c171400d803e 0xbe00f815e804f 0x37a00fc01f0075 0x43d240378086))) (q (q (w 0xf612d8ab68077 0x1c00d82f5082d 0x2c12d821d002a 0x22f401e8003034e) (w 0x6e12d80430096 0xbac01b80050005 0x28c01840058016 0x9c02480210a5a)) (q (w 0x6c00f88bd000a 0xf3412d81ed030a 0x4c0258015001e 0x2c0094005802a) (w 0x1302009c015004a 0xd7c1b7805500b6 0x25c4e187e10cba 0x11540b18029005a)))) (q (q (q (w 0x2401f837101de 0x6140c18061009a 0x940a181ed02b6 0x5400783cd0026) (w 0x14c002c003000a 0x1409580230013 0xaf405080348027 0x10dc07d826b0016)) (q (w 0x2e00980050256 0x183c3ae893517fd 0x2445680d0802b 0x4aa00dc0050256) (w 0x7e00480050b7e 0x184421e8a430055 0x126c1b384bd0c7a 0xa6400087e10f92))) (q (q (w 0xc0402a8937001a 0x7c0fd808f0006 0x38c0058013001e 0x6dc0da80050256) (w 0x2e00d82b50012 0x23cc005812917b5 0x2e002812b0012 0x240058047003d)) (q (w 0x72005c0050256 0x36002812b01ee 0x6401c80e700b1 0x2ffc21f83f30a6a) (w 0x24d4449866507aa 0x126c30d86190c06 0x17e402f8411074a 0xf34454818d0d7e))))) (q (q (q (q (w 0x4ac09381290082 0xec0078367000a 0x70404a80f48027 0x3400980050256) (w 0x1fb2006c0090006 0x1bcc1d2816f14b6 0x17440386d10fc2 0x5c00780f7012a)) (q (w 0x1409581210222 0x66c06285e28027 0x2c032800f079a 0x1409581270252) (w 0x4c02e80b8802f 0x2400b80f7012a 0x3600680050256 0x34009c0010f91))) (q (q (w 0x2c002812b00ca 0x14022812a801b 0x1940094017801a 0x4e002812b0016) (w 0x6600783a50065 0x140958211032d 0x1cd200dc1fb002e 0x1c00140018002)) (q (w 0x7e4005812b00ca 0x52003c00503ca 0xf3400189250936 0x7943b28013001e) (w 0x4c22c8007000a 0x7943b3891103d6 0x42003c01b000a 0x1c3b682df05b2)))) (q (q (q (w 0x2c00281e503f2 0x27ec0ac40078036 0x1409581e5000e 0x1d72003c01b001a) (w 0x7ac3b3849b0032 0x794003800300d6 0x4c1b3801b000a 0xf3405b4003801e)) (q (w 0x4ac0058065001e 0xc3b24007800a 0x140f2801b000e 0x23c10880008007) (w 0xc0048017046a 0xb52000c0050256 0x8ac1148301005e 0x1409580171732))) (w 0x415982af03ba 0x134004800d0016 0x50082 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h62 h76 h93 h95 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s1872088 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4148 u121 121),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1077 18),(R Z2059 u112 112),Z3683⟩,⟨Z330,(R u93 Z1273 93),(R u62 Z2339 62),Z3868⟩,⟨(R Z560 u76 76),(R (R u93 Z1494 93) u95 95),(R u62 Z2755 62),Z3963⟩,⟨Z805,(R Z1795 u97 97),Z3321,(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R u31 Z1140 31),(R u98 Z2145 98),Z3756⟩,⟨Z349,(R u31 Z1342 31),Z2541,Z3903⟩,⟨(R u93 Z647 93),(R u63 (R u31 Z1563 31) 63),Z2897,Z3982⟩,⟨(R u82 Z901 82),Z1855,Z3436,Z4079⟩⟩,⟨⟨(R u65 Z221 65),Z1196,Z2205,Z3794⟩,⟨(R u1 Z424 1),Z1394,(R (R Z2641 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨Z724,(R (R Z1656 u95 95) u128 128),Z2968,Z4006⟩,⟨Z960,Z1929,Z3521,(R Z4109 u117 117)⟩⟩,⟨⟨Z281,Z1223,Z2242,Z3833⟩,⟨(R (R Z511 u66 66) u76 76),Z1433,Z2678,Z3943⟩,⟨Z781,Z1751,Z3111,Z4026⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3610,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2067,Z3716⟩,⟨Z334,(R u18 Z1299 18),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3876⟩,⟨Z587,(R u62 Z1520 62),(R u62 Z2768 62),Z3969⟩,⟨(R (R Z825 u76 76) u112 112),(R u34 Z1810 34),Z3328,Z4065⟩⟩,⟨⟨(R u65 Z130 65),Z1161,(R u98 Z2154 98),Z3761⟩,⟨Z365,(R u31 Z1353 31),(R u34 (R u18 Z2561 18) 34),(R Z3908 u109 109)⟩,⟨(R u93 Z658 93),(R u31 (R Z1574 u29 29) 31),(R (R Z2907 u119 119) u128 128),Z3988⟩,⟨(R u82 Z907 82),Z1868,Z3458,Z4088⟩⟩,⟨⟨(R u65 Z231 65),Z1202,(R (R Z2219 u111 111) u123 123),Z3803⟩,⟨(R u65 Z447 65),Z1402,(R (R Z2646 u119 119) u123 123),(R Z3929 u76 76)⟩,⟨(R Z746 u47 47),(R u34 (R u1 Z1668 1) 34),(R u62 Z2978 62),Z4010⟩,⟨Z964,(R u98 Z1944 98),Z3539,(R Z4114 u109 109)⟩⟩,⟨⟨(R Z299 u66 66),Z1227,(R (R Z2271 u76 76) u112 112),Z3840⟩,⟨Z519,(R Z1444 u76 76),Z2682,Z3949⟩,⟨Z786,Z1764,(R (R Z3118 u123 123) u128 128),Z4030⟩,⟨Z1021,Z2016,Z3619,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4159 u117 117) u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z2076,Z3722⟩,⟨Z341,(R u82 Z1323 82),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z618,(R u93 Z1529 93),(R (R Z2801 u117 117) u126 126),Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3339,(R Z4070 u112 112)⟩⟩,⟨⟨Z173,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3765⟩,⟨Z382,Z1370,(R u98 (R u82 Z2587 82) 98),Z3912⟩,⟨Z691,(R Z1632 u64 64),Z2921,Z3996⟩,⟨(R u82 Z914 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3467,(R Z4097 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),Z1212,Z2228,Z3823⟩,⟨Z455,Z1411,Z2654,(R Z3934 u76 76)⟩,⟨Z761,(R u98 Z1735 98),(R (R Z3012 u121 121) u126 126),Z4014⟩,⟨(R u18 Z972 18),(R (R Z1982 u47 47) u55 55),Z3553,Z4118⟩⟩,⟨⟨Z307,Z1232,(R (R Z2299 u47 47) u61 61),Z3854⟩,⟨Z550,(R u125 (R u93 Z1480 93) 125),Z2697,Z3954⟩,⟨Z790,Z1777,(R u62 Z3195 62),Z4036⟩,⟨(R Z1044 u29 29),Z2021,Z3635,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4165 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),Z2117,Z3737⟩,⟨Z345,(R u82 Z1332 82),Z2488,Z3898⟩,⟨Z633,Z1540,(R (R Z2880 u55 55) u64 64),Z3977⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3384,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),Z1188,(R (R Z2191 u47 47) u59 59),Z3787⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨Z711,Z1649,(R (R Z2935 u59 59) u61 61),(R Z4000 u112 112)⟩,⟨Z949,(R u34 Z1912 34),Z3493,(R Z4105 u112 112)⟩⟩,⟨⟨Z261,Z1216,Z2233,Z3829⟩,⟨Z504,Z1424,Z2665,(R Z3938 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),(R (R Z3092 u59 59) u64 64),Z4022⟩,⟨(R u18 Z985 18),Z1991,Z3579,Z4122⟩⟩,⟨⟨Z320,(R Z1256 u29 29),(R u62 Z2332 62),Z3861⟩,⟨Z556,(R u93 Z1490 93),(R (R Z2722 u55 55) u61 61),(R Z3958 u121 121)⟩,⟨Z794,Z1790,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4041 u112 112)⟩,⟨(R u93 Z1057 93),Z2031,Z3672,(R Z4143 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4149,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1081 18),(R Z2063 u112 112),Z3684⟩,⟨Z331,(R Z1285 u121 121),(R u62 Z2341 62),Z3873⟩,⟨(R Z562 u76 76),Z1500,(R u62 Z2761 62),Z3964⟩,⟨Z806,(R Z1796 u97 97),Z3323,Z4046⟩⟩,⟨⟨(R u65 Z127 65),(R Z1152 u55 55),(R u98 Z2148 98),Z3758⟩,⟨Z350,(R u31 Z1346 31),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨(R u93 Z650 93),(R u63 (R u31 Z1571 31) 63),Z2898,Z3983⟩,⟨(R u82 Z902 82),Z1860,Z3439,Z4081⟩⟩,⟨⟨(R u65 Z225 65),Z1198,Z2211,Z3799⟩,⟨(R u65 Z434 65),Z1397,(R (R Z2642 u119 119) u123 123),(R Z3923 u76 76)⟩,⟨(R u31 Z736 31),(R (R Z1657 u95 95) u128 128),(R u62 Z2971 62),(R Z4007 u117 117)⟩,⟨Z961,(R u98 Z1932 98),Z3524,Z4110⟩⟩,⟨⟨Z287,Z1224,Z2243,Z3835⟩,⟨Z512,Z1438,Z2679,Z3944⟩,⟨Z782,Z1752,Z3112,Z4027⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3613,(R (R Z4128 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4155 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),Z2070,Z3718⟩,⟨Z335,(R u18 Z1306 18),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3877⟩,⟨Z588,(R Z1521 u29 29),(R u62 Z2773 62),Z3970⟩,⟨(R (R Z829 u76 76) u112 112),(R u34 Z1811 34),Z3333,Z4067⟩⟩,⟨⟨Z146,Z1167,(R u98 Z2157 98),Z3762⟩,⟨Z377,(R u31 Z1358 31),(R u98 (R u82 Z2577 82) 98),(R Z3909 u112 112)⟩,⟨(R Z666 u109 109),Z1606,(R (R Z2909 u119 119) u128 128),Z3993⟩,⟨(R u82 Z909 82),Z1872,Z3460,Z4091⟩⟩,⟨⟨(R u65 Z232 65),Z1203,(R (R Z2221 u111 111) u123 123),Z3805⟩,⟨(R u65 Z449 65),Z1404,Z2647,(R (R Z3930 u76 76) u109 109)⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R u62 Z2984 62),(R Z4011 u121 121)⟩,⟨Z966,Z1955,Z3542,(R Z4115 u112 112)⟩⟩,⟨⟨Z300,Z1228,(R (R Z2275 u76 76) u112 112),Z3847⟩,⟨Z520,(R Z1445 u76 76),Z2690,Z3950⟩,⟨Z787,Z1765,(R (R Z3119 u123 123) u128 128),(R Z4031 u121 121)⟩,⟨Z1023,Z2018,Z3620,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4160 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1113 82),Z2083,Z3724⟩,⟨Z342,(R u82 Z1325 82),(R (R Z2459 u47 47) u64 64),(R Z3895 u76 76)⟩,⟨Z622,(R u93 Z1532 93),(R (R Z2804 u117 117) u126 126),Z3974⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z3341,Z4071⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3774⟩,⟨Z383,Z1375,Z2594,(R Z3913 u117 117)⟩,⟨Z694,Z1643,Z2922,(R Z3997 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z1904 u97 97) u109 109) u117 117),Z3488,Z4099⟩⟩,⟨⟨(R u65 Z239 65),Z1213,Z2229,Z3826⟩,⟨Z460,Z1413,Z2655,(R (R Z3935 u76 76) u117 117)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),(R (R Z3013 u121 121) u126 126),Z4017⟩,⟨(R u18 Z974 18),(R (R Z1983 u47 47) u55 55),Z3559,(R Z4119 u117 117)⟩⟩,⟨⟨Z308,Z1233,(R (R Z2300 u47 47) u61 61),Z3858⟩,⟨Z551,(R u93 Z1481 93),Z2699,Z3955⟩,⟨Z791,Z1779,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4038⟩,⟨(R Z1045 u29 29),Z2025,Z3639,(R (R Z4138 u112 112) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1126,(R u34 Z2119 34),Z3738⟩,⟨Z346,(R u82 Z1334 82),Z2499,Z3899⟩,⟨(R Z639 u29 29),(R Z1552 u126 126),(R (R Z2881 u55 55) u64 64),(R Z3978 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z3392,Z4075⟩⟩,⟨⟨(R u1 Z212 1),Z1190,(R (R Z2193 u47 47) u59 59),Z3789⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R Z3918 u76 76)⟩,⟨Z718,(R Z1653 u95 95),(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨Z950,(R u34 Z1916 34),Z3495,Z4106⟩⟩,⟨⟨Z262,Z1217,Z2236,Z3830⟩,⟨(R (R Z506 u66 66) u76 76),Z1425,Z2666,Z3940⟩,⟨Z777,(R u98 Z1742 98),(R (R Z3093 u59 59) u64 64),Z4023⟩,⟨(R u82 Z997 82),Z1997,Z3601,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z321,(R u93 Z1262 93),Z2333,Z3862⟩,⟨Z557,(R u125 (R u93 Z1491 93) 125),(R (R Z2724 u55 55) u61 61),Z3959⟩,⟨Z795,Z1791,Z3317,Z4042⟩,⟨(R u93 Z1063 93),Z2040,Z3675,(R Z4144 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4150,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1082 18),Z2064,Z3686⟩,⟨Z332,Z1288,(R u62 Z2343 62),Z3874⟩,⟨Z569,(R u62 Z1516 62),(R u62 Z2762 62),Z3966⟩,⟨Z811,(R u34 Z1802 34),Z3325,(R Z4047 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1156,(R u98 Z2151 98),Z3759⟩,⟨Z351,(R u31 Z1347 31),(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨(R u93 Z652 93),(R u63 (R u31 Z1572 31) 63),Z2904,Z3984⟩,⟨(R u82 Z903 82),Z1866,Z3445,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),Z1199,(R (R Z2217 u111 111) u123 123),Z3800⟩,⟨(R u65 Z443 65),Z1400,(R Z2643 u119 119),(R Z3925 u76 76)⟩,⟨(R u31 Z738 31),(R u34 (R u1 Z1663 1) 34),(R u62 Z2972 62),(R Z4008 u117 117)⟩,⟨Z962,(R u98 Z1937 98),Z3525,(R Z4111 u121 121)⟩⟩,⟨⟨(R Z294 u66 66),Z1225,Z2252,Z3837⟩,⟨Z515,(R Z1441 u76 76),Z2680,Z3946⟩,⟨Z784,Z1754,Z3113,Z4028⟩,⟨(R u82 Z1011 82),Z2011,Z3615,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),Z2071,Z3719⟩,⟨Z336,(R u82 Z1316 82),(R (R Z2456 u47 47) u64 64),Z3878⟩,⟨Z590,(R u93 Z1527 93),Z2795,(R Z3971 u109 109)⟩,⟨Z830,(R u34 Z1815 34),Z3335,Z4068⟩⟩,⟨⟨Z158,(R Z1176 u95 95),(R u98 Z2158 98),Z3763⟩,⟨Z378,(R Z1365 u59 59),(R u98 (R u82 Z2583 82) 98),Z3910⟩,⟨Z671,(R u31 Z1607 31),(R (R Z2910 u119 119) u128 128),Z3994⟩,⟨(R u82 Z910 82),Z1882,Z3462,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1210,(R (R Z2222 u111 111) u123 123),Z3806⟩,⟨(R u65 Z450 65),Z1406,Z2652,(R (R Z3931 u76 76) u112 112)⟩,⟨Z752,(R u34 Z1724 34),Z2989,(R Z4012 u121 121)⟩,⟨Z967,Z1958,Z3543,Z4116⟩⟩,⟨⟨Z304,Z1229,Z2281,Z3848⟩,⟨Z521,(R Z1446 u76 76),Z2691,(R Z3951 u109 109)⟩,⟨Z788,Z1766,(R (R Z3120 u123 123) u128 128),Z4032⟩,⟨Z1027,Z2019,Z3632,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4162 u121 121),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1114 82),Z2094,Z3733⟩,⟨Z343,(R u82 Z1328 82),(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z625,(R u93 Z1534 93),Z2859,Z3975⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z3343,Z4072⟩⟩,⟨⟨Z194,(R (R Z1181 u95 95) u119 119),Z2166,Z3784⟩,⟨Z388,Z1381,Z2604,Z3914⟩,⟨Z695,Z1644,(R (R Z2933 u59 59) u61 61),(R Z3998 u109 109)⟩,⟨Z917,Z1905,Z3489,Z4103⟩⟩,⟨⟨Z244,Z1214,Z2230,Z3827⟩,⟨Z471,Z1414,Z2656,(R Z3936 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1737 98),(R (R Z3016 u121 121) u126 126),Z4019⟩,⟨(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),Z3560,Z4120⟩⟩,⟨⟨Z309,Z1234,(R (R Z2302 u47 47) u61 61),Z3859⟩,⟨Z554,(R u125 (R u93 Z1482 93) 125),Z2706,(R Z3956 u117 117)⟩,⟨Z792,Z1780,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4039⟩,⟨(R u93 Z1051 93),Z2027,Z3641,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨Z113,Z1129,(R u34 Z2125 34),Z3739⟩,⟨Z347,Z1337,Z2511,Z3900⟩,⟨Z645,(R u63 (R u31 Z1560 31) 63),(R (R Z2883 u55 55) u64 64),Z3979⟩,⟨(R u18 Z885 18),Z1852,Z3397,(R Z4076 u121 121)⟩⟩,⟨⟨(R u1 Z213 1),Z1191,(R (R Z2195 u47 47) u59 59),Z3791⟩,⟨(R u1 Z414 1),(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R Z3919 u76 76)⟩,⟨Z721,(R (R Z1654 u95 95) u128 128),Z2965,Z4004⟩,⟨Z951,(R u34 Z1922 34),Z3496,Z4107⟩⟩,⟨⟨Z275,Z1218,Z2239,Z3831⟩,⟨(R (R Z507 u66 66) u76 76),Z1427,Z2671,Z3941⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3094 u59 59) u64 64),(R Z4024 u109 109)⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3602,(R Z4125 u109 109)⟩⟩,⟨⟨Z328,Z1264,(R u62 Z2335 62),Z3863⟩,⟨Z558,(R u125 (R u93 Z1492 93) 125),(R (R Z2726 u55 55) u61 61),Z3961⟩,⟨Z796,Z1792,Z3318,Z4043⟩,⟨(R Z1072 u117 117),Z2043,Z3680,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4153 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2065,Z3688⟩,⟨Z333,(R u18 Z1297 18),(R u62 Z2345 62),Z3875⟩,⟨Z586,(R u62 Z1519 62),(R u62 Z2767 62),Z3967⟩,⟨Z817,(R u34 Z1803 34),Z3327,Z4048⟩⟩,⟨⟨(R u65 Z129 65),Z1158,(R u98 Z2152 98),Z3760⟩,⟨Z353,(R u31 Z1352 31),(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨(R u93 Z656 93),(R u63 (R u31 Z1573 31) 63),(R (R Z2906 u119 119) u128 128),Z3987⟩,⟨(R u82 Z906 82),Z1867,Z3446,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1201,(R Z2218 u111 111),Z3801⟩,⟨(R u65 Z446 65),Z1401,(R (R Z2645 u119 119) u123 123),(R Z3928 u76 76)⟩,⟨(R u31 Z741 31),(R u34 (R u1 Z1666 1) 34),(R u62 Z2977 62),Z4009⟩,⟨Z963,(R u98 Z1943 98),Z3538,Z4112⟩⟩,⟨⟨(R Z295 u66 66),Z1226,Z2257,Z3839⟩,⟨Z516,(R Z1443 u76 76),Z2681,Z3947⟩,⟨Z785,Z1763,Z3117,(R Z4029 u117 117)⟩,⟨(R u82 Z1012 82),Z2013,Z3617,(R (R Z4130 u109 109) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4158 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),Z2074,Z3721⟩,⟨Z340,(R u82 Z1319 82),(R Z2457 u47 47),Z3879⟩,⟨Z591,(R u93 Z1528 93),(R (R Z2800 u117 117) u126 126),(R Z3972 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z3337,(R Z4069 u109 109)⟩⟩,⟨⟨Z159,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3764⟩,⟨Z381,Z1369,(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨Z677,(R u31 Z1611 31),Z2920,Z3995⟩,⟨(R u82 Z912 82),(R (R (R Z1899 u97 97) u109 109) u117 117),Z3463,Z4095⟩⟩,⟨⟨(R u65 Z237 65),Z1211,Z2223,Z3808⟩,⟨(R u65 Z452 65),Z1410,Z2653,(R Z3933 u76 76)⟩,⟨Z755,(R u34 (R Z1729 u2 2) 34),Z3007,Z4013⟩,⟨Z970,(R (R Z1979 u47 47) u55 55),Z3546,Z4117⟩⟩,⟨⟨Z306,Z1231,(R (R Z2297 u47 47) u61 61),Z3849⟩,⟨Z522,(R u93 Z1478 93),Z2696,(R Z3952 u112 112)⟩,⟨Z789,Z1768,(R (R Z3122 u123 123) u128 128),Z4035⟩,⟨Z1039,Z2020,Z3633,(R (R Z4136 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R u82 Z1115 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3735⟩,⟨Z344,(R u82 Z1329 82),(R Z2461 u64 64),Z3897⟩,⟨Z627,Z1538,Z2872,(R Z3976 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z3361,Z4073⟩⟩,⟨⟨(R u1 Z205 1),Z1182,Z2170,Z3786⟩,⟨Z399,(R Z1388 u95 95),(R (R Z2615 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨Z697,Z1646,(R (R Z2934 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨Z948,(R u34 Z1910 34),Z3491,(R Z4104 u109 109)⟩⟩,⟨⟨Z249,Z1215,Z2232,Z3828⟩,⟨Z472,Z1421,Z2664,(R (R Z3937 u76 76) u121 121)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),Z3071,Z4020⟩,⟨(R u18 Z983 18),Z1985,Z3561,(R Z4121 u121 121)⟩⟩,⟨⟨Z310,Z1235,Z2330,Z3860⟩,⟨Z555,(R u125 (R u93 Z1483 93) 125),(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨Z793,Z1789,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4040 u109 109)⟩,⟨Z1052,Z2028,Z3644,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1132,(R u34 Z2126 34),Z3741⟩,⟨Z348,Z1341,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3901⟩,⟨Z646,(R u63 (R u31 Z1562 31) 63),(R (R Z2884 u55 55) u64 64),Z3981⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,Z3399,Z4077⟩⟩,⟨⟨Z218,Z1192,(R (R Z2196 u47 47) u59 59),Z3792⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2630,(R Z3921 u76 76)⟩,⟨Z722,(R (R Z1655 u95 95) u128 128),(R u62 Z2966 62),Z4005⟩,⟨Z952,(R u34 Z1924 34),Z3517,Z4108⟩⟩,⟨⟨Z276,Z1222,Z2241,Z3832⟩,⟨(R (R Z509 u66 66) u76 76),Z1429,Z2673,Z3942⟩,⟨Z780,Z1746,(R (R Z3096 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3606,(R Z4126 u109 109)⟩⟩,⟨⟨Z329,(R u93 Z1267 93),(R u62 Z2337 62),Z3866⟩,⟨(R Z559 u76 76),(R u125 (R u93 Z1493 93) 125),Z2753,Z3962⟩,⟨Z797,(R Z1794 u97 97),Z3319,Z4044⟩,⟨Z1076,Z2047,Z3682,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
