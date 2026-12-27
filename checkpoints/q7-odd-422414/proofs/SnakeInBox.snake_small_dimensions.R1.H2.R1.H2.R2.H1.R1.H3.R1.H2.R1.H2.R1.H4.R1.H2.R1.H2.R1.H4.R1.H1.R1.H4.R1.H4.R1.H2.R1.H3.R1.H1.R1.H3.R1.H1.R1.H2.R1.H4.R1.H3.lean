import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12482723894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695816810658) (lf 62127843434569) (lf 1711438235534458972)) (node (node (lf 43433863536651) (lf 1876082) (lf 43433863536651) (lf 43433863536651)) (lf 63225610018867) (lf 1777753) (lf 3440943)) (node (lf 10256524826167014998022) (lf 2072763) (lf 6375989279) (lf 3342691)) (node (lf 352291) (lf 15638143177) (lf 59930564993069) (lf 10200989720))) (node (node (node (lf 9597689991) (lf 123157785346106) (lf 9597689991) (lf 9597689991)) (lf 26941189316623) (lf 114912858284177) (lf 8657838145)) (node (lf 927837190414786698) (lf 7852204085) (lf 1794139) (lf 3359035)) (node (lf 119307280490633) (lf 4228309023) (lf 1859683) (lf 3441009)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 9298226494919463764140) (lf 442398))) (node (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 1728595) (lf 3383707)) (node (lf 3422724115) (lf 3825655861) (lf 120960977551514) (lf 3260741)) (node (lf 14698111123) (lf 1679561) (lf 196819561496646) (lf 3391869)) (node (lf 3825606697) (lf 5167996941) (lf 132506722107568) (lf 1335350))) (node (node (node (lf 13624369291) (lf 15369715802) (lf 13624369291) (lf 13624369291)) (lf 106114751783081) (lf 6241820693) (lf 3473695)) (node (lf 1220629) (lf 1531963) (lf 14832853205) (lf 3277139)) (node (lf 86440483642843358226989070) (lf 1646665) (lf 59930564976683) (lf 102264245534736)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 8389566517) (lf 1335410)))) (node (node (node (node (lf 1204363) (lf 14630469686) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 62128917192781) (lf 1056831)) (node (node (lf 43433863667727) (lf 15704408170) (lf 43433863667727) (lf 43433863667727)) (lf 32439284424723) (lf 6510288969) (lf 3162419)) (node (lf 83573018345606) (lf 16980123821) (lf 53332555735073) (lf 3457383)) (node (lf 1400995) (lf 1663051) (lf 110016824868412175078228012) (lf 113259898847256))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 11142112670088899641358) (lf 132506252353741) (lf 3219847)) (node (lf 44533509398543) (lf 1515701) (lf 50033349713947) (lf 3506491)) (node (lf 7969822186296669536392) (lf 11806492703664705568816) (lf 1876069) (lf 3391859)) (node (lf 3691323431) (lf 129207314800843) (lf 62129722695729) (lf 13825064990))) (node (node (node (lf 2885804043) (lf 15704342595) (lf 2885804043) (lf 2885804043)) (lf 62126769446959) (lf 12470404363979179180050) (lf 3375377)) (node (lf 3422773267) (lf 3825655833) (lf 53332555817037) (lf 3211591)) (node (lf 120409073868947) (lf 1876173) (lf 1908841) (lf 3383707)) (node (lf 12416524455) (lf 14027432139) (lf 64329148424243) (lf 12886237248))) (node (node (node (lf 112709673787531) (lf 138553095848026) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607919) (lf 16443416787) (lf 3195173)) (node (lf 99516071190675) (lf 1414164371814563866) (lf 139103322218709) (lf 3359067)) (node (lf 86441664369572064459407374) (lf 5973352521) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 58827831861259) (lf 114912858300615) (lf 7852597305) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 15704342582) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 62127843385361) (lf 8658067569)) (node (node (lf 113809185431691) (lf 16912449650) (lf 113809185431691) (lf 113809185431691)) (lf 92484965266054652776169490) (lf 12691792317210304249880) (lf 3391797)) (node (lf 31337759301641) (lf 1135012671697354924) (lf 106390194929471084095471648) (lf 3457387)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 132507057873069) (lf 15369175064))) (node (node (node (lf 13356032135) (lf 113262583201856) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 123709085524113) (lf 3293443)) (node (lf 97316511015049) (lf 31339772796967) (lf 12765570287405265141786) (lf 3408193)) (node (lf 32437673615379) (lf 12953526449) (lf 958565) (lf 3408249)) (node (lf 3691307015) (lf 981897982156300426) (lf 13577380161132188991536) (lf 1875998))) (node (node (node (lf 5033517067) (lf 123159127523406) (lf 5033517067) (lf 5033517067)) (lf 62125695672337) (lf 14698569875) (lf 3277079)) (node (lf 10403094675) (lf 4362543145) (lf 68725987057749) (lf 3195211)) (node (lf 1220749) (lf 5302198343) (lf 860233) (lf 3506559)) (node (lf 11879653513) (lf 15906513101) (lf 1666395641519685682) (lf 15033172003))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 132503030833297) (lf 9003002018649834406036) (lf 3162407)) (node (lf 12147957909) (lf 12953542837) (lf 16980386013) (lf 3293533)) (node (lf 35736342749201) (lf 7047028745) (lf 129758144315562) (lf 128652524994576)) (node (lf 102816082665643) (lf 936862535504150670) (lf 1693423836420964408) (lf 119858445107246)))) (node (node (node (node (lf 2617368583) (lf 105565599039546) (lf 2617368583) (lf 2617368583)) (lf 1941677) (lf 132505178595533) (lf 1056865)) (node (lf 113811198697611) (lf 98968060313746) (lf 15101272217) (lf 3424567)) (node (lf 84122774184073) (lf 4362592287) (lf 123709823844560) (lf 3342701)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 139104396091597) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 15369502784) (lf 92919001325703) (lf 92919001325703)) (lf 96218677297294) (lf 8265082710607389065360) (lf 3449251)) (node (lf 936845489248256136) (lf 11437260579666835947542) (lf 120410684874907) (lf 3547567)) (node (lf 50031738740763) (lf 680003) (lf 2007269) (lf 3539321)) (node (lf 92370185240710) (lf 1679437) (lf 132507057660081) (lf 16912449566))) (node (node (node (lf 10403045515) (lf 131955220676686) (lf 10403045515) (lf 10403045515)) (lf 91882494582086001678942224) (lf 6241820755) (lf 3244315)) (node (lf 14161207443) (lf 106115288703129) (lf 123709890977997) (lf 3490127)) (node (lf 120956615032972) (lf 113812943986823) (lf 132506789159081) (lf 9663963152)) (node (lf 8560118009301034123400) (lf 1695823) (lf 7852679253) (lf 15704809578))) (node (node (node (lf 43432789811215) (lf 15705350250) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607889) (lf 1777815) (lf 3260715)) (node (lf 17044108140551) (lf 1532085) (lf 6510338127) (lf 3440993)) (node (lf 53328528744465) (lf 13490512009) (lf 62129722712141) (lf 10200793112)) (node (lf 129205167055019) (lf 1712209) (lf 68727329366109) (lf 128654538260526))))) (node (node (node (node (node (lf 1138823) (lf 12885426230) (lf 1138823) (lf 1138823)) (lf 8633859947400709554314) (lf 62128917192783) (lf 16980484317)) (node (node (lf 25840603750407) (lf 16912449637) (lf 25840603750407) (lf 25840603750407)) (lf 32439150206995) (lf 6510288981) (lf 3457327)) (node (lf 10256632912558071889926) (lf 1581237) (lf 1843297) (lf 3359079)) (node (lf 417827) (lf 14564270217) (lf 68727060930637) (lf 102264782405656))) (node (node (node (lf 10134560903) (lf 12483076154) (lf 10134560903) (lf 10134560903)) (lf 25841409253391) (lf 132506252353743) (lf 3162371)) (node (lf 927837190414786694) (lf 11363716797751741530132) (lf 51133398278219) (lf 3391803)) (node (lf 828746454143238280) (lf 4228243487) (lf 7718396003) (lf 3457393)) (node (lf 1368103) (lf 129207314784459) (lf 9298240007367613317292) (lf 12482723870))) (node (node (node (lf 900812294115631238) (lf 13825065027) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189333009) (lf 63228026200147) (lf 3326217)) (node (lf 1812127763) (lf 35737953558553) (lf 120410617757850) (lf 3293509)) (node (lf 12550627467) (lf 1745097) (lf 196819561496614) (lf 3416479)) (node (lf 7046832169) (lf 6241787981) (lf 1085497268139327664) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 128657491050586) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 7852433429) (lf 3490079)) (node (lf 46732801122323) (lf 32439015923739) (lf 139103053766861) (lf 3342675)) (node (lf 86441664369572614550798358) (lf 5436416071) (lf 1630362445917470794) (lf 105562780467216)) (node (lf 32438747488267) (lf 12322848423588720623630) (lf 7852433461) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 15033172022) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 53331750395921) (lf 778303)) (node (node (lf 81605370651179753903570950) (lf 138554169589866) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 63225878470707) (lf 53332287234073) (lf 3277107)) (node (lf 1253401) (lf 2072769) (lf 53332287299617) (lf 3359083)) (node (lf 1466531) (lf 58829174317131) (lf 110016824881924623227781164) (lf 119856968712216))) (node (node (node (lf 13355835527) (lf 12483182650) (lf 13355835527) (lf 13355835527)) (lf 11142112669538808283150) (lf 123709085556881) (lf 3227907)) (node (lf 82209907429028706310520840) (lf 12416622741) (lf 12765570287955625001034) (lf 3522875)) (node (lf 972878684850667656) (lf 11806492703664705568800) (lf 827491) (lf 3424627)) (node (lf 30239724199943) (lf 120410416439435) (lf 62129722499121) (lf 14630469662))) (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 12470512450370236071954) (lf 3178773)) (node (lf 5570256915) (lf 35737953542169) (lf 68725987057755) (lf 3260743)) (node (lf 1269909) (lf 1876181) (lf 925801) (lf 3408255)) (node (lf 11342766217) (lf 14832738507) (lf 63228563054643) (lf 13825064995))) (node (node (node (lf 112711552835723) (lf 15033213024) (lf 112711552835723) (lf 112711552835723)) (lf 132503030849681) (lf 14832836821) (lf 3227941)) (node (lf 117108257235091) (lf 11584834533905444192282) (lf 15101305045) (lf 3391835)) (node (lf 18144022437905) (lf 7047094345) (lf 130307900137643) (lf 123154966773776)) (node (lf 90067113590792198824411146) (lf 114912858300559) (lf 7852466233) (lf 105564793733166)))) (node (node (node (node (lf 1006706695) (lf 16107044918) (lf 1006706695) (lf 1006706695)) (lf 1450157) (lf 62128917192721) (lf 8658067553)) (node (lf 96216999387271) (lf 92487031319405306755432466) (lf 15101272277) (lf 3424565)) (node (lf 48932092846103) (lf 4362592315) (lf 106390194929471083827036192) (lf 3178861)) (node (lf 1482915) (lf 58829174300683) (lf 139104127639757) (lf 128653061865496))) (node (node (node (lf 7305658333200028598407) (lf 119859653066816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688294) (lf 132505178546321) (lf 3326211)) (node (lf 792713258540826760) (lf 31339772698647) (lf 121510733439179) (lf 3440961)) (node (lf 50029859659795) (lf 12953518256) (lf 1876195) (lf 3424633)) (node (lf 88858040197222780681601030) (lf 1053955576194228362) (lf 13577380161132188794928) (lf 15704342558))) (node (node (node (lf 9597722763) (lf 13825253454) (lf 9597722763) (lf 9597722763)) (lf 35737416572945) (lf 119860996235410) (lf 3375385)) (node (lf 12013707411) (lf 4362543129) (lf 68725987057741) (lf 3244363)) (node (lf 14832279693) (lf 5302181895) (lf 860201) (lf 3539327)) (node (lf 15637815465) (lf 14027432077) (lf 1666395090623021106) (lf 15033720928))) (node (node (node (lf 17043571204107) (lf 15033319520) (lf 17043571204107) (lf 17043571204107)) (lf 106114751733905) (lf 14564352199) (lf 3211559)) (node (lf 14295441557) (lf 12953542829) (lf 16980353237) (lf 3318163)) (node (lf 53328528793617) (lf 14027399367) (lf 129207784521898) (lf 131951059927056)) (node (lf 129204361732267) (lf 114363102478478) (lf 1693423836420833336) (lf 123156980039726)))) (node (node (node (node (lf 4764852231) (lf 12482797626) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 114912858316945) (lf 1056833)) (node (lf 113811198697607) (lf 1482805) (lf 14564270233) (lf 3506487)) (node (lf 101715094462613) (lf 4228341815) (lf 15101296856) (lf 3285391)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 139104396091565) (lf 286750))) (node (node (node (lf 110511187370119) (lf 128655746220096) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 8855378520966094717072) (lf 3482023)) (node (lf 936845489248239752) (lf 11437260579666835849238) (lf 120960977617098) (lf 3178821)) (node (lf 50031738707979) (lf 811075) (lf 7047241799) (lf 3187075)) (node (lf 95668720124038) (lf 5436448843) (lf 132506990739664) (lf 11677319203))) (node (node (node (lf 11476787339) (lf 13825359950) (lf 11476787339) (lf 11476787339)) (lf 106114751783085) (lf 7852433491) (lf 3359007)) (node (lf 14161240211) (lf 106115288604825) (lf 139103322218715) (lf 3211601)) (node (lf 18144022454295) (lf 13490512007) (lf 131957033566376) (lf 10939924496)) (node (lf 1400875) (lf 44535523139599) (lf 7852679221) (lf 16107044899))) (node (node (node (lf 43433863553039) (lf 16107044965) (lf 43433863553039) (lf 43433863553039)) (lf 8855301943827363070096) (lf 1728711) (lf 3309867)) (node (lf 30238650343447) (lf 16980074677) (lf 6510338079) (lf 3490145)) (node (lf 53330676293657) (lf 14564335817) (lf 62129722712109) (lf 10200834072)) (node (lf 129204361715851) (lf 53331750412365) (lf 14020102025498824900700) (lf 131953073193006))))) (node (node (node (node (node (lf 1204359) (lf 548918) (lf 1204359) (lf 1204359)) (lf 8633913990596238000266) (lf 53331750412305) (lf 139104597410012)) (node (node (lf 43432789794823) (lf 16913309820) (lf 43432789794823) (lf 43432789794823)) (lf 63225878454323) (lf 53332287332377) (lf 3522863)) (node (lf 10268893331) (lf 16980123829) (lf 53332555800657) (lf 3408231)) (node (lf 811043) (lf 15638012041) (lf 68727060930605) (lf 105563317338136))) (node (node (node (lf 13355786375) (lf 15369453626) (lf 13355786375) (lf 13355786375)) (lf 11142112670088899674150) (lf 123709085573265) (lf 3187075)) (node (lf 927837190347636870) (lf 12416622771) (lf 51133398212635) (lf 3440955)) (node (lf 972861642219094152) (lf 1581121) (lf 106994141370980030466244642) (lf 3482023)) (node (lf 30239724216359) (lf 120410282221707) (lf 1974385) (lf 12885426206))) (node (node (node (lf 1138699) (lf 15033172035) (lf 1138699) (lf 1138699)) (lf 62125695688745) (lf 63227623530515) (lf 3211535)) (node (lf 3422740499) (lf 4362543159) (lf 1810525) (lf 3342661)) (node (lf 14698111115) (lf 1876169) (lf 196819561267238) (lf 3539325)) (node (lf 7046897705) (lf 7315529805) (lf 64329148555347) (lf 12483584058))) (node (node (node (lf 7453250302387237781643) (lf 131956025983066) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849705) (lf 14564368595) (lf 3522847)) (node (lf 1243039680132456466) (lf 1414164371814629418) (lf 14832853197) (lf 3211609)) (node (lf 86441664369572614550798350) (lf 5973286983) (lf 1630362445917470762) (lf 9664225296)) (node (lf 58827831894059) (lf 12322848423588720590862) (lf 134705476960436) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 827446) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 62128917192777) (lf 210015311609918)) (node (node (lf 81605370723237347941498886) (lf 16107061360) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225610002451) (lf 6510288921) (lf 3309875)) (node (lf 31338296188951) (lf 2072757) (lf 106390194929471084095537232) (lf 3391851)) (node (lf 1859747) (lf 58829979623499) (lf 139104396091627) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 138550948364346) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 132505178579089) (lf 3260675)) (node (lf 82209907429036952849072136) (lf 1482901) (lf 12765570287955625000986) (lf 3350935)) (node (lf 972878684850651272) (lf 11806492703664705503264) (lf 860261) (lf 3252619)) (node (lf 3691372583) (lf 129206509461643) (lf 62129454063665) (lf 15033171998))) (node (node (node (lf 2885902347) (lf 933955) (lf 2885902347) (lf 2885902347)) (lf 35737416605713) (lf 14698586323) (lf 3277077)) (node (lf 5570453523) (lf 4362543157) (lf 68725718605909) (lf 3342663)) (node (lf 1269901) (lf 125358554317000) (lf 7584161865) (lf 3441023)) (node (lf 15637749927) (lf 15906480331) (lf 1666395641519816786) (lf 13825761358))) (node (node (node (lf 11611021453) (lf 15369764960) (lf 11611021453) (lf 11611021453)) (lf 106114751766673) (lf 16443449557) (lf 3309861)) (node (lf 14295408787) (lf 12550758555) (lf 139103322218701) (lf 3490139)) (node (lf 35736342749209) (lf 5436416009) (lf 129758144512202) (lf 9664503824)) (node (lf 90068884478223274941366282) (lf 113813078204559) (lf 7047159865) (lf 11677491246)))) (node (node (node (node (lf 2617319431) (lf 933942) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 101553901283135817486237712) (lf 8658067521)) (node (lf 113809185431687) (lf 102816485367955) (lf 14564368537) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 4362592311) (lf 123709890961617) (lf 3244397)) (node (lf 1417385) (lf 58829979607051) (lf 139104127639725) (lf 131951596797976))) (node (node (node (lf 9740205152083657170950) (lf 123158187999296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688270) (lf 132506252353681) (lf 3350935)) (node (lf 936828446616682632) (lf 30239992635415) (lf 121510733439131) (lf 3473729)) (node (lf 32437673615371) (lf 581699) (lf 1908965) (lf 3449251)) (node (lf 96218610196615) (lf 1053962173263995018) (lf 13577380161131920359472) (lf 16107044894))) (node (node (node (lf 11476770955) (lf 15369617486) (lf 11476770955) (lf 11476770955)) (lf 62126769446953) (lf 1744981) (lf 3490073)) (node (lf 10403111059) (lf 3825541145) (lf 12839492372788973043788) (lf 3342667)) (node (lf 1810581) (lf 12027628456416746422278) (lf 7584161865) (lf 83572547584016)) (node (lf 12416524425) (lf 15906611405) (lf 2007157) (lf 1876003))) (node (node (node (lf 17043571204103) (lf 138553498501216) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607913) (lf 1777875) (lf 3162411)) (node (lf 1237015) (lf 1581243) (lf 16980353229) (lf 3375457)) (node (lf 53330676293663) (lf 14564270279) (lf 1941613) (lf 9664610320)) (node (lf 129205167038635) (lf 114363102445710) (lf 1693423835615526968) (lf 11677769774)))) (node (node (node (node (lf 4764917767) (lf 113262180548666) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 123709085573321) (lf 8657969249)) (node (lf 783705509597364358) (lf 3825639475) (lf 123709622493337) (lf 3522871)) (node (lf 119307280507029) (lf 4228341791) (lf 15101296848) (lf 3375473)) (node (lf 1876141) (lf 120410416455883) (lf 132507057627309) (lf 1335326))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622125) (lf 8855446076609906966672) (lf 3514795)) (node (lf 1204243) (lf 11437260579116744491030) (lf 990912328639266970) (lf 3195205)) (node (lf 10404369013426299748362) (lf 630857) (lf 7047241767) (lf 3219847)) (node (lf 1384489) (lf 6241755211) (lf 132506990739632) (lf 11678277678))) (node (node (node (lf 13624270987) (lf 138552290541646) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 6241853525) (lf 3408159)) (node (lf 14161436819) (lf 105565532881064) (lf 15101305051) (lf 3260753)) (node (lf 18144022454287) (lf 13893165191) (lf 128108407095464) (lf 95667175669776)) (node (lf 32438747504683) (lf 44535523106831) (lf 68727329415221) (lf 16107462768))) (node (node (node (lf 25840603750411) (lf 16108003440) (lf 25840603750411) (lf 25840603750411)) (lf 1466419) (lf 1728663) (lf 3359023)) (node (lf 30238650327059) (lf 1532077) (lf 6376087631) (lf 3514795)) (node (lf 53330676293649) (lf 15638077641) (lf 68726792478797) (lf 10939990040)) (node (lf 129205167022219) (lf 62127843434573) (lf 1711438235534524524) (lf 11677876270))))) (node (node (node (node (node (lf 1335431) (lf 13825065014) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 62127843434513) (lf 1056863)) (node (node (lf 43433863536647) (lf 131957099724906) (lf 43433863536647) (lf 43433863536647)) (lf 63225475784723) (lf 5973385241) (lf 3309873)) (node (lf 10268893319) (lf 1581229) (lf 53332555800609) (lf 3424615)) (node (lf 1368227) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 11142112670088899674126) (lf 132505178595473) (lf 3195139)) (node (lf 1187857) (lf 1482931) (lf 52232909905995) (lf 3473723)) (node (lf 972878684850667668) (lf 35737953509409) (lf 15302680738) (lf 3359091)) (node (lf 3154452519) (lf 129206375243915) (lf 62129722695761) (lf 548894))) (node (node (node (lf 1812062219) (lf 1876035) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 63228026183699) (lf 3244303)) (node (lf 5570224147) (lf 3825655849) (lf 53332555817045) (lf 3162439)) (node (lf 14698373275) (lf 1745101) (lf 196819158614054) (lf 3359103)) (node (lf 11879653543) (lf 7315628109) (lf 64329148555315) (lf 12885426211))) (node (node (node (lf 9731940491) (lf 14630666330) (lf 9731940491) (lf 9731940491)) (lf 106114751783057) (lf 14832804051) (lf 3178789)) (node (lf 10268876947) (lf 1414164371814629402) (lf 16980353243) (lf 3342681)) (node (lf 86441664369572614550765582) (lf 7047028807) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 58827026554891) (lf 12322848423038629232654) (lf 7852597337) (lf 11677384750)))) (node (node (node (node (lf 89070240874630) (lf 1876022) (lf 89070240874630) (lf 89070240874630)) (lf 1417387) (lf 53331750363153) (lf 1056893)) (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 63225878437907) (lf 5973286937) (lf 3326259)) (node (lf 48930482233367) (lf 2072749) (lf 106390194929471084095537184) (lf 3441003)) (node (lf 434221) (lf 58829040082955) (lf 132507057873101) (lf 10201374744))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (lf 97318524510351) (lf 132506252353737) (lf 3285391)) (node (lf 79724190736521) (lf 2007221) (lf 12765570287955624935450) (lf 3375425)) (node (lf 1269787) (lf 96718788228421268019740704) (lf 893029) (lf 3375481)) (node (lf 3154436103) (lf 129207314768011) (lf 13577380161132188991568) (lf 827422))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 14295916691) (lf 3211543)) (node (lf 10134659219) (lf 3825639449) (lf 68725718605901) (lf 3162443)) (node (lf 1810587) (lf 1630279) (lf 7584161833) (lf 3473791)) (node (lf 12416589993) (lf 14832771277) (lf 1666395641519816754) (lf 14630469667))) (node (node (node (lf 13758505101) (lf 128657893703776) (lf 13758505101) (lf 13758505101)) (lf 132504104607917) (lf 14832803989) (lf 3326245)) (node (lf 117110136283283) (lf 102816283967642) (lf 15101305037) (lf 3244381)) (node (lf 53328528793625) (lf 7047159881) (lf 129758144512170) (lf 15369109520)) (node (lf 90068884532266470469812234) (lf 114363102478534) (lf 1693423836420964440) (lf 113261375242286)))) (node (node (node (node (lf 1543626759) (lf 16912449590) (lf 1543626759) (lf 1543626759)) (lf 1417357) (lf 123709085573325) (lf 1056881)) (node (lf 113811198713999) (lf 102266662445218) (lf 15101272265) (lf 3408183)) (node (lf 84628054252200188107210760) (lf 4362592303) (lf 123709823844560) (lf 3309933)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 130307900154029) (lf 10201481240))) (node (node (node (lf 84122371432583) (lf 12885729344) (lf 84122371432583) (lf 84122371432583)) (lf 96768768655502) (lf 8855446076609906966728) (lf 3416479)) (node (lf 936845489248256140) (lf 11437260579666835947558) (lf 121510733373595) (lf 3522881)) (node (lf 50029859659787) (lf 614467) (lf 1941733) (lf 3506553)) (node (lf 95668787273890) (lf 1053962173398212746) (lf 132507057856689) (lf 933918))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 62126769446929) (lf 5973385299) (lf 3522841)) (node (lf 12013723795) (lf 94298575369917379513745432) (lf 123709890978005) (lf 3457359)) (node (lf 1810573) (lf 13893181639) (lf 7584161833) (lf 9663922192)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 8389566579) (lf 15704342563))) (node (node (node (lf 25840603766799) (lf 15704342629) (lf 25840603766799) (lf 25840603766799)) (lf 132503030800529) (lf 1777863) (lf 3244331)) (node (lf 17044108140563) (lf 16980123835) (lf 6510338139) (lf 3408225)) (node (lf 35736342700049) (lf 15638012103) (lf 68727060930667) (lf 138548129792016)) (node (lf 102816082649227) (lf 113813011087502) (lf 2072701) (lf 15369355310)))) (node (node (node (node (lf 4765048839) (lf 119859250413626) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 132505178595529) (lf 8657969217)) (node (lf 927820697673220230) (lf 7852171315) (lf 123709622395033) (lf 3211577)) (node (lf 101715094462601) (lf 4228309039) (lf 15101264080) (lf 3408241)) (node (lf 1876149) (lf 129206509478091) (lf 8855504637150434525356) (lf 11677319198))) (node (node (node (lf 110511187435657) (lf 12885835840) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688749) (lf 8855446076609906933904) (lf 3547567)) (node (lf 1812111379) (lf 1515577) (lf 120960977617050) (lf 3227973)) (node (lf 12550627475) (lf 11953940565911115726914) (lf 6644359207) (lf 3375485)) (node (lf 3825541159) (lf 7315497035) (lf 132506990543024) (lf 442403))) (node (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 7852466261) (lf 3440927)) (node (lf 7748434236364146507923) (lf 101716906541208) (lf 139103053766869) (lf 3162451)) (node (lf 17044242358287) (lf 113263121064070) (lf 1925227) (lf 9664118800)) (node (lf 58827026571307) (lf 43435743043599) (lf 8389566549) (lf 933923))) (node (node (node (lf 43432789794827) (lf 933989) (lf 43432789794827) (lf 43432789794827)) (lf 32439284441139) (lf 118761350283414) (lf 3408175)) (node (lf 30238650327047) (lf 16980074669) (lf 6376087583) (lf 3539297)) (node (lf 319523) (lf 14027399305) (lf 68726792478765) (lf 95667712540696)) (node (lf 6862972516324592599178) (lf 53331750412361) (lf 1711438235534524508) (lf 138550143057966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224e12582570fd5 0x224c3ae82490ec5 0x100c27c83e09127 0x5fc0c28542912b) (w 0x22661bd834c912f 0x226e1fb837307e5 0x1c0a44ec077044d 0x1d2432d47038e92)) (q (w 0x227e39a86808cb7 0xfca450c7490d5d 0x229604b88a38836 0x1cca35bc63f0d6d) (w 0x1ace35988a78e6a 0x1c8639987350e41 0xd32454c1391041 0x1d2433e48ab8936))) (q (q (w 0x1ccc39a86f8915b 0x5d427d85128df3 0x22be2a585ee8e67 0x1832458c65b0de9) (w 0x1bd2459c6410e8e 0x1d243a348b58e92 0x183445cc6f5116f 0x1cba45ec5131177)) (q (w 0x152c45785410e06 0x23063a486a0917f 0x230e3da84130ead 0x64436186f30cd9) (w 0x18ec38448c5867e 0x1cba464c547118f 0x232e30688b7916e 0x2262466c3a90975)))) (q (q (q (w 0x1d2438e48cf8792 0x10841a648d18e8e 0xdfc01948d38836 0x18fc33248d587d6) (w 0x1afc396871491af 0x8e22c4c33f0b12 0x6b411248d983f2 0x22b6456871c91b7)) (q (w 0x1d4a3a8c7510c19 0x1996332860d0c7e 0x237634187250cc1 0x1e8a46fc34f07e9) (w 0x144a470c79f03f2 0x1e92471c41302f2 0x592472c8030642 0x23a60ba88e78272))) (q (q (w 0x23ae27b84fb0f55 0x23ac42f84ff0f59 0x23b60f2822691d7 0x23be0ba81710ed5) (w 0x144c478c5ed0b69 0x1abc37a871d065e 0x1a2639d868891e7 0x157247ac2c5056d)) (q (w 0x10641a648f786ee 0x5bc07d816691f3 0x230435748fb8642 0x23fe2c685ba91fb) (w 0x146c28e8465119d 0x15b2480c4c1097e 0xbd441649038b1a 0xb640d049059082))))) (q (q (q (q (w 0xc2c1808818920f 0x1d0c37b4905920a 0x108c28f46f78e82 0x242e189832c9213) (w 0x24363d2830b0f71 0x1b5a487c6fd0df5 0x10bc28f46d78e4a 0x1b6637e86d89223)) (q (w 0x1442489c6390d31 0xc6c3d148b19162 0x5040a2800e922b 0x1ba63a486e8922f) (w 0x18f435449198dea 0x1a8e3a186a29237 0x246c376465d8cba 0x24763f2800e9237))) (q (q (w 0x3a3e4c7c9001d 0x1f14007491f8fa6 0x248620e834c8f8b 0x146c28f84ed09d2) (w 0x248626c89209247 0x1832492c4990a35 0x105c28e474d8e9a 0x127c24e834d09da)) (q (w 0x13a41a649279246 0xb6c483492989da 0x138c1ce84c0920f 0x22ae24a88aa9257) (w 0x8a4496c63b0d05 0x105c1a646b58d6a 0x1abc3a48694925f 0x14dc29c86049263)))) (q (q (q (w 0x197e489865e9267 0xd342f283d10c09 0x1f063e0800e926b 0x1a0c49bc7250e9d) (w 0x24e611486838c1a 0xd32342c63f0d09 0x1d0c3a0493b89c6 0x198e31e8662927b)) (q (w 0x24fe40582c51069 0x18f631e86fb0a21 0xcfa37dc2f3120d 0x1f940d049078d76) (w 0x18d433747e5910a 0xeac26046358322 0x250618a87a08cdf 0x15c24a1c1f90465))) (q (q (w 0x1a8c34b494583f2 0x25261d5800e928f 0x582375c7430dd5 0xd5c1fa41618cbe) (w 0x186c30c88349297 0x227e44f8698929b 0xfd41f7805d0139 0x25461d584ba929f)) (q (w 0x183419688a10e8d 0x254e2a585449143 0x3a3dec7bd001d 0x148c3d947cd8f9a) (w 0x21ba4abc7b712ab 0x13ec43989598a46 0x13ec436495b92ae 0x13ec3ce495d8f62)))))) (q (q (q (q (q (w 0x7dc11a495f8fa6 0x16f41be855c92c3 0x19940b349638b7e 0x185c30c887092cb) (w 0xdec1c085c092cf 0x18ee31d872292d3 0x1c8e10782190ae1 0x25ae29b83d10b45)) (q (w 0x1cbc4b6c7490e15 0x6540cd82de92df 0x25ce123832e92e3 0x181c12386b5065d) (w 0x110423f46b58c16 0x1caa4bbc34f12eb 0x8442d049798e6a 0x16f4119897b87a2))) (q (q (w 0x6b443887f30b82 0xadc2a4854b0346 0x18dc39786970be2 0x173c39387290c82) (w 0x148c436860b0c0e 0x25f643a85d710de 0xfd41fb83c90769 0x2606240847e92ff)) (q (w 0x15602a805b0165 0x6b443882690fe5 0x1a5c2f882b70a96 0x1ca432086370e5e) (w 0x181c2e7897d0e4e 0x175c43785230c16 0x16f4438498390ea 0x261e2ba8577130b)))) (q (q (q (w 0x17042de83cf0b41 0x152c42f88710976 0x17c41c484a70882 0x1c9c39885630b9a) (w 0x1d0432086370e16 0x75c4c385fd0e7e 0x25c419882a905be 0x21bc291886d0c0e)) (q (w 0x21cc15f88750bae 0x260c14588210df6 0x202c43687d3057e 0x25bc2f844a790e6) (w 0x181c2bb854b0aca 0x1d263a487268df7 0x73c4b8c2a905b9 0x261c0eb89629307))) (q (q (w 0x1bec2b288710aea 0x23aa4c4c86d057e 0x2636177898b828e 0x15242e0897b0b79) (w 0x1c2c320872f0be2 0x76c37d898910e2 0x9f41458821131a 0x175c253898312fa)) (q (w 0x21bc40588730a46 0xafc303886d10ea 0x25ee2ba85bc894f 0x17042de83d10b41) (w 0xfd24c1c19903ae 0xf2c1d9498986ba 0xfda4c6c4bf0986 0x1ea44c7c4c308f6))))) (q (q (q (q (w 0x264627d84f911d6 0x1ad24c9c1ad1011 0x22ac23f4995835a 0x414261839d07da) (w 0x26543ab499788a2 0x1c404d80950f3e 0x26662a585ae932b 0x1ed438e899b8aee)) (q (w 0xd34393841f0c82 0xfe4220844d0b9a 0xd7408383f508fe 0x22ac3db85d70c0e) (w 0x267e270834c933b 0x2544ca817d0ead 0x265627d84f90f52 0xa2c3d1814705dd))) (q (q (w 0x15a42e781db04fa 0x1cbc320870b0e4e 0x26743bc848d0be6 0xd741fb8389073a) (w 0x1e8427c87a90c0e 0x267627d87b70bae 0x158c4d0c96d0e7d 0x107c3da85770bf6)) (q (w 0x13841a6835707ea 0x3c22884bf098a 0x26441c483ab073a 0x23ac303899d122e) (w 0x13e43d4895f12ba 0x267627d87b70bae 0x9f414582ef0f45 0x1c9c2b485cf03b6)))) (q (q (q (w 0x17cc39786410e16 0x3c4cb8779091a 0x1ea430383890756 0x13ec3db87a109f2) (w 0x107c4cd87b49347 0x181c1e783f9069a 0x266c23d894e9337 0x24404c86410e3a)) (q (w 0x11342e6800f0e4e 0x130c260844108a2 0x13e43d489171346 0x253e27d87b70bae) (w 0x266c2e687490e39 0x13041f78441089a 0x266e3db85d70986 0x92c2ba85bf0f69))) (q (q (w 0x1c2c11485630476 0xd32385c60b0cfa 0x11fc1c389a3889a 0x17cc2f884810a92) (w 0xfac38586410e5e 0x1c43038389073a 0x1ca43a186968e17 0xa2c2e782b7134b)) (q (w 0x266c0a387a3134f 0x1e7c3ab81ad0e16 0x26c04a8021004e 0x182c4ce894f06ba) (w 0x1ea44af895d11d6 0x1edc2eb87a109f2 0x11ec261470b89f6 0xd741fb494f9336))))))) (q (q (q (q (q (q (w 0x1ecc4ab870a9337 0x129c27d82bf0f72 0x2676235847e894f 0x17d24d4c1d7070d) (w 0xfe41fa49ab8e5e 0x23de29a88f6935b 0x1cc24d7c5370b41 0x5f435a4731927a)) (q (w 0x8ac44f82b68d6b 0x227e305828b03ca 0x16c101c20f0405 0x1cec31149b185de) (w 0x64400086671367 0x26de0ef81e7136b 0x227c410898b1361 0x86c03887d310e6))) (q (q (w 0x17642f9498b84fa 0xe3c19f84851373 0x408081e70ad2 0x18bc35d86270ca2) (w 0x1b2436586250c52 0xd9c00e83550d8e 0x150c2a3852d066a 0x1c3434c87070576)) (q (w 0x190431b86390e5e 0x181c33e867f0d02 0x148c27d84f90c16 0x52404a800e8203) (w 0x23ac4af87a90eae 0x13e43d182ef00b2 0x444db438f89f6 0x16410d87a7013a)))) (q (q (q (w 0x76c13e818305de 0x18be27d87a28c53 0x90c31787af0c51 0x8a40ed838f014e) (w 0xa3414081010456 0x60c038860b113e 0x13ec3db84fb04fa 0x13ec3d941019316)) (q (w 0x406080838f90de 0x21ca314c48d0be5 0x1a04114823b12fa 0x40415b86990c72) (w 0x1702317c60b00e2 0x175c2e7465187d6 0x13ec3dc89570f6e 0x1a5c31b87290c5e))) (q (q (w 0x4063058101056e 0x13ec3dc870b0f65 0x190439f85fe8c5f 0x3ec15d86950d03) (w 0x265c25f878d098a 0x175c30586070292 0x1144280885110e6 0x1a663a187288d2b)) (q (w 0x247c34a89a71041 0x175c428809b0132 0x1fcc3d688730a02 0x25744ad862f10ea) (w 0x406080860b11d6 0xae234ac4511319 0x1b2e30585cf134a 0x1bec2d085bf10e1))))) (q (q (q (q (w 0xbbc0ed822f041e 0x1b2c13e828b1042 0x1e341ce83eb01f6 0x21bc4ae89970986) (w 0x114443988750bae 0x214404c809b123e 0x18bc3f987ad0a02 0x4040d688eb12b6)) (q (w 0x1404428809b122e 0x256c31787f30f5a 0x4040d688eb12be 0x18be27d87a10203) (w 0x202a365c1e50455 0x1e32080c1010c5e 0x269415e462f8592 0x208237dc60b0b9e))) (q (q (w 0x8aa3d3c28b028e 0x3fc31b89b70cfe 0x173c37d872901fa 0x1f44038860b0f4e) (w 0x245a37dc86b108a 0x6b437d47a78fa6 0x148c3d3809b0fe6 0x17f237dc50110a2)) (q (w 0x150c11d8549130e 0x1cfc33f87050452 0x1c9c39486410c6e 0x20823d3c60b0c0e) (w 0x173c13e828b1362 0x1c43f981ad0f4e 0x1e9e43785230fa6 0x1e9c04d8099123d)))) (q (q (q (w 0x140442886fb132e 0xb243c688eb0f5a 0x21cc2eb82c70582 0x21b443a886f1016) (w 0x265c00746fb8202 0x2644ae895f0ef2 0x26c475895f122e 0x1e9e27d84f90f52)) (q (w 0x34419980b10245 0x1de404e800f020a 0x2c602c895f0f4a 0x9c3bc814b0245) (w 0x13ec25380b10042 0x40416487a7058a 0x265c4a440b18df6 0x257c3d48779129e))) (q (q (w 0x4aa068c8eb12ba 0x1de44a7839d1156 0x13e4475895d0f52 0x84013852309f6) (w 0x13e425380b101a2 0x40416486fb09f6 0x1bec27d87b90a46 0x2c6162883a8043)) (q (w 0x1eca068c5d70f71 0x1edc37d84fb0042 0x13ec3d086fb09f6 0x188c00040218df6) (w 0xb2415d41018c4a 0x188e49e871e894f 0x1742312c02f07e9 0x83410246fb8bae)))))) (q (q (q (q (q (w 0x1e9e3a1867e8e3f 0x252611c871f046d 0x25240c381890471 0x6de0c381b69293) (w 0x253e3f382c50fd5 0x15a24bec35d12fd 0xbbc0ed85ff1342 0x1a0439349878c0e)) (q (w 0xe244c3827d0b9e 0x181c25f84c3098a 0x158c2bb88708d03 0x18e41a6870f083e) (w 0xfd43958389073a 0x11ec22685cd07ee 0x261e43985d70882 0x1204455862f0be5))) (q (q (w 0x262e0d682ba8c5f 0x175c340c1470d01 0x1404428898710e6 0xd74016847e932f) (w 0x1fcc48b81451292 0x182c09782eb03ca 0x21cc410828b10de 0x13142ff49a19016)) (q (w 0xfda4d2c607097e 0x268423b862f073a 0x1cbc39f86a5134a 0x1c9c39586410c72) (w 0x265c410828b0b9e 0x175c2808851130e 0x21bc40588730f5a 0x23ac010860710ea)))) (q (q (q (w 0x18be4ad895f12ba 0x22ac3bc82c90e15 0x23ac23b83f7073a 0x1e8427c87a912ba) (w 0x1a043d1470b89f6 0x1c9e27d86818516 0x68c0d682390f3d 0x3d41a7847e930f)) (q (w 0x1a5c38282bd0a8e 0x173c3948637130e 0x175c3d0860b0e4e 0x245a393c4fb0f6e) (w 0xe241fb899106ba 0x1c3c39381db0ad2 0x13e43d4895f11d6 0x173a385c70b09f6))) (q (q (w 0x1c2c31c872b0d02 0x1edc2eb87a111d6 0x15dc3da468189f6 0xd34387841f0ac6) (w 0x1cac1c4839d0c72 0x11342e683f707ea 0x175c340844108f6 0x1ea43dc87b30f6e)) (q (w 0x256c31784f909f6 0x8601088eb12ba 0x51c48b809b03fd 0x1cfc2fd84c50982) (w 0x1edc3dc85d70c0e 0x16c2b682110aea 0x1ea447583a90ae6 0x257c27d852709f2))))) (q (q (q (q (w 0xd32317c02112ba 0xfbc2d18639883e 0x130423d844d07aa 0x35400746818986) (w 0xa2c175470b804e 0x6b4115470f8c16 0x1a8438788e10e4f 0x1c431786410cfa)) (q (w 0x76c3db87a10c16 0x15cc1088681025e 0xea44af85270ada 0x13ec27c87a90042) (w 0x1aaa317c8eb12ba 0x1d14387863f8c7e 0x5242fd87a30c83 0xd7425d800f098a))) (q (q (w 0x18bc02f83f708f6 0x8440ed8681025e 0x15b42b985d70aea 0xea429387a10f6e) (w 0x25744af87a90f72 0x13e4010860711d6 0x175c2ff462f89f6 0x18a616486288cfb)) (q (w 0x149a350c1ad0a8d 0x15ca355c18d0a66 0x17f2395c05f00c2 0xea41fb48e18aea) (w 0x26462eb8872930f 0x131441086410bf5 0x11ec48f84bb0292 0x2644097860706ba)))) (q (q (q (w 0x1cac439880b10ea 0x15b42ba857303b6 0x1eb428088510752 0x8431786ab11d6) (w 0x11344ce84ba8c83 0xf444b5841f069a 0x19041fb83ef0e16 0xea42b9856d0422)) (q (w 0x140435588510e56 0x21b43e980210f5a 0x1a02320c8eb0c5e 0xea42b9856d0422) (w 0x14043d646818d56 0x1904340870b90a2 0x18bc010886d11d6 0x16c02e85728043))) (q (q (w 0x190616286b48c5f 0x1ea235ac58d0add 0x1c2e38584f909f6 0x18123e9c8eb0752) (w 0x7e411a49978baa 0x26861458820933b 0x16d24d2c1d10255 0x251c15b49a78826)) (q (w 0x26f62c686049377 0x26fe3bc84fb0f19 0x1e924e0c6030981 0x13ec3d049c3858a) (w 0xa2c2e949c59016 0x149e0c68526938f 0x24ea4e4c5e70b99 0x272e25d893b89be)))))))) (q (q (q (q (q (q (q (w 0x27360a484510985 0xd324e7c60b0e4d 0xd5c2c984bb09be 0x149c1fb856d08f6) (w 0x1f4c010895d0e16 0x26543d249d191d6 0x23aa4cac4fb0f42 0x2574293856d1382)) (q (w 0x7fa4e0c0210fa6 0x1c2c4af809b05da 0x16544e8857300b6 0x1f4c4ae85270ada) (w 0x3a4e9c9c10042 0xdec23f49d592be 0x137c1a6835707de 0x275422880d50976))) (q (q (w 0x16c2c989c113a6 0x1c2c29385730ada 0x1f4c47589d112ba 0x139c01047d38042) (w 0x245c25f49c191d6 0x58415c491789ce 0x11fa0b0c2c901f6 0x227a4e8c8ab020a)) (q (w 0x114448b489f835a 0x84475895f13aa 0x137c2718898922f 0x227a4e9c4bb07de) (w 0x1e8c3cf889f8592 0x13ec3d987a10f6e 0x1e84164899493af 0x51c25f49958f5a)))) (q (q (q (w 0x23ac23a89c113b3 0x2084145816093b7 0x182c27d880b10e6 0x5840b5876a82c3) (w 0x276c185899509f6 0x26fc4e084bf025e 0x11d44e9839d1156 0x1c44ae88eb0042)) (q (w 0x1c2c48b809506ba 0x208444f87f282c3 0x275c437880b10e6 0x273c3d38728913f) (w 0x1e9e14581e50ba6 0x1e843db87a30f3e 0x1e9c3f949958f66 0x21bc40588731042))) (q (q (w 0x1e9e4ad899509f6 0x90c07e82c1136d 0x273c11482bd056e 0x1ca431b867f0d2e) (w 0x90e0d6860b0ba6 0x6f417d82ff0341 0x15d44cb4697936e 0x1ca42b289958b9a)) (q (w 0x273c33f86370e1a 0xa344d884b50d2e 0x1dac121827d0502 0x21bc40588730fe6) (w 0x13ec3e8884510d6 0x257c4ae88eb0042 0x1e9c04a801112b6 0xd740b0847f0882))))) (q (q (q (q (w 0x1c2c48b809b004e 0x1e92121c7d300e2 0x1e7c0d6864105ee 0x90c3d687a10eae) (w 0x58423f84410f4e 0xd7404a809b004e 0x1c2c3e98021122e 0xbec14c416180e2)) (q (w 0x130c22087a71362 0x2402c809900ba 0x1f4c010807102c2 0x586385895f11d6) (w 0xd34302841f0b3d 0x13ec3cf42438bca 0x1dc3b546378fe6 0x1a5e18080208c83))) (q (q (w 0x137c394c149097d 0xd5c1ae834d13aa 0x841f983f5073a 0x584385895d11d6) (w 0x11fc08389d48f4f 0xe741f488ab13a2 0x245e385895d11d6 0x11ec1ab893b12a1)) (q (w 0x24ea4cbc3ab07ee 0x26c61fb84bb06ae 0xb924e7c54b110d 0xa2c0f284a7128e) (w 0x129e30587b70f46 0x3d425384fb0c81 0x10844df847f113e 0xd5c1fa8917119e)))) (q (q (q (w 0xe3c4cb84df069a 0x18dc4e281ad0fa6 0x5844d8839d0d2e 0x1c2c475802112ba) (w 0x137e3928710894f 0x79438785690d4e 0x1c3e43988210c83 0x13ec3db86410f45)) (q (w 0x129c25f812f0e1e 0x23ac01089b10712 0x5844ad870b12ba 0x18dc3e9838f138a) (w 0x65c121438f8d2e 0xd3446a81b7032a 0xfd44ea839d0966 0x11ec228844d07ee))) (q (q (w 0x265c3e9838f08fa 0x23ac4ae870b02c2 0xabc30241978042 0x107c121859f036f) (w 0x8543024243869a 0x66c10785e5046a 0x12cc0cdc3f50486 0x90e1ce847b089a)) (q (w 0x66e1a683570335 0xe3e10782130469 0xb44a482ed0471 0x11b423f80d513aa) (w 0x5844cb87d30c0a 0x65c010895d0e16 0x812253c8eb097e 0x167c2dc823505da)))))) (q (q (q (q (q (w 0x265c4af83e9094e 0xe740cd8243097e 0x1f4c4ae870b11d6 0x840b08197071e) (w 0x129e0e382348337 0xd744a482050372 0xe3c0cd83f50f4e 0x65c121899712be)) (q (w 0x23ac4ae870b02c2 0x65e4e080210fa6 0x65c1fb847b1361 0x23ac4ae870b02c2) (w 0xa2c17340218042 0x65e0f2856682c3 0x2ca0cdc7430e19 0x107c1fa424384e6))) (q (q (w 0x190631f82e48c6f 0x158a34bc8ad044d 0x15d42dd470b8aea 0x1c3e11d85c08e1b) (w 0x1aec36fc73b0dbd 0x1b3e39d86ce8e23 0x1c9619f83970d76 0x24823d3c5d710b9)) (q (w 0x108c28b47d389ae 0x23562e0883c913f 0x9243fd82470ee5 0x15dc30048eb8436) (w 0x24862bb85b2922f 0xfca383c7350e0d 0x13641a6494780b2 0x2576235834c92b7)))) (q (q (q (w 0xfba4afc4d90975 0x74c2ae499786ae 0xd324dfc5bb0b7e 0xd324e0c493092e) (w 0x270428f49c586ea 0x275623984ba93a7 0xbba4adc4d712b5 0x148c41d49d784fa)) (q (w 0x26564ca856293b7 0x159a4eec4dd0041 0x107449749df89be 0x278610c896a925f) (w 0x3a4f1c42307dd 0xaa4199477d8efa 0x44d986ba93cb 0xa244da46bb867e))) (q (q (w 0x10bc1a649b384fe 0x147c1e7851a93cf 0x27ae109833293d3 0x27b628e837b0a35) (w 0xd32236c46d0c09 0x144a020c1990082 0xea41f749ef8826 0x1f9c03b875e93e3)) (q (w 0x130c1e584be93e7 0x27de215851c93eb 0x22de30688b70be5 0x22ec28749f98bae) (w 0x12ac375874a9177 0x184c26589fb8c1a 0x1841d949fd89ee 0x59a4ffc4bf0976))))) (q (q (q (q (w 0x1682500c2b90cbe 0xb8c2e945a187aa 0x9d42de4a038ad2 0x281e2bb8562940b) (w 0x282609c831d02c5 0x282e24f849d0699 0x279a506c5490b81 0x8542d049e78852)) (q (w 0x2312507c5c10b76 0x132c2574a118502 0x129e25382389427 0x143a4a3c061128d) (w 0x1b5248cc4ad1232 0x41cc86330d5a 0x153420685ae942b 0x286620185ae942f))) (q (q (w 0x144a50dc06700c9 0x1d2c3064a1d87fe 0x132c18087fe943f 0x288e26588ba9443) (w 0x18343a087430e95 0x1b1419f47418bf6 0x1d2e39f85fc8d8b 0x150430689370e11)) (q (w 0x1432384c7fb0a96 0x1d4a3a3c747116a 0x183417588b58c7e 0x22bc39085ae926f) (w 0x28963fd854b0e43 0x1a72513c2f70fd1 0xae43a9869d8d72 0xac1f74a298c1a)))) (q (q (q (w 0xafc1994a2b87e6 0x28be0eb8332945b 0x22ba518c2750b82 0xf4428b48cb9196) (w 0x23443064a3387aa 0x28d62a5854091a3 0x17ea35fc6bf067d 0xbaa311c5af0c46)) (q (w 0xe8c4af42eb8272 0x28de09c84ae92bf 0x1832361c6c3067d 0x82c2c44a3989fe) (w 0x1be637c85ee9477 0x1e7a3a3c7470c19 0xc043f44a3d82ea 0x1c4419f4a3f8272))) (q (q (w 0x1fac13c875c8e23 0x1bb2520c17502e6 0x22d430646ed8dfa 0x290e46587fa916b) (w 0xec2522c0f308e1 0x291e2b7856d00c6 0x1ffa45ac8b505cd 0x22e42884a498c0a)) (q (w 0x17ba45cc4cb1472 0x1e40b24a398a92 0x6ee0c381ba9497 0xa6229cc5390bc9) (w 0x6240ff42998316 0x8060c4820083ff 0x6e2102c1890409 0x62c14b41b9830e))))))) (q (q (q (q (q (q (w 0x167e29b859e852f 0x168a2adc5350ab5 0x14d42ae45a38a6e 0x17960c4871e8abb) (w 0x22ba0f6c18103d9 0x1884399471f8c2e 0xe6e19b839a8e67 0xe5a1ccc3370731)) (q (w 0x6040f74397866e 0xa4e0c1829283df 0x6ca148c1830521 0x14bc2c541b382fe) (w 0x161e29785868b17 0x112a224c3390891 0x6040f5444b8672 0xd5619a835483d7))) (q (q (w 0x23ea292c1850a49 0x186431448af89f6 0x23ee27f8a088c53 0x238a504c4f71425) (w 0x185c45f48e38c3a 0x23d618a88f4917f 0x23a24f7c61d13dd 0x13ac28d48e989f6)) (q (w 0x285619b8a149427 0x28024dbc181136d 0x13dc5114a018642 0x246627b89189447) (w 0x22e2101c1890405 0x186c47948b989f6 0x24d6499893491e7 0x2318c6310001)))) (q (q (q (w 0x189c00046338c66 0x18ae31580008c4f 0x642000c62d0001 0x19a40c8462d8cce) (w 0x19a633581908ccf 0xa8a0c8c66d0321 0x1a4c151466b8d22 0x19b635e833e8547)) (q (w 0x183219fc6c1067d 0x1d3c30646918ea6 0x19ae3a1866a8c1b 0x1952151c7350545) (w 0x1ae432b46558dfa 0x1a4e39d86c68caf 0x19d2338c73b0ce1 0x1cf436846758e76))) (q (q (w 0x189e39e86268d73 0x19b2333c73d0ccd 0x1cb4315466d8e7a 0x19a639686688c57) (w 0x19e235ec72d0d7d 0x1c6c36e46798e36 0x638d80008d7f 0x1bc219fc71b067d)) (q (w 0x1bcc31846c18de6 0x1b0e37986c28c63 0x1a3a321c6ad0c85 0x1ab4319468f8d5a) (w 0x61e0c3800e8c67 0x3a0c9c193001d 0x624007418d831a 0x62e0c5800e8313))))) (q (q (q (q (w 0x3a356c79d001d 0x1f7400746c78fc2 0x1b763ec800e8da3 0x682007c75b001d) (w 0x2c0d04007800e 0x3600681a08017 0x686295833b0a49 0x23a2292c1cd11ed)) (q (w 0x184c51146f1863a 0x1bf630988b88de7 0x170238dc34f07dd 0x26bc10a81950aba) (w 0x17f239ac9bf0e5b 0x62a39dca1f127a 0x231239ec00b000e 0xbba3a1c5510aa6))) (q (q (w 0x2406d874f8406 0x1d6e45986ae8ea7 0x1a323cec8d10b65 0x16644df47d98c62) (w 0x1f860b2879e8fbb 0xfd41f7805d0769 0x170410a89ae9173 0x137c30648e98b76)) (q (w 0x23de3fc87fb140e 0x27da2cfc2190b3d 0x1d6c1974a2389de 0x3400387bc949b) (w 0x15dc3ce4a4f8016 0x4bc22084be8f3b 0x294e1e484ba94a3 0x29563a8866302c5)))) (q (q (q (w 0x1fdc52bc4eb0699 0x296e3ad832a94b3 0x188a52ec23b1459 0x1aac2a58a470aea) (w 0x297e3fe85d70942 0x1e7a530c5750ad9 0x8442d14a6382c6 0x299e2b6857314cb)) (q (w 0x289252cca590a35 0x61a512c5d70aee 0x124c52c4a698052 0x1fea52cc7f7069a) (w 0x25bc5034a25944a 0x25be2eb85230e3e 0x444199823b0159 0xa2c3f340ad857e))) (q (q (w 0x1fe2088c1470fd2 0x28ac3de4a6b8ada 0x290a536c4b9128e 0x41c3de4a6f8bae) (w 0x124c28d4a7193a2 0x16142c188c494e7 0xccc11d85b494eb 0x29e646885ae94ef)) (q (w 0x12ea53dc5770b5d 0xea45334a7d8712 0x29fe17681fe94cf 0x29262ea85d71491) (w 0x14e249ac1b71269 0xf544df4539855e 0x2a0e4f48a589503 0x1fec3fc839112dd)))))) (q (q (q (q (q (w 0xf3c29389bf0ada 0x1ff43fb83d50796 0x28945354a8594b2 0xf241e884290a4e) (w 0x1fdc542851d07f2 0x10a62408a590ffa 0x13b428e83d11269 0x29641a384290ffe)) (q (w 0x10a654187f10fde 0x15b249ac5390c09 0x8242c54a258796 0x2a0e2b48a6b8ac6) (w 0x112a527c7f7149d 0xe444fd4a858e22 0x1c742018998950f 0xc2c4a74a899166))) (q (q (w 0x15d4545ca49116e 0x2a2a546c4c51512 0x100c3a34a8b898a 0x2a3e2918a828e8f) (w 0x2a1c22186bd0e2a 0x2a4650f819b0722 0x1fe41c885230ac5 0x2a2c549c5750b1a)) (q (w 0x287c0cd8a8d0ff6 0x26fa545c7ef0fe6 0xfec54887f90b1a 0x243c28683f907fe) (w 0x1fb43fa87f70ea2 0x2a2c3a387fb0ffe 0x1fc43f787f30ffa 0xcac3f54a8b8ffe)))) (q (q (q (w 0x1a4435b830b129e 0x13d41a64a8d8a0e 0xc2c3f54a9589e6 0xcba54cc175152f) (w 0x8ec13c87eb129e 0xfe420285bf0eba 0xb6c5274a9b8a22 0x1fac18483050666)) (q (w 0x2a762da8a3d0476 0x2a7e201854b0a22 0x2a4c54d8a990f3d 0x243c38e8a9f0ff6) (w 0x1d4445986b70336 0x1dfc3f78691143e 0x1ff43f88a8d091a 0x2a2e3ff87f31516))) (q (q (w 0x1fa2546c6350e31 0xc345274a99938e 0x1d742df827704e2 0x243c28683f9080a) (w 0x11b254dc7ff0ea2 0x9c4527446d88d6 0x11b449a4aa184ee 0x2a9650184b09547)) (q (w 0x14341ff83fb1521 0x16d40e085f09523 0x152c2f84aa78aae 0x287c49e85fe9553) (w 0x17ea556c5d71557 0x132c5564aaf8aee 0x140c1ec8a8a9563 0x1ffa559cab10942))))) (q (q (q (q (w 0x243c5588a9f953e 0x1d1c246877f0ea2 0x2a2255ac60d0c76 0x2acc1a189350aea) (w 0x2ac43ff8ab5098a 0x2ac63558a469513 0x1ffc545858d0682 0x287c49e867d0a06)) (q (w 0x2ad633e87fe9567 0x1fe43fd83d91565 0x161e38a85869567 0x14441f1815d0f3d) (w 0x66c5474ab78722 0x287c49e867d143e 0xfec35e87150722 0x2acc1c884af156e))) (q (q (w 0x1fb43fa84890906 0x1bb436c8a890942 0x2a6a547c751121e 0x1c3254dc7ff0b1a) (w 0x17bc2fd8ab38a92 0x1d344538a9b0bae 0x14341fc8a1f127a 0x2a4254dc751121e)) (q (w 0x2a3c54d87f90cfa 0x1d4450f890f127a 0x2a243fd87ed0fea 0x2a4654987fe951f) (w 0xf6454583431269 0x128454887ff0a06 0x132c2628a1f0336 0x2a2654487fb151e)))) (q (q (q (w 0x2a2e1bb83730b75 0xdf62df837d0b79 0x16fc13c8a3d0fd5 0x2a2654487fc951f) (w 0x16ec2de8aa10871 0x152449a8343068e 0x18142ea82af0bde 0x2a4e1e683b29523)) (q (w 0x2a6e30284691269 0x293a550c303149d 0x135255bc30504e6 0x1122377c6bd0dde) (w 0x2ae62e785cd019a 0x2aee2c783a30ad9 0xcb255ec3030015 0xb340c885fd0416))) (q (q (w 0x2b0613c8332957f 0x14243ae8abf0fd6 0xafc3dd87f5080a 0xf84025839a8a13) (w 0x14ec2918abf87ca 0x1b4c36f85091572 0x154435e86c3120e 0x27e42eb85ef0aa6)) (q (w 0x1a4435b87ed0fea 0x24f43a688a712f2 0x134c3a886d9143e 0x142654487fd09a2) (w 0x175c284871f0ff5 0x14263a688a70ffa 0x158c2ec838b0ddd 0xd341b085230b9a))))))))) (q (q (q (q (q (q (q (q (w 0x1fe44ff8441089a 0x2a442ba858d0b32 0xf643f687f50fee 0x229c4bc84c50a06) (w 0x1ffc50f819b0e9a 0x1c7e54487f10a12 0x2b0e2d98327152d 0x17bc2aa86ef078e)) (q (w 0x229c3f687f5116e 0x1ffc306863b0e9a 0x2b163a8890f0a26 0x2b1452485751331) (w 0x100c306863b098a 0x24d42ba8ac2958b 0x144c56284551372 0x131438f87fb0806))) (q (q (w 0x1d44487874d114e 0x14243ff860d0c76 0x2a82284c7fd1512 0x253c199827504de) (w 0x2afc29d85f1057e 0x1af436985050a46 0x122424187ed0fea 0x1f9a29dc5d709a6)) (q (w 0x17c42c281910582 0x1fec553854b0b5e 0x1b6431d8ab90a76 0x1d443068979114e) (w 0x1b0c48386df0e9a 0x1fb43fa84d30bae 0x141424184890f76 0x1c7e07a8a628a77)))) (q (q (q (w 0x16bc2da83c71475 0x29fc25f4a3b8a96 0x15bc234820f075e 0x16344de89350ada) (w 0x1fd42af8a3b0ff6 0x1aac3ff84c50fda 0x1fac0f08a2694c7 0x6a42b2832b0322)) (q (w 0x17ac52485430aea 0x1b7c55c85db0bce 0x1fb43fa86c3120e 0x158a513c5230f76) (w 0x1f9a524c3c7077a 0x1c1c34886b7144e 0x287c0cd874d12f2 0x1fe42918a490ff2))) (q (q (w 0x18340cd863b14c6 0x131429d87ff143e 0x120c2448a890fe2 0x1ff428485050a0e) (w 0x2aac2eb87fc8a13 0x2a442cc89fe8a77 0x298e2c68a8e944f 0x174c1c481110981)) (q (w 0x289c2ba84410ac6 0x139c3fc85031522 0x25e453187f90a46 0x287c0cd874d114e) (w 0x1d7429d87ff0ffa 0x243c28683f9080a 0x1d1c3fd87511176 0x2a243f8850907b2))))) (q (q (q (q (w 0x289e3888ab88223 0x7fa29dc5090a75 0x298e25f82ed041e 0x24ec5458a7108fd) (w 0x24d2531c7f714c6 0xebc531844d0966 0x1aac2b6856f0746 0x16042b144b38b1a)) (q (w 0x7aa531c62d0716 0x158c2b485810092 0xcfc1fd838b07c6 0x2ae414586e10cf2) (w 0xe2e3f687f50b9e 0x40233cca63120d 0x28a43de828d008a 0x1fb407a8105020e))) (q (q (w 0x12d449a4a638f76 0x80c2b182ef0aea 0x4043f480450726 0x174c13e828d0516) (w 0x298c23f8441089a 0xd3c1a981a90cf2 0x17ac2ed85410a86 0x148c3f3838b0bce)) (q (w 0x1c1c4bc819b0db2 0x1fe43a68a1f0ea2 0x1fb43fa87fd0966 0x120c24484810f76) (w 0x1fc4088848d0efe 0x80e29d87ff1512 0x12343bf8aad153d 0x243c306863b0222)))) (q (q (q (w 0x80c3fd85090ea2 0x175c55741118ffa 0xbbc15382988407 0x12d645881628717) (w 0x14261bd838111fd 0x1ef229dc6af065d 0x147233cc107020a 0x1d6c48548b193ce)) (q (w 0x29c62f585fe94c7 0xca23a9c0dd0ea5 0x177c53a82d104aa 0x2a2630085ff0bc2) (w 0x16ba545c1550259 0x29cc4584a8f8b06 0x2a4624b891094e7 0x1fdc5394a9f8852))) (q (q (w 0x2a7a550c1110fe6 0xf6452c8aa109b2 0x1fcc54881110fe6 0x12045374a918222) (w 0xe242604a6f8a36 0x44453787f2953f 0x29be54887ff0ffa 0x296453784d90851)) (q (w 0x10a608887f307b2 0x29bc08884dd0fe5 0x147c1fc8a5e9543 0x80c3fc8aa10fe2) (w 0xd0424b8a6f098a 0x1fec50f893d0852 0x1ffc1ec87fd1522 0x24d2214c1110fe6)))))) (q (q (q (q (q (w 0x147452c83d1068e 0x1fcc21484f113da 0x166449a41118222 0x267e272899e8853) (w 0x15b42b983d514c9 0x19a433b81ec93db 0x18f631e875083db 0x130422083891329)) (q (w 0x163c2b64995897e 0x165c02f81fe94bf 0x22622cbc56d0ae6 0x7aa44cc46b079e) (w 0x1732532c62d0cea 0x2982537c74d12f2 0x1512530c5af0712 0xd1c52c4a918a92))) (q (q (w 0x111c3194a598686 0x1b143f48aa503d2 0x1fd426484c71442 0x2a862b487bb0fda) (w 0x12ea557c3f90b81 0xd3255fc3d5079a 0x100c53d4ac3879e 0x17ec1fc870c94f7)) (q (w 0x132c37a873f0a1a 0x2b1606186308e1b 0x1e7a563c3890e35 0x1443924ac982de) (w 0x1f8603887e08e4b 0x1ef2565c21103fd 0xe62566c0950122 0x1302367c9070d9e)))) (q (q (q (w 0xa042e74acf933e 0x164c49a45dd8bba 0x1c32568c34d0b27 0x1d3445988a71472) (w 0x28e602d83f28e1b 0x297a569c3ad0ae6 0x27343de4a5f873e 0x8445698a2b03fe)) (q (w 0x2b4e1d4856d0ae6 0x1304536c0db14d9 0x37a56ac3a9119a 0x102433640eb81d6) (w 0x81c2b24ad78d92 0x6fc0c8857b0b62 0x176c2fa85430d86 0x152c20684090bb2))) (q (q (w 0x1fb43fa87fb1486 0x1cbc38e85230f76 0x66c3a687071166 0x19b43644ad9943e) (w 0x144456b835495b7 0x293e1828a4e95af 0x2ade199826d156d 0x1fac20982bf0eba)) (q (w 0x28f43ff850d0bea 0x22ec2eb86f50e5e 0x1fec2a58a431166 0x1c362eb870c95bb) (w 0x1ffc527c309149d 0x28c456987f10e1a 0x28f428687eb07f2 0x1fbc45988bb0dea))))) (q (q (q (q (w 0x1fdc2938add0222 0x29da386c7f30ffa 0x253c55b875d0826 0x293a4a7c71d057e) (w 0x18d253bcab705b6 0xcbc55bc24f04aa 0x1d743628a770fd6 0x1fd428884130812)) (q (w 0x2a72569c7bb0fda 0x176c569450b8a16 0x1ffc285894f0be2 0x1c74397873f0cfa) (w 0x122445986af0dea 0x152c246877f0906 0xfa44df494f8ff6 0x2ab43ff4a9d86ae))) (q (q (w 0x11fc22089fa95a7 0xe241d68679153a 0x1634259856d0fe2 0x12343bf848115a6) (w 0x1fcc3fe870d129e 0x4443f787f70a4e 0x28c45278ab48967 0x143451e83f90fd6)) (q (w 0x1cfc37a8add1176 0x142c56b45279166 0x80c2a187ff003e 0x1fd43fd87090a96) (w 0x1bd429181110fda 0x1c1c459873f0e3a 0x1dfc24184890e9a 0x150a285c527091a)))) (q (q (q (w 0x284233cc5530352 0x17ec2e7857f0afa 0xac42f8470d8bae 0xbdc3f5494f8a86) (w 0x170411d832f13f7 0x27ea508c51107f2 0x15242f68a11147a 0x173c14587e9129e)) (q (w 0x142c39786f50d5e 0x1c1c33c870d0ffe 0x25e429384890906 0x148c459873f0e9a) (w 0x1fd43f687bb0fce 0x1c4055875c8e1b 0x81c1f783f7084e 0x15941c483bb0782))) (q (q (w 0x190c2c080350ac6 0x1b24366866d0cce 0x150c1a7801f06aa 0x1c342ed85e70a82) (w 0x120c246850b0cf2 0x1c1c0cd85270912 0x22cc3a68a1f0c92 0x1f9c25987f90a46)) (q (w 0x1fbc3dd87ed0fea 0xd63fe87f30222 0x1502055c38907e5 0xf2c4ae43c1869e) (w 0x142e09787e08967 0x1ef4293c3ad07e5 0xe7c4514581959a 0x150c00f83548c87))))))) (q (q (q (q (q (q (w 0x1c361e685ba8d9b 0x18e23dec39f07dd 0x107c4cb46398832 0x1424236834c9147) (w 0xd5c45c446d8b1a 0x1cb61e6872c8a13 0x26fa386c70d11d1 0x5f454b472d8e5a)) (q (w 0x159450b8724929f 0x183447b819b0c76 0x1fb43fa8523143e 0x1fe43fd85770222) (w 0x15042a488e88e4b 0xfd41f9834f073a 0x27ee1b5854091ef 0x51c355859714cd))) (q (q (w 0x165e39283a90982 0x1fc426984d1098a 0x1fcc01a87ff0996 0x28463fe81110fde) (w 0x233420c841f1345 0x1fc426287f715aa 0x1fbc3f980350996 0xdac38849a38222)) (q (w 0x144c2eb85ef1572 0x287c37a872f0d32 0x1fb43fa85231166 0xd426584d309a2) (w 0x1c463fc87ff0fe6 0x1a642eb8489144d 0x1fd43888523143e 0x132c26984d10fda)))) (q (q (q (w 0x1fe43ff87f3006a 0x1ffc3fe8a111346 0x268e0f485688e23 0x16062c08acd1311) (w 0x1c43cf8a3f02c9 0x175423b84709313 0xd3422780ed1486 0xfcc1fa839f06ae)) (q (w 0x13143fb85811312 0x4443f780350e22 0x144c1fc87510cc6 0x22cc37a89ef0eba) (w 0x1fca076c7f30ff6 0x3b43fc447195b2 0x22cc37a851308e2 0xeb40ff40ed8fe6))) (q (q (w 0xc3c510856d0ade 0x7c31944718b1a 0x150c2a08719088e 0x15242c58aa503d2) (w 0x28842dd82090fd2 0xe242cc85630ad2 0x1eec3f683ef1172 0x16943f884c90bee)) (q (w 0xfca2c0c7f90a46 0x158c1c484a50fc2 0x15042a485bb0aea 0x144c1fc8581069e) (w 0x1bb40cd86990e0e 0x287c3a686f50cc6 0x1fe429188b30ea2 0x1ff435580ed08e2))))) (q (q (q (q (w 0xd438887f30fe2 0x28ea076c1110fde 0x22cc38e85050912 0x157c35584710ff6) (w 0x131c2fb87ed0fea 0x1fbc01a87f30fe2 0x148c38444718222 0x7c2a585428e13)) (q (w 0xd94483869306aa 0x1fb43fa87fb0e12 0x1fcc01a84c70992 0x1d3438385230222) (w 0x59c03a8aa08e13 0x3d438f879f094a 0x288454c87e68e33 0x122438c847f0882))) (q (q (w 0x1fc42c084270eba 0x16063fc85230902 0x173438cc4a31505 0xdbc36187170bce) (w 0x16942c0834f0a82 0x66c34c87070e12 0x287c3a686630dda 0x11c43fc85230ea2)) (q (w 0x1fbc3f687f501da 0x132438885f70222 0xd43f887fd098e 0x1be428940ed8fe6) (w 0x10a61a3842886df 0x15242d385bb0ff5 0xfd42ba834f0a82 0x144c285856307f2)))) (q (q (q (w 0x1bd4331819b0e0e 0x22cc3a88a1f0e9a 0x23341c487f90a46 0x13143f984bb097e) (w 0x3b408887ef006a 0xfe453644718ffa 0x66c34c8513132a 0x148c4598a1f0dea)) (q (w 0x235c28545818ff2 0x144c23d86ff07ee 0x2b541d483f90982 0x1fbc01a84c50fe6) (w 0x160423880ed0222 0xd426287f308e2 0x4443f780ed0e22 0x1cac53f44718ffa))) (q (q (w 0xea439184c10ae6 0x3b408887ef098a 0xd32285c0350d56 0x1b342a0458187a2) (w 0x1a4c36f8ab90bce 0x1fb43fa8489120e 0x66c34c87071492 0x1fe42918a1f0e9a)) (q (w 0x44425087f30a16 0x11c422e87fd01da 0x16b419740ed806a 0x229c35785130bea) (w 0x1d443a688b3121e 0x142e0b9879e88e3 0x2b342b18141153d 0x66c2df88f70aea)))))) (q (q (q (q (q (w 0x1d3450f8a410e0e 0x1fe439285230f3e 0x134c26884c515aa 0x1fc4285875d0ffa) (w 0x3b401a87ff0996 0x16b608887ef0fe6 0x1d742d684270b2d 0x131408887ef0a16)) (q (w 0x1fc426984d101da 0x1fcc01a87ff0996 0x29dc3bf40358ffa 0xd451e8ac90fd6) (w 0x16d2285c7f301da 0x253c3ae45978a96 0x1fcc01a80ed0a16 0x3b651189c0806b))) (q (q (w 0x1472285c1050249 0x1fbc01a8a59125e 0x274a2d6c7f70222 0x4443f78a59125e) (w 0xd42d684ef0fee 0x446229847e806b 0x145a2d6c91b05d1 0x24a456845e7892e)) (q (w 0x1b361ba88b88d27 0x1ffa37cc6190fe5 0x2802384c0350c1e 0x185c3fd471181f6) (w 0x1f744e0471f806a 0x2702391c7f70702 0x1fdc39185bb0b32 0x1c2401a86f90a3e)))) (q (q (q (w 0x124c4f347238e3e 0x279c274851b0fee 0x1fdc384871f0e46 0xba201ac0350df2) (w 0xc6c3f346f98c7e 0x177c53a47098fd2 0x24fc2f8471f8bc2 0x132c18088168e47)) (q (w 0x1d760fd85708e4b 0x1bca3ddc1f905dd 0x155c53a47e1891a 0x4d431945558aaa) (w 0xb3419545578262 0x8f4120862c8fcf 0x4cc09b86308fd3 0x1fbe2778a568fd7))) (q (q (w 0x6423fac3c50b15 0x22923fbc23d0482 0xa9c17747f9873e 0x1ffe2dc83f48ff7) (w 0x203c006800b0f81 0x8da48dc00711ef 0x9ac11a494f8126 0x2656249892e9313)) (q (w 0x8e2500c6ab0ae5 0x8e2508c4a70372 0x36c25d4a178062 0x163c4e04a218982) (w 0x15bc1e683b0944f 0x203c48d4a318ae6 0x28f6212851c9237 0xcca51fc1750f41))))) (q (q (q (q (w 0x290e1398a4185b6 0x290c183830311ed 0x23dc0b7878091ef 0x23de51f88030f42) (w 0x290c1818307000d 0x23dc51f8803101e 0x293e181891a91ef 0x1e0452bc16f0f41)) (q (w 0x203c07648f791ee 0x23dc40584250a3e 0xfd41e589c481db 0xc1c52748f787e6) (w 0x293e0e681b8938b 0x296616c82db1235 0xfd2536c1a30471 0x12fa53bc35d012a))) (q (q (w 0x97c4b14a7f9276 0x228c47c4a83832a 0x79434b48f987de 0x35c0c546979242) (w 0x13042338ac28317 0x6541024a978986 0x17c4a48a110372 0x15fc2fe4a999422)) (q (w 0x2a860fb838a953b 0x2a960c481870471 0xb9a55ac0e7024d 0xbc414c42e79376) (w 0xf542d149bb85de 0x15cc565856c9587 0x2b2e1a785469593 0xfdc1f98373152d)))) (q (q (q (w 0x2b4e1d4857295a3 0x69e0d781a71369 0x1d8256ac5230b99 0x76c4eb4ad78496) (w 0xd524ebc225057a 0x174256cc33515b6 0x1a1411245d18d32 0x2b7614582b695b7)) (q (w 0x2b7e19d852b1369 0x168a398c7310be1 0x104c4464ae18432 0x2b9627384c095c7) (w 0xfd21acc3590c6d 0x18de20f88e906ee 0x2b9e18d827f05c9 0x147c574c4eb125d))) (q (q (w 0x2bb629185ce95d7 0x2bbe2b783cd0ae5 0x2bc603d80890ead 0x2bc43d480770ecd) (w 0x2bce20385b495e3 0x2bd6191831f0f41 0x202a57bc08912c9 0x5cc3b14af9835a)) (q (w 0x15ba57dc8350f4a 0x23bc57d4afd8b22 0x18442d74aff8176 0x2c0e20183e29603) (w 0x15ba50cc61d1431 0x1a42570caef15c2 0x2243d246418c82 0x18c433d4b059062)))))))) (q (q (q (q (q (q (q (w 0x99c41f4b0783d6 0x1c3634b098eea 0x1a585c8810016 0x8ca586c26104b6) (w 0x61c00580070312 0x1f120c3c00b000e 0x2c3e412800b000e 0x6e248ac9150f41)) (q (w 0x2c4611a82330052 0x1645344b1383e2 0x2002534c2350466 0x2c3a58ac321063a) (w 0x2c5448a4b17801a 0x61e0068186922b 0x250647283191281 0x1ec4003800b0d59))) (q (q (w 0x1f2258cc7b1001a 0x20e4003800b001a 0x17041e889ae9637 0x7241194b1d8b7a) (w 0xec0924b1f839e 0x7cc2ca856e8077 0x101420988588b2b 0x6742c889629643)) (q (w 0x2c964f385c09647 0x2c3e587831b1235 0x3448d831b1049 0x2c9e2c685bc8637) (w 0x202a594c39107c1 0x32595c7f3063e 0x2cb612d826105e2 0x15ca518c1f91461)))) (q (q (q (w 0x2c7c0c34b2f83f2 0x2502598c2f305e2 0x120428d4b3385ea 0x253e0da894e966b) (w 0x2cde049808f0d59 0x10ae21584310699 0x2ce6013802d046d 0x17f257ec1f315f9)) (q (w 0x5142604b3b8c22 0x10fa59fc3af167b 0x1ab221ec43d0682 0x144221fc091012a) (w 0x16c1024b418806 0x7240ca8b1f046e 0x152c2d84b43839e 0x9c413b8b18968b))) (q (q (w 0x2d2601f8124968f 0xf8a157c2af1379 0x13f41c887510db2 0x2d364f385169697) (w 0x1eaa5a7c19b0ac9 0xe442574b518722 0x2d56219834c96a7 0x29e6308857714f1)) (q (w 0x1eaa5abc1e50ac9 0xea41f94b598996 0x183c30c887496b7 0x148c464860c96bb) (w 0x2d7e17089149193 0x10ea5b0c48d0ef1 0x8ca5b1c343068e 0xdfc0214b6580b6))))) (q (q (q (q (w 0xc1c1818b1896cf 0xe4083812a96d3 0x2d965b2823696d7 0x2db61a08a0b1221) (w 0x2dbe13a826f1631 0x2dc60e981cd046d 0x1eb231bc3410c6d 0x23be477875702fa)) (q (w 0x2dce13a826f1235 0x2dd613682731235 0x1472480c4dd1201 0x2244034995932a) (w 0x2c565998b1496ef 0x2b322d0c5370b41 0x23bc57d4acd812e 0x28de27f8a3691df))) (q (q (w 0x1cf2490c6111241 0x183c33e473d801a 0x245e30889168cfb 0x292a18dc31b161d) (w 0x13fc4734a4b8a02 0x1f9e30787e691cf 0x2d0256fc18515bd 0xce45424afb8c3a)) (q (w 0x29ee30e8a7a950b 0x23da367c3370d9d 0x60458348f788d6 0x2c3e0ca8b22960f) (w 0x27e2465c6171195 0x184431149f98c1e 0x1d1e30e87468c47 0x29d2553c617154d)))) (q (q (q (w 0x14b42aa4a758a5e 0x1c7e297871e8aab 0x1902531c31314c5 0x5fc0d343138626) (w 0x1d0e2968742834f 0x2b21b7c61906dd 0x183c39d40ad821a 0x28400180a2821b)) (q (w 0x28e18e88e68143 0x2bea18ec4f91605 0x185c101473b89f2 0x239e0ce8a828407) (w 0x1d1a541c0091541 0x13f4543474789f2 0x298e30a8a62950f 0x1a5a189c6150625))) (q (q (w 0x185c51d46978c22 0x18ac323808c9477 0x18425b83b49543 0x2bee4128b16896f) (w 0x2b42581c5230a85 0x8441024b178752 0x26ba591c56b00c6 0x68c11b4b418682)) (q (w 0x14dc2de4b7980e2 0x2d042ae4b7b8a6a 0x199c34f82d69683 0x119c21d851685af) (w 0x7fa34fc343068e 0x7fe2b7856d00c6 0x2df63b5840710a1 0x168a312c09b0c49)))))) (q (q (q (q (q (w 0x2a925bfc56f15de 0x2c340058aa5801a 0x12c25c0c25b04c2 0xe442b44b838722) (w 0x2e1e1a1835e970b 0xfba5c4c5171069 0x2dec4b14b8b88ee 0x2d7c59987a292c7)) (q (w 0x8dc29283f4971b 0x2c5658a8b8c971f 0x2e4617982f1030d 0x270216ac2d51189) (w 0x175c4424b9389de 0x175c5854b959102 0x1c005800d123a 0x340c64b97972a))) (q (q (w 0x2e6629980070016 0x2e6e3ba840710b5 0x2e7644785d71119 0x18ca5cfc39d1381) (w 0x2adc36240f981f2 0x2e8e20389209743 0x8565bf82150add 0x2c725d2c24b0ead)) (q (w 0x183c5564b419682 0x146c0e88a8a955b 0xa2c15c4ba78666 0x2d7c59987829753) (w 0x2eb63c88b929757 0x845d6851f0041 0x2eb6010879115d2 0x2ebe3c485010ef1)))) (q (q (q (w 0x343be4bad975a 0x1e4400387910016 0x2c00386dc8efb 0x62236ec879001a) (w 0x1f325d8c00d000e 0x2154006800b000e 0x2ece0d688068f9b 0x217a384c7090069)) (q (w 0x8ca5dac8510722 0x2ee60d18bb783b6 0x20425ddc07b10b5 0x18f25dec80103ca) (w 0x1c48f4bbf8c32 0x22f25e0c00b001a 0x2d7c56e4bc38c32 0x13f427f87a895bb))) (q (q (w 0x5ac0b7876a978b 0x89c46e80a2978f 0x2c00748dd96be 0x2f064368bc09793) (w 0x2372585c00d1615 0x2b6c34848dd80ee 0x2f2e21385c095b7 0x2f365af86110c19)) (q (w 0xcb245acb5f1169 0xa840c84bcf8492 0x622298c531037e 0x21425e8c105020e) (w 0x224c41e4bd38112 0x6b4408489391d6 0x2d5a475c22911da 0xb1452648ed8aee))))) (q (q (q (q (w 0x163413c85be949b 0x16b62d684ae97ab 0x23720dac1b5046d 0x134436148dd83ca) (w 0x2a3e2048a8e97af 0x2f6626984d10d89 0x28725edc3af0ae5 0x134c5eb4a1d8912)) (q (w 0xb1c160863497af 0x2f7e04b8b5a97bb 0x1622055c0710155 0x23c4b04589878e) (w 0x2f8626f856492c3 0x8d25f1c4cb0a21 0xea45104be58132 0x120c2448a7497cf))) (q (q (w 0x120c2448ad897d3 0x28ae1d48a2a97d7 0x161a5f6c1350201 0x15ac1f945878cd2) (w 0x15dc5f08bcc8cd3 0x1be637c869097c3 0x2fbe27d817514b5 0x15c24bdc54912f5)) (q (w 0x147a5f8c58f073e 0x13ac2154bf3884a 0x282c5fac51f0a36 0x95c5794bf79446) (w 0xba432e816897f3 0x104c5f1465d96be 0x3fc0804be38c22 0x2ff620b8a0a97f7)))) (q (q (q (w 0x2d7c09c84cb0969 0x2e8225ac61309f6 0xdf449d44fb8812 0x2e860148a4e9277) (w 0x26f25ffcb5f1165 0x2d7c0b04c018baa 0x147424e842a82c3 0x2c9c5a14c038a36)) (q (w 0x185c5544c0583ae 0x19963328a4a980f 0x16fc4b483d50699 0x2f2e13c8bca92d3) (w 0x302616381a5056d 0x302e115815f0579 0x19025f6c13117d9 0x3f45fd4c0d96be))) (q (q (w 0x6ac0d289b297f7 0x1902607c1dd03c6 0x151a320cb5f03ca 0x686380801b0342) (w 0x18b2173cb5f05cd 0x18c2380cbfb0582 0x16fa608c08300fa 0x10d428e4c138b1a)) (q (w 0x25a62358968982b 0x146a60bc4230b81 0x17c5684c199252 0x2d5202fc5730c5e) (w 0xffc1f0462f885a 0x1b54362839b06a2 0x306e03680b696ab 0x162a602c2651809))))))) (q (q (q (q (q (q (w 0x2240514a8d951a 0x307e2ac834c983b 0x159a0cbc391032d 0x1bcc41940ab8156) (w 0x1f641494c219082 0x18ac32c813c8fb3 0x88411b8034827b 0x88611d80710346)) (q (w 0x3260c180c90fb1 0xcba1f8c34f07e1 0x132c2ff425384a6 0x1f660d188d88cb3) (w 0x2c843b384030ee5 0x308e03c89649643 0x8d2555c4cb1555 0x2ddc3d04c2584ba))) (q (q (w 0xb14169878096ef 0xb141648784984f 0x30ae12488a09853 0x16d25d8c00b1761) (w 0x6b449c48d191a2 0x2c2e4408b0a9273 0x91c616c2c50ebd 0x2aba617c32d0656)) (q (w 0x15ac5494aaf8a92 0x132c3b4456b80c6 0x2d643dc4a938eee 0x30c6080871296b3) (w 0x296a619c13914a9 0x306a61ac7a1058a 0xeec2574c1b84e2 0x132450f863d0dd6)))) (q (q (q (w 0x30e601e80b2986f 0x2f26003800d1791 0x56261dc1391001 0x237261ec4e101e6) (w 0x193c08148dd848e 0x186c1248a4c8207 0x30fe2eb88748c9f 0x2d2620c5550b69)) (q (w 0x187c6154c4380ce 0x311614588b49857 0x11ae235846f0249 0x311e42b857710b1) (w 0x49a624c2c5100d 0x343684c4b81e6 0x2312626c00b000e 0x21ee3ed887b1096))) (q (q (w 0x231611d8071016d 0x313e2de82191639 0x314644584cb10c5 0xc46188821702b1) (w 0x188a175c1e505d5 0x50c3e44c538aee 0x8361068bb098ab 0x6b45814c5783a6)) (q (w 0x316e554882898b3 0x1d825d2cba50f69 0x7944434c5d82e6 0x28c3dc4c5f9052) (w 0x2243d14c61905a 0x24843dc4c63903a 0x2b5e56b88289243 0x319642c824b0ecd))))) (q (q (q (q (w 0x319e0ba816f0f09 0x31a60ba817b0ef1 0x3132635c30d1635 0x1dbc5e44c4d90fa) (w 0x9b413c8c4c98db 0x5cc0bc877898df 0x1d5c0b7875498e3 0x1ec3b44c7198e2)) (q (w 0x92c1144c73909e 0x31ce432876918e6 0x1d1a623cc4710b9 0xc0c58547478996) (w 0x31de2c681fe98eb 0x1d8263cc4031179 0x58c03b87690272 0xc1c55e4c7b82ce))) (q (q (w 0x216c2028774957b 0x223c4fc888c98fb 0x26ae45989aa98ff 0xc1c36e4c818a96) (w 0x2f22642c3031907 0x5cc5e4c76f0606 0x310662085b2990f 0x2d12468c54b11a1)) (q (w 0x1ddc3b887730aee 0x221c5ce8aec9913 0x15dc3a04c8b911a 0x323e0c48572991b) (w 0x12da5ddcbbb0ee9 0x86c44943cb8796 0x14c60bf8530896f 0xba2449c27318dd)))) (q (q (q (w 0x2d7c17242e996be 0x2ca627e8b2885cb 0x2e9a5fcc61f17f1 0x18445474ba785b6) (w 0x287627c8a1c951f 0x2f8a5a2c6171689 0xc5c4b94be389ee 0x1196232869e92e7)) (q (w 0x1a5a34fc18114c9 0x2d7c2d6469796be 0x161e29785868b5b 0x303a2c4c52f0b11) (w 0xc7c49c4a658306 0x193e18f864e9273 0x24da546c52f1519 0x2d7c475493796be))) (q (q (w 0x293618a8a4c91d7 0x26ca5f7c62117dd 0x184c55549b38306 0x2bde2808af69557) (w 0x199237ccb5f0df1 0xc8c60546658a02 0x303e5c68c349817 0x2a2261ac60f1881)) (q (w 0xd145b64a898c3e 0x2db65af8ba8868b 0x302250ec6191439 0x184c32c4ba9863e) (w 0x13f627e8b528cb3 0x2932175cb5f05d5 0x18443ce4a4d8c36 0x2d4e18c8bee8f3b)))))) (q (q (q (q (q (w 0x2aaa4b4cb7b12d1 0xc8c57b44f789ee 0x13e627c8b549557 0x21ba57bc2111761) (w 0x15ec0c84b558aee 0x317c125877097df 0xbc45854c0983ca 0xc0c5e04c4185e6)) (q (w 0x31be505851e98bf 0x22c628d849d1161 0x24a4491892f0d99 0x1a5a274c4e909b6) (w 0x2d044b14697880e 0x2d066408c7e8d9b 0x31fe2a1801f15b1 0x2cea648c4a50acd))) (q (q (w 0x92c34b4a7594ea 0x1ae03583d68d2f 0x252259dc2610665 0x5cc4f74c938346) (w 0x152c4d38c8893df 0x319c63487a4934f 0xfc61fc83f09913 0xd3262ac13f18a9)) (q (w 0x213a495c3571256 0x149a64ac81d1866 0x39c09145278122 0x32661d48ac8992f) (w 0xf4187830d0019 0x2f6e0fd8bda9937 0x327641881750f51 0x20c264fc4e7097d)))) (q (q (q (w 0x2e0e41d88331706 0x4fc650c1750d59 0x32843e44ca398aa 0xd7e1b9835e9943) (w 0x1d6e18b875b12e5 0x20ea51cc0631471 0x94a652c83f1192 0x1f741a6425385a2)) (q (w 0x31dc10786b48fbb 0xd241e689be994f 0x32a645c83ef0682 0x10661a384190fb9) (w 0x24ea655c59111cd 0xde4094493b8c06 0x1041c3437586ea 0xfac1d840418ab2))) (q (q (w 0x1ecc27e87a886f3 0x328e0a18ca2995b 0x20c4657c5231709 0x32ce04b89889963) (w 0x32d63d881751071 0x2f143d58501109d 0x2b263558ac8978b 0x32de3d8850110a9)) (q (w 0x32e63da850110b1 0x32ee43484ff0f71 0x32f63d884ff10c1 0x32fe3dc850110b9) (w 0x330643284ff0f69 0x1e7e3f884ff0f3d 0x1eca3f8c05d07e9 0x24d2661c86309fe))))) (q (q (q (q (w 0x136c4ff844d0b3e 0x140442d459f8042 0x281c4ab8523198b 0x15dc2d7871d12da) (w 0x140442b49578c0e 0x33143db4cc78f66 0x1d242208ad4998b 0x16bc1c4871d0976)) (q (w 0x181c2a585d712ae 0x255e6628cc70aee 0x1eda5b2c1a316c9 0x22fa664c86709fe) (w 0x2e54291896f158e 0x1c8245fc88110f2 0x21e44428b950aee 0x1f72390c54b0c0e))) (q (q (w 0x278a3eec493092e 0x1c324eac02113aa 0x1cd2396c72d0a6a 0xf5439ac8e90a6a) (w 0xf566548357137e 0x278e29a85370b75 0x12ea563c4510e51 0x2a8a5cac9ff075e)) (q (w 0x146c665c9c107a2 0x1e842808806999b 0x110439684ba8a03 0x17cc397874915aa) (w 0x181c2148cbf0bae 0x32dc4e084970902 0x145c24c8baf0592 0x331466385010042)))) (q (q (q (w 0x294e52989fe8a03 0x8449a8a330b3d 0x32e453e896e8b3f 0x145c280848108ea) (w 0x14066638cc50042 0x255c22689e71971 0x8428083f914a6 0x11d455f4501996e)) (q (w 0x844abc9c11546 0x11344f3859e9467 0x32fc519851714a6 0x140665b80210a02) (w 0x146c4e0847512bd 0x14060108cb70a02 0x2e7a2cfc72110f9 0x1c8601089d513c6))) (q (q (w 0x2e7c43e88bf1109 0xfba442c0210902 0x221445fc4bb08e6 0x22fa390c5010e42) (w 0x843908933173e 0x11cc46647218a02 0x145c280872113e2 0x299c2cf44738042)) (q (w 0x8424089c10a66 0xfe421184170a36 0x1406010850108e6 0x11cc28089331999) (w 0x13fc40444738042 0xe7c4e045018f42 0x125c51389be8b3f 0x167c5c54721913e)))))))))) (q (q (q (w 0x207c27f87a2910b 0x32f44e0802089ff 0x8245fc4170a36 0x2f1401088bf0a3a) (w 0x22fe4ee847388e6 0xe241588acb07dd 0x25b43a48a070b9e 0x181c2fd873f0e06)) (q (w 0xf52158c5770a46 0x2f1423980210846 0x24a21eac8bf197a 0x108c1ea8ca906ae) (w 0x32f45e284730042 0xac439843d5917e 0x131430385d70406 0x22fc2808bc508e6))) (w 0x2b18a96 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,1835103),(26,95663820357678),(29,7969898747490334834823),(32,4888595568657767060404891605606545),(42,792727552393306248),(47,71032804635591001771688075),(53,71334740861516989502693515),(80,113261375783055),(81,10551947470165694996494),(85,109415461452963107158966287),(86,673497714993779046120530518030),(88,1053947873034969143),(100,282270278373146871828672757766),(104,138546317778974),(117,64383048328715367900954771),(118,113809184702497),(124,1012654900665982928595003260938),(128,14351864145614343323654),(129,14462490561363849658374),(134,563013732344250430),(136,8043753310218397859986),(158,222849156487367540645478612998),(176,1414193508872806426),(195,8412526042313250930856),(196,94018043199622),(197,98416425255046),(198,124804368777350),(200,14905419600110310195234),(201,99515601338502),(203,109411771653779054783848495),(205,3416427),(208,123323641982917586045755399),(211,247607957051772773401360482314),(217,10846928735012546469894),(218,792729753027199111),(219,139104060407989),(220,11275657350),(221,11678310534),(245,10994520702001000833034),(246,2150183021712667094620374800023562),(247,10994736881380184383498),(255,8707921672960638042284),(256,1053944579064430763),(257,14020088509202183315548),(258,1053944578930204810),(262,1026919682966642856),(266,9298240006267967250602),(272,423372453121941519),(289,7121204400513036157064),(297,96718788228421267012976657),(328,11289668611578937106450),(329,11289920815357093109778),(331,12483723443),(332,12081062034),(337,15532680958410100195348),(343,1139543212648267957),(344,7674408547846097559647),(362,16617053857906804222971016431100248089),(363,2028399433919380983149711151349784),(370,172627285393450),(371,2176968032516785356826),(372,172627285327898),(373,94904624852840169098043423),(392,76170444067907465326575764),(393,4612109392530448465962),(397,837768498281513023),(398,12322934001327489499150),(415,14794739153262386675778),(418,132506252288153),(426,1468216364308684806),(428,1085481323139809415),(431,114912791158918),(439,35062686128492424460894240),(442,7416487435122425118868),(444,8043721780623295242378),(446,132506990485680),(453,102815746965650),(455,11745468558),(459,12175256455500821782538),(460,12175328513094859710474),(461,12175328519691929477130),(480,196825936887906),(485,128657693171867),(490,16175153247),(504,932356183070220359),(524,9335137994165448188104),(532,139104395952333),(533,1026944424327389329),(542,1080987069898670224),(543,932325396946477086),(548,1522266157712302098),(549,1522279351851835410),(562,8855450582408893153424),(565,995412625906122888),(566,9335137998015148269772),(568,2596428233036211820100495746727968),(569,1802335),(595,96218677321870),(601,1026942225639629000),(602,309514329630138465305336471574),(603,1080969473349263407),(623,3481963),(628,76473192193796216301674700),(635,563013731606028350),(636,555396320233978627924627152200630601793546),(637,153824247165813226898073070772647151149090),(638,12765628834750780792858),(639,119859250454586),(640,14630510646),(644,8634058125577939419337),(645,972861642084868232),(658,15637995687),(659,1058460275534078091),(664,1819518574713471015),(668,2007252),(669,124524082079557739037982752),(682,309519165997612314212440637474),(683,123615100291544634567647238),(685,16108036264),(686,15638003880),(693,130305953980587),(704,1067478470241165512),(707,277331515939561726010775109666),(708,307042076882487431396084695084),(709,13429788193594314162220),(713,1139539913106686157),(714,1139539913509036205),(715,1657395039200477232),(719,8670996659068152176843),(720,1135037413930541228),(721,1135039063399170220),(726,28413151371721600143802394),(744,1878064824006098994),(750,13651153627726985224245),(754,1053944579265749130),(755,123709823779017),(774,233105055793214),(785,37783212016548400826384464),(786,936862533691826311),(787,14499438098204019736582),(788,1693417238075727897),(789,14647012050793696149510),(790,14315123789751604543522),(791,1085492868750647441),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,9298244509316563935374),(796,1085492868750647503),(797,3481969),(798,38689205319407381120532512),(799,3547451),(800,4722848419710780194863),(801,1058459725644046478),(807,4169387534761150767136),(808,8892375592454631850127),(810,3514649),(811,3547417),(812,1711436585662947419),(813,3383583),(814,28411933665912711857487886),(815,2547999),(817,3514655),(818,38688541092472550863355921),(819,14499591230488700059682),(820,8744815151213861757070),(821,15385107005820423782420),(822,14499591248083033849922),(823,990912328437547147),(824,3186983),(826,3186987),(828,196819158491177),(830,208915598827612),(832,9298217484421070184602),(833,166584602312766),(834,3547439),(836,3186995),(839,3350835),(840,237503102304318),(841,9335110972568891982024),(842,8634062628074497925258),(843,309519165923708230582120095758),(844,3416435),(846,3547447),(847,247605539200129040543652315146),(848,1612342547366469679),(849,3416379),(853,227),(854,80273610948638),(857,3088705),(858,1139543212648317098),(859,3547457),(860,3219787),(861,2028448957264014187361744988487686),(862,14647165200672710262850),(863,3285329),(864,3318109),(865,14942313105852063088706),(866,15052993570294320398402),(867,80273610948722),(869,91277847263391892178780174),(870,9298244509314483323048),(871,262473514573395310948597170186),(872,1080944184179867760),(875,3481935),(876,3514703),(878,1053941280395296874),(879,3187027),(884,3383643),(885,3416411),(886,3514715),(887,307039356319764441765379637314),(888,86441775180659589822799886),(889,4612122917624927993888),(891,3121505),(892,576512433309696026),(893,1666400589322010674),(894,37782510941179012079419423),(896,16616688727487078253592262427055153162),(899,3449191),(900,102266259095598),(901,1630433364417462346),(902,9298244509318241714379),(903,132506722107441),(904,232749654376493142173167067150),(908,60487216347533177735584843610320429132),(909,114363102478407),(911,309520375071023889232731373602),(912,72846451628440476129558735),(913,113647292049881669286297696),(914,842226462874099766),(915,11142112673937190371342),(916,990912328639144083),(917,129207784136843),(918,9298244509316631060680),(921,12986944725439260139551),(922,9298244509316631068872),(925,12987016787981905813536),(926,1026919683100868776),(928,38690238436163497690366014),(929,31737402160198258094604322),(931,37783101264017017608462398),(933,1855553423610380396),(934,230906032537662),(935,8633918497494601515146),(936,235304079048766),(937,1053958323832209555),(941,38689094508318756245340177),(942,1062978718233125003),(958,810742502202212376),(974,37783101309054662612598832),(975,119858445148206),(979,1135020363647705166),(989,1058448728716075162),(990,1058460275534569670),(992,80273610948662),(994,837749804301860922),(996,864771402066083904),(998,927840490828922958),(1001,8412728729038447321295),(1004,1058448728514478119),(1006,9335137994166656245968),(1008,4612122917623182917657),(1010,1135006073687965820),(1011,11806479192865823432736),(1012,117269494144196338226946082),(1013,122407096840658888262115334),(1015,125359426871496),(1016,936862535571259531),(1018,13429788193594314203180),(1019,122105197422654854925770786),(1020,1058459725644292241),(1021,102816485294234),(1023,8892398110452433166478),(1085,594245071879327059109264850984),(1090,8670996659068152185039),(1097,869293696008462448),(1098,12322934001327489499206),(1099,24025825315),(1100,125359158403281),(1101,113813011112078),(1102,91276186993368266130579473),(1103,1085491220020134095),(1104,4722789856972907085856),(1105,132505044336841),(1106,932357836364963985),(1107,3449209),(1108,8264979067335235330075),(1109,125358889861273),(1110,3023151),(1111,10551974489564368805902),(1112,1085492869623152793),(1113,227057741840446),(1114,576512433309761562),(1115,4722888952109372784696),(1116,8634058125577939419334),(1117,38689205319407381657403424),(1118,38689205319405182097276960),(1119,1794143),(1120,3383611),(1121,1080943081916342302),(1122,936828446481719311),(1123,3481959),(1124,38689869460741928660746278),(1125,522479685490901054),(1127,1026940026280878283),(1128,4722875441309953802288),(1129,1026937277300465809),(1130,8560226104488653357120),(1131,3547423),(1132,1058448728514674830),(1133,11142112673937257521194),(1134,264946673867810079443064709137),(1135,114363101986887),(1136,1711498159119638644),(1137,106389641527148872540037137),(1138,12885426239),(1139,132506990272685),(1140,9298244509318241714380),(1141,11142887295272188502030),(1142,109412398870107956040917039),(1143,123158188392481),(1144,111225898279984445247660080),(1145,8356632560473286184472718092927008),(1146,1396151622304153638),(1147,8412710712440176369806),(1148,8892357580805170086086),(1149,10551947470165694996502),(1150,2629947),(1151,1139543212648366288),(1152,125359426855066),(1153,1139543212648317130),(1154,8322023482),(1155,14315123807345938333762),(1156,132506252411087),(1157,11806492703664504176672),(1158,8322023454),(1159,3514721),(1160,132506252411081),(1161,3449143),(1162,1523775),(1163,1711436585461702748),(1164,316941969902793790644325449754),(1165,98967590600758),(1166,1134987379708313724),(1167,1008886590141939808),(1168,111230473072524620821037086),(1169,1139536065151566031),(1170,15101296793),(1171,1139536065151492249),(1172,1139536065151606984),(1173,76472970792327787375550618),(1174,3481903),(1175,1026944424327389391),(1176,2629943),(1177,16980418780),(1178,139104060408020),(1179,4722789853673566847002),(1180,4722789851474409414670),(1181,9335137994166387826864),(1182,3416445),(1183,123158187999289),(1184,1572927),(1185,1058448728581857446),(1186,1062978718233223343),(1187,114363102093451),(1188,8633913992245169733770),(1189,114363102470286),(1190,15033958529),(1191,792729753027223687),(1192,990912328639307915),(1193,196820165247014),(1194,128650578780190),(1195,9335079445721897459929),(1196,1053965465825337440),(1197,1026944424931451080),(1198,1026942225639637192),(1200,842269899086766219),(1201,132506990280872),(1202,38689094494794762149871630),(1203,16107962497),(1204,1085489020795486384),(1205,1135039063399211180),(1207,4612203994514123849802),(1208,12886417576),(1209,96718788228417968880746513),(1210,118760544583763),(1211,118757322809415),(1212,3449203),(1213,132502963200105),(1214,8634058125023820988551),(1215,8634058125027579117706),(1216,115462009700441),(1217,76171219020309195453202601),(1218,8707908161061572706400),(1219,1058466322848465038),(1220,1085463728873414798),(1221,11437260579666835922966),(1222,8634062630277010899082),(1223,986402131404865678),(1224,123153691877472),(1225,119852807610407),(1226,1026944424864325839),(1227,114363102478537),(1228,1657395039200706640),(1229,113813010628743),(1230,1058448728581857422),(1231,125359158419656),(1232,8264979077780931534899),(1233,13355924648406880313355),(1234,7969822199492084179094),(1235,7464550728467797449364106854015024),(1236,65289669010057027776749704),(1237,4722834908913844338744),(1238,113812742193233),(1239,1135037413930401964),(1240,76472970792326687863947406),(1241,2028404386284037923462673126735878),(1242,2028404384168011861222355525255174),(1243,2170465435547780508135207559380998),(1244,13872528067409711112248),(1245,869297543829471378),(1246,1139544862318485724),(1247,1085497267870892232),(1248,125359426838732),(1249,105556941922334),(1250,12953387062),(1251,13651108582383788974135),(1252,13651108586233153658962),(1253,9335079442422691348680),(1254,120410080764051),(1255,131957099675753),(1256,8412661165696778182803),(1257,125359426765004),(1259,51513710587401913503921931202173648918),(1260,120960977617083),(1261,1053947873639292992),(1263,1914089222441615402),(1264,138554573168849),(1265,16175112400),(1266,12953493680),(1267,1085492869623087313),(1268,15101264077),(1269,12953518253),(1270,9298240006267967611082),(1271,106389641527148872540086289),(1272,1058466322915647686),(1273,783705503623798799),(1274,120410617782426),(1275,123709823754385),(1276,4612203984067488104504),(1277,1612342548104814662),(1278,4612122917624525439038),(1279,8634067138824709456076),(1280,15772237994),(1281,7505387856700126030729720984199195),(1282,1085497268139204777),(1283,13356005721448725102666),(1284,12765709902292852490266),(1285,1026944424662892697),(1286,132505111232617),(1287,76171219020335037466517712),(1288,96218677100678),(1289,15101264085),(1290,262466865186225991416331452422),(1291,896312544523829383),(1292,13577312604388730871887),(1293,7453250302387439124619),(1294,1585320400450560032),(1295,228707009282110),(1296,120960977551507),(1297,15101173905),(1298,1062978719844114637),(1300,38689094494807957900247062),(1301,1058466322915647623),(1302,12953452601),(1303,128106058088617),(1304,71032730812578761746538634),(1306,196820165476422),(1307,12765561280205473407007),(1308,114363102224523),(1309,61147003104703472063191119724500549698),(1310,123709823770769),(1311,53330676465697),(1312,106114684625049),(1313,106114214731921),(1314,9003002018649834406041),(1315,8707921672962785788108),(1316,1630361895557636173),(1317,86441110967250403264249873),(1318,423374102792110112),(1319,15637733510),(1320,120960976576539),(1322,38689094494794762149904406),(1323,53329938096153),(1324,869296444452053046),(1325,4722789856972907151392),(1326,12952477745),(1327,1085496717980852429),(1328,911194901644447085988177117259),(1329,4612109392530448449568),(1330,247607957310063223079140941863),(1331,76171182131347190535807180),(1332,792729753094414482),(1333,7383693401798483610300883088785451),(1334,96218677100583),(1335,38689906390261073732845630),(1336,14020102025497214132281),(1337,132506453811420),(1338,63140865388220204789723465664258441250),(1339,114363102011527),(1340,37783101309060161110409278),(1341,111225787599529900205940815),(1343,9335079442422691332250),(1344,8892357585753039544520),(1345,102816082509963),(1346,34458075586179676921987090),(1347,38689574245281106435366974),(1348,517282369375238866231122870084985850150946),(1349,995414277253963912),(1350,307042983687456028022492430370),(1351,13577366650333038387277),(1352,196828218310694),(1353,9298140877039728304144),(1354,139103523545288),(1355,8412701700842472407194),(1356,8633913992244431536262),(1357,139104060408019),(1358,14020102025498824892461),(1359,120960977158219),(1360,1582191371073917348503010435743750),(1361,139104060408025),(1362,564555066033151200969620537478),(1363,13873608931871713525801),(1364,1693423836421038136),(1365,4722722293080878473238),(1366,563013181648896062),(1367,132502963167313),(1368,1062978719307120844),(1369,132505110683753),(1370,972878684850667667),(1371,123616834470152191827386402),(1372,111838108835827811588194388),(1373,1085496717980950733),(1374,125357278953611),(1376,132504104665233),(1377,1135039063399309484),(1378,122406174359336165880971270),(1379,120960977428627),(1380,1058456975590146186),(1382,932325396946477102),(1383,1026941125121343642),(1384,8412701699742960402574),(1385,1058470171944542378),(1387,8855274904080005603375),(1388,30226244894692669781499910),(1389,38689094494803559316799526),(1390,11437499272096421175334),(1391,29922832695026112912244742),(1392,1135039063265132714),(1393,1080926589241925649),(1394,139102919409818),(1395,1414162722278776874),(1396,1026944424931369167),(1397,1026944424931426511),(1398,1666395641519890482),(1399,129207784546474),(1400,113259361722383),(1401,111225898279992691517685777),(1402,516143),(1403,1067478468093370536),(1404,123151745146919),(1405,837768498281513018),(1406,1085496717980590253),(1407,554660008826812758685718421535),(1408,13577366650333306880080),(1409,1612351895698735142),(1410,927847080649941007),(1411,163425616307353245215308726278),(1412,797233348962942992),(1413,98967590600818),(1414,8412584591307564245127),(1415,132506923172013),(1416,96768768688296),(1417,842269899086995624),(1418,63),(1419,8670996655768945770638),(1420,98967590600734),(1421,864790096045736000),(1422,9298244509318241452204),(1423,101716571013289),(1424,1080977169931051089),(1425,130305752514731),(1426,8892375604000980631728),(1427,1139543212648366256),(1428,12322906976431257542726),(1429,123156980039743),(1430,8412584595155854942355),(1431,1058470170803527855),(1432,68915893003521161801621674),(1433,1531967),(1434,15101296729),(1435,788210208870621214),(1436,96768768532615),(1437,106115221545129),(1438,120960977551499),(1439,129207382007947),(1440,76171181649389453847281720),(1441,1053944579802652841),(1442,202317723697200),(1443,1085466478122246174),(1444,7969898747490334834833),(1445,38689574240771459292577806),(1446,8892357587952868196564),(1447,1878060425422848042),(1448,981843547941068830),(1449,53330676482079),(1450,8634085101539662078048),(1451,13355929156955920621615),(1452,1135026959375114270),(1453,1058466322915647630),(1454,16913268865),(1455,516155),(1456,83569393999902),(1457,1080981022584717456),(1458,96768768434215),(1459,941344690761965702),(1460,12953387038),(1461,972878685924434055),(1462,11437499272096421175318),(1463,1085473625149415454),(1464,128104850071694),(1465,1085473625149415478),(1466,869293696008462390),(1467,113253321924623),(1468,96768767614991),(1469,16175112368),(1470,8265069165717538734161),(1471,9298240006267967209642),(1472,8412584591307564245134),(1473,7018293144695921616952871096942618),(1474,13355924648408021327914),(1475,117111814414470),(1476,8117540284313809715264),(1478,516126),(1479,8597119600882410184846),(1480,8412584595155787833512),(1481,125359426871513),(1482,8117553796213143863435),(1483,1135006073687965813),(1484,124806650757288),(1485,927820695726858321),(1486,138554572185712),(1487,8412728727938801459403),(1488,15637733519),(1489,111225787599529898527817745),(1490,1080943078694838302),(1491,1013428676367556761),(1492,1396146124410445865),(1493,10201063448),(1494,121506236194840),(1496,1026919682631098536),(1497,113254932537383),(1498,8265123242997524987979),(1499,96768768655403),(1500,96768767647783),(1501,927820695726317583),(1502,1053944571010342955),(1503,3579091739247529934880),(1504,1008905284121591904),(1505,3579091737048506679328),(1506,14631419999),(1507,1008885483583037465),(1508,869289297357963280),(1509,1085495067438227601),(1510,1909594969065898043),(1511,96718788444595699803611168),(1512,94018513068170),(1513,8265069139324829949967),(1514,9335137998013805895825),(1515,122408351372412926619615298),(1516,123315045737123898500644930),(1517,1058470171944280203),(1518,15089887043596923011106),(1519,8670956117324985655441),(1520,37783101309056862575353898),(1521,106390084321065885076029457),(1522,932341891634380939),(1523,1058466873409659027),(1524,2535581007852144952641132486262818),(1525,30226724559579281910980614),(1526,117570471193471488694116358),(1527,1000289707918863523600560095266),(1528,1085496716705767594),(1529,123709555335313),(1530,125359426830481),(1531,125359426314385),(1532,13577312602188029632529),(1533,117570471175457090184601610),(1534,8412728726838752960665),(1535,227057741840443),(1536,1139543212648267893),(1537,1026944424863801489),(1538,9335137971074227364009),(1539,206715971575864),(1540,594281947880267333963476230187),(1541,6288294709540321106910483858055195),(1542,576512433309761578),(1543,576512433712267294),(1544,122406174417886809864421391),(1545,1139543212648169648),(1546,132506252443793),(1547,1085495068646301872),(1548,1139536065151566024),(1549,1085481871016599694),(1550,86441553765684210439553055),(1551,8892380107599735521449),(1552,623987673340987277690309951520),(1553,316941062728683098577054122001),(1554,788225053955334286),(1555,10201079865),(1556,105563317280823),(1557,4169387534761620529184),(1558,79169199742992),(1559,96719378807960052919820320),(1560,13466420430076284846086),(1561,316941063171404971189557518358),(1562,7464236253308889878523228207841314),(1563,316941969976580760890507526170),(1564,6494015106405159256204),(1565,837719562094108699),(1566,986405426718515340),(1567,1135030259252355168),(1568,106115422814322),(1569,936828446616674440),(1570,4722884448507799199770),(1571,9298240005716868702286),(1572,113254932684857),(1573,972894629849669782),(1574,1080962878159519856),(1575,1135039612953886896),(1576,9298212975316300472413),(1577,37783212016547851070570576),(1578,864793943195304000),(1579,1049464069583937707),(1580,13208386729564038422575),(1581,113647882318670430227349560),(1582,6862837367096501084191),(1583,1008912430947172448),(1584,86447494099196842124509198),(1585,927843781712404495),(1586,8855364976073895190575),(1587,864774697848676383),(1588,83569393803297),(1589,1139516270385102912),(1590,810742502202146832),(1591,1026944424058912921),(1592,83572548182049),(1593,6125881977415719326687508350492710),(1594,106114416181362),(1595,76473450479738993033724076),(1596,316946805790553200696800821280),(1597,47524322875161557932398246693529968662),(1598,927820695726727249),(1599,7261360159862230801419726171471943),(1600,4722875441310490673208),(1601,1053948427757748330),(1602,128655813836906),(1603,58337017233051122510602271),(1604,105563317608481),(1605,13651725653608265285682),(1606,316950433269073898224575283262),(1607,8670987639219748421766),(1608,109411771653780155100643355),(1609,8633913992243559088167),(1610,36225641522069693489464406637807919126),(1611,828746454143230088),(1612,71032730817082911062605962),(1613,9335079406134579306633),(1614,927847082864787489),(1615,139102919475354),(1616,7084207325725359611937),(1617,7084391982655930638369),(1618,579413971547689330574996520998),(1619,9335137998015013798062),(1620,8892384605701536342214),(1621,132506923163821),(1622,104580717400684026562592794),(1623,13355960682152842616874),(1624,896330855206393169521058250794),(1625,1085481321395208337),(1626,125906967076897),(1629,138553095848031),(1630,15369715807),(1632,131956025983071),(1633,128657491050591),(1636,14630666335),(1637,9335079445721897443537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ec49484ed0a11 0x2f1423980210562 0xac645f8cc3197a 0x13a465d85d718a5) (w 0x152c15883f9082e 0x8466183d51982 0x32f45e28473098a 0x2422158c8bf1992)) (q (w 0x2f140108a5f1382 0xf5645f86ab197a 0x24a44f684b30a3d 0x22fc65e84730042) (w 0x12cc24b851e8967 0xac41ea86ab0042 0x6b40fc879e8967 0x1a745b682bb09fe))) (q (q (w 0x2eb416485f10e72 0x11fc2b780f517a2 0x188c1d683e90aea 0x119c65d89ed0bae) (w 0xfe428a892f1246 0xf54660854b0966 0x181c66486ab0562 0x11cc26280210c16)) (q (w 0x22fc2808cbd178a 0xac603d86968043 0x11fa1eac28111e9 0x2fe440943e986b6) (w 0x146a233c8070ebe 0x13c428d44738fde 0x13a60fb8a108967 0x15b227fc58d148d)))) (q (q (q (w 0x84459450187a2 0x181e61488028a13 0x182e30b860f111d 0x30cc4b280790ed1) (w 0x188e0108c950042 0x12b601081390959 0x31c43c68bc70f59 0x1c0e6438bc08d2f)) (q (w 0x20ea398cc9d10a1 0x20ca3a4c86f02ea 0x2d7c195479f82ea 0x1e7e3cf87aa9167) (w 0x1fba3a4c7490f65 0x24f453848bf9222 0x8450f88bb16a6 0x6b4341822a919b))) (q (q (w 0x1e7c42f46838042 0x248e1e78a808f3f 0xaea4afca2f0b79 0x21c24b6c2c70352) (w 0x15dc0cb49d596aa 0x277616d8b3a832f 0x1eb2513c391140d 0x147a517c85f183a)) (q (w 0x5c43b34a338862 0x20f23b3c8310f52 0x8da529c6170c36 0x39c2854a7184d6) (w 0x29f62c6837c8a17 0x2afe3d484030f69 0x221a565c08f1941 0x18644374ad58c2e))))) (q (q (q (q (w 0x84170870903ca 0x183c30d88408e13 0x2d5618b8bce9677 0x200a5c5c0890d05) (w 0x2eb657a8b050d06 0x147a5d7c2650369 0x275443a4bc58932 0x2f1e0fb818893ab)) (q (w 0x204a5e7caf1044d 0x2e2c3da4bf9835a 0x28fc4054b8b9026 0x2d465a887b2947f) (w 0x59a0b1c02102c5 0x8428941678042 0x143e010850e8a27 0x5a20b2c02102c9))) (q (q (w 0x8447141698042 0x12be01084ae91c7 0x1442255c0210955 0x8428645118042) (w 0x12c601084b08a1b 0xf8a479c02111e5 0x841f243e38042 0xf8601083e087cb)) (q (w 0x25921f3c02107cd 0x8445d49658042 0x27e601089f89177 0x22da514c0211451) (w 0x8408648b78042 0x1a460108690821b 0x287a3a6c0210e99 0x843a84a1f8042)))) (q (q (q (w 0x1836010860c8ea3 0x295249bc021126d 0x845ff4a558042 0xd6010803497ff) (w 0x22f2531c02114c5 0x8418948bd8042 0x29e60108a788627 0x29ba464c0211191)) (q (w 0x841b74a6f8042 0x18f6010863c86df 0x1d02465c0211195 0x8455647418042) (w 0x22d601088b4955b 0x29322d6c0210b59 0x845e14a4d8042 0x2efe0108bbe9787))) (q (q (w 0x2f825e6c0211799 0x843204be18042 0x1e76010879c8c83 0x3032450c0211141) (w 0x8432e4c0d8042 0x2b6e0108ada8cbb 0x24e2607c021181d 0x8411049398042)) (q (w 0x30de0108c368443 0x308a37cc0210df1 0x843274c238042 0x1c4601087108c9f) (w 0x3112615c0211855 0x845a04c458042 0x314e0108c809683 0x31ea638c0211919)))))) (q (q (q (q (q (w 0x844d54c7b8042 0x1d6e010875a9357 0x2e0a640c0211949 0x8463c4b838042) (w 0x11c6010847098f3 0x30ca468c02111a1 0x844f74c338042 0x860108a5a93df)) (q (w 0x8d252dc6ed0ea1 0x59a5d0c2331742 0x19c0ac4c8d80f2 0x121424586c4992b) (w 0x122e4b4851e890b 0x115c5424c9d94e6 0x329604483e4950b 0x1442035c59d00d5))) (q (q (w 0x18ca65bc3fb0992 0x32c35d4cb981ee 0x2fc35d40cb88b2 0x1adc196446188c2) (w 0x45405f81629977 0x75c58540bf81ee 0x32fe0ba87b6997b 0xc0c0a682431615)) (q (w 0x9cc63a414d860e 0x9b641f826d0487 0x9b4059803d1579 0x20fc440806700b2) (w 0x2c2a136c7750f2e 0x1d1c42d4cc185b2 0x330616d8cc08e8f 0x1b1c01380230299)))) (q (q (q (w 0x1dd441f80d504da 0x53608286c68047 0x30e2136c067020e 0xc1c1818b0b04e6) (w 0x2264096426d84da 0x137c0cb4c3982b2 0x13045e6888910ce 0x25ac3fe885b0ae2)) (q (w 0x24402d805d111a 0x554363862f011e 0x2ec61c80cf01e6 0x33e44880271102) (w 0xf406780530299 0x20ac181830b1616 0x90c660802705ea 0x1dd4011826d060e))) (q (q (w 0x1edc0b781730f2e 0x219a011ccbf107e 0x2a5c446841b0e8e 0x233c3178891069a) (w 0xc2c5af848106f6 0xf4415812b0176 0x3c4585827305ea 0xc1c660888101e6)) (q (w 0x48c01e8c74819f 0xc1c66080cf029b 0x33c0a8814c819f 0x5cc3ba83071982) (w 0x8c65f883f0f6e 0x52c660814c819f 0x49444c80ba829b 0x1dd4183814c832f))))) (q (q (q (q (w 0x8c65f883f02e6 0xc1c6604023819e 0x8e01187b6819f 0x8c3cb816f0f6d) (w 0x5360ab80ba8047 0x5a40abc8d70d21 0x288c4e08bf48487 0x21cc1bdc88104db)) (q (w 0x1eda4b5c0230e8f 0x1e5c4b5877502d6 0x288e4408a7292d7 0x2a5e5af8b331055) (w 0x1be43428a650451 0x21fc5dd8691116a 0x1fbc28e4a65909a 0x21cc1a28c759102))) (q (q (w 0x11ca65fc96b0046 0xd1465f89e7093a 0x25ac01188731102 0x25ac24c8ba6997f) (w 0x49a661c02310e6 0x2c2c1568cc58932 0x21cc19982131986 0x25ac067896b0046)) (q (w 0x331e067896a9987 0xf4c61c812f14c9 0x13bc40a851d082e 0x1844505811d0ffa) (w 0x2d7c5d3826103a2 0xc2c4158b0b1122 0x84c5fb82f50606 0x330c66383330476)))) (q (q (q (w 0x25ac01188731102 0x2a2208eccbf111a 0x1a4428486b70e7e 0x310a4b5c61516be) (w 0x22045fb4a658122 0x2052011c02310e6 0x30e641f8a89858a 0x1bc0ac81210175)) (q (w 0x1dd40b887b69887 0x8e08e883f0046 0x8c3cb816d0f6d 0x129a011c11d107e) (w 0xc5c615411d83f2 0x32fe0f289369857 0x22721bcc3c906f1 0x1e1244ecaf50496))) (q (q (w 0x3644c64cc382d6 0x175c4204cc78292 0x15bc2c88ae09993 0x333609c89048b23) (w 0x162a10bc2170175 0x1c5524c319862 0x186c58d4aa58016 0x7a40f08c30999f)) (q (w 0x334610482e89863 0x2532303cc270c0d 0x6746674c279382 0x10a2667c19f0332) (w 0x333c61384ed89da 0x309e529894d1676 0x333c488c9111831 0x2cec6138a53129a))))))) (q (q (q (q (q (q (w 0x14ee284853a929b 0x2002529c07702c9 0x2052475c8eb1272 0x15142a081ad0a46) (w 0x15b41e48a469677 0x173c4bc874c9833 0x333e31d860c984f 0x291a669c029013d)) (q (w 0x31244184cd58682 0x14ec31d88f09893 0x7cc61248f18c1a 0x17462e88a1e984b) (w 0xcca66bc4270b7d 0x2cc60fc82691662 0x2e266cc3a90985 0x2e4266dc093006e))) (q (q (w 0x277c3064b919482 0xd143f788b093bf 0x3376265850e9163 0x2ea66fc0270249) (w 0x562670c06f085a 0x137c3064ce381ce 0x1844284874a99cb 0x1a744eb474b8aee)) (q (w 0x37414c49d78d0a 0x339e20985108533 0x24a4674c49f1465 0x172c2584ceb9806) (w 0x33be36c875099db 0x200a4efc39113bd 0xe44258446788ce 0x33ce4e0889e99e3)))) (q (q (q (w 0x33d65af8b331001 0x8a41158c0915ad 0x33de0ed85709813 0x12400b81e11369) (w 0x198c52a816505d2 0x2d7c50f86a30ea2 0x107c11783f4936b 0x59267cc35714fa)) (q (w 0x6540dc4cfb82ae 0x27020dcc2051292 0x33da488c91109da 0x163449a4cf78712) (w 0x33fe2eb874099fb 0x2512680c42f12b5 0x250450f49458b1a 0x33942b44d03929a))) (q (q (w 0x3416162881899cb 0x2fca683c6850d21 0x319c41a4d098932 0x342e1e3858698cf) (w 0x34364a6830916b9 0x2612687c1db0625 0x31642a4854b0432 0x2cac30688c71016)) (q (w 0x21bc1098d0d0fe6 0x83c10981951622 0x166c4b1420f90e6 0xa2c49b459b832a) (w 0x261612482248fe7 0x24c65b689311165 0xcaa595c20b1a15 0x342e192894d0382))))) (q (q (q (q (w 0x17a190c3211719 0x1aac395405f8752 0x5243a9898c9a1b 0x9d458547538012) (w 0x3ec6194d1184de 0x284c21b4d1396be 0x304c0e988fe886f 0x345e11c80349a2b)) (q (w 0x205268cc4f10a39 0x3ec4044d1b8586 0x49c1c1895c9a3b 0x1741bc43838246) (w 0x257604483e686f3 0x304c2168cd7148d 0x22644b4442d8b1a 0x1cf612f873c92d3))) (q (q (w 0x2f3a613c523184d 0x319a5e7c941096e 0x1e343d68c6782da 0xc5c4724d1f9912) (w 0x348e4a687511a43 0x1eb22b8c3a70ae1 0x50c64a4d2596b2 0x32d44364c9591de)) (q (w 0x2c845be88709a4f 0x2df60fc856e9643 0x2d3e50f8523169d 0x322a051c1570145) (w 0x1d3431d8979134e 0x186441041578c1a 0xc8412147098e12 0xfdc1e483f48487)))) (q (q (q (w 0x313630b8c4c9a53 0x2242695c60f0fc9 0x25c1fa4d2d8c1e 0x34c61788d2a9a5f) (w 0x20fa699c42313c5 0x309e4a6883b184e 0x10a2592cc1f1649 0x113453f44e389c6)) (q (w 0x255c28d4c1f8686 0x2bde29b8af692af 0x22ca633c10b18cd 0x187c5aa48b38c2a) (w 0x236e18f88da8c3f 0x33725aac61d19cd 0x25445ca4cdd8c26 0x2e560048cc692a3))) (q (q (w 0x94a4c2c3171309 0x2dec4b442538c36 0x331e17b8d3092d3 0x283a1a5c34b183d) (w 0x278c4df4a0f93c6 0xc8e1918c7a937f 0x30ca60fc8e51901 0x108c3904c3396be)) (q (w 0x248e1a089228e43 0x24c20f6c18103d9 0x184463846158c2a 0x234630b88d08c23) (w 0x32a020c3430081 0xc5c61740cb8672 0x10de1a18436862f 0x11c2498c8e5184d)))))) (q (q (q (q (q (w 0x60461844718c42 0x188631088cc984f 0x2d02466c619134d 0xc6465d49a78c16) (w 0x186e30d80209683 0xcb20abc61902ad 0x2532617c325129a 0x185c6294c31998e)) (q (w 0x307e4a68c1e98a7 0x248a341c31f0d05 0x183c67f49238692 0x31e630e8c7898e3) (w 0x10da020c4330081 0x14546654433868e 0x14564a68bac886f 0x18822c8c1f90b21))) (q (q (w 0x2bd45c543198632 0xb6c16c80068c43 0x270e4e187a095eb 0xfca5c5c8d314ed) (w 0x258a2c0c89b0b02 0x183c434489b8422 0x31b403c8b18975b 0x3206307882c98f7)) (q (w 0x8d265dc6171051 0x315c2dd4cc7842a 0x2bbc2c78c190b7e 0x1eb43f087b89833) (w 0x1e2a3f0c7790f56 0x3ec514478b9a3a 0x315e3d6878d0592 0x2072665c2c9116d)))) (q (q (q (w 0x213e3d4884f0272 0x202a673c13919e1 0x7cc5884c5798ae 0x33c602e83b683e7) (w 0x33fe0028009013d 0x347658a8d250c79 0x1c8a698c4cb0c21 0x1c8e4b388710a96)) (q (w 0x20f2682cd051001 0x13fa69ac813058a 0x243c3a84c199832 0x34e616288b29a6f) (w 0x34ee3da82570ead 0x142a69ec105192d 0x34743d64d3f9156 0x206403c80a29a3b))) (q (q (w 0x253441988310ec6 0x2f4c3d64d418f4a 0x34de4a68d3697a7 0x1cf26a1c10501bd) (w 0x28843e4473d84ca 0xea45ad8b3f0056 0x1314265883313e2 0x76c03886829a8b)) (q (w 0x2cbc2b98581006a 0x16061cf83470ada 0x2bde2b68af70ae5 0x121c24782cf05a9) (w 0xb561a78544859f 0x23944a68b4f107d 0x123e2f389be890f 0x345a5a7c9e31161))))) (q (q (q (q (w 0x20c268bc1a3035a 0x20a26a3c83d0806 0xffc5ec4d498806 0x228a6a5c50f0a26) (w 0x1fc61ab86390fe2 0x22826a6c4c51559 0x290458c4d3b9a76 0x1ec43f74d4f96de)) (q (w 0x25342cb883c9aa3 0x296e52d84fc9aa7 0x2c026aac39107c5 0xaac0924b018aee) (w 0x31ec3e642ab8256 0x355e0f286f88f9b 0x356640181710ebd 0x356e41981710ed1))) (q (q (w 0x1e9261dcc3b1011 0x25064a0894d1a76 0x1c6263fcc7f0a81 0x1c5c2a584490996) (w 0x1b0c63f80cd0dbe 0x1c1c52485cf120e 0x287c3a6819b0d32 0x186458a852314de)) (q (w 0x1d8c25b8ba28dbf 0x11042554719907a 0xeec1e285629747 0x7140df85428777) (w 0xf162918826838b 0x236a69dc5231021 0x1f6440c4d5d83ca 0x23ec15d87d980e2)))) (q (q (q (w 0x239446b869d115e 0x181c472894d0d22 0x200c07d850318ce 0x11c09e4d5f8f0a) (w 0x2fc15d8b6d0032 0x195c34e88af02c6 0x175c2f9873911ae 0x144c1fc88ff1082)) (q (w 0x1f1c41788e5129a 0x3ec2818c67091a 0xaec5b687d8817f 0x239446b869d115e) (w 0x288456645f381f6 0x238c1d48b5b0ec6 0x152405f883d1a8e 0x143c2fa83f9098a))) (q (q (w 0x17cc37f87390a26 0x253410d8d5f1066 0x319c3038803091a 0x1a4205fc7850a06) (w 0x11822f9c8e5129a 0x6403e873986da 0x58c08b81150576 0x235c32b869d115e)) (q (w 0x144c28783c30be6 0x20bc41b88e5129a 0x140c633848d0f8e 0x2fc01a8d3701f6) (w 0x181c401878511ca 0x41408387c8817f 0x19ee33d81ee8be7 0x81c09b87eb0272)))))))) (q (q (q (q (q (q (q (w 0x1f6634189390486 0x13fa471cce912b5 0x1aea47fc58d144a 0x110c5c2804d06a6) (w 0xf9c1dd8363088e 0x3554543852309fa 0x183426f86d70722 0x1e9235dc7510dda)) (q (w 0xd144ad4a25826e 0x51c1c5434594e6 0x79441988190ea6 0xe242b9883b0722) (w 0x253434181db0d56 0x23523a9c8310436 0x20d246ac5490a96 0xfe441c8d4713a6))) (q (q (w 0x12042828b88959b 0x31c42eb84c50bde 0x15d456686b51082 0x316441d856f15de) (w 0x1d4c1f183f911aa 0x76c11d883f0d56 0x1b5c41886831272 0x1424397860d118e)) (q (w 0x20d23a9c94d11ca 0x31c42628d450e42 0x1c8641c88e5107e 0x2b362128423096d) (w 0x76c03886831005 0x2e264a6857307ee 0x1b7c00e85e90575 0x6b462c836715b2)))) (q (q (q (w 0x20dc41d8803107e 0x183446383d9105e 0x132426386910d3a 0x23943a8890f0a1a) (w 0x1b7e41a83f9129a 0x28ec41e8301194d 0x21041fc882f106e 0x22ac6254c678abe)) (q (w 0x26ac15f86070be6 0x319c1b08551069a 0x1aac5c4839f075a 0x18ec10d88390dbe) (w 0x143426384cb0c1a 0x1d444878acd106a 0xd3c1fc894d11ca 0x20d447788bc8a1b))) (q (q (w 0x14346a98423084e 0x2534306863b07f2 0x2894562450d91ca 0xaf42588191003a) (w 0x171c2e285db058e 0x23542a185ef1356 0x1a0c49c82070476 0xfbc1fa838900e2)) (q (w 0x1f1c41788370a1a 0x200c0d6883f069e 0x1d44376860d118e 0x1a4434e85090e5e) (w 0x20ea163c8e5129a 0x49c4db88ab0b02 0x3fc15f86070582 0x34c5d482bd056e))))) (q (q (q (q (w 0x2405e827d0316 0xe2c177800501a7 0x1a44341869d03b6 0x20dc41c88e5129a) (w 0x200c0d686ab105e 0xaf2286c0710f4a 0x78c56e8ba90e02 0x1a0c49c869d040e)) (q (w 0x253440c828b0d22 0x1f1c417883711ca 0x1d4a2c0c1ad107e 0x1e9403885810a1a) (w 0x1d4c401450d9006 0x2b345a745c580e2 0x171e04a88ef096e 0x328c04e8d091069))) (q (q (w 0x3ec0b287850b8e 0x1d4449c82430cc6 0x143409780590b8a 0x23944a680710b02) (w 0x1663d2821b1006 0x4bc62a8c451031 0x27641f894d1006 0x2ab2286c1391889)) (q (w 0x342441a89050996 0x1dc3b180fb0f0a 0x200c41f88330a1a 0x24122e2c94d11ca) (w 0x121c213883b0e42 0x64411f820b107a 0xa04146821f1822 0x171415e896d13ae)))) (q (q (q (w 0x1dc3b1850d1032 0x6b43e3882f106e 0x20cc348869d1006 0x121e41f894d11ca) (w 0x76c1c580d305dd 0x27424385810d06 0x1aac41788371072 0x1a743d28803035a)) (q (w 0x2764a688e50d22 0x4bc45589750961 0x3d407d838b0f0a 0x160434187d903b6) (w 0x200c3e3882f1072 0x23944a687510dda 0x13245d1847e81a7 0xd9456c81071156))) (q (q (w 0x20d44a980bf058e 0x109c2128455107a 0x34c03b87631716 0xfd41da83890abe) (w 0x441ae8d2907ee 0x231c04e8003000a 0x20cc3a8860d0dda 0x20dc41c88e5129a)) (q (w 0x1e9440181ad107e 0x316204ec3d900b2 0x20ec41e80bf8a96 0xd7453b8987084e) (w 0xfd4213883c81a7 0x232462c834f0a96 0x6b441f88e5129a 0x5243e442c79006)))))) (q (q (q (q (q (w 0x20ec58b872b1932 0x1aac41c80d3058e 0x34e10d883f1006 0xfdc2de83890e15) (w 0x148c62c834f0a92 0x12dc569883b183e 0x1a0c49c81db0476 0x137c069876300ee)) (q (w 0x253404e860d118e 0x6b441f86ab11ca 0x16602c87a51006 0x200c02c8b050ea5) (w 0x27653083e280b3 0x20f43b981710f69 0x5266ac87a081a7 0x20e43b188b11985))) (q (q (w 0x1d543b788b0858f 0xb1e163816d02e2 0x5e620281791179 0x16d21e0c5490781) (w 0x91c5a04405999e 0x15741c08908890f 0x356c3d543818ab6 0x14360688aa8896f)) (q (w 0x21c22adc24911a1 0x156e2ad87b502ea 0x32a2243c4870d21 0xeb43ae45818c72) (w 0x36406a8cd8875b 0x12bc22c844a8b8b 0x1d4450a86ed0962 0x112e58a861d186e)))) (q (q (q (w 0x13a6001809909d1 0xe840348a3900c9 0x14ea034c091128e 0xb4453a43a18492) (w 0x2ff428d45c7859a 0x304434145f38a3a 0x357411f82450322 0x29e43da461d83ca)) (q (w 0xc1c00646df8f72 0xfe455947018606 0x9a43558cc68e17 0xcca390c1f9133a) (w 0x2e143eb475384d2 0x2c4a3aec181030a 0x75c0c3476f832a 0x2dec19989e505e6))) (q (q (w 0x20e62fb87d9989e 0x23564378a5b10a1 0xdba44dc89b1741 0xdbe2d485ab17d2) (w 0x24165398d0113a5 0x313a484c2f71a59 0x333c61a494783ae 0x2eec683822692db)) (q (w 0x261e119803492eb 0x275e1fc854b14f1 0x2e6a512c26d0ee9 0x2b821bdc3d906f6) (w 0x7441994a5b83f2 0x29d654b869094c3 0x29d253bc12f14a9 0xc2c6964a7991ae))))) (q (q (q (q (w 0x2b1630b888c9567 0x1edc03b80230145 0x2acc3ba8867152e 0x2b363fe82f51056) (w 0x1edc589c0231839 0x20ac54b87510cc6 0x28c3db4b4f90ce 0x28f401188f700e2)) (q (w 0x2d3c42d842517e6 0x1ff454b8881159a 0x2acc43382f51056 0x33e067833291ef) (w 0x9e46ae844b1119 0x437088150476 0x1e5c067884d0fbe 0x1a1400b807d01fa))) (q (q (w 0x1a440518a551a26 0x4e440a8a970046 0x23dc4398ab30ffa 0x219c17a882b0f6e) (w 0x5cc03b80a28897 0x2a5c3db844b0eea 0x219c17a882b0ffa 0x112e47b88731566)) (q (w 0x20aa47bcd110665 0x198c43382f51626 0x2acc3fe844b0ea2 0x2592225c7b7152e) (w 0x205454b80fb02de 0x241a559c0890c32 0x329422e83bd06ca 0x100c63c831d0e76)))) (q (q (q (w 0x330447b4acd8112 0x2b3444683070606 0x243c07f816517da 0x1d444b286630db2) (w 0x22455987970046 0x21343ef86190f6e 0x20ac40a8a9710fe 0xf8a47bc7fd05ea)) (q (w 0x1b5c444897519ee 0x2f3415889e10496 0x147c3ba8bbb1736 0x282c67488911a5a) (w 0x249426c895b09b6 0xd1444683d9152e 0x255a158c82b1102 0x28921a2c88109b6))) (q (q (w 0x17842ef896d0496 0x146c1fc84811996 0x224442687df0a3a 0x2a5c44083451a5a) (w 0x21cc1588797102a 0x1ff417a844b11ee 0x23dc43984dd111a 0x136448242b18896)) (q (w 0xac45398881068b 0x220422588f710e6 0x22240f287268563 0x136603b8815152e) (w 0x1aac2efc05f1931 0x198449684d90e4f 0x220407d807702ce 0x20ac40a87fd152e))))))) (q (q (q (q (q (q (w 0xac442d802305ea 0x187226cc7b70896 0x24b4351813115ce 0x185c3068a1f14aa) (w 0x1f7c44687b701f6 0x205454b887f109a 0x198644481e50046 0x18344b284df0155)) (q (w 0x34b426d8a3c8157 0x32f2351c61910e6 0x19845e58ac10606 0x4bc0388b17060e) (w 0x2a5c440816302ce 0x1edc07d8a790046 0x1ff426c87750d46 0x112c17a882b102a))) (q (q (w 0x33a26cc2b110b6 0x79434288db0476 0x1a8c393888914ea 0x20ac40a87fd1102) (w 0x112c158885b05ea 0x1eda330c4d90f2e 0x22240f2868300ee 0x1ff444086ab0bbe)) (q (w 0x216c17a882b102a 0x19843ba844b0562 0x198666083328897 0x186443989271a59) (w 0x220426c87970896 0x82158c2b110b6 0xb4c0bd894d152e 0x112e3cb82b1107e)))) (q (q (q (w 0x5dc4a6875b0ff9 0x1dd4158883f0f2e 0xac441f87971a36 0x253454b853a89b3) (w 0x1c9e1d0888c8d47 0x8c15886a3107d 0x122e245851c8d47 0x112c43988811939)) (q (w 0x21cc21a86a30476 0x2a5c39384d90896 0x20fc011894d0ffa 0x20fc3cb8d1b0562) (w 0x2fdc3ba444b8562 0x20fc3fe888112e6 0x2a5c28486af0896 0x136601182b1129a))) (q (q (w 0x1364351c2b11871 0x131454f831c89b3 0x2a5c5a086908e4f 0x20fc4a680230492) (w 0x12c23adc7fd0562 0x1bb40998a55018e 0x1a8c29d48f78ea2 0x20fc4a68023152e)) (q (w 0x19c1da453b8562 0x304c2df8599016e 0x21cc25084cb1122 0x1a8e26c842707e6) (w 0xd3c3fe8a0d1675 0x109c1fa8b5b1112 0xf417c8b0a924f 0x28dc4158c1b0172))))) (q (q (q (q (w 0x8ec49388670d46 0x112c1f983890a76 0x1d3438387510dda 0x109c54b82b1129a) (w 0x8229dc75b111a 0x39c351c127057e 0x24404a86c70896 0x14ec038896501ea)) (q (w 0x253441f8023152e 0xafc64b49278562 0x39c0ac80af16a6 0x249c240850f098a) (w 0x59436380f5025e 0x1c404a809112ca 0x8c439844b0a76 0x243c331883f09b2))) (q (q (w 0x2a5c158894d0ea2 0x220462188aa812b 0x4bc3488b410476 0x198c3fe808902ca) (w 0x216c45e83f90896 0x21cc28784c5012a 0x253454b8751121e 0xac441f84d90046)) (q (w 0x1b40208b0a815f 0x2e405d834d0056 0xae440803719c2 0xd34585859d07ad) (w 0x2ec02e803f007a 0xac3638067016e 0x1a8c07380f301e2 0x143c1fc84c5015e)))) (q (q (q (w 0x22344398881117a 0x2aac07a890f0eb6 0x216c3488b410476 0x136401187fd012a) (w 0xac44a68751107e 0x1aa057c44b152e 0xf41a68b0b02aa 0x2dc05d805d007e)) (q (w 0x18bc01586c700ce 0x220407380f301e2 0x112c05784810d46 0x2aac07a875b111a) (w 0x216c3488b410476 0x20fc01187fd012a 0xae54b82b1129a 0x8c4a68a97090d))) (q (q (w 0xac3ba82b1107e 0xe24504402b8ffa 0xae01587b680d7 0xaa04aca4d1029) (w 0x2a5c53b80af9506 0x1edc30c80f50046 0xcb6196883e8563 0x8e411d81c71882)) (q (w 0x25943578071046a 0x3d40158a970a12 0x136608287968897 0x20e2225c6190895) (w 0x2a144fe453b84d2 0xfcc05583890afa 0x2594038888910fe 0x1bcc37e836907f2)))))) (q (q (q (q (q (w 0x8c30c8a9710ce 0x32dc5428a868157 0x132c1b480ab10b6 0x21fc43386fd0de6) (w 0x2a5c28486f51112 0x1052055c0230c32 0x19b431986db00ea 0xda42be845f0d8a)) (q (w 0x18f42b385ff122e 0x2b4426283891176 0x2ac5ca872907b2 0x220443f884d0fbe) (w 0x2f422581db1112 0xac436380d901aa 0x183426f85090e7e 0x29544b2804700e2))) (q (q (w 0x186454b87b701ea 0xc0444840758046 0x9ac446407580ea 0x189442d8c7d0e76) (w 0x8c015863d07f2 0x2a5c30c85090dea 0x1abc17b832c8157 0x8c30c8a970a12)) (q (w 0xac03a8b390476 0xffc1a88b28865b 0x131c42d8101120e 0x219c4bf81330992) (w 0x222443f884d0fbe 0x2a5c30c87510db2 0x2284134883e8b3b 0xe242b38577111a)))) (q (q (q (w 0x167419684c11122 0x137c0978047098a 0x183452a89650156 0xbc0138b390476) (w 0xac54b80750022 0x76c444861901ea 0x8c3db82b10896 0xb401388d88023)) (q (w 0x62c06a87ba805b 0x44016c02d0d8e 0xaa008c02b0562 0x3434057802d805a) (w 0x32343db402d805a 0x2f943ba885b005f 0xac0fb8a9712c2 0x3104450883e80eb))) (q (q (w 0x25940388239038e 0x198c03a823b0f6e 0x7dc07a8a970ea2 0x24244a640758056) (w 0x1d601180750157 0x1b1c06a818b05dd 0x6f412c40af80ea 0x2c2c2bb857f1142)) (q (w 0xbd417c8891107e 0x2143f586870602 0x1f7c4b28c2302c6 0x198c015821b109a) (w 0x277c3db8a970ea2 0x2a5c42d8b9510ce 0xb444480f50046 0xac05781f103b6))))) (q (q (q (q (w 0x62e03a86c70156 0x22342bb8c91122d 0x22845b8823b182e 0xbe4448883f1616) (w 0x1cfc015830105ea 0x2ac30684df0a12 0x23a444641c7952e 0x22441fa891706ee)) (q (w 0x131426d87d312b6 0x71c43384bf13ea 0x1edc4b2816300e2 0x1d4428486630e7e) (w 0x3d40118a971102 0x76c06c802d1112 0x35405580af03e2 0x4443980750d8e))) (q (q (w 0x252008c02b0316 0xac59c802d8476 0x8c00882f5107e 0x1d62a58b008023) (w 0x2564448bcd0c76 0x254201837b10e5 0x44415889110b6 0x2be11d8b448157)) (q (w 0xe242b381db046a 0x2f3426f863b07e6 0x35601588910aee 0x36603889650f6d) (w 0xfe404a418b952e 0x2224055818b01aa 0x20ac44880f50046 0x30cc3db40958022)))) (q (q (q (w 0x1b1c2e280ab90ce 0x3d459c823503f6 0x134431e40d58056 0x155422a892f10e6) (w 0x1f7c1fc89990b6a 0x71e54b8881109a 0xa6c0e38b5b0155 0x8ec531883f1702)) (q (w 0x8c440818b01aa 0x22445e6863b01ea 0xac04a80111056 0xac0178b088157) (w 0x2a5c3a886630046 0xaec16484d8805f 0x7ec0d186c701ab 0xbc59c8235046e))) (q (q (w 0x3d40118a63102a 0x20ac348869d1122 0x460158a970022 0x205407a8a9701a9) (w 0x8dc0fd81a30d8e 0x4411d8b39046a 0xac54b86910d3a 0x254055885b01b2)) (q (w 0x4607a8023152e 0x274a017c93b1379 0x9a45714095883a 0x2ae015883f1612) (w 0x18e1fb806312fd 0x121206ac1db0461 0xb1419540d99972 0x2a5c28486af0046))))))))) (q (q (q (q (q (q (q (q (w 0x71e16280208317 0x20540c580cf107d 0x2a5c45e848d0f2e 0xb4067c6190046) (w 0x165c446402d8046 0xac016883f04d2 0x186454b85090e3a 0x82016c0cf0476)) (q (w 0x2a5c30c80231512 0x1b0c24188ba819f 0x103c205819117ae 0x1abc3f38253049a) (w 0x864585418b8a12 0x100c44685bf13ca 0x33c055883f10b6 0x1e5a0fdc02d07f2))) (q (q (w 0x75c5604219915e 0x100c44685c103f6 0x2ac1fc885b18fa 0x7ee01680cf107e) (w 0x14942e089531119 0x8dc1fa81a3069e 0x1d34383802b012e 0x2ac1fc8a970c32)) (q (w 0x9360fd802d019e 0x293c11982110cc1 0x17045c7809b0b7e 0x2e3c03882190056) (w 0x104c44685c10f6e 0x20540fd824d0eea 0xfe4067883f0156 0x2a5c3a88663005a)))) (q (q (q (w 0xfda016c6190056 0x2ae1d4835d0136 0x1702067c1db1401 0x293c32841fb971e) (w 0x250c4ce8b2f0052 0x8463f78a728053 0x1fba10cc969117d 0x93601688731102)) (q (w 0x224212cc0231499 0x2234585879d060a 0x20fc134826104b6 0xac54b823b04b2) (w 0x2232158c3f91112 0x146c602848118a6 0xc2449482f71616 0xafc4f28a971102))) (q (q (w 0xac01688730666 0x269c2a48c4e865b 0xafc54b84811356 0xcb42398d2d0666) (w 0xac401688731102 0x21cc126851a8563 0xfe403a424d805a 0x1d4539888c80eb)) (q (w 0x21cc440824d1132 0x142438e8889005a 0x1d654b82b1129a 0xcb60168a2310e5) (w 0x12742a586071355 0x25340168873152e 0x95c12c437b8902 0x22341bd842b0eea))))) (q (q (q (q (w 0x2244494851b065a 0xb4439888100ea 0x21ca03ac2b1107e 0x1d603a802d18ea) (w 0x293212cc02d0e8d 0x8c12c877504ae 0x279c27885e684b3 0x1d41a18259111a)) (q (w 0xac6440802d10e6 0x8ec196c89b0d99 0xac44748559149a 0x220412c888d13ce) (w 0xb443980230056 0x8e03a83430682 0x9a44748b250659 0x9661a1834113ce))) (q (q (w 0xb2462984810a3d 0x22340168873152e 0x31bc3cb802b04b2 0x1d41a08023107e) (w 0x275c440802d10e6 0x22044488259111a 0x222401688730056 0x8c41f8a9700ea)) (q (w 0x8c185883e80eb 0xd044e9402380ea 0x1d6440802d10e6 0xb4439842f1589) (w 0x1c7436c809c84b3 0x1aac54b85090ea2 0x216c217888d07f2 0x9640168873083a)))) (q (q (q (w 0x21cc217888d0a96 0x216c3db8079005a 0x21cc2188775083a 0x8e03a8023005a) (w 0x2a5c6298481049a 0x8c440821080eb 0x1d4446802d10e6 0x185c0088cc48047)) (q (w 0x2c2c4468305055a 0xccc4ee826904b6 0xb14164883f0f2e 0xb4439802b057e) (w 0x16dc5d040118046 0xd042cc89be8047 0xb626e851a8057 0x82008c0111029))) (q (q (w 0x86192894d0bd2 0x280a03ac13902d1 0x1104260809d8712 0x174a0b4cc9f09ce) (w 0x40435e8287088a 0x162c54687130e2a 0x6c10581c30b52 0x8ac56d83670096)) (q (w 0x231c34886851606 0xefc50f86990c1a 0x22120e1c52319ca 0x28d2108c7890f22) (w 0x185c30688c70e36 0x1e443c4892f162a 0x175c086424d8926 0x10644df87990aea)))))) (q (q (q (q (q (w 0x8744c342598f22 0x68c1b185970476 0x33942a18a3503b6 0xe2438e88c718fe) (w 0x934284860d0bb2 0x1e5430b854b1196 0x1e3c008852304b2 0x27041dc84970902)) (q (w 0x1e443c4892f162a 0x24bc10887930926 0x84624987910f12 0x175c126cb151195) (w 0x1e4400886930f32 0x96624984970902 0x279c491858f091d 0x1e444e082590f2a))) (q (q (w 0x175c3a542598926 0xab621b851c850f 0x232c2eb87991252 0x1e4424b84811756) (w 0x17fa158c0110f2a 0x173c142874308b2 0x1cfc4bc85ef153a 0x14243a68a6f0e5e)) (q (w 0xac3cc860f0bae 0x1e1c3bd80110a46 0x1d0a196cb5f0772 0xcb43c143638582) (w 0x9643c989c10902 0x1e4424982b113ce 0xac44f387dc84b3 0x22da196c7910926)))) (q (q (q (w 0x1e143c08607062a 0x24e21bdc7990c1e 0x8ec134877f00f6 0x23842e1407b8f02) (w 0x2b042a4875500f6 0x1cbc39f82bf0bde 0xdec5998509116e 0xac44f382110902)) (q (w 0x183c12c87910926 0x4203dc32d0f32 0x1e6403d82118bae 0x22fc539407b865a) (w 0x1ec3c888be84b3 0x2ca2158c07b0a36 0xa2c008432d99de 0x175c259879886f7))) (q (q (w 0x1ec3a688a71552 0x30a4008894d1756 0xee615887950f02 0x103e2f883270b69) (w 0x4220cc523144d 0x24a43cc841d955a 0x1e44519851b098a 0x2342218cbab00f6)) (q (w 0x1aac52d877f0496 0x442eb86110f26 0x2eac15887990f2a 0x147c1fc851b098a) (w 0xbdc03d84310eaa 0x1ec50944318772 0x7245db8034886f 0x1d5416f824b05ca))))) (q (q (q (q (w 0x10dc215833313ca 0x1a4431f828b0f22 0x8ec1dc87811756 0x445ff871d0b6a) (w 0xfe42a584310f06 0x147c15887950c2e 0x2ee4172407b80f6 0xa2c34e863f15ba)) (q (w 0x131c26489068563 0x10c6634878c85bf 0x1a1413f82890c39 0x1742144c6910c82) (w 0x10de14587f314a2 0xa2c622815b1451 0x2eac15f8011088b 0x1e0417a87830ef2))) (q (q (w 0xc0c3be82730666 0xc2c3cc8613060e 0x9ce3c684310f0a 0x1a5a218c1ad0579) (w 0x1ec3c6427384e6 0x1d7c03c88068897 0x2e345e187ac88e7 0x136630c8512893b)) (q (w 0x186443788791221 0x183c4454513910e 0x2b52289c5130a4b 0x1c22289c5130b4a) (w 0x244465d45558436 0xbdc28981e5104a 0x6646954567929a 0x2a045394597833e)))) (q (q (q (w 0xbcc2cb89c113ce 0x253424b84930c16 0x183c42e44938ace 0x25341798c308b33) (w 0x167413a895e8b3b 0x253417989e9135e 0x159c30584930ace 0x144c0f285671902)) (q (w 0x253417b8b5c8927 0x10a249c4930aaa 0x11fc0948375004a 0x4a61c483f6804b) (w 0x1ea1bac60f102d 0x136c25f407b81f6 0x236c52e8adc8a27 0x1a9c352892d1226))) (q (q (w 0x6b44a6828b05ca 0x320424983750022 0xccc4c18c308aab 0x15564a6855505e6) (w 0x14722b3c42307e5 0xe062118381141e 0x16765c285230021 0x16745d6834514e5)) (q (w 0x19fc0cd83810b32 0x2d7411d827511b6 0x9bc2cb83750926 0xd16292894d0aaa) (w 0x15741a183770b01 0xdde2a48bca86eb 0xe0626f85230ac9 0xd164a6830b0689))))))) (q (q (q (q (q (q (w 0x3132249c30b1299 0x14964a68309060a 0xd161a284930c15 0x274c21185b91561) (w 0x182c5398923120a 0x25344f2819f068a 0x1554182894c8aab 0x2e6417b8c768aab)) (q (w 0xc241a2821b129a 0x14962aa894d0a4a 0x182c695826f161d 0xd144a685550a4a) (w 0x86610c8a728a4b 0x149430582750332 0x2492292c493129a 0x6742cb455589e2))) (q (q (w 0x159613a8a408abb 0x1d22c0c27919ad 0xbdc65345978112 0x259c1a2821b129a) (w 0xd16355852516ba 0x9a45ae855d0431 0xd1401a84930c16 0x29ba10cc94d0c12)) (q (w 0x137c2b18a870bf2 0x8641c88b150c1a 0x1af44fd832c868b 0x7ac583867706a6) (w 0x1d34383839119ca 0xa1c41e41eb8432 0x2a9a249c8411076 0x22467d452587f2)))) (q (q (q (w 0x321c58c455d8432 0x101610c84048b33 0x1d522cec20b0b0d 0x1de22d4c75702da) (w 0x16a62d4817702e2 0x86426785830e81 0x16de51a883c899f 0xcba2dfc08f1435)) (q (w 0x864194432f8432 0x143e10c850e8653 0x17ba2e2c2190be9 0x8642f845e78432) (w 0x16ce10c85b28bdf 0x17ea2d7c2190b5d 0x86430045f18432 0x16c610c85b08beb))) (q (q (w 0x14422fcc2190bf9 0x8642ff45118432 0xcae10c832a8bf7 0x242a2dac2190b69) (w 0x8644b245fd8432 0x180610c89b88bff 0x28a2304c2191175 0x86448c460b8432)) (q (w 0x142610c85088c1f 0x1a42309c219116d 0x8643a646178432 0x187610c8a1e8c33) (w 0x1832312c2190ea1 0x86449b460d8432 0x18f610c8a548c77 0x2d2a328c21917fd))))) (q (q (q (q (w 0x86446446618432 0x19fe10c8a6e8cef 0x22d2343c21915e5 0x86432046918432) (w 0x1a4e10c88a08c83 0x1992351c2191819 0x86456d46658432 0x1a9e10c8c0e8d4b)) (q (w 0x2aaa35ec2191271 0x86461b46c78432 0x1be610c86f88db7 0x316a37ec2191845) (w 0x86462247098432 0x1c6e10c89aa8e2b 0x1a0a3a0c2191865 0x86431146838432))) (q (q (w 0x188610c86208c47 0x2d023a3c219196d 0x864475474d8432 0x1d5610c87f28ea3) (w 0xc5a3adc2191369 0x86447843178432 0x1df610c8ce48eeb 0x1742121c2190485)) (q (w 0x86454e45d18432 0x1e1e10c8cbe8eff 0x28a3c4c21918ad 0x8646a540a38432) (w 0x1e4610c8d1c8f1f 0x355a243c219090d 0x86446a47978432 0xe8610c83a08f6f)))) (q (q (q (w 0x143235dc2190d75 0x8640bc450d8432 0x1f7610c88f682f3 0x62a0e3c219038d) (w 0x8640e1418b8432 0xcb610c832c8387 0xa22207c219081d 0x86421b42898432)) (q (w 0x86610c8444886f 0x300a222cc2d0ec5 0x2bc460447df91c6 0x119623284528fe7) (w 0x20ca18ac31511c9 0x9a43ec47fd9962 0x20ae2eb85ee8fb3 0x20e6131825d0015))) (q (q (w 0x183241fc7150021 0x2c5442b83818702 0x216e58a8034909b 0x2d5a433c677104d) (w 0x2c0a439c7b312aa 0x3164400487f8a96 0x103427d4881904e 0x200c145893089f7)) (q (w 0x20ec62c8802910b 0x208463c881c9113 0xa2c305488d9052 0x1e1e14587869123) (w 0xcca44dcc791025 0x2b40b348a18476 0x1d7c4f985a702d6 0x2dcc5ba82611026)))))) (q (q (q (q (q (w 0xc0c4e285f90666 0x179c24c87810c0e 0x1924397873f0cc6 0x27e42848625057e) (w 0x2c543d084810bae 0x203c27882ac815b 0x27e2056c0ad102e 0xbd440b84810c0e)) (q (w 0x170a156ccf50602 0x179c409823b0a92 0x175c14381750d26 0xc0417a88171006) (w 0xf3428488110e5e 0x126c56783c90746 0x202c240880f1156 0xab40a38cf5015a))) (q (q (w 0x5d417a8802855b 0x18221d1c0ad1016 0x202c24083a30e4a 0x20243d08cf5015a) (w 0xcca156c7a1055a 0x232c40943a396e6 0x33d418183a3079b 0x205c2eb89f9057e)) (q (w 0x33d424088030616 0x17a424083cc8747 0x13ee27d8c2e879b 0x13ec409802b1155) (w 0xb342ec85d7102e 0x20342e285e70c0e 0x1abc40788050f7e 0x1ccc1fc83250e5e)))) (q (q (q (w 0x5d428486f50902 0xae056880b0f42 0x184c1e6870f0bf9 0xfe401585490042) (w 0x1bd41d181750e66 0x202c24085090d5e 0x20043d08cf5015a 0xc1c52c4021855a)) (q (w 0x28fc18588028057 0x42156c80f19d6 0x5ec40584b3015a 0xab43c0830b1006) (w 0x202c2aa878082f7 0xc2c401817d02ee 0x202a0bdc17b0ebe 0x11bc1c142ad924a))) (q (q (w 0x290c4e24383868e 0x203c5fb8a3f1006 0xf3621585188747 0x2ea237cd4d0021) (w 0xf3227dc2dd039e 0xfc3f780f30242 0x1e840b982ac8243 0x522156c3a30ebe)) (q (w 0xac09641498746 0x52421d802b86fe 0xf3c40788990746 0xac21c43cd855a) (w 0x5241d183cd1162 0xab41e7880f1132 0x202c0b987a08057 0xac574875f0293))))) (q (q (q (q (w 0xae15683a3101e 0xac0a484ef18dd 0xe8c3af880f055a 0xac0aa851a8057) (w 0x1d7c3d081731016 0x5cc40584990746 0xae1d1875f0f42 0x2e4a0a4c80f04d9)) (q (w 0xab64078a73101e 0xafc1568c531025 0x200c2408cf50666 0xac3c0875f02ee) (w 0x1c7438f85b0855b 0x23442a585090822 0x1efc4e281bd1196 0x205c2408cf5100a))) (q (q (w 0x2dcc409823b02f6 0x1d7c0bb8803055a 0xab601587810292 0x205c67a846f0a35) (w 0x202a156c2ad02f6 0x1e0415683a394ae 0x9b43af42ad8056 0xac1d18780879b)) (q (w 0xab618182ac8747 0xab440181770799 0xe8c0158781101e 0xab64ca851a82ef) (w 0xab43f784ef0129 0x1a1c4508466812b 0xab6053881307b2 0x201c1d1caeb0a35)))) (q (q (q (w 0x152c38e880f055a 0x14243978c07057e 0x1d7a156c81319ea 0x2b42eb82ad0292) (w 0x96405684b3102e 0x17e2056c0ad101e 0x20520a4c6b1127a 0x132c5df40ad815a)) (q (w 0x84e109859a84b3 0xcaa156c0770d79 0xf3616285ef0d66 0x200440480a30f41) (w 0x13d401f8d3e8823 0x347c4778d27152a 0x85e13882168873 0x2a21cc30b0871))) (q (q (w 0x3a233c2d905b6 0x2d22237c91f02e6 0x19c65080270936 0x10e457f80b902a6) (w 0x9e4778d1f007e 0x262a277c49b1a3d 0x166e07a86170d3a 0x4b4092817b057e)) (q (w 0xd458d80f109de 0x5d4013826b04ee 0x347c01f8217162a 0x41c48f402791de) (w 0x169e0a98067024a 0x2bfc13b830d1781 0x347c01f82170b4e 0xd34477862f004e)))))))) (q (q (q (q (q (q (q (w 0xc2c27984f50872 0xc2c68f834d0936 0xd32013c4f509e6 0x85e27984f509de) (w 0x10fc59b8cdf0149 0x2ec05c815300ce 0x5ec4e1859a814b 0x9ac5a380350556)) (q (w 0x18bc01f8217014a 0x10e458a88ef1a3e 0x13cc27a8027069a 0xc2c65a40278616) (w 0x2c62013c02710da 0xc145e040a593ba 0x5ee14584308173 0x85e0a081450f81))) (q (q (w 0xa5a182cb711549 0x226c4054297854e 0x1862218c177100e 0xe4091443992f2) (w 0x10fe162832a8073 0xca630b86b70651 0x6640cf8b330635 0x10743f2431b833a)) (q (w 0x13140cf819d0332 0x2e5c59a88ca883b 0x10740ce8199033e 0xe2463d83e289df) (w 0x67442a853315ee 0x183436b819f0332 0x218463d8d5489e7 0x148c33f844113fe)))) (q (q (q (w 0x183436b84f310f2 0xfe442a8011172e 0x21f42dd84351a66 0x6640cf841d09de) (w 0x14dc29a8349033a 0x13c449943498636 0x4e43d843498692 0xe240ed85ad083b)) (q (w 0x14cc0cf8af70ade 0x24cc26285370332 0x2a82277c861104a 0x5c06383950152) (w 0x23ec2568a370de2 0x349c58c8693177e 0x21b442387d507b2 0x235c0cc8b1b0692))) (q (q (w 0x21e430e86eb0c2e 0x1314412886109de 0x6740cf830b09ce 0x1ec2054c21b1266) (w 0x2a442a8391146e 0x13bc43c861d0dd6 0x139c262882510c2 0x10743cb40a99266)) (q (w 0x13bc43c80a9006a 0x24cc41284e710c2 0x15dc1c040a98602 0x24f4282867c872b) (w 0x1f945cb861d1196 0x67c0ce81990152 0x21b41fc89e310fa 0x209220ec0110692))))) (q (q (q (q (w 0x15bc0ed843705ea 0x1b8455c852310f2 0x134c4bc8489067e 0x18645e184c509a2) (w 0x14a42998b97177e 0x218440788470a6e 0x1f941a4886d04b2 0x6640ce841d0152)) (q (w 0x203a20ec011033e 0x66420e8b1b038e 0x349a20ec19d033e 0x8241b144ad8692) (w 0x218421b82190bce 0x131426884d30a0e 0x19f432c85f9104a 0x1f9442387d505ea))) (q (q (w 0x229c256861d127a 0xd24436880f0c32 0x67c0548011172e 0x1ec420e8199033a) (w 0xfe42d740a98636 0x67636b860c8333 0xab20cfc4dd13b1 0x2a467542198496)) (q (w 0xd26650891e8637 0x5621b1c8ef0122 0x1dc202bc05700c2 0x1eb220ec75f18b2) (w 0x1d5c3da86df0826 0x2a4c28844378f66 0x1d456b44ad8ed6 0x11bc3564075974a)))) (q (q (q (w 0x18e031823888df 0x1db43ac82890ee1 0xfd2144c7610eca 0x13be054844d125e) (w 0x1ed43d289c30741 0x21c41258d5c89e7 0x202c437876b1042 0x92e30b8bbf0d0a)) (q (w 0x2af227ac6a70f49 0x277455e45298152 0x51426145338152 0x317441045358756) (w 0x5dc0d682bd0516 0x244c31286630646 0x5ec3d143238c32 0x186448983230f42))) (q (q (w 0x200425a881682f7 0x1e840bb880b1012 0x5ec52185288647 0x25407a82f50022) (w 0x42429980350a6a 0x2a4001847d162a 0x14ce530812c896b 0xc084811f14c1)) (q (w 0xc1c233411f8a52 0xc084811f025a 0x8a208fc0a908f2 0x1b6434283e51766) (w 0xe1c1a786250c2e 0x2272096c23b03a6 0x10dc20e8bf9043a 0x2cfc00887f30ea2)))))) (q (q (q (q (q (w 0x1a1430c870715e2 0x31ca0e9c9150c2e 0xc8c35e81ad00ea 0x185c331868503a6) (w 0x4b40ec85490c4a 0xc2c00180f50376 0x245401a8af10a52 0x146c590843d05ea)) (q (w 0xe94100806480eb 0x165c639412d967e 0x2b5c63286630d0a 0x6b43128617174a) (w 0xd3409683230d7a 0x2bc428d8b2100ea 0xc2c07a80350142 0x2a417a8915060e))) (q (q (w 0x46c23c84b513ba 0xc08480f30232 0x47c0a881550a52 0xc08485291486) (w 0x52c233853280eb 0x28605483070a52 0x1d208dc0a904d9 0xc08484790142)) (q (w 0x1d42b2852880eb 0x61a03ac0030212 0x1b32050c0a9060e 0x2812084c9630b1e) (w 0x75c13a89470b1e 0x2c641568034823f 0xcc4084412d962a 0x426214811f060e)))) (q (q (q (w 0x9d45b9812d18d9 0xc1c199823b04d2 0x248c0848ac10606 0x47e054834c8213) (w 0x24a2096c0a9119d 0x2a4455414b8152 0x6ee054868082a3 0x27420e9c0a91361)) (q (w 0x2a449741d78152 0x80605489c083b3 0x32136c0a913cd 0x2a4005400d8152) (w 0x1e05480068017 0x29ca156c0a908d9 0x2a444c43238152 0xd36054899e8663))) (q (q (w 0x272a1c3c0a91529 0x2a453f43e58152 0x10de0548b0c883b 0x2d32215c0a90855) (w 0x2a43e9443d8152 0x11e6054863888db 0x61a25ac0a91659 0x2a45c041878152)) (q (w 0x14d60548bf68a67 0x2b3a29bc0a91761 0x2a449d458f8152 0x166e05488f88b2f) (w 0x2e7a2d3c0a91255 0x2a42cf45ad8152 0x16c6054895a8b3f 0x1fba2f4c0a91725))))) (q (q (q (q (w 0x2a431745fd8152 0x65e05481968c27 0x2fd2317c0a91549 0x2a445846398152) (w 0x1a0605489d28c93 0x2cc2343c0a91201 0x2a410646a78152 0x1ac605488d2841b)) (q (w 0x2c9202fc0a900bd 0x2a457a46b38152 0x1bc605487f08dd7 0x2c5a387c0a90e79) (w 0x2a460c471f8152 0x1cce0548b908e4b 0x17ca380c0a90e01 0x2a42ef45f38152))) (q (q (w 0xbe054802e8bbf 0xdd239ec0a90fbd 0x2a463743758152 0x1ec605488388ea3) (w 0xe0a3e0c0a91935 0x2a409043838152 0x25605480948243 0x33ca1d1c0a90745)) (q (w 0x2a469f47d38152 0x119e05484668fab 0x2f02054c0a90609 0x2d0c0c3420f841e) (w 0x42182c9e50666 0xe3c10247df95ba 0x98405c4205846a 0x317a05cc3090666)))) (q (q (q (w 0xc26183833304c2 0x202c00882f71341 0x279405788708fdf 0x1e2438e87ef13aa) (w 0x202c19082d90a12 0xbd45a142d9841e 0x2bc19942d985b2 0x2e4284871d13aa)) (q (w 0x21c4405832105b2 0x2e617b87d8815f 0xccc05c8b43041d 0x2be057826913ca) (w 0xf0c08a8739022d 0xc1c18180a4841f 0x277418180a0814b 0xe1c60083cc8143))) (q (q (w 0x16342de8a7d0a92 0xce419d89c685b3 0x4421cc4390673 0x9a4194882e8e73) (w 0x2df401185c10476 0x1aac39c881b03f2 0x210c0ce83e08653 0xcd45be85b90052)) (q (w 0xa61fc86ab066e 0xca401484391035 0x231c306419d8022 0x10e60d685470653) (w 0xcec19a819d0fda 0xcec19a8438833b 0x2e8401485c08b73 0xb14417402983f2))))))) (q (q (q (q (q (w 0x16e43f6802904d2 0x1d4c4174029833a 0x6760ce82bf058a 0x1b5c2a38b7907cd) (w 0xcd430c860d0e0e 0x422dcc33b066e 0x151c38286990672 0x206c0ce87ed035a)) (q (w 0xc8419d83350052 0x9a419085b88053 0xf843858562833b 0x1c1c36b84df0a82) (w 0xcdc19a86190c1a 0x21240ce83150676 0x5f4197419d8052 0x8ec30b86b7058a))) (q (q (w 0x211421387650b7a 0x15042a485bb0846 0x15d419a86190e0e 0x2c5430684df0ac6) (w 0xcdc01488490676 0x20ba0bec19d1086 0x15d42de817d04d2 0x137c2a085630a92)) (q (w 0x2c5430c860d0e0e 0x212419d8337066a 0xc7c21c40298052 0xcec19a80290fda) (w 0xcd41948a348053 0xc84014884b0676 0x4dc0b24029900a 0x3dc07c417d80fe)))) (q (q (q (w 0x276c3be40f78052 0x174a07cc55f11ca 0x28aa0cec54112ee 0xc5653383a90a02) (w 0xea41fb847b03a5 0x47c22683e483a7 0xe3c3fd862e863f 0x16a208ec1f9023a)) (q (w 0x3aa190cd1f0236 0x6540f940eb889e 0x1d8c0b587a4832b 0x17c20f9c5a90f0a) (w 0xca62658cdd0dee 0x210441d85d71a61 0x13dc431432f9066 0xcd62eb8b150c22))) (q (q (w 0x2c5419a828718a1 0xcde0ba87b8866b 0x205c19b81c7065d 0x71e58a832f066a) (w 0xc1c1818a430fc9 0x9241208a8c865f 0x46c3bb43358416 0x1ee40b7816b10ea)) (q (w 0x20f421f8812866f 0x187c69a861a8673 0xcee69085090d5e 0xcea1f2c74d0c2d) (w 0x71415c4439864a 0x824583869f01fe 0x1724254877d0ac6 0x244c30e819b0a46))))) (q (q (q (w 0x4cc09b86190e0e 0xd942f345018052 0x922d4c5510a82 0x23fc15740258882) (w 0x15ae2b589348b73 0xffc0be8bfb05bd 0x18945e186090cc6 0xcb21ffcb150052)) (q (w 0x2c5428282df06ca 0x16e439245bb8052 0x16f613285c08b73 0x2c5415c865f02c5) (w 0x142c0ea81268c23 0x21c20eac0e70932 0x67e3da8175033e 0xb1430fcb150c35))) (q (q (w 0xa2c32088288cbf 0x221c00880351026 0x20a40a0845119b2 0x34d44484035962a) (w 0x4407a8b151052 0x3ec0b686148c83 0x37c07387950586 0x20a4008883d0c82)) (q (w 0x327c44782970f6a 0x42161c14108a2 0x1e5407d88291122 0x114414b80df01ce) (w 0xb2458a87b50282 0x50406f80e70f2a 0x6fc29708a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,114),(16,14563565622),(17,1085497817961980074),(18,534845713757781693681160552531),(19,1139543211910078497),(20,67),(21,10268098593),(22,15101288664),(23,9335151512113035042992),(26,72543629783129424391200880),(28,6789163011584847675527),(29,7969898747490334834823),(32,72845750544066088493457553),(42,792727552393306248),(43,120959903367307),(44,12885426223),(47,1058470171944542347),(49,70730204160225930347069582),(52,936862535705043083),(53,12766061198457352970266),(58,106113006715019),(61,1013393482733314071),(74,1843407),(78,7505387883296789250697935456788507),(80,106114684674201),(81,3357586677029776121870),(82,106114617384990),(84,1049437680969285774),(85,1058466322848276615),(86,1843254),(87,1053965471060451424),(88,1053947873034969143),(92,1085496166010282159),(95,13208386732862774632495),(100,282270278373146871828672757766),(101,2028471242300489109506482273075206),(103,15772237867),(104,138546317778974),(105,1080969473349779489),(106,792729752825872427),(108,136129065463146919049809389030130734678022),(111,72543629688534039194894391),(117,7859114700806605160595),(118,113809184702497),(123,15089589791725851959306),(124,7084067697090454093866),(128,14351864145614343323654),(129,14462490561363849658374),(132,16174915777),(134,68727262249022),(136,8043753310218397859986),(141,1843345),(142,1058448728514576526),(143,14228750536),(144,1013394038798295177),(148,113812742193227),(150,119311240405195),(158,222849156487367540645478612998),(164,176480005816428),(165,139103322218696),(166,995409878670516360),(168,14564294809),(171,623994323982733334472527593520),(176,1414193508872806426),(177,10551816850933027127318),(178,10551816850933027127310),(179,10551816850933027094542),(180,61484137663792735275636012979342237723),(187,442401),(188,3579064710501731868689),(189,554663030919856737437203423254),(190,86441553765685858700353547),(195,810744701695393960),(196,94018043199622),(197,170157800778010840970349243652635481079825),(198,124804368777350),(200,14905419600110310195234),(201,99515601338502),(202,129204428857517),(203,547222695745580433061920735368),(204,1657439569421631592),(205,3416427),(206,916183835901705955752018722866),(207,72543629796640768867704865),(208,123323641982917586045755399),(211,247607957051772773401360482314),(217,10846928735012546469894),(218,792729753027199111),(219,139104060407989),(220,70729023424475179238113414),(221,1135036313412165786),(225,1382802750310584174474945907897031974531153954),(226,196819158507561),(227,76170960693838413678125153),(233,1139539913039536270),(234,1013402835159793811),(235,945868085222645907),(236,123709286916303),(245,80076041177629895082165652728824871946986677371813898),(246,262473513392659557448776220682),(247,10994736881380184383498),(249,105563317993505),(253,8892267506061763010702),(255,8707921672960638042284),(256,15101272268),(257,14020088509202183315548),(258,8633913992795529527434),(262,98967926169768),(263,209530010150096005081521412084636491548285924710367238),(264,1024117),(265,16980517037),(266,9298240006267967250602),(267,120406926213174),(268,508936997617000465),(272,34088149114895),(289,247715023680618510),(293,39881586512048088641532527255337951264),(294,7785554008),(297,11806208975237504303121),(300,4612122917624391122976),(310,132506252378321),(313,123155503128600),(323,563013182924087358),(324,4746544404474603790206644544331792),(328,11289668611578937106450),(329,11289920815357093109778),(332,14161445043),(337,15532680958410100195348),(341,972877035583225992),(342,1139543212648243404),(343,1139543212648267957),(344,130872714015390714592428087),(353,72543629715575428168417335),(355,8892344059006942453791),(359,247614909260764848597254815769),(362,196825936887846),(363,2028399433919380983149711151349784),(364,626470506329796584422928474144),(367,117269494288334069109948482),(370,172627285393450),(371,2176968032516785356826),(372,172627285327898),(373,94904624852840169098043423),(386,8633945523490546639020),(388,1008912431752536160),(392,76170444067907465326575764),(393,562985691509047338),(394,76171182131347190535807111),(395,1441231049958219808),(396,4612122918173140058143),(397,139103321661585),(398,12322934001327489499150),(399,1139531115939840200),(400,105563317346337),(401,16175079644),(404,37783211994024354503131168),(405,1441187619047669792),(406,3948013103325702045758),(407,1135013219238289532),(408,14832836817),(410,307042075775556668590215520290),(411,138546786869273),(412,11806997176645314920480),(413,1080969468047646752),(415,14794739153262386675778),(418,37783175096033157212422223),(420,8265006116423945207841),(421,139102919499930),(422,14832853192),(426,1468216364308684806),(428,1085481323139809415),(431,114912791158918),(433,67707483715237151939543073),(439,170160459558590298471933709810834065342496),(442,8892384613948544639144),(443,1085481322602963049),(444,119860794843279),(445,3959873587),(446,132506990485680),(448,517973337956663338),(449,995412627986522262),(451,16980353224),(453,102815746965650),(455,11745468558),(458,4612203994514123636778),(459,12175256455500821782538),(460,12175328513094859710474),(461,12175328519691929477130),(464,4169256928722756689952),(465,15101264079),(470,1062978718568669323),(476,123707944271896),(477,1630361895557537869),(480,196828219367522),(482,1053944575104409658),(485,128657693171867),(486,4280113035200151609376),(490,11437499275394888933414),(496,1504246261309063238),(497,1504246261309063182),(498,292768063861030943),(499,1504245711217672206),(500,972892981723054215),(504,932356183070220359),(511,16617317566374689056132723329823137815),(514,508963937866727472),(519,931042134998164101646697111585),(520,8043618119756540018702),(524,109412398879118454434783311),(526,1139531116342476954),(532,139104395952333),(533,123709286916241),(534,76473450479738995181224081),(536,8855446074952719515702),(537,1080982672120619214),(539,869293696008708231),(540,131945757794336),(542,1085491220020134100),(543,1441187619047661600),(546,105562780409872),(548,1522266157712302098),(549,10201333784),(560,16617236399593237087901235419493253126),(562,72543851193611650849718416),(563,869296444452053131),(565,995412625906122888),(566,1013431426891784399),(567,8264798949741574537249),(568,34155733468816079336177696),(569,927820691699654671),(572,132505379938511),(578,123314123386405014953541657),(579,2398355978599809671185),(581,132506252345520),(583,1085497267669663952),(585,76171182126824892230271038),(590,1008854700411584542),(595,96218677321870),(597,1558296054712647754),(598,871585958248666644077842006032),(599,1558296054712582170),(600,1558295504352788506),(601,16980386008),(602,869297544299405459),(603,981890281547448353),(615,4612208498112677388350),(620,1585320401054597152),(623,3481963),(625,139104395944141),(628,113812004266123),(630,139104395993293),(631,8302021237500062253198),(633,8855301880597054750750),(634,12885164062),(635,563013731606028350),(636,555396320233978627924627152200630601793546),(637,62871227002949918394515592),(638,12765628834750780792858),(639,76473450479738995181469900),(640,10688513161488613338208848173087782201776431947803),(644,3383358),(645,118757524660360),(646,13873086513765182537758),(647,1585320401323098144),(648,1585320401323032608),(649,1139534415481421978),(650,927847080649941034),(658,13873608982999205814313),(659,1058460275534078091),(660,12953387147),(664,1819518574713471015),(665,869293696008708238),(666,15100747921),(667,98967590625448),(668,2007252),(669,8892384591956231446653),(682,16980385945),(683,123615100291544634567647238),(685,72543813678546480840171553),(686,2914864812663677116442),(690,132504104542361),(691,1085491219147604110),(693,9335043409777113260203),(696,1062978718434410635),(704,1085497266461483153),(707,277331515939561726010775109666),(708,307042076882487431396084695084),(709,13429788193594314162220),(711,120410080870554),(712,9298217483319410811053),(713,1139539913106686157),(714,1139539913509036205),(715,1139543211708735664),(716,58337312398983897667084321),(717,1085484072322023622),(718,277331515939561726011110653986),(719,1058469622054510795),(720,1135037413930541228),(721,1135039063399170220),(723,9335038906177552965786),(724,1693550280258109513),(726,1013430327245922507),(727,1657386792527921232),(728,123709890977992),(729,1657386792527724592),(730,1657386792259289136),(731,13208949726246301384768),(732,9335137998015014060238),(733,960673812940915499691307376719),(734,1085495067505189033),(735,7453272829182273003659),(738,206715166064696),(739,63140865388220204789723465665130995746),(744,522480784197009458),(750,13651153627726985224245),(751,8670987648569691291822),(754,1053944579265749130),(755,206715971502168),(756,15101305049),(759,206715971502136),(760,1711436585663037532),(761,123709823770777),(762,208915598770268),(764,208915598835820),(765,208915598835804),(766,15101305032),(767,279240771163570190),(768,1693416687716180024),(771,12886147129),(772,436899747295903776),(773,279253966913945622),(774,3473470),(775,29319845736440270149648410),(776,16926990841650492131721238),(777,132505379938449),(779,3539006),(780,3440702),(781,35738289111072),(782,3407934),(783,4362534944),(784,1080925488522059818),(785,4422075381112613282722858831962134),(786,3506238),(787,14499438098204019736582),(788,1693417238075727897),(789,14647012050793696149510),(790,14315123789751604543522),(791,810744151738220686),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,9298244509316563935374),(796,15101264017),(797,32438948806682),(798,279240771163602966),(799,3547451),(801,1058459725644046478),(804,16175079577),(807,508942495712141344),(808,3383355),(810,3514649),(811,3547417),(812,1711436585662947419),(813,3383583),(814,2176904968926251892750),(815,4362526752),(816,3948013103325701980174),(817,3514655),(818,2914864804417272758289),(819,14499591230488700059682),(820,8744815151213861757070),(821,15385107005820423782420),(822,14499591248083033849922),(823,990912328437547147),(824,3186983),(826,3186987),(827,517972785717821478),(828,196819158491177),(829,14905446625006609326090),(830,208915598827612),(831,522480785270915134),(832,15101198540),(833,30239724224526),(834,3547439),(835,15101288602),(836,3186995),(839,3350835),(840,3959832602),(841,35738289045536),(842,8634062628074497925258),(843,123155504037921),(844,3416435),(846,3547447),(847,247605539200129040543652315146),(848,1612342547366469679),(849,3959832618),(850,279249568330498086),(851,1085496715766096047),(853,227),(854,80273610948638),(856,116562259992721),(857,8892344070006086434985),(858,1139543212648317098),(859,3547457),(860,3219787),(861,19109822904851572910318022372006051854),(862,30239791374350),(863,3285329),(864,3318109),(865,14942313105852063088706),(866,15052993570294320398402),(867,355810211233259542),(869,91277847263391892178780174),(870,9298244509314483323048),(871,262473514573395310948597170186),(872,1080944184179867760),(876,3514703),(877,3579078220201102409754),(878,1053941280395296874),(879,76171181554819358693769246),(884,3383643),(885,869296444452053127),(886,3514715),(887,307039356319764441765379637314),(888,1085484072322015371),(889,4612122917624927993888),(892,3959767066),(893,1666400589322010674),(894,2914864804417272725521),(896,12953387155),(897,554655474912249347052474212383),(899,3449191),(900,13873032509602518220856),(902,9298244509318241714379),(903,1085466478256726191),(904,16926990841650492131713038),(906,63225878470682),(908,7464521003396424265348751385165871),(909,57180510732344),(911,1058466322848104590),(912,9298217465177468952718),(913,13873032530498339897440),(915,827010140613364059372920627214),(916,990912328639144083),(917,129207784136843),(918,9298244509316631060680),(920,1008919579114192929),(921,869297544232296601),(922,9298244509316631068872),(925,12987016787981905813536),(926,123709756219537),(928,409860003831472150),(929,31737402160198258094604322),(931,12986944727088460570656),(932,1053965470992777249),(933,563013732679901246),(934,1950094376000815135),(935,8633918497494601515146),(936,123709018439833),(938,517946396431958042),(941,145657469730894100293893100078064612884498),(942,1630431714076123171),(947,927847086018904097),(951,102816149790893),(954,34155438284882102964322336),(958,481939041164967978),(959,1711436585663029293),(963,4243233054552609906714),(965,981868287690530839),(967,8276094665860160089353458796740640),(968,9298167939318281404446),(971,58827831894042),(974,4612194984014522073136),(975,1008926176184057889),(979,1135020363647705166),(984,810745251450986635),(987,579423645831947342402778808346),(989,1058448728716075162),(990,1058460275534569670),(992,1139494828230451337),(994,837749804301860922),(996,864771402066083904),(998,7600869300870537412623),(1001,1085491220020060364),(1002,112160454893704),(1006,3357640721874572009491),(1007,1396148323836420134),(1008,76170591758934945697103902),(1010,1135006073687965820),(1011,11806479192865823432736),(1012,117269494144196338226946082),(1013,122407096840658888262115334),(1018,13429788193594314203180),(1019,122105197422654854925770786),(1020,1058459725644292241),(1021,102816485294234),(1022,896334482500707629042877595690),(1023,8892398110452433166478),(1045,1693422187086413880),(1055,3959873562),(1062,8634004031248475471914),(1063,981897980947316763),(1069,1425454),(1075,70729023154203670889316390),(1081,109416420269323771116380190),(1085,594245071879327059109264850984),(1087,1612351896101412902),(1088,108207494769468566795665455),(1090,8633940981403917746235),(1092,108207494796490164559937583),(1094,594278926303777227467062198304),(1096,4243030392569445408790),(1097,869293696008462448),(1098,12322934001327489499206),(1099,24025825315),(1103,1085491220020134095),(1105,132505044336841),(1106,932357836364963985),(1108,8264979067335235330075),(1110,3023151),(1111,10551974489564368805902),(1113,11806479192865622130720),(1116,8634058125577939419334),(1120,3383611),(1121,1080943081916342302),(1122,936828446481719311),(1123,3481959),(1126,911200040096166680829572685872),(1131,3547423),(1133,1360117327257264170),(1134,264946673867810079443064709137),(1135,114363101986887),(1139,132506990272685),(1142,109412398870107956040917039),(1143,123158188392481),(1145,1020096748104586133799195508768),(1146,1396151622304153638),(1150,2629947),(1153,1139543212648317130),(1155,14315123807345938333762),(1158,8322023454),(1159,3514721),(1161,3449143),(1163,1711436585461702748),(1165,98967590600758),(1166,1134987379708313724),(1168,111230473072524620821037086),(1169,16175046861),(1170,15101296793),(1174,3481903),(1176,1053947873706115122),(1178,139104060408020),(1183,123158187999289),(1184,1080969473349124126),(1186,9335137998013403193519),(1188,8633913992245169733770),(1189,114363102470286),(1191,792729753027223687),(1192,990912328639283339),(1193,196820165247014),(1194,128650578780190),(1196,1053965465825337440),(1198,12322780866295170981919),(1205,2535581005131877314506286954930210),(1207,4612203994514123849802),(1208,12886417576),(1212,3449203),(1213,132502963200105),(1214,8634058125023820988551),(1215,8634058125027579117706),(1216,115462009700441),(1218,11142342363015744405542),(1220,1085463728873414798),(1222,8634062630277010899082),(1223,986402131404865678),(1224,123153691877472),(1225,119852807610407),(1227,114363102478537),(1229,113813010628743),(1230,1058448728581857422),(1233,13355924648406880313355),(1234,7969822199492084179094),(1235,1135039053398786104),(1236,65289669010057027776749704),(1238,113812742193233),(1241,2028404386284037923462673126735878),(1243,2170465435547780508135207559380998),(1245,869297543829471378),(1246,1139544862318485724),(1247,132506990543048),(1249,12885368862),(1250,12953387062),(1252,13651108586233153658962),(1254,120410080764051),(1255,131957099675753),(1260,120960977617083),(1261,1053947873639292992),(1262,106114617516185),(1266,12953493680),(1268,15101264077),(1269,12953518253),(1270,9298240006267967611082),(1271,12987016787981636984849),(1272,1058466322915647686),(1273,783705503623798799),(1274,120410617782426),(1275,123709823754385),(1276,563013181245997112),(1279,8634067138824709456076),(1281,7505387856700126030729720984199195),(1283,13356005721448725102666),(1284,12765709902292852490266),(1287,9298244509318241820880),(1288,96218677100678),(1290,262466865186225991416331452422),(1291,896312544523829383),(1292,13577312604388730871887),(1294,1585320400450560032),(1296,120960977551507),(1301,1058466322915647623),(1302,12953452601),(1303,708169410360348741612343779360),(1304,71032730812578761746538634),(1305,123709555286161),(1306,196820165476422),(1307,12765561280205473407007),(1308,114363102224523),(1309,61147003104703472063191119724500549698),(1310,123709823770769),(1312,106114684625049),(1313,106114214731921),(1314,9003002018649834406041),(1315,8707921672962785788108),(1316,1630361895557636173),(1317,86441110967250403264249873),(1318,35737819283488),(1321,86440483710397902728937489),(1325,9298240006267967332527),(1327,1085496717980852429),(1328,106115221495945),(1329,562985691509030944),(1330,936862531678462088),(1331,76171182131347190535807180),(1332,792729753094414482),(1333,7383693401798483610300883088785451),(1334,96218677100583),(1336,1085463728604979342),(1341,111225787599529900205940815),(1342,1139543212648112304),(1345,102816082509963),(1349,995414277253963912),(1350,307042983687456028022492430370),(1351,13577366650333038387277),(1352,196828218310694),(1356,8633913992244431536262),(1357,139104060408019),(1360,1582191371073917348503010435743750),(1361,139104060408025),(1366,68727195009086),(1367,132502963167313),(1370,972878684850667667),(1371,123616834470152191827386402),(1373,1085496717980950733),(1375,1080977166776803358),(1376,132504104665233),(1377,1135039063399309484),(1379,120960977428627),(1380,1058456975590146186),(1381,475421870977296535680889659425),(1385,1058470171944542378),(1388,30226244894692669781499910),(1390,11437499272096421175334),(1391,29922832695026112912244742),(1392,1135039063265132714),(1394,139102919409818),(1398,1666395641519890482),(1399,129207784546474),(1400,113259361722383),(1404,123151745146919),(1405,837768498281513018),(1406,1085496717980590253),(1409,1612351895698735142),(1410,927847080649941007),(1411,163425616307353245215308726278),(1416,96768768688296),(1418,63),(1420,98967590600734),(1421,864790096045736000),(1422,9298244509318241452204),(1423,101716571013289),(1425,130305752514731),(1427,1139543212648366256),(1429,277331515939638287204775952418),(1431,1058470170803527855),(1438,120960977551499),(1439,129207382007947),(1441,1053944579802652841),(1442,202317723697200),(1444,7969898747490334834833),(1448,1053962164874338334),(1449,53330676482079),(1450,12987016787981905428497),(1451,13355929156955920621615),(1452,1135026959375114270),(1453,1058466322915647630),(1456,83569393999902),(1457,1080981022584717456),(1458,96768768434215),(1459,941344690761965702),(1460,12953387038),(1461,972878685924434055),(1462,11437499272096421175318),(1463,1085473625149415454),(1467,113253321924623),(1468,96768767614991),(1470,1062978719843836079),(1471,9298240006267967209642),(1473,856725237389638869256136818714),(1474,13355924648408021327914),(1475,117111814414470),(1483,1135006073687965813),(1484,124806650757288),(1486,138554572185712),(1488,128104917229738),(1490,1080943078694838302),(1491,1013428676367556761),(1495,1085463728806281351),(1497,113254932537383),(1498,8265123242997524987979),(1502,1053944571010342955),(1503,436899746759032864),(1504,1008905284121591904),(1505,436897547735777312),(1506,15101198489),(1507,842269349062525062),(1508,869289297357963280),(1509,1085495067438227601),(1511,91282754745906969293742122),(1512,94018513068170),(1513,1008919572671488015),(1514,9335137998013805895825),(1515,122408351372412926619615298),(1516,123315045737123898500644930),(1517,1058470171944280203),(1518,15089887043596923011106),(1519,8670956117324985655441),(1520,4612194984015730008106),(1521,106390084321065885076029457),(1523,1058466873409659027),(1525,30226724559579281910980614),(1526,117570471193471488694116358),(1527,1000289707918863523600560095266),(1528,1085496716705767594),(1533,117570471175457090184601610),(1538,9335137971074227364009),(1539,206715971575864),(1540,6125881982250684735367682497757198),(1541,6288294709540321106910483858055195),(1544,122406174417886809864421391),(1546,132506252443793),(1547,1085495068646301872),(1551,1053947870619107366),(1552,623987673340987277690309951520),(1554,1058442131310518414),(1555,20605305834445075151186452002658992134),(1557,62126769430560),(1559,1441187619047604256),(1565,981886976972283931),(1566,986405426718515340),(1567,1135030259252355168),(1571,9298240005716868702286),(1572,113262583201849),(1575,1135039612953886896),(1577,62128313057336),(1580,13208386729564038422575),(1584,86447494099196842124509198),(1585,927843781712404495),(1589,1139516270385102912),(1592,563013182588420158),(1596,4169401058206027333664),(1599,886396503889432470876431417416),(1601,1053948427757748330),(1602,128655813836906),(1604,105563317608481),(1605,13651725653608265285682),(1606,86441110967250403264217105),(1607,8670987639219748421766),(1609,8633913992243559088167),(1610,67707963330605608711839777),(1615,139102919475354),(1616,7084207325725359611937),(1619,9335137998015013798062),(1621,132506923163821),(1622,104580717400684026562592794),(1623,13355960682152842616874),(1625,1085481321395208337),(1636,1135012667066310720),(1638,558496385868226587),(1640,1414190210337841178),(1641,927833342124089482),(1642,8707921672962785788105),(1643,1085497266461343889),(1644,1058466323049865370),(1645,7674638264415126954119),(1646,12987070831177367224352),(1648,1085480221950484616),(1649,990876590685708428),(1651,104576031409769848825667615),(1654,104576326593708772664172570),(1656,1053962173398212751),(1660,76473450479728548679901355),(1662,1139543212648267988),(1663,113259563843727),(1665,3408064),(1666,105565598990393),(1669,11806208975238041247776),(1671,770184260119650354),(1674,1139543212648169641),(1675,765690006139756583),(1676,16980386000),(1679,123158188458017),(1681,28724166703),(1682,1135030266030170142),(1684,113813212414094),(1687,936862535235526801),(1690,131954281152569),(1692,11806479192865622122528),(1693,128650578780214),(1694,101165338615944),(1696,539804123892523426262806937632),(1697,7748434236364347834515),(1700,8855274878243026100282),(1702,121504424419390),(1703,8892199937223676862494),(1704,123709890822174),(1706,12322906976431257542670),(1710,11142315338119982219311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0214bc2c90f29 0xb0c01a829713ba 0x4406f80f51122 0xd64098b151052) (w 0x11440cf82f51079 0x353439440df806a 0xbdc447801108a2 0x186a01acb15006a)) (q (w 0x2c5401a883d01be 0x221a01ac0351a6a 0x127c2fe40df8a46 0xa5e58a8508833f) (w 0x17ca161cb150c11 0x1a020cfc3a3033e 0x754021834106fe 0x14d424c81050a16))) (q (q (w 0x1bf442c4043800a 0x17a428e8417093f 0x142658a816b0402 0x1ec28483a3093d) (w 0x1e543b9816b1026 0x46c58a87b50086 0xe445358b848087 0x8a658a8228893f)) (q (w 0x892113cb15044d 0x2c541154225962a 0x142658a8c2e8457 0x59a0b1cb1502c5) (w 0x2c540b24167962a 0xae658a82b882cb 0xcaa15dcb150575 0x2c54479432b962a)))) (q (q (q (w 0xade58a82b68bd3 0x17fa15ecb150579 0xa44db45f3962a 0x182658a89f88bff) (w 0x182a30acb150de5 0x2c54086460b962a 0x185e58a8616821b 0x187230ccb150c31)) (q (w 0x2c54312461b962a 0x183658a860c8c3b 0x2312c0290c55 0xa431840018052) (w 0x18c601486328c57 0x1bba319c0291475 0xa419f46418052 0x1b0e01486c2867f))) (q (q (w 0x1b1236bc029120d 0xa433646c58052 0x40601481008cdb 0x18f2313c0290c4d) (w 0x2c54525463d962a 0x1bce01487ea8ddf 0x155a37bcb150fcd 0x2c545e145578052)) (q (w 0x1c160148b068dfb 0x1d0a0d3c029034d 0x2c54330470b8052 0x19de58a86768cc3) (w 0x2efa33fcb150cfd 0xa45eb4725962a 0x1ce658a8aac8e53 0x1e723a1c02917b1))))) (q (q (q (q (w 0x2c543494753962a 0x13e601484f88d27 0x2fea3b2c0291821 0xa44d947898052) (w 0x1f660148bec8f3b 0x1622332cb150cc9 0x2c5435245898052 0x13de58a84f68d4b)) (q (w 0x88209ec0290279 0x2c5436d4221962a 0x32601480c88db7 0x314a3f3cb15134d) (w 0x2c5438d47eb962a 0x1fb658a8c788e37 0x3082238cb1508e1 0x2c5431147ef962a))) (q (q (w 0x1fc658a8c8c8c47 0x25aa242c0290909 0xa461347f38052 0x11860148460900b) (w 0x1d6a407cb151811 0x2c54638475b8052 0x1dd658a8774902b 0x342a129cb1504a5)) (q (w 0x2c543a5481b962a 0x1df658a877c8e97 0x1742412c0291541 0x2c540ab45d1962a) (w 0xb3e01482ce82af 0x1f82051cb150145 0xa43c747e1962a 0x20be58a8d168f1f)))) (q (q (q (w 0x156a243cb15090d 0x2c543db455b962a 0xe8658a83a08f6f 0x1aee58a80290d75) (w 0x171a41ccb1514a5 0x2c5420245c78052 0x1b7e58a86de880b 0x5e21b7c02906dd)) (q (w 0x2c543ee4179962a 0x133e58a84ce8fbb 0x70e0148b150385 0x62e0148b150315) (w 0x1572421cb151a81 0x2c540f5455d962a 0xa416f41eb8052 0x36601480d885bf))) (q (q (w 0x124a196cb150659 0x2c541434493962a 0x13ce58a84f2850f 0xf320bdcb1502f5) (w 0x2c5421f43cd962a 0xe5658a8394887f 0x2242208cb150821 0x2c541254845962a)) (q (w 0x211e58a888c8497 0xe0212ccb1504b1 0x2c543654381962a 0x212658a88668d97) (w 0xa22218cb150861 0xa41074289962a 0x83e58a82d88053 0xce20becb1502f9)))))) (q (q (q (q (q (w 0x2c541f242d9962a 0xf9658a85008673 0x140641e81750f69 0x264368484b90e2) (w 0x1d6004807490ab 0x23322c8c5950b21 0xb8431145958b4a 0x1c4048880e8c47)) (q (w 0x206438a8802901f 0x263c02f8a9890c3 0xeac00184e90d56 0xeac4c740998132) (w 0x1dcc144875690cf 0x2e9446189208513 0x21b60b987b50f66 0x1bc4144880f15f2))) (q (q (w 0x1a1438e84c1069a 0x1aac2ef8617052e 0x1a5c18589bb187a 0x216c004800306c6) (w 0x14c02d80910132 0xe0bb83ab10ce 0x12f428e844d03b1 0xe1d5800309ba)) (q (w 0x19bc2d8846d132d 0xe2c12540538756 0x242cd83ef07f2 0x17c226805b0122) (w 0xeac26084c50d56 0x216c433800300a6 0xeac261847b0132 0x1dc43c387608007)))) (q (q (q (w 0x198c0b2883913e6 0xa029c85b0c3a 0x2f9c6474003828a 0x2884001818d0006) (w 0xa3408086d680b7 0x27a202fc2b90c02 0x24619b87990932 0x1ddc420832f0f31)) (q (w 0x21d40b9817502de 0x21d2048c7b90122 0xcbc42081750c72 0xcdc3cc81510f72) (w 0x142c08840998122 0x17f4275837f06e6 0x21d428d875109ba 0x54404c877702e6))) (q (q (w 0x1ee404883370f32 0x26610487048123 0x4461c88b850ac6 0x63658188c70c19) (w 0x268a0ecc4db055d 0xa0c335424b8726 0x199c16685e301c6 0x6cc33986270cda)) (q (w 0x21c429a879481c7 0x1ed4069817502da 0x1240f64283907a 0x4c2648460865f) (w 0x45428784d906da 0x1a6c32a890f022e 0x1c4415c8611008e 0xa21b6c0fb02de))))) (q (q (q (q (w 0x143c26c8013026e 0x243c08b8163115e 0x3ec0b786550cc6 0x13242e4860e8027) (w 0x40419f8293026e 0x394325864d0d12 0xdc400a80c108c6 0xa7c0b78117022a)) (q (w 0xdac02f80c8802b 0x136409b80190992 0x1bfc0b188af0a1e 0x5432986570cb6) (w 0x18a42e282bb053e 0xdb400987370d36 0x4e246816f01f6 0x16a00ac1010c59))) (q (q (w 0x282014ca2b0752 0x15942cc405f84d2 0x140c34b83070606 0x3061838bc88143) (w 0x1e8a064c0931595 0x2102072c81902ea 0x328208ac7b902ea 0x322405b8cdb00ce)) (q (w 0x184c28188ef0192 0xe02064c50311de 0x132c40a41178386 0x58447e843e8527) (w 0x28743c482de867f 0x220c331890f02fa 0x5821b5c4cb0fc6 0xabc41641618d52)))) (q (q (q (w 0x1c921b6c4c50996 0x1b641fd83e3077a 0xb2c19543718c3a 0xd4c1f342cb8522) (w 0x4e440c4393810a 0x40416f43ab9066 0xf841f1801b06ca 0xef60be8133094a)) (q (w 0x1b5a081c6270205 0x5f43c483ff0906 0x23ba1f0c61d0cc6 0xaaa12ec25d04b6) (w 0x322155c107006e 0x182448640c984d6 0x5dc164816f064a 0x5be0b78b610022))) (q (q (w 0xf9e228814119b1 0x90a230c69d0579 0x5bc139446381ea 0x1af442d416f8a06) (w 0x129607a884484e7 0x4bc09c86870ed1 0x8dc0ed80710cba 0x72417a87610466)) (q (w 0x3ec06082610666 0x5bc225817702d6 0x43c42240c18236 0xccc15f80110c12) (w 0x24345b487a304c2 0x5dc19280c105ea 0xc22060c16f0896 0x20840088845057e))))))) (q (q (q (q (q (q (w 0x3043d680fb05ea 0x3060b7844b02ee 0x185a087c7650321 0xaea0e4caf908c2) (w 0x3ec30b869d15f2 0x46c22582c90f5a 0x5dc0b780c110b6 0x8046a889f68183)) (q (w 0x28cc6a84261892e 0xcda130c2610a36 0x131400884f10e72 0x30434b816f0896) (w 0xcde31386c88613 0xb240b587eb0ee5 0x5ac3f587b482d7 0x146c19184810592))) (q (q (w 0x112c06086970612 0x20ba060c17702de 0x1d415d809f0312 0x1a7423f80f5020e) (w 0x2a2c30b8465057e 0x17f41b9837f0a16 0x137428f80950c92 0x5dc0b5c4990a36)) (q (w 0x5be06085350182 0x1f92121c7890485 0x1b72184c303060e 0x9e444982150e96) (w 0x56c42242158a6e 0xafc42d81ad05ce 0xa2c10a8333030e 0xc2c1848afb172e)))) (q (q (q (w 0x2c64183817705ea 0xc0c35583071486 0x90a10ac0c10022 0x6940d5862d0fb2) (w 0x89c11481e303ba 0x1a0d2c6170d0a 0xe608386eb0072 0x304082807508dd)) (q (w 0x2da203ac16f042a 0x6ae18382db0e06 0x30438082db14c1 0x14a42338a6083c7) (w 0xc1c01c81e308de 0x304181816f042a 0x78c0d5812283c7 0x304183803900ea))) (q (q (w 0xe6181816f042a 0xee24d81070075 0x9d413780a11781 0x1c005846e8143) (w 0x39c0508a410247 0x5bc10a80c10072 0x1ee2050c3070606 0x5ce43a877702e6)) (q (w 0x1d6060810700e9 0x14a20f1c3a50b1d 0x39c237833303a2 0x4ac0b782150072) (w 0x48a03ac0c100ea 0x1d45b5812393d6 0x30401c80e70606 0xa8a03ac16f042a))))) (q (q (q (q (w 0x1864160827f0bc2 0x21ac3d68821034a 0x39c09141d18fa2 0x5bc10a83030072) (w 0x1dc0e841238182 0x89e436828883a3 0x7463d681d10ed5 0x2bc41cf847707ed)) (q (w 0x74411386bd00e2 0x17dc11d82970e3a 0xbd44ee885b0666 0x54405080e102ee) (w 0x30403a816f042a 0x6aa01cc1230072 0xe40b782150606 0xc2c0b940398182))) (q (q (w 0xe60b782150072 0x5da03ac23b0d79 0x252442d40a18d7a 0x1c1ad89a88183) (w 0x1b6037806d023e 0xdc15584fb0255 0x23ba070c1070072 0x38601c80e10a3e)) (q (w 0x384091c51f1a3d 0xe409140e18072 0x17f40a9803a8247 0x3cc036403b8a32) (w 0xdc155812b024a 0x48c083803b11de 0x208201dc03901c2 0x28442d406d81ca)))) (q (q (q (w 0x2ec03880930476 0x23bc01b806f016a 0xec01c849902a2 0x24e08d81f28077) (w 0xe401d80a19a3e 0x12642fe851a8077 0xdfc01c81f311de 0x46c68f40e18076)) (q (w 0xe4070803701cb 0x48e28687b481c3 0xfa20a9c0390125 0x146c26e85fd08a6) (w 0x41c092800501e6 0x54e07081530932 0x253c42d855b00b1 0xaac1fc82dd039e))) (q (q (w 0x49407986130256 0x23bc68f80e1020e 0x38601d803902a6 0x2440e389910499) (w 0x1aac30284bb0ada 0xcc424081070022 0xa0c0a883d1025a 0x347c07084950c26)) (q (w 0xe401d815311de 0x125429c80e108ea 0xe40a98d1f01c2 0x2cfc14387488077) (w 0x288459e834881c3 0x216a083c0390076 0x16fc1508327034a 0x56c0ed85fb108a)))))) (q (q (q (q (q (w 0x1a44189873f02ba 0x1eb441a828b0ca2 0x23bc03687d110d6 0x1c403a412d8072) (w 0x32405a80bb10b6 0xec1a480670c26 0xe44778d1f007e 0x326124805880eb)) (q (w 0x1c45828d0f00c9 0x23bc03380c90d7a 0x76c17240658072 0x19442d85bf0193) (w 0x185c31f80750a02 0xd24036828b025a 0x5dc01c88ef0076 0x441a684e1098a))) (q (q (w 0xd240a281070006 0x2d22032c0390076 0x414073834d02a2 0x41c272806500eb) (w 0x19601c88ef1a3e 0x11440a08c9f0121 0x24601c8d1f020a 0x2b94083c11510e9)) (q (w 0x1940488349028a 0x4aa032c0390076 0xfc05981cf08fa 0xc3c0a8811f0016) (w 0xe944a880f101e6 0x139c033805700ba 0xec04881070692 0x19401c88ef1a3e)))) (q (q (q (w 0x8ec3a9828280af 0x2d405983f90c26 0x30f43a4811f007e 0x19c1d7805d074a) (w 0x17601c88ef1a3e 0xc4203ac4e500e9 0x11446a18075054e 0xec02e834901ce)) (q (w 0x17dc01c88ef1a3e 0x5140a0834880bb 0xe4032805700ba 0x126401640578076) (w 0x1f24356816d0772 0x1a1a016c03b0072 0xb602b802d028a 0x137402ec141097d))) (q (q (w 0xb602b802d08a2 0x49c092803d12e1 0x142c0ea8b6680af 0x19624c803b020a) (w 0x1ab400781710f91 0x1d8409c883e801f 0x46c01684b702e2 0x1fcc3dc40758072)) (q (w 0x10ec26284f106c2 0x1e6c3d189e90a36 0x34c24c80750f5e 0xe408d81f30c92) (w 0xdcc231847e80eb 0x2d8c4f4843b08a6 0x1e941d5876300f2 0x192424c802d00ea))))) (q (q (q (q (w 0x46c3b381f300ca 0x114a03ac1770072 0xd1c1e783d319c6 0x2ce3e0850a8123) (w 0x24604880db08a5 0x1f9a069c03b06bd 0x12040bb8935058a 0x125447786130662)) (q (w 0xe468f815107a2 0x23c53840db80ea 0x23d40d181ad10b6 0x4414586170d3a) (w 0x23e01c88ef02ee 0x114c16284a508fd 0x5dc01680110866 0x36c01d8349011e))) (q (q (w 0x1d401c806d01a6 0x113c048811e811f 0x414285847f007e 0xb406980db011e) (w 0xe403a88ef1a3e 0xeac430801080eb 0xe403a87a5005a 0xb41d5886080eb)) (q (w 0x23e00880390f4a 0xe1c522847d00ad 0x301c3f985d5020e 0x1c6c39785070912) (w 0x23bc4e1854b052e 0x1e6c3d78d1f01e6 0x15e01c850102ea 0x68c248836512a5)))) (q (q (q (w 0x76c55b82310dce 0x1a4437c871b053e 0x103c04b823b064e 0x156c2a5885b0b6a) (w 0x186438e872f0e0e 0x1eb44388139052e 0x23c02b87d110d6 0x1084358815108aa)) (q (w 0x1e7c085841b084e 0xe468f88ef00da 0x15e03a83f9005a 0x15c212819f03e5) (w 0x23ba02bc03900ea 0x1d601c81f3178a 0x216a047c0570a3d 0x25c42d40919966))) (q (q (w 0x26fc591898881a7 0x4bc3aa40db812e 0x113c07682a51a86 0x3c408f8011024e) (w 0x179410683490ff2 0x98c0ed8a3917a2 0x1b401d82370472 0x15c03a80970072)) (q (w 0x36c14189530346 0x25c1f983f5069e 0x15c03a86190e0e 0x1f7a06dc039011e) (w 0x49c15f8177035a 0xd8c076c10501ce 0xe430b869d0076 0x3b442d411590b6)))))))) (q (q (q (q (q (q (q (w 0x8ec6ae802a81db 0x19c29380b70e92 0x216c08a80ed0692 0x185c342869d01b6) (w 0x1b402b80750076 0xd22015c039011e 0xd0401f8a650faa 0xec01c808f0056)) (q (w 0x2bba015c05700ea 0x1a0c2a381db0a42 0x190c3de8071069e 0xfe0d686190e0e) (w 0x1d246ae88c50d95 0x1a140bb81ad007e 0x1bc036885b0c2e 0x1d424d8495023e))) (q (q (w 0xac24c803900ae 0x41c4b78282807f 0x974006830d0022 0x1d241c4803d04d6) (w 0x1fe445280b5016e 0x1a41a4803f012e 0x47c03784810076 0x15c03a849b092a)) (q (w 0x39401c802b0932 0xae02b803900ea 0x2f1201fc0390141 0x432034c03f00ae) (w 0x2f4455a40758bae 0x291c2b783a70692 0xafc03a85750ada 0x1aac01f803b180e)))) (q (q (q (w 0xac01682970e5e 0x23e01c80690bae 0x17e2050ccd5137d 0x28414140db8bae) (w 0x15d43558057011e 0xa5c39f810701b6 0xe4034802d0056 0x13dc49f85ee811f)) (q (w 0x173c22182850e16 0x148c2be857f068a 0x1a640cd87490eba 0x28601c85d71a06) (w 0x170c135827103fd 0x179c12685490506 0x1aac02b808f0902 0x2842ba85d711de))) (q (q (w 0x1cbc083873f01b6 0x1e7c0158731052e 0x1a401c806d005a 0x28631a86c4811f) (w 0x19e42e785db0bb2 0x28d41a881770516 0x225c29185790af6 0x14bc30c87070a96)) (q (w 0xe9c059834881cb 0x23bc01d856d148e 0x3942b140b38072 0x1b92072c5230722) (w 0x17bc22f84910cda 0xc9c1fe84010fd6 0x2d142d7886b106a 0x1d2405985751432))))) (q (q (q (q (w 0x1aac085854b01ca 0xa5c397871d0f3e 0x1cc468186990336 0x1a401c806d011e) (w 0x212c016802b007e 0x26fa059c0690072 0x158c2ba89350686 0x13fc3a485230722)) (q (w 0x1e7c35580270852 0x9e3988d030336 0x33c41db87b1016d 0x15d442d83d7061a) (w 0xe44657856303ca 0x1e7c03687490a46 0x164c477806f0e62 0x125424d8151070e))) (q (q (w 0x66c04780270166 0xb401c80691a06 0x9e01f802b00ae 0x8ec3d8807104e5) (w 0x3c408c80bb016a 0x9c008402b80ce 0xb6135885a804f 0xf405d81cf0255)) (q (w 0x15e17e8026807f 0x1822034c27719c1 0x15d42408293127e 0x1d240f185710f3e) (w 0x544034884b050e 0xf40a180110936 0x23bc68f80570016 0xe40138301020e)))) (q (q (q (w 0x15c42ba810c80db 0x442eb82870e92 0x347c01e80691096 0xe447780570016) (w 0x1ce2034c039020e 0x2ce64a808f898a 0x5dc1b9802b007d 0x41c05980f3023e)) (q (w 0x2c180806d00d2 0xbe4477801100ae 0xae01c80271a3e 0x1ce43cf84cb0e45) (w 0x212c00885d701c2 0x10414b872f0072 0x3cc0aa811f0056 0x41c03680690166))) (q (q (w 0x2c00888ef0602 0x9c01c8d1f05f2 0x6b4352402b80ae 0x216c11d8177007f) (w 0xac0ed81f700aa 0x9c17c800b007a 0x15c01c88ef1a3e 0x34f40e781968017)) (q (w 0xbe40ac800d007a 0xd2409f810501ce 0x347c013803b0016 0x2e02b803911de) (w 0x47c006829501d5 0x4140738b49007a 0xd240a887d5027e 0x15c005806700de)))))) (q (q (q (q (q (w 0xec01c8d1f11de 0xaa4093400b804e 0xec0c9810501d2 0xe2a015c00b0932) (w 0x10aa020c189029e 0xb7402081050706 0xec01c851b0a3e 0xac0058499004e)) (q (w 0x414235842a8057 0xec28d851f0082 0x1264015803d004e 0x19428f402b8016) (w 0xe424c802b001e 0xe4049800b0076 0x42c049400f8016 0x2a015c0390016))) (q (q (w 0x22b438c403b8236 0x7f442d883b179e 0x1d9c1c581db03ee 0x50c3d282c70012) (w 0x2c01d83011082 0xe8c01c8027001e 0xe401583b90932 0x67c190402b8016)) (q (w 0xee015800b0072 0x1a140ed8bcf10b5 0x46c30b838b1506 0xe419081430c92) (w 0x3c004800b004e 0xce2004c03b0056 0x12e41da400b8492 0x14ec42d400f80c2)))) (q (q (q (w 0xae16d8c82804f 0x3214521856502ad 0xc0c01583330476 0xa2c17a88268057) (w 0xae408830b0056 0x1bd43a0874707c1 0xac0084039852e 0xee04285568057)) (q (w 0x1a740388c930579 0x1c6a020c6170be6 0x18a202ac6fd155e 0x222c14b872f0422) (w 0xac3c988110616 0xac30f883a8057 0x196099863c80af 0x19e00c801b0ced))) (q (q (w 0x1a6026804f0ef9 0x1b60e081bf0449 0x216a037c1f110b5 0x47442d4093871e) (w 0x2d603481648167 0x216a05bc25b0329 0x22a442f40bb965e 0x3963f8876081c3)) (q (w 0x1bf2073c25f0edd 0x5fc11540e9881a 0x95c22240eb8302 0x17e2076c5090656) (w 0xf6c25741058542 0x127c43b41078e4a 0x205a085c7130a56 0x18f408384cb06d6))))) (q (q (q (q (w 0x43630e866302ca 0x1b5c1c887dd0201 0x198c0be880d1022 0x1e2408541158c3a) (w 0x131c50e81150072 0x1d744878747020e 0x594042863d02fa 0x40a01cc61d0cc6)) (q (w 0x201a083c28f05a6 0x20c440e884f067e 0x201c69c885c8217 0x18b208cc831103a) (w 0x104c2f4411d8f12 0x26c42a412584ae 0x4ce2788a3c825b 0x5061fd84d30a21))) (q (q (w 0x47c01784690839 0x205a017c4e314fa 0x1c920a1ca63149a 0x207441088290806) (w 0x53e21f8816828b 0x546296852f1431 0x287436284830f1d 0x3fc0b341538282)) (q (w 0x5fc4c287da82ab 0x17cc01d863c82af 0x3fc07e86308077 0xb8c15e41598076) (w 0x5763db885e82b7 0x202c4038c3b0071 0x1bb40cd88011012 0x1aac2dc861d1a06)))) (q (q (q (w 0x1be201cc5a50bee 0x26f42348c9f025e 0x76c40084e719fa 0x5b601c86ab0d6a) (w 0xe0416882e30eb5 0x1754302857516a6 0x174c2e6828f050a 0x34ec27389ff0882)) (q (w 0x202c40687bf1022 0x5b430c89791002 0xe632f803909c6 0xaa407880250955) (w 0x1e0c3178bd106da 0x4c132826b045e 0x10fc35786e9041e 0x1f0c41088011a0a))) (q (q (w 0x2bf435a881f1046 0xab41c48ca7075a 0x240c1d48a5f0b1a 0x2c9a009c0390d56) (w 0x26fc13283790152 0x33f415783431236 0x1aac4818afd0b1a 0x9467c8386804b)) (q (w 0x1aac48183a90d6a 0xb92012c6ab194e 0xa2c21f86af1182 0x1ad40ed8013004a) (w 0x2002009c0390d56 0x9630b86b7087e 0xe24054c8a3063d 0x158c3ee880482db))))))) (q (q (q (q (q (q (w 0x1d0405180170efa 0x158c51b83c702df 0x6cc33886d682e3 0x150446e82530aa2) (w 0xd3c3b584550cee 0xfcc1fb842708f2 0x66c0b88389071a 0x1adc03880170e0e)) (q (w 0x1d0430c8d030dda 0x21ac30e86170146 0x16944ac885f10de 0x150425189c882e3) (w 0xfe41a787250dfa 0x5bc1c483f307ee 0x1b6c38389790336 0x104403886191a06))) (q (q (w 0x202461d88111a76 0xe42d285f702e2 0x216a0b7c0250026 0x197c0b7417181aa) (w 0x11fc2208a0282df 0x59c07a80211a76 0x11e42d383f500e2 0x1874331812f0696)) (q (w 0x85a0b9c61912f2 0x6dc1a5891b175e 0x216c47384e7126a 0x1df42b181e50aea) (w 0x5cc0b280711a76 0x5b4408861d0cc6 0x1abc0cd843f09c6 0x940b782971a06)))) (q (q (q (w 0x272009c0390026 0x4bc0b440398882 0x120c2018632813b 0x10c4409873b143a) (w 0x4c2fb8807101a 0x10fc14b871d0dea 0x7b20b4c2970d5e 0x29342ed82071036)) (q (w 0x5f440587230eaa 0x3844358851145e 0x1abc009816910be 0x187433182970e5e) (w 0x17242d48c7e82d3 0x12c431d84c70b96 0x1cbc0258049146e 0x1c1c30e86ed052e))) (q (q (w 0x1ae41cc416d8c32 0x209404687dd0c8a 0x5c0b6833b02df 0x28c3a086db024a) (w 0x202461d88130a96 0x10fc14b880d0f7e 0x5ce1ec82970d5e 0x176c1278255065d)) (q (w 0x1c8c52687550c9e 0x21ac43880a31016 0x5a40b9885f01c2 0x157c00982970e5e) (w 0x12243194173804a 0x1fb40bac71d0906 0x100c4118297028a 0x17dc0c4c829103a))))) (q (q (q (q (w 0x2f7a0c9c0130abe 0x4942d7876107f2 0x15b42ba82970e3a 0x152c0c985df0752) (w 0x4c0b986ab1052 0x65621f88128327 0x18ca0cbc6510d5e 0x1fb439d8a1d0906)) (q (w 0x201a0cfc1510806 0x17dc0cb819f087e 0x1bd435780130abe 0x65e0c986510e3a) (w 0xd4096899b0da1 0xa2096c3a90006 0x152c2d783f909ce 0xea42b68575025a))) (q (q (w 0x194438e81970bbe 0x4c0b986ab0326 0x1abc21f880a8053 0xa601488210ca2) (w 0x4b6009865f1025 0x1b1407187890075 0x150452483530dae 0x5fc12782550496)) (q (w 0x1dd4241854b0a46 0x100c3f6873b10fe 0x940b4812d02a2 0x1bd421c810b143a) (w 0x186438382970e3a 0xee0098d030336 0x2092085cd350c3d 0xfdc02283890fba)))) (q (q (q (w 0x1c41ec821b12fe 0xbac03e8106825b 0xd3c096885b0742 0x10443a08a3500ce) (w 0x20443df88091a76 0x185c31f86190e0e 0xec012810b024a 0x10fc0098029052e)) (q (w 0x1b5a01dc2970d5e 0x29243ee81010886 0x2ed41258ce706a2 0x1874376885102ba) (w 0x21ac3e8886f10be 0x30ac031885a820f 0x7c03881a3020e 0x28d4051887f069e))) (q (q (w 0x384437882110e2 0x1c1c01d895910be 0xa4681819b0c32 0x120c320403b8026) (w 0x211c50e8a4900c7 0x209c1e2881d028a 0x41e14b86f51046 0x93c12a801f01c5)) (q (w 0x101451a824b1492 0x21fc50e84030e76 0x2044403880d1a76 0x225c0cd82970dea) (w 0x38e30c87070a96 0x120402b85230339 0xb1415c847101ea 0x42c2a580e30516)))))) (q (q (q (q (q (w 0x244c2fb8439020e 0x66c30c89790e0e 0x128400980291a06 0x26c64940578076) (w 0x204c368885b15ba 0x244c01a84391a6a 0x2b6201ac0030c32 0x1c9422a84891492)) (q (w 0xf641fc86b10dfa 0x34bc19d885a81c7 0x28d41a7801f01c6 0x20343af8d3b10fe) (w 0x494681819b1022 0x197c30c8707052e 0xa402b8025006a 0x35201ac03b0026))) (q (q (w 0x216c2da85690476 0x214400583dd07be 0x15e03882970e3a 0x15c0018c2b0181) (w 0x152c0b281a300e2 0x21c404e8a3510fe 0xd44ac886f1042 0x1c1c4bc819b0076)) (q (w 0x187430c8d030cc6 0x432009c0130052 0xa630e86ed0272 0x167201ac59d0bf1) (w 0x1bdc2fc87bf05a2 0x175c69c81411166 0x9408c8143029e 0x1cfc37a86af0b4a)))) (q (q (q (w 0xee2af8013052e 0x17ec2fc82d11655 0x175c4598a630dee 0x15e41087d110ea) (w 0xa5c357873f0076 0xee2d2855f0026 0x27614b86af029d 0x134c10587cf0b0d)) (q (w 0xc642fc84f705a2 0x175c53188b30dee 0xa5c39f86af013a 0x15d406d814e81ab) (w 0x9406a83a90ada 0x1cfc357855f0d56 0x1abc39f8057052e 0x16942af8013052e))) (q (q (w 0x2ac3e240258076 0x17ba01dc00307ce 0x1cfc24184890b8e 0x175c14b824d0e5e) (w 0x1f0c414882d0a96 0x1efc24485c680af 0x134469a82c5049a 0xa5c18c861f0e7e)) (q (w 0x94009809d0bae 0x152c1e6880a8157 0x2ac43888750bae 0x1052012c013004a) (w 0x2054392857d0316 0x1afc39481530d26 0x2ae345868d0d1e 0x334055843f0521))))) (q (q (q (q (w 0x25e437b85a90b9e 0x1adc487872f0e0e 0x19fc14b86190b4a 0x15c30b85d70c3a) (w 0x1f0c413882d078a 0x4c04e40579046 0xb3416880348157 0xc6430f873f09a6)) (q (w 0xd63eb829714c6 0x20343df85a90141 0xb34168877f1a76 0x1c1c26984d1058a) (w 0x187c01a872f0e7e 0x175c14b86190632 0x9402b85a50156 0x11044c040358026))) (q (q (w 0x182c2e9847101ea 0xd3c40b828b058a 0x222c4478523146a 0x2ae30c89790e0e) (w 0x35644387d706dd 0xa1c43d85230b51 0x134c268820b01aa 0x175c37b83190bf2)) (q (w 0x2ac53188b30382 0x1abc397873f0e0e 0x15c01a82970c32 0x28201ac0250026) (w 0x1dfc0e08a4908b2 0x187c39c86f70b52 0x1cbc39f87070336 0x340c531867f0d5e)))) (q (q (q (w 0x21d42eb86510c32 0x21bc41087d110d6 0x4c012803512b2 0x9603d8b6c8027) (w 0xee201acd050c3d 0x15e00982d30c92 0x186448980250159 0xd400980570c92)) (q (w 0x14742ba8198804b 0x152c27884b31546 0xb4c14b871d0f2a 0x4c012861f0aaa) (w 0x15e42d74025813a 0x52419540358776 0x131449283b880af 0x4c30f873905a6))) (q (q (w 0x9946354013804a 0x1be409783ab005e 0x329c35a8cab03b6 0x9600988190d56) (w 0x206416185eb1109 0x4bc26083aa813b 0x35626288610157 0x66c2b18389013a)) (q (w 0x38e41d89db1a06 0x334407c83890155 0x24c2083c8190412 0x41c54685db050a) (w 0x38c04e84c51492 0x944ed883b038a 0x169442088190f8e 0x185c31f86190e0e))))))))) (q (q (q (q (q (q (q (q (w 0x2760098d030336 0x76401782651635 0x76c37c812f0756 0x1aac65386b51956) (w 0x136c05540e39032 0xa143ad410b8756 0x43631e8691018a 0xeac08580390a25)) (q (w 0x714086810b825e 0x20d407189db1076 0x206441b87c7013a 0x18644bc87071082) (w 0x2760098d030336 0x1fd424186c30e2d 0x1c9416183bb06d2 0x200c3c48b6c81c7))) (q (q (w 0xeec1b484830dae 0x20dc3e387250586 0x14440c86191226 0xe04681819b0ac6) (w 0x66c2b1838901aa 0x14641d89db1a06 0x334408384e70755 0x115449a40d59032)) (q (w 0x210440c813909aa 0xa3c4024107898a 0x1be43488165002e 0x1c5c36081070c7a) (w 0x3540718a490b16 0x206441b80510aea 0x18fc30e86630b4a 0x274681819b0c2e)))) (q (q (q (w 0x2104012883b13b6 0x42c40c40518026 0x340c0cd861912f2 0x154c536818c813b) (w 0x43442d81db00e2 0x2743cb86f902ca 0x276c41d8051106a 0x1f1c30e8663004a)) (q (w 0x4c4208819106e 0x1c40518832804b 0x2faa028c3f513e2 0x1c9437e85af078e) (w 0xd3c00f805107f2 0x152c41b85b70a86 0x1c1c14b871d107a 0x27641888350c32))) (q (q (w 0xeac38f80970bbd 0x33b431d40a3825e 0xea40ed88330756 0x20642b6856f0712) (w 0x59206ac61d0dda 0xd3c05189530442 0xfe420980510ec6 0x3542ba8b450b5e)) (q (w 0x20d40cf8831013a 0x20f42a588190d56 0x198c14b871d0dea 0x9430c87070c3a) (w 0x2102028c0130abe 0xfe402880131a32 0x28e11b885a813b 0x20f42a5809d0b5d))))) (q (q (q (q (w 0x4c01282970e3a 0x144c26d8a9a813b 0x15ba071c12f0756 0x15d407186f903b6) (w 0x20643558051013a 0x2aa028c0131082 0xeac2738c9f0072 0x18644bc8819025e)) (q (w 0x200a01ccd030336 0x1f1c4188a1d07c2 0x27614b86f5106e 0xb7c412848913dd) (w 0x28dc0f281e90202 0x20dc3e380f90fba 0x187437682970dea 0x206404e83d90252))) (q (q (w 0x340c0cd883b006a 0x7c1a782970e3a 0x1c1c2a589db0a86 0x18a04ec0710c32) (w 0x20c43f6873b143a 0x4a407c4063906e 0x79406040ab80e2 0x20cc03180030156)) (q (w 0xd437a8819013a 0xa5c38e8d030336 0x150c0d185b7069e 0x1864383883d0a96) (w 0xe40b280710c7a 0x198c42089db1076 0x8ec0b840638c3a 0x2765a28b570702)))) (q (q (q (w 0xc6c22c807b0229 0x210c5c1835109fa 0xd437687c71062 0xa5c38e8d030336) (w 0x1c1c2a58543003e 0xe431e861d0c32 0x7e41989db1076 0x794060c23910b5)) (q (w 0xd3c00f80ab03b6 0x198c01c816500e2 0x152c2a181a30c3a 0x20644ed86190e0e) (w 0x7142f7401f9076 0x136c30285d5021a 0x20d404e8575003e 0xe40b2807100c6))) (q (q (w 0x20ec2db85430346 0x1c1c0cd805113b6 0x152c38e872f0cc6 0xa5c30e86191a06) (w 0x1f1c4208025107a 0x7e0098819106e 0x19fc220808f097d 0x200a012c12f0bae)) (q (w 0x354418815302b2 0x4d401280db0aea 0x206441b87c70d56 0xa5c39f86f5003e) (w 0xa2c40140258026 0x25e42eb88190b9e 0x2f7440140398c32 0x1fc147863080a3)))))) (q (q (q (q (q (w 0x76c418863b02a6 0x1d42ba856f01aa 0x18f40b280170072 0x1aac27b8833004a) (w 0x175c40c88370f8e 0x198c14b86f5003e 0x123a012c0130c3a 0x20c403c83e307f2)) (q (w 0x15d43b183890752 0x137406d8c150982 0xa5c39f812f0756 0x200a01cc61d0db2) (w 0xe431e864900f6 0x4c00f8025106a 0x161402886c4804b 0x1d454784830912))) (q (q (w 0x152c38e88370f8e 0x93414b872f180e 0x4c00f85d7107a 0xb5c29285188073) (w 0xb3c37d828b050a 0x12fc2c185850882 0x4bc1d584dd01b6 0x175c40c88370f8e)) (q (w 0xa5c39f872f0e3a 0x20d4240861912f2 0x4841d1884280a3 0x3d441a81270256) (w 0x3bc3e440638c7a 0xf401b842b1636 0x49c0958519184a 0x1bbc42d876317b6)))) (q (q (q (w 0x5940388831160a 0x299c20b8b5a806f 0x1e1403184dd006e 0x59407a811300e2) (w 0xe441a80510c7a 0x9346038481057e 0x17dc3558025107a 0xa5c397801f0bae)) (q (w 0x2214009861d0cc6 0x4c40c801f0bae 0xef439d40138022 0x11e41fa401f8806) (w 0x1ac44a5811e804b 0xe618d8606806f 0x108c31b872d0acd 0x1d943fb8692807b))) (q (q (w 0x14614b86af0dee 0x1c7a031c07102c9 0x5d4392407580e2 0x18ca03cc2970fda) (w 0x4a047c33d0786 0x2140b340138012 0x27609a855701ee 0x552055cd491039)) (q (w 0x5f408040d5810a 0x198c2dd83530fba 0x1bf419687250722 0x207405588270c3a) (w 0x12f2055c8230f86 0x27b426040e3898a 0x41e1c4895c81df 0x6143eb8be10fc5))))) (q (q (q (q (w 0x4bc343410b8302 0x2bc42d410d8c7a 0x202c1858028822b 0xa640088071012) (w 0x4663ed805f0ef5 0x204c5de8be1102d 0x21ba090cd3b1022 0x6b4605402b8056)) (q (w 0x484092c28b0f0e 0x1a1430c891303ca 0x486015830b0c2e 0x4b6122823f0f39) (w 0x48642d81210021 0x174c48b844101c5 0xe5450382e30712 0xac008812f1a76))) (q (q (w 0x25e414b873f1026 0x205c30d819b0c32 0xfdc50b8a1081c7 0x201c2a58a7a8283) (w 0x281c0ed83890282 0x2bc0158d3b072a 0xa5c38e88130242 0x44038861b0336)) (q (w 0x205c07181650243 0x38e185861d0cc6 0x38c2088121102d 0x116c22440e38616) (w 0x148c090c5d30b9e 0x3fc0a0c5570dc6 0x4c409c861912f2 0xe020a1c10b0516)))) (q (q (q (w 0x173c298857b03c2 0xaf400c862b0a46 0x42c0a185f316da 0x4d430c89791226) (w 0xa2c645828b0262 0xac008861912f2 0x6c4a9401981c6 0x42e07f81b10be6)) (q (w 0x1d0c39d8b550119 0x23631286310c8e 0xc2c0718019107d 0x38e1df83968033) (w 0x32200cc0090031 0x2dfc30b863f0516 0x50e00c86ab016e 0x232064c0c916fd))) (q (q (w 0xc74042889506ca 0xe241d488070862 0x204c61d881701de 0x1b640a1880d0f7e) (w 0x1aac328861d0dea 0x4d409780190436 0x120c63f40858262 0x1864383810a811b)) (q (w 0x216042801081df 0x23e204808f0e49 0x322042c30b0109 0x1aac185880b0516) (w 0x4430b863f016e 0x1be2042c019010a 0x1aac05b8b7f03b6 0x201a064c019010a))))))) (q (q (q (q (q (q (w 0x17dc2af81d3033e 0x1c438a88130192 0x1bd438e866302ca 0x21400c86510c3a) (w 0x20fc40540c98022 0x1622064c0850192 0x16bc263848904a2 0x2f8c5aa89ef0b6a)) (q (w 0xf640b6816f0826 0x1c7437a80290a96 0x1efc40680170ca2 0x1c5440588090db6) (w 0x18f430e866302ca 0x1c54409855f0436 0x4406480850032 0x1b1c5d982bc8053))) (q (q (w 0x7041608ade810b 0x1a0c35e8add03ba 0x155c3718121035a 0x4d4098815f01d6) (w 0x128430b868512f2 0x1aac2ef808501fe 0x1864489828b0032 0x32638a802910b6)) (q (w 0x302c0ed830b15c1 0x244c42d81391326 0x1aac30b86850c32 0x6406487150516) (w 0x1cea064c0110052 0x177c4038b770e4e 0x42e42d812f1876 0x18c2074c48901d1)))) (q (q (q (w 0x3a436286cf0fba 0x202436d803708aa 0x20c03e86430bbe 0x594403875f00e2) (w 0x1b64085855d1072 0x194430e86f50cc6 0x203442d855f0d56 0xa440588130f7e)) (q (w 0x1a0a00cc0c90032 0x62014c1ad02b6 0x4640a040198012 0xa2c2d280ff01f6) (w 0xaf2064c1310272 0x25e4064804116ca 0xa2c13486191226 0x42e00c802b0193))) (q (q (w 0x8d408cc1db0c75 0x584331816500e2 0x64134828b0216 0x5e404e84848217) (w 0x2034403847306e2 0x1874331875f0f7e 0xe04071877c813b 0x1b54371812105c6)) (q (w 0x4e430c897901ee 0x1df2071c131026a 0x6e40ed80310252 0x17cc0388235046e) (w 0x2741ec800301c6 0x9a461d805f0f02 0x2b62018cd3b0f7e 0x2c0c22a83bf06ce))))) (q (q (q (q (w 0x11e41c0877d0cee 0x8dc0fd81db0346 0x1c400b8473046a 0xc431e81650dde) (w 0x187430c86630e0e 0x42c4068d3b0ebe 0x4400c82690056 0x38e02f878a8063)) (q (w 0x59403881191311 0xa2c06481610cc6 0x2b045a189c48193 0x42e4bd838081ef) (w 0x7ea064c0c901ed 0x4207bc427012e 0xac00c80310192 0x244c0f281248063))) (q (q (w 0x32630b86850c32 0x27ca08cc85b0022 0x1b2c5818b7706ee 0x364081412590b6) (w 0xe5c40b86c70f1e 0x4c42ab86d50616 0x1efc4068139026a 0xe041df86510dea)) (q (w 0x160440340d983ca 0x6bc06c855d00a6 0x15d43838685024a 0xe0430c86170efa) (w 0x46442d81e51a76 0x6401580310022 0x8d466982328063 0xbc0dd82e503b6)))) (q (q (q (w 0x38c145826917b6 0x4e409780310032 0x36635586170c7e 0x244c2f98b790579) (w 0xafc56040e38c32 0x36413482b10233 0x64134828b01c6 0x6ea06cc0110c2e)) (q (w 0x2a655d83a90152 0x36600880d90e29 0x2a404e811900a9 0x1e04246812f04d2) (w 0xc461d86ab00be 0xba202ac0d90032 0x594038823503b6 0x187430b86630c7e))) (q (q (w 0x15602a801904d2 0x112422b84590585 0x7040c882a10ba2 0x1a0c35e8add03ba) (w 0x1b8c090852b035a 0x57c07585570c56 0x4d409c828b01fe 0x18644bc89130262)) (q (w 0x264a04ec6170d0a 0x216c04282bd0bbe 0x4e430c8913013a 0x1c5414586ab10b6) (w 0x216008803100aa 0x15d400e81070ad9 0x1b1c0a980db0aae 0x203461d85df100e)))))) (q (q (q (q (q (w 0x194439f86f50f7e 0x1b643558ca7102e 0xfca04ec85b0c3a 0x177c213880900d6) (w 0x594403875f00e2 0x1bb404e855d1072 0x329c30e88170cc6 0x214008885b0d56)) (q (w 0xc6018801900aa 0xac05780c910b5 0x3ec07140559016 0x202c134805f0f1a) (w 0x18b42ba810480d7 0x77456e81c10ade 0x1cfc48986bd03b6 0x18645e987890d46))) (q (q (w 0x72457c8875052e 0x1ac42d8ca70bbe 0x1f44435813501c2 0x154405828b0d56) (w 0x202a00cc0190062 0x4400c80310e2a 0x2ac09e40198012 0x200407e80ff1042)) (q (w 0x1f0c41383c500d2 0x2c0c1b383548063 0x1df202ac8271092 0xf94254818f0e0a) (w 0xad42e785d30242 0x1b2401883d900aa 0x3f400086270dc2 0x20043e1882301fe)))) (q (q (q (w 0x1a430c89790e0e 0x262018c827078a 0x174c3be8563051a 0x12fc26084410712) (w 0x2ac39d881f098a 0x1bd44108801103a 0x66c30c8979052e 0x19c1e288290c36)) (q (w 0x15600c88270be6 0xc020828d0279 0xf1403487c30942 0x10641385f300ce) (w 0x27bc5aa848905bd 0x207c03288250202 0x19c02a83d90082 0xf1403480310be6))) (q (q (w 0x208440087c31046 0x20a414b86f5104e 0x44097821b0032 0x10643f88268063) (w 0xa6c1c0862b17dd 0x252429981db008a 0x68c0d482370472 0x209c3e188230082)) (q (w 0x3fc41486190e0e 0x1c4400863d01fa 0x1874331803102ca 0xd52018c0110032) (w 0x11607f80fd066e 0x20c14682810bfd 0x186448985f3057a 0x1864383804080ab))))) (q (q (q (q (w 0x216c0088801035a 0x2400c88290062 0x11409b80528063 0x20043e183d91796) (w 0x1aec2828d548083 0x10440e8c6307fe 0x209c41087c31046 0x86c018861d0db2)) (q (w 0x6b442483670a92 0x186438388811002 0x14a020c0190022 0xf645e5804500d2) (w 0x86c1e288270f86 0x6b442483670a92 0x186438388811002 0x1574034813c80a7))) (q (q (w 0x1f0c0208053103a 0x441e28031104e 0x6440080fd01fe 0x10402f885a8083) (w 0xc440080fb0f06 0x2f2c3b040418032 0x220463180770a92 0x76c0858b0280a7)) (q (w 0x9a411b82350346 0x17cc038805310b6 0x1c1c41380110082 0x2401880190c32) (w 0x81c315867a8063 0x57c34186bd009a 0x1b5a020c0fd01fe 0x207c22a86db01d2)))) (q (q (q (w 0x190c3c485df006e 0x594038807d18c6 0x86c10c87610082 0x157c41087c31046) (w 0x198c41486ab0062 0xde00c88010c3a 0x1c1c074804512a5 0xec40f40538c32)) (q (w 0xf64029803b826e 0x200441488210f86 0xc401b885b0032 0x13c31884f880d7) (w 0xc741b8801f08ba 0x1ac40e88470e76 0x20843e1882302be 0x1bd441480310abe))) (q (q (w 0x187436c8663052e 0x6440080fd01fe 0xc0c5218afa80d7 0xf6402980730ec2) (w 0x1e0c41488210f86 0x216c05b880101f6 0x1ac0b28031006e 0x14e00c861d0cc6)) (q (w 0x21631881530311 0x594029881d00fe 0x20843e1882300d6 0xa5c37a80310abe) (w 0x3f407f861d0cc6 0x23a029c0191002 0x1d82035c2970e3a 0x1cc047c23704ce)))))))) (q (q (q (q (q (w 0x1e2401d816500e2 0x117c2eb806b0dae 0x208c38480e90fd6 0x442af88210f86) (w 0x198c14b872f1052 0xc401b885b0c3a 0x200402982b30346 0x13c18e403b8032)) (q (w 0xe6a035c07f02ca 0x57c00f831d06e2 0x1b6403582970dea 0x23a00fc61d0cc6) (w 0x7c0b2866500e2 0x211c03586250da6 0x14c0d1803b103a 0x3fc07e803710b6))) (q (q (w 0x208440087c31046 0x198c41480310abe 0x7e00c861d0db2 0x20b45f180ef1049) (w 0x1bd441087c30616 0x1c7c40f80650436 0xf640188071025e 0xa5c2f9863d008e)) (q (w 0x7c00c88011052 0x7fc18585a2806f 0x216c0bd8643060e 0x1aac018871f006e) (w 0x17cc038812f0022 0x21201bc01f0c7a 0x1d8413380e3051a 0x318c3f880d510b6)))) (q (q (q (w 0x17cc0238037103a 0x1f0c411801f0c7a 0xc42af88211002 0x198c14b86f50022) (w 0x7e00480190c3a 0x200407d878300be 0x1f450a40378032 0x20b40b286db1412)) (q (w 0x177c6538041103e 0x1f0c1ec803710b6 0x1aac018855f1042 0x18743768663003e) (w 0x6440080fd01fe 0x216c020855c8077 0x1f0c01d881d006e 0xc42af80191002))) (q (q (w 0xde51682ba8063 0x200413482370346 0x1c430c8913003e 0xee00c80310be6) (w 0x109c2a482d507e9 0x318c03b87611796 0x1c401d885b035a 0x186438380310be6)) (q (w 0x2400f80191002 0x5aa00fc0950033 0xc600c807b0e7a 0x43201dc64900f5) (w 0x2400c80ad0062 0x14e08d80188063 0x64056816b00f5 0x188c072884e8033))))) (q (q (q (q (w 0xc4029801902c6 0x2430e8663003e 0x1c7c04b8ac88033 0x1f8200fc0030752) (w 0x17d2018c0a50616 0x243469287910b56 0x1cfc19286bd0616 0x189c3224053852e)) (q (w 0x17d200bc0170116 0x15d4630805f9a4a 0x1ed42138cd717aa 0x5c35e80530476) (w 0x1eac09d803110b6 0x64061879b0f46 0x1cfc30e866307b2 0x682029c0a7052e))) (q (q (w 0x1b411f812d0c6a 0xa7414582e311b6 0xa40d682bb057a 0x1ed4018813b10b6) (w 0x1ebc3cd87a30f56 0x185c34e86850032 0x1e8a014c6190e0e 0x17c3dc406b8032)) (q (w 0x109c66b8bd50aea 0x1cfc00c802904f2 0x7c029855f052e 0x99c102401f825e) (w 0x30c00b4029812e 0xdec15e4017808e 0x7940d68683002e 0x1ac001802910b6)))) (w 0x1ecc3cd83d9014e 0x298032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,98967590600839),(4,33),(5,508942495175147551),(6,98967590600851),(7,1053958324973297819),(8,114),(9,12886425631),(10,247603725516224686323537100806),(11,23575307996205114928005135),(12,12953534495),(15,4766920916564774846009519513010203),(16,14563565622),(17,1085497817961980074),(18,1085484072321990798),(19,8892384591956231036974),(20,6288126399266729834636756153458715),(21,128657894416490),(22,132503030603822),(23,9335137998014543954074),(24,8265123235855262285854),(26,111234531356220838533414989),(27,11437850617188719050774),(28,1139534413668950073),(29,1085491208945655831),(30,9298244509317771944078),(31,30239791374378),(32,262460819782238566385962934295),(33,131956496031856),(34,193140409412957761349448032266),(40,2535548808111094594869020619587599),(42,156547669236452464418905822690118446866454),(43,4612208495362153316384),(44,12885426223),(45,8670960626971927199878),(46,120960977617043),(49,1288108110657085466),(50,409845160357314579),(51,63229099368455),(52,58830448975883),(53,12953534522),(55,102815948431406),(58,1058466322848104463),(60,307043285808338578370013552672),(61,1013393482733314071),(70,7261360159862230859972568775491656),(72,1085481321059459118),(73,11610996782),(74,1843407),(80,247613398103517349159771635746),(81,96768164479022),(82,106114617384990),(86,1843254),(87,1053965471060451424),(88,1053947873034969143),(89,1058448727105191982),(90,86442144147048117584379915),(92,1085496166010282159),(93,1058470170803527726),(95,13208386732862774632495),(96,93469629595694),(101,2028471242300489109506482273075206),(103,15772237867),(104,138546317778974),(105,113809185431598),(106,10551893424771143294983),(111,1080992561147805795),(115,132503701938349),(116,62128917127200),(117,166029410197518),(118,11806780977474989203488),(119,508936996610367495),(123,1085481321462358161),(124,7084067697090454093866),(129,16321753051493542756696070),(132,16174915777),(135,2028369720335754596056372753874959),(136,60149737269758787654810196241998233606),(138,1053965471059804206),(139,2515303549404298113320173177192482),(141,1843345),(142,2028377149487147582856308617043978),(143,14228750536),(144,111838108831314865574789138),(145,13873086582484793491486),(153,139103322103953),(165,139103322218696),(166,995409878670516360),(167,1441290427545690144),(169,123323420671525002857275424),(171,11142914320168420458531),(177,1288047087694594070),(178,1288047087694594062),(179,1288047087694561294),(181,1013416029299277879),(187,442401),(189,67707889516584074394066966),(190,10551947481160811274251),(195,810744701695393960),(198,63229100097574),(200,14905419600110310195234),(202,1441283829670617120),(205,3416427),(211,30225064163442769520640010),(218,792729753027199111),(225,20605366681673886991663950783471468578),(235,945868085222645907),(245,1193225997353045569094503711557484119368810506),(247,10994736881380184383498),(256,15101272268),(257,14020088509202183315548),(265,16980517037),(276,1360113478899384334),(277,1360112928808026126),(294,7785554008),(297,1441187617638187025),(300,563003285842821152),(304,15100682270),(310,132506252378321),(323,68727195181163),(328,11289668611578937106450),(329,563013182588461147),(331,413),(332,14161445043),(347,1396146674501828646),(349,1396146674501730326),(350,1396146124410372118),(357,6491128712119761822664052644716562),(364,1441283835039711264),(386,8633945523490546639020),(394,76171182131347190535807111),(395,1441231049958219808),(401,16175079644),(404,37783211994024354503131168),(405,175926222979104),(410,307042075775556668590215520290),(413,1080969468047646752),(418,37783175096033157212422223),(422,14832853192),(428,1085481323139809415),(442,8892384613948544639144),(444,119860794843279),(446,132506990485680),(448,63229167231018),(453,102815746965650),(457,1504245711217352711),(458,563013182924087338),(480,196828219367522),(485,128657693171867),(490,11437499275394888933414),(504,932356183070220359),(524,109412398879118454434783311),(534,76473450479738995181224081),(539,869293696008708231),(540,131945757794336),(542,1085491220020134100),(543,175926222970912),(546,105562780409872),(566,1013431426891784399),(569,927820691699654671),(572,132505379938511),(579,292759816450072593),(581,132506252345520),(583,1085497267669663952),(585,9298240005715929227328),(590,1008854700411584542),(595,96218677321870),(597,1558296054712647754),(598,871585958248666644077842006032),(599,1558296054712582170),(600,1558295504352788506),(602,869297544299405459),(615,563013732679770189),(623,3481963),(625,139104395944141),(628,113812004266123),(630,139104395993293),(631,8302021237500062253198),(633,1080969466839564318),(634,12885164062),(635,68727262158939),(649,1139534415481421978),(650,927847080649941034),(667,98967590625448),(686,355810211233259546),(693,9335043409777113260203),(711,120410080870554),(712,1058470169796796589),(714,111230473617480518912974896),(715,1139543211708735664),(719,1058469622054510795),(720,1135037413930541228),(724,1693550280258109513),(726,1013430327245922507),(727,1657386792527921232),(728,123709890977992),(729,1657386792527724592),(731,13208949726246301384768),(734,1085495067505189033),(744,63779392602162),(750,13651153627726985224245),(759,206715971502136),(760,1711436585663037532),(761,17594266599438),(764,208915598835820),(766,15101305032),(767,264949393471234821048244518918),(771,12886147129),(772,68727194976312),(774,424),(777,132505379938449),(778,563003285842886688),(779,432),(780,420),(781,416),(782,428),(783,4362534944),(784,1080925488522059818),(788,1693417238075727897),(789,1823976541990764550),(791,810744151738220686),(792,1841990940500246534),(794,15089887040847405711394),(795,9298244509316563935374),(798,17594266632214),(808,3383355),(812,1711436585662947419),(813,3383583),(815,4362526752),(816,481935193277063182),(817,3514655),(820,8744815151213861757070),(826,3186987),(827,63229099819046),(828,196819158491177),(830,208915598827612),(832,15101198540),(833,30239724224526),(834,3547439),(836,3186995),(841,4362469408),(842,8634062628074497925258),(846,3547447),(847,247605539200129040543652315146),(848,1612342547366469679),(850,26391433527334),(851,1085496715766096047),(853,227),(854,80273610948638),(857,8892344070006086434985),(858,1139543212648317098),(859,3547457),(862,30239791374350),(866,1837523629186318408),(870,9298244509314483323048),(876,3514703),(879,9298239935891034996766),(884,3383643),(886,3514715),(889,14942272545964605792262),(891,1441220604597805088),(894,53332220182560),(899,3449191),(902,9298244509318241714379),(903,1085466478256726191),(906,63225878470682),(911,1058466322848104590),(912,9298217465177468952718),(913,13873032530498339897440),(914,53332488618016),(917,129207784136843),(918,9298244509316631060680),(921,869297544232296601),(922,9298244509316631068872),(924,8389550172),(925,12987016787981905813536),(929,15053106169082507141192),(934,1950094376000815135),(935,8633918497494601515146),(936,123709018439833),(938,517946396431958042),(946,14942074387581001416719),(958,58830449360938),(964,14351814606019314769930),(979,1135020363647705166),(989,1058448728716075162),(998,7600869300870537412623),(1001,1085491220020060364),(1006,409868250168680467),(1012,117269494144196338226946082),(1014,508960090113040416),(1015,76170370280882236046180384),(1019,122105197422654854925770786),(1021,102816485294234),(1022,896334482500707629042877595690),(1023,8892398110452433166478),(1045,1693422187086413880),(1052,10551749296938616569873),(1062,8634004031248475471914),(1069,1425454),(1081,109416420269323771116380190),(1087,1612351896101412902),(1092,108207494796490164559937583),(1103,1085491220020134095),(1116,8634058125577939419334),(1123,3481959),(1131,3547423),(1133,1360117327257264170),(1135,114363101986887),(1142,109412398870107956040917039),(1143,123158188392481),(1146,1396151622304153638),(1159,3514721),(1161,3449143),(1166,1134987379708313724),(1169,16175046861),(1174,3481903),(1176,1053947873706115122),(1183,123158187999289),(1184,1080969473349124126),(1186,9335137998013403193519),(1193,196820165247014),(1194,128650578780190),(1196,1053965465825337440),(1198,12322780866295170981919),(1212,3449203),(1214,8634058125023820988551),(1220,1085463728873414798),(1222,8634062630277010899082),(1223,986402131404865678),(1230,1058448728581857422),(1234,7969822199492084179094),(1238,113812742193233),(1249,12885368862),(1254,120410080764051),(1255,131957099675753),(1260,120960977617083),(1261,1053947873639292992),(1266,12953493680),(1270,9298240006267967611082),(1274,120410617782426),(1283,13356005721448725102666),(1284,12765709902292852490266),(1287,9298244509318241820880),(1288,96218677100678),(1292,13577312604388730871887),(1301,1058466322915647623),(1304,71032730812578761746538634),(1316,1630361895557636173),(1318,35737819283488),(1325,9298240006267967332527),(1327,1085496717980852429),(1332,792729753094414482),(1345,102816082509963),(1352,196828218310694),(1375,1080977166776803358),(1377,1135039063399309484),(1379,120960977428627),(1385,1058470171944542378),(1390,11437499272096421175334),(1391,29922832695026112912244742),(1398,1666395641519890482),(1399,129207784546474),(1404,123151745146919),(1410,927847080649941007),(1416,96768768688296),(1422,9298244509318241452204),(1423,101716571013289),(1442,202317723697200),(1448,1053962164874338334),(1451,13355929156955920621615),(1452,1135026959375114270),(1453,1058466322915647630),(1460,12953387038),(1463,1085473625149415454),(1467,113253321924623),(1470,1062978719843836079),(1475,117111814414470),(1484,124806650757288),(1486,138554572185712),(1488,128104917229738),(1491,1013428676367556761),(1507,842269349062525062),(1521,106390084321065885076029457),(1528,1085496716705767594),(1538,9335137971074227364009),(1539,206715971575864),(1547,1085495068646301872),(1551,1053947870619107366),(1557,62126769430560),(1567,1135030259252355168),(1571,9298240005716868702286),(1572,113262583201849),(1575,1135039612953886896),(1580,13208386729564038422575),(1599,886396503889432470876431417416),(1619,9335137998015013798062),(1622,104580717400684026562592794),(1623,13355960682152842616874),(1636,1135012667066310720),(1638,558496385868226587),(1643,1085497266461343889),(1644,1058466323049865370),(1646,12987070831177367224352),(1663,113259563843727),(1674,1139543212648169641),(1681,28724166703),(1682,1135030266030170142),(1684,113813212414094),(1693,128650578780214),(1703,8892199937223676862494),(1710,11142315338119982219311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a0c11d8017006d 0x216c0f281ad1aba 0x1a7434280290062 0xf64053806b0c2e) (w 0x6400f87b30f36 0x7e2628724802f 0x4400c87150f45 0x11443564017802e)) (q (w 0x131439283f91456 0x640018cd90982 0x33c3aa40298752 0x4bc00883a90f46) (w 0x173a014c0190052 0x18644bc852301a2 0x2943bc40318032 0xaa01bc0d10c52))) (q (q (w 0x643d1828b0062 0x1eb401480110616 0xc2c01b40298032 0x6414b872f10b6) (w 0x2dbc1c285c08063 0x49c07980f1023e 0xafc08987790256 0x5ec0d680f515ba)) (q (w 0x42424080190f46 0x337412c87b507f2 0xc418587b917c6 0x185c34e861d121e) (w 0x1d5c01487ab0f5a 0x5e00880170032 0x6b4014c1c30d41 0x186438388730a46)))) (q (q (q (w 0x1e6c3d7861b0336 0x175c27b403183ca 0x27946028186808f 0x14e65382690666) (w 0x5c02fc0190f41 0x11e0238816802f 0x1ae3d785f700f1 0x1e8c328872f006d)) (q (w 0x26945b440378032 0xafc08983330ef2 0x6b415e8add01ea 0x1e8c145803710b6) (w 0x120400c86170d3a 0x1ed455f87ed00d6 0x157c00c87ad0f52 0x84c0294037802e))) (q (q (w 0xc1c1818d4e80a7 0x1cbc06886290ef2 0x1e8c3d6806b8ca2 0xdc35580530032) (w 0x176c2bd8634806f 0x173c22e8a190d8a 0x152c07486791492 0xa2c4aa87ed0e76)) (q (w 0x1e6c3d187a90f6a 0x1c7430e890f0f5e 0x18644bc8707052e 0x2bb2029c61b0336) (w 0x64029406d8f4e 0x5e01b80170056 0x794476802916ad 0x2bc4ac885b15f2))))) (q (q (q (q (w 0x21ac41087d110e2 0x66c30c87070056 0x5e01b80170c36 0xc442d82690609) (w 0x1eb403585f70426 0xdc01580190f46 0x5e02f8011002e 0xb243bc811b02d5)) (q (w 0x6414b872f0246 0x6600b830b0022 0x1b7c20382610ead 0x1ed43d987a90a96) (w 0x1a0421785fc8053 0x6400b83231246 0x660fc885a802f 0x216a018c09b10b5))) (q (q (w 0x99442d40378466 0x1ae134885a80a7 0x216a03cc1f710b5 0x98c42d407f845e) (w 0x22e116885a810b 0x216a047c4a710b5 0x2a0c42d40979422 0x26e21b885a8133)) (q (w 0x216a04eca6910b5 0x28c442d40a5963e 0x2a625a885a814f 0x216a055c98910b5) (w 0x86c3a740af836a 0x3265d0885a816f 0x216a067c62f10b5 0x164442d40d98f76)))) (q (q (q (w 0x386353885a81b7 0x216a071cb7d10b5 0x251442d40e59622 0x3ce4ce885a81e3) (w 0x216a080c70f10b5 0x13a442d41058e66 0x42652d885a820f 0x216a085c72110b5)) (q (w 0x2f1c42d40238046 0x39e073885a821b 0x216a05cc0b910b5 0x3dc42d41138b7a) (w 0x17c004801681ef 0x1abc004843e802f 0x5c3d287a30ca2 0x1e9202fc0170026))) (q (q (w 0x27b402d41198cbe 0x3da02dc3a9062a 0x106441d40f7805a 0x210441e88311066) (w 0x49666489308247 0x185c46b80730169 0xd3c548870c80e7 0x9623c802507e6)) (q (w 0xb621a802d0915 0x5c009805f0f41 0x21044ed8a068027 0xfca00bc83d1076) (w 0xb3419a405f8e1a 0x49e1708012816b 0x422094cb451079 0x4ae00986ab0602)))))) (q (q (q (q (q (w 0x4c1d486ab0175 0x4b617b80128177 0xfbc1fc808d0df9 0x152c1c4834f006a) (w 0x276c07c85b701d2 0x20ec41b883d106a 0x137c46382970e3a 0x4a01ac3d90c1a)) (q (w 0xbd4009408d8602 0x273c058882a81d3 0xa5c39788111116 0x34c11d85948163) (w 0x21fc0d180c1006e 0xa1c0a784928183 0x2c414b86af01f3 0x23407480090256))) (q (q (w 0xa5c357800905b2 0xa644c6412b81d2 0x4c3fd82ef0132 0x4d617880128263) (w 0x4a09bc2fb0025 0x7d4009413985f2 0x6600c80128277 0x4a09ec1470025)) (q (w 0xbbc009413f827e 0x50e09381ee8283 0x4a0a2c1270521 0x1e4009406f80de) (w 0x51e179801280f3 0x4a0a4c2ff0025 0x264009414f85da 0x29e05380128133)))) (q (q (q (w 0x4a0a8c9d90025 0x49c34f40a98152 0x2de05b801282ab 0x4a06cc0d90025) (w 0x38400940db81b6 0x38e071801281c3 0x4a078c0f10025 0x3cc0094159958e)) (q (w 0x56e1c5801281e7 0x4a082c1050025 0x41c0094027804e 0x4260848012820f) (w 0x4a085c10b0025 0x49c0f5415d8ff6 0x436086801282bf 0x4a073c0e70025))) (q (q (w 0x273400940b98172 0x4e059801282c3 0xb2a059c1270221 0x49c0204111824e) (w 0x49e04780ce8083 0x3140638d3b0ba5 0x24c09340c581fa 0x31e09580108127)) (q (w 0xd3420f85590225 0x39c09c800d02b2 0x7a095c0c7021a 0x11341fa84bf07f2) (w 0x263c1ce811f06ba 0x31c095803106b2 0x24fc30f8834803f 0x165c260412b822a))))) (q (q (q (q (w 0x138c29b83b300a6 0x5a603c8019026e 0x163c08f83c90e59 0x14dc0298c4f0ab2) (w 0x644c6844d0272 0x1e6073816900f2 0x34ec40b85d70b99 0x4ac00f8078823f)) (q (w 0x7e09e8019018e 0x184a03cc13d0281 0xdc0e5814d09c2 0x374080800d00ba) (w 0x4c0ad815d19fe 0x31c0738079027a 0x44a01bc0bb003e 0x49c26180c907d6))) (q (q (w 0x50406e8101001a 0x39c0ad813102ba 0xdc00f80c7027a 0x3e40ca401f8012) (w 0x3a40588035006f 0x4240ed86170d6e 0x2c202ec6ab011a 0x1e630b86b7006e)) (q (w 0x17205dc395102d 0x1adc01b405d8012 0x183426f81230c2e 0x3a400480c78162) (w 0x1aac046810900ba 0x1964447405d803e 0x4540608865173a 0x30635581090056)))) (q (q (q (w 0x1e6355810900f1 0x5c42085610525 0x137c03c80351066 0x183446380c10162) (w 0x42414b871d0e7e 0x1c8a00bc0090d56 0x1c740608017187e 0x231c14b873f0e5e)) (q (w 0x42406340178c1a 0x5c07480090d56 0x4400f808d00ba 0xd639580a6802f) (w 0x1763d08a4d0f49 0xd601a8099014d 0x4a03ccc471099 0x58c0b3812f00e2))) (q (q (w 0x49c1bc8d14814f 0x1ad407881371732 0xde42e040c18032 0x15a063c06b0216) (w 0x21a441985d7058a 0xfb400940f19012 0x12bc220812f08fe 0x75a07cc3890956)) (q (w 0x5740ad83ed0532 0x42e00c801301b2 0x274038835d0ffd 0x4bc09f8165123a) (w 0x29c07d87990216 0xb1419586af0cb6 0x27600c8bf11082 0x1ba405380f501f1))))))) (q (q (q (q (q (q (w 0x12043a2873f11ae 0x175c26583290be2 0x29c04e8816814f 0x15d401180c701e2) (w 0x41c355856f0ae6 0x4400c80e70182 0xcaa04ec01f002e 0x1d144e187a50d6e)) (q (w 0x15d401185f1018e 0x1aac2b780d10ae6 0x39c06087b90032 0x30404e8b590022) (w 0x27600f801701ce 0x31c49f80571069 0x175c2b985750046 0x30443a86ab0ade))) (q (q (w 0x274008801901ce 0x23ba011c01f002e 0x5c01180e10122 0x1aac01a40238032) (w 0x8e00f8023006b 0x4dc6668063024d 0x10fc41940578bee 0x282031c6170d6e)) (q (w 0x1224241857f0afa 0x1fbc1c086790502 0x20ec4ed81251082 0x183446388370f8e) (w 0x1cc2bf81548123 0x24433c82810526 0x276c09288410ec6 0x183446388371076)))) (q (q (q (w 0x185c35b843f00c6 0x2c72031c0e901ee 0x462039c0e70192 0x18c013c7b9004e) (w 0x7c011808d002e 0x1bdc129863480c7 0x122424186c50d6e 0x102c30b88030afe)) (q (w 0x3a4149861504b2 0x204440488170ebe 0x3dc03187bf101a 0x7c011808d002e) (w 0x18e011812b0022 0x3dc03180b911dd 0x18c2031c023002e 0x54c06a817d051a))) (q (q (w 0x20dc41987c7024a 0x235c42088031062 0x24614b86f50c2e 0x185c35b843f1011) (w 0x28622380b2813b 0x24404e865f008d 0x9c3d0404781d2 0x7c0468017008e)) (q (w 0x4ac008802300c6 0x2841a240178046 0x276c41d817d01aa 0x185c46b88411062) (w 0x5a00fc60d09be 0xf041fa40178012 0x524006402380be 0x148c1c980b2804f))))) (q (q (q (q (w 0x17e0be80478722 0x3d439c85f30f71 0xd5c1fa847f00e2 0x16b4262846d0b62) (w 0x11440b081590a26 0x17ca031c10d002e 0x205c3dc809180f6 0xfac262867d0ea2)) (q (w 0x12fc4fa85130e7e 0x1c414c82970986 0x18c0ae80970282 0x11b425f4063802e) (w 0xc41ae83f509de 0x432018c01700c6 0x1aca031c0190d2a 0x144c26b8ac3010a))) (q (q (w 0x11440ac800d013e 0x4c57780e301b6 0x18c098815b02ba 0xc435580170132) (w 0x136c2b584c0801b 0x33c04d80ae80c7 0x2e9c0388090810b 0xa409a8007010a)) (q (w 0xdc2494007802e 0x1bc00380378162 0x18c08f82970d5e 0x25e42208017089a) (w 0x644c684750c32 0x14018809902b6 0x22c0194007801a 0x283c1be838500fe)))) (q (q (q (w 0x9b421e85b10b42 0x11f423a847b000e 0x2634226806300de 0x140ad80990032) (w 0x1e00b8031001a 0x42006c15d0125 0x167c28b4007800e 0x32460b40318c06)) (q (w 0xde401881090202 0x3642b980e302ba 0x1aac00c80350026 0x22e41ab814a8027) (w 0x6621184ed0fa6 0xcaa018c7fd1075 0x1aca019c0ed0072 0x218a01cc47f170e))) (q (q (w 0x5a031c869072a 0x32bc058408b812a 0x10c03180e90123 0x137c04681db00f2) (w 0x5c009808b0c1a 0x28a049c10d000e 0x26658e86cd039a 0x33fa04dc23b0d25)) (q (w 0x26c00b8099005a 0x43404980b90062 0x137c046806f03b6 0x5c009808b0c1a) (w 0x4d4042402d800e 0x18e0318864810b 0x2b2037c06f0109 0x1fc0b3810500f6)))))) (q (q (q (q (q (w 0x198c014806f00e2 0x18c04880130c3a 0x183426f81db00f2 0x32bc3d540638026) (w 0x2b2037c7b30f52 0x18c05c8031087e 0x183435784df005a 0x76c046808b052e)) (q (w 0xb600b80070026 0x18e07280a50665 0xb403180a902b5 0x3b402b883280c7) (w 0x15e0a4815b0086 0x1e614b86af006d 0x3406980571281 0xa5c357802d00f2))) (q (q (w 0x5c009861d0cc6 0xca006c063000e 0x20ea019c2970d5e 0x20c441987a500be) (w 0x56c05e80430066 0x187436c8663005a 0x5c009860d09be 0xdc0068063000e)) (q (w 0x4c14b86af00c6 0x1ca006c017000e 0xe201bc12d00d6 0x35c01381010032) (w 0x504100800501ba 0x4c276815b02ba 0x29344204005802e 0x8424c86070c12)))) (q (q (q (w 0xdd4507889f0902 0x7c41940218846 0x8402e80ad149a 0x14039823b00a6) (w 0x4c016800d006e 0x160088007002e 0x1e40880bb1025 0x200a006c14f0009)) (q (w 0x12009c8130066 0x4d43e6401f827a 0x9e21f8493174e 0x23c079813304f5) (w 0xde42788516805b 0x4b40a4859f005a 0xb635585730212 0x2bbc01684230d01))) (q (q (w 0x25a016c6ab002e 0x2502019c10712fa 0x1c40698165025a 0xde30e86630066) (w 0x133c2d484cd18fd 0x1eac4aa854b0406 0x1ecc3dc80d10f6a 0x231c01b81650f5e)) (q (w 0x1834397873f0cc6 0x1c41ec82970c3a 0x6400b40338066 0x1ac02980208033) (w 0xcc00c80730476 0x140978017005a 0x11a00cc01f001a 0x20cc41d88310092))))) (q (q (q (q (w 0x4b4009843f0062 0x1b6414b86af002e 0xd430684df0c3a 0x198c31e8165018a) (w 0xd430c89790c3a 0x14097812d09ea 0x124a009c01f0032 0x46c013843f028e)) (q (w 0x18f40b2807b0932 0x140978017015a 0x187433182970d5e 0x4c00f8019006a) (w 0xd400b80130052 0x11ca009c01f0032 0x59403880ab0076 0x198c09780170c7a))) (q (q (w 0xfe433040218c3a 0x8240af8049091e 0xf1c22184470aea 0x25542588563098a) (w 0x1eac5a8806f195a 0x843d787b30f52 0x183437684df0026 0x7c00c80350c3a)) (q (w 0x140978017001a 0x222a002c0090022 0x1a0a006c817017e 0x14401851500ea) (w 0x20f2009c0050872 0x92446d40178872 0x6431088588033 0x1834009892d02ee)))) (q (q (q (w 0x14355805b0a2a 0x1140328ade8027 0x93460383650582 0x1f42a18953047e) (w 0x6b446d85d701de 0x210441986830a96 0xa5c39788030f8e 0xcec30688c7125a)) (q (w 0x7e21c85148033 0x7c1ec8019002d 0x6f4009800909e6 0x3a4002813b0a6e) (w 0xe54006401383b6 0x183446380b1002e 0x3a400280130012 0x592006c08d03b6))) (q (q (w 0xd3c4d640138082 0x6b403885450b5e 0xcec40186830a96 0x183446382970e3a) (w 0x7c2b78575002e 0x4e00985f28033 0x87c2b785750251 0x13cc2af88030026)) (q (w 0xa5c38e8d230cc6 0x1aac00c833b0302 0x7e02c80048033 0x3407480190009) (w 0x200c05f883a801b 0x5c30688c70676 0x240748005001a 0xa043718120801b)))))))) (q (q (q (q (q (q (w 0x1142ff86310832 0x79c02a80c501fe 0xe5433b854d0a9e 0x20ec44489db035a) (w 0x231c3e388371082 0xbc21640178c1a 0x1a4c357823b062e 0x1643558005052e)) (q (w 0x66002800d025a 0x17fc14085db1261 0x45c02a80c501fe 0x22240d685530cee) (w 0x200c3e388371076 0x25e430688c70f4a 0x6b400240218c32 0x23d41468764804f))) (q (q (w 0xa63eb88770fee 0xe2408b83f70f95 0x6343be834f0a5a 0x22401485230cee) (w 0x24b434188db00e2 0x186448983d50c1a 0x63429685fe8053 0x4c06280ff0482)) (q (w 0x187433185f30d7a 0x186448983d512f2 0x87c526402d8302 0xa6014802d005f) (w 0x9e00285f7004e 0xefc34980b50655 0x1abc2fb83810efa 0x8743a6402d852e)))) (q (q (q (w 0x1a2c08885ce8063 0x17fc00081030bb6 0x87c2f980c5003a 0x18644bc82970d5e) (w 0x151c40881e70f7e 0x203401885430aa6 0x18344638d3b0c2e 0x34ec408802d0e9a)) (q (w 0x1430b80270f7e 0x6401084f50003 0x66002812d0bee 0xaec03e87890fd1) (w 0xb14526801307aa 0x198c3f188831082 0x6b430c89130c3a 0x198c07580128043))) (q (q (w 0x4e306892d0c3a 0xa5c357843f00b1 0x1e2415d4027800a 0x1f2c1ea8a4d0fd2) (w 0x244c5828c4910a6 0xb603e80890c32 0x3122013c0e9004d 0x17bc404895d19b2)) (q (w 0x14f429f86f3009e 0x20343df81af034e 0x8ac02681428063 0x17442e784410062) (w 0x1fa433a8689028a 0x1d34061823d0fee 0x1efc2af85f302ca 0x198c30b8803101a))))) (q (q (q (q (w 0xa5c397861d0db2 0x18644bc860d125a 0xfcc1c487dc8063 0x14438f84271012) (w 0x1bdc018807116ee 0xa5c24386af0ebe 0x1e8440b88030bae 0x3a401387bf101a)) (q (w 0x9e00c800d000a 0xc614082c1056d 0x79c0ef811d00a9 0x148c33b8679022e) (w 0x231c3f188831116 0x244c0d680310c1a 0x14b40c840338c32 0x148c62c862b0cf2))) (q (q (w 0x31407f81e703be 0x17cc07586830026 0x25e430688c7125a 0x186448981ad0062) (w 0xc13e80b6806b 0x109c29184ad0b9e 0xd1c39a802b07f2 0x243c0128637007a)) (q (w 0x25e430688c70c3a 0x43a001c0050c32 0xe04352820b0f96 0x148c14686790bfe) (w 0xc42b806d10a6 0x1c4041808900ee 0xc401985d7006a 0x25e4489860d118e)))) (q (q (q (w 0xe00281ad0c32 0x276c60f85a90089 0x14429685ee806f 0x1cbc0628037058a) (w 0x25e430688c7052e 0x2242eb81ad0c32 0x237a01bc03500fa 0xb142228c1f084e)) (q (w 0xadc0c180368073 0x1dc01680390576 0x244c019803500e2 0xc016c1ad0c32) (w 0x12c00a4003800a 0xe043be80670afe 0xfe424e40158d06 0x8ec60b85ed0b82))) (q (q (w 0x7435e87a90576 0x542ff801b06a6 0x173c0188549051a 0x6b462c86790d42) (w 0x3443d987b912aa 0x231c001879b0f5e 0x18644bc89130c1a 0xf1c0654003800a)) (q (w 0x19da00ac7390bf2 0x1a400a81af003a 0x187433185f302ca 0x183446385a90e7e) (w 0x1ce200ac2970e5e 0xf4318880b0e86 0x1c4041807d16ee 0x173c2d480cd002a)))))) (q (q (q (q (q (w 0x205c69d85d71022 0x1efc40687a1023e 0x1cbc46389790006 0x9c14b860d0c32) (w 0x2400c800d000a 0x361b380448007 0x25e426f800b002d 0x19a2005c60d0c32)) (q (w 0xa00accd7084e 0x1db402840038272 0x14200bc0770eb2 0x217458288530f96) (w 0x61429580508033 0x109c1fa834f0d42 0x1c40108059002e 0x1834463855f0026))) (q (q (w 0x64002863d01fa 0x1574009863d01fa 0x157c001812f000a 0x1f4c692401381d2) (w 0xe243d584af098a 0xc097857315a6 0x1d5a00bc6ab14be 0x8ec1238071002a)) (q (w 0x5c0ed803f0d06 0x4f41d84015800a 0x1a0c0ed8aef0ae6 0x5435580030e56) (w 0x1e940028d230dda 0x18aa00bc01301d2 0x270c3fb82b7051a 0x5c040808700ba)))) (q (q (q (w 0x244c1ea80150f52 0x6b469186190dda 0x4c3cd87af0f4a 0x202a009c0e9000a) (w 0x12bc50484c50fa6 0x2d6c1f988090712 0x297c213816500e2 0x201c3af86630dda)) (q (w 0x200c2ae84871a46 0x1400987a1102e 0x3a4001812f0d56 0x5619d801e8027) (w 0x4e00980e9000a 0x5e355814f0d69 0x5c00a812d0025 0x4e00180050026))) (q (q (w 0x316433b87590019 0xf439a802b084e 0x941a38637035a 0x140d6860d118e) (w 0x19dc2a68044802b 0x342a1401798b2 0x231c3ed80df0d42 0xaa00cc1ad0c1a)) (q (w 0x5400c809510fe 0x20e42ae860d118e 0x59403e80710c7a 0x6b4097861d0cc6) (w 0x5600280030026 0x1f2c62c800d0ced 0x6b400a800d90ae 0x18f42ae860d118e))))) (q (q (q (q (w 0x1874331816500fa 0x14001812f0026 0x14009802d002b 0x6c00580188037) (w 0x18f40b2807d002a 0x198c001812f0aba 0x2e00280130c3a 0x19e42e7828d0bfd)) (q (w 0x25e42ee86830bae 0x5630688c70c32 0xf2c00781510769 0x3e1fb8d2900c2) (w 0x544e1801d0575 0x19dc30c87af1226 0x87c02e4015835a 0x3c3d483df0ad2))) (q (q (w 0x255426f801500e2 0x19dc1a7860d0f72 0x2c07481ad0f66 0x2e00280130006) (w 0x20ea007c1170ced 0x560d685f70052 0xfd402284270eb1 0x316433b834f06ce)) (q (w 0x6b430688c7002a 0x360d6800c802b 0x6e0c081570f8d 0x20ea00bc1ad002d) (w 0x6400d80171856 0x1f4096800d002a 0x20e42ae816500e2 0x235c342812f0c7a)))) (q (q (q (w 0x1430c87070c2e 0x6b4017800e801b 0xa3400e862a802b 0x1fdc16288f50576) (w 0x1a141ea80150452 0x3c0f386170d3a 0x1e92007c1ad0cee 0x1ebc3d9800f025a)) (q (w 0x2c2fb800d0f36 0x2e00980050006 0x1e8400980011005 0x151a000c12d0016) (w 0x87c2d9838907e2 0x1c2bb8a070446 0x1c1c14b871d1026 0x34ec30d819b0c32))) (q (w 0x1e40b80711022 0x400384270045 0x5943af880700e2 0x34ec3d088390aba) (w 0x186446b87070016 0xc009812f0c2e 0x88009000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h51 h55 h60 h61 h78 h79 h80 h94 h95 h97 h107 h123
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4034 u91 91),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1071,Z2017,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z316,(R Z4148 u121 121),Z316,Z316⟩,Z1239,Z2223,Z3539⟩,⟨(R Z534 u43 43),(R u94 (R u78 Z1536 78) 94),(R u63 Z2402 63),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2763,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1135,Z2044,(R u63 Z3274 63)⟩,⟨(R Z350 u79 79),(R u18 Z1303 18),Z2276,Z3589⟩,⟨Z606,(R u63 Z1572 63),Z2488,Z3828⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,Z2804,(R (R Z3964 u79 79) u91 91)⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,Z1187,Z2064,Z3341⟩,⟨(R u1 Z414 1),(R u60 Z1398 60),(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨(R u78 Z651 78),(R u98 Z1735 98),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3874⟩,⟨(R u18 Z981 18),(R u34 Z1912 34),(R (R Z2910 u119 119) u128 128),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1213,(R u34 Z2135 34),Z3464⟩,⟨Z459,Z1447,(R u78 Z2362 78),Z3703⟩,⟨Z745,Z1799,Z2710,Z3902⟩,⟨Z1032,(R Z1979 u55 55),(R u60 Z2978 60),(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4040 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2025,(R u63 Z3236 63)⟩,⟨⟨Z320,(R Z4159 u121 121),Z320,Z320⟩,Z1247,(R u60 Z2240 60),Z3553⟩,⟨(R (R Z559 u79 79) u91 91),(R u94 Z1541 94),Z2450,Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2778,Z3928⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1154 u55 55),Z2051,Z3320⟩,⟨Z363,(R u94 (R u82 Z1325 82) 94),Z2294,Z3595⟩,⟨Z615,(R Z1628 u30 30),Z2541,Z3835⟩,⟨(R u51 Z926 51),Z1892,Z2872,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4093,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1191,(R Z2086 u43 43),Z3392⟩,⟨(R u1 Z423 1),(R u60 Z1404 60),Z2331,Z3644⟩,⟨Z663,(R u98 Z1740 98),Z2647,Z3881⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z2922,Z3988⟩⟩,⟨⟨⟨Z277,Z4132,Z277,Z277⟩,Z1217,(R u98 Z2151 98),Z3489⟩,⟨Z488,(R (R Z1471 u30 30) u61 61),Z2367,Z3733⟩,⟨Z750,(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z1043,Z1985,(R u60 Z3086 60),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4045 u91 91),Z88,Z88⟩,(R u82 Z1109 82),Z2030,(R u63 Z3266 63)⟩,⟨⟨Z330,(R Z4166 u121 121),Z330,Z330⟩,Z1256,(R Z2245 u43 43),Z3564⟩,⟨Z573,(R u94 Z1548 94),Z2459,Z3806⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2783,Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4067,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1176 u95 95),Z2055,Z3325⟩,⟨Z385,Z1343,(R Z2302 u61 61),Z3615⟩,⟨Z630,(R u94 Z1643 94),(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R u51 Z937 51),(R Z1900 u97 97),(R Z2881 u55 55),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4105,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1198,(R u107 Z2103 107),Z3427⟩,⟨(R u65 Z437 65),(R u60 Z1412 60),Z2341,Z3663⟩,⟨(R u94 (R u78 Z714 78) 94),(R u51 Z1752 51),(R u60 (R u51 Z2655 51) 60),Z3885⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,Z1224,Z2166,Z3498⟩,⟨(R u78 Z497 78),(R u94 Z1527 94),(R u78 Z2371 78),Z3747⟩,⟨Z785,(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨Z1051,(R Z2006 u111 111),(R u60 (R Z3093 u59 59) 60),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4050,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2040,(R u63 (R u60 Z3270 60) 63)⟩,⟨Z342,(R (R Z1285 u91 91) u121 121),(R u107 Z2256 107),Z3575⟩,⟨Z593,(R u63 Z1563 63),(R (R Z2483 u80 80) u111 111),Z3817⟩,⟨(R u82 Z909 82),Z1875,Z2793,Z3939⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,(R (R Z1181 u95 95) u119 119),Z2059,Z3333⟩,⟨(R Z404 u80 80),(R Z1364 u59 59),Z2320,Z3620⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R (R Z967 u91 91) u115 115),Z1905,Z2901,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4110,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1205,(R u34 Z2122 34),Z3445⟩,⟨(R u65 Z447 65),Z1432,Z2357,Z3686⟩,⟨(R (R u78 Z719 78) u80 80),Z1779,Z2692,Z3898⟩,⟨Z1021,Z1958,(R u60 Z2968 60),Z4008⟩⟩,⟨⟨⟨Z309,Z4144,Z309,Z309⟩,Z1228,(R u123 (R u107 Z2206 107) 123),Z3522⟩,⟨Z517,(R u94 (R u78 Z1532 78) 94),(R u63 Z2390 63),Z3760⟩,⟨Z795,(R u98 Z1829 98),Z2756,(R Z3919 u79 79)⟩,⟨Z1064,Z2011,Z3194,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4035 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1072,Z2019,(R u94 Z3223 94)⟩,⟨⟨Z317,Z4151,Z317,Z317⟩,Z1241,(R u60 Z2235 60),Z3540⟩,⟨(R Z536 u43 43),(R u94 (R u78 Z1538 78) 94),Z2435,Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2767,Z3924⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1141,Z2045,Z3317⟩,⟨(R Z351 u79 79),(R Z1311 u30 30),Z2281,Z3591⟩,⟨(R Z612 u80 80),(R u63 Z1573 63),(R u51 Z2499 51),Z3829⟩,⟨Z917,Z1886,Z2805,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4079,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1188,Z2070,Z3359⟩,⟨(R u1 Z417 1),Z1400,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u78 Z652 78),(R u98 Z1736 98),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3875⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R Z2911 u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4128,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,(R u34 Z2137 34),Z3465⟩,⟨Z469,Z1464,Z2363,Z3706⟩,⟨Z747,(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3903⟩,⟨Z1037,(R Z1982 u55 55),(R u60 Z2981 60),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4041 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),Z2026,(R u63 Z3246 63)⟩,⟨⟨Z322,Z4161,Z322,Z322⟩,Z1248,Z2241,Z3559⟩,⟨Z565,(R u94 (R u78 Z1542 78) 94),Z2453,Z3801⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,Z2779,Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4062 u121 121),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1155 u55 55),Z2052,Z3321⟩,⟨Z376,(R u82 Z1328 82),(R Z2297 u61 61),Z3596⟩,⟨(R Z616 u80 80),(R Z1629 u30 30),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z934,Z1893,Z2875,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R Z2088 u43 43),Z3412⟩,⟨(R u1 Z424 1),Z1406,Z2332,Z3647⟩,⟨(R u94 (R u78 Z703 78) 94),(R u98 Z1742 98),(R u60 (R u51 Z2652 51) 60),Z3882⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z2932,Z3993⟩⟩,⟨⟨⟨Z283,Z4133,Z283,Z283⟩,Z1218,(R u98 Z2154 98),Z3491⟩,⟨Z489,(R Z1473 u61 61),(R u78 Z2368 78),Z3735⟩,⟨Z782,(R u34 Z1811 34),Z2736,Z3909⟩,⟨Z1044,Z1988,(R u60 Z3087 60),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4046 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 (R u82 Z1113 82) 94),Z2031,(R u63 Z3267 63)⟩,⟨Z332,Z1260,(R u107 Z2250 107),Z3566⟩,⟨Z575,(R u63 Z1557 63),Z2460,Z3810⟩,⟨(R u82 Z903 82),Z1868,Z2787,Z3935⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,(R (R Z1177 u95 95) u119 119),Z2056,Z3327⟩,⟨(R Z400 u80 80),Z1349,Z2307,Z3616⟩,⟨Z631,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z938,(R Z1901 u97 97),(R Z2883 u55 55),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1199,(R (R Z2115 u97 97) u121 121),Z3432⟩,⟨(R u65 Z440 65),(R u60 Z1413 60),Z2343,Z3665⟩,⟨(R u78 Z715 78),(R u51 Z1765 51),(R u60 (R u51 Z2656 51) 60),Z3886⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨Z302,(R Z4138 u121 121),Z302,Z302⟩,Z1225,(R u107 Z2198 107),Z3500⟩,⟨(R u78 Z498 78),(R u94 Z1528 94),(R u78 Z2374 78),Z3756⟩,⟨Z786,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3914⟩,⟨Z1053,(R (R Z2008 u111 111) u119 119),(R u60 (R Z3094 u59 59) 60),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4051,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,Z2041,(R u63 (R u60 Z3271 60) 63)⟩,⟨Z345,Z1288,(R u107 Z2258 107),Z3578⟩,⟨Z594,(R u63 Z1566 63),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3823⟩,⟨(R u82 Z910 82),Z1877,Z2794,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,Z1182,Z2060,Z3335⟩,⟨(R Z405 u80 80),(R Z1366 u59 59),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),(R u51 Z2597 51),Z3866⟩,⟨(R (R Z969 u91 91) u115 115),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4111 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1210,(R u34 Z2125 34),Z3460⟩,⟨(R u65 Z450 65),Z1437,Z2358,Z3690⟩,⟨Z725,(R u107 Z1781 107),(R (R Z2695 u115 115) u124 124),Z3899⟩,⟨Z1023,Z1962,(R u60 Z2969 60),Z4009⟩⟩,⟨⟨⟨Z310,Z4145,Z310,Z310⟩,Z1234,(R u123 (R u107 Z2210 107) 123),Z3524⟩,⟨Z518,(R u94 Z1533 94),(R u63 Z2392 63),Z3762⟩,⟨Z796,(R u98 Z1836 98),Z2757,Z3920⟩,⟨Z1065,Z2013,(R Z3198 u61 61),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4036 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1074,Z2020,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z318,Z4152,Z318,Z318⟩,Z1242,Z2236,Z3543⟩,⟨(R u107 Z542 107),(R u94 Z1539 94),Z2446,Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2768,Z3925⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1151 u55 55),Z2046,Z3318⟩,⟨(R Z352 u79 79),(R u82 Z1316 82),Z2285,Z3593⟩,⟨(R Z613 u80 80),Z1606,Z2513,Z3830⟩,⟨Z922,Z1887,Z2859,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z194,Z4085,Z194,Z194⟩,Z1189,Z2074,Z3384⟩,⟨(R u1 Z420 1),(R u60 Z1401 60),Z2329,Z3641⟩,⟨(R u78 Z653 78),(R u98 Z1737 98),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3879⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2920,Z3986⟩⟩,⟨⟨⟨Z244,Z4129,Z244,Z244⟩,Z1215,(R u98 Z2145 98),Z3467⟩,⟨(R (R Z484 u2 2) u14 14),(R (R Z1469 u30 30) u61 61),(R u78 Z2364 78),Z3726⟩,⟨Z748,(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨Z1038,(R Z1983 u55 55),(R (R Z3015 u121 121) u124 124),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4042 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2028,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z323,(R Z4162 u121 121),Z323,Z323⟩,Z1251,(R u60 Z2242 60),Z3560⟩,⟨Z571,(R u94 (R u78 Z1545 78) 94),Z2456,Z3803⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2781,Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,Z2053,Z3323⟩,⟨Z378,(R u94 (R u82 Z1331 82) 94),(R Z2299 u61 61),Z3613⟩,⟨(R Z617 u80 80),(R Z1630 u30 30),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u51 Z935 51),Z1894,Z2878,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4097 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1196,(R u107 Z2091 107),Z3417⟩,⟨(R u1 Z426 1),(R u60 Z1407 60),Z2335,Z3651⟩,⟨(R u94 (R u78 Z705 78) 94),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u51 Z2653 51),Z3883⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4134,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1222,(R u98 Z2157 98),Z3495⟩,⟨(R u78 Z492 78),(R u94 Z1481 94),Z2369,Z3739⟩,⟨Z783,(R u34 Z1812 34),(R (R Z2747 u119 119) u125 125),Z3910⟩,⟨Z1046,Z1997,(R u60 Z3091 60),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4047 u91 91) u121 121),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),Z2034,(R u63 Z3268 63)⟩,⟨Z333,Z1267,(R u107 Z2253 107),Z3572⟩,⟨Z588,(R u63 Z1560 63),Z2472,Z3813⟩,⟨(R u82 Z906 82),Z1872,Z2788,Z3936⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4070,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1179 u95 95) u119 119),Z2057,Z3328⟩,⟨(R Z401 u80 80),Z1355,Z2309,Z3617⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z949,(R Z1903 u97 97),(R Z2884 u55 55),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4107,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1200,Z2117,Z3437⟩,⟨(R u65 Z443 65),(R u60 Z1414 60),(R Z2354 u14 14),Z3670⟩,⟨(R u94 (R u78 Z716 78) 94),(R Z1768 u43 43),(R u60 Z2664 60),Z3895⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z2965,Z4002⟩⟩,⟨⟨⟨Z305,Z4140,Z305,Z305⟩,Z1226,(R u123 (R u107 Z2199 107) 123),Z3517⟩,⟨Z512,(R u94 (R u78 Z1529 78) 94),(R u78 Z2375 78),Z3758⟩,⟨Z787,(R u98 Z1827 98),Z2753,(R Z3915 u121 121)⟩,⟨Z1058,(R (R Z2009 u111 111) u119 119),(R u60 (R Z3096 u59 59) 60),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,Z2042,(R u63 Z3272 63)⟩,⟨(R Z347 u79 79),(R u18 Z1290 18),Z2262,Z3579⟩,⟨Z595,(R u63 Z1569 63),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3826⟩,⟨(R u82 Z912 82),Z1880,Z2795,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z1184,Z2061,Z3337⟩,⟨Z406,(R Z1367 u59 59),(R Z2324 u111 111),Z3633⟩,⟨(R Z643 u14 14),(R u34 Z1719 34),(R u51 Z2598 51),Z3868⟩,⟨Z970,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4113,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,(R u34 Z2128 34),Z3462⟩,⟨(R u65 Z452 65),(R (R Z1442 u91 91) u124 124),(R u78 Z2359 78),Z3692⟩,⟨Z726,(R u107 Z1790 107),(R (R Z2697 u115 115) u124 124),Z3900⟩,⟨Z1025,Z1965,Z2972,Z4010⟩⟩,⟨⟨⟨Z314,Z4146,Z314,Z314⟩,Z1235,(R u123 (R u107 Z2212 107) 123),Z3536⟩,⟨Z524,(R u94 (R u78 Z1534 78) 94),(R u63 Z2396 63),Z3763⟩,⟨Z797,(R u98 Z1837 98),Z2761,Z3921⟩,⟨Z1069,Z2014,(R (R Z3199 u30 30) u61 61),(R Z4031 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),Z2021,(R u63 Z3235 63)⟩,⟨⟨Z319,Z4158,Z319,Z319⟩,Z1245,(R u60 Z2239 60),Z3550⟩,⟨(R u107 Z547 107),(R u94 (R u78 Z1540 78) 94),Z2448,Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z2776,Z3926⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1153 u55 55),Z2047,Z3319⟩,⟨Z353,(R u94 (R u82 Z1319 82) 94),Z2287,Z3594⟩,⟨(R Z614 u80 80),Z1623,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3833⟩,⟨(R u51 Z924 51),Z1888,Z2871,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4088,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,Z2083,Z3385⟩,⟨(R u1 Z421 1),(R u60 Z1403 60),Z2330,Z3642⟩,⟨(R u78 Z654 78),(R u98 Z1739 98),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3880⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2921,Z3987⟩⟩,⟨⟨⟨(R u78 Z275 78),(R Z4130 u121 121),(R u78 Z275 78),(R u78 Z275 78)⟩,Z1216,(R u98 Z2148 98),Z3488⟩,⟨(R u78 Z486 78),(R (R Z1470 u30 30) u61 61),(R u78 Z2365 78),Z3732⟩,⟨Z749,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨Z1039,(R Z1984 u55 55),(R u60 Z3085 60),(R Z4017 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4043 u91 91),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u94 (R u82 Z1107 82) 94),Z2029,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z329,Z4164,Z329,Z329⟩,Z1254,(R u60 Z2243 60),Z3561⟩,⟨Z572,(R u94 (R u78 Z1546 78) 94),Z2458,Z3805⟩,⟨(R u18 Z894 18),Z1862,Z2782,Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4065,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1158,Z2054,Z3324⟩,⟨Z380,(R u94 (R u82 Z1332 82) 94),(R Z2300 u61 61),Z3614⟩,⟨Z618,Z1631,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u51 Z936 51),Z1898,(R Z2880 u55 55),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,(R u107 Z2094 107),Z3424⟩,⟨(R u65 Z434 65),(R u60 Z1410 60),Z2337,Z3661⟩,⟨(R u94 (R u78 Z707 78) 94),Z1746,(R u51 Z2654 51),Z3884⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4136,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1223,(R u98 Z2161 98),Z3496⟩,⟨Z495,(R (R Z1499 u95 95) u125 125),(R u78 Z2370 78),Z3745⟩,⟨Z784,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3911⟩,⟨Z1048,(R (R Z2005 u111 111) u119 119),(R u60 (R Z3092 u59 59) 60),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4049 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2039,(R u63 (R u60 Z3269 60) 63)⟩,⟨Z336,(R (R Z1283 u91 91) u121 121),(R u107 Z2254 107),Z3574⟩,⟨Z590,(R u63 Z1562 63),(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨(R u82 Z907 82),Z1874,Z2789,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,(R (R Z1180 u95 95) u119 119),Z2058,Z3331⟩,⟨(R Z403 u80 80),(R Z1363 u59 59),Z2311,Z3619⟩,⟨Z633,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨(R (R Z965 u91 91) u115 115),(R Z1904 u97 97),Z2898,(R (R Z3978 u79 79) u121 121)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1202,(R u34 Z2119 34),Z3439⟩,⟨(R u65 Z446 65),Z1415,Z2356,Z3684⟩,⟨(R u94 (R u78 Z717 78) 94),(R u107 Z1777 107),(R u60 Z2665 60),(R Z3897 u79 79)⟩,⟨(R u82 Z1011 82),Z1955,(R u60 Z2966 60),Z4007⟩⟩,⟨⟨⟨Z308,Z4143,Z308,Z308⟩,Z1227,(R u123 (R u107 Z2204 107) 123),Z3521⟩,⟨Z513,(R u94 Z1530 94),(R u63 Z2385 63),Z3759⟩,⟨Z794,(R u98 Z1828 98),Z2755,Z3917⟩,⟨Z1063,(R (R Z2010 u111 111) u119 119),Z3177,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1132,Z2043,(R u63 Z3273 63)⟩,⟨(R Z348 u79 79),(R u18 Z1297 18),Z2267,Z3582⟩,⟨Z599,(R u63 Z1571 63),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3827⟩,⟨(R u82 Z914 82),Z1881,Z2802,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z185,(R Z4076 u121 121),Z185,Z185⟩,Z1186,Z2062,Z3339⟩,⟨(R u1 Z411 1),Z1394,(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨(R u78 Z650 78),(R u34 (R Z1729 u2 2) 34),(R u51 Z2610 51),Z3873⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4124,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,(R u34 Z2131 34),Z3463⟩,⟨Z455,(R (R Z1444 u91 91) u124 124),Z2361,Z3697⟩,⟨Z735,(R (R Z1795 u97 97) u115 115),Z2700,(R Z3901 u91 91)⟩,⟨Z1027,Z1971,(R u60 Z2977 60),(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z315,(R Z4147 u121 121),Z315,Z315⟩,Z1236,(R (R u107 Z2218 107) u111 111),Z3538⟩,⟨Z529,(R u94 Z1535 94),(R u63 Z2398 63),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z2762,Z3922⟩,⟨Z1070,Z2016,(R (R Z3200 u30 30) u61 61),Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
