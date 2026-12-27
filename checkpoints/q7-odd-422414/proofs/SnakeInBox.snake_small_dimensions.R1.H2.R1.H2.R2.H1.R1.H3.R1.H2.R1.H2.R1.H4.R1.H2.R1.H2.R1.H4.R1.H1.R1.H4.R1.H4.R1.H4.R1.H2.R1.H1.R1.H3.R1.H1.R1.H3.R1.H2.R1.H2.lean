import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876003) (lf 90119) (lf 90119)) (lf 25841543503883) (lf 15906611405) (lf 1693419987324829752)) (node (node (lf 792721505079378056) (lf 13825409102) (lf 792721505079378056) (lf 792721505079378056)) (lf 97318524493969) (lf 48934106488855) (lf 3326257)) (node (lf 32437673615371) (lf 66524279136281) (lf 121510666338460) (lf 3162467)) (node (lf 10625473221738958618640) (lf 811075) (lf 59930565173323) (lf 15369109520))) (node (node (node (lf 1006739467) (lf 128654538260526) (lf 1006739467) (lf 1006739467)) (lf 128655344107691) (lf 647241) (lf 3293443)) (node (node (lf 12147990677) (lf 133055537627226) (lf 12147990677) (lf 12147990677)) (lf 133603213615283) (lf 66526426882133) (lf 3440955)) (node (lf 33537319477275) (lf 32439015923739) (lf 761889) (lf 3457387)) (node (lf 434221) (lf 118211393167559) (lf 62129722712109) (lf 119856968712216))) (node (node (node (lf 1171471) (lf 12214796342) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 12470512453668838203458) (lf 3391773)) (node (node (lf 12282175639) (lf 15435956326) (lf 12282175639) (lf 12282175639)) (lf 12685058227) (lf 119311374647448) (lf 3162439)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 958565) (lf 3375481)) (node (lf 56628540137479) (lf 15638012103) (lf 64329148424243) (lf 117658213859356))) (node (node (node (lf 113811198828687) (lf 14630469699) (lf 113811198828687) (lf 113811198828687)) (lf 792729753094504590) (lf 7852499029) (lf 3162407)) (node (lf 101715094462601) (lf 11437260579666835849238) (lf 120410617757850) (lf 3211609)) (node (lf 720663361889681550) (lf 4228341791) (lf 127558852591782) (lf 3441023)) (node (lf 7046832169) (lf 129206509478091) (lf 68727329415253) (lf 117658348077086)))) (node (node (node (node (lf 1543626759) (lf 16241279011) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 5302214727) (lf 1711436585663037532)) (node (node (lf 1466517) (lf 15369683030) (lf 1466517) (lf 1466517)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 3359031)) (node (lf 10404369013426366930954) (lf 11511308765289616048152) (lf 778327) (lf 3359079)) (node (lf 88521357598865) (lf 1745101) (lf 1630362445917274154) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 11677958190) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 925773) (lf 3482023)) (node (node (lf 954862087519273109) (lf 15436914790) (lf 954862087519273109) (lf 954862087519273109)) (lf 16308953267) (lf 66526426882121) (lf 3178813)) (node (lf 85837127663781805736280076) (lf 11584834533905444192282) (lf 63229100089443) (lf 3285391)) (node (lf 1876137) (lf 117661570236615) (lf 68727060930605) (lf 128653061865496))) (node (node (node (lf 43432789811215) (lf 117660227125306) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 133605361361107) (lf 3408159)) (node (node (lf 118209782161559) (lf 15704391786) (lf 118209782161559) (lf 118209782161559)) (lf 12685058197) (lf 51133398278171) (lf 3244363)) (node (lf 18144022454295) (lf 68723570745373) (lf 2007269) (lf 3473785)) (node (lf 127005338443943) (lf 15638012041) (lf 1666395641519685682) (lf 126454307012636))) (node (node (node (lf 113261375897743) (lf 917571) (lf 113261375897743) (lf 113261375897743)) (lf 96218677297294) (lf 14832804051) (lf 3424553)) (node (lf 6789122479188201341064) (lf 101717107859607) (lf 8389369947) (lf 3473755)) (node (lf 87421510402190) (lf 1548473) (lf 62129454243913) (lf 83572547584016)) (node (lf 12416524455) (lf 128656686547147) (lf 112434528969722038816768052) (lf 126454441230366)))) (node (node (node (node (lf 4764917767) (lf 102266258800686) (lf 4764917767) (lf 4764917767)) (lf 90068884478223274941366282) (lf 12322848423038629232654) (lf 778303)) (node (node (lf 1728663) (lf 133055269191766) (lf 1728663) (lf 1728663)) (lf 63225878454323) (lf 118761685926086) (lf 3506487)) (node (lf 12550643867) (lf 12416639129) (lf 6376087631) (lf 3506535)) (node (lf 10805813401) (lf 47834058006599) (lf 130307900137643) (lf 86871619387416))) (node (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 925713) (lf 3211529)) (node (node (lf 47830836387863) (lf 1876080) (lf 47830836387863) (lf 47830836387863)) (lf 3825639475) (lf 8120901705) (lf 3350935)) (node (lf 103914654638229) (lf 103366643826858) (lf 133606435250403) (lf 3457393)) (node (lf 125356406571176) (lf 598087) (lf 130307430383788) (lf 10201563160))) (node (node (node (lf 25840603750407) (lf 126456320278586) (lf 25840603750407) (lf 25840603750407)) (lf 11142112670088899674150) (lf 14698602707) (lf 3522847)) (node (node (lf 118209782210711) (lf 16241279088) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 12765570287955624935450) (lf 3162451)) (node (lf 86441664369572614550798358) (lf 12685107373) (lf 1612345848116297766) (lf 3375485)) (node (lf 126455515512999) (lf 58829979623499) (lf 134156727894194) (lf 10469965852))) (node (node (node (lf 79724190736521) (lf 117661569302606) (lf 79724190736521) (lf 79724190736521)) (lf 62125695688745) (lf 14564368533) (lf 3326251)) (node (lf 7969822190145161576584) (lf 101167352135830) (lf 6241820701) (lf 3318163)) (node (lf 2214846493) (lf 12416589985) (lf 66528037642313) (lf 95667175669776)) (node (lf 11879653513) (lf 6241755211) (lf 134706416615604) (lf 10604183582)))) (node (node (node (node (lf 110511187435657) (lf 119858445107246) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 13893189774) (lf 3195139)) (node (node (lf 945853788618670228) (lf 15369715802) (lf 945853788618670228) (lf 945853788618670228)) (lf 102816619602099) (lf 118761685827734) (lf 3309881)) (node (lf 14698143899) (lf 833265998702641304) (lf 6375989279) (lf 3342697)) (node (lf 352291) (lf 56630687883271) (lf 129758144315562) (lf 102264782405656))) (node (node (node (lf 112711552868493) (lf 126456051843126) (lf 112711552868493) (lf 112711552868493)) (lf 12684992683) (lf 63228026200147) (lf 3375385)) (node (node (lf 47830836371463) (lf 1876088) (lf 47830836371463) (lf 47830836371463)) (lf 7852204085) (lf 119311441764505) (lf 3227973)) (node (lf 121508719730829) (lf 102816283967642) (lf 1876069) (lf 3424627)) (node (lf 56628540153895) (lf 860233) (lf 7584161841) (lf 100066027552796))) (node (node (node (lf 81605370723237347941498886) (lf 12483231802) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510375) (lf 5973385299) (lf 3227941)) (node (node (lf 84628054252200188107210772) (lf 16241361010) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772698647) (lf 120960977617098) (lf 3408215)) (node (lf 88521357615255) (lf 12684992669) (lf 128108608413863) (lf 3506557)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 2007157) (lf 100066161770526))) (node (node (node (lf 6493974569610265067656) (lf 126457662455886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11216124826914660876304) (lf 9003002018649834406036) (lf 3457327)) (node (lf 32437673631771) (lf 31339772813337) (lf 105181121517887267174711324) (lf 3473761)) (node (lf 18143888220177) (lf 103366442483872) (lf 128108541542600) (lf 113259361976336)) (node (lf 15637749897) (lf 630797) (lf 66527500640313) (lf 12482723875))))) (node (node (node (node (node (lf 1161964990027087878) (lf 15435874339) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 58827026571307) (lf 14832738445) (lf 68727329366109)) (node (node (lf 792721505079361672) (lf 13825441870) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879702673) (lf 47834326425623) (lf 3162419)) (node (lf 50029859659787) (lf 66524279119897) (lf 121510666272924) (lf 3195235)) (node (lf 88521357631641) (lf 11953940565911115726914) (lf 59930564976683) (lf 126453501706256))) (node (node (node (lf 2885787659) (lf 11677859886) (lf 2885787659) (lf 2885787659)) (lf 1417261) (lf 925775) (lf 3326211)) (node (node (lf 99516339658901) (lf 14630715482) (lf 99516339658901) (lf 99516339658901)) (lf 16308936883) (lf 5973401673) (lf 3473723)) (node (lf 51129505521691) (lf 11584834534455804051498) (lf 729121) (lf 3539307)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 68726792478797) (lf 10201374744))) (node (node (node (lf 17043571204107) (lf 12214829110) (lf 17043571204107) (lf 17043571204107)) (lf 15906250925) (lf 120410953392339) (lf 3490077)) (node (node (lf 14429659287) (lf 133056342933606) (lf 14429659287) (lf 14429659287)) (lf 16443154611) (lf 119311374549144) (lf 3211591)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 1876195) (lf 3408249)) (node (lf 88859811084653856798556166) (lf 13490512009) (lf 63228563054643) (lf 119857237147676))) (node (node (node (lf 95668115996815) (lf 1876035) (lf 95668115996815) (lf 95668115996815)) (lf 96768768688294) (lf 6241820693) (lf 3211559)) (node (lf 119307817394325) (lf 11437260579116744491030) (lf 1810525) (lf 3359067)) (node (lf 87971601793174) (lf 4228309039) (lf 127008761233574) (lf 3473791)) (node (lf 7046897705) (lf 129207314784459) (lf 68727329415221) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 983075) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 5302214671) (lf 1711436585663037500)) (node (node (lf 1728661) (lf 126458199326806) (lf 1728661) (lf 1728661)) (lf 1466419) (lf 12617996332616565440534) (lf 3408183)) (node (lf 10671595675) (lf 12416639157) (lf 778319) (lf 3408231)) (node (lf 10805829785) (lf 1876173) (lf 1630361895557480490) (lf 9664659472))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 630801) (lf 3514795)) (node (node (lf 1237015) (lf 15704342629) (lf 1237015) (lf 1237015)) (lf 16308986035) (lf 66526426882073) (lf 3244349)) (node (lf 86322065875085) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 1482925) (lf 126457663258823) (lf 68726792233005) (lf 10201464856))) (node (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 14698586323) (lf 3440927)) (node (node (lf 12282224791) (lf 133056611369066) (lf 12282224791) (lf 12282224791)) (lf 16443220149) (lf 50033349713947) (lf 3342667)) (node (lf 18144022454287) (lf 11658617006051033448476) (lf 1892455) (lf 3506553)) (node (lf 127005875314855) (lf 1663051) (lf 1666395090623021106) (lf 128653330300956))) (node (node (node (lf 1187857) (lf 16241279043) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 16443416787) (lf 3162411)) (node (lf 7969714099905612644488) (lf 100617327796375) (lf 6241869853) (lf 3490139)) (node (lf 1318945) (lf 12685025441) (lf 62129454243881) (lf 85771570872336)) (node (lf 11342766217) (lf 128657491853515) (lf 112434676543674628493180980) (lf 128653464518686)))) (node (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 90068884532266470469812234) (lf 113813078204559) (lf 25636356158)) (node (node (lf 1466523) (lf 14362280022) (lf 1466523) (lf 1466523)) (lf 63225878470707) (lf 972895731106496662) (lf 3522871)) (node (lf 14698127515) (lf 101717107875993) (lf 6376087583) (lf 3539303)) (node (lf 10805813393) (lf 56630687899719) (lf 129207851638955) (lf 10200834072))) (node (node (node (lf 9887797112474236461066) (lf 119858981978166) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 7315234829) (lf 1728595) (lf 3326221)) (node (node (lf 30238247673863) (lf 16241279077) (lf 30238247673863) (lf 30238247673863)) (lf 4094074931) (lf 8120901657) (lf 3547567)) (node (lf 103914386137229) (lf 103366643826842) (lf 128658297356515) (lf 3482023)) (node (lf 1368103) (lf 5973286983) (lf 7584194665) (lf 86871887822876))) (node (node (node (lf 43432789794823) (lf 128655343566906) (lf 43432789794823) (lf 43432789794823)) (lf 11142112670088899674126) (lf 16309215443) (lf 3211553)) (node (node (lf 1253401) (lf 983152) (lf 1253401) (lf 1253401)) (lf 34638441930803) (lf 12765570287405265141786) (lf 3277139)) (node (lf 86441664369572614550798350) (lf 12685107357) (lf 1612345848116068390) (lf 3391869)) (node (lf 126456052383911) (lf 58829979639883) (lf 134156727763122) (lf 10469998620))) (node (node (node (lf 97316511015053) (lf 119860592590926) (lf 97316511015053) (lf 97316511015053)) (lf 62125695688721) (lf 16443482325) (lf 3457325)) (node (lf 7969822190145161560200) (lf 101167352037526) (lf 8389369933) (lf 3375457)) (node (lf 18144022437905) (lf 1515697) (lf 66528037642281) (lf 100065222246416)) (node (lf 15637815465) (lf 7315497035) (lf 134705476960436) (lf 10604216350)))) (node (node (node (node (lf 110512261243017) (lf 11677769774) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 13893157006) (lf 3227907)) (node (node (lf 10537345173) (lf 126458467762266) (lf 10537345173) (lf 10537345173)) (lf 12282405043) (lf 118211594469526) (lf 3326265)) (node (lf 120409073901723) (lf 1531963) (lf 778329) (lf 3359083)) (node (lf 417827) (lf 98530627489893313900199942) (lf 129207784521898) (lf 10201096216))) (node (node (node (lf 112711552966797) (lf 128655075131446) (lf 112711552966797) (lf 112711552966797)) (lf 11611234445) (lf 63228026216531) (lf 3490073)) (node (node (lf 47832447049751) (lf 1015909) (lf 47832447049751) (lf 47832447049751)) (lf 7852236853) (lf 119311441666201) (lf 3260741)) (node (lf 6936696433977169445004) (lf 1548349) (lf 827491) (lf 3539315)) (node (lf 30239724199943) (lf 598025) (lf 1657386792527921200) (lf 102265050841116))) (node (node (node (lf 96217938927759) (lf 12483264570) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510351) (lf 6241820755) (lf 3260709)) (node (node (lf 84628054252200188107210760) (lf 1015928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 30239992635415) (lf 120960977617050) (lf 3424599)) (node (lf 88521357615247) (lf 851282596235411612) (lf 127008828350631) (lf 3359103)) (node (lf 3825541159) (lf 99740291179273090748661770) (lf 68727597867123) (lf 102265185058846))) (node (node (node (lf 720655664502898824) (lf 128656685744206) (lf 720655664502898824) (lf 720655664502898824)) (lf 11879702701) (lf 1761367) (lf 3522863)) (node (lf 50029859676187) (lf 66524279136309) (lf 121510733455517) (lf 3490145)) (node (lf 2214830105) (lf 581699) (lf 1049465172316979368) (lf 117657408552976)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 1693419988130267224) (lf 13825064995))))) (node (node (node (node (node (lf 1006706695) (lf 15704342563) (lf 1006706695) (lf 1006706695)) (lf 58827831877675) (lf 15906480269) (lf 68727329366077)) (node (node (lf 1237141) (lf 119861129461846) (lf 1237141) (lf 1237141)) (lf 11879686289) (lf 12617996333166656897094) (lf 3277107)) (node (lf 50031738740763) (lf 66524279021593) (lf 121510263619740) (lf 3309923)) (node (lf 88521357631633) (lf 1679561) (lf 1630362445917470794) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 647185) (lf 3350935)) (node (node (lf 117108525703317) (lf 14630748250) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 8120901719) (lf 3506491)) (node (lf 51131384569883) (lf 11584834534455804051482) (lf 1585318752055656480) (lf 3244397)) (node (lf 1417385) (lf 127008023060679) (lf 68726792478765) (lf 15369175064))) (node (node (node (lf 17043571204103) (lf 12482797626) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 133605092925651) (lf 3522845)) (node (node (lf 100615985504407) (lf 15436021862) (lf 100615985504407) (lf 100615985504407)) (lf 12685090997) (lf 119311240331416) (lf 3342663)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 1908965) (lf 3424633)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 1666395641519816786) (lf 10469810204))) (node (node (node (lf 113260302041231) (lf 15435874371) (lf 113260302041231) (lf 113260302041231)) (lf 96768768688270) (lf 7852433429) (lf 3309863)) (node (lf 101715094446217) (lf 101717107957927) (lf 6241869909) (lf 3391835)) (node (lf 87971601793166) (lf 4228309023) (lf 1908841) (lf 3506559)) (node (lf 89464347826477860678582280) (lf 129207314800843) (lf 68727597867093) (lf 10604027934)))) (node (node (node (node (lf 4764852231) (lf 1015843) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 5302181903) (lf 1711436585662906428)) (node (node (lf 1269911) (lf 128657222615126) (lf 1269911) (lf 1269911)) (lf 32439284441139) (lf 119311441748167) (lf 3424567)) (node (lf 102815008792731) (lf 101717107974297) (lf 778271) (lf 3424615)) (node (lf 10805829777) (lf 125358554317000) (lf 130307900334283) (lf 9664692240))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 925769) (lf 3547567)) (node (node (lf 17044108140551) (lf 15705350250) (lf 17044108140551) (lf 17044108140551)) (lf 1089973376620331187) (lf 8120901717) (lf 3277117)) (node (lf 103914386186389) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 1876141) (lf 126458200129735) (lf 110016382146554406048989228) (lf 133051108442136))) (node (node (node (lf 25840603750411) (lf 12483076154) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 16309199059) (lf 3473695)) (node (node (lf 14429708439) (lf 15704457322) (lf 14429708439) (lf 14429708439)) (lf 16443154581) (lf 12765570287955625001034) (lf 3457359)) (node (lf 18144022421519) (lf 11658900734476825231388) (lf 57731273252903) (lf 3187075)) (node (lf 127005875364007) (lf 50033081294923) (lf 133605898215603) (lf 10469900316))) (node (node (node (lf 2214731791) (lf 983107) (lf 2214731791) (lf 2214731791)) (lf 26941189365777) (lf 14832836821) (lf 3244331)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 68725718605853) (lf 3539291)) (node (lf 18144022470681) (lf 1548465) (lf 66527500755017) (lf 86871082516496)) (node (lf 15637749927) (lf 1679437) (lf 134706483601589) (lf 10604118046)))) (node (node (node (node (lf 9740205143287027277830) (lf 113261375242286) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 102816082665643) (lf 13893189830) (lf 3162371)) (node (node (lf 1728667) (lf 14362312790) (lf 1728667) (lf 1728667)) (lf 11289668611578937106466) (lf 118761685926038) (lf 3211577)) (node (lf 120409073885339) (lf 12416622745) (lf 6376054863) (lf 3178857)) (node (lf 10805780625) (lf 56630687948871) (lf 129758144512202) (lf 95667712540696))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651596) (lf 50033618231379) (lf 3211535)) (node (node (lf 47832447000599) (lf 16242221170) (lf 47832447000599) (lf 47832447000599)) (lf 7852171315) (lf 66526426767385) (lf 3178821)) (node (lf 121506572181645) (lf 103366643761306) (lf 133056343867619) (lf 3359091)) (node (lf 30239724216359) (lf 7047028807) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 43433863667727) (lf 12483166266) (lf 43433863667727) (lf 43433863667727)) (lf 11142112670088899641358) (lf 16309248211) (lf 3178789)) (node (node (lf 31338296188951) (lf 1015920) (lf 31338296188951) (lf 31338296188951)) (lf 31339772796967) (lf 121510733439179) (lf 3342675)) (node (lf 86441664369572614550765582) (lf 103916399665309) (lf 1612345298024710182) (lf 3416479)) (node (lf 126456052433063) (lf 50033081278475) (lf 1099011914909499570) (lf 10603487262))) (node (node (node (lf 97316511015049) (lf 13825253454) (lf 97316511015049) (lf 97316511015049)) (lf 62125695672337) (lf 14832803989) (lf 3408175)) (node (lf 1269787) (lf 100617260679318) (lf 6241755165) (lf 3408225)) (node (lf 2214846489) (lf 1515681) (lf 108807456308923179341512744) (lf 102264245534736)) (node (lf 12416524425) (lf 761933) (lf 66528306077753) (lf 11677319203)))) (node (node (node (node (lf 109962438246537) (lf 15369355310) (lf 109962438246537) (lf 109962438246537)) (lf 102266259734699) (lf 113813011087502) (lf 3260675)) (node (node (lf 12147957909) (lf 128657491050586) (lf 12147957909) (lf 12147957909)) (lf 133602945179827) (lf 1777753) (lf 3359035)) (node (lf 14698373275) (lf 33539064487963) (lf 761945) (lf 3391851)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1941613) (lf 113259898847256))) (node (node (node (lf 112161729937549) (lf 12214730806) (lf 112161729937549) (lf 112161729937549)) (lf 15906218155) (lf 12470404365078758056002) (lf 3522841)) (node (node (lf 47832446984199) (lf 1876092) (lf 47832446984199) (lf 47832446984199)) (lf 7852171285) (lf 119311374647496) (lf 3293509)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 860261) (lf 3309941)) (node (lf 56628540203047) (lf 7047159881) (lf 1990771) (lf 10469531676))) (node (node (node (lf 113810124972175) (lf 13825065027) (lf 113810124972175) (lf 113810124972175)) (lf 97318524477583) (lf 7852433491) (lf 3309861)) (node (lf 84122774184073) (lf 11437260579666835947558) (lf 120960977551514) (lf 3473751)) (node (lf 88521357582479) (lf 4228341815) (lf 127558852821190) (lf 3383707)) (node (lf 7046766631) (lf 99740291233316286277107722) (lf 66528306159701) (lf 10603749406))) (node (node (node (lf 792713258540826760) (lf 13825343566) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524526737) (lf 48934106587207) (lf 3178801)) (node (lf 32437539397643) (lf 31339772715033) (lf 121510733389981) (lf 3514795)) (node (lf 2214830097) (lf 614467) (lf 128108407095464) (lf 119856431841296)) (node (lf 1400875) (lf 15906480331) (lf 1693419988130267192) (lf 14362001443))))) (node (node (node (node (node (lf 2617319431) (lf 917539) (lf 2617319431) (lf 2617319431)) (lf 32438747488267) (lf 1695823) (lf 68727329235005)) (node (node (lf 1269909) (lf 14362124374) (lf 1269909) (lf 1269909)) (lf 11879653521) (lf 12617996333166656897046) (lf 3309875)) (node (lf 50031738707979) (lf 11511025036863824265240) (lf 778331) (lf 3342691)) (node (lf 10805829789) (lf 1745097) (lf 1630362445917470762) (lf 9664593936))) (node (node (node (lf 2885804043) (lf 11677925422) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 7583948817) (lf 3449251)) (node (node (lf 117110136316053) (lf 15435874405) (lf 117110136316053) (lf 117110136316053)) (lf 133603213631667) (lf 5973401625) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 11584834534455803985946) (lf 1859683) (lf 3309933)) (node (lf 1482921) (lf 127008023109831) (lf 68727060930637) (lf 126454038577176))) (node (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 14430150867) (lf 3359007)) (node (node (lf 118208171548823) (lf 15436054630) (lf 118208171548823) (lf 118208171548823)) (lf 16443187381) (lf 1794139) (lf 3162443)) (node (lf 1302559) (lf 68723570810909) (lf 1941733) (lf 3449251)) (node (lf 100617059377319) (lf 14564270217) (lf 1666395641519816754) (lf 15369207836))) (node (node (node (lf 113261375783055) (lf 15704342595) (lf 113261375783055) (lf 113261375783055)) (lf 96768768655502) (lf 14564368595) (lf 3326247)) (node (lf 119309428007049) (lf 101717107957911) (lf 6241869901) (lf 3440987)) (node (lf 87971601760398) (lf 4228243487) (lf 66528037642343) (lf 3539327)) (node (lf 11879653543) (lf 119860593524939) (lf 68727597867061) (lf 15369224222)))) (node (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 90067113590792198824411146) (lf 43435743043599) (lf 1711436585126035516)) (node (node (lf 1466519) (lf 14362214486) (lf 1466519) (lf 1466519)) (lf 63225610018867) (lf 119311441649815) (lf 3473719)) (node (lf 120407194837147) (lf 12416639145) (lf 6376087639) (lf 3457383)) (node (lf 88521223381137) (lf 1630279) (lf 130307900334251) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 598033) (lf 3383707)) (node (node (lf 30238650343447) (lf 917605) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 66526426865689) (lf 3309885)) (node (lf 103914386186381) (lf 102816351084699) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 1876149) (lf 1646665) (lf 110016824881924623227781164) (lf 10201530392))) (node (node (node (lf 43432789794827) (lf 15369453626) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 133605361377491) (lf 3490079)) (node (node (lf 14429905047) (lf 15704490090) (lf 14429905047) (lf 14429905047)) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3490127)) (node (lf 17044242358287) (lf 12685107381) (lf 1612345848116297798) (lf 3219847)) (node (lf 100067236446375) (lf 58829174317131) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 3288604689) (lf 1015875) (lf 3288604689) (lf 3288604689)) (lf 62125695688749) (lf 16443449557) (lf 3309867)) (node (lf 7969822186296669536392) (lf 101167352135846) (lf 8389369941) (lf 3244381)) (node (lf 18144022470673) (lf 1548449) (lf 66527500754985) (lf 9663963152)) (node (lf 12416589993) (lf 630859) (lf 134706416615636) (lf 133051511095326)))) (node (node (node (node (lf 92919001391241) (lf 117659421818926) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 113813011087502) (lf 3187075)) (node (node (lf 1728691) (lf 14630559834) (lf 1728691) (lf 1728691)) (lf 11289920815357093109794) (lf 972895731106496662) (lf 3277113)) (node (lf 12550660251) (lf 12416524441) (lf 6376054815) (lf 3309929)) (node (lf 319523) (lf 47834057990151) (lf 129758144512170) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 63227757764691) (lf 3244303)) (node (node (lf 30238650327047) (lf 983141) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 121508719730837) (lf 846779546229620890) (lf 133056612303075) (lf 3391859)) (node (lf 56628003282983) (lf 729161) (lf 7584194609) (lf 95667980976156))) (node (node (node (lf 81605370651179753903570950) (lf 133053390143546) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11142112669538808283150) (lf 1744981) (lf 3195173)) (node (node (lf 48932092911641) (lf 16241328242) (lf 48932092911641) (lf 48932092911641)) (lf 31339772796951) (lf 121510733373595) (lf 3359063)) (node (lf 86441664369572064459407374) (lf 12685058205) (lf 128108608643271) (lf 3441021)) (node (lf 1384489) (lf 58829979607051) (lf 133605831098546) (lf 95668115193886))) (node (node (node (lf 97316510998665) (lf 15369617486) (lf 97316510998665) (lf 97316510998665)) (lf 11215841098488869093392) (lf 16443416725) (lf 3440943)) (node (lf 17044376608779) (lf 1515577) (lf 8389369885) (lf 3440993)) (node (lf 2214846481) (lf 1450145) (lf 108807751488355205353373736) (lf 9664225296)) (node (lf 15637881001) (lf 893005) (lf 66528305946681) (lf 12214255651)))) (node (node (node (node (lf 109962438312073) (lf 126455514972206) (lf 109962438312073) (lf 109962438312073)) (lf 128654538801323) (lf 647245) (lf 3285391)) (node (node (lf 14295441557) (lf 14630649946) (lf 14295441557) (lf 14295441557)) (lf 12550840499) (lf 5973401685) (lf 3391803)) (node (lf 1286173) (lf 33539064422427) (lf 6241853473) (lf 3441003)) (node (lf 434217) (lf 98531217821732469624815622) (lf 68727060930667) (lf 117657945423896))) (node (node (node (lf 112161730035853) (lf 133053121708086) (lf 112161730035853) (lf 112161730035853)) (lf 12685025453) (lf 12470512451469814947906) (lf 3244315)) (node (node (lf 10671562903) (lf 128658296356966) (lf 10671562903) (lf 10671562903)) (lf 12416622771) (lf 977398781112287384) (lf 3342661)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 893029) (lf 3252619)) (node (lf 56628003266567) (lf 14564270279) (lf 64329148555347) (lf 113260167282716))) (node (node (node (lf 113811198713999) (lf 14362001475) (lf 113811198713999) (lf 113811198713999)) (lf 96218744414351) (lf 7852466261) (lf 3326245)) (node (lf 101715094462613) (lf 11437260579666835947542) (lf 990912328639266970) (lf 3490135)) (node (lf 720663361889681550) (lf 4228341807) (lf 127558852821158) (lf 3408255)) (node (lf 3825606697) (lf 120410416455883) (lf 66528306159669) (lf 113260301500446))) (node (node (node (lf 792721505079378060) (lf 133054732320846) (lf 792721505079378060) (lf 792721505079378060)) (lf 11879702697) (lf 48934106587159) (lf 3211569)) (node (lf 50031738724379) (lf 66524279136297) (lf 121510666338508) (lf 3539297)) (node (lf 2214797329) (lf 680003) (lf 1925227) (lf 9664503824)) (node (lf 32438747504683) (lf 13758980237) (lf 1693419988130136120) (lf 14630469667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220246ec44f0921 0x153a46fc8d30846 0x1542470c37b0702 0x94a471c197033a) (w 0x1d7438448e5808e 0x191e3ae864691cf 0x1e9a474c7470ced 0x23b62b388eb8966)) (q (w 0x23be46984b30f55 0x1062478c08d0665 0x23ac46248f380be 0x23d607a833291d7) (w 0x1cba47bc7470e89 0x157247cc7450e8e 0x12ec1c648fb8a62 0x23fe3a386f691fb))) (q (q (w 0x159c2fd49018e8a 0x226c08288509207 0x241e32386f2920b 0x1d94309490982aa) (w 0x2436327862b1217 0x1d6c309490f82aa 0x244e3a089118c5e 0x106248ac75d0e81)) (q (w 0x1d7437949178082 0x1bcc3ae875a9233 0x239c3a0475b8c26 0x159c481854f1237) (w 0x1a763ae869c923b 0x247e46084310f05 0x1fb4490c4310ed9 0x1af4378865c9247)))) (q (q (q (w 0x17fa492c3830346 0x18a438749279226 0x240a495c5551253 0x2454344492d9226) (w 0x24be1f284d8922b 0x1052489c9130bf9 0xe9c20a4931871e 0x24d60f6857c9267)) (q (w 0xbc249bc44f09b1 0x106249cc0c10552 0x18b4328493b87c2 0x24f610d82688ca3) (w 0x1e2a49fc1bd04a1 0xa9c17849418862 0x251615383309287 0x251e44f84eb0f99))) (q (q (w 0x252633c87330c99 0x5924a5c38f0835 0x1f6a4a6c167011a 0x252a4a7c7d70436) (w 0x2ac17849518082 0x141c284888492a7 0x255e08c84da92ab 0x1f8a4acc10502a5)) (q (w 0x94a4adc5070a1a 0x1d34341495d8412 0x125423785ce8d07 0x15642bd495f888a) (w 0xb1c2f945598782 0x179c19f860a8af7 0x9c42b985ba92c3 0x180447c85ba92c7))))) (q (q (q (q (w 0x5524b2c59f0ace 0x259e1b28175015e 0x157a4b4c37502cd 0x1d5437a496b839a) (w 0x31c0b3496d8ea6 0x205c063816292df 0x1840b249718fae 0x203c030882e92e7)) (q (w 0x25de317875092eb 0x1b324bcc6fd0df5 0x1bf436746cd8e66 0x25ee313868c8d9f) (w 0x1f6a4bec50f0fc5 0x1d74371497f86ba 0x1a924c1c6f31303 0x1d5434f49858c56))) (q (q (w 0x1baa4c4c649130f 0x44c4254985930a 0x26043a8498b8222 0x263e3b08612931b) (w 0x19e247ec4b911f9 0x145c43849918c52 0x14543f049938fbe 0x226228ac9930a32)) (q (w 0x141c45249938a0e 0x1a263ae8688932b 0xc924cbc91505c1 0x18ac34849998516) (w 0x26763a386da9337 0x2686244899f8c96 0x1d0436bc75d0dad 0x26964bd864a9347)))) (q (q (q (w 0x19e44d3c7330ec5 0x26a612a86798c26 0xbd233dc62d0cf5 0x129442049ab839a) (w 0x1d543a949ad9062 0x18ae315864e935f 0x68c34a874f0cad 0xa5c30f86848c9f)) (q (w 0x22240d8461f8cb6 0x26ce35a83829363 0x197a4dac8bd0361 0x58a312c1a30c4a) (w 0x26de08b865f817e 0x26e62a185490ba1 0x16624ddc11b02d1 0x1840b449bd8436))) (q (q (w 0x27062988596937f 0x1b924e1c11902c5 0x271e36c89c58eaa 0x106a4e4c5310bad) (w 0xe8420d49cb874e 0x273e366864c939b 0x12242a989290db9 0x1a36474868c8dbb)) (q (w 0x23a63eb83611021 0x23a41b3835f0fb5 0x25f64be87e091d3 0x25f428b85131109) (w 0x27462b3855292fb 0x274e284850d0fc1 0x1faa4eac50d0fd1 0x27663f789d78a52)))))) (q (q (q (q (q (w 0x14343f349db8a1a 0x150c2a485ce93bb 0x9544a4815493bf 0x111c24a49e186ce) (w 0x1bf43b244478972 0xd3c14c83308ecb 0x279615282f093c7 0x18a439849e78182)) (q (w 0x205c25288268e63 0x8e4123859893d3 0x27b63ae871a93d7 0x82419349ef8e82) (w 0x6ac18c49f1868a 0x1d1c39c49f3834a 0x27d63ae87348e73 0x1df24fbc05f1241))) (q (q (w 0x226a4fcc89f0862 0x1d424fdc833037a 0x27d439549fd93da 0x28063aa868a93ff) (w 0x180239ac9770e69 0x10c444749778e82 0x281634e87409407 0x1d1430686270ead)) (q (w 0xafc16283328c4f 0x281e4d78742858b 0x95a504c18702c5 0x1d3430a468d8d1a) (w 0x68c00186551417 0x80e101820b141b 0x211c3ed805d0ee9 0x283e25985fe8417)))) (q (q (q (w 0x1cda508c5db0fe1 0x27d43a047378eaa 0x82412b4a138b8e 0x285e19d860a942b) (w 0x1fca50cc3c70039 0x18540014a119422 0x61c0b246158c2e 0x18bc38d85868c2f)) (q (w 0x1c6e2ed85c88c5f 0x286e17089150c01 0x209a50ec2370441 0x136a50fc8590412) (w 0x142c4394a218236 0xe3c2494a238a0e 0x289e1808790944b 0x28a630882930651))) (q (q (w 0x1652316c62d0d4d 0xc0450746a787ca 0x28ae0558168941f 0x14d2516c1bd0aa9) (w 0x1a743a845358a86 0x28c627b8608945f 0x1062314c6290d1d 0x1424438468f87ca)) (q (w 0x28d621887789467 0x180251bc43110f9 0x14343ef4a398ace 0x256c1f28a3b8a16) (w 0x6cc0fe8268947b 0x290610d8264947f 0x1dea521c04104a5 0x10c43bd4a039406))))) (q (q (q (q (w 0x291e08c84e0948b 0x28d60c68a3510f9 0x1382519c50b1465 0x58a524c11d08a2) (w 0xe8420a4a4b8122 0x23f40618492949b 0x1b443a686548927 0x14343eb4a4f8346)) (q (w 0x294e08e84da94a3 0x1c8252ac50d0fd5 0x295e35187218e66 0x8fe11c823f04c9) (w 0x1c3a52cc1e704c9 0xa4c19246298c52 0x2976104858894b7 0x1e7a38ec7550e39))) (q (q (w 0x161a52fc3010316 0x106a52bc32714ae 0xa041334a618746 0x2996316832294c7) (w 0x212a533c1bd05b9 0x46408b8a698a0e 0x29b621888d094d7 0x2272537c5071135)) (q (w 0x1d343684a718a0e 0x1b1a539c6b50da3 0xf6435a86c78e9a 0x176c4414a758706) (w 0x29e608c88a294ef 0x183a53dc3e509c1 0x2444ab4a7d8b3e 0x2a0622784e094ff)))) (q (q (q (w 0xbc2541c7470e19 0xe32542c1d103d2 0x18420c4a8788da 0x2a2e1df84949513) (w 0xe32546c11902d1 0x1b92547c46f078e 0x184452b4a019402 0x2a46390858894af)) (q (w 0xbd2549c1cf0abd 0x2a560498a85950a 0xe0c0018a0b0d69 0x2a5e1468a0c9417) (w 0x295a54cc2cb0be5 0xa9c17a4a578412 0x2a761a883349537 0x2a7e2f385e51249))) (q (q (w 0x1f02502ca051471 0x2062550c88501fe 0x14ca551c8170a1e 0x142c40a45338a86) (w 0x14041c48502954b 0x2a9e22784948a03 0x136c554c4730b9d 0xf9420a4aab8892)) (q (w 0x2a2e545849a955b 0x17ca30fc61f0345 0x2abe2e9849508de 0x136a558c9070a49) (w 0x542559c4e107f6 0x175a55ac5170162 0x156c29a4ab7854e 0x2aee14d82f09573))))))) (q (q (q (q (q (q (w 0x249a55ec7550c91 0x1d6c2924abf8bb6 0x2b0e4e2875e9583 0x13a4562c613099a) (w 0x280416f4ac78a0e 0xd7421d8293099e 0xf341ea8a0a9403 0x2b2e1f484d89593)) (q (w 0x2b3616f89a502a9 0xce2567c11b0665 0x2b4608d84e10b26 0x7a569c59f0b09) (w 0x2b5e0fa8ad58786 0x2b66082836102a1 0x134456c8abd0dc9 0x10d45054abd820a))) (q (q (w 0xb0c165833095b7 0xd8407c815095bb 0x2b8600f808295bf 0x1342571c3a70935) (w 0x29641344ae589d2 0x133c4c1852494b3 0x188c35886ca9307 0x59a573c00307b6)) (q (w 0x2bae02e8ae98312 0x1742576c4310ee1 0x4340b24aef854e 0x2bce02e818515e3) (w 0x2baa57ac10f02c9 0x266c36f4aeb818e 0xb1c15f85d29337 0x2be6212877095ef)))) (q (q (q (w 0x14924d2c9a505bd 0x105a36dc6db11fe 0x108c41144178082 0x2ec4d0815091ff) (w 0x12cc29249a186ca 0x2bf60ba879495f7 0x1d9630987650dbd 0x243456c4aff8912)) (q (w 0x2c0e3af86129603 0x2b02582c4f71581 0x1d543af4b0789d2 0x2c2e3098b098ea6) (w 0x20a42748b0d8c12 0x1afc1c14b0f8bb2 0x5ac07687948d7f 0x149424482f701aa))) (q (q (w 0x1d0c37a86d90bfe 0x13a430487530eaa 0x176423784771052 0x1b663a8860a81ab) (w 0x1252588c365101d 0x2c562378b13819e 0x153c30989a70e1d 0x174a4d3c8230ace)) (q (w 0x2c5658a8b178552 0x31c3eb8365161d 0x1d543a18a0f0f2a 0x141c27486090ea6) (w 0x20a42ec880f0b3a 0x1802587c46f092a 0x208c2b3854f1236 0x126c1c78b19903e))))) (q (q (q (q (w 0x12e43ca808f0602 0x149c2e9880f093a 0x184a58dcb0f0b9e 0x269c40f4b1d8ec6) (w 0x2c7e0478494934f 0x209c58785d31636 0x1052587c819162a 0x2c3e5878b15875a)) (q (w 0x1b7a58dc16b02c5 0xd9457f46df8dfa 0x2c243074aff8176 0x23fc40a4b218c26) (w 0x1d9a587cb0f1647 0xca630983290c5a 0x136423980930ba5 0xb8a587cb0f09c2))) (q (q (w 0x3541ae854d0906 0x20442fd84cd101e 0x1a2c37182a9011e 0x1d543ae82ab0e86) (w 0x13a430487530ea2 0xa2c2ec83cb0b3a 0x173c41488270bae 0x27a440c881f0b1a)) (q (w 0x136a06ac8171546 0x2c7c06a84838126 0x173c2eb846f08e6 0x205206acb0f0b1a) (w 0x58c3eb454d8846 0x1a2e35986928b1b 0x1a4e30982df0ece 0x208a551c0b50602)))) (q (q (q (w 0x2c243054b0f9206 0x1d643074b098c26 0x1bee29286fb0dfa 0x59a592c3450649) (w 0xaa40e74b27831a 0x2ca60d2857d0abe 0x1a2c1714b2b8a62 0xe2459585b0965b)) (q (w 0x35429885d7103a 0x2cae1d5849081ab 0x173c2eb82c30be5 0x1f5a597c81d0587) (w 0xd943b88b3180ba 0x1ccc3b186130862 0x209c2b3854f0e1e 0x208c20a8419071e))) (q (q (w 0x208c2a6881f101e 0x2cce29385070552 0xd744088add0be5 0x2b7640e880f0c26) (w 0x125424e8903104d 0x176440f8b15019e 0x1d7c56e854d0ba6 0x18243a987550e86)) (q (w 0x163c59985d30bb2 0x208c1fe859d165e 0xe3441484e90a0e 0xbba2c7c81d01aa) (w 0xa9c4074add83a2 0x2062597c8e906ca 0x10041fe858f09b2 0x163e40e80d5071a)))))) (q (q (q (q (q (w 0x163c599c5310585 0x2c5206ac81d01aa 0x208c2a680d508a6 0x48409f87b68b1f) (w 0x2cd60b5833b01ea 0x20741fe844d0719 0x5422c7c58f01aa 0x1d3435a4b378176)) (q (w 0x1eda35ac3830e02 0x2ce60b58171027a 0x17ac35e86f10e79 0x159c2a74b3b8706) (w 0x1bdc4ce8486967b 0x2d0618782ee967f 0xe0a5a1c9330a99 0x2cc420c46b98d72))) (q (q (w 0x3d440a87711672 0x149426784230862 0x1d543ae86f50dc6 0xb3430487530ea2) (w 0x141c40e85d90be6 0x1742371c82909d2 0x10cc3718753812e 0x2d0c4f446e38a62)) (q (w 0xff420084050dc6 0x3542ce881d071a 0x15722c7c8230b1e 0x11342c746e38752) (w 0x24d42b1458f81aa 0x115440c475d8aba 0x2c0a06ac0d50b1e 0xc9c2c7c69f0eaa)))) (q (q (q (w 0x24d61e58b148d3f 0x3340618afd0fad 0x2cc61f08b1495fb 0x4142684b398a9a) (w 0x1c34498854e9687 0xd9430987610e8e 0xb3404c4b458fae 0x45c06685d3155e)) (q (w 0x20741ae88110556 0x126c06384c4955f 0x1c342a7838f0922 0x2abc30987610e8e) (w 0xf842ca8527168a 0x1c3606a881d071a 0x174c067857b05e1 0x13123b0c8e9054e))) (q (q (w 0x2abe248849b0192 0x12542628aeb15d9 0x1d8c309876101a2 0xe3c2a7870f0e66) (w 0x141c386880f155e 0x165429388270ace 0x35440e838d07c2 0x174c0d585f28e1b)) (q (w 0x2acc08e8093043a 0xf842cc870d1032 0x1c3640e838d01aa 0x136235ec6bd0705) (w 0x1c342a6470f87c6 0x173a2a6c823103e 0x2ce41c6470d8a4e 0x15362a6881d1046))))) (q (q (q (q (w 0xe0a3b0c1710a49 0x1bf4375476394e6 0x29ce23684d88dd7 0x3d419783291021) (w 0xa2c2cc84e103fa 0x2ce605d82de955f 0x2d1640f892d1045 0x2b943eb810315b5)) (q (w 0x1dc41e5805d158e 0x10c42148b150836 0xe643af87550dca 0x269c309838f0726) (w 0x206c3fa88131046 0x1f5a1ccc817103e 0xd7440846e5965e 0x2cbe04781628ebf))) (q (q (w 0xaa44074b47821a 0x2d1c408835d1693 0x1b941c48503030e 0x140c04484788a07) (w 0x2054263854d0732 0x174c2e7852711fe 0x1652281c829104e 0x2cd43064b4787ce)) (q (w 0x1b9c3ab852515ca 0x2c3a59ac4e90dee 0x2cd23a2c7470e8a 0x27a45918745126a) (w 0x176423b84731052 0x207c413854d0a06 0x2fc04981628a07 0x130c1cc86e50316)))) (q (q (q (w 0xe6641388ff102a 0x20a22c7c58f0649 0x173c2e985270732 0xe662a6850308de) (w 0x2d22281cb1f0ba5 0x126a3a2cb190602 0x1d163a2838f019a 0x1f5c3728175160d)) (q (w 0x23f43ca88270e8a 0x174c2938503093a 0x15341c4881d0b9e 0x2c443eb46e58732) (w 0x1e5406380c90e8b 0x208c4d3891d0966 0x175c1c78527103e 0x11bc58f84950922))) (q (q (w 0x209c2a686e50bb2 0x2c521ccc8290732 0x2064211881507ca 0x2caa372c8230732) (w 0x23a45574935925e 0x1664270832f0232 0x206406a8b2307ca 0x24d24d3c5d30732)) (q (w 0x1b944d3846f08e6 0xe662a683991032 0x141c40c83e5148d 0xe661cc8aa514a2) (w 0x133a2a6c9190e11 0xcca372c6131586 0x2466086870986a6 0x87249ac5930839)))))))) (q (q (q (q (q (q (q (w 0x269e40e82ab1652 0x2702523c3a70921 0x35429885d7134e 0x28bc30643998732) (w 0x2a960d98550934f 0x17ba557c04902a5 0x15142ac45ef8a92 0x17c62a485f08ab3)) (q (w 0x17ca2bdc5490af5 0x15142bc45f38a92 0x15f62a2857c8af3 0x2a3a2d8c5470b61) (w 0x11cc54c4a8f8a92 0x8460cc82109533 0x17aa2bac53d0ae9 0xdec1cf45eb8a82))) (q (q (w 0xf761be83dc873f 0xf621edc37d07b5 0x66410943d986fa 0x15de29e85768427) (w 0xa5a2f4c5410bd1 0x66c14a42978336 0x16be29f85ae852b 0x11022d6c53f0b59)) (q (w 0xdfc21e444186fe 0x10fe1bf843e887b 0x712107c199041d 0x65c0e141c5832e) (w 0xe761bd839c8387 0x14b21cdc37b0735 0x674295452d833a 0x14be0ce852e8a57)))) (q (q (q (w 0x111a4b3c50d12cd 0x144c56c44478186 0x2b662838ae49587 0x2cda52fca5f1125) (w 0xdf45734ae586ca 0x80e0cc820295cf 0x2b22566c3651599 0x141c5834ac986fa)) (q (w 0x2b6e1bf8ada960f 0xa4c1c5071305 0x188c00146218c42 0x186630c80028c47) (w 0xa30dc61b0005 0x19540d140038c3a 0x195632b81a28c3b 0x68a32bc6590345))) (q (q (w 0x19740d146598cb6 0x79633481e48347 0xe0a11ac6730469 0x1aec1c1465b8d6e) (w 0x184e3b386128707 0x792320c7550c81 0x1ccc11a41e58e8e 0x18ee37e863a846b)) (q (w 0x18f2321c6fd0c85 0x1acc322463d8d66 0x19763a687008c8b 0x1982334c74d0d81) (w 0x1d3433546618e9a 0x19ce3a787028cd7 0x195230cc74f0c31 0x1d3c32d46558e9e))))) (q (q (q (q (w 0x186e39f861a8cb7 0x1ae232bc73f0cad 0x1ca400146b38e7e 0x196639486588007) (w 0x18821c1c7290705 0x1bc435e46218de2 0x18ce35886328d6f 0x19c2333c6b10ccd)) (q (w 0x1ac434046718d62 0x1a6e358869a8d03 0x14b2311c6b10c45 0xe04295452d8702) (w 0x14be1c0852e8a57 0x14aa296c53b0a59 0x14ec297452b8a76 0x14de2a185368a5f))) (q (q (w 0x2a622acc1ed0ab1 0x145c57246b18a92 0x1aee1af89f08d73 0x2bfa35ec5131579) (w 0x143c50046c18a2e 0x122c0a784108de3 0x27144ce86cd09a6 0x1bf6581898f163a)) (q (w 0x2492380c0ff1649 0x15bc4924703876e 0x24454247298ada 0xccc11c821e8e67) (w 0x1d1e04a873f8672 0x121a3a6c6210d0d 0x1ae23a7c5ff1346 0x11a4554475581f6)))) (q (q (q (w 0x174423585d688d3 0x10444e781528ecf 0x273e1f584149347 0x208c56987211639) (w 0x2e431149f19042 0x106254cc1551403 0x26342684aa98796 0xd1427680ff0c1e)) (q (w 0xe5c1c88a0a931b 0x1c36219870c957b 0x1b52572c52715a5 0x10cc2e94aff8c46) (w 0x2c460d98560961f 0x2c820b0c0ab02c1 0x2c6641088230b3e 0x2c8615480cb05e1))) (q (q (w 0x2c962c3802f07b1 0x3d4594c43309b5 0x126a59bc487166b 0x18ac0a84b4988a6) (w 0x26bc3064b4b9216 0x2d3e4d7870a969b 0x133a3a7c0b50e9d 0x2d4630687010b82)) (q (w 0x166c5a9c23d0b61 0x121a5abc59516ab 0xa2c4a94b59816a 0x1d3e180874e92a7) (w 0x1c5a313c6270bfd 0x1adc3934b5b8d6e 0x2d7e1188b5d8b5a 0x2b4a5b0c3e509b9)))))) (q (q (q (q (q (w 0x176c294890313de 0x2d8e4a8848893df 0x2492584c59f1611 0xe725b2c5a90b4e) (w 0x2d5a5b3c6230d8a 0x10cc24a4b6987ca 0x13b407f8b5096d7 0x3ec27684ce96a3)) (q (w 0x1cce04b873296db 0x2dbe07a828b0665 0x6c21cfc6c3073d 0x1d8c21f4b71903a) (w 0x2b161e98ac48ec7 0x2dce2b281b30abd 0x12525bac1e30ae9 0x149c2e54b77818e))) (q (q (w 0x2dee2cf860896f3 0x133a2d6c7250b59 0x2ddc392c0f50866 0x171a4b8c7d712e2) (w 0x17943044b778a56 0x2dfe298859496fb 0x17ec30082b90bd5 0x2e0622084848bd7)) (q (w 0x1b4c1cc83af0705 0x206c2428b810866 0x17fa1d7c8251026 0x136a5bac5fb16ea) (w 0x1bbc27c4b819496 0xe3c24c44f98d66 0x18344b685248d67 0x2ccc1c383988ddf)))) (q (q (q (w 0x176c5bd4b83903a 0x7ee00b81fa96f7 0x35411e83850b61 0x3562988b7f0b36) (w 0x157a5c2c5d90ba1 0x14925c3c5630782 0xb2c2f94b3f967e 0x1f5c27b87609713)) (q (w 0x1d8608a811b0f6e 0x14c45bf83fb168d 0x2e3604a84dc9717 0x18325c7c09305e1) (w 0x3d44cc4b919616 0x12125c9c4db0ba6 0x25c3a34b95872a 0xd4410c83348e8f))) (q (q (w 0x2e660558b6a972f 0x2e6e14584330b91 0x2e125cec2a705dd 0x2140794b858a4e) (w 0x43c3db4b9f81e2 0x2e8e27986be9743 0x2e9627e84fb0719 0x16542cd840116a5)) (q (w 0x1f5c57e816296a7 0x2e025d3c16b102e 0x1b8a5c0c10f030a 0x1362371c55d077e) (w 0x44c26d4ba9971a 0xcc404983349757 0x1874335820e975b 0x263c39c85c4975f))))) (q (q (q (q (w 0x2ece2b2855c9763 0x3c25dac2a505e9 0x10ec5ca4bb7802e 0xcc23b2c765172b) (w 0x5425dcc2a70432 0x1ad42964bbb815e 0x2efe35a852e977b 0x2b723a9c7530b9d)) (q (w 0x53c2674bc1854e 0x14bc32e861c9787 0x2f1e1f08414978b 0x2d42498c3cb1261) (w 0x6140b24b51868a 0x24c42664bc980ba 0x24c636b8981090a 0x16325e5cb531751))) (q (q (w 0x133c055814901ea 0x5ac36f86eb090e 0x1f5c5d08ba68b1b 0x15725d0c17502f6) (w 0x2bf40b34ba7874e 0x5fc3eb877100ba 0x5925e6c16b02ea 0xbc53a4bcf80ba)) (q (w 0x2f46233892e94eb 0x1636485858d1581 0x8f410e4bd38876 0x2f5e06687d697ab) (w 0x2f664d986c707b5 0x24ba5edc0350275 0x2d62235c47308d6 0xb45ec4b59894e)))) (q (q (q (w 0x54c07b8a9897bb 0x1745d287d70f6e 0x10a43b886bf1752 0x1944251849f0862) (w 0x206c40e86131582 0x10440b87f51026 0x2f7e47f88150832 0x13725f0c3e51795)) (q (w 0xa3c2e34be3974a 0x5545eb45e38bc6 0x1334219849b0156 0x1bfc37986511302) (w 0x23f43ca8bcd0a4a 0x106c1e583e10082 0x205440e83a71266 0xe725e6c49d11fe))) (q (q (w 0x2f5e24384850022 0x291c1d380910931 0x2f9e57e849897cb 0x23fc40a8bcd17c9) (w 0x2f462368bd0979b 0x24ca5f4c3a30829 0x30c3ca4beb87ca 0x2fb624e84b30932)) (q (w 0x154a5e6cbcd1031 0xadc1c78b6503b6 0x182425884ad17da 0x176c5a2860d0bfa) (w 0x159c3fa88131036 0x1d443a08823103e 0x20a44c78a831222 0x2f364138bcd104a))))))) (q (q (q (q (q (q (w 0x2fb647f881517d6 0x166c11e8a490439 0x2fb429a83e50b2a 0x8f647f8815179a) (w 0x1f5c3db817117bd 0x1dc45d4805d174a 0x205420c881d0862 0x2e344974bcd91fe)) (q (w 0x25b43064b8d87ca 0xe8c5e6882292db 0x2f4c40c83e5082a 0x205c47f8815104a) (w 0x2f4c5f08818979b 0x205c4f48bcd0a6a 0x209447f8815047a 0x2f360678ae2847b))) (q (q (w 0xf7c1c681cf0886 0x20745f28933078a 0x176c306444383da 0x2f7e1e2875c97a7) (w 0x24443a88b7b1051 0x14925f6c8211046 0x2fb441349019202 0x126a11ec825047a)) (q (w 0xf2c2668afd0866 0x23f45f34afd882a 0x1e5440e841507be 0x1b0a5d0c47b1742) (w 0x6e42a84be78cb6 0x2ec0aa41b98ade 0x24c621d893097db 0x2bf41d084530731)))) (q (q (q (w 0x2fc61d0839897df 0x1c36569870d0999 0x17a635b873d0bd1 0xe725f9c0410835) (w 0xfec5434bf5801a 0x242c3758afc97ef 0x20541d38829160e 0x2e845604afd91fe)) (q (w 0x20541d38afd1032 0x10cc2c64afd91fe 0x1f5a5c1c8171706 0xe3c02e84890172) (w 0xf5c20a84190c46 0x1dc435f870d0796 0x10c4214842d0bb2 0x1b7c375871d0c12))) (q (q (w 0x242c58184350ea2 0x20842cf858d1222 0x1fd4409881b1706 0x23fc40a88291046) (w 0xf9406a470d902e 0x14b459289f081ab 0x17944d9865d0d8e 0x1c743048429085a)) (q (w 0x167c4888b030ea2 0x1c3440c80d51042 0x204c40d854b15fa 0x208c2de88ff102a) (w 0x35611e88271052 0x16ec11681df04ed 0x1a044108b190b3e 0x10a421686bf17de))))) (q (q (q (q (w 0x1d0437586010862 0x244448585e50e56 0x204c40d8b07168a 0x207c2b388ff102a) (w 0x44c28246819046 0x24bc2708385070e 0xe6622783e50732 0x14cc2e785d91689)) (q (w 0x1a0440c844f0732 0x209c41488ff102a 0x16ea1ccc0d5047a 0x2d940d1860f045a) (w 0x10b42a886b703b6 0x173c30085270852 0x1cac3a087511506 0x10cc21a85d90bce))) (q (q (w 0x16345a28911131e 0x159c3fa88131036 0xeba2c6c823103e 0x1b7c2148415071e) (w 0x208c5a2890b0bca 0x23fc40a881907ca 0x77c31243af8b7a 0x1afc2dd8601045a)) (q (w 0x1cac3a08429085a 0x244458c85e70bca 0xebc410859f168a 0x159c1cc88170b1a) (w 0x206c41480d5103e 0x208c11e87f51026 0x15942b040d5904e 0xebe24185d28733)))) (q (q (q (w 0x163648586eb09a1 0x1a0615d845f0bd1 0x1822386c4531625 0x1242340c60f0d02) (w 0x205440b845317e2 0x35424e823d11fe 0x115408e84e095fb 0x12745f289e89627)) (q (w 0x2bf2592c8ff102a 0x2bf606a8827094a 0x3440c815512e1 0xe3c1cd88dd0022) (w 0x1b0c0ec81950aa6 0x1dc435b865b0346 0x10c4214822d0bce 0x2a0c2dd86090a46))) (q (q (w 0x1cac3a8862b0dd6 0x2444485898f1632 0x20a457e88210b3e 0x12c43fa88131036) (w 0x12cc3ca84ad094a 0x159c47f849d13d2 0x8f406a8b25103e 0x1252008c8271046)) (q (w 0xe1459840d588a6 0x25c61f58932847b 0x2bf61c283890979 0x2c661c283a1139d) (w 0x174a592c3cb0839 0xaac19c4b318bb2 0x1a163428294968b 0x158a5c1c6b70e79)))))) (q (q (q (q (q (w 0x110e1d38ba70886 0x1c742c3842d14e9 0x206c2948b0313e2 0x208c2cf88ff1026) (w 0x2fd448749f19042 0x29d64c7899d0912 0x4042c4802902a5 0x280453a4ba1841a)) (q (w 0x10b435f89b30cd2 0x280627984ef0a3a 0x206453ac4e31719 0x23fc40a801109d2) (w 0x27c4221881e97df 0x23fc40a8bef0a6e 0x13a440c84f309de 0x110e41488250022))) (q (q (w 0x204424287611651 0x45d08669073a 0x206c2168a011366 0x13bc27187f51026) (w 0x44274881909e6 0x2444379859f11fe 0x1c7448586df0c56 0x20844f8851d1606)) (q (w 0x208c2218817171a 0x13bc27188ff102a 0x44274881909e6 0x208a000c829104a) (w 0x114426d44438862 0x1edc00087d7021e 0x13a440c84e309ee 0x121a3b0c0111052)))) (q (q (q (w 0x1b7c02e818502c2 0x2054221890b0ee2 0x205c40c810f11fe 0x43c26d84330ec2) (w 0x43eb881909c6 0x4427484f70f6e 0x6008851d1052 0x40b0c4551755)) (q (w 0x13a440c84f70f6e 0x600884e31052 0x2b8a3b0c091148d 0x157247fc095011a) (w 0x148400049f197be 0x10ec24340018022 0x280621d84848023 0x58a594c2ab0665))) (q (q (w 0xd5c09d4ba18196 0x26164c2832697bf 0x1bba37dc4f70df5 0xb4c14a46ef89ee) (w 0x1c1c341852b0b8e 0x189a169c6250c3a 0x1740b346838bb6 0x136c5cd833297df)) (q (w 0x17945b24b9b822a 0xffc01e4bf18bce 0xd142b982d297eb 0x17ec4818349068e) (w 0x176c3068b7b0bfe 0x1bd44d786f313ea 0x2dda169c6f711ee 0x26cc5b2865d0562))))) (q (q (q (q (w 0x13bc27985710b3e 0x17fc2fd89030c16 0x1bcc4fa85db0c1a 0x1bdc47b86f5135e) (w 0x15cc182860096ef 0x189421486be97f3 0x2ff607f84ce97f7 0x16c23aec5310eb9)) (q (w 0x175a5ffc5f30356 0x10c43b94ad195a2 0x300e211882e9803 0x20f2602c4311079) (w 0x174c41f4c078846 0x302e21287729813 0x301c417805d1801 0x16c6054c0d907a))) (q (q (w 0x13824bac80f12ea 0x302e228849b0826 0x68a607cc07105d 0x12cc3cb4c11856e) (w 0x86c19c4c139082 0x305e2598b06982b 0x20ba60cc28304cd 0x306e41e84230836)) (q (w 0x2c9a60ec3450c1d 0x2c9e6068773011a 0x307e2b8857316c9 0x3022593cc05164d) (w 0x20f2602c5d90bb6 0x5940c68c099802 0x2b02593cc0d164e 0x4043114c218966)))) (q (q (q (w 0x309615c860c9847 0x23ca613c1030c41 0xb0419c4c2987c2 0x20dc0d84c2b866a) (w 0x30be08a8334985b 0x30c6417805f1801 0x11b42378467075d 0x114c57143af939e)) (q (w 0x131425e80c3139f 0xebe1c483ae9867 0x119c2e74c339866 0x2f1c1c64c3588de) (w 0x30e62988c34986f 0x30ee52c81d304d1 0x9a261ec02915cd 0x25b250ec267143a))) (q (q (w 0x18420d496d8bb6 0x31061508330987f 0x166c2cb83fd07cd 0x13041c384c29887) (w 0x130e5c185ea8983 0x2e0e1ac83571859 0x246e300891b0aa5 0x31160a080870289)) (q (w 0x2d565bf853116a9 0x30e437183c50719 0x72413146e38a62 0xd441a78c2c988f) (w 0xc5418b8c2c9893 0x3ec28981529897 0x313e1d1838c989b 0x1382628c17d0f65))))))))) (q (q (q (q (q (q (q (q (w 0x274c24a895b011a 0x284428d891c98a7 0x314a28dc7f10a52 0x27744ad838d14e6) (w 0x136626c895a923b 0x27f653e89fd0b0d 0x175c4ed834514ad 0x256c08e80930fb6)) (q (w 0x29f24edc57f01ea 0x295e1a286bb145e 0x15fc2cf853313b5 0x17644d349db93aa) (w 0x1f6c2e98345064e 0x14d40fe811d0126 0x276c52a8b530b32 0x10043d984e101ea))) (q (q (w 0x294426c84e3174a 0x18443f9891d11e6 0x1fb4499895b13ba 0x274c52689d31476) (w 0x274c4ad84511476 0xe3423684da89b3 0x174c0d385f2923b 0x15742b08537039e)) (q (w 0x265e4cb8a38934f 0x1fba4edc0cf13a5 0x24c2eb851b8a36 0x2aac28d4a4d88a2) (w 0x2754299838d149a 0x27741c783a70742 0x28ec4ad83df13a6 0x136451e8a550fda)))) (q (q (q (w 0x27bc2eb87ee8743 0x126c24e808f0fe2 0x154228dc4510922 0x14cc28d4a4d9506) (w 0x256c1e589d30a96 0x1fb426c8a3d14aa 0x269a28dc3a10fe6 0x14dc1d78c33078a)) (q (w 0x126c4ed808f13e2 0x106c02f845117ca 0x256c51d89d313ba 0xebc28d89d4875f) (w 0xe8626c8a3d0742 0x248a1d7c2930b8d 0x6cc50d43a18742 0x13662ae85630aca))) (q (q (w 0xe8228dc08f0ba5 0x2c7c3b343a18a1a 0x19ec129495b986a 0x274e0668a8c934f) (w 0xe824eac37704c9 0x23c19949db819a 0x286e0b4836f13bb 0x30ec0e981a50441)) (q (w 0xe242624a3b943a 0x29462d2860a947b 0x295651189d30741 0xe84539c0cd1385) (w 0xeaa519ca331446 0x2a3624d8495077e 0x113c2eb4c3388a2 0x31561138a0c98a7))))) (q (q (q (q (w 0x28cc2858a350741 0xaac56883e898af 0x2472568c11b1566 0x734179491d9566) (w 0x316e0c68a0298b3 0xe8462b806102ca 0x315c03089d30a12 0x274e1d081190742)) (q (w 0x315c03089d502cd 0x25a417849d58742 0xc045028a2898bb 0x1e8453c88a1113e) (w 0xf842c988fd0bae 0x7f462e88331476 0x45c42580f513aa 0x127447f8a6f0126))) (q (q (w 0x5a444c8095092a 0x22141d08c5700c2 0x2756284850713a6 0x2a22502c46f0be5) (w 0x3341d08c5713aa 0x274c1d08509110a 0x23fc0b149d38a0e 0x255451183a1019a)) (q (w 0x158c0f681ce93ab 0x2a540b14a298aba 0x25544e983a101a2 0x1744fc4a3b93aa) (w 0x265a54aca230742 0x227c45183010966 0x2ac06387a10c22 0x20cc0de8a9502ce)))) (q (q (q (w 0x20644ea8a6f1476 0x141c4aa89d30742 0x166c5ea859492ab 0x275608c8164932f) (w 0x280a51dc0cd02c5 0x28cc02e8509019a 0xe9c2b14a338742 0xe844e18954952b)) (q (w 0xc641bc4a339466 0x315e1c7855497ab 0x275262ec3a50719 0x25564aa83a11466) (w 0x18324eac3a71451 0x149c2ec8555169e 0x2492519c5d70ba6 0xfe411983b903c6))) (q (q (w 0x183430782bd08ca 0x154c093812905ba 0x24a4321897b0ea2 0x1a8c35286a10d3a) (w 0x28cc4508293064a 0x18444ca84f7068a 0x225c4aa80f502d6 0x20640de88610ffe)) (q (w 0x1f0c41989d30a0e 0x2a1424d838f0a0e 0x42c049809514de 0x274c08c88ff14d6) (w 0x8ce4aa83a102b2 0x1662350c2930b91 0x276c0b446a38b3a 0xe6a119c3a10466)))))) (q (q (q (q (q (w 0x17224cac37b17ce 0x19ec12849db8e6e 0x29ae283877c9467 0x20625f3c5070f41) (w 0xa4c16e4c5f8a0e 0x15145d388a898c3 0x141c4194c638a86 0x317e4e98c5e98cb)) (q (w 0x227a633c48d0835 0x141c4504c698a0e 0xe0429d8a0c98d7 0x31be28388a298db) (w 0x21da638c3a70ac1 0xf0424c450b8a16 0x6f42954c73878a 0x31de1ba82f298eb))) (q (q (w 0x1f32119c23314a9 0x5746194a55868a 0x288c11989550742 0x31ee5a984dc98f3) (w 0x16c263ec3b10aa5 0x12743594c7f848e 0x32062ed85fc8d67 0x126c24a83a51239)) (q (w 0x56c2858451123b 0x8cc0ae8c791446 0x15e2285c9550742 0x114c29b457998e6) (w 0x5740ad8c0a9447 0xe84119850b12aa 0x317c1398c6898f3 0x154c35986009907)))) (q (q (q (w 0x31a463785670602 0x25540ae818b17ce 0x95433b8a8311ee 0x142c02e8a6b1906) (w 0x184462f81bd0742 0x19de63c82330082 0x14d424d8413132d 0x2a1415282a9012e)) (q (w 0x274c5378677181a 0xe84285895502ba 0x30da5f3c23318f2 0x2f942b0846718e6) (w 0x5745f383a715c6 0x264c28589550742 0x158a4c9cc790466 0x288e1d38ae31446))) (q (q (w 0x29bc33b8c771819 0x57463c89931446 0xe84119850b12aa 0x1746418a6a8cef) (w 0x264e28583a10466 0x29a4511c36f0665 0x28a429385cb0526 0xe9c0ad89d305a2)) (q (w 0x114c63580970866 0xe840ae850b15c6 0x95433a873712aa 0x317c33b81b31326) (w 0x19d611980410c22 0x19d4632837505e1 0x25540ae8ae3012e 0x19d61d082330a16))))) (q (q (q (q (w 0x1554294899714e1 0x14d41528a6f0366 0x104c1c782a918d6 0x75454280970936) (w 0x57433b89d30cea 0x8cc28589550742 0x19ec64182548ceb 0x317c53586750e26)) (q (w 0x6cc02e80410c22 0xe84119850b0cee 0x56c0ae850b1816 0x5764aa83a10466) (w 0x8ce08c809102d1 0x142e218818d0ef5 0x14240ae89550742 0x19d60fe8a428743))) (q (q (w 0xbcc33bc08f05dd 0x2556503860a8e27 0xcca4c9c09705e1 0x142444749d3854a) (w 0x174a0aec3a102ba 0xcfc19143a18122 0x1062503c35d051a 0x176c45243fb87f6)) (q (w 0x29a62cf860a9487 0x166a535c5290b8d 0x1e1a537c59707fa 0x2f9e43e8a71884a) (w 0x302e02580550ed9 0x302c3ef80470ef1 0xd9c1b187d89817 0x30de02a890e981b)))) (q (q (q (w 0x1f7a62fc0bb090d 0x108c43b4c658846 0x299e533800098d3 0x31ae43c84231181) (w 0x211c3ef80f90f7d 0x1fb407c87cc98df 0x13dc2924c7390aa 0x319663287ec98ef)) (q (w 0x1042566c0bb1599 0x31e643e88c1072a 0x223c641c42310e1 0x165c63f8334990b) (w 0x29943094c7f94de 0x83c310866e94cb 0x321e1418788841f 0x1f62644c11b0671))) (q (q (w 0x46432f497f92fe 0x1d7e1b1875e9917 0x20aa646c43b1305 0x1d12647c36506c2) (w 0x108c4234745981a 0x1d7c4a68061181b 0x2c9c1ae89b710aa 0x323e647897e9923)) (q (w 0x6c4649c2151759 0x324c6254c958fce 0x1d146478c9506ca 0xc5c1b483751922) (w 0x1f82648c311062a 0x324e24e84a5092a 0x17f264bc7e70361 0x25542fe4a139426))))))) (q (q (q (q (q (q (w 0x15ea64cc59f0ace 0x2f4a64dc5d10ece 0x327e2e38c9d8e6a 0x2fc650c11702d1) (w 0x240648085fe9947 0x59c652c06103a1 0x32a604b84e0994f 0x2e82655cb870751)) (q (w 0x157a656c2f50126 0x2542e94caf8a62 0x7bc0f482629963 0x32ce473855083df) (w 0xcd265ac43110a9 0x205265bc215047e 0x109451b4af995f2 0x1f34218876a946f))) (q (q (w 0x13a427587d29973 0x215421887749977 0x23fc5708066997b 0x874542823b046e) (w 0x24c17a815b04be 0x25424d8495077e 0xbd40f4896901a2 0x56e0688c910126)) (q (w 0x59c0ad837104c9 0xd7c65e415b81a2 0x2a1447f818d15f2 0x344049816702b6) (w 0x2a340e6806682b7 0x25a65718ca486e3 0x82c570c42310a9 0x2be41af8b2295f3)))) (q (q (q (w 0x1edc0bd879495f3 0x1e640bd87ba9647 0x2be60358af8994b 0x2be201cc0390105) (w 0x2a340e68371028e 0xbd40ad81e912d2 0x56e06880950126 0x227a1b8c4230f7d)) (q (w 0x1e3a4b4c8730846 0x1e8257cc7d10966 0x58a65fc8a30966 0x56e0ad80d106ea) (w 0x213a660c4430ee1 0x330e0d88c2d06ba 0x33161ae815b164d 0x1c1c2964cb5996a))) (q (q (w 0x28ea664c625198f 0x114c5464ccb8216 0x16c0668166999b 0x1d7c65a8775031a) (w 0x56e0ad8cc51056 0x1e1a3afc1171475 0x2acc1f44a3b8846 0x10c446443e989c2)) (q (w 0x56c1ba875e996b 0x3316274898282b7 0x333e047806702d1 0x334640c83631065) (w 0x2292669c4230f39 0x32ee65d87c309ee 0x21fa66ac42510e5 0x10c43c44cd794ee))))) (q (q (q (q (w 0x234a66dc8d119b3 0x176c4654cdd9282 0x1e342ed878899bf 0x338e308890099c3) (w 0x205a672c4b30bb6 0x2c9a673c83106c6 0xe544174ce986c6 0x129c36d801099d7)) (q (w 0x1b6e3088795104a 0x1a0a676c5291071 0x138c41383010956 0x24405f8a530f2a) (w 0x203c3a28163104a 0xf945684cef8676 0x2441558b130e7e 0x184459f4ad182c6))) (q (q (w 0x1d145688cee99e3 0x1d7c3a24ad19052 0x339c6748ad099df 0x1d140b189dd19de) (w 0x1b6c598862695a3 0x209c18084ab1646 0x1edc414879509da 0x246419d8b2706c6)) (q (w 0x339c5688cd113ba 0x24404780ab0ebe 0x1d140b18745017e 0x1da236dc745022e) (w 0x2b463d589198862 0x33461ea83cd15b5 0x248a674c2831801 0x15942af4cef8506)))) (q (q (q (w 0x276450887e90bf6 0x22c1618c930fde 0x149c3f887e7013e 0x1db40be85249927) (w 0x3a40768017093a 0x13dc64886111926 0x12940084c938fe6 0x175c3f087e30fde)) (q (w 0x2ac04880c309c2 0x161c1e585271926 0x27b44bc88f70b12 0x1d443ac87570dae) (w 0xcac3f5859f14fa 0x98c0fe894f065a 0xcec12586110636 0x253e3f984f70fe2))) (q (q (w 0x175c3a889d90c5d 0x1fac299859f14fa 0x23c19c8c1503fa 0x13dc3f4808d0122) (w 0x27f2649c7ed0fe6 0x7f43f589d90b3e 0x22c19c8c150ba6 0x11c404485f3010e)) (q (w 0x1fa464980f101d2 0x13dc4a781c903d6 0xd3c3f687f3192e 0x1b6c1bc833b06a2) (w 0x1e446778c910f66 0x5c040494f8db6 0x20bc3b9805f13fb 0xde462484230862)))))) (q (q (q (q (q (w 0x1e5c648883d19d2 0x253e36d894f06ca 0x6c20afc0bf02bd 0x96c13d827f1856) (w 0x1b6c02d8ad09893 0x253c4a6894f136e 0x2cbe5978332929f 0xd943c8810d06a6)) (q (w 0x30b2649c94f0f2e 0x2eb2677cc9706ca 0x1b6c1a9837904b6 0x33ce6498c91129e) (w 0xa0c49183651811 0x32444a7835306f2 0xf2649c6db1926 0x33d609d813f0806))) (q (q (w 0x253c6798af11925 0x2bc610d8c42929f 0x2c3a2cdc21b0b35 0x28ec3bc4b0f8bb2) (w 0x45c0b24a3b946e 0x324e52583e89887 0x33ce030805b1475 0x1fb2621c6db1886)) (q (w 0x30c267bc83d06ca 0x27dc3ef4c3186ca 0x33dc36d84231862 0x284467149f79886) (w 0x1ecc3f784b302f6 0x339441f4c318fe2 0xd940ba88431082 0x4742e98cbb1862)))) (q (q (q (w 0xafc1638111012a 0x99c0f48cef058a 0xde417b89f313ee 0x310c4a780d30db6) (w 0x11545b6883293ef 0x174c1b286110866 0x183441f85d90556 0x1bd44c089af17a6)) (q (w 0x184425985250de6 0x13dc4a7816d0676 0xd4c1b287b91086 0x33961b2884113ee) (w 0x23dc3078c1f0c01 0x1bdc2f285e7135e 0x5ec2928ce30dea 0xc0467b84f70966))) (q (q (w 0x1f943f887f30f66 0x33943ec87d50fba 0x18444fb833b06a6 0x2ca24a7cc43129e) (w 0x167c3f549f79962 0x1db42188cf69963 0x1b6c4a7828319cb 0xd946744cf99886)) (q (w 0x1b6c4a78cf719f2 0xfd438146db9886 0x182411681df056e 0x7ba381c5bb0c16) (w 0x16ea4a7c1a50442 0x640754c438ace 0x1f7c212876c99f3 0x2c0c38e858699f7))))) (q (q (q (q (w 0x33fe1e984d099fb 0x15f2680c11509b5 0x161a681c1f7078a 0x13a43f14d058412) (w 0xf141df88fa9a0f 0x30e43f382c2878b 0x12a45ee4d098a62 0x121426684cf0942)) (q (w 0x18243a886d71302 0x25f40a187b309da 0x1f7422a80950fc6 0xb2c21987e10fca) (w 0x22c3a985d90be6 0x100420287f30586 0xfb41f08b7f0b3a 0x14c42bf87e70712))) (q (q (w 0x1eca5eec7f1080e 0x263412482470286 0x26363f9859d0b62 0x69410b857d1525) (w 0x157c0f982669a17 0x342c64b821d0392 0x24c3ed898d1382 0xf2c20982ab0552)) (q (w 0x11dc3f1897d16aa 0x11342e7892f0bda 0x2f741c684690ece 0x14c43f383a70746) (w 0x289c2fe4477871e 0x2444684874101de 0x176423b87df0a22 0x26363f885310b9e)))) (q (q (q (w 0xea44c6891d0fc5 0x2e1c2b281f703f2 0x325c10e81c90abe 0x263623b85310fce) (w 0x85c54983c11a15 0x1f644bf898d034a 0xaa40498089011e 0xaac29880970546)) (q (w 0xe1422a8b468783 0xf042eb84530752 0xf0623b85310b22 0xe1c161845507cd) (w 0xf0453784770fce 0x24741d4498d8a62 0x11dc2248093011e 0x29bc4c6838d0ece))) (q (q (w 0xf9c29887e70782 0x11dc29883c114de 0xb0c1c48b548783 0xf0429887e708a6) (w 0x1d3a1e0c4770752 0xbc43ec44498956 0x3bc3c884ab0e9e 0x10cc04b80910116)) (q (w 0x1d4c2ec82c30af6 0xe941e187e10a2a 0x1fc41e08387077e 0xf0623b85310fce) (w 0x16442be838516a9 0x23ec298856303da 0x13a426644778782 0x23dc25285fa8a2b)))))))) (q (q (q (q (q (q (q (w 0x1f844be85150dce 0x10cc22a84530fc6 0x17642f682c30fe6 0x14c43f387530fe2) (w 0xf2c1e088fb0aca 0x17ca23bc47716fe 0x25c28ac5d10ece 0x28a22c8c53108ee)) (q (w 0x16442eb46e78552 0x11dc64b82170dce 0x23ec298856303da 0xe1c3ae44778782) (w 0xf043f380970586 0x1d9c5ff43c18a62 0x165c53783c10ba2 0xfa1e0c53108ee))) (q (q (w 0xf0c040807d0326 0x17c11f4477870a 0x14a44958b1c8b23 0xd7c07f858c8dcf) (w 0x1d3e64880ec8b1b 0x1d7642c84ab0f31 0xd7418d8b27191d 0x129425387ae9257)) (q (w 0x2636259879e92fb 0x224a4e0c0cb1959 0x21c25bfc97d131a 0x12525eec79d094e) (w 0x1cd43054bff812a 0x2d3e5a785508e6b 0x2dfa656c4a70f59 0x264c24a4d0982b6)))) (q (q (q (w 0x1fc2685c0d11327 0x343e3c88d0d8966 0x12746848d0b16fd 0x342649583611a1e) (w 0xbc40c580890e9d 0x324424e8b27018a 0x2482062c35d1a12 0x3244c9435d832a)) (q (w 0x1fc425287e10e9f 0x342464880c512fe 0x31618d849d06c2 0x25fe1ac8357192d) (w 0x99a4c9c3c10fdd 0x10620f6c1f303da 0x2eea1f5c38507d6 0x32d43c2416d82da))) (q (q (w 0x14cc0e481b09777 0x136c65d4cb58a86 0x19c43654d0989c6 0x34461e1801c9a17) (w 0x1802689c49901e2 0x10b42d98bf105fe 0x1ee268ac60d0c1e 0xa1c6164d1781f2)) (q (w 0x28c0794c2d850a 0x346e02a882e9a33 0x347635f804d0c45 0x2632625c3111895) (w 0x144c5a1498d894a 0x317e28b8c5e9687 0x2db2008c50f0021 0x14645574b6d8a26))))) (q (q (q (q (w 0x25662898958955f 0x2fb25cac5111729 0x6746364bed8a2e 0xb0e4ef82c298db) (w 0x17a23b1c37f0ec5 0xdf45ec45e98a82 0x1d96288876497b3 0x324a107c199041d)) (q (w 0x14fc5b24c938232 0x307e29e8c1e96cb 0x1ca25f8c53f17e1 0x145c54c47298a7a) (w 0x1bf628c86fc9533 0x25625acc50916b1 0x143c500495986c2 0x2fb61b28bec9403))) (q (q (w 0x2b124fbc2ab13ed 0x62c1ae4ac58a22 0x24c628789309a3f 0x348630d863700b1) (w 0x6c2691c1710fa5 0xf944794d25909e 0x2840858cf49a4f 0x1045154cf586ae)) (q (w 0x34a627184da9457 0x323606280ff1919 0x1bea695c5290aa1 0x10943c646fb8c22) (w 0x10943df4d2d9106 0xd1437d4d2f8ed6 0xc2c0d84d31818a 0xe542a94d33861e)))) (q (q (q (w 0x34de383852e9a6b 0x34e6187830b16e1 0x34ee4418395118d 0x1bba69ec2c105e1) (w 0x42c5d046ef8c22 0x35061f583ac9a7f 0x2e3a646c4eb1919 0x184436e4d4382b6)) (q (w 0x157c5c3857c8dbb 0x85c15485369a8b 0xc3c6a285431a66 0x98c49582f305ea) (w 0x161c2cf87f29a8f 0x17fc6a4c74113da 0x1fb406285d30bb2 0x14dc3f583610fe2))) (q (q (w 0x325c6a282170a4e 0x24417b830f0616 0x351c04782ef0196 0x24ac1b0826303fa) (w 0x85c69987129a8f 0x352e13185430a66 0xaa417a80910bad 0x24ac6a38d4b1a9b)) (q (w 0x159c6a486009a97 0x1fc43f489d90fd6 0xbdc06283610fda 0x3526213878a93b3) (w 0x351c10b8cf313b1 0x352c13181fd04ce 0x33ce218878093b3 0x34cc64b88b100b6)))))) (q (q (q (q (q (w 0xd84187830b13b2 0x24ac38982671256 0x351e212888093b3 0x352e32a8695060d) (w 0x353e1b084230fd9 0x3546132823b00fd 0x1f7c218876d00be 0x71c1858c971a9e)) (q (w 0xd8449589d90fda 0x14bc1d886b49a9f 0x189c3418a7d0bca 0x1ecc27b860f0b4e) (w 0xde419d897f0fe6 0x26bc2a885531a9e 0x18043a0874311ce 0x1f740e381b3018a))) (q (q (w 0x1fb43f885670fca 0x24ac4ec81cd0fd2 0xffc01f462786c2 0x8fc20c807f0d07) (w 0x10c43ef876d00be 0xbdc1bc897f0846 0x71c1b087ed0c4e 0x2f12313c92b13b2)) (q (w 0x23dc4818b770572 0x159c46d46b58dee 0x2e3c5d04b77918e 0x16c4a64d4f8196) (w 0x21f421287871aa7 0x10c46a987789aab 0x71c6538d550846 0x27646a782e9039a)))) (q (q (q (w 0x21e2174c6271256 0x13ac3be46278846 0x25e44df85250232 0xe3c2a987110196) (w 0x1de43b58567187e 0x247c21184310f16 0x7340d980c50c22 0x61c0b5892b13b2)) (q (w 0x2c82388c2e9031a 0x323410b88d11a66 0xeb4447889f07d6 0x32c4df8d430232) (w 0x28dc0308c3f04ca 0x1c4445887cd0f0e 0x5ac49589d9039a 0xfae174818d030e))) (q (q (w 0x106a388c36118ca 0xe3c218876d00be 0x3141b0891b146f 0x28dc4e84c8d8ace) (w 0x28de1b0874111ce 0x16a437986b51965 0x13dc69885250b3e 0x159c0628611068a)) (q (w 0x2fe41ae87908d6b 0x5ac0628a370d6a 0xd843f287d50fba 0x64c490435d991a) (w 0x1fcc1ae87b30d6b 0x1fa43f882e90366 0x1fb449589d9039a 0xba6388836107d6))))) (q (q (q (q (w 0x1741aec0cb02cd 0x108c21888150ee2 0x314308852502d6 0x208c18d88e91256) (w 0x20521f5c35f05d2 0x13a42118819171a 0x2e0440c471189c6 0x138c27b84e90f6e)) (q (w 0x1d2c4bc83eb1982 0x23a406285670c02 0xba441388230636 0x43c5d049d986be) (w 0x1edc40c8187146f 0xde25c0c4f709d2 0x17443db82e5030e 0x14c419d83450abe))) (q (q (w 0x176c5f888250c1e 0x15942b985710bb2 0x26bc47b86010bfe 0x3141f586f50dee) (w 0x209c40987f51046 0x23a45c089d9103e 0xd7c49582e90636 0x276602e894c87d7)) (q (w 0x108c21888150ee2 0xc6c4748823030e 0x353a646c35f05d2 0x34c40b58b231922) (w 0x20842cf8c8d0f6e 0x208c18d88e907d6 0x20a449582e906be 0x165a1f5c35f05d2)))) (q (q (q (w 0x10bc5f84b23843a 0xd1469883050dde 0x6343db87950ee2 0x3140b581870316) (w 0xfac41488130fea 0x208c413831b11d2 0xfa062c35f05d2 0x1fc1ff812f048a)) (q (w 0x1dc402e841902ca 0xde42118431102a 0xfac17b8823018a 0xd7c174831b11d2) (w 0x3160c6894c807f 0x10c440a877100ba 0xddc6a742e98846 0x24ac18d88e906e6))) (q (q (w 0x353c3b6435f807e 0xd84141837306ee 0x10c41af803f1256 0x165c53785b087d7) (w 0x230c2b388d687ff 0x22fc2b388cc91d3 0x9ec13f81b094df 0x329e45c81b0991b)) (q (w 0x2e3a655ccab0ac5 0x2e3e06589bf0196 0x32ce3068bf10c1d 0x2244698c5db1129) (w 0x354e1e9858a9a87 0x22c4646830b171d 0x24ac01f835f07d6 0xd7c01f828317ce))))))) (q (q (q (q (q (q (w 0xd841f587ed07d6 0xd7e2598ce2807f 0xd861a8834f0361 0xfae0d5821f13c5) (w 0xbc2495c3051249 0xa9c64d4b8f8192 0x14540e5853297cf 0x355e1538b9d1aab)) (q (w 0x338a6acc43b0b89 0x13dc6714b319662 0x2d3c3054d5b8966 0x2e725a7c59f0a52) (w 0x34ca6aecbc103ce 0x176c45e4d5f8a86 0x6c46b0c8b9116a 0x1e24213887e9ac7))) (q (q (w 0x150c0d84d6591a2 0xa6614c81b09acf 0x35a646a85db11a1 0x159c2e389ff0b75) (w 0x89c5d749ff8a52 0x195c355834a9ad7 0x1ecc1b287b88d57 0x1b6c0c98ce49adb)) (q (w 0xd946004ce5991e 0x35b40c98ce51adf 0x35c667b8c8f0db6 0x35ce3f183651065) (w 0x21026b8c4f71ae1 0x35de41f8d758bb6 0xd946bcca110fdd 0xd943ef4d779aee)))) (q (q (q (w 0xd9441c4d7b905e 0x159c2fe4d7d8fd2 0x47465483329aff 0x360610d8bac9953) (w 0x323a6c1c42319ed 0xcec2ec8d7713ee 0x347c507879093ef 0x27dc304875711ee)) (q (w 0x33dc64786db0fe2 0x35bc4fbc7d91ae2 0x2aa42c44d6f99ee 0x9940fe821b1076) (w 0x1bcc4f68d6f00be 0x33dc4fb836519d2 0x360c6bd8c8f0e8a 0x1dcc0ca8c129553))) (q (q (w 0xd9455485250862 0x1b6c0b5861113ee 0x27de6b88cf7191e 0x2aa63f583651075) (w 0xcec4fb859f1b02 0x27de67b8745191e 0x17a2609cbad191d 0x11941bd83b50ace)) (q (w 0x15542a8860d057a 0x19144948751024e 0x134437686e91302 0x14d42de8b4501ea) (w 0x311c27681b31afa 0xdac6778d6d04c6 0x304c1a8834f06a6 0x5ac30883e51ae6))))) (q (q (q (q (w 0xf2c2d389f70db6 0x86c2cb8527137a 0x167c5548c8f0b3a 0x35ea15ec74519ee) (w 0x1b6a15ec2bd1b06 0x323c5d68c8f06de 0x17a622785ce86d7 0x1dca322c0f70c45)) (q (w 0xf2c6bd843111e6 0x1d444f685890846 0xaf44fb8cf714fa 0xdac10d8aa903fa) (w 0x3002374c745191e 0x1ba427b8d6d0326 0x1ba66478cf70db6 0x35ea376c11509b9))) (q (q (w 0x33dc3a2842311e6 0x27b42c483cb1242 0x27dc67b8a7d0ea2 0x86c55481fd057a) (w 0xd943a28c8f06d6 0xd9467242bd8dd2 0x13dc15e436b8dd2 0x279a15ec36b1ada)) (q (w 0xfc3ed836b9922 0xa62374c791057a 0x1492490c285050e 0x10b45f849bd85a6) (w 0x1f7425986ef13ef 0x75c0bd833b0faa 0x1fb41a8834f192e 0x1f6a554c03f0fb6)))) (q (q (q (w 0xce2600c03f175a 0x325c18782f1011a 0x3004609c34f06a2 0x2aa43f84c01854a) (w 0x33c3f084a70df6 0x325c0bd830f05e2 0xd4c1a783510f66 0x1f6c15e82a50676)) (q (w 0x12cc5984aa9807e 0xbc417b87f11862 0x2343d9817b057a 0x1ba41998111012a) (w 0xfc3ed82bd054a 0x2eb2374c6e91552 0xc2c64b8aa986a2 0x2e8a598c03f0fb6))) (q (q (w 0x17942f386e90c4a 0x18045fc85710fe6 0x1f943ea87dd0bfe 0x88c3f6879105ee) (w 0x2e8e64887f11a1e 0xf2c3f186ed0f65 0x162427184e909ee 0x1f6c3f9859f0dd2)) (q (w 0x1d044f687ed007e 0x7f410c87eb1746 0x1f6c1858c971662 0x184457d4b31807e) (w 0x126c1df8a8695f7 0x12ac0084ba3892a 0x2cc61878b309863 0x1f6c59883750db5)))))) (q (q (q (q (q (w 0xaf43f94b31807e 0xfc3ed8c0119cb 0x33a62cf89fe9803 0x2d3a374cd090dd1) (w 0x165a5a7c5db0ace 0x1db2677c3ff0486 0x2341784cf784e6 0xfc3ed832f1adf)) (q (w 0x35c66008ce51662 0xbc26b9c3cb09c1 0x35c41994d77819e 0x1ba26b8c03f0fb6) (w 0x72c3f98ce50e66 0xd4c1a78c97038e 0x1f6c6b88239065a 0x1ba66008ce5007e))) (q (q (w 0xbba600c4331a51 0xa946728b310dd2 0x1ba601f87db19ca 0xbc417981cb0531) (w 0x2c2e5858bd29663 0x2c1c2c98b130fc5 0x1e443f7817b0a2a 0x35dc0608b0b131a)) (q (w 0x1fc40ae821f09ee 0xd4c3d9833b0dd2 0xc3c17881c70fe6 0x34a61a8834f192e) (w 0x2c3e2678b0f0c19 0x242c48886eb0ea2 0x35ee0ae8b0a9ae3 0x1492609cd291825)))) (q (q (q (w 0x304c177496d92da 0xd441a78c97061e 0x34a658587f09827 0xa9c3f7815d09ee) (w 0x1ecc19d86e91826 0x311a609c7f306a6 0xe543ef4d7d84fe 0x1d043a88d149b07)) (q (w 0x1f943ea87dd1222 0x1d446594d158dd2 0x1f7468a84b11222 0xd3c64b81d70faa) (w 0x1fc43ec87ed06a2 0x1fcc1a987b309ee 0x57460986e90676 0x1fbc1e087ea9827))) (q (q (w 0x345610d8d7c9967 0x2d9460f84a90bf5 0x361e14982de9b0b 0x2cc239ac7350b8d) (w 0x72c2af81f70cee 0x242c36784109b13 0xfc36d87989b17 0x363e3d281b09b1b)) (q (w 0x6c26c8c7470ba5 0x359c28a4d93915a 0x6c26cbc30f1b2b 0x6f4417487790ee) (w 0xfc4084d9990f2 0x3e43e14d9b8002 0x15da6cec15312b2 0x14a444d4b5b96b6))))) (q (q (q (q (w 0xfc1b1882a9b3f 0x2ec057879e9b43 0x20ac104883a9b47 0x369e05584949b4b) (w 0x30860ae8c210f59 0x36a60be817b0ed1 0x1eca630c03f18c1 0x1eea6d5c0ff020a)) (q (w 0x2c44244dad81f6 0x20c26d7c7990fb6 0x368e6d187970162 0x36c60de80af0f4d) (w 0x16226d9c8a90361 0x28cc3094db58796 0x2acc5d184da9467 0xfd45054db7889e))) (q (q (w 0x268e28c89a29b73 0x31526ddc03f1639 0x315612a8251004e 0x163a6dec2f706f1) (w 0x2ee46cb458f807e 0x15ea6dfc3690616 0x16a43054dc188de 0x174438385d90c4a)) (q (w 0x8426e1c5270a5e 0xfc19183250056 0xaa41d082f09b8b 0xe8604783a09b8f) (w 0x68a202c4050b61 0x37262a081db0572 0x17ba4f0c05513c1 0xdc27f4dcb88de)))) (q (q (q (w 0x1a826e6c13f0276 0xd9c37446a18876 0x37462cf8d049b9f 0x374e19882e504c5) (w 0x375601f86db108d 0x13426ebc097163d 0x6cc6a24985930a 0x376e02381529bb3)) (q (w 0x2f025a6cbf11699 0x21245f383eb1aae 0x355e125803f19ce 0x20c26eec15d1221) (w 0xb0c2a98733037a 0x2c5420a8387071e 0x92c2b3842310e2 0x2c74494888f0a96))) (q (q (w 0xf2c2bf8d5702ba 0x14a4448854b0a4e 0x16042ca888c962b 0x16061e585270b3a) (w 0x108c438823d16d1 0x377e442823d911e 0x2f126f0c59d1619 0x8bc5e2c5db0bce)) (q (w 0x1ada117c60d0c1e 0x16ac3074de389de 0x37961f288848b57 0x2c2c30685e50ec5) (w 0xa0c12888169bcf 0x6545b2837903b6 0xbdc15b8b7f095a 0xcec30285fd125a)))))))))) (q (q (w 0x13a456381fd1bce 0x1604442877b0b2e 0x10a411e84310b3a 0x221c42f85bb085a) (w 0x159c44685270ffa 0x264439888951126 0x23dc58189af163a 0x223c0ae854b131e)) (w 0x47b 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,1805979736741068806),(8,12618090910408166268950),(28,7563957798873827778696),(31,516155),(98,10671497358),(106,133605160050838),(173,118209916428351),(174,95),(175,720663361889706126),(176,133605428519069),(182,708130114515642441191771029529),(209,14905419600110310195234),(220,13208413748962376736809),(225,10847144907794660253702),(226,10847144912192706764806),(242,127243279689435022388150280),(246,128104850071694),(247,101716571013289),(253,70124486732194071539032209),(257,264949393987766175309473579014),(261,6862832853051513225232),(263,19949416053143706691256326),(264,10994736874783114616842),(265,10994736881380184383498),(279,517249969361694639331822507253978796195874),(281,120410684514446),(282,128452353101016640017219596),(286,64681442523051480488329264),(287,103915594293390),(330,1378133375436881971),(331,1378164162030895155),(332,8412557571359201657000),(350,100066162352191),(353,133605831114962),(354,102816753819802),(361,480499473734255572127530993747382352756765),(372,95668182851630),(404,3468267141473241481242),(430,100616052662414),(431,36574286102333437243555865),(432,125357010673832),(437,102816619372607),(440,113260167569436),(449,14794739153262386675778),(460,127006881923177),(461,12027664488512367419398),(462,12027736546106405347334),(463,14462706768234112671750),(464,16376553623),(471,13651113095330338922551),(480,1094503917570736158),(482,1094503917571219657),(492,12175256455500821782538),(493,12175328513094859710474),(494,12175328519691929477130),(500,1053962723422486682),(501,1053945129424298158),(509,121509928083598),(511,129207784276138),(514,15906209933),(523,113813011087375),(542,1522266157846528083),(543,1522279351986061395),(544,1522279352254496851),(545,11677319185),(547,14430150809),(548,36574286111353832382849049),(564,133605831188693),(565,1103511116020621519),(571,7416487430725653635214),(577,120960977617075),(585,8412683686993852940441),(608,14564376728),(609,511805285337479959051515661745160391819330),(620,4685796227187585439156907138277398),(636,2515266406971510306941989988876316),(640,14832844956),(641,1099011914238451922),(645,963858841614557270),(650,133605830852786),(653,134156727763095),(661,194620672491619),(662,194621209362531),(663,194621209395299),(665,15705358563),(666,16242229475),(667,16242262243),(678,2941281),(684,15637995687),(698,13282160193960348811304),(699,13282196226605859799080),(700,128108541436054),(701,16443408569),(702,15638003880),(710,28413151371721600143843357),(711,423371354281492506),(712,932349038459986065),(717,1058470170803527855),(725,14020088496555383291949),(726,14610325769466728251436),(727,13429788193594314162220),(728,15906472108),(753,13651153627726985224245),(756,1099011914909573335),(757,931043344219167655751412547668),(759,16443654356),(760,16443654324),(761,16443408564),(777,28991799358),(778,1751936541212622854),(779,87421711761550),(780,1769950939722104838),(781,1787965338231586822),(782,14315123789751604543522),(783,282280554242613596177798856738),(784,1823994135250550790),(785,1842008533760032774),(786,15089887040847405711394),(787,126457662546022),(788,2941239),(789,3514655),(790,3547451),(791,1860046026913366058),(793,3350797),(797,3514649),(798,3547417),(800,3416349),(801,3514653),(802,123615100178952994481725446),(803,3383583),(807,11548112178695171801122),(808,3547423),(810,14499591230488700059682),(811,14647165183078376472610),(812,14794739135668052885538),(813,14499591248083033849922),(814,3187043),(815,87971601793177),(816,3186983),(819,3350823),(820,3187015),(821,3186987),(824,3350827),(825,3219811),(826,11142603614676092059695),(827,101167352037527),(828,20334755902),(829,3547439),(832,517249969341432039186687935647780430217282),(833,111611974221965),(834,1801471740409708595),(836,3383607),(837,3547447),(838,11474154062865580212238),(839,129207314800782),(841,3468267139824309649430),(845,3350841),(846,3383611),(847,3468267142023601274906),(848,111829918476942290041921591),(849,129206173646957),(851,1062978719844098255),(853,247606446115881701997610811420),(856,16443482301),(857,118207567044679),(858,725166411962261534),(859,14942313105852063088706),(860,10551929453568162258970),(861,94905289007684416478355482),(862,27808651491856696322809878),(863,15052993570294320398402),(864,396364600662482975),(867,3187019),(870,3481935),(871,3514703),(872,3187027),(875,3383639),(876,1855551773738893372),(877,102816552321087),(878,257522661258232982507863982102),(879,3514711),(881,601709892008019875145216278732),(882,3468402267056396288026),(883,34760565381074805980643366),(884,10603716638),(885,3514715),(886,990912328102273181),(887,37783211903933668177215517),(888,2332704912893443004169322554933270),(893,37782916756028488824389661),(894,225331384312137681361747558431),(896,94905288935628472513347613),(897,34714767393885933500583382057903757640672481845282),(900,102816283861146),(902,133605160050871),(903,1058466873409683661),(904,8670753409705712525358),(905,12349530278),(909,13651153631026661179442),(910,3416427),(912,3481963),(914,12766097243746845032539),(916,2454431560583041301546289728946210),(920,3481969),(921,126457998663854),(922,37783212025555599678210098),(923,3416435),(924,3449203),(927,1053945129088696474),(930,100067236364351),(931,128657021952174),(934,1382641371768242182),(935,972895729361543321),(937,16376553698),(938,86441553801710807428620317),(941,23690199102),(942,837753099548024890),(943,118210050654367),(944,1040450275608486039),(945,34458075595187426402336840),(946,34760417753075723381891134),(947,133605831123122),(1083,927840490828922958),(1134,1094495120471548102),(1135,1687672),(1136,196819561537603),(1137,196819561537571),(1138,91276186993368266130579473),(1139,3383655),(1140,1089997561312190569),(1141,126454038577241),(1142,8486186887577791701081),(1143,10201464921),(1144,103366643826839),(1145,113813010899089),(1146,103366643826715),(1147,3449209),(1148,3088753),(1149,1094503917638443206),(1150,1026940026482163865),(1151,127008023109787),(1152,36574286111356581564579872),(1153,13872496542763753201752),(1154,8486484160886587252763),(1155,2892063),(1156,106691171848117653227094030),(1157,28723363902),(1158,19261014078),(1159,3468267126628559273998),(1160,27716730942),(1161,4464634540575399854136),(1162,3088695),(1163,13893189647),(1164,83572548313112),(1165,36573843430029008950460454),(1166,69823878784448976383066262),(1167,15436218470),(1168,8412557571359201697937),(1169,10604380190),(1170,2028448957264014187371642338213922),(1171,4464634535077439062072),(1172,3481959),(1173,164713282643592123120496281013406914592793),(1174,36574286196931022201487422),(1175,1058466873409683663),(1176,124829228345221518832894039),(1177,127008023109834),(1178,8670992145571644792974),(1179,1094495670428688586),(1180,133603012305049),(1181,129206509478030),(1182,1058448728514674830),(1183,91277699689437103546294314),(1184,9664659569),(1185,1094477526137757846),(1186,1094478076094898346),(1187,119857237327965),(1188,2482463),(1189,13892698183),(1190,10738720910),(1191,1053944579802652841),(1192,13892116495),(1193,101167351095319),(1194,1697925786780926012),(1195,120960977617055),(1196,10551947470165694996494),(1197,1094498968695120082),(1198,91277847263391892245962766),(1199,1094498968695120022),(1200,14020088512500382261301),(1201,13577348635934796931113),(1202,309521583996834513706558095408),(1203,1288059732078305294),(1204,14631419994),(1205,1044962122311065775),(1206,309521584070562937158926565408),(1207,968361891486441614),(1208,8634116677871190270156),(1209,932341340871843994),(1210,819742552952848430),(1211,1855549573910167608),(1212,3514721),(1213,3449143),(1214,10201276503),(1215,851272699154243614),(1216,3383643),(1217,3394610785512663023642),(1218,1906774311216278323433512003518490),(1219,3416379),(1220,2580767),(1221,86322065391674),(1222,117657945710681),(1223,28186492990),(1224,3481903),(1225,1058472916629209118),(1226,247614002861602096447494873094),(1227,1058470170803519662),(1228,11585361456711785209882),(1229,2810167),(1230,3449175),(1231,2810143),(1232,232759326963731764560974307354),(1233,195616893917576365164294520846),(1234,10588710352276196573206),(1235,15975159617400802197518),(1236,3468267135425726169102),(1237,1040432131183337622),(1238,117659958714422),(1239,3416445),(1240,963869287847886934),(1241,14315123807345938333762),(1242,98967590600828),(1243,102815075917977),(1244,16309330098),(1245,986391133402873998),(1246,1393961290683698279872097985534911832958173213),(1247,932341340804694166),(1248,100616455323807),(1249,120407261962390),(1250,3416411),(1251,2842967),(1252,1094503917571162290),(1253,127008023109774),(1254,118211393167502),(1255,1094501717474140310),(1256,13208413754460270542886),(1257,103366643867802),(1258,8523413693780991590574),(1259,8633787858466026315806),(1260,113810192195729),(1261,1878064824006098994),(1262,103366643630231),(1263,16309330130),(1264,232756605441688001758707834902),(1265,102816619602090),(1266,102816686727318),(1267,102816686727321),(1268,117659421843502),(1269,129206173802669),(1270,3383659),(1271,309521584070648513799190675530),(1272,1040456873416532166),(1273,101717040799896),(1274,3383667),(1275,309521584144435491191057088546),(1276,14630912090),(1277,8486484158686758821927),(1278,6494015110253986848910),(1279,2454458798891753094050231674617904),(1280,12618090910408166268998),(1281,14362476630),(1282,16443449524),(1283,11585118260682304167978),(1284,87421711761558),(1285,247613398103517356855681695750),(1286,247607957051759260403119505414),(1287,1693419988129865753),(1288,86869271273502),(1289,36574286205938771480215602),(1290,91277847263391892178780174),(1291,1711471770639171692),(1292,119308287082633),(1293,842261651675889806),(1294,1053944579131490446),(1295,837765196256469035),(1296,990912328639144095),(1297,102816283893914),(1298,972895731106103367),(1299,5829855740959857762334),(1300,1040455772025569454),(1301,87421509361679),(1302,13208332681418425950255),(1303,3121467),(1304,1711436585663037469),(1305,3468267135425726201894),(1306,113260503490638),(1307,986388934446801053),(1308,13872496541113814548536),(1309,1687696),(1310,119310770569368),(1311,96216797241383),(1312,1058448728581857422),(1313,981851247072927834),(1314,117657408774230),(1315,1040450275608510671),(1316,120410953302203),(1317,116009215451290),(1318,1896072624640639014),(1319,12507342870528068485154),(1320,14020088509751536091181),(1321,120960977617083),(1322,702630268863225915),(1323,309519165923766777377276010522),(1324,96218677321870),(1325,94904919870141509616984090),(1326,13355929156954310008879),(1327,7895931630504640978999),(1328,127007486189710),(1329,788222854663643278),(1330,3468267142023601340458),(1331,767575416430541658444316205106),(1332,14020088509751939129404),(1333,13651113095330943262770),(1334,16241278993),(1335,1053968764226060393),(1336,9664593999),(1337,120410952958111),(1338,129207314800733),(1339,927808051544481870),(1340,87421577265242),(1341,1058466323049865370),(1342,14020088508102268911676),(1343,120960977199255),(1344,1094495120404332698),(1345,3449191),(1346,1035928531555958934),(1347,1026942225639637192),(1348,113813010899103),(1349,118211594494102),(1350,1035946125889749142),(1351,134704738697353),(1352,1914089222441615402),(1353,8560329705972183711912),(1354,1040455773166624934),(1355,16616688732438838669006218255830958086),(1356,67962582269071984779177599206112215050),(1357,1094477526070509718),(1358,102815948423322),(1359,20771641895409547508742027653908070434),(1360,8043744272225300602907),(1361,36573474423075646063656985),(1362,1612380482799722594),(1363,1094495120471548054),(1364,12550774954),(1365,1094498968963555482),(1366,129207314800838),(1367,86441110967250403264249873),(1368,1292584776276574240),(1369,120410617782426),(1370,86441406115155582617075737),(1371,1094498968359362743),(1372,133056142303399),(1373,101167352160406),(1374,2028456387322359838346025126608906),(1375,37783396492988639521259576),(1376,423388948413792288),(1377,10551947470165694996502),(1378,3948017612972844769342),(1379,562999986703908926),(1380,247615514018881117783834509318),(1381,8634067138824709456076),(1382,232759023588511171590498803726),(1383,986391685037965471),(1384,10201727000),(1385,13356005721448725102666),(1386,109412682498185),(1387,109413823348873),(1388,1558314196654440474),(1389,2028466291749516060052333485178886),(1390,8486331036855090659496),(1391,86441664356061815668711446),(1392,12482895930),(1393,1040449725517127830),(1394,13356465095208189386826),(1395,32039412254177977467748358),(1396,716156463458951310),(1397,968387730009694353),(1398,95667176218670),(1399,1099011914909311159),(1400,8670987648019868377263),(1401,932347937874485393),(1402,986376289995956366),(1403,133604757151925),(1404,85772108242972),(1405,12987052814028199165977),(1406,14564376781),(1407,1526756559844098054),(1408,28413114347620815381717014),(1409,27918057534),(1410,4612109405175033364509),(1411,562999987106463776),(1412,37783212016547850399236156),(1413,37783396492988639789695036),(1414,4612208495364099768382),(1415,63145348115199028344674593087513133082),(1416,127558852591655),(1417,133605361270971),(1418,529874910768253257156420788271),(1419,134156727763127),(1420,1053962174002225353),(1421,87421510402081),(1422,28454928446),(1423,118761685926067),(1424,133603012305055),(1425,8707921672960638042284),(1426,113812742193227),(1427,12215115830),(1428,133603280773274),(1429,8486475169637500305608),(1430,15975159621249294188566),(1431,846779545021571226),(1432,69823878640316744065187990),(1433,8966176092744169717970),(1434,120960976576539),(1435,846817485871376203669716557846),(1436,93694961032856553415655455),(1437,2515308503280075497729613917339700),(1438,13208413754460270772294),(1439,28413151358217949630693398),(1440,100617260703910),(1441,12765561280205473407007),(1442,133603213525146),(1443,8707921672962785788108),(1444,133605092802710),(1445,3468267126628559306774),(1446,567611759666010865804776694124919514267682),(1447,309521584070648513799190446118),(1448,63145348290970495287153816260730904605),(1449,129207784677578),(1450,1094503917571113162),(1451,129207784538314),(1452,1540278906819895321),(1453,2434166482744992868098160277864488),(1454,2271899778577775247328590166507564),(1455,2271899778577775247328590166507581),(1456,1058466873409659034),(1457,103370794952484059514847247),(1458,2535581007851665260734022372622370),(1459,252563344724350999822212349958),(1460,1058470171944542412),(1461,118761685434451),(1462,12765709898993713274909),(1463,103366642786331),(1464,810743601982406702),(1465,127008760471591),(1466,931039717331005828323848421448),(1467,126452159619177),(1468,1666456664415027250),(1469,114852565094406983399596124),(1470,14020088512500382531669),(1471,14362542169),(1472,6752292044732422135854),(1473,851280396406726710),(1474,133602609111139),(1475,127008761258150),(1476,16443408573),(1477,73450951463264434129682638),(1478,129207382008015),(1479,968375087236792473),(1480,4612208487667383910460),(1481,6369280803736156874078513518837819),(1482,103367400792108542938767439),(1483,129205167038618),(1484,118761684885527),(1485,916142128071780891859564265587),(1486,1094477526137757862),(1487,972878685320454280),(1488,100616052662426),(1489,8412710711340798935190),(1490,1026942225773822109),(1491,1044962122311327951),(1492,14765744330),(1493,120960977617053),(1494,12617998506),(1495,2028384577127457100133599765872650),(1496,4280162592940142247998),(1497,127008761233513),(1498,102816619479190),(1499,65288783422205408773849233),(1500,8966176069101918019757),(1501,15704653930),(1502,282281160255261593010564563010),(1503,282282369181081207639739269186),(1504,73450729886136926427529384),(1505,856682920336854876226505072655),(1506,2535600817310957248905853299654690),(1507,129206509478086),(1508,932332544577454225),(1509,129207784661194),(1510,1040449725517127863),(1511,932333094467485841),(1512,1058466323519676623),(1513,14020088512500852293692),(1514,56826228947475102713512088),(1515,6937391252185562137352696987500616),(1516,262473514573395310948597170186),(1517,56825896815999337094086801),(1518,963883580156223566),(1519,6678442016945235722380),(1520,129207784661199),(1521,8412701696994047139994),(1522,127008090284239),(1523,1094498966815842487),(1524,127007486197961),(1525,1058472920723677391),(1526,10551929453568162258958),(1527,932333094467453073),(1528,2535600817311215543840439949131810),(1529,13893156879),(1530,111611974123661),(1531,1026942225639629000),(1532,13872496541112807530521),(1533,2292159898610594674281011726319650),(1534,104575551798932480008347677),(1535,118761685475478),(1536,120406858768467),(1537,113261912399926),(1538,63475320946320323218677814),(1539,12214460470),(1540,12214992950),(1541,927828394320977935),(1542,113262180835386),(1543,13825916982),(1544,122105197404643204859756578),(1545,103916399476766),(1546,1058448728716075162),(1547,4612231004014239809561),(1548,96218408689806),(1549,108863866126390),(1550,14020088505352482938909),(1551,2535600816102142132265419658395682),(1552,73145620441881706022551584),(1553,123615100291544634567647238),(1554,14020088496554242416693),(1555,122407096840658888262115334),(1556,1058459725644292241),(1557,102816485294234),(1558,819754100107386934),(1559,986391685037899933),(1560,103367622207080622914215958),(1561,1035948325248549014),(1562,133605831155925),(1563,28412671625756449282711574),(1564,1094503917571219669),(1565,1035927981598785678),(1566,32039412254177977467789318),(1567,113812742463647),(1568,1094478076094881962),(1569,13577348635934797389872),(1570,990895282853224588),(1571,1040428282691272873),(1572,8412557568060398190735),(1573,101716369547318),(1574,86441553689108172293513230),(1575,8523422699330979070151),(1576,711654505246343185),(1577,1094498968963571890),(1578,3367548648892281095422663763606074239930875910),(1579,1612398074918617126),(1580,1040432681274695830),(1581,117658550001750),(1582,8523422700980582056135),(1583,12617969311018801094687),(1584,11437499272096421175334),(1585,125908511481958),(1586,13825720350),(1587,977399330801049742),(1588,15369617521),(1589,15436726374),(1590,3652689537967054733318),(1591,7600896314770914394139),(1592,1044962121573064870),(1593,837756402579406875),(1594,13060772240176380764199),(1595,12987070829527897997341),(1596,827013467077824878019646930958),(1597,1058470171944501402),(1598,1612345848116092966),(1599,1058470169796755610),(1600,13872514559911175979064),(1601,117661569523798),(1602,14362984534),(1603,1089968428347703312),(1604,986391134678106271),(1605,120407261962393),(1606,125356406612143),(1607,102266796490815),(1608,12416393279),(1609,1053962723153674399),(1610,56826413414915290053197854),(1611,810742502202261534),(1612,309521584107542001946609549368),(1613,133605830893746),(1614,13688047119174080364604),(1615,309521584107551004197323767858),(1616,102815008735374),(1617,102815008759950),(1618,837755302798901281),(1619,98967590600824),(1620,120410080772283),(1621,1040455773099507878),(1622,1089954680358510679),(1623,1094503917638443174),(1624,8633787863964255625246),(1625,1040418382992457758),(1626,8634098642579275219111),(1627,842269349196808334),(1628,10470162460),(1629,14631010397),(1630,12483428410),(1631,119856968712281),(1632,11678122030),(1633,6863008549519725232191),(1634,4612095894377493430298),(1635,224308023312483),(1636,282281160255261575416230772770),(1637,118208238706845),(1638,1094501167718318230),(1639,7600864798369817772176),(1640,2028466291749516073564784185065478),(1641,113259899133976),(1642,119860592590865),(1643,1089984367642452046),(1644,133050571571313),(1645,16241524850),(1646,1179768),(1647,8929278042715825545322),(1648,1089950282781990928),(1649,36574286102347181608861728),(1650,100066161844254),(1651,963870387493060671),(1652,2535600817009057893946719939739696),(1653,7600878270131204579382),(1654,8486321992267675230262),(1655,129207784317098),(1656,27808540869951695685419030),(1657,15369109617),(1658,6678496061790367228048),(1659,5829819707764255350814),(1660,65289410570967669760229521),(1661,113260302041118),(1662,3984978658963770294314),(1663,104576031423286146071388186),(1664,990912328639144093),(1665,15638143161),(1666,13355929156955920621615),(1667,981871588574732318),(1668,115459191160925),(1669,2711851),(1670,86867391528985),(1671,86871619870750),(1672,109412682432649),(1673,534855083523247076908274466960),(1674,1058472918575866025),(1675,6715317436811363737627),(1676,65288783476248604570755208),(1677,7600878243190485016591),(1678,16617053857906804222925970538349322246),(1679,88520954617886),(1680,193138595101796550231355113478),(1681,85770228736031),(1682,837768498281513018),(1683,1058466322848276625),(1684,391226835589217649929698639902),(1685,13208386729564038815782),(1686,13825605756),(1687,113260167823388),(1688,963836848563445846),(1689,125356742205612),(1690,13208337187767973437478),(1691,224308023345251),(1692,833266548055834670),(1693,1035941172315086919),(1694,851281496925184150),(1695,100616052662429),(1696,70730646931632093518160014),(1697,1089988765688963158),(1698,127008760987814),(1699,13825409041),(1700,79172891189327),(1701,247605237042488134778759692312),(1702,133605830877350),(1703,101167351988383),(1704,6494042138999046414478),(1705,13355924648408021327914),(1706,73450877442072918235619495),(1707,601709589739662474483390210095),(1708,13651113095330339184727),(1709,309521584107316793922929532953),(1710,73450729886136926427553966),(1711,124806986391724),(1712,16242221173),(1713,1089970077414260853),(1714,133054732566642),(1715,124806650757288),(1716,133049028092016),(1717,2028392006581302911773276692037642),(1718,819742004069523484),(1719,101167352135835),(1720,4929066278123741773621262914387994),(1721,120410617364555),(1722,819723859510845494),(1723,118209849516210),(1724,133051511119902),(1725,4612231017210392854588),(1726,127005338452137),(1727,13872496542763753201720),(1728,129205234262191),(1729,7600770183740147687454),(1730,4192710258614144095408718211193115768867061794),(1731,93695994050526330485137430),(1732,69823878815958778800079017),(1733,3468343710914586329102),(1734,819743103312715800),(1735,810742502202212376),(1736,9003105611335123484846),(1737,1053941280395296874),(1738,1094473677444317352),(1739,8965950886371300622508),(1740,8486430115490425069607),(1741,102266259095598),(1742,5801308935653081399160779732934670),(1743,8486484121854260568154),(1744,102266795712559),(1745,963870386016215063),(1746,8633913996085943459883),(1747,118761685925911),(1748,83572547657757),(1749,711654509138894875),(1750,6862891406993494630427),(1751,7896044219949998620695),(1752,69518842685763405895426071),(1753,1035926881885814886),(1754,1630414672786972714),(1755,8966144560948835467414),(1756,247616118481759394950677610502),(1757,28454928443),(1758,103365905481785),(1759,8966176068552027988146),(1760,16443449529),(1761,34713373669452382525666037968611629733368058675234),(1762,777516413555760094553181634604),(1763,134156727550135),(1764,14905496164052754554914),(1765,16443654361),(1766,539805937133561809179447034001),(1767,10603716655),(1768,109412398870107956040917039),(1769,56826413437437686773571754),(1770,927841589534507071),(1771,14497276083),(1772,127008760987687),(1773,708130114515606412944642097169),(1774,3383358),(1775,8671005666816960446550),(1776,8744319704669732175934),(1777,122408351372410726455509058),(1778,8670933598776823857238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b425885db177d 0x377a2c0c6010bfa 0x149c3fe822f09d2 0x77c58189af111a) (w 0x263c47b84290b02 0x223c2b3889502ba 0x217c443854b1126 0x12c435b4bbf847a)) (q (w 0x68c5e2892d095a 0x77c5df82b7045a 0x23dc11e84290b02 0x1ff4443885f131e) (w 0x574449888f0ace 0x91c5d6423d912a 0x2efe10d859707fe 0x1dec02e818d06b9))) (q (q (w 0xd76211843110e2 0x2bbe2ec8aef1a85 0x13dc4428a370f81 0xd746e74a3789d2) (w 0x2efc1aec81719ce 0x223c11e803f1092 0x88211ec527111a 0xb744184bc58476)) (q (w 0xde40d1831103b2 0x174419d822d0516 0x179c0ca86b714fa 0x2dfc256851d0bb2) (w 0x221c42f86010bfa 0x10a421688930ffa 0x377e13584310ef6 0x10646dac1fd1b69)))) (q (q (q (w 0x175a6f3c05f04ca 0x82442482ab0e8e 0x379c40b8b150b12 0x21c43bd85bb04d6) (w 0x108c21887310e42 0x22542cf815d163a 0x14a4448857f0a4e 0x223c4498567047a)) (q (w 0xaf40c586da962b 0x25946f4caef16fe 0x23dc01f88490bfa 0x224c2b385bb0e5e) (w 0x259644788950b3e 0x2ade55b80911285 0x20c415e8a5f0db5 0xfc42482f7156e))) (q (q (w 0x37a43004a5f912a 0xfc42488930bfa 0x379c3bd4de9912a 0x108c2188deb90e2) (w 0x9ac6f4874113da 0x205c2b38a5f12ca 0x22546ab888f0b3e 0x15fc2948891162a)) (q (w 0x152c2938893047a 0x25960138212847b 0x1afa52fcad91bc9 0xffa58ac4f309de) (w 0xc8c6abc22303fa 0x259412a4dc59b8a 0x2f9c55b496584a2 0x37962748884956f))))) (q (q (q (q (w 0x10b46f1c4f31bc5 0x7346a64de98c1e 0x353611e888b0a4e 0x2ef26f6c7050a59) (w 0xee41fa84610bb6 0x167c53e860b0b76 0x176c2f38cc89bdf 0x37ce2168b149be3)) (q (w 0x7346a281a51b11 0x94c00581c49b13 0xa7c1994df584a2 0x2ef26fcc1111bef) (w 0x36d419a4bbd885a 0x70a6dac11509ba 0x2dcc1284dfb801e 0x17f46a68d4296e7))) (q (q (w 0x222c293896b0aca 0x16026a6c893047a 0x7b46a245818852 0xd0c31241ed8abe) (w 0xa2c14688911b86 0x157c0d982dd18c2 0x160438385650ae6 0x222c29387fd0a56)) (q (w 0x1d043a886130d16 0x8f444788931bba 0x57444a885f110e 0x379e1418de69bfb) (w 0x108c21888710ef6 0x20c46fe8dff8b3e 0x1d046dd87211a9a 0x22540ae888f1bba)))) (q (q (q (w 0x165c6f88de09a9b 0x199c6fa81fd03fe 0x1c1c2b885731bc6 0x14ac2c08dfd0e0a) (w 0x264429387fd111a 0x224c6ee87411b76 0x223c42f8887047a 0x353440b889502ba)) (q (w 0x8245b985ba9bc3 0x353440b8de10b3e 0x222c2938dbb1322 0x2254447815d047a) (w 0x37a25b9cddd0e56 0x18926a6c3430b52 0x31626f0c2ff05f6 0x37a60e686778cee))) (q (q (w 0x16744b089630c49 0x6cc12881fd0b2e 0x26446f488170e26 0x35346f088311b76) (w 0x223429587050e0e 0x149c3fe888710be 0x22540ae823d1116 0x1d443958893111e)) (q (w 0x35365b982f71bba 0x17d40d18de31619 0x16ec21683430ae6 0x35342cf8def12c2) (w 0x3774395875116e6 0x8f43fe888710be 0x224c447889502ba 0x2c342d386b696e7)))))) (q (q (q (q (q (w 0x224c57785ff095a 0x217c44388951bc6 0x37f60fe8a329a9b 0x353454981a507fe) (w 0x15942b8855f0366 0x205c6ee87410b02 0x22342958bbf0e0a 0x222c293888710be)) (q (w 0x223c44a815d047a 0x35365b988491126 0x205c12881fd1759 0x1dec2af81b31bce) (w 0x10c419d856510e2 0x1c846f785bb0846 0x2c7439587510cf6 0x217c2cf89110c26))) (q (q (w 0x8f44458527110e 0x224c447889502ba 0x37826f7cb731092 0x159441885bb0b52) (w 0x1ff4443855f0e26 0x225411e888b0a4e 0x380617b8893111e 0x19e41288d5712c9)) (q (w 0x37743958e010366 0x2efc38388170ce2 0x37bc446852b1a9a 0x8f42938b731092) (w 0x7dc3894b7382ba 0x18226a6c55f1a8a 0x16e42c04d579bc6 0x223c44a888710be)))) (q (q (q (w 0x37743a08b731126 0x377c6a185fc8b03 0x377e449888f112a 0x1a2c6ef85b9111d) (w 0x1d442c0815d0c26 0x149c5b98ddd0e82 0xa4c6e18d428b03 0x16a46e2860b0516)) (q (w 0x18b417d8de1045a 0x37a442486131062 0x1ff4443824b177e 0x22540ae888b0a4e) (w 0x37743a88893111e 0x2dcc2c081df05ee 0x14ac3838671111a 0x12c42fd4671847a))) (q (q (w 0x258411785b51bc6 0x8bc4f38848845f 0x20c415b83030f3e 0x9bc6f08df10c4a) (w 0x1c143838671102e 0x1ff4443885f0a56 0x224c4478895047a 0xbdc6ee87510e82)) (q (w 0x8be5b9858103be 0x2c743908dff111d 0x3042338c15d112a 0x2c343058de3045a) (w 0x30460ef85710bea 0x37c4586851d0bf5 0x3044338881704de 0x221c42f822f0b3e))))) (q (q (q (q (w 0x22540ae823d0ffa 0x1d443a08893111e 0x2dcc2c081df1bba 0x149c5df835d045f) (w 0x2234117803f1092 0xaf428586da86bb 0x2122285c03f1092 0x1f021b5c03f06d6)) (q (w 0x108c0bd887115e6 0x18243ac89790a4a 0x10c43bd818d146e 0x373c1b5879f131a) (w 0x142c6c48aef102e 0x8f444585271112 0x8bc01f88490c22 0x22541ae859f1126))) (q (q (w 0x7dc33b422f911e 0x8f64b581cd1a8a 0x16ea1aec11516c1 0x10434745818c0a) (w 0x197e085865e8c23 0x198630e86611be9 0x13dc442835d0f81 0x1dea1aec4e309d2)) (q (w 0x19c6218841b00be 0xebe4488d43075d 0x106233bc1150f81 0x297a33ac5990cea) (w 0xf2c2c9833501ea 0x2fcc12a46758cea 0x294a4b5c1b30ab6 0x156c49a4a3788aa)))) (q (q (q (w 0x297e02d8164926b 0x2e1c2b1805f0751 0x5843e04aef84ce 0x138c27484f7110a) (w 0x18be317874095e7 0x2c0a5b0c33b06f1 0x57411783af0e6e 0x2f243f04b739126)) (q (w 0x261407a8aa1020a 0x2da40fe83cb110a 0x17c614826516aa 0x320c44a8af302ba) (w 0x261611e883116e6 0x24c0448bdb1361 0x64c1bc8c9b057e 0x225419d83450f82))) (q (q (w 0x20c45b981c9130a 0x21c24c2caef047a 0x36ec39084231bce 0x5744c2888d0b3e) (w 0x1c842c34985912a 0x167c0fe8cfc9543 0xd844468bad16e7 0x7244c28849177e)) (q (w 0x574117888915de 0x19c44384985912a 0x24a459e8423071e 0x224c0ae8b1d045e) (w 0x222c4c28a448ce3 0xa0c52249858ce2 0x9924c2c98515df 0x24d602f8c19126a))))))) (q (q (q (q (q (q (w 0x86c68a83611759 0x261449a8c8297b7 0x1c846f54935948a 0x167c58e84230862) (w 0x22540ae8935111a 0x19c4445493595de 0x188c58a4671926a 0xbec2568b64926b)) (q (w 0x10b45f885fd0bf6 0x20c42b281d70b76 0x217c6a6855f1a8a 0x2b524c2c8930ffa) (w 0x157403e807f032a 0x16ec21885650ef6 0xffc2ce81a50492 0x9540fe80410b2e))) (q (q (w 0x22544c281b304a2 0x2c7439886130cf6 0x19c440b898f11ee 0x26342ff407d82ba) (w 0x291617782f70622 0x182419d859d0ce9 0x19ec44a835d0c1a 0x350c4d789c50c26)) (q (w 0x2c0c39b83af1092 0x224c338881702ba 0x29121aecc83045e 0xa2c1ae883112d6) (w 0x2c0c39b88910b8e 0x23dc2988d43045e 0x184c33d8893131e 0xd76338881702ba)))) (q (q (q (w 0x2c3203ec07d1906 0x22546a18be11bca 0x2bcc54f8608875f 0x16dc214842d075e) (w 0x22543fe888710be 0x57458189af1126 0x19c440b826f04e2 0x2d921d7c07d1906)) (q (w 0x17ec15884ad0962 0x10f22dac5b50bfa 0x13a427782b3149e 0x171c2da8b0d0c16) (w 0x14c44488d431762 0x1f4138826f075e 0x263c39b89af11ee 0x1ff4443885f1606))) (q (q (w 0x224c44a815d045e 0x265203ec671102e 0x26521d7c4ad0962 0xebc49685e5085a) (w 0x224c214815d110e 0x19c440b81bf112a 0x24a459e85510846 0x159c0ae822f163a)) (q (w 0x1f40dfc88b1126 0x29f427b87c080fb 0x22121d7c33b06a6 0x16d627484f70cee) (w 0x21240fe83af1759 0x1c844d78dd10b0e 0x8bc2cf8b1d1606 0x19c440b889502ba))))) (q (q (q (q (w 0x19d647882f08b6f 0x261410e81cf1242 0xd74142828719de 0x108c21888710ef6) (w 0xdb413588951112 0x16dc446807d06e6 0x263c47b8b1d0e62 0x1f60df815d0ce2)) (q (w 0x10b435b8de316f9 0x68a0dfc7510852 0x1d440df835d92c2 0x9bc2cf8dd113da) (w 0x1f603e888e837f 0x250a2dbc36f1759 0xa9c6df8c15011a 0x19c45ed85348ce3))) (q (q (w 0x86c5df85b70db6 0x36fc06589428b6f 0x5ec3774671854e 0x4340c38b2e8cef) (w 0x20c63e087fd86a6 0x26343388d430cee 0x339c6e7836b0f3e 0x212444485b7102e)) (q (w 0x16de449807d007e 0xdb41a88cb504c5 0xa9c4f189450a2a 0x183c2da83328ce3) (w 0x161c4f68751075e 0x8bc153867103fa 0x142c2cf803f1092 0x1f444785b7111a)))) (q (q (q (w 0x23dc0d98a44875f 0x222c3ab828b169e 0x350c11e860b0e6a 0x8bc1d788910a6e) (w 0x16dc446850b0b3e 0xebe03e888f1126 0x2634418817b0df5 0x205c6e7836b0f3e)) (q (w 0x22342cf850b075e 0x212444788930b6e 0x1b6a1d7c07d007e 0xfc42482bd18b6) (w 0x35ba285c89500fa 0xcc419982151a66 0x1f401f88491112 0x142c44a83af0676))) (q (q (w 0x1f401f8849054a 0x45c19945b58a16 0xebc19d803f1092 0x16d440b8dcf112a) (w 0x6341bc45b780fa 0x17fc3bd82f71242 0x171c4fa87410862 0xa2c15388911a86)) (q (w 0x2dfc44788930b6e 0x16d440b8dcf06d6 0x22541d7833b0a16 0x8bc03e803f1092) (w 0x40430a422f9112 0xebe32b85ac86d7 0x1f02285c0ab121d 0x2a846dd45ad81f2)))))) (q (q (q (q (q (w 0x160c26845b58b3e 0x271458745838c1e 0x2dc30a45b7935e 0x241db8a0a8caf) (w 0x18341fc802108ca 0x49c0a981510a4a 0x18ac4bc87510252 0xc94352869d0c86)) (q (w 0xfc1a280f909ee 0x90409d40218a1a 0xfe62758bfc824f 0x1872232c03f14b5) (w 0xf944cb43418682 0x15541da85768c87 0xbfc50645778aa2 0x6d416e4671816e))) (q (q (w 0x53c171467785fe 0x2e14305469d84ae 0xdac30e46a59a0a 0x1a741a181bb036a) (w 0x19ec1948323140e 0xfc309862d0d16 0x6ec0da8a968e6b 0x29923cfc1ff040e)) (q (w 0x14aa40bc03f0412 0x171a418c61d0cba 0x1c140d1852b0bbe 0x14402686208bbf) (w 0x22266d187e090e3 0x16da4a4c94904a5 0xbc22dbc4e9020a 0x14c4655496b9936)))) (q (q (q (w 0x4144cc85b6930b 0xf4c5a145b7807e 0x196c37084b6931b 0x8dc1218598896f) (w 0x1b8610483228487 0x172a4ccc5290b69 0x254c5a549e38a52 0x2c0c38e858a941b)) (q (w 0xfc4884a458a52 0x296e1e98a5c949f 0xbca52ec1c70e25 0x95c0aa81b30156) (w 0x1f3c2ed87d294cb 0x2bbe2528d46953f 0x228a14bc74d052d 0x23523a6c8db09d2))) (q (q (w 0x2bbc2924af38862 0x186c31f810895df 0xdec1bf848a8213 0xa5e0cd82968c7f) (w 0x269605d89a50d71 0x2342587c4e90c19 0x108c4644b4f8846 0x282a5c2c87b16fb)) (q (w 0x2f6e210841f093e 0x1e2a608c04117d9 0x2bbe5778525094a 0x316e69784f71a59) (w 0xd944214aef95de 0x2db215ec2bd19ca 0x12944694c838876 0x309a672c5250862))))) (q (q (q (q (w 0x1244874ce780a2 0x14942748cd499fb 0x2e462748b9099ab 0x220a699c27d04c9) (w 0x35be46a8d4d8846 0x1e4268dcd1b0fb1 0x362623d8da3016a 0x370e3aa84eb1561)) (q (w 0x11fe375847f099d 0x34726e2c1bd1351 0x313422c83ef00a2 0xedc32884cf09a2) (w 0x2c0c3098ac1138a 0x2d2a68ec0fb09d6 0x11fe560890b08fe 0x6c26efc9df1169))) (q (q (w 0x2e5440f4de5916a 0x205640c8815104a 0x2e5646a84e9113d 0x37ae3c684e90ef9) (w 0x2b62683cd070fe5 0x3ec44f4def8816 0x13c435f4dff8f9a 0x41423f44f189ea)) (q (w 0x13d6145858e88ff 0x17ea700c1cb0e25 0x20ca701c5410a7a 0x3132702c8850176) (w 0xfdc5af4e078c56 0x13425afc6090c1a 0x139c58189c507de 0x382e00b80789c13)))) (q (q (q (w 0x210a706c0e50105 0x4144154e0f960e 0x13ec052813c9c23 0x236c274847e814b) (w 0x287c4664e139146 0x385601683da943f 0x3b25dbc313176d 0x2edc0d8830d0146)) (q (w 0x108458a4bb79172 0x1a3634682e29c2f 0x163a70cc55b0a65 0x5c0744e1b8526) (w 0x387e0d98a329c3b 0x3aa69ac1bd1a69 0x1552710c46d08ea 0xa841994e23872a))) (q (q (w 0x21ec2cf887c9c4b 0x2b8657088469c4f 0x38a6149843b0b95 0x201c45788691249) (w 0x233c274889c924b 0x38b6211887e9c57 0xc22717cad90699 0x138c26f464f8c9e)) (q (w 0xa2c6f0869289bf 0x38ce21b8a0a9c63 0x10ec0088149099d 0x40c1eb84d29c6b) (w 0x38e60b887ba9c6f 0x249a71dc1bd1a55 0x5c46ce4e3d894a 0x21cc3f187c300aa)))))))) (q (q (q (q (q (q (q (w 0x35fc42c4e3f9096 0x1daa720c85110aa 0x1fb2721c17102ee 0x313471f4cf799ee) (w 0x391e0bb87749c8b 0x1fa691cd230fe5 0x8244644e4980d2 0x25643f94e4b90aa)) (q (w 0x31443b64e4d90b6 0x1543ed4c519c86 0x151c0d84e43908e 0x39460b88ade9c9f) (w 0x3674722ce450f75 0x394e0bb87809b3b 0x34122d6c5ad1091 0x5c46e14e558a52))) (q (q (w 0x395e58388329b87 0x1fb272cc4a51281 0xa146c746b58d6a 0x396e0bb81750ed2) (w 0x39760ba81710f1d 0x39743c8817b0f65 0x398645881b09cbf 0x2202731c3951181)) (q (w 0x108c732c79d0966 0x3672734c8ef1ccf 0x41442c4d9d9b9e 0x22640d84e6b9146) (w 0x39be25988589cdb 0x10943c584b30ed1 0x6c2738c5251cca 0x5fc3b547818f02)))) (q (q (q (w 0x236a6d4cda90f1e 0x3912739c7b10966 0x1e62722c7db1c86 0x13dc3e84e6f9cde) (w 0x1efc27b88829ceb 0x14942748d2c9cef 0x235427b87cc9a5b 0x39ee73b84231cf3)) (q (w 0x2e566f584311729 0x39f673884e91ce5 0x39fe3d884a71129 0x236a740c2851cc1) (w 0x39f46964e759cea 0x1dec6ed87e09a5b 0x39f673485249bb7 0x3a0e0bb817f0f21))) (q (q (w 0x3a0c3b681750ed1 0x398421188769d0b 0x3a2671388829d0f 0x28ea745c5bb0846) (w 0xb946a24e8d831a 0x1e740bd87be9d1f 0x1e8427487b09d23 0x1f32749cdeb02fe)) (q (w 0x108c74ac7ab02f6 0xb4c4504e919d22 0x1f0c45287ff113e 0x7640e24e979146) (w 0x13a45588ac2838b 0x13402889349563 0x21d443e890f085a 0x244274cc85d0ff6))))) (q (q (q (q (w 0xde274dc6f31b9e 0x3a7e0c98e9d850a 0x2cda750c3571bc9 0x2c44c78b4b133a) (w 0x243c4ce8b62966f 0x3a8e0588b63931e 0x2c34752c5b30bf5 0x2352753c98f11ee)) (q (w 0x10c46f54ea98846 0x211c55888729d57 0x30dc6378b4a9563 0x138c59b4ead9b9e) (w 0x2cde25381751582 0x2ada261c4610985 0xd445dc4eaf8a62 0x3ace6e78b369d63))) (q (q (w 0x35bc5838c3710e5 0x2d8c05884a702ea 0x129c0ba8dcf1d66 0x248456e4eb38162) (w 0x3ade70085349d6b 0x2ccc4af82eb18a5 0x113c4ef85311a8a 0x3aee1548d769d73)) (q (w 0x3af61c3846f1655 0x3acc6e78ebb00f9 0x30d661a84c49d7f 0x2a3275ecebd0af5) (w 0xb9e75e85d305ce 0x11cc5654ebd889e 0x3ae458b857b0712 0x3afc03e844f1d7a)))) (q (q (q (w 0x3212565ceb31b9e 0x23c1794ebd9d66 0xc3c75d8ebc9d7f 0x3afc56e4acb9596) (w 0x11ac2bd4ebd83a2 0x113c75c8ebd162e 0x257c0478c52962f 0x2f344afc5330586)) (q (w 0x17ca58bc44f162e 0x2f344af8dc708d6 0x113c58b81a7061e 0x3acc1258acb045e) (w 0x39145618e3e88d7 0x1af24afc6ff0ca2 0x39b44da8d2509d2 0x32ec4af8e7c8d7b))) (q (q (w 0x2f0c71f495f9b9e 0x1bcc32889811b3a 0x32ec4af8e7d0dfe 0xf4c35e4acb9b9e) (w 0x1af673688771b26 0x37ac4528cbf19a9 0x260a58bce711a5a 0x329c27481050966)) (q (w 0x5d473689b51a4a 0x2f3672688a49787 0x373c6058909162d 0x220c7328ab09213) (w 0xd641ab86bc9563 0x2ac44f0826b06f2 0x2ac0d989090326 0x321235ec2f105de)))))) (q (q (q (q (q (w 0x257a4f0ceb308a6 0x175c05585310d7a 0xd6474f46bd85e2 0x2c5e2ad849a9563) (w 0x2ac44844cd585e6 0xe9461a490992be 0x2ac24d849519aa 0x1af414e81b11212)) (q (w 0x11bc38643a593be 0xe9415485d30af6 0x11ac64280d313c2 0x28ea1d2c1751d66) (w 0x34c5658bc31562 0x2ac48446bd82ea 0x10cc4ef8a8d0362 0x92c56e829d0d7a))) (q (q (w 0x3acc2358c8501a6 0xb9a235c3a502ea 0x32141d2846b13c2 0x11bc2ea42e79d66) (w 0xb9c1878eba874b 0x1492173ceb3190a 0x414452446b972a 0x250447745d590b6)) (q (w 0x8ba35ec0d30966 0x1262484ceb3019e 0x318c2e6894193e2 0x17362a58ae3074e) (w 0x1262235c6bd08d5 0x7e00f8ad7078e 0x1af64b585311509 0x14ca4afccbb1581)))) (q (q (q (w 0xaa44b586bd139e 0x373c125807d019e 0x212a173c2e71d66 0x38ac370885b09d2) (w 0x1df408287748d7b 0x25ae0aa8151008e 0x2d024e7c0cf00f9 0x365a4efc1a71aaa)) (q (w 0x35dc03e49e18616 0x2b2e1538eb113c2 0x33c54d855b1691 0x1f428a85331537) (w 0x2b5e1538acb07d6 0x3acc6e7824b05ce 0x13dc07c8a5685cf 0x236c01087d094af))) (q (q (w 0x2164436880b116e 0x2d264ac889e9683 0x37ac218804710aa 0x24343ad8b958a4a) (w 0x235455f88d0921b 0x14942118e769787 0x21fc55f8882986b 0xe9c6318940990b)) (q (w 0x2a7c48187c89283 0x216c10488ce9a5b 0x365e61b887c9aab 0x365c2118e991105) (w 0x365e6e78e9b0a4a 0xe9c63189f10ec1 0x266446947618a96 0x235c46288cd143e))))) (q (q (q (q (w 0x33124ccc85911b6 0x10cc55688a3020a 0x108c4408ae3074e 0xe9c7334cc582ea) (w 0x234c662849d0932 0x3316069885911b6 0x13bc30a84211365 0x21a440388af10fa)) (q (w 0x220a6cec3f511aa 0x21d43fd885d126a 0x14946ce8423085a 0x7c04049358eb6) (w 0x2c8a6cec37506e6 0x64c558807b080a 0x335424d8d0915aa 0x367417880970126))) (q (q (w 0x1a43ad85251476 0x12cc0ba80d30496 0x3acc03e8909198a 0x4fc4af475b9b9e) (w 0x22c178837506d2 0x2f1c27f88ff012e 0xe9c24c8467155a 0x3314259875b15c6)) (q (w 0x3acc6e7807d02ea 0xdb404044679212 0x342456a8193027e 0x25c04980890936) (w 0x138c51d8d9d05e2 0xac0a9475b8a4a 0x1bfc33d865104ae 0x24d402680690eb6)))) (q (q (q (w 0x5d40698d97015a 0x3acc6e7807d1212 0x14dc6a281b30496 0x2502056c2e708ce) (w 0x39a4056475b8a96 0x34c23385370eb6 0x3acc6e7807d05ce 0xda409f40ad9212)) (q (w 0x744049808905e6 0x243465d8193150a 0x119e1258ac109c6 0x119c39984831509) (w 0x373c0ba8ac109c6 0x119e12580ad1212 0x1274241c7330929 0x1f448480ad08ce))) (q (q (w 0x2b67598dcf0496 0x1e343ba859f1ca9 0x119e3c287870f12 0x1af40c9833b027d) (w 0x136c68483ff08d6 0x24c0448733043a 0x138c06782f10516 0x184c56089790c5a)) (q (w 0x5d46e7807d1216 0x380475b81a51d66 0x92c17380ad061e 0x87610e83fe88d7) (w 0x380423584b31332 0x2b40d2830f1d6e 0x2202056c2e70496 0x15142ae446b990a))))))) (q (q (q (q (q (q (w 0x24265e188d28d7b 0xbdc235c46b0846 0x373c03e80cf13ca 0x243675982e7015a) (w 0xda420a85931759 0xe9c3ad853713ca 0x373c48689cf00fa 0xb9e05682e71d66)) (q (w 0x247c3c38ce11205 0xa94542490d8f16 0x92c173807d019e 0x2b60568eb31b9e) (w 0xb9e1a9819306f1 0x12cc0698e6711a5 0xe9c24c4935815a 0x24d45bf89cf1283))) (q (q (w 0x2b424e80d31b9e 0x33c24149359d66 0x34c125893516fe 0x25da056c0ad093a) (w 0x41443944839222 0x5540a880551c86 0xefc26249359b9e 0x120a4afc4950936)) (q (w 0x64c09f49778ace 0x2a161438eb4939f 0x37c256ace8f1935 0x258c53e86090686) (w 0x27b439889af1ba2 0x149437986f90dea 0x2ef42da46f58b3e 0x82437a84f309de)))) (q (q (q (w 0x1f742de83c10fd6 0x1fc43f987e50faa 0x68a37cc54b0fda 0x378c5b2860b0686) (w 0xc0c21684ef0ea2 0x2afc5608911060a 0x1f943ea87dd1422 0x2ef63f884b30fe6)) (q (w 0x310c6f1826f0345 0x180c216872b060a 0x2b0448884830bce 0x1be43f48567125a) (w 0x1f746e78bbd0fde 0x12cc3f987e50faa 0x37d237cc7ed0fe2 0x1c1c333862504de))) (q (q (w 0x1d44296896312c2 0x24442da867b0e56 0x1fac2cf82090c26 0x373c16885bd0782) (w 0x1fc43f987e50faa 0x3a9a1e0c54b0fda 0x1fbc5088bbd8a42 0x12cc3f98dcf0782)) (q (w 0x1f6c37c87ed0fe2 0x252c59e46f9815a 0xbdc6e387ee9297 0x24b424185d91422) (w 0x1fb437c87e90ace 0x2b46e787f10966 0x10a421684c28df3 0x2444560892d0e82))))) (q (q (q (q (w 0x304c33a44c38ace 0x89c6fa4675854e 0x68c305866504de 0x10b42778de316ca) (w 0xc14181867b0ea2 0x2afc30989111582 0x343c3f687f11422 0x1f740698dcf05a2)) (q (w 0x19d43f787e50faa 0x152c05687f30df2 0xa1c6fc8c96860b 0xd4c3b68379050a) (w 0xc140b58e5f1d06 0xc1637c80ad01a6 0x1fb43f88a111259 0x1fbc18287e91a1a))) (q (q (w 0x2b437c8dcf0cea 0x149c5b987ea860b 0x1fbc5f38eaf128a 0xbdc6e787ed157e) (w 0xc3c1858c9706a2 0xc143f884b30df2 0x2f9a5b9c0ad0fe6 0x1fbc5dccbb90a66)) (q (w 0xd442598b73157e 0xc2c1878c970fe2 0x373c3f9830505ee 0x1e32056c6f9015a) (w 0xd5c72f43058862 0x14c410e46f99b1e 0x1e3c145802096e7 0x2dcc0d58ab10a2a)))) (q (q (q (w 0x92c29884310ed2 0x1e643cd87930f46 0x1e825e3c7ab0f62 0x1e3c27184e902c2) (w 0x2f1c3d48a570dea 0x1e643c987a30a96 0x2b43d587af0f62 0xbbc1048e1e8deb)) (q (w 0xde414e87a904d6 0x92c37c8d8f16e6 0x5ac05687991b9e 0x1ea25e3ce5f1562) (w 0xa2c19d8b73102e 0x72c14382ef06f2 0x397c3b48ab1178e 0x1e6437a816b02ee))) (q (q (w 0x6c20e5c0ad0496 0x1f3237ace6119e6 0x21a440388af0042 0x10c45b9c8d510aa) (w 0x11c28582f10516 0x233452b87d0978f 0x2d8c7564be791a6 0x149c6ec4c859b9e)) (q (w 0x331610485b51466 0x1d4438e828b0d49 0xcec4888b03102e 0xd6c1bc46a586f2) (w 0x72e49c81ca99ab 0x16b66e785ad1bb5 0x177a679c5211615 0x6844b082910b3e)))))) (q (q (q (q (q (w 0x378c34c8d0d860e 0x1cdc2fd85710ae6 0x2c0c75387410ea2 0x1ebc2ed8abf1222) (w 0x1e643d887ab0f5a 0x365e3d187930f36 0x18ac51d8aad1729 0x2ae4488890b0de6)) (q (w 0xa2411b871319de 0x2ac5a54ab98496 0x4fc03b80f501d2 0x138c04d8b95828a) (w 0x38041bc8ab91582 0x393c5914ab98322 0x36761ab83591ace 0x365c1258e011572))) (q (q (w 0x373c056854b0396 0xf946054ab985a2 0x3a9c4c88deb04aa 0x1c4c2ed8dbb0366) (w 0x1e2c3c687750486 0x92c14487870f12 0x8ba6ecc26b1b9e 0x30455d4ddb9266)) (q (w 0x2b42a58d970183 0x2aee0e582d11b9e 0x359c0d98dfd19dd 0x37645588abb0e26) (w 0x38046ce837904d6 0x72c6cb81910496 0xb446e780ad0a96 0x3a9a55ccab902ee)))) (q (q (q (w 0x1e1c3c68ce109ee 0x2b0255dcbc70ed6 0x373c6288abb1cea 0x3a1c6b386429577) (w 0x92c5608cbb0182 0x6541bc82851c02 0x152c6cb8ab91576 0x72c1688dcf015a)) (q (w 0x1f4454f8bbc978f 0x2f1c0b88d230f9a 0x2ef66e781cb1572 0x2e3c0558c85045d) (w 0x39225e3c2c11a7a 0x9145608cbb07ca 0x92c5e3835b13d6 0xdb455d81951b9e))) (q (q (w 0x321614885de93d7 0x348c3e88cf30f9d 0x2ef419d89eb02e2 0x2b42a581cb1b2e) (w 0x27ae55c82d11b9e 0x2b0412084e31889 0x2ae61258dcf0512 0x28c6c982091a49)) (q (w 0x2b0451984e3172a 0xde41358ab91562 0x27ac29b8d450366 0x72c6cb81911c02) (w 0xb446e780ad0a96 0x358c58489b49573 0xd5c1ac8d931cc2 0x380455c8b098676))))) (q (q (q (q (w 0x2ae66e781cb13d6 0x1e343ba8cc50f09 0x364c6628d24977b 0x2ef45588d550182) (w 0xde41358a331c96 0x380429b8d450366 0x2ae458481770322 0x152c0e58d971c02)) (q (w 0x27ac1688dcf015a 0x1f2c66287ba9573 0x28cc7258d5509ee 0x3d404b8d089613) (w 0x104285815305e2 0x2f1c1ad824500fe 0x18ac584826b06f2 0x35140d9890b1582))) (q (q (w 0x2aec0ca8e010a6e 0x72c6cb89eb1572 0xb446e780ad0a96 0x1d4450b8378848b) (w 0x167c662891104d6 0x1f443e587bb153e 0x9140b88d230f9a 0x27ac55c8abb032a)) (q (w 0xb440e58e011b2e 0x72e2a580ad1b9e 0x2992122c0c91a25 0x1aea285c177008e) (w 0x2b4235dc649130e 0x148c73e49eb815a 0x2444379851d17ca 0x72c24e8dcf16fe)))) (q (q (q (w 0x1e2c02389a88a3b 0x6cc122822f094a 0x36741bc826b0e26 0x26a60c8849d0496) (w 0x2e5400c8ba51c25 0x28c68c80c9045e 0x22e442c8ca7176e 0x38045588d9d06f2)) (q (w 0x129429181910496 0x38044d4874f045e 0x24e428e49a9893a 0x12943a7807c942f) (w 0x72c28e849d19ba 0x3e4506407d9b9e 0x283642c87d11682 0x3245c7808901d9))) (q (q (w 0x1f440b88a0c94cb 0x654532822f094a 0x373c28e89a900fa 0x216203ec1cb093a) (w 0x212228ec8db17ce 0x223c3e0889514ae 0x299428e84a5111a 0x12943a78a028a3b)) (q (w 0x26a624e8cdd15a2 0x9bc3a88de306b9 0x33144888b0d04e2 0x1eb42cf84b10bb6) (w 0x1ec43d587a90f5e 0x1e8c3c9879b0f32 0x9ac1bc435d9b9e 0x329c5198357141b))))))))) (q (q (q (q (q (q (q (q (w 0x351425281b3143e 0x1274558874f045e 0x65429b8e010496 0x26a41ae81950a3a) (w 0x127403e8a171c02 0x1f60568dcf0396 0x33720e5c93913d5 0x13dc3b5435d894a)) (q (w 0x8dc677451d8f1a 0x26a66ce83790512 0x6444d481a50439 0x72c29a89eb1576) (w 0x16b250bc24b00fa 0x142a1aecc5106ba 0x12941ff878b03fa 0x6444d4822f034a))) (q (q (w 0x285c24e874f06ba 0x242c309862b0cf6 0x373c12581cb0a6a 0x363a0e5c07d13d6) (w 0xe0a1aecadd053a 0x179c1838697085a 0x1d0448184830bca 0x16b648885670852)) (q (w 0x16b424e870d16fd 0xb44558835d03ae 0x1ebc3d3879b0f46 0x254c7284a178f56) (w 0x1e8c72e878f0042 0x2c8a4a9c79b0f26 0x17f425687030b3a 0x1eb42b385db125a)))) (q (q (q (w 0x2ac450b87ab0a6a 0x1d043a8862b12a6 0x1e9c488890b0e56 0x1e6c3cc87b10f5e) (w 0x373c12587a30f26 0x285e0e5807d015a 0x287e3e881711681 0x335252bc939142d)) (q (w 0x2ae60d381a5050e 0x87629a8ab10439 0x87455ccab91d79 0x92c50b819514ae) (w 0x1a920e5c1cb00fa 0x1eac1ae859f050e 0x92c4f58ab10326 0x1ea43d887991b9e))) (q (q (w 0x87603e80ad0396 0x1e3c4a980f90d75 0x14a42da87aa86bb 0x8241ae821d0f5a) (w 0x1e643d887a90f4e 0x87603e81cb015a 0x1e1c1aec59f1885 0x142a352c78d0f0a)) (q (w 0x872285c4311c96 0x843e446bb9272 0x231c4018865114e 0x1d3c117495390a2) (w 0x29aa3a7c49d094a 0x27ae46888c91ad2 0x3af250bc59f19bd 0x142c2334a578496))))) (q (q (q (q (w 0x176c5344467923e 0x230446388c3117e 0x16b42df88d88a17 0x2a0c2b389030aa2) (w 0x24443a08e03131e 0xac434c83068b5b 0x2f0c4f58bd31bc6 0xe4c2d688d511a2)) (q (w 0x8bc31f84870912 0xb441788b8f0156 0x1cdc48586df0ea2 0x24443a08e031606) (w 0xbac04d80e88b5b 0x26643a7850b0b5a 0x7ac0f383790676 0x295c0eb87130366))) (q (q (w 0x92c0c889110ea2 0x1f40e580ad1b9e 0x119a2d6c6bb043a 0x2c0c315867b0e3a) (w 0x72c6e7890b0c26 0x2ae20e5c6bb00fa 0x8742d681cb032a 0x1f6a03ec07d0496)) (q (w 0x2b620e5c07d0782 0xf9451987e30642 0x90c2e381b30796 0xa2467d85270e26) (w 0x1bac508824b1352 0x1fac58187371216 0x1fcc3f687ef198a 0x6441bc826b0fb6)))) (q (q (q (w 0x2b43c88e0112fe 0x87603e8dcf0396 0x87455880c1192d 0x380403e80ad0f22) (w 0x13dc1a28d28843b 0x72c3f7821d0f66 0x1f43ed87f31b9e 0x2b449c87908397)) (q (w 0x1d3c496421d80fa 0x1e443f88a110fda 0x373c10e87ef015a 0x1f603e81cb0fd2) (w 0x258c4b081bf0cc1 0x27b433d872b0ea2 0x8242cf8dd10e46 0x2b5429385310f52))) (q (q (w 0x1e8c6e782d10a96 0x88c3d7879b0f26 0x1ec4187830b1b1e 0x1f418887ab0f32) (w 0x1400a41bf815a 0x6dc13881e504aa 0x1adc2f386310346 0x10c421485fd0cb6)) (q (w 0x1d0433d84ad0962 0x2444309898f0906 0x1eac0df87a70ace 0x1e4c3d182f71b9e) (w 0x363c11187af0f36 0xc443d8830f0616 0x2d9200ac0ad00fa 0x2c2c3058de3190a)))))) (q (q (q (q (q (w 0x1cdc48887510bb6 0x2d946ab41b79606 0x167c0db41bf8346 0x15cc0df833f12c2) (w 0x1d043a885fd0ace 0x2afc48884ad0962 0x543d685db0f56 0x1e4c3d182f71b9e)) (q (w 0x363c11187af0f36 0x1e643d8830f0616 0x56056807d0622 0x1f0a03ec42310f5) (w 0x1eba0dbcadf1586 0x39e456041cb815a 0x79648886f3186a 0x5210ec59f1619))) (q (q (w 0x72e0e5831113ce 0xcca121ca8505cd 0x2cc2144c2a70222 0xf06558892111e2) (w 0x1e94218876905ce 0x2b43d5801506a6 0x2b5c4be8ac088cf 0x16b600a8dcf0496)) (q (w 0x2dfc3d48beb1cf9 0x2b0410e87a10de6 0x1eb42ed8d1d1222 0x119c3c784f70b5a) (w 0x1e8c0e58dcf0f56 0x2b43d8879b0f26 0x10c4121876888cf 0x1eac3d280150496)))) (q (q (q (w 0x15342924243815a 0x2b2c293897d0aa2 0x6cc0d389df0a2a 0x15361538b9d1782) (w 0x16743d486a71cf9 0x2c3410e87a10de6 0x14d42ed8d1d1222 0x1e3c27b854d0f5a)) (q (w 0x1e9c3d585670486 0x546e7824b08ce 0x1e6c3c987a30396 0x1e3a233c0ad0f62) (w 0x13a427b87a1022a 0x1ec415385ad0666 0xc2c1878d8f06a2 0x153600a80ad08ce))) (q (q (w 0xcca2d6c2191759 0x13a417285bf9316 0x1ea429b821d1a8a 0x16b63d5831b0b5a) (w 0x1e3c27b83471615 0x17f42b981bf0b5a 0x12b425887410ea2 0x1eb42ed8abf1222)) (q (w 0x1e8c0e58dcf0a9a 0xbdc3d8879b0f26 0xc3c6c783510446 0x1eac00a84670616) (w 0x176c48941bf815a 0x159c2a6cbb90f5a 0xd443d581bf0f4e 0xbdc185830f1b1e))))) (q (q (q (q (w 0x72c00a8dcf08ce 0xa220dfc0ad0f62 0xde2144ce5d06a6 0x363a1e0c3530782) (w 0xf04185830f0b5a 0x1e9414487ad0bb6 0x5ac0bb87690f62 0x363a144ce5d06a6)) (q (w 0xbdc185830f0a9a 0xa243d385670486 0x6fc72e83530f56 0x540568dcf0f62) (w 0xc444f341bf8396 0x90e142807e8397 0x6fe00a81cb037d 0x6c2144c6a50f05))) (q (q (w 0x10c473c44678f8e 0x24443a08ac1121a 0x15342528a028a9b 0x18c61f18bca8b5b) (w 0x196e1a9819106f1 0x1e42330c3511d39 0x2b400a81bf0396 0x2b601f8cbc802b)) (q (w 0x6fe3d584a7111d 0x1e320e5ca7d113d 0x106c51d46bb95e6 0x1e6425388488e47) (w 0x244e5828cb88e9f 0x12cc48c49218d76 0x153466e88ef1233 0x25f659080148a9b)))) (q (q (q (w 0x266600a81871a7d 0x34424c83a71475 0x54490849d16fe 0x15324d4c9991b52) (w 0x25f44d489991b52 0x3a44560454d815a 0x26a65bf8cbb12fb 0x353a501c18d1a7d)) (q (w 0x15362a68015031a 0x542a6818b1a9d 0x257c2ad83a48a9b 0xdd42a643a58936) (w 0x32f401f892094af 0xc444cc8da916fe 0x23fc03349998a9a 0x2664068816302ce))) (q (q (w 0x266652b80150496 0x26640e8c1d11381 0xc3c00a824b14ae 0x4645d049998a9a) (w 0x5ec6714a57831a 0xfc3cc88590f76 0x174c02e85d91352 0xaa45d0809502ce)) (q (w 0x32ec0c682f70196 0x544cc8a0314ae 0x26a62a6831116fe 0x114c38683a51381) (w 0xc444d480d10552 0x544cc818d0a9a 0x92c4cc818d03a2 0xe962a6830f002a))))))) (q (q (q (q (q (q (w 0x21643dd85db1ab5 0xfc3cc885b10ae 0x25f24d4c03f194a 0x4640b38cbb00ba) (w 0x26a40c680cb1742 0xbdc00a89991406 0xe942a6831116fe 0x125424e846a94af)) (q (w 0x58c0e8809511fe 0x280c4d48a5701a2 0xc3c1d28999031a 0x92c2a682f70622) (w 0x92420241d1802a 0xe960cb8dc88493 0x197a1aac3551bf1 0xb446c441838306))) (q (q (w 0x11ae1438e80880b 0xc9a192c03f0649 0xfc1914327807e 0x153601f87008647) (w 0xfe232fc03f12b9 0x143472843f98a0e 0x144e2898e368a1b 0x5b2380c08f11e1)) (q (w 0x6ac67a416d86ca 0x26660cc8bae92bb 0x2d72501c1991ad5 0x145c5664a578a7e) (w 0x2aee1538dbe9573 0xeba565c2ab1b21 0x66c3cf43af8a7e 0x26961b289a48f3f)))) (q (q (q (w 0x370a28bc5171341 0xd8c6e249a18a0e 0xca601f8328959b 0x2a5a010c1710041) (w 0x146461b4a978336 0x1a7e01f869e8a33 0x1a32568c50919c9 0xfc5a8468d86c6)) (q (w 0x2b5e2888d8a95ab 0x38d2284c50915dd 0xfc5c9450f8a1e 0x1a761b3869c95bb) (w 0x16da577c8971d2d 0x141c68e45b78a0e 0x2c260c5896e95e7 0x2572585c18715e9))) (q (q (w 0xfc6c3495d830e 0x19de1b186769663 0x33fa59cc3651671 0xfc37045118a22) (w 0x141e2838b908dc3 0x2bca28cc3670a31 0x5645114af382e2 0x5661ba82a705e2)) (q (w 0x274e0e8836f13a5 0x288e46989eb1181 0x336a486c4311219 0x149457789830876) (w 0x5ac1178b7f1242 0x56407a818b031a 0x7444e9811b1976 0x24320acc015030e))))) (q (q (q (q (w 0x46c5d049d391ee 0x2d0608b8ba095df 0x5660ac81d1002a 0x541ba80d113c9) (w 0x7443af815903a2 0x1e6200ac01502b2 0x2a32068c77502fe 0x1c220acc2f1012e)) (q (w 0x360c3f441d1822a 0x2d761ca884696a3 0x2b7a5c8c4ab0f61 0x2afc5bb4b938162) (w 0x5bc6264b958906 0x22943e98047175f 0x2ede6e787f30f1a 0x329a5dec359194d))) (q (q (w 0x37925e1c351069e 0x30ba5e3c351069e 0xd5c1bc4bcb86a6 0x441ca889a97cf) (w 0x14ec6644c358912 0x167c6e8896312c2 0x18fe31f885e986f 0x1ea2626c24707fd)) (q (w 0x234a642c88d0956 0x30c440c4ca59a92 0x23e44814cc58dae 0x255448148f99886) (w 0x332620c8a3a92ab 0x22d44588ce91151 0xa2c14c8d61117a 0x167c2ed88f89153)))) (q (q (q (w 0xa6445488ac917b 0x23e60e68d449153 0x1d04274890d113d 0x33564888ac10d76) (w 0x18ba66fc4a51091 0x1a12317c59f0a52 0x2e5447446858006 0x12ac3d348e98906)) (q (w 0x12ac45e4b959116 0x216c42b885510a2 0x22f642987991092 0x1fcc3d880f91569) (w 0x310c496859f1a86 0xd142854ce3807e 0x285c4674ce5918e 0x3394621892d19c6))) (q (q (w 0x225250bc03f1a5a 0x2e54621859f1722 0x1fb250bca17190a 0x223c3d58c73156a) (w 0x1d043a8862b142e 0xfc488890b0e56 0x3e45a548bd917a 0x2f844234a17807e)) (q (w 0x44244884b072a 0x176c48187410dae 0x21544288daf0956 0x1e64424885b10ae) (w 0x3a9a5c8c53510b2 0x398427b84a50dde 0x119c4d88d63136a 0xcec1a9834f06a2)))))) (q (q (q (q (q (w 0x12942ed86ee972b 0x212442d88570f76 0x2e5619d803f172a 0x338e1a8821b07fd) (w 0x2c143f98b930f61 0x242c3a0862b1a5a 0x240c6d94ce59222 0x12ac305875711ee)) (q (w 0x26d47308d8f0b3e 0xd446c989b11ac6 0x25523abc33b069e 0x21442cf875d0bb6) (w 0x212442d885710aa 0x2e4c6bc475d90a6 0x9d432a8695060e 0x77c6a18ce10572))) (q (q (w 0x23a44968e031a5a 0x242c31589110e82 0x263c541856711c6 0x120459e4275807e) (w 0x1e443d68adf0a52 0x2252240c4ab0f1e 0x32142408d4314d2 0x2a0c488875104ea)) (q (w 0xfc485862b131e 0x1fb45c987cc84eb 0x9d444784818f56 0x242c3a8862b0a16) (w 0x22f43ae803f1222 0x216213ac33b0eae 0x1fc40588bc3142e 0x9d444987d10f5e)))) (q (q (q (w 0xd3c1a88b7084eb 0x1d5c5e1450b9b36 0x1d5e19d8bd28d2b 0x1f223aec8e91211) (w 0x2126582891f0326 0x1e9c3e48b930fd1 0x2152445c88b10a2 0x1fc2240c88f0902)) (q (w 0x1ebc42c87d11726 0x2c143dd48bd9126 0x212446348e990b6 0x129444a484982d6) (w 0x25561ac8d24912b 0xbba50bc3571cc1 0x1cac14588e7154a 0xbc15b8a0294d3))) (q (q (w 0x161c30585fd03b6 0x26bc47b85510b0a 0x1cb439788e713da 0x14a42ed85bb0e56) (w 0x209441085670b3e 0x206c4138829103e 0x4c4ca472d9046 0xfac28a472f8aa2)) (q (w 0x1e0a552c2a70a66 0x36ca5c9c8c104e6 0x39846b185fd0ace 0x27fc5348c42990b) (w 0x176c29485670b3e 0x215c42a885310a2 0xe6a4ffc03f10b6 0x308c2a883b50d8a))))) (q (q (q (q (w 0x14a43738cfd008a 0x2324460878710aa 0x263c54188d110d2 0x2662022cb4b121e) (w 0x161c62181d9005e 0x27b439885510b0a 0x1d043a482b311ce 0x32641118e411426)) (q (w 0x176c2b3859f0a52 0x213442988511a4a 0xfc42d885710aa 0x1d6e3b0875a8e93) (w 0x1d861a280f90649 0x20a2509c49d16d5 0x71c1774829802a 0x29761878a5c94d3))) (q (q (w 0x1fc43f486e91259 0x7f41914b6b8fda 0x98a674c33b1933 0x3a8c3b442218442) (w 0x10c451d877b0eda 0x26c42528ca699e7 0x13c4021862299eb 0x143456881530172)) (q (w 0x1fc43c584a301f2 0x21b445b88590fa2 0x222a278c8931016 0x143624088bd12ee) (w 0x2b4646984a5111d 0x287266fccdf10b1 0xb4c57d4cfb8366 0x1edc3ca84f70966)))) (q (q (q (w 0x10c43b88193032a 0x206c3fa8823104a 0x35da169c8270002 0xba44114afb854a) (w 0x26f627b89bc85d3 0x5ac414801505a5 0xa9c478894285a7 0xb4e1b7837505a6)) (q (w 0x2bbc40a89311031 0x205636b88251702 0x280a498c1711379 0x161c01782b303b2) (w 0x27bc30585c70aa2 0x1cb4410859f0a52 0x27b447385671036 0x1d0c4d7874113ea))) (q (q (w 0x20942ed881f1206 0x14920ecc823104e 0x2a1432d42b38e22 0x1c460ba87950622) (w 0x24c43db81d90566 0x20543eb84310ee2 0x240c3a0874b12f2 0x8bc169831b103e)) (q (w 0x1fd440e881b13d2 0x20942ed80011046 0x1cb64148015104e 0xb9436b8c310b7d) (w 0x1e546a287410162 0xbdc188830f0bfe 0x14dc21887710782 0xd4c2ed881d0636)))))))) (q (q (q (q (q (q (w 0x208c41289310f6e 0x209c000881b0fea 0x2c408a8cc485cb 0x17fc3ca8b970e82) (w 0xf0417b83111a72 0x1edc17284430ee2 0x1cb417487d71262 0x1fd441188250bb6)) (q (w 0x209c000881b103a 0x20a4117801513d2 0x56c6a742e585a6 0xacc388877082b7) (w 0x1d2c3db89790862 0xc6c2fd81d91262 0x43fa881d1036 0x207c2b388250bb6))) (q (q (w 0x29920ecc8271046 0x127425987950622 0x56c3eb81d90567 0x20a400a88270002) (w 0x2bb20ecc2e505a6 0xba6411881d0782 0x138c2748b9b1031 0x1d040ba835f13ea)) (q (w 0xbdc18885ff0f2a 0x24c43db835305d2 0x176c41187f51036 0x56c3eb8829104a) (w 0x5441382b30002 0x56e16982e503b2 0x13dc0b88b4d0df5 0x15443db83930e16)))) (q (q (q (w 0x75c19d83530dba 0xde405586750366 0x2c845ce8bc10a4e 0x2adc2b38d5d1286) (w 0x209c552881f1576 0x76641188130fea 0x17942f3857117f5 0x1e545fc85ff0c02)) (q (w 0x1c7c17b831111ee 0x7f411b858706f2 0x167c4a285270446 0x2084285851516e2) (w 0x76475789df07d6 0x206c3fa88131046 0x544f488270002 0xa9c1698829045e))) (q (q (w 0x33c4a141d982b6 0x7640ad8aa51576 0xfac54d8514846f 0xa9c0ec82371d5e) (w 0xa1c1bc415b82b6 0x56c00a8d9a83b3 0x28442528b6a802b 0x27920adc7f10fde)) (q (w 0x8de1b783750e02 0x22a445c42b39682 0xa9453442998532 0x9d6168870104ea) (w 0x338c10d8cef06f1 0x279c628827485a7 0x14d411b82d30566 0x71c34a4275802a))))) (q (q (q (q (w 0xa0c1bc89e70e26 0x14d411b82d304ea 0xcc213ac9e5002a 0x9fc14c82ef04b2) (w 0xd4c1bc826b04f6 0x8dc29a82d304ea 0x18bc6424237802a 0x39846c98db3136a)) (q (w 0x7f410a8de5194e 0xc3c1b48d811ba6 0x9d617b830b06e6 0x365211bc015046e) (w 0x71c478834f06a2 0xa661538943173a 0xa641b48bb913c1 0x2bec11b4299854e))) (q (q (w 0x9d211bc0150532 0x8de00a82370532 0xda46af82151ba5 0x8dc11e8de906e6) (w 0x27fc42c4237802a 0x10c4144423d807e 0x288c144ccdd04eb 0x2c0c58e87370e62)) (q (w 0x3a0c3b44299847a 0xffc14c42a782ea 0x9ec13582f304b2 0x14d411b80150506) (w 0x1c8a159c28b011e 0x1294169c489071e 0x8f466e890b0dbe 0x2ac12e825907fe)))) (q (q (q (w 0x8bc15982f105de 0x54141827b04d6 0x2daa159c535046e 0x1a92172cd0f1af2) (w 0x96475f42e98862 0x9ac145829919de 0xa24022435f8a6a 0xa6458e819b0e62)) (q (w 0x6cc12c83ff047a 0xbbc05582e5054e 0x353c1af82f1171e 0x8dc29a82b308f6) (w 0xa0c13d837704d6 0xa7437a4045802a 0x8f613f828304f6 0x2ac48586df05a5))) (q (q (w 0x9741788283015a 0x8dc022823d05de 0x337411784a5002a 0x35da12cc0150506) (w 0x540228259047a 0x24345f089ea808b 0x129451d8cd51092 0x2c0c39b853502d6)) (q (w 0x2b466e898f11ee 0x274c4c7423d845e 0xc0c111892484b3 0x39842b7856d09de) (w 0xfd40c888d50f56 0x248442482590aa6 0x6cc1c7875d1582 0x375c179849b093a)))))) (q (q (q (q (w 0x297404780970536 0x32f401f898f1506 0xde40b5828b047a 0x97611b8015008a) (w 0x234c12c849d1bad 0x8f465e803f04ba 0x8dc02283790516 0x215c49887ba847b)) (q (w 0xfc42d884d0ff2 0x97467288e884bb 0x972144c22f16fe 0x126a12ec03f1cde) (w 0x2a0c2a9838f012e 0x6cc175825d131e 0x2dcc2b382890e26 0x6541728a1f12a6))) (q (q (w 0xa2c11e8193031a 0x8dc022837902d6 0x61c5b187ec847b 0x5ac2d68a3b04b2) (w 0x8bc66e80ad094a 0x8dc02283791aee 0x97611e82f10156 0x194424082891179)) (q (w 0x23468485250dfe 0xb946bb8b7f0122 0x9740c9818d032a 0x5ac11b823d05e2) (w 0xaa411ec04506f2 0x2d8c0c3892284bb 0x12940b58a3b1242 0x1141bc8237015a)))) (q (q (q (w 0x8bc12e82f10156 0x97612e8d7719ba 0x222c45e89030901 0x1bfc37b865111ee) (w 0x2342ec8d090a4a 0x6545bf8dc70122 0x64c0c682a905e2 0xde40b5823d04ba)) (q (w 0xaa46bb8237008a 0xd5c0d84045847a 0x2e54427823d86b2 0xd6450b425d807e) (w 0x129412e85ad04b2 0x13c2144ca5d045e 0x1bcc12c862b047a 0x353c527803f1216))) (q (q (w 0xa2445c88d310b2 0x1e02144ca5d06de 0x5dc14cc35906ae 0xa246a7815b18a2) (w 0x1141b7823714ba 0x33ca144c22f002a 0x58444f429b9272 0x244c5608b0709c6)) (w 0x8dc056829b11aa 0xdbc6a7822f094a 0x2b666e80450512 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,1805979736741068806),(8,12618090910408166268950),(10,12282347614),(15,7932933209995349246089),(16,309515235402071392051897032733),(28,7563957798873827778696),(31,516155),(34,1035931280737755230),(62,128656685801578),(82,66196547657538609962229900),(86,69521130663067671648256032),(96,101167352160409),(98,10671497358),(104,837753103238774817),(106,133605160050838),(132,222849156487367541195838406662),(147,56826044448500371395133588),(172,8486470661088325591190),(173,8929260046457445736478),(174,95),(175,720663361889706126),(176,133605428519069),(182,86441664338046867269173273),(193,10671595673),(209,14905419600110310195234),(219,708167594684214036332414230550),(220,13208413748962376736809),(223,117657945636953),(225,10847144907794660253702),(226,10847144912193310744582),(229,114855996206814692429742140),(232,120409074057373),(236,846777896358117521),(242,7600761171593157656608),(246,1040455770481934478),(247,101716571013289),(253,70124486732194071539032209),(257,264949393987766175309473579014),(261,6862832853051513225232),(263,19949416053143706691256326),(264,10994736874783114616842),(265,10994736881380184383498),(270,37783212016547850399481918),(272,8633913992795529773222),(279,1753174),(281,120410684514446),(282,128452353101016640017219596),(283,12550856798),(286,125357010518173),(287,103915594293390),(289,779210706197266572),(290,534855083523314635301201322128),(292,1941645),(300,73148498237539446520741950),(302,4908873019549126307610804254924832),(314,111229809516679467396636720),(324,73148498552830459072610398),(330,1378133375436881971),(331,34456821090472030252384262),(332,851272699087028240),(350,12215107647),(353,133605831114962),(354,102816753819802),(371,842274297200484497),(372,111229809129357254522101808),(386,9664692337),(401,1414163272303001642),(402,1414163272303001626),(403,1414163272302936090),(404,423370803921633306),(416,960671695881713977011655163933),(426,12550840477),(430,111225787635561995961163824),(432,125357010673832),(437,117570471193471488694116358),(440,113260167569436),(449,14794739153262386675778),(460,127006881923177),(461,12027664488512367419398),(462,12027736546106405347334),(463,14462706768234112671750),(464,16376553623),(466,1819518574713471015),(471,277331515939561726010775109666),(482,1094503917571219657),(492,12175256455500821782538),(493,12175328513094859710474),(494,12175328519691929477130),(500,1053962723422486682),(508,1558295504352665629),(509,121509928083598),(511,129207784276138),(514,711652309847171095),(523,113813011087375),(542,1522266157846528083),(543,1522279351986061395),(544,1522279352254496851),(547,14430150809),(548,36574286111353832382849049),(562,11585073225236054728730),(563,810742502202245148),(564,133605831188693),(565,98967925956720),(571,7416487430725653635214),(575,232760536037201896823593369631),(577,4464580491881910616120),(585,8412683686993852940441),(603,2434136767347830231678982132613144),(608,14564376728),(609,168800160878696225129110026918248694923296),(620,4685796227187585439156907138277398),(623,986403780672307293),(634,806196014372839450),(636,2515266406971510306941989988876316),(640,14832844956),(641,1099011914238451922),(643,563013731203137596),(644,12987435655186334015520),(646,3189319658728068179294978957881968534634299424),(647,7018560508610361091499881717309471),(648,12765628834750780792858),(649,12765628834200420605963),(650,133605830852786),(651,26599578080272879938953242),(652,355810211233259542),(653,134156727763095),(654,85771571404816),(661,194620672491619),(662,194621209362531),(663,194621209395299),(665,15705358563),(666,16242229475),(667,16242262243),(678,11585118278274758623261),(684,15637995687),(698,13282160193960348811304),(699,891425031574052344718489354278),(700,128108541436054),(701,16443408569),(702,15638003880),(704,111225787617547597250011184),(705,63145347823023719496319548222385512474),(710,28413151371721600143843357),(711,423371354281492506),(712,932349038459986065),(717,1058470170803527855),(725,14020088496555383291949),(727,13429788193594314162220),(728,15906472108),(730,37783101309056862575353898),(731,1032536902406527517464153514015),(742,8966158069548157657238),(746,981886981669904411),(751,549957784193497929607120731413282958934050),(753,13651153627726985224245),(756,1099011914909573335),(757,931043344219167655751412547668),(759,16443654356),(760,16443654324),(761,16443408564),(776,129207314800655),(777,28991799358),(778,1751936541212622854),(779,87421711761550),(780,1769950939722104838),(781,1787965338231586822),(782,14315123789751604543522),(783,282280554242613596177798856738),(784,1823994135250550790),(785,1842008533760032774),(786,15089887040847405711394),(787,126457662546022),(788,2941239),(789,3514655),(790,3547451),(792,129207784661197),(793,3350797),(797,3514649),(798,3547417),(799,1540348726613663766),(800,3416349),(801,8670987648569691291822),(802,123615100178952994481725446),(803,3383583),(807,297135834677144667480610062360),(808,3547423),(810,14499591230488700059682),(811,117570471175457090184601610),(812,14794739135668052885538),(813,842274297200484505),(814,3187043),(815,11142315338119512449038),(816,842274296999182481),(819,3350823),(820,3187015),(821,3186987),(824,164713282278461703394822068178980731805706),(825,3219811),(827,11437526291494759424041),(828,20334755902),(829,3547439),(832,517249969341432039186687935647780430217282),(833,111611974221965),(834,163425616602537183590800769030),(836,3383607),(837,3547447),(838,16624574905800796888285198),(839,129207314800782),(841,3468267139824309649430),(845,3350841),(846,6288294709540321106910483858055195),(847,423371354281426970),(848,111829918476942290041921591),(849,129206173646957),(850,111229809129357253850562576),(851,1062978719844098255),(853,247606446115881701997610811420),(856,16443482301),(857,118207567044679),(858,88521290522654),(859,14942313105852063088706),(860,10551929453568162258970),(861,1179772),(862,127008962789574),(863,15052993570294320398402),(864,396364600662482975),(867,3187019),(870,3481935),(871,3514703),(872,3187027),(875,3383639),(876,1855551773738893372),(877,102816552321087),(879,3514711),(880,11585037196439035723823),(881,601709892008019875145216278732),(882,3468402267056396288026),(883,34760565381074805980643366),(884,10603716638),(885,3514715),(886,990912328102273181),(887,37783211903933668177215517),(888,2332704912893443004169322554933270),(892,57128091413444193608278040),(894,225331384312137681361747558431),(896,12617998487),(897,34714767393885933500583382057903757640672481845282),(900,102816283861146),(902,133605160050871),(903,1058466873409683661),(905,12349530278),(909,13651153631026661179442),(910,3416427),(912,3481963),(913,13288734862),(914,12766097243746845032539),(916,2454431560583041301546289728946210),(919,487301631484064890391735115939970007236679),(920,3481969),(921,126457998663854),(922,170157800717126471842226497721177003540511),(923,3416435),(924,3449203),(927,1053945129088696474),(930,100067236364351),(931,128657021952174),(932,40213893525849599409690911738020954158),(934,14630715485),(935,963872585039945786),(937,16376553698),(938,86441553801710807428620317),(939,14020376745076430102620),(941,127008761372879),(942,73148498133946209327890488),(943,118210050654367),(944,11585118260681968443421),(945,34458075595187426402336840),(946,34760417753075723381891134),(947,133605831123122),(960,810742502202146832),(975,247607957310063223079140941863),(1022,12550660253),(1035,3948026603128125538351),(1048,262474119626695491017844785186),(1080,14942159963120948469775),(1083,927840490828922958),(1092,7896026205551489368087),(1098,117656066662489),(1134,1094495120471548102),(1135,1687672),(1136,196819561537603),(1137,196819561537571),(1138,91276186993368266130579473),(1141,126454038577241),(1142,8486186887577791701081),(1143,10201464921),(1145,113813010899089),(1146,103366643826715),(1147,3449209),(1148,1040455771018879144),(1149,1094503917638443206),(1150,1026940026482163865),(1151,127008023109787),(1152,36574286111356581564579872),(1153,13872496542763753201752),(1154,8486484160886587252763),(1155,2892063),(1156,8928728586516641071160),(1157,28723363902),(1159,3468267126628559273998),(1160,27716730942),(1162,3088695),(1163,13893189647),(1164,684626316318613593),(1165,36573843430029008950460454),(1166,69823878784448976383066262),(1167,15436218470),(1169,10604380190),(1170,33853022344527157685223464),(1171,4464634535077439062072),(1172,3481959),(1173,164713282643592123120496281013406914592793),(1174,36574286196931022201487422),(1175,1058466873409683663),(1177,127008023109834),(1178,47524322924691855586246767918727815190),(1179,1094495670428688586),(1180,133603012305049),(1181,129206509478030),(1182,1058448728514674830),(1183,91277699689437103546294314),(1184,1040450275608486038),(1187,119857237327965),(1188,10588710347877613125646),(1189,108206498447133502014808162),(1190,10738720910),(1191,1053944579802652841),(1192,13892116495),(1194,6973707028360223498298),(1195,120960977617055),(1196,10551947470165694996494),(1197,1094498968695120082),(1198,99516473909392),(1199,968390482211307670),(1200,14020088512500382261301),(1201,13577348635934796931113),(1202,6126025544605040431963892701560870),(1203,1288059732078305294),(1204,14631419994),(1205,47524322875161557932398246693529968662),(1206,309521584070562937158926565408),(1207,968361891486441614),(1208,8634116677871190270156),(1209,932341340871843994),(1210,819742552952848430),(1211,36574175471425635465281592),(1212,3514721),(1213,3449143),(1214,62265435778903226459029566),(1215,851272699154243614),(1216,3383643),(1217,3394610785512663023642),(1218,8966176092743230144678),(1219,3416379),(1220,2580767),(1221,86322065391674),(1222,104576031414278396255363103),(1223,28186492990),(1224,3481903),(1225,1058472916629209118),(1226,247614002861602096447494873094),(1227,1058470170803519662),(1228,247605539200129040543652315146),(1229,2810167),(1230,3449175),(1231,2810143),(1232,3357703786014794047517),(1233,195616893917576365164294520846),(1234,26296202859679909463449626),(1235,15975159617400802197518),(1236,8929061886978221924408),(1237,1040432131183337622),(1238,117659958714422),(1239,3416445),(1240,963869287847886934),(1241,14315123807345938333762),(1242,98967590600828),(1243,102815075917977),(1244,16309330098),(1245,986391133402873998),(1247,932341340804694166),(1248,100616455323807),(1249,120407261962390),(1250,3416411),(1251,2842967),(1252,1094503917571162290),(1253,127008023109774),(1254,118211393167502),(1255,8117414155484147122321),(1256,13208413754460270542886),(1258,8523413693780991590574),(1259,8633787858466026315806),(1260,113810192195729),(1261,1878064824006098994),(1262,103366643630231),(1264,1094476426558980268),(1265,13651108587333000773682),(1272,1040456873416532166),(1273,101717040799896),(1275,309521584144435491191057088546),(1276,14630912090),(1277,8486484158686758821927),(1278,6494015110253986848910),(1280,12618090910408166268998),(1282,16443449524),(1283,11585118260682304167978),(1284,87421711761558),(1285,247613398103517356855681695750),(1286,103366442352689),(1287,1693419988129865753),(1288,86869271273502),(1289,118207567044691),(1290,91277847263391892178780174),(1292,119308287082633),(1293,842261651675889806),(1294,1053944579131490446),(1295,837755300651352095),(1296,990912328639144095),(1297,13651680614313188261938),(1298,972895731106103367),(1299,5829855740959857762334),(1300,1040455772025569454),(1301,87421509361679),(1302,13208332681418425950255),(1303,3121467),(1304,1711436585663037469),(1305,3468267135425726201894),(1306,113260503490638),(1307,133605428519099),(1308,13872496541113814548536),(1309,1687696),(1310,119310770569368),(1311,96216797241383),(1312,1058448728581857422),(1313,981851247072927834),(1314,34760565381074806249078826),(1315,1040450275608510671),(1316,120410953302203),(1317,116009215451290),(1318,1896072624640639014),(1319,27716730939),(1320,14020088509751536091181),(1321,120960977617083),(1322,702630268863225915),(1323,277331515939597768003812868140),(1324,96218677321870),(1325,109411771653779054783848495),(1326,12282355881),(1327,788217906391629969),(1328,127007486189710),(1329,788222854663643278),(1331,767575416430541658444316205106),(1333,13651113095330943262770),(1334,16241278993),(1335,1053968764226060393),(1336,9664593999),(1337,120410952958111),(1338,129207314800733),(1339,927808051544481870),(1340,87421577265242),(1341,1058466323049865370),(1342,14020088508102268911676),(1343,120960977199255),(1344,1094495120404332698),(1345,3449191),(1347,1026942225639637192),(1348,113813010899103),(1349,118211594494102),(1350,1035946125889749142),(1351,134704738697353),(1352,1914089222441615402),(1353,8560329705972183711912),(1354,1040455773166624934),(1355,2028404386284037923462673126735878),(1356,67962582269071984779177599206112215050),(1358,102815948423322),(1359,1089956879851757596),(1360,1914089222441812010),(1361,36573474423075646063656985),(1363,1094495120471548054),(1364,12550774954),(1365,1094498968963555482),(1366,129207314800838),(1367,86441110967250403264249873),(1368,101166680875153),(1369,120410617782426),(1370,86441406115155582617075737),(1372,26296202859679909463449614),(1374,2028456387322359838346025126608906),(1375,37783396492988639521259576),(1376,423388948413792288),(1377,10551947470165694996502),(1378,3948017612972844769342),(1379,562999986703908926),(1380,247615514018881117783834509318),(1381,1099011915446182062),(1382,3800452647788931833870),(1383,986391685037965471),(1384,14362214489),(1385,13356005721448725102666),(1386,7708172398800109287982643586490397),(1387,3357663246472329019406),(1388,1558314196654440474),(1389,2028466291749516060052333485178886),(1390,777500098112323837167787278395),(1391,86441664356061815668711446),(1392,13825949754),(1393,1040449725517127830),(1394,13356465095208189386826),(1395,32039412254177977467748358),(1396,716156463458951310),(1397,968387730009694353),(1400,8670987648019868377263),(1401,247615513354721754540912402461),(1402,986376289995956366),(1403,133604757151925),(1404,85772108242972),(1406,14564376781),(1407,1526756559844098054),(1408,28413114347620815381717014),(1409,27918057534),(1410,4612109405175033364509),(1411,562999987106463776),(1412,118208171548814),(1413,120407194837134),(1414,4612208495364099768382),(1415,1711436585662898236),(1416,127558852591655),(1417,133605361270971),(1418,15053106169082238533698),(1419,8523418197380820164758),(1420,1053962174002225353),(1421,87421510402081),(1422,28454928446),(1423,118761685926067),(1424,133603012305055),(1425,8707921672960638042284),(1426,113812742193227),(1427,12215115830),(1428,133603280773274),(1429,8486475169637500305608),(1430,15975159621249294188566),(1431,846779545021571226),(1432,11437499272096421175318),(1433,8966176092744169717970),(1434,120960976576539),(1435,8080097290482673246233),(1436,11437373169657520209951),(1437,2515308503280075497729613917339700),(1438,13208413754460270772294),(1439,28413151358217949630693398),(1441,12765561280205473407007),(1442,133603213525146),(1443,8707921672962785788108),(1444,86446239387297719362248718),(1445,3468267126628559306774),(1447,16241279055),(1448,8486430102296889712670),(1449,129207784677578),(1450,1094503917571113162),(1451,129207784538314),(1452,1540278906819895321),(1453,2434166482744992868098160277864488),(1454,7600896284529714061370),(1455,63140865388219903370051416335550316610),(1456,101166882226237),(1458,2535581007851665260734022372622370),(1459,252563344724350999822212349958),(1460,1058470171944542412),(1462,12765709898993713274909),(1463,103366642786331),(1465,6862891418537829859359),(1466,931039717331005828323848421448),(1467,126452159619177),(1468,1666456664415027250),(1469,114852565094406983399596124),(1470,15704342607),(1471,14362542169),(1473,851280396406726710),(1474,15705161834),(1475,127008761258150),(1476,16443408573),(1477,73450951463264434129682638),(1478,129207382008015),(1480,4908925025423299043385564944121914),(1481,1035907085977919535),(1483,129205167038618),(1484,118761684885527),(1487,972878685320454280),(1488,100616052662426),(1489,8412710711340798935190),(1490,1026942225773822109),(1491,1044962122311327951),(1492,14765744330),(1493,120960977617053),(1494,12617998506),(1495,86441553689107622403383310),(1496,4280162592940142247998),(1497,127008761233513),(1498,102816619479190),(1499,86446239594516636052193327),(1501,15704653930),(1502,851279296895099000),(1503,129207784399023),(1505,103916399558776),(1506,128655344099469),(1507,1089975026223218802),(1508,932332544577454225),(1509,120409073991837),(1510,86446239720618523787264014),(1511,932333094467485841),(1512,1058466323519676623),(1513,14020088512500852293692),(1514,56826228947475102713512088),(1515,6937391252185562137352696987500616),(1516,262473514573395310948597170186),(1517,247614909666651769961151807494),(1518,963883580156223566),(1519,6678442016945235722380),(1520,129207784661199),(1521,8412701696994047139994),(1522,127008090284239),(1523,828761849050955933),(1524,127007486197961),(1525,1058472920723677391),(1526,10551929453568162258958),(1527,932333094467453073),(1528,2535600817311215543840439949131810),(1529,13893156879),(1530,111611974123661),(1531,1026942225639629000),(1534,104575551798932480008347677),(1535,118761685475478),(1536,120406858768467),(1537,113261912399926),(1538,63475320946320323218677814),(1539,12214460470),(1540,12214992950),(1541,927828394320977935),(1542,113262180835386),(1543,13825916982),(1544,10552181672741024563231),(1545,103916399476766),(1546,1058448728716075162),(1547,4612231004014239809561),(1548,96218408689806),(1549,108863866126390),(1550,14020088505352482938909),(1551,2535600816102142132265419658395682),(1552,73145620441881706022551584),(1553,123615100291544634567647238),(1554,14020088496554242416693),(1555,122407096840658888262115334),(1556,1058459725644292241),(1557,102816485294234),(1558,819754100107386934),(1559,986391685037899933),(1561,1035948325248549014),(1562,6937153602757642903437406078885910),(1563,34714767716475112885402438281566097306805923577890),(1564,1094503917571219669),(1565,1035927981598785678),(1566,32039412254177977467789318),(1567,113812742463647),(1568,1094478076094881962),(1569,13577348635934797389872),(1570,990895282853224588),(1571,1040428282691272873),(1572,8412557568060398190735),(1573,101716369547318),(1574,1067482319471222954),(1575,8523422699330979070151),(1576,86871888756769),(1577,1094498968963571890),(1578,3367548648892281095422663763606074239930875910),(1579,1612398074918617126),(1580,1040432681274695830),(1581,113260167823453),(1582,8523422700980582056135),(1583,12617969311018801094687),(1584,11437499272096421175334),(1585,125908511481958),(1586,13825720350),(1587,977399330801049742),(1588,15369617521),(1589,15436726374),(1590,3652689537967054733318),(1591,7600896314770914394139),(1592,1044962121573064870),(1593,837756402579406875),(1594,13060772240176380764199),(1595,12987070829527897997341),(1596,827013467077824878019646930958),(1597,1058470171944501402),(1598,1612345848116092966),(1599,1058470169796755610),(1600,13872514559911175979064),(1601,104576695600647841765384221),(1603,1089968428347703312),(1604,986391134678106271),(1605,120407261962393),(1606,125356406612143),(1607,102266796490815),(1608,12416393279),(1609,1053962723153674399),(1610,56826413414915290053197854),(1611,810742502202261534),(1612,1414224295265525810),(1613,133605830893746),(1614,13688047119174080364604),(1615,309521584107551004197323767858),(1616,102815008735374),(1617,102815008759950),(1618,9664659535),(1619,98967590600824),(1620,120410080772283),(1621,1040455773099507878),(1622,1089954680358510679),(1623,1094503917638443174),(1624,8633787863964255625246),(1625,1040418382992457758),(1626,8634098642579275219111),(1627,842269349196808334),(1628,10470162460),(1629,14631010397),(1630,12483428410),(1631,119856968712281),(1632,11678122030),(1633,6863008549519725232191),(1635,224308023312483),(1636,13557170318),(1637,118208238706845),(1638,1094501167718318230),(1639,7600864798369817772176),(1640,2028466291749516073564784185065478),(1641,113259899133976),(1643,1089984367642452046),(1644,133050571571313),(1645,16241524850),(1646,1179768),(1647,117660227149882),(1648,1089950282781990928),(1651,1002758937318736161087940681743),(1652,1414234198319259698),(1653,7600878270131204579382),(1654,8486321992267675230262),(1655,129207784317098),(1656,27808540869951695685419030),(1657,4340826890178365967499157733621792),(1658,963869287847886937),(1659,711647909250457630),(1660,65289410570967669760229521),(1661,1053944579131293735),(1664,990912328639144093),(1665,15638143161),(1666,13355929156955920621615),(1667,119857371389982),(1668,115459191160925),(1669,2711851),(1670,20289922478887239231637468218397757716482849823606105885130776),(1671,86871619870750),(1672,109412682432649),(1674,1058472918575866025),(1675,6715317436811363737627),(1676,65288783476248604570755208),(1677,7600878300365559554063),(1679,88520954617886),(1680,193138595101796550231355113478),(1681,86871888592929),(1682,837768498281513018),(1683,1058466322848276625),(1685,13208386729564038815782),(1687,113260167823388),(1688,963836848563445846),(1689,788225053955334286),(1690,108202698242195238399959087),(1691,224308023345251),(1693,1035941172315086919),(1695,100616052662429),(1696,70730646931632093518160014),(1698,127008760987814),(1699,13825409041),(1701,247605237042488134778759692312),(1702,13825441905),(1703,101167351988383),(1704,6494042138999046414478),(1705,13355924648408021327914),(1708,13651113095330339184727),(1711,124806986391724),(1712,16242221173),(1713,1089970077414260853),(1714,133054732566642),(1715,124806650757288),(1716,133049028092016),(1718,819742004069523484),(1719,1687676),(1720,4929066278123741773621262914387994),(1721,120410617364555),(1722,819723859510845494),(1723,118209849516210),(1725,4612231017210392854588),(1726,127005338452137),(1727,13872496542763753201720),(1728,129205234262191),(1730,4192710258614144095408718211193115768867061794),(1734,819743103312715800),(1735,810742502202212376),(1737,1053941280395296874),(1740,8486430115490425069607),(1741,102266259095598),(1743,8486484121854260568154),(1744,102266795712559),(1745,963870386016215063),(1746,8633913996085943459883),(1747,118761685925911),(1748,85772108693537),(1749,711654509138894875),(1750,6862891406993494630427),(1752,69518842685763405895426071),(1753,1035926881885814886),(1754,896335087443214807461178212459),(1755,8966144560948835467414),(1756,247616118481759394950677610502),(1757,28454928443),(1758,103365905481785),(1760,16443449529),(1763,134156727550135),(1765,16443654361),(1766,539805937133561809179447034001),(1767,10603716655),(1768,109412398870107956040917039),(1770,927841589534507071),(1771,14497276083),(1773,127007486197846),(1774,3383358),(1775,15369650290),(1776,123617129618052973334986786),(1777,14942425704639981224002),(1778,1089970077414260850),(1779,13356375050705580163179),(1780,127005942538415),(1781,119856431865872),(1782,222109000056931),(1783,12765709898993511907343),(1785,15053106176229534048322),(1787,103366643851418),(1789,10847144907794660253719),(1791,981870488190181403),(1793,206716307021912),(1794,8043744286519219970071),(1795,129660651740331165289259022),(1796,423388397919780890),(1797,53198971783200660266270860),(1798,55919313131750608111542412),(1799,6715024718779040317472),(1800,6863008500583537827867),(1801,539778128371393971845056430111),(1802,12175328513094859710491),(1803,15053106169082238591042),(1804,128658095792295),(1805,4243174508307478405146),(1806,55616823422429918951276689),(1808,8154420235271450837128),(1809,13208332681419566997542),(1810,1094478076094881946),(1811,1053955570891857998),(1812,111829881506892948957519927),(1813,128657491050589),(1814,133054732320881),(1815,7018496128474099116123375454617626),(1816,67960412135434593772032554043584036886),(1817,19109680895795185690677187267669344262),(1820,837755296490463263),(1821,108203104088588605979025455),(1822,4464634535077371953208),(1824,13872987473606244515896),(1825,7600896314764337471503),(1827,837748699420696607),(1829,1053944574902657067),(1833,125903745327135),(1835,65893172346838456392400928),(1836,79172421230679),(1837,6641625096038660710431),(1838,85772107784223),(1839,86871888822305),(1840,98967590600816),(1841,1035889492785487943),(1845,981886981401468955),(1849,10201563225),(1851,113260167405646),(1852,10469900381),(1853,13825704029),(1854,12987435652983955357728),(1855,117657945735257),(1858,86871620321313),(1859,113261778665640),(1860,128656685768782),(1861,13577857593820316500016),(1862,13825745055),(1865,981868291314917409),(1866,85772108431393),(1872,8929075406574271570034),(1874,13872496542763753250904),(1875,309521584107541994799046000702),(1876,1015887),(1877,119856432029789),(1885,133605092688055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c4bf8e530361 0x2b449c8e848537 0x1141b782891a9e 0x32f401f8258815b) (w 0x91448c4259846e 0x29741b78259093a 0x91600a8045015a 0x2dcc12cc3590361)) (q (w 0x1fb46bb828b0582 0x2b46a782451162 0x8dc52e804506de 0x2b475d8cdd002a) (w 0x32414d82f2848b 0x3144742835906ae 0x540568d4f048a 0xeb2056c04506de))) (q (q (w 0x17c11f841b08ee 0xd641ab8e868193 0x129412e80c903ca 0x91406488de848b) (w 0x1141b6823714ba 0x91611780ad002a 0x1bbc69283590f75 0x216c6e385d90596)) (q (w 0x1c4c0e3833b007e 0xb2c12c81e484bb 0x71c6e380c90a92 0x8bc252836d0e26) (w 0x91411784a504ba 0x5411b8045015a 0x2cdc49c87ae8193 0x21643f8803f1c26)))) (q (q (q (w 0x8bc1228d4f0192 0x326022836f046e 0xb040d8859102b1 0x79642780cf1aee) (w 0x358c6d9892d1cc1 0x127402f823f048b 0x35dc1608dd702b2 0x71c0f2803f019e)) (q (w 0x11405680c90e26 0x287a0f2c237002a 0xa2c1608ca706b2 0x8dc0f287f11aee) (w 0x1c4c0e3836f1a9e 0x3aec00a80450192 0x3044aa40c98192 0x9120f2c7990f76))) (q (q (w 0x1f32122c6f90182 0xd6454f87c9125a 0x5c40f2803f048a 0xdbc6a7815b02ea) (w 0x8dc52e80c9008a 0x79611784a5002a 0x1ebc3e880c11779 0x353c0ad817502e2)) (q (w 0x1141b78a5d03ca 0x30611780c9002a 0x152416582591cbd 0x1c4c0e38dc71272) (w 0x1141b780c11a9e 0x329a060c0c9002a 0x3984692803f125a 0x17c11f8d631b66))))) (q (q (q (q (w 0xb046eb8159093a 0x1c4c0e380cf1aee 0x11405680c11d76 0x52022c237002a) (w 0x2e42022c0451bd2 0xfc3a489a91a7e 0xbdc11b80150496 0xc3c18883750616)) (q (w 0x2dfc17b875d008a 0x246a056c0450622 0x32f42b3805f16ba 0x30601f885510a2) (w 0x3a144918cf31691 0x174c22a80951742 0x38f448585d90c56 0x2dfc117837505ee))) (q (q (w 0x32f415480450622 0x98c0d980c10082 0x326c299821704ca 0x2dfc1b982a913c2) (w 0x11417b8311045e 0x1432064c015046e 0x2540458dcd1cbe 0x18ac2e9844d08aa)) (q (w 0x2dfc71e890b0bb2 0x6cc06080c900b6 0x14cc10b826304ca 0x2b41548c9b13c2) (w 0x8dc00a822f16fe 0xc441ba837305ee 0x3202056c04506d2 0x1d043d680c18ace)))) (q (q (q (w 0x12cc4758e7311de 0x20a064c75d1222 0x349465e8159806a 0x7c064803f1352) (w 0xc2c17b8237019e 0xc3c188837506e6 0x257a00fc0ad008a 0xaa406785d308de)) (q (w 0x7c064c4530e1a 0x7e0228311015a 0x33746a8805f11bd 0x329c1ba8373002a) (w 0x7c022830f0616 0x397c6848900803f 0x2141d0813b0bb2 0xbd45bf8091011a))) (q (q (w 0xbdc15480c91382 0x8ec1b4831106ea 0x98c6af82170a6e 0x7c47c8373039a) (w 0x2b6022830f002a 0x234c42c85b51199 0x7f410b80ad11b6 0x23e413185271abe)) (q (w 0x8dc00a801f039a 0x56022830f06e6 0x26da00fcd410835 0x219c5b240458312) (w 0xadc5b240ad900a 0x56e02d8ae88193 0x238c49689f71885 0x2444395856711c2)))))) (q (q (q (q (q (w 0x2020f2c98f1506 0x138c59f41f583ea 0x8de27084dd0866 0x8fe04d818f01d1) (w 0x12742528495045d 0x9660678bb4848b 0x3a212ec18f0275 0x369a144c0ed1432)) (q (w 0x6742e5429b893a 0x33bc132429d8336 0xace21d89e2854f 0xb4e04980950bad) (w 0xb963f585110fbd 0x1ca2175c46909fd 0x179c2f28ad907de 0x2c0c4938483138a))) (q (q (w 0xbc61fe8ba885df 0x27c2179c0cf1865 0x1144529430b8d7a 0x1efc3b08846861f) (w 0x10cc38d435f8fbe 0xdde202888886eb 0x2b21d6c9151661 0x46c59740ad8b3e)) (q (w 0xfae255879c8783 0x255a1fec0cd01a9 0x317446e440588aa 0x11362cf85888887) (w 0x233c44185111149 0x72e0e5889c88d3 0x133a23bc3010f51 0x1e32240c15d020a)))) (q (q (q (w 0xc7c53e44f18092 0x1bac3a885890a22 0x36ec48589110e42 0x142e0ae859f007e) (w 0x143600b82870105 0x15be44f898d0fd9 0x35c226cc30109b1 0x13d60ae803f09ea)) (q (w 0x16461c2838709fd 0x5740de867904ad 0x14c420082ea8b5b 0xf4c28542eb9716) (w 0xd1407f84f48a17 0x120421985028b7f 0x2c342ec83fd0fbe 0xfc58189c51c4e))) (q (q (w 0x142c2b7450382ba 0x140c1fe8b7d0a17 0x57401f8b03138a 0x2caa281c96909c6) (w 0x140c175859108a6 0x15be4c385b68a07 0x35ba300ccb10fd9 0x42c0b145038a06)) (q (w 0x19d60c880c70c5f 0x1afc2e986571c61 0xf5c219842d1366 0x2d0c24085d90bca) (w 0x21f44e283431d4e 0x20bc0828b0309ea 0x1fec440887b0fbe 0x13fc1f6887510ba))))) (q (q (q (q (w 0x11b42628675002a 0x140c24e85010b22 0x13fe0ae84e3007e 0x108c4e2850b1191) (w 0x13fc0ae803f1606 0x164423684c50cea 0x25a427185030a02 0x2a34392816289ff)) (q (w 0x27144b4815d018e 0x21f2285c15d1606 0xbfc1bc826b03ca 0xcec1a182ef05ee) (w 0x1fec42e803f09ea 0x21e4417815d020a 0x55a0f2c8810fbe 0xf5420582ef0ce2))) (q (q (w 0x16dc5a1833f0686 0x21a4460883d020a 0x1fb446988af100e 0x27144c381e50846) (w 0xfc485862b1606 0x644285896902ba 0x127401f84c5002a 0x164427f82eb02ba)) (q (w 0x140c23684e30a02 0x32fc56041e59ade 0x151454942eb82ba 0x3aa177c5430352) (w 0x5b2262c09b0186 0x1f443f8884101f6 0x1f7a27ac15d0f5e 0x16b227fc7bf16da)))) (q (q (q (w 0x6f43b9450380aa 0xaac39f450b8f06 0x16de2198a248a8b 0x87a338c4ad0ec5) (w 0xf4c5be4675806a 0x21ec71385868cf3 0x44459446959106 0x57433c84108d7b)) (q (w 0x2b841a986bc8cf3 0x196a0f2c50103ca 0x6f441e4501862e 0x140c3f6465b9182) (w 0x4ea281c8c1107a 0x12b449246dd81be 0x1b960ae86e48ddf 0x220200ac15d0029))) (q (q (w 0x28bc5e946f599ae 0x57448046f7864a 0x5460ae81508df3 0x12120aac15d02a9) (w 0x574292448582ba 0x54e0ae81528a4b 0x13420abc15d02ad 0x57426744d182ba)) (q (w 0x13360ae84cc899f 0x122a244c15d0911 0x574243448b82ba 0x134e0ae84d2890f) (w 0x243a208c15d0821 0x57456046fb82ba 0x1c360ae8abe8e17 0x1a4a388c15d15bd))))))) (q (q (q (q (q (q (w 0x574551469382ba 0x1c7e0ae89268e27 0x263a309c15d0c25 0x574581472582ba) (w 0x1d0e0ae890a8e5b 0x11223a4c15d1639 0x574194444982ba 0x1d2e0ae8b4a8653)) (q (w 0x293a3b8c15d15a9 0x57400047d782ba 0x1fd60ae8bd68003 0x299a40ac15d18f1) (w 0x5742c6481982ba 0x206e0ae8bfc8b1b 0x2ec2373c15d0dcd 0x574496481d82ba))) (q (q (w 0x5b60ae816c903f 0x366a410c15d1619 0x5742c7482382ba 0x209e0ae8dba8b1f) (w 0x160a2dac15d0b69 0x57440b458382ba 0x1cd60ae8734902f 0x28ca414c15d1489)) (q (w 0x57423f484982ba 0x22260ae8acc88ff 0x1a7a445c15d1c11 0x57473e469f82ba) (w 0x22f60ae8e1a9153 0x1d72261c15d0985 0x5744bb475d82ba 0x239e0ae890891c3)))) (q (q (q (w 0x30d210ec15d0439 0x5740db48e982ba 0x23c60ae896a836f 0x120a47cc15d18ed) (w 0x57449a448382ba 0x24260ae8b049203 0x18fa485c15d12f9 0x5744b6463f82ba)) (q (w 0x243e0ae8b00921b 0x1d0a0aec15d046d 0x1bac3a142379c0e 0x244e36f84889223) (w 0xdde6d183770fb1 0x122a48ac99f0915 0x2b0c6d64919872a 0x1240aa491b82a2))) (q (q (w 0x249e07c81529243 0x24b6023894902a9 0x282a498c45b1415 0x1144571446388c6) (w 0x24e63998a8c926b 0x2f244a1cb4f10fd 0x1eb40bf8789011a 0x2fc3d64945817e)) (q (w 0x25164a287cf02f6 0x1e455882871bc9 0x1e606e80df0146 0x38b206fc3151bc9) (w 0xc5c06f49498836 0xd5c4fe8de481bf 0x254e01a80df06f2 0x11b41c683bf1291))))) (q (q (q (q (w 0x28c1ab8d19139e 0xa1c03b88d11bca 0xd401b80df12a6 0x382a4a4c7cf116a) (w 0xd641ab8de5050e 0x1f3c4a480790276 0x2526315874280f3 0x2284082895382ae)) (q (w 0x20c09c809109b6 0xd5c01f8de5002e 0x2ac173837910ae 0x2f7a4aac0df0082) (w 0x1cc1438de50146 0x1b74558495592aa 0x1e44aa803506b2 0x1eb43c487cf011a))) (q (q (w 0x1fbc0ba817702e2 0x4ea03cc16b128a 0xd41ac8ab11c1a 0x14346f246dd850a) (w 0x3a824a2c6dd0146 0x2514074813b002e 0x37924a2c6dd01be 0x28c09981d983b2)) (q (w 0x2f9c6f2495581be 0x2554074801700ee 0x1f3c36e80df128a 0x1fbc0bb81710f12) (w 0x1b7603c816b02c6 0x4ac1bc807701d1 0x1064716412b825e 0xde40a2807517ee)))) (q (q (q (w 0x5c00c8de506ae 0x234445a80e901da 0x28c0ec494581be 0x37c0958945025a) (w 0x1fc02089528257 0x39c24a88910176 0xc4441f80950106 0xa1401a8ab11922)) (q (w 0x379203fc0f50256 0x1fc3e7412b9c3a 0x5ac0bb81710f12 0x250a03fc6dd00f2) (w 0x1f3c0be878900ba 0x1fc3f781670216 0x1fe03c816b0dba 0x5ec3f7862f0f9d))) (q (q (w 0x1e403f87ad02ea 0x1b6c42b407982d6 0x1a8c60e407f807e 0x7664d7872c825b) (w 0x58a188c2090651 0x12cc292462f8316 0x1b761df8aac8d47 0x51c6e7827311c9)) (q (w 0x251621d86e491cb 0xc9a4aac43b09a5 0xb8a4abc2310456 0x11c0a9496b8526) (w 0x25de21d84ce92db 0x212a4bec43b0915 0x1c920dbc1b71236 0x2c4243491b8e72)))))) (q (q (q (q (q (w 0x13b42df497f8956 0xf6c68582108b7f 0x263e10b8d32931b 0x1d2a4cfc6df0915) (w 0x276c39649a98176 0x162a4e0c43b137b 0x55a4e9c199033a 0x3ec0b649db80aa)) (q (w 0x277e548874882db 0xcd24f0c4e90a49 0x85455449e386a6 0x279e390874893cb) (w 0x1b662cf8ddd0db1 0x14ca4f4c1d304c5 0x17434749eb8d1e 0x106c1ef8c4e93db))) (q (q (w 0xe8c55649ef8832 0x27d61c786e693e3 0x277a4fbc4eb09a1 0x2dc32249df87a6) (w 0xcc24fec15302aa 0xf4c26949ff843e 0x20bc41d8a038876 0x280c3f74a179066)) (q (w 0x280e3ef87e30fd6 0x286601f86db1055 0x1f6250fc1770fb1 0xa45054a2582aa) (w 0x222c40d8b4308b2 0x18ac0a980090dd6 0xedc07c874b0e86 0xfbc1ec40f98e16)))) (q (q (q (w 0x127c25186be87b3 0x206e07f89f687df 0xe54489c9130e85 0x282e2ed882093ef) (w 0x28be215842f1365 0x106420d83bf17ed 0x291629488c09467 0x1214527c6df0e85)) (q (w 0x279e4f3858a94bb 0x28042448e050fc5 0x1fbc03c8bec94cb 0x41442a4a67907e) (w 0x2cb43094a69913e 0x2a462ed85c6950b 0x1e2a54dc2930651 0x1d82551c7690602))) (q (q (w 0x266c59849899312 0x1614433499b8912 0x1102552c37d0702 0x2aa6244848b08b2) (w 0x2ade05d89cb1121 0x1ba255dc3b30735 0x1d1c1f44abf86ca 0x63c67c4ac1823a)) (q (w 0x9940f3893c9587 0x2adc4614acd8436 0x3b41e38a8695ab 0x44409d43c781d2) (w 0x2b7e0ca8082950f 0x245605d891517d9 0x5ec6918c8b0f61 0x1c92574c7d302d6))))) (q (q (q (q (w 0x5d43d34a4d949a 0x129c3b44aed8fd2 0x1c2c600848695df 0x25f257dc725133a) (w 0x76453e497d872a 0x2c061d3822e83b3 0x2f62581c21b0b2d 0x25244ac4b0588b2)) (q (w 0x1ce413a8a22961b 0x9d63a487250e62 0x2b4a23fc4e908fd 0x6fc0ae4b1d8796) (w 0x51c55f895282bb 0x2cae05a848892a7 0xdbc3804b2d894e 0x18465082d10db6))) (q (q (w 0x25cc0468166966f 0x63465e4b3f80c2 0x1ba401f8b37167e 0xb4451a8dd4966f) (w 0x330251ac6e9166e 0xfc40886db031a 0x1ba451a836305a2 0x20463748015164e)) (q (w 0x51c51ac0150579 0x262438848119022 0x2cde0c68bee9313 0x58a5a0c4a50a49) (w 0x2c5c2994b498312 0xde258bcc53089e 0x2d2e0ca8287062e 0x249a49fc363127d)))) (q (q (q (w 0x10944084927807e 0xbc620082f0969b 0x2402200c36711e1 0xfc48748f1828e) (w 0x243e1b3892c9203 0x27f2496c37f1261 0x11ec532436586ca 0x27f61bf8e329263)) (q (w 0x3e21b3c36715e5 0xd8c2d640f9807e 0x24e606789388b5b 0x140a532c21b18fd) (w 0x1ae411745039b9e 0xccc35884da95e7 0x108c218805896bb 0x106c1c7848a80b3))) (q (q (w 0x2dae25288cc96c7 0x2ec48c4b6d91f2 0x2fb44a884889233 0x1bfc37986510dae) (w 0x29461a18a5096e3 0x13dc259817b1219 0x134c2e18d52921b 0x2df62ec871e96e7)) (q (w 0x1fca5c0c43b0e35 0x12c3c344f189e2 0x2e3e62d870a9717 0x2d1a351c6a30fe1) (w 0x305c3f84b478b62 0x2e463c887e30fe6 0x2e563d080af1065 0x3bc07681950039)))))))) (q (q (q (q (q (q (q (w 0x1e840ba82ea9737 0xc0438f42eb8fc6 0x21cc0828846973b 0x85c4f44ba18fbe) (w 0x29a42118ba0842f 0x114c15585d693d3 0x1c7c47685fc9763 0x1fc2476c72511ee)) (q (w 0x3e25dac7e91afe 0x25e43a140f989d6 0x546474bb99152 0x2f06061823e977b) (w 0x220a262c8fd0989 0x15443e4bd789d2 0x30c04c4bdf8fda 0x2f5e5eb887297cf))) (q (q (w 0x24aa5f7c3950909 0x12be25784b50606 0x12b425880c9161d 0x12d6731887c8193) (w 0x24ae41c80bb0fd1 0x121c41c80b50f4d 0x33ac4954bf997de 0x24ae243848518be)) (q (w 0x20f441c8c431081 0x12144958b5097f7 0x2d4670b85249257 0x9f613e8281192d) (w 0x22419581ef01d1 0x304c5a54bfd811e 0x1c3435e87ee982f 0x1fc41bc8d0f05ee)))) (q (q (q (w 0x9f4374816b1cbe 0x397a13ecc170fe6 0x69c13e46e986a6 0xde41aa831884fb) (w 0x1ba413e816b002a 0x325213ece5f0506 0x325a1aac379062a 0x305c1aa834f06a2)) (q (w 0x9f60b5827d0506 0x14421aac09b150d 0x14a459e46e99222 0x82434f4911872a) (w 0x30c67088832982f 0x227444289111135 0x2dbc4de48859146 0x153a488c43b128a))) (q (q (w 0x543dc472f8e5e 0x6346974b6f8602 0x2dbc3c74c33830e 0x30d62038a3a96df) (w 0x310e0f181db0aa1 0x1252627c53105a5 0x256a25cc4450972 0x2cc6364445888a)) (q (w 0x214c29488508167 0x316e676883a92b7 0xe3262ec209127d 0x118a5e8cbd10dba) (w 0x1b3c20843bb8776 0x84e337821288c7 0x30524a4c94902a5 0x6cc5424c778556))))) (q (q (q (q (w 0x32061a78e2498f3 0x1a7a620c34f1881 0xd2a642c58f0f3e 0x1afc35684390902) (w 0x169c17f8de10cb2 0x282c2fe8231056e 0x37743a085db1af6 0x1a82647c7430dd6)) (q (w 0xf141c646a18bb6 0x2e945d543c59872 0x42c5254c398896 0x10ec08284d29497) (w 0x246e48d85ca9923 0x172c2e3843b1485 0x22cc6ac88869487 0x221e2a0853b112e))) (q (q (w 0x1df43c58b810f19 0x2ed65088bb49703 0x235c46c835d1195 0x11c3f6435d9186) (w 0x9242ca4ca18f0e 0xf844cb4cb197ea 0x32fe0468a7a87c3 0x116c21f4cc18122)) (q (w 0x2b9c37584d309a2 0x10fe408888b0e86 0xdc2573c33b1af5 0x137465d43718836) (w 0xe8406a4cc589c6 0xe3c020891481ab 0x115455582c28743 0x271c2404cd585a6)))) (q (q (q (w 0x1eec31787b318be 0x112464084a50f1e 0x543dc85151976 0x33543e182d30fa2) (w 0x114c3e080910866 0x112604b85d10bb2 0x32ec2528ea51041 0x1c9447b87d30fa2)) (q (w 0x1eec01f85d90f9a 0x11143e08cd50556 0x175c15185cf0be6 0x7dc6a244498892) (w 0x7e42be44818abe 0x129424141f98792 0x2ea465d43c98ace 0x379c65c478f89c6))) (q (q (w 0x2eb43dd82090f6e 0x167c3c78a7d0676 0x1d243908ddd0ea2 0x2b4c2c383cb03fa) (w 0x149c2cf87490e42 0x32e402f83708f1f 0x15441c781bd0f6e 0x149c3928a83167a)) (q (w 0x1f442b380150f72 0x1e3c3e585310f92 0x1f4c21184490f7e 0x1b6c0c58d6c86e3) (w 0x112601f87bb002a 0xdc43c7c4231021 0x16cc41043718f9a 0x2a7c65d87b3191e)))))) (q (q (q (q (q (w 0x112431787b90fa6 0x2543e187cd002a 0x1ef43da87c508a2 0x30c1b887cf0fa2) (w 0x12c411780c3048a 0x11263e884a515f2 0x35b23dbc4331379 0x1eec00a86db1866)) (q (w 0x1f064088407007e 0x282a3e4cb010835 0x4746fb49c78b66 0x1eec65c8b4b08ce) (w 0x182c111833b0686 0x13bc58a8c1f1bc2 0x17ec2b889c71976 0x2dbc17d87410ea2))) (q (q (w 0x2a7c3e6870d1bba 0x1f0400a87b90fa6 0x1f441b887cf0892 0x88e3de87b50f8a) (w 0x37b21b8cc4d0b2d 0x82432f893f10e2 0x21c42d6852c8893 0x9c430e81a30cba)) (q (w 0x8246e8844904de 0x1ed6063862e8893 0x272a3e0c2831475 0x23c24d47c580c2) (w 0x155e2e785d30aae 0x33c22e7cda11045 0x208e0bd84a7016a 0x31254fc1871995)))) (q (q (q (w 0x310429a40c580b6 0x86c5208c8d054e 0xfc3c78854854f 0x63461a88108f1f) (w 0x28d400a878f0db6 0x6640ce85868f1f 0x2dbe6f9870a9603 0x2afc0c68b4d0f11)) (q (w 0x1fe00a883f00fe 0x30ce02e818d02c9 0x45c0b4805d1c59 0x30d6468808f19b2) (w 0x1fc37d888915a9 0x9cc0238015107e 0x235a56ac07911a2 0x2b546b24c4d8602))) (q (q (w 0x1fbc412878900c6 0x9143ae4ad5986a 0x73c46b85370902 0xbdc06f8317172e) (w 0x4aa06fc01500fe 0x37e0ca80df0cc2 0x1a4a095c2f70d25 0x1eb462680af00fe)) (q (w 0x25c0448ad501be 0x20fc049808f053e 0x30d43f7828b002a 0x2b5625288f881bf) (w 0x30d6328807f0c25 0x7ea0b7c16f12d9 0x7ee5e3836906da 0x25412289090985))))) (q (q (q (q (w 0x15e40ea81fb0666 0x2ac43f89cb1186 0x54402080551122 0x1e446881530d72) (w 0x22cc435816f0f12 0x5441f882500fe 0x5be61a88d701be 0x5bc3e781110e11)) (q (w 0x1144559416f81be 0x224405580f111fa 0x1fc45a8a6702aa 0x230a0eac079028e) (w 0x6f443f889117d6 0x1bcc12b842315aa 0x75432686471322 0x5c040873f0082))) (q (q (w 0x10c407d87891142 0xdbc1b4836d03fa 0xce446887cf178e 0x236403c87090666) (w 0x209403f816f01ea 0x235c06f8015107e 0x1fbc0c589b682df 0x2bc37d416f82de)) (q (w 0x1eb400a883f00fe 0x68c100861483ab 0x1adc4d98253000e 0xad42b980db05c2) (w 0x118421684290b72 0x120c33d863d0d16 0x184c3858693173a 0x202446b84b30602)))) (q (q (q (w 0x20fc03f88b310d6 0x20940b787ad002a 0x22440c6875e800f 0x1c2c2188cad0f12) (w 0x1c46841fb80fe 0x1d7c0c68cd8800f 0x1fbc00380b51122 0x1eb400a883f03aa)) (q (w 0x243a003c8d102de 0x1e400341d584e6 0x80627b88d8800f 0x8043e7810d0c2d) (w 0x5bc020807903f6 0x1d2a086c00711a2 0x5b43e7835311ea 0x37c03f86130ca2))) (q (q (w 0x1e400a883f015e 0x5bc3d6810d0fde 0x3d43a5416d9142 0x1a3c39f41fb80fe) (w 0x10406f816d03f6 0x21fc00a883f015e 0x4343f7805500f2 0x5bc3d68825000e)) (q (w 0x12c422f8994800f 0x10fc274859f0c12 0x234446c8b6f13a2 0x230c36981bd11ae) (w 0x2ec55b80030c46 0x26bc0208009009a 0x2c343a5888b1506 0x202403c87250e5a))))))) (q (q (q (q (q (q (w 0x20fc03f88b310d6 0x2094082887f002a 0x228400388570fde 0x2c1c25288d681bf) (w 0xe3c588410d80fe 0x2d41808b2d05c2 0x228408688d882db 0xedc582410d80f2)) (q (w 0x1b942c682070412 0x13ac2d6870b1116 0x60c47f87cf1186 0x31c020816301ea) (w 0x1fc459818b1612 0x21fc03c8015107e 0x7ee25988d682df 0x1fc0fd8b0711b1))) (q (q (w 0x22440b787ad00f2 0x209406f810d1142 0x37e5a7800710ae 0x129444880c31281) (w 0x232a086c8d7093a 0x14b45d48dd107ca 0x10b42718de30e0a 0x21ac2a5810d0e16)) (q (w 0x1c8403c807f1166 0x2a5a086c8d1104e 0x16b439a804d00a2 0xd74104826f04e2) (w 0x230c29a86431196 0x65464587ef021a 0x21ac40484310f12 0x21fc00a883f1166)))) (q (q (q (w 0x209c39880df169e 0x209446888d910ae 0x9401940df800e 0x7fc129869f046a) (w 0x258c31985b90c4a 0x181c2188b6f0906 0x13dc27985e70c06 0x308450784b30602)) (q (w 0x264447b80df0f5a 0x236441387250e62 0x215c03c88d111ae 0x202400a883f000e) (w 0x209403f88b310d6 0xe542528488800f 0xef42fc8b5a8067 0xc04170407983c6))) (q (q (w 0x8c018898c81bf 0x4a419384d10452 0x8e3208987138a 0x321a018c4ab1655) (w 0x56a086c00714da 0x244c3d687ef0156 0x2244252816d0d82 0x23444e888c3074e)) (q (w 0x106c0d9838f0ab2 0x25ec003805f04ce 0x1fc3928a83133a 0x235c00a883f021a) (w 0x1582003ccdb1286 0x32aa03fc1f303ce 0x1b54554410d80c2 0x48c0908bd28253))))) (q (q (q (q (w 0x5b62278adc8247 0x1b620b7c3451af5 0x13244de41e78bb6 0x176c1498d7b117a) (w 0x139427389b283f7 0x8a610487348403 0x8d63ce84230f55 0xd76227811314f6)) (q (w 0x1c84149828d0891 0x184c3a482290cf6 0x11266298006887f 0xa4c54d8b351379) (w 0x149c3218cd28993 0x156639287390b8e 0x540b58e5b17a9 0xb3408989ce8af3))) (q (q (w 0x179e0b085f0859b 0xd5c2f342cd859a 0xd743d442cd859a 0x13ec3d585ef043a) (w 0x36342ec82cd09c6 0xb360b587b1002a 0x113c1aec51b1745 0x11444af451b8f4a)) (q (w 0x2ac09545e7811e 0x11440508ba3059e 0x334a050c4fd0f4a 0x179c050412b8dba) (w 0x1c27d87990526 0x1edc58f40a18f2e 0x28408a83330516 0x176c10e87a90256)))) (q (q (q (w 0x1ec46c6851b000e 0x138c00a87af0f56 0x28627e87a5174a 0x1562095c5230e19) (w 0x1ab41a5831b0526 0x20843d482310cb2 0x1e8c3c9821d1af6 0x176c00a8797023e)) (q (w 0xbfc1bc82830a42 0x1ec46c6812b05ee 0x543cb816b0f56 0x1ebc0508161000e) (w 0x286157816b059a 0x5841a5c4fd06b9 0x1a1aec7a5089e 0xde417b835d0256))) (q (q (w 0x2843d78579050e 0x1e443d880151b1a 0x286166816b1996 0xcec227834b02d9) (w 0x172407a8c0082db 0x176c14988bd1af6 0x18b439c816d000e 0x1e643d786130e4a)) (q (w 0xb34050833b06a6 0x546c687970f4a 0x3a12050c16b0f62 0x2860b580a114e6) (w 0x5ac0508a731cbd 0x59c02e82348143 0x5b60b58e5f019a 0x163c16e82b70c39)))))) (q (q (q (q (q (w 0x8941038a970cae 0x36c444485ad04e2 0x2ac05b8ae30f4e 0x1e8c3cd879312a6) (w 0xf2c48b86130d16 0x1d0c21986eb09a2 0x546c687970dca 0x2843d0810502d6)) (q (w 0x1eac3c884230f3a 0xb360b5816d1996 0x22f41a5c56f000d 0x159c2c0435d820a) (w 0x19fc3d388ed04ee 0x7a44a78655195e 0x1e8c3c981d703ee 0xbdc3ca8ddd0e56))) (q (q (w 0x9dc57b8d8e84ef 0xbdc4f9812b000e 0xcec1a1833f06f2 0x13a4372843306ba) (w 0x1e5414187ab0f62 0x1e44082831b00d6 0x2843d0872d1996 0x36343cb816d0f5e)) (q (w 0xb3213bc16b002a 0x220213bc2770a42 0x1df2166c78b0092 0x7563f1889f03aa) (w 0xd763f881770f15 0x20f228dca7b199d 0x142a2acc7ab016a 0x8ba2b7c65b0862)))) (q (q (q (w 0xe3c59245798876 0x175e2eb80068b03 0x1c2a2c0c5810aa9 0x1274479835d09d6) (w 0xf2c2038811092a 0x2ec4003852913ce 0x7f410d88cd0a66 0x45c46284071022)) (q (w 0x4443e8808d012a 0x179e47f811d1146 0x542f8c0411875 0x3d43a1862b02a6) (w 0x45c3f884071022 0x5c43e845f98a96 0x45c3f885f90c07 0x26a442045f98222))) (q (q (w 0x231447f89ab1126 0x4443f886030bf2 0x3d40468093022e 0x1fc22fcc4071022) (w 0x2044020806102aa 0x2f0c19a4607880e 0x98a319c5f90c2f 0x296445c85f91892)) (q (w 0x2acc3a6870a8c7b 0x3bc0b5849d11fa 0x2bc44987af17fa 0x101c40888b90176) (w 0x1eba077c089012e 0x181c0b5817301d2 0x3bc17186910c56 0xce4145808f0112))))) (q (q (q (q (w 0x7bc2038811175a 0x17c3c580610fe2 0x29642fc81eb0366 0x18cc31e81c71082) (w 0x5ce141878a81df 0x32920e3c46f1711 0x2a320f7cc470502 0x23c159889301de)) (q (w 0x2d1400388c5012e 0xace14587250e72 0x233415983e91145 0x236a159c0ef012e) (w 0x224c18784e30c1e 0x2b340208411072a 0xf2c2ce8247194e 0xacc2cd8af11606))) (q (q (w 0x1d0c6ee86cf0ea2 0x14d407788c51102 0x2eb419d829f168a 0x5a2159c3390f1e) (w 0x86c30b430f80b6 0x166c0f782b28b37 0x7be10d80ef1102 0x1d0c315817102a5)) (q (w 0x3d402081110fa2 0x28d40f781170fe2 0x21020f7c1ef022e 0x1e2a2cdcabf002a) (w 0x166e2cd805b169a 0x16c3c580611a8d 0x181e5a280068bf3 0x1c0230bcccd000d)))) (q (q (q (w 0x124424d85d3038e 0x234a0e3c2ab08a6 0xcec46688db0db2 0x2e2459444918bb2) (w 0xaac16985d10ece 0x245438486028c67 0xcb424885d30866 0x54420838f01de)) (q (w 0x180c3a544919126 0x124459486bd01ea 0xaac3f888930176 0x2ec2248c0151082) (w 0x10424883a70a66 0x237c2fc859b03de 0x180c07a87088923 0x210405d86fb12a6))) (q (q (w 0x224c15587f1002a 0x166c0208491038e 0xc340d841c78bf2 0x1ebc15282ed0626) (w 0x22e405d80b11082 0x27d420a40b18156 0x2f9c21985cb05b6 0x1ce4294829f013a)) (q (w 0x180c1b2409d8e4a 0x15a404d86bf0fa2 0x10cc22e88d30132 0x153c16d85cb0b8e) (w 0x21b4020838f0aaa 0x1ebc055880b116e 0x21042f38415015e 0x1c9439c8a8304b2))))))))) (q (q (q (q (q (q (q (q (w 0xfcc1e587430c56 0x279c3a487210b0e 0x23142cd80070a52 0x8540588893152a) (w 0x14dc12f85f90fe2 0x7f40f788cd038e 0x1f42176c8df01de 0x13844518baf0a02)) (q (w 0x2740d882ed012e 0x1d0c4f3862b0796 0x231405785290f5e 0x9642f38a951082) (w 0x22e402080b11126 0x17e43f8859b119a 0x97c12d821503fa 0x237c02f878b01de))) (q (q (w 0x7bc0e38537000e 0x1fc41ae86fa813b 0x71e20985628163 0x237c02f809d0161) (w 0x276020859b0bf2 0x1342058c2450a49 0x7dc07941ef8816 0x25220fcc1f90afa)) (q (w 0x65c346425980aa 0x2322176c1990336 0x176c40e430d94de 0xa4c1278a848627) (w 0x3662248c3631536 0x21f2025c50b0096 0x113c00345699716 0xa861508006889f)))) (q (q (q (w 0x1a151c2a3000d 0x1744003459b8bda 0x174e2e980068ba3 0x17ba298c531000d) (w 0xaac00345e78b7a 0x14de2de85368557 0x1a22ac455000d 0x16f4156445388a6)) (q (w 0xaa61548006855b 0x14d22f6ca81000d 0x2aac00345358b7a 0xb0e16180068bdf) (w 0x1a2fccb33000d 0x2c84003460391f6 0x190646e80068c7b 0x1a326c753000d))) (q (q (w 0x58400346559626 0x19665aa800682c3 0x1a33fc6e3000d 0x326c003468d9652) (w 0x1b762de8ce08d5b 0x1a28ac515000d 0x16f46b045e98bd2 0x1d4e2de8d688dc7)) (q (w 0x1a3b3c5bd1ac5 0x36dc0034789954e 0x1e9656580068f2b 0x1d723d6ca37000d) (w 0x16f4473475d8b7a 0x17362e680068f6f 0x1a3e7c5bd1445 0x79400342d385a6))))) (q (q (q (q (w 0x1af635e800683cb 0x1a3f7c937000d 0xff400344438886 0x16fe2df800687fb) (w 0x1bd22a2c545000d 0x101400346f58b7a 0x20264e48006880b 0x372a412c5bd1405)) (q (w 0x2c5c003483f8b7a 0x21ae4dc800690af 0x1a13ac5bd04e9 0x3204003487f9762) (w 0x224e62080069123 0x1a450cc4f000d 0xf1400345578aae 0x16f62de8886878b))) (q (q (w 0x1a06ac0d5000d 0x1114003488798ee 0x12e625c8006888b 0x1a459ccd5000d) (w 0x18cc00348b5930a 0x18ce1e98b72800f 0x359c68a8535110d 0x86c08b8c2b13ca)) (q (w 0x232e06689be9187 0x232c7468a5f1475 0x1e3c27686e89197 0x232e08b88ca8dd3) (w 0x11c409882c90151 0x114c24a809901c6 0x3343af82ab0d1a 0xd142c1832681c7)))) (q (q (q (w 0x2a82098c0ff09da 0x21ec238c7490a52 0x161a2c1c81110f2 0x1d2439089df1b3e) (w 0x235e25288a291a3 0x214246cc78f0001 0x26f246ec8530dce 0x18b414886e10576)) (q (w 0x159c69542918c26 0x23b6149869291cf 0x23d63e581710fd5 0x174a47dc2930621) (w 0x14c0ab490f96fa 0x245e07f8944922b 0x1f6249bc4e30e15 0x5ec4844943964e))) (q (q (w 0xaf659382bc929f 0x258e15e849d0e15 0x1ee44b184f71085 0x1e5c08b87b492c7) (w 0x258c0b8817b0fb2 0x7f44f349638f72 0x26361c28a3c930b 0x210c0b7c4f702dd)) (q (w 0x1ee44b1882b1082 0xf044194963857a 0x251441587d90676 0x5ac0b881231af6) (w 0x127448484f702de 0x210c6ee87510f72 0x21044b1822f057a 0x258e52780108247)))))) (q (q (q (q (q (w 0x10cc4e384e31a01 0x35d438d883d0bf6 0x21040e888430516 0x37743a08123093a) (w 0x26e650c87250e72 0x210a4e4c02912a9 0x271c2fd49f589d2 0x27d44218d751407)) (q (w 0x210450c849d107a 0x20cc50c8ddd0e82 0xcfc6a549b99372 0x35ec2fd81e30686) (w 0x1fdc41a8d750e1a 0x5d44218841093a 0x3774385874113eb 0x1f6450c849d09c6))) (q (q (w 0x1c2a511c9b91056 0x37743a0849d13ea 0x16a441e49f59432 0x1afc31283430c16) (w 0x1fdc41a83030772 0x17ec0f18751105a 0xc0e24e8ddd0e82 0x1afc35b869b1a19)) (q (w 0xc0c41e881f0ae2 0x13cc27785fb03c6 0x27d44218d750e1a 0x127441687f7106a) (w 0x37743a887411082 0x1f6450c87250e72 0x250a181c9b91056 0x16c13349b982ea)))) (q (q (q (w 0x1f62140c1c90502 0x20a4facb2702e2 0x27d43dc4a35985a 0xe2423a83c693eb) (w 0xe341df8c1a946f 0xdc09a80f308da 0x20dc0b589f500f6 0x2e0c04689ce80f7)) (q (w 0x27d40b580e9050e 0x4d40518c2c826b 0x27d40b5808100f6 0x5ac099837880f7) (w 0xd5c616408193ea 0x27d40b5808304ba 0xc0c1a5872c826b 0x1f64421816b1432))) (q (q (w 0x4e441584db1066 0x1cc1bc82e70676 0x2fc048808d026a 0x5ac07480f313ea) (w 0x204041407b80f6 0x28c616807b02d6 0x28d203dc9f500f6 0x174a040c16b062a)) (q (w 0xd404041358126 0x1ee03d89f51896 0x27d40b5809b0275 0x17ca040c9f51706) (w 0x143c239c5d308e6 0x17fc3a086d71302 0x1254602822f135a 0xbdc073831509c6))))) (q (q (q (q (w 0x2e0c1bc81451066 0x23404a81130126 0x20408587d90136 0x27d4421816b1082) (w 0x1ec0388075002e 0x5c5c189f480e3 0x42c0af408180f6 0x57e03889f502d6)) (q (w 0xde403b808d0275 0x2040b580e101ba 0x312a06ec07b13ea 0x288c07680e18486) (w 0x5ac06e815f00e2 0x3860b580e082bf 0x3845cd8a370979 0xe32070c16b106e))) (q (q (w 0x3840f284b907f6 0x2e94038801702be 0x1ec00c883713ea 0x312c1e3407181ba) (w 0x20dc0388037006a 0x1c606e89f502d6 0x28c0728c2d06f1 0xde206ec9f502d6)) (q (w 0x51401a80771896 0x1ec04080dd00e2 0x287a038c9f502d6 0x1c60388773164e) (w 0x1e5a03dc28b0ba5 0xdda038c0711372 0x279a040c0ab1282 0x11c44440dd8a5a)))) (q (q (q (w 0xb7415a861e81c3 0xb7c6fd82dc81cb 0xc5418b81b082bf 0x12444a94243878e) (w 0x1246036865e87f7 0x2d434980d712c5 0x1eec0be877481af 0x143e0b887c2897b)) (q (w 0x18740da827104a9 0x94a30fc14d0cae 0xc7c15b834d045a 0x14ac1d285c68daf) (w 0xc8c40b81ff0f87 0x188438286af0dae 0x4040a581bd0376 0xa4c1fd869305c6))) (q (q (w 0x184c316868b0cf6 0x171a357c7250e72 0xaec63086d798ea 0x188430f8705056e) (w 0x22f454d81ff040e 0x1abc05b81490622 0x1c9433d868b0e72 0x1e520a4c2930c26)) (q (w 0xb4e22482d3011e 0x287440746af906e 0x215c4d180411a36 0xe341ef83e3105e) (w 0x174c1c783bf08de 0x1f645de849b0f12 0x1eb408c808d0126 0x1fbc26d83cb01ea))))))) (q (q (q (q (q (q (w 0xefe227883700e2 0x289203dc5d900f5 0x135c3ca80ab019a 0x20dc29286ff0ca2) (w 0xefc271849d00e2 0x10460784071022 0x54c08c87d888df 0x10423785ed01ea)) (q (w 0x149437f86511466 0x138c24e8071106e 0x303c2038811077e 0x291c65f8532877f) (w 0xefc3c486af089e 0x13f45d443bf981e 0x2072237c3df0246 0x153a21bc43708c2))) (q (q (w 0xa521c9c3b90726 0x17ec158872914a2 0x35d438686870b8e 0x10dc1c984f90d6e) (w 0x1fdc41a883918b6 0xfd4091811f105a 0x23dc24e80710e16 0x26bc39287391506)) (q (w 0xa5641d88410e5a 0x2dd40f382b7060d 0x78c35b86990e2e 0x35d438685fb0772) (w 0x1274416883509de 0x1fd20f1c84107ea 0x34c26044378876 0x20ec29b8ba703c6)))) (q (q (q (w 0x20cc2fd8bd10aca 0x20dc2a58b071aea 0x1274038870b105e 0x2044420872511ee) (w 0x1e3c70741e39086 0x1c424e883308c3 0xc0c0c98c0889af 0x2f4414a43038246)) (q (w 0x131c41b840703c6 0x23f41178c0f09ae 0x2a7c26041e3906e 0xaf4091830303c6) (w 0x78c2378c0283c7 0x1c44218b071066 0x1d1214ac83d093a 0x48c14a85cf0ffa))) (q (q (w 0x5a42478c3e852b 0x1dcc2128975105e 0x42c14a824b030a 0x48c66581230606) (w 0x42c0b442bd8606 0xaf425f8975017e 0x78c1c483850246 0x48e14a83030496)) (q (w 0x78e1998089027d 0x1c3214ac2c10559 0x258c45288a30602 0xb5c4de42bd816a) (w 0x10ec4b185db0e1a 0x1e5c3d087b10f5e 0xc0e64e86a08583 0x7b21c4c43b16b1))))) (q (q (q (q (w 0x267c3a1410d821a 0x2cfc08b8a1a88df 0x109c730448f80c2 0x592213c8770f02) (w 0x12fe24781171d1a 0x34540e485370219 0xd3c02d848f084e 0x230c29b410d897e)) (q (w 0x32ac12f8bac884f 0x123c25f810d084e 0x6260c48a3a821b 0x11c212fc10d11b1) (w 0x150c35344278b3e 0x377a247cc690a8e 0x193225fc86b012e 0x150c44c84e916f6))) (q (q (w 0x37743a888b90a92 0x6bc0d681a9136a 0x5ac1e087e68983 0x26c467a8b4118be) (w 0xcec6ef85e90866 0x15242a181d916f6 0x6a44da8015106e 0x1bcc45c81af035a)) (q (w 0x1c944ce8ddd0ea2 0x1f1c1a98db48783 0x1c741e084e309ee 0x6a44da859f0e5a) (w 0xf0626081af035a 0xe2c2a1841b168d 0xe3c2478041035a 0x36cc2d681bd13a2)))) (q (q (q (w 0x165c00082ef03fa 0x2a0c1e088ad1606 0x20dc2a385430e4a 0x6bc0d681a9002a) (w 0xbbe3c788b11172 0x318c29487670b8d 0x213c41b84bf0526 0xbbc66187250e72)) (q (w 0x6a40d78015035a 0x37842b88b148783 0x1c345bd8a510bf6 0x14e445c8cf50dc6) (w 0x26d441b88631002 0x6a40d781ad1986 0x213c3eb87510e82 0x5417784bf1162))) (q (q (w 0x123c1e08c68891f 0xbfc06443c19162 0x282c3a087510bfa 0x318c3eb8567103e) (w 0x22c441b88631002 0x1b8c45c8cc3109e 0x13a400a82ef097e 0xf044568b691132)) (q (w 0x6a44da85430716 0x26c2247c1af035a 0x2da444c848f1382 0x6b4661838b0a86) (w 0x20dc14981a9035e 0x1b8c1e088ad109e 0x31a400a82ef097e 0x9cc07041a99162)))))) (q (q (q (q (q (w 0x1c944ce8b6281c3 0x20445f986fa835b 0x225446d41af880e 0xe2e0bb877c85df) (w 0x1e621e0c1910279 0x1bea247c7db02ea 0x12fe3c18177008e 0x1306683821d0fe5)) (q (w 0x6f417182931c8d 0x18ac25f840100e2 0x1006392897b0e86 0x1f643ed81bd12d5) (w 0x1c944bd84010fd2 0x12fe4e888588803 0x2124309804b134d 0x1c472b88428097))) (q (q (w 0xb063c782c1057a 0x23f21c6c1a90719 0x6a424944d78352 0x13e60d485f88927) (w 0x2e920d8c1a90361 0x6a448e44fd8352 0x150e0d4867e8a73 0xd822a3c1a917ed)) (q (w 0x6a45d143618352 0x173e0d487948a93 0x110a2f4c1a917c5 0x6a451944438352) (w 0xf1e0d483c68bf3 0xf12326c1a913dd 0x6a411e43c58352 0xa9e0d482a6847b)))) (q (q (q (w 0x2f4233fc1a91871 0x6a426246878352 0x90e0d48242898b 0x1ab20d4c1a905a5) (w 0x28c09d42d3857e 0x185419e83408d43 0x23ec14980fd102e 0x37a07ec1b50376)) (q (w 0x149c2e840df816a 0x2bfc220433d8b0e 0xe544fb846f08b2 0x1bec3a5802500a6) (w 0x3641dd80da8683 0x2f424440d987ea 0x1b942688cd10812 0x1bac36f85210842))) (q (q (w 0x27c427e40bd8e86 0x217c05d863e8777 0x110635885d28813 0x13f4353c113027d) (w 0xdfc1c083128d5f 0x1ac62528a5c8627 0x1e6c3de84f71045 0x62c0c3885f10de)) (q (w 0x1b8e1bf8abf1196 0x1ca61c0837b1459 0xc2c43683130a61 0x21944338be5074e) (w 0x2a0c390872915a6 0xe041be87250e92 0xc2e437886906c6 0xd8c1bf837b0d61))))) (q (q (q (q (w 0x204c185885f10da 0xc4e211885c8617 0x190a185c8690616 0x14c44ea43638a62) (w 0x2a0c59e886c8d63 0x1ca61c0837b0e4a 0x101c408886910ca 0x219401f87288e8b)) (q (w 0x2a92394c84510d2 0x6cc02085b3127a 0x1c842a785550822 0x1c943a48a830d9a) (w 0xc2c1c0837d06f6 0x1d1442e886910ca 0x1b8c36d437b8e52 0xdec1c0c30b05a2))) (q (q (w 0xe04422437b8e52 0x218201fc743007e 0x26fc07a811909a6 0x102431f87dd0156) (w 0x1b7c185837f06fa 0xdec4e5803f0dd6 0x17c2188776807f 0xc4c1858869007e)) (q (w 0x14c40d4403f90d2 0xfc00a882c8617 0x13c0818152807f 0x153c2db85ca8627) (w 0x1144067853886f7 0x13542a4437d9272 0x32dc61581b086ff 0x17b21c0c21b159a)))) (q (q (q (w 0x1a8c3c8440987ca 0xaf454f8d308b67 0x1c22dbc4b3173a 0x280a2dbc5b7002a) (w 0x1c409582ff0192 0x1eac2ed8a0b002a 0x16dc3d087b10f26 0xfc6ee87410ea2)) (q (w 0x35c665822e8193 0x1ebc00a80710526 0x5ac06488a310b2 0x35e259870a8193) (w 0x16de24a846d12bd 0x121a10bc1a5042d 0x3aac46a45ed925a 0x122231fcb070e16))) (q (q (w 0x139459d46a3881a 0x8ba273c03f09ce 0x1b361c783a70d82 0x1fca36dc5310a29) (w 0x13ac4b446e382ea 0x111427c47298e16 0x542222c53108a6 0x13e601f815519ce)) (q (w 0x2d9a3a2cb2509a1 0x11bc2518025001a 0x10ec4b186fb0e96 0x310c16f4767807e) (w 0x8ac1078999016e 0x170426589e70b0a 0x25ec396871d0a52 0xfc08187251506)))))))) (q (q (q (q (q (q (q (w 0x153c1d985fa8457 0x946dc45858ada 0x2b2456b84cd09a6 0xfc21d84a90942) (w 0x388c40144a18f1e 0x29323bbc197033a 0x109457747818f1e 0x8023cac78f171e)) (q (w 0x18ac21083130cae 0x1e3c01f87430e16 0x1864210839e8f37 0x1bec36780b70822) (w 0xe7e3c7803f0e86 0x2612208c03f1579 0x1e3c3468bad0a52 0x11ec2ac815c8f7b))) (q (q (w 0x1f1e3c78ac682bb 0x22bc403802111a9 0x215414987cd0fda 0xfc08c811d0226) (w 0xd1446a4021907a 0x822c7c2930b1e 0x27ac30b47dd802a 0x1126049808d0892)) (q (w 0x10422489a9111d 0x20f408c87ed01ea 0x25243c787dd002a 0x1e3c08c87ed01ea) (w 0x1f340b887ec8893 0x44c08c84490fbb 0x2344d580208893 0x21f2010c4490126)))) (q (q (q (w 0x2abc3f3c88f11fe 0x1d0c3a5862b0176 0x1f7422487ed01ea 0x5441e81190226) (w 0x306400047ef8f1e 0x23fc42b87f597be 0x2ec493888f0082 0x3d43a1874b0c56)) (q (w 0x47442a87ed011a 0x46408987dd0f9a 0x1fbc3c38015107a 0x1e3c04984491142) (w 0x2ec12c87e68fdf 0x1fbc010874b0002 0x1fb407a8015107a 0x46408987dd0892))) (q (q (w 0x23bc37c40218f1e 0x234c18084e311a6 0x5d43f644498f56 0x174c2ec84490df3) (w 0x334061808f0f56 0x115401084db0b9e 0x23c2bd85d28893 0x26c0c98ac301e6)) (q (w 0x56473047e78032 0x64c18a831708d6 0x11ae50285d282b3 0x68c1d788710cbd) (w 0xfdc17f860d0686 0x1c7c4108991135e 0xa0c00087490e5a 0xb3c1bc85d904d6))))) (q (q (q (q (w 0x23c23582af06ae 0x643f38159078e 0x138c45788070136 0xfc0c988d511a6) (w 0x1be457d41598f1e 0x1be63c787ed0176 0x5643c3817715f5 0x13ec27e86f90f56)) (q (w 0x115401084db1566 0x223c3f680bb10aa 0x5663c7844915a2 0x1f7438889071681) (w 0x136c27181590f9a 0x234c42a84550042 0x112444787ed0176 0x8449b84da82b3))) (q (q (w 0x20f42248ad108aa 0x115448747118f1e 0x223c64587ab0956 0x1eac180878f11a6) (w 0x234c0b18c8b011e 0x5ac0ac84490042 0x5441e82d10e22 0xaac5ae85d282b3)) (q (w 0x56622a802102b2 0x11263c7840d1225 0x5ac0c789890f99 0x1f343ee8988831f) (w 0x3a400c86af0957 0x23c044828b031e 0x1fb405d88d50fda 0x23c51d815b031f)))) (q (q (q (w 0xafc14a883d10aa 0x63a388c159055a 0x63e04780211692 0x5ac5f6862f0fd9) (w 0x18ac0c785690512 0xafc38880010e86 0x20f414a82ad034e 0x23c0448021002a)) (q (w 0x1e3c447815910aa 0x223c38988d2831f 0x20f414ac78f0f56 0x63e00a818f0516) (w 0x2a32179c53905e5 0x23c010818f0a72 0x152426d418f812e 0x25c010808f1566))) (q (q (w 0xe940e086208ad3 0xfc05d8b3905c6 0x5441e47118f1e 0x31640e684808e27) (w 0x1fb450487cc839b 0x205c46a8229068a 0x232442a88af100e 0x6441e347e7807e)) (q (w 0x223c56886f90f56 0x1be425587ec8df3 0x2ec26d8ab310aa 0x223c00a883d0fda) (w 0x1f9c00089bf11aa 0x5441e82ad057e 0x29ec04780890516 0x56404b8021031e)))))) (q (q (q (q (q (w 0x234a0c7c78f0ad2 0x87c5d6833b1af6 0x3512156c78f11aa 0x1ef446081590a6e) (w 0xab40d28351039e 0x8453d88c902b2 0x7240e38266855b 0x1ef446041c784fe)) (q (w 0x71e46483cb038e 0x24a42bb83650e31 0x1d0c3a48d7b0c56 0x1040d988c10a52) (w 0x98c62387cd0fba 0xcec195835304ca 0x39840eb827f038e 0xab44df89e50fda))) (q (q (w 0x138c047880711aa 0xf2c152883d14a6 0x23240c7829f09c2 0x25c0108a7b0a6e) (w 0x71e3c7803f02b2 0x146c156c18d02c5 0x2832255c097011e 0x2fb412982f702d6)) (q (w 0x12ac3f68bdf1672 0x1c94315899112f6 0x86c00087430e92 0x20f414581fd0656) (w 0x8404b83e9054a 0x2ec37d451b8f1e 0x1fb45ef87dd0aef 0x1e3c01080010956)))) (q (q (q (w 0x165c68a85348957 0x16c428d89e30956 0xa7c0ac8b971cc2 0xfa4152883d1566) (w 0x15da152c021012e 0x12ae3c787ed17be 0x223c0c781c70549 0x7443ee42a58ad2)) (q (w 0x146c608841a8a37 0x12222b4c7ed0c56 0x2ec2b4838f15a2 0xce410a825f0fda) (w 0x223c0ac80210496 0x1cfc15286df107a 0x2b44242425f854a 0x13842198415071e))) (q (q (w 0x15a636f888f0042 0x15de04889bf0e8d 0x842b483e504bd 0xd143168c9884bf) (w 0xbc446a873b0b32 0x17a41c685cb0f9a 0x215432189f10a4e 0x1354225843302b2)) (q (w 0x181446a42f18042 0x31b401685698b12 0x172c11681b50376 0x1c8439b865f142a) (w 0x1cb44de82911322 0x392c47d88170e92 0x106402082f11192 0x2154149843309aa))))) (q (q (q (q (w 0xa463c7800102b2 0x56453d85371451 0x5401084e10826 0x13f452a88d48b33) (w 0x8426d859914c2 0xf2c2b4460590aa 0x10cc14889bd09ba 0x205c3a487210c0a)) (q (w 0xa4c01088c91c96 0x1e3c000815910aa 0x2e341788a7a8523 0x215414980210522) (w 0x2ec0d6429182b2 0x1fb4228888f0866 0x1e3c0108091137e 0x2304294891a835b))) (q (q (w 0x10cc0d6883d039a 0x1a3c29b88c90122 0x23020e6c78f02b2 0xce40fe882914c2) (w 0x5441e829310aa 0xf2c1ef838d039a 0x1a3c46480970896 0x1e3c0ac80210082)) (q (w 0x1c4a0e6c0410832 0x5dc37d41ad835a 0x6b402f8787039a 0x1fb400a883d0176) (w 0x223c0488021137e 0x1d1a0d6c78f08a2 0x7360d680630d1e 0xf9400a862f02b9)))) (q (q (q (w 0x24401081cd0aee 0x1fb20aec451111e 0x1f743478aad0742 0x74441e8747166e) (w 0x2444478433002a 0xbc60d68451012e 0xbc40e68b1b02b9 0x14d20aec0910042)) (q (w 0x6b40ac86430522 0x10450a41cd82ba 0xbd439981b30c9a 0x404b844b0122) (w 0x264442a88c90f1e 0x1e3c0ae81ad0e92 0xa4452285ca85e3 0x1cdc178883d0526))) (q (q (w 0x6b421988c90e5a 0x1e3c0ac815d10aa 0x5740e6871282bb 0x1fb411488d482bb) (w 0xfc42a88af100e 0x2c2c2cc87ce835b 0x29ec0ac872d0e6e 0x7363c7802102ba)) (q (w 0x3f450a8a2b05c5 0xa4c0d681cd0f9a 0x26444bd8015107a 0x201c00087490e4a) (w 0x29ec4648159115e 0x1e3c42a802102ba 0x31e450e40fd807e 0x29ec4df80610156))))))) (q (q (q (w 0xa4c07e802102ba 0x6b63c7815910aa 0x5620e6c78f0e59 0x1eac057885511da) (w 0x5740c780990136 0x1e3c0d687ed0042 0xbc618088d28523 0x26404d87ab0522)) (q (w 0x63e0c7815d0042 0x2b9a148c2f10f55 0xa0c5fa42f58f1e 0xbd409d83790482) (w 0x138426d88d309c6 0x56417b82910322 0x840ae88d501fa 0x2ac476818f010a))) (q (q (w 0x1e3c42a8159031e 0x7f42f88926810b 0x1e3c3a183290c56 0x2ec4c488d4831f) (w 0x14dc0c7875b111e 0x215414982d114f6 0x2143ee8c730f9a 0x840ae81ad0fda)) (w 0x21638980fd02b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(1,1805979736741068806),(3,15168135282),(8,12618090910408166268950),(10,183),(15,8634112174271495790734),(16,14698111088),(17,4649849668905177246855952763819621033412083729),(24,12618117929805699014681),(25,12618117938602933084182),(28,7563957798873827778696),(31,67),(34,102815008759953),(37,569514684466248475120794722346),(44,9961750731850824892422),(56,12214255649),(60,277330306792439746886575341625),(61,115456573587507),(62,128656685801578),(63,127006882013353),(64,69823436008529866393845783),(66,120410416300144),(78,102816082419832),(80,986406526094942232),(82,66196547657538609962229900),(86,579393721486876025016562384936),(88,12987453666284765151264),(89,245128752427184559622486941706),(94,16617195864489124678974531082024919066),(96,113643639274792354224857144),(98,11745353873),(100,4422025855351272605813789201776673),(104,837753103238774817),(106,134154915864690),(107,544986136607719449),(108,3122240456195116081670165679185334792821489670),(110,106994141375484727927488554),(111,93696215524046854884212761),(112,4169428061659701960721),(113,968376734893424754),(114,3456774776863492920556449909553044072513716258),(119,932347938948333688),(124,247615513354708236595070492701),(132,222849156487367541195838406662),(134,69823362131477731657113715),(145,119309226369078),(147,56826044448500371395133588),(148,123323051687098434535866390),(149,4612231017208379539489),(150,940905461702041654828311470109),(152,940939013525403961419945697309),(154,134154512719986),(164,11327920135987659663913248930775318816903659773980),(168,10551816850933027127318),(169,10551816850933027127310),(170,10551816850933027094542),(171,10551816850382935736334),(172,14697775216),(173,788217356233130129),(174,120410684907632),(175,6288274916705013683695291581448232),(176,120960977182834),(182,7932802596809591758872),(183,4612231017208379564061),(185,97318524092432),(193,10671595673),(196,113260503490713),(209,14905419600110310195234),(212,124259512541298),(215,932353976664580118),(216,12081004712),(219,708167595791297905581151739926),(220,13208413748962376736809),(223,117657945636953),(225,10847144907794660253702),(226,10847144912193310744582),(227,120410416242800),(229,114856586921469712085499964),(230,416),(232,120409074057373),(234,539789615011368220744575352854),(236,4612194984015327379516),(241,8117414171977224265882),(242,995415378846400626),(243,37783396492999086156791868),(246,1040455770481934478),(247,12765561280205808680975),(250,6826088033726422458510),(252,8597155625830064529556),(253,309521584070549409865490980919),(256,14315123812294747291714),(257,264949393987766175309473579014),(261,6862832853051513225232),(263,19949416053143706691256326),(264,10994736874783114616842),(265,14905446625006609326090),(267,8671005642625155195053),(270,4612208498113751253054),(272,8633913992795529773222),(273,1277980),(276,20771357899574858552920570202153041951),(277,87560299818918805350553742025046929171980948179509275),(279,1753174),(281,120410684514446),(282,13825671192),(283,3357586662186302021646),(286,12684951709),(287,6789108968389319205000),(289,66800678579997442506408084),(290,115458788237401),(292,1941645),(300,2914864812663677116442),(302,56825306493165181198278796),(303,1062222377253576809115333083248),(314,579425456933393101839678193712),(315,7932784578557020217368),(318,6899870500373311791134),(320,1040427732532715665),(324,55616786528941771532173456),(330,963853890657640498),(331,34456821090472030252384262),(332,851272699087028240),(333,118211593576471),(334,203417369329699),(336,102816485367922),(337,12148170866),(338,14698307696),(339,1058472368820052110),(340,12282388594),(341,12550824050),(342,87421510402193),(345,8486344543255389225080),(350,65890700316498843343970329),(352,8043600154840147886167),(353,124259042738290),(354,102816753819802),(358,927820696128839695),(361,124257230561394),(370,856725236946700783730016108570),(371,842274297200484497),(372,111229809129357254522101808),(373,8043492068447547506750),(374,247723820377620494),(375,14362312793),(376,61576476811289),(377,66196621669721826150006934),(385,2535600816705977789725482202652727),(386,9664692337),(389,1058472920723677298),(390,128658296356969),(391,788217356300238993),(392,481917599077490714),(393,86441553765685858700353547),(401,1414163272303001642),(402,1414163272303001626),(403,1414163272302936090),(404,32438948806682),(414,109416789487935323655462954),(416,155185874952025959905368638676399080857622),(421,126035128894303908177338399),(426,6936818032816577257612),(430,86871083253793),(431,777488611213829415970521333810),(432,12685107368),(433,71032915284523648158122098),(434,8296213649545309759541139105619982),(435,30226503095050560717709341),(437,117570471193471488694116358),(440,129207784415402),(442,13651540942794041221170),(443,963870386419859479),(445,61484056442545548688442607980019204146),(446,8080642291466648273050),(447,8154447287109207810198),(448,1058448728514576526),(449,14794739153262386675778),(452,12618090910408098897945),(453,981863889644036127),(454,14228750536),(457,1612345298024849481),(460,127006881923177),(461,12027664488512367419398),(462,12027736546106405347334),(463,16949401429100484787227941645626490890),(466,1819518574713471015),(470,13909362977973501091862),(471,277331515939561726010775109666),(477,8671010167668145250461),(479,986406528108871734),(480,8117274542246364086412),(482,1058472920589369458),(483,66800678634040638034854036),(484,4464621029226292166712),(492,1486237360290619402),(493,12175328513094859710474),(494,12175328519691929477130),(496,8670987641972487307438),(500,1053962723422486682),(501,7600743172038122463310),(503,15052993573043837698114),(508,1558295504352665629),(509,34758794277445106609111062),(510,118761685508210),(511,129207784276138),(512,38219726904678633978910510238402994198),(514,120960977199218),(516,8670956121173276180594),(520,247614305093061503704348508170),(523,113813011087375),(531,37783175123059703584112682),(539,6937391256114866212516770131591240),(542,1522266157846528083),(543,170159960976375129216541567057085384114207),(544,995410979054829682),(545,69823546729544850863652978),(546,129208120172658),(547,14430150809),(548,396364601266192399),(550,13356005721448724906026),(551,120410953375858),(553,14430134386),(554,14698569842),(560,819705165866516512),(561,1932087675817869326),(562,11585073225236054728730),(563,810742502202245148),(564,104580717454789896468922394),(565,977396579941367922),(567,391858252256100374),(568,4243237584543737692202),(569,995410978450849906),(571,8633760840166997958711),(575,37782289562225833249341471),(576,127008761127078),(577,544992735422562360),(578,1540279456911474758),(579,1540279456911474710),(580,1540279456911376406),(581,1540278906820018198),(583,837756402310529057),(584,91277847249875045982674961),(585,968389382297403545),(592,470970902724739800220033610110804680785926),(597,62265509385731685428355104),(599,2454419176951112886146214660423705),(602,1035941171509780551),(603,2434136767347830231678982132613144),(604,968391028141899890),(606,837755302262030369),(607,108205723553268118529196070),(608,65892286862604268602900510),(609,20605488388512722794080810532782719008),(610,7933018773990558343304),(612,544759810254353795049513738282),(614,1558296054712647754),(615,1558296054712647706),(616,1558296054712582170),(617,1558295504352788506),(619,119311441690777),(620,4685796227187585439156907070922774),(623,986403780672307293),(627,307044495029306095980255969332),(632,711647914283884559),(634,86444911428943329501315163),(636,8215084018686747763401709110681622),(638,121510733349021),(639,856716772695067061192363753550),(640,842269898684211353),(641,69519949954314326900072490),(643,563013731203137596),(644,12987435655186334015520),(645,8486322008206566809616),(646,761196308224680076),(647,981870486713802783),(648,12765628834750780792858),(649,12765628834200420605963),(650,124256894992498),(651,26599578080272879938953242),(652,355810211233259542),(653,8080516175282240880673),(654,85771571404816),(658,193520221224992),(661,194620672491619),(662,194621209362531),(663,194621209395299),(664,129208120270962),(665,15705358563),(666,15436898419),(667,15705333875),(668,8523382168583801094294),(673,71032915275520298536501362),(674,1053945128820097138),(675,121510599155912),(676,995413729243398294),(678,11585118278274758623261),(683,9003060573691461648498),(684,819738702582046743),(695,1035927979517403175),(698,13282160193960348811304),(700,117655462436947),(701,16443408569),(702,15638003880),(704,108206498447123605403295782),(705,70730646877534465519370282),(706,113652235457531251960594505),(710,3394610777814538248221),(711,4243255572550746611738),(712,14832845001),(717,134704470073458),(725,14020088496555383291949),(726,463901001343385614),(727,13429788193594314162220),(728,15906472108),(729,12987219480201706864670),(730,4612194984015730008106),(731,995413729242972310),(734,1666451723256750181),(735,563012631691485213),(742,8523364149785164693618),(743,986406526230118514),(744,134155586650226),(745,134154512908402),(746,981886981669904411),(747,124258908258418),(751,549957784193497929607120731413282958934050),(753,13651153627726985224245),(755,16443408499),(756,986399382491603098),(757,931043344219167655751412547668),(758,465522895184273126349768142905643779571718),(759,1017933926604423282),(761,16443408564),(764,121510599188622),(768,1053929182612791326),(769,1058473471284658290),(771,102815746965618),(776,129207314800655),(777,3539006),(778,1751936541212622854),(779,1035946125620854898),(780,1769950939722104838),(781,1787965338231586822),(782,14315123789751604543522),(783,225993552141094287100217290550463293313346611754229770),(784,1823994135250550790),(785,1842008533760032774),(786,15089887040847405711394),(787,126457662546022),(788,2941239),(789,3514655),(790,3547451),(791,87421510426774),(792,129207784661197),(793,7343088965789655503642497999257626),(797,3514649),(798,101167351980146),(799,8043428984517391007776),(800,986407080079966322),(801,8670987648569691291822),(802,123615100178952994481725446),(803,3383583),(806,1040451924674601102),(807,297135834677144667480610062360),(808,3547423),(810,120410080764018),(811,117570471175457090184601610),(812,1058472919716937842),(813,1035927977369919527),(814,3187043),(815,11142315338119512449038),(816,842274296999182481),(819,3350823),(820,3187015),(821,3186987),(824,299615947582670725850384138312),(825,3219811),(826,8633859946850014077069),(827,11437526291494759424041),(828,12323478933583866413070),(829,3547439),(831,120410819068061),(832,517249969341432039186687935647780430217282),(833,111611974221965),(834,163425616602537183590800769030),(835,1058466323519627468),(836,3383607),(837,3547447),(838,103366643630194),(839,129207314800782),(841,279253966913945622),(842,13356496664934795034666),(845,3350841),(846,6288294709540321106910483858055195),(847,32989308600346),(848,56826191963904516446953612),(849,12617969311018599497743),(850,111229809129357253850562576),(851,8117553784115428565140),(853,247606446115881701997610811420),(854,124257230536818),(855,8080574727575089422484),(856,71032915266509249380204658),(857,118207567044679),(858,88521290522654),(859,14942313105852063088706),(860,10551929453568162258970),(861,1179772),(862,103366643654770),(863,15052993570294320398402),(864,396364600662482975),(867,3187019),(870,8523328116583991533599),(871,3514703),(872,3187027),(875,7505368049962024103468111245991975),(876,4612208498113751007292),(877,1058472918106128498),(878,648584874647511056),(879,3514711),(880,11585037196439035723823),(881,86869740363801),(882,414381199000584218),(883,4243233078742872473638),(884,4612167953620597448730),(885,3514715),(886,990912328102273181),(887,299615342713873994420368801832),(888,2332704912893443004169322554933270),(890,113257550340174),(891,309521584070553912365539541018),(893,279240771163570190),(894,225331384312137681361747558431),(896,12617998487),(897,34714767393885933500583382057903757640672481845282),(900,102816283861146),(901,50583440965664),(902,4612231017210124419128),(903,1058466873409683661),(904,51509958133631061579194132508990234634),(905,917558),(909,13651153631026661179442),(910,3416427),(911,544999332492329016),(912,3481963),(913,13288734862),(914,3440702),(916,8043708206043275460637),(918,3407934),(919,59485062437019639940397353020015870024),(920,3481969),(922,20771215838525594552040946039781605407),(923,3416435),(924,3449203),(927,1053945129088696474),(929,3506238),(930,104579721240502737086144538),(931,128657021952174),(932,3473470),(933,279240771163602966),(934,14630715485),(935,963872585039945786),(937,66528306159728),(938,86441553801710807428620317),(939,14020376745076430102620),(941,127008761372879),(942,8486047272689130258488),(943,118210050654367),(944,11585118260681968443421),(945,34458075595187426402336840),(946,34760417753075723381891134),(947,19109721470519122307862614696784027670),(952,940939013525403965817992208413),(955,1612415116274950179),(960,57181517660198),(964,986407080079573106),(967,63),(970,62265435778930713914105888),(973,2028466292051599846406918072688663),(975,247607957310063223079140941863),(978,1099006964489633906),(982,120960977428594),(986,118208171557017),(987,517975535704850488),(992,13825876143),(993,67133519155187911042231414372339908647),(994,1040449725315539103),(995,68725584314442),(996,127007485706326),(999,13651644583309428523058),(1003,3383355),(1006,86871888494625),(1018,510081472436914907680218791951),(1022,12550660253),(1028,1058472920119394418),(1034,100953792367898544210264078),(1035,481918149437308975),(1036,93698170950976262201860146),(1037,1558295503815794717),(1039,4464634545523806371902),(1040,563013732344234046),(1042,7018293144695921463842028973703194),(1043,3473467),(1044,4243233078743140909098),(1048,262474119626695491017844785186),(1055,16443449459),(1060,279249568330498086),(1080,14942159963120948469775),(1087,124259243876466),(1090,7261682063566961941832633420562511),(1091,1058448728514576498),(1092,463901001410535438),(1093,50032946954266),(1096,102816485163122),(1097,102816485294194),(1104,129208119681138),(1108,1585380328733376544),(1113,15168397426),(1114,8671010163818981802098),(1118,517946946456313882),(1125,118210050777247),(1128,569518308771681508285745709098),(1131,119852807954519),(1132,1425454),(1134,579425458482892557694504747046),(1135,1687672),(1136,4464621029226359275576),(1137,196819561537571),(1138,11142342353119804121105),(1139,108203325485551235583762470),(1140,846820508149126327687409426454),(1141,126454038577241),(1143,10201464921),(1144,708167596529302768272017711126),(1145,113813010899089),(1146,1053929184693141537),(1147,3449209),(1148,1585335794216992797),(1149,4243233054552609906714),(1151,127008023109787),(1152,409860003831472150),(1153,13872496542763753201752),(1154,8486484160886587252763),(1156,562998336093945885),(1157,7600761203479263510590),(1158,4612231017208245100569),(1160,465521976333532556917394300990),(1161,396364600662540310),(1162,86441110967249853172858887),(1163,34760011924705550338056221),(1164,103366957998188231465033759),(1167,15436218470),(1168,86441110967250403264217105),(1169,10604380190),(1170,33853022344527157685223464),(1171,10551803340134145040398),(1172,3481959),(1173,846820507706706249576388157522),(1174,247616118444883924500302872582),(1175,1058466873409683663),(1176,846816880043695580120248672326),(1177,127008023109834),(1178,1040451924875927702),(1181,129206509478030),(1183,11142297321521979711530),(1185,12214255646),(1186,4243165518152533000218),(1187,119857237327965),(1189,108206498447133502014808162),(1190,10738720910),(1191,562998336093921305),(1192,13892116495),(1193,247715023680618510),(1194,12765664862997775466522),(1195,1414190210337841178),(1196,10551947470165694996494),(1197,8634112156672665083962),(1198,99516473909392),(1200,14020088512500382261301),(1201,4243161012903638188054),(1202,6126025544605040431963892701560870),(1203,1288059732078305294),(1204,14631419994),(1206,86440483710397902728937489),(1207,968361891486441614),(1208,8634116677871190270156),(1209,932341340871843994),(1211,12765664863547799822362),(1212,3514721),(1213,3449143),(1214,103367400792108542871592982),(1215,12618117929806504124441),(1217,3394610785512663023642),(1219,3416379),(1221,86322065391674),(1222,14564303000),(1223,1058442131310518414),(1224,3481903),(1225,1058472916629209118),(1226,247614002861602096447494873094),(1227,1058470170803519662),(1229,284752808613717738307371589654),(1230,3449175),(1232,3357703786014794047517),(1234,26296202859679909463449626),(1238,117659958714422),(1239,3416445),(1241,14315123807345938333762),(1242,98967590600828),(1243,102815075917977),(1245,986391133402873998),(1246,522480784197009458),(1247,932341340804694166),(1248,4280162589091381624882),(1249,120407261962390),(1250,3416411),(1251,37783396492999086022819902),(1252,104576326557677773400432651),(1253,127008023109774),(1254,118211393167502),(1255,8117414155484147122321),(1256,13208413754460270542886),(1257,199018785882147),(1258,8523413693780991590574),(1259,8633787858466026315806),(1260,113810192195729),(1261,86441110967258649601458198),(1262,103366643630231),(1263,3984978655114472964138),(1264,1585335794418778144),(1265,102815746990234),(1266,12550791341),(1267,481939041164967978),(1268,8043708259925787664411),(1270,1058466322848145553),(1273,101717040799896),(1275,3800425643785434152982),(1276,14630912090),(1277,8486484158686758821927),(1278,2332724718724998253256490438705158),(1279,8633923006042299809964),(1280,12618090910408166268998),(1282,16443449524),(1283,11585118260682304167978),(1284,87421711761558),(1285,4612231017211466842174),(1287,1693419988129865753),(1288,86869271273502),(1289,118207567044691),(1290,91277847263391892178780174),(1291,7018293144695921571928420030791706),(1296,990912328639144095),(1299,5829855740959857762334),(1300,1040455772025569454),(1302,13208332681418425950255),(1303,1747451636638826513),(1304,1711436585663037469),(1308,13872496541113814548536),(1309,1687696),(1311,96216797241383),(1312,1058448728581857422),(1313,111833681639768119432634418),(1316,120410953302203),(1317,116009215451293),(1320,14020088509751536082989),(1321,120960977617083),(1323,277331515939597768003812868140),(1324,96218677321870),(1325,109411771653779054783848495),(1327,788217906391629969),(1329,788222854663643278),(1330,1058470169796796570),(1332,981886980864598043),(1333,13651113095330943262770),(1336,9664593999),(1337,120410952958111),(1338,129207314800733),(1339,927808051544481870),(1340,87421577265242),(1341,1058466323049865370),(1342,14020088508102268911676),(1343,120960977199255),(1345,3449191),(1347,6936818032816577216652),(1348,113813010899103),(1349,118211594494102),(1350,1035946125889749142),(1351,134704738697353),(1352,13651153631026661310514),(1353,8560329705972183711912),(1355,2028404386284037923462673126735878),(1356,67962582269071984779177599206112215050),(1357,517946396431958042),(1358,102815948423322),(1359,14429708445),(1361,684626312023171088),(1364,103375628089504463476801558),(1366,129207314800838),(1368,101166680875153),(1369,120410617782426),(1370,86441406115155582617075737),(1372,26296202859679909463449614),(1373,12027678003709698695174),(1376,1053962723153895598),(1377,65289410557456870878118033),(1378,3948017612972844769342),(1380,247615514018881117783834509318),(1383,986391685037965471),(1384,14362214489),(1385,13356005721448725102666),(1386,12987070844371237863453),(1388,1558314196654440474),(1389,2028466291749516060052333485178886),(1391,792717656788664456),(1392,13825949754),(1393,1040449725517127830),(1394,13356465095208189386826),(1396,120406993240097),(1397,968387730009694353),(1398,1035914785915191329),(1399,684626314170916880),(1400,8670987648019868377263),(1401,10552501410720838311962),(1402,986376289995956366),(1404,85772108242972),(1405,66194370617440249982484502),(1406,14564376781),(1408,199018853261347),(1411,562999987106463776),(1414,3357586677029776121870),(1415,1711436585662898236),(1418,15053106169082238533698),(1420,1053962174002225353),(1422,13356357008817132494946),(1425,8707921672960638042284),(1430,1540278906014588953),(1431,846779545021571226),(1432,11437499272096421175318),(1435,113810125013137),(1436,11437373169657520209951),(1438,13208413754460270772294),(1439,113811198836895),(1440,1585333595462623264),(1441,12765561280205473407007),(1445,103365435662481),(1448,1010265462141132818458998226976),(1449,129207784677578),(1451,129207784538314),(1452,1540278906819895321),(1455,63140865388219903370051416335550316610),(1456,101166882226237),(1458,2535581007851665260734022372622370),(1461,128649974718551),(1462,106394105765322096820617245),(1463,1010196855158147830483431964704),(1464,874048232893662331517752565782),(1467,126452159619177),(1468,1666456664415027250),(1469,114852565094406983399596124),(1471,14362542169),(1472,111833681743350910123655184),(1473,851280396406726710),(1474,15705161834),(1475,127008761258150),(1478,129207382008015),(1479,7600761199080948351008),(1480,8043492068445533765662),(1481,1035907085977919535),(1482,8043600154838469697559),(1484,118761684885527),(1486,4464634531777159290905),(1487,972878685320454280),(1488,8043708259925788049435),(1492,14765744330),(1493,120960977617053),(1494,12617998506),(1497,127008761233513),(1498,113647513257681019443019806),(1499,86446239594516636052193327),(1500,927825092296556576),(1501,15704653930),(1503,129207784399023),(1504,7932928700348474990728),(1506,128655344099469),(1508,932332544577454225),(1509,120409073991837),(1510,86446239720618523787264014),(1511,932333094467485841),(1513,14020088512500852293692),(1515,119860592615502),(1516,262473514573395310948597170186),(1517,247614909666651769961151807494),(1518,963883580156223566),(1519,927828392173494287),(1520,129207784661199),(1522,127008090284239),(1523,7933045805483725889684),(1524,127007486197961),(1526,10551929453568162258958),(1527,12618036865563303231567),(1528,2535600817311215543840439949131810),(1529,13893156879),(1530,111611974123661),(1532,846820506821127387566534443087),(1533,13577839566227331530800),(1535,118761685475478),(1537,113261912399926),(1539,12214460470),(1540,12214992950),(1541,927828394320977935),(1542,113262180835386),(1543,13825916982),(1544,10552181672741024563231),(1545,103916399476766),(1546,1058448728716075162),(1547,481918149437284378),(1548,96218408689806),(1550,14020088505352482938909),(1551,2535600816102142132265419658395682),(1553,123615100291544634567647238),(1554,14020088496554242416693),(1555,122407096840658888262115334),(1556,1058459725644292241),(1557,102816485294234),(1559,986391685037899933),(1560,8043618185727237677083),(1561,113810125045905),(1563,34714767716475112885402438281566097306805923577890),(1565,1035927981598785678),(1566,32039412254177977467789318),(1569,1612345298024603689),(1570,990895282853224588),(1576,86871888756769),(1578,3367548648892281095422663763606074239930875910),(1579,1612398074918617126),(1581,8634112154473641828406),(1582,91277847448039477437923375),(1583,12617969311018801094687),(1584,11437499272096421175334),(1586,13825720350),(1587,977399330801049742),(1589,15436726374),(1590,3652689537967054733318),(1591,7600896314770914394139),(1592,1044962121573064870),(1597,1058470171944501402),(1598,1612345848116092966),(1599,1058470169796755610),(1601,104576695600647841765384221),(1602,247607957346974727824092749850),(1604,986391134678106271),(1605,120407261962393),(1608,104576326557677776622018591),(1609,1053962723153674399),(1610,56826413414915290053197854),(1611,810742502202261534),(1615,309521584107551004197323767858),(1616,711647913478316047),(1617,102815008759950),(1620,120410080772283),(1621,1040455773099507878),(1624,1058470168789909645),(1625,1040418382992457758),(1626,8634098642579275219111),(1628,10470162460),(1629,14631010397),(1630,12483428410),(1632,129207314800791),(1634,111061144649821),(1635,224308023312483),(1636,13557170318),(1637,118208238706845),(1640,2028466291749516073564784185065478),(1641,113259899133976),(1647,117660227149882),(1652,1414234198319259698),(1659,711647909250457630),(1661,1053944579131293735),(1665,15638143161),(1666,13355929156955920621615),(1667,119857371389982),(1668,115459191160925),(1671,86871619870750),(1672,109412682432649),(1675,6715317436811363737627),(1676,65288783476248604570755208),(1679,88520954617886),(1680,193138595101796550231355113478),(1681,86871888592929),(1683,1058466322848276625),(1685,13208386729564038815782),(1690,108202698242195238399959087),(1691,224308023345251),(1693,1035941172315086919),(1695,100616052662429),(1698,127008760987814),(1701,247605237042488134778759692312),(1702,13825441905),(1715,124806650757288),(1719,1687676),(1721,120410617364555),(1722,819723859510845494),(1725,4612231017210392854588),(1726,127005338452137),(1727,13872496542763753201720),(1728,129205234262191),(1730,4192710258614144095408718211193115768867061794),(1735,810742502202212376),(1737,1053941280395296874),(1740,8486430115490425069607),(1745,963870386016215063),(1746,8633913996085943459883),(1748,85772108693537),(1749,711654509138894875),(1758,103365905481785),(1760,16443449529),(1766,539805937133561809179447034001),(1768,109412398870107956040917039),(1771,14497276083),(1773,127007486197846),(1774,3383358),(1776,123617129618052973334986786),(1779,13356375050705580163179),(1781,119856431865872),(1783,12765709898993511907343),(1791,981870488190181403),(1793,206716307021912),(1794,8043744286519219970071),(1802,12175328513094859710491),(1804,128658095792295),(1806,55616823422429918951276689),(1808,8154420235271450837128),(1812,111829881506892948957519927),(1813,128657491050589),(1815,7018496128474099116123375454617626),(1820,837755296490463263),(1821,108203104088588605979025455),(1824,13872987473606244515896),(1825,7600896314764337471503),(1827,837748699420696607),(1829,1053944574902657067),(1836,79172421230679),(1838,85772107784223),(1839,86871888822305),(1840,98967590600816),(1845,981886981401468955),(1849,10201563225),(1851,113260167405646),(1852,10469900381),(1853,13825704029),(1855,117657945735257),(1858,86871620321313),(1860,128656685768782),(1861,13577857593820316500016),(1862,13825745055),(1865,981868291314917409),(1866,85772108431393),(1876,1015887),(1877,119856432029789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f604281c703a1 0x294c07e8ab30a09 0x63e042802102ba 0x6b63d5890d11a5) (w 0x97c3ac8bd311a5 0x56446488291182 0x294c2718a7b002a 0xcec0ae84e10796)) (q (w 0xccc46a833903fa 0x1e3c0428021038e 0x90406181ac8483 0x23540c784750132) (w 0x1f340e383330676 0x574529815901fa 0xcca042c0850042 0x140a07ec021054a))) (q (q (w 0x14e41be833903fa 0x92c042887d0042 0x223c05d871282bb 0x1fb428c80ab02ba) (w 0x2a20aec08510fa 0x11d409b8067008a 0x288404c89bb0592 0x23540df894e8133)) (q (w 0x1f34054c78f0f56 0x26405f8353019a 0x8404280fd02ba 0xd4c74a40998496) (w 0x4dc4db851a826f 0x26607e809902d6 0x2640008c1507d1 0x2663c78021010a)))) (q (q (q (w 0x3f41a8834f1cc1 0x1e1c0e48a6281fb 0x1bec49080010082 0x1d0c315887d0956) (w 0x146c3c787ed0176 0x2ec24584b501fa 0x10cc3f68015107a 0x1b7c04c8451111e)) (q (w 0x3f63c780850e86 0x4de0c680851475 0x26404880fd02c6 0x232204cc2a50042) (w 0x2f6c22440fd8a52 0x1d2c37d810100a6 0x1fd20aec03f0f1e 0xc8a0c7c78f0082))) (q (q (w 0x33a41bc41ad8676 0x90614181c784c6 0x121c1c8841f13f9 0x1b7c45788071226) (w 0x6ec568878f0e86 0x254c08082410002 0x5ac0bb8787031e 0xbdc17181b302ba)) (q (w 0x1c94349898712f6 0x21f445788070e5a 0x26442a8293010a 0x1fb444780bb02b2) (w 0xc54730418f8f1e 0x63c3894241862e 0x8406782f2831f 0x33e0c78451010a))))) (q (q (q (q (w 0x1eac05782f10d25 0x1e3c41e82930fda 0x1f343b088d484bf 0xa4c12f8be70136) (w 0x1cb44c380cf107a 0x56404c88550042 0x63c22882a50fda 0x6240b140cf8f1e)) (q (w 0x8406780bf010a 0x6160c28a3a8043 0xa4c0108a730529 0x26442a8015107a) (w 0x33c09b80cf02b2 0x4de05f862e8043 0xb841e6849f00f1 0x196c40a8d3513ee))) (q (q (w 0x1b3c43e88af1182 0x25ec3a489290e86 0x1e3c01f883d0e4a 0x5663c78ddc80f3) (w 0x42c73c41898de6 0xf2c096418f826e 0x16340fe8e4b0ea2 0x3d444f869f1bba)) (q (w 0x1e3c42a83450042 0x1c2a096c78f0002 0x4b446a425f8f1e 0x1f3408b818b167e) (w 0x4b60c781370216 0x1ca20c7c78f1289 0x201c23d8ad1017a 0x1f3407a889f115e)))) (q (q (q (w 0x19e2148c78f10fa 0x22843a1838f0d9e 0x25444f86170936 0x163c3c7887d0042) (w 0x59c0208291111e 0x215407a80bf0316 0x42c3e68021022e 0x4b400a883d026e)) (q (w 0x251c74a8524825b 0x27542198b788523 0xbc4630429595c6 0x1eac00082950cb6) (w 0x184c3458293025a 0x1e3c41e872d0e6e 0x30ec0fe8a9a852b 0x26fc03087c501ea))) (q (q (w 0xa5600a883d052a 0x18f41548dc10ba5 0x2ca152c45307fa 0xb8c2aa81ff040e) (w 0x196c17e82f90b5a 0x5a400088190082 0x1eac1458093137e 0x126c1c788c1025a)) (q (w 0x24a4309868b107a 0x114c57182a50e92 0x234a059c78f052a 0x2cc2e985d9173a) (w 0xff424e812d0f56 0xa5422982a5107a 0x321401140b38f1e 0x235427683450262)))))) (q (q (q (q (q (w 0x1d4439688af05c2 0x184c316868b1bba 0xfc07f87430dd6 0x1e1c0bc82f10f1e) (w 0x1f342ac8407166e 0x8444f80b3111e 0x4b43d58015107a 0x8c0858a088047)) (q (w 0xf5c32e80dc8047 0x9b4464861d152e 0x6ec0da82531012 0xa343cf865b037a) (w 0x201c59882df05c2 0x1a2c33d883d115e 0xbc401f878f0c26 0x2cfc0b280010082))) (q (q (w 0x1eac5e481870f0e 0x8444f808f0122 0x2ac04680cb107a 0x2ce3c7812d0046) (w 0x2cc065c1bf0521 0x3346ee86f3025a 0x8e3c780210046 0x2b6434f82310b5d)) (q (w 0x2b240838a5b0e4e 0x10444648e4b0d6e 0x202421a8391072e 0x2d645968011083e) (w 0x22bc40381bf00f2 0x1b7c43e831b0f56 0x1d2439087430dd6 0xfc168888f0ab2)))) (q (q (q (w 0x23c02080010f1e 0x58c0b28a5f0122 0x8444f810b0046 0x29c43c7812d1996) (w 0x1e60c3802310fa 0x20f469f80230309 0x284c1fc407980f2 0x1f3444f80cb0522)) (q (w 0x1e3c0df87288167 0x1bcc37580b28197 0x3343c78ddd0e86 0x1e43e68e950196) (w 0x8e09680210046 0x1bcc54f88ef0521 0x1e3c010812d1bba 0x251c74a870a80f3))) (q (q (w 0x15644b182ab0e12 0x1e444781bf002a 0x45c0968021113e 0x8e3c7802310aa) (w 0x1e63c781bd01bd 0x254a059c78f0e3d 0x11aa065c7ed17be 0x8fc0798091011e)) (q (w 0x69c0c8809b002e 0x1bcc4f088d481bb 0x1e1c0bb86b90c8e 0x3b457e8a8e81ff) (w 0x166c6e6808d047e 0x8f473082a3059e 0x64404d80ff01ba 0x227c56889a10f9a))))) (q (q (q (q (w 0x223c00a883d0042 0x49a07fc0230fda 0xd641448379011a 0x26c07f81a51562) (w 0x2b444d087cd0322 0x5441e8021113e 0x3fe01187ed111e 0x14944f082b509cd)) (q (w 0xec447b86f30bfe 0x145c4d2864b0c8e 0x25423941278d72 0xd40a2813b0126) (w 0x8f409381770f0e 0xbdc18b83150482 0x234c457819101fe 0x2b444d087cd0136))) (q (q (w 0x5441e8021113e 0x3fe01187ed111e 0x1eac0ba8301024d 0x223c4698ad101fe) (w 0x1fb4010889f115e 0x3fe00a883d0046 0x97c093c4e911a9 0xeba0bcc021113e)) (q (w 0xd0c17f826b18ba 0x208415783790cf6 0x15ec30985070e3e 0x230400085d9140a) (w 0x24c57188f30ba6 0x4ec0f2854710aa 0x20f44038c45150e 0x2a2c25c801511a6)))) (q (q (q (w 0x8444f812707da 0x5dc3c3803711aa 0x114c061849509ae 0x5d43d5809b01fe) (w 0x8c3f681710f9a 0x63c7817902d6 0xd6411e824101b9 0x1eac3c387cd0002)) (q (w 0x5e40ba817702e2 0x1252000c0230fda 0x127447780dd8186 0x607f84530002) (w 0x94a07fc78f04a9 0x1e3c12841278f1e 0x6163c7825682f3 0x5520a8c78f02a1))) (q (q (w 0x1e3c0a941558f1e 0x55e3c7815682a7 0xb720dfc78f05c1 0x1e3c171423f8f1e) (w 0x9463c786fa8483 0x2ad2101c03f0405 0x1e3c38642538f1e 0x95e3c78b0684ab)) (q (w 0x1bf2136c78f0d25 0x1e3c30942918f1e 0xa963c78724852b 0x1d22154c78f0e85) (w 0x1e3c56242b58f1e 0xb4601f861a8593 0x1882001c03f0005 0xfc31142dd807e))))))) (q (q (q (q (q (q (w 0x1e3c01f8a9885bf 0xb8e01f838285c3 0x26ca178c03f0d6d 0xfc35f42f3807e) (w 0xbe601f861485eb 0x1d2a17ec03f0c31 0xfc340437d8f1e 0xe5e01f8b648707)) (q (w 0x307a1d0c78f0ec9 0xfc61343af807e 0x112601f8bf0879b 0x83a235c03f1845) (w 0x1e3c373420f807e 0x12ae01f87028917 0x207a25ac03f0c89 0x1e3c4b244e78f1e))) (q (q (w 0x146e01f8a568a2f 0x208229cc03f1b09 0xfc62a45598f1e 0x1e3c6bd45698f1e) (w 0x163601f8b148aef 0x21c22c7c03f0e69 0xfc32b4599807e 0x16be01f8a968b37)) (q (w 0x20a21b5c03f06d5 0x1e3c42445f18f1e 0x141e3c785068c0b 0x2d7a084c03f0211) (w 0x1e3c4454613807e 0xd9e01f83668c2b 0x130a14bc03f052d 0x1d72261c03f0f1e)))) (q (q (q (w 0x1e3c47046198f1e 0x18863c787b68c37 0x120a10ec78f0439 0x1e3c48444838f1e) (w 0x18be3c7890a8c47 0x1b9226cc78f09b1 0x1e3c0db463d8f1e 0xd9601f8364836f)) (q (w 0x27da322c78f1415 0xfc25b46578f1e 0x8de3c78236896f 0xfba33cc78f0db1) (w 0xfc51743ef807e 0x1a4e3c789e68d03 0x3e235bc78f13bd 0x1e3c57d40f9807e))) (q (q (w 0x1b3e3c789128d7f 0x348223fc78f08fd 0x1e3c5c746d9807e 0x1b9e3c789bc8dcb) (w 0x2ee213ac78f04e9 0xfc25746f98f1e 0x1bee3c78b9c895f 0x2e4237ec78f1619)) (q (w 0x1e3c17547038f1e 0x1c2e01f8b5085d7 0x271a386c78f1221 0x1e3c4b647138f1e) (w 0x1a1601f86848e33 0x1c7e01f878f16dd 0x10fe01f878f087d 0x9620fdc78f03f5))))) (q (q (q (q (w 0xfc10042598f1e 0x13263c784c88403 0x79a095c78f0255 0xfc11441e78f1e) (w 0x10063c784008453 0x5ba025c78f0095 0x1e3c1e4416f8f1e 0x109e3c784268793)) (q (w 0x253a260c78f0981 0x1e3c23747258f1e 0x1c9e3c7896288df 0x2452396c78f13b5) (w 0x1e3c48b47338f1e 0x7663c781d88e6b 0x2342238c78f08e1 0x1e3c50a473b8f1e))) (q (q (w 0x1d263c788dc8e87 0x187a072c78f01c9 0x57a30fc03f0f1e 0x1e3c15e415f8f1e) (w 0xfc3c78148857b 0x37e3c780de8293 0xd0601f878f0681 0x2f201fc03f01b1)) (q (w 0x1e3c18940bd8f1e 0x3263c780c881b3 0x18fa06bc78f01ad 0x1e3c39443138f1e) (w 0x1ca63c789c08c7f 0x1d9a27cc78f09f1 0x1e3c115474b8f1e 0xa5434581be8457)))) (q (q (q (w 0x1d6641e88d90cb6 0x43aec7091bfd 0x1fb4155808d0042 0x4742e747618046) (w 0x407a875c8ecb 0x63b087650556 0x600080230fd9 0x1ee059807b04d9)) (q (w 0xe023aec0151705 0x5c407c4381822e 0x436465810c81f3 0x1a7a3b0c31f024d) (w 0x1ee44158843068a 0x5523b2c8d91b4a 0x113c26d47678156 0x1e7e17c82f28f1f))) (q (q (w 0x7922b6c56d18f9 0x1d42fc47b78bf2 0x28c07680e9028a 0xa144da8357062a) (w 0x2ffa2fcc16b050e 0xde409d87bd81ce 0x20c00b809b047a 0x348c01b816b0bf2)) (q (w 0x5dc3c681750f62 0xe3201bcd6f0fe6 0x12540458ac3088e 0x1ec401b84d71a46) (w 0x5dc3c640378dc6 0x274201bc7f3006e 0x6fa2fcc61b0d66 0xe3c05589d10c52)))))) (q (q (q (q (q (w 0x24b2314c6410f12 0x322a320c3b107ea 0xac19246b38316 0x255c30746e38646) (w 0x1408447c58686 0xfa084c02501b6 0x259c29280050206 0x18ac4bc80db02a2)) (q (w 0x1605781750c76 0xfe44083010f39 0x363a06dc2f90c39 0x9ec7428da912ba) (w 0x1ab231dc28304fe 0x148c2ff46ad8a62 0x176c63086890e82 0xde417b82bf0d5a))) (q (q (w 0x6cc0e9879906ae 0x25341338a411cbe 0x1ec40d3801500e2 0x3a120e9c7af02d6) (w 0x1e740e9806100be 0x16c030877883a7 0x1e1c0bb87ec8d13 0x1de634582948d5b)) (q (w 0x63a3f3c0f51535 0x5340a580110a3e 0x128c24f8ac88a3f 0xe541d0843b0522) (w 0xe5423182a88523 0x2f944c6868688c7 0x10842cd82008d0f 0x203445d862b01b2)))) (q (q (q (w 0xf5c16f47ef89d2 0x1854268800905ea 0x1bac07d823706fa 0x3d431e47f58552) (w 0x203e27486449003 0x204617984ad04bd 0x166c3cd84ad05e5 0x1e6e154862b01b2)) (q (w 0x1fc2409ce390fb5 0x319240ac7af02ea 0x12cc241481982ea 0x18ba40ec78b1546) (w 0x5ac6658af91976 0x29ca40fc81902f6 0x206640c881f02d6 0x332a37dc5db0df5))) (q (q (w 0x33459b481f82d6 0x208640c8e5f1b52 0x208e228811314f5 0x2b8c22982550fe5) (w 0x343c3f6861b15da 0x207c40a830102ea 0x5403888191042 0x20b630d87ec9053)) (q (w 0x2bb40df81b318e1 0x120c416868b0aca 0x343c41480ab052a 0x207c40a830102ea) (w 0x5403888191042 0xcfc103861e9033 0xa5445e8a9b0cf6 0x54038814907f6))))) (q (q (q (q (w 0x187c1a188bc8c3f 0x187e00a80710292 0x27cc558481f820a 0xd2c0e64821802a) (w 0xde43cc833b0f62 0xd2e3d0828705ce 0x52c481845d0c79 0x108c214800d132a)) (q (w 0x22242b685230a42 0x1d040de85670aa6 0x15b61528a8302b2 0x1ac45f2898d12e1) (w 0x15b43d38cd3002a 0x9ac3d087a308f6 0x1eac1bc828311b2 0x1ebc1a58d8f06ae))) (q (q (w 0x2843c8801500e2 0x397c742882102d6 0xafc2e9434b9032 0x9dc3cc46b1858e) (w 0x39213bc8191d0a 0x6f42b68d7f04de 0x7dc0f48c710f4e 0x1e4c3d1847b03ae)) (q (w 0x39617b80a10f42 0x1ac416284331001 0xc6c00080e50632 0xa543a0868b04ee) (w 0x1ebc3c888d902b2 0x13a41a5801500e2 0x206405087a10f62 0x174470c841a81cb)))) (q (q (q (w 0xc6416382bf03a6 0xa0c02f826703d2 0x206400a840701ca 0x206411a834b1d0a) (w 0xa4c27486f681cb 0xd4c3cc87b1020a 0x4ac3d841d38676 0x1ebc07281d785ee)) (q (w 0x363c14383791032 0x74c742882102d6 0x397c3c887af01ca 0x1c440c80a10f42) (w 0x16a435541e9802a 0x4ac2bb880f05fe 0x1e4c3d187b109d2 0x1c472f87ab023e))) (q (q (w 0x1eac46c881f002a 0x1e8c0b583790506 0x74c08f8e850f26 0x540388e5f0f22) (w 0x1ebc07282af03ae 0x20640f480a10f42 0x332c0b68da88143 0x2860b588190142)) (q (w 0x171c17c85410c39 0x66414981ff040e 0x16ba0b6cc6d01cb 0xc9434f81ff040e) (w 0x88a0e9c2950c5a 0x18720ebc57709da 0x187c2c7836b03fe 0x5403881490526)))))))) (q (q (q (q (q (q (q (w 0x7a617e86c28293 0x7de1fd8e4312a5 0x28400b83171781 0x9743de808284ef) (w 0x30c04d81b1006a 0x5ac0508379062a 0xafe13b823d04ee 0x24c167883f0f6d)) (q (w 0x1dc3578c450276 0x2f04076801900ea 0xb3a162c0a30186 0xc5416242c7907e) (w 0x9dc0b580a10362 0x175a15fc2bf050a 0x8f415f42c58866 0x5c464b427784ee))) (q (q (w 0xa6c59842bf88ce 0x9dc111429b84aa 0x32cc10b431982e2 0xd140b781d90fd6) (w 0x1ecc27b8c951026 0x1f8c24e86288697 0x8fa233c5bf0c36 0x864198828b0ef2)) (q (w 0x1fa40de84670fb6 0x15da198c7f11326 0x1e943ed4347868e 0x8740ec85d9068a) (w 0x2364095833111ea 0x1fb469184f70696 0x5403887b305ee 0xc6414283790fe2)))) (q (q (q (w 0x2845a582bf02d6 0x6f423342bf84ee 0xd140ec8cb30fd2 0x6fa18cc4f70256) (w 0xcc60de85f90156 0xd2e3f88a11193d 0x76429385970fd5 0xd2e14987ed0696)) (q (w 0x174c04980c30b9d 0x1f8c306844f0bb2 0xcec0ac85bf0ea2 0x204c27b834b08cf) (w 0xd4411c82471a46 0xcec050801500e2 0x91e13b87b3057e 0xafc13b8c1306b5))) (q (q (w 0x5c41114247848e 0x91e13b8247057f 0xe5a1a5c4f70c89 0x179418c82ff085a) (w 0x5643a8860f0c1a 0x13dc1a287d50fe2 0x5be0b787f08633 0xde4141831911b1)) (q (w 0x1f6c27b816f08ce 0xabc00a807102d6 0x1f740508247062a 0x5c413b8d230446) (w 0x1fa20b7c2770446 0x27fc0fe8993127e 0xd3c0d582a11126 0xb5436b42a191b2))))) (q (q (q (q (w 0x1874383866b0a2e 0x2dec1a482ff1bc2 0xa842ed85770256 0xa943a8867b0e72) (w 0x1fc427b8159052a 0x5403887e50faa 0x9ac691831b055e 0xde414188d90446)) (q (w 0x5bc3ee816b069e 0x9dc0508247062a 0x19dc41885c68257 0x88c0b8812a82df) (w 0x30c144412b84ee 0x28c18a8247834e 0x4ac628816b0142 0x31440b586a684ef))) (q (q (w 0x8845c680648543 0x3a413f81eb04ce 0x282110c16b0512 0xd4c11042d58186) (w 0xa841ac82d506d2 0x8860958c510142 0x1dd43be81050d3d 0xcec0fe892302ee)) (q (w 0x7ac280837904c6 0x5ac14480e904fe 0xb540958c510142 0xec26b849483d7) (w 0x4fc0a281b1012a 0xb540f5831706d2 0x4ac62880a102d6 0xde2110c22104ee)))) (q (q (q (w 0x7c618b80e903e2 0xec2628d110925 0xb5404a81f10362 0x2840b5813f028a) (w 0xee13b812b18a2 0x341a09fcbf51991 0x174c2bb88bd1c8e 0x4f407a80950126)) (q (w 0x3b4502835d027e 0x8f401b8063062e 0xcec110801500e2 0xec1ac82d506a6) (w 0x28413b812b18a2 0x44c628403782d6 0xf045fa85e88077 0xa24074801b0076))) (q (q (w 0x5ac1ac82d506d2 0xdc0958c510142 0x31440b580370d4e 0xf0c24c401b8256) (w 0x13f425d82d501d6 0x4ac62880a102d6 0x18c20c40378036 0x3b40f585471476)) (q (w 0x5ac2c8801d062e 0xdc00d812b0142 0x18642e9401d85aa 0x24cc20a848d0126) (w 0xd742a3849d05ee 0x4ec71084bb0af6 0x6c07584d70806 0x74074836918a2)))))) (q (q (q (q (q (w 0x5ac050812b05aa 0x188421186f480c7 0xdc03181e50166 0x3ac1ae849d05ee) (w 0xb5400e80e90036 0x6e050812b02d6 0x763c681770fe5 0x3144050809b0035)) (q (w 0x114c09a401b8256 0x31c25c85f3006f 0x18e050801b0f6a 0x91c165807506f1) (w 0xc54043803701d2 0x1ed40b5896f00c6 0xde050801b018e 0x216446d87710445))) (q (q (w 0x18b408b810b14f2 0xa5430c87510dd6 0x73c63881590552 0x543da896f00ce) (w 0xbdc0b5801b006e 0x340c24e80a1062e 0x108c0be868880c7 0x18c0c1812d0446)) (q (w 0x2840b5801b12de 0x2a4c01c8d6680c7 0x18c0ad805d0756 0x126c2be84d701ce) (w 0xdcc04a8a8b092a 0x31c3da896f062e 0x5ac050801b002a 0x108c45e88468073)))) (q (q (q (w 0x1741bc80638676 0x6c40968289050a 0x3d4063896f010e 0x7c203ac75f0f6a) (w 0x1d7c0c1808706b6 0x1d43da80c7034a 0xdc00a80710072 0xe60b580a10036)) (q (w 0x179c02e8063059d 0x24c223812d048e 0xe418a875f010e 0x1ed407a816b12de) (w 0x5403880a10036 0x12745f2401b806e 0x1f6c60b87ea806f 0x18e13088d88073))) (q (q (w 0x236203ac1db0c9d 0x30c30b40a180be 0x1264633849a818f 0x1484116860e81cf) (w 0x112417885bb0346 0x17ec21685e50852 0x1cac3a082ff05f6 0x7340ac8483135e)) (q (w 0x14346c940eb894a 0x4ae0b5835906ae 0x174c44e8e2b0605 0x2814047809109b6) (w 0x4bc07980e9119a 0x5c09581390266 0x214c4678d93062e 0xcec1a9835706b2))))) (q (q (q (q (w 0x20ec00d822f02d6 0x106c43d40f3802a 0x12241c784230257 0xaa424e80ab0dbe) (w 0x1dc4648d1901d2 0xc54051837900e6 0x8bc0b580351b26 0x1ce0798b4b0036)) (q (w 0xbdc18a86f108e5 0x25427180151076 0x3b203bc25d01ea 0x2ec03b83c715fa) (w 0x24c04687eb113a 0x974429810b0226 0x1cc04d8355188a 0x6c117816b01e6))) (q (q (w 0x2e12039c0151076 0x5d43f5810b1792 0x1ce5dd80730f52 0x58c43d80f50179) (w 0x22ac40280bf166e 0x6c00a883b045e 0x5ec3d48c8b113a 0x5ac47a817d0f0a)) (q (w 0x1ce29180730f96 0x108c4468aeb10f5 0x97c46688c9094a 0x22740c187cb09d6) (w 0x2eec0c580731916 0x24e5b5888c80ef 0x28e1be8b990c79 0x10cc05ec71b119d)))) (q (q (q (w 0xa4c0e6873701ba 0x233400a883b10a6 0x73439b80bc81d3 0x108c5ec40bd8866) (w 0xfdc118851b005a 0x1f1c05184b1095a 0x176c12b85070c12 0x74444e88cf1c56)) (q (w 0x37421980bd0516 0x1dc3f580731156 0x3a40ac8751119a 0x3a617f85fc817b) (w 0x12b430980ad075e 0x188c51884f70962 0x1cc45588050bb6 0xd1c0ac87510e82))) (q (q (w 0x2f43e588cf09ee 0x2b646680151076 0x14dc464875b00f9 0x139c2ed88ce817b) (w 0x233405e88bf1192 0x38aa056c0ad093a 0x2f6039825f0352 0x197429784230e5d)) (q (w 0x10a425884ad05e6 0x233423d88ab017a 0x2a0c18688c90a66 0x2f605688bf054a) (w 0x1041ef89591139 0x2f944e5893309ae 0x1fac039842310f6 0x18ac42980bd00ee))))))) (q (q (q (q (q (q (w 0x1f2079c8c90552 0x232422780c315c6 0x1f2a03ec0bd015a 0x260c07a80fb0e12) (w 0x1cc57185cd0866 0x19443b38be5093a 0x10471585250dfe 0x2e145f289cb093a)) (q (w 0x2f4079807d113a 0x1dc3f58073015a 0x233c5b889e080fb 0x223405d889d00e6) (w 0x1fac00a883b00fa 0x1f44468b6b00ee 0xcfc03a40ad970a 0x11943e282411682))) (q (q (w 0x261c4d7897b0de6 0x2694324864b0c8e 0x1d614980bb0d72 0x1a5c1a185ab05c5) (w 0x309205ec3090c9e 0x127c25180bd056e 0x9045a0852503b6 0x26bc4bd86f31662)) (q (w 0xa4c324864b0c8e 0x3ce0ac8750817b 0x68c120800b05b9 0x2f4c37f83430d16) (w 0x23345a082ff05f6 0x40405e8bed01e6 0xa4c46780d300ea 0x1f444680bb10a6)))) (q (q (q (w 0x5441d80770fd6 0x1d640288ab00e6 0x1a444bc8b411199 0xa4c03980751672) (w 0x1fac00a883b10a6 0x1d603e888d00ee 0x2f61d8800d1259 0x9405d899b18be)) (q (w 0x1a4436f89a51572 0x20145b582931672 0x20ec42980731156 0x223403b87eb002a) (w 0x233c03a84f300fa 0x24e03e809281e7 0x12241c7840d0255 0x4ae020864b133a))) (q (q (w 0x1b7c62f80bd0911 0x4ac35c81010552 0x223405d80730126 0x201403b87eb00fa) (w 0x5441d88531156 0x24e467807509e6 0x16341f783b10911 0x2dac24440bd89e6)) (q (w 0x1f444680bb0026 0x1dc3f580151076 0xd0c19f86248257 0x2f4095846b08ca) (w 0x25ec4ce824103b6 0x2fb4324864b130e 0x233c03a80f30126 0x22ac40288530526))))) (q (q (q (q (w 0x1f444680bb00e6 0x1dc3f580151076 0x78c2718b4080eb 0x6441a98115119a) (w 0x1d403e888d00e6 0x2db43e54093815a 0x1ae432386f30126 0x5441d888d00e6)) (q (w 0x1f446780770fd6 0x2f6252825e8127 0x233403e888d00e6 0x6441a981e281e7) (w 0x3cc27184f70f96 0x1d4467809301ea 0x1f2c271816080eb 0x233c056807509ee))) (q (q (w 0x24e07a86be80eb 0x2b437f86510d72 0x2ec03a80730a4a 0x1dc3f580151076) (w 0x22345b5807d111a 0x33424a407580fa 0x14c235407788a2 0x10467d824080fb)) (q (w 0x2b614a82510d16 0x3ce0398257119d 0x3ca095c10317b1 0x1d43d488cd0966) (w 0x138c2ed816081e7 0x1bcc3a08525141e 0x3cc44e88cf02b2 0x12cc00a883b00e6)))) (q (q (q (w 0x1f2c03a87a9119a 0x1cc31188ce81e7 0x1ea407988cd0966 0x34245407580ea) (w 0xb434940f38016 0xa4c120402d8056 0x77c0ed8178825b 0x4ce4f288d8825f)) (q (w 0x1a8a09ac21511b1 0x4f615482510dbe 0x334416f8d370725 0x941fa85ec827f) (w 0x97c36f83b1001a 0xaa4367837d04a2 0x51639387ff112e 0x97c43a87fb0c81))) (q (q (w 0x944012800d027a 0xaa436f848706fa 0x5e615486df0912 0xec421b86690401) (w 0xaa412f86df1402 0x1f7c1d087e28347 0x97a0e7c7e10fd2 0x23a443941eb89c6)) (q (w 0x103c56941f18e4e 0x5413d8216842b 0x70c16e8664842f 0x255461e81528443) (w 0xaa4375862b0c2a 0x13c08089528463 0xbfc0e1866305fa 0x1a2c1498b310482)))))) (q (q (q (q (q (w 0x2ec096423d852a 0x337c12b885a825b 0x129412b42479096 0x98621886d884bb) (w 0x18541f780b905bd 0x6120d1c1a30e96 0x1bf213bc199032e 0x20ac61881a31392)) (q (w 0x1cdc14e82a90dd6 0x1d2a0d1c43b039a 0x16f414e81a30176 0x8bc21d81cd0e6e) (w 0x9ee35c8a168347 0xa16252847f0985 0x20e441a84c31081 0xa862b380ea8513))) (q (q (w 0xdf2167c3850751 0x2ec60742d58176 0x108c5a0888085c7 0x23141a088808607) (w 0x5e60bc84a51016 0xc36237828b0589 0x14bc18cc2df0e0d 0xd1e13288d88683)) (q (w 0x22721a4ce03116d 0x10843cd4355887e 0x107c42688591056 0x13a43f7884286af) (w 0x18ac0a9837d03de 0x12b417a41ef8552 0x108433882c886b3 0x213442c88531682)))) (q (q (q (w 0x175420f84e913c2 0xdc11742c9820a 0x1b345f98952806f 0x12745f28cde86d3) (w 0x84416e866e86e7 0x14c445085ee870b 0x210405d815c8727 0x234a1d4c8b71016)) (q (w 0x1c2a181cb410606 0x107c21082f5095a 0x31840ee815e875f 0xebc3338de10bfa) (w 0xa4c2ed8a510452 0x4b40d9856283bb 0x138c07a878e8763 0x2ac1e0c25f06fa))) (q (q (w 0x2f94227849d15c6 0xf1e05b81548787 0xcf2201c5cf045d 0x81452885a50bb2) (w 0x24e049837c867b 0x103e05d840d894a 0x1f6128807d06f9 0x105603e80b705bd)) (q (w 0x8ba21bc0bb0125 0x111e1e1840f881e 0x23344698dd111b5 0x119602f864c8893) (w 0x1cba233c73b0b05 0x13942e185c10b0a 0x9c5a184d30652 0x1bac0ac87410052))))) (q (q (q (q (w 0xca61528a830552 0x4141b588970c39 0x32441f88c3c88e7 0x54a1f8c009031e) (w 0x18440a9447b809e 0x1bac08281ee891b 0x12c430941ef8552 0x1d442748257095a)) (q (w 0x10b42c6449382b2 0xc741ba84da8933 0x176c322860b09c6 0x25fc117437581ea) (w 0x2ec20144bb8866 0x27341c644038156 0x24ec3d384b9098b 0x13ae0558839015e))) (q (q (w 0x28a279ca751681 0x141e2748257093a 0x14362a0853f0c15 0x1d8a28bc45514f5) (w 0x185431e85e50962 0x13a423f849304ae 0x1486289859a8a37 0xe544be80b90941)) (q (w 0xaa437586df0742 0x195c2548ada8743 0x118c0a68053009e 0x53600d822f09a6) (w 0xf4e28883d307ea 0x195c1ea80b9027d 0xaa4375877707a6 0x6c11782a51506)))) (q (q (q (w 0x13c16f8128827f 0x1b7c31581570e66 0x2fbc09f814c8253 0x8bc25283a1083e) (w 0xaa437586df0036 0x53629382c2827f 0x220a1d0c053078d 0x16d440643c78a0e)) (q (w 0xf4e0cc819d100a 0x76e0ed81970441 0x88643d81310f7d 0x180a1eac9e112d1) (w 0xebc45244638aca 0x1ffc0ac807d0de6 0x228c4398901112e 0x1bcc164407d9202))) (q (q (w 0x211c222815906fa 0x11ea03ec07d1096 0x22941d7841508d6 0x7bc45187ff112e) (w 0xaa431581590de6 0x111605b80150593 0x11144398ba1078d 0x211a23dc07d028e)) (q (w 0x11ec3fc884b06ae 0x21ca03ec01500fa 0x24043ff889702ba 0x337c09e884682bb) (w 0x1f411780bb02ba 0x57600a8c0e80fb 0x2c11e407d80fa 0x9047358ba10ffe))))))))) (q (q (q (q (q (q (q (q (w 0x9441be890111e2 0x25ec154862b028e 0x57a1abc293054a 0x67c17d85df11f6) (w 0x21d407c8507069a 0x1aa433184451102 0x9c2cd82fd05ba 0x2a6c45e8199044e)) (q (w 0x25ec2a581050dfa 0x2dc14982a50e72 0x57c164887282bf 0xd5c05d80b7045e) (w 0x1f603e854b002a 0x36417c82011021 0x211c210841f0742 0x21343fc88591096))) (q (q (w 0x1f6154862b00fa 0x20ac41781ef1065 0x1f460740d9802a 0x1dfc0ee407d802a) (w 0xa0c10882cd09e2 0x10416882650cda 0x6640fe8227004e 0x51c54d88bd02a6)) (q (w 0x1d443a086f3016e 0x25ec154862b0fae 0x236a0afc8d9054a 0x108417985dd0bc2) (w 0xa742e4836b0a82 0xa9439c84950866 0x17242ee88da833f 0x11ac496858d05ea)))) (q (q (q (w 0x97c1a48421100e 0x107c0cf849d0846 0x2ac2a5815f0202 0x1d042128293016e) (w 0x57e15287390fae 0x6d4116842304f1 0xf7440b87430cbe 0x404365867d073e)) (q (w 0x96420f846b06d6 0x19ec0af805504ee 0x152c1498295084a 0x2b8405b80bb098e) (w 0x57e03e80bb045e 0x65c133823d02e5 0x14c46c82410366 0x14644bd80410092))) (q (q (w 0x152c14982a504a2 0xb7c1d7885a8093 0x944379804f00a6 0x21643fc884d02b2) (w 0x2aca024c15f0092 0x10cc24a84d70226 0x2204441835f0e36 0xa9439c88470526)) (q (w 0xc62027c2950c5a 0x163c2e3852b040e 0x21d444186f50452 0xa9439c82930ff6) (w 0x8bc027879c80a7 0x51c05580bb015e 0x70a027c04900fa 0x2c17e866300a6))))) (q (q (q (q (w 0x9b4120802505fe 0x25ec027825106fa 0x211c3fd8293054a 0x1262a580491102) (w 0x108c27181611cf1 0x2ac3c4849d04be 0x2ec117804900fa 0x14e73b825e809f)) (q (w 0x1e2424e804f0226 0x2ac05d822f0b9e 0xfa2027c07d0092 0xea20afc44f0616) (w 0x57c117813d094a 0x1f400a837d01ea 0x4f6027804915c2 0x2acc24e84fb0885))) (q (q (w 0x8bc22783c10f1e 0xdf407a8c6f081a 0x13c09e8881028e 0x902024c07d0092) (w 0x13e1498b3103b6 0x1d6a024c04902b9 0x10cc14985cb0a4e 0xa9439c80ab15c6)) (q (w 0x1394217879e80fb 0x1f442587750206 0x1ce414e80b700be 0xfd45718433054a) (w 0xaa4315815304be 0x127405589cb0082 0x12405d822f17ca 0x17142ed8bcc80fb)))) (q (q (q (w 0x39ac03e89d50a4e 0x18ac39c834902a6 0x56415482a50e82 0x10cc24e8147002a) (w 0x272c0208be515c6 0x12405580bb045e 0x2ac05d822f126a 0x12940a2407d8092)) (q (w 0x10473589cb045e 0x1f4024825106fa 0x1241d381ae827b 0x57e36681ae82bb) (w 0x1a3c056829306e6 0x4f402482510082 0x1a6418440ad80fa 0x205c0978599056e))) (q (q (w 0xa4c59882091016 0x8bc66f84a5094e 0x104347807502be 0xa54128897b0cf6) (w 0x4f40ae8049054a 0x1f605688d900fa 0x2b600a81a31065 0x27f40ca80430ee5)) (q (w 0x17ec17b83b901da 0x27c23c85d90bfe 0xe8c1c684850896 0x106420d83df071e) (w 0x48c3fb88350082 0xc5c3ae409f802a 0xe8c04d86af01da 0x1d0a09ec1910836)))))) (q (q (q (q (q (w 0x30220aec65f038a 0x4f40ae88d900be 0x4043dc82fd0cc6 0xfd404f8153124e) (w 0x13cc5a0883b09c6 0x2e404080ad135a 0x101c2a581470156 0x1f5c3a086f30fee)) (q (w 0xaa436f862b1056 0x2f9411782950cf6 0x5442080490246 0xe3c0d7409f80fa) (w 0x8bc04f89ad0d9e 0x1f4024812317ca 0x2b54421407d802a 0x138c0b0809f8f72))) (q (q (w 0x540ac86f31682 0x20cc23f8842815b 0x1f405680151056 0x2b611780151082) (w 0x2b409ec45315c5 0x2b603e80490156 0x8bc1be840d1861 0x2404419415d9082)) (q (w 0x1f4056815d077e 0x1d2056c0151056 0x145c45983cb15ca 0x1c7402080f50832) (w 0xdf40af8ad111b6 0x12422381cd04a2 0x2b411780bb00fa 0x67e206885882e7)))) (q (q (q (w 0x5cc024807d0785 0x124252815e82e7 0x6be05681a38176 0x70e0d983990905) (w 0x5cc48081af1145 0x5ce056822f0176 0x216405681a3045d 0x2ac09e417382e6)) (q (w 0x1274056807d02be 0x126024817317ca 0x274c34982df198d 0x1f60e6871d0412) (w 0x2202056c4771199 0x114424a413d87d6 0x228a0d1c0ab02e7 0x6be2e388a50bb6))) (q (q (w 0x13620e2cafd0789 0xe3c49841db871e 0xc041d68a0e83bb 0x228c3d088a50bb6) (w 0x261c11041ef972a 0x7e2103c9af138a 0x12745bf835b0136 0x6940f986cd06f2)) (q (w 0x157c6a28563034e 0x1c400d816b170e 0x1ca0d2c0150092 0xbdc0d241a78cbe) (w 0x2ec0968b310366 0x8bc152897b0a6e 0x5402480710036 0x1b345d980ea83e7))))) (q (q (q (q (w 0x21641b9885510b6 0x8bc0f9884d0ff2 0x5402480710036 0x10ec46b41f38a6e) (w 0x2ec1c786cd08de 0x212c1b9872683f3 0x29ec07287e68423 0x6ec0da84330572)) (q (w 0x1ce409685cb0b8e 0xa4c152826d12f6 0x1b3455642218176 0x88411ec07106e6) (w 0x149c038801b045e 0x236402480150c86 0x25ec1d841f383e6 0x1c400d822f054a))) (q (q (w 0x522110c0150092 0x171c44f82b902e2 0x6d411085271c52 0x4b459881970376) (w 0x16f44bd80bb0526 0x6c11782a50e72 0x84400a804900e2 0x5403880bb03f2)) (q (w 0x7cc024801b045e 0x17c60c414991b2 0x172c2198a7b0076 0x6cc0d285270a6e) (w 0x25ec39c82f7025a 0x51c14982a504da 0x8bc00a80710176 0x6960a480490036)))) (q (q (q (w 0x17c0528bc504c9 0x1dd44c584650506 0x8f4247881302ee 0x5ac0a38015034a) (w 0x29626381490092 0x263c23284750485 0x397c628805f1852 0xf945d48cc10776)) (q (w 0x6ba0a4c16b0a6e 0x88429381a59c52 0x7e439c82110526 0x5403880bb054a) (w 0x294024801b045e 0x197c29580e4814b 0x19ec1528739024e 0x6b41bc40e5852a))) (q (q (w 0x171a0d6c26b049a 0x197c072852b0572 0x6d42358707035a 0xbdc176812d0376) (w 0x25ec39c867b0c5a 0xa9414a826d0296 0x152c0a3829303ee 0x5403880bb02d6)) (q (w 0x294024801b045e 0x2a42072c0a515c2 0x35141ae801d0a4e 0x6cc0e3827f0506) (w 0x1ce431682f7025a 0xa9414a826d12f6 0x2ec0b581470526 0x6c117801500e2))))))) (q (q (q (q (q (q (w 0x2364052804915c2 0x1c1c3e140a581ca 0xc8c23581ff05ba 0xa4c45e86e10dc6) (w 0xa5431682a50e72 0x1d82072c1bb032e 0x6b407283fb0296 0xa54316867b02d6)) (q (w 0xa4c05d826d05ee 0x8bc152897b025a 0x39600a80710036 0xde45a583151acd) (w 0x640418139006a 0x2b456987b0806b 0x11245bf807b0602 0xb0c2938035010a))) (q (q (w 0x9ac5f483cb09aa 0x5840d384fd09f6 0x19ec05d816b0296 0x8bc0e6871d052a) (w 0x5402480710036 0xd6052836311b2 0x10432683870cfd 0x8bc05d803512a6)) (q (w 0x5402480710036 0x119427d8160806b 0x12201ac0a5006a 0x2c743c240ad857e) (w 0x5841dd84e10a4e 0x5dc35684551166 0x2b401a801d0076 0x1240a381cd0e3a)))) (q (q (q (w 0x225c1aa401d814a 0x41453485d505da 0x6c11780bb0296 0x14fc1f983ee806b) (w 0x14b420e8d050d9a 0xb7c03e87050796 0x152c188819b0b32 0x14402081cd0e3a)) (q (w 0xee05d8953009a 0x28a2056c2f71671 0x4141c541398826 0x1cc01a803a835f) (w 0xee038801b045e 0x235c07586cd08c5 0x175473582ed112e 0x2ec0a5810514d2))) (q (q (w 0xec00d822f00e2 0x235c56c82ee83e7 0xf8432c83cb06d2 0x2ec29882a90dd6) (w 0x1c446c803b03e6 0x12400d822f002a 0xc3201dc01d014a 0x106c120838f0ab6)) (q (w 0x17c14182670366 0x1c8a0f9c2a512f6 0x254c25280410d9a 0x51c0f981af06ba) (w 0x8bc00a80710176 0x29401d80490036 0xb2c2e8401d803a 0x6c416982a306f2))))) (q (q (q (q (w 0xa0c133898f0392 0xbca01dc53100be 0x317c1e7853f093e 0x10cc34a8d050722) (w 0x1b54270852d1552 0xdac23583cb0e0e 0xbb43a181bb00fa 0x2ec07a814b0202)) (q (w 0xaa436f80730412 0x73438e82950cf6 0x1f6263801b045e 0xf4c43a843f1105) (w 0x1f40ddc0cb0e5a 0x18ac03980bb028e 0x152c00d822f0552 0x1c446c801d014a))) (q (q (w 0x6ea03ec0150092 0x18ac05d8147006a 0x1f400d822f0552 0x12400a807100e6) (w 0x61201ac8d9003a 0x2e1c0d982410642 0x52c63d83e3071a 0xa944bd80bb01ea)) (q (w 0x6c11782950cf6 0x175c04880f080fb 0x9040df828b05ee 0xe345c380190366) (w 0x265c29883e30a86 0x1cb460581750f3a 0x5ac0a3807d12a6 0x18ac29888d90176)))) (q (q (q (w 0x8bc152897b0552 0x1241c980710036 0x540528035003a 0x1f608289688033) (w 0x220c56c83cb132d 0x21cc15486eb0a62 0xaa4315807d0e5a 0x8bc00a80710176)) (q (w 0x236400e80490036 0x6600c80a5006a 0x90417b81b3038d 0x18b4152897b04da) (w 0x127c2084035852a 0x1384219846f18be 0x161c1e583cf0a7e 0x2ec0cd83210b16))) (q (q (w 0x73438e82a90dbe 0x149c34a810101ea 0x1c7403988b30642 0x1c400d822f039a) (w 0x3c617b8b6080fb 0x6cc0fe81bf064e 0x254c020826704ca 0xa944bd80bb02d6)) (q (w 0x6c11782950c5a 0xd20ddc01500e2 0x6ec0b580bb00fa 0x1c400d822f0f82) (w 0x6400e80a5002a 0x1f040dd89e90092 0x6400e8049028e 0x317c0768b7e8033)))))) (q (q (q (q (q (w 0x202421980910116 0x9040df828b05ee 0xaa415286df12f6 0x640e288b50366) (w 0x5403880bb02d6 0x294024801b045e 0x2b9409c4019803a 0x193442d8be90796)) (q (w 0x58438e84fb09fa 0x30344298015039a 0x640a38813014a 0x10cc03d401d8092) (w 0x3ac62f85f500f7 0x213405d885919be 0x8bc15486df0ff2 0x13a42ac807d8036))) (q (q (w 0x1c400c80a50b3e 0x212c42d80150092 0x644298855003a 0x22e17b826c803b) (w 0x26c047828b01da 0x28a204dc5310bae 0x26c219846f071e 0x5403880bb02d6)) (q (w 0xf841e2801b045e 0x51c409848f0a62 0x29400e80190092 0x2ca00ec01915c2) (w 0x214c03e867901e2 0xa0c00a807102d6 0x216442d80a510aa 0x5dc3ba801d19be)))) (q (q (q (w 0x1f6024801b0032 0x7403e803b15c1 0x5ac00c81770eea 0x210a00cc0a50092) (w 0x20ec41e8da50b6a 0x8a4463401d98b6 0x1a740cb81bd114e 0x82400e829311f6)) (q (w 0xa5433d82a512f6 0x7603a80150032 0x1c407281bd0259 0xee00a801b045e) (w 0x126089845509c1 0xf2c0248d170ec9 0x74421859f0b12 0x82441e81cd0e3a))) (q (q (w 0x12600a88d900ea 0x1f6453843f118d 0xc742d7850d1175 0x6f4138826f0482) (w 0x4041e9807d18ba 0x1a6425383088137 0x1afc206812f140e 0x201c3ac88d50b32)) (q (w 0x1d410480150136 0xa944bd81590ea2 0x2ec14a862d0cf6 0x2fb402886b901ea) (w 0x26e46c82a90c56 0x296138826f0b5d 0x6a4117809b0091 0x6429988d9003a))))) (q (q (q (q (w 0x26e03e88c08093 0x2ce10485ad05da 0x6f41358dbd037d 0xcec04d80e598ba) (w 0x52c1888c170336 0x19ec152897b0166 0x54038816b052a 0x12404dc0710176)) (q (w 0x14cc00a81a9045e 0x236400e80750032 0x11fc283822e803b 0x12661888331086) (w 0x10fa059c015003a 0x29a42ea87ff112e 0x14ec2a84113820a 0x2a0c03e80a50a7a))) (q (q (w 0x824302819b054a 0x2354283889e80fb 0xb6c026807d0273 0xc440a9822f016e) (w 0x18ac08986b906fa 0x1d400c80b30552 0x8ba00ec01d11b2 0x236400e801b0136)) (q (w 0x7603a8019002a 0x172c53e843309bd 0x2b4c190831f0796 0x3d441c8c5b084e) (w 0x53c170871e80fb 0x6a4117815d135a 0x20d403a810100fa 0x5643a8883d0fee)))) (q (q (q (w 0xa9439c82a90c56 0x6429981cd0e3a 0x30ea03ec0151086 0x7403a842703fa) (w 0x6400a883d1072 0x1a6c183409b8082 0xf244b0871f03be 0x94c42089ad17f6)) (q (w 0x54c04d81a9045e 0x1d4421859f00fa 0x1cac41e88351072 0xaa431581590ea2) (w 0x1f600c80150a66 0xdec15d856b01b5 0x1ce454183250b8e 0x2ac14a862d054a))) (q (q (w 0x5403e80488137 0x167c1ba88c480fb 0x5643a88019118e 0x10f2059c2a50e72) (w 0x36e2e585c708ba 0x11ac36a80b30a52 0xa9439c80bb016e 0x2ce1e98293020a)) (q (w 0xe942d0820508e1 0xb7402785290b8e 0x94459882410016 0x25ec12583d30166) (w 0xa4c08082a50e72 0xa9439c82930f9e 0x64462404f8032 0x138c21483828167)))))))) (q (q (q (q (q (w 0x162429d83cb09ba 0x1c740ac87510b6a 0x19e2089c59f039a 0xc8418f82050e22) (w 0x404152897b0226 0x2ec35f84a3081a 0x1d41e982ef01ea 0x2b4407a80bb0d7e)) (q (w 0x2ec20686bf0166 0x14cc02781a9045e 0x6403e801d00ea 0xf642c4404f81ea) (w 0x16340e58423063e 0x1c740ac87510d96 0x2ce2cf8897039a 0x94400689d11cd5))) (q (q (w 0x2cc23580b70382 0x29a42ea87ff085a 0x414080804f120a 0x1f41528a8300ea) (w 0x15cc074404f8032 0xcfc30e88c50bb6 0x14a446088a7118e 0xbe400186d301b6)) (q (w 0x2a6c1138199041a 0x131c0d488bd0526 0xa9439c81590e82 0x141c46340b3845e) (w 0x1d3412f40e99136 0x26c30e849d0372 0x171c2cd85410576 0x2a6c2948227041a)))) (q (q (q (w 0x1ce454188bd0526 0x26e1be80b7054a 0x166168863700b1 0x16401480270b11) (w 0x54c0e6871d0b3e 0xbca089c2a90c56 0x12c425687630a42 0x22ec30a88db0986)) (q (w 0xf4c04d8113114a 0x1ae4375824b00ea 0xdf405b82a90c56 0x2dc05980e90272) (w 0x13c35c837d045e 0x18ac00e80750a66 0x13e00c807d0552 0xdd414582c518bd))) (q (q (w 0xa0c4628035094a 0x231c46087830b3e 0x5ac03a85331136 0x8bc05d801d02ee) (w 0x1b7c0ac875100e2 0x6c15287390552 0x41400c8015009e 0x8141e585f080fb)) (q (w 0x65c219871109c2 0x14a409685cb0b8e 0x1c400d822f0526 0x22cc08080f5002a) (w 0x14cc152897b0e72 0x1f400c804f00ea 0x225c1508e6a8137 0x2ce53485d50ffe))))) (q (q (q (q (w 0x1c4117807d0136 0x41400a804f0036 0x1e0c14181ba80fb 0x2a6c51f812c8137) (w 0x254c02082a512f6 0x1a943c541398176 0x1cac0dd826b0506 0x1f40bb809b02b2)) (q (w 0x7600c801d009e 0x14d463d83e50c4d 0x189a027c8c101ea 0x20e4462840f0812) (w 0x3d40278019002a 0x7400c89051182 0x108c37a84c8809f 0x28ea03ec0ab06fe))) (q (q (w 0x90402081b31832 0xa944bd807d04a2 0x16203ec1fd0526 0x4b40cb800b8016) (w 0x92c03e822f17da 0x25ec154862b0202 0xf9410b83ff054a 0x14d407a8c7b07c6)) (q (w 0x234a02cc01d0032 0x235443e8415075e 0xf9402c8807115e 0x40407a801d18f6) (w 0x643eb86f30a6a 0x10cc12285fa80b3 0x159c38d85db0186 0x1d040278e6b03de)))) (w 0x5415287390fae 0x1642ea8a690526 0x7d820a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118210050277488),(1,220454363152390),(2,8701401335480732963349955216662553),(3,15168135282),(5,4169171347683976273930),(8,12618090910408166268950),(10,183),(12,15503671327),(13,1761313),(14,128655343181855),(15,8634112174271495790734),(16,1794160),(17,1302640),(22,58830448975883),(24,12618117929805699014681),(25,12618117938602933084182),(26,53199193144077861693833238),(27,127007485272150),(28,70729023347852956301246490),(29,11437499272095817015327),(31,927825091356991543),(34,102815008759953),(36,65893320177480281373278239),(37,69520835506133846121111594),(39,6862648195019685748763),(41,927827291051507744),(44,4442308269789077609326306828476443),(49,792727004046802990),(56,12214255649),(57,15704342561),(58,1917034),(59,120411020517535),(60,93696215596118192817561625),(61,36574212297353739012333590),(62,4361178631374470927630517823332379),(63,127006882013353),(64,69823436008529866393845783),(66,14698537072),(69,101708516966422),(73,8080070268882895757334),(76,14698373232),(78,102816082419832),(79,106392187443558265813123104),(80,113809185431598),(81,65289926773522866186215450),(82,2292159891054181044835429782732806),(84,117657945636893),(86,11437814539463432749087),(88,12987453666284765151264),(89,4422025838423838974736138588381211),(94,66526628208672),(96,113643639274792354224857144),(98,11745353873),(99,1035946125620879474),(100,539798078045809644264378564641),(101,62265509385714092705267734),(103,14698135664),(104,837753103238774817),(106,134154915864690),(107,66526627758105),(108,8043708259918808350751),(109,111838108831314865575084082),(110,118761685926041),(111,11437526309087280939033),(112,4169428061659701960721),(113,968376734893424754),(114,51513710589879608631645259159558283286),(115,968387732626915470),(116,69521278376587312035520538),(117,2535600816101957642308332955123745),(119,932347938948333688),(120,96767761162297),(121,517972787932028935),(124,3689758674745876013085),(126,1053905542240329827),(127,1360113478899384334),(132,3122226844069063249712495222002964139801231375),(134,8523238031402942586995),(137,2535581007245800227221626912194566),(145,119309226369078),(147,1360113478899417102),(148,71282163691516434097740885574375653398),(149,17614299410440977953203345825040949275),(150,93695994163116321102151711),(151,1360118426701742121),(152,940939013525403961419945697309),(153,12550774830),(154,102815948431406),(155,10671571097),(156,52894747751122586455760922),(158,927825092095434830),(159,38217759305424247794047677438665941018),(162,65890700316498841330507798),(164,571996912770715062834580840481),(166,116562326339683),(168,1288047087694594070),(169,1288047087694594062),(170,1288047087694561294),(171,1288046537603203086),(172,413),(173,788217356233130129),(175,69823103431138356519755798),(176,120960977182834),(182,503637011892226689829007205183768970215430),(183,276895188119542529707702894009510433681369394770706466),(185,120411020517526),(188,569514681957248100459239170070),(193,10671595673),(194,1360112928808026126),(196,353),(199,517964540790104090),(207,66195551204541422834540566),(209,120411020517399),(210,916141519771542938264768274482),(211,91282532722869768208785422),(212,124259512541298),(214,777481961162144929034837286951),(215,8043428966921513721883),(216,12081004712),(219,86446239720617418101612566),(220,13208413748962376736809),(223,1396146674501730326),(225,8523287541306391724071),(230,416),(231,569518312424578215683681878046),(232,120409074057373),(233,247606143921333798935885725702),(234,539789615011368220744575352854),(235,5755947167478973161532),(236,563012083009683516),(237,571996606923162335193040363542),(238,846816880670992988658742263895),(241,8117414171977224265882),(242,995415378846400626),(243,4612231017211802509372),(244,179772432924678),(245,14831779872),(246,1040455770481934478),(248,846820508149536170096974290966),(250,6826088033726422458510),(253,37783396492986988374745143),(256,1747451637243011144),(257,32342455257719094366240774),(259,1032512722525215793708379258939),(261,6862832853051513225232),(263,2140029502325308604422),(265,14905446625006609326090),(266,896306371543924375888534757391),(267,129208052736173),(270,563013732679901276),(273,1277980),(277,10688513161489111981268767336894274006150851846171),(279,1753174),(280,19109802600157536914418208596644020230),(281,120410684514446),(282,13825671192),(283,409845160357371918),(287,1396146674501828646),(288,1396146124410372118),(289,66800678579997442506408084),(290,115458788237401),(291,981902378993664032),(292,1941645),(296,17594266599438),(298,563016481593032760),(299,68725584363552),(300,355810211233259546),(302,563016479982411808),(303,6174736416),(304,34155032303373048438931462),(310,30790016974870),(314,70730646598314587626815536),(315,166029410197518),(317,470998320466051795553780915749505871372314),(318,6899870500373311791134),(320,1040427732532715665),(322,20106885910747251276208120742554107935),(324,569507428771373394846848303136),(328,2332732150294538076734308196016134),(330,432),(331,4206118886174890213382),(332,851272699087028240),(333,6288079354822128305727094372368439),(334,203417369329699),(336,2535600816101920748820185536020513),(337,12148170866),(338,420),(339,1058472368820052110),(340,428),(341,12550824050),(342,87421510402193),(345,8486344543255389225080),(346,424),(350,8043298378478862655513),(351,10469253151),(352,8043600154840147886167),(355,65591162518627196704292979),(356,539796866168069571746308808710),(359,117661570277575),(360,218255339896838),(362,391843406298734618),(366,222653386407942),(367,224852409663494),(368,1012721393541430119660534218762),(369,927841584635174935),(370,856725236946700783730016108570),(371,842274297200484497),(372,111229809129357254522101808),(373,981871590386663514),(375,14362312793),(376,1824012830304206920),(377,1747451636638908488),(378,1837523629186318408),(380,213857293385734),(382,216056316641286),(385,1585380324706803744),(386,9664692337),(391,788217356300238993),(392,481917599077490714),(393,981863889711595552),(401,1414163272303001642),(404,90553455138721376729238961282622902478793427701063691),(408,7261870225915882372859095769604143),(414,940943844211168035737010921517),(416,4206335084794386399238),(419,96768432914478),(420,25233760344),(421,563016481593196573),(428,15053088154683460649032),(430,86871083253793),(432,12685107368),(434,1012721392360838498943123038222),(435,3689758668148806246429),(440,129207784415402),(442,7708231791210006797421539622346779),(443,963870386419859479),(446,17594266632214),(448,1058448728514617486),(449,63140865398124028221031242144504447048),(450,32038231518424479794544646),(452,12618090910408098897945),(454,14228750536),(459,309519165997517732022256468002),(461,12027664488512367419398),(462,12027736546106405347334),(471,123323420671536547930693664),(477,8671010167668145250461),(479,986406528108871734),(481,69823546725036846611693599),(483,64987363272715135667658778),(486,14942272545964605792262),(490,12987489725868378095648),(493,12175328513094859710474),(500,1053962723422486682),(503,1837523629521952844),(504,3858185466848698294028083097479201133080797199),(508,1558295504352665629),(510,118761685508210),(511,129207784276138),(512,4665494006918778561878724394213398),(513,8080367521303252688919),(514,120960977199218),(516,8670956121173276180594),(518,8080218887670598983702),(523,113813011087375),(531,4612203994514123972650),(539,8080070268884439269407),(542,1522266157846528083),(544,995410979054829682),(550,13356005721448724906026),(551,120410953375858),(553,14430134386),(554,14698569842),(560,819705165866516512),(563,579425459663894030720105799722),(564,104580717454789896468922394),(565,15089702383366206349318),(567,47834259308566),(568,517973337956999210),(569,4421711386238358975924283461820422),(576,127008761127078),(577,66527433523256),(579,1540279456911474710),(580,1540279456911376406),(581,517972787932479526),(582,86446867058562749476102170),(584,91277847249875045982674961),(585,309521584107537497797025292320),(588,1837537375028019293),(597,4237642504136466491770432380115204790121078818),(599,299611715936415142285970522137),(602,15089589791726120427526),(603,297135835857889432578000748568),(604,968391028141899890),(605,12618536832744187748377),(606,837755302262030369),(607,108205723553268118529196070),(608,8043492048657747632158),(609,307045703955184262902748741664),(610,968390482010407054),(614,1558296054712647754),(615,1558296054712647706),(616,1558296054712582170),(619,119311441690777),(627,544999334170386520),(629,39050737862767529169879832186316906519),(633,106394143082204136831901728),(634,86444911428943329501315163),(636,1002817873374779577945752330262),(638,121510733349021),(639,856716772695067061192363753550),(640,842269898684211353),(641,69519949954314326900072490),(643,7932662951678455308314),(644,12987435655186334015520),(645,8486322008206566809616),(646,208915598712892),(647,981870486713802783),(649,12765628834200420605963),(650,124256894992498),(651,1058466322848104562),(652,355810211233259542),(653,170161290346377504009579305771653767880730),(654,85771571404816),(655,103367400738063144695619599),(658,193520221224992),(661,194620672491619),(663,194621209395299),(664,129208120270962),(665,15705358563),(666,15436898419),(667,15705333875),(668,511805451490984386646572047264783700131874),(674,1053945128820097138),(676,995413729243398294),(678,11585118278274758623261),(683,9003060573691461648498),(684,68727262249052),(692,50180385232885341968731617219062284294),(695,1035927979517403175),(698,13282160193960348811304),(699,563016481593065532),(700,117655462436947),(702,15638003880),(704,108206498447123605403295782),(705,70730646877534465519370282),(706,113652235457531251960594505),(712,14832845001),(716,1823983689890258959),(717,14351814606019314769930),(726,463901001343385614),(727,247605841542286926641138581510),(728,15906472108),(729,12987219480201706864670),(731,995413729242972310),(734,1666451723256750181),(735,563012631691485213),(746,981886981669904411),(753,13651153627726985224245),(757,931043344219167655751412547668),(768,1053929182612791326),(770,26391433527334),(771,102815746965618),(778,6107537434),(780,1035894442466934840),(781,544997684231733304),(782,14315123789751604543522),(785,68725382578205),(787,126457662546022),(789,3514655),(790,3547451),(791,927827295346589784),(792,129207784661197),(793,7343088965789655503642497999257626),(797,797233351512825880),(798,50583642456090),(799,981897974370271261),(801,8670987648569691291822),(802,563016481593196636),(808,3547423),(810,120410080764018),(811,463919145969901590),(813,1035927977369919527),(815,11142315338119512449038),(816,842274296999182481),(825,3219811),(826,8633859946850014077069),(827,11437526291494759424041),(829,3547439),(832,213311967363089),(833,111611974221965),(834,17531416866987304116371462),(835,8671010166568365187224),(837,3547447),(838,103366643630194),(839,129207314800782),(841,58830449360938),(842,13356496664934795034666),(846,6288294709540321106910483858055195),(847,32989308600346),(848,56826191963904516446953612),(854,86871083188257),(857,14698143897),(858,88521290522654),(859,486447589735653418),(860,10551929453568162258970),(861,1179772),(862,103366643654770),(863,8080367507011749019670),(864,396364600662482975),(867,3187019),(872,3187027),(876,23575750736071234615853062),(877,1058472918106128498),(878,648584874647511056),(879,3514711),(882,927827294809686048),(883,63779392602162),(884,4612167953620597448730),(885,3514715),(886,990912328102273181),(887,299615342713873994420368801832),(890,113257550340174),(892,113259898961952),(893,4612231017210124361753),(896,12617998487),(897,981871590386171934),(900,102816283861146),(902,56826413126651923451830359),(903,1058466873409683661),(905,4612231017211802493020),(908,10551749296938616569873),(909,13651153631026661179442),(910,3416427),(911,15053106176229534007328),(912,3481963),(914,68725382553625),(916,522480784801194034),(918,10551893420373029634070),(919,59485062437019639940397353020015870024),(920,3481969),(922,4243165518152532975645),(924,3449203),(927,1053945129088696474),(929,11142315338119445266446),(930,104579721240502737086144538),(931,128657021952174),(932,70730646787462470421659686),(933,2332729671694228797331117286088726),(934,14630715485),(935,963872585039945786),(937,66528306159728),(938,86441553801710807428620317),(939,14020376745076430102620),(941,127008761372879),(943,118210050654367),(956,311),(960,57181517660198),(964,986407080079573106),(967,990912328974418034),(970,62265435778930713914105888),(975,30226244885683268952866822),(978,1099006964489633906),(982,120960977428594),(986,118208171557017),(995,68725584314442),(996,127007485706326),(999,13651644583309428523058),(1003,3383355),(1006,86871888494625),(1015,1062180664589825552016178667543),(1018,17780452912392088357414299801762390045),(1022,12550660253),(1028,1058472920119394418),(1031,563016481593196635),(1034,86871620124705),(1035,481918149437308975),(1037,1558295503815794717),(1038,5608458773932340879376),(1040,95118293139601),(1041,1058466323385409693),(1042,7018293144695921463842028973703194),(1043,3473467),(1046,5829716119477885009950),(1087,124259243876466),(1090,7261682063566961941832633420562511),(1091,1058448728514576498),(1092,463901001410535438),(1096,102816485163122),(1097,102816485294194),(1104,129208119681138),(1108,1585380328733376544),(1113,15168397426),(1118,517946946456313882),(1125,118210050777247),(1131,119852807954519),(1132,1425454),(1135,1687672),(1137,196819561537571),(1138,11142342353119804121105),(1139,108203325485551235583762470),(1141,126454038577241),(1143,10201464921),(1148,1585335794216992797),(1149,4243233054552609906714),(1151,127008023109787),(1153,13872496542763753201752),(1154,8486484160886587252763),(1164,103366957998188231465033759),(1167,15436218470),(1169,10604380190),(1170,33853022344527157685223464),(1172,3481959),(1173,846820507706706249576388157522),(1175,1058466873409683663),(1176,846816880043695580120248672326),(1181,129206509478030),(1183,11142297321521979711530),(1185,12214255646),(1189,108206498447133502014808162),(1190,10738720910),(1192,13892116495),(1193,247715023680618510),(1194,12765664862997775466522),(1197,8634112156672665083962),(1198,99516473909392),(1204,14631419994),(1209,932341340871843994),(1211,12765664863547799822362),(1212,3514721),(1213,3449143),(1224,3481903),(1225,1058472916629209118),(1226,247614002861602096447494873094),(1227,1058470170803519662),(1230,3449175),(1238,117659958714422),(1239,3416445),(1243,102815075917977),(1247,932341340804694166),(1249,120407261962390),(1250,3416411),(1255,8117414155484147122321),(1256,13208413754460270542886),(1258,8523413693780991590574),(1259,8633787858466026315806),(1260,113810192195729),(1262,103366643630231),(1264,1585335794418778144),(1265,102815746990234),(1270,1058466322848145553),(1276,14630912090),(1277,8486484158686758821927),(1279,8633923006042299809964),(1282,16443449524),(1287,1693419988129865753),(1288,86869271273502),(1299,5829855740959857762334),(1300,1040455772025569454),(1302,13208332681418425950255),(1304,1711436585663037469),(1308,13872496541113814548536),(1309,1687696),(1313,111833681639768119432634418),(1316,120410953302203),(1317,116009215451293),(1321,120960977617083),(1324,96218677321870),(1327,788217906391629969),(1330,1058470169796796570),(1332,981886980864598043),(1333,13651113095330943262770),(1337,120410952958111),(1339,927808051544481870),(1341,1058466323049865370),(1342,14020088508102268911676),(1343,120960977199255),(1345,3449191),(1348,113813010899103),(1350,1035946125889749142),(1357,517946396431958042),(1358,102815948423322),(1366,129207314800838),(1368,101166680875153),(1369,120410617782426),(1373,12027678003709698695174),(1376,1053962723153895598),(1383,986391685037965471),(1384,14362214489),(1385,13356005721448725102666),(1386,12987070844371237863453),(1388,1558314196654440474),(1389,2028466291749516060052333485178886),(1391,792717656788664456),(1392,13825949754),(1393,1040449725517127830),(1396,120406993240097),(1398,1035914785915191329),(1399,684626314170916880),(1400,8670987648019868377263),(1401,10552501410720838311962),(1402,986376289995956366),(1408,199018853261347),(1415,1711436585662898236),(1420,1053962174002225353),(1425,8707921672960638042284),(1430,1540278906014588953),(1431,846779545021571226),(1435,113810125013137),(1438,13208413754460270772294),(1439,113811198836895),(1440,1585333595462623264),(1445,103365435662481),(1449,129207784677578),(1451,129207784538314),(1452,1540278906819895321),(1467,126452159619177),(1469,114852565094406983399596124),(1471,14362542169),(1472,111833681743350910123655184),(1474,15705161834),(1475,127008761258150),(1478,129207382008015),(1481,1035907085977919535),(1482,8043600154838469697559),(1487,972878685320454280),(1493,120960977617053),(1494,12617998506),(1498,113647513257681019443019806),(1499,86446239594516636052193327),(1503,129207784399023),(1509,120409073991837),(1511,932333094467485841),(1513,14020088512500852293692),(1515,119860592615502),(1516,262473514573395310948597170186),(1518,963883580156223566),(1519,927828392173494287),(1520,129207784661199),(1522,127008090284239),(1526,10551929453568162258958),(1532,846820506821127387566534443087),(1535,118761685475478),(1537,113261912399926),(1539,12214460470),(1540,12214992950),(1541,927828394320977935),(1543,13825916982),(1544,10552181672741024563231),(1545,103916399476766),(1546,1058448728716075162),(1547,481918149437284378),(1550,14020088505352482938909),(1557,102816485294234),(1559,986391685037899933),(1560,8043618185727237677083),(1561,113810125045905),(1563,34714767716475112885402438281566097306805923577890),(1569,1612345298024603689),(1576,86871888756769),(1579,1612398074918617126),(1581,8634112154473641828406),(1584,11437499272096421175334),(1586,13825720350),(1589,15436726374),(1590,3652689537967054733318),(1592,1044962121573064870),(1597,1058470171944501402),(1599,1058470169796755610),(1601,104576695600647841765384221),(1604,986391134678106271),(1605,120407261962393),(1609,1053962723153674399),(1616,711647913478316047),(1617,102815008759950),(1620,120410080772283),(1621,1040455773099507878),(1624,1058470168789909645),(1625,1040418382992457758),(1626,8634098642579275219111),(1628,10470162460),(1629,14631010397),(1630,12483428410),(1632,129207314800791),(1634,111061144649821),(1637,118208238706845),(1659,711647909250457630),(1667,119857371389982),(1668,115459191160925),(1671,86871619870750),(1679,88520954617886),(1681,86871888592929),(1683,1058466322848276625),(1685,13208386729564038815782),(1693,1035941172315086919),(1701,247605237042488134778759692312),(1702,13825441905),(1715,124806650757288),(1719,1687676),(1721,120410617364555),(1722,819723859510845494),(1726,127005338452137),(1727,13872496542763753201720),(1728,129205234262191),(1740,8486430115490425069607),(1745,963870386016215063),(1748,85772108693537),(1749,711654509138894875),(1766,539805937133561809179447034001),(1768,109412398870107956040917039),(1771,14497276083),(1773,127007486197846),(1776,123617129618052973334986786),(1779,13356375050705580163179),(1781,119856431865872),(1783,12765709898993511907343),(1794,8043744286519219970071),(1802,12175328513094859710491),(1806,55616823422429918951276689),(1815,7018496128474099116123375454617626),(1821,108203104088588605979025455),(1824,13872987473606244515896),(1825,7600896314764337471503),(1836,79172421230679),(1838,85772107784223),(1839,86871888822305),(1845,981886981401468955),(1849,10201563225),(1851,113260167405646),(1853,13825704029),(1855,117657945735257),(1858,86871620321313),(1860,128656685768782),(1861,13577857593820316500016),(1862,13825745055),(1865,981868291314917409),(1866,85772108431393),(1876,1015887),(1877,119856432029789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc5f6800b0259 0x16453487ff00fa 0x18ac08081050496 0x2e152897b0552) (w 0x30c463d83e5181d 0x6400a85350016 0x1be2005c0f5003a 0x10243c784e3018e)) (q (w 0x2ec28b817880b3 0x16600c8059045e 0x14bc25884ad0e5d 0xb2423587070e3e) (w 0x225c3ff82a51506 0x1f62b38429020a 0x704128800d13a1 0x361528a83016e))) (q (q (w 0x11ac03e83ef0e3d 0x225c7358429001a 0x16453485d50ffe 0x13c08280f50afe) (w 0x13e00a801d0016 0xefc11784f3181d 0x1bcc0278c311082 0x7400a800b02b2)) (q (w 0x9c11383848017 0x2445e8a9b0332 0x108c347882e804f 0x54c0208027107a) (w 0x54154837d0c56 0x2c00e824b0afe 0x138c4978a8c809f 0x113c3c4849d04be)))) (q (q (q (w 0x1f6279884080b3 0x16411780bb05c6 0x5641be86f30156 0x2c00c8015009e) (w 0x141c421404f803a 0x101c194826080b3 0x2442080d90ace 0x18543fb88351072)) (q (w 0x18ac0a980271066 0x92c00c837d0552 0x8c204dc0150afe 0x20f4419809b0522) (w 0x9c41c88350fee 0xdf431581530012 0x15fc00c80150552 0x13c005824b003a))) (q (q (w 0x114c0a6854e804f 0x12e42b380e7071e 0x2ac5ca88a310e6 0x130c22982448137) (w 0x26c28388bb11b6 0xdf405582a51506 0xaa431581530082 0x146c46a409b81d2)) (q (w 0x26c457889f11a6 0x15fc05d822f0592 0x18ac0a98009009e 0x74013837d0552) (w 0x3660058019002a 0xa1400a8059045d 0x20d441e88331082 0x6400a80d91072))))) (q (q (q (q (w 0x2e013804f0016 0x902013c62b0919 0x237a027c5191b32 0x7fc0ef8c6d05f6) (w 0x6f42d6888918c2 0x1c1c36a80db0a56 0x4040a7827708d6 0xa5433d87390afe)) (q (w 0x13c05d80b7098e 0xa4c00e85350c86 0x2c46c82a512f6 0x220202cc0150032) (w 0x318415b861d0cee 0x366402681ff0b36 0x22f454d87fb10ea 0x13c02c825902a6))) (q (q (w 0x236400e80150c86 0xa944bd82a90c56 0xa4c00c85350016 0x9ac1b8837880b3) (w 0x7f417b81951112 0x31843be814f172a 0x27ec07082410d3a 0x54082890514d2)) (q (w 0x19ec152897b11b2 0xa4c00c8535052a 0x3e41ed8e2e81b3 0x234c45b88a30852) (w 0x3e433b816c81f3 0x318435486c9056e 0x7fc12782f905a2 0x2a6c05b804d0332)))) (q (q (q (w 0x9641be8153117a 0x15fc149805901b2 0x1bac31588d9003a 0xa9439c897b0552) (w 0x29449f40598016 0x21d443e80a58642 0x144347804f10f2 0x100c12885190082)) (q (w 0xa944bd80f50202 0x1e72027c2950cf6 0x138c497870f09ae 0x1e24227849d04be) (w 0x1ae405580af045e 0x18ac027825906fa 0xbec735404f8552 0x7fc138823f08e6))) (q (q (w 0x2dc2d688890642 0x2414152897b029e 0x1ffc00a801913f6 0x14405240d9820a) (w 0x225c06c82510482 0x4044828a6913f6 0xa944bd8015020a 0x29600c82950cf6)) (q (w 0x220206cc19d0681 0x21f46cc85510ace 0x9641528a8310f2 0x39c0de8c5681f3) (w 0x8bc06c80f909d6 0x2ac05b8041009a 0x2941be81530d72 0x15fc00a8059009e)))))) (q (q (q (q (q (w 0xaa431588d9003a 0x6400582a51506 0x30c43218c02809f 0x115c216879e80b3) (w 0x18541f8822f098a 0x13449d86431066 0x54c417804100a2 0x1bac02c825906fa)) (q (w 0x15fc29a82a90c56 0x1fdc41a801911b2 0x146202cc015107a 0x8bc28b882f05c6) (w 0x29607a8c31077e 0x301c41780270551 0x1640528049002a 0x7400588d9009e))) (q (q (w 0xf4350400b802a 0x18ec62882990362 0xd40b5827f0506 0x85c00a807102d6) (w 0x9c07a8138804f 0x8bc05d81470c62 0x14d40ba81770036 0x9e00a80710526)) (q (w 0x9c46c87790075 0x159c0758882804f 0x108c3fd88751102 0x54038801b045e) (w 0x2b4432b887c807b 0x8bc05d8c6b007a 0xf600a801b00e2 0x4a2024c0f50a2e)))) (q (q (q (w 0x2ec4058881072a 0x54038801b045e 0x3ac69d404f8552 0x6c038822f0ace) (w 0xd243fd887d002a 0x13c25280330d82 0x1b7c0ac874118d6 0x6c11780bb0552)) (q (w 0x104347801500e2 0x8bc05d804912a6 0x131c00a80710036 0x7400c800b004e) (w 0x310c2b38308804f 0x166406c86990aa2 0x366412081bf051a 0x5406588790ff6))) (q (q (w 0xa94541897b028e 0x144154862b0e5a 0x12605d8953009a 0x4e401a8283035d) (w 0x5ac149803b11b2 0x9c038822f0176 0x2c00d82a512f6 0x2cc4824035802a)) (q (w 0x9c038822f020a 0x6400a800b0036 0x13a41c787448077 0x231425288c70d82) (w 0x10415486eb1136 0x6c11780bb12a6 0x6fa027c01500e2 0x7f40d9869f01e2))))) (q (q (q (q (w 0xa944bd826504ce 0x6c150822e80b3 0xd743c686ad014b 0x164141877f0ede) (w 0x5ac0a3803d009e 0x2ec4a9804102ee 0x54038801b045e 0x8042b885ea807b)) (q (w 0x166417c84e90e7a 0x121c1c784350e8a 0x226c46284a50d82 0x1d0445388031182) (w 0xaa437586df02b2 0x254c02680510082 0x1c400d822f0176 0x8b42b4404f802a))) (q (q (w 0x310c29e81d30b5e 0x66c14680d90f02 0x13c0de8241037e 0x23640248051009a) (w 0xd401d8953007a 0xa544bd8a830cf6 0x6400e857f054a 0x1c400d822f0176)) (q (w 0x2c0ba8027002a 0x34ac1da839a8017 0x7642988510e92 0x132c0d0820f0d25) (w 0x171c2e580db0456 0x2b84203801d05b6 0xc17e86d30d86 0x1fe442680bb016e)))) (q (q (q (w 0x1ce4541882b10a2 0x214c4ad802d054a 0x760058ae08007 0xb412587f904c1) (w 0x214c12880f312b6 0xc00e840710a2 0x2c42a8019002a 0x10b41ac40038496)) (q (w 0x213442d825710b2 0xe341f6800b1096 0x40c16f8ae11632 0x8bc3cc884b0972) (w 0x2ec05b80af0806 0x5441587f90156 0xc07a800b10aa 0x6a40cf822e803b))) (q (q (w 0x9e00c800b0a66 0x1b64214800d0705 0x10c412b84e9085a 0x216c0ac87510b3e) (w 0x2b8420380271096 0xc00e8251004a 0x20ac42887f9109a 0x21544298019002a)) (q (w 0x39a001c24b0016 0x44c42d401d871e 0x92c001837d016e 0x54429882b0ff2) (w 0xe6a001c00b10aa 0x9e05d80b703d2 0x2a0c42988e710b1 0x5441581bd054a))))))) (q (q (q (q (q (q (w 0x154a01ac01910a2 0x222421685b9004e 0x2a0c3fc814f0206 0x212c42881bd054a) (w 0x20ac05d822f0352 0xd400c8533002a 0x141c42d403b8016 0x212c57084070076)) (q (w 0x14cc05d822f0352 0xd400a882b0032 0x2c42a800311b2 0xf615882968077) (w 0x9040df8051009a 0x6f401a803b04a2 0x20ac428800311b2 0x6400a82a512f6))) (q (q (w 0x18f2001c00b10aa 0x13a421683d115b6 0xd615486eb15b2 0x216401dc0a510b5) (w 0x20ac42887f9109a 0x12642a8019002a 0x6fa001c00b0006 0xe3c25f403d807a)) (q (w 0x40c283404f8936 0x154422780d91096 0x13e1528a83009e 0xb7c04d81031095) (w 0x127417a84230f12 0xb646bf848308be 0x10b42b38429009e 0x2dc117885910b6)))) (q (q (q (w 0x1fe442680ab0176 0xc2bf882b10a2 0x2c0ac874110aa 0x902027c019002a) (w 0x940de8051007a 0x21640068260807b 0x94203803d001b 0x13c1be825115c2)) (q (w 0x1fe442a82a512f6 0x54415801910a2 0x13e00580490016 0xac11282dd0425) (w 0x2dc0a785ad1112 0x185421682f28057 0x190c262884b08ae 0x134721893b0b36))) (q (q (w 0x92c01581530082 0x21443fc884d028e 0x13c29a80030afe 0x64154862b10aa) (w 0x5441580bb045e 0x9c4e8409b8016 0xa94541842d0167 0x212c41187ba8197)) (q (w 0x32c08180f701b3 0x21443fc840710b2 0x2ec11788550032 0xc00580151056) (w 0x2742065c00b15c2 0x21544288859003a 0x8bc05582a51506 0x54c020882b0176))))) (q (q (q (q (w 0x2c154862b0196 0x2c5708019002a 0x12d408180d8803b 0xa0c3ba40cb8ff2) (w 0x54c020804304ce 0xbcc17a859b0196 0x10b430d845f0852 0x1fe442688591c82)) (q (w 0x5643a0885510a2 0x2dc00c82a90c56 0x26c46c80bb045e 0x7416c81b30006) (w 0x2b8400a800b1056 0x1fe4006401d8016 0x94203824b10a2 0x6442a825106fa))) (q (q (w 0x7400a800b1056 0x2ac42d88b22801b 0x10040df893b05ee 0x6dc00688d9037a) (w 0x20ac42881470d1e 0x18ac02785350006 0x104152897b0552 0x54005801d04a2)) (q (w 0x1240058ae10032 0xf40aa40038016 0x2e328868b02a2 0x220401f813d1471) (w 0x220a006c87d10f2 0x265a00cc873040e 0x1a3c02f84550a6a 0x18d200ec3e514f6)))) (q (q (q (w 0x96004805705fa 0xc3ed820b02c9 0x9b417b81ac807b 0x376a021c2950c5a) (w 0x761f2801d09e6 0x1f1c06184330161 0x12b4214822f17b2 0x341c08389e11682)) (q (w 0x15fc00e87e30e06 0x1fc43f280f5080e 0x14cc459401d8fe6 0x138c0b087b28093) (w 0x7aa027cb4115aa 0x8bc5f2878f093a 0x25e41ba8049009e 0x1ce40ac87510552))) (q (q (w 0x13e3f880f5054a 0x8fc136800f05bd 0x17dc214831d05ea 0x41c4f08a7d0bca) (w 0x13c3f18d070982 0x10b400e87eb0c02 0x1f543f887ed0fe6 0x3d401e8bcf0fca)) (q (w 0xaa44bc84070006 0x5643a882950d16 0x13cc3f8400f80d6 0x1fa41d3822f003b) (w 0x23643218527145a 0xa9454182a912f2 0x349c01ec38f0006 0x912027c9ed155a)))))) (q (q (q (q (q (w 0x2d04219822f0186 0x1fcc68389e10c7a 0xc3f187f10e06 0x13c00782a912f2) (w 0x15e1418058809f 0x20b2027c9d9009d 0xb5c11787f1094a 0x1fa429980e50352)) (q (w 0x1f6c14a868b0cf6 0x1c746f340598006 0x152c02c409b839a 0xc4419d8343186e) (w 0x26c46c803911f6 0x1fc43f687f30c02 0x1cac00187d50fb6 0x73438e81590ea2))) (q (q (w 0x3e0278075001e 0x3e0078119179d 0x2d0424e80d5045d 0x341c4f085d91422) (w 0x1fc43f687f30982 0x276415489790fc6 0xc0278075001e 0x97c5a08036801f)) (q (w 0x58a01bc2a912f2 0x8ba01cc1191982 0x322c539874f0d7e 0x13e08c81630156) (w 0x1e8202cc5db0925 0x176c65d8a0f0306 0x1d0445188a5006e 0x3964568403782b2)))) (q (q (q (w 0x197a04dc9f90626 0x2ac02082410086 0x23ec07a816302ca 0x1a2c33d804f0526) (w 0x13e59f88d9052a 0x1012061cc8b16fd 0x29cc061825f09c6 0x248c01c8075009e)) (q (w 0x58a027c00f0006 0x127412080ab17fe 0x23644fc83130ade 0xa543458015167e) (w 0x8ba065c0031246 0xa4c065409b8136 0x127418940cb997a 0x248c065803717ca))) (q (q (w 0x12741fe40378006 0xdc4fc83130197 0x3c04d80031246 0xc00a8943009e) (w 0xde0018c64801f 0x270a027cccb1975 0x8bc18184e314fe 0xdc154897914e6)) (q (w 0x2ffc3da409b801e 0x97c45480cd093a 0x31941548979009e 0x13e04d8003001e) (w 0x1d3425283d51d51 0x1bca06ac30317ae 0x8bc12380d50fae 0x3e007809b009e))))) (q (q (q (q (w 0x14ac3838de10535 0x171c1a18433045e 0x176c0fd871b0e52 0xa5434582930a96) (w 0x692027c2a50e72 0x29dc535409b8526 0x1f3c21188791102 0x2ab402f803c81b3)) (q (w 0xc218868f0eda 0x2f6201ec0030fda 0x1854216802f0872 0x36ac40d83f91536) (w 0xaa437587e50f66 0x15fc203800f0d6a 0xc3f187ed0fb6 0x17e35a87b2805f))) (q (q (w 0x190a017c03d005d 0x188c35d403d9512 0xf9401e40db96fe 0x1a1c06d8222807b) (w 0x6340c5803d0a6a 0xf6007802f030e 0x39e3c6854d0ef9 0x10c446a854d113d)) (q (w 0x32e465e829301ce 0x23aa073c2950c5a 0x39a078c49d17ca 0xbc0c3818d007a) (w 0x13dc60e402f801e 0x1fcc300805f007b 0xc3ed81590ea2 0x3ce017800f00bf)))) (q (q (q (w 0xc1407bc59f0079 0x97c218851c81f3 0x1de0118077093a 0x1dc65c80f90151) (w 0x5643a880e7197a 0x6340c5802f00ea 0xbe00780f3030e 0xbc0078e8d006e)) (q (w 0x1fa4180882c805f 0x264c3f88d0f0f22 0xbc00787ed1a3e 0x159c40e40378006) (w 0x247c218878b0ed2 0x2354477872480ef 0x1dc3d587cd0153 0xdc0c5818d030e))) (q (q (w 0x1d6c51d4037801e 0x6340c3822301b6 0xdc4c985310316 0xbe001802f001e) (w 0xde0ac875101f1 0x32e401b80a90f55 0x62c0c68187197a 0xbc03a800f00be)) (q (w 0x1fc468786fa801f 0x2e3465d402f8f22 0xaa44bc852509c6 0x1ec41c488a4806f) (w 0x1b943ca8bdc80bf 0x10cc6b9869280ef 0x2a615287390b96 0x1e343b581310ef9)))))))) (q (q (q (q (q (q (q (w 0x2d645fc879c81b7 0x3c60788b7e81cf 0x3ce03c85670f55 0x236207cc28311b1) (w 0x92c03341018436 0x41613188d880cf 0x87a083c26711b1 0x9a446c41198496)) (q (w 0x4b613f88d88253 0x1a202dc05b11b1 0x18446c40698496 0x4e612d88d880c3) (w 0x236209ec1c911b1 0x92c3a3414794b2 0x53612589968297 0x27520aec24b1451))) (q (q (w 0x2bc446c41618496 0x5d64df88d882db 0x23620bcccb511b1 0x92c3d241879bce) (w 0x666125873e832f 0x19d20cdc24b0a89 0x297c46c419d8496 0x6866c088d8833f)) (q (w 0x23620d2cc1511b1 0x25cc46c41ad94ca 0x6de12589fe835f 0x23620ddc24b1581) (w 0x9f446c415b82b6 0x7061c088d8837f 0x2362062c0c511b1 0x2efc46c41c5910e)))) (q (q (q (w 0x72615388d8838f 0x23620e5c2b311b1 0x3bc46c409d813a 0x74e18788d881df) (w 0x23620efc1ed11b1 0x232c46c41eb8502 0x43608688d883db 0x23620f7cd7d11b1)) (q (w 0x52446c41f3842e 0x7de59f88d88293 0x8ba02bc05711b1 0x2943f941f98036) (w 0x1fb43f287d503f7 0xc100c7f10fd2 0x1b407f4205801e 0x5ac0fb406d80de))) (q (q (w 0x2152103c205001e 0xee3fc88590076 0x2e0444482730045 0x2ac0b38b370082) (w 0x16f401d82930482 0xa54345801b02d6 0x3c0fc82a50e72 0x213401d420b837a)) (q (w 0x3c0b589d88077 0x16fc3c6420d840a 0x1dbc052421182fa 0x1b43c6878b0f0e) (w 0x88c0c18b7f0692 0xec10689f90422 0x1d0400d81bd0416 0xe414a867b02b2))))) (q (q (q (q (w 0x3c103816b040a 0x81e4ec891e80db 0x814007816b00da 0x1fec052888280db) (w 0x82e43a887d1102 0x82c10284230045 0x1b4635800f00da 0x59c055805680db)) (q (w 0x15e0cf805b01ea 0x5ac0fb80c51475 0x12f202dc205001e 0x2142062c0d10306) (w 0xcec072403b8076 0x59c07a80ab182e 0x19ec2d6804102ca 0x34610482950d16))) (q (q (w 0x2304211820710f1 0x1d402d803b01a2 0x3c0b5820500da 0x7fc1a183228077) (w 0x18b439c82fb02de 0xa5415282550d16 0xa2c40b405b8526 0x29f2036c343067a)) (q (w 0x1242068cc370686 0x129c15e406f80de 0x2f8402d814881cb 0x152c03a8cb30bb6) (w 0x12943f987e50faa 0x167c0c3405b83f2 0x920a4c7f30fda 0xe3c3a184890052)))) (q (q (q (w 0x16242af855d0366 0x167c6e882090a4e 0x1c844c882a90dbe 0x248c0358149104e) (w 0x209c07587210aca 0x1f943ea840700b6 0x1fc425287f30fda 0x13c659402583f2)) (q (w 0x13e3f287d50fb6 0x248c3a88c37030d 0x28441a187310e42 0x167c0ec882702b2) (w 0x1f8c683804f0982 0x1fc43f98c65004a 0xc3ed87d50fda 0x9601d854b001e))) (q (q (w 0x108c42389d90189 0x94007816b10aa 0x1e2c14980d0809f 0x9cc02184e30f1a) (w 0x1d0c055808514fe 0x1740b18277034e 0x152c57a810f0082 0x1cac0fb8075009e)) (q (w 0xa5433d81590ea2 0xec01c81cd0e3a 0x10e007816b004a 0x8202dc6b30f61) (w 0x88c0bd805b01ee 0x1d40ac87510086 0x94007816b0072 0xfc12a4043809e)))))) (q (q (q (q (q (w 0x292c21188091102 0x35bc061808f1916 0x5ac010810f02c6 0x2dfc317405b8036) (w 0x2ba427b8c8b010b 0x6c0b5805b0446 0x9401d800f00ea 0x15fc649405b8086)) (q (w 0x3c0b5804300b6 0x76c5964043804a 0x17c3d88531016a 0x1e344508bce80b7) (w 0x88c65d817d0e6a 0x2294177805b0306 0xec00d816b11b6 0xa944ce804f004a))) (q (q (w 0x16e021800f03f2 0x257404780c90db5 0x42c02e81631d26 0xec0b58183129a) (w 0x1760078043004a 0x1df43c586dd0b7d 0x3d445e88a080bf 0xd14306805f179e)) (q (w 0x1741118cbb02fa 0x5ac0ac875100b6 0x13c012803b001e 0x1e3202dc0750086) (w 0x60c4ec87b102fe 0x276406d405d82d6 0x5ac02e822302fa 0x1d4402d804f004a)))) (q (q (q (w 0x271414a862d02b2 0x1760078043039a 0x1dbc3c38c370f15 0x3a4c064806f00da) (w 0x5ac0c181f713b2 0x13c012803b0a96 0x5643a8872b00b6 0x73438e82950cf6)) (q (w 0x1b602e800f0086 0x88c09880f7113d 0x18b44e2805d00da 0x56414a81cd0ea2) (w 0x16e02d8043009e 0x60429586730ca5 0x1760fc80e50136 0x5340ae82cf07cd))) (q (q (w 0x1ac02b805d0a62 0x6c0b58003002a 0x28ec15287390a96 0x16c02780250076) (w 0x47c021800f00ea 0x149c04d853080bb 0x56c0fe818480d7 0x167405f805f0b2e)) (q (w 0xd1401e80850c1a 0x88c65d804102fa 0x32ac02e81b3129a 0x19ec39c8d6f00d6) (w 0x56414a82a50ea2 0x3c0fc801b02d6 0x10c02780250076 0x374201ec07500b6))))) (q (q (q (q (w 0xe3c0ae80230a4e 0x15c0c18235165a 0x1c74152899d002a 0x5ac0fc8d6f039a) (w 0x13c012803b1476 0x3e007805b007a 0x108c4b4813111a9 0x13c00782230032)) (q (w 0x18b40ac87510afe 0xf40e689c5052a 0x250a007c04300b6 0xe00780150006) (w 0x171a007c38f0385 0x2e3200cc5410a76 0x3f446040258776 0x37c00780308077))) (q (q (w 0x1b7c14a868b0602 0x1694492400f8552 0xaa436f81f08063 0x10e18d8002807b) (w 0x13e0018535038d 0x13c001811d0389 0x138c1e586ec80af 0x231c2cf86450b12)) (q (w 0x1f3c0548529118a 0x1c8408a81d10516 0xc1528739056a 0x1a4c1e58a4880b7) (w 0x17600181fd0a52 0x174463859f0695 0x231421388da80bb 0x210c21b87f280bf)))) (q (q (q (w 0x1741178ad5094a 0x7f40ac86f300be 0x16942c286ee80bb 0x23e40dc828f0b46) (w 0xec3e784710ea6 0x20f446088d311aa 0x1d402d822300ba 0x24a40ac87410de6)) (q (w 0x7f41528739056a 0x1ae0b881be80bb 0x1cc02d8c510446 0x17600181fd00ba) (w 0x1c8429484230d29 0xd92036c627056a 0xec1d786930816 0x22bc43e87ed11aa))) (q (q (w 0x1bcc036883d100e 0x1b614a865102b2 0x3142037c05f11a5 0x9ac174406b80d6) (w 0x6cc09481050142 0x30bc111409b91ce 0x176c0f38a310676 0x3bc04d88c70b3e)) (q (w 0x1d4439580990006 0xc15a892902b2 0x2d65e580028133 0x1040a9802d041d) (w 0x4c135822500c6 0x2cf46328e8b0366 0x1cac294856711ce 0x24a414a865102b2))))))) (q (q (q (q (q (q (w 0x1b43138043056a 0xb603580028027 0xa3c51884ad0061 0x107c21088f90372) (w 0x235401d87cf0ea6 0x4c41e887d1182 0x24a40ac87510de6 0x4e1528739056a)) (q (w 0x2d4111802d11be 0x15c02e80750132 0x17621387f28063 0xa031c29f0005) (w 0x864001406b869e 0x2fe08080028133 0xa061c2ab0005 0x45400140c5823a))) (q (q (w 0x34608d80028193 0xa06dc32f0005 0xd4c00140df822e 0x3f6088800281ef) (w 0xa080c3350005 0xccc0014105866e 0x43e19c80028217 0xa088c1350005)) (q (w 0xcac001411586a2 0x46e1968002822f 0xa08ec9b70005 0x195400141298296) (w 0x4d652980028263 0xa0a4c6070005 0x2cbc001414b98fe 0x56e6518002829b)))) (q (q (q (w 0xa0b2c68d0005 0x5b40014167953a 0x5f63af800282db 0xa0bfc9dd0005) (w 0xd8400141818e02 0x69e6548002830f 0xa0dccc130005 0x1eb40014197832e)) (q (w 0x70e1738002837f 0xa0ecc6610005 0x1af40014045808a 0x7c6280800283b7) (w 0xa0fbc7fd0005 0x66c00141998332 0x7fe5d680028337 0xa0d0c1a10005))) (q (q (w 0x6b400141a5834a 0x8164f18002835b 0xa103c7090005 0x6ec00141b7836e) (w 0x4ce09980028377 0xa104cacf0005 0x704001420d90fe 0x83e38680028383)) (q (w 0xa108c8910005 0x71400142139126 0x85e0218684838b 0xa0e3c1c70005) (w 0x74400141c98392 0x1e003800283a3 0xa0e5c1cb0005 0x27400142199856))))) (q (q (q (q (w 0x3be0778002813b 0xa10dcc890005 0x38c00141e383c6 0x7b60f6800281c7) (w 0xa086c10d0005 0x4001421f9492 0xe02181088003 0x2a015c0430055)) (q (w 0x51c0d8400b8086 0x42607b81da8087 0x236a04fc09f1081 0x1220a3c8cd089a) (w 0xc6018804980ae 0x314202bc42300a5 0x47c01642218142 0xc600a8030844b))) (q (q (w 0x1fc446289191101 0x8bc49589ad094a 0x210c6ba85c4844f 0x12b43fa422998b6) (w 0x203445288bb0962 0x32ec1118bd304be 0x1d4419d81b901ee 0x109c739422b82b2)) (q (w 0x70c755422d81e2 0x8b430c825f05ee 0x2c2116c06f03e2 0x25c0d8822d1976) (w 0x564379817f00c6 0x7f403a806f0222 0x1ce4085828b0f9e 0x2c629a81c7054a)))) (q (q (q (w 0x2c413580f904e9 0x1bc115810b0516 0x71c0fe803100ea 0x2dec3c640b18a6a) (w 0xc5c0d8417f9bd6 0x167c407422d862a 0x210a118c89b118e 0xde211ec839084e)) (q (w 0xe3c20d813901ee 0x129430c893105ee 0x1cc112806f0446 0x1b7c058816b03f2) (w 0x71c0fe80310552 0x1ce406c40b18a6a 0xa2c08540d9854a 0x1b411180f701b2))) (q (q (w 0x1b60378535038e 0x10ec0e78e050079 0x6c0fc8227094a 0x1d4037806d007b) (w 0x14d40e382a90dbe 0x1b601881fd0162 0x41204dc09b0461 0x2354587828b0676)) (q (w 0x26c44f87530f9e 0x72c29a81c700ea 0xad449482a50e72 0x2c60ac872b0ea2) (w 0x4c082c2050445 0xf40e58535038e 0x71c15486df00ea 0x1b405881cb0a6a)))))) (q (q (q (q (q (w 0x304404f403d8062 0x6e4106822f003e 0x14cc018816501ee 0xa54328803d017e) (w 0x882036c1590de6 0x2fc0b2801f01ee 0xf4018806d0036 0x8ba036c03d0292)) (q (w 0x14cc01e80d5041a 0xc405f81590de6 0x7c411140b180da 0xcc0064139825a) (w 0x7e400d8aed06ee 0x4e40d8400d80e2 0x237c00681110422 0x1d0436f80b1044a))) (q (q (w 0x1b401e81590552 0x252a019c03d0292 0x54c07480410a52 0xad449482950ca2) (w 0x1b650884c0807b 0x77201ec03d045d 0x10401e841b094a 0xa54328806d02a6)) (q (w 0x2b4201ec2a90dbe 0x227c46a82570a0e 0x1d4037803d0fda 0x3d401880bf03fa) (w 0x2ec144403d8066 0xdf4106822f094a 0x2bca058c0bf0a66 0xd20a4c83d0002)))) (q (q (q (w 0x8bc70283d70a76 0x83458085890b0e 0xdf405880090b3e 0x194429981fd02a6) (w 0x2fc15a8721052a 0x8b407c8378806b 0xd438189231a3e 0x46c08880f50062)) (q (w 0x2fc03a803d0066 0x2c60a487ec806b 0xf5c21880090db1 0x51c451815306fa) (w 0x1d401a880b0fe2 0xad439081fd080e 0xa54328803d0162 0xc401980f5017e))) (q (q (w 0x1b044a88156806b 0x2943f6403d8176 0xf43ea87e90fe6 0xa5432884a50692) (w 0xf60fc81590e82 0x3d401e809d003d 0xd4038801b017e 0x265201ac0330062)) (q (w 0x155412b80b708b2 0x1ae42c285c505b6 0xec46a837d0c2a 0x227c41e87530f9e) (w 0x26c45788c10fda 0x194420380f500ea 0x1d0439580ef052a 0x1ce415a892902b2))))) (q (q (q (q (w 0xcc01a804f054a 0x54c491403d8062 0x4cc02180410142 0xf414a86510426) (w 0xf601a803301ea 0x10e11180f703fd 0xd601a803d044a 0xb6c31988e7113d)) (q (w 0x8bc74480d901d2 0x303c06a846706fa 0x3d403a8c6500de 0x1bac0ac86f30066) (w 0xad439089290552 0x2fc0fe80350062 0x237c0098042807b 0x14d40b6803d00ea))) (q (q (w 0x722009c031006a 0x194463281530082 0xd401980f5052a 0x220c3f78468807b) (w 0x159c4718113114a 0xad449482a90dd6 0x236a021c37d016e 0x2dc021880b0226)) (q (w 0x8bc0748b8506fa 0x2c46328c0f01aa 0xa540ac86510de6 0x3d40188013007a) (w 0x227a009c0350066 0x10ec0b68873110a 0x4e4006403d8a6a 0x724109809d1ace)))) (q (q (q (w 0x89405f816d03e6 0x89c01e81590e82 0xad449482a90dbe 0x21e2006c01b03f2) (w 0x2c04052889b1bde 0x1b044a98d3b0b3e 0x1c8415486eb0176 0xf60fc84a5056a)) (q (w 0xf43ea81fb0fd1 0x227c09f887c807b 0xf440388c10fda 0x1cc46f84a50692) (w 0x3d40ac8741001a 0xd4009807103f2 0x3812006c0330062 0xaa41be86eb12aa))) (q (q (w 0x98441e4013845e 0x54c01480b90fee 0x8bc00981510d72 0x160a009c2950ca2) (w 0x14d40b640299d12 0x150429f85588063 0x144c0a782e08067 0x3201ac18f07de)) (q (w 0x3440d6400d802a 0x1afc0c58b7e807b 0x5d40d780ab01a2 0x340f680d1045e) (w 0x12940c180e68087 0x74c04e82290a12 0x8cc4ce87390de6 0xa940ac84330122))))))))) (q (q (q (q (q (q (q (q (w 0x344117804307d2 0x3429a81ed007a 0x5ac0d78c928087 0x14d4068803d0086) (w 0x1840e0403d801a 0x18400f40318062 0x7b401e8031003f 0x3541174043801a)) (q (w 0x7b4027c1590de6 0x3401e804300e7 0x7e0f6801e8087 0x1c4072811d0469) (w 0xc40b5801f045e 0x3401e804303da 0x71201ec0490063 0x7c018800d01be))) (q (q (w 0xf4039800d007a 0x67c51d401f801a 0x3400f816b035e 0x3600a800d01be) (w 0x7e05f845107d1 0x18ac0aa82371729 0x1743f540318552 0x109c44e403d8fd2)) (q (w 0x10e44f889b114a 0x1f7c3f186010d6d 0x20f2024c7eb0fe6 0x1fb202ec83b047a) (w 0x79c41e403d807a 0x1ce420883b1086 0x1dea04dc041020d 0x241be40b19702)))) (q (q (q (w 0x26154862b02a6 0x26a02fc05f1199 0x6c45f6813d025a 0x44403581b900e6) (w 0x18ac085809b8676 0x69429b875b045e 0x2ec23740b98552 0x24c446b89ad0876)) (q (w 0x36615486df045e 0x39611282070445 0x110205cc00d0172 0x155a073c1bf08aa) (w 0x2f946388453140a 0x44c05e822e8227 0x41c04e80e71976 0x844103836d02f2))) (q (q (w 0x394003810b034a 0x2e608880b9001a 0x7c0ef822b0139 0x26c0d8822f027a) (w 0x3429b811100d6 0xaa4315810b00ea 0x7e07281a50172 0xc0c2118001045d)) (q (w 0x1c841e58695198a 0xaa415a869312f2 0x88c03a8527044a 0x69410882070a2a) (w 0x43c0fe80b9003e 0x2845f68922803f 0x6c409e81df0082 0x8bc088801f00c6))))) (q (q (q (q (w 0x18ac29b800d0eb6 0x20ca04dc0bf0552 0x138c219843b09b6 0x20ec4218b7b0e36) (w 0x1d4439c8841107a 0xa2c0ac82a50136 0x343ad822f003e 0x35204dc0bf0a6e)) (q (w 0x88a04ec2a912f2 0xddc01885b7139e 0x10403282511696 0x12409e812d020e) (w 0x18c04783e90362 0x7f404d80970112 0x7c08b8111017e 0xc600f80c3001a))) (q (q (w 0x4f4096848106f1 0x44400680630362 0x14dc0614049822e 0x2fc018816b0092) (w 0x4cc0d8401f803e 0x340f782190063 0x61a00fc01f0093 0xb54420406583de)) (q (w 0x13b40c7409b8fe2 0x4c050c7e30fe6 0x3f406284070446 0x14dc006875b045e) (w 0x4e00f80f5017e 0x18fa05cc0c5003d 0x2541118495093a 0x7c04680fd01ab)))) (q (q (q (w 0x2092072c0b90026 0x2e4072822f04f6 0x4c154862b0dd6 0x4e05f801f01ea) (w 0x3f4016c02d0445 0x4e00f8013017f 0x8bc04d8cbb0179 0x3d40ed80c511fe)) (q (w 0x34009801f0236 0x76c04680d48137 0x26c00f811b018a 0x2e404e408d8026) (w 0x23604d808d045e 0xb400f811b03b5 0x682009c013011a 0xb6009800d00ca))) (q (q (w 0x28ea032c07f0af9 0x13b4322407f81f2 0x20ec42188330b3e 0x88c05082d5107a) (w 0x3bc3ad822f01fa 0x4c00f80f5001a 0x23605c802d0a6e 0x54c020807f068d)) (q (w 0x18ac009801f01ea 0x1eca03fc08d0552 0x1f7c3f986e901fa 0x23403f87eb0fc6) (w 0x7c07a802d0172 0xc200fc01f017e 0x7c00681ef0426 0x28a009c0150026)))))) (q (q (q (q (q (w 0xb9200fc49d01f6 0x1fcc3f187b309da 0x41c0308a3a805b 0x6c40f5813d025a) (w 0x124009800d0222 0x6ac08682108063 0x37c009800d0062 0x2394285400d8026)) (q (w 0x12c0c28cf70cb6 0x4e15a89911816 0x752018c4f51145 0x2f4c27687e3172a) (w 0x45408c40498062 0x3282030c10b0097 0x1bc0c2804702fe 0x1d4401e80750ade))) (q (q (w 0x11e15a899102b2 0x32ec0188bd31ce5 0x5c0ca8b9e80ff 0xdc24e807f045a) (w 0x2640d881b902e2 0x5643a882a90c56 0x3dc11180f70676 0x133203fc53517c2)) (q (w 0xbac1e58dd70af2 0x37342718b5308da 0x1bac29a8193139e 0x2640d88b4b0552) (w 0xd9a046c10b0112 0x35c2d982eb0f26 0x88c0188cbb1cbe 0xaa44bc862b011a)))) (q (q (q (w 0x6404c81b11696 0xa9439c810b0516 0x14d45f0807f0063 0x17841fb84b680ff) (w 0x2f4c1db80d30eaa 0x27e45878c090c1e 0x314465d80370092 0x2edc28682230372)) (q (w 0x1d44154862b01ee 0x1342024c33b02b2 0xbac1e5856f0d3a 0x138c5a987031812) (w 0x4ec0a1816b0322 0xad44c882a90dd6 0x42c14582a512f6 0x27e428380b0811b))) (q (q (w 0x328467b8273029e 0x15bc0c286050482 0x2345db8c511812 0x2644154862b0a6a) (w 0xa9439c897b056a 0x12aa046c10b0516 0x224046409b872e 0x1fc65880490216)) (q (w 0x7f429a809917c2 0x14a45bd88c68093 0x1d4402d80a91a12 0x1ce43e7805f02b2) (w 0x4ea02dc075054a 0x2dec406407f8326 0x16c0218cbb06ce 0x640ac875100ea))))) (q (q (q (q (w 0xa9439c87cf00be 0x25c044807f0446 0x8ec0fe80610516 0x16a021c1190472) (w 0x11c0cc81290516 0x34024803d0086 0x1a0c041404383fa 0x12673d86f8808f)) (q (w 0x1be2023c047032a 0x31ec1248cbb15be 0x6e40b880470b2a 0x70a023c2230a6a) (w 0xa1c034819303ea 0x7f400980990362 0x5c400b804880b7 0x4c14381b9008e))) (q (q (w 0x2640d88223001a 0x34021805b03fa 0x125c5bf8056802f 0x141423683870756) (w 0x397c06781351566 0x6c45a5805b0062 0x6040fe80130132 0x10c00b810b012e)) (q (w 0x167c2334013801a 0x1542d688bf118e 0xf40dd80290a06 0x34021801300ba) (w 0x14d40a5401383fa 0x39cc12f40178026 0x5643a8807514fa 0x397473986be8053)))) (q (q (q (w 0x6e41218a7d0176 0x1524117836f00ea 0x1d4409a8ab309c6 0xcec039812902b2) (w 0x3415287390f9e 0xc5c0ca8e1c8063 0xcec65d8028807b 0x8140ff80311cbe)) (q (w 0xa9439c828b0f9e 0x224047803d002e 0x4c08781670362 0x79c0eb889c8053) (w 0x2314070878a8063 0x2ddc71d403d8fe2 0x4d2021c8c7119e 0x10c018857709c6))) (q (q (w 0x1cc3e78029007a 0x43c19d81290516 0x24a4009820503fe 0x5c1528739056a) (w 0x10c4214013801a 0xa61278240802f 0xc614782fb047d 0x1c5c36883cd0879)) (q (w 0x11641de85750e2a 0xb6c12a85fd0dce 0x5643a081b505b2 0x17f201ec0b70bb6) (w 0x61410182ff03c2 0xc601e803101fe 0x15c422d83f505e1 0x14ac2dd86450e0a))))))) (q (q (q (q (q (q (w 0x5bc2e3826f0b52 0x56439585db0e36 0xa9439c801912f6 0x1ac031810a8033) (w 0x12bc6a540138026 0x116425585a70b52 0x1c6c6bf84e7025e 0x1fdc4208d750ace)) (q (w 0xed4013403d906a 0x10e0de8604804f 0x11e15a8991024d 0x65426b80a701d9) (w 0x1e9c49d84c5062a 0x1eba024c8790f06 0xc543d587b10182 0xb1c24a405785ee))) (q (q (w 0xffc06d8095010e 0x12402b806b0356 0x14d435c80af045e 0x1c6412c81590e82) (w 0x54c020837d0156 0x4c07a82a90c56 0x85c01e4049801a 0x210c41e83ff03fa)) (q (w 0x13402487f71072 0x3d429a800902a6 0x18ac15781ab0026 0x1d443a0872b0552) (w 0x1ce415a899102b2 0x26a01ec00d054a 0xbfc27383b3095a 0x28445da856713a2)))) (q (q (q (w 0x1fcc3f681bd0fe2 0x1f543f287e90fb2 0x1d043a88929007a 0x340ac82b50e56) (w 0xf2c56c403d855e 0x24ec44d804996ae 0x15e463887917c2 0x25424a849d006d)) (q (w 0x2aec4e8405b81fa 0x1b1437a88811206 0x16c5ef87fb05be 0x1ae41178057037a) (w 0x1bac00482590a6a 0xad449481590e82 0x134020837d0156 0x3d4154862b02a6))) (q (q (w 0x20ca02bc00d0026 0x20bc5f0893b0092 0x54c02080571086 0xaa412c862b0dd6) (w 0x3400980f50a6a 0x15e1b881fe8093 0x2d2c3f88a271769 0x26402181b119ee)) (q (w 0x1fb43f481fd0236 0x1f6402b81590e82 0x14d4006803d0092 0x314074403d8026) (w 0xaa431586b9045e 0x9c2a8404381ea 0x24a4403803b145a 0x80a013c1bd056a))))) (q (q (q (q (w 0x1bc2f1853d0ad6 0x1d42948e3b11ce 0xad44948027002e 0xa9439c800904b2) (w 0x18ac0a9804d06fa 0x10c0de80f50552 0x260068013007a 0x38ec3f685b91111)) (q (w 0xf415a89290fd6 0x5e00680090fd2 0x1fb456983cb082e 0x1fcc4eb82b50e42) (w 0xf43f5848b071e 0x3400487e9037a 0x1fb410a8016804f 0xad439080270fbe))) (q (q (w 0x1fac24587f313ae 0x243f481bd007a 0x93c2c04009801a 0x2a0c41e805d15a6) (w 0x316c0e6871d054a 0x210c020883b1072 0x1f6412c8153105e 0x3d414a86510012)) (q (w 0x260068013007a 0xa5432886b90f91 0x9e0b0800c802f 0xee11780bb04a1) (w 0x95417d82d70031 0x84021cd4d007b 0x9dc0b9849d11be 0xa54128867b0156)))) (q (q (q (w 0xec006857f0a96 0xa2c10340218012 0x220438d84ff0093 0x10cc211888310e6) (w 0x1ce415486eb092a 0x10c46f4057854a 0x2ac2bf8057093a 0x3d433d827704a2)) (q (w 0x10e14a865102a6 0x234c44f805911a9 0x2ec1178043115e 0x15fc2a5802104a2) (w 0x866328009001a 0x81c0858e770ead 0xbec00c40439106 0x3d4021828b04da))) (q (q (w 0x18ac3fd857f02a2 0x220c0ac87510552 0x12740d188728033 0x640a7803d0a0e) (w 0x220c3fd857f0a96 0x2ec00c403d80aa 0x152c5ef803d045e 0x3402a88810012)) (q (w 0x40200ccc650042 0xc2010c141033a 0x22bc46488d30ea6 0x1d043458d6f0846) (w 0x19ec13b854b02b2 0x2fb412880b7052a 0x34154862b02a6 0xf60c881e28063)))))) (q (q (q (q (q (w 0x138c092833b0f7e 0x22043ce86450c16 0xc44418e890dea 0x9440a980af01ea) (w 0x5643a882a90c56 0x13416f84988063 0x1fec43a8bdf00a2 0x220c4408e890c8a)) (q (w 0x64004803100aa 0x78a00ccc65001a 0x12401b40318192 0x10cc293849d0b96) (w 0x3d4571802717ca 0x2fb40a980ab045e 0x1ce4154862b04a2 0x290c3e44043854a))) (q (q (w 0x14ac10388db0516 0x3ec27c87d30e0a 0x3d40a7868f114a 0x15fc0218041002e) (w 0xaa4315880d0a96 0x12600682a50e72 0x236c206874b1149 0x14dc013822f0176)) (q (w 0x101c2a5880d0092 0x14dc013803a8093 0x12740af403b8086 0xa740f4404397ca) (w 0x3641d9847d073a 0x8bc1528739028a 0x5c0a7868f0086 0x13402084070a96)))) (q (q (q (w 0x3400c803b00a2 0xa42c440438012 0x10640cc83cb0516 0xa543458041001a) (w 0x3d42cf81cd0e3a 0x10400b814f00ea 0x64024803b0086 0x2b440af40298012)) (q (w 0x9c00b814f0052 0xec02080430a6e 0x4200bc0090032 0x1f8a008c8a505de) (w 0x2f9424e8257155a 0x25e400e4027874e 0x1fcc01387e10552 0x7600b80090032))) (q (q (w 0x743f1825d0fe1 0x1fcc00c80270fc2 0x1eca00cc0170012 0xbc5188d1f0062) (w 0x874271801d8372 0x1fcc0ac87511422 0x1fac3f6860100da 0x5e00b87f30032)) (q (w 0x25e403e4019981e 0x4ac26640278552 0xedc214818f093e 0x20cc27482570876) (w 0x101c41a87d9004e 0x2f9411782a90dd6 0x210c09180090032 0xf2013c57f002e))))) (q (q (q (q (w 0x2d04064808109c6 0x210404f833b081a 0xaa44bc87d900e6 0xa60918be5045e) (w 0x10ec3a584290069 0xa4419846109d2 0x20d43fb87d90a96 0xaa4375862b080e)) (q (w 0x48c5f2822f107a 0x20f4013883b1086 0x5400b80090032 0x228c4f088da8013) (w 0x2e1c2c981a6802f 0x78c12084fd0366 0x74405a80f70516 0xafc038816b0192))) (q (q (w 0xa5434580710176 0x88a00cc00903f2 0x9e0fc850f1906 0x2e0413582f70385) (w 0x7f4145804704da 0x1cb407a8105040e 0xaa431580bb00aa 0x47c0fc82a50e72)) (q (w 0x2f5c107402982ee 0x7e401486f510e6 0x2ec008802701ee 0xaa437586df00e2) (w 0x64013c01b03f2 0x340dd800d0012 0x660068009004e 0x154013c20b10f1)))) (q (q (q (w 0x7e403880bb12a6 0x4c07a800d0012 0x2200cc0150032 0x14dc0ae4029857e) (w 0x78c27e83a3004a 0x3401480c901ee 0x6400a800902d6 0x4c06482be8033)) (q (w 0x6600480150032 0x32ec11180fb031d 0x1582012c1f90a1e 0xbdc0d9837900ca) (w 0xa2c2c8826d0482 0x1c40b5820703c6 0xa5434580f7002a 0x5403880bb01fa))) (q (q (w 0x5406c838f03f2 0x2400c801b004a 0x227c05288a2804b 0x4428f87ff1136) (w 0x1ce42de82a90dbe 0x2ec4a9801b054a 0x3d40fc801500e2 0x6401280150026)) (q (w 0x14e400e40118012 0xbec2718d0709de 0x3ac12a87130ae6 0x1f540ac87410ea2) (w 0x1fcc00a80710fca 0x7e43f884a51422 0x2600480110fda 0x46022806702b5)))))))) (q (q (q (q (q (w 0x4e1178b7f0581 0x58c0488d090df1 0x2451d81f7031a 0x37c004800d0022) (w 0x25c08540198012 0x87a00ecae306de 0x16b45c9402587ca 0x52c0fe80471812)) (q (w 0x2cdc020801d0a6a 0x34066817d02d2 0x760048019002a 0x3fc5c985b91c75) (w 0x19ec0118c090ade 0x1041528a83052a 0x58461980cd02d2 0x3400e853700ea))) (q (q (w 0x7600c80150012 0x7600e80df0011 0xf9401c836f034d 0x1b1c70a87c68053) (w 0x1e84340843b12ee 0x39fc253849f0856 0x1ce42de82a90dd6 0x101c01b8aef054a)) (q (w 0x4dc65d857f045e 0x64619801d0052 0x8a014c00903ee 0x8bc12f8aef0862) (w 0x30cc0fb81291a12 0x6400e8029001a 0x2406f8009026e 0x1f4439287ae8033)))) (q (q (q (w 0x4c5bf8ae90aee 0x44048833b1a12 0x5400681f7029a 0x5ac00481630036) (w 0x4dc6d440118032 0x44619801903ee 0x2600480df0012 0xa52008c0c90f1d)) (q (w 0x138c00840138016 0x6606880e28023 0x7610d804b0411 0x8e00483e50261) (w 0x1ec43d3802b0a0d 0xa65ca80af0f26 0x1a015c77900f1 0x72003c0090a62))) (q (q (w 0x21e200ec00d0186 0x2414a85190016 0x108c000402f801a 0xddc28c40318012) (w 0xc600a800d0062 0xdf431186390005 0xaa4259800504a2 0xfc44180af02b2)) (q (w 0x21d43fd879d1102 0x319400a8c0f0062 0x3c4057815e8007 0x368a002c0030a96) (w 0x27840af87a10786 0x56437980050f62 0xc2a580f1002a 0x443d940058012))))) (q (q (w 0x3c392825f0fc2 0x1e443f887f30e06 0xc2a580f1000a 0xddc35f40058012) (w 0x1ee41df80c9045e 0x1e5c23087251066 0x152c07880051086 0x1600180150012)) (w 0x7c0230005 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,14429339760),(1,113260302106656),(2,127004197453856),(3,1925351),(4,115),(5,1072090532207275337998464704534),(6,46),(7,1058466319559753760),(9,34458186136019935823126550),(10,183),(11,1585386923655626784),(12,120410952949874),(13,1761313),(14,128657558593650),(15,64983157415072377203843101),(16,579422436242333207234568396847),(17,15772377295),(18,129207314866383),(19,1035941169227816993),(20,313096003391317246246342389971696941785111),(21,4464575984431777832985),(22,856725237389638850569404923930),(23,8486430045668349566998),(25,8389435484),(27,1058459722355245088),(39,119861130412064),(41,927827291051507744),(56,12214255649),(58,1917034),(59,64685132110586143599943712),(61,36574212297353739012333590),(66,963883580425175132),(69,101708516966422),(73,8080070268882895757334),(82,309521583996816497656566399009),(86,11437814539463432749087),(89,3991998105980005998342731493519384775804248074),(97,1466482),(98,1794203),(99,1035946125620879474),(101,118208171229273),(104,14698143899),(110,118761685926041),(115,120409208275058),(117,2535600816101957642308332955123745),(120,113809654857817),(121,767568768002666126775368998959),(123,1548445),(126,1286299),(132,1286258),(133,12617924762),(142,10738720921),(172,413),(178,12617728114),(196,353),(203,134156122996783),(205,128653196148783),(212,124259512541298),(216,12081004712),(219,1053945678844493871),(225,101166882201745),(230,416),(236,101166680899729),(242,995415378846400626),(251,1302685),(252,704545),(256,1035914779405066270),(262,15168364658),(264,12147966066),(270,563013732679901276),(273,1277980),(279,1753174),(299,68725584363552),(300,355810211233259546),(303,6174736416),(330,432),(337,12148170866),(338,420),(340,428),(342,87421510402193),(375,14362312793),(385,1585380324706803744),(408,7261870225915882372859095769604143),(443,963870386419859479),(449,63140865398124028221031242144504447048),(479,986406528108871734),(483,64987363272715135667658778),(553,14430134386),(605,12618536832744187748377),(615,1558296054712647706),(643,7932662951678455308314),(665,15705358563),(785,68725382578205),(789,3514655),(811,463919145969901590),(837,3547447),(863,8080367507011749019670),(885,3514715),(918,10551893420373029634070),(1006,86871888494625),(1034,86871620124705),(1040,95118293139601),(1151,127008023109787),(1213,3449143),(1230,3449175),(1238,117659958714422),(1239,3416445),(1260,113810192195729),(1309,1687696),(1342,14020088508102268911676),(1345,3449191),(1384,14362214489),(1398,1035914785915191329),(1440,1585333595462623264),(1445,103365435662481),(1471,14362542169),(1482,8043600154838469697559),(1493,120960977617053),(1515,119860592615502),(1543,13825916982),(1586,13825720350),(1629,14631010397),(1681,86871888592929),(1745,963870386016215063),(1748,85772108693537),(1839,86871888822305),(1858,86871620321313),(1866,85772108431393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2573322 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x231c07882571135 0x44014800a8023 0x240068025052a 0x15fc00a80050006) (w 0xa540058010804b 0x140018009001a 0x94007801506ee 0xddc5bf8092801f)) (q (w 0x14cc00481a9045e 0x3e00a8005001e 0x40c00084b10165 0x1ec43d7850704ae) (w 0x368c0578b950f26 0x3c00881bd0016 0x3415282951506 0x1400184070012))) (q (q (w 0x4c0064003802a 0xcc4000400b8012 0xc044bd8a830fc2 0x1fa43f882a50056) (w 0x2400680030f22 0xefc25d4003800a 0x138c3dc88331756 0x12cc12f862304ae)) (q (w 0x210442182a5133a 0x2400187d90f2e 0x2ac1564003802a 0xc065825e800b) (w 0x7dc00c8cbb0012 0x1afa007c0030012 0x8bc0fb8077000a 0x16011800301a2)))) (q (q (q (w 0x2dfc0028cbb04bd 0x1600181f7001e 0x5a008c0090039 0x7dc0088cbb1682) (w 0x1400181590de6 0xe0078b7f045e 0x6c4143808b0385 0x160db828b0546)) (q (w 0x1ec43d580f301d5 0xac4bd87a30f26 0x340038aed054a 0x205400a807103f2) (w 0x3dc41080050006 0x240068e851cbe 0xc00d837700e2 0x2943d34005802a))) (q (q (w 0x1e8c3c987b10f5e 0x1c4111817b1d2a 0x54001800503ee 0x44002400f800e) (w 0x27646d4400f801e 0x7dc65d816b010a 0xc007801b000a 0x8bc05d802e8007)) (q (w 0x2e05d800a800b 0x24001845301b9 0x461e38872801f 0x7e407585f50439) (w 0x5e00480c68027 0x2406180e702c9 0x7c4394019818a 0xa00eccbb00a6))))) (q (q (q (q (w 0x303c0028007002e 0x1600a800718ca 0x5e3f480a50fe1 0x108c4608ad10cad) (w 0x1c40fc801b0176 0x1c40138201002a 0x1600a8007000a 0x400c84230039)) (q (w 0x62418140018012 0x32ec1118001045e 0x32000c01918ca 0x3dc00181950042) (w 0x3d412c80108037 0x2400681e50036 0x640028c65009e 0x5c401640018002))) (q (q (w 0x1f7453e82230242 0x1bac03a8cbb1a46 0x40e689af0552 0x762008c019000a) (w 0x42c0d8828b015a 0x2d2c0ca80090422 0x1ec267401b8006 0x7e45eb84a50026)) (q (w 0x21d444182a90dd6 0x21f444088730ff6 0x2ec00d80f50e5a 0x1c40fc80750012) (w 0xa5434582a90c56 0x1400680150002 0x319400880f70032 0x62c08e40019476)))) (q (q (q (w 0x60008003000b 0x5c43ea87e5002d 0x3447f819a8023 0xe0a009c0070012) (w 0x128c214859f0066 0x97c56882ef094a 0x7344d7822f00ea 0x4c65d8009000e)) (q (w 0x66a009c0190002 0x34003801301fa 0x127400740138012 0x832000c001006e) (w 0x2400980010a66 0x3e00481088003 0x2c46240018002 0x97c25289ad0fe2))) (q (q (w 0x54000822f0026 0x600780191976 0x1d410e85d9032d 0x1e004800d000e) (w 0x348c00a801100e1 0x1f741118cbb000e 0x3c00c80011a46 0x3000a)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h48 h55 h59 h61 h67 h69 h73 h95 h96 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1026,(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z404 u104 104),(R Z4112 u124 124),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1214,Z2179,Z3551⟩,⟨Z632,Z1404,(R (R Z2378 u112 112) u126 126),Z3765⟩,⟨(R Z798 u32 32),(R u34 (R u1 Z1669 1) 34),Z2706,Z3911⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4029,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1074 u69 69) u81 81),(R u48 (R u40 Z2016 40) 48),Z3325⟩,⟨⟨(R u73 Z491 73),Z4130,(R u73 Z491 73),(R u73 Z491 73)⟩,Z1268,Z2226,Z3593⟩,⟨Z674,Z1464,(R u48 (R u40 Z2450 40) 48),Z3806⟩,⟨(R u18 Z894 18),Z1777,Z2757,Z3930⟩⟩,⟨⟨⟨Z300,(R Z4048 u124 124),Z300,Z300⟩,(R u82 Z1114 82),(R Z2089 u9 9),Z3452⟩,⟨⟨(R u73 Z541 73),(R Z4154 u120 120),(R u73 Z541 73),(R u73 Z541 73)⟩,(R u82 Z1319 82),(R (R Z2272 u112 112) u124 124),Z3642⟩,⟨Z721,Z1508,(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z937,(R u98 Z1828 98),Z2922,Z3950⟩⟩,⟨⟨⟨Z346,Z4083,Z346,Z346⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3498⟩,⟨Z599,(R Z1366 u59 59),(R (R Z2328 u111 111) u125 125),Z3726⟩,⟨(R Z772 u111 111),(R u63 Z1569 63),(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨(R u18 Z983 18),Z1881,Z2971,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4011,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u40 Z1959 40),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z4117,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R Z1231 u120 120),(R Z2195 u59 59),Z3572⟩,⟨(R Z643 u9 9),(R Z1420 u32 32),(R u63 (R u48 Z2388 48) 63),Z3784⟩,⟨Z808,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4033 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),(R u48 (R u40 Z2025 40) 48),Z3335⟩,⟨⟨(R Z511 u66 66),Z4142,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u73 Z1277 73),Z2231,Z3598⟩,⟨Z695,(R Z1473 u61 61),Z2499,Z3823⟩,⟨(R u82 Z909 82),(R (R Z1794 u67 67) u97 97),Z2768,Z3935⟩⟩,⟨⟨⟨Z309,Z4054,Z309,Z309⟩,(R u82 Z1121 82),Z2096,Z3462⟩,⟨⟨Z548,(R Z4158 u120 120),Z548,Z548⟩,(R u82 Z1331 82),Z2283,Z3665⟩,⟨Z725,Z1520,(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨Z950,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z4095 u120 120),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3510⟩,⟨Z612,Z1375,(R u48 Z2332 48),Z3738⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 (R u96 Z1645 96) 128),Z2653,Z3895⟩,⟨(R u82 Z998 82),(R (R Z1901 u69 69) u97 97),Z2989,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1046,(R Z1984 u55 55),(R u63 Z3246 63)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4121,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,Z1242,(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨(R u73 Z650 73),(R u96 Z1426 96),(R u63 Z2396 63),Z3791⟩,⟨(R u96 Z815 96),Z1751,Z2736,Z3919⟩⟩,⟨⟨⟨Z262,Z4039,Z262,Z262⟩,(R u18 Z1094 18),(R u48 (R u40 Z2031 40) 48),Z3352⟩,⟨⟨Z519,(R Z4146 u120 120),Z519,Z519⟩,(R u18 Z1290 18),(R u48 Z2240 48),Z3613⟩,⟨Z709,(R (R Z1495 u95 95) u125 125),Z2525,Z3829⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u34 Z1800 34) 40),(R (R Z2805 u120 120) u126 126),(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z317,Z4059,Z317,Z317⟩,(R Z1151 u55 55),(R u73 Z2103 73),Z3467⟩,⟨⟨Z557,(R Z4162 u120 120),Z557,Z557⟩,Z1341,(R Z2300 u61 61),Z3697⟩,⟨Z747,(R u96 Z1528 96),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R (R Z966 u67 67) u81 81),Z1860,(R (R Z2960 u123 123) u125 125),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z380,Z4103,Z380,Z380⟩,Z1189,(R u98 Z2158 98),Z3525⟩,⟨Z616,(R (R Z1390 u95 95) u123 123),(R u48 Z2342 48),Z3756⟩,⟨(R u48 Z781 48),(R u96 Z1649 96),Z2664,Z3900⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),(R (R Z3013 u124 124) u126 126),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4024,Z185,Z185⟩,Z1058,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3319⟩,⟨⟨(R u73 Z455 73),Z4126,(R u73 Z455 73),(R u73 Z455 73)⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3586⟩,⟨(R u73 Z657 73),(R Z1444 u124 124),(R u63 Z2402 63),Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,(R (R Z2750 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z289,Z4044,Z289,Z289⟩,(R u82 Z1107 82),Z2070,Z3432⟩,⟨⟨Z530,(R Z4150 u124 124),Z530,Z530⟩,(R u18 Z1303 18),Z2253,Z3635⟩,⟨Z717,(R (R Z1499 u95 95) u125 125),Z2541,Z3837⟩,⟨Z926,(R u40 (R u34 Z1811 34) 40),(R u40 Z2878 40),Z3944⟩⟩,⟨⟨⟨Z323,(R Z4063 u124 124),Z323,Z323⟩,Z1156,(R u34 Z2119 34),Z3491⟩,⟨⟨Z588,(R Z4166 u126 126),Z588,Z588⟩,Z1349,(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨Z751,(R u96 Z1540 96),Z2630,Z3878⟩,⟨(R u18 Z971 18),Z1874,Z2965,Z3964⟩⟩,⟨⟨⟨Z400,Z4108,Z400,Z400⟩,(R Z1208 u32 32),Z2166,Z3540⟩,⟨Z621,Z1397,Z2354,Z3761⟩,⟨Z788,(R u96 (R Z1653 u95 95) 96),(R (R Z2694 u120 120) u124 124),Z3906⟩,⟨(R u82 Z1012 82),(R u40 (R u34 Z1918 34) 40),Z3091,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4005,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1027,(R u98 Z1949 98),Z3194⟩,⟨⟨(R Z405 u104 104),(R Z4113 u126 126),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u96 Z1216 96),Z2185,Z3553⟩,⟨Z633,Z1410,(R (R Z2379 u112 112) u126 126),Z3767⟩,⟨Z804,(R u34 (R Z1729 u2 2) 34),Z2710,Z3912⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4030 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1076,(R u48 (R u40 Z2019 40) 48),Z3327⟩,⟨⟨Z497,(R Z4131 u124 124),Z497,Z497⟩,(R u73 Z1271 73),(R u48 Z2228 48),Z3594⟩,⟨Z675,(R Z1469 u61 61),(R u48 (R u40 Z2453 40) 48),Z3809⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,Z2761,Z3932⟩⟩,⟨⟨⟨Z302,(R Z4049 u126 126),Z302,Z302⟩,(R u82 Z1115 82),Z2091,Z3456⟩,⟨⟨(R u73 Z542 73),Z4155,(R u73 Z542 73),(R u73 Z542 73)⟩,(R u82 Z1323 82),(R (R Z2274 u112 112) u124 124),Z3644⟩,⟨Z722,Z1509,(R u98 (R u82 Z2577 82) 98),Z3859⟩,⟨Z940,(R u98 Z1829 98),Z2932,Z3951⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4088,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3500⟩,⟨Z604,(R Z1367 u59 59),Z2329,Z3733⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1571 63),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨(R u18 Z985 18),Z1886,Z2972,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4013 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,(R u40 Z1962 40),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z4118,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1235,(R Z2196 u59 59),Z3574⟩,⟨(R u73 Z645 73),(R u96 Z1421 96),(R u63 (R u48 Z2390 48) 63),Z3786⟩,⟨(R u96 Z809 96),(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u48 (R u40 Z2026 40) 48),Z3337⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R u73 Z1280 73),Z2233,Z3601⟩,⟨Z702,Z1478,Z2511,Z3826⟩,⟨(R u82 Z910 82),(R (R Z1795 u67 67) u97 97),Z2773,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z310,Z4055,Z310,Z310⟩,Z1129,(R u73 Z2097 73),Z3463⟩,⟨⟨(R u73 Z550 73),Z4159,(R u73 Z550 73),(R u73 Z550 73)⟩,(R u82 Z1332 82),Z2294,Z3670⟩,⟨Z726,(R Z1521 u32 32),Z2594,Z3863⟩,⟨Z952,Z1852,(R (R Z2938 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨Z353,Z4097,Z353,Z353⟩,Z1182,(R u98 Z2151 98),Z3517⟩,⟨Z613,Z1381,(R u48 Z2333 48),Z3739⟩,⟨Z777,(R u96 Z1646 96),Z2654,Z3896⟩,⟨(R u82 Z999 82),(R (R Z1903 u69 69) u97 97),Z2990,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1048,Z1997,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z4122 u124 124),(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1248,(R Z2218 u111 111),Z3579⟩,⟨(R u73 Z651 73),Z1428,(R u63 Z2398 63),Z3792⟩,⟨(R u96 Z817 96),Z1754,Z2745,Z3920⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4040,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u18 Z1095 18),Z2064,Z3380⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,(R u18 Z1293 18),(R u48 Z2242 48),Z3620⟩,⟨Z714,(R (R Z1496 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3830⟩,⟨Z917,(R u34 Z1801 34),(R u40 Z2871 40),Z3940⟩⟩,⟨⟨⟨Z318,Z4060,Z318,Z318⟩,(R Z1153 u55 55),(R u73 Z2106 73),Z3470⟩,⟨⟨Z565,(R (R Z4163 u120 120) u124 124),Z565,Z565⟩,Z1342,(R Z2302 u61 61),Z3703⟩,⟨Z748,(R u96 Z1529 96),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R (R Z967 u67 67) u81 81),Z1866,(R (R Z2961 u123 123) u125 125),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z382,Z4104,Z382,Z382⟩,Z1192,(R u98 Z2160 98),Z3531⟩,⟨Z617,(R (R Z1392 u95 95) u123 123),(R u48 Z2343 48),Z3758⟩,⟨Z782,(R u128 (R u96 Z1650 96) 128),Z2665,Z3901⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),(R (R Z3017 u124 124) u126 126),(R Z3980 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4026,Z187,Z187⟩,Z1064,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3321⟩,⟨⟨(R u73 Z486 73),Z4127,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u73 Z1264 73),(R (R Z2222 u111 111) u123 123),Z3587⟩,⟨Z660,Z1447,(R u48 (R u40 Z2440 40) 48),Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R (R Z2752 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨Z293,Z4045,Z293,Z293⟩,(R u82 Z1108 82),Z2076,Z3437⟩,⟨⟨Z531,(R Z4151 u126 126),Z531,Z531⟩,(R u18 Z1306 18),Z2258,Z3637⟩,⟨Z718,Z1500,(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨Z934,(R u40 (R u34 Z1812 34) 40),(R (R Z2881 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨Z334,(R Z4064 u126 126),Z334,Z334⟩,Z1158,(R u34 Z2122 34),Z3493⟩,⟨⟨Z590,(R (R Z4167 u124 124) u126 126),Z590,Z590⟩,Z1355,(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z752,(R Z1551 u126 126),Z2636,Z3880⟩,⟨(R u18 Z972 18),Z1875,Z2966,Z3965⟩⟩,⟨⟨⟨(R Z401 u104 104),Z4109,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u96 Z1210 96),Z2170,Z3543⟩,⟨Z622,Z1398,Z2362,Z3762⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1663 1) 34),(R Z2697 u124 124),Z3907⟩,⟨Z1021,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,(R u98 Z1950 98),Z3195⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z4114,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u96 Z1222 96),(R Z2191 u59 59),Z3559⟩,⟨Z634,Z1414,(R (R Z2381 u112 112) u126 126),Z3773⟩,⟨Z805,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u48 (R u40 Z2020 40) 48),Z3328⟩,⟨⟨Z498,(R Z4132 u126 126),Z498,Z498⟩,(R u73 Z1273 73),(R u48 Z2229 48),Z3595⟩,⟨Z681,(R Z1470 u61 61),(R (R u48 Z2458 48) u64 64),Z3813⟩,⟨(R u82 Z906 82),Z1780,Z2762,Z3933⟩⟩,⟨⟨⟨Z305,Z4051,Z305,Z305⟩,(R u82 Z1119 82),Z2093,Z3458⟩,⟨⟨Z544,(R Z4156 u124 124),Z544,Z544⟩,(R u82 Z1325 82),(R (R Z2275 u112 112) u124 124),Z3651⟩,⟨Z723,Z1510,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z941,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4091,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3505⟩,⟨Z605,Z1369,(R u48 Z2330 48),Z3735⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 Z1572 63),Z2647,Z3885⟩,⟨Z995,Z1892,Z2977,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4015 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R u40 Z1965 40),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z4119,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,Z1236,Z2198,Z3575⟩,⟨Z647,Z1423,(R u63 (R u48 Z2392 48) 63),Z3787⟩,⟨(R u96 Z811 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u48 (R u40 Z2028 40) 48),Z3339⟩,⟨⟨Z517,Z4144,Z517,Z517⟩,(R Z1283 u81 81),(R u48 Z2235 48),Z3602⟩,⟨Z703,Z1481,Z2512,Z3827⟩,⟨(R u82 Z912 82),(R (R Z1796 u67 67) u97 97),Z2776,Z3937⟩⟩,⟨⟨⟨Z314,Z4057,Z314,Z314⟩,Z1130,(R u73 Z2100 73),Z3464⟩,⟨⟨(R u73 Z551 73),(R Z4160 u124 124),(R u73 Z551 73),(R u73 Z551 73)⟩,(R u82 Z1334 82),(R Z2297 u61 61),Z3684⟩,⟨Z729,(R Z1526 u32 32),Z2604,Z3866⟩,⟨Z961,Z1854,Z2958,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u40 Z362 40),(R Z4099 u124 124),(R u40 Z362 40),(R u40 Z362 40)⟩,Z1185,(R u98 Z2154 98),Z3521⟩,⟨Z614,(R Z1388 u95 95),Z2339,Z3741⟩,⟨Z778,(R u128 (R u96 Z1647 96) 128),Z2655,Z3897⟩,⟨(R u82 Z1000 82),Z1905,Z3001,(R Z3977 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),Z4022,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1051,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3317⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z4123 u126 126),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R Z1256 u9 9),(R (R Z2219 u111 111) u123 123),Z3582⟩,⟨Z654,(R u96 Z1432 96),(R u63 Z2399 63),Z3793⟩,⟨(R u96 Z820 96),Z1763,(R (R Z2747 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z1100,Z2065,Z3384⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,(R u18 Z1297 18),Z2243,Z3632⟩,⟨Z715,(R (R Z1497 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3833⟩,⟨Z922,(R u34 Z1802 34),Z2872,Z3941⟩⟩,⟨⟨⟨Z320,(R Z4061 u120 120),Z320,Z320⟩,(R Z1154 u55 55),(R u73 Z2109 73),Z3488⟩,⟨⟨Z571,(R (R Z4164 u120 120) u126 126),Z571,Z571⟩,Z1343,Z2307,Z3706⟩,⟨Z749,Z1532,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R (R Z969 u67 67) u81 81),Z1867,(R Z2962 u123 123),Z3961⟩⟩,⟨⟨⟨Z385,Z4106,Z385,Z385⟩,Z1198,(R u98 Z2161 98),Z3538⟩,⟨Z618,(R (R Z1393 u95 95) u123 123),(R u48 Z2344 48),Z3759⟩,⟨(R u48 Z784 48),(R u128 (R u96 Z1651 96) 128),Z2670,Z3902⟩,⟨(R u82 Z1010 82),(R u40 (R u34 Z1916 34) 40),Z3086,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4027,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1070 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),Z3323⟩,⟨⟨(R u73 Z488 73),Z4128,(R u73 Z488 73),(R u73 Z488 73)⟩,Z1265,Z2223,Z3589⟩,⟨(R u73 Z663 73),Z1453,(R u48 (R u40 Z2446 40) 48),Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,Z2753,Z3928⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4046 u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1109 82),(R Z2086 u9 9),Z3439⟩,⟨⟨Z532,(R Z4152 u126 126),Z532,Z532⟩,(R u18 Z1308 18),(R (R Z2270 u112 112) u124 124),Z3639⟩,⟨Z719,Z1506,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z935,(R u34 Z1813 34),Z2912,Z3947⟩⟩,⟨⟨⟨Z335,Z4079,Z335,Z335⟩,Z1161,(R u34 Z2125 34),Z3495⟩,⟨Z593,(R Z1363 u59 59),(R (R Z2326 u111 111) u125 125),Z3721⟩,⟨Z755,(R u63 Z1566 63),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨(R u18 Z974 18),Z1877,Z2968,Z3967⟩⟩,⟨⟨⟨(R Z402 u104 104),(R Z4110 u120 120),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1211,Z2172,Z3545⟩,⟨Z626,Z1402,Z2364,Z3763⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1666 1) 34),(R (R Z2699 u120 120) u124 124),Z3908⟩,⟨Z1023,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z4009 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,Z1958,Z3196⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z4116,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u96 Z1225 96),(R Z2193 u59 59),Z3560⟩,⟨Z638,(R Z1415 u32 32),(R u63 (R u48 Z2385 48) 63),Z3774⟩,⟨(R u96 Z806 96),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4032 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u40 Z2021 40),Z3333⟩,⟨⟨Z501,Z4141,Z501,Z501⟩,Z1274,(R u48 Z2230 48),Z3596⟩,⟨Z694,(R Z1471 u61 61),Z2488,Z3816⟩,⟨(R u82 Z907 82),Z1789,Z2767,Z3934⟩⟩,⟨⟨⟨Z308,Z4053,Z308,Z308⟩,(R u82 Z1120 82),(R u73 Z2094 73),Z3460⟩,⟨⟨Z545,(R Z4157 u126 126),Z545,Z545⟩,(R u82 Z1329 82),Z2276,Z3661⟩,⟨Z724,Z1519,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z948,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4093,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3506⟩,⟨Z611,Z1370,(R u48 Z2331 48),Z3737⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 Z1573 63),Z2652,Z3886⟩,⟨(R u82 Z997 82),(R (R Z1900 u69 69) u97 97),Z2978,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1044,Z1971,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z4120 u120 120),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,Z1239,Z2205,Z3577⟩,⟨Z648,(R u96 Z1425 96),(R u63 Z2394 63),Z3789⟩,⟨Z814,Z1746,Z2733,Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),(R u48 (R u40 Z2029 40) 48),Z3341⟩,⟨⟨Z518,(R Z4145 u120 120),Z518,Z518⟩,Z1288,Z2239,Z3603⟩,⟨Z705,Z1490,Z2513,Z3828⟩,⟨(R u82 Z914 82),Z1799,Z2779,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z315,Z4058,Z315,Z315⟩,Z1141,Z2102,Z3465⟩,⟨⟨(R u73 Z554 73),(R Z4161 u126 126),(R u73 Z554 73),(R u73 Z554 73)⟩,Z1337,(R Z2299 u61 61),Z3686⟩,⟨Z735,(R u96 Z1527 96),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R (R Z964 u67 67) u81 81),Z1855,(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u40 Z373 40),(R Z4101 u126 126),(R u40 Z373 40),(R u40 Z373 40)⟩,Z1186,(R u98 Z2157 98),Z3524⟩,⟨Z615,(R (R Z1389 u95 95) u123 123),(R u48 Z2341 48),Z3745⟩,⟨Z779,(R u128 (R u96 Z1648 96) 128),Z2656,Z3898⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1906 34) 40),(R (R Z3012 u124 124) u126 126),Z3978⟩⟩⟩,⟨⟨⟨⟨Z184,Z4023,Z184,Z184⟩,Z1053,(R (R Z2007 u104 104) u119 119),Z3318⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z4125,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R Z1260 u9 9),(R Z2220 u123 123),Z3585⟩,⟨(R u73 Z656 73),(R u96 Z1437 96),(R u63 Z2401 63),Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,(R (R Z2748 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u82 Z1103 82),Z2067,Z3385⟩,⟨⟨Z529,(R Z4149 u124 124),Z529,Z529⟩,(R u18 Z1299 18),Z2247,Z3633⟩,⟨Z716,(R Z1498 u125 125),(R (R Z2539 u81 81) u97 97),Z3835⟩,⟨Z924,(R u40 (R u34 Z1810 34) 40),(R u40 Z2875 40),Z3943⟩⟩,⟨⟨⟨Z322,Z4062,Z322,Z322⟩,(R Z1155 u55 55),Z2117,Z3489⟩,⟨⟨Z584,(R Z4165 u124 124),Z584,Z584⟩,Z1344,Z2311,Z3716⟩,⟨Z750,(R u96 Z1538 96),Z2623,Z3876⟩,⟨Z970,Z1872,(R (R Z2964 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨Z391,Z4107,Z391,Z391⟩,(R Z1203 u32 32),(R u98 Z2163 98),Z3539⟩,⟨Z620,Z1394,(R u48 Z2345 48),Z3760⟩,⟨(R u48 Z786 48),(R u128 (R u96 Z1652 96) 128),Z2673,Z3904⟩,⟨(R u82 Z1011 82),(R u40 (R u34 Z1917 34) 40),Z3087,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4028,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1072 u69 69) u81 81),(R u48 (R u40 Z2013 40) 48),Z3324⟩,⟨⟨(R u73 Z489 73),(R Z4129 u120 120),(R u73 Z489 73),(R u73 Z489 73)⟩,(R u73 Z1267 73),(R u48 Z2224 48),Z3591⟩,⟨Z671,Z1455,(R u48 Z2448 48),Z3805⟩,⟨(R u18 Z891 18),Z1770,Z2755,Z3929⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4047,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1113 82),(R Z2088 u9 9),Z3445⟩,⟨⟨(R u73 Z539 73),Z4153,(R u73 Z539 73),(R u73 Z539 73)⟩,(R u82 Z1316 82),(R Z2271 u112 112),Z3641⟩,⟨Z720,Z1507,(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z936,(R u98 Z1827 98),Z2920,Z3949⟩⟩,⟨⟨⟨Z336,Z4081,Z336,Z336⟩,Z1167,(R u34 Z2131 34),Z3496⟩,⟨Z594,(R Z1364 u59 59),(R Z2327 u125 125),Z3722⟩,⟨(R Z771 u95 95),(R u63 Z1568 63),(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨(R u18 Z981 18),Z1880,Z2969,Z3969⟩⟩,⟨⟨⟨(R Z403 u104 104),Z4111,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u96 Z1213 96),Z2174,Z3546⟩,⟨Z628,Z1403,(R (R Z2376 u112 112) u126 126),Z3764⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1668 1) 34),Z2700,Z3910⟩,⟨Z1025,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
