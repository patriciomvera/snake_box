import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 113260301500446) (lf 548875) (lf 548875)) (lf 3288670247) (lf 114363102478478) (lf 139104060407996)) (node (node (lf 113810124972175) (lf 12482797626) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 120410684874907) (lf 3309875)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 127558852591782) (lf 3408225)) (node (lf 10551960966121102983182) (lf 1630279) (lf 132506789224625) (lf 3539327))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 14027448465) (lf 3187075)) (node (node (lf 7674638256168252850316) (lf 827459) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213631667) (lf 12839492374438441811996) (lf 3440961)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 136905372803241) (lf 3178857)) (node (lf 6509830175) (lf 126458200121478) (lf 134706483716307) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 16241680498) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 133605092909203) (lf 3457297)) (node (node (lf 14161207443) (lf 138552290541646) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 70925010313297) (lf 3244363)) (node (lf 120407194837147) (lf 8389107741) (lf 1062978719843958954) (lf 3375473)) (node (lf 88521290481808) (lf 13893197963) (lf 66528305913909) (lf 10201333784))) (node (node (node (lf 95118293082253) (lf 16241770610) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 14430036119) (lf 3227941)) (node (node (lf 47830836387863) (lf 136354072559706) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501730326) (lf 827491) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 1499295) (lf 15906726061) (lf 3375481)) (node (lf 98967590600866) (lf 1941725) (lf 16712114409) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 10604027934) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 53331750412361) (lf 25636634718)) (node (node (lf 113810124955783) (lf 12483035194) (lf 113810124955783) (lf 113810124955783)) (lf 32439150206995) (lf 120960977551514) (lf 3408183)) (node (node (lf 118209782210711) (lf 131957099724906) (lf 118209782210711) (lf 118209782210711)) (lf 1116994424628740264) (lf 62129454243913) (lf 3514795)) (node (lf 10805829775) (lf 56630687948871) (lf 132506990543024) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 10994736873683535806474) (lf 50033618231379) (lf 3285391)) (node (node (lf 1812111379) (lf 16241279043) (lf 1812111379) (lf 1812111379)) (lf 8929061901273753084066) (lf 16980353181) (lf 3547567)) (node (lf 50031738724379) (lf 102816351084699) (lf 1925227) (lf 3342697)) (node (lf 53328528777233) (lf 5436416009) (lf 134156727894194) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 16912769148) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 133055538421906) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 106390194929471084095471648) (lf 3440975)) (node (lf 120407060603019) (lf 139100906021037) (lf 1941613) (lf 3506545)) (node (lf 417827) (lf 129207314800843) (lf 139104933028083) (lf 131951596797976))) (node (node (node (lf 17043571204103) (lf 12214362166) (lf 17043571204103) (lf 17043571204103)) (lf 3288702993) (lf 1753240) (lf 3162407)) (node (node (lf 47832446984211) (lf 15704342624) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 1892455) (lf 3490135)) (node (lf 103914386186381) (lf 4094107681) (lf 16980484269) (lf 3187075)) (node (lf 10846928731713944436742) (lf 1695823) (lf 68727329366109) (lf 126454307012636)))) (node (node (node (node (lf 89070240874630) (lf 133051511095326) (lf 89070240874630) (lf 89070240874630)) (lf 11879653543) (lf 53331750412305) (lf 1056893)) (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 68725987057755) (lf 3359035)) (node (node (lf 31337759285257) (lf 133057014022256) (lf 31337759285257) (lf 31337759285257)) (lf 33539064422427) (lf 66528037642313) (lf 3260771)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 64329148555347) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 1335392) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 50033618214931) (lf 3449251)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 6510338127) (lf 3260741)) (node (lf 50029859659787) (lf 4094124061) (lf 1630362445917274154) (lf 3457387)) (node (lf 6509830169) (lf 50033081278475) (lf 2007157) (lf 10939990040))) (node (node (node (lf 13624270987) (lf 13825851470) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 6241820693) (lf 3359007)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424759956) (lf 63229100089443) (lf 3178833)) (node (lf 120409073901723) (lf 851282596235411612) (lf 68727060930605) (lf 3506547)) (node (lf 1466531) (lf 1053962173398212746) (lf 136355885498548) (lf 86871887822876))) (node (node (node (lf 9961593089371192508422) (lf 12214599734) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7583703057) (lf 51133398278171) (lf 3162411)) (node (node (lf 47832446984199) (lf 16912449632) (lf 47832446984199) (lf 47832446984199)) (lf 8120639543) (lf 1612345848116068390) (lf 3440987)) (node (lf 8117414155484147122316) (lf 1441222253529727008) (lf 62129722695729) (lf 3416479)) (node (lf 127004935774343) (lf 43435743043599) (lf 14020102025498824900668) (lf 136349911810076)))) (node (node (node (node (lf 2617368583) (lf 1425571) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 62128917192721) (lf 8657969249)) (node (node (lf 114908697059469) (lf 13825065027) (lf 114908697059469) (lf 114908697059469)) (lf 92487031319405306755432466) (lf 53332555767837) (lf 3277117)) (node (node (lf 10268893333) (lf 138554706460786) (lf 10268893333) (lf 10268893333)) (lf 1414163272303001626) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 2214846489) (lf 127007486173319) (lf 1666395641519816786) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 102158438002440724053245970) (lf 3383707)) (node (node (lf 12013707411) (lf 128656685744206) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 6376087583) (lf 3211591)) (node (lf 85232590831888008332066826) (lf 68723570860061) (lf 130307900137643) (lf 3244397)) (node (lf 88521357598865) (lf 12175328513094792527882) (lf 68727329415253) (lf 10201096216))) (node (node (node (lf 7453250302387237781643) (lf 1425509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510351) (lf 1540282755446259734) (lf 3490079)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 133606435250403) (lf 3162451)) (node (lf 8043618172539944263826) (lf 1532087) (lf 16175177963) (lf 3277173)) (node (lf 10773348927599370633250) (lf 1663117) (lf 1693423836756607080) (lf 100066027552796))) (node (node (node (lf 87420906365063) (lf 131953610063926) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 12765570287955625000986) (lf 3211569)) (node (node (lf 87421443301511) (lf 16241279077) (lf 87421443301511) (lf 87421443301511)) (lf 8120639541) (lf 128108608413863) (lf 3277149)) (node (lf 18144022421519) (lf 614467) (lf 13577380161132188991536) (lf 3408255)) (node (lf 6715398561535624495238) (lf 12322848423038629232654) (lf 139104664395965) (lf 11678236702))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117658348077086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 114363102445710) (lf 1139544861982818492)) (node (node (lf 113811198713999) (lf 113262180548666) (lf 113811198713999) (lf 113811198713999)) (lf 797232803100295312) (lf 120960977617098) (lf 3326259)) (node (node (lf 118208171532435) (lf 133056342933606) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 127008761233574) (lf 3440993)) (node (lf 10551960966121102950414) (lf 47834058006599) (lf 132506990739664) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 13825064995) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 132505178595473) (lf 3195139)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602945163411) (lf 16980353243) (lf 3473729)) (node (lf 1269787) (lf 12550824107) (lf 131957033582760) (lf 3211625)) (node (lf 2214830105) (lf 5436416071) (lf 134706483716275) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 133605361344659) (lf 3211543)) (node (node (lf 12013756563) (lf 119861129461846) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 53332555735073) (lf 3293515)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 129758144315562) (lf 3408241)) (node (lf 1335331) (lf 15772377291) (lf 112434528969722038816768052) (lf 10201374744))) (node (node (node (lf 10537279629) (lf 16644423800) (lf 10537279629) (lf 10537279629)) (lf 11745452175) (lf 118211594469526) (lf 3260709)) (node (node (lf 47832447000599) (lf 138553095848026) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 860261) (lf 3408215)) (node (lf 85837127663781805736280076) (lf 1433759) (lf 16980517101) (lf 3424633)) (node (lf 1368103) (lf 1810573) (lf 16712114361) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 126454441230366) (lf 1204363) (lf 1204363)) (lf 3288670217) (lf 62127843434569) (lf 8658067577)) (node (node (lf 113811198697607) (lf 12483076154) (lf 113811198697607) (lf 113811198697607)) (lf 63225878454323) (lf 120410617757850) (lf 3424567)) (node (node (lf 118209782145159) (lf 133056611369066) (lf 118209782145159) (lf 118209782145159)) (lf 1531963) (lf 62129454243881) (lf 3539297)) (node (lf 10671579279) (lf 47834057990151) (lf 132506722107568) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 14630469667) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 63227757764691) (lf 3293443)) (node (node (lf 1812127763) (lf 16643981379) (lf 1812127763) (lf 1812127763)) (lf 8929061900174174208146) (lf 138553297944732) (lf 3178821)) (node (lf 32437673615379) (lf 1548349) (lf 58830516477995) (lf 3359083)) (node (lf 6509830173) (lf 12101532530700077023240) (lf 134156727763122) (lf 85772107743256))) (node (node (node (lf 13624254603) (lf 12215238710) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 6241820755) (lf 3293467)) (node (node (lf 46732801122323) (lf 128657222615126) (lf 46732801122323) (lf 46732801122323)) (lf 12416622741) (lf 12987084341976450596896) (lf 3457359)) (node (lf 120409073885339) (lf 139100906021021) (lf 68727060930667) (lf 3359091)) (node (lf 811043) (lf 120410416439435) (lf 136905641320629) (lf 133051108442136))) (node (node (node (lf 43432789811215) (lf 113261912113206) (lf 43432789811215) (lf 43432789811215)) (lf 7583703085) (lf 2031768) (lf 3211559)) (node (node (lf 30238650327047) (lf 16107044960) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 57731273482311) (lf 3539287)) (node (lf 8117288054694580748428) (lf 4094042145) (lf 1135039063399415980) (lf 3219847)) (node (lf 10847144904496058220550) (lf 44535523139655) (lf 68727329366077) (lf 128653330300956)))) (node (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 62127843434513) (lf 8658034801)) (node (node (lf 26940249612303) (lf 133053390143546) (lf 26940249612303) (lf 26940249612303)) (lf 63225878437907) (lf 53332555816989) (lf 3391803)) (node (node (lf 10330428900450345598996) (lf 136355548954736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 32439015923739) (lf 66528037642281) (lf 3309923)) (node (lf 18144022470673) (lf 98531217821732469624815622) (lf 64329148555315) (lf 9664225296))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 6862972516324592599178) (lf 63227757748243) (lf 3482023)) (node (node (lf 5570256915) (lf 13825212494) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 6510338079) (lf 3293509)) (node (lf 50031738740763) (lf 8389107771) (lf 1630361895557480490) (lf 3506539)) (node (lf 6509830161) (lf 58829174300683) (lf 68727597867123) (lf 11678187544))) (node (node (node (lf 11476885643) (lf 14362722390) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 1761367) (lf 3408159)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 120409073868947) (lf 1135011022429913260) (lf 13429734148749317144620) (lf 3539315)) (node (lf 1859747) (lf 1712331) (lf 138555110105268) (lf 10469269532))) (node (node (node (lf 87420906365067) (lf 12214640694) (lf 87420906365067) (lf 87420906365067)) (lf 11216124826914660876304) (lf 51133398212635) (lf 3244331)) (node (node (lf 84023517546404981246148614) (lf 15435874405) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136297) (lf 1612345298024710182) (lf 3473755)) (node (lf 8117414157133615890572) (lf 1441222253529661472) (lf 62129722499121) (lf 3506557)) (node (lf 127005875364007) (lf 12322848423588720623686) (lf 14020102025498824769596) (lf 138548935098396)))) (node (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 12396716465226540187664) (lf 1056881)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945179827) (lf 68725987057693) (lf 3350935)) (node (node (lf 10805780631) (lf 138555109113976) (lf 10805780631) (lf 10805780631)) (lf 1414163272302936090) (lf 136905372803303) (lf 3457383)) (node (lf 53328528793625) (lf 127008023044231) (lf 1666395641519816754) (lf 9664462864))) (node (node (node (lf 1006739467) (lf 16107044899) (lf 1006739467) (lf 1006739467)) (lf 4094009387) (lf 102158438020455122562727954) (lf 3178765)) (node (node (lf 14161191059) (lf 131955220676686) (lf 14161191059) (lf 14161191059)) (lf 4094074901) (lf 6376054863) (lf 3375433)) (node (lf 85232590957988797898440714) (lf 8389107765) (lf 129207851638955) (lf 3309933)) (node (lf 88521223381137) (lf 12175328519691862294538) (lf 68727329415221) (lf 113259898847256))) (node (node (node (lf 1206988891270258698) (lf 15436464230) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 11879702695) (lf 12617996332616565440534) (lf 3522847)) (node (node (lf 17044108140563) (lf 128657491050586) (lf 17044108140563) (lf 17044108140563)) (lf 30239992635415) (lf 128658297348258) (lf 3277139)) (node (lf 8043618172539944263818) (lf 1532079) (lf 132507057873069) (lf 3309941)) (node (lf 1417385) (lf 1810641) (lf 13872528070710125199416) (lf 102265050841116))) (node (node (node (lf 96216999387271) (lf 133053121708086) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 12765570287955624935450) (lf 3244337)) (node (node (lf 100615985504407) (lf 16643981413) (lf 100615985504407) (lf 100615985504407)) (lf 8120639529) (lf 127558852821190) (lf 3342685)) (node (lf 17044242358287) (lf 680003) (lf 13577380161132188794928) (lf 3441023)) (node (lf 8486285992611741450374) (lf 113813078204559) (lf 139104597410012) (lf 100066161770526))))) (node (node (node (node (node (lf 1138823) (lf 119857371365406) (lf 1138823) (lf 1138823)) (lf 2751782921) (lf 113813011087502) (lf 1139544861982818492)) (node (node (lf 113810124955787) (lf 117660227125306) (lf 113810124955787) (lf 113810124955787)) (lf 1466419) (lf 990912328639266970) (lf 3391797)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280857) (lf 1908841) (lf 3473761)) (node (lf 10551960965571011592206) (lf 56630151028807) (lf 132506990739632) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 16174948497) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 15704342595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213598867) (lf 14832853149) (lf 3506497)) (node (lf 32437673631771) (lf 12550824091) (lf 136355080093864) (lf 3260777)) (node (lf 53328528777241) (lf 7047028807) (lf 134706483585203) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 119861130453138) (lf 3490073)) (node (node (lf 14161240211) (lf 14362083414) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 12987084341976450695248) (lf 3342667)) (node (lf 120407060603027) (lf 103916399665309) (lf 1062978719843958954) (lf 3457393)) (node (lf 319523) (lf 14698504331) (lf 112434676543674628493180980) (lf 126454038577176))) (node (node (node (lf 1171471) (lf 16912859260) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 16711868569) (lf 3309861)) (node (node (lf 30238650327059) (lf 827488) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 893029) (lf 3424599)) (node (lf 86322065875085) (lf 102266796621982) (lf 139104396091565) (lf 3449251)) (node (lf 56628540153895) (lf 1941645) (lf 136905574121656) (lf 10469769244)))) (node (node (node (node (lf 1335435) (lf 128653464518686) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 44535523123217) (lf 8658067569)) (node (node (lf 113811198828687) (lf 126456320278586) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 1810525) (lf 3506487)) (node (node (lf 7896026205551422750854) (lf 136355146301546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064487979) (lf 66527500755017) (lf 3162467)) (node (lf 10671546511) (lf 56630151012359) (lf 1085497268139327664) (lf 11678122000))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 129204227498123) (lf 63228026200147) (lf 3326211)) (node (node (lf 3422740499) (lf 16912449603) (lf 3422740499) (lf 3422740499)) (lf 8929061901273685835922) (lf 6510338139) (lf 3195205)) (node (lf 50029859659795) (lf 4094124085) (lf 1630362445917470794) (lf 3391851)) (node (lf 2214797329) (lf 1663051) (lf 1099011914909499570) (lf 86871619387416))) (node (node (node (lf 10403045515) (lf 12483674170) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 7852433491) (lf 3375389)) (node (node (lf 29139004497941) (lf 131955757547606) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 12987084341976316379168) (lf 3490127)) (node (lf 120407194820755) (lf 139100905971869) (lf 62129722712109) (lf 3391859)) (node (lf 1368227) (lf 129206509461643) (lf 139104664576181) (lf 136349643374616))) (node (node (node (lf 43432789794827) (lf 117659958689846) (lf 43432789794827) (lf 43432789794827)) (lf 3288670225) (lf 1794139) (lf 3260711)) (node (node (lf 47830836371463) (lf 16241279072) (lf 47830836371463) (lf 47830836371463)) (lf 3825655849) (lf 1612345848116297798) (lf 3359067)) (node (lf 8117414157133615939732) (lf 3825606689) (lf 1974385) (lf 3375485)) (node (lf 127005338443943) (lf 44535523139599) (lf 68727329235005) (lf 131951865233436)))) (node (node (node (node (lf 1006706695) (lf 138549069316126) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 62128917192777) (lf 8658034785)) (node (node (lf 44532435656719) (lf 136351925076026) (lf 44532435656719) (lf 44532435656719)) (lf 92484965266054652776169490) (lf 68725718605853) (lf 3506491)) (node (node (lf 10330428900450345598984) (lf 138554572243056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11584825526706189451290) (lf 108807456308923179341512744) (lf 3342691)) (node (lf 2214846493) (lf 127008023109831) (lf 64329148424243) (lf 113259361976336))) (node (node (node (lf 92919001391241) (lf 15436374118) (lf 92919001391241) (lf 92919001391241)) (lf 8633913990596238000266) (lf 63228026183699) (lf 3514795)) (node (node (lf 5570453523) (lf 13825253454) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 6376087639) (lf 3342661)) (node (lf 50031738707987) (lf 68723570860085) (lf 130307900334283) (lf 3539307)) (node (lf 88521357631641) (lf 58829979607051) (lf 66528306159701) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 14631157850) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 1540282755446358086) (lf 3440927)) (node (node (lf 98966248267922) (lf 14630518874) (lf 98966248267922) (lf 98966248267922)) (lf 31339772796967) (lf 106994141352965631956762658) (lf 3260753)) (node (lf 120409073868939) (lf 1135011022429913244) (lf 13429788193594314358828) (lf 3178869)) (node (lf 368681) (lf 1810635) (lf 2039929) (lf 10940022812))) (node (node (node (lf 96216999387275) (lf 126456051843126) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 50033349713947) (lf 3309867)) (node (node (lf 87421443301523) (lf 15704342629) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 128108608643271) (lf 3490139)) (node (lf 1302559) (lf 1441222253261226016) (lf 62129454063665) (lf 3359103)) (node (lf 127005338427527) (lf 12322848423588720623630) (lf 14020102025498287898684) (lf 10603487262)))) (node (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 12396716473473078722576) (lf 1056865)) (node (node (lf 7674566190327676371080) (lf 14630469699) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213615283) (lf 12839366271999406669852) (lf 3375425)) (node (lf 10268893321) (lf 1414162721943142426) (lf 132506789404841) (lf 3506535)) (node (lf 2214846481) (lf 117661570228358) (lf 1666395641519685682) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 16107462768) (lf 1812062219) (lf 1812062219)) (lf 3020251149) (lf 133605361377491) (lf 3211535)) (node (node (lf 10403111059) (lf 133054732320846) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 6376054815) (lf 3424585)) (node (lf 87421711769747) (lf 4094009373) (lf 129758144512202) (lf 3342701)) (node (lf 88521290514584) (lf 14698537163) (lf 68727597867093) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 15704899690) (lf 86321394720907) (lf 86321394720907)) (lf 97318524477583) (lf 14430134471) (lf 3178789)) (node (node (lf 17044108140551) (lf 131956025983066) (lf 17044108140551) (lf 17044108140551)) (lf 1396146674501828646) (lf 133056343859362) (lf 3293523)) (node (lf 8043618172539877081226) (lf 1532063) (lf 16980484331) (lf 3342709)) (node (lf 1482921) (lf 1941713) (lf 1693423836756607032) (lf 10469531676))) (node (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 12765570287405265141786) (lf 3162419)) (node (node (lf 118208171548823) (lf 16912449637) (lf 118208171548823) (lf 118208171548823)) (lf 8120639513) (lf 127558852821158) (lf 3318163)) (node (lf 10551681742394114621454) (lf 811075) (lf 13577380161131920359472) (lf 3473791)) (node (lf 8486322021408760414342) (lf 114363102478534) (lf 139104597409980) (lf 102265185058846))))) (node (node (node (node (node (lf 1204359) (lf 10603986974) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 1712209) (lf 1056863)) (node (node (lf 113811198697611) (lf 119859250413626) (lf 113811198697611) (lf 113811198697611)) (lf 32439284441139) (lf 120960977617050) (lf 3359031)) (node (node (lf 118208171532423) (lf 138553901154406) (lf 118208171532423) (lf 118208171532423)) (lf 136901614182553) (lf 66528037642343) (lf 3490145)) (node (lf 10805829787) (lf 56630687899719) (lf 1085497268139327664) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 10994520700901422022666) (lf 1728595) (lf 3260675)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 139103053766813) (lf 3522881)) (node (lf 50029859676187) (lf 12550758555) (lf 136355549880488) (lf 3309929)) (node (lf 2214830097) (lf 7047094345) (lf 134156727894226) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 16912449571) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 133055269986450) (lf 3244315)) (node (node (lf 14161436819) (lf 14362124374) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 12987084341976450695200) (lf 3359055)) (node (lf 102814874558603) (lf 139100906021045) (lf 129207784521898) (lf 3482023)) (node (lf 352291) (lf 15772246155) (lf 112434676557187076642734132) (lf 128653061865496))) (node (node (node (lf 17043571204107) (lf 102266795671606) (lf 17043571204107) (lf 17043571204107)) (lf 1450033) (lf 2031830) (lf 3326245)) (node (node (lf 47830836371475) (lf 15435874400) (lf 47830836371475) (lf 47830836371475)) (lf 1515577) (lf 958565) (lf 3473751)) (node (lf 103914386186389) (lf 4094107697) (lf 16175177901) (lf 3506553)) (node (lf 56628540137479) (lf 1062970472298791052) (lf 2072701) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 62128917192783) (lf 8658067553)) (node (node (lf 6420178585566483398790) (lf 128655343566906) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225878470707) (lf 53332555817045) (lf 3522871)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 33539064487963) (lf 66527500754985) (lf 3228003)) (node (lf 720663361889681550) (lf 98530627489893313900199942) (lf 1990771) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 786467) (lf 13355901063) (lf 13355901063)) (lf 129204361715851) (lf 63228026216531) (lf 3350935)) (node (node (lf 5570224147) (lf 117661569302606) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 6510338135) (lf 3227973)) (node (lf 32437673615371) (lf 4094124077) (lf 1630362445917470762) (lf 3441003)) (node (lf 53328528744465) (lf 58829979639883) (lf 133605831098546) (lf 10200834072))) (node (node (node (lf 11476787339) (lf 1425475) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 7852499029) (lf 3490077)) (node (node (lf 46731190542357) (lf 133055269191766) (lf 46731190542357) (lf 46731190542357)) (lf 16443220149) (lf 1859683) (lf 3539279)) (node (lf 120407194820747) (lf 139100905906333) (lf 68726792478765) (lf 3424627)) (node (lf 1400995) (lf 129207314768011) (lf 139104933028021) (lf 138548666662936))) (node (node (node (lf 43432789794823) (lf 119858981978166) (lf 43432789794823) (lf 43432789794823)) (lf 7583703081) (lf 51133398278219) (lf 3309863)) (node (node (lf 47832447049751) (lf 16643981408) (lf 47832447049751) (lf 47832447049751)) (lf 3825655833) (lf 1612345848116297766) (lf 3391835)) (node (lf 8117414157133615939724) (lf 1441222253529727024) (lf 62129722695761) (lf 3391869)) (node (lf 127005875314855) (lf 44535523106831) (lf 14020102025498824900700) (lf 133051376877596)))) (node (node (node (node (lf 1543626759) (lf 1425443) (lf 1543626759) (lf 1543626759)) (lf 12416589993) (lf 53331750363153) (lf 1056889)) (node (node (lf 82209907429036952849072140) (lf 138550948364346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031301390908245950482) (lf 68725987057749) (lf 3522875)) (node (node (lf 84122774184073) (lf 136355683172466) (lf 84122774184073) (lf 84122774184073)) (lf 1414163272303001642) (lf 108807751456828358694338600) (lf 3408231)) (node (lf 53328528793629) (lf 118211393151111) (lf 63228563054643) (lf 117657408552976))) (node (node (node (lf 92368641532038) (lf 15704342563) (lf 92368641532038) (lf 92368641532038)) (lf 1417261) (lf 102157552558725185994768402) (lf 3547567)) (node (node (lf 10403094675) (lf 126457662455886) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 6376087631) (lf 3162439)) (node (lf 50031738707979) (lf 68723570860077) (lf 130307900334251) (lf 3178861)) (node (lf 88521357631633) (lf 12175256455500754599946) (lf 66528306159669) (lf 102264782405656))) (node (node (node (lf 13624500363) (lf 1425504) (lf 13624500363) (lf 13624500363)) (lf 11879702699) (lf 1540282755446358038) (lf 3473695)) (node (node (lf 98966516703378) (lf 14630559834) (lf 98966516703378) (lf 98966516703378)) (lf 31339772796951) (lf 106994141370980030466244642) (lf 3342673)) (node (lf 6862900449933387776138) (lf 1135011022429847708) (lf 139104396091627) (lf 3228021)) (node (lf 434217) (lf 1941707) (lf 66528306077753) (lf 11678220316))) (node (node (node (lf 113809185431691) (lf 128655075131446) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849709) (lf 12765570287955625001034) (lf 3326251)) (node (node (lf 118207768879251) (lf 16107044965) (lf 118207768879251) (lf 118207768879251)) (lf 3825639449) (lf 128108608643239) (lf 3244381)) (node (lf 18144022454295) (lf 581699) (lf 13577380161132188991568) (lf 3383707)) (node (lf 127005875298439) (lf 12322848423588720590862) (lf 139104664527037) (lf 10940039198)))) (node (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 16174948559) (lf 3162371)) (node (node (lf 7674638247921714299016) (lf 786499) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602810945683) (lf 12839492372788973043740) (lf 3408193)) (node (lf 10268876937) (lf 12685107371) (lf 136904835915945) (lf 3539303)) (node (lf 53328528793617) (lf 126457663250566) (lf 1666395090623021106) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 16241279011) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 120410953375891) (lf 3244303)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (lf 93091568025198314593337364) (lf 6375989279) (lf 3195211)) (node (lf 87421711769739) (lf 8389107757) (lf 129758144512170) (lf 3285391)) (node (lf 88521290514576) (lf 15772278987) (lf 68727597867061) (lf 119856968712216))) (node (node (node (lf 9731940491) (lf 16107552880) (lf 9731940491) (lf 9731940491)) (lf 11879702671) (lf 14430134423) (lf 3195173)) (node (node (lf 30238650343447) (lf 133055537627226) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828630) (lf 133056612294818) (lf 3342675)) (node (lf 1286173) (lf 1499311) (lf 139104127639725) (lf 3252619)) (node (lf 1482925) (lf 1712269) (lf 1693423836756508728) (lf 113260167282716))) (node (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 121510733439179) (lf 3277107)) (node (node (lf 118207768879239) (lf 128658296356966) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 1044962122311188646) (lf 3375457)) (node (lf 10551960966121102983190) (lf 1459221260487163970) (lf 132507057660081) (lf 3506559)) (node (lf 1384489) (lf 936862535504150670) (lf 139104597278908) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfca48ec2710f19 0x13b248fc40f0962 0x13ba490c37706fa 0x13b2491c1c50396) (w 0x24742be49258702 0x19463bb8650924f 0x24ae0bf89298d3a 0x24b6473850711dd)) (q (w 0x5fa497c7770d39 0x12b40d089318266 0x24ce4708813112a 0x100249ac04f011d) (w 0x24e604189378842 0x1d8a353c6370d4d 0x24f6350893b8eca 0x13ea49fc1331111))) (q (q (w 0x1d94381494189b2 0x177426587638ec6 0x68425984ca9287 0x251e28385d8928b) (w 0x252646c81331119 0x18224a5c6510dfd 0x253e31a894d8efe 0x254e0c189518cb2)) (q (w 0x255631c87750c11 0x1ddc3b049578ec2 0x1bfc3bb877492b3 0x2576265895b8c12) (w 0x1e1a4afc7770d21 0x19924b0c80f0832 0xdfc0ec86b30dfa 0x25964ab85dc92c7)))) (q (q (q (w 0x1c6a4b3c1b30995 0x25ae27989698c66 0x1a1a4b6c957128d 0xf24241495992b2) (w 0x25c610a852692df 0x1d024b9c3d30805 0x18242be87750eee 0x18dc32d49758a0e)) (q (w 0x182431b87808cb7 0x684077893092ef 0xcc43f64979895e 0x25f6099818092f7) (w 0x25cc202497f8342 0x249e28389269303 0x260e25684b31009 0x260c46a84b9100d))) (q (q (w 0x6840ce879a9307 0x261e37f84ca930b 0x26260e882a50021 0x197433ec7690cf9) (w 0xb7214bc1d9052e 0xccc1b7498b85e2 0x16fc19a85f0931b 0x107c1cf498f8c16)) (q (w 0x66c06f81829323 0xb0616082a69327 0x2656125824d0bf9 0xc5c4cbc95f0d39) (w 0x183c0d0833306e2 0x266e2ab85829333 0x1c024cec5c90b55 0x424cfc76f0ee2))))) (q (q (q (q (w 0x1c2438349a19052 0x1b2a4d2c6a51347 0x1c2436646cb8e8e 0x18c6318868a8d9b) (w 0x1a7a345c94b0991 0x20124d3c76f0ee2 0x52400849a9896a 0x1ddc37649ab828a)) (q (w 0x1a524d7c6ff135b 0x1dc434949b18c6a 0x1bd24dac6531367 0x187444449b19362) (w 0x187430888f0936f 0x26ee30e88d49373 0x26ae41089ab110d 0x51c416c82d0021))) (q (q (w 0x50e4d5814b0286 0x23c20a3c9ad0ed9 0x212400849ab894e 0x26fe4188010937b) (w 0xff2410c8210021 0x1dec30449c1872a 0x25de4bb868e9387 0x128c4e2c3bd0911)) (q (w 0x27264d28372938f 0x272e25884bb1189 0x2736459808d10ad 0x12bc457808d10a5) (w 0x2c0ac49cd939a 0x12f4457415982b6 0x12ec401415b9002 0x420adc15b097e)))) (q (q (q (w 0x1a1a4e7c14d029e 0x24f42ee46878eee 0x274e343869c93a3 0x1a324eac2850631) (w 0x275e32c82e10c6a 0x19544ecc7650dc9 0x1b824eec45913b7 0x18c432a49df8eee)) (q (w 0x207640e801093c3 0x278e43682f111a1 0x1dba4f2c9df0dfd 0x18d432c49e78ee2) (w 0x21c417888ee8c6b 0xa64314867e8cb3 0x20a40f046298cc6 0x27a6355837e9053))) (q (q (w 0x199a424c84903c1 0x201a317c1d90c5e 0x1332333c4bd095e 0x17242d444cd933e) (w 0x27b6029801093d7 0x13224f7c4d90a7d 0x1ddc36349f1895e 0x1dc437746c78dfe)) (q (w 0x195e365865693e7 0x146c46449f587ee 0x186447749f7919a 0x158c2c449f98c26) (w 0x187430b88ee93f7 0x7b428e850093fb 0x26a64d4880293ff 0x26a425e84b91185)))))) (q (q (q (q (q (w 0x28061e584829353 0x280e19983310fe5 0x18241b9892f0ee9 0x2192502c341125f) (w 0x13c2503c7d70682 0x20640084a098a0e 0x209641280109417 0x199c46284b31005)) (q (w 0x2836268880c8ccf 0x13444744a0f9022 0x283c25988ed1423 0x20c425987f69427) (w 0x8ac2b085409063 0x7340fd4541877e 0x84410a858a83f7 0x285e2928584942b))) (q (q (w 0x223440581250fd1 0x1dfe384877e9433 0x27e447586151225 0x286e319874493f3) (w 0x1f94478849511a9 0x92c12a8542943b 0x1d843bb872a943f 0x28861cc84028e57)) (q (w 0x1d3a511c4270915 0x1ddc3a54a258eca 0x289e1cb84028e97 0x28a60ed81df0611) (w 0x28ae24383d50915 0x1a22516c74b0e81 0x1012517c74d0ee2 0x1d842ef4a31872e)))) (q (q (q (w 0x41c08180109467 0x28de2038402946b 0xdc451cc9970631 0x28f63b4861e9477) (w 0x28fe0ec80030cba 0x1772520c5050bb5 0x16cc4094a438b6a 0x1d363b8874c948b)) (q (w 0xa522ca451029 0x1d0a30fc6210c3e 0xbc201462193ce 0x291e0a689be8e87) (w 0xdc2524c3a10809 0xbc43e64a4b8656 0x265c18d4a4d85de 0x2946178884a949f))) (q (q (w 0x17ca31bc6370d2d 0xce42f94a538b66 0x14f252ac6070936 0xbd42ee4a57899e) (w 0x13760e984dc85eb 0x296602980550a8d 0x151a52dc3c90809 0x28ca52ec04f00a2)) (q (w 0x155c29f4a338a0e 0x18ce31986a294bf 0x298625884b31001 0x298445984bf100d) (w 0x298e4c183c914c3 0x28ea532c5b10bf5 0x1d1251dc6070662 0xcac2ff46338c66))))) (q (q (q (q (w 0x155c2fd4a678b62 0x29ae1478a3a94d3 0x29b63d684b30f81 0x29be43884b30ff5) (w 0x120a538c28f0b3d 0x20c40084a738946 0xdc44e982de9063 0x16642a48a6494eb)) (q (w 0x215c25987f894ef 0x23a4259880c94f3 0x29f63a3873094f7 0x29fe30082cf0bf5) (w 0x1cb2540c28f0631 0x1344299472d8ee2 0x1d3c3b2872e9507 0xc5a3a7c5990a5a))) (q (q (w 0x15242c14a858c6e 0x2a26133858a950f 0x1aac36cc7690db1 0x2a3628284ec9517) (w 0x226044808d1415 0x217a046c3c90915 0x152c2fa491d923a 0x2a464ef8740951f)) (q (w 0x122a549c39f08c5 0x152c2bd4a95887a 0x2a663b28718952f 0x100254dc3950809) (w 0xc42314a9d809a 0x86c292402d805a 0x118a292c5830b12 0xb0c1a84a9f872e)))) (q (q (q (w 0x2a8e1ed84889543 0x14c253bca770a59 0x1ec40084aa594fa 0x18e43b685f48f63) (w 0xc51e86aa8c73 0xa3451f46ab86fe 0xb3c2e94a3d850e 0x2aa6133858c954f)) (q (w 0x2aae42884bb10a5 0x2ab642984b510a9 0x2abe42884b110ad 0x132a558c9c9098d) (w 0x1c243a44ab38832 0x2ade1e483fc956b 0x76255cc5ff10c9 0xc7c2fe46298c52))) (q (q (w 0x2af61eb85fa9577 0x5fc55fc94b098d 0x120c091848d1583 0xc6a561c43d152a) (w 0x1dc43294ac58672 0xc644da8180958f 0x23aa4dac333033a 0x16cc4b24ac98c3a)) (q (w 0x2b364ad84c69597 0x11dc567c9f30ef1 0x183c2488ad18c12 0xec43554ad3895a) (w 0xb7c4f081828763 0x18441a0837095ab 0x185c4e8837095af 0x2b6630d860893a3))))))) (q (q (q (q (q (q (w 0x2b6e29983130b3d 0x1bb623b86390dd9 0x169c28285b10bb1 0x152c2964add89f6) (w 0x2b8628d858a95bf 0x279622c89e50995 0x24c4563cac70ddd 0x1aaa571c13308f6)) (q (w 0x11540738ae58852 0x10c45724ae788b2 0x1df63be860895cb 0x1c6e38d8ae98e8e) (w 0x177c13385050b15 0x11ea575c2fd06ea 0x160a576c3af024e 0x253c37a4aef87c2))) (q (q (w 0x131c1b485dc929f 0x1cc43a386f295e3 0x1bce1d7853308ee 0x604398c94b0995) (w 0x5fa4a5c06b0822 0xe542314af3824a 0x2bde248847a95eb 0x182254ec0551539)) (q (w 0x2bc42f94af98ef2 0x26bc2634af18b66 0x1b1257ec47915f7 0xc1dc862d0d36) (w 0x2c062ae853c95ff 0x2ad43834b03877e 0x6cc5598927156b 0x15da493c78d0832)))) (q (q (q (w 0x16aa582c509082a 0x25dc16f4b07850a 0x132c36383f292ef 0x2c2e0d9878c9613) (w 0xb7c583c5b1160d 0x25440bf4b0d8bba 0x2c464f082de961f 0x1cc40bf4b1382fe)) (q (w 0x2c5e2078576962b 0x3bc4eec9dd02fd 0x2c6e0d587d69633 0x217a58ec4090995) (w 0x1eca58fc4cb081e 0x5c43eb4b218336 0x17c424a832b1647 0x1dfc3744b258bde))) (q (q (w 0x2c9e22c877f8c12 0x131a4a8c9511261 0x126c5664b298e02 0x2cb61a587d69657) (w 0x2cbe248849310ca 0x2be255cc4911572 0x2cce3b78b318ee2 0x12445664b358bde)) (q (w 0x2ae62468ab8966f 0x1de259cc1a10ff1 0xdfa59dc76f0ee2 0xc427e46b58d6a) (w 0x141c38d84ec967b 0x269c2fa471b90be 0x2cfe199884c934f 0x1d125a0c7f906ba))))) (q (q (q (q (w 0x2ba62bb874595d2 0x2c9a374c7090dd1 0xccc31c4b2781de 0xd74304884d0eea) (w 0x2cec2fa46398ff2 0x8c44c44b438c12 0x1c6e38d885a968b 0x2d1e153800b0465)) (q (w 0x182418e86370f01 0x2d2e4b6885e9693 0x2b5e38586a715ad 0x2d363b08a510bbd) (w 0x2b32347c6a90d1d 0xac1fe4b4f8362 0x256c2624b518802 0x10125aac40716a7))) (q (q (w 0x2d5e54f8397004e 0x2cee3048b3b0be1 0x1c1c38487730be9 0x15dc55a84c496b3) (w 0x2d363bb8b4c96b7 0x1e32194c3290465 0x24c0c882670142 0x65c591409380ca)) (q (w 0x443fc80c30172 0xcac3c680770102 0x1db426285f50832 0x2b343ba87770dfe) (w 0x217c30688190c12 0x1e3404087f89647 0x2d5c591840096bb 0x1ddc37f84c49647)))) (q (q (q (w 0x18345a94b5f8eea 0x2d86428840f10be 0xe82591c85f1646 0x2d841d0c3fd16a2) (w 0x1244256885f1646 0x16ac2d88b349647 0xf841eb85491646 0x217c30683e507ba)) (q (w 0x219424884ad0ab2 0x6842634b238aba 0x13c5a28232966b 0x18245a6877496c7) (w 0x2c8e5918856969b 0x2152194c0530651 0xf841eb8b230906 0x7bc5a28b469647))) (q (q (w 0x147c27d84fd0062 0x151c16381e10ba6 0x2c8c26c85a70b5e 0x20641eb855d0ac2) (w 0x10640cf84c89647 0x1ddc3c687f90dfe 0x443ba8077010a 0x2d441d084410c12)) (q (w 0x217c30c88190802 0x124442f8b2316c2 0x12b42ae83dd10ca 0x2a4422a4b4790ae) (w 0x15645a34a918aee 0x1e340cf87f8968f 0x2d1e1eb8b4696c3 0x132c2bd809307ed)))))) (q (q (q (q (q (w 0x1d9437f87410d92 0x115437086e50eee 0x5fa049c40f095e 0x109c04946c981de) (w 0xf941d088510712 0x219430783d707ba 0x156442f88570aba 0x2d1c42a843d10a6)) (q (w 0x24e2a4885b1646 0x1d6a370c77f08a9 0xdfc2e286b30dfa 0x17642ef82b90eff) (w 0x1d043b08b05168f 0x13b25b2c5070c32 0x15840f04b678a0e 0x7bc27e4b698b96))) (q (q (w 0xa6c2d44b6b8a3e 0x2943c64b6d8b96 0x131426384190322 0x17bc3b787710e02) (w 0x12225b7c4ad0922 0x2dbc42a844313da 0x151c0f882130422 0xf841ee83e509fa)) (q (w 0x2da4432851f07ae 0x152440c85b10b92 0x84e04984d91646 0x2d6c282845d09f5) (w 0xf744e08851081e 0x31c2a4844507ae 0x24c26c82130b52 0x11b425684911646)))) (q (q (q (w 0xca424449ed90be 0xf5c1f085610a8e 0x16a442a832989b2 0x24c26c821313da) (w 0x20642ae886510be 0x16a406384448427 0x84e109885693db 0x2d4a357c6af06fd)) (q (w 0x18842f74b69881e 0xc41ce46218aee 0x14145b7c4fb09fa 0x2dce1cc850296e3) (w 0x140a5bac1910995 0x2c924b8c4fb12e2 0x2ec43285a90b62 0xf841f280c5018e))) (q (q (w 0x2c8c2a484450aba 0x2c96236809309b2 0xc6c349cb310d25 0x2dde22e8b229663) (w 0x1dbc3b886e308a9 0x2c8c2138b250edf 0x11b455688530702 0x24c26c897116ee)) (q (w 0x149c59e4b258426 0x174c02981dd0022 0xf842d485470912 0x110c19483d70aba) (w 0x84c4b88b2510aa 0x24c26c8b231032 0x156442f40938ab2 0x24c2ae88650c1a))))) (q (q (q (q (w 0x84e0998b408127 0x17ea194c333062d 0x12445a94b238b92 0xf6c5918865164b) (w 0x12b40278401080e 0x7ea59ec3bf0a86 0xd64172823303b6 0xa8c08285ab0bc6)) (q (w 0x2dde23287b283f7 0x1e3404087f90336 0x131420384190802 0x18243ba87770dfe) (w 0x12b442f8491159a 0x2aec4ca823296f3 0x2cf45bc88650b92 0x26561df85431032))) (q (q (w 0x3dc55dcb210ff1 0x28d640c8011146a 0x2c924cac0931329 0x217c428840f095a) (w 0x1f5c0d28acc9643 0x2c96591848d0952 0x11943d98b2110ca 0x265604984ad132a)) (q (w 0x212c56180df0f65 0x29e40fd819708ca 0x150c4e780110ff2 0x7ee40c8b57153a) (w 0x8841938ac51099 0x1c1c38486950a86 0x2144557840f098a 0x128c3eb886503f6)))) (q (q (q (w 0x120c24684a507b6 0x215451583c30246 0x215c42f8093132a 0x265630c885683f7) (w 0x1ddc0d986ff13e1 0x101c21087750f1a 0x12bc1df83a10c12 0x12bc5af49cf90a6)) (q (w 0x2b164288ad9081e 0x214c257885f139e 0xe8456249cf8922 0xf0c241848d07b6) (w 0x217c25789cf10aa 0xefc1d049cf90a6 0x2c861ae884c95b3 0x26540fd89cf10ad))) (q (q (w 0x2b1442b49cf90be 0xf6c25183a1155a 0x2194591848d07aa 0x26540fd8853139e) (w 0x11ea0fdc09310be 0x3b457383b10262 0x115422c84310852 0x1b943bc87710dde)) (q (w 0x11ea377c77b0eca 0x108449a47798266 0x13b41c0898107fa 0x18243bd87650e32) (w 0x3f4235493596ae 0x1c64276838108c6 0x24d4304877b0eca 0xefc29e84cf0a86)))))))) (q (q (q (q (q (q (q (w 0x40423549358126 0x12b449a499588c6 0x218c2838613126b 0x77c2e949cf90ae) (w 0x54c06182330b56 0x215451580530022 0xefc5ab8543139e 0x273e2f380931032)) (q (w 0xe14562c6b306fd 0x133c33284ed0dfa 0x16fc10485a703b2 0x177c2be85b10b7a) (w 0x1d9c38e8749128e 0x13142a887070e12 0x103c283861316b6 0x21541e184828e0f))) (q (q (w 0x2abc383848d0922 0x213c42b89cf10a2 0x217c42d8859102e 0x169a3b3c1fb10c6) (w 0x13b44e7c5b1099e 0x1d943b08719128e 0x184c3ba877b0eee 0xb1c2e947198a0e)) (q (w 0xe82573c5a70b5e 0x1c1c42883bf16aa 0x216440b884f0922 0x12d442d88630c26) (w 0x7ec42f885710a6 0x2aac3834b3d8ece 0xf6c1d0885710a2 0x21541e18483091a)))) (q (q (q (w 0x205c4278767167a 0x218c42f885b10b2 0x24d442b470783f6 0x184c38c86088ecf) (w 0x1c6642f84ad10b6 0x255430986ff1289 0xe0423180fd0ff2 0x2144207846b0e32)) (q (w 0x184c42b84ad0ece 0x217c0fd88630a0e 0xf0c539476790b6 0xe842108926926b) (w 0x249e42d8613077e 0x249c42883890e31 0x2154431885f10b6 0x219449a8aad10a6))) (q (q (w 0x24d442a876710ae 0x7ee0fd870710ca 0x16aa383c7630bb1 0x9240f08b630b96) (w 0x2d442c185890a42 0xefc20f85430802 0x11945a787b28e33 0x183c42884b70ecf)) (q (w 0x1d6c2e149278922 0x1bf4426898d0572 0x2d04359835d0be6 0x1bbc1bf82670ff2) (w 0x101c20484290b12 0x205c42784c508aa 0x183c25b85d510b2 0x1db437f869d0922))))) (q (q (q (q (w 0x1d9437287750eee 0x81c28c46b38ef6 0x1822372c4ed09e6 0x249c42983890d66) (w 0x12dc42d858f0c1e 0x24c0fd871910a2 0x2d72359c8571032 0x1492377c1a10366)) (q (w 0x215c256849116aa 0x218c30581fb0126 0x14840f046b38d66 0xf6c1618a1f0b06) (w 0x2c8c2d585fd07aa 0x6cc1b847198b92 0x4cc3fc836114a2 0x1aa434e86970636))) (q (q (w 0x18243ba87810eee 0xc7c30a832b109a 0x2abc300878d0442 0xf6c212854310ae) (w 0x218c292841f07a6 0x206435988650e32 0x132234bc1fb0126 0x1aa603583f50d8e)) (q (w 0x4cc0938b2d1099 0x8cc12485888d67 0x120c193805307b6 0xf0c2a188191456) (w 0x1dd6545837e8e33 0x7ec34b871910a9 0xd6442541fb8126 0xca44264697909a)))) (q (q (q (w 0xca614282210646 0xb7a38cc7090de9 0x2d2c42d477b81de 0x1a4e3498318924f) (w 0x2192545cad7098d 0x12342488aab8bf6 0x2abe4ad84c8955b 0x2b3e3048acf08f1)) (q (w 0xe241f94ad78252 0x2d2e1c4891e967b 0x2d6e190824b0465 0x2bda5aec06b1369) (w 0x1db437a85f30426 0x1a4434a87770e12 0x12b41918329109a 0x215430088650922))) (q (q (w 0x16c442b83c307aa 0x15c5ad83ad0b4e 0x27bc26c85af0a7a 0x84e40c809303f6) (w 0x217c194c51b0b05 0x18044328ae70c1a 0x15c5ad83d507a6 0x14f410988190b5e)) (q (w 0x24c0fd84d913de 0x84e035818083f7 0x1a4603589f50301 0xaaa26dc1d309b5) (w 0x7340fc42ab83a2 0x137e0e984de83f3 0x8d2119c1cf0465 0x7340fe4235839e)))))) (q (q (q (q (q (w 0xab60e882ac83fb 0xa9a154c1d10551 0x74416042a783a2 0x21604280888583) (w 0x8a2044c61b1591 0x184c4a34229838e 0x145627185148deb 0x25122e2c4e70b89)) (q (w 0xddc1c947778c3a 0xeee1bc83ba8727 0xeda1dcc3790771 0x138c28b43b786f2) (w 0x146627185188a2f 0x170a2e3c4e70b8d 0x72414c45c389ce 0xa560e482948533))) (q (q (w 0x15520f4c1c503d1 0x13942a9455589ca 0x10ee1bd843a8aa7 0x10e221bc37b086d) (w 0x71c113443986f6 0x7ae0e281ea844f 0xe3a1c8c3770721 0x72c26a438f86ee)) (q (w 0x134e0e584d289ab 0x264a26bc1cb09ad 0x273433348198966 0xbd630a82f4928b) (w 0x2bda498c4b91261 0x18645594947895a 0x25fe259897e9327 0x2bfa14bc1c9052d)))) (q (q (q (w 0x12bc4f249cd86f2 0xec61bc83b093cb 0x2c224fac61d1561 0x12fc4a54ab18962) (w 0x2ace2568b369297 0x2c52564c37b15c9 0x12b457e4ae58966 0x1a4625f869095ef)) (q (w 0x261a502c6111409 0x18ac00149878c2e 0x18b631680028c57 0xa311c6230005) (w 0x189c00146258c4a 0x189e32e81d88007 0x76232ec65f03b1 0x198c0ec465f8cc2))) (q (q (w 0x76633281d88cc3 0xdfa15fc685057d 0x1ac41bf46638d5a 0x199635e83aa86ff) (w 0x18221d5c6bb0755 0x1dc415f46098f02 0x19963b28664857f 0x1912320c7470c81)) (q (w 0x1c2432746458e12 0x1a163b4870c8c9f 0x19a2356c7690d6d 0x1da433846698ed2) (w 0x1ac63b586be8ce3 0x1972311c76b0c45 0x1dac331465d8ed6 0x1ade3af870e8cc7))))) (q (q (q (q (w 0x189235dc75f0ead 0x1d7c32f46258ebe 0x1abe3af86ae8cbf 0x19b235ec73f0e21) (w 0x1cfc36a466d8e7e 0x1b5639f87248d7f 0x1982001c73f0005 0x1cfc1bf46618e7e)) (q (w 0x192e37e864a86ff 0x1b72361c6fd0d85 0x1bf431546dd8dfa 0x1bf637e8ac48c57) (w 0x1a0a33bc69b0ced 0x1a6c31646838d36 0x7360e680108c5b 0x420e9c1d30021))) (q (q (w 0x73c00841c38386 0x7460e88010839f 0x4234dc7f70021 0x21040084709906a) (w 0x1c3e41e80108e1b 0x42388c7d50021 0x20e40084725908a 0x463c580108e7f)) (q (w 0x782004c00903c1 0x3c0f0400d801a 0x7861be84d4801f 0x135a269c37d09a5) (w 0x13840f044d586fa 0x134e27084d283c3 0x251226ac4e109a9 0x18444c644d79396)))) (q (q (q (w 0x1b2625e86c88e8f 0x252a3abc4b915c5 0x183c559475f833e 0x1da625e8b268ecb) (w 0x7ec3b5c4270dc1 0x1e061c083fc8ee3 0x31c0e8839b0889 0x1f561d78b3c8f17)) (q (w 0x7423fbc3670bb5 0xdc241ac00d0012 0xf842c448398662 0x21062b18524907b) (w 0x15ea422c9550d39 0xd843fc47458e8a 0x1fe41b0884a928b 0x263631586809297))) (q (q (w 0xc624e5c3c11415 0x49418c4ab38666 0xe82571c331158b 0x49c3644afd877a) (w 0x1d04138857a95ff 0x6043fc4b0992aa 0x2b7c53e877c962b 0x18b2593c85d10be)) (q (w 0x2cde0c180ed01ce 0x1aaa59ec33f0c5d 0xdca5adc38b0706 0x25c25afc3330c66) (w 0x133c2964b63899e 0x2dee422837496f3 0x2dc24d3c9a706e5 0x3042224b71899e))))))) (q (q (q (q (q (q (w 0x2dfe106862e96fb 0x177a59fc359167d 0x99c2828375127a 0x282a5c0c5890b06) (w 0x2e0e006800f0012 0xa145c2c4270b55 0x2e261118962970f 0x217442f854b1685)) (q (w 0x2e2e28d8aee9687 0x162c2a48267134d 0x1d124d3c51b0b06 0xf5c30047458a96) (w 0x4140858a0a971b 0x118c1cd8a0a820b 0x2e3e1de84008217 0x2e460918427090d))) (q (q (w 0xfca5c9c4350761 0x2ccc2f94b958702 0x152c1d786ec972f 0x2e6642283708ddb) (w 0x17ca5cdc92906e1 0xa3c5894b9d8b2a 0x2e7e0bf87f89627 0x2e862fd85490aed)) (q (w 0x2e8e1fa803d08f9 0x17625d2c6fd0e4d 0x1cea5b8c59916e2 0x14525d3c5530dfa) (w 0x2b7a5d4c65d0e46 0x16cc26886f50e56 0x2a745a88a0a8e57 0x152c59d4bab8902)))) (q (q (q (w 0x2eb62a889629677 0x2ebe0a7814d1415 0x121a5d8c54b0aed 0xeb42414bb38246) (w 0x116c1f98427176b 0x270c4a689d90d9a 0x2ee628d8b6e976f 0x2aaa5ddc333125d)) (q (w 0x1802555c5b10b66 0xb3c2e84bbd859e 0x2f0651286f0977f 0x5cc0b780b701a9) (w 0x2f1628285829787 0x270c512893b16e1 0xebc5684b71924e 0x17ec5df8600978f))) (q (q (w 0x198c35c8392977f 0x247c1fa85110036 0x253449d86cd0bb2 0x11f25e4c40f1386) (w 0x1fe40998777135e 0x2f2e1ac8361109a 0xebc050806507e9 0x15ec42e8267123a)) (q (w 0x15241f2855d07ba 0x268c3a084c5155a 0x103c4a689550d9a 0xf5429e491d90be) (w 0x10945858372979b 0x2f3e2c2858304ce 0x1552568c3ad15a1 0x14cc5e8c52d047e))))) (q (q (q (q (w 0x2de62a48b7897a7 0x1a943c689a312cd 0x101c2c18bcf084a 0xd3c5c1851d0b06) (w 0x2ab430085cd0656 0x124c3eb848d0ac6 0x99c0d589f492cf 0x12a419585890fae)) (q (w 0x158c2fd85fd07b6 0x2f5e3ba843897ab 0x2cbe2468b2f0c01 0x18b25b8caab16e1) (w 0x14c423e80430156 0x2e8c3164bd9875e 0x134c2cf80ad0762 0x1c4c5b8854917b2))) (q (q (w 0x123424786fd0d6a 0x13141c483830716 0x1b344d1845508ae 0x276451289f30e5a) (w 0x103c4e18af9129a 0x205c427885910be 0xec6429842f10a2 0x115423b83eb0989)) (q (w 0x25344ec89f31346 0xe4a5b8c9c315f2 0x103c1fa891f0036 0xcac11c831a8727) (w 0x2ae42ff81d9109a 0x205c42c85b10b6e 0x11bc2cc4ba3891a 0xebc23984d31746)))) (q (q (q (w 0x1bf435c87130726 0x141c28985110cc6 0x213c42c85770af6 0x182431b840f091e) (w 0x253436689c3144a 0x13121c9c9550e82 0x83c28a4ba39346 0x25945edc5d917b3)) (q (w 0x24ec268859117bb 0x1c8c39c8bd31386 0x2f1c21686630d5e 0x2f4e57c872d075e) (w 0xd84426828f1095 0x2f862178b7097bf 0x109c29e83ad08ed 0x215a5f1c1fb09b2))) (q (q (w 0xec25f2c85f16d2 0x218c42b839308a6 0x2efa1c9c85110be 0x12342c783930a92) (w 0x2d942d88bc88727 0x213c42c8955123a 0x21741d7885f10ca 0x114c43185490126)) (q (w 0x8844f743b190c2 0xebc239885d0636 0x21643048bc90c6e 0x249c274848f109e) (w 0x180442685b10656 0x114c1d88b2f155a 0x123c1c9886108ce 0x215c42f8be5091a)))))) (q (q (q (q (q (w 0xe4e432885110c6 0x17f21d8c56310c9 0x6ac2d887d7069a 0x9fc2828b830bb2) (w 0x1e342c485830502 0x24ec26284070822 0x25344e18acd1346 0x215c1d8847390ca)) (q (w 0x6c42634b6590c6 0x2f8e5f185249793 0x21425f2c27f1705 0x2d9642a839316ca) (w 0x163c5f3c563177d 0x17642828bce97d3 0x18244e186a71276 0x2ab430085b10656))) (q (q (w 0xe4c5b2848d0762 0x219442a886310ae 0x2d9656d847c8727 0x2f3e262840917a5) (w 0x176a5e9c1b106e1 0x2fae289857d0412 0xe4a5f6c49116d1 0x2dd45f6846d07d2)) (q (w 0x2fb6207894d1346 0x154a5f7c1a11681 0x155c2394bf18e72 0x1414543447390ca) (w 0x16cc2ec85ef17e7 0x279c4e1893b08e6 0x268c262840715f2 0x153c0ec4473929a)))) (q (q (q (w 0x17bc2f982b7041e 0x16cc56586fd0bb2 0x21745e38bcf085a 0x279c262840908e6) (w 0x270c57c89a31276 0x205c4278859129a 0x11ce5f6885f10c6 0x1eca5e7c4cf0b35)) (q (w 0x10443c681bb15d6 0xe4c0c884cb080e 0x2fd60c8839295d7 0x268c353893b15d5) (w 0xfa44a686091386 0x124c3eb886308da 0x2fb442f84730922 0x2bae19f81d888e7))) (q (q (w 0x78421c86dd0e25 0x2fb604988608dbb 0x152422685ef0761 0x2cc2048bd717ef) (w 0x279c4d1847b098a 0x2f1c57c894d13e6 0x21645f6885d075e 0x2f8a5f6c453109e)) (q (w 0x27cc4d184c5080e 0x21845f68af9129a 0x2f8e5b4885f08e6 0x2f5c2268bc50bb1) (w 0x131405984070812 0x24ec4f989a308f6 0x2f1c4e18af9129a 0x2fb45f1885d075e))))) (q (q (q (q (w 0x218c427885908a6 0x2f165b4885f08e6 0xfe25f1c4d915cd 0x2fb61c58459002e) (w 0x2dc421381fb10c1 0x14cc1c481e097f3 0xf40218bfb87f2 0x27a43898bed0c3e)) (q (w 0x11ec26284090dfa 0x27cc39686cd1346 0x270c57c894d13b2 0x10a45fc885d075e) (w 0x2f144298b710862 0x11cc40b884f10b2 0x2f160d0894488e7 0x17125fcc4d90a79))) (q (q (w 0xe4a5fec5df0572 0x103c4a689a316ea 0x124423683e910be 0x7bc280439388e6) (w 0x2ff65fe85d896eb 0x2aa21d8c4910761 0x2fd42658373080e 0xcac2d885d90a0a)) (q (w 0x268c1d88601155a 0x270c4a686a71276 0x218c1f483930c12 0x1244432848d08da) (w 0x11bc48f439388e6 0x17342d443b188aa 0x5416c81e888e7 0xfdc27885df040a)))) (q (q (q (w 0xdfc204850d0cca 0x2a6442788590cda 0x1bf457542059276 0x17c4107850d056e) (w 0x10ec2d98acb0bb2 0x158c43282050db6 0x205c42788590a92 0x1b3457c89e71276)) (q (w 0x1164057844b129a 0xe244e189d908aa 0x13a420385248ccb 0x10400b862c8cdb) (w 0x19b4554c3f707e6 0xe2422c8455015e 0x1ad4427881710a6 0x21942d985d90a1a))) (q (q (w 0x1b6c21d858f177e 0x112c0578665040a 0x24ec366845508b2 0xe244e1894d13b2) (w 0xe4c431884f10b2 0x2592102c853091a 0x14540eb820f0b8a 0x1bf4391875b17fa)) (q (w 0x75e4e1893b0cc6 0xabc19e82fb03b1 0xa045c1837306ea 0xcf640b885904ce) (w 0x115422c80af0875 0x217429683eb0a2b 0x21842e2c1e10126 0x2f6c56546658a92))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c36c86650b66 0x198c37e89e90e46 0x10242b18865092e 0xe4c431884f10b2) (w 0x2764102856d10a6 0x2be439689c31276 0x3a4073894a8ccb 0x11642198aa88cdb)) (q (w 0x1bec357838308aa 0x63a4a5c49f0dee 0x2bae0bc87f90282 0x2bc21d8aa90dbd) (w 0x14b221dc45508b2 0x2b7426c885d176a 0x1cb44e1893b084e 0xe04430885515f2))) (q (q (w 0x21741d9852c9553 0x115c336862d0126 0x1ad438981e11552 0x10ec1c1838b0dfa) (w 0x205c427885910c2 0x1cb44e189d910b6 0x15244a686cd15f2 0x2b2c1b485f095bb)) (q (w 0x219424b8add0b66 0x218c33284cb0ac6 0x814429848d0726 0x25344d18af913ce) (w 0x1b642e246658a92 0x102437e89e90e26 0x21842a4884f10b2 0x10241c1843a8b8b)))) (q (q (q (w 0x17642f6837295bb 0x160c2c4850504ce 0x182435384070986 0x2f725dac9c31276) (w 0x2baa5edc9c31276 0x2bae06c819100ca 0x21741d9866d0c59 0x2bac1fa83ad17f2)) (q (w 0x2f6c2f48aa908ae 0x1f5c1c58bb50996 0x1b6424d81e10a2a 0x27a40eb87230e26) (w 0x216433186fd0d6a 0x268c42d856d091a 0x1b3456e885510c2 0x205c4e189d9129a))) (q (q (w 0x1c8c5ed41d7909e 0x2bac1fb466d8cc6 0x10241c184cb08b2 0x126c2d987d70cda) (w 0x75c2c78bbf10ca 0x2154431884f10b2 0x15b4429848d0726 0x1b344e189d9040a)) (q (w 0x75e332894d1346 0xd3428082111705 0xe042828585069e 0x219422a85d90c02) (w 0x125c225844f0fae 0x24ec33281d70932 0x123443189c313b2 0x75e102885b10a6))))) (q (q (q (q (w 0x1452102c3c317f1 0x109c0fd46658eea 0xcf23bac86108aa 0x2f642ee433d84fe) (w 0x3045054aa98bb2 0x9241ae82328183 0xf3c2cc84cf0a7e 0x5042438489084e)) (q (w 0x101c26581a10ff2 0x17c25dac5830b0a 0x7642a8857b0482 0x1c4c269859b0562) (w 0x2fac2ec85110dfa 0x24ec51285b31596 0x286c57c89e71386 0x17a42ec4bd98efa))) (q (q (w 0xe044a04bdd8aee 0x14a45ec88610eea 0x276440b884f10b2 0x2b2a3bac85b1386) (w 0x263c1134beb86da 0x14bc1d9823903b2 0x15ec5f581e1164e 0x21643ba885d0a96)) (q (w 0x2be44f3872d102e 0x1c4c42f877d1436 0x1abc37e86730a0e 0x2f7428285130a22) (w 0x24ec4278859092e 0x132c3be8a1b1386 0x217c207894d1346 0x2f761b6857a8eeb)))) (q (q (q (w 0x213c42c81ab1295 0x1b344e189d9102e 0x103c4a689a30996 0x1abc37b849e9297) (w 0x21645ffc1ab17eb 0x213c4a58add109e 0x1b344e189d9102e 0x103c4a689a30996)) (q (w 0x214c0eb877510be 0x12223bac39310c6 0x1ddc0fb87f9175e 0xfd41d6850114a2) (w 0x17641c08aeb0a0a 0x115422b892712ca 0x1264225844f0fae 0x1b344d184cb0eea))) (q (q (w 0x270c4a689d91276 0x214c0eb885f081e 0x12341c9885510c6 0x166405a843683af) (w 0x10f40fd47758b36 0x2bae1e1853c9297 0x15645da4c018ab2 0x10fc0a48a0a976b)) (q (w 0xe6c601c4830912 0xeb45da84df09f6 0x102428283a507e6 0x163c2d9866d0bb2) (w 0x24ec512884f10b2 0x25344d186cd1386 0x118a5dac4e90ada 0x11ac1cd8c0581fe)))))) (q (q (q (q (q (w 0x121c1e281451416 0x2ed4430843d0906 0x21540eb848d10c6 0x126c3eb84970726) (w 0x17c41228372976b 0x130c17c81d9067e 0xeea603c81710b2 0x30261fb83f30082)) (q (w 0x301c3ba84eb09a2 0x1bf44f486c10db2 0x1764287850d0d5e 0x213c42c8acb0b66) (w 0x24ec51286090d4e 0x1b3457c89e71386 0x272275c497129a 0x1ecc0dd86c187b2))) (q (q (w 0x18b423180db004a 0x5fc032806d01b2 0x102426186b50302 0x205c4278859080e) (w 0x4c24d87d7092e 0xe0460287b2980f 0x301c26583f30336 0x1fe4505875f0f1a)) (q (w 0x48c0a08055028a 0x10f42418487075a 0x301e24d87d7091a 0x102420784eb0cd9) (w 0x16cc24b884f10b2 0x2ed4275885a8cdb 0x301c430845310c6 0x196c4a686cd1346)))) (q (q (q (w 0xe4c42a81d70c12 0x152c5f5857a89d7 0x13ac42f86f517b2 0x21842d9866d0996) (w 0x213c42c8497180e 0xe4c42a8863102e 0x182432d81d708a6 0x268c36689c31276)) (q (w 0x13ae3be8a1b129a 0x2194336c48d17cd 0x2ffa5dac58f09d6 0x21642ec8bd98a22) (w 0x132c4e1893b109e 0x15da5f5c94d1346 0x2fac555854917b2 0x286c246884f10b2))) (q (q (w 0x268c20784cb0efa 0x15245ee4aab929a 0x132c5558a43177e 0x163c5da885f081e) (w 0x270c49d848d10c6 0x1df450d894d1346 0x290e1c984eb10ca 0x14142b1833d0b19)) (q (w 0x2fd437e875b17fa 0xcf6432884f10b2 0x11ac01281bb0139 0x19406c83d908c6) (w 0x282c3fc818102fe 0x12643eb81450282 0x130c42f878d067a 0x101c204840f0822))))) (q (q (q (q (w 0x120c02a812310c6 0x218421e848d090e 0x3fc55d433d90aa 0x118c51aca35020e) (w 0xcf426583f30702 0x120c24383ad00aa 0x13ac5218861087a 0x196c49d86cd1346)) (q (w 0x18244e1894d0d4e 0xe4c42a81d7091a 0xcf628e8be483af 0x268c5788be710c9) (w 0x2be44a6893b13ce 0x2da442f88631386 0x2c6a275c58f03ae 0x268c5788865094e))) (q (q (w 0x2534566893b13ce 0x218c27589c315f2 0x13ae0eb839310aa 0x218442a80930409) (w 0xadc317420590b6 0x176410787290a9e 0x25945ed85ef0be6 0x2be44f389c31276)) (q (w 0x177c106836e856f 0x17ac2a781d905f6 0x78428a83eb0a5a 0x1bf44f487130db2) (w 0x217415b85bf0b7a 0x205c4278859040a 0x2da4429839310c6 0x276430486a709d6)))) (q (q (q (w 0x2be439689c31276 0x25344d184c50812 0xda42f9420583ae 0xade57c89e712ca) (w 0xe2415b85bd0cc9 0x218c4278859040a 0x2b3427588530726 0x131420489c313b2)) (q (w 0x8160eb894d1346 0x25940d0894514a1 0x13ac2d88bd489d7 0x217c4328acd09d7) (w 0x75c431820516d2 0x30c51a810a840b 0x42e2418487078a 0x28ac1f1804d0139))) (q (q (w 0x13d42318a35023a 0x6c43d9810b15de 0x136a085c43d0322 0x169c2d5810b03f6) (w 0x16c42d98861087a 0x13142038acd056e 0x2192085c94d1346 0x10443c6810b09d6)) (q (w 0x253456689a3098a 0x75c4318b6910be 0x42e1c98855040a 0x2fe20ebc99f098d) (w 0x1e40c742058126 0x1f5c3c680f90282 0x6c40d581b30f66 0xd9215bc7f90322))))))) (q (q (q (q (q (q (w 0x1b4355439382ea 0x17ae1ea8bf889d7 0xdd2345c68b02fd 0x3dc50549458d3a) (w 0x314223499f81fe 0xbec3a34a438912 0xe2422a4aab84de 0x2bc621384549577)) (q (w 0x2eb417d826f06dd 0x17d42f985bf0b7a 0x121c213859c9637 0x2f661d68488976b) (w 0xdc2085c10b10ad 0x1622533c96514ce 0xdcc1338bdb8ab2 0x2f7619986090d4e))) (q (q (w 0x27c25f2c3c30911 0x1f5c34a849b1346 0x2f9409181410632 0x2d041b0884b051e) (w 0x21943fc8bdd080e 0x215c3fc8b2110c2 0x2c864d184ca93e3 0x217c5eec40f12b9)) (q (w 0x27c642b89f117d7 0x1fe415b8baf17c9 0x63c07c80c097cb 0xeb41e783f500ca) (w 0x1ecc0a084870912 0x6440d581b10fae 0x103c3be86cb0183 0x2f944f84bff90be)))) (q (q (q (w 0x12943eb49f190ae 0x2f962468acd0356 0x27c2605c3e10a79 0x17924f8c85717ca) (w 0xdc42f982e70b62 0x1c2c38086a713ce 0x30364d384070992 0x303e32f86730451)) (q (w 0x10c10482e90472 0xc5c18c837106e6 0x2be430489b30d4e 0xd84426884b051e) (w 0x205c42c8b4106ba 0x219429487f910c2 0x30440d88b769823 0x146c6064b778216))) (q (q (w 0x27c45bb8852981b 0xf4c24449f190ae 0x173c12783510282 0x146c30085830b0a) (w 0x2dde1ae855714d2 0x304608587f917d6 0x268c58f855715d5 0x215460884dd129a)) (q (w 0x1fe45bb8bfe95d7 0x2cb41194b778216 0x14fc1e7824b0356 0x2cb62ab86010a7a) (w 0x2cb442f840f0181 0x2ddc26e877d0d96 0x128c42a87f915d6 0x30642a885713e2))))) (q (q (q (q (w 0x7e424483d31429 0x13f41b08031175e 0x145a4f8c51b09f6 0x27c45f54aeb974a) (w 0x2e442cf4b2d8216 0x2134425828f0632 0x1fe45a0835d06c2 0x2e462f4852c96ef)) (q (w 0x122421383ad0b32 0x126c3eb8141090e 0x28944d98b76974b 0x216c26889c315f2) (w 0x1fe442a8b2d17d7 0x1212596c86510ba 0x2d642644bff88ba 0x21825acc49b0672))) (q (q (w 0x30426f8857165a 0x217c4f88bea965b 0x21743fc810b081e 0xdb416e4c1190ca) (w 0x17c4425859303c6 0x2d041b08b7709fa 0x15dc2bd85050ff2 0x28944d989e71436)) (q (w 0x270c57c877d0c62 0x27c442e885f0a96 0x304443287f90216 0x2cb4432885d17d6) (w 0x137c42b885510c2 0xc40fc49f18182 0x13ec1b08a15165b 0x17ea5bbc51b09fa)))) (q (q (q (w 0x166c2d88beb8ac6 0x2f7e1ae8bde9823 0x122421383ad14ed 0x2f7c6084a77890e) (w 0x216c26889c3144a 0x101c207885f16ee 0x13ea5bbc10b10ba 0x2572596c4fd165a)) (q (w 0x2dde26f886116ee 0x109c2ce85b11579 0x2f7c5d784870912 0x270c51287f9056e) (w 0x215c4f88b7710c2 0x30606088550ff2 0x101c2078b8b10bd 0x215c5f280c093e3))) (q (q (w 0x10fc1ce40c190aa 0x13ec27e80311416 0x2f961e9858296ef 0x12241e78b770a6a) (w 0x160a29ac51b090e 0x1e345bbc559084a 0x146c29a81230ebe 0x14d642b810b07d2)) (q (w 0x217c608c40f0eed 0x25344d188570a6a 0x10cc073845a8a6b 0x30562ac853c9827) (w 0xfe4215840909d5 0x2fb4609845507e6 0x137460044eb8712 0xfdc0bc84ca982f)))))) (q (q (q (q (q (w 0x1df43658389176e 0x2ede207894d1346 0x11943d9819b0995 0x217c2078bb710a6) (w 0x268c29a885b182e 0x30442b810b129a 0x14c119453590aa 0x305e24b84c4976f)) (q (w 0x2cd2193c327176d 0x215c246894d1346 0x120a29ac0c10a6a 0x287c3004a439486) (w 0x268c3bb4b358abe 0x132a5dbc40f129a 0x99c20389c99392 0x16142c181a10656))) (q (q (w 0x30662ab851b0c02 0x151a60dcbb710bd 0xdc2193cb35064e 0x8345754c1d8666) (w 0x307e0a2848695d7 0x300c1e28a0b087e 0xf4c24d89a69807 0x300c24187d7140e)) (q (w 0xccc1b949a790ca 0x1ecc0cd89a6940f 0x13ec232845d0736 0x42c1f4851b16de) (w 0x166a4d3cc1b09be 0x18bc11385bb0516 0x300e40b88590cee 0x1ad424b85b90bdd)))) (q (q (q (w 0x15ec11c850b1806 0xecc582852f0aee 0x217c593840f0a96 0x1d04268884f10b2) (w 0x270c51289550eda 0x142e42e8af90e5a 0xe241f58b910ee9 0x27a439386d90dca)) (q (w 0x2b3420484970dfa 0x255437f84d10996 0x1cb44e18a251532 0x142c2b681a115f2) (w 0x216443289a710b6 0x218408585d5109e 0x2174060885710aa 0x1b34275450b8a6a))) (q (q (w 0x158c5f244eb8dd2 0x13ec5b7845d0906 0x17845d046e58a36 0xbfc2f247758a0a) (w 0x1b9460d42ff8b9e 0x19ba372c10b07d2 0x81c00e81e90c56 0x304c3b484590766)) (q (w 0xe2427584ed09e6 0x134440b884f10b2 0x112c35a42078dd2 0x1b42cc84090c5a) (w 0x132c56680dd01b6 0x68458781810b62 0x205c42788590bf6 0x253431a89550dfe))))) (q (q (q (q (w 0x2c7a275c9c3144a 0x48c275819b0ac6 0x214c2328a770f66 0x2a64512872d040e) (w 0x25344e18af90dfe 0x1b9442d84d112aa 0x2154430810b0a16 0x217426f80c110ae)) (q (w 0x27c45a944eb8a6a 0x214a285c48d0216 0x66c10387b308ca 0x25344e18acd1532) (w 0x2184085850b10b6 0x14d4275848d10ba 0x2c02060c0c110ae 0xd1c2ff42078786))) (q (q (w 0x19ac0f544eb8b9e 0xc9e19384888a17 0x89a29ac5730be9 0x19c631382278ce2) (w 0x1b964e18a250b31 0x16742d8855d0bf5 0xd3c30049a797be 0xa0a580c55f13e3)) (q (w 0x2d7c2be4b1f8492 0x1ecc071884a96a7 0x2d7e1d6854481c7 0x38e180830701c5) (w 0x1882525c1911495 0x2c9c207854b0b22 0x12445e383af10be 0x188642e88610182)))) (q (q (q (w 0xe341c280430d55 0x216c26884ed0a66 0x1cb44a386210a36 0x10b421a87191532) (w 0x2f1c4a689c315f2 0x42c40b884f10b2 0x124442e83af10c2 0x2e0a310c5050182)) (q (w 0x18b2593c34d069e 0x21345b28225086a 0x21642478b2f0d6a 0x15242998817109e) (w 0x101c5ca4b918a5a 0x2e5642f858309f6 0x1d925c9c42d1725 0x2e8623287b30362))) (q (q (w 0x42c601cbe110a6 0x304e060849110c2 0x2e7e06c8109173d 0x1f5a60dc33313e9) (w 0x2c0624684931602 0x15243eb8b270c09 0x2da42bb848d0926 0x255442f8741081e)) (q (w 0x14142f0851b0a3e 0x42c60988650182 0x266c1ed8c189843 0x30840858bb710be) (w 0x217a5dbcc1310ca 0x3066203840f1336 0x11943d981b112b9 0x1aaa611cc190216)))))))) (q (q (q (q (q (q (q (w 0x2ac0788383026e 0x1c6422b845508fa 0x123c2cf87510dd2 0x2dbc2178be1099e) (w 0x212c4268c2310a6 0x1fe41b08bdf06ba 0x205c4278859176e 0x219443080c107d2)) (q (w 0x2e521c1cc211826 0xe045c1891f0ad2 0x42c17f84fb16d6 0x1b346108c1310ca) (w 0x101c2c54b95929a 0x247c1f9885f17c3 0x13f459683810422 0x6c42654c2589f6))) (q (q (w 0x1b345ca8c24984f 0x30841c184df129a 0x167c3a68af88707 0x214c5b7842f099e) (w 0x2edc3fc8bdf1846 0xfa41c183af10ba 0x304c43288610182 0x300a1c1c8571842)) (q (w 0x30442b810b0922 0x2ab45e44b9590c2 0x215c232855d0f66 0x178406089550dfe) (w 0x2ede0858b9510ca 0x2f2255dc42f1575 0x13b41c683851722 0x18841d784d110ca)))) (q (q (q (w 0x215c2828bb710ba 0x2a6438c89550dfe 0x2be439689c3144a 0x2aec42984650f66) (w 0xe0c42d894d0dd2 0x188608588610182 0x2e544328c19184d 0x1ecc4aa86ff10ae)) (q (w 0x1ba455d885308ca 0x3041c1885b129a 0x1886310810b10c2 0x255437f8bc910ad) (w 0x214c5dbc4650f66 0x216c4a686e91576 0x42c43080c10706 0xe341c28b909577))) (q (q (w 0x2e425e4c4d1075e 0xfe427984090032 0x219455d8bc907e6 0x21741d784d1172a) (w 0x2a64512872d0c42 0x270c57c86cd0e32 0x215c1c1885b129a 0x7ea060c8610182)) (q (w 0x250426c8b6f08ba 0x188620385888707 0x2c8a55dc4430b5d 0x2c8a5cac0930bd6) (w 0x2f7e0498bc98946 0x1f5a601c3331819 0x123424985ff164e 0x2f2e2078bca9827))))) (q (q (q (q (w 0x120a60cc2550bfd 0x10f4610c3e107ae 0x1d240d58b209847 0x2c9c20787750fae) (w 0x1d2628d851f10be 0x1dd642b8ba10215 0x2dc421381fb0181 0x1c4c5fd4b2190ae)) (q (w 0x2b2437e8043007a 0x13145f689470812 0x1b3437487190e5a 0x25544a68af90dfe) (w 0x10a4590885d075e 0x12443ba885316e2 0x163c40b884f10b2 0x2d3a3bac8570182))) (q (q (w 0x1bfc31a86cd180e 0x11943d98955129a 0x1dd442a88570216 0x295c2764b718182) (w 0xe2422a86e712d2 0x109c1e18bf910b6 0x24e42a81fb0126 0x169a52bc40f1761)) (q (w 0x216c26d838915e2 0x295c42f851b15e3 0x25544a687410dd2 0x14142f0809310ba) (w 0x3043ba88570216 0x10ea049cb7110a6 0x2da436686e9092e 0x2ec62078389129a)))) (q (q (q (w 0xe0c42d83890ee1 0x2dc442980c107d2 0x2b7457547718126 0x295c5d88c170af6) (w 0x1d0437f840f0a96 0x253437486cd12aa 0x120c6108be494af 0x7e407782b695bb)) (q (w 0x179418183071096 0x109c2d087b308ae 0xe042808add0362 0x132c60b848d0876) (w 0x163c40b884f098a 0x2fdc22a430390aa 0x1714296849707d6 0xc0c20385830a92))) (q (q (w 0xfa442d8b6f099e 0x217443288530b1e 0xfae60b843a8607 0x25543b68a870bdd) (w 0x125c33245c5880e 0x16c41f584090b8a 0x136c22a84270b4e 0x217c18184e90712)) (q (w 0x1b34374872d14ae 0x253457c86ff0eda 0x24c3b8885d12aa 0x21943ba8b7110a6) (w 0x175440b884f10b2 0x215c08580c10b1e 0x157459287b28127 0x24c085885708ca)))))) (q (q (q (q (q (w 0x25a427643038182 0x11542d486e7099e 0x109c2228389018e 0x14145ca81fb10b6) (w 0xec21f5c8530b92 0x253459086cd0dd2 0xe0c42d838910ae 0x42c049846d07d6)) (q (w 0xc0c42983e90182 0x1234534885e8707 0x42c2e48b210706 0xc0c42980c10126) (w 0xc0c5ef88548607 0xc0e06080930216 0x147c42f8c1316d1 0x42c2e488570a36))) (q (q (w 0x217a1c1c0c10126 0x172442b8b6917aa 0xec606080930216 0x259c2ff8a4b1239) (w 0x179417383b1091a 0x42c2e488570706 0x255434e80c10126 0x217c5e582a68707)) (q (w 0x2ae4609856303ba 0x109c2208bc7155a 0xe0c26d85a70b52 0x24c08585c910ae) (w 0xc0c42e83af0182 0x214c1c18af087d7 0x17244a686e907d6 0xc0c06080930216)))) (q (q (q (w 0xfae6118bc88707 0x277c16f8b8708ad 0x6c41b8869d0d0e 0x38c18087b31096) (w 0xb9c1648b83060e 0xcac12a87490bca 0xec42468b230bfe 0xfac42985c910ae)) (q (w 0x304049838310aa 0x1dac2d340e38216 0x38c42d84db0712 0xe0c42a83eb10a6) (w 0x30404985c90606 0xf6c2c440938216 0x38e030809a8183 0x2c8a085c5650bf9))) (q (q (w 0x27b42d343018ac6 0xe0e1d687808607 0xec62178ad308aa 0x10022e2c04f0465) (w 0x1d261df86658dde 0xec23b5cc0b1485 0x1bfc37484c5080e 0xec64298955129a)) (q (w 0x122c091818b1629 0x196c4ef8455084e 0x194263870b0dfe 0xff420083810dde) (w 0x62e429809310a2 0xec23b8c39509f5 0xec604988511742 0x24c42883bd0315))))) (q (q (q (q (w 0x255437f84c5080e 0x21941d888550ece 0xe0a0c5c85710c2 0x131422a8477080e) (w 0x253437f86e90e32 0xe0e049885112aa 0x2edc42983b1885e 0x2c523bac86110ae)) (q (w 0x290a3c0c065010a 0x27b6251891d877a 0x21443ba88550ece 0x62e0c588570126) (w 0x19e23bac24d0465 0x282a33cc2730cba 0x171a525c07d00ee 0x295e2cc859f056a))) (q (q (w 0x100a543c3ad0cc9 0x9bc3174aad8dde 0x2b760c187f89573 0x1e02575c3c90ed5) (w 0x12942444af18246 0x2c861df89c0962b 0xe42592c09310a2 0x2dc622b8455003e)) (q (w 0x19406c818d15b9 0x2b34203874895bb 0x268c0498851098a 0x2e5642b8749929a) (w 0x151c027c04f0801 0x107c4e04ba1879a 0xefc60a4bb18792 0x122421f8af0976f)))) (q (q (q (w 0x2eaa5e5c3c912de 0x25bc2448bab818a 0x109c5684bdf8792 0x100c01481f9132a) (w 0x140c10a818b1382 0x2e5426f8771072a 0x265642a809310a2 0xe54568c41f12e1)) (q (w 0x2e5426f89950316 0x27024cac09310a2 0x26545688be5877a 0x2e5426f818b072a) (w 0x21524cac09310a2 0x1bbc56643b18762 0x2144200809310a2 0x24c42883bd0126))) (q (q (w 0x2d5443088530762 0x131a1d8c857132a 0x1ae41c747638ec6 0x16d427786630042) (w 0x1c6c4938507082a 0x24c427885910be 0x26564e18a9910b6 0x11dc51a842708c5)) (q (w 0xff420183ad00a2 0x1524543852c946b 0x2b3426289950a4a 0x1bfc268809310a2) (w 0x216c57c872d12aa 0x2656430845310c6 0x1312543c3bd07f9 0x1bfc4ca8ad1880e))))))) (q (q (q (q (q (w 0x8e4297499592aa 0x80c0ec854d0af2 0x16dc2ef84ef0dfa 0x249c28384150b6a) (w 0x205c427885910be 0x25543b0874109a2 0x2be439689c31532 0x101c5564bed90b6)) (q (w 0x11c3554aad898a 0x160c2a4852d0a5e 0x10cc00e85050a1a 0x115422c84ed0856) (w 0x2fb4556838109e6 0x214c56684c5080e 0x205c4278859132a 0x1bfc268809310a2))) (q (q (w 0x2a644a686e912aa 0x216c57c872d1386 0x2656430885d10c6 0x2652556c6630d71) (w 0x62c42b8b950762 0xec61358ab88317 0x265628781e509dd 0x2ae63fc81230301)) (q (w 0x19925cac0ef0305 0x10025fbc8550792 0x11045698a4b075a 0x21525fdc1fb084e) (w 0x21940c58bfb1296 0x1e34203809310a2 0x215c4ad84c50832 0xefc102494b90be)))) (q (q (q (w 0x100c2b78924840b 0x101c0d086ef0c72 0x10a437e871309aa 0x163c42788590706) (w 0x131c04988510a52 0x270c54c84c5082a 0x21944a5885317ee 0x217c102885b098e)) (q (w 0x215c4ad84c5080e 0x18e604988510316 0x170a492c02903f1 0x2d0a4a5c6fd0eb6) (w 0x18e44ad84c717de 0x260231cc85710ca 0x2b761ca8af515ba 0x2d0e42b876710c5))) (q (q (w 0xe425f7c35d1671 0x1da409981850036 0xe464a6863501de 0x20420083d51579) (w 0x198c35c83910ff2 0x213c42c83830852 0x13a420a84070b92 0x10643c68bc51096)) (q (w 0x2fbc426885f098a 0x256c263809310a2 0xadc5d789c68723 0xe4442a83930ff2) (w 0x24c4288bc517de 0x1b821c8c95b098e 0xef41ff83938702 0x31c525838310aa))))) (q (w 0x136c2d385a9084e 0x101c20c878d0722 0x2d0c429895b098a 0x218c31c85c90e92) (w 0x62c42b809310a2 0x39190be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(22,118211594215559),(39,936862535503929483),(66,113810124980367),(68,1966209),(70,1058466323049865370),(73,95666102321231),(96,132506990649520),(113,53199119357155448965939336),(130,968374536876777610),(133,1139544862318100653),(161,707150362641645626),(163,3121499),(172,981886983952629915),(173,117661569892447),(197,1089966775925981276),(225,80273610948643),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(235,14056995498251604688928),(236,14905419600110310195234),(240,194621209362531),(244,1324087979945549830),(245,1324114368224616454),(252,819750800968704134),(253,133606435078318),(254,1035927981128999046),(258,1094503917571137710),(259,139103993348315),(265,86441664446133808216096785),(275,1751932143837470730),(276,1342130966025822218),(281,837765199746654346),(282,1053944578930204810),(330,11289668611578937106450),(331,282280554095039643588122443794),(332,11289920815357093109778),(339,837769598330101906),(340,1089973376620331187),(341,1089973376486105234),(342,1089973376620322962),(347,8080457604843490779166),(351,126034796609696959604080660),(352,837771247731761298),(378,13872496542762679066649),(383,1139547610493149365),(384,1139547611231822044),(385,1099011914909565142),(403,76473229078274415552708782),(404,1121528814205984976),(414,72846377854950238275879057),(447,1805998431794692162),(449,430841822876631743046754164818),(455,12027664488512367419398),(456,8855220852092545253468),(457,896286700899852370),(464,1035945575999725770),(469,15200585535083281694728),(472,15089945614031377539106),(475,1486237360290619402),(476,1486246156383641610),(477,1486246157188947978),(501,1139547611231641815),(539,12470404365078758055954),(540,12470512451469814947858),(541,3813882065134348640283093646355903765662941218),(569,1139544311555596466),(614,14056995498251470372896),(617,194620672491619),(618,194621209395299),(619,14362468447),(621,15705358563),(622,16242229475),(623,16242262243),(629,1139547609687875765),(645,1765467131706925062),(650,846853145309238580850876645446),(651,13282196222757367775272),(652,13282196226605859799080),(658,1117025214578606288),(666,940873120095311652825176965169),(672,1058470171138973869),(681,1639371844329750572),(682,1639378441600868396),(737,13724918087124272185396),(738,837765199746654351),(739,13724936103172250435636),(757,1094504467595583709),(772,28992077918),(783,14351864145614343323654),(784,132506990280785),(785,14499438098204019736582),(786,14647012050793696149510),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,3023169),(794,3514655),(795,3547451),(796,9298239972726285254748),(800,3481873),(802,3514649),(805,3318043),(807,3514653),(808,3383583),(811,2744607),(812,136351656443961),(813,3547423),(814,14499591230488700059682),(815,14647165183078376472610),(816,14794739135668052885538),(817,1769969634775728194),(818,7674777890848391307297),(819,14362591327),(820,3186983),(822,1139547061408899165),(824,247605539200120032794440384522),(827,3350827),(828,277328793864097631546246447120),(830,3186995),(833,3350835),(834,3187043),(835,3383607),(837,2596388618048186500197491214073878),(839,3547447),(840,24181431293125797785845777),(841,4722789854223926706202),(843,11677417526),(845,711649014735487006),(851,3547457),(852,21269615559050743809829540848082346001),(853,247613397955916365074981273606),(854,3187015),(855,1787984033285210178),(856,3219787),(857,9334903777290224918555),(858,1837523629186285634),(859,3252579),(861,3252597),(862,3285347),(863,3285329),(864,7674759853358191853704),(865,3318091),(867,2892111),(868,10551929453568162258970),(869,3481935),(870,3514703),(874,3285353),(876,3187027),(878,34458149440711615975153682),(882,4722888963654916227154),(884,3514711),(886,21270183513565901537836806884918157372),(887,932340789974671393),(889,264948790558054204299589312554),(890,1693419988130340967),(894,1824012830304174146),(899,1589841045327085672),(900,1035908187906162790),(902,1089951383434608754),(903,1080944184179867760),(904,702641815480746012),(908,3514715),(909,594280738511653838059383537734),(914,1116972981198831736),(917,37783396492999086157127754),(918,3416427),(920,10589007612394208886816),(927,1053922586415644778),(929,936862532081139847),(930,38690238422652149052342320),(931,1441220604195176496),(933,3383667),(934,3416435),(935,35063092006408789468790858),(939,27808651491856696322809878),(943,4722803375466290036753),(945,13909421545661928276000),(946,68725987041312),(947,75263565154659071649628252),(948,576508585757302815),(949,8929282601847367581898),(951,1715923140913807430),(952,1044962122311327951),(954,1067455377946534026),(955,193520556703775),(956,104575551798932479471476767),(957,11437373169657520209951),(958,28455207006),(959,307044495029306091031178526772),(960,708164270802527116120000036890),(965,8523377662784412475530),(984,684627416971264024),(1002,826976288808761382545797021775),(1019,113643749955257345633656881),(1036,10551974489564368805902),(1038,819735405792378934),(1040,837749804301860922),(1042,927821796849270862),(1044,963869287847886934),(1046,981864992377716826),(1048,711649014735487071),(1050,810746350761476242),(1052,11806492700365767835677),(1054,132505983910064),(1056,1139547061341700304),(1058,21542994014),(1060,1135006073687965820),(1166,1089992070801309903),(1167,12322934001327489499206),(1168,196819561537603),(1169,196819561537571),(1170,819750800968704143),(1171,72544035462848368903880798),(1172,2629919),(1173,11843233051280771596310),(1174,1117019159009239136),(1175,576512433376854048),(1176,10551947470165694996502),(1177,708176663915671796788658708502),(1178,139103993290962),(1179,113813010653326),(1180,113813010899089),(1181,3449209),(1182,3088705),(1183,837722313356206107),(1184,1094503917638443206),(1185,316949224343182218853597249568),(1186,1855553418979311648),(1187,12765709902292852490266),(1188,8486484160886587252763),(1189,297140974715023048831985532980),(1190,28723642462),(1191,23287824478),(1192,38689094625413994817773590),(1193,4722789838828884639758),(1194,27717009502),(1195,25301090398),(1196,3088695),(1197,23690477662),(1198,576514084926259232),(1199,3383611),(1200,8855148803293056737310),(1201,247613397955916374972330999842),(1202,576527280542302264),(1203,42041764588988572658175406535495884891),(1204,3481959),(1205,1914086473058533414),(1206,4722911482203815600222),(1207,1058466873409683663),(1208,1117024664487215302),(1209,113813078196366),(1210,38690090848697360352673840),(1211,4722789852024635015190),(1212,86441775180671684450902047),(1213,1080949679992578107),(1214,86441664500191847218667534),(1215,10551974509357457203214),(1216,13893157006),(1217,14631026783),(1218,9663946783),(1219,15200662105624205197344),(1220,1094477525801844870),(1221,1396182408629731366),(1222,11326598117525976858630),(1223,14020088512500382261301),(1224,1085493968060866694),(1225,12987016787982039646225),(1226,13208413748962376736809),(1227,2629947),(1228,37782510797050629058805791),(1229,1139543212648366288),(1230,1139547611231568050),(1231,968369587665166474),(1232,963850593868234838),(1233,3514721),(1234,2892097),(1235,916152102300232630950345728082),(1236,119861130018911),(1237,995415924709228640),(1238,3383643),(1239,2892123),(1240,2842939),(1241,3416379),(1242,309513421755047010233657466894),(1243,12483305530),(1244,2064513),(1245,14630789210),(1246,1134987379708313724),(1247,80273610948704),(1248,1040449725382910154),(1249,28186771550),(1250,120960977592474),(1251,139102919450778),(1252,38689205319400782708473888),(1253,932356734974050438),(1254,32039412249651836778266630),(1255,133604756594787),(1256,544999330613231648),(1257,2629943),(1258,1414228693312036890),(1259,1292563883072208918),(1260,3449175),(1261,2810143),(1262,28412966809682179250143254),(1263,3383639),(1264,2547999),(1265,1117010367546572857),(1266,38689205287875585987837974),(1267,3416445),(1268,1747451636638875714),(1269,1139547611231699122),(1270,1139543761330290895),(1271,1094504467595583658),(1272,1139540462862180509),(1273,3416411),(1274,3579091739246187642912),(1275,9187528005075795230806),(1276,16644964481),(1277,139104395854000),(1278,2031745),(1279,1085494517078286505),(1280,990912328639307915),(1281,138548934582331),(1282,563001633689305117),(1283,11806492736649853009952),(1284,13208413754460270542886),(1285,95667310641286),(1286,8633787858466026315806),(1287,8929278060856559296542),(1288,1053905541636317280),(1289,8929278060856559296607),(1290,132505111175335),(1291,9150670557827942449320),(1292,8486340030308973068315),(1293,3481969),(1294,1135026963334561885),(1295,129206173802669),(1296,1040445877024571527),(1297,120410080493651),(1298,3449203),(1299,968388282986643591),(1300,136351858475181),(1301,14698561690),(1302,3039601),(1303,3039543),(1304,968387732895285383),(1305,15200693644017011580984),(1306,470986523040219317631454316877790891958305),(1307,113812742193233),(1308,1445688469694595098),(1309,28714165183877209697525786),(1310,16616688732438838669006218255830958086),(1311,2028404384168011861222355525255174),(1312,13873000952519625441336),(1313,1089992070801309898),(1314,9298275992726473170974),(1315,8080390061846948790368),(1316,8486466158039661658246),(1317,932340790176391311),(1318,136349642858551),(1319,1445688469694529562),(1320,100067236061241),(1321,114852675792889122835365948),(1322,114852565071879088449740829),(1323,921139219441970303187357958226),(1324,129207784136843),(1325,1058466322848465038),(1326,129207784038539),(1327,1139543212648317098),(1328,13825720415),(1329,129206240657503),(1330,139104060407925),(1331,792358097817877920942007975968),(1332,1139544862318485724),(1333,284754923200821343185275166746),(1334,86871619919896),(1335,100066162106422),(1336,13651108582383788974135),(1337,139102919475402),(1338,38687840089188797795008534),(1339,7505387898412236316570225952514146),(1340,11678236767),(1341,128653464518751),(1342,3481963),(1343,139104060407989),(1344,11585073225236054728730),(1345,13355960682153647882282),(1346,1950091627960090666),(1347,120410483581126),(1348,132506722107441),(1349,316950432568012046781804445725),(1350,1612416766616289350),(1351,114852675792884724251983932),(1352,2596428236361126785955893902704710),(1353,8486470663288824971398),(1354,1094495120404332698),(1355,111225898334040836727767088),(1356,3449191),(1357,1040449725315760270),(1358,114363102093451),(1359,968389382498336903),(1360,851282596168302748),(1361,120410550648986),(1362,1914089222441615402),(1363,138555110105277),(1364,931039717589282765553613455432),(1365,11806479223655571611689),(1366,1472732059369275458),(1367,4722803383716721328160),(1368,38689205256349839109177376),(1369,1414199006430904346),(1370,3023201),(1371,1058466322915647686),(1372,86444616281037596499640334),(1373,1094498968963268755),(1374,139104597278923),(1375,10589007612394208985120),(1376,316941969976585239749042847766),(1377,40379742752045291724683424596687577110),(1378,11584825526706189361181),(1379,2842911),(1380,247615514129579594972783525894),(1381,4722929499351238295608),(1382,576514084926357536),(1383,4722789871818260496410),(1384,12987449150588899278940),(1385,563003285842837578),(1386,232749654376493142173167042574),(1387,38689094629935189986861085),(1388,1058472370632261839),(1389,7505387856700126030729720984199195),(1390,708171525870366083505124524064),(1391,13356005721448725102666),(1392,1121528813870252208),(1393,1414162721943052317),(1394,38689205256323997699883030),(1395,1135043461848514770),(1396,4722875449008146071632),(1397,8929282601847367581903),(1398,856686849419560108616812060701),(1399,132506722214096),(1400,708164270802567650169202655264),(1401,86441664356061815668711446),(1402,1040449725517127830),(1403,38689205310399632243949594),(1404,27918336094),(1405,12802616901239355179040),(1406,1035948325181456591),(1407,86441553801710807428620317),(1408,76473228844061388218015835),(1409,139103993348303),(1410,111225898279994892151955529),(1411,133604756594739),(1412,4722875449007474868241),(1413,95667176087585),(1414,7626953607247376765801560831090710),(1415,4722789838828884672534),(1416,1292563883072307222),(1417,2332709854981049872613224501952534),(1418,120410080518298),(1419,111225898279994892219064399),(1420,28412966809694823701012506),(1421,4237577170420660731499775367793933014593404962),(1422,106390194929471083222999072),(1423,797232803033186448),(1424,1058472920455184591),(1425,1139547611231781084),(1426,71032915266509798598770782),(1427,1139514621251879069),(1428,15348267583411273302048),(1429,4722929486155688968221),(1430,8560329705972183711912),(1431,76473265796096880548749403),(1432,4722789854223926640666),(1433,25569525854),(1434,1139539913106604205),(1435,67962582286409492337299852447543574538),(1436,95668115611681),(1437,38690238436166247341867068),(1438,123617277192007761833295906),(1439,100616991907901),(1440,95665900724254),(1442,8966176068551625236614),(1443,62476312257366017395436925937101897794),(1444,4722789853673566847002),(1445,100949475365906288218857546),(1446,6715398539542304456798),(1447,576514084926357529),(1448,114363102478471),(1449,316950433158352886539915493408),(1450,941322697374941276),(1451,968389382498762887),(1452,2596457946921811380661609713369117),(1453,2028456387322359815825276063072266),(1454,309513422492957316024381947921),(1455,1062978719843696715),(1456,783713206245531681),(1457,1117024664486985827),(1458,503678057627796674783938580335646133010491),(1459,13208413754460270772294),(1460,4722875442960161013839),(1461,1121523315976364201),(1462,1121529913046130869),(1463,1044962122311319758),(1464,846849518089057877544720253000),(1465,1040455772629418119),(1466,1044962120432017577),(1467,132506923630737),(1468,1630433372470599754),(1469,576512433108418592),(1470,119861130453143),(1471,123616539322239865447612450),(1472,72846488431803298042282016),(1473,98967724851368),(1474,134156727500883),(1475,134156726722611),(1476,17780452892579304667063722362439794722),(1477,1121528813870358736),(1478,139102986526908),(1479,120410483581070),(1480,2268364312648779157644852073799253228896760648434318901254),(1481,2332724719933924086383570313297926),(1482,86441664482175249685929998),(1483,4722929496601049923644),(1484,576512433376919584),(1485,1292603465826500640),(1486,940873120095320660024565923891),(1487,708166688986333843892734263322),(1488,1058470171206344843),(1489,15827882929327721644112),(1490,4126130627153678962718782152395055074292539485),(1491,277331515939669829995897307180),(1492,2271889873848535090615370251567138),(1493,8080624278169261031579),(1494,20771479616325677961960456857401491490),(1496,8892389116448727556303),(1497,120960977616923),(1498,111833755868118619438080050),(1499,132506923581647),(1500,9187564043226314358990),(1501,4722929484504072847392),(1502,1139545411738632373),(1503,1139547061408858332),(1504,3039579),(1505,66497856865312223794495628),(1506,100616991678497),(1507,38689574254288856049926223),(1508,1139547611231781083),(1509,47524667760327414506084244397086195744),(1510,129758144512221),(1511,1666456664482406450),(1512,901329760961728956335557001259),(1513,11806492721256757395481),(1514,76473561187196439779590236),(1515,282280555275775397087674908690),(1516,120960977158219),(1517,132506923434160),(1518,4722875442960160907296),(1519,8670960626971994349742),(1520,132506721845329),(1521,9298276039463637147858),(1522,1040451924875935951),(1523,1139547061408899292),(1524,1139547061341618291),(1525,139104597450972),(1526,39881505258598139833481762099933462609),(1527,102816014934049),(1528,1783487032405606444),(1529,132505110683753),(1530,307039356319764441765111152668),(1532,1094504467595583690),(1534,931043344366755122988932989012),(1535,8117553798961654456474),(1536,132506923581659),(1537,41377110001486974984899440450235490336),(1538,968389381894381703),(1540,827043686533885362014318616646),(1541,129207784677578),(1542,41377110001486974984899440450235498528),(1543,262473513392650549699564290058),(1544,1585329197751590943),(1547,106390195055573523063545936),(1548,1139544862049927341),(1549,37782510954696407830102048),(1550,11806492736649853075488),(1551,990912328638898323),(1552,15906595026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d21ffc4d912e1 0x1bfc38c84c5080e 0x1fe40d88ac28dc3 0x41408487b30796) (w 0x36404988510202 0x4265688a86820b 0x20422c80ed0ff1 0x1b8456647498702)) (q (w 0xe5442b8955129a 0x2c32370c09310a2 0x1c0c347893b14a2 0x414084884b0e16) (w 0x215421e8af501b2 0xe4442b83950dc2 0x41604988510316 0x426049820510a1))) (q (q (w 0xff420087491591 0x15bc29683ad076a 0x1a143ac81e117fa 0x10543c689e906fe) (w 0x1cb426284070832 0x10a437f87610dd2 0xe0c4aa894d15f2 0x213c42c810910ba)) (q (w 0x179c42f858f102e 0x214c049885109d2 0x1f5c2538c1e840b 0x20422187f9032e) (w 0x10643c68b8f1496 0x256c26384c5080e 0x2144082820510aa 0xe4442f88570126)))) (q (q (q (w 0x2d32082c18b0c72 0x141c4ad84c7178a 0x1c6a102c85f10b6 0x8121c1c927139e) (w 0x41642b8391020a 0x1002102c0650801 0xe465258a0b079a 0x160a31cc3bf126d)) (q (w 0x107c28d89c107ae 0x7ec22e83fc8dc3 0xf5c332471b877e 0x212a332c41f0b06) (w 0x2cfc5a08065172a 0x15241eb85f50802 0x196c4f3841f0b06 0x2144263870b0e02))) (q (q (w 0x215c3b388530126 0x214433281050a36 0x146c42b88650126 0xefc1fe4665820a) (w 0x11541c0841f0e93 0x1bfc4ef81fb084e 0x101c56c492790a6 0x249e49384c512b7)) (q (w 0x2bf42c185e10605 0x1e3421183a107ae 0x249c26d8acd0366 0x19943b3809310a2) (w 0x218c082818b10ae 0x1d9e2e48bd48ccb 0x15942c4824f0bf9 0x218c3b38664924f))))) (q (q (q (q (w 0x1996082818b10ae 0x1e34380819f098d 0x21452589f30ff2 0x2bd4213844108ee) (w 0xf041de899f10aa 0xe544e08981075a 0x27cc51a88548ecf 0x2be4566845d087a)) (q (w 0x11ac3b384db15ce 0x21440c588570e36 0x2d5433285d50126 0x3bc498471b90ae) (w 0x142e100850a8ecf 0x1c6c33285d508cd 0x267e16182a68e37 0x162429285cd0679))) (q (q (w 0x108c2b18bd50b06 0x175456681b30f1a 0x199438d809310a2 0x4160c58857020a) (w 0x16a20c5c9570bbd 0x2ad4265433d850a 0xfec24246658aee 0xe64202471b88c6)) (q (w 0x60409189c492af 0x132c2038b8f00ca 0x25544a686ff0c6a 0x4142488855091a) (w 0x24c428886510ae 0x277e229891c939f 0x271251ac2250a65 0x1f5c4e787f90282)))) (q (q (q (w 0x24c428848d0936 0x414432849110aa 0x1d345d249cf90ae 0x21742688af90e5a) (w 0x1f5c0a084890792 0x124442a848d0936 0x24c4288857020a 0x2b0e2218c1e94a3)) (q (w 0x2b72568c3990a01 0x2144385865b0892 0x206434b4b0d8126 0x269c047469792fa) (w 0x2b7421389810842 0x2c592839510c2 0x196c3a58b0d000e 0x414246870b0dfe))) (q (q (w 0x273c049885110a6 0x132c2038b20934f 0x24c4288853134e 0x2e344e049a790ae) (w 0x1bfc59384cb080e 0x140c27d8955042a 0x124c3eb89a709be 0x12344e7885710aa)) (q (w 0x24c4288395020a 0x84428049a790a6 0x31405e8af495bb 0xe445258a26961b) (w 0x3440dd816c8723 0x1a5c0c087b30d66 0x1a5e03280810ff2 0x1a5c359c3bf0801)))))) (q (q (q (q (q (w 0x1f5c4e7848d0722 0x24c42881050926 0x132c203894d0c6a 0x255437f89930f1a) (w 0x13b2513c85710be 0x2e442b784ef0042 0x2fb452b846f0a5a 0x1c6442d85e709a2)) (q (w 0x2be43a6872d129a 0x1bf43ad89c31532 0x213c42c885f082a 0x1d6e0828857091e) (w 0x1fe40c080650d65 0xe44513813d0246 0x101c3c6875b10ba 0x1bfc31a84cb1326))) (q (q (w 0x273c42f8955129a 0x215c08284930fae 0x1ace049885110a6 0x14f429f83cd0465) (w 0x1d6e2ab8b01165e 0x1cf421a80210c59 0x2d9411284ef09da 0x8fc42685050aaa)) (q (w 0x14b42998b2f0b06 0x213c1fe83ad0ac6 0x15b442a85e7102e 0x160a426c85d09a2) (w 0x13b42828a278ac6 0x132c203884d0702 0x1c64396874d1532 0x253457c89c30dfe)))) (q (q (q (w 0x1d6c42e84d112aa 0x269c42d84dd0d66 0x273c42b885510c2 0x1ace0498851020a) (w 0x1d26049874910a1 0x150a383c7070995 0x15745808b2f0b8a 0x273c1e98857080a)) (q (w 0x17160498851020a 0x292c0408ab90d2d 0x1ab45b8469780ca 0x171442a484d93d2) (w 0xcac1b945c58e92 0x10bc1c985c48e93 0x171642a88610d66 0x1ba426584151099))) (q (q (w 0x217c4aa894d0dfe 0x2136049884f10b2 0x9445c182ff03f1 0x101c2c585830422) (w 0x11544ec87030996 0x13ec27e83810732 0x13a4426866d0a36 0x171426f8105091e)) (q (w 0x1acc4308855085e 0x24c4288857139e 0x2e441da862c85ff 0x7c1c380ad0d6a) (w 0x1d3422b84550b3e 0x2be437487190e5a 0xbfc42d84d1129a 0x213c42c85c510ba))))) (q (q (q (q (w 0x41424789cf102e 0x2184359842f10ae 0x1cc45e542ff90aa 0x2f7c1e48407080a) (w 0xe54082848d10ae 0x7e22e2c09310a2 0x2bd40168123173e 0x2bc4202402d890e)) (q (w 0xb421f83bd138e 0x8542038731072a 0x137c3b8850317ca 0x123442b83950b8a) (w 0x21444e782ff020a 0xef4241402d8126 0x41424685c5884e 0x19b6049885105fe))) (q (q (w 0x1fe2172c2e506c9 0x48c3c08181029a 0x101c4ae46b380ca 0x24c54388508e63) (w 0x8440fc478185fe 0x214c1c98780902f 0x215c398866d005a 0x15bc2c1885e805b)) (q (w 0x15241c084ed0a0a 0x1acc29684070806 0x18d43968a990996 0x253457c89c30dfe) (w 0xeb442e84d112aa 0x215c241848712de 0x24c4288105091a 0x2184016885b05fe)))) (q (q (q (w 0xc9e1e483268727 0x132c53b84071755 0x2be437f872d0e9a 0xc9c42e84d112aa) (w 0x273c082848d10ae 0x1374049885105fe 0xe4c430802d10b6 0x15cc3a48600805b)) (q (w 0xbfe1d6852d0a92 0x29a2084c1090059 0x106442f875b0b42 0x7ec22083910f1a) (w 0x218a0fdc407091a 0x2af41c085c90706 0x1e3434b84010806 0x24c428885f1326))) (q (q (w 0x1f5c4e7802d091a 0x132c20381050926 0x7ec56c432790ae 0x255437f84cb080e) (w 0x215c082809310a2 0x215408489cf005a 0x10040f082fe8213 0x1e344f486970d0a)) (q (w 0x132c4c98407082a 0x18d44d1869d0e5a 0x217c4a6895515f2 0x24c428884f10b2) (w 0x273c016858f091a 0x41424987d7091e 0x13a44b3885d10ae 0x41442a89cf005a))))))) (q (q (q (q (q (q (w 0x272a084c10910ae 0x11544298441072e 0x1a5c20184010702 0xc9c4c984270f1a) (w 0x124c3eb848d10be 0x214408289cf005a 0x215c26584070126 0x158c591852483f7)) (q (w 0x268c265840703f6 0x4244a686350dd2 0x4144e7802d091a 0xdd2016c85510ae) (w 0x1a7426585df0aea 0x270c4aa89a31276 0x2eac2414109929a 0x41424683bd138e))) (q (q (w 0x24c428802d139e 0x15f2016c8570e62 0x7ee20c8993156a 0x21542468be51239) (w 0x215c08288650922 0x2ce217fc09310a2 0x218417f885b14a2 0x108442b802d10ca)) (q (w 0x24c42881b30f1a 0x2d8217fc857005a 0x2b0c5c78a4b010a 0x215424d87d705fe) (w 0x41424688650922 0x24c4288857005a 0x2144210878c85ff 0xb40d982ff0126)))) (q (q (q (w 0x10bc22b42ff90ae 0x27410c8b26864f 0x10bc22a42198142 0xf6410c86008707) (w 0x1234377840107ae 0x41424987d70322 0x214442b802d05fe 0x214442a84210126)) (q (w 0x215c0168b0b0126 0xbfe1e58a0a8433 0x63c15b848901ea 0x6441b281a10282) (w 0x6c43d98bef178a 0x123410c809310a2 0x1bbc42b802d020a 0x24c4288857005a))) (q (q (w 0x215c01681ab0fae 0x24e2d989d0805b 0xc6a082c9551465 0x37c3ab42199362) (w 0xe461ed85fa856f 0xb21c9c6cd0e65 0x17842fd402d8c3a 0x215a2b7c5630b06)) (q (w 0x16f45d6402d805a 0x4a423c466d8b7e 0x1ace32c85da8d2f 0x124c43f834b0fb1) (w 0x124460d46ef8922 0x4f609e881c8e93 0x2a2a3abc331125d 0xfec245475b8936))))) (q (q (q (q (w 0x21f21fdc43f08c6 0x13642a3478185fa 0xe5c24084048f1b 0xe5c4c04481953e) (w 0x4f609f813c8faf 0x18b2319c633152d 0xdc2426c12b025e 0x17ca42cc2f90676)) (q (w 0x216e19d83710572 0x21761998a4f140d 0x217e09681310c55 0x24e2432c42513f5) (w 0x3440e4967877e 0x97440b49a7801e 0x244d3425d8052 0x269e0438404902f))) (q (q (w 0x27324d8c2c30bfd 0x31424149cb8082 0xa7c2d649cd8912 0x273e0f684fc8b5b) (w 0x18824fdc3330125 0x26bc23b46218a92 0x18744a649af898e 0x5bc05b81729467)) (q (w 0x292e10a81fc816f 0x293e03e80771039 0x294640e89891575 0x29de14e85cb0b51) (w 0x150a545c24f0b11 0x25bc531822107c2 0x16bc4af84db0636 0x29ac1b888ed0d3a)))) (q (q (q (w 0x2c3406181230c0e 0x6543338a61087e 0x5143f28331100e 0x2ad64c181531112) (w 0xbbc32c84650f81 0x29bc3338ab51573 0x260c1de8a6094df 0x2aee0458a78956b)) (q (w 0xe54202804d1062 0x2af65308667161a 0x199c1cb8abb0809 0x2f44184abb94c2) (w 0x120c4c14af1890a 0x298449c8a789603 0x2c8624589829617 0x2c9613385050b0d))) (q (q (w 0x16c44af876d14a9 0x137411085ab0636 0x1f42014a558a86 0xd7c53c4b27872e) (w 0x29841de8b0a965f 0x2d5c5784b0b9306 0x2bc64c18a610cce 0x10141ed804d0909)) (q (w 0x2bc259cc3cb07fa 0xef41fe8b3907b6 0x260c530866708c6 0x10642668a8e95e3) (w 0x2ce612f8588899b 0x1ff419c84cd101e 0x29ec40a860702a6 0x1f440d483db091a)))))) (q (q (q (q (q (w 0x1e1c4038983094a 0x23c1f0848b1616 0x260c58083db0802 0x2bc41cb88311616) (w 0x2a72047ca610cce 0x23c5308b2107b6 0x260c530808f1402 0x23e5308983077a)) (q (w 0x15da0d4c28f0b35 0x29142838599145a 0x20c2500c6071026 0x29e2516c0870116) (w 0xf042008b01810e 0x13a41cb88311322 0x199c4c1808f087e 0x2a1c4c1499194c2))) (q (q (w 0x264420f8a8794c2 0x126c266499194c2 0x5243fe87d10672 0x29b441881af02aa) (w 0xf6c24484651576 0x201c5308607077a 0x10fc40a8b0b0f0e 0x2a1c40786671306)) (q (w 0x2c2c3c384191402 0x29ec40a854b100e 0x20445098991101e 0x109c3338983087a) (w 0x199c047845d011e 0x20c41ee8ba0811f 0x298429e8667072e 0xf7455b41af94c6)))) (q (q (q (w 0x10f426e853d035e 0x260c5308667087e 0xf6c55b41af94c6 0xf6c4b744cd92de) (w 0x14f24c8c98314c2 0x1ff419c8c2114aa 0x2a7441881530186 0x48c25287d11322)) (q (w 0x6bc4b78b570916 0x199c40a808f14c6 0x13a4403898314c2 0x20c40268aa2811f) (w 0x29841fe84051576 0x6be3338983087e 0x76c12781fd04c9 0xd7c2e7899186a2))) (q (q (w 0xf742fd8bbf0c02 0x5540a48a79153a 0x128c2448053009a 0x29840d783971062) (w 0x10f421f808f09d2 0x29841de89830cce 0x2ad424141af9306 0x23c0d784a31306)) (q (w 0x10fc242408f9306 0x260c01483db1062 0x199c1ca84051382 0x202c55a8abd14c2) (w 0x10fc41841af811e 0x140c26f84cd1576 0x2a545308395035e 0x2ad4047880b157a))))) (q (q (q (q (w 0x101458086671306 0x202c3338395156a 0x29ba047ca61011e 0xf6c54e8831165e) (w 0xef424583970906 0x298404784b315e2 0x2602047c6671306 0x260c21f8a61145a)) (q (w 0x29e4047866708ba 0x181c1778a74811f 0x133605f81d0835f 0x16bc2d382c7054d) (w 0x199e2a785f08c0f 0x16ba418c43d0b5d 0x260e21e85a7058e 0x10f44c182a70b5d))) (q (q (w 0x9c43198a069307 0x28061b1808e8c67 0x13ec281821503f1 0x284e500885489f7) (w 0xdca516c4650f7d 0x21c252ac331034e 0x12b442b4a619572 0x291a509ca011426)) (q (w 0x280442b4a47829e 0x151c3ba853c94c7 0x12c450088508eeb 0x11943dd4a6d94c6) (w 0x1ef408187b094df 0x29e61ca850294eb 0x23a042c085011d 0x1194392418d831a)))) (q (q (q (w 0x2160428a6c94f7 0x2140a683fb09ad 0x6340478a6d1426 0xbc453d87b0810b) (w 0x6ac535418d85de 0x74c4c1870d031a 0x63640e88210e22 0x28040c6848110a1)) (q (w 0xd741b08a630962 0x63c0a781410246 0x63604780851426 0x214a1fdc38109e5) (w 0x298c2578a01031a 0x12bc5008852831b 0x2a8c200448194c6 0x282c1e5814f09af))) (q (q (w 0x6342408851020e 0x12c45098a01011e 0x214a0c6c08514c6 0x6340a6818f0206) (w 0x284c500808f010a 0x13ea042ca63095e 0x61c0474103872a 0xf842fe4187810a)) (q (w 0xa3c2ce418d8bfe 0xeb42a485428f63 0xddc556838e90a3 0x282e28284ee871f) (w 0xb72509c74d0b39 0x10fc17f4a63851e 0x1f5c42a8a2b09ae 0x61c5008857095a)))))))) (q (q (q (q (q (q (q (w 0xe544b98a9a830f 0x215622e898085ff 0x215e1be84e1147d 0x29b24b9c36114c1) (w 0xac1cf4187830e 0xac2814a0188c6 0x6240c34a6b8052 0x2162408085011e)) (q (w 0xc5a047c51b09f9 0x236a0c3c287066a 0x13442cd418989a2 0x151419082a6866b) (w 0x17ec2fe83d50586 0x16a42d380c70aba 0xf5c2a344818b92 0x2d7448a45458a7e))) (q (q (w 0x22ec3d18891101e 0x1a445a9881494db 0x29ee30d841304e2 0x1e54460827110b9) (w 0x1ff4209869090bb 0x11a2348c8830f22 0x8cc0fa85030736 0xc8c15381df039e)) (q (w 0x11741ce4a87818e 0x141178ba109f6 0x1e5c3b4878e9547 0x1a4442e8a7b0f0e) (w 0x4840c88a6d1372 0xb041108285150e 0x56c0178381058a 0x9404f8b510736)))) (q (q (q (w 0x12240918a6b04ae 0x73c0fa85030f16 0xa9c0ef823306c6 0x148c55180c70646) (w 0xf741eb83e50ab2 0xc8c15381dd07c2 0xb1628280c70a8a 0x9842c485030a45)) (q (w 0xc0c119845d04ae 0x14f41e183c707a6 0x7740ef85e5058a 0x151419182a70582) (w 0x16a42d380c70902 0xb161c483f68583 0xc8e30c840f0cc9 0x1fb2332c0ef08ad))) (q (q (w 0x1a46448880f024a 0xfd242ec0ef15a9 0x186458b4a6d881e 0x302c244830294f7) (w 0x1822543c05700a6 0x2082542c333150a 0x2a8e007800d0012 0x3c004800d0d35)) (q (w 0x16141ee858a955b 0x1d8e3b185dc956b 0x13f255cc4d90a05 0x30642fd4abb89b2) (w 0x8ac2af853e957b 0x104420c88ba95e3 0x124424987f29603 0x222424987da9617))))) (q (q (q (q (w 0x2c862ab8584962f 0x2a4a597c3af07e5 0x126c4714b3f8882 0x17f2585cb0b0fc6) (w 0xe244354b418b92 0x2d3626888749687 0x2e1206bc0d70241 0x2c2c50e4b538b62)) (q (w 0x2c2e2a5880c943b 0x2ab25aac3e10bfd 0x9dc5564b57849a 0x5242444b5d84f6) (w 0x17f25b2c3cf16c3 0x1f434d4b83869e 0x103c2644b8580ee 0x2e462838578971b))) (q (q (w 0x2e7e13f82811559 0x2e962ab8bbd14d1 0x16125d5c3db0c01 0x18744ae4baf8a36) (w 0x69c2038085100e 0x2eac1a787d10f0e 0x124c5664bbd8aca 0x2ef62128bbc978b)) (q (w 0xd1e2e783470bf9 0x2d3a5e5ca250b3d 0x155c2fe4b4f8c3a 0x18740d58acc97ab) (w 0x2fb62f08bea97bf 0x12342548bdf0fa1 0x2f7e042880717da 0x289e5ef83db144d)))) (q (q (q (w 0x2d762c58b5d0ff1 0x201c0d9861d1391 0x101c5d5832b010a 0x99c5cf857f0f0e) (w 0x158c2c2457f96ba 0x17ea2bfcbdf0afe 0xb242f249c98b9e 0x289c2bf85cf0bfe)) (q (w 0xebc23d457f97be 0x2d760a58486944f 0x2ba6306854b15d1 0x17fa3a4c0850e91) (w 0x12444024bdf869a 0x1b2c48f880697df 0x20141d684b70efa 0x184c2ae820717f2))) (q (q (w 0x2fde26c881315ce 0x7b4153800b0ee9 0x172c5a28aad03de 0x7be26c85a70b5e) (w 0x31c2d28a870d35 0x2ab40f687f8950f 0x7bc54385a90b96 0x2fe42b084d90a8a)) (q (w 0x2a1c2d441ef877e 0x7bc27e45618b4e 0xe5426c85610bc2 0x7be26c85450732) (w 0x17ba2b0c51f09f9 0x5c43e884950ede 0x110c06288051352 0x1a6a24ac4271006)))))) (q (q (q (q (q (w 0xb3c24a45ef9742 0x2ec18185b10ba6 0x205457385ef0886 0xf841f283dd0aba) (w 0x203c5fc86130a92 0x204c26c8bb7077e 0x8ac2938b2c892b 0x7bc24a45d383b6)) (q (w 0x7be1c083950732 0x7bc400838117ed 0x7b427e851d101e 0x15c26c8aad0466) (w 0x17be3008ae6892b 0xa7c24a824b0bd6 0x125629c84d9018e 0x18042c4824f1559))) (q (q (w 0xd7c119476f8a3a 0xa9c3b7852703b6 0x1e2c57383030b9a 0x2dbc29c85eb07a6) (w 0x15c24a869b0736 0x12561e184d903de 0xf0c2f5878b0bdd 0x14e426c84950642)) (q (w 0x1c222432180ae 0x110434d4495873a 0xf0c24a45ef8736 0xc842d785ef0edf) (w 0xc860f784d900ae 0x1e2e22183cf0d35 0xc8626c83210a89 0xe742ae845d15cd)))) (q (q (q (w 0xc845fc81ef000a 0x15745734a8789b2 0x2fe426c85ef1743 0x12545d04bf78642) (w 0x7bc5438bf709b2 0x2a4224ac32117f2 0x109c04f87870826 0x149c57386130436)) (q (w 0xf941ee855d101e 0x141453580251802 0x200c0ad8b6f073a 0x204c0f788010702) (w 0x13641908bf90a92 0x14c5fb4a87892a 0x151c24a8a87152a 0x2d5a190c4d90642))) (q (q (w 0x2dbc2a28bf90a3e 0x7bc26c85ef0ede 0x8ca24ac3210b96 0x13f401881ed168a) (w 0xc8426c8aad0a3e 0xc4151869a950f 0x8ac2f084fd165a 0x172c2a28a8703b6)) (q (w 0x125426c85af0642 0x16a414d82c0892b 0x1dd2548c4d9150f 0x31c153835f0ede) (w 0x1dbe26c85a70b52 0x2a443b782a10581 0x12542d385a90bde 0x7be19081ef09b2))))) (q (q (q (q (w 0x1512150c22f0ff1 0x7be0f782a109b2 0x172c150c5590a4d 0x13ec556829b0b52) (w 0x15c117822d17f2 0x13642818215000a 0x1a6a190c1ef1282 0x16a411980c703ea)) (q (w 0x12562e58a770b4e 0xa7434d81f50465 0xa762d385a9018e 0x93455684950541) (w 0x250426c8503042a 0x8ca150c32103de 0x201a0f9c1f306b2 0x176a2f7c4770922))) (q (q (w 0x17bc378893b05e2 0x1e2c22088051352 0x1fec3fc81f50d36 0x2054213860b03e6) (w 0x204c2d885cd15ce 0x140c0ef8495053a 0x7bc4a0850509b2 0xa845fc83ad0642)) (q (w 0xa765de858883e7 0x7cc556822b0ff1 0x250426c8503042a 0x7be26c854503de) (w 0x10020f9c05502b9 0x77c1ab42158792 0xbbc5bd42a186aa 0x1df2190c1b10c3a)))) (q (q (q (w 0xaaa1aac4d112d6 0xaae16385a5018e 0x1a5a1abc7410aed 0x204224ac4270e32) (w 0x186c58445ef83de 0x19de33b86c48de3 0x26143c381b3100d 0x1e2e2ae86008edf)) (q (w 0x1fe643c840f10d5 0xf4c4b5c3dd0a85 0x29de1ee8baa930b 0x3d607a80f91039) (w 0x2e1207cc45f16f9 0x3ec07a4a918102 0x3ee3088a0681eb 0x2a5a3bcc4b90ef1))) (q (q (w 0x3c41a4a078c1a 0x294e3058a52906b 0x1992547c60d151d 0x12d41934665897a) (w 0x2a5625b8aec864f 0x84a3eac4b70fa9 0x12bc60b4213897e 0x12fe25c897c895f)) (q (w 0x2e5242cc60b10b1 0x12cc519497d897a 0xc8e25883229467 0x2e3242bc1cb10ad) (w 0x18745e94a978c32 0x2c261bd8bd695db 0x18ca4a5c4e71295 0x184c4b646338c36))))))) (q (q (q (q (q (q (w 0x2b2e3058aca92db 0x2da2379c4b70de5 0x13945d64b458c32 0x216e308885a96af) (w 0x1c1a336c4e50cd9 0x12f459b47078c2a 0x2da630b8b80966f 0x12ba582c6191609)) (q (w 0x12d41c144af8c1e 0x12d62588a6c8707 0x2d12536c4b1152d 0x12dc5e34a978962) (w 0x2d663078b58968b 0x2a125bec6111775 0x18746014a858c22 0x2e1630e8c0c9703))) (q (q (w 0x18fe312863f00e1 0x13ba5c6c48d090d 0xf2426b4b9589a2 0xc427c8a4a9743) (w 0x2eb64d184c68063 0x14fc29e80570465 0x2ef616785e49777 0x104e3cd84131165)) (q (w 0x24006800f0e49 0x2f4e1ce8502978f 0x2f5e00283cd1491 0x23b446a83271189) (w 0x2fee1d7853297ef 0xa72601c3e50b05 0x10bc2cc429d8aca 0x30362e8810a980f)))) (q (q (q (w 0x24006800f03a5 0x305600781cc9827 0x1a6260bc23b0ce1 0x16cc43e46998cc2) (w 0x255e04589569833 0x122260dc43d0b4d 0xec435a4c1f8296 0x30962e885fc9847)) (q (w 0x294a5c6c4271719 0x17ca613c60b1666 0x1db45a9c47916a6 0x30a64a689550e32) (w 0x10ea615c3891001 0x7bc406443b8712 0xa3c16f41ef9022 0x1ece1b187b2985b))) (q (q (w 0x29d6229810714e9 0x30be0078009039d 0x3c00680091049 0x30ce09287e29863) (w 0x2cb261ac181097e 0x17242f24b2d8a36 0x22cc1d788d4986f 0x30ce0998c329873)) (q (w 0x30ee07780df0f79 0x21444486151599 0x3c00489be987b 0x18544ae4c3f801a) (w 0x4a409987d09883 0x1ed4070886c9887 0x3400840e19876 0x3116211858a9877))))) (q (q (q (q (w 0x1df2623c43d1455 0x3bc1704c498c1a 0xbbc0cc83709897 0xc640218228989b) (w 0xae40ec4c4f862e 0x2a12628c4e70406 0x1ba45fb4c53851e 0x1ec621787b097ef)) (q (w 0x230c3f084a70bfd 0x2c1534c5591a6 0x2dee1788b7a98af 0x2c4e43680e11625) (w 0x1d5a62cc48d02dd 0x18442fa4c5b8c3a 0x317e3538aec98bb 0x2cf2630c4970df9))) (q (q (w 0xec43ae4b3d8676 0x1db429a8aae98c7 0xae44a5453592aa 0x2a3c2f88371092e) (w 0x125c35a4c658a96 0xcec1d88acd18cf 0x1d043b68b0518ca 0x31962a589550d3a)) (q (w 0x318e15c8c630b85 0x2dca19ec5b10679 0x278c1b84b7383ea 0x31ae00e81ea98d3) (w 0x31b62bc85d70be1 0x1e5c637c0830429 0x101c2078419115e 0x1f603e8a2098e3)))) (q (q (q (w 0x2886313866903d5 0x126c4618ac30fc1 0x14ba639c48d0922 0x12442644c7594fa) (w 0x31e61e489cc98ef 0x2d4263dcb511341 0x2eb434a4b518792 0x1244099831b175b)) (q (w 0x68425983330c22 0x161416a8a0a98fb 0x1a744b4826706e2 0x25543be8b7d150a) (w 0x133c29b84d91192 0x88419986110b52 0x12cc465886d119a 0x4bc30f4a0b8342))) (q (q (w 0xa3418d862718ff 0x2a1431b826b04de 0x231c44d860916fa 0x12cc1998611104e) (w 0x282c4368c818342 0x412505c0130442 0x146c2f24c838c22 0x321e4f18b98990b)) (q (w 0x2332644c1a10966 0x23444f18a171906 0x1622641c8c903ba 0x320c2f285230e62) (w 0x77430884b30342 0x232c29b84d9118a 0x2c5422241dd9006 0x8d4005805700a6)))))) (q (q (q (q (q (w 0x16a42d581dd0a52 0xb2416782a104ae 0x77612585e706a6 0xa3c46284b31509) (w 0x22140ee886d119e 0x2e620eec2211006 0x68425983330c22 0x2ec50589a08543)) (q (w 0xabc15082e705a2 0xb4646585ab045e 0x23344618c7112b9 0x278c2f2852118fa) (w 0xb4441482a105ce 0x232c11582210c22 0x2742168c1a10966 0x68419988d113c6))) (q (q (w 0x14de0f685608a47 0x4cc614456189b2 0x12cc19986110922 0x4bc0378a3e8e63) (w 0x17c418d8183048a 0x1db431b828d05ae 0x18245428b7d0c6a 0x226c4578a3312aa)) (q (w 0xccc3088827118e 0x274617481a10966 0x107c0098c811199 0xf2413182151492) (w 0xba439888c313a2 0x158446582210542 0x148c2e5882903fe 0x8ac43682d10b62)))) (q (q (q (w 0x197c5f842a19196 0xa8462988ce85a3 0x2314110886d0966 0x184464342a19006) (w 0x1cc60d084b30666 0x13a446689f71569 0x152c63a8c4893ef 0x11a418288289417)) (q (w 0x27dc642827b04ee 0x12cc3988a0b119a 0x133c40188c50442 0xa842d4852909b6) (w 0x1622398c88503ba 0xbb44e88549083e 0x31941b885f1119a 0x2df434e876d04ce))) (q (q (w 0x231c44d88c912aa 0x12cc1998611104e 0x9dc41449d18342 0x2cec46689f704f6) (w 0x148c2ea85cb13a2 0xccc308886d0966 0x23142d8858f0442 0x22140ee82a11006)) (q (w 0x6845cc41dd8e62 0x21454242a18966 0x233c14782210a47 0x776442886d03ba) (w 0x31cc244814918f5 0x1cc624888c3091a 0xccc40182a11189 0xefc2a149f78c22))))) (q (q (q (q (w 0x230a5f8c5591677 0x6843b285430786 0x314e40188c50ab2 0x25743b28c711185) (w 0x184404288c50342 0x232c4018c53119a 0x15641e1854298a7 0x197c3398c4e98e3)) (q (w 0x68431b8b7d0472 0x2144628609150a 0xccc3088827118e 0x313e12f84008ce7) (w 0x319c139841712b9 0x319432f862f0cf6 0x1db45be82230be6 0x23144aa81a113a2))) (q (q (w 0x209c463889b010a 0x16c446483330c22 0xbc417682e90b52 0x14a443684db13ee) (w 0xca24e8c8030b1e 0x126c3f0873107ae 0x31ce20387768e63 0x1cc60d08b850e62)) (q (w 0x9f43cb84110eed 0x2e16639851b0b16 0x2e165c28c111199 0x17c424b875d0b85) (w 0x23342a585350762 0x1db45c288af0e62 0x28cc4aa8b7d1346 0xccc3088827118e)))) (q (q (q (w 0x23140d080850b1e 0x278c17482f10a6b 0x200c43689d113ee 0x1b6c21b473198a6) (w 0x166c2cf86610b72 0x1d34111812b0266 0x184457c8a850d26 0x5dc1b845b98666)) (q (w 0x255434989770d3a 0xb8c00c895293a3 0x88c095885701d6 0x16e40d0868f044a) (w 0x23143048a850d26 0x184441388c7010a 0xba42dcc28f0666 0x1cc446789f705da))) (q (q (w 0x221443681dd18a6 0x68446241dd9006 0x26a409986928e63 0x16ba5c2c8031186) (w 0xd8c0ee4c11888a 0x279c4f98b5283bb 0x183420c8c7696a7 0x31ce075861e98a7)) (q (w 0x187c075806912a5 0x9b413482e90c4e 0xccc3088b7d0542 0x31ee110826498ef) (w 0x31941394c7d83c6 0x31dc29a867b1192 0x4ac09786730cbe 0x278c17882ed05d2))))))))) (q (q (q (q (q (q (q (q (w 0x2a1415086930472 0x209c463889b16fa 0x163c199861110da 0x200c0ee82850966) (w 0x200c39888c5110a 0xba42dc867284e7 0x9cc46789f705da 0x774142886d1006)) (q (w 0xc620eec363110a 0xd3c4144273975a 0x14745904535869a 0x30dc5bd88d08b73) (w 0x234c29a821b042e 0x2d0232fc2670c3a 0x2902339c5c916aa 0x161446889e30b62))) (q (q (w 0x322233dcb230bf6 0x316c46249f78c36 0x17246444a41810a 0xcc40ee88d3150b) (w 0x231430d88850fc2 0x1a9c2e48c6896ab 0x187404286090bfe 0x3045344bad918a)) (q (w 0x27ac28d84db0aae 0xb9c4f18c370b92 0x2314042865e8183 0x172417a88d08cbf) (w 0x129c32f85ff0b62 0x194449d89311186 0x18741ba869d0d42 0x99c17788d3118a)))) (q (q (q (w 0x2c3c187897685eb 0x316e0328c7a8cbf 0x48c09984891185 0x231430e8b9898cb) (w 0x136a634c32b010a 0x2c8c63bc51f0aba 0xb9c4f189eb186e 0x2bda634c53518d2)) (q (w 0x4cc2138af78c3a 0x17e446185ab118a 0x200c634848d094e 0x21430b89648bf3) (w 0x172446889e312cb 0x16aa634c5ff0b62 0x253c23c8427150a 0x200c46181331352))) (q (q (w 0x12a463449a98c3a 0x77446988850bf2 0x21b417a88028bf3 0x2a16042817e85eb) (w 0x38432f88451899 0x197e43687bd05de 0x21164428a410fc1 0x2e62520c5f904ce)) (q (w 0x231430e80850182 0xf5c49c88ae8183 0x30dc3cb85050646 0x30446689f704e2) (w 0x9541a888450592 0x2eb446285fb0a92 0x77446987e10662 0x24f433d40c1910a))))) (q (q (q (q (w 0x17dc4f188cd06e2 0x187406085c916aa 0x1f8419888c5175a 0x290444281dd11a6) (w 0x26a2060c8030bf2 0x123419888c50946 0x1f840ee88d30182 0x24ba060c8850bf2)) (q (w 0x99c04288c50c3a 0x171e22685c68647 0x187a2fbc6690c4d 0x2d2407280eb007e) (w 0x19ee0998931097e 0x23343cb84190de1 0x944414827b04f2 0x31542e786010a92))) (q (q (w 0xdd417686270cf6 0x2dec31a86a711a2 0x231430e8a330c12 0x209c463889b010a) (w 0x21b4467828f11a6 0xcbc195826702be 0x1e5e40186f1865a 0xc8a414c61d1189)) (q (w 0xf5c63243238f2e 0x21b4467828f0d26 0x2ed23cbc5fb1052 0x2be4349874d0246) (w 0x1e5c2d88829170a 0x21b4467828f1006 0x7744698085110a 0x9940f182dc8f2f)))) (q (q (q (w 0x189c032822105da 0x4cc33d84bf1692 0x1824347894d0c6a 0x78c1768a628cf7) (w 0x19401f826510ae 0x60407280eb0442 0x121c0918b0f1692 0x1674213867b1186)) (q (w 0x1d3431a868f0b36 0x226c57c894d0c12 0x233c1478827118e 0xcb42ff85b11052) (w 0xc8c3cb832b065e 0x234c4368885010a 0xc8e060880303ba 0x26cc33dc08515f1))) (q (q (w 0x200c09288458632 0xcc443688cf051e 0xc8c3f0882910af 0x2742191c8850182) (w 0xa14436888513c6 0x30dc63b85a6915f 0x14d41538307018e 0x172459185ff069a)) (q (w 0x234c0428797115e 0x14d60ee83231006 0x4944f18a3b0d25 0x17fc12a8aa08f2f) (w 0x215c3cb85c91646 0x200c46985350fc2 0x22140ee8323050a 0xf9430245359052)))))) (q (q (q (q (q (w 0x30c05c82c702e2 0x5c2154c2ad0552 0x181c06180b907ca 0x17fc30085a30556) (w 0xcc43f082a902e3 0x221419185350656 0x233a154c1dd11a6 0x2214142828f0182)) (q (w 0x6bc32f40c190da 0x20a43de886d01c2 0xbd437841af9006 0x1f843de880301c2) (w 0x17e2155c1af0662 0x1f8419588d302e2 0x30415481af0662 0x9920b8c88503ba))) (q (q (w 0x19411088c903ea 0x5f418e89a109a2 0xf2409181451196 0x56c24384830796) (w 0x56e40189311186 0x109c0ad8bb31625 0x17fc2d8859b0b3a 0x26cc3a689311186)) (q (w 0x30b434686890c6a 0x1f841558171119e 0xbbc0d7832b0662 0x221415487bd01c2) (w 0x200c0ee88d310da 0x1874139415b8182 0x129c46188c50266 0x5c62468803010a)))) (q (q (q (w 0x187a0bec1251471 0x60407280eb0076 0x90c313812515e6 0x1a54327863502c6) (w 0xdc417682e90632 0x209c463889b06e6 0x20a4092848d10da 0x200c0b887e102fa)) (q (w 0x12a43f0403b810a 0x3040ad803b0662 0x1cc40ee88d3110a 0x16c4534403b9006) (w 0x56e2e485fe8183 0xea0b1c28f0d25 0xf6c200403b86c6 0x13cc1d2851882e3))) (q (q (w 0x1364600417d89de 0xee01d8852835f 0x189c0eec12b18fd 0x9ce0728c728487) (w 0xaa62cd85c70b3d 0x18bc342875d09a6 0x136424042ab8c4e 0x134c2db859a85eb)) (q (w 0xa9a191c71303b2 0xe9c28b40c7818e 0x904123857b0af2 0x145e2ab85888903) (w 0x1466248813316a5 0x2f4a150c61d0541 0x14c26b453589b2 0x14622cec54714ba))))) (q (q (q (q (w 0x150a28cc13313aa 0x16222e3c24904a2 0x214a2b3c4250ace 0x167a2fcc03b06be) (w 0xcac302464f89a2 0x12a40ad465f891a 0xa6e14d84728d0b 0x5f2239c5cf0319)) (q (w 0x1fdc5c846f18e52 0x1f623cbc6170a0e 0x263414c47bd85e2 0x246c24888e08533) (w 0x1894323813a8fc3 0xddc1bd845a8277 0x72405882988c4b 0x191e13683748533))) (q (q (w 0x2c4436447f785da 0x1a641a1482781de 0xba431343438566 0x9541278bae8d33) (w 0x21d428d88789053 0x1e5420787a290af 0x49c560486d9602 0x22be28f8500910b)) (q (w 0x162a462c491172d 0x232e21185210502 0x1e0652687810f69 0xc0a468c00d185d) (w 0x157459d48d38b92 0x2bfc2498abe931b 0x26a61c083829343 0x1e3a442c4931109)))) (q (q (q (w 0x2e624e8c7a705e2 0x14145f049d585e2 0xf3e1e7854293c7 0x20524fbc3af128d) (w 0x187c39b4a3997de 0x1fec4ea88129477 0x2906142869293ab 0x293627384e30bb1)) (q (w 0x230e46180ef10dd 0x5ba52ec4911379 0x2cf46334aa180c2 0x240078c3a957f) (w 0x2bfe3b2887e9583 0x2a82580c13310cd 0x2dc0f94aa1869e 0xd340b641f387ce))) (q (q (w 0x190c0794b1181a6 0x190e1d3894a81e7 0x1e120f9c1f302dd 0x13124a5c1ab0366) (w 0x2e4c23c4b138812 0xbc42ef4b3b88f6 0xe242794b538c3a 0x22e42a588ba96ab)) (q (w 0x1ef63de87f0970b 0x2e4e43582f1117d 0x2e5e40b82f1178d 0x2eb6183851f0bc9) (w 0x2ece1a7834d1545 0x18023abc1ab0ead 0x3c3874bb5894e 0x1f7a5e3c00d0012))))))) (q (q (q (q (q (q (w 0x10bc2cf4be18356 0x18743ab4bef851e 0x23dc45389628eaf 0x94c0b549639076) (w 0x4dc315425386a6 0x30ee1e98328985f 0x30ba5bccb790b09 0x10ac3554c2f826a)) (q (w 0x31562b183288857 0x11f254ac4931529 0x2342632c131076a 0x1f6a124c21b0492) (w 0x304254ac88f152a 0x3042634c835001e 0x12fc40a4c73906a 0x65c5794c77912e))) (q (q (w 0x26860cb89a098ff 0x1eb2640c1b10f91 0x31ca641c1a10362 0x20b2639c00f1826) (w 0x20b6007800d0012 0x2e164608b850be9 0x27aa643c3c90ee9 0x113c5a34c89906a)) (q (w 0x322e2ab8bba968f 0x323619389db1261 0x238a63bcc7711c5 0x1622647c8970266) (w 0xe544b84c9187ae 0x340048c149927 0x2c5e58b8886982b 0x2a5c4aa85e906ad)))) (q (q (q (w 0xd5e207850712da 0x2d1a64acc911381 0x2b344b68761082a 0x2d1e28389551882) (w 0xbe01784610739 0x281a1cec40f0f75 0x73c2a344618832 0x1dae1e1876a940f)) (q (w 0x1e163c284190fd9 0x225264bca8f11b9 0x3f453a4c3d987a 0x31460e28c5094eb) (w 0xb125d9c34b1765 0x12dc59742c58976 0x31fe2598c7e965f 0x2c7225cc4b918c9))) (q (q (w 0x184c5c84b1d8962 0x314e2568c529723 0x3032589c6151625 0x71c3384c0d83be) (w 0x305e0e38c168ce3 0x21725d3c4e5174d 0x1394168485d897a 0x12f625e8b1885a3)) (q (w 0x250a4d0c4ad1341 0x12cc34549438c2a 0x7ee30c81fa8967 0x28f20eac1d50901) (w 0x183c46244818392 0x221625688848d17 0x14623adc60f0eb5 0x186c58d4519895a))))) (q (q (q (q (w 0x23162568bc48c37 0x2c4a51ec6151639 0x12dc51344b18962 0x2c4e30b8b7a944f) (w 0x159a3a2c60d0e89 0x12b4345456784fe 0x1a2e0cb8884895b 0x2cea3adc1ab0eb5)) (q (w 0x183c28c44b7896e 0x10ee25d843a8a33 0x23a225dc24d11a1 0x30ac40548858a96) (w 0x2c6e312889a9633 0x2c763f4812911b1 0xe3e2778021071d 0x9662a182590801))) (q (q (w 0x26b418c8b870d2d 0x10f4241469792be 0xce619c8ac49677 0x289a562c49311c1) (w 0x67c4c94b7b8252 0x30ae0e78544978b 0x2732632c1b10f6d 0xb264cc3c91816)) (q (w 0x1dc5eb4c9b86be 0x3440dd812097af 0x5b41a6800e993b 0x34401a84a91542) (w 0x6ac0d087d0993f 0x328e0d088009943 0x202a652c4a7090d 0x68434d4ca78342)))) (q (q (q (w 0x32a6197862e8d37 0x167a655c4a70fe1 0x13a656c1c90396 0x10bc327404f80ae) (w 0x191e17d864680af 0x2102327c765112d 0x1a745334caf883e 0x92c6454a6792aa)) (q (w 0xb1c4d84c8b94be 0x26c613380fa858f 0xa5a658c41f07f9 0xbec33c42978472) (w 0x32d61b1802c9967 0x32de06180c50b5d 0x32e60d981b10f05 0x1a6a388c1ab0e21))) (q (q (w 0x13445fd4cbb828a 0x10ae219842a997b 0x14664d983330a31 0xa8e15184410b5d) (w 0x290a65fc3c50905 0x36457a4cc187ae 0x30ae0e98c2a9987 0x14f205dc0bb01a9)) (q (w 0x2144aa40d587ba 0x325e64b88da998b 0x244a4eac08513a9 0x2032305c60b0c1a) (w 0x331e4028801168a 0x3326042813308f1 0x2a3a665c06b0f51 0xadc4034ccd8666)))))) (q (q (q (q (q (w 0x21c447487c11872 0x328e65188b2856f 0x1e52667c1a111d1 0x1e623cac8b30366) (w 0x51c5474cd18366 0x30e440383330ef2 0x51e47588d511d2 0x2032669c1a11009)) (q (w 0x2145be4ccf999e 0x289c042894e96fb 0x289c1888a8e929f 0x29f438c876d0a62) (w 0x1834624894d12aa 0x325a188c0850a96 0x2e8c3b949558666 0x23744aa840f0ee7))) (q (q (w 0x328c3a44955810a 0x2b323a4c8c11162 0x1dcc5474ba3810a 0xccc0d0880f081e) (w 0x1dce5d18ccf010a 0x29060428a411851 0x21462680df1255 0x30a61998a409257)) (q (w 0x1e6a64bc26716f9 0x6b665c87c1035a 0x2c2265cc1331481 0x334c46a4b098962) (w 0x335e1f085ea99ab 0x2c2266cc3db1079 0x12b44d181350b7a 0x163c4a68cc71482)))) (q (q (q (w 0x3322584c0851012 0x336210cc1330432 0x2e12663c3d50b8e 0xebc1884b858666) (w 0x1bb604286ec8623 0xcf618c833d0be5 0x332617981e505c1 0x236436183851811)) (q (w 0x15442df85eb03b2 0x17d42f9840b0a92 0x279c3668aab0c36 0x182457c894d0d4e) (w 0x235c44e8529091a 0x21419988b11056 0x154647088dd0c16 0x32d2361cb0b101d))) (q (q (w 0x2e4c0c54aab810a 0x99c282874906c2 0x21445f883d0b06 0x1d245998b848e93) (w 0xf841ed848d1166 0x1d260428cd71372 0x204c40383331611 0x114c61481331556)) (q (w 0x1d2466b848d1372 0x51e3b981468e93 0x204c28c81a11651 0xbc40c5477391de) (w 0x334c1b0886f1613 0x160c133850513ea 0x214470848d107a 0x22c446a833312aa))))) (q (q (q (q (w 0xf841ed848d0e92 0x75a3a4ccd71372 0x22cc3dd8b850362 0x23aa0ebc0851372) (w 0x32d40a34885910a 0x1d242328b8b03ae 0x26e41ed848d19ae 0x14945c24147810a)) (q (w 0x2144dc8af913ce 0x23ac18888e883af 0x24241ab88fe8623 0xc461888b45010a) (w 0x244c48683330dd9 0xc464dc85250622 0x16a4039807903a1 0x17cc09185b1031e))) (q (q (w 0x6446698cd1067a 0x2be456689b313ce 0x75c18888d50666 0x2b9c21380f90882) (w 0x75e04289b909b6 0x1cc03c84411855 0x48c3ca818f1402 0x26e42468a41159a)) (q (w 0x3f404283331166 0x14645944311836a 0x22cc18888011946 0xc4604289b9091a) (w 0x239c47589730209 0x8cc2a1433d810a 0x2e9c1b18073046e 0x17d4258818f0f46)))) (q (q (q (w 0x268c09181b30b7a 0x2b3425688a713ce 0x2a5c57c894d1482 0xcf404285290616) (w 0x23ba19ec3331372 0x149419e8913152e 0x11ac24681b501fa 0xcf665c8806836b)) (q (w 0x1dca258c2d509e5 0xccc19e45f3810a 0x2be428c880e867b 0xcf43b28ca706ae) (w 0x2144dc85f30a4a 0xf6c2468311036a 0x6d623583d507c2 0x75c0da85250aa1))) (q (q (w 0xf841ed84ab091a 0x326c4384147828e 0xccc09981991256 0x26e446a88070f82) (w 0x2b320dac08508ca 0x119455581b51906 0x21424689b9028e 0x6d601a80a4828f)) (q (w 0x75e458840f11b9 0x160c43f85051611 0xc46042891b06c2 0x2140d08afb0ef1) (w 0xc4454b8914867b 0x243c1d7833d102a 0x238c47889b91182 0x2a5c29289148623)))))))) (q (q (q (q (q (q (q (w 0x2304246831119ae 0x51c1f088f107b6 0x11945a787ce8623 0x51c478848d0622) (w 0x2dec3f24147810a 0x1f940ca88068623 0x1de4403433d9942 0x268c26388e91872)) (q (w 0x21457c894d13e6 0x2144eb817e86af 0x2004207880e82ff 0x146617c86268957) (w 0x14960428ad70fc9 0xc622a8c1ab0fc5 0x27f41ab45f39886 0xbc45b44357867a))) (q (q (w 0x17ac1ab88e110de 0xd8c1af833d1082 0xb41f083db091a 0x51c2548085028e) (w 0x23a418888b286af 0x2142468af913e6 0x2a5c0d587ec8623 0x17ae0428acd17c2)) (q (w 0xd5c4fc848d0622 0x25b458386928623 0x239c0948331084e 0x23bc3f288eb0a4a) (w 0x335c2f5808513f2 0xd5c4fc848d0622 0xbc41af886e8623 0x1c2c01686a706e2)))) (q (q (q (w 0x1f8c0d58331098e 0x123418888e111aa 0x12a4042835713f2 0xcf415b4311828e) (w 0x1194016835f06c6 0x93c41e42b7810a 0x136c4f582c306a2 0x17240c6830b0652)) (q (w 0xc441f083db028e 0x2f842078c8086af 0x21430e84c7098a 0x17cc5c384788a4b) (w 0x26b438586371886 0xb41b180850dfe 0x11941ab84798a4a 0x17240c6832b056e))) (q (q (w 0x21424681470622 0x27d41338cd8856f 0x235424687e3034a 0x51c2e4818d0656) (w 0x21418884650f7e 0xbbc64d886e86af 0x17ae38586a715da 0xcac24689bb098e)) (q (w 0x6940a385c9031a 0x235423287bf0fc6 0x12a40428311056e 0x125434a41a5828e) (w 0x884161831b0b56 0x14842a18a1f187e 0x4a419585c91336 0x14241d542b7810a))))) (q (q (q (q (w 0x44435a840b070a 0x2241b983710762 0x33406782b711d6 0x1a5c34e864d02c2) (w 0x1f9447381290346 0x227c41788b30f82 0xcac23285c911ca 0x6444fa40cd810a)) (q (w 0x8cc0398053031e 0x8642bf82570506 0xb0c2d5842701f2 0x287c1338c130442) (w 0x145c290853d0a86 0xcac2e4830b1336 0x17240668479010a 0x336042832b08ca))) (q (q (w 0xcac1ab85eb0a49 0x33446a84650f7e 0x6341ed83e107aa 0x51c0d28cd70b92) (w 0x12a40428311091a 0x21449740cf828e 0x4460428b9881f3 0x1aa20a3c2ef0f7d)) (q (w 0xd6c44341618822 0x5860428160834b 0x1ff215bc64f1111 0x222415b81a106c6) (w 0x33c0d2835b019e 0x9fc1408aa2834b 0xc46042802c856f 0x7b445741a5834a)))) (q (q (q (w 0xe6c0fa850286af 0x11e644288f08757 0x1dd20b0c19f02c1 0x6ac61e4495899e) (w 0x12a43ed45039112 0x317a281c48d0a06 0x1edc385832b05de 0x123423284c7031a)) (q (w 0x21444487db0356 0x12a42e489b710ce 0x69606781a50a06 0x2c4a281c0851385) (w 0xd6c4254525810a 0xb61ad802c8bd7 0x1ce20d2c085034a 0x214016464d8d6e))) (q (q (w 0x23bc0d08812805b 0x21c40d087fa8d27 0x1aa60428ace8d2f 0x326a35bcc131911) (w 0x6960d286ed810a 0x99c03281e304c9 0x1a3c1ba818305c2 0x1d2604286a70cb6)) (q (w 0x60a3b1c0850ec5 0x21422a4183810a 0x132e04284ca88ab 0x602263c085098d) (w 0x2140c24181810a 0x11ee042847a830b 0x132223bc08508ed 0x21426244c9810a)))))) (q (q (q (q (q (w 0x11660428458898b 0x115a22dc08508b5 0x21423e4457810a 0x1dce042898688fb) (w 0xfda1fac08507e9 0x2141f943f7810a 0xfe604283f887e7 0x28123cac08512a5)) (q (w 0x21456a4885810a 0x23fe04289b4915f 0x2b2a497c0851325 0x2145794953810a) (w 0x25ce042897692ab 0x2532304c0850c11 0x2143be494d810a 0x25de0428b488efb))) (q (q (w 0x2c3a28ac0850a29 0x2145c04987810a 0x26d60428b589327 0x25724e1c08516e1) (w 0x214574495d810a 0xd56042835493af 0x1c1a372c0850dc9 0x2144a14707810a)) (q (w 0xc8604283209287 0x25b24fac085155d 0x21461a496d810a 0x28160428c269403) (w 0x31020fdc08503f5 0x2146244a1f810a 0x282e0428a0a9483 0x1d6a3a2c0850e89)))) (q (q (q (w 0x214598475b810a 0x18960428624955f 0x58a3abc0850ead 0x2145a34163810a) (w 0x41604281049597 0x2caa0c5c0850315 0x21458d4acd810a 0x2b560428bdc959f)) (q (w 0x25d2084c0850211 0x2144ee4975810a 0x2546042895093bb 0x299a56bc0851789) (w 0x2144d74a67810a 0x26be3748458810b 0x2ba618185cb18d1 0x156e2ad85c70b11))) (q (q (w 0x21d22e3c9db08b5 0x2176464880b10ba 0x602464c3ad08ed 0x2bb60928a551252) (w 0x7ea386c3cb0e19 0x4940c041fb8a0a 0x112c05986aa95e7 0x114405486aa95f3)) (q (w 0x1aae21f8af488a3 0x1322545c5651515 0x94457046c78d8e 0x2a454242518652) (w 0x1bfa054c0db0226 0x13162628afb998a 0x684408836310c1 0x2c2608e809c960f))))) (q (q (q (q (w 0x1822262c6150989 0x1db430d4b0b8cb6 0xccc3048cc50d4e 0x2c1c4764b0f8c22) (w 0x2c4e662869c960f 0x279c33d4b1b86de 0x5ac08f80a49653 0x4fc0b54b2b80c6)) (q (w 0x1bec24e4b3180ba 0x299e30b8a669667 0x231630c81ab1189 0x11f25a3cb071745) (w 0x1aa25a4c59f1782 0x4944134b4f885e 0x2da6217847c96b3 0xc425b8c57f1025))) (q (q (w 0x2b1c23e4b7b84f6 0x28ee51d8554958f 0x1b3e367865b0301 0x2faa5c0c61d187d) (w 0x28025c2ccb107aa 0x12a425183d5040a 0x13b438f865b17d6 0x23b42688b850702)) (q (w 0x141437088e71372 0x22420f85830bc2 0xa6c5458834840b 0x26e41028b410b52) (w 0x107c2c185210bc2 0xf5462742058112 0x8144dc8beb06ca 0x16242c184db0bc2)))) (q (q (q (w 0x23a4403841f0dc2 0x1dbc18580890c3a 0xd8c4938282840b 0x160c10285e10a42) (w 0x26e420f85630b12 0xd245c042058112 0xa6e4dc83470bfa 0xefc66382590505)) (q (w 0xa6c4db820514d2 0x16242c185e10a42 0x26e4044841f0ac6 0x1874473420593fa) (w 0x107c1948ad88537 0x1c7e30e88e8868f 0x2e0241ac61d11d9 0x26e43008a7f1516))) (q (q (w 0x28061478890924f 0x8144fe8c550741 0x816044841f1372 0x2e164dc8caf13f1) (w 0xf542b783d30409 0x8144dc8b850112 0x22420f8c54840b 0x81610289b913fa)) (q (w 0x232c4dc8563124d 0x232e4fe82050112 0x249e10284230111 0x20f45c2c27d0621) (w 0x22410289271196 0x81430e88b2840b 0x1abc206879a907b 0x11f422584c106f6))))))) (q (q (q (q (q (w 0xabc1548313144e 0x9f413b86bb1702 0x88c2aa83110e72 0x1cb43a68b2f17f6) (w 0x1c7438b86cd0e32 0x17544dc85e709da 0xebc044856d13fa 0xc4e27284d1107a)) (q (w 0x187c617843508f9 0x88c2aa87370e76 0x1cb45fd81c7044a 0xebc38e87170e32) (w 0x10d41498b48881b 0x8941118a3a886b 0xc6c32f8a268983 0x1ccc31b87190cbf))) (q (q (w 0x10d42608bfb0e6a 0x166238bc3af0bce 0x1cbc3798a25089e 0x13044f48bfb085a) (w 0x1c5c09b81350c3e 0xe141c6840d1246 0x179c272831306ee 0x20f4044856d1372)) (q (w 0x113c3a7431389a2 0x1cbc512847114ae 0x1874472438d8a5a 0x4dc112865e881b) (w 0x4d609a84348cbf 0x10b423e838d08ed 0x4d4316875d0d6a 0x13b401083850cbe)))) (q (q (q (w 0x1c64490892309de 0x1cbc39986371532 0x1484189852d0e6a 0x16242c185050bc2) (w 0x26e42f384d10ac6 0x10344fe85d50112 0x2faa09ac83d075e 0x20d42e48303019e)) (q (w 0x8144dc89bb026a 0x15ba067c08913fa 0x1c7c26d80cf0946 0xa6c04489fd1372) (w 0x2c0668444819f 0x95c11984dd0b56 0x150c29e89bb0586 0x128c66385fd06a2))) (q (q (w 0x178424684a907aa 0x155c4cd85170ade 0x8144dc830b019e 0x26da066c08913fa) (w 0xc42066c0cd005a 0x315406640cf84b6 0x33604489fd1372 0x9dc13d89c91701)) (q (w 0x4d604489fd1372 0xf7409a8bed0b09 0x22406683db0622 0xc6a044c9b913fa) (w 0x84a066c247047e 0xfd209ac3f50cae 0x15944f842058d9e 0x4cc56384be848f))))) (q (q (q (q (w 0xc0e66289448537 0x442189c0890f29 0x20e43f2438d8112 0x3312206c0891112) (w 0xcac1c644358112 0x195e04489f4888b 0x14f232fc5571755 0x92c30046cf87a6)) (q (w 0x1bce2b28a5f198e 0x24aa38bc48d0991 0x33143a0471d8332 0x13b2397c57d0e3f) (w 0x19dc1144733870e 0x11f411d80470772 0x18dc38c831d0632 0x4cc2cf87530ea2))) (q (q (w 0x1cd604489768cef 0x27cc39cc0890cf5 0x1d3e3a687388e77 0x2244a648358b3e) (w 0x232e0448972907b 0x1ba422d4921851e 0x24ae59485f0924f 0x20f24a2c0890dc9)) (q (w 0x284c33d49b78dd2 0x71c0e585329373 0x6141f8845a9377 0x22407c49f188fa) (w 0x284e365877c93fb 0x1622401c35d1005 0xcc0514a278846 0x200c2fc4a3b80f6)))) (q (w 0x2a943be47318e62 0x295e24884c69007 0x2a14552c6351079 0x178c1668308958f) (w 0x59b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(22,187),(23,13826056343),(24,128106460790951),(29,117660227911766),(39,114363102224523),(43,111829881547431942942285874),(62,1040445877024596103),(66,38689205310399632244293664),(68,129),(70,1058466323049865370),(71,1121528813870399654),(73,4612231017208245321760),(84,86448526531346436739768339),(91,8117414157133615882380),(93,116010557571221),(96,1139543212648267893),(99,950361788171845811),(102,1414190210337841178),(103,1450151),(106,129207784579274),(107,455616342022563348727372857480),(112,963870386016215063),(113,53199119357155448965939336),(121,118477903405421912725274630),(122,716156463526002742),(124,70372771102752),(125,1441220604195110944),(129,69823804979453883109982342),(130,576527280341049400),(132,4722911480553474031648),(133,1139544862318100653),(136,70372771168288),(154,198094285300860488051325018126),(157,1825580289944514897476308764278790),(158,6715331001493094449206),(161,707150362641645626),(163,981868287690743863),(172,981886983952629915),(173,1139547611231649980),(176,38689205310393034637303825),(177,4722884429816101527578),(184,121509928059022),(190,891425031574052344718489354278),(191,16926990787607296603275286),(192,1288047087694594062),(193,1288047087694561294),(194,1288046537603203086),(195,11585118260682304167978),(196,8634058074443668545626),(197,70376865202232),(198,16980541628),(210,1094496220117393614),(212,13651113095330338922551),(214,10201727009),(215,1094507216374653147),(218,62870636635070971071570060),(225,80273610948643),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,911232676960712175905661231149),(235,8855419053355559501905),(236,14905419600110310195234),(238,117570471193471488694116358),(240,194621209362531),(244,1324087979945549830),(245,1324114368224616454),(247,1040418382992457758),(249,39216688545572549826014866463673000076),(252,819750800968704134),(253,8596691698436079353873),(254,1035927981128999046),(258,24181431311140196295327758),(259,139103993348315),(265,10551893412126692425745),(266,1058466322915647630),(268,27808651527886044909617183),(275,1751932143837470730),(276,1342130966025822218),(281,837765199746654346),(282,1053944578930204810),(289,16616688732437931716369072554770653190),(291,1139543211641249949),(292,128105185681579),(296,1121528813870252205),(297,5111711970866114490478215791067284),(300,71335294263840300300902575),(302,100067437764751),(313,117570471175457090184601610),(330,11289668611578937106450),(331,2312442299146564760276648040136722),(332,282270278373146871828672757766),(333,27506087995559712257204238),(334,9335137965575863779358),(336,53330340937759),(337,1094498968694874259),(339,837769598330101906),(340,921139219441970303187357696050),(341,4125806661722910743014263376384913609589063714),(342,1089973376620322962),(347,8892168412026620747834),(351,126034796609696959604080660),(352,9187577560622870315190),(354,12322888959833724805134),(355,139102986346675),(358,134702591033512),(360,33853944816827836330737698),(370,56221839815635784063762582),(378,9335174031210683621558),(383,127008023109774),(384,1139547611231822044),(385,70372502667296),(392,174),(393,17594266599438),(400,53330005327897),(401,549957784193497929607120731413282958934050),(403,1540294300586926102),(404,1121528814205984976),(410,13651113095330943262770),(412,11585118260681968443421),(414,10604478497),(417,2515266397298923009767857142906908),(419,9187564045975697408207),(426,4722884455657577693222),(427,1121523314097250473),(447,1805998431794692162),(449,1540294300586926150),(454,4026990624),(455,59485062437019639940397353020015837255),(456,139104597410001),(457,2974031),(462,7600743167640612773912),(464,1035945575999725770),(469,1040455773166362759),(472,15089945614031377539106),(475,1486237360290619402),(476,1486246156383641610),(477,1486246157188947978),(487,1062978719373934731),(501,1139547611231641815),(505,1504246261309063238),(506,1504246261309063182),(507,1504246261309030414),(508,1504245711217672206),(509,1612398074918617126),(511,9150679567226556440774),(518,11806753962473153822752),(521,927820695659610193),(533,2332724718724998235238793394339846),(538,413),(539,12470404365078758055954),(540,12470512451469814947858),(541,465561775529117575924014466722377843097634),(546,12684034080),(552,2028471238975573999544143318171654),(554,188022327492678),(555,188022327492630),(556,188022327394326),(557,1540278906820018198),(560,111225787599529899735777297),(569,139104932561077),(571,1558296054712647754),(572,1135039063197065312),(573,1558296054712582170),(574,1558295504352788506),(576,2028404386284037923462673126735878),(586,8670879544034477555811),(597,8855364983771751915550),(598,563013731606028348),(599,12987070831177098764368),(600,108202661326179745518772275),(601,316941969902744220258676195350),(602,12322934001327489499150),(603,57491443542417847953778846112267059206),(604,12765628834200420605963),(605,130304208887976),(606,3210048751038095417370),(607,10551947470165694996494),(608,20605305834445074782220036534379364358),(610,66526963794000),(611,1585337444088905760),(612,12987084341976316379168),(613,1585337444088807456),(614,98416425255046),(617,194620672491619),(618,194621209395299),(619,986402131404865678),(621,15705358563),(622,16242229475),(623,16242262243),(629,1139547609687875765),(637,8523413684433464967302),(641,3440768),(645,1765467132310904838),(650,103375628089504463476916294),(651,1139543212648169648),(652,117270269065076169429549090),(657,68723436568618),(658,66524144861216),(666,73450914551752541345202310),(667,1121523315976298665),(672,1058470171138973869),(674,15772434602),(680,981870487184031777),(681,1639371844329750572),(682,1639378441600868396),(685,1085496716772851885),(688,9187573052624927580329),(691,16174653585),(695,1139547611097432272),(703,1139547611096924190),(718,8670987648569691422859),(726,9003105606938620502163),(732,9335137998015349260457),(737,13724918087124272185396),(738,120960977592403),(739,1292580927314640918),(745,614090803705735664514888999083),(757,12550848566),(759,1058472916629209118),(761,94906506713487256108621874),(763,10884029392041627942946),(764,14362820694),(771,8966135548799832473746),(772,3539072),(773,136355549028477),(781,517282369375258677201055587897399556145186),(783,14351864145614343323654),(784,132502963200081),(785,14499438098204019736582),(786,188022327369750),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,37783101309046964621672465),(794,3514655),(795,3547451),(796,129206508986510),(799,193138594659002634868287946758),(800,3481873),(801,297140974715045566830726365236),(802,3514649),(803,11806492734449621663761),(805,3318043),(806,2990435),(807,9297996736012726255648),(808,3383583),(811,53332488618016),(812,136351656443961),(813,3547423),(814,14499591230488700059682),(815,1139543212648177852),(816,14794739135668052885538),(817,1769969634775728194),(818,1540278906819895327),(819,114852675792886373519163437),(820,3186983),(822,2535600817311215543840439949131810),(824,30225285546889652440727562),(825,139104933011644),(827,2332739577330310856690096788619295),(828,277328793864097631546246447120),(829,3408000),(830,3186995),(833,3350835),(834,1139547611231387805),(835,3383607),(837,4722803382063359827990),(839,3547447),(840,8855274911783164182555),(841,136350046027809),(843,100066161770529),(844,117269494108169190139822114),(845,5829828728713110102049),(851,3547457),(852,576511335945879578),(853,8523382168583599734931),(854,3187015),(855,1787984033285210178),(856,3219787),(857,931005869658613443843792371808),(858,1837523629186285634),(859,9335174031206992150696),(861,3252597),(862,3285347),(863,3285329),(864,7674759853358191853704),(865,8855491084563197567006),(867,12359895043470191624224),(868,10551929453568162258970),(869,3481935),(870,3514703),(871,129758144512209),(874,3285353),(876,3187027),(878,34458149440711615975153682),(880,1121528813870309583),(882,576524531696156754),(884,3514711),(886,183),(887,57128644878783260614418486),(888,1010267275345448851108805279782),(889,1139543212648317101),(890,1693419988130340967),(894,1824012830304174146),(899,4464634540575601328160),(900,1035908187906162790),(902,73148092692946082948235378),(903,1080944184179867760),(904,5756041752418271895585),(907,12987503193784427610144),(908,3514715),(909,544759813907237043329574289551),(910,4722636729085937795097),(911,3022976),(914,1116972981198831736),(917,37783396492999086157127754),(918,3416427),(919,576522881690370096),(920,14362001441),(921,13208337187768711700553),(922,32438948806682),(924,416),(925,347),(927,1053922586415644778),(929,936862532081139847),(930,563012083009585200),(931,1441220604195176496),(932,8782716688778993129001801920798742),(933,3383667),(934,3416435),(935,371),(939,53330273763357),(941,68725986754589),(943,4722803375466290036753),(945,38690090862204860565487648),(946,68725987041312),(947,86441553801713007995387935),(948,576508585757302815),(949,1090000317608321238),(951,10604380193),(952,1044962122311327951),(953,1855549573440340000),(954,8670987639222433071242),(955,193520556703775),(956,12765561280205473407007),(957,11437373169657520209951),(958,3473536),(959,307044495029306091031178526772),(960,136351656902713),(962,8855139796093801996316),(965,139103993299132),(966,1094503917571096746),(970,576478346570022926),(971,931042135182645058132356423741),(984,111829918476942290041921591),(985,10671554584),(990,1116992773615460380),(1002,100949254004974105169363023),(1003,118211392684167),(1008,9298276025712023183453),(1019,11806492698165737947153),(1020,8855364996965891448886),(1025,576520133112578090),(1035,819754099772031030),(1036,10551974489564368805902),(1038,819735405792378934),(1040,837749804301860922),(1042,927821796849270862),(1043,26296202859679909463449626),(1044,1121528813870096557),(1046,981883686357368922),(1048,1094498968963571890),(1050,63228495937586),(1052,11806492700365767835677),(1054,428),(1056,1139547061341700304),(1058,576493741612089370),(1060,1135006073687965820),(1062,123615100291544634567647238),(1064,129204025663563),(1066,118211661652110),(1067,9187527987483609186358),(1068,1441220608355901472),(1069,14020966716625668972576),(1070,4665484102188652763256395961466894),(1071,122407096840658888262115334),(1074,139104395591825),(1078,1080977169931051089),(1090,68722698223645),(1111,16926990841650492131688462),(1121,8043744286519219970071),(1122,62128917274653),(1124,1558357077675171922),(1125,30790016974870),(1128,98967590625448),(1129,9335174031210079535318),(1151,37781108803954884980383758),(1166,1089992070801309903),(1167,12322934001327489499206),(1168,517946396499173398),(1169,196819561537571),(1170,819750800968704143),(1171,1932092074401251350),(1172,2629919),(1173,576529479565672508),(1174,1117019159009239136),(1175,1585329197751205905),(1176,10551947470165694996502),(1177,708176663915671796788658708502),(1178,139103993290962),(1179,113813010653326),(1180,113813010899089),(1181,3449209),(1182,3088705),(1183,837722313356206107),(1184,1094503917638443206),(1185,4464634536726169583648),(1186,63779392733266),(1187,12765709902292852490266),(1188,8486484160886587252763),(1189,85771571437601),(1190,3506304),(1191,4722848418613416288282),(1192,4722776342873476685846),(1193,68727597850680),(1194,10551803340134145040406),(1195,1040445326933483655),(1196,3088695),(1197,1058472370632253521),(1198,70375254392864),(1199,3383611),(1200,8855148803293056737310),(1201,72539681625892216029675560),(1202,8121122872),(1203,129206509232273),(1204,3481959),(1205,129206643671210),(1206,66528239034471),(1207,1058466873409683663),(1208,1117024664487215302),(1209,576491542320398358),(1210,4722911480553876881456),(1211,576493191252230170),(1212,86441775180671684450902047),(1213,1080949679992578107),(1214,10551929453568162258958),(1215,10551974509357457203214),(1216,13893157006),(1217,73450582456316567458594962),(1218,15772295338),(1219,576478346570055702),(1220,1094477525801844870),(1221,1396182408629731366),(1222,139103993192618),(1223,14020088512500382261301),(1224,38219138714800128892264596842663231622),(1225,616566985867709923647262515232),(1226,13208413748962376736809),(1227,2629947),(1228,37782510797050629058805791),(1229,1139543212648366288),(1230,1139547611231568050),(1231,851282596369686674),(1232,38689205305893831781376029),(1233,3514721),(1234,2892097),(1235,932356186829086859),(1236,1540340481685938263),(1237,995415924709228640),(1238,3383643),(1239,235851083202582),(1240,1441249195926708256),(1241,3416379),(1242,37782916796570231252451357),(1243,343),(1244,576524531696025650),(1245,199018785882147),(1246,1134987379708313724),(1247,80273610948704),(1248,1040449725382910154),(1249,103375185313601849316196424),(1250,120960977592474),(1251,139102919450778),(1252,1139547610761887925),(1253,32039412249651836778307590),(1254,120960977551507),(1255,1044962122311000233),(1256,1116992772810154000),(1257,2629943),(1258,74960116142588953004081182),(1259,563012083009781840),(1260,3449175),(1261,2810143),(1262,3210048738393644548118),(1263,1089992070801252439),(1264,2547999),(1265,132502963167313),(1266,38689205287875585987837974),(1267,3416445),(1268,1747451636638875714),(1269,1139547611231699122),(1270,1139543761330290895),(1271,1094504467595583658),(1272,57496048109911269118111202800784588822),(1273,3416411),(1274,576514084792041504),(1275,104576695564622343550132250),(1276,16644964481),(1277,4612231017208178212896),(1278,4026925088),(1279,1085494517078286505),(1280,8855274888140710928435),(1281,138548934582331),(1282,563016481593065532),(1283,8670987639219748421766),(1284,13208413754460270542886),(1285,563012083009732650),(1286,8633787858466026315806),(1287,8929278060856559296542),(1288,1053905541636317280),(1289,2744448),(1290,132505111175335),(1291,9150670557827942449320),(1292,8486340030308973068315),(1293,3481969),(1294,138553096110173),(1295,66526963695648),(1296,252569993078367505851036745734),(1297,120410080493651),(1298,3449203),(1299,1085497266461343889),(1300,136351858475181),(1301,14698561690),(1302,1121516168411824152),(1303,3039543),(1304,968387732895285383),(1305,28723388447),(1306,13355924648406880313355),(1307,113812742193233),(1308,9298140884736309698590),(1309,62870636662092568835793031),(1310,12987052816778052313120),(1311,2028404384168011861222355525255174),(1312,28455182449),(1313,1089992070801309898),(1314,9298275992726473170974),(1315,986375739971518560),(1316,8486466158039661658246),(1317,1049465169229701254),(1318,206716776947813),(1319,7637771781922016583734),(1320,601707171482019217629267410998),(1321,14020088512500852293692),(1322,11806492700365230940177),(1323,12987084357369814802464),(1324,129207784136843),(1325,1058466322848465038),(1326,76167713706561583562072155),(1327,1139543212648317098),(1328,118209714585657),(1329,11437499272096421175334),(1330,139104060407925),(1331,1139531660124422176),(1332,1139544862318485724),(1333,127008760782983),(1334,12987016787981905813536),(1335,1121514518540304408),(1336,13651108582383788974135),(1337,139102919475402),(1338,968361341193633816),(1339,16980254908),(1340,1040455773166624934),(1341,13577312604388730871887),(1342,3481963),(1343,139104060407989),(1344,11585073225236054728730),(1345,13355960682153647882282),(1346,1288047087694594070),(1347,9187577560622870315189),(1348,132506722107441),(1349,1139543210836074669),(1350,1612416766616289350),(1351,14020088508102268911676),(1352,932325396946477086),(1353,8486470663288824971398),(1354,7018293135022669957784852675117087),(1355,62128917282895),(1356,3449191),(1357,1040449725315760270),(1358,114363102093451),(1359,968389382498336903),(1360,76472675437228434505547921),(1361,837768498281513018),(1362,287),(1363,138555110105277),(1364,931039717589282765553613455432),(1365,159),(1366,810742502202261534),(1367,576493741612023834),(1368,38689205256349839109177376),(1369,1414199006430904346),(1370,16175136944),(1371,1058466322915647686),(1372,1094503917571063974),(1373,1094503917638443174),(1374,139104597278893),(1375,2535548817784198423396314847182882),(1376,810742502202146832),(1377,1094495670428213395),(1378,9150566911255912357917),(1379,17594266632214),(1380,247615514129579594972783525894),(1381,21270163250965454835942612282781483040),(1382,576529478289981469),(1383,188030850195478),(1384,1044962121035858055),(1385,563003285842837578),(1386,576522881220599840),(1387,1585329197751197713),(1388,1058472370632261839),(1389,7505387856700126030729720984199195),(1390,1044962120431968425),(1391,13356005721448725102666),(1392,1121528813870252208),(1393,1414162721943052317),(1394,38689205256323997699883030),(1395,1135043461848514770),(1396,75264598406563865883410600),(1397,8929282601847367581903),(1398,316930483483928229463072055310),(1399,132506722214096),(1400,1139539913509036205),(1401,10551803340134145040398),(1402,1040449725517127830),(1403,3579082731498653351962),(1404,2028471242300341508532294832439302),(1405,2891904),(1406,1035948325181456591),(1407,9297978721614216740896),(1408,6863008500583537827867),(1409,139103993348303),(1410,13577312604388663763017),(1411,16241279009),(1412,62870046267198069988769932),(1413,2351232),(1414,1040449725315375251),(1415,2535600816101810032318700660940834),(1416,76472675473257231524511897),(1417,2629760),(1418,120410080518298),(1419,981886983817895994),(1420,8486430102296889712670),(1421,70372771168304),(1422,8486484144393913065499),(1423,797232803033186448),(1424,1139543212648366256),(1425,1139547611231781084),(1426,1085497266527871025),(1427,968388282986668167),(1428,3121280),(1429,544756487922161857880839626897),(1430,75264524642109965081100456),(1432,66496823753066854013345931),(1433,15052975560844552863772),(1434,1139539913106604205),(1435,8296213655892576140887563882840074),(1436,1085497266528444559),(1437,1094495670428688586),(1438,15089999657227509891106),(1439,73450730012249808406995078),(1440,1139547611231781052),(1441,7600878270131204579382),(1442,4722848418613416312911),(1443,1089941486219042908),(1445,100949475365906288218857546),(1446,8486321992267675230262),(1447,4722884447410435317786),(1448,1058466322915647623),(1449,1693419987324903479),(1450,13208332681419566997542),(1451,2535581007851665260734022372622370),(1452,215419400557778545337688121373),(1453,2028456387322359815825276063072266),(1454,990912328639144093),(1455,1062978719843696715),(1456,990912328102027403),(1457,1117024664486985827),(1458,1058466873409249419),(1459,13208413754460270772294),(1460,12765664862997775466522),(1461,1121523315976364201),(1462,1121529913046130869),(1463,1044962122311319758),(1464,1139543207480066078),(1465,1040455772629491847),(1466,1044962120432017577),(1467,132506923630737),(1468,109416679050727388246532170),(1469,16174686377),(1470,68723436552224),(1471,123616539322239865447612450),(1473,1139544861982433437),(1474,16174686353),(1476,17780452892579304667063722362439794722),(1477,1121528813870358736),(1478,120406858768467),(1479,120410483581070),(1480,13577348635934797389872),(1481,1117005969499996217),(1482,13208386729564038815782),(1483,9150404814659709632569),(1485,1292603465826500640),(1486,940873120095320660024565923891),(1487,8892141388778314014750),(1488,1058466322848104590),(1489,70375254491168),(1490,1139543212648267957),(1491,33853944816845430396043308),(1492,2271889873848535090615370251567138),(1493,139104060317884),(1494,1121530463137374361),(1495,1121528814205984944),(1496,8892389116448727556303),(1497,1139514620849135674),(1498,1139540462795194525),(1499,132506923581647),(1500,9187564043226314358990),(1501,8707921672960638042284),(1502,1121523863249158325),(1503,1139547061408858332),(1505,66497856865312223794495628),(1507,1080962878159519856),(1508,1139547611231781083),(1509,1896078671618916402),(1510,129758144512221),(1511,1666456664482406450),(1512,901329760961728956335557001259),(1513,8523413693231168536710),(1514,1139544862318485692),(1515,8671005660219421368459),(1516,120960977158219),(1517,132506923434160),(1519,1139544860908757149),(1521,9298276039463637147858),(1522,1040451924875935951),(1523,1139547061408899292),(1524,1139547061341618291),(1525,139104597450972),(1527,111829881506892948957519927),(1528,132506923425962),(1529,132505110683753),(1530,307039356319764441765111152668),(1531,15828396406213748457494),(1532,1094504467595583690),(1533,13355924648408021327914),(1534,931043344366755122988932989012),(1535,8117553798961654456474),(1536,132506923581659),(1537,132506722107533),(1538,968389381894381703),(1539,13651113095330339184727),(1541,129207784677578),(1542,9335169527061702738093),(1543,262473513392650549699564290058),(1544,8966135553199758000274),(1545,124806650757288),(1546,98967590600871),(1547,30225396254380090508771338),(1548,9150404784419448447030),(1549,1099011914909573335),(1550,11806492736649853075488),(1551,990912328102273181),(1552,15906595026),(1553,279804675123363607700318855202),(1554,9335169527061367193780),(1557,129202415288454),(1558,11437499272096421175318),(1560,927840490828922958),(1561,981870484633411611),(1563,1139547611231748280),(1564,981897975645864011),(1565,1121528814205984971),(1567,98967590600800),(1569,711654509138894875),(1570,1085495067438088337),(1571,133605361377434),(1573,11437373169657520111647),(1574,11806492700915456532505),(1576,1819518574713471015),(1577,106390084321065885076029457),(1578,1139547611097522384),(1579,837769598330101899),(1580,6936696433977169379421),(1581,792729752825061391),(1582,1711436585126035516),(1584,122408351372412926619615298),(1585,2434178864865948503441732438204450),(1586,837753100084658209),(1587,123315045737123898500644930),(1589,1324114368224616471),(1590,63145794043468081231188187460934246448),(1591,8670956117324985655441),(1592,132506923524266),(1593,8966099522201434030248),(1594,1914089222441812010),(1595,708177872841491411418101317646),(1596,1058466873409659027),(1597,792729752825872427),(1598,792729751214448679),(1599,10551974491763392094230),(1601,86871619936289),(1602,1121530463808970936),(1603,71032730817082911062605962),(1605,76473450479738993235148974),(1606,34759975013187609233186838),(1607,9298140900131283918875),(1608,132505111453872),(1609,9150666051479267893455),(1610,8892371093253386789040),(1611,97315168149536),(1612,1058470171944542355),(1614,55616380669045303061651592),(1615,626446022704158281875865084041),(1616,86871888371745),(1617,113260301500449),(1618,1139531116342124698),(1619,1035914782559707169),(1620,123616354679162591376637986),(1621,9335169515515353694236),(1622,203417369329699),(1623,1139547061341700303),(1624,132505044336838),(1625,2454448890835900699883448677187600),(1627,133605830647955),(1629,542265495569847111220554637345),(1630,109412029908202684592807978),(1631,120960977617035),(1632,1090001416717295830),(1633,1040449725517127703),(1634,3383424),(1636,11437526317883373985814),(1637,9297807599670978142223),(1638,14020088508102268911675),(1639,128653464518689),(1641,981871586695659553),(1642,119857371365409),(1644,16175046832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x582184ca3b0621 0x14742c54161875e 0x18c21280a48bc7 0x2d26068816a965f) (w 0xee429835b0075 0x1234429c089098d 0x2e1e0448ba29703 0xb245de4b99891a)) (q (w 0x2ef653e877c8593 0x24ae2a5860d1255 0x13225c7c421171d 0xacc3144bc18832) (w 0x2f7620784ca978b 0x1e5a230c27108c1 0x2ea23cbc5b10a92 0xb540be4ba9841a))) (q (q (w 0x2fb6178811097c3 0x200a12ec25d0805 0xc942434803875e 0x268c26343258b4a) (w 0x22430445a58d4a 0x309e1d7847c9813 0x28fa594cb290be9 0xc6c01f80170446)) (q (w 0x253431a89870302 0x18aa614c67b1366 0x247c25a803d0036 0x4d60358134985f) (w 0x1ad23eaca130fa9 0x126c4fa4c358816 0x2244ae4c3d8c1e 0x22413880f89883)))) (q (q (q (w 0x69c19889fc9893 0xe244d7894c989f 0x31a6044850298bf 0x5412082bb147d) (w 0xdd405481130416 0x2ca2054c183022a 0x9b428c420b8666 0xaee1b9837104d2)) (q (w 0x27a228ccac908a9 0xf542004a3f882e 0x2ca60d088ea9593 0xc0a640c1951071) (w 0x2a41b84c8984ce 0x326e3a7859a8153 0x20125decbbd0a65 0x32d61c184591186))) (q (q (w 0xc0a65cc2f11129 0x4cc4484cc78112 0x2245de4cd191ba 0x335e2d9859a977b) (w 0x285a66dc0410c3d 0x25da50bc1db0aca 0x18344a64977851e 0x30b44e98c1c8c1b)) (q (w 0xdf429688a493a7 0x2240c54cdd86f2 0x23b2670c2f119bf 0x2c1c48b82f10212) (w 0x338e1af887b0112 0xef406f895111bd 0x108420084650f96 0x2240418b0719c6))))) (q (q (q (q (w 0xd6c449835f10f6 0x8d2671c3631022 0x994027824d0a72 0x16241ca8a4b046b) (w 0x2c9c20084030b16 0x338c488842304fa 0x936041835f06b6 0x10644ae45398622)) (q (w 0x1e9458388ed0c32 0x123466645398a72 0x242c65284871232 0x116c3f78215084e) (w 0x3bc091812511be 0x21ec40886c90ece 0xe04583835f06c6 0xbbc15047ef8806))) (q (q (w 0x204423288ed0f96 0xccc1af887b1556 0x2b8448847cb90c2 0x23b42658407081e) (w 0x1a7437f80fb04ce 0x3bc62f8903198a 0xd7c43d87cb119e 0x2c1c555881110c2)) (q (w 0xd1e2ac83468f97 0x82c2f8844f0b85 0x240e662876d0666 0x14fa525ca6d11d9) (w 0x23b229fc6010496 0x29b62468089168e 0x103c47649df93be 0xcac30085490af6)))) (q (q (q (w 0x331407c89190e82 0x224c58388bd16fa 0x277c536ca6d0112 0x14e629c8a6c93bf) (w 0x21ea4efc9df119e 0x196c46786c90dda 0x237c09986090a72 0x2aac4088b0713be)) (q (w 0x23b229cc0891126 0x233c3f784070eee 0x2aac408824d0106 0x76461788ec849b) (w 0x20fc47c88a905d2 0x189c13989728fdf 0x1fbc1b8832d061e 0x4bc0958489075a))) (q (q (w 0x20fc47c88a90246 0x1a745558811160e 0x2244a686cd198a 0x23b619681d88fdf) (w 0x1b4240862b0632 0x261c0c080e501d6 0x22430486370cb6 0x1fbc2468a4a93bf)) (q (w 0x22f44ef813311be 0x1db432d86e9049a 0x3314304894d0dfe 0x2c1c41f88f91152) (w 0x21ec0448aab1022 0x9ac43087a506be 0x224c29c826f04e2 0x100c0188234849b)))))) (q (q (q (q (q (w 0x20c6228a270802 0xc6211835f04fa 0xc4211acb0b097d 0x14e612689110062) (w 0xcbc121c2430301 0x196c07582e905da 0x18243ca830301f2 0x10fc38647ef8112)) (q (w 0x48c51587d709ae 0x12fc0c088cf11be 0x18243ca865b01de 0x2245558811160e) (w 0xc6419686268e1b 0x1a62467c17b04e6 0x233c4c3897303ba 0x22430486370902))) (q (q (w 0x9a419780f88d33 0x331434e87f70d32 0x1c3403380690112 0x2c1c41f88f91152) (w 0x602386caab1022 0x1e5432d80eb03ba 0x9a419686270c12 0x23e4454837506e2)) (q (w 0x1fdc5558811107e 0x90a467c089160e 0x1fbc32d80eb04d2 0x22a417486090f2a) (w 0x2044583883f11f2 0x1fdc46780891556 0xd7c43d8089160e 0x21ec38680651626)))) (q (q (q (w 0x224449831106be 0x151a121c5390f4a 0x116229cc3cd045e 0x1f2c48b470d81de) (w 0xca45df479585e2 0x155c2a183d307aa 0x1b3a3e5ca5f09ba 0x145c2ab8baf09ba)) (q (w 0x237c2518a68919f 0xc6c2ed81330b62 0x1a74350895f1276 0x233c48b82f106e2) (w 0x145c282865f0656 0x1f2c11082571642 0x2245558811160e 0xb423e5c35f10f6))) (q (q (w 0x1e5460e48cf848a 0x33140448b070d3a 0xd7c43d87cb1232 0xc4445e89110112) (w 0x48c5ec88de8f2b 0x91418d88030a62 0x182431b82410472 0x1a62298c67b0e5a)) (q (w 0xcbc176806d00de 0x1a741b983750fde 0x24623e5c089198a 0x8243d28c1d10ca) (w 0x331434e89df0426 0x99c04486090cb6 0x2c1c55588110f96 0x1e9645488f9107e))))) (q (q (q (q (w 0x237c24483d31921 0x14c43d281230266 0x1f2c133808919b2 0x20fc5838aab1022) (w 0xdc2298c8a911f2 0x80410482dd061a 0x14c443d47a58112 0x1e54485886106be)) (q (w 0x9344888243117a 0xf242ce42439126 0x14c61e986c0849b 0x25f22cec0df12a1) (w 0x201a360c0ef0b8e 0x1e5664187c10332 0x239a3f7c08918bd 0x2e3422b48039422))) (q (q (w 0x140e28189d91746 0x236a38fc0890e3d 0xcd43f5483f866a 0x21ee4d7883c866b) (w 0x23aa449ca39100d 0x1dba209c86d0826 0x326a436c1910136 0x2046408880b141e)) (q (w 0x100a0b0c49102c1 0x109c22a48a98106 0x237e0448b1a917b 0x1012485c0891735) (w 0x24460458397077a 0x162a48bc27d0b15 0x329419e45218a42 0x283e2e485a693bf)))) (q (q (q (w 0x3072508c4a317cd 0x6dc5984a278c22 0x29b630c8bc09497 0x2f7252bc60f14ad) (w 0xf846604b078c32 0x185e30b864687c3 0x303a323c6150ec5 0x6545764763838e)) (q (w 0x2c2e2718ba895db 0x2b324e9c61113a5 0x184c4ba460f8c1e 0x2b362b1860092eb) (w 0x2caa57cc37b15f1 0x114c65a4b138376 0x10ae1bd842a9637 0x1302084c61d0211))) (q (q (w 0x2241b944c1838e 0x60c328869d0c3b 0x4163098104964f 0x2b52105c6110415) (w 0x1b2401d46138c32 0x4ec01e897c8c33 0x2ebc1ee8ae095ab 0x2cc617887fa9657)) (q (w 0x169640385a506e1 0x199a5a3c3dd0801 0x48c62c4337866e 0x205223bc47d08ee) (w 0x152c4da46679996 0x30e40998134936b 0x1f6a09ac3e911aa 0x123424d84890286))))))) (q (q (q (q (q (q (w 0x4d43cd414388da 0x2e366328888826b 0x160a5cdcca711cd 0x156436785890492) (w 0x37c43742498a8a 0x1240b94ba98f7e 0x5b2024c15d02b2 0x4cc441415984a6)) (q (w 0x309a129c8011162 0x16744444bc18266 0x201c46a88710f82 0x2f7662b823297b3) (w 0xa9622082a50b5d 0x2222026c04d02b9 0x201c45988e9026a 0x2f9e02883d0826b))) (q (q (w 0x67e0cf841113e9 0xcf2594cb29101d 0x1aca607c19102de 0x27e447588ef125a) (w 0x27e659888128d67 0x244a60eccb910cd 0x244a617c87905e2 0x311645f88ef0c26)) (q (w 0x9560ad82551645 0x238462bc2f1144d 0x14b41c983f498b3 0x203c13887868727) (w 0x196453388ee8f0f 0x35e0df80d698bf 0x2bea0dfc4911181 0x19440c4afb8112)))) (q (q (q (w 0x32607b80c898cb 0x280c3ed8341112d 0x32462e68bde9407 0x22c2024c04902d9) (w 0xe2422a41bf837e 0x14f425d85469937 0x25de04489768977 0xc74199828f1231)) (q (w 0x3bc40549198636 0xf6c5774ca790ea 0x32d6213845695df 0x252c3f281a70f35) (w 0x252e2078890834f 0x2a1a290c27b0a41 0x9d43b74a878b96 0x314061899c9973))) (q (q (w 0x19945a18ca68187 0x115458c845708aa 0x132c2048c66818b 0x91431344c7898e) (w 0xdc410485f510b6 0x8e43b1437386e6 0xc6418b80430beb 0x1f4419885f2933b)) (q (w 0x2b362548acc8be7 0x2d0e13a82791559 0x38e03d803301c5 0x3e2660c9b7064d) (w 0x279c39c40f98f0e 0x2d160448b449997 0x1df25a7c089169d 0x33364b4877d8112))))) (q (q (q (q (w 0x221c0938c430fb5 0xcc43ef41279866 0x2c06580886e9867 0x3e2621c27b0b71) (w 0xe2c22c40f98112 0x203c0ca87ec8717 0xe3e1c784ec99b3 0x2cfa671c493170d)) (q (w 0x80c2774b3f800e 0x157c29f420f841e 0x14fe26c8cb689df 0x33961ea89c10349) (w 0x29dc2b186010946 0xdd43a38b8c99cf 0x6ac3e04ce98112 0x68c3f24ceb8f56))) (q (q (w 0x22320d1cceb0362 0x21da675c88f09a2 0xea42284b4d969a 0x11460448a128753) (w 0x2f32509caa50309 0x6744074bcd8aae 0x197c4cd47a38f46 0x33be24884c499db)) (q (w 0x231a678c13308f9 0x138446b88f9180e 0x15c40648c789ce 0x2fda406c80b100a) (w 0x221a47cc94d12ba 0x24a44984bf78c9e 0x9c3a14c07944e 0xf340278542804f)))) (q (q (q (w 0x17c0278058879b 0x13e03b8a9d0782 0x2df44fa85730415 0x17e138830280b3) (w 0xb5c43988691851 0x9b415881c7015a 0x4445578845130e 0x1de308833316fa)) (q (w 0x4fe09f8073031d 0xac660a8c13011d 0x1dc453c858104b9 0x24943eb425d872a) (w 0x3392081ca790206 0x964119430387b6 0xefc2ac855b0b12 0x16b2119c41f17e2))) (q (q (w 0x11044cf455b8882 0x16062e48a0f0b52 0x56a09fc1b7027d 0x2fc23141b78b02) (w 0x17842d385ab09ea 0x16062038bf2817f 0x71c0e58bfb106d 0x23a44a788b28b5b)) (q (w 0x1d0e3ae89028c23 0x14bc29183b10b26 0x290453e854b030e 0xccc49586090c6e) (w 0x1d0e1d887429207 0x289c422817705bd 0x1a3c35382e9050e 0x1272492c3330c12)))))) (q (q (q (q (q (w 0x2a0420a83390266 0x1d0c37d86b5051e 0xccc30486370762 0x15e219cc9250416) (w 0x148c48185930c86 0x29f450d81870a5e 0x113c30486371482 0x152c10583331256)) (q (w 0x61c1d38b88830f 0x1d1c3a2857905da 0x18243538a411436 0x82c199892b089e) (w 0x324c2fc41878a96 0xfcc22a88bf093b 0x1ba4366852b0b22 0xfdc00b84588b23))) (q (q (w 0x2cc1db84370c56 0x16442cf8adf08de 0x1ad41d28509120a 0x1b3447d88ab1086) (w 0x290453e894d0dd2 0x15b4305867b0e9a 0x82c199892b089e 0x1b1444a82250a96)) (q (w 0x1d0c1d885750dbe 0x22542b6860b0a96 0x9bc421826b03b2 0xd8c40943a591f6) (w 0xe944eb8339076f 0x163c1478a8109be 0x61c48187430622 0x18dc47d88ab1086)))) (q (q (q (w 0x113c2b6860b0c12 0x152c10583331256 0x218a19cc895121a 0xce449283a5876e) (w 0xce644a856d0c16 0x60c542806903b9 0x2240ce805e876f 0x71c0e5852e80bf)) (q (w 0x15c42b987068a13 0x90e1ad82428b23 0x1ad2305c24d190d 0x2e8c4ae848f0812) (w 0x261c057847c8c87 0x2be4a68719025a 0xeb424686c707e9 0x120a1fac48b090e))) (q (q (w 0x19441d686ff0e2e 0xfd40918181040a 0x90e1218860840b 0x37c4c3830f05bd) (w 0x30f21fac6090d1e 0x224557448b881e 0x10c407389f08c13 0x19ee2468a668863)) (q (w 0x2cf449582b90221 0x2cf45f642b98762 0x1c1e1d38b0a8d8f 0x105c0ec8c611745) (w 0x1a7442c861704d2 0x197c28b4717998a 0xe5c04584048a2f 0x86c56e43978792))))) (q (q (q (q (w 0x4441878972880b 0x44232fc089130e 0x2b6a088c0890bae 0x129c2138489075a) (w 0x218e0918861994a 0x24aa481cad51509 0x6745be49258b66 0x1d8c18d494d84e2)) (q (w 0x58c23889b88637 0x253e2d9828f140a 0x27a24aecab90485 0x1ecc6414973891e) (w 0x19cc12147b38f82 0x261e2a4820a8ce7 0x21aa418c8310485 0x22fa4cfc78f00d6))) (q (q (w 0x132a4ebc7a700d6 0x1c840be46158c2a 0x27d65d5858893e3 0x16bc1214a9d8ac6) (w 0x2abe077803a8b5f 0x1fc255cc1a51645 0x302256ac3a5024a 0x2cfc1214adb8d1e)) (q (w 0x27e43c38cc695bb 0x1aa43b68b9c967f 0x2e260448cc5108a 0x102c2be836d0315) (w 0x22466287410a22 0xbec5ab8c6c8317 0xec4044836f05f2 0x6845a1436f8d6a)))) (q (q (q (w 0x20543a387fc8817 0x1cbe044872e96af 0x22421785b30dc9 0x2ace0998ab28dcb) (w 0x2672218c12d0861 0x2e76104828f05d2 0x90a4dac1971369 0x136454349ef93de)) (q (w 0x10f621e82429747 0x90a14fc29f0485 0x173412145cb8b96 0x16a62d482428b9b) (w 0x90a2d3c5a70485 0x136412145ab8b56 0x17462c785d089b3 0x137a4c4c9890485))) (q (q (w 0x168c12144df8b1e 0x16862d082428b47 0x11221bac08906e9 0x22426544498b1e) (w 0x17262e482428997 0x177a2eec0890bb9 0x2242ec45df8112 0x176e04485da8bb3)) (q (w 0x90a223c58f088d 0x110412144438886 0x15ee044857a8883 0x15e22bbc0890aed) (w 0x2242f845798112 0x132604484c88be3 0xdc2156c58f0559 0x2242be43718112)))))))) (q (q (q (q (q (q (q (w 0x13762c784dc8afb 0x90a4f2c08913c9 0x2245584ae795ce 0x1d7e044875e9563) (w 0x2b92591cb230485 0x2243b44ae58112 0x2eae5f182428ed3 0x90a5dfc58f177d)) (q (w 0x22455449419282 0x2f8e0448bfc9553 0x90a5f6cbf90485 0x163c52143eb87d6) (w 0xffe1ff82429487 0x90a575c58f15d5 0x260c1214ac39586 0xb0616082429307))) (q (q (w 0x90a52ac08914a9 0x2241aa4a5194a2 0x27ae4f5824286ab 0x12ca5f8cc1b0485) (w 0x163c60644b38112 0x2d065a0824297e7 0x90a5fcc58f1849 0x181c1214bfd986e)) (q (w 0x2f265e482428c0f 0x3132422c0891089 0x311c1214c0d8112 0x56e0ad82429837) (w 0x90a342c6850485 0x30441214b6d96da 0xbd617a82429823 0x90a0eac08903a9)))) (q (q (q (w 0x1584121478d8f1a 0x275604489d48ac3 0x29324d0c0891341 0x2243454a4d8112) (w 0x1fde04487f68d17 0x2b2a0b1c08902c5 0x163c3b54acb8112 0xa8e15182428ed7)) (q (w 0xf824a8c08912a1 0x163c50843e18b1e 0x21604480849423 0x1c72612ccb70485) (w 0x694121471d8112 0x2cee59d8242834b 0x1aa23a4c0890e91 0x31cc12146a98112))) (q (q (w 0x234e4698242986f 0x90a574cae90485 0xc041214a0f941e 0x30f60448c808603) (w 0x30a2576c08915d9 0x2242ce4c298112 0x20e604488388b3b 0x90a054c0890151)) (q (w 0x22415d4abb9576 0xc9619282428577 0x1f5248ec58f1239 0x22428147d58112) (w 0x169604485a48a07 0x20424f6c58f13d9 0x2244dc48118b1e 0xcde04483369373))))) (q (q (q (q (w 0x90a12ac2550485 0x2240b040c38186 0x1ade35b824282c3 0x90a623cc910485) (w 0x163c48c4a87950e 0x8d604482349233 0x2f62263c089098d 0xa941214bd98112)) (q (w 0xdce0448372854b 0x90a181c3030485 0x2246444c4d99ce 0x6de0db824298db) (w 0x90a2adc55b0485 0x224308453f8a7e 0x16604480588c23 0x61a0cfc089033d))) (q (q (w 0x163c46341878112 0x190e0448642918f 0x23e23a1c0890e85 0x90a2c7c0890b1e) (w 0x2241fa40bf817e 0x816044820487eb 0xae2057c089015d 0x22436342b98112)) (q (w 0x1c5e04487168d8f 0x90a29ac5350485 0x2244a741af835e 0x23e655c82428113) (w 0x1872121cba30485 0x189c19783150472 0x1a9c17682e905ae 0x25ec44843158c6e)))) (q (q (q (w 0x2ae66208c5e929f 0xe32562cac511dd 0xbc41c64ba385de 0x9e413a800c98bf) (w 0x1df42688c7484eb 0x31ce19985f084f3 0x223263ac9e718b9 0x5ba640c88f06aa)) (q (w 0x2e52643c0b702ba 0x19451b4c898a0e 0x308e20a8c22946f 0x31045c3832d091e) (w 0x2ac2648ccc7071a 0x184c4414ab1881e 0x33164488889196f 0x612672c2ef1241))) (q (q (w 0x284443c4ce780de 0x124c24c886f1846 0x1d5c5c38c4105f2 0x206c439887d071a) (w 0x6ac433833110d2 0x15bc43c4cf38fb2 0x310417b8c23080e 0x206c439838d0eae)) (q (w 0x12340d5833110d2 0x1ed43ec88670932 0x2e1c0168cf308ca 0x21fc43887d90356) (w 0x12660d5860e85ef 0xbde43882f70fb2 0x119a3abc61310f1 0x101c43c856f05ee)))))) (q (q (q (q (q (w 0x27f2679c48d0996 0x24744354cf58656 0x123417b8cf3160e 0x2bec3ec849310de) (w 0x290a17bc7d90356 0x2e1a48ec3c30946 0x21c417b87d90356 0x1f6424c887085ef)) (q (w 0x5ba17bc2f710fe 0x126617b814b07b2 0xd1405d83d902d5 0x52c60f8b5d0932) (w 0x1ed40cd8b9905ee 0x2c9443c40bb90e2 0x24940d089fd0bb2 0xcac1a5887f1832))) (q (q (w 0x10d443b816f0ec2 0xf4c1e183d707b2 0x11942528b1510fa 0x2ec17b814b10e2) (w 0x111c1ec8b4882df 0x5bc51584a5162a 0x2ee17b814b0176 0x180425c855d10ed)) (q (w 0x12344b986ef0c3e 0x1d945c383a310fe 0x206c43981a10eee 0x10d437f887110d2) (w 0x1ba458d883d0e32 0x330441e80ed01ce 0x21bc3fd803b085e 0xd160d0887082df)))) (q (q (q (w 0x293c223c11f0139 0x1e3c03180b702e6 0x21e45838ad710d6 0x101c24686ef17d2) (w 0x1d9450f8b8710fe 0x21f441e89a3068a 0x21c417b816f08ca 0x2f0a05bc86f0ff6)) (q (w 0x12a430084eb07ca 0x2bfc17b846b0696 0x21bc05b87b50336 0x2de3fd88710176) (w 0x6842468b8710e1 0x127205dc7fb10e2 0x112c4a289c3099e 0x197431786b90d6a))) (q (q (w 0x21d4435861d065e 0x21e44b68b070aea 0x219c434881b10e6 0x1ba421a86ff0d3a) (w 0xe9c4388b87107a 0x21f42eb82fb05f2 0x1ad4654861c82df 0x21ba1a2c4151846)) (q (w 0xc5c099859310c6 0xd2e111832f0c12 0x1942fc82ff1081 0x11b44bf886b1636) (w 0x1ad424f84090746 0xd2c330862f0df2 0xd1443c8a6910ee 0x16c42da85b310fe))))) (q (q (q (q (w 0x177c2ec82f905f6 0x57c434881b10e6 0x1a7443e886705ee 0x20f437486350ec2) (w 0x302431b8c69144a 0x2e1c203877d14fa 0x68421a86ff0eee 0x331a1a2c8710ff6)) (q (w 0x175c35a832f16fe 0x4462da85b70222 0x13a44a2899b1699 0x319c554844b10fe) (w 0x197431787230d6a 0x21c4434881b10e6 0xd2e2b684350ec2 0xd2c1978a890c39))) (q (q (w 0x259417c82fb02de 0xd1428283a70222 0x6843bb8b87080e 0x21f421a869d0dfe) (w 0x21c4434881b10e6 0x2ec05b88670ff6 0x184c2c48878816f 0x2ee4388c41080e)) (q (w 0x3d2088c3d31675 0x5be0c7809d00ba 0xd1634b83631095 0x1e409e8b491039) (w 0x63a03cc09900e6 0x29da04cc0790232 0x48204cc09902ce 0xd3c07a8817042e)))) (q (q (q (w 0x2640b98a4b069a 0x29da04cc0790136 0x17407a818f02d2 0xb3203cc0790132) (w 0x3d409085ff042e 0x5bc02e816502d2 0x1e603c80a3013a 0x1e603c807f1095)) (q (w 0x4f45508b11102d 0x1e603c8033006a 0xd4a03fc26711bd 0xa142d54099849e) (w 0x4f655587fa81eb 0x331a0b2c4270b4d 0xccc1c6416785ce 0x5be1e18b3a82d3))) (q (q (w 0x2e1a10bc4910cad 0x9dc18842cd834e 0xf9620384c48697 0x48c3648aab0539) (w 0xec12381a70912 0x2a2c21283d31676 0x128c300824f05a6 0x1266604865b0aca)) (q (w 0x161425185e11579 0x15942518601049e 0x127e0d58888893b 0x13ae3ed8c1d071a) (w 0x30b40bb83630539 0xcac0b1824f071a 0x3024347849d17e6 0x4941d2429d8932))))))) (q (q (q (q (q (q (w 0xc4414e82f10f7a 0xd3c19582d302c6 0xa7624c849d17e6 0x13aa1d2c5b10bb5) (w 0xd2419582d3053a 0x126424e8bf3069e 0x126614789b8853b 0x12760ef834917f1)) (q (w 0x1f6a275c4a9048d 0x2aac19e449f893e 0x9dc596457589d6 0x1ff213bc1db175e) (w 0x1f6c44388891342 0x1ff22c9c2d30076 0x2b1a2ebcc4b14c6 0xcc40b1469781de))) (q (q (w 0x1ca45f082a88d73 0xbb4330862f0eb2 0xcac4fa46ef85d2 0x207c3778c6d071a) (w 0x8dc2f3856d1116 0x289454c85750aca 0x2bba391c02d18d2 0xd2c4fa48638bc2)) (q (w 0x1c8c67583490aca 0x1c8e26e86f30baa 0x2fcc24e8c1d0889 0x119401d44458aca) (w 0x180443185fc9343 0x1114391888d0692 0xd262ba856505a6 0x111658e86b90fd1)))) (q (q (q (w 0x235c52f81890ddd 0xbc409481c70442 0xcc441c8a81062e 0x15d411b85e70ada) (w 0x18dc353828f09ba 0x31a45128a991812 0xa742758349088a 0x62626887ea8253)) (q (w 0x17f42d886f30669 0x62437743358aca 0x92c1c68a5f05e2 0x1f4c3f383350656) (w 0x2a6451284450252 0x13741a4828f18d2 0x15d411b85e70ada 0x2eba094c29d09d6))) (q (q (w 0xe344fe87bd04ce 0x16c45e782768313 0x8de2b285fd17e6 0x2b52125c6590819) (w 0xcac4148a8118be 0x15d4169828f046e 0x302431b812909d6 0x137a11bcc69144a)) (q (w 0x9dc28d882919da 0x132444442778aca 0x176c2d885fb091a 0x1a84352893b1346) (w 0x141444a8c1d06e2 0x24f41b843358b0a 0x8dc19a43498bb6 0xcac1278a8b080e))))) (q (q (q (q (w 0x4a413b8bf3093a 0x4a62ba856505a6 0x62211bc2f10691 0xb4c32b8237158a) (w 0x14142758575053a 0x285c2c484070b0a 0x8dc47741898aca 0x15942c285050312)) (q (w 0x2a2c5a041898aea 0x95413bc3db0aca 0x6261a581290312 0x310219ac26713f9) (w 0x93c2c484070aea 0x6242d885650216 0x42c62f88ee8217 0x9dc2fd410b8aea))) (q (q (w 0x6242d8810b0aca 0x1234166410b8252 0x162413f82d30cb2 0x2d04275860107b6) (w 0x4a42b2810b0656 0xf6c2c48267198e 0x15d4085832b0c02 0x31ac16e410b8aca)) (q (w 0x8d43fd412985be 0x26fa0c4c86710de 0x12a419e427781fe 0x260c6128c1a859b) (w 0x20c41928bf08693 0x6f404e43258692 0x118c54f8025133e 0x2a140c080d900ca)))) (q (q (q (w 0x54432887fb068a 0xf8c23288530dfe 0x52c0aa8a5107b6 0xd145738c1b0246) (w 0x128c2468349087a 0x136a012c32510e2 0x118c1cd814b8786 0x54659d8025087a)) (q (w 0xd140838ac70ff5 0x121c091815101b2 0x2ac44384107887a 0xe7c27a858310f2) (w 0xf4c61083bd10d6 0x207405e84630702 0x121c1d68055020e 0x9421e83451676))) (q (q (w 0x2f62d880f4804b 0x21c42468345170d 0xd146204025804a 0x276c0c040f5881e) (w 0x18b436c806d0a2a 0x3b435a89e9109a 0x21cc43e8a3d01ce 0x11b41a288691036)) (q (w 0x20f44d180250076 0x10944cf83f6820f 0x16320a8c3e9080e 0x13b42828151192e) (w 0xd146008559099e 0x214c2258c9a82a3 0x9401d8345020e 0x41e41e89a30dd2)))))) (q (q (q (q (q (w 0x31a43668a9902a1 0x6bc43a887f107a 0x54643380f510f2 0x41c0dec5571791) (w 0x21e40d7887502a2 0x3d6438886701ea 0x21e41a2861310e1 0xe2443a84d91802)) (q (w 0x3d6012803b01ea 0x3102083c7271551 0xe9c3994151880e 0xe7e21789c2864b) (w 0x21cc6308c19020d 0x2da083c87d10d2 0xbdc25481bb00f2 0xa0405d407988d6))) (q (q (w 0x158c300834d102e 0xd142078879048e 0x2ee17b84a910e2 0x20721f1c27d1655) (w 0x28ec1fbc1450292 0x1e3c13e81bb1626 0x1234309841110f2 0xd146208407170e)) (q (w 0x1ad4076884c881b 0x125c20b84590302 0x21fc3c7838100ca 0x27b449c83fd0802) (w 0x21cc206886b077a 0x212c17b88691036 0x11a42f588670ff6 0x18d463489d9170e)))) (q (q (q (w 0xec6208407107a 0x2da2222c871068a 0x7c07389e919b6 0x8d424781330746) (w 0x11144378b1b1982 0x1ce462089d913e6 0x21cc01d8b8718d2 0x21c41a288691036)) (q (w 0x7e2f588670ff6 0x18e42cb8bbd10ed 0x1e3c435831d08fa 0x19c036803f0082) (w 0x1ce44f989b30266 0xc761a2823500ca 0x187c3218a3f0c7d 0x37406d831d0c5a))) (q (q (w 0x310411a8951091e 0x21a440d8873170e 0x219c3fd8871068a 0x7c23287b50bd6) (w 0x18b4263887e81bb 0x21ac4cf806d0176 0x2a14009891101b6 0x21cc09183f70302)) (q (w 0x212c17b88691036 0x7c23287b50ff6 0xd1462080dd10de 0x18d421a86ff10e2) (w 0xf5c58a40bb907a 0x24e206dc27d0b12 0x21e4309886b077a 0xff206dc34501b6))))) (q (q (q (q (w 0x104443583bd17fe 0x101c05d80db0f1e 0x37443784a51882 0x21c417b8345003e) (w 0x117438d401f9096 0x24441fe840107ee 0x2dc435811b077a 0x119c42582f7081a)) (q (w 0x101c5c3848d08d6 0x21c41a2801f1882 0x1e4200899e816f 0x8d40328c41080e) (w 0x21fc2f588670ff6 0x21c405b886f0eca 0x187a05dc345003e 0x1e3c1d68a3f015e))) (q (q (w 0x5c43f80790176 0x25443b2831d091e 0x310405b886f046a 0x17ac433801f170e) (w 0x21a440d88730ff6 0x212c1b18871068a 0x21ac3ab8870803f 0x147c5e34079868a)) (q (w 0x2ee5958466816f 0xdc206dc7e111dd 0x249c41e40dd85e2 0x134c32685528237) (w 0x2d3c2f689b885ef 0xc76147842f02c6 0x214a1fbcccb151d 0x176a206c0dd134a)))) (q (q (q (w 0x26941ba44458a1e 0x1276178810888cf 0x115a27ac69b137d 0x17e4287cc6913b2) (w 0x117c21380d906b2 0x12c02a816a86b3 0x364287803a8097 0x99202ac359084e)) (q (w 0x123432b4265866a 0xd661ad8880866b 0xcf2287c2f10cbd 0x2f2a025c1910096) (w 0x20842688c69051e 0x1522a9c73f0e12 0x13ec2a9405588be 0x74c40e835d0b52))) (q (q (w 0xa9e16382a688bf 0x290a2bac4490349 0x113c63145eb8786 0x24ac1fb838d13fa) (w 0x30f449489548bdb 0x452321c19501de 0x1872089c1130752 0x3bc56743a98f0e)) (q (w 0x188466e464d9136 0x1ce4366872d07e6 0x14a41bc8377107a 0x149419488aa8c43) (w 0x337420380950a92 0x1b3439683f907e6 0xde41bb883d0e72 0x99c13e87930a52))))))))) (q (q (q (q (q (q (q (q (w 0xd743ff40958c42 0x226404a83108c43 0x1a6e1b187fe812b 0x1d44374862501de) (w 0xdec1be828f0b3e 0x1b2418783708d73 0x1c6e3bd889f0342 0x22b40d089b10175)) (q (w 0x22ac28d8bfd113e 0x1a3c38d82e705e2 0x189437586a70cb6 0x1ae455587ff01de) (w 0xb4188888108a6 0x19414d889c8177 0x107c4c081a117ca 0xe541bd8379113e))) (q (q (w 0xb444080bb1136 0x256188869b012a 0xc6a05dc0ef0235 0x30f4198826905d2) (w 0x26cc34e8a550fee 0x49457986530ca2 0x1ac0c9835b1102 0x2292000c0011142)) (q (w 0x9f4212809517b6 0x2543ee80010f26 0x124411082188003 0xd2444e83330a8a) (w 0xd6c440837b09b2 0x289c5ce80fa8327 0x1a9c31b82198666 0x64c147859f0ea6)))) (q (q (q (w 0xb4c1bd88a106fa 0x229444f835b1102 0x95c4c24193812a 0xc6e2ab8baf0652) (w 0x374133832b0a2d 0x8da38dc2f106ea 0x141419584a90182 0x3062ab85850a2e)) (q (w 0x30412b8a7113dd 0x22ac38d869d0e96 0x64c45685570636 0xdec1be835b1102) (w 0x60008095114a 0x3061bd837d14e1 0x1d9c44e81af1102 0x196c3a6835b1102))) (q (q (w 0x3bc31286eb0dc6 0x227c0d080011136 0x2eda000c095114a 0x2ec444e419389b2) (w 0xa3c35c86771136 0x22941bd837d0326 0xd640008899012a 0xdec1bc8cf08003)) (q (w 0x3063a780c08327 0x1884000c001109d 0x77e0ef82488637 0xd8c18d84d91776) (w 0x43ff8095114a 0x25604a88a50ab2 0xc6e2ab86e1177d 0x220204ac0c10129))))) (q (q (q (q (w 0x43ff809506ba 0x10f4252896e8003 0x22043b3889c812b 0x194091835b1742) (w 0xdec1bb86c1150a 0x107c10a435d81de 0xd6c4408193113a 0x6743c945178ffe)) (q (w 0x27cc1ae85170106 0x2b3c37586e30cb6 0x226c1b187ff01de 0x145e48b879286bb) (w 0x13b403584070a0a 0x1b2c4b483f907e6 0xddc0778acf0dce 0x228c44d837d06f2))) (q (q (w 0x11441fc46218002 0x2264310869a88a3 0x101c28b435d86ba 0x22641fc83f300d6) (w 0x30f444e87dd012a 0x302438c86a70326 0xddc3be86cb107a 0x22041b187ff06f2)) (q (w 0x1ae282835d06b6 0x13b204ac73b0325 0xdf41bb806b199a 0x1a6a035c0011146) (w 0x304035435d8326 0x304440406b86b2 0xd6628283a48183 0x2b3a035c06b109d)))) (q (q (q (w 0x2a6427982d908ca 0xbbc45587b918d2 0x228c1be837705e2 0x1ac4db82d98002) (w 0xfcc2c0852c80d7 0x2a643658a7d09da 0xde41bb8c690efa 0x229400088a306fa)) (q (w 0x6cc1ba43a580d6 0x302435389d905b2 0x108c3c9858504ce 0x13b42828583113e) (w 0x15241bb8c691532 0xdf43be8a7d0a5a 0x4451806b114a 0x61d2889906f2))) (q (q (w 0x1ffc035c1a1113d 0x25604a889c85b3 0x64a1d2c35b109d 0xd2404a41938e32) (w 0xb4c26d835b1102 0x1bfc56b4095909e 0x259c3c98435113e 0x25400088a7109e)) (q (w 0x213a04ac84f0d36 0x2ec3ff43f386c6 0xddc04a889b07e6 0xe94060409586f6) (w 0x1a6a04ac0950183 0x247c44f437b8c9a 0xde41bb877d0d96 0x445380951132)))))) (q (q (q (q (q (w 0x1f741958bb4812b 0x1ffc0358c3d01ba 0x1ae42782f106c6 0x27f444f85730cad) (w 0xd8c195848d05b2 0x1ac4558b411646 0x1a9c53e8cdd0a92 0xe944408c090efa)) (q (w 0x1ae00088a7109e 0x20f444081930ffd 0xdea0c9c35b06c6 0x1ba41ae889d0692) (w 0x220426c883d0e32 0x213c04a80c106b6 0x64c44e409585a6 0x29f456f88ad00d6))) (q (q (w 0x30404a88a50efa 0x4453837d06f2 0xd7c4344001909e 0x261c5f640018002) (w 0x2561ed89c080d7 0x2fb2000c001109d 0x7d418840c187ba 0x7d62f082c08327)) (q (w 0xb0603681310301 0x162216cc1a50601 0x37c5634301884a 0x2a121aec7c1100e) (w 0x24a41ba43779216 0x16dc58543798302 0x2d421bdc5df0bba 0x28aa06ac3c901aa)))) (q (q (q (w 0x27340ab437d887e 0x254446a41578912 0x115a1d2cb871112 0x119c53643f395f2) (w 0x123c3bf44678366 0x1da401d44f38002 0x16a228bc381072a 0x1364103435986b2)) (q (w 0x196466f88ee8b03 0x36c670887e8b07 0x21ba042c0850922 0x160c04288e119c2) (w 0x14c458f8588810b 0x1b3c1d680850322 0x15141ff855917da 0x2164a0850509b2))) (q (q (w 0x155c300831f1915 0x15d40fa83ff010a 0x8c0f88427087a 0x2574231854503ee) (w 0x29ac1d582ff1282 0x8e26c80070736 0x174c5dd81ed11a1 0x2ae2042c4f91336)) (q (w 0x174a04fc09f0826 0x98c04f41ed8de6 0x86c10e81210322 0x2eec468851d043e) (w 0x2e40428abb03da 0xa8c2d78463053e 0x73c2358441054a 0xf641e383d511f2))))) (q (q (q (q (w 0x15745f683d3077e 0x8c26c85810a8a 0x27e2208baa810b 0x27c0e7822f0621) (w 0x27e26c85450046 0x13645b58b6d0019 0x13ec22e86068173 0x8bc11682310172)) (q (w 0x13642a280230016 0x2f7205cc085013e 0xa7c13081f903b6 0xa8c05f85af1576) (w 0x2e40e78441054a 0x13642a28023013e 0x3bc6604023810a 0x27e28685d8810b))) (q (q (w 0x20ca05ccbcd1749 0x2fe0e281cb16aa 0x1024160827312e5 0x20f46208b870c6a) (w 0x2e412441218002 0x7b60008b5a8173 0x2a120fac685185d 0x324a0fcc2df13c2)) (q (w 0x253c1c6421b88ca 0x87e34b88cc843b 0x2b1c10e82d71089 0x21e410ec94f1122) (w 0x54c091831106be 0x5340a28cd9101e 0x23aa116ca2b02a7 0xfbc6204231970e)))) (q (q (q (w 0x18aa130c31310f6 0x1dec1718c5103ce 0x203a14fc00101de 0x11fc26b42a38342) (w 0x54c03282a5938a 0x54e0a982a4863f 0x20c18f87a30625 0xd7c43c80ef02a6)) (q (w 0x10fc4668363101e 0x6644e941538622 0x21e20ccc2ef01be 0x54c11642a58dda) (w 0x194c4d98ae282a7 0x22ec0d08260863f 0x2334077815311d6 0xc7c63f43ff901e))) (q (q (w 0xa961ff82a4863f 0x2aac152843f0459 0x6e4040818e845b 0x6e62378c9a8103) (w 0x7e2152c32b0e39 0xffe4488cd1051e 0x2fea1bbc0ef06ed 0xdda209c3af17a2)) (q (w 0x24521bbc879185e 0x68410f445d8eca 0x203c376887911d6 0xad4279446f9556) (w 0x1bfc2ee885314ae 0x195432883a31276 0x1b2425e8ae5104e 0x30bc0d084f981de))))))) (q (q (q (q (q (q (w 0x13ee489887911ee 0x295c15a83a709e5 0x1bfc2ee85df10a6 0x7e432a86511276) (w 0x224215aca8515ca 0xa144c482bd0632 0x16c41d385ab09e6 0x1bfc2ee85df0996)) (q (w 0x195432889b31276 0x23dc00580070ca6 0x1244489846f0882 0x13ce11688dd11d6) (w 0x1b4c16080670835 0x123c4b986af04e6 0xe9c66f45758002 0x23dc41d84cb0aea))) (q (q (w 0x13cc0c08afb11ba 0x23744758913056a 0x2aac40788f7045a 0x8c461786ed10f2) (w 0x2aac40781a10dda 0xa940ad423191d6 0x214c52b848d122a 0x37c54286510dfe)) (q (w 0x11943e442a58336 0x8c4152c2a509e7 0x2374376887908de 0x23ac555880f045a) (w 0xe00080028463 0x18b2237c0010c55 0x459b45818002 0x16160008bf48b07)))) (q (q (q (w 0x1bf21bfc00106fd 0x44f445ab8002 0x178600086b48ba7 0x187a310c0010cc5) (w 0x4311461f8002 0x186e000861a8c47 0x19b2312c00110bd 0x4426462b8002)) (q (w 0x19360008ba68c5b 0x10ea328c00118c1 0x4633443b8002 0x9ce00082728cc7) (w 0x772240c0010901 0x409d41dd8002 0xa6600082988277 0x2c3a336c0011595))) (q (q (w 0x4260469b8002 0x1abe0008c288983 0x2a234cc0010d31 0x43e540a98002) (w 0x1ae60008c348d6b 0x131a31fc0010c7d 0x40c344c78002 0xede00083b6830f)) (q (w 0x240a360c0010e2d 0x455f46cb8002 0x1b4e00089728d9f 0x32421b7c00106dd) (w 0x408946e38002 0x44e1b1880e8003 0x110438780870621 0x1c3a220c2ff15ea))))) (q (q (q (q (w 0x2f446546e7810e 0xc2c2fc40bd92ca 0xc61ad80308617 0x338a093c175024d) (w 0x4943044197832e 0x29fc4c886008dd7 0x5241ad84a3168e 0xf2c54d86ed00a6)) (q (w 0x1aba379c087000a 0x1fec43b834510e6 0x58c0e4828b0526 0x7f464081ff108a) (w 0x9941c0800503c6 0x48c4d384dd049a 0xcf41ad86f31406 0xf2c54d86ed00a6))) (q (q (w 0x7f60a4814f010e 0x10040fe83db1675 0xf2c26b80870796 0x3844ee41fd810e) (w 0x18cc3c740d781ae 0x21e443b886710fe 0x3bc2e386c881c3 0x120c21380f901c2)) (q (w 0x269c1c0842107b6 0x1bb401d8401080e 0x48c1e5808703fa 0x524501814f067a) (w 0x21c200841f02aa 0x27b45e440e18796 0x21c20080e107ba 0x35a070c1fd0796)))) (q (q (q (w 0xd440ed8a29006e 0x108453f8601167e 0xec0868401168e 0x35e4ee8806806f) (w 0xe04251841f006d 0xf2c0438401134e 0x1400581550246 0x3840a4814f067a)) (q (w 0x100201bc6ed03fa 0xf2c043810d883e 0xec4f280d683ff 0x9364fc85a481af) (w 0x3bc43b83f710fd 0xec06b824d06ee 0x21fc4da887081af 0x2ec43b88670fb2))) (q (q (w 0x109c4ea8a0306ee 0x7fc06b848d0906 0xe0407080371406 0x21c2008407134e) (w 0x1bb40fe803b0796 0x53c19e81550246 0x21c200896b0292 0x21c26b80530796)) (q (w 0x315c48640378796 0x14e4878877111e 0x281a01bc0370621 0xdc0e9803718f2) (w 0x9045854087939a 0xa846638409057a 0x684620896519be 0x21fc17888470177)))))) (q (q (q (q (q (w 0x23c40d0881481af 0x55621e848681c3 0x1f5a0fec61f0ba5 0x33345ca41ff8116) (w 0x15641e68232849b 0xe8c57c4233883e 0x17742ca82de84cb 0xbec31342df85e2)) (q (w 0x21644fe8cc7067e 0x5921a8c4350d3a 0x59637a8c9b0b62 0xafa1adc3b31469) (w 0xbe42e080cb0512 0x188c310865d065a 0x44a065c1e90cd6 0x2244196862704e6))) (q (q (w 0xc62089c83b11ee 0x2b1a0f4c3170086 0x1bba144c84505ae 0x13441978969144a) (w 0x27f43be8c69198e 0x23dc484852516fa 0x37c1ff42bf9076 0xbfc2fc431985de)) (q (w 0x2244147882706ef 0xfc3b143cb99a2 0x25dc11a832f079b 0xba4176828f108a) (w 0x8943d286988907 0x25dc11a869d0d1e 0xafc2d2c4351812 0x242441d88f71202)))) (q (q (q (w 0x22ec2d286b48b83 0x20ec47b85c10436 0xe322d2c4df1212 0x1f2446e85a5065e) (w 0x17e41ff80eb0632 0x22441478cd1104e 0x33440b1889087ff 0x171e23285f88b4b)) (q (w 0x33442eecaa50d92 0x1f2418c86848c43 0x253c19989150c42 0x218cc32b1122) (w 0x214c26580150262 0x268c08a8a851032 0x37c0cd86450c6a 0x5630f86268003))) (q (q (w 0x4565a883c9010d 0x1ff20cdc4d90c0d 0xd3c0b946218342 0x58c1a2406180c2) (w 0x27e44a9843a8c67 0x1da436686e90fea 0x1bce1c48cef107a 0x320c6508035165d)) (q (w 0x1bf60c8827b0ede 0x1142102c40f0409 0x8bc1e744518712 0xf3e5008878845f) (w 0x1c5e24686011125 0x7e2391c6ff160d 0xfc31f473381be 0x2a044cb80dc8e77))))) (q (q (q (q (w 0x28f413986d28e97 0x23f431a89a30582 0x176a3abc491108e 0xd3456645db9616) (w 0x1e1e14085e28eff 0x15d40c0806f096d 0x3ca25bcac70302 0x24c403780f38c46)) (q (w 0x12da2bac2c1097e 0x1c6431a8409081e 0x80433c44b7907a 0x14944c5832d065e) (w 0x3dc13b479381ba 0x10fc0a2808c84ef 0x344030800e8f47 0x1ed61e28b1480c3))) (q (q (w 0x5ba3dcc65103b1 0x10f4610416f894a 0x28c1ef809a8f7b 0x188631088888137) (w 0xcc04e807b0621 0x1dbc19e80630322 0x1ee55587951556 0x1e523e5caab0edd)) (q (w 0xce55587cb0066 0x26c5cd826712e9 0x101c0c8802b0736 0x2ca423286930066) (w 0x1ec3b78795084a 0x30143ca402b9556 0xdb439747dd9556 0x101c3ffc507020a)))) (q (q (q (w 0x109459484650d26 0x2aac03d876f0f2a 0x30e41d78cd2902f 0x149c27f84cf0726) (w 0x26c0ed80650052 0x34c2a5809906a6 0x574011816b199e 0xcc20381910892)) (q (w 0x328c1ef8465067a 0x1dbc2128b290842 0x205c5cd800501c2 0x1ec1ed83dd0bf6) (w 0x3fc01587dd000e 0x2512014caab0f2a 0xa459d85b316c6 0x17ec07088171736))) (q (q (w 0xf6c01587dd084e 0xf741e984650d26 0x1ec3b78795084a 0x1d842ec40299556) (w 0x13fc015c505086a 0x1e54232869303e2 0xe6c23185a11556 0xd3c004896d1736)) (q (w 0x16c41678aa70ba2 0x1a4c07f833d0052 0x1e542128b2908ca 0xb4555807b0ede) (w 0x20f438c84768053 0x11240608ccf075e 0x2e6c1cd8463084e 0x1c60f8cd50ffe)))))))) (q (q (q (q (q (q (q (w 0x119434980ff080e 0x328c2128b2907a6 0xf6c014876f0842 0xcf403d83df0322) (w 0x3072019caab0f2a 0x7dc21383450932 0x14141cd85010fba 0x16cc3ff85d91736)) (q (w 0x10d4070876112a6 0x321c59d85d10c0a 0xa40b980d30066 0xf4c1ef83dd1652) (w 0xf6c2328693084a 0x101c3ca833d0ede 0x6440028aab00f6 0x10fc0a28484800b))) (q (q (w 0xa45b084f48053 0xcf4252833d000a 0x5144ef80e08067 0x13d203dc33d087e) (w 0xcc002807b078a 0x5b4161815880f7 0x34421f80c9094a 0x140c883c509ea)) (q (w 0x2662f3833d0f2a 0x2640a4814509e9 0x1419e803300f6 0x1ee0a6837c8067) (w 0xe043878c0108bd 0xd840e983f9096a 0x2641d68b148133 0x20f44dc86cd0b62)))) (q (q (q (w 0x28ac4128065084e 0xa3c1b18081031e 0xab400887b314ea 0x6cc0d88349068a) (w 0x26fc0e9882106c2 0xcc0c8807b000a 0x63c0288b148023 0x3392028c19101fa)) (q (w 0x1ecc0d6813f01b2 0x20425281548103 0x1445c68361068a 0x26fa008c0330022) (w 0x3f40c780730e22 0x1400881a3034e 0x46019819100f6 0x53c0a08711148d))) (q (q (w 0x14019807b0022 0xce1998a048023 0x2482028c3391235 0x32039c16306d2) (w 0xdba006c34f069a 0x1db453e8ccf0a12 0x16f42b8869d0e82 0x62c01184e70b7e)) (q (w 0x337c46f84350efa 0x1a4c178808912ca 0x1ee199879508ca 0x1ec040c6ed0689) (w 0x38459487ff1736 0x1e54232869319aa 0xbc453289648113 0x1a4c20380890102))))) (q (q (q (q (w 0x1dbc21283db08ca 0x21b2044c79507ba 0xcac02688df04ce 0xd14024816b05e2) (w 0x47408080f70232 0xcf400881910112 0x11943498ca30c42 0x2aac3ca83df07b6)) (q (w 0x22613786268093 0x12455584210edd 0x26604183108093 0x156c070872b1651) (w 0x321c007834d059e 0xeb401a827d1972 0x2845648ccf09b6 0x20c4b38939013a))) (q (q (w 0x64402784f50622 0x1a4c5cd8011000a 0xcf4024876f00c6 0x3e55587951556) (w 0x31ca027caab0f29 0xa3c040409b8b66 0x1d3466784d10b36 0x30634985b30e72)) (q (w 0x163413e827f1775 0x17644b685051652 0x16cc3b784dd0092 0x1db404d80c10a92) (w 0x10d43b080e10d26 0x30655586211736 0x282064c62f0bc1 0xd345f383d104ea)))) (q (q (q (w 0x152418881f307ce 0x333c26883af0a5a 0x18c6518cd50322 0x2efa07ec33d0ede) (w 0x30425480fd0aba 0xcf45cd87390e5a 0x3c0248aab0022 0x3f607b8adc8183)) (q (w 0x41407fc36d1721 0xf9c2a485591652 0x1a4c21a8741078e 0x2c4c4fc807e8203) (w 0x11f419581230dda 0x333c1d78bc108ee 0x20f438c81910202 0x109c3b7805d1736))) (q (q (w 0x18840d280491526 0x13d4651801119aa 0x14007804f01fa 0x1fe55580c1067a) (w 0x45c05282750621 0x2c22052c05d01a6 0x1fc052816b009a 0x6443b784f500ba)) (q (w 0x2aac19e8049000a 0x30407e8011034a 0x1e52007c00f009e 0x3e0078aab08ca) (w 0x2ca413e802b0b19 0x328c1af834500f6 0x1a4c07085b3012a 0x119401986928057)))))) (q (q (q (q (q (w 0x3841ea8095034a 0x2aac00884a90c42 0x1b72027c48d001e 0x11ec23e852d0896) (w 0x20f439c87190e5a 0xf441d783e70a92 0x2c274853f199e 0x328c66a8123014e)) (q (w 0xc441af86328017 0x2c3419586210016 0x18c0b581730246 0x440c88453009e) (w 0x34400780491556 0x2aac19e8aab0ede 0x13e20583108017 0x303c0b9804d088d))) (q (q (w 0x1363b7833d0322 0x25407080330349 0x13424683d50952 0x44310800f0092) (w 0x13d402e84650d26 0x1dbc19e80050016 0x1d418840339556 0x1dbc002800b09ea)) (q (w 0x2e142b5404d9556 0x694011804b07ce 0x1d63b7833d00ba 0x1ee2a48ccb0135) (w 0xcf402e804b07cd 0xac188404b8ede 0x1d403d804b07aa 0x47c127800d01c2)))) (q (q (q (w 0x2740508035023a 0x174019804d05fe 0x188466a84f50d26 0x2c232833d0ede) (w 0x2aac00880050322 0x2aac3ca800f0092 0x332c2f84005805a 0x1eec30987c88017)) (q (w 0x36002846514c2 0x118a007c55d1645 0x90462e401190aa 0x15dc2bc81d90986) (w 0xae2de862b0b56 0x105426285e90aed 0xbcc17585d90056 0x337c4f387410ec2))) (q (q (w 0x1f2015c739086a 0x32d424340338842 0x12e5558cce8093 0x132a026c12112a1) (w 0x17633184590746 0x337a03ac06f0c59 0x37203dcc4113c6 0x16c435385ff0656)) (q (w 0x1f626589430e16 0x1fe00c801b06a9 0x10e02180451779 0x2a3204ec28f05c5) (w 0xd5c18840a5899e 0x3063f788d8814f 0x2382068c3331745 0xf405440d3864e))))) (q (q (q (q (w 0x3f633d8b868153 0x2e2080c4a70fc9 0x24ec526411789b2 0x24c40998655056a) (w 0x4763b287ce8233 0x18c44ec82df08ad 0x10c0c0411f9276 0x6c01e83f28087)) (q (w 0xc4c5c386e90746 0x235441e887b158e 0x330441588d70b1e 0x22d44118264827f) (w 0x6c1308b871882 0x115c5638313007a 0x21ec0a2c83d0dd2 0x18d434e80a8829b))) (q (q (w 0x2b1c18981470c8a 0x235c437883d086a 0x160402e40a99056 0x11c441588d711aa) (w 0xf44d183a5191e 0x6c56384570166 0xc4c41e86e908b2 0x22cc0a2845880bb)) (q (w 0x53e41e87ef0dd2 0x53c45b826111cd 0xe7c35686d2829f 0x310437483830746) (w 0x2b820acc83d170e 0x174a0aec40704ce 0x102428a816b8db2 0x2e1c62089d9092e)))) (q (q (q (w 0x2c6443d416d98d2 0x1484188418f829e 0x60402284508347 0x102464d842b00da) (w 0x3104076865b13b2 0x69e3f78c0918d2 0x6b60f5846f0cdd 0x1664147842f110d)) (q (w 0x24fc46a41b38b36 0x2da44e5818083b7 0x7c641e87190c6a 0x30b40fbc3671739) (w 0x76419782ba849f 0x60c076846f0c3e 0x1c2c353865b0c2e 0x1d7c30a812b025e))) (q (q (w 0x21cc4cf878f0822 0x34a132c86b1036 0x238a069c9d9023e 0x23843508c570e36) (w 0xc2c0778c8d01a6 0x177c4ac8a6281a7 0x3bc04e42758a0a 0x9fe0778260813b)) (q (w 0x254203dc26700f5 0x42440742ad81de 0x2052167c81313f2 0xb7e407889300b2) (w 0x3bc40d81a710d5 0x24020d3c0ef10e6 0x63a175c8b70c26 0x105462042f3834e))))))) (q (q (q (q (q (w 0xc9e30f87208617 0x63e0c781a705d5 0x69e147836b062d 0x26cc21a869d0431) (w 0x1d9c44b42198e72 0x21c2175c8e310fe 0x1d34463808502b2 0x2f4a042c03b0e72)) (q (w 0x65c3ec40098012 0x2b1c07788c310e2 0x190a19cc1270bf2 0x21bc3f188e105e2) (w 0x3bc17882b486a7 0x21cc336887c856b 0xccc2f6435790ea 0x23c41b1c8e906c3))) (q (q (w 0xdae41788e511d6 0xaa1b7c36111b5 0xccc1fb437d8a0e 0x1621c1c0e11126) (w 0x258432b43939126 0x17341a68bd4873f 0xf1613e8300874b 0x17e4433826510f9)) (q (w 0x3bc0a2876884cb 0xf1e19989d4828b 0x23fc3d343d18ffa 0x21e21e9c8951026) (w 0x206c433887706c2 0x1d0c0c343df90e6 0xfce5be888887cf 0x3d607780f510d5)))) (q (q (q (w 0xc4a1fcc5f70251 0x1044620440b933e 0x1126077878f088f 0x1c521e3c3c71029) (w 0x23ea22bc4d50b02 0x65c4374459949a 0xfb423d41978fb2 0x1e4c3f8445f8cae)) (q (w 0x124c14787d30fce 0x1a3c353845f162e 0xcc43a544719812 0x11c444388e10fc6) (w 0x84c1af824b032e 0x27cc31a86a70302 0x1ce441e8c090622 0x49c0ba833d0ada))) (q (q (w 0x65e0cb887088e3 0x124c21c8bc10fd5 0x117c36d8b17091e 0x604160824b0006) (w 0x1cb431a86a70b5a 0x3bc07580e513e6 0x2b1c39c883d1812 0x65c0938175067a)) (q (w 0xce406c80228873 0x37223bc127158e 0x23843f186a70662 0x11dc21c8c09110e) (w 0x11c40ba833d032e 0x1ec66344398dda 0x76c0998c1d112a 0x91c53f8c1288e3))))) (q (q (w 0x155c05c8c430952 0x222c090886688ef 0x23ec090887c890b 0x138420988f48933) (w 0x9cc09084b58e6e 0x20f431a82c1003e 0x1e4a262c5ad158e 0x23bc43884ff851e)) (q (w 0x16b426288e51112 0x179c238821308ee 0x18d439c872d0ada 0x302434786a7107a) (w 0x262c43906be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8701401337294232373236341236031513),(1,1805962143481282566),(2,1761313),(4,571996610354788217590283305126),(5,68727262249020),(6,75264487676553228506832920),(7,1139547610694778994),(8,968387732626915470),(10,247603725516224686323537100806),(15,12214755382),(17,1058472920454709362),(18,986406528108871734),(19,114363102060679),(20,8117553798961654112403),(21,2535600816101957642313830513262625),(22,187),(23,13826056343),(24,132505044115601),(25,127007485730951),(27,14698537099),(29,14362787926),(33,86442144147048117584379915),(36,12618563858742213533718),(37,15704342561),(38,2028481148238765653707132259008543),(39,6641625090540633333793),(40,76171477274726773384159287),(41,792357796619918102712984354848),(42,1728663),(43,111829881547431942942285874),(44,4612194978517769216032),(46,76170370253855136965451798),(47,62126165319697),(48,5131994377749018893908951772061841),(53,71032915207917369683574843),(57,4243016879569996300310),(58,123615579906890551015989263),(59,450647957179610338971116322833),(60,131955221250102),(61,8891875632412988153888),(62,626464155263030182689355784224),(63,517972787932028935),(64,442401),(66,4422095186943246298197933257130015),(67,8670960626971927199878),(68,117269973917168241633230882),(70,1058466323049865370),(71,1121528813870399654),(73,4612231017208245321760),(74,1040453024387555530),(76,13892722831),(77,14020088512500852424763),(78,93695994163116321102151711),(79,1693419988130259017),(82,1612416774937829446),(83,136904701427881),(84,539796868861433805451900952598),(87,409868250168680467),(91,75264487757631765561573488),(92,139104396075234),(93,299615343193583919777550975007),(94,7748177509188844838934),(95,1612415116274950179),(96,8486484108109022879766),(97,1139547605325471858),(98,103371644007166290231484498),(99,950361788171845811),(100,30226244867657875998441506),(101,4649870087176035086122671622458606651657240582),(102,1414190210337841178),(103,1450151),(104,562982392705581081),(105,41210956511944584929612326592980451359),(106,1058470171944542343),(107,5111617867775685849833352601395231),(109,1135043460169924701),(110,1441218405239021600),(112,138549069316129),(113,435807790716356108556700885127),(121,212942008510136900825406062598),(122,4766908536861892264854642502131735),(124,8855148803290573307934),(125,1441220604195110944),(126,1139477232688234528),(127,111225640025577860217905185),(128,1139532216457232412),(129,69823804979453883109982376),(130,66528037625912),(131,511825889608668849076150633836966855639094),(132,544997683828817952),(133,139104395567159),(134,132505044336782),(136,990912328974868594),(137,39880612835046621321395870992745816074),(138,1058466873409667279),(139,1139543212648358002),(140,20106885871129541728826450433118822422),(141,47834259308566),(142,9297843613625395445784),(143,15532703508846111809558),(144,2028481148238765635681188743208983),(147,981886983817388059),(148,93702598165047054264844328),(154,4746623651378161915600247674503200),(157,222846737750257574251306500102),(158,12214255646),(159,65894352893422625760731158),(161,542278794823679445675146977338),(162,7600495455364637261855),(163,981868287690743863),(165,126459072700619),(166,7600495455363093749782),(167,8486430063260535611414),(168,14026547232),(169,1080984320984899696),(170,990912328974418034),(171,66499000662538279307149450),(172,284757040333823350210137014304),(173,1139547609687883890),(174,1121528813869211697),(176,37782879903088132489469969),(177,517946946456313882),(178,7627032830268672713277070407032911),(179,12415533088),(180,68723436617760),(181,186373932482632),(182,2535583481012140433783912953069600),(183,1058466323385000050),(184,121509928059022),(190,891425031574052344718489354278),(191,16926990787607296603275286),(192,1288047087694594062),(193,1288047087694561294),(194,1288046537603203086),(195,20771621603098540048358049804645171234),(196,65893320177534707198853134),(197,544997682620997665),(198,16980541628),(199,39881505337842624211369953143613030431),(201,15503515783),(203,981884784794320927),(204,4612203964823819771929),(205,71032915243979706371031154),(207,436899746691670033),(209,136905372598441),(210,995415378846400626),(211,94904919856627961284608033),(212,13651113095330338922551),(214,30829084315358019092299782),(215,1085496718316494962),(217,916141522391061676920597569591),(218,62870636635070971071570060),(219,626472923849592661209804882034),(220,103366958025214777568649291),(222,9335174030111171895410),(223,9298140911124588765262),(225,80273610948643),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,111234457600773039487164461),(235,8855419053355559501905),(236,14905419600110310195234),(237,981886979790856219),(238,14351832620417824284678),(239,132506923581613),(240,194621209362531),(244,1414163272303001611),(245,1324114368224616454),(246,247614305093061500953086279690),(247,1040418382992457758),(248,156547502900490542402913964823707813822470),(249,39216688545572549826014866463673000076),(250,626470202364374810015726174265),(251,777461105199692869254003482673),(252,16926990841650492131721238),(253,8596691698436079353873),(254,30226244867647978648715270),(255,118211392954503),(258,542281209981927381692559122446),(259,139103993348315),(261,68726725247035),(263,1612345298024603689),(265,10551893412126692425745),(266,1058466322915647630),(267,563003285842821152),(268,37783175091530654948974624),(269,8855477611153751400601),(270,594267439663483196602566565914),(271,72543444887774695153459226),(275,1751932143837470730),(276,1342130966025822218),(278,131956093378672),(279,1062978719373975691),(280,1080944732324888602),(281,132506923425978),(282,409860003831472142),(283,4464634540573118095392),(289,1121525515335147634),(291,1139543211641249949),(292,132506923581620),(293,96723215992000490632904736),(294,517972787999858726),(295,6369444173131509922946491580030998),(296,1121528813870252205),(297,8043708259925788049435),(298,1139547609687761010),(300,71335294263840300300902575),(302,72846304045475188767637681),(304,3579060206900091281430),(306,337595669013095149313563947844282762919967),(313,14351814606019314769930),(314,70424393622564383637299238),(315,968358042658750560),(316,517973337956999210),(319,3579060206901634793503),(324,18136064266755552825303066),(330,11289668611578937106450),(331,2312442299146564760276648040136722),(332,34456525915544701768908806),(333,27506087995559712257204238),(334,1139543211574140983),(335,421969577030705656456758333513648002187274),(336,53330340937759),(337,1080950779504500769),(338,41377089679459058356112848935901716506),(339,9335043395481851289746),(340,921139219441970303187357696050),(341,4125806661722910743014263376384913609589063714),(342,3357699267022003896351),(344,9187564043223227007144),(346,20106885878558996533999386332135415834),(347,8892168412026620747834),(348,8295815047059457006195102043095072),(349,960738189015586722443776229393),(351,4868357695575536308212293714706464),(352,10551947481160811274251),(354,12322888959833724805134),(355,139102986346675),(356,136904768463029),(358,139103053266977),(359,74962256073004389526405150),(360,33853944816827836330737698),(364,76473745654661374050680946),(367,623994323392500574508403654686),(370,56221839815635784063762582),(373,5801393134317497750423480742182943),(377,38219483505852614703060045079475650591),(378,9335174026812368273522),(379,4132561623151285133356),(383,127008023109774),(384,132506990280849),(385,1040453024588947570),(388,7674638256168789745799),(389,62128917127200),(392,174),(393,17594266599438),(394,71952335094390630085134960507564015639),(396,5050914268421442780324224185925663),(397,626470506330044367624853905523),(398,37783175023969513712836634),(399,3578934090167539179542),(400,53330005327897),(401,549957784193497929607120731413282958934050),(402,13208332681419567013961),(403,1625818158386462726),(404,1121528814205984976),(410,121502545084448),(411,14020088509751536082989),(412,65894353213230434427863071),(414,10604478497),(417,2515266397298923009767857142906908),(418,12214255649),(419,1121528814138736847),(420,8338914727845095194738),(421,16174686381),(424,117270416733627991049125920),(425,614084152658035067495995891743),(426,517972787932479526),(427,5030607089134385638533765771214880),(428,113647624244424871515144248),(429,13355924648407215857675),(430,5829855727215828008986),(432,2535598340524442599377111708090400),(433,38882454475049313725004206228493320224),(437,623994323982625257429601312800),(439,318540519436481881283697829144944443670560),(440,175925887434784),(441,7870515857365382719099762496520224),(442,175925618933792),(443,1040445325859471446),(444,2066251526631850197006),(445,62476170258213150600646983293805625378),(446,2535600816101920748825683094159393),(447,220458792943688),(449,623987672086680748717123051550),(453,1540278906618298375),(454,4026990624),(455,7261360160768999016161786257326152),(456,139104597410001),(457,5111707009734531442390931297533982),(459,8670956121173276352647),(462,7600743167640612773912),(463,72541378996576721530257438),(464,1035945575999725770),(466,9335137998011993661554),(468,96722920717973624549802014),(469,1040455773166362759),(472,15089945614031377539106),(475,963203790936997240536834424849),(476,1486246156383641610),(477,1486246157188947978),(482,132506990272657),(483,76171477040524195503800350),(485,2676403880956371528608055507274922307856105503),(486,32040223802813787805122575),(487,8855274924974552252467),(488,74960263824644430773878814),(489,5030498143158111526688189019537422),(495,4868357717036552249655011769237536),(496,130306826485875),(497,1121528813869981841),(498,114907086069852),(499,170161124192880507379894968313065742172194),(501,1139547609620996210),(505,837738256610492448),(506,18438295717155610491609113),(507,563012083009683516),(508,51509653890049997393332488773183012898),(509,1612398074918617126),(511,39881586497192807100286866479332458527),(514,127006882013353),(517,62266394973544268077195286),(518,4464548965583128289312),(521,901329760961728956335557140559),(533,284756435391235136135400341510),(536,856757880895007686586643243027),(538,413),(539,12470404365078758055954),(540,614091105789558046795372290079),(541,56831271426894235342286922207321514018),(542,120410953375858),(544,594281042256097556076757401712),(545,120410684416114),(546,13872496542763081728041),(547,53331615809553),(548,450653699208444753613661921303),(552,463918595677175822),(554,188022327492678),(555,34458297014635613919461382),(556,25234964581),(557,1540278906820018198),(558,9298239938639344394272),(559,856683827031219585549185794063),(560,13577366650333239713809),(563,4169401060403506970641),(567,1823976541990764550),(568,5030634334697869995929291779727387),(569,139104932561077),(571,9335137998015349252253),(572,1135039063197065312),(573,1558296054712582170),(574,1558295504352788506),(576,247605841542286926641138581510),(577,19109802622441665846501988808920391706),(578,30908242540735032247637469813748785175),(581,4612194978516896579613),(586,8670879544034477555811),(588,41209759565015185901315322481247248407),(590,544997683828809760),(591,102265050841121),(597,8855364983771751915550),(598,563013731606028348),(599,12987070831177098764368),(600,108202661326179745518772275),(601,29319845686869884500394006),(602,960750886905764951691325300815),(603,156546506101198065766588267816342144671770),(604,12765628834200420605963),(605,1058470170803470504),(606,3210048751038095417370),(607,10551947470165694996494),(608,307042983687595643459164323846),(610,2821381867769788547797136872111979451778334751),(611,123323420671525002857275424),(612,1585320401323032608),(613,193520556703776),(614,98416425255046),(617,194620672491619),(618,194621209395299),(619,986402131404865678),(620,129208120270962),(621,15705358563),(622,15436898419),(623,15705333875),(629,139104395567261),(631,1139539913509404845),(633,1121528263039909912),(634,711649014735487009),(636,164715609117155299606522977349097404751898),(637,41210936098281901279164774912171958298),(639,435612939698094220827694842564069046878224),(641,8080367511959551344662),(644,199018853261347),(645,1765467132310904838),(647,4464377808454443851798),(651,8523328116590299766815),(652,6936831699963000815044237310640134),(656,1121528812326477993),(657,68723436568618),(658,66524144861216),(664,914318695018381448),(666,71032915262005098922950770),(667,1121523315976298665),(668,1058470171138973835),(671,1058472916428152946),(672,1058470171138973869),(674,15772434602),(680,981870487184031777),(681,4746653355892999837050313785360439),(682,1639378441600868396),(688,9187537021625127215218),(691,16174653585),(695,1139547611097432272),(698,389298149470488493894053819065873750753298),(699,1657386792527921232),(701,1657386792527724592),(702,1657386792259289136),(703,1139547611096924190),(704,1841990940500246534),(705,1012721393541430119660534218762),(706,37480390175752495332655132),(712,36574286196934320937377824),(713,65894353213217240288542775),(718,3357573164031870754841),(721,134705409581170),(722,594277112176858300195380060191),(723,134155586912370),(724,134155586650226),(726,1630431714076123171),(727,124258908258418),(732,9335137998015349260457),(736,21925134060230659347520825251581982248843505516550),(737,13724918087124272185396),(738,120960977592403),(739,136901681160278),(740,139104933027954),(741,136905640812658),(742,139104664068210),(745,213311967363144),(747,767579045237236939775961128998),(749,511804786775564539324151757568452537450530),(750,75262495148887067783847962),(751,206716307046456),(752,224307083640904),(753,1085494517749383337),(757,1058466873409716339),(758,2535598340524442599377111775199264),(759,1058472916629209118),(760,1711436585663037500),(761,94906506713487256041439262),(762,32040223802816536584192010),(764,14362820694),(771,8338874179505261527154),(772,32989308600346),(773,8670987648569691291822),(774,28723617905),(775,68725986557981),(776,8634004020802041372698),(777,62128917176352),(778,1585333595798110240),(779,1441218403963764753),(780,86446092128594904578514970),(781,63144820480378256494269480944506732578),(782,175925887369248),(783,1751918947952836614),(784,102265185058849),(785,1769933346462318598),(786,14942272545964605792262),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(790,15089702383366206349318),(791,15089887040847405711394),(792,3449143),(794,3514655),(795,3547451),(796,129206508986510),(799,23575307942155871548686342),(800,3481873),(803,4464634536726974890016),(805,3318043),(806,4132561623150076952620),(807,9297996736012726255648),(808,14942425704640249831496),(811,53332488618016),(812,136351656443961),(813,3547423),(814,14499591230488700059682),(815,2176968032515577339926),(816,14794739135668052885538),(817,15053106169082507141192),(818,1540278906819895327),(819,9297870661063897899023),(820,3186983),(822,307045703955184262902748815392),(824,30225285546889652440727562),(825,139104932561010),(827,2332739577330310856690096788619295),(828,277328793864097631546246447120),(830,3186995),(833,3350835),(834,1139547607540146290),(835,3383607),(837,436899193714614294),(839,3547447),(840,8855274911783164182555),(841,136350046027809),(843,391843406298734618),(844,136122750940485778154724214206602305159174),(845,309521583996802982460778831906),(851,3547457),(852,50583642456090),(853,8523382168583599734931),(855,145657469609199642671983077534381105168402),(856,3219787),(857,113648177709826068980858976),(858,247611886318976968973818789919),(859,9335173996571838972018),(860,15053052125886106181711),(861,3252597),(862,3285347),(863,3285329),(864,2535600812172690388554471153336337),(865,8855491084563197567006),(867,1012672735531866478068896120864),(868,10551929453568162258970),(869,3189129079498501617188107814150684140422447110),(870,3514703),(871,309515236545922659105659748386),(874,3285353),(880,1121528813870309583),(881,279804675603064518161664852000),(882,4612231017210795745367),(883,72543186917134474973069424),(884,3514711),(885,270248416054075421),(886,183),(887,33801217365467661710479232388333880489371964375074),(888,1010267275345448851108805279782),(889,2765540156435704230316998277153102879875784759),(890,1693419988130340967),(894,8892118866382130257953),(899,277330306866190676790396420130),(900,1035908187906162790),(902,1540278906014588959),(903,1080944184179867760),(907,8707845090874372104222),(908,3514715),(909,96723400707168341942788128),(910,270246216292581401),(911,369),(913,1855545175393820704),(914,1116972981198831736),(918,3416427),(919,62129386946608),(920,14362001441),(921,16926990841650492131721241),(922,32438948806682),(924,416),(925,23575640055607891937320966),(927,1053922586415644778),(929,20771621605576233810990787261303758882),(930,563012083009585200),(931,1441220604195176496),(932,1072108970797892674968132771862),(933,36574249064727902658232346),(934,3416435),(935,371),(939,583966414772609378673503750622413647503383),(941,68725986754589),(943,436892596644823057),(945,32040223802813787805122570),(946,68725987041312),(947,86441553801713007995387935),(948,47833453879327),(949,1058470171944599667),(951,10604380193),(952,1044962122311327951),(953,1855549573440340000),(954,8670987639222433071242),(955,193520556703775),(956,12765561280205473407007),(957,11437373169657520209951),(959,139104395632797),(960,136351656902713),(962,8855139796093801996316),(963,1085494517749325969),(965,139103993299132),(966,1058472919582457970),(969,435612939698086789559169020407340656230416),(970,10604445729),(971,931042139757982528365619109949),(977,8670956121173276205203),(978,792375319070627035314632597536),(984,111829918476942290041921591),(985,10200817688),(986,120407060594827),(988,2535548817784198423388617124937762),(990,130306826494066),(997,1179681),(1002,3948067152569081397327),(1003,118211392684167),(1008,9298276025712023183453),(1015,56630687948822),(1019,1441182120080048145),(1020,8855364996965891448886),(1025,1053968764360220768),(1030,7505070978810781734718419558088734),(1032,70730646661362233630933022),(1038,819735405792378934),(1040,837749804301860922),(1043,26296202859679909463449626),(1046,981883686357368922),(1048,1017933926738837618),(1050,63228495937586),(1054,428),(1055,916146359274931756155043266610),(1056,1139547061341700304),(1058,32989308665882),(1060,1135006073687965820),(1064,129204025663563),(1065,193520556802080),(1067,9187527987483609186358),(1068,1441220608355901472),(1069,14020966716625668972576),(1070,4665484102188652763256395961466894),(1072,503678055741790088286143465109240276279323),(1074,139104395591825),(1090,68722698223645),(1097,1135026963468754974),(1108,936862535235526801),(1111,16926990841650492131688462),(1118,188030649032774),(1121,8043744286519219970071),(1122,62128917274653),(1124,1558357077675171922),(1125,30790016974870),(1127,33853944816827836666282018),(1129,9335174021863693795442),(1135,4026990640),(1142,122105197404644304371384354),(1160,986406529787093127),(1164,94909974516707936260407322),(1166,1139539913039593587),(1167,12322934001327489499206),(1168,517946396499173398),(1169,196819561537571),(1170,4612231017211802509372),(1173,563013732679901244),(1174,1117019159009239136),(1175,1585329197751205905),(1176,10551947470165694996502),(1177,708176663915671796788658708502),(1178,139103993290962),(1179,113813010653326),(1180,113813010899089),(1181,3449209),(1186,63779392733266),(1187,12765709902292852490266),(1188,8486484160886587252763),(1189,8855274878243026100282),(1190,563012079787958289),(1192,409860003831472150),(1193,68727597850680),(1194,10551803340134145040406),(1195,1040445326933483655),(1197,1058472370632253521),(1199,3383611),(1201,72539681625892216029675560),(1202,8121122872),(1203,129206509232273),(1206,66528239034471),(1208,1117024664487215302),(1211,517946396431958042),(1212,86441775180671684450902047),(1213,1080949679992578107),(1214,10551929453568162258958),(1215,10551974509357457203214),(1216,13893157006),(1219,130300517253179),(1221,1396182408629731366),(1222,139103993192618),(1223,14020088512500382261301),(1225,616566985867709923647262515232),(1226,13208413748962376736809),(1228,37782510797050629058805791),(1229,1139543212648366288),(1230,6368939089060312379133258705018920),(1231,7600878292668978028559),(1232,136901412724822),(1233,3514721),(1236,1540340481685938263),(1237,995415924709228640),(1238,3383643),(1239,235851083202582),(1241,3416379),(1245,199018785882147),(1246,1134987379708313724),(1247,80273610948704),(1248,1040449725382910154),(1251,139102919450778),(1252,1139547610761887925),(1254,120960977551507),(1255,1044962122311000233),(1256,1116992772810154000),(1257,37783174879837282938126358),(1259,9150512881256066441231),(1263,9335038905074752634913),(1266,3579060207452397240342),(1267,3416445),(1269,1139547610090455154),(1270,1139531116610969715),(1272,960749673774033640112840310822),(1273,3416411),(1274,1139543212715114672),(1275,104576695564622343550132250),(1276,1116992773749678110),(1277,4612231017208178212896),(1278,4026925088),(1279,1085494517078286505),(1281,138550948626493),(1282,563016481593065532),(1284,13208413754460270542886),(1285,563012083009732650),(1286,8633787858466026315806),(1287,1139547610090717298),(1288,1139547061341610099),(1289,17044175241230),(1290,132505111175335),(1292,8486340030308973068315),(1293,3481969),(1294,138553096110173),(1295,66526963695648),(1296,252569993078367505851036745734),(1297,120410080493651),(1298,3449203),(1299,1441220604195176480),(1301,14698561690),(1302,1121516168411824152),(1303,3039543),(1304,968387732895285383),(1305,28723388447),(1307,113812741693455),(1308,9298140884736309698590),(1310,12987052816778052313120),(1312,28455182449),(1313,990912328907702387),(1314,9298275992726473170974),(1316,8486466158039661658246),(1321,14020088512500852293692),(1323,1585335794821455904),(1324,129207784136843),(1325,1058466322848465038),(1326,76167713706561583562072155),(1328,118209714585657),(1329,11437499272096421175334),(1331,1139531660124422176),(1332,1139544862318485724),(1335,1121514518540304408),(1337,139102919475402),(1340,1040455773166624934),(1341,13577312604388730871887),(1342,3481963),(1343,139104060407989),(1344,11585073225236054728730),(1345,13355960682153647882282),(1347,1121525514999603314),(1351,14020088508102268911676),(1352,932325396946477086),(1354,7018293135022669957784852675117087),(1355,62128917282895),(1356,3449191),(1358,139104395690160),(1360,76472675437228434505547921),(1361,837768498281513018),(1365,159),(1366,810742502202261534),(1367,963870379506655255),(1369,11585118278274758623263),(1370,16175136944),(1371,1058466322915647686),(1373,1058473471284396146),(1374,139104597278893),(1376,810742502202146832),(1377,990912325082046578),(1379,17594266632214),(1382,139104395690141),(1384,1044962121035858055),(1385,563003285842837578),(1387,1585329197751197713),(1388,1058472370632261839),(1389,311),(1390,8486470661086043594866),(1391,13356005721448725102666),(1392,1121528813870252208),(1393,1414162721943052317),(1394,3579028655864109285398),(1396,75263971181234360897831026),(1397,8670987648570161225843),(1398,2176931990524217401358),(1399,16175136989),(1400,1139539913509036205),(1401,10551803340134145040398),(1402,1040449725517127830),(1403,3579082731498653351962),(1406,1035948325181456591),(1407,9297978721614216740896),(1408,8043618185727237677083),(1409,139103993348303),(1410,13577312604388663763017),(1411,1585329197751590944),(1413,277330306866150144393750085666),(1414,1040449725315375251),(1418,120410080518298),(1419,981886983817895994),(1420,8486430102296889712670),(1421,103371201177208933120139334),(1424,1139543212648366256),(1425,1139547610761887858),(1427,2213825479221526577166),(1428,131951999451169),(1429,136905372786864),(1431,8892123365033888587912),(1432,819742001720664094),(1433,15052975560844552863772),(1434,1139539913106604205),(1436,1085497266528444559),(1437,990912328974811250),(1438,15089999657227509891106),(1441,6641625099887354978334),(1442,481935743771099215),(1445,100949475365906288218857546),(1446,8634112154473641828406),(1448,1058466322915647623),(1449,1693419987324903479),(1451,96723363565939879458504734),(1452,215419400557778545337688121373),(1455,1062978719843696715),(1458,1058466873409249419),(1459,13208413754460270772294),(1460,12765664862997775466522),(1463,1044962122311319758),(1464,1139543207480066078),(1465,1040455772629491847),(1466,1044962120432017577),(1467,132506923630737),(1468,109416679050727388246532170),(1469,16174686377),(1470,68723436552224),(1472,193528878342176),(1473,1139544861982433437),(1474,16174686353),(1475,6510313504),(1476,37783175028475312430604314),(1477,1121528813870358736),(1479,120410415964302),(1481,1117005969499996217),(1483,9150404814659709632569),(1484,14831853600),(1485,126454441230369),(1487,8892141388778314014750),(1488,1058466322848104590),(1489,32989040082969),(1490,1139543212648267957),(1492,8043600154838469697559),(1493,9298276035065322029170),(1494,1121530463137374361),(1497,1139514620849135674),(1499,132506923581647),(1500,9187564043226314358990),(1502,58830449360938),(1504,104576031409769848825667615),(1506,2312442301262406305528384630046738),(1515,8671005660219421368459),(1516,65893320177534713776046112),(1517,132506923434160),(1519,1139544860908757149),(1521,113652751979878864227467348),(1522,1040451924875935951),(1525,139104597450972),(1527,111829881506892948957519927),(1531,9298140900129472200736),(1534,1139547610493157490),(1536,132506923581659),(1537,132506722107533),(1539,37782289436121743336136726),(1540,432),(1541,129207784677578),(1542,1441184869798633497),(1544,8338910223695174844530),(1545,124806650757288),(1546,98967590600871),(1547,30225396254380090508771338),(1549,120410952908914),(1550,1116994974383554617),(1552,15906595026),(1554,124255217016946),(1555,12765628834200420999194),(1557,129202415288454),(1558,11437499272096421175318),(1559,1117024661197946937),(1560,927840490828922958),(1561,927827290380279867),(1563,8043744285425212391538),(1564,981897975645864011),(1565,1121528814205984971),(1566,1441184320109928477),(1567,98967590600800),(1568,6510215200),(1569,9335137998015349252265),(1570,1117024662808625184),(1571,1139531664151781490),(1572,62126433763345),(1573,11437373169657520111647),(1574,9335137995815252361330),(1575,32438814482449),(1576,1819518574713471015),(1577,106390084321065885076029457),(1578,1139547611097522384),(1579,11806479223651947700256),(1580,792356586586802898517040226336),(1581,792729752825061391),(1582,1711436585126035516),(1586,10552181678238582693913),(1588,420),(1591,8670956117324985655441),(1592,132506923524266),(1594,1878069771338743868),(1595,708177872841491411418101317646),(1596,1058466873409659027),(1597,792729752825872427),(1598,792729751214448679),(1602,1121530463808970936),(1604,108203325485551235583762470),(1607,9298140900131283918875),(1609,9150666051479267893455),(1610,8892371093253386789040),(1612,1058470171944542355),(1613,1540287703248683087),(1614,55616380669045303061651592),(1615,626446022704158281875865084041),(1616,86871888371745),(1617,113260301500449),(1618,1139531116342124698),(1619,8486322015906839584791),(1620,123616354679162591376637986),(1621,9335169515515353694236),(1622,203417369329699),(1623,1139547061341700303),(1624,132505044336838),(1625,2454448890835900699883448677187600),(1626,188030649032726),(1627,7600896290027943182368),(1629,542265495569847111220554637345),(1630,109412029908202684592807978),(1631,120960977617035),(1632,63228026216470),(1633,1040449725517127703),(1634,1080977172749303840),(1635,3758489632),(1636,11437526317883373985814),(1639,128653464518689),(1640,8855419042361449373723),(1642,119857371365409),(1643,13651153631026661310514),(1647,8121024568),(1651,10551893411576601034759),(1652,11806753960276076724272),(1653,8634112156672665083962),(1654,1139543212648366268),(1655,563016480385097808),(1658,12683968544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331c51e833f0bb5 0x225406e85b310b2 0x2c04647881f183a 0x20f44d181db0266) (w 0x10d43b08c090d4e 0x12443ab887e8a03 0x604563845f01b6 0x23c228ac83d0c6a)) (q (w 0x23bc293c87118ae 0x140428ac5151112 0x27cc2b684e9098a 0xd7c60486a70e72) (w 0x374120837a898b 0x21bc35a82f1147a 0x235c46a888711c2 0x13a41af84c51056))) (q (q (w 0x1a9c41e89a30ada 0x131621a87611812 0x26c37280cd05ed 0x2f04667847701c2) (w 0x1884349842f0266 0x1314002873119aa 0x26cc21c856d09d2 0x5d439c89e713e6)) (q (w 0x27dc44740cd8622 0x121444442f79112 0xebc057861e88ef 0xb0443988770ba6) (w 0x12d2262c83d0c6a 0x28f4262804d04e6 0x268c22f8499091e 0x1bc56382c10b5a)))) (q (q (q (w 0x117e41e86350302 0x21c406e832b1599 0x2b1c23b845f11de 0x10e42b6835f08e2) (w 0x302435389f30bce 0x45c39c872d0b5a 0x11c224cc311019a 0x27cc1af851506be)) (q (w 0x126460486a70e72 0x2de44e744998622 0xebc28e82810622 0x311c1238ccf186e) (w 0x1dbc00282cd022e 0x45e0ba87390e5a 0xfb64a383ed19dd 0xccc46f850b05c1))) (q (q (w 0xfb441786590c46 0x3bc5098ce700da 0x30243478133068a 0x18d439c89f30862) (w 0x5d4349883d0dd2 0xd7c1f6c0050e62 0x8842a244b589d2 0xc42280c609098b)) (q (w 0x188408b80e1096a 0x33421c81750932 0x1494178807a819b 0x2384376886f00f7) (w 0x33446a817519aa 0x246c1998a80819b 0x21cc2fa411790fa 0x99c1958a9c8873))))) (q (q (q (q (w 0xd7c433852501ba 0x12d6199874a8933 0x36407780230bf1 0x145603282fe8a17) (w 0x156e45f871b10d5 0xc6e18d83d50129 0x334274855b010a 0x156e3768c090d4e)) (q (w 0xcbc10082250d31 0x14944bb8a6301d6 0x2e4c4a882350e96 0x94c45f88b910d6) (w 0x5d445a88231106 0x32522b5cc090d1e 0x21412ec25d083e 0x156c2b584df09d2))) (q (q (w 0x23022adc0cd0dda 0x220c45f886b18ae 0x30744a988968af3 0x145411a458d912a) (w 0x15e4042858d0b1f 0x156c3768c090d4e 0x23b22adc0cd09d2 0x11bc15d8617065e)) (q (w 0x311c60945998c3e 0x31342fc45a1848e 0xe3432f832b01de 0x156c376886b1726) (w 0x2dd22d5c0cd1106 0x311c55145d18a3a 0x109c66145d9848e 0x2c5c3ed8af70d16)))) (q (q (q (w 0x22242e885d9024e 0x29fa2e8c303072a 0x42c12e8c130ac6 0x17441b2886713fe) (w 0x156c0ba83950606 0xacc14c425d8b56 0x2b1c465806700d2 0x1f2159c38d0626)) (q (w 0x9ec2c58889080e 0x225425485d90a3a 0x219c60e859310ce 0x5d412e86ed06ca) (w 0x97c64a407d8ab6 0x9761ca841f0806 0xd9412e84a90671 0x97e2d586ed02ea))) (q (q (w 0xc0e20185631671 0x313a2c9c27b0bc5 0x1e3c3ec858904ce 0x1f409984bd0ac6) (w 0xe0412e85f90062 0x5d437683650606 0x91c61b407d8b56 0x97c2c9807d0efe)) (q (w 0x1bb40ba836504ba 0x16ac20f855b0b56 0x1bb45c9838c80fb 0x33444188c10666) (w 0x295c444425f80fa 0x32c41eb85868607 0x177c1338505083e 0x1c0c353893b06ea)))))) (q (q (q (q (q (w 0x30744448a570e16 0x1de225ec895112e 0x27cc07b827714ba 0x12fc213865315ea) (w 0xeb4032808b0536 0x2704201846b0782 0xe5425e841f072a 0x3de376825f00fa)) (q (w 0x1dec5a9820d0c51 0x1a3c49d833f06ea 0x103409685bf0d4e 0x13e4323870b0e06) (w 0x17e444483030922 0x307444a881f1116 0x1f42ad889710ce 0xad443f425f8dda))) (q (q (w 0x9de48d88fd11e2 0x21c214dc76511dd 0x3bc60342b58eca 0x9dc14d82b505e2) (w 0x1bb42fc807d0266 0xd942ad80f704be 0x34a03ec6ed02ea 0x221c06688b10636)) (q (w 0x34e03e86ed10de 0x29e43b881e304e9 0x18541d3837a81ef 0xbc441588d516a6) (w 0x3741ba832f11c2 0x1a1c4d1869d0ec2 0x3dc2fc877b0d1a 0x15b427480d309be)))) (q (q (q (w 0x238417880cd1162 0x221c376886f051e 0x27ec47140d380fa 0x21bc178888701a6) (w 0x34e03e88e10dda 0xe0420389e511a9 0x20b44ff827b0bc6 0x230c1a984a9188e)) (q (w 0x42c1b2825d0bf2 0x221c06688b102ea 0x34c03e86ed10de 0x34c0b488e281a7) (w 0x2384376886f05e2 0x328a03ec07d110e 0xc418840d382ea 0x1dbc06680d302d3))) (q (q (w 0x287a03ec07d02ea 0x22544448891081e 0x16446040cd9106 0x189a069c8bb037e) (w 0xfc13781bf84e6 0x8d44a8832f065a 0xa3c42287350d6a 0x23ec421887d1226)) (q (w 0x23dc026425d8266 0x184c03e88791076 0x9d65c9810884bf 0x331412f88bb117e) (w 0x1a6212fc07d0dda 0x8d4292806d04de 0x1d2c0fc832f01d6 0x239447788eb051e))))) (q (q (q (q (w 0x22cc4388659105e 0x1f4662813304be 0x184c46a425f8dda 0x97c45888dd04ef) (w 0x10643b9425f80fa 0xf2c032823484f7 0x1f443c8891185e 0x222214dc6ed04be)) (q (w 0xc0e44a8c1d0212 0xfa427480850b1e 0x21614d86ed04be 0x237446a849d10dd) (w 0x1bb403e808511c2 0xd140778072810b 0x5d431081db0dda 0x21400281a10e62))) (q (q (w 0x1940778376810b 0x21e212fc23512a2 0x23ac376829b809a 0x23dc41d88911176) (w 0x222218dc07d11ba 0xcb404443538c26 0xe346638273065e 0x20bc472865910e2)) (q (w 0x8d44a8806d0c26 0x22618d86ed06a6 0x22445f82751165 0x22c2044c31b0dda) (w 0x22618d808904ee 0x224213bc08305fd 0x1bb403e83038606 0x30bc28581188637)))) (q (q (q (w 0x1f448988eb10f2 0xd4e18d80850dda 0x1bb443e850b12a1 0x327a1bbc31b010a) (w 0x21fc4e88c9d0376 0x1d940cb827b01b2 0xbc4173843512a2 0x207429f86590f02)) (q (w 0xd4c18d86ed05e2 0x22429c8b7306ee 0x21c20cbc08509b2 0x24ec1ac437b8212) (w 0x78c32a82851576 0x142c0bf8767104e 0x17e409984d906f6 0x5fc0cb831082ff))) (q (q (w 0xc6c1a983771926 0x224042807d09b2 0x22c220417f8dda 0xe5408c898101b2) (w 0xc4443c88eb1226 0x46427d85f88233 0x21403e88eb185e 0xc6c09986ed0112)) (q (w 0x65e12f887c8233 0x39c2f08ca90d5d 0x31044a8848f082a 0x21cc40d8877170e) (w 0xbc432c82f905f6 0xab41bd425f8266 0x65c2c785f904be 0x5fc37680890232))))))) (q (q (q (q (q (q (w 0x22c37341198636 0x230c13b879882ff 0xbc432f805f0622 0x221c47088dd10de) (w 0x1f404486ed0232 0x78c003853480fb 0x1a3c1428c4b1822 0x136432c8c091196)) (q (w 0x1cc41a280ef010a 0x1282003c07d000a 0x1b42c0844b0df6 0x284c6738bc107da) (w 0x20bc66786110862 0x57c651862103b6 0x1cc41a280ef067a 0x1c643748c090cb6))) (q (q (w 0x2260028175107a 0x22208cc26718f5 0x684376800709d2 0x1f40ba8cd500fa) (w 0x284c0328638800f 0x5d43b781db01de 0x1bb41a280070342 0x22603e80050e62)) (q (w 0x109c5de84cf0b5d 0x18fc25c8225076a 0x312c00c883d0e32 0x232c3478285051a) (w 0x19646678a131812 0x188466a81db105e 0x3bc0ce81a102ea 0x2240028731068a)))) (q (q (q (w 0x1f400383e90dda 0x12342644007810a 0x1a9455189a3174a 0xc4438d8c43053a) (w 0x22243c884110b1a 0x1c441889510ce 0x2844003407d8dda 0x18ec11e805a810b)) (q (w 0x19041398317012e 0x1a74351812f12be 0xccc07d83d3164e 0x246c147841115da) (w 0x210c43e87a713ae 0x149443f405b82ea 0x16e02d808996fa 0x16e02d8089117d))) (q (q (w 0x18d404bc273076d 0x7dc17486950c4e 0x19d20cbc26d04d2 0x3ac114c22908de) (w 0x4ac0cb89d31332 0xa3c13483d3025e 0x21f43d389d71236 0x65e0ba88fb1086)) (q (w 0x19bc1918a2f0251 0x11bc097875e8253 0x22bc07280eb0252 0xa3c178826904da) (w 0x21fc42388fd0f52 0x1bb400f423d89d2 0x97c178809284bf 0x16c0cb823d0666))))) (q (q (q (q (w 0x14a4376807d010a 0x12d40bd89d28127 0x24c4cf866705e2 0x21402d819702ea) (w 0x16e29486ed00fa 0x22d443582191181 0x1f4376852900b6 0x19644fd405b810a)) (q (w 0x16c049c8ef11e2 0x16e376807d010a 0x2e9415b85b91545 0x219c2c6829d0946) (w 0x1f602d86ed000e 0x246c47d85290431 0x28f4083408590fa 0x279c49d89a314a6))) (q (q (w 0x41e34f86a10d4a 0x82433c82450015 0x41c42c80fb144e 0x206c43f83330b66) (w 0x2c52005c4e910e6 0x316c48c41078786 0x1fcc083812306f2 0x257c4c58ae303c6)) (q (w 0xa3c1ba869d0d0e 0x2b6c531419785e2 0xcbc19686790402 0x211c17880910ada) (w 0x11bc094423d91fa 0xc5c00e82010472 0x1a1c4af898b185a 0x4ac11e80dd0d3a)))) (q (q (q (w 0xa3c29484e9025e 0x4a647e884705e2 0x60448c806d0451 0x1a3434486351366) (w 0x3ac33c820114c6 0x7e4197832d01ca 0x23f40cb81290e96 0x2442b68529108e)) (q (w 0xbc4147831104fa 0x21400582f113f6 0x16c048807d1422 0x2e003856d0dda) (w 0x2c5c989fb1181 0x1bb403e8a11010a 0x1f45088093000e 0x334005c0070dda))) (q (q (w 0xaac196838c80b7 0x9bc31b874d03ee 0x1ad4604873904d6 0x210c43e8913051e) (w 0x134c41a407d91f6 0x1c3c009862d0e2a 0x32942538b65084e 0x14a40ba81230d22)) (q (w 0x1e2a042c22d1076 0x1d2c195897b094e 0x1c1e78879010a 0x13a429485e700fa) (w 0x16c00586ed0c26 0xc441af827480fb 0x2c03e88bb117e 0x21f410c891a80fb)))))) (q (q (q (q (q (w 0x27ec48a408591f6 0x184c2948085185e 0x1f402d800b0dda 0xd7c10c886a8123) (w 0x24445a88c10622 0x1f602d852900fa 0xcbc196826f07f1 0xa3c06e86b50123)) (q (w 0x1a3c37688710cb2 0x22cc21a8c090d3a 0x23ac41788e511de 0x13a4005805b00fa) (w 0x16e60e80ba8017 0x207c274856d0dda 0x224203ec889112a 0x1f6444807d0c26))) (q (q (w 0x2c049c1af000d 0x33607a82608177 0x9bc036806f0d31 0x4a635a831304d6) (w 0x1bb41a480cd0bf1 0x33600584d9000e 0x1bb4438850b0251 0x20bc47280bb11d6)) (q (w 0x1f6005807d019a 0x22ec376849d10d5 0x1f445f88b30126 0x12943f8400b8016) (w 0x2542fc80ef063e 0xa3c1888957010e 0xf2444a887d11de 0x24e077811e80fb)))) (q (q (q (w 0x45405dc407143d 0x26ac3f240cd9732 0x17e40778b5913a6 0xc444ab8087012a) (w 0x22244388659051e 0xf24376807d019a 0x23203ec0070016 0x2dcc0e784430a7e)) (q (w 0x1f426c878d0c16 0x1c00583c9006e 0x1f6077850e8017 0xd7c26c83c30ee9) (w 0x336252833c812b 0xd1432c80ef1241 0x1431087310dda 0x2c08fc1750342))) (q (q (w 0x38423f806a832f 0xcf424684a71756 0x46c1c0897080d7 0x25407a819b084e) (w 0x1ac5b28ac3035e 0xcf43108731000e 0x1364005800502ea 0x1294043406b832e)) (q (w 0x1ac1e4860b12ae 0x5d419e819709b2 0x23ba005c00b000e 0x149a035c87d04fe) (w 0x1bfc2bc806b10a6 0x2b8a04ac4350d3a 0x225443e87f1051e 0x88c22386788237))))) (q (q (q (q (w 0x289c291820905d2 0x23bc48d828f0d6a 0x23ec421889510fa 0x1a7402985790ada) (w 0x65e376800b086a 0x21fc42388fd09fd 0x21cc40d8cb28337 0x315c5138859066e)) (q (w 0x1a74223819b0b66 0x31a431884350eda 0x65c2c685270112 0x1c508857900a6) (w 0x1bb421a869d0ada 0x8041fc41978016 0x374531832f065a 0x21e461783cf0a4a))) (q (q (w 0x10d434e883b11ee 0x29ea0d7cc690c62 0x6ba0fcc4e309ca 0x24211ec4e90c26) (w 0x21ac1508375051e 0x8f445a88231726 0x31a431884350d3a 0x37211ec4e9035e)) (q (w 0x149414780918122 0x20bc47288710cb2 0x311466281af047a 0x10d4634869d0c62) (w 0x47c27481970dda 0x25540368272832f 0x6be2c285d315e6 0x2dcc06c86ab0e49)))) (q (q (q (w 0x14740f1810305c6 0x21f401b877114f2 0x8f611183168207 0x641768699065e) (w 0x1b244be877b025e 0x18dc08185f9013a 0x302414786350c62 0x1bb443e883d18d2)) (q (w 0x23ec4218895121a 0x40e00584df000e 0x337c12085b70e0d 0x310429280dd12ca) (w 0x207c4448867183a 0xbc407b426d89d2 0x24c00f40f7803e 0x31a426f80f70bf2))) (q (q (w 0x302435386ed04da 0x65c005856d0206 0x40e091850281ef 0x23bc43e80ef0d92) (w 0x2e3a136c83d0c6a 0x9ec3c782778132 0x31a40498879053b 0xa3c3bd4093886a)) (q (w 0x9b404988710cb2 0x31a431886ed0606 0x1c07b8c930bf2 0x47c0cb800b09be) (w 0xcc41448c3c8127 0x3de21a869d024a 0x129c2b181110b11 0xa240918c1a8223)))))))) (q (q (q (q (q (q (q (w 0x246c1998a27032f 0x99c21a869d0222 0x22fc47d88430d6a 0x17e2088c0f70fe2) (w 0x24c003811100d6 0x21f444a81750d26 0x1a4c62288bf0dda 0x27fc2d0406b82ea)) (q (w 0x552088c4a706ca 0x2e1c563848d0246 0x1c21e8af501b2 0x40e0818ac684db) (w 0x9b42fc82ab81de 0x1bb4035800710fa 0x24c0ba869311de 0x55437f8b8080d7))) (q (q (w 0x74c418426d886a 0x129c5618cbf03a2 0x16c44141d1887a 0x1bb403584e9103e) (w 0x1ef44fa405b8ada 0x149415082670656 0xe6c08842ad85e2 0x92088c34903a2)) (q (w 0x2c2c66f42ad855a 0x268c4608847147a 0x28cc1208333065a 0x9417880890542) (w 0xc6e0758182856f 0x15b427482ad056d 0x99413e8864855b 0x123453382f105f2)))) (q (q (q (w 0x1bb402d82ad170e 0x996003809300d6 0x206c17d862d0d5d 0xccc51388590cc6) (w 0x102407780e701da 0x14c22c826101ae 0x10d434e87610af2 0x1bb427480951882)) (q (w 0x256005806b0bf2 0x1c02d82ad04ca 0x15b4376806b0126 0x35e60d85f880b7) (w 0x1bb40ba805b06c9 0x17e408888f080b7 0xe3407787e50666 0x21c432c865f01ee))) (q (q (w 0x1c0ba805b1112 0xc0a02dc6ed0126 0x98602d81118dda 0xe6c08481d10439) (w 0x36460d84630246 0x94178843d0cbe 0x17e403e807883a3 0x24c003826103a2)) (q (w 0x74602d86ed00d6 0x42660e81091121 0x876012849d056d 0x87404a849d00f1) (w 0x1c27481d10212 0x16c376806b0126 0x11bc267835a812b 0x1cb419681d90692))))) (q (q (q (q (w 0x9bc07580e50bf2 0x1f439c838d04d6 0x196447586b50252 0x20bc47288b310e2) (w 0x16c04a88e91112 0x1ac049800b000e 0x164c61f405b8dda 0x13ac6238365084a)) (q (w 0x2563b7833d059a 0x16c429784cf0b51 0x19e411183370a9e 0x25407087470402) (w 0x2394417819d0ada 0x10d43b6869d0342 0xa1c14287390e5a 0x18c462580ef1196))) (q (q (w 0x1cc40ba862118d2 0x177a04ac345000a 0x339c03684810a26 0x1d84197830f1426) (w 0x232c41e8635086a 0x19a41c581ea8213 0x237c135826f0c4e 0x23ac084883d0dd2)) (q (w 0x18c41438c4b012a 0x239432c8c691196 0x6841a280ef105e 0x1cc43108ccf1946) (w 0x5d4376805b000a 0x1ac049800b09d2 0x25660e80fc80b7 0x3f2084c6ed00d6)))) (q (q (q (w 0x2e5a0e8c02505e2 0x18042ff85650b9a 0x1abc0ee82ba843b 0xbe42c9821d0656) (w 0x21dc3c7848d05f6 0x39c07684071036 0x1f442980fd08b2 0x7442fc81031882)) (q (w 0x10d434e86ff0ec2 0x2c1b281090062 0x1bb402d806b02ea 0x2f2084c0070126) (w 0x10f41788af501b2 0xc43c740bd804a 0x21fc04486c10622 0x116407788671036))) (q (q (w 0x2f42fc81031882 0x24c08484350ec2 0x1bb402d806b000e 0xcc456687d88063) (w 0x101c01341098656 0x48c5868ae503a6 0x1f42fc402781b2 0x1f64448871017a)) (q (w 0x1ac376805b0062 0x306a018c0070126 0xd2421e8af5004e 0x10d414e4027806e) (w 0x16c376803110f2 0x17e4155806b000e 0x24c376805b004e 0x1bb402d807d000e)))))) (q (q (q (q (q (w 0x9e003809300d6 0x3345618033137d 0x9c19e876f0342 0x1c049805b006e) (w 0x1d4563400782ea 0x3942c040278626 0x2222018c02701d6 0xce4438883152a)) (q (w 0x219a02dc61111a9 0x2c0422f406b8dda 0x1bb4437887110d6 0x1ce438c872d00d6) (w 0x1c26e80b9107a 0x1baa035c56d0bce 0x48c30440758662 0x1ae508806a80fb))) (q (q (w 0x1c049c4dd0171 0x1f8c3f3804c817b 0x25dc07b8c33038e 0x49c019824b1502) (w 0x1c6421a869d05a6 0xce6048637107a 0x265446582390685 0x11dc29280dd197a)) (q (w 0x223c60e888d19d6 0x222c40f8883112a 0x10d434e82d3110e 0x1ce43968c691532) (w 0xce019815f000e 0x20f438c813308bd 0x16d40d7819e824f 0x236441f8793147a)))) (q (q (q (w 0x49c41588d711c2 0x10d437f869d05a6 0x2894318883d0c6a 0x22c2093c28f18d2) (w 0x84c3c9419f8ad6 0x76c41788e511de 0xcc147819f024e 0x18d421a869d05a6)) (q (w 0x1cb46348631107a 0x2844019c0070e72 0x15b42f3806b017a 0x1c26e8bb680d7) (w 0x1bb404a40bd80d6 0x130204ac8951112 0x5c5de852d015e 0x1002093c951046a))) (q (q (w 0x1cb409383ad02a2 0x8d4268873900ca 0x1c4708905121a 0xeb408641af8ada) (w 0x1ce4032872d024e 0x200c46a88e9046a 0x2ec200410d8ada 0x1ce43968127075a)) (q (w 0x21dc5a6818900ca 0x4340d786ed10de 0x15b42f3800702ea 0x2ee04a80bd00d6) (w 0x194086cc7b0621 0x4cc11a812792ee 0x179c03d81ae83a3 0x25405d80bd00d6))))) (q (q (q (q (w 0x1a6430b863e80f7 0x39411182250d3a 0x25444bb843500fe 0x239447788e7046a) (w 0x23540ed88e9105e 0xfa400380bb00f6 0x1ae04a80bd00d6 0x48c0928cab0911)) (q (w 0x1ae508806a80f7 0x48c09288610fc9 0x2f603581108177 0x1e2088c6ed10f9) (w 0x6be035831106be 0x876470825d117d 0x33440ee81f90c4d 0x25da129c17504a6))) (q (q (w 0x804129818118b6 0xcbc0f181c5003a 0x262c133865f065a 0x87429282f101ba) (w 0x6bc169828f0622 0x10d43a0869d00d6 0x31a4318883d0c6a 0x8e43d28762835f)) (q (w 0x1acc4bb85250b6e 0xb04188835f10e2 0x76c47288ef1166 0x1a7403581af11aa) (w 0x20f431a84350ec2 0x6be0038c690c62 0x8a20f8c0e703e1 0x58c072803f065e)))) (q (q (q (w 0x5c376887d12ee 0x23844998133046a 0x20f431a81751086 0x165404f838e843b) (w 0x11f439a848f0b2e 0x1d84020803f0ef2 0x2a6441e8719086a 0x1ac41dc425398d2)) (q (w 0x18fc03880af0c7a 0x9ec00b81f104a6 0x21e4283823512a2 0x21cc40d886f1602) (w 0x1c6003843510ea 0x4cc0ee88d70c4d 0x7c4093818083e3 0x78c0e2801d0402))) (q (q (w 0x99c32f832d065e 0x149417880dd1316 0x8743768071051e 0x20f431a84350d3a) (w 0x761f48c690c62 0x16dc135826f0799 0x21c4359852512ee 0x23bc47582350dda)) (q (w 0x7446a81db11ca 0x1c21a8761035e 0x7605e852900d6 0x9cc0ee806d0301) (w 0x3ac1c6832d0c4e 0x4a40fb826b04de 0xc441af887d0d6a 0x225442188fb117e))))))) (q (q (q (q (q (q (w 0x18dc41e86351226 0xd7c43e40719812 0x1ec1108977017b 0x1c430583c90a8e) (w 0x1c629484dd112a 0x1ac03dccb71121 0x1e442038c6e824f 0x6be3a0827b0aee)) (q (w 0x6ba10ec27108cd 0xf2429e8549086a 0x223428381270c16 0x7403884dd1122) (w 0x44a093c00700d6 0xcbc0f28213025e 0x37432f8a630f26 0x21e461783cf0622))) (q (q (w 0x20ec47b89010dda 0x18d421a869d1176 0x1c6348631107a 0x3ac1968a20835f) (w 0x3744c5826b04de 0x21d414785250252 0x1a7445b88f31066 0x94e6348631086a)) (q (w 0xc441af861304e9 0x1ac00e8071035e 0x17e20d7c007024e 0x28c45398381117a) (w 0x54c0bf870f14b6 0x182a0bfc3c9006e 0x2e8212ec4dd06be 0x1e7c4bb80830246)))) (q (q (q (w 0x129c3c2426190ea 0x101c10a81150106 0x97413085070aee 0x88403a817f04f6) (w 0xf2429e85470a92 0x1d0437481af0c16 0x13740938435107a 0x1c035801d00e2)) (q (w 0x152435c8576824f 0x16d419586030762 0x37425385b10b6e 0x21c412586b30a4a) (w 0x20bc459831106be 0x1c4473850711ca 0x1a7403588eb003a 0x49c21a87610e82))) (q (q (w 0x129c08a417f800e 0x15dc03a84070fca 0x14f42a385490442 0x141c3a0817f0792) (w 0x222447388eb086a 0x1c26e8071024e 0x21e200ec01d00d6 0x7403585e70066)) (q (w 0x74376819f0c26 0x18fc3fb86988067 0x3944bb8223044a 0x21f4099823501d6) (w 0x210c470890d1266 0x10d434e817511f6 0x21e2038c83d0c6a 0x260203acc2f07fe))))) (q (q (q (q (w 0x2d9c1c0811580ca 0x5d443a8b4d0312 0x1c403a8c691532 0xcc1f486ed0606) (w 0x12740358007003a 0x1bb4181807100ea 0x1ac00e803307d2 0x187c21685d28067)) (q (w 0xd6c5e08385015e 0x20f438c88b31872 0x239441788e911aa 0x32241c08021022a) (w 0x239c4758b67046a 0x2354474888911de 0x31a454c80331006 0x1ac00e87390e5a))) (q (q (w 0xcbc0894033800e 0x197c1c6899506b6 0x2424617887909a2 0x31a454c88bb1202) (w 0x1c18887390e5a 0x9bc01080ca80e3 0x1cbc5b3835b04d6 0x2d346448a3d081e)) (q (w 0x1bfc43b886b10e6 0x141c491872d086a 0x94c24e8c691532 0x1bb46628c4500e2) (w 0x1c035801d0e72 0x129c2e2859e8043 0x21f408d84d1051e 0x31a45128905121a)))) (q (q (q (w 0x242038cc090c6e 0x21d4147852505e2 0x1a7448088f31066 0x1d66348631086a) (w 0x1dec04587d70bf1 0xf3c43c870f0622 0x31a43188153185e 0x22a4188408b806e)) (q (w 0x2d345b3838102a2 0x1d421a827b0f1e 0x12740038c691532 0x1bb418180710116) (w 0x1c035801d0042 0x46429940218066 0xfbc1f883110afa 0x19421a87411166))) (q (q (w 0x21c436485f880e3 0xc441af80110117 0x78c06c806500e2 0x24b456381810702) (w 0x23ac05d8b671912 0x23a444488ef11ce 0x1cb401980211006 0x1ce431a8a99144a)) (q (w 0x1ac00e883d18d2 0x1d94443401d800e 0x307422286c68043 0x16cc26386ed10ce) (w 0x225444b888d1106 0x1d8437f888b103e 0xce003801d086a 0x19e431381dd0425)))))) (q (q (q (q (q (w 0xcb419781e70402 0x211c14780dd1316 0x1ae483887f11fa 0x206c038c2fb119d) (w 0xccc51388590be2 0x22403585b318ae 0xcc3768579010a 0x10d43b6869d0ada)) (q (w 0x31a4318883d0c6a 0xce0038529003a 0x2164035c0710be1 0x16cc1998a2716fa) (w 0x222441788ef11e2 0x1a743b6803300e3 0x15b4294801d086a 0x1f840998b888067))) (q (q (w 0x2f2042c91b11c2 0xccc042860b0432 0x14a447d88951236 0x221c12e858c810b) (w 0x6fa048c8970eca 0xcb4197803f0f4a 0x22443f80dd1232 0x211c63b89510dda)) (q (w 0x5d44718c8f11fa 0x20f431a84350d3a 0x302431b8c690c62 0x91441582d0815f) (w 0x21642f884ad05f6 0x16cc1998b7d144e 0x10d43b6869d015e 0x2f60ee86268177)))) (q (q (q (w 0x185c134832d01d6 0x66c06e824f1232 0x26c47e884710fe 0x151c04485490442) (w 0x2ec1e4825d0a7a 0x14a426e80850122 0x18c421a876d0d3a 0x1c604863718d2)) (q (w 0x10d434e876d00e2 0xcc2b68529003a 0x22342d9896c8067 0x1c644a8891112e) (w 0x182c01b83971855 0x23040578c9915d6 0x137448d89150c26 0x864088408580e2))) (q (q (w 0x25b4617409191f6 0x16cc199838d00ea 0x1c404280910dda 0xcc294801d000e) (w 0x8dc1af887080eb 0x16cc28383330622 0x23bc47388eb11e2 0x1c01980751112)) (q (w 0x1b0420d4033803a 0x194426383510cae 0x1a04341867d0d7e 0xb4c2c640758cfe) (w 0x166c05a8075052a 0x1d845128859013e 0x31a42b686a71346 0x16cc41e8945086a))))) (q (q (q (q (w 0x223467580711812 0x222c40f8895112e 0x74436f843680e3 0x78c072844d0c5e) (w 0x167c2cd832d065e 0x265413388cb0ef6 0xa3c17880dd14c6 0x2894376887f0112)) (q (w 0x31a4353868f1532 0x211c4878c0909a2 0x1c4483891b11fa 0x1d6003801d0066) (w 0x216111854f0a5d 0x4bc31380970cf1 0xd7c43e811705d2 0x1cb410480850622))) (q (q (w 0x2df41c686350c6e 0x20f42688c090e72 0x23ec4218905121a 0x1c403a83330ada) (w 0x246003801d0066 0xe343b682f900d5 0x20dc199843516fa 0x206c04f80c880d7)) (q (w 0xbec19b887510e6 0x1db424b82f105f2 0x2e1c1c6806b0ec2 0x1bb42d98333086a) (w 0x1c42b680750122 0x1ae003801d0066 0x2454376849d10fd 0x2c1433140759236)))) (q (q (q (w 0x26e15c854b0123 0x24144868913151e 0x1db43a088fb1086 0x164448440af886a) (w 0x240404f8962816b 0x125c12280b5124a 0x16cc42c8b870be2 0x2df45138209015e)) (q (w 0x1d843b680750666 0x1c403584350d3a 0x1ae019801d000e 0xcdc104844b0191) (w 0xe345028859013e 0x251434e87610eda 0x16cc21a833316fa 0x239447788e711e2))) (q (q (w 0x200c4748889105e 0x1c00e803300d6 0xc342aa852e803b 0x18bc39e875d0552) (w 0x31a4512832d065e 0x88c122852e8067 0x834100824c80d7 0x13441c68cc70066)) (q (w 0x5c020846e80e3 0xc345638181177a 0x1d741548293061e 0xcb4197862f03b2) (w 0x31a4512883d0c6a 0x1d6376887e8083 0x2114056828b0d5d 0x99c086409f958e))))))))) (q (q (q (q (q (q (q (q (w 0x2d63368cd0815f 0x2d444386ed08e1 0x7444688951116 0x1e5c2ff40b5800e) (w 0x222205dc32b0c02 0x1bb458040b5816a 0x7c40f2898a8193 0x904196830f01d6)) (q (w 0x149417880dd0cbe 0x10d434e81331056 0x23640648c690c62 0x1c05a813311c2) (w 0x25604a8896816b 0xc441af866510f9 0x109c2fc883d0dd2 0x1fc42538ca502aa))) (q (q (w 0x32609281231236 0xc3c0aa817b10b9 0xbc406e84a70cbe 0x48c0ba88751432) (w 0x136a065c4350d3a 0x43601283490e36 0xcbc1c382bb0835 0x1b443138c9b08aa)) (q (w 0x121c40d81dd084e 0x3bc07682f905f6 0x140c07e8459091a 0x4342fc8c4110a6) (w 0x1a7409186ed0196 0x1ba421a87610dfe 0x1f92065c56d107a 0x3bc32f4111994a)))) (q (q (q (w 0x45632c88710227 0x10f42fc831106be 0x1c06581118222 0x32e0928123003a) (w 0x17e428180ef00e9 0x32c478812304da 0x7405a80950192 0xd7c1ab8c2e80eb)) (q (w 0x161422789650622 0x121c21384550746 0x1164281848d01de 0x9b42fc8c4110a6) (w 0x1d8437f812508da 0x32441e86e9086a 0x7405a8123012a 0x4940888075000e))) (q (q (w 0x7405a8123012a 0x23f433689068197 0x5ec3f74111922a 0x444478411788a2) (w 0x25406480750196 0x1d600e8007016a 0xc4204ac0ef01ad 0x10d434e88970932)) (q (w 0x1bb460e8104816b 0x223444a80b51122 0x155c1e240b5800e 0x22fc18889d708be) (w 0x238441e8719046a 0x246c37688ef0ada 0x1a62064c91b195e 0x1ad4036826f04d6))))) (q (q (q (q (w 0x1cd416b805e8197 0x263431c82210f4e 0x19c139831481af 0x4465638c0900be) (w 0x14c43928c25193d 0x7fc31f89370072 0x6ec45f80651086 0x136c08883110f4e)) (q (w 0x244c06588bf01ae 0x1fc43e685f90192 0x3bc07280eb00ca 0x8d407b859d0e5a) (w 0x1bb443e8739158e 0x23ec421891b11c2 0x2d403a801d000e 0xd941e2899e8193))) (q (q (w 0x35e0ba85570e36 0x21aa08cc2f114cd 0x4644378877184e 0x35c26d8607084e) (w 0x10d434e81a515ba 0x18d40c080d90e32 0x146206bcac7107a 0xe240368871147a)) (q (w 0x329c439881b10d6 0x35c2fc88c30d92 0x1ba421a86ff02ea 0x20f431a8181002e) (w 0x1c00e86ed158e 0x466033859881af 0x35a08dc4231081 0x237206bc007195e)))) (q (q (q (w 0x184c41d88f70536 0x22dc45a866c824b 0x239a092c1251176 0x1d843a088eb0176) (w 0x21c421a869d01ba 0x20f431a808b034a 0x7400386ed024a 0x1d405a80c901ae)) (q (w 0xe408c863e8117 0x21e4118870f01ca 0x5c1f4883b11ee 0xe40ff83108073) (w 0xf540dd81f28073 0x1f1419583d707b2 0x37421089370fd2 0x21d43cf80f701be))) (q (q (w 0x2ee21a869d02ea 0x2ec5b384e10cd9 0x31a454c80110702 0x10d413d80d900ca) (w 0x32406b801d0072 0x1a74563808b016a 0x20f431a8181086a 0x2ee03a80070dda)) (q (w 0x17e4364835710f1 0x32406b801d0176 0x1bb441e863500ea 0xfc39a40bb800e) (w 0x39408882db0c7e 0x28245b384e110e2 0x3641f480110702 0x141c491801700ca)))))) (q (q (q (q (q (w 0x20f431a81810072 0x2a6456384350d3a 0x17e2008c8e718d2 0x1bb405d8011022a) (w 0x7400380d70116 0x4606480b500ea 0x23f4460804d11e1 0x28201cc8e3108e)) (q (w 0xe4210804d80c6 0x4643e787a90376 0x39406f82670fe6 0x1bb443f808901ee) (w 0x2b1c03280170d3a 0x211c4718235086a 0x1d4064801111fa 0x2944cd4011816a))) (q (q (w 0x41444840398172 0x307407785f9021a 0x1c44a888d10ce 0x52c59d408b803a) (w 0x1fc42fc84a70692 0x28643e80f701de 0x1b451e844b03f9 0x214c0ba8b93018a)) (q (w 0x21dc08486ae814b 0xbe417d80a5042a 0x21c462080fd080e 0x1b2407388731036) (w 0x1ba437f810d0bf2 0x18d40c0801700ca 0x1a7404580a1107a 0x1bb403a8ac7086a)))) (q (q (q (w 0x296003801d0022 0x10f41a4893509b5 0x21e43368870816b 0x17e43648ca710e6) (w 0x22c05080a5016a 0x1a7400e801102ea 0x2b1c41e8635086a 0x22e03a80070dda)) (q (w 0x17e41a4816f09b5 0x21fc07b80ef0fe6 0x1bb4563808b112e 0x4403a801d000e) (w 0x1d61e283108023 0x22e43e82890719 0xccc47081330dda 0x76a050c011112a))) (q (q (w 0x2c0462b88870eca 0x221a052c4350d3a 0x10e205ac81f08ee 0x289c62b860905f6) (w 0x1b405a83330112 0x10d434e88590a52 0x2840528181158e 0x179c376883d0c6a)) (q (w 0x85c44440b58022 0x221c1df8401080e 0x2b401f80f28177 0x211430482fd1036) (w 0x2ec1998a2718ae 0x19400b80b50af2 0x18d40528ac70302 0x1bb421a883d0d3a))))) (q (q (q (q (w 0x28400885e708a6 0x4c40f38298814b 0x30743648c4b0ef6 0x1c446888710ce) (w 0x39c14b40b5803a 0x21cc56388450c12 0x289c62b82fb1602 0x1bb405a83330112)) (q (w 0x1a7431a863110b2 0x17e421a883d18d2 0x179c00e80a1014a 0x1d9444440898022) (w 0x3162050c011110e 0x21ba052cb010266 0xfc00b863f0aea 0x60414481c9015a))) (q (q (w 0x1dc56388450c12 0x289c3c0810f014a 0x18d422980a10666 0x10d434e8053107a) (w 0x1bb404480110bce 0x225442c80b480a7 0x1b2415a886e8113 0x14c2fc8089014a)) (q (w 0x31a434e86350c62 0x443768435107a 0x12341a0837280a7 0x3b4244861f0276) (w 0x1fbc1d680450156 0x1db434e846d022e 0x17c2022c123086a 0x14a044c4e709ca)))) (q (q (q (w 0x286091801d1836 0xcfc0588cc91789 0x31a41c688cb0c62 0x4405085f901de) (w 0x225440f888b003a 0x30744338007111a 0x12943ed40a18dda 0x22241e1875b1676)) (q (w 0x74003834909b6 0x1bb460e80530022 0x2ae34b85f8814b 0x1bb443380a1014a) (w 0xe340cb80248143 0xaac08a40a58666 0x28405285f910fa 0x7402980110dda))) (q (q (w 0x198c1d184548163 0x5ec2438583084e 0x214c6208503091a 0x2c462b881b022a) (w 0x1bfc34e8123025e 0x22441e86e90c6a 0x2942fc84350eda 0x14c37680a10666)) (q (w 0xa5a029c01d0022 0x182456382f9015a 0x14c0458289108a 0xe34104876d0112) (w 0x2841998b7d086a 0x4600e80110dda 0x7609180651741 0x42029c6c912fa))))))) (q (q (q (q (q (q (w 0xebc228408b823e 0xe405188e900ca 0x22cc1c48c691532 0x30fc1408035084a) (w 0x6441668247188e 0x335419e80050e62 0x317201cc76f0f2a 0x1fba050c47b10a2)) (q (w 0x14398845102f2 0x1ba4052c1b90147 0x2b60028731107a 0x88405680a100b5) (w 0xe407083330c12 0x10d43b6817519aa 0x684459883d0e32 0x1aa42148be28073))) (q (q (w 0x1af43ac84350ec2 0x1cc441e86e9014a 0xebc051405b800a 0x2b40c5861a8147) (w 0x28c26a805b0666 0xe4475850716ce 0x1439888b30712 0x2394417817519aa)) (q (w 0x10d43b6869d0342 0x1dba01ccc691532 0x2e6c349803902d2 0x1aec5f1405b82ea) (w 0x11ec22584a10dee 0x1252051c50708fa 0x412052cb670106 0x2b6203857d06da)))) (q (q (q (w 0xff420083810149 0x2f5c05183ad015a 0x1d040d08195000a 0x20f438c84350ec2) (w 0x28e2838c691532 0x296250837f0df1 0x109c37a85b10b4d 0x113c1c380a4815b)) (q (w 0x2b435486f508aa 0x65439880a309b6 0x1d840d088e50ede 0x1441e86e9086a) (w 0x440038b9b0d26 0x17a407f40a382ea 0x333a052c6f5020a 0x88405283f70142))) (q (q (w 0x23ac05183330c12 0x1db438c803900b6 0x10d441e87410ec2 0x1c5cd8cd50116) (w 0x76c0ba86931112 0x1a6a01cc0110342 0x1d843a0818b014a 0x32d44ef405b886a)) (q (w 0x20f437480050e62 0x2860bb812302ea 0x48c0bb80cd0091 0x1441e86e90e62) (w 0xeb4521404982ea 0x2cba051c17908a2 0x30fc01a82810322 0x1e54123808b188e))))) (q (q (q (q (w 0x654080876f067a 0x440ba81a10072 0x116c036842a806b 0x14398818519ce) (w 0x62c41e86e90c6a 0x404472882f0146 0x2e6c1c481a1032a 0x594002873102ea)) (q (w 0xd44758b67099e 0x1d8439888b30712 0x2a6441e86e9086a 0x1a4c5cd800518d2) (w 0x684003804902ea 0x1dba01ac0390022 0x141c2ef406d8236 0x1bb432c806d11d6))) (q (q (w 0x10d43b080e1006a 0x6840ba86931736 0xc9201ac0070022 0x1b5c1dd841d0a56) (w 0x114402385810d8a 0x5e407680e7058a 0x1cc41c4805b135e 0x20f4366819d000a)) (q (w 0x5d45cd8c691532 0x18240d088e5105e 0x1cec0c240478666 0x1bb443880ef051a) (w 0x33456184f50026 0x11c65180370116 0xd419988450c12 0x1a4c19e882f0092)))) (q (q (q (w 0x67439881751112 0x18d401c846d0342 0x1c0088005107a 0x1ea4647875e8023) (w 0x33b201ac8f11182 0x2c8413389fd0656 0x31041f980348073 0x11e2038b2b04ce)) (q (w 0xe402385590651 0x2b82024c0110a36 0x1b6212805b970a 0x3052024c0110092) (w 0xf6c10889c90696 0x23c5958c550ac6 0x96c141408b8022 0x11c1288ae1142a))) (q (q (w 0x12426f808f0116 0x4402d80478022 0x922023c047084a 0xe42024c24309b2) (w 0x16e2e48c550ac6 0x1a7c50e8a0318e9 0xb9c1658ce902e6 0x22e2e582c90bca)) (q (w 0x70404581a30561 0x99c6018b8b04a2 0x16c194854915c2 0xc142f2408b8a36) (w 0x168c17240a38b96 0x844642802f1772 0xac41838521080a 0xd404584650146)))))) (q (q (q (q (q (w 0x146c0ba825115c2 0x223a017c01100b6 0x1e44443888302c2 0x2cac353826701f6) (w 0x4d401a87770e16 0x5d402d802f080e 0xbe00880470092 0xac42e581670bc9)) (q (w 0x944570878704ce 0xbc00880470a36 0xd72017c02f084a 0x23dc25b403583b6) (w 0x75c66888bb1076 0x8d400b80ca808f 0xe72024c8710252 0xd40eb80470b3a))) (q (q (w 0x97a01ac01f198a 0x11e2fc813f01de 0x23aa02dc06f0195 0x239445988d50092) (w 0xd2024c889105e 0x440ba84650dda 0x3bc09f4035805e 0xd601a80468117)) (q (w 0x122023c71f03f1 0xbc01a86ed1882 0x1261378374806b 0x224443c833302c5) (w 0x225a051ccd1122a 0x220a052c887042e 0xa9410f40ad9296 0xcac38e87ba8163)))) (q (q (q (w 0x2ac0d2815b08ca 0x2b409980b1081e 0x1f02055c7f903ae 0x19cc195871d0bba) (w 0x3102058c1db10e2 0x2ae37680b10156 0x2b4069840f08b9 0xbb402440b183ae)) (q (w 0x7640ea83728093 0x216c312861f0e4e 0x1bc18d40b5825a 0xbdc28584b280df) (w 0xb04024806f016a 0x196c4d68a1b13ce 0x1bfc38287010d4e 0x219c24884c90e16))) (q (q (w 0x207c44b88831122 0x1f3a05ac4e91116 0x85c4a880df08ca 0x17e407781288177) (w 0x85c42388fd0176 0x2bfc10b89151182 0x2ac05885d5016a 0x235c41581288163)) (q (w 0xdba05ac88711ba 0x442ea80b50a16 0x237443788d71056 0x2c445888e3110e) (w 0x4401780350156 0x142c1b140b18dda 0x23c4475887112a2 0x222441788e511aa))))) (q (q (q (q (w 0xd405586ed0162 0xbe00885d5005e 0x104c11f82270e6d 0x2ef439682c10a5a) (w 0x20f41d787390c6a 0x2ae4418ceb111e 0x1c41078033013d 0x1ce42688a990e5a)) (q (w 0x22d441188b918d2 0x2c600885d5116e 0x2f6a05ac4d10081 0x99c63e40bb884a) (w 0x120c35a891905ba 0x23f44238311051e 0x1943b2887f1182 0x31a431882350266))) (q (q (w 0x238a062cc090c6e 0x31446b886f0432 0x137429480b917ee 0x21e418c85a4818b) (w 0x32606286130022 0xcb4197803f0029 0x124540897701ca 0x22d445d882310d6)) (q (w 0x8d409980170192 0x18dc21a869d12a2 0x3102064c0c51812 0x63c2fc40cd83ae) (w 0x331406480cc81a7 0x316376802f018a 0x1e4405dc27d0175 0x53a064c883088e)))) (q (q (q (w 0x1d943d440d781de 0x111c3cc40d9888e 0x2ee16c80bb01b2 0x21fc24685571645) (w 0x3664bc8765170e 0x364060c8c30181 0x2ec2fc883d0c6a 0x3663b288c08177)) (q (w 0x3bc06ec5c70f75 0x22c443589510b3a 0x5d41b280c90176 0x31400886ed005e) (w 0x23f442380ca8177 0x1d9400b887f122a 0x36606c8951046a 0x1e2073c1a5001e))) (q (q (w 0x39c2fc895101de 0x31405d80cd00f6 0x2aa05dc6ed0022 0x2ae2b688870042) (w 0x1d7415484e10241 0xa3c5408031065a 0x2c400f82c10b5a 0x175409989510eca)) (q (w 0x31a4512883d0c6a 0x1ce43968c090c6e 0x2c6055856d0022 0x119407280a90f7d) (w 0x2a64378453086e 0x2a42fc8433053d 0x167c018844d0dbe 0x13441ad806b107e)))))))) (q (w 0x21bc46d86b5051e 0x236441588d71162 0x289431880ab0162 0x4439c872d18d2) (w 0x170402380ca8063 0x7c2d68a81065e 0x5c0998c090c6e 0x23c23512a2))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8701401337294232373236341236031513),(1,1805962143481282566),(2,1761313),(3,136354945515551),(4,571996610354788217590283305126),(5,1117021915707818015),(6,75264487676553228506832920),(7,1139547610694778994),(8,16644522015),(10,247603725516224686323537100806),(14,1058466322847064079),(15,12214755382),(16,8043618154394042187808),(17,1058472920454709362),(18,986406528108871734),(19,123615579906890551083130902),(20,8117553798961654112403),(21,2535600816101957642313830513262625),(22,187),(23,8523377660034759786527),(24,328071086296155400531530899895644630286367),(25,4036603680928788265304912132200573380002644002),(26,69823509791004757741273119),(27,14698537099),(28,1139543212648366112),(29,14362787926),(32,1382809556954843590091062144868479267229663263),(33,86442144147048117584379915),(34,298108124699512036785460831226395432837147),(35,4036761590890871171105453509876914263528046623),(36,1441214006856851488),(37,15704342561),(38,7674638256169058181262),(39,6641625090540633333793),(40,76171477274726773384159287),(41,708172734943746073946409402399),(42,1728663),(43,111829881547431942942285874),(44,4612194978517769216032),(45,2292159897098957734867316498489359),(46,76170370253855136965451798),(47,62126165319697),(48,5131994377749018893908951772061841),(53,13355924648405873598509),(54,136905372786833),(55,10551893424771143294983),(56,4036603680928788265304912242890043921801691168),(57,4243016879569996300310),(58,16175169681),(59,450647957179610338971116322833),(60,131955221250102),(61,8855364999164914516000),(62,85216178167850),(63,517972787932028935),(64,442401),(66,13356005718149585920045),(67,8670960626971927199878),(68,208915598712892),(69,65894352893422627304243231),(70,1058466323049865370),(71,1121528813870399654),(72,8276134279941896886416015664881757),(73,1139543212648349811),(74,66195551506313385737445399),(75,7890565455356656166736593024065546),(76,13892722831),(77,4103507276490611040609706100338565847858823200),(78,93695994163116321102151711),(79,19109822904841900322993826641530314778),(80,1139531104462823451),(81,623994323392626722030972960799),(82,76170370253860637745037344),(83,136904701427881),(86,8855364999164914704442),(87,91268994965547),(90,1382809556954843597519306843490568231211761695),(91,75264487757631765561573488),(92,139104396075234),(93,71032435610619385708019743),(94,2028387053007461865898507810070534),(95,1612415116274950179),(96,569518312424470091907350519839),(97,1139547605325471858),(99,950361788171845811),(100,596758130928351976078195507232),(101,18777373877034661764033056755624828934),(102,8855419053355559501856),(103,1450151),(104,562982392705581081),(105,326709291889925483955594593540507210874911),(106,1058470171944542343),(107,8486430063262079123487),(108,5111761493605472691262087271546911),(109,1135043460169924701),(110,9187406392490948411416),(112,138549069316129),(113,435807790716356108556700885127),(122,4766908536861892264854642502131735),(123,265742616732360733),(124,8855148803290573307934),(125,1441220604195110944),(126,1139477232688234528),(128,1139532216457232412),(129,8080110801279542091798),(130,66528037625912),(131,129207314391194),(133,139104395567159),(136,18777373827515850492025972285337903119),(137,3209999211993493667871),(142,9297843613625395445784),(144,2028481148238765635681188743208983),(148,2292159897098957734867316498489366),(158,12214255646),(159,65894352893422625760731158),(161,542278794823679445675146977338),(162,7600495455364637261855),(163,981868287690743863),(166,7600495455363093749782),(167,8486430063260535611414),(169,1080984320984899696),(171,66499000662538279307149450),(172,284757040333823350210137014304),(173,1139547609687883890),(174,1121528813869211697),(177,517946946456313882),(180,16174932113),(181,186373932482632),(182,2535583481012140433783912953069600),(184,121509928059022),(190,891425031574052344718489354278),(192,1288047087694594062),(193,1288047087694561294),(195,20771621603098540048358049804645171234),(198,16980541628),(201,15503515783),(204,4612203964823819771929),(210,995415378846400626),(211,94904919856627961284608033),(212,13651113095330338922551),(214,30829084315358019092299782),(217,916141522391061676920597569591),(218,62870636635070971071570060),(219,626472923849592661209804882034),(222,9335174030111171895410),(223,2028377149487147582856308617043978),(225,80273610948643),(230,91819019944070),(231,94018043199622),(233,124804368777350),(235,8855419053355559501905),(236,14905419600110310195234),(237,981886979790856219),(238,14351832620417824284678),(239,132506923581613),(240,194621209362531),(244,1414163272303001611),(245,1324114368224616454),(246,247614305093061500953086279690),(247,1040418382992457758),(250,626470202364374810015726174265),(251,777461105199692869254003482673),(252,1657386792058101839),(253,8596691698436079353873),(258,542281209981927381692559122446),(259,139103993348315),(261,68726725247035),(268,37783175091530654948974624),(269,8855477611153751400601),(270,508960090381287441),(276,32038157726939636452900870),(278,131956093378672),(279,1062978719373975691),(281,132506923425978),(286,11585037196439035723821),(289,1121525515335147634),(292,132506923581620),(294,517972787999858726),(298,1139547609687761010),(300,71335294263840300300902575),(303,942134),(313,14351814606019314769930),(315,14698537105),(316,517973337956999210),(319,3579060206901634793503),(324,18136064266755552825303066),(335,421969577030705656456758333513648002187274),(336,53330340937759),(337,1080950779504500769),(339,9335043395481851289746),(340,921139219441970303187357696050),(341,8080110801281085603871),(344,9187564043223227007144),(345,282267860447734166629275320337),(348,8295815047059457006195102043095072),(351,4868357695575536308212293714706464),(355,139102986346675),(359,74962256073004389526405150),(364,76473745654661374050680946),(367,623994323392500574508403654686),(373,5801393134317497750423480742182943),(377,38219483505852614703060045079475650591),(378,9335174026812368273522),(383,127008023109774),(384,132506990280849),(388,7674638256168789745799),(389,62128917127200),(392,174),(393,17594266599438),(398,37783175023969513712836634),(400,53330005327897),(403,1625818158386462726),(410,121502545084448),(411,14020088509751536082989),(412,65894353213230434427863071),(414,10604478497),(419,1121528814138736847),(420,8338914727845095194738),(421,16174686381),(426,517972787932479526),(429,13355924648407215857675),(432,2535598340524442599377111708090400),(437,623994323982625257429601312800),(440,175925887434784),(442,175925618933792),(446,2535600816101920748825683094159393),(449,623987672086680748717123051550),(454,4026990624),(456,139104597410001),(457,5111707009734531442390931297533982),(459,8670956121173276352647),(463,72541378996576721530257438),(464,1035945575999725770),(466,9335137998011993661554),(468,96722920717973624549802014),(469,1040455773166362759),(483,76171477040524195503800350),(488,74960263824644430773878814),(495,4868357717036552249655011769237536),(496,130306826485875),(497,1121528813869981841),(498,114907086069852),(499,170161124192880507379894968313065742172194),(501,1139547609620996210),(506,18438295717155610491609113),(507,563012083009683516),(508,51509653890049997393332488773183012898),(509,1612398074918617126),(517,62266394973544268077195286),(538,413),(539,12470404365078758055954),(541,56831271426894235342286922207321514018),(542,120410953375858),(545,120410684416114),(547,53331615809553),(548,450653699208444753613661921303),(552,463918595677175822),(555,34458297014635613919461382),(560,13577366650333239713809),(567,1823976541990764550),(569,139104932561077),(572,1135039063197065312),(577,19109802622441665846501988808920391706),(578,30908242540735032247637469813748785175),(581,4612194978516896579613),(591,102265050841121),(597,8855364983771751915550),(598,563013731606028348),(599,12987070831177098764368),(600,108202661326179745518772275),(601,29319845686869884500394006),(605,1058470170803470504),(607,10551947470165694996494),(610,15772434475),(613,193520556703776),(614,98416425255046),(617,194620672491619),(619,986402131404865678),(620,129208120270962),(621,15705358563),(622,15436898419),(623,15705333875),(631,1139539913509404845),(633,1121528263039909912),(634,711649014735487009),(640,1058470161273020442),(644,199018853261347),(645,71032915135853724371771415),(650,127008023109647),(651,8523328116590299766815),(656,1121528812326477993),(657,68723436568618),(667,1121523315976298665),(668,1058470171138973835),(672,1058470171138973869),(674,15772434602),(680,981870487184031777),(681,4746653355892999837050313785360439),(688,9187537021625127215218),(691,16174653585),(695,1139547611097432272),(701,1657386792527724592),(703,1139547611096924190),(726,1630431714076123171),(727,124258908258418),(737,13724918087124272185396),(739,136901681160278),(740,139104933027954),(741,136905640812658),(747,767579045237236939775961128998),(757,1058466873409716339),(758,2535598340524442599377111775199264),(759,1058472916629209118),(760,1711436585663037500),(761,94906506713487256041439262),(764,14362820694),(774,28723617905),(775,68725986557981),(777,62128917176352),(780,86446092128594904578514970),(782,175925887369248),(784,102265185058849),(785,1769933346462318598),(786,14942272545964605792262),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(790,15089702383366206349318),(792,3449143),(794,3514655),(795,3547451),(796,129206508986510),(799,23575307942155871548686342),(805,3318043),(806,4132561623150076952620),(807,9297996736012726255648),(808,14942425704640249831496),(811,53332488618016),(813,3547423),(814,14499591230488700059682),(815,2176968032515577339926),(816,14794739135668052885538),(818,1540278906819895327),(824,30225285546889652440727562),(825,139104932561010),(827,2332739577330310856690096788619295),(828,277328793864097631546246447120),(834,1139547607540146290),(839,3547447),(841,136350046027809),(844,136122750940485778154724214206602305159174),(851,3547457),(858,247611886318976968973818789919),(859,9335173996571838972018),(865,8855491084563197567006),(868,10551929453568162258970),(869,3189129079498501617188107814150684140422447110),(870,3514703),(871,309515236545922659105659748386),(874,3285353),(880,1121528813870309583),(881,279804675603064518161664852000),(884,3514711),(886,183),(887,33801217365467661710479232388333880489371964375074),(888,1010267275345448851108805279782),(889,2765540156435704230316998277153102879875784759),(894,8892118866382130257953),(900,1035908187906162790),(902,1540278906014588959),(903,1080944184179867760),(907,8707845090874372104222),(908,3514715),(909,96723400707168341942788128),(913,1855545175393820704),(918,3416427),(920,14362001441),(921,16926990841650492131721241),(924,416),(925,23575640055607891937320966),(927,1053922586415644778),(929,20771621605576233810990787261303758882),(930,563012083009585200),(932,1072108970797892674968132771862),(935,371),(946,68725987041312),(947,86441553801713007995387935),(948,47833453879327),(949,1058470171944599667),(951,10604380193),(954,8670987639222433071242),(955,193520556703775),(957,11437373169657520209951),(966,1058472919582457970),(970,10604445729),(977,8670956121173276205203),(978,792375319070627035314632597536),(984,111829918476942290041921591),(985,10200817688),(986,120407060594827),(988,2535548817784198423388617124937762),(997,1179681),(1002,3948067152569081397327),(1015,56630687948822),(1019,1441182120080048145),(1025,1053968764360220768),(1030,7505070978810781734718419558088734),(1032,70730646661362233630933022),(1038,819735405792378934),(1040,837749804301860922),(1054,428),(1055,916146359274931756155043266610),(1058,32989308665882),(1060,1135006073687965820),(1065,193520556802080),(1067,9187527987483609186358),(1090,68722698223645),(1097,1135026963468754974),(1121,8043744286519219970071),(1122,62128917274653),(1124,1558357077675171922),(1125,30790016974870),(1129,9335174021863693795442),(1135,4026990640),(1160,986406529787093127),(1166,1139539913039593587),(1167,12322934001327489499206),(1170,4612231017211802509372),(1173,563013732679901244),(1175,1585329197751205905),(1176,10551947470165694996502),(1178,139103993290962),(1180,113813010899089),(1188,8486484160886587252763),(1190,563012079787958289),(1192,409860003831472150),(1193,68727597850680),(1195,1040445326933483655),(1197,1058472370632253521),(1202,8121122872),(1203,129206509232273),(1211,517946396431958042),(1214,10551929453568162258958),(1215,10551974509357457203214),(1216,13893157006),(1219,130300517253179),(1223,14020088512500382261301),(1225,616566985867709923647262515232),(1226,13208413748962376736809),(1229,1139543212648366288),(1230,6368939089060312379133258705018920),(1232,136901412724822),(1233,3514721),(1236,1540340481685938263),(1241,3416379),(1245,199018785882147),(1246,1134987379708313724),(1247,80273610948704),(1251,139102919450778),(1252,1139547610761887925),(1254,120960977551507),(1255,1044962122311000233),(1269,1139547610090455154),(1270,1139531116610969715),(1272,960749673774033640112840310822),(1276,1116992773749678110),(1278,4026925088),(1285,563012083009732650),(1286,8633787858466026315806),(1287,1139547610090717298),(1297,120410080493651),(1298,3449203),(1299,1441220604195176480),(1301,14698561690),(1302,1121516168411824152),(1307,113812741693455),(1308,9298140884736309698590),(1312,28455182449),(1314,9298275992726473170974),(1316,8486466158039661658246),(1324,129207784136843),(1325,1058466322848465038),(1328,118209714585657),(1329,11437499272096421175334),(1332,1139544862318485724),(1335,1121514518540304408),(1337,139102919475402),(1342,3481963),(1343,139104060407989),(1344,11585073225236054728730),(1345,13355960682153647882282),(1347,1121525514999603314),(1352,932325396946477086),(1355,62128917282895),(1356,3449191),(1360,76472675437228434505547921),(1361,837768498281513018),(1365,159),(1366,810742502202261534),(1367,963870379506655255),(1369,11585118278274758623263),(1370,16175136944),(1371,1058466322915647686),(1374,139104597278893),(1376,810742502202146832),(1377,990912325082046578),(1379,17594266632214),(1384,1044962121035858055),(1385,563003285842837578),(1387,1585329197751197713),(1388,1058472370632261839),(1391,13356005721448725102666),(1394,3579028655864109285398),(1396,75263971181234360897831026),(1399,16175136989),(1400,1139539913509036205),(1406,1035948325181456591),(1408,8043618185727237677083),(1409,139103993348303),(1410,13577312604388663763017),(1411,1585329197751590944),(1418,120410080518298),(1420,8486430102296889712670),(1421,103371201177208933120139334),(1428,131951999451169),(1429,136905372786864),(1432,819742001720664094),(1433,15052975560844552863772),(1434,1139539913106604205),(1437,990912328974811250),(1438,15089999657227509891106),(1441,6641625099887354978334),(1442,481935743771099215),(1445,100949475365906288218857546),(1448,1058466322915647623),(1449,1693419987324903479),(1451,96723363565939879458504734),(1455,1062978719843696715),(1460,12765664862997775466522),(1463,1044962122311319758),(1464,1139543207480066078),(1465,1040455772629491847),(1467,132506923630737),(1469,16174686377),(1470,68723436552224),(1473,1139544861982433437),(1474,16174686353),(1475,6510313504),(1479,120410415964302),(1485,126454441230369),(1487,8892141388778314014750),(1488,1058466322848104590),(1489,32989040082969),(1492,8043600154838469697559),(1494,1121530463137374361),(1497,1139514620849135674),(1502,58830449360938),(1504,104576031409769848825667615),(1516,65893320177534713776046112),(1519,1139544860908757149),(1522,1040451924875935951),(1525,139104597450972),(1527,111829881506892948957519927),(1534,1139547610493157490),(1536,132506923581659),(1540,432),(1541,129207784677578),(1542,1441184869798633497),(1545,124806650757288),(1547,30225396254380090508771338),(1552,15906595026),(1558,11437499272096421175318),(1560,927840490828922958),(1563,8043744285425212391538),(1565,1121528814205984971),(1567,98967590600800),(1568,6510215200),(1569,9335137998015349252265),(1571,1139531664151781490),(1572,62126433763345),(1576,1819518574713471015),(1577,106390084321065885076029457),(1582,1711436585126035516),(1586,10552181678238582693913),(1588,420),(1592,132506923524266),(1595,708177872841491411418101317646),(1596,1058466873409659027),(1602,1121530463808970936),(1607,9298140900131283918875),(1613,1540287703248683087),(1616,86871888371745),(1617,113260301500449),(1622,203417369329699),(1629,542265495569847111220554637345),(1632,63228026216470),(1634,1080977172749303840),(1635,3758489632),(1639,128653464518689),(1640,8855419042361449373723),(1642,119857371365409),(1643,13651153631026661310514),(1647,8121024568),(1653,8634112156672665083962),(1658,12683968544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e402480b51501 0x22d445d882310d6 0x4cc3b28047116e 0x18dc21a869d0baa) (w 0xc466280cd1812 0xbc00887390e5a 0x193a018c0bb0dda 0xe24386404785b2)) (q (w 0x20f437480470bf2 0x11e446888310ce 0x230447e88470241 0x6dc4a8876510fe) (w 0x11e02384db034a 0x20f431a88d305d5 0x11c054c5f90eca 0x344516404789b6))) (q (q (w 0x17e2055c2d911c6 0x22c443780ab0182 0x362023c047110e 0x1ec26d81a5036e) (w 0x2a626d80a9008e 0x123446181b711c5 0x236c32b812906c2 0x75c458886f11ba)) (q (w 0x1ec054882b11ae 0x2ec26d8031008e 0x1bb401780110baa 0x254407785c68063) (w 0x222446a887117b2 0x440ba86ed0062 0x2a61338b2a8063 0x302c24440ab81f6)))) (q (q (q (w 0x18042b48c308163 0x5243da40b588e6 0x111c03687908177 0x2caa060c0111106) (w 0xe426f808f04b6 0x1ea201cc51b06ca 0x2ac460844707c6 0xe41b284350d3a)) (q (w 0xe6060801102ea 0x1bba055c4650f6d 0x1ae268807100d6 0x1ddc25184070add) (w 0x2232060c4350dfe 0xc2062c17505e6 0x27f2060c0110182 0x79460b86710472))) (q (q (w 0x9e4296824d0766 0x2a8c2a48505055e 0x148418085670b16 0xc44212888b04fa) (w 0x30043c8888f19d6 0x22344418867088e 0xba433c40cd89ba 0x1344042820901b3)) (q (w 0x1e243d08b7d144e 0x1a743d4879f0f3a 0x86448740e7886a 0x88c37740ed91ea) (w 0x23f413c84d100e2 0x31a45128a99120e 0x8e406c40f38a12 0x289c29180890412))))) (q (q (q (q (w 0x1424079833316fa 0x9f4180854901da 0x300400f828f01ce 0x1db434e856d0baa) (w 0x111c18884dd086a 0x66453740d9819a 0x36443580e79182 0xbcc43a40cd819a)) (q (w 0x2ba06cc17504fe 0x2df4291806503c6 0x2304147897d013a 0x17e406280d910d6) (w 0x18c439680c1019a 0x20f463487390c6a 0x1bb401880110072 0x24d2057ccc50073))) (q (q (w 0x133c26f859f084e 0x1ad439188f68183 0x2ec38740c5886a 0x602066c22d0fda) (w 0x18d403780cb0c5a 0x184c06640d9907a 0xa3c06080f70756 0x3361888c69144a)) (q (w 0x14dc618834f0169 0x2d42e78bde816b 0x3343ef84a70622 0x7c07b828f0182) (w 0x1bb40578c69144a 0x2d600880310072 0x7c077814d0bf1 0x2d637680b50bf2)))) (q (q (q (w 0x71453182ef0019 0xafa060cc690c62 0x240447b890900d6 0x179c2ea82070c26) (w 0x1cb46348a251532 0x1ae00884dd0e72 0x16c42138c210bf5 0x1344066c59b0b3e)) (q (w 0x1f7c25382071172 0xa3c060806b116e 0xe400f80af01ee 0x1bb40188c69144a) (w 0x34c00880b509ba 0xe43768175016a 0x8e4095801480d7 0x58c0f482ed05d2))) (q (q (w 0x3141998a270a46 0x1a7441d88f7122a 0x1bc6048637086a 0x56147883d0c6a) (w 0x72c41b8a0b108d 0x184c00a40b5838e 0x1ac12f8015815e 0x39c44140af8072)) (q (w 0x44035825f015e 0x17e40a28078815f 0x2be01c86ed015e 0x24200ac015003d) (w 0x12404d40918572 0x86404dc05916fa 0x220c41188c11176 0x7c00a88b7116a)))))) (q (q (q (q (q (w 0x5621a87410d3a 0x2bbc6108c3b1675 0x2b92060c43d0a36 0x1edc51580df0246) (w 0x9421e80ad08ca 0x245406884f2818b 0x2d40fc80ca81a7 0x18d403780d3040a)) (q (w 0x10f421a883d0e82 0x22e2065c4d907d6 0x208c46088bb06c2 0x30406280cb116a) (w 0x941a483eb09b2 0x2bc37680310baa 0x112420540c18022 0xd941f182ab10d6))) (q (q (w 0x4401886ed02ea 0x1e2062c0c10bf2 0x3042fc80c50556 0xa9a03cc6ed0062) (w 0x128c50789eb0886 0x3040b6887e8183 0x942fc887308da 0xe243f780f509b6)) (q (w 0x21d443580250bf2 0x80c0e281ac8183 0x2ea408e87c0818b 0x31417140cb88ca) (w 0x3161478c2d0256 0x34e07780df01b9 0x3761898a371881 0x12fc3db40e78a2e)))) (q (q (q (w 0xbfc23280651752 0x3ce07780df0bf2 0x3d641e83130c6a 0x15602a84cd0b5d) (w 0x10da07dc4a70679 0x214226829f02d6 0xa3c268883f0b3e 0x1cb46348a250c62)) (q (w 0x20ac095812f0e72 0x152c582813311ae 0x2e1a07fc4350e82 0x189c065899501b6) (w 0x166c13984e7057a 0x25dc268823b044a 0x289454c8163051e 0x32e56380df18d2))) (q (q (w 0x71c01f823b0451 0x5c0b1897701ca 0x23643b28906802f 0x36e0e58456807f) (w 0x221c40f84851105 0x219c07785f90692 0x13743ba40df89b6 0x2e8454880830886)) (q (w 0x20e01b83c9011a 0x2a44203833518f1 0x2242046ca5b156e 0x221c3c8889718a6) (w 0x29605680a48213 0x2b64008613101d 0x283a086c76502d9 0x6a2063c9eb018e))))) (q (q (q (q (w 0x1ff44058a0d148a 0x4562a48b5e821f 0xc4208bc22b0621 0x95c188411984c6) (w 0x4762a083108237 0xc4208fc9390621 0x1584188412192ce 0x49e12c8310824b)) (q (w 0xc42096c7490621 0xeac18841318a6e 0x4ee5788310826b 0xc420a5c5390621) (w 0x2444188414d939e 0x38e071831082a3 0xc420aacb430621 0x2dcc1884161872e))) (q (q (w 0x59e117831082cb 0xc420b5c6fd0621 0x255c188416d9886 0x326064831082df) (w 0x20520b9c0050e61 0x5de40487f506fa 0x335a004cc130011 0x13a40f784d3051e)) (q (w 0xcdc52281e082f3 0x152c4c781d9010a 0x2894328871302f2 0x29f428885130eda) (w 0x2904015843518d2 0x1fd42748801152e 0x204c40a880f1012 0x133c5f784d88057)))) (q (q (q (w 0x27e4082880e82f3 0x44409880b05a6 0xc02049c09302f7 0x32843b783a5173e) (w 0x1a7438d8557100e 0x204c0bd8093086a 0x5dc1c640938022 0x5de3fe88150666)) (q (w 0x32ea0bdc01107a1 0x1dbc211808316a2 0x201c01b817b1942 0x143432640838022) (w 0x337c10582450b7a 0x224c19988df095a 0x201c2948083100a 0x20544fc880b1026))) (q (q (w 0x20e008880f0ffa 0x101c26189870b0d 0x14144b2844d0de6 0x5cc1338b531936) (w 0xe3446f87610dd2 0x20c4008435107a 0x20541998177101e 0x204c40589f90126)) (q (w 0x4416987fd100e 0x12341f240839556 0x16c42828a691336 0x602049c96519be) (w 0x2e8409f4177802e 0x25f4077812300ca 0x196c3fe813f8d92 0x5ee169803b1812))))))) (q (q (q (q (q (q (w 0x4fe169813f0075 0x29820bfc4dd1605 0x19cc195838d10a6 0x10d437f800f091a) (w 0x2e8406e81da8303 0x1da409180650702 0x196c364897d01de 0x256c26540dd9812)) (q (w 0x60401d80dd100e 0x10d437f82d302fe 0x81c01840dd8106 0x184c400417f89ba) (w 0x2b60568806830b 0x6920bfc0dd02fe 0x2b20c4c00f07d6 0x5fc0c4803b01ae))) (q (q (w 0x35e04182d301ba 0x376246832b02b5 0x5fe56c83db001d 0x3bc03980a103b5) (w 0x15ea050c1730342 0x14f41108549034e 0x12ac5a583ad0a8e 0x28440381211002)) (q (w 0x18843b7817309ba 0x10d43a087391366 0x2e6c594883d0d9a 0x12a400740a181ae) (w 0x20c06b833d0142 0x13842cd400f9556 0x2aac3fe40a189ce 0x640e280bc81af)))) (q (q (q (w 0x2f64be809d0d92 0x17e02f81210f21 0x5ec02f82ef0155 0x20c44487fd015e) (w 0x5da02fcaab1122 0xcb4075862703ba 0xa84663865f0482 0x28940508c090cb6)) (q (w 0x4fa055c28f18d2 0x2ac17787cf08ca 0x23c448a80af0092 0x28410c8815108e) (w 0x31a434e865b144a 0x20c29484351812 0x17e02f828f001e 0xf2406a8c0b010d))) (q (q (w 0x17e555805e81ab 0x2b4c10582210229 0x4cc40388930a46 0x5cc66a842f063a) (w 0x148a08ac28f01c2 0x188414780e1098a 0x2aac02f84dd001e 0x323c00b8ac680bf)) (q (w 0x28410c881518ee 0x3024634865b144a 0x50c5c34017851e 0x4fe1e4889702c2) (w 0x4fc029c0530075 0x225c306863505a6 0x225c0108891001e 0x22243fe807b001e))))) (q (q (q (q (w 0x1e8c0b089bc80f7 0x3dc3f98053006e 0x302432d82d3102a 0xa2400e831280a7) (w 0xea41fd808c803b 0xb5c00e880b100e 0x824174899d05aa 0xccc5be8a270112)) (q (w 0x14a406a84cf00a6 0x18dc21a876d0d3a 0x766348a991812 0x19408886390f51) (w 0x23f448a8c77191e 0x196c0078815108e 0x6c27840539812 0x1d0c31f85710037))) (q (q (w 0xf466889491892 0x31a454c83130512 0x1db4199808916fa 0x10d434e8a2705d2) (w 0x203c1c98806811b 0xb5416b828d011a 0x824174899d0392 0xccc5be8a270112)) (q (w 0x14a41f4801d00a6 0x1ec02f800f0baa 0x18dc21a876d0d3a 0x230200ec0831812) (w 0x14e47889150c26 0x18fc2b8801b116d 0x2a644a687430252 0x1db40448b7d18d2)))) (q (q (q (w 0xa24097831305d2 0xccc21a869d144e 0x9c06d86f08037 0x6c48088bb00de) (w 0x2a6432d8289025e 0xb5c16a81c918d2 0x18dc174899d051a 0x289c5be82091812)) (q (w 0x10d43b680890d3a 0x2c1c400401b8666 0x2364078807004f 0x1bfc29480530036) (w 0x3c2ea801d086a 0x2aac03d805f0106 0x6c090876e8037 0x12bc21d401d9556))) (q (q (w 0x14e0b981a10956 0x14c03dc769100d 0x1b3421a86ff08da 0xe24070883d0dd2) (w 0x2a6465180bf1736 0x2a5a029c17318d2 0x1ec0d082a31472 0x2e6c651838900a6)) (q (w 0x6c0b9805f001e 0x8cc007caab003a 0xefc09385888037 0x1cca00ec559083e) (w 0x454310405385de 0x222401c87fc80bf 0x205413f88f08073 0x3002093c2191182)))))) (q (q (q (q (q (w 0xe209fc00f09ba 0x4fc05c8529002e 0x17c00d800f09ba 0x1374007813f0172) (w 0x324444405f9556 0x1f7c09181068173 0x200406980f7158e 0x1fba064c0830036)) (q (w 0x34e40a890701de 0x26744058b190961 0x22417682e904fe 0x34c1998b7d144e) (w 0x119401d8c01099e 0x10d43b6869d0a52 0x31a454c8c090c6e 0x6f400d80b90192))) (q (q (w 0x20c0078aab05a6 0xc843e7410780be 0xfd4606413f96fa 0x1a7440a87cf05de) (w 0xb544f84143886a 0x4bc09581dd01b6 0xba4144806f133a 0x1ebc3e187ad05da)) (q (w 0x3441998a270f8a 0x14a4083813f0286 0x10d434e856d0baa 0x2a6460486370cb6) (w 0x6c05c80c918d2 0x20c0078aab037a 0xb5c3f7406f80be 0xba4232899d0076)))) (q (q (q (w 0xccc51387c105da 0x201c47886b501a2 0x1bc41788e511ce 0x14a40de80b90192) (w 0x17c55582d30036 0x18dc21a869d001e 0x15fa037c0831812 0x1d9440240b98062)) (q (w 0x2e40188815100e 0x3c555801b00de 0xc324406f8106 0x7a407480f10272) (w 0x302431b88cb108a 0x2a1c0ef8aac8007 0x14145bb40b99556 0x5ac05c84cf09da))) (q (q (w 0x2a6403d8aab0342 0x1dbc651838918d2 0x2aac03781731736 0x6c041800f00be) (w 0x6e1c4810c801f 0x2aac02fc2cf100d 0x1be169800f0016 0xcb410081c507f1)) (q (w 0xe346638a63065e 0x28940508c090d1e 0x7a203dc28f18d2 0x19ac311865d065e) (w 0x144c2db85d703d6 0x26cc34780f101d2 0x30244658cdf12ca 0x13a4041c28f0e72))))) (q (q (q (q (w 0x204c598806f02e6 0x1fd43fe880f05a6 0x2aac007800b1012 0x24c4a9881480df) (w 0xb4c4098b31100e 0x2aac037800f0016 0x24e0a08b1480df 0x3c0058aab0bdd)) (q (w 0x2c0c035400b80de 0xb4c045803a80d7 0x203c581818480df 0xe6c053406b80d6) (w 0xa459a81d31826 0xf0c0b38a7f02ae 0x2c007855d0946 0x22e035891d0053))) (q (q (w 0xb4c01a851501e9 0x2f7a01ac00b001e 0xd403740b98952 0xbbc03d406f8116) (w 0x32627484650f5a 0x173c1a6855d0bf9 0x29e4d480a681b7 0xd3c38b88c90a85)) (q (w 0x29c609855f022e 0x1ba438c85f301b6 0x10bc3a987510c6e 0xa3c064803b02f2) (w 0x22c03787fd100a 0xb4c005800f00d6 0x5bc251808680d7 0x3bc09488b30792)))) (q (q (q (w 0x3c10380290076 0x2394417888905a6 0xa603588eb100e 0x30fc23280db0671) (w 0x2c16981310276 0x76c02987c1001e 0x19da029c889051e 0xec077842f0252)) (q (w 0x235402984cf006a 0x201c475828f0052 0x1ac444882f11ca 0xe42014c2d30a52) (w 0x5b44cd82b10b9e 0xa428d810b0aae 0x2dba014c00f0016 0x2aac01440358a3e))) (q (q (w 0x36c0d08aac8053 0x2aac098813b067a 0x14e014800f0016 0x1ae01480051239) (w 0x3c24f81790aa1 0x173c05c406f82e6 0x31a451281b28117 0x304c2af8b82814f)) (q (w 0x1ecc05385b1175a 0x1ac037808b0362 0x14c2678c69144a 0xa40b9800f0016) (w 0x14f41ea8a7e80a7 0x2c0c01a406f8aba 0x30fc1ea84ee806b 0x2c03780350976)))))))) (q (q (q (q (q (q (q (w 0x14c0148005001e 0x23543a78178806b 0x14c444803500d6 0xa60148173001e) (w 0xd63fe81451111 0x273452c8135039d 0x15143b580b11816 0x288a029c00f0786)) (q (w 0xa3c4bb859f0246 0x1ff2035cc69144a 0xd2037c889015e 0x14a409340358c42) (w 0xd414780a10052 0x1aa01acc69144a 0x1ae26782210a76 0x5c2053c62100dd))) (q (q (w 0x150c0b780870232 0x1f6a043c00f0786 0x220c037848b0126 0x1ac4488889112e) (w 0xd2035c0050052 0x17ac2528aab067a 0x150c043806b0076 0xd61e1805305a6)) (q (w 0x167c1478aab00dd 0x2f942138c69144a 0xf841ee8c21000a 0x14c267800f006a) (w 0x31c408d8b2a806b 0xd6007800b006a 0xa400bc529002d 0x1ae555862080a7)))) (q (q (q (w 0xa400b80a51111 0x2aac05340179556 0x4540bc8cd4810f 0x1a4312409382e6) (w 0x1ff407984b30306 0x187419f8aab03b2 0xba417686a70cb6 0x106410e82710e16)) (q (w 0x221c3c884910212 0x222c4488889112e 0x2c00782d3103e 0xa401a812100a6) (w 0x1a609087cb1556 0x3c6348a250125 0x5c0438aab0052 0xd1a00bc03500d2))) (q (q (w 0x3c00580170dc2 0xd601a80528053 0xd45558029014d 0xd624889928053) (w 0x1dba014caab0051 0xa4029caab00da 0x5e005800f002e 0x154011811d15d1)) (q (w 0x35409281650296 0x5c005802389b2 0x1e44444029801e 0x23ac02d88b280ab) (w 0x1e4189882f11ca 0x7bc01480550a16 0x2aac00780170a52 0x2c4110807c8053))))) (q (q (q (q (w 0x5c26c83c30f1a 0x76c280405b801e 0x3840d0833300b6 0x136417a852903de) (w 0xb4c007800b002e 0xa6555802900d6 0x136401482430491 0x2e007800b002e)) (q (w 0x3e169801100bd 0x1e4200bc3bd14e5 0x2b7c23083ad023e 0x208421f8017112e) (w 0x33ac44788911112 0x1ce439684350e82 0xa60a880370016 0x2c213843f0aa5))) (q (q (w 0x70c04d873e80b7 0x26f44df87090e1e 0x17e21a87410d3a 0x82c3e280910f81) (w 0x50c2a580d116fa 0x1d0434e80ed0092 0x289414780a1086a 0x54c23280b518d2)) (q (w 0x28402d801700be 0x28940a88029051e 0xdc007800b18d2 0x4b41748670802f) (w 0x2ef429682210a9a 0x48c01e84d7075a 0x3bc4be86c900ca 0x223c44887fd0092)))) (q (q (q (w 0x10d434e888b19d6 0x1ce43968c090cb6 0xb4c00b803b0016 0xf600b89ec8053) (w 0x3141d682231505 0x4bc00c8a490d32 0x25f4364809d00ca 0x3024347865b01de)) (q (w 0xb4c01d87390e5a 0x31a4512828f0142 0x21458287b880b7 0x205436180590b76) (w 0x202c4038a0d1022 0x3b4024805b00d3 0x1a7402f8153016a 0x1ce439684350e82))) (q (q (w 0x289414780a1006e 0x214154405f98d2 0xba43aa869909a2 0x1dec0ee812f018a) (w 0x196c077897d0d92 0x1ce43968c090d1e 0x31a4512828f0142 0x2d4024806900db)) (q (w 0x1cb421a87410d3a 0x289414780a10e72 0x1b2034c0ed18d2 0x203c15f85230f4a) (w 0x1a441d8901122a 0x1a3c21a869d01da 0x17a03ec28f1812 0xa401e807d0026)))))) (q (q (q (q (q (w 0x2c16980170076 0x33200bc00f0baa 0x2bc07b81011006 0xa3c6348a25015a) (w 0x2cca014c00b014e 0x82c06c859f0896 0x23c447588b31006 0x5407b882f08f2)) (q (w 0xa3c050846d05a6 0x2b40058c69144a 0x5600b80a70052 0x11943db82ef0001) (w 0x221c41e888b103e 0xec21786648003 0x20f437482d30002 0x3c44487fd110e))) (q (q (w 0x4cc2414001802a 0x28441b80ab11b6 0x5e6348a25051e 0xe340998465028d) (w 0x17542688041013e 0x31a4512828f0142 0x10d434e80490bce 0x394075873a8053)) (q (w 0x24c44bf89770222 0x196c01488d91292 0x289414780a11812 0x1a74024801718d2) (w 0x25da01ec00b086a 0x32b44dd882b08ea 0x12400b803d038e 0x31a451284350d3a)))) (q (q (q (w 0x5e00587390e5a 0x3344038836702c5 0x20ec4808909057e 0xa3c05087390e5a) (w 0xf60058c69144a 0x20bc473802911d1 0x2c01e83e9002e 0x236a00bc5d50bce)) (q (w 0x1d9c00c81c500da 0x5c01d897d013a 0x1a74169803d0092 0x3024347865b086a) (w 0x5e2f385d50016 0x119437182ef0f59 0x20143fa880d0076 0xb4c00b8807101e))) (q (q (w 0xa3c0508015001e 0x2c6348a250002 0x32c07f8c8e802f 0xfc00580b505a6) (w 0x23c455988d48053 0x16c0098068807b 0x12401e80290076 0xb4c07680a3016a)) (q (w 0x302431b84350d3a 0x5400785d50016 0x4e00b8001051e 0x5c00982df100d) (w 0x2b2000c0150002 0x600a80010062 0x71414f812f00e5 0x302434780ef013a))))) (q (q (q (q (w 0xa009c28f02e6 0x1fd4199818706da 0x2142dd8013101e 0x2fbc39c872d0b66) (w 0x167c21980a10b36 0xa3c6348a2509a2 0x3ec066401582e6 0x2fbc66a801501c2)) (q (w 0xcf4268828f02be 0x5cc6678b9b00d6 0x2c6348a250002 0x2f401d40019556) (w 0x205419983a8802b 0x44555810e802f 0x312014cc69144a 0x25f4364812f0032))) (q (q (w 0x1eda00cc09d01de 0x1bc10d82ff18ca 0x196c00084df0ffa 0xf6444800b1812) (w 0x27b4443403f9556 0x1ff403780ef1982 0xfc55582d30076 0x1c55589f8807f)) (q (w 0x16e274807b05a6 0x1f2404c892f0f05 0x17e10d82ff14c2 0x10d437f82d3001a) (w 0x137c274807b05de 0x401f805b0016 0x27b40ac8804801b 0x289414780a107d2)))) (q (q (q (w 0x9c169803b18d2 0xec00c8807101e 0x10d437f82d3001a 0x13a4604868f0cb6) (w 0x365558001007e 0x27e43fa8083101d 0x13a416980070d26 0xa3c05081730002)) (q (w 0x31a4512800d00d6 0x2c6c1c08980800f 0xb4c3b7809913da 0x20f43748173000a) (w 0x48c5504027801a 0x6840778c3f00e6 0x13d201fc1730322 0x55455080e30292))) (q (q (w 0x22c030803f155a 0x1dbc0c88cd501f6 0x247a01fc795067a 0x113c403813703da) (w 0x2d145e080e916d2 0x1ec466085ad075e 0x4c4594803f085e 0x137c02580071946)) (q (w 0x1c6436681730002 0x28439c872d107a 0x2894006806b051e 0x2aac013800b18d2) (w 0xec07780e6800f 0x2224053803d001b 0x9e00087fd05a6 0x4a413581e9037d))))))) (q (q (q (q (q (q (w 0x23c445981870666 0x403c882f11d6 0xa3c0508c090c6e 0x1bfc0468c69144a) (w 0xbb417482f1086a 0x1645c78a38807b 0x5c403880f0132 0x17c01d8019102a)) (q (w 0x1a7426f82d3007a 0x1a3c32d84350dfe 0x1c00580ed1812 0x9c274807b05de) (w 0x142000caab0002 0x2c0258b29124a 0x4070806b0666 0x11b41c14017800e))) (q (q (w 0x61c1b6877b0006 0x1a3c0b9892b0b76 0x31a451280a11812 0x71c199833d02be) (w 0x2ca414780e10a46 0x2c02580170baa 0x2aac000806b000e 0x1e00880d68003)) (q (w 0x27ac06382c308e5 0x9e00082d3002f 0x19cc4e38bb30671 0x2e8c3db8465175a) (w 0x186201ec5c905a6 0xf43db812308ca 0x302432d82d31746 0xf4195818c807b)))) (q (q (q (w 0x9c26d85c900aa 0x35c000800b000e 0x2e1c18586ce807b 0x222400385d50bda) (w 0x1a74024888b103e 0xf444b8001086a 0x1ac005888f1122 0xf6555880e800f)) (q (w 0x202c34989f90209 0x2aac007403f901e 0x17ec1eb811e801f 0x25942d880498952) (w 0x2ab402781b480a3 0x17ec623806307ba 0x2a5c2468191157a 0x25942d880511946))) (q (q (w 0x1e54403869313f2 0x2aac169833d0ede 0xf4008800f0002 0xfac079404f8022) (w 0xb4c089865f0076 0x9c26d80070002 0x146604865b0016 0xd3c1a68ad71581)) (q (w 0xb9c5fe86850a3e 0x421a86ff00a2 0x156005802709b6 0xdd435289a315ad) (w 0x1724024805480b7 0x119400640558002 0x3dc02882ef0f56 0x9c26d800705a6))))) (q (q (q (q (w 0x1e402a800d8016 0x13c005802709b6 0x1a141388cf480ab 0x42e480490f36) (w 0x13c00380f70fca 0x2abc094405f80aa 0x17c01788b307d6 0xb4c02a882f11ca)) (q (w 0x2c01384db000e 0x3e2017c04f0002 0x201202ac39f01ba 0x1243e888c504ee) (w 0x1540c28aab0b92 0x2aac01788071556 0x2da017c04f0002 0x7d45fe834f069a))) (q (q (w 0xb4c028800d05ce 0x2c01384db0002 0x203c4758079101e 0x9c26d802f1556) (w 0x22006c04f0016 0x1a1427b834f069a 0x12a412a400997fa 0x2eb400483050d6e)) (q (w 0xcf43b787950092 0x1724555800d000a 0x13c01384db0002 0x2aac40a40098016) (w 0xb4c555803e801b 0x1dba013c011001e 0x12c555838304ee 0x1c0048011001e)))) (q (q (q (w 0x2aac403402f8016 0xbc5558b28807f 0xac403402f801e 0x1c013802f1556) (w 0x3e00780110012 0x1c0ba814308ca 0x40c17540278012 0xb4c013803b01de)) (q (w 0x9e0048c090cb6 0x23041a480d30075 0x6e00d803a8057 0x3600480270019) (w 0x2d43a185731881 0x1db40448b7d0baa 0x3342013c333086a 0xccc1c682890556))) (q (q (w 0x119401d803d000e 0xba401387c905a6 0x40078333071a 0x24003800d01a2) (w 0x1c000836b0016 0x3c2ea800b0012 0x9e55580e0801b 0xdb43a182870005)) (q (w 0xfdc26184910e8a 0x6ac0d080b50a96 0x10d43b683330112 0x2aac151402f82e6) (w 0x9e0258027005e 0xba4143877b007d 0x23ac23c88f107ce 0x1a3c013882f11ca)))))) (q (q (q (q (q (w 0x340b9804b1812 0x2c004800f0baa 0x204a000c0070002 0xb4c40389f901fa) (w 0x162a003caab0022 0x2e1466f8505084a 0x2aac4fc88130ede 0x400882d3000e)) (q (w 0x101c246856e800f 0x44448c41170e 0x5746634009800e 0x2cc09c400d9882) (w 0x9e555857e801f 0x79403880ab11d1 0x1a3c531807b038a 0x28439c872d1812))) (q (q (w 0xbe6348a25051e 0x27f419784650029 0x196c16981f70f8e 0x28460486370d1e) (w 0xba46348a25051e 0x2dc401782ed05de 0x179c00385d50012 0x5600580010ada)) (q (w 0x10401ec23d0ddd 0x2a64604863709a2 0x31a4512828f0142 0x644d0403f85da) (w 0x1a3c32d82d30f8a 0x2dc401782ef1812 0x179c00385d50012 0x6600580010ada)))) (q (q (q (w 0x7143ac86d502f9 0x64268803f0552 0xbc17482ed002a 0x179c2b6800b16e2) (w 0x31a45128a990baa 0x2414780070002 0x1344019803c802b 0x1cb454c8c090c6e)) (q (w 0x289414780a10e72 0x5200cc2ed18d2 0xb4c26d80171556 0x321200ac0070016) (w 0x78c2e78a6305ce 0x137c09884fd0562 0x331a019c51b0216 0x2ff4173803d8152))) (q (q (w 0x2c00a851b0066 0x40048c090d1e 0x158c4e44009800e 0x137c0a682b115de) (w 0x1c28d810b0016 0x1ac00440158002 0x43bd80268067 0x5cc0038c090d1e)) (q (w 0x9e019828f0012 0x2aac0e380191735 0xa3c0138369062e 0x15b460486370066) (w 0x1c2ea85e70002 0x9e004800b0096 0x31c16384a311a5 0xb4c26d802713d6))))) (q (q (q (q (w 0x2400280070016 0x2faa004c015000b 0x2400ac5c915de 0x400380050a36) (w 0x1e0058029000b 0x302432d80670085 0x9cc14888ca8013 0x1ca40be81e708de)) (q (w 0xcfc59e81d90c4e 0x10d434e83710676 0x2212013cc691532 0x1fc365829f04d2) (w 0x15c077897d0866 0x166c2cf84650076 0x3024347865b05a6 0xa60048c69144a))) (q (q (w 0x60c0be807f064d 0xa414882d705aa 0x2401382ef0f6e 0xe40b487910fee) (w 0x10d434e856d0ffa 0x31a454c8c090cb6 0x207c00080070baa 0x2c675888f1116)) (q (w 0x2aac0028897111a 0x289c01788148013 0x241a013c4350d3a 0x167a00cc8470032) (w 0x28343b2860f001e 0x192c04b88071016 0x8e40ec86270cf2 0x148c0b181e9038e)))) (q (q (q (w 0xbb400c833316fa 0x15b4076802705d2 0x175460486370cb6 0x31a4512828f0142) (w 0x1400080091556 0x1ac003c0070016 0x314432581388013 0x4c001835502c6)) (q (w 0x2fc1ad83890666 0x166c2cf8ca30866 0x15c0af8169010a 0x2e6c19e876f09a2) (w 0x5cc0008aab01c2 0x289454c80070096 0x1439c872d18d2 0xe004828f0016))) (q (q (w 0x1dec01d83490041 0x302434784db05a6 0x1444b800b0006 0xacc0728628800f) (w 0x2621a869d0fee 0x5a40f280df05c1 0x1c00487910cf2 0xdc4663833b067e)) (q (w 0x1a74001856d05a6 0x2c604868f086a 0x225c446888b103e 0x170a003c001000a) (w 0x1d6462e85f1092e 0x9a42c486610a92 0x10d43b689fd04ce 0x3bc02e40098baa))))))))) (q (q (q (q (q (w 0x107c232803b15fa 0x1edc007c00505a6 0x4444800705de 0x11401d40078022) (w 0x11c4418ac70692 0xb4c008800701be 0xc00584db0002 0x225c446888b103e)) (q (w 0x1e06b8889000a 0x141698011078d 0x3e00780008027 0x50c007802b008d) (w 0x136c00282d311e2 0x400980030016 0x11941d0400f800e 0x6620f858907ae))) (q (q (w 0x1e0c20f80090f81 0x2240b480190f5e 0xbb417484350eda 0x2540a7803a8013) (w 0xb4c00480310692 0x344001800109b6 0xa240918b7d04ce 0x10d434e8a270666)) (q (w 0x4c00780070016 0x6c4004009800e 0x99c40280190692 0x3445be87650f5a) (w 0x2054403880b1012 0x136c16980130012 0x1c00580050006 0x2bf2003caab0002)))) (q (q (q (w 0x110c27a4009883e 0x1d41848c210176 0x1e5419e8191084a 0x132007c76f170a) (w 0xebc203845100ca 0x328c0078cd50faa 0x1dbc5cd8169170a 0x12c0b98191067a)) (q (w 0x2c00180011556 0x141455a4003800e 0x99c21a876116a6 0x27e44098b57100e) (w 0x10d434e801105a6 0x1e55580050002 0x1c001800d0001 0x1e4420b86ce801b))) (q (q (w 0x2e146208b8713fa 0x341768b2b04ce 0x207c44588971112 0xc0038001000a) (w 0x23c0678b2a801b 0xc000800b09be 0xf4000400b800e 0x2122007c0070006)) (q (w 0x99c1a58b7b16fa 0xb9c64285cb1656 0x1c002800d001e 0x14c00580030002) (w 0x600380010006 0x23a001c19315a1 0x129456181d3039a 0xe28d8003006e))))) (q (q (q (q (w 0x4002c6ed0ff5 0x2aac005c011000f 0x21bc2488058801b 0x219c43c887110fe) (w 0x400f400f8002 0x5fa00cc6ed0027 0x6400b84db0302 0x47c3c7401b801a)) (q (w 0x219c007894d0792 0x6c43f87fb10f2 0x342ea83df0002 0x400d887f0032) (w 0x2072007caab0dda 0x26041cc89c70186 0x2eb4234401b806e 0x9543ec834d186e))) (q (q (w 0x2e1c246849302b6 0x21c417f801b10de 0x2ff200dc5c90002 0x9c402d82e703f6) (w 0x21e400d80990f1e 0x34007801910e2 0xf7c43f401b8002 0x6401185d50036)) (q (w 0x4f4000800d001e 0x202006c6ed0002 0x204006400f8002 0x6600e800d8002) (w 0x1dc58080250011 0x1e3c009801710fe 0x219c006801102d2 0x6400084db10ee)))) (q (q (q (w 0x52004c001027a 0x13a42b688570026 0x3400087fb0022 0xc3ec40158012) (w 0xd44c9886f0936 0x219c006801510fe 0x1fec00880130012 0x2aac00088710002)) (q (w 0xe00080810dda 0xc443880af0181 0x2c00180010dda 0x1bb44384007800e) (w 0x1c001800100f2 0x2aac0078001000a 0x5a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h102 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3969,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z335,Z4051,Z335,Z335⟩,Z1227,Z2320,Z3560⟩,⟨⟨Z548,Z4154,Z548,Z548⟩,Z1429,(R (R Z2645 u119 119) u123 123),Z3759⟩,⟨(R Z748 u31 31),Z1746,Z2904,Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u102 Z2041 102),Z3318⟩,⟨⟨Z403,Z4087,Z403,Z403⟩,Z1274,(R Z2355 u38 38),Z3616⟩,⟨Z612,Z1478,Z2691,Z3793⟩,⟨(R u32 Z787 32),(R (R Z1796 u97 97) u100 100),Z2946,Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4012,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2106,Z3395⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),Z2449,Z3665⟩,⟨Z648,(R u32 Z1516 32),(R Z2749 u119 119),Z3826⟩,⟨(R (R Z828 u96 96) u112 112),(R u102 Z1882 102),Z2981,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z4031 u23 23),Z287,Z287⟩,(R u95 Z1166 95),(R u108 Z2205 108),Z3491⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨Z694,(R u127 (R u95 Z1598 95) 127),(R u102 Z2789 102),Z3858⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u102 (R u98 Z1948 98) 102),(R u108 Z3111 108),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),Z2016,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z344,(R Z4056 u112 112),Z344,Z344⟩,Z1241,(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨⟨Z557,Z4158,Z557,Z557⟩,(R Z1442 u96 96),Z2653,Z3763⟩,⟨(R u95 Z758 95),Z1763,(R (R Z2909 u119 119) u128 128),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1046 u23 23),Z2065,Z3324⟩,⟨⟨(R u1 Z411 1),Z4097,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1283,(R u102 Z2375 102),Z3620⟩,⟨Z628,Z1490,Z2700,Z3800⟩,⟨Z792,(R u34 Z1812 34),(R (R Z2960 u123 123) u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4016,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),(R (R Z2115 u97 97) u106 106),Z3446⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,(R u82 Z1325 82),Z2459,Z3683⟩,⟨Z653,Z1535,Z2753,Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,Z2992,Z3936⟩⟩,⟨⟨⟨Z305,Z4036,Z305,Z305⟩,(R u32 Z1196 32),(R (R u108 (R (R Z2271 u100 100) u106 106) 108) u112 112),Z3498⟩,⟨⟨Z528,(R Z4136 u112 112),Z528,Z528⟩,(R u32 Z1395 32),Z2594,Z3722⟩,⟨Z705,(R u32 Z1618 32),(R u102 Z2799 102),Z3866⟩,⟨(R Z938 u23 23),Z1958,Z3194,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3978,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z997 82),Z2020,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z353,Z4061,Z353,Z353⟩,Z1251,Z2332,Z3589⟩,⟨⟨Z579,Z4162,Z579,Z579⟩,Z1455,Z2664,Z3771⟩,⟨Z777,Z1769,Z2920,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,Z2077,Z3333⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),(R u63 Z2390 63),Z3637⟩,⟨Z633,(R u32 Z1503 32),(R (R Z2724 u55 55) u61 61),Z3806⟩,⟨(R u32 Z796 32),Z1867,Z2965,Z3921⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4022 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),(R u34 Z2135 34),Z3460⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1337,Z2499,Z3689⟩,⟨Z660,(R Z1547 u96 96),Z2768,Z3840⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1904 u97 97),(R (R Z3015 u106 106) u114 114),Z3940⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4041 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u32 Z1202 32),Z2283,Z3517⟩,⟨⟨Z532,(R Z4140 u112 112),Z532,Z532⟩,(R u32 Z1401 32),(R (R Z2619 u55 55) u59 59),Z3737⟩,⟨Z722,(R u32 (R Z1629 u31 31) 32),Z2872,Z3875⟩,⟨Z953,Z1971,(R Z3199 u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3982 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),Z2031,(R u63 Z3272 63)⟩,⟨⟨Z383,Z4079,Z383,Z383⟩,Z1260,Z2342,Z3602⟩,⟨⟨(R u108 Z595 108),Z4166,(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R Z1470 u31 31) u61 61),Z2673,Z3787⟩,⟨(R u32 Z783 32),Z1791,(R (R Z2933 u59 59) u61 61),Z3908⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,(R u18 Z1077 18),Z2088,Z3341⟩,⟨⟨(R u65 Z440 65),Z4109,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R u63 Z2398 63),Z3644⟩,⟨Z640,Z1510,Z2736,Z3813⟩,⟨Z808,(R Z1875 u38 38),Z2971,Z3926⟩⟩,⟨⟨⟨Z244,(R Z4026 u23 23),Z244,Z244⟩,Z1158,(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1349,Z2525,Z3697⟩,⟨Z667,(R u127 (R u95 Z1592 95) 127),(R u102 Z2782 102),Z3847⟩,⟨(R u18 (R Z900 u2 2) 18),(R u102 (R u98 Z1938 98) 102),(R (R Z3092 u44 44) u59 59),Z3944⟩⟩,⟨⟨⟨Z331,Z4046,Z331,Z331⟩,Z1214,(R Z2299 u61 61),Z3546⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,(R u32 Z1407 32),Z2630,Z3746⟩,⟨Z729,(R u34 (R u1 Z1666 1) 34),(R Z2881 u55 55),Z3882⟩,⟨Z964,(R Z1984 u55 55),Z3222,(R Z3963 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3970,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),(R Z3228 u125 125)⟩,⟨⟨Z336,Z4053,Z336,Z336⟩,(R Z1229 u96 96),(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,Z1430,(R (R Z2646 u119 119) u123 123),Z3760⟩,⟨(R Z749 u31 31),Z1751,(R (R Z2906 u119 119) u128 128),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z2047,Z3319⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,Z1277,(R u102 Z2363 102),Z3617⟩,⟨Z618,(R u95 Z1484 95),(R (R Z2696 u100 100) u114 114),Z3794⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),Z2947,Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2109,Z3424⟩,⟨⟨(R u65 Z449 65),Z4114,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2450,Z3668⟩,⟨Z650,Z1525,(R (R Z2750 u119 119) u125 125),Z3827⟩,⟨Z830,(R u102 Z1886 102),Z2989,Z3932⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4032 u23 23),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u95 Z1169 95),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨Z695,(R u127 (R u95 Z1599 95) 127),(R u102 Z2793 102),Z3860⟩,⟨Z917,(R u102 (R u98 Z1949 98) 102),(R u108 Z3113 108),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3975,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z982 18),Z2017,(R u63 Z3265 63)⟩,⟨⟨Z345,Z4057,Z345,Z345⟩,Z1242,(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1447,Z2654,Z3764⟩,⟨(R u95 Z764 95),Z1764,(R (R Z2910 u119 119) u128 128),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,Z2067,Z3325⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1286,(R (R Z2378 u106 106) u112 112),Z3632⟩,⟨Z630,Z1500,Z2719,Z3801⟩,⟨(R u32 Z793 32),(R Z1824 u44 44),(R (R Z2961 u123 123) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4017 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),(R u34 Z2122 34),Z3447⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,(R u82 Z1328 82),(R Z2460 u44 44),Z3684⟩,⟨Z654,Z1536,Z2755,Z3833⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,Z2995,Z3937⟩⟩,⟨⟨⟨Z309,Z4038,Z309,Z309⟩,(R u32 Z1197 32),(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112),Z3500⟩,⟨⟨Z529,(R Z4137 u112 112),Z529,Z529⟩,Z1398,Z2597,Z3724⟩,⟨Z719,(R u32 Z1620 32),(R Z2801 u114 114),Z3868⟩,⟨(R Z940 u23 23),Z1959,Z3195,Z3956⟩⟩⟩,⟨⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R u82 Z999 82),Z2021,(R u63 Z3269 63)⟩,⟨⟨Z361,Z4062,Z361,Z361⟩,Z1254,Z2333,Z3591⟩,⟨⟨(R Z588 u44 44),Z4163,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1464,Z2665,Z3773⟩,⟨Z779,Z1770,Z2921,Z3904⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,Z1070,Z2080,Z3335⟩,⟨⟨(R u1 Z424 1),(R Z4105 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),(R u63 Z2392 63),Z3639⟩,⟨Z634,(R u32 Z1504 32),(R (R Z2726 u55 55) u61 61),Z3808⟩,⟨(R u32 Z797 32),Z1868,Z2966,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4023 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2170,Z3462⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,Z1341,Z2511,Z3691⟩,⟨Z663,(R Z1548 u96 96),(R Z2776 u38 38),Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),(R u102 (R u98 Z1932 98) 102),(R (R Z3017 u106 106) u114 114),Z3941⟩⟩,⟨⟨⟨Z328,Z4042,Z328,Z328⟩,(R Z1205 u23 23),Z2285,Z3521⟩,⟨⟨Z536,Z4141,Z536,Z536⟩,Z1403,(R (R Z2620 u55 55) u59 59),Z3738⟩,⟨Z723,(R u32 (R Z1630 u31 31) 32),Z2875,Z3878⟩,⟨Z961,(R Z1979 u55 55),(R Z3200 u61 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R Z2034 u38 38),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,Z1265,Z2345,Z3613⟩,⟨⟨(R u108 Z598 108),Z4167,(R u108 Z598 108),(R u108 Z598 108)⟩,(R (R Z1471 u31 31) u61 61),Z2678,Z3789⟩,⟨Z784,Z1792,(R (R Z2934 u59 59) u61 61),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4009,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1081 18),Z2089,Z3372⟩,⟨⟨(R u65 Z441 65),Z4110,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1305 18),(R u63 Z2399 63),Z3652⟩,⟨Z643,(R u32 Z1513 32),Z2745,Z3816⟩,⟨Z814,(R Z1877 u38 38),Z2972,Z3928⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z4028 u23 23),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u95 Z1160 95),(R Z2196 u59 59),Z3467⟩,⟨⟨Z513,Z4128,Z513,Z513⟩,Z1355,(R (R Z2537 u97 97) u114 114),Z3703⟩,⟨Z668,(R u127 (R u95 Z1594 95) 127),Z2783,Z3848⟩,⟨(R u82 Z906 82),(R u102 (R u98 Z1942 98) 102),(R Z3093 u59 59),Z3945⟩⟩,⟨⟨⟨Z332,Z4047,Z332,Z332⟩,Z1215,(R Z2300 u61 61),Z3547⟩,⟨⟨Z544,Z4149,Z544,Z544⟩,(R u32 Z1412 32),(R (R Z2641 u119 119) u123 123),Z3749⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),(R Z2883 u55 55),Z3883⟩,⟨Z966,Z1997,(R (R Z3224 u125 125) u128 128),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3971,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z973 18),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128)⟩,⟨⟨Z341,Z4054,Z341,Z341⟩,Z1235,(R Z2324 u111 111),Z3564⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,Z1436,Z2647,Z3761⟩,⟨(R Z750 u31 31),Z1752,(R (R Z2907 u119 119) u128 128),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R u102 Z2053 102),Z3321⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,Z1280,(R u102 Z2364 102),Z3618⟩,⟨Z621,(R u95 Z1485 95),(R (R Z2697 u100 100) u114 114),Z3797⟩,⟨Z790,(R u34 Z1802 34),Z2948,Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),(R (R Z2112 u97 97) u106 106),Z3437⟩,⟨⟨(R u65 Z450 65),(R Z4115 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R Z2456 u44 44),Z3670⟩,⟨Z651,Z1532,(R Z2751 u125 125),Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R u102 Z1887 102),Z2990,Z3934⟩⟩,⟨⟨⟨Z300,(R Z4033 u23 23),Z300,Z300⟩,(R Z1178 u119 119),(R u108 Z2259 108),Z3495⟩,⟨⟨Z524,(R Z4133 u112 112),Z524,Z524⟩,(R Z1391 u123 123),(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨Z702,(R (R u95 Z1600 95) u96 96),Z2794,Z3861⟩,⟨Z926,(R u102 (R u98 Z1950 98) 102),(R (R Z3119 u123 123) u128 128),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),Z2018,(R u63 Z3266 63)⟩,⟨⟨Z346,Z4059,Z346,Z346⟩,Z1247,Z2329,Z3578⟩,⟨⟨Z564,Z4160,Z564,Z564⟩,Z1452,Z2655,Z3765⟩,⟨(R u95 Z767 95),Z1765,(R Z2911 u128 128),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1059,Z2070,Z3327⟩,⟨⟨(R u1 Z420 1),Z4101,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1287,(R u63 Z2385 63),Z3633⟩,⟨Z631,(R u32 Z1501 32),(R (R Z2721 u55 55) u61 61),Z3803⟩,⟨(R u32 Z794 32),Z1852,(R Z2962 u123 123),Z3919⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4018 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3451⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,(R u82 Z1329 82),(R Z2461 u44 44),Z3686⟩,⟨Z657,Z1545,Z2757,Z3835⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,Z2998,Z3938⟩⟩,⟨⟨⟨Z315,Z4039,Z315,Z315⟩,(R u32 Z1199 32),Z2276,Z3503⟩,⟨⟨Z530,(R Z4138 u112 112),Z530,Z530⟩,(R u32 Z1399 32),(R (R Z2615 u55 55) u59 59),Z3733⟩,⟨Z720,(R u32 Z1623 32),Z2859,Z3873⟩,⟨Z950,Z1962,Z3196,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3980,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),Z2028,(R u63 Z3270 63)⟩,⟨⟨Z362,Z4063,Z362,Z362⟩,Z1256,Z2339,Z3595⟩,⟨⟨(R Z590 u44 44),Z4164,(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1468 u31 31),Z2670,Z3774⟩,⟨(R u32 Z780 32),Z1789,Z2922,Z3906⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,Z1074,Z2083,Z3337⟩,⟨⟨(R u1 Z426 1),Z4106,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),(R u63 Z2394 63),Z3641⟩,⟨Z637,Z1507,Z2732,Z3809⟩,⟨Z804,Z1872,Z2968,Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4024 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R (R Z2191 u44 44) u59 59),Z3463⟩,⟨⟨(R (R Z509 u66 66) u106 106),(R Z4124 u112 112),(R (R Z509 u66 66) u106 106),(R (R Z509 u66 66) u106 106)⟩,Z1343,Z2512,Z3692⟩,⟨Z664,(R Z1549 u96 96),(R Z2779 u38 38),Z3842⟩,⟨(R u18 Z890 18),(R u102 (R u98 Z1936 98) 102),Z3071,Z3942⟩⟩,⟨⟨⟨Z329,Z4044,Z329,Z329⟩,Z1211,Z2294,Z3524⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,Z1404,Z2623,Z3739⟩,⟨Z724,(R u32 (R Z1631 u31 31) 32),Z2878,Z3880⟩,⟨Z962,(R Z1982 u55 55),(R Z3201 u61 61),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R Z2037 u38 38),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,Z1268,(R Z2351 u38 38),Z3614⟩,⟨(R u108 Z600 108),(R (R Z1473 u31 31) u61 61),Z2680,Z3791⟩,⟨(R u32 Z785 32),(R (R Z1794 u97 97) u100 100),(R (R Z2935 u59 59) u61 61),Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4010,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1082 18),Z2102,Z3384⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),(R u63 Z2401 63),Z3654⟩,⟨Z645,(R u32 Z1514 32),(R (R Z2747 u119 119) u125 125),Z3817⟩,⟨(R (R Z826 u96 96) u112 112),(R u102 Z1880 102),Z2977,Z3929⟩⟩,⟨⟨⟨Z275,(R Z4029 u23 23),Z275,Z275⟩,Z1161,(R u108 Z2198 108),Z3488⟩,⟨⟨Z517,Z4129,Z517,Z517⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3704⟩,⟨Z670,(R u127 (R u95 Z1595 95) 127),(R u102 Z2787 102),Z3849⟩,⟨(R u82 Z907 82),(R u102 (R u98 Z1943 98) 102),(R (R Z3094 u44 44) u59 59),Z3947⟩⟩,⟨⟨⟨Z333,Z4048,Z333,Z333⟩,Z1218,(R Z2302 u61 61),Z3553⟩,⟨⟨Z545,Z4151,Z545,Z545⟩,(R u32 Z1413 32),(R (R Z2642 u119 119) u123 123),Z3756⟩,⟨(R Z745 u31 31),(R u34 (R u1 Z1669 1) 34),(R Z2884 u55 55),Z3884⟩,⟨Z967,(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3972 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),Z2011,(R u63 Z3235 63)⟩,⟨⟨Z342,Z4055,Z342,Z342⟩,Z1236,(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨⟨Z556,Z4157,Z556,Z556⟩,Z1440,Z2652,Z3762⟩,⟨(R u95 Z753 95),Z1754,(R Z2908 u119 119),Z3897⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1044 u23 23),Z2064,Z3323⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,Z1282,Z2365,Z3619⟩,⟨Z622,(R u95 Z1487 95),(R (R Z2699 u100 100) u114 114),Z3799⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4015,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),(R (R Z2114 u97 97) u106 106),Z3445⟩,⟨⟨(R u65 Z452 65),Z4116,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),(R Z2458 u44 44),Z3680⟩,⟨Z652,Z1533,(R (R Z2752 u119 119) u125 125),Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R u102 Z1888 102),Z2991,Z3935⟩⟩,⟨⟨⟨Z302,Z4034,Z302,Z302⟩,Z1182,(R (R u108 (R (R Z2270 u100 100) u106 106) 108) u112 112),Z3496⟩,⟨⟨Z525,(R Z4135 u112 112),Z525,Z525⟩,Z1394,(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨Z703,(R u32 Z1617 32),(R u102 Z2795 102),Z3863⟩,⟨Z937,(R u102 Z1955 102),Z3177,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),Z2019,(R u63 Z3267 63)⟩,⟨⟨Z347,Z4060,Z347,Z347⟩,Z1248,Z2330,Z3579⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,Z1453,Z2656,Z3769⟩,⟨(R Z772 u111 111),Z1768,Z2912,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3999 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1065,Z2076,Z3328⟩,⟨⟨(R u1 Z421 1),Z4103,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R u63 Z2388 63),Z3635⟩,⟨Z632,(R u32 Z1502 32),(R (R Z2722 u55 55) u61 61),Z3805⟩,⟨Z795,Z1866,(R (R Z2964 u123 123) u125 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4020 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),(R u34 Z2134 34),Z3456⟩,⟨⟨Z472,Z4121,Z472,Z472⟩,(R u82 Z1332 82),Z2488,Z3688⟩,⟨Z659,Z1546,Z2762,Z3837⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,Z3004,Z3939⟩⟩,⟨⟨⟨Z318,Z4040,Z318,Z318⟩,(R u32 Z1200 32),Z2281,Z3505⟩,⟨⟨Z531,(R Z4139 u112 112),Z531,Z531⟩,(R u32 Z1400 32),(R (R Z2616 u55 55) u59 59),Z3735⟩,⟨Z721,(R u32 (R Z1628 u31 31) 32),Z2871,Z3874⟩,⟨Z952,Z1965,(R Z3198 u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3981 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1007 82),Z2029,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,Z1259,Z2341,Z3596⟩,⟨⟨Z593,Z4165,Z593,Z593⟩,(R (R Z1469 u31 31) u61 61),Z2671,Z3786⟩,⟨Z781,Z1790,Z2932,Z3907⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4007,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1076,Z2086,Z3339⟩,⟨⟨(R u65 Z437 65),Z4108,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),(R u63 Z2396 63),Z3642⟩,⟨Z638,Z1509,Z2733,Z3810⟩,⟨Z805,(R Z1874 u38 38),Z2969,Z3924⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4025 u23 23) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1157 95),(R (R Z2193 u44 44) u59 59),Z3464⟩,⟨⟨(R (R Z510 u66 66) u106 106),Z4125,(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,Z1344,Z2513,Z3696⟩,⟨Z665,(R Z1550 u96 96),Z2781,Z3845⟩,⟨(R u18 Z891 18),(R u102 (R u98 Z1937 98) 102),Z3086,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z330,Z4045,Z330,Z330⟩,Z1212,(R Z2297 u61 61),Z3525⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,(R u32 Z1406 32),Z2624,Z3745⟩,⟨Z725,(R u34 (R u1 Z1663 1) 34),(R Z2880 u55 55),Z3881⟩,⟨Z963,(R Z1983 u55 55),Z3221,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R u102 Z2040 102),Z3317⟩,⟨⟨Z402,(R Z4085 u112 112),Z402,Z402⟩,Z1271,(R Z2354 u38 38),Z3615⟩,⟨(R u108 Z606 108),(R u95 Z1475 95),Z2682,Z3792⟩,⟨Z786,(R (R Z1795 u97 97) u100 100),(R (R Z2938 u59 59) u61 61),Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z2103,Z3385⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1311,(R u63 Z2402 63),Z3663⟩,⟨Z646,(R u32 Z1515 32),(R (R Z2748 u119 119) u125 125),Z3823⟩,⟨(R (R Z827 u96 96) u112 112),(R u102 Z1881 102),Z2978,Z3930⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z4030 u23 23),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u95 Z1163 95),(R u108 Z2200 108),Z3489⟩,⟨⟨Z518,Z4130,Z518,Z518⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3706⟩,⟨Z671,(R u127 (R u95 Z1597 95) 127),Z2788,Z3854⟩,⟨(R u82 Z910 82),(R u102 (R u98 Z1944 98) 102),(R (R Z3096 u44 44) u59 59),Z3949⟩⟩,⟨⟨⟨Z334,Z4049,Z334,Z334⟩,Z1224,Z2307,Z3559⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,Z1424,(R Z2644 u123 123),Z3758⟩,⟨(R Z747 u31 31),(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2901,Z3885⟩,⟨Z970,(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
