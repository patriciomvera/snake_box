import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129206375243915) (lf 128652524994576) (lf 9518817198302440800262)) (node (lf 12282159239) (lf 8389369947) (lf 133053390143546) (lf 12282159239)) (node (lf 129205167022219) (lf 16175177933) (lf 129205167022219) (lf 129205167022219)) (node (lf 16711622809) (lf 8389615723) (lf 16711622809) (lf 16711622809))) (node (node (lf 84122371432583) (lf 5436465229) (lf 136349643374616) (lf 84122371432583)) (node (lf 86322065875085) (lf 106994141370980030466244642) (lf 15435874382) (lf 86322065875085)) (node (lf 97318524477583) (lf 132506990739632) (lf 97318524477583) (lf 97318524477583)) (node (lf 16980091067) (lf 139104597409980) (lf 16980091067) (lf 16980091067))) (node (node (lf 25839664226311) (lf 7852433491) (lf 16107044899) (lf 25839664226311)) (node (lf 2214830097) (lf 1908841) (lf 16241279066) (lf 2214830097)) (node (lf 16174686353) (lf 112434676557187076642734132) (lf 16174686353) (lf 16174686353)) (node (lf 12617908384) (lf 1056893) (lf 12617908384) (lf 12617908384))) (node (node (lf 12013707411) (lf 8120901719) (lf 13087719478) (lf 12013707411)) (node (lf 127005875364007) (lf 130307900334251) (lf 136355683172466) (lf 127005875364007)) (node (lf 4353710855362368127014) (lf 7986798679) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 47834058006599) (lf 3162467) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 1204363) (lf 14832738507) (lf 138548129792016) (lf 1204363)) (node (lf 101715094446217) (lf 139103053717661) (lf 1597518) (lf 101715094446217)) (node (lf 1548465) (lf 7584211023) (lf 1548465) (lf 1548465)) (node (lf 4501284810151336230938) (lf 8255332443) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 2885902347) (lf 62127843434513) (lf 102265050841116) (lf 2885902347)) (node (lf 8117414157133615939724) (lf 133056612294850) (lf 16643981390) (lf 8117414157133615939724)) (node (lf 96768768655502) (lf 4501537042520553046066) (lf 96768768655502) (lf 96768768655502)) (node (lf 2072765) (lf 1056891) (lf 2072765) (lf 2072765))) (node (node (lf 11745239183) (lf 14832836821) (lf 13087653934) (lf 11745239183)) (node (lf 1319065) (lf 132506789404873) (lf 128658296356966) (lf 1319065)) (node (lf 63225878470707) (lf 139104933028053) (lf 63225878470707) (lf 63225878470707)) (node (lf 811075) (lf 3162371) (lf 811075) (lf 811075))) (node (node (lf 14161240211) (lf 136903762026649) (lf 126456051843126) (lf 14161240211)) (node (lf 126456052375686) (lf 129758144315562) (lf 126456052375686) (lf 126456052375686)) (node (lf 101717107957927) (lf 4722911483303528562776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1646665) (lf 3277173) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1543626759) (lf 15906611405) (lf 102264782405656) (lf 1543626759)) (node (lf 1269787) (lf 50583441113120) (lf 15705071722) (lf 1269787)) (node (lf 1941693) (lf 7449960495) (lf 1941693) (lf 1941693)) (node (lf 103366643826858) (lf 8255135803) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11476885643) (lf 131955422757064) (lf 126454307012636) (lf 11476885643)) (node (lf 10805764239) (lf 4353927054535982596166) (lf 15704342614) (lf 10805764239)) (node (lf 1450159) (lf 134706483716275) (lf 1450159) (lf 1450159)) (node (lf 4228341807) (lf 1007735) (lf 4228341807) (lf 4228341807))) (node (node (lf 6493974569610265067656) (lf 16443416725) (lf 11677769774) (lf 6493974569610265067656)) (node (lf 10805813393) (lf 136355080093896) (lf 138553901154406) (lf 10805813393)) (node (lf 133603213598867) (lf 138555110105300) (lf 133603213598867) (lf 133603213598867)) (node (lf 1859779) (lf 3178789) (lf 1859779) (lf 1859779))) (node (node (lf 116558434312338) (lf 51133398278171) (lf 136351656640566) (lf 116558434312338)) (node (lf 58827831894059) (lf 139104396091627) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352037526) (lf 136905641238713) (lf 101167352037526) (lf 101167352037526)) (node (lf 14564335817) (lf 85771570872336) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 13355835527) (lf 495439944778072078) (lf 10201284632) (lf 13355835527)) (node (lf 12550643867) (lf 1859683) (lf 16913031292) (lf 12550643867)) (node (lf 4058562945784431853606) (lf 1974385) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 1548349) (lf 4722929499901061201980) (lf 1548349) (lf 1548349))) (node (node (lf 10537279629) (lf 63228026216531) (lf 136349911810076) (lf 10537279629)) (node (lf 87971266216078) (lf 127558852821190) (lf 16912449622) (lf 87971266216078)) (node (lf 132503030849681) (lf 133605831098546) (lf 132503030849681) (lf 132503030849681)) (node (lf 12416589985) (lf 909375) (lf 12416589985) (lf 12416589985))) (node (node (lf 7674638256168252833928) (lf 531473140380385302) (lf 133052584837166) (lf 7674638256168252833928)) (node (lf 1315106070263562274) (lf 4501501009324950700074) (lf 138554169589866) (lf 1315106070263562274)) (node (lf 133053390676114) (lf 8121147447) (lf 133053390676114) (lf 133053390676114)) (node (lf 1745097) (lf 3260741) (lf 1745097) (lf 1745097))) (node (node (lf 10268893331) (lf 549489187821797402) (lf 12482986042) (lf 10268893331)) (node (lf 15771984011) (lf 16980484331) (lf 15771984011) (lf 15771984011)) (node (lf 66524279136281) (lf 136905574121656) (lf 66524279136281) (lf 66524279136281)) (node (lf 1663051) (lf 9664315408) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1138823) (lf 112163810721930) (lf 131951059927056) (lf 1138823)) (node (lf 1253401) (lf 6241869853) (lf 136351925076026) (lf 1253401)) (node (lf 1450155) (lf 16980484301) (lf 1450155) (lf 1450155)) (node (lf 136351858475160) (lf 8389615707) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 109961364447366) (lf 5436465225) (lf 138548666662936) (lf 109961364447366)) (node (lf 121506572230805) (lf 133606435250403) (lf 15704342606) (lf 121506572230805)) (node (lf 96218744414351) (lf 132506990543024) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980091067) (lf 139104597278908) (lf 16980091067) (lf 16980091067))) (node (node (lf 43431850270727) (lf 14564368595) (lf 100067235512366) (lf 43431850270727)) (node (lf 2214797329) (lf 66528037642343) (lf 16643981402) (lf 2214797329)) (node (lf 1466419) (lf 139104933028083) (lf 1466419) (lf 1466419)) (node (lf 12349472928) (lf 8658034801) (lf 12349472928) (lf 12349472928))) (node (node (lf 12013723795) (lf 5973401625) (lf 12214452278) (lf 12013723795)) (node (lf 127005338427527) (lf 129207851638955) (lf 138554706460786) (lf 127005338427527)) (node (lf 4353710855362368126998) (lf 7986798647) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 56630687948871) (lf 3309923) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1597579) (lf 15906480331) (lf 85772107743256) (lf 1597579)) (node (lf 119309428007049) (lf 139103053652125) (lf 1597526) (lf 119309428007049)) (node (lf 1450125) (lf 7584210991) (lf 1450125) (lf 1450125)) (node (lf 4501284810151336165402) (lf 8255332411) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 10403045515) (lf 7583965201) (lf 10469621788) (lf 10403045515)) (node (lf 8117414157133615890572) (lf 827491) (lf 16912449614) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 4501537042520552914994) (lf 96218677297294) (lf 96218677297294)) (node (lf 16980091037) (lf 1056887) (lf 16980091037) (lf 16980091037))) (node (node (lf 11745222795) (lf 16443449557) (lf 11677581358) (lf 11745222795)) (node (lf 1319057) (lf 136904835915977) (lf 131956831289446) (lf 1319057)) (node (lf 102816619585683) (lf 138555110105330) (lf 102816619585683) (lf 102816619585683)) (node (lf 1630403) (lf 3187075) (lf 1630403) (lf 1630403))) (node (node (lf 14161436819) (lf 136903761928345) (lf 128655075131446) (lf 14161436819)) (node (lf 3825541159) (lf 129207784521898) (lf 3825541159) (lf 3825541159)) (node (lf 100617327796375) (lf 4722911483303528562744) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027399367) (lf 3342709) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 2617434119) (lf 44535523139655) (lf 13087473688) (lf 2617434119)) (node (lf 50031738724379) (lf 70374918914080) (lf 16107724912) (lf 50031738724379)) (node (lf 1062952877965000844) (lf 7449927759) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 103366643826842) (lf 2072701) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 13624369291) (lf 114912656949392) (lf 128653330300956) (lf 13624369291)) (node (lf 1319063) (lf 4353927054535982596134) (lf 16107044950) (lf 1319063)) (node (lf 16174686383) (lf 134156727894226) (lf 16174686383) (lf 16174686383)) (node (lf 4228309039) (lf 1007679) (lf 4228309039) (lf 4228309039))) (node (node (lf 7674566190327676371080) (lf 65426915254343) (lf 126455514972206) (lf 7674566190327676371080)) (node (lf 10805780625) (lf 136355549880520) (lf 131957099724906) (lf 10805780625)) (node (lf 102266796662930) (lf 8121147507) (lf 102266796662930) (lf 102266796662930)) (node (lf 11953940565911115726914) (lf 3326245) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 116558702747794) (lf 549489738181656650) (lf 138550679928886) (lf 116558702747794)) (node (lf 12550791339) (lf 132507057873101) (lf 12550791339) (lf 12550791339)) (node (lf 100617260679318) (lf 136905641107641) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638077641) (lf 95667175669776) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 11208417415) (lf 495439944778039310) (lf 126454038577176) (lf 11208417415)) (node (lf 12550627475) (lf 63229100089443) (lf 704590) (lf 12550627475)) (node (lf 4058562945784431853582) (lf 132507057856721) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 68723570860061) (lf 4722929499900524331068) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 918820095555379338) (lf 50033618214931) (lf 138548935098396) (lf 918820095555379338)) (node (lf 1318945) (lf 127558852821158) (lf 15435874394) (lf 1318945)) (node (lf 1450129) (lf 2007157) (lf 1450129) (lf 1450129)) (node (lf 103366442483872) (lf 576527830432464958) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 1204243) (lf 1777753) (lf 136351119769646) (lf 1204243)) (node (lf 1368103) (lf 4501501009324950503466) (lf 133057014022256) (lf 1368103)) (node (lf 4094107701) (lf 7986896999) (lf 4094107701) (lf 4094107701)) (node (lf 1745101) (lf 3293509) (lf 1745101) (lf 1745101))) (node (node (lf 10268893319) (lf 1810525) (lf 126456320278586) (lf 10268893319)) (node (lf 102816082649227) (lf 15906726093) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416639129) (lf 136905573990584) (lf 12416639129) (lf 12416639129)) (node (lf 50033081294923) (lf 9664380944) (lf 50033081294923) (lf 50033081294923))))) (node (node (node (node (lf 1204359) (lf 1679437) (lf 133050571571216) (lf 1204359)) (node (lf 101715094462613) (lf 68725718605853) (lf 138550948364346) (lf 101715094462613)) (node (lf 1548459) (lf 7584211051) (lf 1548459) (lf 1548459)) (node (lf 1531963) (lf 8389615675) (lf 1531963) (lf 1531963))) (node (node (lf 1812062219) (lf 7583965263) (lf 95667980976156) (lf 1812062219)) (node (lf 121506840682637) (lf 128658297348290) (lf 16107044942) (lf 121506840682637)) (node (lf 96768768688294) (lf 132506722107568) (lf 96768768688294) (lf 96768768688294)) (node (lf 139100906021021) (lf 139104060407996) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 43433863553039) (lf 14832804051) (lf 102266258800686) (lf 43433863553039)) (node (lf 1319069) (lf 108807751488355205353373736) (lf 16912449626) (lf 1319069)) (node (lf 32439284441139) (lf 136905641320661) (lf 32439284441139) (lf 32439284441139)) (node (lf 614467) (lf 1056889) (lf 614467) (lf 614467))) (node (node (lf 14161207443) (lf 66526426882073) (lf 12214517814) (lf 14161207443)) (node (lf 100067236438150) (lf 129758144512202) (lf 138555109113976) (lf 100067236438150)) (node (lf 4353710855362368028694) (lf 7986667575) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 47834057990151) (lf 3309929) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 1597587) (lf 14832771277) (lf 95667712540696) (lf 1597587)) (node (lf 7969714099905612644488) (lf 121510263619740) (lf 1597530) (lf 7969714099905612644488)) (node (lf 1941681) (lf 7449960551) (lf 1941681) (lf 1941681)) (node (lf 4501284809600976371738) (lf 8255266907) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 11476787339) (lf 132505178579089) (lf 10469687324) (lf 11476787339)) (node (lf 10805797007) (lf 958565) (lf 737366) (lf 10805797007)) (node (lf 1450033) (lf 4501537041969656250418) (lf 1450033) (lf 1450033)) (node (lf 16980091037) (lf 1056879) (lf 16980091037) (lf 16980091037))) (node (node (lf 11745222791) (lf 16443482325) (lf 11677646894) (lf 11745222791)) (node (lf 88521223381137) (lf 136905372803273) (lf 133056342933606) (lf 88521223381137)) (node (lf 133603213631667) (lf 136355885498580) (lf 133603213631667) (lf 133603213631667)) (node (lf 1663171) (lf 3326211) (lf 1663171) (lf 1663171))) (node (node (lf 86321931657363) (lf 119311240331416) (lf 131953610063926) (lf 86321931657363)) (node (lf 7046766631) (lf 1941613) (lf 7046766631) (lf 7046766631)) (node (lf 101167352135846) (lf 4722911483303528431672) (lf 101167352135846) (lf 101167352135846)) (node (lf 14564270279) (lf 3187075) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 10134610055) (lf 61028331806795) (lf 10201186328) (lf 10134610055)) (node (lf 10537361555) (lf 70374918848544) (lf 16241942642) (lf 10537361555)) (node (lf 1433647) (lf 7449927727) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 4722929499901061333084) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624500363) (lf 1728595) (lf 131951865233436) (lf 13624500363)) (node (lf 1319055) (lf 4353927053985891008550) (lf 16241279062) (lf 1319055)) (node (lf 11879702673) (lf 134156727894194) (lf 11879702673) (lf 11879702673)) (node (lf 12685090993) (lf 974959) (lf 12685090993) (lf 12685090993))) (node (node (lf 7674638256168252850316) (lf 531473140380483654) (lf 128654538260526) (lf 7674638256168252850316)) (node (lf 417827) (lf 1925227) (lf 133056611369066) (lf 417827)) (node (lf 133053390700723) (lf 8121147495) (lf 133053390700723) (lf 133053390700723)) (node (lf 1745091) (lf 3350935) (lf 1745091) (lf 1745091))) (node (node (lf 1237015) (lf 549489738181656602) (lf 12482887738) (lf 1237015)) (node (lf 15772016811) (lf 16175177963) (lf 15772016811) (lf 15772016811)) (node (lf 1515577) (lf 136904835801273) (lf 1515577) (lf 1515577)) (node (lf 15638143177) (lf 100065222246416) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 13355901063) (lf 495439394686681102) (lf 128653061865496) (lf 13355901063)) (node (lf 12550627467) (lf 106993846205060452603936802) (lf 737358) (lf 12550627467)) (node (lf 4058562945784431820814) (lf 132507057660081) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 1548475) (lf 139104664527037) (lf 1548475) (lf 1548475))) (node (node (lf 1171471) (lf 116562394103954) (lf 11677319203) (lf 1171471)) (node (lf 18143888220177) (lf 127558852591782) (lf 15704342618) (lf 18143888220177)) (node (lf 1974449) (lf 68727597867123) (lf 1974449) (lf 1974449)) (node (lf 12617973936) (lf 8658067577) (lf 12617973936) (lf 12617973936))) (node (node (lf 1812127763) (lf 5973401685) (lf 138550143057966) (lf 1812127763)) (node (lf 56628540203047) (lf 4501501008774590709802) (lf 136355548954736) (lf 56628540203047)) (node (lf 7852204085) (lf 7986896983) (lf 7852204085) (lf 7852204085)) (node (lf 116561924391106) (lf 3342661) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 12282175639) (lf 6241869909) (lf 128655343566906) (lf 12282175639)) (node (lf 129205167055019) (lf 139104396091597) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711622839) (lf 136904768684216) (lf 16711622839) (lf 16711622839)) (node (lf 58829979639883) (lf 9664413712) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 1597575) (lf 14027432139) (lf 136349106503696) (lf 1597575)) (node (lf 101715094462601) (lf 8389369885) (lf 639043) (lf 101715094462601)) (node (lf 1941675) (lf 7584211047) (lf 1941675) (lf 1941675)) (node (lf 4501284810151336230954) (lf 8255332459) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 2885804043) (lf 5436465169) (lf 100066027552796) (lf 2885804043)) (node (lf 6936696433977169445004) (lf 133056343859394) (lf 16241279054) (lf 6936696433977169445004)) (node (lf 96768768688270) (lf 1990771) (lf 96768768688270) (lf 96768768688270)) (node (lf 1548445) (lf 1139544861982818492) (lf 1548445) (lf 1548445))) (node (node (lf 9731956875) (lf 16443416787) (lf 11677491246) (lf 9731956875)) (node (lf 10805780625) (lf 136905372803303) (lf 16107044965) (lf 10805780625)) (node (lf 32439284424723) (lf 139104664576213) (lf 32439284424723) (lf 32439284424723)) (node (lf 680003) (lf 1056881) (lf 680003) (lf 680003))) (node (node (lf 12013756563) (lf 8120901657) (lf 12214550582) (lf 12013756563)) (node (lf 126455515504774) (lf 129758144512170) (lf 126455515504774) (lf 126455515504774)) (node (lf 4353710854812276670486) (lf 2039929) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 109964519030918) (lf 3285391) (lf 109964519030918) (lf 109964519030918)))) (node (node (node (lf 106662426919046) (lf 15906513101) (lf 100065759117336) (lf 106662426919046)) (node (lf 7969822190145161576596) (lf 70374918914128) (lf 15436636262) (lf 7969822190145161576596)) (node (lf 1548429) (lf 7449960527) (lf 1548429) (lf 1548429)) (node (lf 102816351084699) (lf 8255266875) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624270987) (lf 132505178546321) (lf 10469720092) (lf 13624270987)) (node (lf 1319067) (lf 1892455) (lf 15435874390) (lf 1319067)) (node (lf 62125695688721) (lf 134706483716307) (lf 62125695688721) (lf 62125695688721)) (node (lf 4228341815) (lf 1056831) (lf 4228341815) (lf 4228341815))) (node (node (lf 88520417992845) (lf 14832803989) (lf 11677679662) (lf 88520417992845)) (node (lf 10805813401) (lf 131957033582792) (lf 136354877866086) (lf 10805813401)) (node (lf 133602945163411) (lf 138554908754132) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728707) (lf 3350935) (lf 1728707) (lf 1728707))) (node (node (lf 117108525703317) (lf 51133398278219) (lf 133053121708086) (lf 117108525703317)) (node (lf 1400875) (lf 68727060930667) (lf 1400875) (lf 1400875)) (node (lf 101167352135830) (lf 4722911483302723125304) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638012103) (lf 83572547584016) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 11208351879) (lf 495439944778072134) (lf 10201251864) (lf 11208351879)) (node (lf 10537361547) (lf 70374650413088) (lf 16644595832) (lf 10537361547)) (node (lf 25841409253391) (lf 7449731119) (lf 25841409253391) (lf 25841409253391)) (node (lf 102816283967642) (lf 4722929499901061333052) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 86321394720907) (lf 50033618231379) (lf 133051376877596) (lf 86321394720907)) (node (lf 1237135) (lf 128108608643239) (lf 16643981398) (lf 1237135)) (node (lf 16174686383) (lf 134156727763122) (lf 16174686383) (lf 16174686383)) (node (lf 12685090977) (lf 974911) (lf 12685090977) (lf 12685090977))) (node (node (lf 7674638256168252850312) (lf 531473140380483606) (lf 131953073193006) (lf 7674638256168252850312)) (node (lf 811043) (lf 4501501009324950700106) (lf 136355146301546) (lf 811043)) (node (lf 133053122240658) (lf 8121147479) (lf 133053122240658) (lf 133053122240658)) (node (lf 1679561) (lf 3178821) (lf 1679561) (lf 1679561))) (node (node (lf 47832447000599) (lf 549489738181591066) (lf 12482953274) (lf 47832447000599)) (node (lf 15772115115) (lf 139104127639757) (lf 15772115115) (lf 15772115115)) (node (lf 31339772715033) (lf 136905574121688) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638012041) (lf 102264245534736) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 13356032135) (lf 1712209) (lf 131951596797976) (lf 13356032135)) (node (lf 837755303000948874) (lf 106994141352965631956762658) (lf 827470) (lf 837755303000948874)) (node (lf 4058562945234340462606) (lf 132506990739664) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 12685107357) (lf 139104597410012) (lf 12685107357) (lf 12685107357))) (node (node (lf 25839664226315) (lf 1744981) (lf 639011) (lf 25839664226315)) (node (lf 2214830105) (lf 127008761233574) (lf 16107044954) (lf 2214830105)) (node (lf 16174686353) (lf 112434676543674628493180980) (lf 16174686353) (lf 16174686353)) (node (lf 12617973920) (lf 8658067569) (lf 12617973920) (lf 12617973920))) (node (node (lf 10403094675) (lf 5973401673) (lf 102266795671606) (lf 10403094675)) (node (lf 100617059360903) (lf 130307900334283) (lf 138554572243056) (lf 100617059360903)) (node (lf 1499191) (lf 7986896951) (lf 1499191) (lf 1499191)) (node (lf 1630279) (lf 3318163) (lf 1630279) (lf 1630279))) (node (node (lf 12282159251) (lf 6241869901) (lf 131953878499386) (lf 12282159251)) (node (lf 129204361715851) (lf 16980517101) (lf 129204361715851) (lf 129204361715851)) (node (lf 136901614297241) (lf 8389615731) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033081278475) (lf 126453501706256) (lf 50033081278475) (lf 50033081278475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x894273c309042d 0xc1c18484a089d3 0x13b60f881dc89d7 0x114a277c3550561) (w 0x115a278c4cb0616 0xc1e2788307062a 0xae2278c0dd0569 0xd541b444f38546)) (q (w 0xe441dd44f58586 0x13e606e811889ef 0x13ee25f82830869 0x8ac27ec0c3052d) (w 0xe341c7847889ff 0xd541ab84ae8a03 0x133c1b084b68a07 0xd5c22645038a06))) (q (q (w 0xd94238450588b6 0xd64232450786ae 0x11a2284c507096e 0x133a285c35506b2) (w 0x142e285847106c6 0xa5a08dc0f10235 0x544007450d84c2 0x1446161836e8a1f)) (q (w 0x144e093802f05d1 0x145608281070741 0x3a28bc343066d 0x12c00745198916) (w 0x1212230c44308c2 0x3a28dc4790706 0x4240e1451d891a 0x4340e0451f837e)))) (q (q (q (w 0x148e0d483a50a43 0x149625c835709c9 0x6a4293c1310381 0x14ae1b284728a53) (w 0x1112296c19d08bd 0x14be22f81b30262 0x74a298c37f0731 0x6a40e0453387ae)) (q (w 0x14de29784850a6b 0x14e623b83570905 0xf3e06c83cf07a5 0xdea1e9c02b0255) (w 0x12c225453b8686 0x27404d851c8a7b 0x14fe09b81bc8a3b 0xb9a2a0c3430669))) (q (q (w 0xb1c26f45438546 0x8e413a454589a2 0x15261a183768a8f 0x115a2a5c3c508e1) (w 0x7022a6c453058e 0x15460d4854f827a 0x140423e83910979 0x72c0e882be8a03)) (q (w 0x3ec1e981948aa7 0x93c051807287a7 0x122400740a380be 0x15561e284ce849f) (w 0xc8c19081f305a1 0xd841ad84b48aaf 0xf1c1e284dc8ab3 0xcc17482a88ab7))))) (q (q (q (q (w 0x98422d400b8016 0x444174455d889a 0x3c40c5455f820a 0x5240c445618336) (w 0x1596002809e8ac7 0xf222b3c0f1023d 0x41e8856987da 0xf24000456b81b2)) (q (w 0xbbc1cd43c98796 0xf2e19d839685df 0x5922b6c14302c5 0x3c422d456f81b6) (w 0xcc17545718906 0x7cc11945738062 0xbaa2bac3210646 0xa322bbc02d005e))) (q (q (w 0x5240b04579849a 0x15f6178839e8af7 0x15fe0828109024d 0xe922c0c2ed063d) (w 0x1dc0b14583849a 0x161e19e84aa8b0b 0x7722c4c2d1063d 0xd3c1bb458b848a)) (q (w 0x163e0a181968b1b 0xdda195c1490655 0xa6416b4591859e 0x164e09681c285af) (w 0x74c000856907ad 0x5140a3856a87af 0x51e0c181be828b 0x4be1fd812f0239)))) (q (q (q (w 0x10b22b4c19d0329 0x79a2b5c4ad0126 0x934199459583da 0x166613182928b2f) (w 0x12fa2cdc3a308b9 0xe3425f459d8722 0x16860a683388b3f 0x151a2d1c3c10775)) (q (w 0x7fc1eb45a58722 0x7ac15e41fb83f6 0x4441cf41ff83e6 0x169e19d8368857b) (w 0x16a618482250431 0x6fa2d5c2c70649 0x8dc1eb45ad819e 0x43418f43d78476))) (q (q (w 0x7f416e45af864a 0x16ce18b83ba8b63 0xd422dac3550775 0x5a41be85b785f2) (w 0xaec199833901ca 0x16540ec81ef047a 0x165615182e703ce 0xd142dcc2f505a5)) (q (w 0x5a41bd85b88b77 0x16ec19983350486 0x112411e45b983ba 0x16f42db83328b7b) (w 0x3942dc81d90596 0xa8c22482b9057e 0xa041c183948b6f 0x8042ca85b68b73)))))) (q (q (q (q (q (w 0xa8c22482eb05ce 0x4040a942018012 0x2415182010672 0x165617a84568203) (w 0x157c0df45b7844a 0x16fe03b82588b7b 0x31c05c45c1881a 0x9622e1c047018f)) (q (w 0x157c29045c580ea 0x78c13285be8a43 0x404229840d089a 0x8c2132c44306b2) (w 0x14e0288053063a 0xa5c118c0bb0a41 0x17142e183f3044e 0x99422681e30aba))) (q (q (w 0xd9c225810108a6 0x1172132c44306b2 0xbd42c8431d85e2 0x110c1b182588a43) (w 0x9a403b840c8b87 0x96c22681e30b86 0x170e22183450a42 0xc7422b45c588a6)) (q (w 0x171e1e183bd063b 0x112c2e2845b04ca 0xf0418e42658202 0x9a42e0431d878e) (w 0xd8c1a2852104b6 0xa4a2e0c44308a6 0x113c21285c98506 0x25c21245cb812e)))) (q (q (q (w 0x8c42e545cd817e 0xe0c22e42318aba 0x78c2e082308b9f 0x114c2258265089a) (w 0x170c22d42318202 0x114c22582310b8e 0x3e410041018202 0x8c6140829281f3)) (q (w 0x5f41bc82c10561 0x9960f1831306c2 0x114c1a283330532 0x40407c844b089a) (w 0x11c06580b88b83 0x174611382968b87 0x96403a85c307e6 0x113422581e306c2))) (q (q (w 0x39c0b845d38aba 0xfcc061840d02f6 0x8c02940e78b86 0x2fc1f98425006e) (w 0x1f405b840d0186 0x174c0ed80bb01ce 0x3e422985c10047 0x6ac0df40378202)) (q (w 0x114c1a2826480a7 0x15742e540b781f2 0x10340bd85bc81cf 0x2dc07380bb0b9a) (w 0xc417582990896 0xc74080844d006e 0x6540cc8396806f 0x8c22940b782a6))))) (q (q (q (q (w 0xe0c05b845b0b8e 0xd1c22d845d0b8e 0xccc19c833b068a 0xcc16f844f0402) (w 0xbb40048037006a 0xde0f182588047 0x9a420680770896 0x14841b2845304b6)) (q (w 0xd14199844d0546 0xce41708196816f 0x13dc22740e78a1e 0x11140d7844b0626) (w 0x116c1ac844901ce 0xa041ca40e788a6 0x406143829281f3 0xd1c22e85b9089d))) (q (q (w 0x19c100c3370676 0x8c00782ed01ce 0xbaa05bc0b70892 0x53c10040e7820e) (w 0xa8c18e80b70886 0x8c00782ed01ce 0xc4c1dd40b78892 0x8c10180b681cf)) (q (w 0x1092011c1db0892 0xa04141845d034a 0x806140859b016f 0xa6422582650899) (w 0xd1422585c50666 0x3e422e426588a6 0x173c07cc33b068e 0x9ec1004397868e)))) (q (q (q (w 0x13de0cf85ac8403 0x534170855f0321 0xf740e942e18b42 0xac4161859487bb) (w 0x3e4199829906aa 0x113c17084450722 0x11340f1831305da 0xeea07cc4430896)) (q (w 0x16dc14742e1870a 0x54c17683970402 0xbb42278397066e 0x3e40af844b000a) (w 0x8c132845b0aba 0x112410140f988a6 0xc07c81db0403 0x7c15d40f98046))) (q (q (w 0xa8c19985bb0572 0x99418e80f884cb 0x13d422b40238046 0xc1c16184ee81f3) (w 0xa3a132c45308ae 0xe0c1dd43078502 0xe5e14c8264863b 0x85a07cc0f908a5)) (q (w 0x87c14744ef83c6 0x1656112828e89eb 0x112401182fb03b9 0x166e0f182548047) (w 0x11322d6c1f904e5 0x112a2dbc45306c2 0x16442dcc55d0b36 0xbec0ee8243048e))))))) (q (q (q (q (q (q (w 0x8c11a8449089a 0x148217dc5b708a6 0xbcc0ee82470486 0x16e4011844905f6) (w 0x8c2268361046a 0x1654225424388a6 0xbaa290c28105f7 0x16e6139810703f2)) (q (w 0x91415ec2bd0745 0xbde17b834303ba 0x90c15182350b71 0xbdc22e82810706) (w 0xbde22784490046 0xae415d801f03cd 0x16ee05d82968b73 0x9522dec2d30571))) (q (q (w 0x8d422685050aba 0xbdc2de81df0046 0x8e17a82430546 0xe7a121c27b051d) (w 0x7e417442f78686 0x604167837c8b83 0x165412d8263081a 0x112c22684570502)) (q (w 0x113c22b83c7059f 0x9ec12d82fa8b87 0x11741a182f70b22 0x115c01183c70b86) (w 0x170e1ed81d285f7 0xcca2e2c281089d 0x169c19945c786a2 0xb0c1aa83c30532)))) (q (q (q (w 0x78c132845708a6 0x116c229855d0896 0xc8a132c2fb089a 0x3b416242c3845a) (w 0x157a076c2b1056a 0xd0c17b83a10412 0x89c09f83f28563 0xb1627a8323051e)) (q (w 0xac422e82810782 0xac6011844903ba 0xf8c1f282a101d9 0x9740e983db07be) (w 0xd840f182b104be 0x111c2258313089a 0xb541938451087a 0xd9c18c820508a6))) (q (q (w 0x3b622481dd04ca 0xa3a102c2810529 0x6ac1d242b1878a 0x11741edc42505f7) (w 0x157415882810506 0x116c2c4821f041a 0x11240ee802301da 0x13a2076c44f04ca)) (q (w 0x604206426583c6 0xb1412d826306f6 0xd1401182cf0896 0xb3e140844d01da) (w 0xf961c8809304ed 0x68c2af844503f2 0xe8413d8289084a 0x8c167845d05ee))))) (q (q (q (q (w 0xe82167c0ed068a 0xd141e0845d0352 0x169c167844e8b4f 0x1622167c0ed0046) (w 0x111207cc0f909ea 0xd410145a7835e 0xcca2e5c2e705ca 0xe5e22981e3072e)) (q (w 0x9ec140839f08b9 0x113c2e7c2b10b9b 0x15741cb8589043e 0xb3c226845b0896) (w 0xa0407c43978046 0xd1c22e855d089e 0x116c1e283970676 0x3b601180ed059e))) (q (q (w 0x173a07cc27b0529 0x802167c589043e 0xb942a181db006a 0x80607680230546) (w 0x16e41b881030379 0x41419983a50b8e 0x8040ee82090a86 0x8c15182e50892)) (q (w 0xefc1dd40ed81da 0xe5e0c584448403 0xa9a2e7c17d06f5 0x18403942a783a2) (w 0x1ce0e7823c80c3 0x80a0f3c1cb03cd 0xab419f4203839a 0xab61568340847b)))) (q (q (q (w 0xa7214fc0d7053d 0x35c150429d81ae 0xa860bd852c81af 0x14ba19fc3c709fd) (w 0xe142b0434182f6 0x14b61c185a289ff 0x59a297c17b0a6d 0x7140fd4537835e)) (q (w 0x71e0e383d6838b 0x16fa0fdc3c7051d 0x98415843d784c6 0x61e680008563) (w 0x74a06cc3d101b1 0xfb41f041d387b2 0x74e1f381d2879b 0x21e8c3df0b85))) (q (q (w 0x72414f400187aa 0xa760e4829c853f 0xa7a06bc1c901ad 0xaac14e41c98556) (w 0x35e15580d6853b 0x3a14fc1d10549 0x123c00742a583a2 0xf56249800e8557)) (q (w 0x3a1ecc497001d 0x6c427f43df8922 0x2e018800a87c3 0xf5a018c3c10461) (w 0x1ac03943d786ca 0xc340fe84ee87cf 0x6bc0be844287db 0x124e1c683ba891f)))))) (q (q (q (q (q (w 0x64a277c2110645 0x15b227fc197020a 0x9142cb456182f2 0xcd412383388adb) (w 0x124e1878492848f 0x7022cbc30f0775 0x8d419b45a3834e 0x174e16385ae8b87)) (q (w 0x11122eac1a10749 0x24c13a448f891e 0x17661c483ba8baf 0x112c2edc3090775) (w 0x16f422945dd86a6 0x177e00b800e8b7b 0x17860f281e10389 0x172a2f1c59b08a5))) (q (q (w 0x8e42cd45e585e2 0x179e1c383ba8b37 0x16f60ef81e30b79 0x176a2eec5dd08ad) (w 0x11722f4c45b06a6 0x6740e045eb867a 0x115a2f7c13d0bdb 0x124c22a45f18bb6)) (q (w 0x17d617a83208be7 0x9ca2fbc59708a9 0xd341cf45f98712 0x112c28285f0873f) (w 0x17f62fb844a8bf7 0xf6a2ffc1ad0849 0xb3a1edc27b0506 0x8c22d82a3065e)))) (q (q (q (w 0xf6c2d642cf81da 0x3b411a82cf05ca 0x116422785fd0046 0xbea2fec45d0a0a) (w 0xa0c212827b05fa 0x1624106857c8c03 0xb922c4c2a3065e 0x17f42fd45ad8b5a)) (q (w 0x9ec05b83a48bf7 0x17f62ca8456816f 0x180e01180f705cd 0xcbc2c4858b0af9) (w 0x3b405b85fd0c06 0xe3422284550046 0x112c22485fb0722 0x162622c845d089e))) (q (q (w 0x9e4014805d0001 0x1772000c1fd05b6 0x41ee405d8712 0x9cc0f081e504fe) (w 0xc3c0fe825504ae 0xbc40ee8455047e 0x114422482ed05fa 0x8e41ed843d088e)) (q (w 0x112c22d83530712 0x9cc109828e847f 0x17411f821384aa 0xd4c225844d0472) (w 0x165a02ec38908b6 0x17422e423f8712 0x9e611c821280bb 0x176227805d0b11))))) (q (q (q (q (w 0xa26144828b03b9 0x3b415182350b59 0x1762ae805c87b7 0xb1622e82f10589) (w 0xda41ca82c10b01 0x87c1a982c5067a 0xd4c2ae85f7051e 0xb162f4845708b6)) (q (w 0x7021cac0bb0529 0x422a45818282 0x10f422382ed05e2 0x1740ec839e8003) (w 0x7940f083dd0002 0x113411c825704aa 0xd4c193844708a2 0x9f413f827b08b6))) (q (q (w 0x115c162828108ba 0xbea000c55d0bd2 0xc3c22a805d85e2 0xa0c22e84250002) (w 0x115c162827b0502 0x75c2e540018bd2 0xc8c0f98320858b 0xf762ae8594873f)) (q (w 0x8722c4c2a30b8d 0x7141e48277004a 0x35c12c82b50026 0x8841e8853307c6) (w 0x84c11b823b051e 0x114c009c31303c6 0x7640f4858901af 0x114416a82f10046)))) (q (q (q (w 0x422c843d088e 0x84c11a83dd08ae 0x87215ac55d089a 0x460f282590022) (w 0xa41118221038e 0x7f413b82db051e 0xbb415a8455061e 0x1134109843d08a2)) (q (w 0xa8c22941e58aba 0x75c0f485cb0026 0x114422482d501da 0x8d422c843d088e) (w 0x78c0e440138426 0x94014821d05ba 0x14cc1f180110792 0xa3c111822107a2))) (q (q (w 0x115418781fd04ee 0x8ec11b81e50026 0x111c228844d0426 0x14142ae8001087a) (w 0x9627984548027 0x8f2014c2a305c9 0x5761b4836f02ba 0x72612a826f09d1)) (q (w 0x116422984930049 0xfa40ae82c103c6 0x7240ef81e103a6 0xa0413f844708a2) (w 0xa8c2f2402584fa 0x18041dd830f08aa 0x115c22c844908a6 0x42ae844d004a)))))))) (q (q (q (q (q (q (q (w 0x4c140845d08b6 0xbc416d845482bb 0x6641cb41d385da 0x9c0e983a5016e) (w 0x85c10e8223038e 0x95413782710022 0x115c0ae831303c6 0x10f4228844d004a)) (q (w 0x117413f827b08b6 0x157400080130502 0xaea000c44f0a0a 0x7ea008c2bf03de) (w 0x89414b4013844a 0x9e0d08194804b 0xbc41d28109073d 0x180a0aec22508ae))) (q (q (w 0xec412a41c7859e 0x113c05b82b083a7 0x576076815d05f2 0x15f419782c50c05) (w 0x172a0f0c44905e2 0xa8c2de81d705f2 0x7840e981e308a6 0x116c224815d046a)) (q (w 0xe44222855d089a 0xe0c22e838908b2 0x4227838d08aa 0xa410485ca82bb) (w 0xcc41d040298546 0x69404c819303c3 0x75c0ec828d0b96 0x113c22482f1038e)))) (q (q (q (w 0x11540ae827b0bfa 0xe34222845908ba 0x113c1c883890706 0x65a000c0010aba) (w 0x8d42f1415d82ae 0x79607b82ea838f 0x7be0ce80f70329 0x8620fdc2c90b5d)) (q (w 0xa1c14a421d83fa 0x88e11282948443 0x114c073c35b01cd 0x8ee0be81bc846f) (w 0xaec15c801f01c9 0xc7c09f8232803f 0xb340ee413f8642 0xae40f685b8847b))) (q (q (w 0x9ac13481dc83db 0x9c60c081c284df 0x9f6124820d09d9 0x9fe0ec82cd0b19) (w 0xb1c1d281090641 0x6041be42b585e2 0xb2617c85d4858b 0x55e0ca806702ad)) (q (w 0xbd409f42cf8322 0x114c22b82c704fe 0x163209fc3130612 0x114c22b81db058e) (w 0x14b41898309027e 0x113c1ae845d0002 0x39a09fc44d08b2 0x40c2e040e78712))))) (q (q (q (q (w 0xb1c190827b0bf2 0xad611c82f1056a 0x17c216dc2f905f5 0xe24000835d056a) (w 0x113409f8459089e 0x11642278389046e 0xc4c184854c827f 0xad603b8442846f)) (q (w 0x115422c823f089d 0xd74226413f827e 0x4fc17dc459047f 0xe2413c844c827f) (w 0xa0409f825b08b2 0xb1c2fe431f889e 0x116411f831e865f 0xc7e11b83ba847f))) (q (q (w 0x422c844f0712 0x109413d805c86d3 0x113413c85f10506 0x96c22c844f0712) (w 0x17611f845d027e 0xda402e82a903d9 0x17609f844905f6 0x114a09fc35b0b35)) (q (w 0x1164227805d01ce 0x39e01183da80bb 0xec4140823f8b6e 0x7b213cc44f03ea) (w 0x16dc17dc4490546 0x9e602e827906d3 0xa041d882cb01cd 0x17400085b708ba)))) (q (q (q (w 0x114c151801e81cf 0xdf40be844306c6 0x9e402e800101ce 0x8fa073c44f08ba) (w 0xec40fa80230b9a 0xbda11fc34306d2 0x112416580230052 0x8fc1bb85b70047)) (q (w 0x174073844f0686 0xcbc22940298002 0x115c16385b681cf 0xa0412d80010026) (w 0x9e61408594847f 0x4197c17d06f1 0x9b40f881fa86d3 0xdcc198816f00fa))) (q (q (w 0xd942218369068a 0x96c13c845703da 0x114c000805d047e 0x112422e844d06c2) (w 0xa0c2ff83a280fb 0xcbc1b080e704f6 0x402e834304b6 0x1f422683650886)) (q (w 0x165412984e680fb 0x7f41638457044a 0x39e1b084530502 0x39c000817d06f9) (w 0x117422683650886 0x15b2073c4550002 0xbb410881dd05ae 0xb2c0d483a30742)))))) (q (q (q (q (q (w 0x5f4221836308a6 0x7f41d883b50892 0x1741a1837706f6 0x1f407384550002) (w 0x2014c44f0052 0x1f60148383063e 0x3b417d81e901ad 0x10f4223845105aa)) (q (w 0x84c11a805d064e 0x17dc06bc02904b6 0xe0c140844d00fa 0x39e22e844f0052) (w 0x7d401181c701d9 0x35a0e3c44d04b6 0x114c0f1825b0392 0xa407381c705f6))) (q (q (w 0x726226805d0002 0x9ac206814d0569 0x96411a80ed066e 0x96c1c881d3088a) (w 0x9ec2be845681db 0x78c07680d70392 0xa40e382fb08a6 0x17407380010686)) (q (w 0xa42f9844f089a 0xa41dd40d7889e 0x5f400f40e78706 0x114c22a82a306fa) (w 0x1f40738313061e 0x117406b800100ba 0x694146407d889e 0xbe41a182f70742)))) (q (q (q (w 0x8c2c881d703b2 0xe341c88455088a 0xc641a18377089e 0xddc11b80290776) (w 0x1f402e80d70686 0xbfc1d040238002 0x8c22b81a90053 0x402e807d0686)) (q (w 0xccc1f383348003 0x1760ce81bc8047 0x95203ec0c50849 0xd240ee40d78472) (w 0x3b617c83a081cf 0x5fe1be817f003d 0x71e11580c10529 0x6fa0e4c33d0a61))) (q (q (w 0x4440e041d382fa 0x7a609e81d78646 0x95a0fdc0c50381 0x422542138472) (w 0xe8c17e80e68003 0x112416681a9074a 0xbfc09e832281cf 0xf0422e83c708ae)) (q (w 0x8de0658232846b 0x8341d0824d03b9 0x7cc18d80e70352 0x4f419040e78892) (w 0x116c11a80e705fe 0x11741e38457078a 0xa0c13b40e78782 0x8fe04985a4846b))))) (q (q (q (q (w 0xe82000c0e70001 0x92c1a740e7821a 0xebc2dd424b86f2 0x5c403f815884a7) (w 0x3140df415982da 0xebc290844e84ab 0xaca12bc4570002 0xebc0e4426b8532)) (q (w 0xad6115829484f3 0x98c22642d787e6 0xebc06582d685f7 0x115c16bc0bb0002) (w 0xbf622e85c50a3e 0xa5218dc19d091d 0xfcc115831f8186 0xebc0c0813b081a))) (q (q (w 0xc6c0e085c50002 0x115c00082570aba 0xb5c143807c84af 0x117422b82fd04ae) (w 0x95e131829680fb 0xc216bc0fd032d 0x98c23242fd84ce 0xbbe1c082ee8637)) (q (w 0x392197c22707e9 0xc1a00bc0170242 0x4e40934121875a 0xc1e09981268273) (w 0xbac173820b0405 0x5460a88192866f 0x17e054805f0155 0x6421a4c0cb0385)))) (q (q (q (w 0xcba1a7c19500ce 0xcbe22184630092 0xf82109c35d0425 0x8a41fa43698126) (w 0x7f413b436f88da 0xdde07882d886e7 0xaca1bec0db0239 0x15bc15f42b38582)) (q (w 0xf260838126872f 0x65a1e8c2070465 0x18c007416b82d6 0xf760a9833887b7) (w 0x5c20aec0fb02b9 0x39415f43e181c2 0x846108828c87c7 0x163a1f3c3a30742))) (q (q (w 0x4f402e43e981de 0x111e191847e887b 0x5ca181c3030749 0xe820c7c12b031e) (w 0x54c17c84498346 0xd0c19a833300d6 0xb9c10582ea88a3 0xb861df82e08417)) (q (w 0xb9a229c3c70049 0xd94256445585ea 0xcc101448f88ce 0xb9c08882eb032a) (w 0x1ac0a980f70416 0x8d2019c333066a 0x6bc23342358766 0x6cc2d344e788f2))))))) (q (q (q (q (q (q (w 0xa840d8844289d3 0x9da274c17b09d2 0x8a422344ed8766 0x12c0934447843e) (w 0xac2ef44f381f6 0x702282c127024a 0x14c60ce85218192 0x13a629884e90a41)) (q (w 0x11bc0fe854308d5 0x3a413c8093046a 0x14231812509ce 0x118213cc28708e2) (w 0x45413c857f009a 0x11cc08881050332 0xa840d384270a6a 0x14c427480c90382))) (q (q (w 0xa5213cc17b0302 0x11d41fb80c1088e 0x10a414381270092 0xebc0d381050222) (w 0x6bc29780c90382 0x14c427480c904f2 0x6c4098844284f3 0x111e0bd82a1835e)) (q (w 0x9e211ac1fd0469 0x2dc0e344618262 0x264227842500fa 0x153c22b83af032a) (w 0x40c086813b07e6 0xa141d28472816f 0xba4235447184f6 0x6cc27681f903fa)))) (q (q (q (w 0x119c213847108c6 0x4340ca80910132 0x118405b81b30206 0x6e40da84470682) (w 0x141205bc17b04f2 0x3cc0fcc195069e 0xcd4123835084f3 0x111e026800e8683)) (q (w 0x872230c2270529 0xb3a10ec3b9044e 0x160c1a644718346 0x3d417c82e6869b) (w 0x3cc2bf819489d3 0x141610e83f489db 0xd2a290c0f30329 0x8ac252434b869a))) (q (q (w 0xa0c21d434d844e 0x2fc206452f8502 0x8a410d4531884a 0x15361d785d08a67) (w 0x118a2a7c2270441 0xfda282c46b0a0a 0x6bc23a847d043a 0xbc4190421d8a0a)) (q (w 0x49402680e88a0b 0x6cc233455d824e 0xa1c262456f889e 0x129a2bec52f085e) (w 0x14c414945838b0e 0x11940d9844c8b0f 0x162e08181c08b13 0x86a2c6c3430741))))) (q (q (q (q (w 0x40c0ca458f808a 0x165e0ce85918382 0x26421380bf0b91 0x103c23382630b2e) (w 0x165e2c480b7075e 0x10341d782630b0d 0x6cc04c8589016e 0x15bc21282830b2e)) (q (w 0x15be2cb81b30132 0x161e0d985ef00f9 0x161c0d0858b004d 0x6fa2b7c56f0b2e) (w 0x15be2b78587833a 0xfd22cbc04507e9 0x49a2cdc3f30366 0x2dc0c145a581e6))) (q (q (w 0x16b609881288b4f 0x15bc2d7c1310bd9 0x16de11582048adf 0xbaa2dec0fd066d) (w 0xcec2e142eb81fa 0xb6614c82d88b83 0xf6c00a801b0251 0x170e106828c87b7)) (q (w 0x11522e2c24d0512 0x76c11945c981ea 0xe842e283a48b97 0x173616383208b8b) (w 0x7722e8c3910bad 0x7d4169422f845e 0xc2c1dd437586ea 0x17760be805c8baf)))) (q (q (q (w 0x177e1e083c509c9 0x6bc20781af0635 0x178e0be851e8637 0x179613082630841) (w 0x12dc2f4c267082d 0xc6c2f185e58bca 0x17c60be85e48bdb 0x126a2f9c1fd09b1)) (q (w 0x10722fbc41504c6 0x6a40de45f984c6 0x15fc0de45fb8262 0xc6c2f880b50262) (w 0xb4092431b8bda 0x17b60708556805b 0x6c418d82fb0819 0xc6e064851e85f7))) (q (q (w 0xbee17d85f1816e 0x4a2289c0ff0a25 0x2bc276402d805a 0x23c030816e8bfb) (w 0x96c1318413016e 0x7542d0849501ae 0x146412781e3039e 0x26c155800f054a)) (q (w 0x38404c809d0a3a 0x17f41db856f0172 0x6040cf81be80c3 0x35e188811a811f) (w 0x17a208dc1d10551 0x33c047416f84c2 0x7261de81c8811f 0x88a12dc3bf05dd)))))) (q (q (q (q (q (w 0xe3c1bb4223878e 0xaa61e385da854b 0xa5a177c3050401 0xd641cb4377878a) (w 0xb9c01a8202872f 0xc44152403585ca 0x576004815c854b 0xbba110c3c10441)) (q (w 0xf1c1dd42ef8702 0x78c113858e877b 0x94e17d82528827 0x2dc28cc1a7037d) (w 0x30c060840f084e 0x94c17d83af052e 0x6c4221804907ea 0x15fc0e0451d835e))) (q (q (w 0x6c422182a10b1f 0x8ca150c51d035e 0xc2b2451d841e 0x176e0c181bc8acb) (w 0xdba150c2530541 0xa821b7c135026e 0xf2419145e9844a 0x110c1b785e908da)) (q (w 0xa8410f81af0362 0xa8419781af08c6 0x75a0d7c1af0362 0xebc08041d7843e) (w 0x12ac11384088543 0xfc4113842a865f 0xbec19782a106df 0x32c062832305fe)))) (q (q (q (w 0x75e0eb80bb043e 0x2e2221c3af051d 0x17a617d83af0b76 0x41c2bf823b0aad) (w 0x6bc09480e1024e 0x17fe0eb82528bfb 0x70c05b8531052d 0x6c40eb82fb075e)) (q (w 0x3142d141d78bfe 0x14c62fe81d783ae 0xb440be80b50385 0x494190839f01c2) (w 0x14c40d781050222 0x12ac0f184d085a3 0xb4405a81c08bfb 0xce20ebc1d70a62))) (q (q (w 0x78c299406980d2 0x1fc0a7817285a3 0x14ce05d854c8a63 0xfcc22582290bd1) (w 0x2cc082812708ae 0x75c0d880cb015e 0x6bc0be81c30476 0x6bc0be81c3016a)) (q (w 0x17a61a684028a9b 0xcfe206833f07e5 0xaee15d801105a5 0x3d408d814f088d) (w 0x15340eb81730576 0xb409281af0aa6 0x1fc007414f8252 0x4a4016814f002a))))) (q (q (q (q (w 0x6ea0a7c1af0aa6 0x4a40b880b1020a 0x144415540b1824a 0xebc02683d907aa) (w 0x15340eb82fb076e 0x4a4058853102ea 0x2c60d7814f005a 0xaae1db83af0a21)) (q (w 0x7021ecc17505f6 0xffc25082290b76 0xf6617d83af07b2 0x133c25b82d1080d) (w 0x15341dc83d90952 0x14cc0e042d1807a 0x1241688403094a 0x53c0eb82fb020a))) (q (q (w 0x2c40ac81250252 0x110a058c1af030a 0x7040d481a70afa 0x894254412985f6) (w 0x43c0e0414f89ba 0x89c201804900aa 0xaac0acc21f094a 0x70c0a7817505f6)) (q (w 0x53e0eb854d0252 0x53c0ac82250941 0x2c407081d70252 0x8ac1fc40b1835e) (w 0x17a405880cb044a 0x4a605880cb03ae 0x2c609482530161 0x1f2094c56d0045)))) (q (q (q (w 0x2c40d8839303ae 0x324065833e829f 0xbec0a7845d0a6a 0x6c405881d708ae) (w 0x14e06280528163 0xfca0a7c2fb0885 0x1c20acc22b0276 0x2ac02f80b704a2)) (q (w 0xa0c21280c500a6 0x1f413d83a7089e 0x53c084810b021a 0xc640d880b102b2) (w 0x1c609e80b080bf 0x6c4038805f08ad 0x177202fc0b10262 0xd1c2e14071827a))) (q (q (w 0xa140e4407d8646 0x53e17f83a48163 0x56617f834b0051 0x1720d7c1070321) (w 0x1dc10941b18262 0x7440e681e48393 0x796143822283af 0x6420e3c3af038d)) (q (w 0x17941494251829a 0xaae1a583a084a7 0xaaa168c1090059 0x43417342fb821a) (w 0x9d42e083988633 0x17c2b78410867f 0xe9e1848414868f 0xf6625080dd08c5))))))))) (q (q (q (q (q (q (q (q (w 0x11120c5c05f0315 0x35a1f9c00100be 0xb1c00f40d780be 0x6a409e81bc881b) (w 0x110e03b8536884b 0x111602f81b308bd 0x642223c38b0ac5 0x98c10944578342)) (q (w 0xdc4014451180ee 0x6a409e84250642 0xe1c23e453385fe 0xd8c26645358716) (w 0x5241af81628a6f 0x30405f83ee82c7 0x17c1af857a8a9b 0x158e1e283ba8aa7))) (q (q (w 0x702170c05f05c1 0x8e4195456d8196 0x15ee02f83ba8657 0x16ee1af83650969) (w 0x170618b83110945 0x7022e1c00902a5 0x5a409245dd826a 0x7542e341698322)) (q (w 0x11d20eac1d1039e 0x4e22e3c05f0ade 0x4ec0e041398092 0x78c189821a8bd3) (w 0x18061c484ac8bff 0x12ba301c0e10575 0x18161b185bb0546 0xa8c17683cb0065)))) (q (q (q (w 0x33c2d143cb8a86 0x182606d81248c0f 0x1822305c1310c0d 0x70c0ba8161020a) (w 0x182c20b46098382 0x17941bb460d885a 0xefc2db4377896e 0x4442e6855c8b6f)) (q (w 0x1846230849a8c1f 0xe14256856b067d 0x10b40cd82870782 0xdda309c0c5067f) (w 0x168c19f4377844e 0x184e09884770c26 0x10b41e082870c21 0x184606580c507f6))) (q (q (w 0x12d40a4805f0c11 0x184c2dd861108ee 0xfea304c4650262 0x163c21680490182) (w 0x168a303c0bb0c0e 0x1241fd46138176 0x184c21680bd0afe 0x4c40e08607082e)) (q (w 0xeea05ec6090176 0xddc1fd46078a12 0x18260d3852686ef 0xf042a74613818a) (w 0x49c024849b07f6 0x18442938131020a 0x1832293c613085a 0x1241fd80c30182))))) (q (q (q (q (w 0x54c03180670172 0x2f605e85270176 0xbfc1d2839f0511 0x149e1c884ac8513) (w 0x2e2120c2410559 0x17c223407580ea 0x111e1a183a2855b 0xef217bc11105ed)) (q (w 0x126c25683090722 0x4dc259850900be 0x184615a83fa8c1b 0x15b405d80c906ed) (w 0x183424d81a90382 0xdde23b80bd0972 0x70405a83c90749 0x2f425c81310352))) (q (q (w 0x15b405d86108793 0xf1c0d481310382 0xf2413d85330966 0x2f605e84b906ee) (w 0x11341bbc3170935 0xa9617682a48793 0x5240c3c05f030d 0x62e1c2818a8c1b)) (q (w 0x64062801d0171 0x4415f856b03ce 0xeea008c0910546 0x17c1e0838506ee) (w 0x12e423b80bd089a 0x168a00ec5090033 0x96c25981e7827a 0xafe256856b0502)))) (q (q (q (w 0x2e2308c0c50ad5 0x19400bc5a3002e 0xce412380730ad6 0xd8c25780110c0a) (w 0x12c2032c09108ca 0x5a039c611057e 0x1940a9856b00c6 0xd8c25784770022)) (q (w 0xc7a008c09108ca 0x2a41fd822b04f6 0x4f4085813b0966 0x6fc2168181082e) (w 0x1cc0cc819b0382 0x11dc04886110022 0x6400e84b90782 0x6240a1833e8023))) (q (q (w 0x17c062842d0336 0xf2c2584017870a 0x11340c580ef01e2 0xd8c25783c1070a) (w 0x16dc256406388ca 0x4ec25983fb0186 0x6fc0c08417027a 0x5c03181990382)) (q (w 0x2f423b80190022 0x1d2008c01d0972 0x5e08e8167007a 0x79c259830b05c1) (w 0x16ec308856b0033 0x6200ec4b5055a 0x740cd842d018a 0x119423b80110b76)))))) (q (q (q (q (q (w 0x4625c80bd089a 0xcb200cc0bd0791 0xfac14e83290482 0x7606c83cf079a) (w 0xeea031c2a308a1 0x142423b805f0032 0x163200cc4b7078a 0x19614c81a9054a)) (q (w 0x1ce02f8563096d 0xccc03ac06b02a5 0xef425940a98a82 0xd8c18a80730a66) (w 0x1134232847700be 0x2a2039c011017a 0x18c1a184b100ca 0x4405e844d08ee))) (q (q (w 0x18e03984af0032 0xddc23b83c70af5 0x14cc25980bd089a 0x16ea008c0110032) (w 0x149c232801100c6 0xbc4191401188ee 0x40c08682e88033 0xc94180823c80c7)) (q (w 0x8b411740658646 0xe7c1e882e880e7 0x3d417a81390646 0x5b401683da8153) (w 0x1712016c0e107c2 0x2a205ec323073e 0xd4c25a40a98266 0x3e607c83a481b3)))) (q (q (q (w 0x12f208ec1a90bd1 0x12a2099c3810706 0x4e6149826108c2 0x13820b6c37f0981) (w 0xa4a0c4c35706ba 0x41c0ca418b8afa 0xd941ae846e845b 0x5b61c1816c845f)) (q (w 0x173211ec1e309e1 0xa52120c1110212 0xe2426242478afa 0x984203429d89c6) (w 0x129209cc1390526 0x1432152c30f060a 0x1432156c43906de 0xab414384e5065e))) (q (q (w 0x89420141398272 0x15a2156c34d07f2 0xa7202ec05d0206 0xc54250416d82da) (w 0xd94236429d862e 0xb86113849c857f 0xde412481f504d9 0x114c236430186f6)) (q (w 0xc9607b8454863f 0x84622382110b19 0xca61c4838d09a9 0x68c0d7432d8776) (w 0x55e0838156835f 0xa5a116c1a30459 0xab414a4339855a 0x12741c684a2867f))))) (q (q (q (q (w 0x53e0d1814e869b 0xd4e18b830b0949 0x64c0a6822d0555 0xa041fe41938346) (w 0x834119422d8812 0x13121dec39f0646 0x14041dd4385870a 0x55e0ab81ae8793)) (q (w 0x6be0e881cb0571 0x84629d82690421 0xca425e83870981 0xe7c1e8832284d3) (w 0xf2e1c584a68653 0xa2e0d6828b0605 0x135a181c3910709 0x74401a43858ae2))) (q (q (w 0x62406c84b6879b 0x62617982c281b3 0x4cc262838d09b1 0xb0e2e083ba8267) (w 0x8f2179c59f09a5 0x8341e6423d86ca 0xbc40f983a50b8a 0x5a00cc5050032)) (q (w 0xeea00bc11907d2 0x14ac25c411986a6 0x12bc1ae84cc83e7 0x44419043cd8ab2) (w 0x136414084bc879f 0xf6e08282e687a3 0x1d619980750669 0xcd6151811107b5)))) (q (q (q (w 0xe92105c20b03b9 0xf6c01a82e50412 0x7840c8403585e2 0x5fa0f0c2e305be) (w 0x3240df417f83da 0xd7c1ad846883db 0xb8c29b846e85c7 0xb0e161800085c7)) (q (w 0xe3c26a42e585c6 0xb92178c5350902 0xea42d8435b84d2 0x3c414d84a507b7) (w 0xf1c23f84bf078e 0xfa60d081ec87c3 0x136c26584d307c2 0xf861e385c10a66))) (q (q (w 0xa6c1e283db0951 0xfa41e285710986 0xf842aa84d709c2 0xd6c00085c1078a) (w 0x170417883ba86b7 0x55c15543db85c6 0x6a40ac41578342 0x55c1ed855b07c3)) (q (w 0x55e000835b0302 0x1362125c24b0589 0x55c172837f070e 0x3242c98016858b) (w 0xe040fe82770122 0x10dc06e82870982 0x133425384d509c6 0xf6c27b82c508de))))))) (q (q (q (q (q (q (w 0x55c17180010b82 0x9de08182ce802f 0xb960cf80cf0382 0x13fc04883730981) (w 0x50c1728437050e 0x138c06e838102c2 0x11bc26684a709aa 0x5c0ba83db058a)) (q (w 0x5e0ab82e30002 0x37414d82b30495 0x11cc26884e309b2 0x60417185c10782) (w 0x40ab80170bbe 0x55e14183e4802f 0x420b0c2f10585 0xbea0b0c161045e))) (q (q (w 0x6840e081bf0302 0xa6e0b0824b8192 0x8e413a80910b21 0xa040ce80c90962) (w 0x179c25e84d906fe 0x42e081610536 0x8bc1af846482c3 0xcb4260416182c2)) (q (w 0x17040b0846f0b76 0x14cc26b41618002 0x156a117c4d909a6 0x6ac029818102b2) (w 0x13ec1f2847e80a7 0x55c21c4275886a 0x14c13a85330906 0x5fa029c3c5078e)))) (q (q (q (w 0xabc24c85df0a8a 0x12a20abc3c1078e 0x14c0fe84a50a66 0x46c1e283c702ae) (w 0xf141e0822f002e 0x12fa029c161078e 0xf1c0ab84c30a66 0x5c0b08053078a)) (q (w 0x92c0ab40538236 0x46c00b805302c2 0x170428583ba802f 0x11d41c784a280a7) (w 0x78c130825882af 0x5fe0d481be82c3 0x181c064824b8302 0x9d628080010b82))) (q (q (w 0x3242a8824b0ab5 0x1142ff424b84ea 0x132420084b104eb 0xff413a84ac8537) (w 0xd3414d838d0976 0x232029c2ad00a6 0xb4c07281f70036 0x14c00f82bb06ea)) (q (w 0x115c22480a30662 0x4ec081810d0ad2 0x7040c085ef0a46 0x6e0d08001037e) (w 0x4f417f83bd029d 0x5c064801a80a7 0x34c0e0401b8496 0x14e0d0813d00a6))))) (q (q (q (q (w 0x156c0c0808f0421 0x92c0d0801b00a6 0x4f41384017802e 0x10e41b484c28037) (w 0x14e24184d709ca 0x42e085090791 0x28e064801b011f 0x28c2ef80c90035)) (q (w 0x424138401b802e 0x137a051c181037e 0x23a072c3c70782 0x5c00d80e50146) (w 0x11fc07884d2811f 0xab40728246829f 0x2ec06780d303ef 0x6e00b801b011e))) (q (q (w 0x6c047c0c90bdd 0x181c0c085868423 0x407285c10266 0x6e00b82110036) (w 0x33c06982ad048d 0x844072801b0176 0x3240e14017802e 0xc6a067c17b0037)) (q (w 0x5e00b821182f6 0x15bc123c44507e5 0x5a13ac0c90497 0xc0c28d40178be2) (w 0x157a159c3bb0537 0x2e215dc2f50652 0x11c0058051010e 0x11542ab82030546)))) (q (q (q (w 0xbd4082810f0abe 0x6040a0856d0312 0xaec0e0400b8192 0xc6c064800b027a) (w 0x101a023c0170017 0xa3c13084390182 0xaca028c2ad0272 0x32428481c10352)) (q (w 0x156c13a800106a6 0x21e18d8181008e 0x2e2087c5090231 0x25c01780a7010a) (w 0xa2c14d810e805f 0x9d4000802f0406 0x6d40dc80470ab6 0xc6c031810b0302))) (q (q (w 0x15e2017c017010e 0xacc29183a10412 0x14240868063005e 0x9d40008353002e) (w 0x6e40c080470ab6 0xbe18d8087036a 0xba023c38307f9 0x3242c34085811e)) (q (w 0x3041114087805e 0x12cc216849b07f6 0xcdc0f0857d00a2 0x274167813b00c6) (w 0x7bc07b81c10132 0x6042ad80c9033a 0x2140178017010e 0xbe0238408802f)))))) (q (q (q (q (q (w 0x17a200bc211002d 0xe442404047833a 0xe2c26040518712 0x1042028c05108f2) (w 0x117a031c4190722 0x132a042c4670722 0x99c254408783c6 0x3442f4408f882a)) (q (w 0xbfc09e8574812f 0x3460d5828b012e 0x3e2085c2670905 0x34407cc10d055a) (w 0x99c1f7410f8356 0xa540478227080e 0x1f41d241198526 0xbfc014813d02b2))) (q (q (w 0x4ec2b640298352 0x31408781c080fb 0xce2087c1a900fa 0x8ea014c5e50052) (w 0xa40be842501f2 0x5c0d4807d021e 0x30c1fd4029822a 0x90c29140f9882e)) (q (w 0x5f42f280d1055a 0x4ec05d8115002e 0xa405d81ab0382 0x102c06183f081a3) (w 0x6a403e410f8a9a 0x5c068810f0273 0x2ec0bf8029022a 0x25c11640298052)))) (q (q (q (w 0x34614b8293044e 0x566211826709c9 0xff2085c10b0821 0xa1c255417f812e) (w 0xa0419741898856 0x5620f0c2970526 0x12e208cc1190502 0x7820acc42304c6)) (q (w 0x79420f41198232 0x15f411141e18816 0x5640f082630966 0x3140be851883c3) (w 0x69c113817e83df 0x5c2f28297093a 0x69c068417f822a 0x45400b85e50956))) (q (q (w 0x5c2f2817f0462 0xc8a068c1ef022a 0x76c08481c3046e 0x173c1bc81f504da) (w 0xe641cd833b05da 0x62a0bfc19902fa 0x98c20d41ef81a2 0x4f40bf823a83eb)) (q (w 0x5c14d81ef02b2 0x1c4068857d022a 0x15f408a801704a6 0xd5c256407181a2) (w 0xda4258417f8986 0x7842fb4203885a 0x34408a801703de 0xd5c101407180e2))))) (q (q (q (q (w 0x5fc292853900a6 0x1c405d85e280a7 0x105405f842a81a3 0x1c405d851e82ff) (w 0x1064140842283c3 0xab4147822d0186 0x70409e807d0bca 0x7be08a80170176)) (q (w 0x4442be84f50645 0x45400b85e5034e 0x150c029420383de 0x2fc21a40538a06) (w 0x14c06c4211883e 0x4140bf82110552 0x6d410181a70222 0xa6c06881e103de))) (q (q (w 0x14e0388115002e 0x43c068c0990329 0x2ec0e0807d0206 0x5c0298195833a) (w 0x172029c071022a 0x6d60df805d815e 0xfdc04bc1a7012d 0x104405f80c30852)) (q (w 0x45400b8071032a 0xa6014805300be 0x14e24280f109b1 0x1272038c1a901d9) (w 0x11fa076c4750722 0xd2c03840f18b3a 0x12ca0f0c1a905f2 0x12c20f7c41f04c6)))) (q (q (q (w 0x98c23b42038bf2 0x98c21642238822 0xaa40bf422d8816 0x702118c2930422) (w 0x12a211bc13d079e 0x632121c407008a 0x14cc1f0418d80be 0x99e18b841284a7)) (q (w 0xcaa11ec3130479 0xf141b6426d8712 0x35606a814484eb 0x8020a2c3110acd) (w 0x17c0b1428b86fe 0x9b61b2826c82c7 0x172a0d6c1ad0511 0x67403e41d983b2))) (q (q (w 0xfdc06184108513 0x10141c583f68567 0xfdc1c883fc8577 0x2c60cd80b08587) (w 0x66e23c82850851 0x96410981e30975 0x6842c58250858b 0x10c404984ba84a3)) (q (w 0x132c18984a485a7 0x75c0fc42e389d6 0xc4c25541d781fa 0xbc614084ba85cb) (w 0x69c181c1310379 0xca60bd81c28637 0x1342195c30f0941 0xe4425d42e585ca)))))))) (q (q (q (q (q (q (q (w 0xa0c261432d88f6 0x70412882fa8663 0x4c401642518342 0x27404d83d4805b) (w 0xce61e5847485f7 0x1322053c0cd014d 0xc4c251432b8656 0xff2186c32b061a)) (q (w 0x19c03442e185c2 0x1a62f5845880cf 0x70a195c0db0aa5 0x1dc0b1434b8306) (w 0x73c00683dc869b 0xc24269435b83a2 0x17c18e4369854a 0x12f4187849c86e7))) (q (q (w 0x83610684ee86eb 0xa9615283690945 0xda6250836308c5 0x12a21b1c36307e9) (w 0xf141c24379878a 0x10ac154843486ff 0xffc06e83f4870b 0xe261e084aa870f)) (q (w 0x12a21c5c13704f1 0xb441e943918b06 0x136c29984e285a3 0x54a1ccc3c70782) (w 0xf921cdc1bd033a 0x192142c1fd050a 0x3cc2384065827a 0x125401683cc877b)))) (q (q (q (w 0xedc1d580290002 0x3642dd846f02fa 0xf2617a85cc805b 0x129a1e5c02d0775) (w 0xf1c2eb43d38b66 0xf6e1e183ba87ab 0x1202016c02d07a5 0x13821e9c05f0ade)) (q (w 0x1821ccc3c50732 0xf418340e381c6 0xf760d28446860f 0x11f21f0c1490319) (w 0x6bc2dc43e58ba2 0x7ac15c43e9858e 0xbbc25541eb8b72 0xfae15b81248573))) (q (q (w 0x105a194c3290021 0x10b40e1817b017e 0x2ec00880970282 0x104c05d80468827) (w 0x105c09a83288827 0x4401480bf0002 0x25c216847700be 0x2ec08e84b9077e)) (q (w 0x12b208ec4130966 0x11c08e431d863a 0x182c00b40478176 0x30407c842d023b) (w 0x232023c04707f6 0x16402b80a1002a 0xd9423540158042 0xf7421640218962))))) (q (q (q (q (w 0x9ec14082830972 0x67409881f880af 0x286245808d81e6 0x118407cc28907f5) (w 0x11c247849b00ae 0x142423285bb0756 0x28400840578022 0x12e41c082008653)) (q (w 0xc2c19a84b10342 0x15c1948589089a 0x15c17742018022 0xf1c15a43358b12) (w 0x9ec14483fb056b 0x12c419a84b9088e 0xcd61008011008e 0xd3c18c83710735))) (q (q (w 0x3dc019801f0322 0x80400883350546 0x16b2050c0110142 0x162405980b501c6) (w 0xf6a100c0110ade 0x12b219ac4b1060a 0x12c425b8335071a 0x806050820100ae)) (q (w 0x126c00b85e50049 0x28425b83c3008e 0x44408681d6804b 0x9407e85430143) (w 0x3e2012c0110402 0x1134008849b008a 0x4bc144801081f3 0x162423280dd01f2)))) (q (q (q (w 0x113207cc44d0616 0x162402b860107aa 0x3e42578025096a 0x4342c682ce804b) (w 0x92097c10301f3 0x38c09540258652 0x109400b818281c7 0x440d0848b0716)) (q (w 0x75e01284b30a66 0x1482100c19d0021 0x15bc2c48329815e 0xc7219ac2010022) (w 0x12e41e0805706ee 0x202bc33503ae 0x12cc24580570716 0xcd41008011004a))) (q (q (w 0x9618a84f88023 0x103a02bc0e90255 0xcda074c427017e 0x6740b441d78546) (w 0x5a60d8813101e6 0xf5a100c2570821 0xb24028431583c6 0x342164c26902da)) (q (w 0x934104828d034a 0x3dc17c83a105d2 0x9a40b680510346 0x114c25f40518592) (w 0x5b612483e681a3 0x12aa069c0d300b1 0x98c1f741a38b52 0x926109849c834b)))))) (q (q (q (q (q (w 0x7bc10942c5858a 0xc761e380288593 0xdb20dac19d0369 0x364014845b00d2) (w 0x5d40be85df0bca 0x5a400b814d036a 0x64c057825080d3 0x5f402e81d2829b)) (q (w 0x1760ce8069029a 0x162a034c0fd05cd 0x13fc0ce8191015e 0xf14149405d80ba) (w 0x53405d8528829b 0x9ec2fd817b0bca 0xcfa0a6c1a9074a 0x2d40934169878a))) (q (q (w 0x64e2948131020e 0x156c149414d829a 0x179413d85290176 0x5ec0d48193074a) (w 0x83414641b58bf6 0xe9412681b5035a 0x4c40d481930742 0x4620a6c14d092e)) (q (w 0x5342ef84c30192 0x147a08cc0cb0176 0x4042f2819382f6 0x40621c84e50bbe) (w 0x101c0bd81350691 0x40405f80c10842 0x53430984390232 0x46605d81928203)))) (q (q (q (w 0x4d6024857f0bb9 0x182405d8119021e 0x15fa08cc3f30176 0x70c0de817b816a) (w 0x1240b441938262 0x4442bf81250bda 0x18240e0857d020a 0x3140c541698262)) (q (w 0x177c067816f02d2 0x464098814d0202 0x17da067c05d07e6 0x4660f78101844a) (w 0x33a0a6c17d0325 0xd22067c14d022a 0x1141be414d8276 0x100c2528171025a))) (q (q (w 0x6a409c80b30476 0xebc1d6831d01ca 0x33c1f980290a3e 0xa4209cc17d00ba) (w 0x3140ac857d065e 0x2ec09c8425029a 0x5f401483c10a3e 0x33c00b805d07e6)) (q (w 0xfcc2ef80288273 0x8ca0a6c05d019e 0xe7c19183a5041a 0x4f42b6814d05fe) (w 0x5a40d4814c82d3 0x156c014414d8272 0x17406783f3029a 0x14cc1c4405d8272))))) (q (q (q (q (w 0x88c2df40cf86f2 0x62414a41398822 0x163408381f8829b 0x5340af81a1077a) (w 0x11d424483af0262 0xab406280bb00be 0x5360af85c70196 0xab40a6808f052d)) (q (w 0x32406580bb075e 0x922047c15f0b8e 0x442fb84a700ee 0x134056824f02a2) (w 0x32420a85a5033a 0x4dc279815f0b8e 0x112c047805f08ea 0xebc014408f8366))) (q (q (w 0xa6047844b08c6 0x63a047c08f08c5 0x122404d800f01be 0xa4047805f08ea) (w 0x17c23a802909da 0xa4091819681bf 0x52c0b9805f08ea 0x23c02f84750136)) (q (w 0xa406f804d049e 0x14f403082d08137 0xa408a809b0006 0x4aa030c05f08ea) (w 0x14f402f847501f6 0x184040807f049e 0x5ac0148115011e 0x1fc127809d01f6)))) (q (q (q (w 0x23c23a80610102 0x39a014c05f0052 0xe3c20040618686 0xd0c199407f87ee) (w 0x960d980248103 0x512047c2350051 0x284034409b80be 0x2861ae85d880d3)) (q (w 0x5206fc1af03d5 0xd8401b4015819a 0x336084812e806f 0x49a07dc3c30b69) (w 0xc2c07d412381fa 0x12341c6849081f7 0x4be098858e8257 0x8b20a2c0450805))) (q (q (w 0x52e14b81590442 0x10620a6c2630061 0xa5413181590502 0x170c1a04151852e) (w 0x3d403484e903ae 0x5a615185c90c06 0x5ae2bb8319024d 0x15720b7c0f503ad)) (q (w 0xd8c1ff417181ea 0x5ae0b5833682e7 0xf040bec5f30989 0x68a067c0e5019e) (w 0x5f625584df02fa 0x626254845309b9 0x111a0c5c21f0ba5 0xa04255418f85ee))))))) (q (q (q (q (q (q (w 0xc4c2674193893a 0x21c25241978952 0x68e02e8010810f 0x6b617c855f0b19) (w 0x14020d7c0c904e1 0x6b6028829b035a 0x16320dac55d002d 0x6b428082df0352)) (q (w 0x14414d83430252 0x4a6028829b031e 0x6b61ff85ff07f1 0x74e215830f0865) (w 0x7ae02e81ab028d 0xa5c1b7828305c1 0x1dc01b41f98526 0x314065836e806f))) (q (q (w 0x886193827e841b 0xf04149826307f5 0x2ec06483ef050e 0x124c1b283fa844b) (w 0xfd411283c10ade 0xa141fb422580ba 0x83c2d54225844a 0xa8c033420f8b9a)) (q (w 0x8d628782d680cf 0x108a11dc22709f9 0x8ba124c4190706 0x1572117c3c50782) (w 0x93629f8137020a 0x42127c46107e1 0x38a128c15f06ca 0x2ce07e80b50166)))) (q (q (q (w 0x32c2be84610b35 0xebc12580bb018a 0x38e02e80290726 0x3f61d780bf0b31) (w 0x13403d85650171 0x19c2b9809e80f7 0x2cc2b740678546 0x3f42f88410813f)) (q (w 0x17404f828100be 0x3f420d40b381c6 0x2cc23d856f0192 0x44140805d00be) (w 0x27c21840b380ba 0x27e02e856f018a 0x10a4062860901c5 0x2cc071805f013e))) (q (q (w 0xedc02f8138813f 0x78c02f845f0be2 0xa404f805d0022 0x3f609882708167) (w 0x8d209cc1310245 0x16f415380ad03a2 0x15bc09c804b009a 0x17404f82af0166)) (q (w 0x414307404d81c6 0x10a41138224813f 0x11ec0fd856d07da 0x4c23f82c7013e) (w 0x44026847d0052 0xa04071805d0262 0x4e02f80b70446 0x32c08383070439))))) (q (q (q (q (w 0x4c402e82370642 0x2cc2ca847e8167 0x2dc14082230026 0x17c02680e3075e) (w 0x71c11240138052 0x4c4214819b0692 0x4c07180290636 0x2ce02f804d08fa)) (q (w 0x11fc09b83cf0a7d 0x4c071805f0166 0x174163824c8273 0x66c059847e8337) (w 0x17c07180130272 0x10a408582a08027 0x70c05d80c50192 0x38c098801300be))) (q (q (w 0x4c02e85a68167 0x1dc00840138166 0xa411284008167 0x4c2b780cb009a) (w 0xa41d7846100ba 0x15bc062857d0176 0x93c1c9805d0026 0x32c05d8029075e)) (q (w 0x4c2b780c50afa 0x60a026c39300ba 0x5ec29f40e38192 0xf040a5410b8386) (w 0x2ec06281398726 0x5ee1e082048297 0x27c2c581810295 0x15740838323043e)))) (q (q (q (w 0x27e085805d058e 0x101426082830569 0x2ec06280cb086e 0x1352085c05d07a6) (w 0x2b42608123011e 0x10dc02f84810122 0x116409b83d3018a 0x136c02e846f0366)) (q (w 0x3cc240408f8216 0x153c27140ad80be 0x10dc20280ad004e 0xf4c05d80c50196) (w 0x120401483af00ba 0x11ba013c08f00be 0x9c22c81b300ba 0xb2047c3cb004f))) (q (q (w 0xe6422c8051004e 0xb61cc808e804f 0xb2047c50d09c1 0xb625380510612) (w 0x2b62e982c701bd 0x135405683ed0999 0x129c01380a90236 0x10da056c4b50982)) (q (w 0x9c05d80c10c12 0x136c056808e81bf 0xe6425a80df005a 0x6a016c4a7044e) (w 0x32c097401b826e 0x9c01684050092 0xb606e809a804f 0xf1c2108533083d)))))) (q (q (q (q (q (w 0xf04211808f878a 0x2b60d082788137 0x73c040805d01c5 0x6f40e080ad03a2) (w 0xbaa056c1310342 0xef206fc1d1039a 0x11b2056c05d015a 0xab41ca40e3878e)) (q (w 0xf1c28884be81e7 0xa2407980e3011e 0x9ec12980270022 0x40c0de82ab0302) (w 0x41c2ea81a10b16 0x176a047c05d08e2 0x17428a81030686 0x3340a340f38342))) (q (q (w 0x42e0d0805d0382 0x42a056c0ad002d 0x2b40798569015e 0xf1c25f408f811e) (w 0x3ce0ff8232815b 0xdfc29983c7029d 0xf1c117410b87e6 0x42c1e080528247)) (q (w 0x3e40e04053822a 0x17bc072855b0342 0x3e6077805d00a6 0x1342085c08f01c9) (w 0xf04204414b8782 0x3bc0578568829f 0x11ca029c0f900a6 0x392057c05d0782)))) (q (q (q (w 0x17413b40f9827a 0x156c030815500c2 0x66e07c813d00ba 0xeac06485850135) (w 0x440ba854b075e 0x7040a1853300ba 0x2020e3c19b037a 0x42c0a9806b05b2)) (q (w 0xeb41d4858d05da 0x1ae2ad805d0246 0x71c035808f02a9 0xe22035c05300ba) (w 0x32c0a78081808a 0x54e035819b0382 0x47e1d783ad023d 0x52c2e9820f01e5))) (q (q (w 0x54c08f80db01ba 0x3942ef80af0196 0x1ac0cd80530382 0x36e1e2848280d7) (w 0x392079c3c10909 0x61c06d411f8352 0x50c1d481a10a66 0x9042ef40db8332)) (q (w 0xea40c380f282a7 0x36c0ce81990286 0x1ae029806b023e 0x2bc09180810059) (w 0x674065814f01e6 0x2061d4860c805b 0x17403a8371079d 0xabc14f85df0386))))) (q (q (w 0x3cc0168081004e 0x14c0578199033a 0x54c0a5402d8212 0x33c16e402d805a) (w 0x20609183ad0752 0x594057805d0165 0x6f406481750136 0xeac06e813d0382)) (q (w 0xb601680af075e 0x52c20682990101 0x14c08a805d005a 0xc1f1402d8bbe) (w 0x2ce1e284968103 0x10940c180c90aa1 0xb4299805d019f 0x5b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677450286),(5,16175161497),(8,1491030),(9,102262970736703),(10,534852967607865303783185719431),(11,1425561),(12,1139543212648005808),(13,132503500611737),(14,1382812280044769598610602983823187286186852386),(15,1044962122311057582),(16,128655075237994),(17,134156727894228),(18,463901001410535466),(19,1982578),(20,639039),(22,132506855677999),(23,138548129783824),(24,68725584363552),(25,1099011915513610422),(26,139104396075234),(27,3800425643785434095641),(35,704545),(38,8389353535),(40,1982587),(41,128651517878315),(43,8486322025257252274310),(46,183),(47,516155),(48,1139547611231387825),(49,102264782938136),(50,1121528812595183810),(51,8966176092741350686875),(52,129207784399023),(53,128654873993263),(56,16980541675),(57,1085484072456175761),(58,1099011914909302966),(61,6862977013326143496327),(62,1540241),(63,1053944577050763280),(64,8523413684433464967307),(66,102266796204086),(67,1080990361923018823),(70,13020651695),(71,2072763),(75,1286289),(77,10201604120),(79,9187564044322470223997),(80,4722884457306039967806),(81,16711418009),(83,56825306493165181198278796),(84,16175161519),(86,16107184218),(87,16912490550),(88,4612231017210325721117),(89,16644595841),(91,12416393279),(94,9335137998562622144688),(99,693638465322098830),(102,1139547607473242289),(103,139104865886390),(104,1080913394498396192),(105,7674638252319962136712),(106,247607957310063223078670909446),(107,481917598943272974),(108,16644980855),(111,129205704024239),(113,131953610203190),(114,16913399937),(115,139104597016753),(116,819740904289386529),(118,12483256398),(120,131953878589552),(121,138550948405306),(124,16912883841),(125,4501550551669362114607),(126,136900943020185),(128,83570467741777),(133,16107659393),(135,85772108693537),(140,131951596609617),(141,16242262243),(142,1286297),(144,563010982424281168),(148,16711630971),(149,15705071739),(151,11745362062),(153,16913350779),(154,11745362065),(156,702645113142771744),(159,4243215057748501389391),(162,8855085735304879267855),(163,1116996073896018072),(165,138553901195366),(166,562999987039109145),(168,9297843630667557634080),(171,128655343706190),(172,138548666663001),(174,8929066404873044705419),(176,4464643547224429158422),(177,517946396499173398),(180,1117026314023133359),(181,129207784300714),(182,9335151501116710551708),(183,1094503917570875530),(184,1058472368484516015),(185,1035927979517992976),(189,68725584298016),(190,1135039063197188110),(191,85772108152865),(195,549472143847866410),(196,1117024657037000736),(197,136905372786769),(198,549471593488007194),(199,139104933011676),(201,16912195662),(202,12550602785),(203,136354877866095),(209,86),(210,684626314170916880),(214,8486150840086859743246),(215,16711549081),(216,12550865071),(218,1035927981665894553),(226,2028466290842674116885172300431366),(228,4243161012903638130713),(233,128653330341916),(234,138555110088899),(235,1094503917570834570),(236,14295900304),(240,139104865894635),(242,563012081130143773),(243,16174547101),(244,16174940320),(245,1139547055905284248),(246,12617973913),(247,131951596798041),(249,138550679928951),(250,1035911484024758359),(251,1135039057962860576),(252,702640715297652768),(253,12617908381),(256,56220658998787250755944480),(257,128653061865561),(261,8670987644720930898090),(262,10805190684),(264,1080949682677350433),(265,517963990832963606),(272,9298280541962477576307),(273,102264782659642),(278,85772108242972),(280,4868164588112562001735919019425854),(282,601709890642776143012215996550),(283,16175136928),(285,576509136116850705),(286,3800470679781707800623),(287,4243165518152532975645),(288,136905372786877),(289,1116971880478531599),(291,102266796621887),(292,138548666654744),(293,100067236380735),(296,974903),(297,16980525297),(298,12617973917),(299,576508586428203033),(301,563012083009683516),(306,508963388580814922),(307,463918595676954641),(308,16242262139),(309,8375353294700285845542),(310,4280162589091381600311),(311,1121515617918664857),(312,136901010129049),(314,545000433883217976),(318,121510599205058),(322,4612167953620597694493),(324,1532049),(325,4612217506412920422462),(333,16912957563),(334,15435948079),(335,15705358563),(338,16108044399),(339,16242229475),(340,549504033309188158),(342,16107307089),(344,66526628208720),(345,837753103238774817),(348,9297690500035231989822),(349,1089973374069727248),(350,16980541660),(351,1080963974113919063),(353,102264246067216),(354,8486033761890248351766),(356,72541157505051694092443670),(359,1089974476467519658),(361,1035913683047768091),(365,139103993299101),(369,16108011631),(370,138553901154415),(375,563014832191529022),(376,126452226637917),(377,131957099815024),(381,1080966725309087856),(382,563016479981961241),(384,1121530462466408600),(385,12617973935),(390,15705358447),(394,463918595677020185),(399,8855256858896579870752),(402,132506923581627),(404,103366643802273),(405,752164363649351735),(406,126456320450662),(408,136347495669789),(411,129207784259722),(412,133053390217294),(416,1135043461848514738),(419,819743103312715800),(421,1116992774958481560),(422,4243142982560129671193),(425,16107036719),(429,133603750527158),(436,126456051982414),(441,4722929497701635285051),(442,15704383578),(450,8855139784000583221276),(451,8486322008206566809616),(456,1135043461780512846),(459,571996609764109536384279568406),(467,83570467921944),(484,1121528814138876080),(486,16242229367),(488,138554169442397),(491,47833453879321),(492,1035927975088218151),(495,1053922586415644778),(496,4501523500381562552346),(497,8523413684433464967302),(498,70729023113683370817241117),(499,1139544860371943580),(500,1121528813870399688),(501,8597223194668955984042),(505,12483674158),(542,16174768312),(545,35666521677843004056191001),(547,1139547611231649980),(553,62128313196576),(555,139100771729578),(560,576511335140163601),(583,12214788186),(585,4722897966455654572094),(627,102266795933759),(637,131951865233501),(640,15704998011),(643,136351656632407),(649,1062978716488294539),(651,1139547611231568050),(654,130306155282576),(657,16980344992),(660,16979976352),(662,563014831990071358),(663,138548934844507),(664,133602945056915),(665,16980582641),(673,1094504467595583658),(675,4501523518525920698394),(676,1139547611231748312),(680,16980517024),(681,517946396499173414),(683,1117025214578606256),(685,16644964481),(687,15772238013),(688,54103895071279337860964374),(695,102816552321087),(702,16912711773),(704,132503768924305),(709,12617867424),(710,1139547611231781052),(712,103366643679386),(715,6715263404610951700495),(720,1094498968359362743),(727,12550791328),(734,1058470169796796554),(736,15704383535),(740,132506923581615),(742,1121528814205984944),(744,414381199000559645),(745,136905372786896),(747,4722915986902954262575),(750,103365838373009),(751,16913465473),(752,2028466291749552967052931537059858),(754,16644243545),(756,12617777297),(759,16174768288),(762,132506923630768),(763,10201276494),(764,1053925882802675799),(765,16980050095),(766,1135033558256771143),(767,463918595744325646),(771,9150404786069051392062),(772,11745362077),(773,11745337497),(775,75264524452934591073083562),(777,1433757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x11fa06dc10308ad 0xf1c21a411f878e 0x53e03080268247 0x132a0a9c0d5030d) (w 0x24c0564155878e 0x39c1b882548127 0x36c08f80930246 0x7c0c6802d00d6)) (q (w 0x47c0a4802502aa 0x4b4029805d0752 0xb4030811b004e 0x9608a806b01b6) (w 0xf9a029c0930319 0xd0c28b8447048a 0x44062834d004e 0x60404d808f023e))) (q (q (w 0x940e081bd02ea 0x38c016806b00ba 0x156c0d4802d00ba 0x9601680e5005a) (w 0x1312016c3c10931 0x9c07983c104da 0xdc40ee8345087a 0x14cc01680af059a)) (q (w 0x18602e80110676 0x184035c13d0be9 0x157c0de4061804a 0x1ac0328371040e) (w 0x9403081db027a 0x26a030c533005a 0xdec13780110886 0xeac01980270292)))) (q (q (q (w 0x374030802d00ba 0x10f407980af0296 0x41417482070a66 0xbd419185cd037a) (w 0xeac135813d004a 0x37403582c1075a 0xbd409e85cd0296 0xb629980af004a)) (q (w 0x1961d683ab04d5 0xcc0798553004d 0xb40ba8065064a 0x1734160814b01ba) (w 0x18409e82f500d6 0x9402e8533015e 0x9c13680ac805b 0x38c038833b0686))) (q (q (w 0x47c02e8011004a 0xb601680e5011e 0x156c0d4813d0031 0x9601685df004a) (w 0x156c09b80b30179 0xbfc1d780250002 0x4c40fd402d8ab6 0x1861d780250002)) (q (w 0x5d4071832b0249 0x4c402e85330bf6 0xb41d780250002 0xb4299811f004e) (w 0x15241f5829e80cb 0x94000805d00ea 0x111c0b68343075e 0xb403080650686))))) (q (q (q (q (w 0xebc01280010262 0x48c1d4805280cb 0x14cc071814900c2 0x1634013805d005a) (w 0x47c03280ef020e 0x14cc085802d0a66 0x82401d402d805a 0xba41d280a5009e)) (q (w 0xbe409381130a26 0xb4294813101ea 0x6a41d780250002 0x6bc01dc5df005b) (w 0x13c09b80e4809f 0xb41d780250002 0x14e01680f8809f 0x702030c02d01c9))) (q (q (w 0x14c01d805d0c1e 0xebc012800100c2 0x40298127016a 0x702029c3af004a) (w 0x409b8053020a 0xa42032c3af004a 0x87c2be809f02b2 0x31408383230642)) (q (w 0x4dc03280bb009e 0xebc012800100c2 0x96029803b005a 0x4ec2cb402d8c0e) (w 0xeea01dc05d08c6 0x94249404f804a 0x18607a816a80a7 0x4a4032c08f0265)))) (q (q (q (w 0x2640cf859080d7 0x16bc00b819480eb 0xec06b40938176 0x4b402e83650042) (w 0x69c15981c10776 0x92c023806b012e 0x5c2e080bb00ba 0x266012809307e6)) (q (w 0x26e012806b0775 0x7cc213828508bd 0xeec1b28021091e 0x92c2e0809902fe) (w 0x11c05d806b00ba 0x9400b809307e6 0x27e05d86088133 0x139c009c0130909))) (q (q (w 0xb1c11b40a580be 0x2be18682a5015b 0x26c04f836501d1 0x2ec02e80a5015e) (w 0x26e04c8093008e 0x69c233852f04b5 0x4dc0df846d0332 0x9c40c0802103e6)) (q (w 0x11c1b280bb00ba 0xeea04cc09b0132 0x2ec03580a5015e 0x9402e80990126) (w 0x173417a811a8127 0x4142c5409987d2 0x2962f082188137 0x17408a8017028d)))))) (q (q (q (q (q (w 0x32c1fb40af8352 0x2ce0478475008a 0x11d4022807d07ed 0x33405740bd8352) (w 0x2be02e80b3017a 0x2ce1c3804507b1 0x102205ec1450949 0x2f40c280af05de)) (q (w 0x100401d81b3027a 0x1fc1dd40cd8276 0x4f41a98045019a 0x9401d81b30276) (w 0xd4c0ab83ba80ff 0xae2066c0250366 0x128c0668185015e 0x4ec09e80bd00fe))) (q (q (w 0xec128803b0366 0x2be2a1802680ff 0x175a066c35f02e6 0x4f405e8393005e) (w 0x17401d80cd0366 0x114086807f0206 0x3ea017c0250276 0x23c2c682430586)) (q (w 0x2f4084802f0812 0xffc01d81b3027a 0x43403f81030a86 0xa2a017c13b008a) (w 0xaec2eb40d78366 0x114066802f059e 0x424081810d00ba 0xec0d9813d017a)))) (q (q (q (w 0xbe012807f0276 0x56c0f083670039 0x45c06b81530956 0x58c0b380eb01ba) (w 0xb3c23a83390292 0x2f41a9805d004e 0x127c24382d50366 0xfe401f8041087e)) (q (w 0x5dc0f68414803b 0x5d40c8847501aa 0x2cc0b381650286 0x6cc02e801d0a86) (w 0xfc020849f090e 0x1dc20a401d87f2 0x45400e80170936 0xec0848103021a))) (q (q (w 0x4ec017807f027a 0xd7c0578368803b 0xec03f802f003a 0x7602e810d0206) (w 0x9a017c39104e9 0xc9c08d403b8546 0x1060128296807f 0x9a022c0250525)) (q (w 0x941b5407f8686 0x2f601282948167 0x9a066c025051d 0xc9c15340d5868a) (w 0x36e2d0802681af 0x9a011c023004d 0xc9c0ae40338066 0x38e1a0802681bb))))) (q (q (q (q (w 0x362072c1d5004d 0xc9c1e640d9864e 0x3a6193825281cf 0x1182075c0250461) (w 0xd6c01340f3804a 0x3e6012837281eb 0x9a050c0250141 0x9410040fb83ae)) (q (w 0x42601282568207 0x142085c02502a1 0xc9c1344051864e 0x45e0c780268227) (w 0x7e208dc16f004d 0x5a4013411f804a 0x19e03380268247 0x8ea096c235004d))) (q (q (w 0x14c40134025804a 0x2661938098804f 0x11ca017c327005d 0x2ca0a1c467009a) (w 0x3fc02b40b3867a 0x13a001c0030096 0xc44000405780a2 0x13422740ff8772)) (q (w 0x11e2026c45d0002 0x112009c05f0026 0x4fc234414584f6 0x52e1ae80568293) (w 0xfd421381ab0bd1 0x103c05d80c3017e 0x2ec294801682a3 0x4d400b415182a2)))) (q (q (q (w 0x30420783f5026b 0x54e21380bb017e 0x54a0aac317009d 0xfd204fc017013e) (w 0x103c0a980c3012e 0xa0c0e9409f813e 0x14cc067415386ea 0x9ec05e40cf82be)) (q (w 0x6609b801882af 0x1741a380a10831 0x2ec2a8841f074e 0x2ec299814682b7) (w 0x12fa0a3c05d0356 0x58c159415d8592 0x42ee81bf02ea 0x2ec1dc815d0616))) (q (q (w 0x54403b808f0356 0xaca0aec04700ba 0x2ec02f824b0bba 0x51c0ae814b00ba) (w 0x11c0ad81ab011e 0x11c11681c8828f 0x1740a880bf085e 0x8fc20c414b828e)) (q (w 0x102c023808f0822 0x51e0a3827b0296 0x52e21480c107ed 0xe8a0a8c3010579) (w 0x2ec0a881b702ae 0x7c17c803e82a3 0x55c1d28107024e 0x1740dc81b706e2))))))) (q (q (q (q (q (q (w 0x6f201fc1510176 0xe92093c39d021a 0xfc0ab81270352 0x2ec29982ad02a2) (w 0xfe05a80c90196 0x31406580bb023d 0xfe064803f0bca 0x266110813d0131)) (q (w 0x147205ac1b30285 0x26409e832103e2 0x2ec0fb82c70ba6 0xfe01f80cb018a) (w 0x32401f85e5023d 0xfe05d80c50196 0x17404cc1370695 0xfbc1138138824f))) (q (q (w 0x47c13181590bee 0x47e087805d0022 0x84409381550099 0x842093c17f0552) (w 0x49c03e82410552 0x441ae805102fe 0x49e08f803f00ba 0x4e605e81190089)) (q (w 0x160412085e50089 0x47c2be803f0272 0x15bc009411f824e 0x10ac2e88474824f) (w 0x50e1ae823900a6 0x10bc1fe80c101e5 0xf9421940f3893a 0x4d407982390286)))) (q (q (q (w 0x15f408f80170b5e 0x174008803f024e 0x11fc0a581e481e7 0x50e242842908ea) (w 0x5461ae823f0709 0x10bc1fe80c103c9 0x54425f849d098a 0x3cc09a800b0286)) (q (w 0x15f408f80170b5e 0xfc093801100a2 0xc7c231400b80ba 0x182400540f3813e) (w 0x534239411f807e 0xff20a1c09f08ce 0x12740d3802500fa 0x9602e80110426))) (q (q (w 0x920a6c1e706a5 0x2c0a1807704c6 0x108a012c05d0022 0x53401284190a5a) (w 0x2c08e811f009a 0x174008835d024e 0x51c09c400b807e 0x14a4291801704f6)) (q (w 0x2e005803f01d2 0x8e413982150241 0xdd405484be804b 0x27406e403f8612) (w 0xfe01f849c813b 0x922063c049018d 0x79a06ec063011e 0x29410d40e9818a))))) (q (q (q (q (w 0x37c06d83e2814b 0x1c0e781cb0256 0x1584071400783a2 0x3dc10540db89ca) (w 0xcc00f80d50596 0xec06d801f8076 0x4cc14d80510932 0xec408a807702be)) (q (w 0x17f41eb40338972 0x117425c803301ab 0xce099829b00d2 0x4cc01d80d50971) (w 0xce1d9803300a2 0x12fc005813f0995 0x33c22f4069894a 0x356009805d00be))) (q (q (w 0x3542b7819d0651 0x2d402640d580ba 0x91c047805d01aa 0x40a026c05d01aa) (w 0xfdc05b80bb0452 0x6a403e85fb0a52 0x11fc12380110052 0x23c02e805f009a)) (q (w 0x42a009c0130053 0x2ec06580c9055a 0x4401480130ade 0x13c009c04d00ba) (w 0x182026c30d0053 0x2742de405f8076 0x2760fa84ae80c3 0x205ac3130bed)))) (q (q (q (w 0x35c18b830d00c2 0x182c04e40618026 0x3bc1f082d3004a 0x11a400184af066e) (w 0x11ec18b800100a2 0xd4172828100c2 0x12ec06b830d05c6 0x87c06640038026)) (q (w 0xb8c03382a4804b 0x12fc1b28547009e 0x12cc00980f10122 0x174236404f89f6) (w 0x1417d8095009e 0x10c0e28216809f 0x9741718087014a 0x1104034800b04be))) (q (q (w 0x129425984bf098e 0xf406480b88087 0x129425984cb0bfe 0x1e402780c7055a) (w 0x3840134061802e 0xbcc09680f0804f 0x16004800d000a 0x1840148027057d)) (q (w 0xab402180050966 0x16c03c80c70806 0xa92002c017009e 0x10c00282e30236) (w 0x13c0638403055a 0x16c0048079002e 0x2600982a8800b 0x2006c01300a5)))))) (q (q (q (q (q (w 0x4c1cb40018026 0x10e00980ea804f 0x15a027c0130141 0x4c01640538026) (w 0xb61aa81608027 0xa202bc00b00bd 0x39c014405b8626 0x264000405f80a2)) (q (w 0x2420f8029062e 0x27c21083590176 0x1241fc40618492 0xc240f3840280cf) (w 0x20c05d810f07f2 0x2ec09740698186 0x2024c0690092 0x20c05d817f029a))) (q (q (w 0x1260248001062e 0x105418481e7083d 0x1a602480bb023a 0x102405780b107f9) (w 0xc3c033812e80f3 0x101c03c840101fe 0x414088855107e2 0x10aa033c13d0382)) (q (w 0x2cc0574079861e 0x10e421d80790866 0x4142ab80670182 0x704160814b0222) (w 0x154409e82370bde 0x43c1da81750302 0x5a033c0bb00d2 0x1a408780670036)))) (q (q (q (w 0x100c18483f88037 0xc2421540678036 0x6c03380c1086a 0xc4c178401b80d2) (w 0x10ba033c19305ca 0x194280406980ea 0x128c00484d280cb 0x1e2039c07300f3)) (q (w 0x19405d81bb0282 0x1e60d3805d0042 0x20e13e808b01a5 0x15400a802b07bd) (w 0x2ac13d8083004a 0xe405d8491014e 0x11c0c084d704c2 0x560d380790276))) (q (q (w 0x1bc044807300b1 0x124403c813b002a 0x17401080650176 0x25405340158072) (w 0x69c01c801500da 0x1740108028802b 0x5420e80650092 0x5400d8028802b)) (q (w 0x5602e802100ca 0x2fc20081350839 0x2ec00a84330182 0x860648134802b) (w 0xf4402e80cf08d5 0x104022822b09a6 0x560108401002a 0x12c413080a309ad))))) (q (q (q (q (w 0x11200ac0150192 0x2f2010c0e902a6 0x1fc080827b028e 0x2ec291402b8bca) (w 0x17e418280288073 0x2f4141840b05b6 0x105c1ae841900a2 0xe42f2807f0202)) (q (w 0x103a015c1590056 0xac0f780cf00ba 0x13c20b402b82b2 0xc4c04e40398832) (w 0xe601c800b082a 0x9ec05e85330231 0x17940ac802b057a 0x6a40a781c08057))) (q (q (w 0xe401580bb008f 0x3e2015c5e502b2 0x105c02e840f06ca 0xfba027c4190056) (w 0x88c0bd82270512 0x10640158415009e 0x27409e83c8809f 0xc3c18981ef0406)) (q (w 0x13c2f284150612 0x434057809c809f 0x6940e0800104ce 0x105c04b81a70c12) (w 0x26c01583930126 0x179420a80bb0072 0xa241114039809e 0x106401c810f01f2)))) (q (q (q (w 0x17420783650056 0x7ba015c417009e 0xc2403e809d0482 0x1054015801b016a) (w 0x39a00dc5e5009e 0x68a015c0530016 0x14a00dc01b04c6 0x524233403981b2)) (q (w 0x2c0cb404f88c6 0xc4c00140518072 0x13c01a8179005e 0x2c06b830d05c6) (w 0xe406c801b00a2 0x2001c05d0022 0xbe18b803b0b92 0xcc421c820d03d5))) (q (q (w 0xc4022804109ca 0x4a01cc01b0986 0xec013401380ba 0xb40ef832d004f) (w 0x3b40bc807707ae 0xe40098085005b 0x4e02e80110006 0x141c00985010051)) (q (w 0x65a009c05d0022 0xbe2548189005e 0x118c18b80a90001 0x6c0bc803981e6) (w 0x6a400c405180ba 0x6417e82e48033 0x9c14e82e30002 0x4403b83d703be)))))))) (q (q (q (q (q (w 0xc5c01f8000804f 0x14401c8027093a 0x174001801b005e 0x8415240278026) (w 0x4e00d8013004e 0x23c2be80c500e9 0x4e00d8013008a 0x30c20380970871)) (q (w 0x1a2010c013017e 0x27c05d80330706 0x23c00980bf00ba 0xc0108029005a) (w 0x174008809f0a0e 0xa2001c0130092 0x141c024800300ca 0xe02e80110026))) (q (q (w 0x6c09f800b0835 0x4e20c8415082e 0xec000823d0835 0x107c01a80190532) (w 0xd5c03180130012 0x17420784170842 0xc20a8003011e 0x106403080308033)) (q (w 0x64211805d0036 0x6600184150006 0x107420a800d0831 0x105c21083570032) (w 0x62c08440038006 0xd40338044801b 0x6c015830d05c6 0x45a00cc00b01ae)))) (q (q (q (w 0x86001801b028a 0x137a006c00d0005 0x104229821f0ba6 0x6c01880030042) (w 0x9c01084aa804f 0x9e00c801b0062 0x6c068800d0345 0x12aa006c027093a)) (q (w 0x442688473006e 0x12ec18a8466804f 0x840138031093a 0x3402e80110036) (w 0x15c00f400d8032 0x2c0358129000e 0x13c03b82c4800f 0x7e09881708033))) (q (q (w 0xd9400d800b0031 0x174008800d013e 0x15c04080fa8033 0x11c04940278076) (w 0x77c04d80270053 0x1dc1b2801b04b2 0x6402e8011013e 0x9e001800d0176)) (q (w 0x15f408880250645 0x14cc09e81e70382 0xc00680bb0036 0x7e02e801e804b) (w 0x6b2015c07f00e1 0x7409d82ad0186 0x4a402140018002 0x7040d3819d0afa))))) (q (q (q (q (w 0x6c00f802b0002 0x3404f83650176 0xc013805d0022 0x2ec01480250032) (w 0x600c8003001a 0x84211400d8026 0x1064006801b0062 0x2420f400d8002)) (q (w 0x103c1b280ad000e 0x105405d841700ba 0xe0008003001a 0xc20d80dd00b5) (w 0x1742078365082a 0x1722000c001082e 0x400b800b01ae 0xc171805e8007))) (q (q (w 0x39c02640038016 0xe00580030226 0x1e26b81fd04c9 0x4142ab81810605) (w 0x4dc02e81b5020e 0x48a004c001002e 0x1c267400b8006 0x1e25484c309ba)) (q (w 0x76415b83510045 0x14a400181e9046e 0x4c40e08105024a 0x12006c001002e) (w 0x3c006817d04b6 0x70401e804b0332 0x4c409780150afa 0x3d409a800b0a52)))) (q (q (w 0x184c03d805d0006 0x1600080c9002e 0x7c2be82b1000d 0x1400482ad0a52) (w 0x5c06481350c26 0x3f2002c1a30002 0x400b80050192 0x2340c080e4800b)) (q (w 0x23c00180010362 0x8017000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h48 h79 h84 h86 h90 h95 h96 h109 h111 h123 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1888,Z3913,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z555 79),(R u48 Z2332 48),Z4062,(R u79 Z555 79)⟩,⟨Z1069,(R u86 Z2795 86),Z1069,Z1069⟩,⟨(R u96 Z1439 96),(R u63 Z3126 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨Z172,(R u48 Z2013 48),Z3938,Z172⟩,⟨Z702,Z2513,(R Z4108 u103 103),Z702⟩,⟨Z1161,(R (R Z2907 u119 119) u128 128),Z1161,Z1161⟩,⟨(R u96 Z1530 96),(R (R Z3225 u125 125) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z306,(R u34 Z2125 34),Z4009,Z306⟩,⟨(R u48 Z792 48),Z2647,(R Z4130 u109 109),(R u48 Z792 48)⟩,⟨(R u96 Z1228 96),Z2991,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u63 (R u48 Z3267 48) 63),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R u48 Z2229 48),Z4037,(R u65 Z440 65)⟩,⟨Z961,Z2733,Z4165,Z961⟩,⟨(R Z1363 u155 155),(R u63 Z3035 63),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨Z1751,Z3765,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1936 98),Z3917,(R u65 Z28 65)⟩,⟨Z605,Z2374,(R Z4080 u103 103),Z605⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u63 Z2814 63),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R Z1470 u157 157),(R u63 Z3136 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u1 Z211 1),Z2021,Z3945,(R u1 Z211 1)⟩,⟨Z721,(R (R Z2539 u81 81) u114 114),(R Z4112 u103 103),Z721⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2934 u185 185),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R u63 Z3232 63),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z2154 98),Z4021,(R u79 Z334 79)⟩,⟨(R u96 (R u79 Z809 79) 96),Z2679,Z4153,(R u96 (R u79 Z809 79) 96)⟩,⟨Z1248,Z3003,Z1248,Z1248⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3317,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2265,Z4044,(R u65 Z450 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2750 u119 119) u125 125),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1369,(R Z3092 u188 188),Z1369,Z1369⟩,⟨Z1799,Z3847,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1948 98),Z3924,(R u1 Z99 1)⟩,⟨Z618,(R (R u48 (R Z2457 u47 47) 48) u176 176),Z4094,Z618⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u63 Z2821 63),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3140 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2058 u103 103) u112 112),Z3955,(R u65 Z237 65)⟩,⟨(R u79 Z755 79),(R Z2615 u179 179),(R Z4119 u107 107),(R u79 Z755 79)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2947,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u63 Z1568 63),(R u63 Z3237 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z400,(R u98 Z2163 98),Z4026,Z400⟩,⟨(R u96 Z817 96),(R (R Z2697 u84 84) u114 114),Z4157,(R u96 Z817 96)⟩,⟨Z1280,(R (R Z3017 u90 90) u114 114),Z1280,Z1280⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3488,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z2283,Z4048,(R (R Z509 u66 66) u90 90)⟩,⟨Z1038,Z2781,Z1038,Z1038⟩,⟨(R (R Z1392 u95 95) u123 123),Z3112,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3896,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1982 u47 47) u167 167),(R Z3930 u109 109),(R u65 Z127 65)⟩,⟨(R u79 Z647 79),Z2488,Z4102,(R u79 Z647 79)⟩,⟨(R Z1151 u151 151),Z2859,(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1500,(R Z3200 u190 190),Z1500,Z1500⟩⟩,⟨⟨(R u86 Z287 86),Z2076,Z3959,(R u86 Z287 86)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z2641 u119 119) u123 123),(R Z4123 u107 107),(R (R u79 Z771 79) u95 95)⟩,⟨Z1218,(R (R Z2964 u123 123) u125 125),Z1218,Z1218⟩,⟨(R u96 Z1649 96),(R u63 Z3245 63),(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z405,(R (R Z2195 u47 47) u171 171),Z4031,Z405⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z2722 u181 181),Z4161,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u63 Z3025 63),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 Z1736 98),Z3637,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2302 u47 47) u173 173),(R Z4055 u109 109),(R u79 Z539 79)⟩,⟨(R u86 Z1059 86),(R u86 Z2788 86),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1404,(R (R Z3119 u123 123) u128 128),Z1404,Z1404⟩,⟨Z1852,(R Z3906 u103 103),Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1900 u103 103) u109 109),Z3914,(R u65 Z24 65)⟩,⟨Z565,(R u48 Z2333 48),Z4063,Z565⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u86 Z2799 86),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u63 Z3127 63),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u48 Z2016 48),Z3939,(R (R Z191 u66 66) u84 84)⟩,⟨Z704,Z2525,(R Z4109 u103 103),Z704⟩,⟨Z1167,(R (R Z2909 u119 119) u128 128),Z1167,Z1167⟩,⟨(R u86 Z1535 86),(R (R Z3226 u125 125) u128 128),(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨Z307,(R u98 Z2145 98),Z4017,Z307⟩,⟨(R u48 Z795 48),Z2652,(R Z4131 u109 109),(R u48 Z795 48)⟩,⟨Z1235,Z2992,Z1235,Z1235⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u63 Z3269 63),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R u48 Z2230 48),(R Z4038 u103 103),(R u65 Z446 65)⟩,⟨Z962,Z2745,Z4166,Z962⟩,⟨(R Z1364 u155 155),(R u63 Z3036 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨Z1763,Z3773,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1937 98),Z3918,(R u65 Z30 65)⟩,⟨Z611,Z2375,(R Z4082 u107 107),Z611⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u63 Z2815 63),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R Z1471 u157 157),(R u63 Z3137 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u65 Z231 65),(R u48 Z2031 48),(R Z3949 u103 103),(R u65 Z231 65)⟩,⟨Z723,(R u34 (R u18 Z2551 18) 34),(R Z4113 u103 103),Z723⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2935 u185 185),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1542 96),(R u63 Z3233 63),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2157 98),(R Z4022 u103 103),(R u79 Z340 79)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2681,Z4154,(R u96 (R u79 Z811 79) 96)⟩,⟨Z1273,(R (R Z3013 u90 90) u114 114),Z1273,Z1273⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3318,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2269,Z4045,(R u65 Z452 65)⟩,⟨(R u18 Z972 18),(R (R Z2752 u119 119) u125 125),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1381,(R Z3093 u188 188),Z1381,Z1381⟩,⟨(R u98 Z1826 98),Z3849,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1959,Z3927,(R u1 Z102 1)⟩,⟨Z628,(R (R u48 (R Z2458 u47 47) 48) u176 176),Z4096,Z628⟩,⟨(R u86 Z1126 86),(R u63 Z2823 63),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3177,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2059 u103 103) u112 112),Z3956,(R u65 Z238 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R Z2616 u179 179),(R Z4120 u107 107),(R u111 (R u79 Z757 79) 111)⟩,⟨(R u86 Z1212 86),(R (R Z2959 u123 123) u125 125),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u63 Z1571 63),(R u63 Z3240 63),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z401,Z2178,Z4028,Z401⟩,⟨(R u96 Z820 96),(R (R Z2699 u84 84) u114 114),Z4158,(R u96 Z820 96)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u63 Z3019 63),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3496,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z2297 u47 47) u173 173),Z4049,(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1051 86),Z2782,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3113,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3900,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1983 u47 47) u167 167),Z3934,(R u65 Z128 65)⟩,⟨(R u79 Z656 79),Z2499,(R (R Z4103 u103 103) u107 107),(R u79 Z656 79)⟩,⟨(R Z1153 u151 151),Z2897,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1510,(R Z3201 u190 190),Z1510,Z1510⟩⟩,⟨⟨(R Z295 u66 66),Z2077,Z3960,(R Z295 u66 66)⟩,⟨Z777,(R (R Z2642 u119 119) u123 123),(R Z4127 u109 109),Z777⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2965,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩,⟨⟨Z406,Z2223,Z4032,Z406⟩,⟨Z917,(R Z2724 u181 181),Z4162,Z917⟩,⟨(R u18 Z1299 18),(R u63 Z3029 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1739 98),Z3639,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z543 79),Z2329,Z4059,(R u79 Z543 79)⟩,⟨Z1063,(R u86 Z2789 86),Z1063,Z1063⟩,⟨(R u96 Z1426 96),(R (R Z3120 u123 123) u128 128),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z1854,(R Z3907 u107 107),Z1854,Z1854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1905,Z3915,(R u65 Z25 65)⟩,⟨Z594,Z2339,Z4064,Z594⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u63 Z2808 63),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1447,(R u63 Z3128 63),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z205 1),(R u48 Z2019 48),Z3943,(R u1 Z205 1)⟩,⟨Z712,(R (R Z2537 u81 81) u114 114),(R Z4110 u103 103),Z712⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1536,(R (R Z3227 u125 125) u128 128),Z1536,Z1536⟩⟩,⟨⟨Z310,(R u98 Z2148 98),Z4018,Z310⟩,⟨(R u96 (R u79 Z806 79) 96),Z2673,(R Z4132 u109 109),(R u96 (R u79 Z806 79) 96)⟩,⟨Z1236,Z2994,Z1236,Z1236⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 (R u48 Z3270 48) 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2233,(R Z4039 u107 107),(R u65 Z447 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2747 u119 119) u125 125),Z4167,(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1366 u155 155),(R u63 Z3037 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨Z1764,Z3799,Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1942 98),Z3922,(R u65 Z32 65)⟩,⟨Z613,(R (R Z2377 u109 109) u112 112),(R Z4084 u109 109),Z613⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u63 Z2817 63),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R Z1473 u157 157),(R u63 Z3138 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u65 Z232 65),Z2053,(R Z3950 u107 107),(R u65 Z232 65)⟩,⟨(R u79 Z752 79),(R u34 (R u18 Z2561 18) 34),(R (R Z4114 u107 107) u109 109),(R u79 Z752 79)⟩,⟨Z1182,(R Z2938 u185 185),Z1182,Z1182⟩,⟨(R u86 Z1546 86),(R u63 Z3234 63),(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z2160 98),(R Z4023 u107 107),(R u79 Z343 79)⟩,⟨Z814,Z2690,Z4155,Z814⟩,⟨Z1274,(R (R Z3015 u90 90) u114 114),Z1274,Z1274⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3327,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z486,(R (R Z2271 u107 107) u112 112),Z4046,Z486⟩,⟨(R u18 Z974 18),Z2753,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3094 u188 188),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z3866,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1961,(R Z3928 u103 103),(R u65 Z125 65)⟩,⟨(R u79 Z645 79),(R (R u48 (R Z2459 u47 47) 48) u176 176),Z4098,(R u79 Z645 79)⟩,⟨Z1129,(R u63 Z2824 63),Z1129,Z1129⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3198 u190 190),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),Z2064,Z3957,(R u65 Z239 65)⟩,⟨(R u111 (R u79 Z759 79) 111),(R Z2620 u179 179),(R Z4121 u107 107),(R u111 (R u79 Z759 79) 111)⟩,⟨(R u96 Z1216 96),(R (R Z2960 u123 123) u125 125),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1643 96),(R u63 Z3241 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z403,(R (R Z2191 u47 47) u171 171),Z4029,Z403⟩,⟨(R u18 (R u1 Z838 1) 18),Z2700,Z4159,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u63 Z3023 63),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u98 Z1732 98),Z3613,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z512,(R (R Z2299 u47 47) u173 173),(R Z4053 u103 103),Z512⟩,⟨(R u86 Z1053 86),(R u86 Z2783 86),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1394,Z3117,Z1394,Z1394⟩,⟨(R u98 Z1839 98),Z3901,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1984 u47 47) u167 167),Z3935,(R u65 Z129 65)⟩,⟨(R u79 Z658 79),Z2511,(R (R Z4104 u103 103) u109 109),(R u79 Z658 79)⟩,⟨(R Z1154 u151 151),Z2901,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z3221,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩⟩,⟨⟨Z300,(R (R Z2112 u107 107) u109 109),Z3981,Z300⟩,⟨Z788,(R (R Z2645 u119 119) u123 123),(R Z4128 u109 109),Z788⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2966,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z3265 63),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u1 Z417 1),(R u48 Z2224 48),Z4033,(R u1 Z417 1)⟩,⟨Z935,(R Z2726 u181 181),Z4163,Z935⟩,⟨(R u18 Z1303 18),(R u63 Z3030 63),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3641,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨(R u79 Z544 79),(R u48 Z2330 48),Z4060,(R u79 Z544 79)⟩,⟨Z1064,Z2793,Z1064,Z1064⟩,⟨(R u96 Z1427 96),(R (R Z3122 u123 123) u128 128),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z1866,(R Z3908 u109 109),Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1932 98),Z3916,(R u65 Z27 65)⟩,⟨Z599,(R u48 Z2345 48),(R Z4079 u103 103),Z599⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u63 Z2811 63),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z1469 u157 157),(R u63 Z3135 63),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R u1 Z206 1),(R u48 Z2020 48),Z3944,(R u1 Z206 1)⟩,⟨Z718,(R (R Z2538 u81 81) u114 114),(R Z4111 u103 103),Z718⟩,⟨(R (R Z1179 u95 95) u119 119),Z2912,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z3229 u128 128),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2151 98),Z4020,(R u79 Z328 79)⟩,⟨(R u79 Z808 79),Z2678,Z4145,(R u79 Z808 79)⟩,⟨Z1247,Z2997,Z1247,Z1247⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 (R u48 Z3272 48) 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z449 65),(R u48 Z2242 48),(R Z4040 u109 109),(R u65 Z449 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2748 u119 119) u125 125),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1367 u155 155),Z3071,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R (R Z1794 u103 103) u107 107),Z3823,(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z1943 98),Z3923,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z614,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z4092,Z614⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u63 Z2820 63),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1490,(R u63 Z3139 63),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z233 65),Z2056,(R Z3951 u109 109),(R u65 Z233 65)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2594,(R Z4118 u107 107),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1192,Z2946,Z1192,Z1192⟩,⟨(R u63 Z1566 63),(R u63 Z3236 63),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z381,(R u98 Z2161 98),(R Z4024 u109 109),Z381⟩,⟨(R u96 Z815 96),(R (R Z2696 u84 84) u114 114),Z4156,(R u96 Z815 96)⟩,⟨Z1277,(R (R Z3016 u90 90) u114 114),Z1277,Z1277⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3328,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z498,Z2281,Z4047,Z498⟩,⟨Z1023,Z2755,Z1023,Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3096 u188 188),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3895,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1979 u47 47) u167 167),(R Z3929 u107 107),(R u65 Z126 65)⟩,⟨(R u79 Z646 79),(R (R u48 (R Z2460 u47 47) 48) u176 176),Z4100,(R u79 Z646 79)⟩,⟨Z1141,(R u63 Z2826 63),Z1141,Z1141⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3199 u190 190),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z275,Z2065,Z3958,Z275⟩,⟨(R u111 (R u79 Z768 79) 111),Z2624,(R Z4122 u107 107),(R u111 (R u79 Z768 79) 111)⟩,⟨(R u96 Z1217 96),(R (R Z2961 u123 123) u125 125),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u96 Z1644 96),(R u63 Z3243 63),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨Z404,(R (R Z2193 u47 47) u171 171),Z4030,Z404⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2721 u181 181),Z4160,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u63 Z3024 63),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 Z1735 98),Z3632,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z522,(R (R Z2300 u47 47) u173 173),(R Z4054 u107 107),Z522⟩,⟨(R u86 Z1058 86),Z2787,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1402,(R (R Z3118 u123 123) u128 128),Z1402,Z1402⟩,⟨(R u98 Z1841 98),Z3902,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2011,Z3936,(R u65 Z130 65)⟩,⟨(R Z669 u109 109),Z2512,(R Z4106 u103 103),(R Z669 u109 109)⟩,⟨(R Z1155 u151 151),(R (R Z2906 u119 119) u128 128),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R u96 Z1529 96),(R (R Z3224 u125 125) u128 128),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z303,Z2117,(R Z3993 u103 103),Z303⟩,⟨(R u48 Z790 48),(R (R Z2646 u119 119) u123 123),(R Z4129 u109 109),(R u48 Z790 48)⟩,⟨(R u86 Z1224 86),Z2990,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u63 Z3266 63),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R u48 Z2228 48),Z4034,(R u65 Z437 65)⟩,⟨Z960,Z2732,Z4164,Z960⟩,⟨Z1341,(R u63 Z3031 63),Z1341,Z1341⟩,⟨Z1746,Z3756,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z550 79),(R u48 Z2331 48),Z4061,(R u79 Z550 79)⟩,⟨Z1065,(R u86 Z2794 86),Z1065,Z1065⟩,⟨Z1430,(R u63 Z3125 63),Z1430,Z1430⟩,⟨Z1867,Z3912,Z1867,Z1867⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
