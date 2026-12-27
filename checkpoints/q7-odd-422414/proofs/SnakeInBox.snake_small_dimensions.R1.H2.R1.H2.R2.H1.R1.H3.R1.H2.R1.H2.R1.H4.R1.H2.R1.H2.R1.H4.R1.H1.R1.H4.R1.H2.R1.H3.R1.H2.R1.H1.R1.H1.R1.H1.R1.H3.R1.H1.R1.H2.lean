import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2398858 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131954281152576) (lf 141838208024582) (lf 141838208024582)) (lf 1450033) (lf 120410953392339) (lf 1990875)) (node (lf 7674638256168252833928) (lf 11437260579666835849238) (lf 51133398278171) (lf 3309861)) (node (lf 50029859659795) (lf 96718788228420168508112928) (lf 127008761233574) (lf 3359079)) (node (lf 10847144912192706764806) (lf 129206509478091) (lf 132507057856689) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 7852499029) (lf 139104664527037)) (node (lf 12013756563) (lf 8120639543) (lf 8389369933) (lf 3350935)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 136904835915945) (lf 3244397)) (node (lf 3825606697) (lf 14832771277) (lf 134706483716307) (lf 131951865233436))) (node (node (node (lf 24740957921293) (lf 133057014022256) (lf 24740957921293) (lf 24740957921293)) (lf 1378131176279400466) (lf 48934106488855) (lf 3162371)) (node (lf 1237015) (lf 1116994424628740264) (lf 6376087631) (lf 3424585)) (node (lf 2214846493) (lf 127008023109831) (lf 15772442827) (lf 3539315)) (node (lf 129204227498123) (lf 1712209) (lf 13724918087124272185396) (lf 1425454))) (node (node (lf 13892837515) (lf 12685058227) (lf 8120901719) (lf 3277077)) (node (lf 118208171532435) (lf 139100905971869) (lf 15705358563) (lf 3424599)) (node (lf 106113677910161) (lf 14027399367) (lf 139104127639725) (lf 3441021)) (node (lf 15906250925) (lf 132505178546321) (lf 13872528070710125199448) (lf 138550679928886)))) (node (node (node (node (lf 9799024774) (lf 119860592590926) (lf 9799024774) (lf 9799024774)) (lf 35737416622097) (lf 133605361377491) (lf 68727329366077)) (node (lf 3422740499) (lf 100617327796375) (lf 12765570287955624935450) (lf 3440943)) (node (lf 87421711769739) (lf 106115288670369) (lf 62129454243881) (lf 3506535)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 132506990543024) (lf 131951059927056))) (node (node (node (lf 92368641532038) (lf 131956025983066) (lf 92368641532038) (lf 92368641532038)) (lf 132503030849681) (lf 14832804051) (lf 778303)) (node (lf 1220629) (lf 4362543145) (lf 139103053766813) (lf 3473729)) (node (lf 8117414157133615890572) (lf 43435608825863) (lf 1117020816129196200) (lf 3375473)) (node (lf 12416524455) (lf 15906480269) (lf 16309313715) (lf 100066161770526))) (node (node (node (lf 112711552966797) (lf 138554706460786) (lf 112711552966797) (lf 112711552966797)) (lf 133602945163411) (lf 12617996332616565440534) (lf 3260675)) (node (lf 5838725143) (lf 68723839311925) (lf 6375989279) (lf 3408207)) (node (lf 2214846481) (lf 963883583378350214) (lf 68727060930667) (lf 3252619)) (node (lf 1417261) (lf 5436465169) (lf 136905641320661) (lf 131953073193006))) (node (node (lf 13892968583) (lf 12416622741) (lf 729173) (lf 3277083)) (node (lf 118209782210711) (lf 4362592311) (lf 57731273482311) (lf 3391835)) (node (lf 105563922071696) (lf 15638077641) (lf 139104127393965) (lf 3408255)) (node (lf 8707709976289488486540) (lf 1080978823225868432) (lf 136905641238745) (lf 1785946)))) (node (node (node (node (lf 2617434119) (lf 133054732320846) (lf 2617434119) (lf 2617434119)) (lf 62126769446957) (lf 981902380739747986) (lf 14020102025498824900668)) (node (lf 5570453523) (lf 101167352037526) (lf 990912328639266970) (lf 3162419)) (node (lf 120407194820755) (lf 106115489988768) (lf 66528037642281) (lf 3309929)) (node (lf 127005875298439) (lf 6241755211) (lf 64329148424243) (lf 86871887822876))) (node (node (node (lf 5033385995) (lf 128658296356966) (lf 5033385995) (lf 5033385995)) (lf 106114751733905) (lf 16443449557) (lf 1056893)) (node (lf 10182981059645553156114) (lf 106115288719541) (lf 995415378645057692) (lf 3178821)) (node (lf 10551960982613844549658) (lf 56630151012359) (lf 59930564976683) (lf 3482023)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 2007157) (lf 117658348077086))) (node (node (lf 11745239179) (lf 1482805) (lf 118211661586583) (lf 3350935)) (node (lf 30238650327059) (lf 68723570810909) (lf 12987084340327049003040) (lf 3539279)) (node (lf 270365) (lf 5436416071) (lf 68727060930637) (lf 3449251)) (node (lf 4094042157) (lf 7583965257) (lf 1135043461982863540) (lf 105565330604086))) (node (node (lf 927837190414745734) (lf 9002857885867424759956) (lf 8120901705) (lf 3440927)) (node (lf 963870385950048390) (lf 4228309023) (lf 1612345848116068390) (lf 3375457)) (node (lf 1482925) (lf 50033081294923) (lf 1974385) (lf 3539327)) (node (lf 1360113478899417126) (lf 63228026200147) (lf 136905574121688) (lf 1982578)))) (node (node (node (node (lf 1237127) (lf 126458199326806) (lf 1237127) (lf 1237127)) (lf 62125695639569) (lf 6241820755) (lf 16980549853)) (node (lf 14161191059) (lf 35737953558569) (lf 8389369947) (lf 3424567)) (node (lf 1286173) (lf 178126521466952) (lf 136905372803303) (lf 3441003)) (node (lf 1035927981531652230) (lf 14027432139) (lf 1666395090623021106) (lf 117658213859356))) (node (node (node (lf 1269899) (lf 131957099724906) (lf 1269899) (lf 1269899)) (lf 7084346957107568115856) (lf 16443416725) (lf 8658034753)) (node (lf 98966516703378) (lf 136901614297257) (lf 778327) (lf 3293509)) (node (lf 10805829783) (lf 12027736550504451858438) (lf 1630362445917274154) (lf 3391859)) (node (lf 58827026554891) (lf 114912858300615) (lf 68727329415253) (lf 131951999451166))) (node (node (lf 11745353873) (lf 7852204085) (lf 118211594469526) (lf 3547567)) (node (lf 47830836371463) (lf 139101174472885) (lf 1859683) (lf 3277139)) (node (lf 532513) (lf 7047094345) (lf 13429788193594314162220) (lf 3219847)) (node (lf 11611234445) (lf 132505178595533) (lf 2039929) (lf 126456051843126))) (node (node (lf 11879587985) (lf 34638441930775) (lf 136354006221012) (lf 3178789)) (node (lf 1269787) (lf 35738221944865) (lf 127008828350631) (lf 3490145)) (node (lf 56628003282983) (lf 58829174300683) (lf 13577380161132188991536) (lf 100065222246416)) (node (lf 11879702699) (lf 63227757748243) (lf 2072819) (lf 117660629778496))))) (node (node (node (node (node (lf 1138823) (lf 133053792796736) (lf 1138823) (lf 1138823)) (lf 35737416622125) (lf 133605092925651) (lf 1925339)) (node (lf 1204243) (lf 101717107957927) (lf 51133398212635) (lf 3326245)) (node (lf 50029859659787) (lf 106115557171377) (lf 1908841) (lf 3408231)) (node (lf 100617059377319) (lf 113813212455051) (lf 132506789224625) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 7852433429) (lf 1139544861982818492)) (node (lf 14161240211) (lf 4362543157) (lf 8389369885) (lf 3375425)) (node (lf 8117414157133615939732) (lf 1630279) (lf 136905372803273) (lf 3309933)) (node (lf 7046832169) (lf 15906513101) (lf 134706483716275) (lf 133051376877596))) (node (node (node (lf 112709673787531) (lf 136355548954736) (lf 112709673787531) (lf 112709673787531)) (lf 1378164161628233746) (lf 12617996333166656897094) (lf 3187075)) (node (lf 2080563219) (lf 1116998273120764072) (lf 6376087583) (lf 3162443)) (node (lf 4362346527) (lf 118211393151111) (lf 15772442795) (lf 3277173)) (node (lf 129204361715851) (lf 5436465229) (lf 13724936101522781667380) (lf 105564793733166))) (node (node (lf 13892968587) (lf 12148170901) (lf 729175) (lf 3375385)) (node (lf 118209782145171) (lf 139100905906333) (lf 16242229475) (lf 3473751)) (node (lf 106113677893777) (lf 14564270279) (lf 139104396091597) (lf 3506557)) (node (lf 12684992653) (lf 941365585509941392) (lf 13872528070710125199416) (lf 1572928)))) (node (node (node (node (lf 1105927) (lf 126457662455886) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 120410953375891) (lf 68727329235005)) (node (lf 5570224147) (lf 101167352135846) (lf 12765570287405265141786) (lf 3457327)) (node (lf 120407194837147) (lf 869298094524989600) (lf 66527500755017) (lf 3539303)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 132506722107568) (lf 133050571571216))) (node (node (node (lf 109962438189190) (lf 133055537627226) (lf 109962438189190) (lf 109962438189190)) (lf 106114751766673) (lf 16443416787) (lf 210015311609918)) (node (lf 1946329107) (lf 66524816023593) (lf 139103053717661) (lf 3506497)) (node (lf 1302559) (lf 56630687899719) (lf 1117024664621220008) (lf 3408241)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 16309182643) (lf 1294366))) (node (node (node (lf 918820095555379338) (lf 138555109113976) (lf 918820095555379338) (lf 918820095555379338)) (lf 100067639189650) (lf 119311441748167) (lf 3285391)) (node (lf 3691175943) (lf 35738221912093) (lf 6241853521) (lf 3440975)) (node (lf 4362346527) (lf 1035941177416278150) (lf 62129722712141) (lf 3375481)) (node (lf 3288703019) (lf 62127843434513) (lf 136905641320629) (lf 136351119769646))) (node (node (lf 13892968607) (lf 16443187381) (lf 8120901705) (lf 3522845)) (node (lf 118209782145159) (lf 4362592303) (lf 57731273252903) (lf 3473755)) (node (lf 160532187676712) (lf 15638143177) (lf 1135039063399415980) (lf 3441023)) (node (lf 1433647) (lf 1728595) (lf 136905641238713) (lf 1884262)))) (node (node (node (node (lf 4764917767) (lf 136353267253326) (lf 4764917767) (lf 4764917767)) (lf 62125695672337) (lf 1089990970819895442) (lf 14020102025498824769596)) (node (lf 10134659219) (lf 100617260679318) (lf 1810525) (lf 3277107)) (node (lf 120407194820747) (lf 106115221553312) (lf 13282160193960348811304) (lf 3342697)) (node (lf 819750800968704134) (lf 6241787981) (lf 1666395641519816786) (lf 1277980))) (node (node (node (lf 5033517067) (lf 131956831289446) (lf 5033517067) (lf 5033517067)) (lf 132504104607913) (lf 14564368533) (lf 8658067521)) (node (lf 99516339626131) (lf 136901614297269) (lf 1135028616763703452) (lf 3195205)) (node (lf 10551960982613844549654) (lf 56630687883271) (lf 58830516477995) (lf 3506545)) (node (lf 15637881001) (lf 1504253957957607498) (lf 68727597867123) (lf 119857371365406))) (node (node (lf 13892722827) (lf 4094074931) (lf 118761685926086) (lf 3449251)) (node (lf 47830836371475) (lf 68723570745373) (lf 12987084340327048937504) (lf 3244369)) (node (lf 2214830097) (lf 5973286983) (lf 68727060930605) (lf 3473785)) (node (lf 7315365933) (lf 5436416017) (lf 1117027414004367540) (lf 113261912113206))) (node (node (lf 927837191354269830) (lf 1499191) (lf 136903762043093) (lf 3473695)) (node (lf 10330573028833030750228) (lf 4228243487) (lf 1612345298024710182) (lf 3408225)) (node (lf 12081004712) (lf 58829979623499) (lf 62129722695761) (lf 85771570872336)) (node (lf 1360121175547961386) (lf 63227623530515) (lf 136905574121656) (lf 2031736)))) (node (node (node (node (lf 1368199) (lf 128657222615126) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 7852433491) (lf 16980549821)) (node (lf 10403111059) (lf 4362543159) (lf 6241869853) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 132506789404873) (lf 3457387)) (node (lf 1384489) (lf 14832738507) (lf 16443662563) (lf 119857237147676))) (node (node (node (lf 1400971) (lf 133056611369066) (lf 1400971) (lf 1400971)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 1056881)) (node (lf 116558702747794) (lf 136902151184565) (lf 778319) (lf 3342661)) (node (lf 87971601793174) (lf 118211393167559) (lf 1630361895557480490) (lf 3424627)) (node (lf 1342097980676988938) (lf 14027448519) (lf 68727329415221) (lf 133051511095326))) (node (node (lf 13892837521) (lf 7852236853) (lf 1777753) (lf 3383707)) (node (lf 47832447049751) (lf 106115557073053) (lf 63229100089443) (lf 3391829)) (node (lf 4362346513) (lf 7047159881) (lf 139104396091627) (lf 3375485)) (node (lf 15906218155) (lf 132505178595529) (lf 66528306077785) (lf 128655075131446))) (node (node (lf 14027071633) (lf 34638307680279) (lf 136354006221000) (lf 3195173)) (node (lf 50029859676187) (lf 96718788228421268288241696) (lf 127558852821190) (lf 3514795)) (node (lf 56628540153895) (lf 58829979607051) (lf 13577380161132188794928) (lf 1179664)) (node (lf 11879702695) (lf 63228026183699) (lf 2072811) (lf 119859653066816))))) (node (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 118211795902611) (lf 138554707362010)) (node (lf 3422724115) (lf 101717107957911) (lf 12765570287955625001034) (lf 3211559)) (node (lf 10404098780955983101962) (lf 106115557171361) (lf 66528037642343) (lf 3424615)) (node (lf 127005338443943) (lf 120410416439435) (lf 132506990739664) (lf 126453501706256))) (node (node (node (lf 1140924423) (lf 126458467762266) (lf 1140924423) (lf 1140924423)) (lf 106114751783057) (lf 102762974726248130400632852) (lf 1056863)) (node (lf 14161436819) (lf 66524816023605) (lf 121510733455517) (lf 3408193)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 136905372803241) (lf 3342701)) (node (lf 7046897705) (lf 14027432077) (lf 134706483585203) (lf 136349911810076))) (node (node (node (lf 95118293049483) (lf 138554572243056) (lf 95118293049483) (lf 95118293049483)) (lf 100617462112403) (lf 12617996333166656897046) (lf 3195139)) (node (lf 2080563207) (lf 1548349) (lf 6376054863) (lf 3342667)) (node (lf 270367) (lf 127007486173319) (lf 1062978719843958954) (lf 3309941)) (node (lf 128654404575370) (lf 5436465225) (lf 13724936103172250435636) (lf 126455514972206))) (node (node (lf 11745353863) (lf 16443154611) (lf 8120901719) (lf 3522841)) (node (lf 100615985488007) (lf 1135012671898681516) (lf 16242262243) (lf 3490135)) (node (lf 88521290514576) (lf 15638012103) (lf 139104396091565) (lf 3359103)) (node (lf 15906349229) (lf 1080978823360118928) (lf 13872528070710125068344) (lf 1687630)))) (node (node (node (node (lf 2617319431) (lf 128656685744206) (lf 2617319431) (lf 2617319431)) (lf 62125695688721) (lf 133605092909203) (lf 68726792364093)) (node (lf 3422773267) (lf 101167352135830) (lf 14832853203) (lf 3506479)) (node (lf 120407060603027) (lf 106115490054320) (lf 66527500754985) (lf 3178857)) (node (lf 127005875364007) (lf 1679437) (lf 1085497268139327664) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (lf 132504104607917) (lf 14295916693) (lf 8658067577)) (node (lf 3557007381) (lf 8120705081) (lf 139103053652125) (lf 3522881)) (node (lf 10551960966121102983190) (lf 56630687948871) (lf 1925227) (lf 3441009)) (node (lf 15637749927) (lf 1695823) (lf 133605898215603) (lf 105563719991326))) (node (node (lf 918828891648401546) (lf 133052988022930) (lf 119311441748119) (lf 3293443)) (node (lf 5838659591) (lf 68723839311917) (lf 12987084340327049003088) (lf 3457359)) (node (lf 2214830097) (lf 1035945575462789254) (lf 62129722712109) (lf 3408249)) (node (lf 4094009387) (lf 7583965261) (lf 139104933028053) (lf 138550143057966))) (node (node (lf 783713206245867654) (lf 16443220149) (lf 729161) (lf 3359007)) (node (lf 819742003734659206) (lf 4362592287) (lf 1612345848116297798) (lf 3490139)) (node (lf 1417385) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 3473791)) (node (lf 26941189349415) (lf 50033618231379) (lf 136905641107641) (lf 1917034)))) (node (node (node (node (lf 4765048839) (lf 138552290541646) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 1744981) (lf 14020102025498287898684)) (node (lf 10403094675) (lf 1515577) (lf 6241869909) (lf 3309875)) (node (lf 981870491076804746) (lf 869298094524989600) (lf 13282196222757367775272) (lf 3359083)) (node (lf 1035923583082487942) (lf 7315529805) (lf 1666395641519816754) (lf 105563585773596))) (node (node (node (lf 1155211) (lf 133056342933606) (lf 1155211) (lf 1155211)) (lf 132503030800529) (lf 16443482325) (lf 8658034801)) (node (lf 117108525670547) (lf 106115288719529) (lf 1135028616763637916) (lf 3227973)) (node (lf 10551960982613777399830) (lf 12027664488512367419398) (lf 1630362445917470794) (lf 3539313)) (node (lf 1400875) (lf 1504253957957607494) (lf 66528306159701) (lf 126454441230366))) (node (node (lf 10671497351) (lf 7852171315) (lf 118761685926038) (lf 3482023)) (node (lf 47832446984211) (lf 11658900734476825231388) (lf 12987084340326780502048) (lf 3260753)) (node (lf 4362346525) (lf 7047028807) (lf 13429734148749316948012) (lf 3506553)) (node (lf 11879686315) (lf 7583965201) (lf 1135041812513849524) (lf 117659958689846))) (node (node (lf 1187857) (lf 34638441930803) (lf 136903762043081) (lf 3490079)) (node (lf 10330573028833030750216) (lf 1581121) (lf 128108608643239) (lf 3440993)) (node (lf 1368103) (lf 58829979639883) (lf 62129454063665) (lf 86871082516496)) (node (lf 1360121175547961382) (lf 63228026216531) (lf 136905573990584) (lf 2064508)))) (node (node (node (node (lf 1630343) (lf 131955757547606) (lf 1630343) (lf 1630343)) (lf 106114751783085) (lf 6241853525) (lf 16980484317)) (node (lf 12013723795) (lf 66524816023607) (lf 68725718605853) (lf 3522871)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 132506789404841) (lf 3539307)) (node (lf 3288670247) (lf 15906480331) (lf 16443662547) (lf 126454307012636))) (node (node (node (lf 1663115) (lf 136355146301546) (lf 1663115) (lf 1663115)) (lf 1466419) (lf 1761367) (lf 8657969217)) (node (lf 116560313360530) (lf 136902151184553) (lf 778271) (lf 3162439)) (node (lf 1318945) (lf 127007486189767) (lf 15906726115) (lf 3473779)) (node (lf 96218878664843) (lf 13893198023) (lf 68727597867093) (lf 136350046027806))) (node (node (lf 13892968593) (lf 7852171285) (lf 5973401685) (lf 3522833)) (node (lf 47832446984199) (lf 139101174472877) (lf 194620672491619) (lf 3359063)) (node (lf 88521357631633) (lf 7047028745) (lf 132507057873101) (lf 3391869)) (node (lf 12685025453) (lf 132505178595473) (lf 66528305946681) (lf 131953610063926))) (node (node (lf 114909770817677) (lf 11437260579666835947558) (lf 136354006204616) (lf 3227941)) (node (lf 50029725442067) (lf 96718788228421268288176160) (lf 127558852821158) (lf 3539297)) (node (lf 56628540203047) (lf 12175328513094859710474) (lf 13577380161131920359472) (lf 105562780467216)) (node (lf 11745452199) (lf 12470404365078758055954) (lf 2072795) (lf 126456722931776))))) (node (node (node (node (node (lf 1204363) (lf 117661569302606) (lf 1204363) (lf 1204363)) (lf 62125695688745) (lf 133604958691475) (lf 2072701)) (node (lf 1812127763) (lf 101717107859607) (lf 12765570287955625000986) (lf 3162411)) (node (lf 87421711769747) (lf 106115557105825) (lf 62129454243913) (lf 3457383)) (node (lf 100616656707719) (lf 981897982156300426) (lf 132506990739632) (lf 128652524994576))) (node (node (node (lf 4899086345) (lf 128657491050586) (lf 4899086345) (lf 4899086345)) (lf 132504104607919) (lf 14564368595) (lf 1056831)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 121510733389981) (lf 3440961)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 1080992019110232232) (lf 3285391)) (node (lf 11879653543) (lf 15906611405) (lf 16309313747) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 136355683172466) (lf 112710479126669) (lf 112710479126669)) (lf 133602945179827) (lf 12617996333166656798742) (lf 3227907)) (node (lf 3691241495) (lf 35738221977629) (lf 6376054815) (lf 3359055)) (node (lf 35736342749201) (lf 127008023044231) (lf 1941613) (lf 3342709)) (node (lf 128654538793098) (lf 7583965263) (lf 139104933028083) (lf 128654538260526))) (node (node (lf 13892837511) (lf 12685090997) (lf 8120901717) (lf 3244315)) (node (lf 118208171532423) (lf 1135011022027194524) (lf 1892455) (lf 3359067)) (node (lf 105563922088080) (lf 14564335817) (lf 132507057627309) (lf 3383707)) (node (lf 15906218125) (lf 1080978823360086160) (lf 13872528070709319761976) (lf 1753174)))) (node (node (node (node (lf 4764803079) (lf 131955220676686) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 1089990970954121427) (lf 14020102025498824900700)) (node (lf 5570256915) (lf 828762948696850582) (lf 14698569931) (lf 3522863)) (node (lf 120407060603019) (lf 106115490054304) (lf 66528037642313) (lf 3211625)) (node (lf 127005338427527) (lf 5436448843) (lf 1990771) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 138553095848026) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 14832836821) (lf 8658067569)) (node (lf 5704491029) (lf 8120639529) (lf 1135028616763703500) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 47834057990151) (lf 59930565173323) (lf 3457393)) (node (lf 12416589993) (lf 44535523139655) (lf 1099011914909499570) (lf 113260301500446))) (node (node (lf 10671497355) (lf 133053122240658) (lf 119311441649815) (lf 3326211)) (node (lf 5838921751) (lf 68723839311901) (lf 12986931216839938277408) (lf 3490127)) (node (lf 4362346525) (lf 1646665) (lf 68726792478797) (lf 3424633)) (node (lf 7315234859) (lf 5436448785) (lf 139104933028021) (lf 1490998))) (node (node (lf 927828394321723526) (lf 16443154581) (lf 991321) (lf 3408159)) (node (lf 963857191810515078) (lf 4228309039) (lf 1612345848116297766) (lf 3318163)) (node (lf 1482921) (lf 1663051) (lf 1135037413930401964) (lf 3506559)) (node (lf 11142112670088899674150) (lf 63227757764691) (lf 136904835801273) (lf 1966192)))) (node (node (node (node (lf 11208302727) (lf 119861129461846) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 5973385299) (lf 16980549869)) (node (lf 12013707411) (lf 35737953558581) (lf 6241869901) (lf 3326259)) (node (lf 981871590588432522) (lf 630857) (lf 13282196226605859799080) (lf 3391851)) (node (lf 1035927981128999046) (lf 7315628109) (lf 1666395641519685682) (lf 113260167282716))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 132504104607889) (lf 14832803989) (lf 1056889)) (node (lf 117110136348821) (lf 136902151184567) (lf 778331) (lf 3260741)) (node (lf 10805829787) (lf 12027736546106405347334) (lf 1630362445917470762) (lf 3359091)) (node (lf 58827026571307) (lf 1504253957890457670) (lf 66528306159669) (lf 128653464518686))) (node (node (lf 13892722823) (lf 4094107701) (lf 118761685827734) (lf 3514795)) (node (lf 30238650327047) (lf 106115557138589) (lf 12987084339227268874272) (lf 3162451)) (node (lf 270353) (lf 5973352521) (lf 13429788191944845393964) (lf 3187075)) (node (lf 12684992683) (lf 101553901283135817486237712) (lf 1135043461982617780) (lf 119858981978166))) (node (node (lf 10035389090458612408328) (lf 31339772796967) (lf 119311374647496) (lf 3522847)) (node (lf 10330573028833030733832) (lf 35738356260921) (lf 128108608413863) (lf 3473761)) (node (lf 30239724216359) (lf 50033081278475) (lf 13577380161132188991568) (lf 95667175669776)) (node (lf 1360121175480811558) (lf 50033618214931) (lf 136904768684216) (lf 113262583201856)))) (node (node (node (node (lf 11208417415) (lf 133055269191766) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 7852466261) (lf 16980484285)) (node (lf 14161207443) (lf 66524279136297) (lf 8389369941) (lf 3277117)) (node (lf 6936696433977169445004) (lf 1745101) (lf 136904835915977) (lf 3178861)) (node (lf 3825541159) (lf 13758980237) (lf 16443662515) (lf 128653330300956))) (node (node (node (lf 15944059559947) (lf 138554169589866) (lf 15944059559947) (lf 15944059559947)) (lf 63225610018867) (lf 48934106587159) (lf 1056833)) (node (lf 116560313417877) (lf 864792845495992488) (lf 6376087639) (lf 3211591)) (node (lf 2214846493) (lf 127008023060679) (lf 15906726059) (lf 3506547)) (node (lf 129204361732267) (lf 114363102478534) (lf 68727597867061) (lf 138549069316126))) (node (node (lf 11745353867) (lf 12416622771) (lf 5973401673) (lf 3178773)) (node (lf 100615985488019) (lf 139101174472861) (lf 133606435250403) (lf 3408215)) (node (lf 106113677910173) (lf 99135754527527676485877768) (lf 132507057873069) (lf 3416479)) (node (lf 11879686285) (lf 132505178579089) (lf 66527500640313) (lf 136351656640566))) (node (node (lf 114910844690577) (lf 11437260579666835947542) (lf 1794139) (lf 3260709)) (node (lf 50029725442059) (lf 96718788228421268019740704) (lf 127558852591782) (lf 3342691)) (node (lf 56628003266567) (lf 120410416455883) (lf 132507057856721) (lf 113259361976336)) (node (lf 96768768688294) (lf 12470512451469814947858) (lf 1990891) (lf 128655746220096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0e106821b0f85 0x1f0c3bb820b0ef9 0x21361b383208f87 0x19b2427c7670e01) (w 0x1d9c35148518ece 0x2156237884290a7 0x1aaa356c6590d59 0x215e33a82ff0cae)) (q (w 0x1a9c42cc7510e9d 0x1cb2353c2ff0bc6 0x11f2396c74f0ea2 0x1d4437a485b86ce) (w 0x13543a7c74f10bb 0x1352430c5e510bf 0x1782431c14b097a 0x214437848658a0a))) (q (q (w 0x18aa434c13310cf 0x1bc2435c65b0eca 0x1d9c3b2486d8ece 0x21c631586f110df) (w 0xf543c2487389aa 0x195438348759066 0x1d2a43bc4f30e0f 0x21e6315886f90de)) (q (w 0x6b4295487b90ca 0x21fe3b3872890fb 0x195c3aa48818eca 0x19de32c86769107) (w 0x155c35a87490e41 0x5f40f745578632 0x221610582fe83df 0x221e414849b0f41)))) (q (q (q (w 0x195c444c76f0c55 0x1cc4339488b8cea 0x30414646738d16 0xf540ab84d4911b) (w 0x224617487ce911f 0x15f2449c2eb0f81 0x1d5c34848958bbe 0x225e14e827c8d23)) (q (w 0x22661b284f70a51 0x161a2ebc26b0bad 0xaa44dc58b0746 0xd9c22b4017802e) (w 0x21fc380402b86c2 0x152428284f10aee 0xf6419047018c5a 0x4ca44ec3610696))) (q (q (w 0x227e1788145018e 0x161a450c55b0b09 0x63427e48a38a32 0x1d743af86f2914b) (w 0x22a632d875a914f 0x22ae3d682df0f7d 0x1aac456c6fb0df1 0x1b3639886cc8d57)) (q (w 0x1b3a457c2330625 0x194c34c46cf8df6 0x19b6454866c8ca7 0x1a9234cc86709a5) (w 0x22352c75d0ebe 0x1b9a458c10d021e 0x22ce37886e78ece 0x1fa245ac63f0fc5))))) (q (q (q (q (w 0x42400448b19162 0xb9a45cc107116f 0x22ee187831303ba 0x1a0c18c86510d75) (w 0x22fe1a083be917b 0x7fa3b5c76b0c55 0x220c2f248c1831a 0x230e3a886e09107)) (q (w 0x231e22388c58ce2 0x1d2c36ec7670db9 0x232e32986709193 0x18ac34587310ed9) (w 0x1a3a466c1f50d17 0x220c37246598cb2 0x220e46186ca8d1f 0xb74467c21d0621))) (q (q (w 0x234e0c6829291a3 0x1d7246ac6dd0de1 0x195c33a48d78ebe 0x23660d681728ceb) (w 0x195e32b86f909a5 0x1a4a46dc21d02e5 0x192e33f82430c96 0x1a0a46ec6b10631)) (q (w 0x17d2328c16b0ca2 0x88446d46838b8e 0x17dc2e588d891b7 0x12e43f348d98bea) (w 0x2386205845491bf 0x1fdc471c0610011 0x239e113830c91cb 0x22474c1110275)))) (q (q (q (w 0x1d9c36348eb8222 0xed4477c6f111db 0x23ce3af86e891e3 0x171c2f848f58dbe) (w 0x13c438386e291ef 0x8b418848f9888e 0x1b247ec2dd11f7 0x1f12036c3bf007a)) (q (w 0x1f243e687c70e02 0x1f16130828a8e03 0x1eaa380c7010f95 0x1f2e3e087c785e6) (w 0x1f160c687c511b5 0x20923e6c18d09fd 0x1d9247fc83507ea 0x214e31582fd10a6))) (q (q (w 0x215e17688570265 0x24063dd84db0f6d 0xbcc0fa86730265 0x241644e858a9207) (w 0x241e25682e3024d 0x14a2484c40508a9 0x242e2c4858706d2 0x2436132859f0499)) (q (w 0x4ca3b7c6fb0edd 0xdac2c5490f9116 0x1954397491186ce 0xf6c28d836c9227) (w 0xc7418f83e886db 0x245e3b38714922b 0x24660b681710581 0x1cea48dc20905fd)))))) (q (q (q (q (q (w 0x1d9c39b473b8ea2 0x24761d1856e8ecf 0x6cc48fc58b0b0e 0x248e0d782389243) (w 0x1cda492c7670e51 0x1d3c26b47379152 0x249e13382e69153 0x22494c74b0bcd)) (q (w 0x1d32495c0e701c2 0x1d5c320492d91ae 0x5ac0008679125f 0x24ce0db81b91263) (w 0x1dea49ac5b50bc9 0x1f943d5893780b6 0x24ee23785e49273 0x1ce249ec5b30f79))) (q (q (w 0x1d9c3a547398ebe 0x24f43df493f8b2a 0x25061b78534927b 0x190632186410001) (w 0x190e32d87150a6d 0x165a32dc8d70e55 0xb9c18647158b66 0x5bc4a1c2330e57)) (q (w 0xa6c3e7494582da 0x25261ed8320928f 0x24ea4a5c5b30c25 0x11bc454893b8542) (w 0x25360be84f29153 0x253e26b874f0bcd 0x15f24a8c5051251 0x1b1a4a9c3d5041a)))) (q (q (q (w 0x195435446c790fe 0x10c42e946558e5e 0x1c6e398871a8d53 0x161238bc75f0e2d) (w 0x12ec3f2472f8a36 0x21fe25b87e88e63 0x1b5a4aac2010b15 0x255e35886d78eae)) (q (w 0x253e1ea8505129d 0x20b2361c7570d85 0x140c2f3495991d6 0x8243c4495b8b16) (w 0x18523e1c7c30f92 0xa8440247c98a92 0x25761b1834a900b 0x15ea4afc45908aa))) (q (q (w 0x1d4438249618a92 0x6540d4828c8e0b 0x7c011845892c7 0x259e217832092cb) (w 0x23963fb806711c9 0x14a24b4c36308a9 0x25ae2c285890362 0xb0a4b6c34308b1)) (q (w 0x10a4190496f82da 0x17dc13585d492e3 0x28c09d49738be2 0x11942f2497588aa) (w 0x17c24bcc5b312ef 0x149a4bdc5030b62 0x25f62f885f50366 0x14e24bfc1b10bed))))) (q (q (q (q (w 0x258c14945398e36 0x37c09d80a112c7 0xc4c13383109303 0x449786b09307) (w 0x9c01286b18632 0x3cc07a80af0156 0x6bc1604025829a 0x5aa497c311061e)) (q (w 0xd8c1a448bd917a 0x12cc18f84b4930b 0x12d61ea84d48967 0x17d24c3c6fb0e65) (w 0x11624c4c5f10366 0x192c0b5496992d2 0x4bc43384d08c97 0x131c064812e9317))) (q (q (w 0x263e122828c931b 0x17924c8c75f0cdd 0x16cc437c62b10de 0x265643884d09327) (w 0x12144cbc8f30ed1 0x18c424c89998c56 0xddc358499b896e 0xd8427f499d86e2)) (q (w 0x232c099499f86d2 0xb3c17d49a184fe 0xe9c2b749a38c66 0x269e2d885e0934b) (w 0x13324d4c2330b0d 0x26ae1e383b311de 0x162a4d6c5490a69 0x235426a49af8a32)))) (q (q (q (w 0x264437449b1888e 0xfdc1f686b08dd3 0xfde281858a87db 0xab417f85e70402) (w 0xdd407d84889323 0x16140f089a49367 0x159c19049a58b16 0x104a4dac9110b0e)) (q (w 0x13524dbc6030bfe 0x217c2f349b990ce 0x26ee282885f88de 0x1b24dec34108b1) (w 0x22cc26849bf8036 0x1a8436249c1890e 0x1b16000837d0c9e 0x15da4c3c9870df1))) (q (q (w 0xec2283c50707a2 0x9fa4e1c4d511de 0x217426848cb9196 0x231409946e18dc2) (w 0x26e4097485d888a 0x26e61e38576918b 0xbc406d88c7025d 0x62428e84fc918f)) (q (w 0x271e1e284d4938b 0x13424e4c88b025d 0x124c4ca49cb88de 0x273e0d38194939b) (w 0x1b924e8c2df061d 0x18aa3b7c62b0ede 0x128c4ca49d38ed2 0x275e24c899493ab))))))) (q (q (q (q (q (q (w 0x18ac3ae875f0ed1 0xc623b4c60f0ebb 0x1a9430a46bb8d76 0x15fe2bf85f08d4b) (w 0x1d963b2886d0999 0x268a372c6fb0dc9 0x1a72436c6fd0d5a 0x9fc3b8869d8d5e)) (q (w 0x8422a49a38c56 0x5644ca49d988a6 0x277600e83be93b7 0x277e2bb89870999) (w 0x18523b6c76d0c55 0x1be637c86fb0ec6 0x114a3b1c2330619 0xd324ecc9d90696))) (q (q (w 0x4c24f0c3bf13ba 0x8414849e390ce 0xae42fb49e58046 0x27a61e3857a93cf) (w 0xa2c146801f0329 0x27b606d812e93d7 0x1d12440c8810c55 0xc642e186b90dde)) (q (w 0x27be0d782908b87 0x27c637a88c30889 0xa324f9c2b50515 0x6a42fb49f5813e) (w 0x13f24fbc52109fa 0x27ee29089f98312 0xd2235ac6b50631 0x27f627d84fd0046)))) (q (q (q (w 0x14024ffc3450a01 0x17c243ec4fb10fa 0xadc1484a018a32 0x281637884d29407) (w 0x183a503c1ad0a4d 0x23542664a098b62 0x11f42294a0b888e 0x283e23e8454941b)) (q (w 0x178235cc6b90631 0x1d943154a118e9e 0xecc47784d28ecb 0x255e4ab83189427) (w 0x1bb250ac8f109a9 0x36c13f46ed8df6 0x21b643684d08df7 0x121a50bc87109a5))) (q (q (w 0xec24cbc62b132e 0xf0426a4a19865a 0x28761a084529437 0x13ba50fc5190b09) (w 0xe409d4a2182ea 0x289619183b49447 0x5a513c2b70be9 0xbd43e140178356)) (q (w 0x1f0e31a88648357 0x227a431c63f10c5 0x1244834865897a 0xdb619e836c913f) (w 0x223a483c6371275 0xba444b488f8c76 0x12d631d84b4912f 0x1f1249dc2f113d9))))) (q (q (q (q (w 0x18ec4d547c58606 0x22a631b88a89357 0x26c24d0c2f11341 0x12ec4e149b18972) (w 0x275e25b89d69387 0x23124f6c4b91415 0x18ec4ef48c5897a 0x270625b89c093bf)) (q (w 0x135a4ddc6371375 0x18ec4a74a0b87aa 0x19363268000929f 0x2327c64f0001) (w 0x191c00046458c8a 0x632480008c8f 0x5aa324c67902d5 0x19f40b546798cf6))) (q (q (w 0x19f633f816a8cf7 0xc620b5c68102d5 0x1adc18c467f8d66 0xd7e360835e8633) (w 0x18aa212c6db0849 0x1d7c212462b8ee2 0xd7e3a8835e884b 0x199232ec6af0cb9)) (q (w 0x1abc33546658d5e 0x1a063ab86bc8cd7 0x1912343c7570d0d 0x1d6433c46458eb2) (w 0x19fe3ac867e8cf3 0x19ea323c7490c8d 0x1d2435a467b8e92 0x1ace39386d48d5f)))) (q (q (q (w 0x19f2000c7270001 0x1c9c18c467d8e4e 0x1936377864c8633 0x1a5a35ac6ef0d71) (w 0x1a8432746978d42 0x1a860d688988c9f 0x26aa35bc4c71275 0x18c44eb46b98976)) (q (w 0x1b0619183be8d7b 0x1db436ac6cd076d 0x1bbe1ba8a188db7 0x162a364c8f30d91) (w 0x15bc0f0816d0a52 0x26623a4c96b0e4f 0xe9c2c4475186ea 0x1d661ab88bc8eaf))) (q (q (w 0x1d7e285850d1179 0x1dc6002809f12c5 0x15ea44cc86b0d45 0x1134146493b9102) (w 0x26ae32686949333 0x23262f288c90889 0xeda4ebc37f13c1 0x23d42454a199106)) (q (w 0x28a601e838a91eb 0x7842b74a2b877e 0x1942516c5850b16 0x17245004a2f859a) (w 0x42401a81209463 0x28d606f80089467 0xb6c1884a3781ca 0x220644085769473)))))) (q (q (q (q (q (w 0xbf251dc89905fd 0x27c20846a58d4a 0x140c0ba84fe8823 0x3ec4c64a3d8646) (w 0x92406f828c931b 0x290628c89a4947f 0x162c2a382010d49 0x24ea352c5190b0a)) (q (w 0x69c145493b8a92 0x29161a384589487 0x804523c2c50621 0x292e19883b49493) (w 0x1212526c3fb1339 0x235c38146c98d92 0x293e3ae86128e07 0x1c22464c0cf1191))) (q (q (w 0xcb427684850dda 0xaf40b9470986ea 0x14bc3074a518576 0x14be46b84850b26) (w 0x115a529ca2913c1 0x33c2224a558182 0x232615088c894af 0x1c4252cc5b10b25)) (q (w 0x1ad43914a5b8d6a 0x144a391c1d30aaa 0x1b8a33cc6790e1e 0x136c22185350e36) (w 0x29761fa8375065a 0x8cc52fc2d702e5 0x154445e4a61845a 0x77411d45518aa6)))) (q (q (q (w 0x15da2a9c313061e 0x3244874a638a92 0x299e28c89fc94cb 0x17d2534c3eb08a9) (w 0x15f2535c2950b62 0x17da32ac2ff0caa 0x12742434a6d856e 0x2943b84a6f81f6)) (q (w 0x49404a80bc8ee3 0xc8c22c4a718252 0x29d600e845894e7 0x29de29a81cf0ab1) (w 0x1d924abc95707fd 0x6942894765878e 0x12ac25683208a27 0x29ee0ac82fa94f3))) (q (q (w 0x114a53ec5490c1d 0x121453fc32307d6 0x114c04f84129503 0x1c842aa4a8388ae) (w 0x1c8628d84fa8aab 0x8dc1884a85867e 0x2a2619f84fa950f 0x2a2e1b283610b09)) (q (w 0x2a362c483690b0d 0xec2547c2370b15 0x1792548c3930722 0xc42289c5e10a26) (w 0x2441fe4a9382c6 0xc4a1fec5950b26 0x291254ac163046e 0xd8c23e4a4581d6))))) (q (q (q (q (w 0x2a661918456952f 0x2a6e1cb83910a69 0x1c4a18bc3170a25 0x229c2684a9d8ca2) (w 0x29f2550c613153f 0xd9427e4a7d8b66 0x27c42684aa38a02 0xd1e1a3845693e3)) (q (w 0x2a961b3836b1141 0xa32553c6a305fd 0x151c2c64aa98142 0x2ab619684429557) (w 0x2abe18e83611505 0x2ac618e833f1505 0x2ace18d851b1459 0x129625384a50641))) (q (q (w 0xa54253c5b10be5 0x1ab446b82fb0c26 0xf0426986fd0de6 0x39c1a346a58d4a) (w 0x2ade0738456956b 0x1452352c5190d49 0xadc1864a5b94b6 0x13ec01181929573)) (q (w 0x97c1264abb89fa 0x64455ec2930522 0x11d422b4abf81ca 0x289422b4ac1867e) (w 0x2b0e2918320944b 0x2b1623a84730641 0x2a22563c51f09f5 0x11742664a898a3e)))) (q (q (q (w 0xd8c4fe4ac9893e 0x10d44b94acb89f6 0x2132566c5191402 0x25ca426c42f0742) (w 0x17ca567c31d0a46 0x25ca568c5cf0566 0xed2569c31d06d2 0x1a1c0dd4ad5865a)) (q (w 0x1cec2c94ad78c92 0x140c27d4ad98ed6 0x2b7628184f095b7 0x244c307897b0aed) (w 0x25ee37988d70dee 0x175256fc2b30be9 0x14844f34ae184da 0x161c0d785f695c7))) (q (q (w 0x8e2572c55b0a4a 0x5bc2ea41d583aa 0xb8c0b94ae78a4e 0x2932170c2e115d3) (w 0x13dc1484a4d87e2 0xfd45564aeb88b2 0x2b7a3b7c76f155b 0x15244ef4adf8b96)) (q (w 0xd9c5594aed878e 0x2bbe2e484771567 0x2bc618d831f08ed 0x49a579c1df0251) (w 0xf1c5314af5817a 0x2bde38384ec94c7 0x1b0257cc4df1511 0x1b9c221848506de)))))))) (q (q (q (q (q (q (q (w 0x6c429346c18dba 0x2bf62ae832095f7 0x278257fc34109f5 0x115a580c3bf06c6) (w 0x2c161a18b038032 0x2c1e18e85cd12f9 0xdf646e86c306f9 0x1b0e29285190329)) (q (w 0x164c2cc82550b89 0x295e2318a569613 0x2c2e1ea815309a5 0xcda586c9870af5) (w 0xcde22284430026 0x2c3e18e833b1505 0x1342588c0e31379 0x19fc35f474f8e9e))) (q (q (w 0x84410b86508d7f 0x14340bd84ee9627 0x2c5e06d8132962b 0xc82360c3f50d81) (w 0x8042bc4b19880e 0x2c6e2f9830d0a06 0xc3a58ec163061d 0x1d142e04b1f856e)) (q (w 0xe6c4b347458d6a 0x96c20f87449643 0x2c8e0718454883f 0x107c3074b25881a) (w 0xe742c2441f8c2a 0xf6428c88bf164f 0x2cae1c083be9653 0x28b24a4c3d91291)))) (q (q (q (w 0x2cb619083db0a46 0x162a597c40d08a9 0x28a445f4b31835e 0x2cce19d8a2a9453) (w 0xc42393c39d0e4d 0x2c9c5164b3583ca 0x1c9e393896a964f 0x28b259bc15f0621)) (q (w 0x18042ff8a2b06ca 0x25c259cc3db0636 0xc8c22349718736 0x21e643c85e69677) (w 0x2cf62bb898709a9 0x124259fc46109a9 0x27fa1dec459077a 0xd1427f49ff8322))) (q (q (w 0x109c2094b418322 0x2d1623984129687 0x2d1e051809b1379 0x2d2627d836b10f9) (w 0x1cfa508ca1109a9 0xcf45634b4b8dca 0x2d361e08872958f 0xefa5a7c1a70325)) (q (w 0x15d417f4b51873a 0x216435184d50bce 0x22243b5886b115a 0x2d564c3857c96a7) (w 0x11125abc3d5096a 0xfd42214b5987ea 0x3241fa885c96b7 0x2d7606f813a90bb))))) (q (q (q (q (w 0xa2a4a8c86b12a1 0x2a945154b5f847a 0x1aea552c31b06c6 0x2d8612a82410d2e) (w 0x188a5b1c5cf0be9 0x31c4d04b658b9e 0xdd436486ee9343 0xc841d385848d93)) (q (w 0x2da628c84fa96cf 0x16125b5c2bd0bed 0x1be42684b6d8bd2 0x17525b8c4a316df) (w 0x2dd62f98b738862 0x2c361ea8b0d0969 0x2a825bbc26d0be5 0x2d5426a4aa18946))) (q (q (w 0x2dee0ab8b0c96f3 0x16541f982750481 0x1bfc34884dd0b26 0xfce2a886510c92) (w 0x13762df85bd0aa1 0xb44288850f07e5 0x17942f087c305a6 0x16cc3098a7d0c1e)) (q (w 0x235c37887670c4e 0xb4637a88590de6 0x179a1f9c42708f9 0x1bfe3138511055e) (w 0x189c1e8850f0af9 0x2df604f800894fb 0xd0c22b401f803e 0x21b6251886c96ff)))) (q (q (q (w 0x13325c0c2ad0fbd 0x11bc4ca48f191e2 0xa9416482fa9707 0x80c102816a970b) (w 0x6c0fd8b4e970f 0x2e2624d89c0969f 0x7fa5c5c4d909f5 0x109c2084b8d838a)) (q (w 0x24a636e89288823 0x22ce26888b30909 0x28661968a191559 0x23d61fa88f51559) (w 0x11ea5c7c8ef0765 0x1bd223cc479063a 0x9c0ab84d506be 0x11ee1158a3886bf))) (q (q (w 0x222251cc2d7061d 0x297a5c8c2ed0c7e 0x2540944b9385b6 0x6b40cb4095824a) (w 0x2e5e00e8456972b 0x7fa5ccc1610625 0x7742c44b9b830a 0x48c0f1804c973b)) (q (w 0x130c0984b9f8242 0x10ac2e94ba181f6 0x25cc573897c9747 0x114c00f845695cf) (w 0x2e9630184e4803f 0x242a5d3c4bd0f55 0xf8a5d4c16d043e 0x2d0c22b43998732)))))) (q (q (q (q (q (w 0x2eb61a1896d1757 0x23a25d7c09d0011 0x102c4af48e981c2 0x2ece0e689309763) (w 0x5a25dac18d0521 0x1ac3984bb7894a 0x6b40c94bb9974e 0x115a5ddc4fb0a02)) (q (w 0x2ef61a1896d084e 0xa4c14882b10499 0x2f06070813a977f 0x14025e1c36b09fd) (w 0x149c2f94bc58682 0x2f261a08bba978f 0x2f2e03080670011 0x2e9c43f88df11d2))) (q (q (w 0x23aa5e6c4bb0fca 0x9341464bcf8226 0x2af40ca816f0352 0x5fc0bc893097a3) (w 0x25844c384d682f3 0x135e106877a82ff 0x2f4e2ff84e30a89 0xcd2343c6870c91)) (q (w 0x169c50e43358d7e 0x2f5e1a084fe97ab 0x115a5ecc17d0fd5 0x25725edc36b06ca) (w 0x257622c8455003a 0x2f765e8801b1579 0x22f254cc45b1531 0x14025efc5b50b6e)))) (q (q (q (w 0x1cc25f0c01b003a 0x1fba5f1cba71796 0x7d4100820d0b12 0xe9c279870b0cb2) (w 0x24e43f8832109b6 0x4ac314817d0fda 0x180439883ad174e 0x10bc3f58bb90f82)) (q (w 0xcec1918137077a 0x115439884590776 0x2e9c09c8be30816 0x2eda385c7cf179a) (w 0x1c2c148847d056e 0x116422a842f0676 0x4e409b840b077a 0x2e9c398805b179a))) (q (q (w 0x10bc22a470b97c6 0xac5994bb7880a 0x1c2c43f4b338636 0x1c2c301887e8e17) (w 0x24205887e8e17 0x2f3409c870b137a 0x2e9c398806700c2 0x22b450589388e17)) (q (w 0xeb409586250d1a 0x1fbc22a845b0926 0x69c1de8bb7120a 0x26f40ca81ad08b2) (w 0x1c2c004887f0816 0x4e409b806700c2 0x2f3409e8ba70e62 0xf543804a0b9772))))) (q (q (q (q (w 0x1fbc50581f50eee 0xb9c18687e30356 0x24142ea84a50be6 0x5b40d481ad034e) (w 0xc8c19d8963048a 0x11640cc8195176e 0x18042fe89bd077a 0x2443f840b0c06)) (q (w 0x16c033870b02ea 0x4dc09c873100c2 0x2f345dc8ba70c52 0xa2c0728bae8333) (w 0x24b4308433b8522 0x1c062728500894b 0x13f20ccc19911bd 0x69c395470b8a32))) (q (q (w 0x3940ca816f02da 0xfda395c28d0516 0xcf45e143f78782 0x1cc64888afc867b) (w 0xd323bbc39b0715 0x1524308487f86ca 0x1914342818091bf 0x19161b1834c8303)) (q (w 0xfe01f80411261 0x10607e80ab0235 0x1612342c4db0b29 0xf2c2be49058a46) (w 0x1a2e34581f6925b 0x282e31d83c71679 0x1e8257ec17d1199 0x111259ec84513aa)))) (q (q (q (w 0x5243be4ba781b6 0x128c2684bb78f5a 0x2f0e31785769773 0x26e25e6c3c70765) (w 0x75c0e249b98c76 0xbbc3e04be383fe 0x2f9e1ba86b897cb 0x1f3a5f4c8ad0e7d)) (q (w 0x2fb63d58beb85e2 0x178a49fc93f0bc5 0x15242828627094a 0x2fbe0328008894b) (w 0x6f610f81ff037a 0x6525f8c74f0bc9 0x284a5f9c01b00d6 0x18a431383c906ea))) (q (q (w 0x2fde551834897eb 0x140232bc6570ea9 0x6a40ff4bf989be 0x21dc3754bfb835e) (w 0x2ffe050829297fb 0x2ea2600c49b17e9 0xf544074c038aca 0x126c3d34c058792)) (q (w 0x29144ae4c078932 0x302e15881729813 0x2c32606c5ff0fe1 0x303e3148627041a) (w 0x30464ae818d00e1 0x1fba609c9bd17e5 0xed41e083c70b16 0x126c26886f111da))))))) (q (q (q (q (q (q (w 0x189c3c987e91272 0x5443c94c158c52 0x5cc1158c15182f 0xac4350807508b6) (w 0x444083812b056e 0x304c608832308aa 0x116405082930352 0x304607480090146)) (q (w 0x304460ac8930fc5 0x6a4609895d031a 0x2405080a30526 0x189c5c44c1181d2) (w 0x304e23787a49713 0x304260cc46f1059 0xf2c4dd4c118072 0x242c2af87ec9837))) (q (q (w 0x306c24d87ef17ea 0x5cc0b482b70fe6 0x4ec09e82950c52 0x1e4c02c877b0fca) (w 0x6a420587e90fd6 0x2574052829303f6 0x3a402f800900d6 0x2f6c2944c1b9822)) (q (w 0x306c1588168983b 0x304407480590276 0x189c1e48a149837 0x116c1918a158c52) (w 0x29460fc45508b2 0x4ec09e818d0526 0x1dec03587e501d2 0x4144e04c2180b2)))) (q (q (q (w 0x267400084950cd2 0xc9c47683b306ee 0x135450a86f10662 0x19a61e486290c4e) (w 0x1fb43fa85610a89 0x13cc26984db0932 0x1c143788173070e 0x1b2c47682b30636)) (q (w 0x28943f983230696 0x19a422d846f08ae 0x5d40d481fd0792 0x1fa427187f10526) (w 0x102c20680a50232 0x25743f58c1b07d6 0x189c3f2877b1842 0x4ec09e812b0c52))) (q (q (w 0x24041806b00b2 0x15860748c1100be 0xe24334c4910c09 0x1fcc2378a148713) (w 0x184365c7e50ef6 0x1b2a60dc0a50012 0xc8c60d89630682 0x306e074845508ae)) (q (w 0x1162610c3d51375 0x162c0528c238776 0x309607480610012 0x10243f68c010fd1) (w 0x5cc5ee81e90abe 0x257400380350076 0x1fbc61280710fca 0x258c60e87eb1842))))) (q (q (q (q (w 0x1fcc3bd80e90c52 0x26f419186ca8813 0x17f42584c2588b2 0x16c426e87f50c46) (w 0x151c42c85e50dfe 0x1fbc4478c0f0dea 0x11f418d834f1222 0x1fcc2048c25084e)) (q (w 0x116c3e0877b0f26 0xc240b083051836 0x57c15b82b1056a 0x4ec09e8561182a) (w 0xa5431486271822 0x97c149440981d2 0x158660a82c30316 0x30524dac4271369))) (q (q (w 0x306e15a8c1180ca 0x5ca612c1571841 0x16ac6044c2785b6 0x141498bbf00ce) (w 0x3a42048c1b0ac2 0x30422b0c4090036 0x10262048561056e 0x1bc22b0c8910fc5)) (q (w 0x17c00446438c86 0x29a604c065177f 0x13f405f84e50b52 0x11544af84730bde) (w 0x2fd43bd40bf800a 0x1e4a608c7e50fda 0x1fa46088c1b8936 0x1ac09b80bf0816)))) (q (q (q (w 0xc4409e815f02c2 0xaec10e81bf03ae 0x302407084090ac2 0xaf40b9821d03fe) (w 0x2fe20485610576 0x9426c827b0b31 0x112c1bb837109f6 0x28941d9845b0bde)) (q (w 0x1bc433288ed0ece 0x1fc424d84d30dfa 0xfac205840d0fd2 0x65c3f283c9183e) (w 0x1940358c090272 0x57c0b087930ef6 0xa543148627027a 0x1f3c05f8561057a))) (q (q (w 0x53460f427b8812 0xb6c09d87930146 0x1f943bd80e102e6 0x1ac02c8c090622) (w 0x2fc13d8561169e 0x10242b082bb057a 0x9ee5f287ce817f 0x161a05fc409017e)) (q (w 0x6a40cb4c298ab6 0x1fd2615c1ff00ca 0x179c2d985031852 0x135437a8859120e) (w 0x17c3f281c50792 0x2f94314862700d6 0x30340e24c2d88de 0x30843f7805f185a)))))) (q (q (q (q (q (w 0x246414a86290fd6 0x30863e78be50fe6 0x71419185430a01 0x1ac02f81fd0d96) (w 0x1f3c5f289191842 0x7f605f80750812 0xdc44ce80cb0049 0x306c242879306ee)) (q (w 0x1b9c42c834f126a 0x1fc43f4815f0cca 0x1bf437886f508fa 0x1014206840b0622) (w 0x99c22b84d507d6 0xb0419183c9183e 0x1b2c3f2808301c2 0x7fc0358c090352))) (q (q (w 0xa54314862703fa 0x10243e78be50ac2 0x2fc3f9846f00ea 0x153449a88bc804b) (w 0x17e43f687f10a96 0x1bfc26e87f50bf6 0x244c42c8a7d120e 0x223c58686f70dea)) (q (w 0x89c16087ef04a2 0x189c0128201035e 0x2f942b082950c52 0x1fcc23784090f9e) (w 0xdd41d84025817e 0x32e0838bc0817f 0x257a012c1570049 0x1643bd41fd881a)))) (q (q (q (w 0x10243e78be5004a 0xc8c36a86ea804b 0x128c4544409890a 0x62c14944dd8792) (w 0x1b2e24c8bf48a9b 0x1b5602780550011 0x283a375c549181d 0x22a618d831f0826)) (q (w 0x301c3cd84a3105d 0x16dc3af88368f37 0x16cc3c548bd8b66 0x189c5f849358f1e) (w 0x10bc2584a0f8c52 0x1b863708b5894fb 0x27c6314862713e1 0x28525e0c1531801))) (q (q (w 0xaf41894bf5865a 0x2dee2378b7a9803 0x301e111821f02e5 0x17cc2fa836b140d) (w 0xc7450385f6983f 0x281e60f85d50862 0x68412b83930eb1 0x1844307857703a2)) (q (w 0xf9a0d0c62f0af2 0xf8a1f2c3e50636 0x15c00443e7863e 0xf1c269457780a6) (w 0x308601d81c48eb3 0x15e2616c16d17f6 0x8d40b94c2f8a0a 0x220c1d84c31845e))))) (q (q (q (q (w 0x69c18a43b18886 0xf0450b43158352 0x188c13385f29107 0xf740b24c338b9e) (w 0x30de1ba8488986b 0x2eba61cc3e10641 0xa4461dc06300d2 0x30d42c44c3d8516)) (q (w 0x1b7e46b86de986b 0x104c54180050695 0x18bc2a48880987f 0x6cc1b5852a9103) (w 0x12643d94c418bde 0x31160a887909887 0x2322623c52109f9 0xe6c51548c988ca))) (q (q (w 0x212a1a6c9e1069a 0x133a624c6310c6e 0x189424d898d10ce 0x188a312c4630c4e) (w 0xa2a433ca7905c6 0xa6c51d498d856e 0x1db2625c1590c7e 0x1fca43bc4db10ee)) (q (w 0x8c00f4c4d88ca 0xda4295401f8006 0x31460f2890a989f 0x884629c2b50625) (w 0x37c5ff8b5c98ab 0x315e052824c97ff 0x20822d2c2650b4a 0xa2a62cc46308de)))) (q (q (q (w 0x16941464c5b84ca 0x317e071800898bb 0x276239bc7370c21 0x13ba630c45306ca) (w 0xb7418647038e06 0xec0ff4c63843a 0xa2c04e824c8077 0x15b43114c658522)) (q (w 0x7fc0c6890a98cf 0x31a60b681d703ca 0x1cc2635c22d02e5 0x17dc48f85f30862) (w 0x31b6292891e8e63 0xd9622983650bed 0x3162637c32d1361 0x122a638c45b0bee))) (q (q (w 0x18a41ba84db17fa 0xc961928a5a97fb 0x296e0a5815b0ee9 0x2eda208c44d0821) (w 0x18bc4b04a5b94b6 0x252e316894a92c3 0x2e9a5dbc62f0f91 0x12fc5ac4ba7898e)) (q (w 0x31ce6048bec96b3 0x26ca2a6c0eb0a99 0x130437749b38982 0x29be2618a6e8ddf) (w 0x2aba564c4b91591 0x13045564aaf86ce 0x2a961b38aa4955b 0x2c5a5c2c62d1709))))))))) (q (q (q (q (q (q (q (q (w 0x12f45c84b17898e 0x282e25d8a0a897b 0x29ea3acc63b0eb1 0x11d41b24a7b8c7e) (w 0x2afe0028abe86cb 0x1dba531c63b14c5 0x4fc312476f8982 0x2e460b68c6c8c4b)) (q (w 0x21ea192c32d0649 0x18b44c9487b8c6a 0x275e18d89d69327 0x2bb23b2c63b0ec9) (w 0x130447a4aed8976 0x2c3631d8b0c91eb 0xd7a42ec4c310b9 0x18bc0bf435f87a6))) (q (q (w 0xec626283b082ff 0x284226ec14d09b9 0x18dc5bd4a118c6e 0x312e1748c4a96f7) (w 0x276a2dac5b51179 0x131438448bd8c7e 0x276e26486da8e13 0x26424bdc62f12f5)) (q (w 0x132456a49918c72 0x141e31d850698db 0x295a564c6311591 0x12fc5ad4a578972) (w 0x2c3e23a8b0e96b7 0x2f3258bc2f1162d 0x12ec3ac4bcd8976 0x1d9625d87648eb3)))) (q (q (q (w 0x28623a8c4c10ea1 0x13143644a19898a 0xd7e236835e8d93 0x1b0252ec4c514b9) (w 0x18fc3524c75897e 0xcb41e483b48d4b 0xc44d544b98972 0x21c06682550482)) (q (w 0x16642c98487090a 0x18a426d83f516b2 0x29d600c8a7498ef 0x2fb463cc18b1579) (w 0x2d6c2d9868e98f7 0x2e261fa8b888d1f 0xc3a3f0c5fb0fc1 0x13ba63ec2bb16ee))) (q (q (w 0x7940b94c7f89b6 0x22b42684c818b12 0x2dc2641c7550946 0xc325b8c6290c4e) (w 0x321e1588c8585b2 0x322640a83c90f1d 0x322e3b983c90f2d 0x7fc01d81db0389)) (q (w 0x323e158830c991b 0x302a648c53f03fd 0xc6c2b74c93856a 0xf046488588992b) (w 0x263e06f898e9923 0xa3250cc3751431 0x5cc1868c9784c2 0x2944af4c999926))))) (q (q (q (q (w 0x326e012828d0012 0x327612680050329 0x32861308c9f98ca 0x328e40a832d106d) (w 0x140230fc61f0b0d 0x1624652c4e50776 0xa4c0df81db0492 0x115a653c18d03fe)) (q (w 0x16a45f04ca98696 0x32b600c82909957 0x59264acc950a51 0x189c5504caf80f6) (w 0x235c5db4aa18c52 0x41c5ae4cb18de6 0x32d60c68c1e9967 0x37c65bc2490525))) (q (q (w 0x32ee65a82909973 0x23e265ec1510f29 0x150c27248f98c52 0x13f4551852a997f) (w 0x140c19187cc8a57 0x141449484469983 0x24a63148627065a 0xf1c637c62718dd)) (q (w 0x33164c781729987 0x331e41b85051095 0x2aa606f8aa916b9 0x1eca664c49b0f05) (w 0x57c4e84ccb8c06 0x333654e851493a3 0x28e2667c1a718c9 0x14642f94a3982be)))) (q (q (q (w 0xcec0c5800899a3 0x1a4031800899a7 0x335e122828a99ab 0x33662f982650519) (w 0x211a66dcb93061d 0x5ca66ec8350a0a 0xac446d4cdf8442 0x2fde5fb850099c3)) (q (w 0x208a671c5491619 0x14ea672c81f0b66 0xea45164ce786ea 0xf043a44ce98b0a) (w 0x33ae012828c8e93 0x11523a7c74f0bcd 0x60c0b94ced8856 0x33be16b82db0516))) (q (q (w 0x195c2f34cf1860a 0x49c28183c10926 0x32340ec85870b12 0xa54649828703fe) (w 0x33c455c88e70fe6 0x26c11386290c4e 0x118c09e8093013a 0x7fa32bc0e30fce)) (q (w 0x324c1438cf1837e 0x33bc4734cf3844e 0x195e04e865719e6 0x151c2ad8b710fe9) (w 0x2dc416c87f499df 0xa1c47382c51902 0x89c2c485470306 0x33bc16288e699eb)))))) (q (q (q (q (q (w 0x162467a8c8d19e6 0x195c3c9816500f6 0x1f9c09e822708c6 0x31a232bcbed01c6) (w 0xc445f58c93056e 0x22677c2270626 0x89c00c82870076 0xb6c6578c8099e7)) (q (w 0x89c0b8816d1903 0x33bc32b8cf311ce 0x11cc5134cf58f56 0xb5c028816499ef) (w 0x2401d818302e6 0x33cc47382270032 0x33d43d58cef0cae 0x33bc00c865701da))) (q (q (w 0xf2442f46578f56 0x190a42fc6290c4e 0x189c50a84d509d2 0x592274c3c90c52) (w 0x89c64c464380ba 0x32665f681830cae 0x239c64c81711901 0x60c3d58cef044e)) (q (w 0x32447c4c8197da 0x1f9a47cc32d189a 0x1fac28188f9183a 0x23e4657858a91f3) (w 0x23e60ba86430fca 0x21840dd85bf0d0d 0xf24016850d09d2 0x189c3f2806f10be)))) (q (q (q (w 0x6ee237877b0c52 0x1fc42d78b391631 0x13a63fa85b10b66 0x13bc30084db0fe1) (w 0x162c3f4884f0a06 0x17941e084990e96 0x242748861141e 0x58c23781bb00c6)) (q (w 0x159c3f684e111f2 0x1fcc3fa85470abe 0xa0c0e48c031752 0x320414a8c93056e) (w 0x60c0c5818d0fd6 0x7ac314862702ea 0x1eac677813d044e 0x2ea20ddcbed0cae))) (q (q (w 0x89c6498ca703b6 0x7fc03480090522 0xa42274c2270076 0x1a1e32b8bed0376) (w 0x1bc0028cab18f5 0xa4c2c4890b00f6 0x1a1c64982b503b6 0x195c3d58cef09d2)) (q (w 0x6ec01d81ff17da 0x2fb40dd8a03044e 0x128c50741bb8cae 0x6ec3e544e988de) (w 0x136c38186108377 0x7a232bc6270a92 0x634295404b8096 0x1c0e21585d48d0f))))) (q (q (q (q (w 0x23e642285b31081 0x14142ca89250af1 0x2b5a2bcc62709b6 0x19f434f41cd839a) (w 0x2ee05d82708d3f 0x249615e82210619 0xfa501c5050bc5 0x47408d80ab015a)) (q (w 0x2ae062864e807f 0x2b631486271615 0x46e5db865b12c1 0x258208ec91312c1) (w 0x196e1ea84d3130e 0x22585cb130d75 0x189c49f4b198072 0x18a431389ca927f))) (q (q (w 0x11641b1896698f7 0x153462f496788aa 0x11bc1ea88608a9b 0x17d2314c6290c4e) (w 0x32b262fc5cd085e 0xd9c2fb4c818036 0x6458c436986d2 0x329e1e5811a9933)) (q (w 0x195e2d985050cad 0x1c22656c20d0ee9 0x325448f470987ea 0x33be071828c992b) (w 0x252a679c18d0515 0x13ba3aec62d0eba 0x252a480c9010a0a 0x29b2453c4d1114e)))) (q (q (q (w 0x33e62928cf596ea 0x17cc67dcb730bed 0x33fe15e852119fb 0x1652680c0e91769) (w 0xae40b947378e6e 0x2e3c2674d038566 0xf244084b8f86ea 0xc8c3c583bf099e)) (q (w 0x66427784f109b6 0x1a3438288ad0fd6 0x1f3c17781f50d12 0x1a245ec87ce8d13) (w 0x1f0422d813d0fda 0x5cc3618cd68d13 0xcec0b2478b800a 0x1f9c26d870897b3))) (q (q (w 0x1fc43f587e90fca 0x27745ec89650fda 0x1e2c2098009046e 0x17ec2fc82010d12) (w 0x160c28184930bfa 0x148c53c8b210a32 0x8dc1168c5f0be6 0xc3c31185f50ec6)) (q (w 0x592344c8e7061a 0x1c265e8847701d2 0x5cc384824f0175 0x29e43448003000e) (w 0x17cc2fa85230a32 0xc3c2fc862318be 0x1d8c1868237045a 0x16042f940bb91ce))))))) (q (q (q (q (q (q (w 0x2aea05dc30d0176 0x173c0b9424f8a32 0xc3411687630176 0xb6416e81728177) (w 0x19c2384c0bb0d13 0x18844d447638e76 0x1c2405d85250be6 0x171e2e385f28177)) (q (w 0x1fac3f48a190fcd 0x2e3a310c7ed0fe2 0x1e4c3f487e50936 0x1f3a384c1990fda) (w 0x186c2f9478b85de 0x23d61ba88f49433 0xaf4590c56502e5 0x2ea5c7c0bb0576))) (q (q (w 0x1ac0b24bd994a2 0x317e433807b07c6 0x118c5ac88d5099d 0x317c18844cf819e) (w 0x17ac31187c10742 0x2ec2c38a8d0b12 0x2e3c5ec82dd045a 0x12e0e3804a98bf)) (q (w 0x20ac40f8625142d 0x133a0e3c1990f46 0x18963f387e90332 0x1f543e983f50d91) (w 0x18943ed87d70fb2 0x18940e387ba8c4b 0xf74258842913b2 0xf043c5849302c6)))) (q (q (q (w 0x12a0e3c13d0742 0x7ac1f1816500c2 0x5840e3404b8742 0x14642f788670096) (w 0x161c54685890622 0xadc2fd85fd0c32 0xb742fc822d0176 0x12e62f8b8f17b2)) (q (w 0x12c31185eb0b0d 0x2e3c5ec822d05ba 0x9ac0b9404b8176 0x161c311822d0177) (w 0x18dc50b41c79352 0x66431b8b828963 0x1f043f9878b0c4b 0x306c3f446c99816))) (q (q (w 0x1eec60b86c88f77 0x48c01b804c8d93 0x9a40b940378252 0x8dc11386c9006e) (w 0x21ca364c1af0612 0x11bc3f947d38c6e 0x1f9c60d84ce8fab 0x21cc5f6802502be)) (q (w 0x66409e87cf0fd2 0x1f543f987f10c6e 0x3ec3c944cf9926 0x1eac06487e68fb3) (w 0xc441e084ce8fb7 0x15942b186c90b16 0x17e42fe804b038e 0xc0e181861e838f))))) (q (q (q (q (w 0x133e23786370999 0x161c11689a91815 0x1b2618181c70c3a 0x18dc44488ad099d) (w 0x6643e0878b0fe6 0x161411383c10d92 0x71c249861d0b0e 0xc320e3c04b0606)) (q (w 0xc3a181c1c70c3e 0xf2438444cf85b2 0x1e4c3bd81530fca 0xc8c5ad87e68c3f) (w 0x2f72364c4fb15fe 0x31dc3f3870981d2 0x1d9c30f86c90fd6 0x1bc44c786dd0dce))) (q (q (w 0x11bc63d82ef0f16 0x5cc3c981530c4a 0x1fc43f9877b1836 0x13942fe804b0fda) (w 0x8dc11985f90bf6 0xc0c11387c1045a 0x17f43f481c713a2 0x5e427e87ea838f)) (q (w 0x40c08081b702ea 0x196409881f303ea 0x524444862b0cea 0x5cc3d5863704a2) (w 0x1fa43f687f30ef6 0x6643e081c70376 0x8cc11b822d044e 0x17e427283030402)))) (q (q (q (w 0x5e602585fb0bfa 0xc420e3c3dd0b15 0x10c42eb478b82c2 0x26a600c813a9057) (w 0x29ba5c1c20b05f9 0xbb43d546e98dd2 0xcb41ba8830971f 0x28ea5ecc3b50766)) (q (w 0x8941884a3b853a 0x317e11583109817 0x24c24b7c17112dd 0x127c35a400f801e) (w 0x29ee1568a7a9263 0x1d1a517c2c9145d 0x127c35d47479626 0x1d1c2e04d058942))) (q (q (w 0x28bc308425984b2 0x1d1e23589c68b83 0x3192498c4a11261 0x23c4ab49c78b1e) (w 0x341e0df8d02811f 0x14da1cbc3970aad 0x126426945578e36 0x2fa65f485949a13)) (q (w 0xed2685cbe117ed 0x31644ca4cc19982 0x343e36b83fc9a1b 0xffa688c15116e1) (w 0x61462343ff882e 0x155633d8554830b 0x285a33dc21b1259 0x311e3cc84a30792)))))) (q (q (q (q (q (w 0x17d25cdcc211735 0x3422689c5cb0576 0x285a684c62f07aa 0x18bc0cc83d50946) (w 0x345e15d8a389a2b 0x239a68cc0d70c81 0x47a12fc26104be 0xf345854d1b83be)) (q (w 0x347600d8b949617 0x30b220dc41b0b89 0x285a2e2c1b31852 0xd5428b4d1f87aa) (w 0xc82279c4ef09e6 0xe9e2c48911074e 0x3462690c237038d 0x11ac26640d181a2))) (q (q (w 0x348e24c86129a33 0x2522692c919124d 0x106c2cc4d278b9a 0x8040fa441b8b2a) (w 0x156e2ad85889a53 0x2b0a1d3c42f074d 0x2b0e2c4858b0ace 0x2b0c61cc3df1871)) (q (w 0xec00c8bae9a57 0x34b60c68bb50516 0x34be60f8265140d 0x16622e2c2230b89) (w 0xec5c64d3189b6 0x171c1b58afa971b 0xdac2fa46838d06 0x34ce56885cf0a4e)))) (q (q (q (w 0x22124fcc1b313f1 0xf842c54d359132 0x10e42e943e18a36 0x1c942ac4d378252) (w 0x1c9638984f28ab3 0x99c1454d398ca2 0x60c6324d3b84c2 0x1cc639885869a7b)) (q (w 0x1e9e3d185b30f4d 0x90a69fc3f50e29 0x126441649ab9356 0x21a426a4d419096) (w 0x3516018837c9a87 0x134c23083c91025 0x2344d54d4789a2 0x26ae10a82fe811b))) (q (q (w 0x232c35b4d498532 0x1a7c16a48cb81b6 0x211234fc25305ab 0xcb44a64d4b87aa) (w 0x7940ee88a29a9b 0x1344230878c9a9f 0x322c59f4d479a8e 0x322459f4d518f4a)) (q (w 0x351c6a884a31096 0x1dfc1e38788967f 0xf243c24c05980a 0x262e07d898a9a8f) (w 0xb4625182d10159 0x12646a8c3c91011 0x11da6a9c4d109aa 0x17d42f9842f06d6))))) (q (q (q (q (w 0x293e24c8a4e9aab 0xf7429282350b15 0x2e0614d8b809aaf 0x1e0a402c29b1009) (w 0x69c55d4d598792 0x18ac33b8ba09ab7 0x262e24d898a9abb 0x272437284810889)) (q (w 0x21da240c889132a 0x27a26afc17d065a 0x261c4dc49e98416 0x2d543ac49878eb2) (w 0x12644144d61878e 0x12643c14d63908a 0xe841f14d658f1e 0x310e62187be9acf))) (q (q (w 0xa426b4c18918c9 0x7d417f8175052a 0x35b628c85f69ad7 0x183c30983950e45) (w 0x35c65178d049adf 0x35ce0018005022d 0x35126bac1ad18c9 0x199c0824d45871e)) (q (w 0x56c3b941058c8e 0xfd44cb464782aa 0x20843d288470936 0x211e1e28d188ccf) (w 0x34662448a4d090d 0x18fc14e84610bcd 0x161c0f2891e9aef 0x20fc24c88269af3)))) (q (q (q (w 0xb940f18120904f 0x35ee2e585f283c7 0x1e521f7c3ef0d61 0x158c50f4d7d8282) (w 0x26ce24d89b29aff 0x122a6c0c1e50b0d 0x1e4a1bdc10306f6 0x31fa4d9c7ed1366)) (q (w 0x2ab44184d8382fa 0x311c4114d85901a 0x12e43bd4c478f02 0x280c3f94d878fd6) (w 0x2e82501c7eb0fde 0x5ca34cc49b0d32 0x32b43dc4d8985b2 0x19dc0fa8131195b))) (q (q (w 0x2e843f44d8b8cb2 0x311e62388069743 0x36360b781710475 0x1dfa26bc4d70fdd) (w 0x1e4a6c7c80f041a 0x8b41864ba19742 0x118c06484809b23 0x364e1ea88728903)) (q (w 0x592622c1451889 0x3656187830d046e 0x2e826cbc46f1025 0xf1c4394d998f8e) (w 0x7d428881809b37 0x6064dd820d0afa 0x365c1e4846f0f19 0x2d8a6cec4d109a6)))))))) (q (q (q (q (q (q (q (w 0x8ac3c54d9f8566 0x368e60288729b43 0x36960a881570ee5 0x212a6d3c2dd1b41) (w 0x21c46ce4da988de 0x36b65d087aa9b57 0x1e926d7c79b1329 0x128c40a4db18946)) (q (w 0x12646444db38f2e 0x1e826dac4d509a2 0x36a26dbc8450946 0x212a6dccd9d0932) (w 0x36e46da4db19b62 0x8c40b18c009b6b 0x36ee0b183129b73 0xf1c42a4dbd8462))) (q (q (w 0x36fe26884d31b2e 0x1dd26e0c79b1a19 0x22ba6e1c157028a 0x5fc41e48af856a) (w 0x5443cb4dc59086 0x1d940a887a09b8f 0x34ec6324dc79b8e 0x203c612880a9b93)) (q (w 0x2f2405c8130efe 0x10de08f8125086e 0xc2a549c2db1525 0x2a1a6e5c1630456) (w 0x1f1c4874dcd82c6 0x3246e8c1451b9f 0x1f1c6028d429ba7 0x20a41068ce29a87)))) (q (q (q (w 0x181c24c8d65104e 0x2c7616f8b1c904f 0x257a671c43108a9 0x375614884590046) (w 0x5926ebc43113b1 0xb9c187830d0462 0x149a6ecc16d02de 0xadc51385f308ea)) (q (w 0x1bf433b8dac9bb7 0xc340ef81269bbb 0x37746df4ddf85b6 0x378e3e38de18f36) (w 0x1bc426a8db51831 0x58c602813110a2 0x1f1c093812901f2 0x20bc60c8d529bcb))) (q (q (w 0x354e6ce8db51aca 0x214437889cb0fe5 0x1f1c6d689cb8f36 0xc2468d4db5828a) (w 0xed46c74d1b85b6 0x1f1c4348d529b1f 0x8045c9830a9bcf 0x5d46f381631206)) (q (w 0xc2e146828b0182 0x1f1c6028d8f03e9 0x372e16d8dca9b1f 0x83401881811b89) (w 0x1fbc3bd83b3104e 0x244c3ea81310fea 0x31432c867711da 0x1bf437886f70186))))) (q (q (q (q (w 0x30146a98de71016 0x289a0c0c1450f8e 0x16762ce85ab1332 0x202e2f984f50b5d) (w 0x266622985e909f5 0x266422784f714d9 0xa344c6880b0b36 0x113c280480b8b3a)) (q (w 0x13dc22c4dc58512 0x17cc6e28aea9bd3 0x202c2d4859f144e 0x272c6cc480b8b3a) (w 0x4ca185c1450616 0x14ac54a8aeb9396 0x1f1c06082891bce 0x36041864dc5828a))) (q (q (w 0x1146f24deb845a 0x37ac6f18de585b6 0x11f4219842f02e6 0x1154004833f09ee) (w 0x29146e2829108b2 0x91c12485a90b56 0x18043f3880b0616 0x1402185c1451ba6)) (q (w 0x226a6e2c28708a2 0x11f4190845709ee 0x2026f6ca85045a 0xc8c6c7822b02c6) (w 0x21f400b865911da 0x36fc18d86fd0de2 0x379424984af0742 0x64400480451bda)))) (q (q (q (w 0x2f46e2829302ea 0x100c2d38db502e6 0x374c30087e7081a 0xc2c15b82b1028a) (w 0x4cc54989ca802f 0x1f1c6f381730456 0x10c42d74081828a 0xcfc27c847d1397)) (q (w 0x5c149845908aa 0x2040608dd30fce 0x180418582b1056e 0x3e44f18d52802f) (w 0x114188812702c6 0x8b46da87c705b6 0x24219842f02e6 0x2a8c522845508fa))) (q (q (w 0x16a42d582830a56 0x20406080170492 0x1f9c18582b1056e 0x5e0a28dd30c02) (w 0xc3416d8d2b02c9 0x376c11684730626 0x91c2cf8173144e 0x1f9c0f582b713d6)) (q (w 0x3752185c0171ba6 0x91c2d580810182 0x18043f381eb13d6 0x278e18580171ba6) (w 0x244418881630301 0x2f423e82db1a36 0x25942018db502e6 0x258c002801f1ae6)))))) (q (q (q (q (q (w 0x1f9c0f582730526 0x30414a80171ba6 0xc2c4f182b10102 0x25720c0c6010bfe) (w 0x20406081810b56 0x5c18589e30562 0x5e6e986010fce 0x202c6ec8dbd1bcd)) (q (w 0xad40c482910182 0x6b42d285f28103 0x60614682911baa 0x350c185c2331721) (w 0xd941a5845308b6 0x30407585ff0b3a 0xad46ec8db90302 0x36ec6ec41818102))) (q (q (w 0x135c0fa43658462 0x354c37e86590b3b 0x16ac6ea49e38f8e 0xd946f380c1051a) (w 0x5c15a80810302 0x18046e981450fce 0x35944138d4a802f 0x21a4040c4d509a2)) (q (w 0xb6c0f28c348303 0x376c1168ab90626 0x27ac12381730b3e 0x602413c1eb1016) (w 0x2a4e0a288698faa 0x166c4a480b704e1 0xb5c186858315fe 0x31ac613830c816f)))) (q (q (q (w 0x51457540b7816e 0x2bfc42d8bd484e3 0x9c405b8c4f122a 0x27ac1458341137e) (w 0x374c30087e703d6 0x37aa05bc0170f8e 0x2f145498b390a52 0x91c14485a902e6)) (q (w 0x1f9c41385ff016e 0x180400b87c71ba6 0xe742c440b78182 0x8dc549ca29117e) (w 0x297c1874aa387ba 0x2bac6e5816314bf 0x209c05b80c1028a 0x374c30080170fce))) (q (q (w 0x34243c640b78f8e 0x36a42378c1910aa 0x2bae2d589bc904f 0x2bac0ca85ab12d9) (w 0x115a5eac28d0522 0x2dc5ea4c199692 0x5c6e981eb0fce 0x231407c8126816f)) (q (w 0x10bc1e082db008a 0x11f403682710866 0x116c620833d1546 0x169c0048173143a) (w 0x7ac1a08bc509fe 0xa1c15b82b1028a 0x1f9c07180eb016e 0x180400b85ff0182))))) (q (q (q (q (w 0x252219ec7c71ba6 0x10c45064bd58806 0x1b45ea85af08a6 0xc7c1dd8a2c941b) (w 0x11442d785d718d7 0x2ce42948d21141a 0xa142ff84e101d6 0xe842574a0d856e)) (q (w 0x240228039024e 0x24540b980bd05b6 0x1f1c0f5806d04e2 0xb6c022812684e3) (w 0x5cc0048039008b 0x16bc2eb8439086a 0x3043f3827108a2 0x11ee0b1847a84e3))) (q (q (w 0x36d4138891582e6 0x38c19e84e1141a 0x7ac14287e701d6 0xadc15886011ba6) (w 0x9c600b85ff016e 0x2a8c5ea89bf0525 0x17fc4de8aeb0682 0xd0c5ea89be867b)) (q (w 0x2836149896312da 0x116422a8c6b08f9 0x30746908a0d0b56 0x17fc0f58b39067a) (w 0xadc3f38271002e 0xcf66e98601016e 0xd0459985a710f9 0x20243ec5ff137a)))) (q (q (q (w 0x5143e38871104e 0x15c4b140818c02 0x5cc23d8dae904f 0x1f1c2d5845508b6) (w 0xcf443e8081104e 0x7ac2ff82710fce 0x5c3008dd3028a 0x2de05b82b70562)) (q (w 0x236422d8b910301 0xad40b689f3034e 0x289a138c0c10bfe 0xc2c0c0845b0b3e) (w 0x60606085ff04e2 0x114c036845b1435 0x1fd424c87e884e3 0x134430a8da8867b))) (q (q (w 0xeec2c48547067a 0x214446b86f104e2 0x27cc2d581330cde 0xc3448f82c5035a) (w 0xad41b287c70466 0x21a40f5816d0bfe 0x3043f380eb0302 0x18046e981450f8e)) (q (w 0xad41b280170bfe 0x167c60f4017816e 0x2020c0c5ff0616 0x6b40d38181123e) (w 0x5c14682910312 0xad40b685ff06ca 0x3ac0044017816e 0xb5c647408181c6))))))) (q (q (q (q (q (q (w 0x154c11d8165016f 0x14c004418182e2 0xc2e0608dd084e3 0x243a337c3c90ef5) (w 0x1f1c0994827828a 0x13541e38db690d3 0x146467a487d9b66 0x236615b82611942)) (q (w 0x1f9c4df8b451ba9 0x33445e885830046 0x9941228cd9144e 0x2ae4116823702e6) (w 0xa440f5860311b2 0x175246cc2b7051a 0x377c22c8d55086a 0x13dc0508097014a))) (q (q (w 0x59467a8173049a 0xa3469785530302 0x116221ac2b70522 0x13dc3f38473136e) (w 0x9941228cd9144e 0x283615b828d0522 0x13dc05284590fcd 0x34bc5068cf5049a)) (q (w 0xadc146829111b2 0xadc66c8cf491b3 0x233610088cc941b 0x1412682611572) (w 0x5d43e381eb0d86 0x2c7c03f83aa8d87 0x5c4130856b1572 0x2b1412680090086)))) (q (q (q (w 0x115c052848f091a 0x181415b828d08b2 0x10d40c884f70fce 0x236450686c31a5e) (w 0x7ac15b828d0522 0x8045c9830c8087 0x196433b8d9903ea 0x5143e38d530dfa)) (q (w 0x26f41a08baa80ff 0x10d614682450fce 0x9343f380a51379 0x10d6301828d086a) (w 0x26fc3f38bbd1291 0x1fc21a81950046 0x374c00b804303d6 0x180c185829102ea))) (q (q (w 0x2943508458886b 0x5cc12687e71bd6 0x10d411b830d04c2 0xa446e980170086) (w 0x323a21ac30b051a 0xa343e38261119a 0x5ca246c29102ea 0x65422c84f71bd6)) (q (w 0x9343f380050816 0x10c0f5807f091a 0xa440ba828d1ba6 0x2bfa03fc0170616) (w 0x241c288bf0b06 0x323c3f38bdd0322 0x13940f58261048a 0x102c4de8194891b))))) (q (q (q (q (w 0x123412687e7000a 0xa3414881eb0c0a 0x116427b8586891f 0x1405281e5032a) (w 0x98412687e705ce 0x1fc11b8a95061a 0xa341488435091e 0x374c00b830b03d6)) (q (w 0x135423d8ddc80ff 0x16244de83c107c6 0x5cc116855f1216 0xd8c22d847d063e) (w 0xa4c052845908aa 0x180c3f387c7157a 0xc2c021807f0562 0x10d66e98145002e))) (q (q (w 0x16240f483a507c5 0x157c16d81b5151a 0x36640b981f7045a 0x354c37e86590cee) (w 0x109c4a441e98f8e 0x26f41a089bf08ae 0x25945de8412891f 0x7a42478195000a)) (q (w 0x15120f4c17503d6 0x157c2c384f5007a 0x70611b81730382 0x1a84190840508b1) (w 0x157c2c4858707be 0xf840e0800902e6 0x70611b82b10322 0x242c1f0c55f02e5)))) (q (q (q (w 0x10d40f482370382 0xc2c02186030fce 0xac40a28dd3002e 0x264c40f41e980fe) (w 0x10d6411882118b2 0xe262728bc50711 0x162c30283b90921 0x8b41c4895f183a)) (q (w 0x11f4217831f02e6 0x29422c845506c6 0xa4c00280070142 0x13dc2c54389957a) (w 0xc7c20083e308b2 0x123c0b9822d1bda 0x123e2728a8503d6 0x13dc22d8b4d151d))) (q (q (w 0x37b4200845908aa 0x123c27287c702e6 0x123e15883890c0a 0x259411689b508ad) (w 0x65460e81730046 0x7a421a8389091e 0x7ac03f82950562 0x5c18580430f8e)) (q (w 0x378a03fc1451ba6 0xf543f741e988f6 0x21c426884d51aca 0x116c3018daf08f6) (w 0xa540b9843508aa 0xa441498245014a 0xc2c02187c7157a 0x1fc0a28dd3002e)))))) (q (q (q (q (q (w 0x316435e8816886b 0x58c6f0448f9046 0x1f1c1588c97061e 0x93400380728ad7) (w 0x7a40b94073851a 0x1fc0ba89e30ad6 0x374c00b830b0086 0x216c45f41e9828a)) (q (w 0x115c5a484270a82 0x123c0f489bd0682 0xc2c02187c70c06 0x1fc0a28dd3002e) (w 0x339443d41e9886a 0x208462c881d1032 0x21144c98840891f 0x13541e38db28ad7))) (q (q (w 0x1f1c0fa46c389a2 0x22b443e84d090b7 0x58c100885b0d1a 0xa34130830f061a) (w 0x1a360f582b10302 0x1344361856b1b61 0x20444c988148d87 0x115c21389b69023)) (q (w 0x14011848f12ca 0x7ac21a81e9032a 0x5c18580430f8e 0x368a0f4c07f1ba6) (w 0xc2c021807f0faa 0x1f1c0a28dd3002e 0x1cc3ea868c886b 0x7ac14881750322)))) (q (q (q (w 0x5c185804300fe 0x36c2247c1451ba6 0x36fc361868d88de 0xac40b9847b10e2) (w 0x10c3e3848f052a 0x5c0a28dd30616 0x306221ac43500fe 0x139421a848f8682)) (q (w 0x10c03f81e90fce 0x7a66e980170616 0xa3414881811939 0x21bc1ea89348303) (w 0xa543f9856b10e6 0x10c3e387d50302 0x5c0a28dd30616 0x6060f481eb00fe))) (q (q (w 0x179c3d384a3198d 0x10d63b5885910de 0x1b0e3d387c30f39 0x1fbc36184a30fe9) (w 0x1fcc268876b10b2 0x116c187816310e2 0x8c126845704c2 0xa341488195000a)) (q (w 0x15aa361c1eb028a 0x10d62688db1086a 0x5cc23d88710faa 0x60436182950562) (w 0x10c03f87e703d2 0x374c0a287c70616 0x6440044043802e 0xbc098407f957a))))) (q (q (q (q (w 0x18ac33a865903ee 0x1af441641819112 0x1b0e0b78d6883d3 0x6b4416cb4d0b15) (w 0x5bc0a287c718ca 0x10c15a8233002e 0x1dec25a87ee90b7 0x1f1c1b28889115a)) (q (w 0x10c15a885b028a 0x2f443b8845486cb 0x6b4638890f0182 0x5bc0f58c65030e) (w 0x1f1c22d82b50d86 0x5c0a2804306ca 0x10e694830c802f 0x210a0c3c8111025))) (q (q (w 0x24d43e143658ad6 0x15ae3c688750f12 0x33e2408c2b50d85 0xd9242dc2b502de) (w 0x1342438c187078e 0x20ec3d184a31962 0xd0422b47a39092 0x21d616e8d909077)) (q (w 0x134424989a70c45 0x19c442888590de2 0x1f1c18685810266 0x1fcc6c481790a06) (w 0x21f6408804b10ea 0x21e4466c04b0fe5 0x30443e88d9852a 0x5e428185f90f8e)))) (q (q (q (w 0x160453c862290fb 0xb6464782651b2a 0x146c43a828d02e6 0x140c43e88d902f2) (w 0x17e43e3881102f2 0x1f1c060890e90fb 0x188c2c0817891b3 0x259616c8c8f04ca)) (q (w 0x65411981ad0605 0xa444b2824d000a 0x140c43c4303851a 0xc0c14a8179119a) (w 0x21f44ca849311b2 0x5c2fc87c703d6 0x12c3ea4303828a 0x1e5a181c0170606))) (q (q (w 0x221c1e388091316 0x1bf407c8d8a90fb 0x59426a8045119b 0x1162022c7c7180a) (w 0x1dea46cc455152e 0x1fcc3f587ef184a 0x269e2fc80169317 0x1bc4268887d09a9)) (q (w 0x350c4348b1d10a2 0x33dc209487d8f8e 0x5924dac0a50b4a 0x2ae458f889f0456) (w 0x5cc30d80a1012e 0x13dc56885f3049a 0x26d422a8459158a 0xa4414686c30bfa)))))))))) (q (q (q (q (w 0x5c6e9822b8fce 0x201a4dfc30b134e 0x188a403c81d1b36 0x5c416c856d0852) (w 0x169412688a90826 0xb6463349e3814a 0x10c4217807302e2 0x17ec22a88d9063e)) (q (w 0x278a039c2910322 0xa344df80730bfa 0x1f9c18589a703d6 0x374c18180170bf6) (w 0x112c62084fa80e7 0x11ec4458d988897 0x78418880451117 0x10a40b982dd0c46))) (q (q (w 0x1f1c03f8413085a 0x15a44e68622808b 0x1f1c02284050642 0x2ac45d1817305ba) (w 0x5d42fe82b10896 0x17ec27282b70a56 0x1f1c4454045856a 0x1354466812680ff)) (q (w 0xc4403f8c0502ca 0x10bc31181e703c2 0x115446c86a90866 0x5d40b982dd008a) (w 0x13943e385fd0a56 0xad415b82b10bf6 0x374c0a287e700e6 0xc2c00b89a70606)))) (q (q (q (w 0x1ce24787e6808b 0x1fe2fd84e50456 0x11403f82b700e5 0x269c2728dd30616) (w 0x11618180170bf6 0x5d455c82011205 0x8ac632861b0182 0x1f5422d85f50b9e)) (q (w 0xadc3ea4073828a 0x5c6e9804500e6 0x26d46ea4045934e 0x17f443e80c1051a) (w 0xa344f18dd480e7 0x17ec2fe8dcf0182 0x11ec6cc407380e6 0x22244398675180a))) (q (w 0xac415a81730bfa 0x1ce3e3880700e6 0x6544f580050499 0x17d42e78c65035a) (w 0x1b3c512407f94da 0x243c1e388890182 0x116c42a8c591b2e 0x457)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,21460351957723708689301513),(11,623980117222848034500711407647),(15,118761685573767),(18,118209916428351),(21,118211527385238),(27,544755279439118145865691332752),(29,96768768655499),(31,5760432126539666088248067928236038),(32,85837127803408787548905491),(33,91281020670894843753783334),(34,571986635572862062954948190239),(37,139104932995265),(54,62871780463815627174445190),(57,1551066595180240798939940775881965069517991833089513619487),(63,5132066197011935298478160536330414),(64,118209782145162),(70,4206091864025759563782),(71,34457559077345613054541851),(74,8117414157133615882380),(85,1841989291568414730),(86,12987016785231180177425),(91,869295345544593565),(93,134702590951592),(95,100949253964441708053258310),(101,968361891486474387),(104,1751930493697449994),(130,1106930760056754487302),(141,37783101309053563100954672),(142,15680295474736128458800),(181,222104838832168),(188,139104396050625),(191,309519165923766793322409361440),(192,316941062101426249375120875531),(194,1121523315976298665),(195,5111781311527319064081239414128696),(204,95),(208,63145794036037720617211347521329856569),(213,1080959577744744497),(221,132504104452159),(222,8892118868581690892434),(224,2765620475870267199402109450976707700910637201),(227,1085495067438088337),(230,2250736989464842010634),(234,7084346957107501006992),(241,5111711971772919535653629929406612),(244,74961444159539076221354016),(247,91277699689437103546294314),(254,73450730012249808406995078),(277,5030631855188873747694439442415647),(295,75264524642109965081100456),(300,297140974715081595626671513649),(303,1085473625216540847),(312,113809252556934),(317,12215238719),(360,309521584070648503351145373713),(362,4575067278447493840924),(368,139100905865373),(385,596745436358569668452930674719),(394,869298093518282912),(395,7627077366491404415415201427030093),(396,220457719136328),(402,297137346941367964621597106216),(410,25995004526041467670028294),(411,6937391252185562137352696987500616),(413,828762947891486858),(414,16913219677),(419,1040450275608019079),(422,4746653366473757432139193024839814),(431,4722834908912837771281),(434,5111781311528573523746344162279480),(436,136903225057464),(438,8892371093803075444872),(445,104576031423285595711201291),(446,32039633624114613744893962),(452,2810231495336879599418366647506325846808117398),(459,37480722275694266527842348),(460,941365585442832528),(467,1085489020795486384),(472,26599578134329822517215302),(478,66499000721098271890817174),(496,1085497818096238760),(498,131955422773392),(499,959381633421082768),(502,27506272503542194532073478),(503,284752506234715910802440798214),(505,136354006196424),(507,132502963167313),(510,916177787583101432530488442964),(511,12470512453119216607250),(516,60147527928094857838059594),(520,119861331779735),(525,921139219441970303187357696050),(527,63140926257734053179022696360545189960),(530,126034796753829742013726740),(538,32155846252775201059788153728385462375816825864224),(539,56826155070416369027793036),(572,16644776150),(573,106114483200145),(576,38689094625429389993836575),(582,22107899822967016831238990148719718577579936628783),(594,2535600817008984079946625629782072),(595,136904768422005),(600,4464535454785588412448),(601,138553297944732),(602,12987016786332369551377),(604,1504258906229694481),(606,28723126303),(615,1139516820946329760),(619,131951059410991),(622,37783396497483990596558865),(628,37783396497475194570670109),(633,891425031574052344718489354278),(643,1657386792527913033),(649,7627077366491404415415201427030088),(661,9150666051479267508390),(663,4650209049288385189583074884517069763633700946),(668,1914089222441615402),(678,7932924208295196156042),(680,37783101318056363772248104),(681,72542670448848202592682128),(682,33853944816841031007174696),(683,1914089222441812010),(684,15053101672080754704428),(685,1139543212648169648),(688,12886392895),(693,62478827583202574600534130421159043088),(699,13892731025),(700,20106926480521241346459497879342301232),(703,9187577559523492823249),(718,11142914363600136429606),(722,16443400371),(730,623991297499098549949783703596),(736,1012749804811233951241069928488),(737,37481017459623294560436276),(738,1139543209292456105),(739,1139547611231748280),(747,1135043461982617785),(783,8634058124475004747864),(784,73148646198859336564539471),(786,66526628003872),(788,36574286196909029418336273),(789,237503102304318),(800,213856219643910),(801,932341340938944668),(802,1035947225669755014),(803,85771571175457),(804,213308745809960),(805,4206091864026900660242),(806,222652312666118),(807,224851335921670),(808,224853617901608),(809,3449143),(810,2596428235151315392007591835336736),(811,2535600816706752625042968336105510),(812,3547439),(813,2596457948433337590067966704353297),(814,3547409),(818,3547417),(819,41210976742341965408275308806224199706),(820,76171255913816586607739034),(821,3547421),(822,3121439),(823,9664340047),(825,2482463),(826,3514655),(827,3547423),(828,33853797224871843798024232),(829,111225898279992691517825041),(830,220455571390504),(831,216059672625224),(832,3187015),(833,76473745663680668939780273),(834,13651113095330943262770),(835,74962256293718160435437736),(836,139101174472872),(837,4722789855322632962086),(838,1135043456008953945),(839,2596457950851484363689409118781496),(840,3186995),(843,3350835),(844,316941063171486037632117628957),(846,3547447),(847,4575067277897738027036),(848,136355079839911),(850,41377110001486067146814062965293547552),(851,2596448045819606860651415803920416),(852,1117027414004408500),(853,2892097),(854,3547457),(855,218258695880776),(856,3099395317538511470598),(857,3285329),(858,222656742391880),(859,10551929453568162258970),(860,508957341333971018),(861,224306009833544),(862,562999987106463776),(863,179775788908616),(864,8377150211930636942867534420050007),(865,1089998115766198441),(866,32039412254177976394006534),(867,3023183),(868,846821113092151445899904245848),(869,37782879876059936581746705),(870,3481935),(871,3514703),(874,10671505553),(875,3187027),(877,4722789864670293966910),(878,3383639),(879,3121495),(880,2596433183889600823457773567344662),(882,3514711),(883,3383643),(884,10588994098295986184221),(885,309519165923748765177789808657),(886,3514715),(887,100949254004974105169363023),(892,13023977845517972111420),(893,93694961032856553415655455),(895,13872496541112807710761),(896,1089999768187879590),(897,1135041812513841332),(898,3449191),(899,3481959),(900,73148498557333508340310162),(901,1121528813870399654),(906,13651153631026661179442),(907,3416427),(909,3481963),(912,1085494518957547718),(913,33853944816845430664527933),(914,1010267275345448851108805279782),(915,623996742093032377856596467912),(917,5111736730875752244242743737704604),(918,3088753),(919,1085497268072218825),(920,76171514199765411257778348),(923,316950433269082905973854011442),(924,3416435),(925,3449203),(930,36272091640008665385730100),(931,106390195037557474279890976),(932,623996742093032377856328007761),(935,316949223900446849186711142432),(936,38689574245281106435366974),(939,1085489020191482032),(940,1585329197416046624),(942,37783396492988639789695036),(943,36573880323514957748928556),(945,3039519),(946,508957341333971006),(947,3383667),(948,38690238436163497690366014),(949,230906032537662),(950,233105055793214),(951,316947410474810426097557692478),(952,1035943925054292115),(955,1053963823470960778),(965,869298093987979409),(973,138553096110173),(977,343044839749648588112817456579601379065888),(979,9298248970029465772060),(989,14631010397),(993,13872496542763753201752),(994,8523265060698026549423),(995,10603716655),(996,114852675792884724251983932),(997,11678236735),(998,1044962120432017583),(1001,4464535452586565156896),(1002,2031705),(1004,85768014127131),(1005,14362591255),(1008,129204831092790),(1026,136352327213111),(1029,75264598429080213343633591),(1032,1089998116370178217),(1043,576512433510932502),(1045,1135043461982658745),(1046,596757223126921367374529019936),(1053,1040450275608486038),(1059,106390195037557475152355401),(1062,14832836817),(1063,3383655),(1064,3383583),(1065,38689094508322055652769824),(1066,136355548889177),(1067,316941062212147251711582658582),(1068,3449209),(1069,76171514204273959291510953),(1070,34759975017706604036620319),(1071,36573843321928873058500625),(1072,316949224343168704756180254752),(1073,1585315452715278367),(1074,19193585695),(1075,9335151509361906786461),(1076,86444025696937483853619222),(1077,227057741840446),(1078,2596457942690238840002795830247453),(1079,38690090862203211029659704),(1080,41875712504042077774517937236064321592),(1081,4722789869618498879520),(1082,1139543209829400749),(1083,316947410622438425180156444710),(1084,38690090808160015501213752),(1085,36574286196931022201487422),(1087,1049465171377447046),(1088,37783101309060161110409278),(1089,7711315535246117027872),(1090,792320314938127972791786790944),(1091,1080983767806247005),(1092,235304079048766),(1094,101167352135703),(1095,1585329197550338065),(1096,12214345791),(1097,11677474879),(1098,911162559004888571988586995760),(1099,11437526296992653131814),(1100,176480206962750),(1101,132506722082992),(1102,8892366588004559020166),(1103,9334975834338937225364),(1104,1139543212648366288),(1105,1121528814205984944),(1106,1044962122311065775),(1107,2596457950851484377202407091175456),(1108,74962330022141614280065170),(1109,6973580914923319853086),(1110,3514721),(1111,1085473625350676640),(1112,86322065752154),(1113,316941063208429079672444764192),(1114,1572993),(1115,716158662817759366),(1116,87421711769734),(1117,9298028309044847181980),(1118,423388948413816894),(1119,1040449725382910154),(1120,1040432131049119914),(1121,3449175),(1122,316939249376847164780711198742),(1123,232759326963731764560974307354),(1124,38690090862203210962714679),(1125,215420307252143256309569151002),(1127,869298093920985248),(1128,1139516820342284448),(1129,1040432131183337622),(1130,2892119),(1131,3416445),(1132,1117010919316668566),(1133,106114953126063),(1134,213310893555784),(1135,114852675792886373922201660),(1136,986407080079573139),(1137,113810124980358),(1138,864778549428076608),(1139,1085473625686343855),(1140,986406526632845459),(1141,986375739971551366),(1142,3383631),(1143,2892111),(1144,38689094629933540585365574),(1145,3416411),(1146,284758551601751309691831050266),(1147,1139547611231748312),(1148,9298249016208954138736),(1149,1085473625686253728),(1150,1139543209829310624),(1151,8929260079443331440723),(1152,7261701871814302299406950306463774),(1154,1121528814205796553),(1155,206716307144759),(1156,972895731307430035),(1157,9150670557827942449320),(1158,16443138194),(1159,4722789855321626238998),(1160,132505715417264),(1161,3481969),(1162,869293695404581009),(1163,3383659),(1164,136351858475181),(1165,792320313167227027617648738321),(1166,1135037413930442924),(1167,9298244509318241452204),(1168,76171219020309195453202601),(1169,7084382987553988771984),(1170,1121502422705234089),(1171,1135011022362738844),(1172,2454451367623817491130021256298518),(1173,118208171532426),(1174,111225898279992691517685777),(1175,9150454358654328406176),(1176,222659493994568),(1177,32340684347767820887670790),(1178,9298248963432396005392),(1179,13892837392),(1180,5234737168),(1181,316950433158366405036788400176),(1182,9298275992726473170974),(1183,299616552599050415966396022834),(1184,1630414672786972770),(1185,623994624701735413707848360092),(1186,9298244486775031799964),(1187,12214345785),(1188,132505379938511),(1189,14020088512500852293692),(1190,13208332681418425950255),(1191,299615645461909798531929210897),(1192,316949224232528776009641082936),(1193,13577380161131920089105),(1194,132506722107441),(1195,34457559077345613054541842),(1196,74959267578856266007511130),(1197,931003754997875986706373214264),(1198,1035946125889749142),(1199,8486470663288824971398),(1200,13577366650333239574576),(1201,8486326530506415587462),(1202,76473450412166856480039091),(1203,995413729243398294),(1204,118211594494102),(1205,9150670557827942711496),(1206,968389382498336903),(1207,136352328261805),(1208,121510196502728),(1209,9298280542513307254996),(1210,7969961801734012715155),(1211,13872528070710125060152),(1212,113643749973274493660618808),(1213,874060931337305936670510252112),(1214,9187577558973267247304),(1215,1121515066820534441),(1216,69519986919886462005698694),(1217,106115020226720),(1218,977398780709625990),(1219,4169450606598893985824),(1220,136905573990569),(1221,9150666050924008161336),(1222,1121502422369714342),(1223,828762948898119827),(1224,7626978365443625745080110658600992),(1225,37783396492988639521259576),(1226,4722789871818059005984),(1227,38689094629935189986885658),(1228,75264672216062556972400838),(1229,562999986703908926),(1230,27506161805062804009533446),(1231,127007620407462),(1232,3468240117676453920799),(1233,38689094494807957900247062),(1234,9298244509318241820880),(1235,601697196515711189552527171615),(1236,87971601793159),(1237,792320313167227027617246085137),(1238,13356005721448725102666),(1239,1121528813870252208),(1240,38688873246482259215908886),(1241,12766200827087828934687),(1242,616567287619954868033512988851),(1243,129206845071506),(1244,1657386792527921231),(1245,36574175471425634928361504),(1246,1040449725517127830),(1248,38689020838453646253621274),(1249,38688873214956512337248288),(1250,1085494518957400233),(1251,828762948831068275),(1252,38689094494794762149904406),(1253,8966135552649935339698),(1255,1035925232752582790),(1256,1139516820946149533),(1257,228707009282110),(1258,38690238337073308623962141),(1259,8486488679886492393677),(1260,8486475169637500305608),(1261,4722722307926835839007),(1262,114363102478471),(1263,34156139369259239916372048),(1264,8486466158589753508040),(1265,344406966300796463449760542128879911198870),(1266,109413756493959),(1267,1121523865061089449),(1268,111225898279994890541080623),(1269,8486331036855090659496),(1270,38689020824942297481789462),(1271,824256049930616982),(1272,27808540869951695685419030),(1273,869295345343209638),(1274,950360688727310483),(1275,1121523315976634537),(1276,1040455771153162409),(1277,1121523315976364201),(1278,8560329705974331457736),(1279,1040455772629557383),(1280,1121530463808970968),(1281,113648177709826065356980280),(1282,15200693629172195131424),(1283,623997044361407791257462669479),(1284,14020628948305098670172),(1285,4169450606598625550368),(1286,76171514204269011489185942),(1287,36574286102347181608861728),(1288,36574286156393677350109216),(1289,38689094629929142471704608),(1290,3246982779830578446353),(1291,4722789871817522135072),(1292,1139547610493198520),(1294,1040450275608510671),(1295,1121528814205984976),(1296,1612380482799722594),(1297,87971601760395),(1299,1121530462130938039),(1300,70730683825120790760251596),(1301,8634058125577939419334),(1302,9298244509318241714380),(1303,1842040971433844776),(1304,9187573055923462799573),(1305,8117288055794293702795),(1306,824246153117778054),(1307,100615985488010),(1308,869295895300268189),(1309,316949223531381346828437291040),(1310,127000640020519),(1311,1094475876803010707),(1312,76171514199766513923891408),(1313,828762948696940713),(1314,1040449725516931207),(1315,106114684551229),(1316,106113609998385),(1317,12322888963682015502343),(1318,34759974995184208725999622),(1319,38690238436155800907399228),(1320,136902151184556),(1321,579425459663930110651060027592),(1322,118761685827607),(1323,188022327492663),(1324,1666466560019808338),(1325,105563720646689),(1326,284758853980834210783664201807),(1327,7121271969352598683805),(1328,1085473625753395357),(1329,13577366650333239771215),(1330,4722789869067534860319),(1331,75264524642109967228846280),(1332,118761685434451),(1333,136903694131257),(1334,1121523865061171383),(1335,12765709898993713274909),(1336,66498742345067554189582476),(1337,118211594076231),(1338,14430126215),(1339,7383693401798483610300883088785451),(1340,139103053611165),(1341,1441218405574623292),(1342,995415378980602012),(1343,118761684885575),(1344,856719797112265680849350508615),(1345,8929206035155875692742),(1346,1085494518957662409),(1347,1085473625686147217),(1348,1121523315976626377),(1349,132506990485703),(1350,132506990485680),(1352,12322848430735546228806),(1353,596757829619378413292138127536),(1354,1085473625417687185),(1356,118207567044679),(1357,1630361895557636173),(1358,198465338834984),(1359,14056995496602202996768),(1360,37783211903933668177215517),(1362,9335137988668561154249),(1363,124524082079557739037982752),(1364,828762947488833683),(1365,1085495067505197165),(1366,103367400792108542938767439),(1367,1089990971021205705),(1369,9298244509318174679241),(1370,1040450275608092807),(1371,972895730300870791),(1372,1121502422705299632),(1373,8560329705972183711912),(1374,1089971726278901906),(1375,1089998115698892935),(1376,1121523315238314134),(1377,9187564032779745624237),(1378,136903762043084),(1379,1121523315976560841),(1380,1585335794150318160),(1381,8560329705974532849870),(1382,76171514204273961841959128),(1383,9298280542513911234761),(1384,1139547610493149365),(1385,9298280542512233455817),(1386,12322888963682485272655),(1387,1918668573440794230794),(1388,38689906390261073732845630),(1389,127008761233513),(1390,1612416766616059942),(1391,1121529912375042229),(1392,1135041812513849533),(1393,1121523315305275561),(1394,9335174030111171870889),(1395,623997044361407791259610415304),(1396,1139514621654532253),(1398,37783101309060160976257103),(1399,5111783788315457720723635441443030),(1400,14564376781),(1401,66497856851808571939332244),(1402,544757697290793402271590924428),(1403,1914087023150121030),(1404,9187573052624927908041),(1405,1080992019110232241),(1406,38689426680319771282898991),(1408,8486479672687237652682),(1409,118761685827719),(1410,118761685901447),(1411,9335174029561080512725),(1412,921139219441970303187357958226),(1413,34155253821948813988233265),(1414,34156139324219942154534929),(1415,9187568539678377894089),(1416,8523364151436311453843),(1417,1842034374364004401),(1418,13208413748962376736809),(1419,1288077325875019807),(1420,10403070086),(1421,7464543302034975121872213387386988),(1422,1139516820946133137),(1423,1121502422705299616),(1424,1139543212782157992),(1425,972895731106373779),(1426,1094493471136735379),(1427,9298244509318241714379),(1428,9187564043225576104141),(1429,1058460275534569670),(1430,76171514199766512648708300),(1431,1094493471136465043),(1432,1085495067505270953),(1434,1067459226371465376),(1435,869298093987979421),(1436,1135040712935071945),(1437,12618469214426132832278),(1438,5111761478491907765274907580547104),(1439,58491143595836943550005854830896799776),(1440,1044962121035997319),(1441,1089990971155439762),(1443,1040449725315375251),(1444,9150666051479267909830),(1445,3039575),(1447,12215263399),(1448,1067467474789310662),(1449,2596448044912543664643410831540256),(1450,13023977838920633810992),(1451,316946806048807617726653923345),(1452,12618090910408166268950),(1453,12618090910408166268998),(1454,824246703410593939),(1455,101167352037427),(1456,35364179619045444287881234),(1457,1139547609419415733),(1458,9335174027361385939125),(1459,8892375600151817486536),(1460,1121528813870399686),(1461,1121523865061171369),(1462,9187582063123053093072),(1463,316950432973840416405562294304),(1464,37782916756028488824389661),(1465,1135041812513890484),(1466,76171514204269013099806900),(1467,1121523863249158325),(1468,316946806048807617728801538080),(1469,4464621031975540883473),(1470,116008611299462),(1471,972895730904776839),(1472,136351656190009),(1473,792320314938127972792055226400),(1474,96718677800160054565314592),(1475,1819489987075645487),(1476,284753715345052500817749450778),(1477,127558852591715),(1478,1053939081573400742),(1479,10603733055),(1480,9298280541963685331113),(1481,106115557032093),(1482,1049465169229701254),(1483,118761685434503),(1484,869295894964723857),(1485,8634116654778761445545),(1486,1085497266528559277),(1487,544755278406032920444406988938),(1488,10552519480646698270751),(1490,16242204891),(1491,12617969311018801094687),(1492,9150670557827942441133),(1493,73148055835491134084399250),(1494,73148055835488931839885447),(1495,98416425255046),(1496,69521315270132641979064454),(1497,18438037404183536125165574),(1498,1040432681274695830),(1499,14020088508102268911676),(1500,106390195055571873393016861),(1501,8523413684433464967302),(1502,968391031765778567),(1503,96217938935942),(1504,3948013102774872154129),(1505,13577366650333306880080),(1506,1040455773166624934),(1507,75264635363109004216041640),(1508,69823804979453883109982342),(1509,13892837522),(1510,183626025787466),(1511,120407194820742),(1512,73148498413213370851410054),(1513,1062978720112394410),(1515,1044962121573064870),(1516,827014676889007141744320053327),(1517,128107534688406),(1518,8929260060206710309010),(1519,36574323099411523991601192),(1520,15503999111),(1521,8633927503594411835530),(1522,11677458487),(1523,4169446096402129813583),(1524,1589834447854518322),(1525,12214329375),(1526,12215107647),(1527,96217938935946),(1528,316949224343168706955740381216),(1529,1035941725024346271),(1530,31133086873890276648419345),(1531,8523413693231168536710),(1532,1094503917571063974),(1533,101716571013289),(1534,19109822912278910582534009236425588762),(1535,824250002012627091),(1536,1121502421899878560),(1537,9335169526511208620205),(1538,131955220938833),(1539,132503232192687),(1540,11745353874),(1541,869298093920878737),(1542,1925234),(1543,34156139297184600427855889),(1544,70729761154583105039228960),(1545,136349911556124),(1546,12886327359),(1547,1277985),(1549,10469744731),(1550,9150634525731381903510),(1551,9187577558973266985127),(1552,15704883371),(1553,968389382633021590),(1555,869298644012302493),(1556,1139543212648366256),(1557,69520060742900351029821599),(1558,128655277023401),(1559,111225898316026438285582384),(1560,132503232192657),(1561,9335174027362191507637),(1562,72846488427326089379168412),(1563,104576031423286146071388186),(1564,132505379938449),(1565,113811467395223),(1566,932346290217803942),(1567,4908912642396202648349303235002568),(1568,131957033476281),(1569,1135026963468754974),(1570,10604478497),(1571,41875022812958481059721096570331447328),(1572,16913465473),(1573,51681409032240),(1574,16643727447),(1575,1117024664621293736),(1576,74962293182682366792278184),(1577,869295345208991904),(1578,869295345141883040),(1579,133055068405939),(1580,16644751449),(1581,1103483076057931942),(1582,1103497919532032150),(1583,869298093786661009),(1584,8597218685024632193230),(1585,1139516820946280621),(1586,1089972277175812262),(1588,74962292998031483535220909),(1590,12322888959833724805151),(1591,255042247670913658701652164630),(1592,127557711626329),(1593,100067303374911),(1594,1022601344229814078840305811543),(1595,4126108869350813421877416341170379249353744438),(1596,8929048386624566739079),(1597,1585333595462426656),(1598,1121523863517569184),(1599,13208386729564038815782),(1600,12349530247),(1601,113945981428163305734930461),(1602,1139516820946329776),(1603,1139516820879220912),(1604,1135020365459718225),(1605,927827294809628700),(1606,1067481766359851174),(1607,869298094457921712),(1608,8892389086209204600913),(1609,106115288719532),(1610,5111781311226231937892171847663784),(1611,851281496925184150),(1612,10403111058),(1613,4665486585323208845665267998572607),(1615,599232499037977971053705937064),(1617,9298194954321929101383),(1618,8929278100995848134822),(1619,309519165923766788373264859153),(1620,69521204589668203077222534),(1621,133606166388871),(1622,8855148803289835233310),(1623,114909770924188),(1625,824246703410618515),(1626,75264635363083714307678375),(1627,1094475325906272403),(1628,1094475325906346131),(1629,75264635363083714307678358),(1630,105563585773601),(1631,16242204843),(1632,827013768461013287110609338447),(1633,279805581965369832403850493974),(1634,6789226072426199376019),(1635,9298276032309361516649),(1636,981863889845329936),(1637,129203220201502),(1638,36271648864101102147436584),(1639,8929052894624254140585),(1640,1121530463808970936),(1641,6789226074074862731402),(1642,13892968594),(1643,828762948898177171),(1644,9187523484988258820246),(1645,869295894427861149),(1646,9150675058121249792105),(1647,869293696008708268),(1648,869296445190447279),(1649,1103500120501665942),(1651,13355924648408021327914),(1652,9298244509318241714317),(1653,7932924208294122405951),(1654,1103500670391722134),(1655,968375087236792467),(1656,1058442681200779430),(1657,1040432681274720431),(1658,623997044361371742119478616244),(1661,76171514217785310546690228),(1662,9298280542513306992820),(1663,76171514204268461733347497),(1664,8523364137141049614495),(1665,136901614297260),(1666,224308761436232),(1667,9187536996336896696491),(1668,106390084321064235808587793),(1669,1040455773099507878),(1670,74961296599082992044326944),(1671,963229180482502800010052812884),(1672,4612172455569883889693),(1673,1121529912375124149),(1674,4612194959272288952337),(1675,1121502422235340957),(1676,7017998477485664975873325538689030),(1678,128108541165735),(1679,38689795615217738617978897),(1680,1085495067438227601),(1681,14020102025498824761404),(1682,9298276009773467353244),(1683,9335174032310597722319),(1685,9187564032777598115985),(1686,1040432681274704047),(1687,623997044361407791257462661287),(1688,13651108587333000773682),(1689,626472924366146514227314466984),(1690,316946805679742117570154979360),(1691,5030644245472993602326812893094028),(1692,7261399777570449922909246547361830),(1693,103916131229862),(1694,8929052894624254124201),(1695,111830250545370408986271794),(1696,1135043460169924701),(1698,32039633637626512138633243),(1699,1035907085978181711),(1700,792320313167227027067490271249),(1702,108202661326189092844003375),(1703,1121528813870096557),(1704,981897974504890385),(1705,7140032177226632345231824473800736),(1707,1121528812259319953),(1708,981863889644429391),(1709,70126220951324129169359015),(1710,38689094625415644085215261),(1711,21269980674613375623865864887892107311),(1712,38689795660253736032665632),(1713,1135039062123348061),(1714,1135026962529230864),(1715,995410430440046736),(1717,53175245572228331539964294621739474976),(1718,1121528813870317752),(1719,63140926257732844179407098236942032968),(1720,4612104892779514535976),(1721,119857371897991),(1722,8929273571555952459945),(1723,13872496536164938293303),(1724,9298244509318241558704),(1725,1121529913448792245),(1726,864776894657339423),(1727,9335174030110903369933),(1728,1085495066230128813),(1729,108203104088588605979025455),(1730,6937163509908092047330395982331991),(1731,1504328729043329103),(1734,1080963428250927248),(1737,38689795615215539594723345),(1739,136353266999374),(1741,38689795615215540735819808),(1742,871584748658430967627545018400),(1743,1139547609419407541),(1744,869298093786652817),(1746,10470162465),(1747,1139516820207952017),(1748,138555109113945),(1749,614080524478497575416338300960),(1750,10552519481752518377504),(1751,623987672012961319271816216608),(1752,1135043456009175133),(1755,1135039057962598493),(1756,1121502421430018193),(1760,5111781304274059573543811921985568),(1761,10604380193),(1763,72543149938048244128399393),(1764,1089975026022015142),(1766,1085473625686122641),(1769,5829747639727407095839),(1770,69521167673662056447795350),(1771,74055192922060975312060616),(1773,616567892894588970784754426024),(1780,8597223188074167853206),(1781,1085495066498629805),(1782,41210956502043482504298924638609924246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398858,get4 s2398858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116c11582b700fd 0x5143e381eb00e6 0x269c18180171ba6 0x173c1264073808a) (w 0x2ae2115c9eb1bb6 0x307c185c1a70c36 0x8ac0b7842d98ca 0x314487422b81c6)) (q (w 0x165c20c86bb0c9e 0x1ce444383d10fe2 0x274c43989950302 0x17f40d38ab905be) (w 0x9344b68083032a 0x16c42e785a5071a 0x8f40ba8c1f158a 0x1f9c115828d0522))) (q (q (w 0x6060f5814500fe 0x69c18682df0f75 0xa444f1896d032a 0x17f448780c1051a) (w 0x7ac2fd87e7132a 0x1f520c0c1450302 0x7ac0c0845b00fe 0x1aa467685d280ff)) (q (w 0x8ae0b181228303 0x28404b81270f75 0x5cc00281e712c6 0x1a24249862317ba) (w 0x17f441380c10302 0x7ac0a287e7132a 0x1fc15b82b50562 0x1cc03f82b70faa)))) (q (q (q (w 0x374c3e389a7008a 0x202a00bc303002e 0x147448f4045856e 0x1eaa039c16d0466) (w 0xb1458d4017802e 0x235c3078bb70b62 0x1fe37b86f31226 0x86010844f1309)) (q (w 0x8ea0c0c59f0be5 0x1464536430383c2 0x36341368ab8871b 0x36c468f878c8833) (w 0x281c632444b9086 0x165e2828952891f 0x1a122d2cc9f13d5 0x1a16420883911f2))) (q (q (w 0x20d441885b311bd 0x2582403c833106e 0x8345ab480b87aa 0x20c62a48768904f) (w 0x21f60c481b109f9 0x21ac3788b3f188d 0x15ac1ea8db69117 0x21ac3a5899510e6)) (q (w 0x1e6468a8822919b 0x23342308781103a 0x309c18749038bb2 0x5c4a9c15f1472) (w 0x2bba4c2c5ff00e6 0x17fc1c68cd1008a 0x269e1238172808b 0x37a24dfc0e9051a))))) (q (q (q (q (w 0xa341488deb0b56 0x37024e6c0e9137e 0x273430089851b4a 0x11400b85ff00e6) (w 0x278e07288e2930b 0x286e51f8247051a 0xfac2d5888d13e1 0x16c42c489490876)) (q (w 0x140c18685e103ca 0x2e40b98deb045a 0x254c259861f1436 0x126463d86f510b2) (w 0x1fa43f387f302ae 0x11e44c287f50ef6 0x1cc02289cd18b2 0x17fc00b8a3f0c02))) (q (q (w 0x22361198172808b 0x28e4187831305b6 0x1e6c441498582be 0x2ae40f286010b12) (w 0x91c6d28173045a 0x1140f589850e56 0x32040ca4883802e 0x222c4e6c0e90522)) (q (w 0x37046f589be9437 0x286c59c86010a52 0x26146d281eb1106 0x250a294c017008a) (w 0xb41f6488382da 0x111c00483330656 0xcce06080e513e2 0x1f9c1998bf30521)))) (q (q (q (w 0xf642a786dd158a 0x134c30f8b710de2 0x1fa451383c108b6 0x1fb4300859f0b12) (w 0x1e4c3fa84a30fd6 0x8b418681e5058a 0x91c4418a3f02e6 0x7ac2ff89850e56)) (q (w 0xc340f2890b002e 0x220c2948173045a 0x26146d2872b048e 0x11600b81eb008a) (w 0xd8c397853d16d1 0x10c4074847706d2 0xe3428c8cd1141a 0xd8e3018dc08667))) (q (q (w 0x26da1b4c0170666 0x26f422b8427014a 0xa346d583ed8682 0x1e6c6d2836901d2) (w 0xccc301881112a6 0xc5a1b4c017008a 0x183c32885550e26 0x216415782a705a6)) (q (w 0x1bd42748aa111ae 0x1f5463d85b30de6 0x1fd43c987f10fe6 0x36943cd833306d2) (w 0x15c4296860312a6 0x114408801709ce 0x10c42278476862f 0x33445b48ab3141a)))))) (q (q (q (q (q (w 0xcce272838d0a32 0x10ec248837f0641 0xa342e88097014a 0x238c08880df131e) (w 0x222c4ca836d0926 0x2afc0148c5908f2 0x204430289531b4a 0x11418b8333002e)) (q (w 0x196413080428053 0x1c37e824d0087 0xda60f580711b3a 0x26f4246840b0499) (w 0x10c315436d887a 0xdb40388007049a 0x3a4146829102ea 0x181455f81eb0052))) (q (q (w 0xa60228317002e 0x144c01383d300ed 0x194418687130402 0xb14169865d10b2) (w 0x1bf437a82af054e 0x16cc63d84e91542 0x1fc43f987d50946 0xa43fa877b0f26)) (q (w 0xc5c4a98da50666 0x15c400b84e71022 0x1b043f24027808a 0x1fc43f487e70972) (w 0x23b4384877b0fd6 0x116c2c184d10de2 0x1e6c1868a270be6 0x28e4130890d1b4a)))) (q (q (q (w 0x216c2d289eb131e 0x9c022801703d6 0x8cc2d240298c06 0x10e0af8a390626) (w 0x1fcc3f387671a7d 0x1bc43fa87f10fd2 0x25144e68c5909a2 0x3694395879b047a)) (q (w 0x7ac30180290086 0xa60138045002e 0x1de64484a31915 0x21ca153c9e317b9) (w 0x1f92157c99500ee 0x1dec3f587e717ea 0x116c1538709055e 0x1694132898f144e))) (q (q (w 0x7ac021872b128a 0x1a346ce42d3802e 0x21ac3788da5055e 0x31ea153c2a7055f) (w 0x136c25185b317d2 0x1fac3c987f10fe6 0xb4c15387f50fda 0x251411e85a5131e)) (q (w 0x7ac0218da50e56 0x9c0148045002e 0x27cc2d4887c804f 0x9c2a981890626) (w 0xa600b815f03d6 0x1e82021c54916f5 0x196a022c77307aa 0x1e4c3f7820d0946))))) (q (q (q (q (w 0xa9e3fa877b0fda 0x9c2ff80291b4a 0x1ca42cb87ee8053 0x55c37542d390d6) (w 0xb4c3fa87ed0fde 0x6043f5877b0fe6 0xa440748c710bfe 0x154c0d881a713e6)) (q (w 0xa400b815f0626 0x1f92014c1eb004e 0x1f9a0c0c7e71b0e 0x275402242d388c6) (w 0x364c422431790e6 0xdb618b83338f1e 0x1fbc3f9820d0085 0x10e3fa877b0fda))) (q (q (w 0xa46d285ff054d 0x333c2a94029804e 0x7ac0af8a390626 0xa9e0148027002e) (w 0xa4450689b51bd1 0x36ba1c6c0e9051a 0x369400b838d05a6 0xaba1c6c2a70052)) (q (w 0x5c074828d07da 0x3434301838d054e 0x3694301879b071a 0x984186438d854e) (w 0xfb6247872b1b1a 0xfb4466846f0895 0x5c0f5838d07db 0xa9c6d28029004e)))) (q (q (q (w 0x33d420c85f2871b 0x1fcc3ea82d08897 0x244c2be85030896 0xf5410680ad0dee) (w 0x1e4c3f887ef0946 0x12360f587f50ef6 0x12e63b988270f41 0x27543c788271089)) (q (w 0x266416944b98972 0x31942ea84f70856 0x12e422d85f50832 0x36940f5844b0a06) (w 0xa9c246838d09ca 0xc5a1c6c029004e 0xf543e943179b4a 0xc5c3c7884b108a))) (q (q (w 0xd041b443179b4a 0xa34148845702ea 0x304c62c84a301d2 0xe3418b845b1b52) (w 0x12346d28017157e 0xfb40138029054e 0xa41538da5091a 0x9e00b81eb004e)) (q (w 0x22014cc810011 0x32cc36a42a7809e 0x1b521b4c161062f 0x5c01381611552) (w 0xe366e38994804f 0x57c1f6ccb30011 0x309c21b4419802e 0xac4225c109006a))))))) (q (q (q (q (q (q (w 0x12360af8cb3056a 0x12e63b686cd0301 0x1f943f681570d95 0x12e43fa877b0fd2) (w 0x42c03385ff1956 0x57c00d82930276 0x9c246841901ca 0x2bcc18844b9802e)) (q (w 0xc6c257817305b6 0x29d4201847d017a 0xadc15884b908ae 0x4ec0858cb3056a) (w 0x10640af80e5003a 0x106600b8027091a 0x169c4cf843b0641 0x16c427e889b0b16))) (q (q (w 0x1fcc2f385e50a06 0x12cc26886f510b2 0x369414a86010f36 0x11e462c83090832) (w 0x10a246c027056e 0x10e01382b70bfe 0x1ac225cc139002d 0x6e41b980cd06ba)) (q (w 0x14dc29a80f301ee 0x16bc21d84d90152 0x20c1248949080e 0x243f4861f0b7a) (w 0x151c3f687e70fea 0x140c2d8858b0b0e 0x21643f985e70bca 0x1bc437a8665122e)))) (q (q (q (w 0x316423c84d10dfa 0x2a6259879b1b4a 0x116446c84f91395 0x1034592829301ef) (w 0x180405480090492 0xc2420c82b7052a 0x2a62ff84b9004e 0x65414982490011)) (q (w 0x9c15a81eb0152 0x187a054c0430972 0x2a400b860100c2 0xadc62c85ff0832) (w 0x18943f940a9804e 0x94300879b0373 0x369415b80170152 0x2912054c0270832))) (q (q (w 0x1405c848d0b56 0xa4c01382b10832 0x5c05480e50322 0x23bc59f40b98086) (w 0x187a0c0c7e70302 0x180400e845708b6 0x36942ff80670302 0x5c05480e50172)) (q (w 0x2a620c8027056e 0x2e61168d810621 0x179c281818182e6 0x134437a88590fe6) (w 0x1c21b9c79b18b2 0xe408a8b47000a 0x18041b980e90276 0xac414a801703d6))))) (q (q (q (q (w 0x10646d282b5056e 0x10e02180a9004e 0xe40388b470011 0x3694300837288f3) (w 0x140ca8bfe86e7 0x45601c8114832b 0xdcc07486010276 0x106415b82b1052a)) (q (w 0xad40548043032a 0x262c0f58017004e 0x9c15b82950086 0x21642f387f28087) (w 0xf0426680a98dea 0x2e40f285030b12 0x316448a89270f36 0xdce11b8a87052a))) (q (q (w 0x5cc22c86a10171 0x3a436a840d17fe 0xadc158860106e6 0x10c0b08027056a) (w 0x2f9c49c4373802e 0x4ac3f787ed0fd2 0xda4300879b00ea 0xdcc2ff80170086)) (q (w 0x1d601382b718b2 0x103459280f717fd 0x1d407486d50492 0x10c0b08027056e) (w 0x6541534075802e 0x10c0b0805500ea 0x9c15a801703d6 0x36c41e0895a8087)))) (q (q (q (w 0x21ac4ca88730e96 0x1e4c2d984e880eb 0x3de3fa87f10fe6 0x3dc1848c5900e9) (w 0x10c09e801702be 0xda60138295056e 0x26f4248803d00e1 0xdce18f840112ce)) (q (w 0x2f3c1b98ded02e5 0x2afc30184e50712 0x2a4269437381d2 0xf0428187d50f36) (w 0x5cc2af85890b0e 0x7ac1b483730c0a 0xad415b82b1052a 0x57c0138309027a))) (q (q (w 0xdb2054c0170086 0x3dc05483738faa 0x10c09e801702be 0x2a60138295056e) (w 0xac41c48bf3055d 0x2a41b480e9056a 0x57c14a813d01ee 0x9c15b8043002e)) (q (w 0xad4158890b07c2 0x9c15b80a90612 0x4f40af80f706e6 0x9c15b8295002e) (w 0xb6c47d40a98086 0xad41588173055f 0x5cc116807486d3 0x3dc15a82b118b2)))))) (q (q (q (q (q (w 0xa5415b80431b4a 0x11e409d4373804e 0xda41b9441981d2 0x10c55f8419004e) (w 0x12360f580170152 0x112e659844b0011 0x112c6d280f706d9 0x2afc20c8c59091a)) (q (w 0xac414a801703d6 0x10c01382b5056e 0x2a41b4436d8152 0x2f721b9c373004e) (w 0x262a0cac0e9032a 0x2a41b6819506e6 0xadc14a801703d6 0x2a60218027056a))) (q (q (w 0x3e443c866712b1 0x305c07b436d98b2 0x2ffc0e0860481ef 0x3dc1b686d511d2) (w 0x140c0278a350276 0xa541b489270172 0x10c01382b5056e 0x5c0b08a8700aa)) (q (w 0x314449341c18152 0x2a1c11b81c1062e 0x58401382b5056e 0x112a0e0c0170152) (w 0xe3218bc16100aa 0x2d74088879b00b6 0x70418b80f702c2 0x5c15882b50152)))) (q (q (q (w 0x9c15b8c59052a 0x2a402a82a70086 0x21c44784111802e 0x1154191845b030e) (w 0x6540518b4708b2 0x1b5409d88e90f36 0xc5c07b811101d2 0x10c05481610382)) (q (w 0xa5415882b7056a 0x10e00b81eb004e 0x33aa054c5f91671 0x131456a411181d2) (w 0x2fe26080be830f 0xdea0e0c63d0cf5 0xacc66c43178986 0xdb60b78cfe86d3))) (q (q (w 0x1d1a1b9c63d1109 0x18d4617437b8976 0x123625b8d088897 0x352225cc2eb1235) (w 0x18dc42344c385d2 0x13de0748c9a89d3 0x217a27cc267192d 0x55c314451382ae)) (q (w 0x154e17888ca8a53 0x2bf2263c4c7118d 0x18dc430455585de 0x169e31d8b568b2f) (w 0x28ea25fc4bf17b1 0x18c452745ab85d2 0x1746318886c8b7b 0x1b82264c4c9121d))))) (q (q (q (q (w 0x13146af45d5896e 0x18a625b8698898b 0xfa32dc4c10db5 0x12dc6ae403f829a) (w 0x197604d8c98829b 0xdea1b9c2eb06e5 0x12ec274437b8c6e 0x13a617886fa8977)) (q (w 0x30da333c6311a45 0xd9c569467b8982 0x1a6631d8d608d1b 0x1a3a360c63d13d1) (w 0x18e42d5468f8c5a 0x1b2e317893a8b57 0x16f236dc22f1a55 0x5542e844b7896e))) (q (q (w 0x132617984c88b7b 0x18a2262c2ef0989 0x130468c45d18282 0x5060a0814c8983) (w 0xf9a314c3c90765 0x1a1441943e7863a 0xf542b546859086 0x29d400e8baa8ad7)) (q (w 0x1bae0ed81728dc3 0x221c02283d51991 0x187a022c99510e6 0x1f9c3f887e918ea) (w 0x1fa230fc4d10de2 0x313c36e87f10d92 0x134430f86f107ca 0x69c2d287bb09ca)))) (q (q (q (w 0x1b260f58d8d18ca 0x5e42c187bb0c3d 0x57c09e85fd0d92 0xc3400b8c5902c2) (w 0x2c343bd45838086 0x17ec2c1461f8fde 0x14142d345838086 0x1fcc3bd820d0d93)) (q (w 0x1b0c37dc7ef0fd6 0x1d9c63b470982e6 0x31ec37886dd0dce 0x1fc43f987e90f76) (w 0x31643f687e70fd6 0x1cbe3dd89948e57 0x271462c82730e56 0xb7438485fd09ca))) (q (q (w 0x58462c858305b2 0x10c09e801702be 0x160c16e82d902e6 0x17ec02145838086) (w 0x143c2888bde8e57 0x169c29481c90a96 0x1dec0b9820d181e 0x1fb43f787f10fe6)) (q (w 0x14462fe80448a1f 0x140c3a745298a1e 0x1fcc2fe81790f76 0x1d1e2b285888a97) (w 0xad4158854b0a51 0x10c3958583052a 0x31640b0815f027a 0x8c43844529802e)))))))) (q (q (q (q (q (q (q (w 0xc3c16e82d90626 0xb640b980430a52 0x10c294830f05ba 0x27441188da48a97) (w 0x31642a581730626 0x5c18782d905ba 0x188a2a5c5290086 0x8ec18181df1a6e)) (q (w 0x17f402282df0622 0x7ac28789950926 0x8ee6d38172808b 0x1dea022cc59008a) (w 0x11411d830382ae 0x152c14a82b50562 0x17ec2948043002e 0xb6444640458086))) (q (q (w 0x8ee18788750626 0x8ea287c2b502e5 0x10c29480451926 0x10c294804511fa) (w 0x5bc361842c808b 0x7c211dc04b056e 0x2b1c3f283b30a62 0x17cc2fb85cd08ee)) (q (w 0x1bc4281865911da 0x12d41ea88270dfa 0x1fb43f7877b0c3e 0x5d402584e502c2) (w 0xb74186820118ca 0x7ac11d85a502e6 0x10c02282b7002e 0x363464741f185a6)))) (q (q (q (w 0x17ec0f8423b85b2 0x5c0f581610476 0x7c602180450096 0xb7463281a702e5) (w 0xadc58f831305b2 0x10b409e81f0885b 0x314a022c043008a 0xac426741f18462)) (q (w 0x10c2fc8044885b 0x58409e86fa808b 0x26f403844cf802e 0x14a61268007014a) (w 0x2afc29481110a21 0x57c09e80e9099e 0x10c02281610476 0x17e43ea81eb002e))) (q (q (w 0xad46ba44cf8086 0x3752288cc1d02de 0x5e2298c28d18ae 0x3a426785f90a22) (w 0x152e0218045002e 0x1a844548a7d08ad 0xa44662817312ca 0x57c074828d10ea)) (q (w 0x5e42fc88110bfa 0x115c1f984588b07 0xac429482930d42 0x5e455f8bdb0b06) (w 0x7ac267854b0bf2 0x58402280e90086 0xc2c2d243f3802e 0x9340028529183e))))) (q (q (q (q (w 0x3a415b8291051a 0x17e40b0804b0476 0x11402181eb07e6 0xad4554423b802e) (w 0x656074819517ba 0x11e46d381f102e5 0x4ec2168195157e 0x2aa4014419581d2)) (q (w 0xa6074813b0072 0x11411d85f90329 0x5e0f580170086 0x10e47987390a5d) (w 0x20ba022c6030fd1 0xcb43f2419590ba 0x1fa424e87928477 0x21e44c98cc68617))) (q (q (w 0x140c59d84fe87e7 0x1dac461846510f2 0x12761e5818688f3 0x1f02267c13901dd) (w 0xad400b816f1a7a 0x5d45af87368a53 0x195c2d9854909b6 0x1fd42a487ee8a5f)) (q (w 0x3164100861f0fda 0x20d22a5c13d044a 0x23e44a788370b66 0x33722c1ca0f126a) (w 0x21642f38cc70b66 0x12d41ea86f50b2e 0x160e2c18d651ac6 0x5c3e0854b0619)))) (q (q (q (w 0x187e14a898a8a97 0x10d232bc29501ed 0x58c32b886b0de2 0x316414a813d0c3e) (w 0x14a427286870a96 0x1dea21ac0170f82 0x152e3f787eb0d92 0x1d2c24c856b1051)) (q (w 0x21ac4ca833310e6 0x152a199cc59027a 0xc34100813d18b2 0x15ae18682250fe6) (w 0x3da2c1c6030b05 0xa5409e858302c6 0xcce30183328b07 0x160c199816306c5))) (q (q (w 0x10d42b58c59027a 0xd8e3f980170f82 0x2ed46408cd7099d 0x7fc10e830902e6) (w 0xd8c0c6852b0a86 0x14a400b87c1086a 0x21e41f98cdc86c7 0x1b745ac804487e7)) (q (w 0x11942d987c30e96 0x1fc43f787eb0fb6 0x10d63f987e70fea 0x1fbc3bd82d10f25) (w 0x2dc2168c7f50fe2 0x1fbc3c984610a92 0x133e3f687e70fea 0x21ec3d185b30fe9)))))) (q (q (q (q (q (w 0x1d6c4038c59167a 0x2e4c09e84cf10d6 0x118c5b8456b858a 0x1e9430a875b10d6) (w 0x2e4c425813d1b62 0x212c421883d0a92 0x15ae162856b1042 0x1e4c23085b31541)) (q (w 0xb143f387f50fe2 0xccc0b084348b07 0x10d2199c13d0b06 0x15ac3f9833302be) (w 0x10d60c68dc88667 0x14a400b87c10666 0x1d2199c363060a 0x316409e815f01ee))) (q (q (w 0x21e4281882c80eb 0x208453287bc86c7 0xa5403a81bb06c6 0x4f43e088e7044e) (w 0x1d600b833318b2 0x1e4a294cc951215 0x2dba2b5c7f51a22 0x18422c1c84b1b62)) (q (w 0x21ac4ea875b0f4e 0x1fd409e85470ad6 0x4f448585470b06 0x251462c8307058a) (w 0xcce1998075060a 0xb5c16d8d3d02e5 0x5c3e084350666 0x240a03ac075060a)))) (q (q (q (w 0x1fcc168c2d11b4a 0xc3a199cc59044a 0x8840b987c50562 0xcce1998435843a) (w 0x212c41e8db10f91 0x21ac1b2875b07e6 0x1646228dc086cb 0x1fcc07b8c5905a2)) (q (w 0x3dc16283650c06 0xa540eb88c118b2 0x260c188831305ce 0x338452f42d18666) (w 0xcce10e822105a2 0xc4418982db0a1d 0x1f0416883331306 0x5ca168c075002e))) (q (q (w 0x22bc3e082271306 0xc4463487c08667 0x1d41688333045a 0x8942a54075802e) (w 0x5c62c87c105a3 0xd963f9813d0402 0x1a1c0c685a90515 0x1f04184822106ca)) (q (w 0x1e4a1b2c01700ea 0x14140b185e71906 0x1fd43f787eb1316 0x31641f9c7f3027a) (w 0x143e1b2830d052a 0x5cc3f281831879 0x133c16b82db1416 0x1fbc3fa8549058a))))) (q (q (q (q (w 0x1fac62c85050fda 0x17fc09e87f30fde 0xc1403a80170f82 0x27543c943058a1e) (w 0x143e09e84cf8fea 0x12d43c08a650ee9 0x58c0af886b0de2 0x143e62c813d0a1e)) (q (w 0x211435e86011051 0xc1462c850f027a 0x974007430580ea 0x1bfc4bb84470206) (w 0x230c09680f301ea 0x1c6433b866510b2 0x1fa42a485370e3a 0x1fd43f78c590fda))) (q (q (w 0x3e3d587f30fce 0x243c3d884790f79 0x28dc0778083001e 0x16a414980c10032) (w 0xad40e4868709b2 0x34b40da81c5052a 0x63430081ff0076 0x17fc09e8365060a)) (q (w 0x3e03a80170f82 0x1dec5db8225148d 0x277c37983d511ae 0x18043f4849909a2) (w 0x9762ff87ed0a92 0x1e2c3c98983184d 0x5443d5822503e2 0x141412e81450606)))) (q (q (q (w 0x1fcc00787c10fd6 0x1d462c87ef0fea 0x75c0b9425d802e 0xc440ff82b5060b) (w 0x10d40c68d2d1306 0x3c00b87c104ba 0x97616d88ce801f 0x634188803b17c5)) (q (w 0x31442944365886a 0x11e611388e7128a 0x1ac3bd8bc10fc9 0x1fb43c987e902c2) (w 0x3164267450f8376 0x242c59a813d0a1e 0x11e415882b502e6 0x6b45c6450f844e))) (q (q (w 0x14a648f8529035b 0x7a462c813d06c5 0x6ec62c82950fea 0xb6c09e815f11ce) (w 0x89c294850f055e 0x17fc00b87c10c02 0x6f20f4c075001e 0xa4a0deca37196e)) (q (w 0xd8e0c680191956 0x124c287c74f0fe5 0x316405a809b024e 0x92461a89490526) (w 0x6f41b1800900de 0x764188813d00f6 0x714281829503ae 0xec2c385891a5a))))))) (q (q (q (q (q (q (w 0x89c0c68c8d03fe 0x17fc00b81e90f82 0x14a2007c075001e 0x89c473847905b6) (w 0xa2a03ac5ff0f82 0x1ca411e884f1442 0x76600b87c0816b 0x5627780150669)) (q (w 0x7a63dc89010f69 0x169219ac32314a9 0x112a2a5cc65034e 0x14142a48579016a) (w 0x1fb43f585b309b6 0x2d63fa87f10fde 0x1fac22585490fd9 0x1efa2bcc86b0e52))) (q (q (w 0x3040748579121e 0x274c39c8685027a 0x20dc6638c7e8b07 0x2af230fc849107e) (w 0x8f4122858303f6 0x160e46d8201001e 0x5d43f785790c3d 0x1c140ec85830516)) (q (w 0x2d610080b50ed6 0x2d418781fb1a75 0x2d63f981d911b6 0x1fbc3f6852f0fd5) (w 0x29cc278452f8fe2 0x9340ba8289014a 0x7a2130c26118ca 0x3040748175121e)))) (q (q (q (w 0x1414130828d0516 0xb14297876b0e0a 0x21ac3ad88070fde 0x1fd43f982c50a5e) (w 0x3c189830d027a 0x943e540b5816a 0x9862d987f083d3 0x1fbc28285e30fea)) (q (w 0x7a4435874b0fd6 0xa2605a8295001e 0x112c0ce803315ad 0x244c27785350a6e) (w 0x1d4c129884f122e 0x724501893f0e96 0x14142a484db094a 0x1fb43f581730b66))) (q (q (w 0xce3fa87f10fde 0x21ac3a582610bc5 0x7ac01985050fea 0xa5415882b50512) (w 0x1fcc3f587ef016a 0x3ac01d8bae8067 0x2d60c1828b0522 0xc2a0cec46f0ad5)) (q (w 0x672130c6150c02 0xb1405a817305b6 0x1fb42a488db061a 0x2d600781d90fea) (w 0x8041128b7b0ef5 0x1b9c537419d8a92 0x9842d7875b07d6 0xb1416b826d0f26))))) (q (q (q (q (w 0x1fa43d5819d061a 0x2d412386010222 0x1fb42a4803309c2 0x2d600781d90fea) (w 0x676162879b176d 0x58c144c3d51ac9 0x2edc2828881033a 0xc4c1868601058a)) (q (w 0x1fb42a4844b0402 0x21ac394875b0fea 0x1fbc3f58033016a 0xac446d81d8816b) (w 0x1f541f9419d816a 0xb6c13043f3852a 0xcc1f98311058a 0xac40b98549033a))) (q (q (w 0x179a019c0b5056a 0xcc3b0885908de 0x1fb428280b5052a 0x1fcc3f787eb0fea) (w 0xf545aa848c8067 0x2d610082250ef6 0xb143ae87d51541 0x180c3f480b5061a)) (q (w 0x16cc01384a30f82 0x2f4a013c5050fe2 0x4f401340b583f2 0x1fac3f787930066) (w 0x1eac09f8026833b 0x1fac3c9819d0052 0x17fc019800f0fde 0xfcc013c7f50066)))) (q (q (q (w 0xb14185894a833b 0x7a410e83110c06 0x1d2c3a6886b11ae 0x1fc40b985b31406) (w 0xac4019800f052a 0x1fd40ce8027056a 0x67620189d8804f 0x9e01985ff004d)) (q (w 0x141423783d51421 0x1fc43f5877b0b66 0x7e60b78d3c83d3 0x98616d821d0619) (w 0x7a20d0c5510341 0x152a0f4c13d02c6 0xc4c16d82d719be 0x7a601381e9061e))) (q (q (w 0x9c1f9c9151315 0x7a415a82b1052a 0xcc2ff87f50fde 0x1d8c09640278fe6) (w 0x1fa42d980fb0b2a 0x1eac3fa87f10f26 0x2ed414580c1047a 0x180c0ff83091a02)) (q (w 0x1a1c26c84e50a86 0x4f400781d9031a 0x14aa019c0271022 0xa2c69685a90442) (w 0x20414941e9831a 0xc24343803b0b52 0x7640c681e9056a 0xce013800f0066)))))) (q (q (q (q (q (w 0xc440ff81d7124d 0x7640c684350626 0x34b2019c0270066 0x3302252c2b50442) (w 0x1f94378869911da 0x124c3f78d53180a 0x18c01c8035024e 0xa2c632808104c6)) (q (w 0xc1c112813d176a 0x7fc10084350612 0xcc27285430c06 0x3c0c684a50d0e) (w 0x202019c1d9004e 0xa4c1b283090076 0xcc26f85a903d2 0x7640c684a50d0e))) (q (q (w 0x9e3f98027001e 0x220a019c45b14d1 0xf8a01cc16f056a 0x162c44d802b00d6) (w 0x89c07481610a22 0x144403d858a83d3 0x11e4646828702ca 0x89c01c890b03d2)) (q (w 0xc1e028800884c7 0xac40c58cef02ca 0x14fc0b981ff04be 0x242c0f482630abe) (w 0x3c0ec82270072 0x10046114039804e 0x162c015832107c6 0x159c64682870a22)))) (q (q (q (w 0x18142948ba904c2 0xad40fc41e9844e 0x157c05b817284c7 0x242c01c816303d2) (w 0x764113800f04c6 0x2cd41994039804e 0x7ac131890b0072 0xe601381d9044e)) (q (w 0xc842018ce30b5d 0xa0c60e858b0056 0x2ea42b38c8d050e 0x1d42708529056a) (w 0x7ac00780390bfe 0xe601381d9044e 0x2f8403780e90711 0x2c4203accbf178a))) (q (q (w 0x2403780b7881a 0x1ec03a8363037a 0x6fc0eb85890622 0x34b415881730dd6) (w 0x6340ff803b094a 0x9c0ec82270072 0x290c4f5400f801e 0xe650a877a804f)) (q (w 0x23442168c5502e5 0x6f610082d080eb 0xfcc28785fd0f75 0x14140b98c63052a) (w 0x6f464387f30fd6 0x764131800f0fe6 0x3c2fc87ef027a 0x11bc00781d900ea))))) (q (q (q (q (w 0x5d463f40758fe6 0x7a62fe87e8837b 0xa0e2fc826302e5 0x7641138c03190e) (w 0x317a03ac00f00ea 0x98c34342d185ba 0x17ec0ec85f909ca 0x2362131c00f00ea)) (q (w 0x38c14980a507ce 0x2403d83bb0692 0xec47e8747003a 0x63464381730a02) (w 0x139428d81d9044e 0x98c2fc81791022 0x3e00780750bf6 0xea014c0250051))) (q (q (w 0x92467740758306 0x98e07188e083b3 0x1eb2199c3c7030d 0x1df21a4c14502b2) (w 0x5741f6436382ae 0x5643f14365809e 0xfb60ae8b5c8713 0xfce65980591b49)) (q (w 0x24c45178b8710a5 0x199a216c9951a0a 0x2af221ac499153e 0x5a223cc293014a) (w 0x1644c544ef80b2 0x305417687ab055a 0x34d2287c00f0fc6 0x163c5e84511855a)))) (q (q (q (w 0x14ae02783628a37 0xd22297c00f0fc5 0x14ba29bc13d16ba 0x56428787c10a22) (w 0x11543f345118a5e 0x32f2297c45b08c2 0x35f43d6454b8212 0x144628887ee8acf)) (q (w 0x194442981d30895 0xa9421086bb1626 0x1ca44a8887b0556 0xf341e887eb10d6) (w 0x1f8c3ea87d3132a 0x1e42225c50f001e 0x143e2b381550296 0x159e004805f0691))) (q (q (w 0x3c2b3800f0a6d 0x152a29bc44b0a22 0x159e1a4854b82b2 0x159c09e83f30011) (w 0x3c288844b0a6e 0x28c035895c87e7 0x14463f38a370012 0x112c00783f30691)) (q (w 0x112e477818687e7 0x121a1f9c3f30fdd 0x222437689950066 0x60c13482c28067) (w 0x10340ec8293014e 0xca053c0e30492 0x20aa019c9c90182 0x1fca29bc5af0bf2))))))))) (q (q (q (q (q (q (q (q (w 0x226425c43f387e6 0x109c654456785d6 0x1ac22b5c413063a 0x2d6c06c80d30656) (w 0xfd4698432b96b2 0x13be277813a8af3 0x1ff440188770ffd 0xaac285842c8b07)) (q (w 0x16cc4c98b850bc2 0x21ac351876b10b2 0xbb402f87aa8c3f 0x195e0078c150fc6) (w 0xcae556832b0f5d 0x1f8a332c6bd0fe9 0x1a8c3b588591322 0x1a163e983c110d6))) (q (q (w 0x195c3ea83f3001e 0x1b262fd87f48caf 0x1b222b5c56b12bd 0x26aa375c7d50d7a) (w 0x88c03a46fb8556 0x2b641a88b6080eb 0x1b941fa8b5b0b32 0x1bfe3b5873b1112)) (q (w 0x1a8c26a83c11321 0x1c26435874b0de2 0xfcc00787e3182a 0x264440147198faa) (w 0xcac18b87ae8e3b 0xc5e1fa8aad1b0a 0x283a195c4610cc9 0x126421a82f785ee)))) (q (q (q (w 0x1f8c3f887f50b66 0x1ac31087e4886b 0x19963f182ed0f56 0x1fb404184db0dfd) (w 0x1bfe3f580090fe2 0x1cae03589910fed 0xefc18d839d12d5 0x1cac18b439d9456)) (q (w 0x26443fe43178ede 0x2d6c191839d062e 0x125c1e0871d0782 0x1d2c37286ed092a) (w 0x22244ca88730d46 0x118433283f310d6 0xc5e00787190fce 0xcac23085fb0869))) (q (q (w 0x17ec00787e7062e 0xaac2f34317862e 0xcae2db85b50ca2 0xbb43d5806b09ed) (w 0xfcc00787e30e12 0x19964aa82fe8b6b 0x195c38c85b5062d 0xcb401c43178faa)) (q (w 0x1eac03587e500b2 0x134445686bd097a 0x1fd405384990fce 0x3c3f187eb0012) (w 0x195c38c83170bf2 0x29e05380088073 0x29c3f384610071 0x3c32b8719062e))))) (q (q (q (q (w 0x88c0c181fe8073 0xe601c87e8814f 0x206440f861f1045 0x182c3df4317888a) (w 0xab453d886f121e 0x30443586a3132a 0x2f44060831701d2 0x1f0424883eb0ee2)) (q (w 0x265424988890dca 0xaac1a7842c862f 0x2c9c28188790e4e 0xf0418b87f5170a) (w 0x1a8c1f987e310e6 0x1f0401c860310d6 0xc5e3ea800f182a 0xbde2d982f7114d))) (q (q (w 0x140c276806b0475 0x12440888b270fce 0x164c2ca83eb047a 0x1d2c1e0884f0ece) (w 0x124c15685e50b2e 0x1eac2d982f709b6 0x1fac3f887f50fda 0x8ee30187e305da)) (q (w 0x161468285470b81 0x1784155850306b2 0xf043ad85b31326 0x26543f8886b0e96) (w 0x2944fa42f790e6 0x8ec17b87e286b3 0x3c1f98039062e 0x110c20587e685ef)))) (q (q (q (w 0xefc03183230012 0x724195442d87d6 0xf1411486bb0a52 0x108421688151912) (w 0x136c24883eb15b2 0x21ac3a58837107e 0xf0424988890dca 0xcac2ac442d8726)) (q (w 0x14ec28181cf0bc2 0x10b41b78b270a6a 0x1d2c38b83c10726 0x274c4ca887309b6) (w 0x20dc424883f10d6 0x15c4301823b05ee 0xfcc01c83170fc6 0x136c3f541cf801e))) (q (q (w 0x73e3ea81ce8477 0xe217bc77117a1 0xe430081cf0bfa 0x73e21a87e88073) (w 0x133c18bcb8f0fc5 0xc5a195c113021e 0x434267442d91d6 0x1f54195842d0012)) (q (w 0x43601c800f0c0a 0x73c08686eb0fd1 0x434301846f001e 0x22dc08a8038821b) (w 0x1a141f941158072 0x11bc0078115062e 0x1fa45c48792822b 0x35443c141cf8fe2)))))) (q (q (q (q (q (w 0x1f9c0e7872e8657 0x10f42888962839f 0x73c04d80a1000e 0x28c29780f9020e) (w 0x73e01c81150136 0x21cc1c984950dfd 0x26443fd442d932a 0x1a8c3a583c1085a)) (q (w 0x1c139886b10e6 0x73c18b80a30a5e 0xfcc01c81150136 0x160a216c00f0fce) (w 0xa540ba86a10cca 0xf041918cef0526 0xfcc43588730d46 0x73c18b852f0142))) (q (q (w 0x10b404d8459001e 0x45601c81150146 0x4520e7c167006d 0x4342fe810d0bf6) (w 0xc7418f8748821b 0x16c414a85d70b2e 0x26c05185af051a 0x11842fc8b190142)) (q (w 0x43401c83f30fce 0x2c6401c409b89c2 0x10b629b8cee822b 0x45405080a3164a) (w 0x138408680390136 0x14aa01cc10d0bfe 0x4f45ae800902b2 0x26e01c800f0692)))) (q (q (q (w 0x3c2a589810011 0x3c04d8349027a 0x136c673410d8072 0x1e540a9877c822b) (w 0x2408380590c8e 0x3c04d83490a96 0x1fcc01cc10d0072 0x4361fc83ee8137)) (q (w 0x1b821f7c0051759 0x310414743f9800a 0xa3e5e285ad09fe 0x1b0a21ac0e31761) (w 0x1b5420c44cf93f2 0x22fc1cd8a288833 0x14460708b2e8737 0x2ada1c5c0030715))) (q (q (w 0x146456545298686 0x13f40d38b908a57 0x188a297c24f0a32 0x86c3bd45378afe) (w 0x15660738b968a97 0x160e1898d250621 0x1fba2d6c2090ef5 0x53c3c945b58416)) (q (w 0x17060cc886a829f 0x16222ebc8050fa1 0x74581460b991a 0x1b9c54080be803b) (w 0x187e0cc837511da 0x260c48f81b302e5 0x8dc23d8a9502c6 0x28120b1c5ff0bf2))))) (q (q (q (q (w 0x3012323c1990c3e 0x29245db42a7854e 0x1ca43ad857b0caf 0x156400446658a92) (w 0x56c3234559809e 0x14442ac46858792 0x105c08089568ab3 0x10f43a889950066)) (q (w 0xf0c1e281990b1e 0x1eac0a58647062e 0x1f8c342877b0ab2 0x1fa43f285ff0fda) (w 0x124c2fc87f50c62 0xf2418186468067 0x124c01981630ef6 0x1fb43f287e90966))) (q (q (w 0x17e43fa86310bfe 0x2edc17c87e28067 0x1ca43ad866512c2 0xf1c323861f027a) (w 0x1fd431880330fde 0x124c3f487e50fda 0xeca019c5ff0bf2 0x15660cc837511da)) (q (w 0x187e51c85ef08f9 0x17e425981631b85 0x191e0ac87fe82c7 0x4ec02a80e1054d) (w 0x19ec2ac80f9180a 0x195c4b042a78dce 0x1a160cc86288caf 0x13c09d80e7175d)))) (q (q (q (w 0x16bc342877b02ba 0x11f452085e909c2 0x23b4373848901f2 0x134445986f107d6) (w 0xdd4217845b0926 0x26943f687f50c66 0x66442685ff0bf2 0x5fc0ae854a88fb)) (q (w 0x1bc43f782a7078e 0xc6c1c484d108fa 0x116c24984b3095e 0x1fb43f48033085e) (w 0x1f8c31987e50bfe 0x5fe0cc85f90fea 0x116c249814b1329 0x1fd43f186330066))) (q (q (w 0x5fc18b87ab0bf2 0x187c259414b8332 0xdac0d8822d02e6 0x17fc2fc89a5074e) (w 0x19920bfc84d085e 0x57c1e3862f0ab2 0x124c0bf87ef0966 0x1fb42fc87f50fd2)) (q (w 0x23bc268417f8bfe 0x8dc3bd86310c52 0x116c2498163074e 0xdd442685f90fea) (w 0x5fc2ff87ed0fd2 0x66401987e50296 0x52c35c87ee8297 0x1fa43f287ed06ea))))))) (q (q (q (q (q (q (w 0x17fc249803308b6 0xc6c18e84ae8067 0x58e2e58a008297 0x1a2a0bfc2331801) (w 0xf82119c19902fa 0xa9e2c585890a4a 0x279a18dc3a10ead 0x5ec14043e18a4a)) (q (w 0x5143de429f853e 0xaf44bf8c0088fb 0x152e0cc8a168967 0x17a640483c71051) (w 0xd8a30fc267057d 0x8c4600436382b2 0x18a61758b828463 0x1e4c3d586e91b59))) (q (q (w 0x1de2319c7e90fea 0x284a332c78502fa 0x255a342c1990792 0xfac204468b88ce) (w 0x10260cc845508ae 0x1f72350c1490d09 0x1daa35cc83302fa 0x6642d546e18332)) (q (w 0x1ba62e086f08b57 0x1a82375c199132d 0x6bc34146a186ea 0x1c2629285848dff) (w 0x2fc2208c4110519 0x66409747198332 0x4ce0cc8132825f 0x1352221c1990885)))) (q (q (q (w 0x66426844d58332 0x4c60cc813089a3 0x4d2096c1990259 0x66444741358332) (w 0x12260cc84888e3b 0x1212243c199090d 0x66426944858332 0x13360cc84cc89a7)) (q (w 0x1122223c199088d 0x66422244498332 0x122e0cc848a888b 0xed21d9c1990765) (w 0x6641db43b58332 0x1c9e0cc890e876f 0x2652395c19910ad 0x66425a472f8332))) (q (q (w 0x1cde0cc8992896b 0x268a39cc1991375 0x66443747498332 0x18ae0cc862a8e9b) (w 0x22223a7c19913a5 0x6643b647578332 0x1d8e0cc88c88ebb 0x292a3b5c1991391)) (q (w 0x664548476d8332 0x1a960cc86a48ee7 0xcda3bac1991619 0x6641af43378332) (w 0x1de60cc887286bf 0x21da3bec1991101 0x66456c478f8332 0x165e0cc85968f23))))) (q (q (q (q (w 0x2dea3cac1991179 0x66462547a18332 0x1e960cc887a8f47 0x169a3b4c1990ed1) (w 0x6643e945a78332 0x12c60cc84b08f4f 0x214a365c1990d95 0x6642aa47af8332)) (q (w 0x16f60cc85bc8aab 0x2682240c1990901 0x66400b47c38332 0x1f260cc8950802f) (w 0x2ee23e9c1991061 0x6646a947dd8332 0x201e0cc8878900b 0x275240cc19910d1))) (q (q (w 0x6641c6481f8332 0x10e0cc8042871b 0x2de2007c199001d 0x66445348218332) (w 0xe60cc8038904f 0xfca2b3c1990acd 0x6646cd43f38332 0x20b60cc8b529057)) (q (w 0x26a417c1991165 0x159467d409b8332 0x6664518cd10a32 0x2dd4418c52516d5) (w 0x12c0b78525057a 0x20f63728446906b 0x2b0a208c4110b5d 0xc3bb4847845a)))) (q (q (q (w 0x65a1a6c34d13c2 0x34740ff47778036 0xdd425f881a9097 0x20940c38816897f) (w 0x4be3ec812e902f 0x1f6615b8c5d144d 0xed21fcc01907f1 0x9ac3814335866a)) (q (w 0x1aea40dca011ada 0xafa412c46908da 0xc8c1da485384d6 0x316c2fa485789fe) (w 0x914677485b8566 0x217e071890890bb 0x134a430c0eb16fd 0x1622434c3c3092e))) (q (q (w 0x21ae13081e5195e 0x149a227c44f0bed 0x30c327486d97b6 0xacc62d8cd090df) (w 0x440cf8bb290e3 0x7d40f98087005e 0x19dc32c81330262 0x15945ce401184ae)) (q (w 0x67e2e68a00810f 0x78650f81e1135d 0x21ce002877112bd 0x333243bc55f1145) (w 0x4417e4879834a 0x35aa008c6ad05fe 0x133243dc6ad0cb2 0x22b426646e98dd2)))))) (q (q (q (q (q (w 0x18dc23086e890fb 0x220633b862a8dd3 0x18aa441c8d70e9d 0x23bc1da48858d5a) (w 0x7ca443c3c709aa 0x7ce09587c7041a 0xed2106c3c909a5 0x189c34246c78d8e)) (q (w 0x222e0c685009113 0x2d6a375c3f50dd5 0x33a4094488d8dca 0xe0c30c83aa911f) (w 0x158c2918a528707 0x156c2c489af0b16 0x188c2fd834c8c33 0x148c28c85810bd6))) (q (q (w 0xe2c580434d8c32 0xe2e5158ac50c8a 0x17c22ebcb810bad 0x31842f846178c2e) (w 0x103e61f840e8c8b 0x139244cc5651209 0x149447b89f715ca 0x219c2e686da914f)) (q (w 0x7840b948a98aca 0x229c2e787e51292 0x2a9a457ca01033e 0x185c2c248b38b82) (w 0x185c2928b208c2f 0x185c2928172916f 0xa5452d88b2917b 0xe0c19048c1916a)))) (q (q (q (w 0x23042fa43838b9a 0x77c11782010706 0x1842c4821f182a 0x148c45b88bd0012) (w 0xc8c03641df8c2e 0x136c370870509da 0x77c3ff87fd1006 0x22d40048c1500c2)) (q (w 0x87c11786170a06 0x162445e85f90bf6 0x2c8c1a6406d916e 0x17e42fe8c650ee2) (w 0x1f3a0efc589139e 0x1f04117c7eb0aaa 0x87c03681df0707 0x80445e80870c2e))) (q (q (w 0x1b645a88b70b12 0x87c10088b50705 0x77e45b88bd0b12 0x21c2fe834d004d) (w 0x9342c48b05043e 0x17e4036800503be 0x9e30b88b7117a 0x14c6e181cf1b59)) (q (w 0x243ab867500c2 0x187430c843b080a 0x9a40b888b50bfa 0xc842c0856104ce) (w 0x17d415985230ac6 0x1b630b80270b9e 0x143c45a88b30fc5 0x16c11c40878ac2))))) (q (q (q (q (w 0x80453c808700d6 0x2c1403685890c46 0xa540b88525069a 0x17d413385fd0566) (w 0x185c29180270b9e 0x1b61fa8448804f 0x152a013c8af004d 0xf7452d83c1116a)) (q (w 0x173429b4087862e 0x77e1ed894914f2 0x1fa2043c087004d 0x221417d412f825e) (w 0x262457487ba849b 0x14dc2fa85fd04ce 0x9c04384931a4e 0x124c6d2854a810f))) (q (q (w 0x262430f853703be 0xf0445a8d270bea 0x2af20efc56107ba 0x5a21a6c00501ca) (w 0x2f740b9898110ce 0x1ac0308067146a 0xf842fc83db07ba 0x77c2fa82b30afe)) (q (w 0x22bc01380871a4e 0x170439440278fca 0x82c32a41df8afa 0x27f41b084fa8707) (w 0x22cc489889487b7 0x50c099443b8eba 0x220c308450f8192 0x15fe10588b28a6f)))) (q (q (q (w 0x1ba25fc4bf0765 0x1d72037c1830076 0xf742c445818d9a 0x14e629c875c8c2f) (w 0x162a30cc49909a1 0x99c5bb461f8a3a 0x220e22d897a8ee3 0x17da442c2bb1af5)) (q (w 0x1d72429c5f110a6 0x18bc29b48958e36 0x1ddc0ff45378a92 0x22be1ea84d28eef) (w 0x192a45bc0890c95 0xf1c26a48bd84a6 0x202e10d880a9183 0x13ca33cc1a30cf1))) (q (q (w 0x140c353427784ee 0x1a9e2c485850402 0x9323a6c2a10e99 0x246443a48c7853a) (w 0x14e2464c04b10eb 0x2204098453986ea 0x232e24c854a9103 0x233622e845f0d75)) (q (w 0x2642467c5810ddd 0x221a46cc6a30e96 0x23545ac48878c76 0x152a470c46309aa) (w 0x1d5a475c6310946 0x133241ec32d107a 0x1da2377c6ef11de 0x80445947698b66)))))))) (q (q (q (q (q (q (w 0x22d418b874e91df 0x14ee44a853a91e3 0x22560b685651215 0x2382479c2a10f19) (w 0x23e63f487f1019e 0x152431d807f09a1 0x5bc1b5852680ff 0x230247dc48f0be6)) (q (w 0xf1c39c49018faa 0xe9e42683a68e73 0x1ed2365c3c70d95 0x82c4b04903828a) (w 0x1b6196806c920b 0x1f8a484cac501dd 0x20f43c0490b85d6 0x23fc22247818f0a))) (q (q (w 0x242c3ab48ff907a 0x126c2a5490f916a 0x17d421584129237 0x310c2a549279686) (w 0x1c6631b87189277 0x319249fc4990d41 0x1fca37fc1a70dfe 0xafc66849438c6e)) (q (w 0x5b40b886db0b92 0x252e1e583b4857f 0x253e15985cb19a1 0x91c2e5841115bd) (w 0x63468544118566 0x10c4488847692a3 0x111a218ccd11ada 0x254e2318911819e)))) (q (q (q (w 0x1f944aac06b0f55 0x5a4accbe512af 0x1f043e7890b0c4e 0x25563f2895512b2) (w 0xadc3e58c3d0fc9 0x4ac18b8627001e 0x7ec55c495992aa 0x3c15b8cb504da)) (q (w 0xc5c0dd87cb0c4e 0x183c336812c92b7 0x1fa4185854901f6 0x4f42ff86010fda) (w 0xc4c3fa848f0f26 0x5cc10e8c6304c2 0x60c65a85b112b6 0x3c15b8959031a))) (q (q (w 0x1f2c0dd87ef0182 0x25540958627062e 0x3ee4aa82f10f9e 0x123a178cbeb12a9) (w 0x60c2cf817318c6 0x2ed4148828d04ca 0x19b600782b71976 0x6ec07d82f10f96)) (q (w 0x189c4aa812b062e 0x5cc0c18b8c81f7 0x1efc46f87b685e3 0x1f2e2e087270eb6) (w 0x1fba2a6c54d0f61 0x1ac65a85b10f96 0x104417881d703fe 0x17fc2fc860109c2))))) (q (q (q (q (w 0xc4c09e8d2d0182 0x3c15b830d058a 0x186c136848e8f63 0xc343d88dc9196a) (w 0x186e00782b71a5a 0x3c0fd8c3b1319 0x3ec33687e50c36 0x37240ee89a68c37)) (q (w 0xadc0f88b1f0626 0x5c3e041dd931a 0x1fba30dc61b03e3 0x186e30d866d8c76) (w 0x5c3d8c6310fe9 0x1f6c09947cb8f82 0x25564a1800e91bf 0x1f2e30d87cb0096))) (q (q (w 0x17ec3a3818d1949 0x5cc62485f9112a 0xac415b82b5001e 0x1ac321400f844e) (w 0x3c18988e705ae 0x1ac61a42b1844e 0xac40b9826103ca 0x89c007831311ce)) (q (w 0xbc42ff8c648563 0xac40b7816d0306 0x1f2c3f28227001e 0x15e43fd400f8c36) (w 0x1ffc3fe87f91006 0xad623084d08563 0xc5a30dc5250b15 0x12c01341bb8376)))) (q (q (q (w 0x190e31887dc804f 0x10d2083c10707d9 0x18f431443ed800a 0x7be17781ee886b) (w 0x1862314c63b115d 0x18ec46046198c62 0x1f2e50a80fa8e8f 0xe2289c51301f5)) (q (w 0x18b44bc40398c6e 0x1fe644480fa8fbb 0x153237dc6390df5 0xf44f0454d946e) (w 0x200e63780fa8ffb 0x2062444c92901f5 0x18ec41048198256 0x22be66180fa9043))) (q (q (w 0x1152460c0051301 0x2ff407d40a5814a 0x12060a284809253 0x207a317c62f0fa5) (w 0x18b441347d38c62 0x195631e8654903f 0x26f231fc63f1059 0x1f1c319428f851e)) (q (w 0xe0e31e83828c67 0x420a0c2f30281 0xbac43d401185da 0x18e631c86a685e7) (w 0x1512176c2ed0a1d 0xf45e9858709ea 0x87c0df81ff0abe 0xbd445a82fc807b)))))) (q (q (q (q (q (w 0xe62ec803885fb 0x8ca27ac6350f91 0x5c40cc423385de 0x29604e80a48333) (w 0x34ca177c62d0ed1 0x18ec415450f8566 0x18d607188728c5b 0xe0a147c341051d)) (q (w 0x884037438385d6 0x50631b814080df 0x247231bc5190e61 0xafe45189af057e) (w 0x114a31dc4610e31 0x54440f45a18b42 0x1fc231ec4a308de 0x12fc40b46a78bf2))) (q (q (w 0x10de01a8436897f 0x5bc4aa82b70dfd 0x14842e388108dff 0x1bfe37f8955056e) (w 0x255415b8c630505 0x91c01087008507 0xeb40b78b630a1e 0xadc148898d001e)) (q (w 0x4743f6470192aa 0x5cc63185a4823b 0xadc34186ff0a1e 0x17ec380468392aa) (w 0x1c06631818d02e6 0xa0c38cc66d03e1 0xadc3804283990e 0xa0c34186ff12aa)))) (q (q (q (w 0x2eba141c66d03e2 0xadc6798bb51902 0xadc640468392aa 0xa4404e800912aa) (w 0x2764aa82b7131a 0xf1c37888ed097d 0x243f780e30eb2 0x167c300879b051a)) (q (w 0x4f41788a0704c2 0x7ec55c831304da 0x307c0c5800f0506 0x1c6434182b7013a) (w 0x23843f442f192aa 0x30467787f10fce 0xa3458f8c05027a 0x89433686031a5e))) (q (q (w 0xa0c247826d061a 0x27460f82f10bfe 0x1c644aa82b70d06 0x62c004800f075a) (w 0x7c204ec719013a 0x62e04e866d00be 0x1272178c05f0f81 0x21b41b4449d8b02)) (q (w 0x123c0b787270182 0xa0c3368955056e 0x116c3ec895e897f 0x1bc409987470182) (w 0xeb436888ed0cee 0x1fa22cfc955001e 0x18045e687ed06ea 0x1f9c25f859f0bfe))))) (q (q (q (q (w 0x19b404e8003093a 0x3c3bd87eb0fde 0x23ea24ec18b0f56 0x2f4c22985471412) (w 0x70c3f38323124e 0x1fb40c383b50bfe 0x1a8447688d706de 0x126437886f30ff2)) (q (w 0x255415b87e9091a 0x5c3e0809d000e 0xa0c3fa87ef0cda 0x61e3d5800f0fd6) (w 0x1524269888300fd 0x116c0fd885a80ff 0xb5c18682010eea 0x123c03f84a30f26))) (q (q (w 0x1f044aa82b70c02 0x1fd42a4866d002e 0x180c3f687ef0506 0x30143bd849d030e) (w 0x1fe0c5800f075a 0x7c403f80510139 0x7ec4e7407f8cda 0x62c6e141878006)) (q (w 0x4f4189818703ba 0x2744aa82b700fe 0x124c34c87ee80ff 0x17c48480350756) (w 0x1404272853d0a82 0x17cc09e80210a06 0x269c58f83e510b6 0x1f1411288db121a)))) (q (q (q (w 0x34b42528201043a 0xeb44c682910e32 0xc4aa82b7001e 0x27603f809d000e) (w 0x1fc04e818d03e1 0x353c31b407f8cda 0x1fc02587f4813b 0x18c400b418792aa)) (q (w 0xf7c1cc4017830e 0xf42c48545070e 0x5cc291855f037e 0x12c00783ad19fa) (w 0x17fc27188350c06 0x1f0403f82271a5a 0xf64aa82b7002e 0x241ac82490cd1))) (w 0xc4c43588e6830f 0xadc00b87c1044e 0xc5c07f12aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,12953509966),(8,130870942632526845019684895),(10,59485062437019035034756677438475403335),(11,12953509935),(14,14497276039),(15,118761685573767),(16,119310837670039),(18,118209916428351),(19,1139547611097399374),(20,968374535937318975),(21,118211527385238),(25,1094496220117393614),(27,544755279439118145865691332752),(28,126456119214201),(29,96768768655499),(30,129205569773748),(31,703177749821736581388625387526),(32,85837127803408787548905491),(33,8458081755156015649691427482067026),(34,1925210),(37,139104932995265),(54,103367400792108542871592982),(55,510089633608669632947941408902),(57,9298244509318174482601),(58,1085468127255666827),(59,9298086840444423741521),(63,16107708599),(64,118209782145162),(67,626472924402976964624937893966),(70,4206091864025759563782),(71,34457559077345613054541851),(74,8117414157133615882380),(77,1117019163707097216),(78,76171514199764861837574320),(82,118761685672083),(83,1085468127255675049),(84,133606837706953),(85,1841989291568414730),(86,12987016785231180177425),(90,8707921675160735064239),(91,8966158069548157690003),(92,1085495066498539680),(93,134702590951592),(95,12322906976431257542726),(101,968361891486474387),(104,1751930493697449994),(123,9298276038908578357304),(125,639039),(130,1106930760056754487302),(131,824246153520504977),(134,34759827421229969580310534),(136,968374537145278527),(138,109412029908202684592807978),(141,37783101309053563100954672),(142,15680786373692984262704),(150,1288047087694594070),(151,86446239585457752233992214),(152,1288063580436160538),(153,1288063580436160534),(154,1288063580369010710),(160,544985585845264413),(165,138553297944777),(166,4722776344522744127517),(167,10469515297),(177,9187573055923462799541),(181,222104838832168),(188,139104396050625),(191,1121528811319795872),(192,8892375584756506886304),(194,1121523315976298665),(195,41875428495826779316033062058119479430),(197,106115154419870),(202,5111706999458292928189621080424479),(204,75264561580636857687212205),(206,73450730016758360065032392),(207,9335174030110903435477),(208,4237642504136466491769222900821201007961079848),(213,1080959577744744497),(214,8634125661978016186537),(220,136345616367648),(221,16174530623),(222,13208620921142909927527),(224,13577312602188029632529),(227,1085495067438088337),(230,2250736989464842010634),(231,4462635250374772020400477166534800),(234,7084346957107501006992),(236,1094492919300546707),(239,4722875446807511941168),(240,1121528813870252205),(241,5111711971772919535653629929406612),(244,2072666),(247,11142297321521979711530),(249,11142342353119804121105),(252,1089972277175771305),(254,73450730012249808406995078),(262,12987084339226664501265),(277,66498041368780108440174737),(279,1035927978443669551),(280,1121502421430042769),(281,576517380843626538),(285,126451555590243),(294,4722659250934311747616),(295,75264524642109965081100456),(300,297140974715081595626671513649),(302,869290946961080477),(303,1085473625216540847),(304,869295894897729693),(305,986407080079843475),(312,113809252556934),(315,59822521210098784730594229708680224808),(317,12215238719),(324,9298140877040802046033),(327,4929219814729685833611690047226006),(335,93696215596104448922165270),(339,9187564045424129376432),(343,1085473624679514269),(344,7505090787060779112545626662371378),(346,12987084355170455969824),(351,41875732788927864769848743848475754641),(360,1139516820207960209),(361,1753177),(362,4575067278447493840924),(368,139100905865373),(374,157236001775647),(375,4612231017211466842174),(376,10671448110),(377,1072111387911986405949902807072),(379,73148498539319109830754438),(382,11806208975238779502624),(385,1179681),(386,103915929821352),(387,96217066512518),(389,119857237434461),(394,869298093518282912),(395,12886196287),(396,220457719136328),(397,132505983885488),(402,297137346941367964621597106216),(405,981897978128842833),(409,1504264404861640783),(410,12323397936960361848855),(411,846849518089030855946956030024),(413,828762947891486858),(414,16913219677),(419,1040450275608019079),(420,12886196257),(422,1089971726278975623),(428,116010826260627),(431,576517931807588369),(433,12886081569),(434,824246153520488582),(436,1121523862846480534),(438,9298280542513239957673),(441,11806425149669892284448),(445,1585333594590093344),(446,32039633624114613744893962),(449,34155991687204313848209440),(452,1572897),(453,616564870211051010642616639692),(454,72543149938068035606347838),(459,37480722275694266527842348),(460,941365585442832528),(461,70730683838633239379574991),(462,614091105900292572028834799814),(467,132505983983792),(472,26599578134329822517215302),(473,183623811194954),(474,183623811194950),(475,183623744045126),(478,66499000721098271890817174),(493,8560329705974331482318),(496,1121528812863414441),(499,117112015798416),(502,8486488680436113793171),(503,8929206034605582499975),(505,9150666050926625734784),(507,132502963167313),(508,133055538454663),(510,916177787583101432530488442964),(511,12470512453119216607250),(516,65289927034732198289334346),(519,599232500292505204447992463560),(520,9187573047676252905653),(524,571993284664942018605995933830),(525,921139219441970303187357696050),(527,63140926257734053179022696360545189960),(530,126034796753829742013726740),(534,5030639288877022623496438497558675),(536,9187564043225508806832),(538,11806425149670160719904),(539,56826155070416369027793035),(541,2596448044912359161173876716994592),(545,1540279456911474758),(546,1540279456911474710),(547,1540279456911376406),(548,1540278906820018198),(549,1589827299149742159),(551,9187523502031762817175),(572,1089987120582672534),(573,106114483200145),(574,136350046027809),(576,576510785921466399),(578,1558296054712647754),(579,1558296054712647706),(580,1558296054712582170),(581,1558295504352788506),(582,12987070839973459787793),(595,136904768422005),(600,544986137815924768),(601,1121515067424448672),(602,1585329197147226129),(603,563013731203137596),(604,96718788228417968880746513),(605,1585333595462557769),(606,28723126303),(608,856689267197407851383156326406),(609,96718788228417418722279441),(610,316947410622438421332469669935),(611,26599578080272879938953242),(612,4722722293080878473238),(614,1585337443753328720),(615,1089998118584770729),(616,1585337443753328672),(617,1585337443753263136),(618,1585337443484827680),(619,131951059410991),(622,37783396497483990596558865),(628,11437373169657520209951),(631,7084337941660902310038),(633,891425031574052344718489354278),(634,4464621029226359275576),(635,569517405434962017292318195775),(636,103916131229846),(643,1657386792527913033),(647,76473745650164369345388712),(648,1094493471136538771),(649,544992733744791569),(653,69519986919880963575038067),(660,972895730904850567),(661,75264524642109967430238414),(663,623997044324487282064853745838),(664,599232500181779688614419398806),(667,4612208498113751007292),(668,38689611206323248063561770),(669,4722848421910810181674),(677,576511335207518240),(678,55314924076472482522644510),(680,37783101318056363772248104),(681,26296202859679909463449626),(682,576517380843634735),(683,1914089222441812010),(684,1860045476083662927),(685,1139543212648169648),(688,12886392895),(691,4722659247634904252433),(693,599232500292500697545736077446),(699,13892731025),(700,111829881547431942942285874),(703,38689795484596856347287584),(704,22482518078),(705,76171477090076993397194908),(715,4464634531778367258656),(718,11142914363600136429606),(720,9039999095636198351046),(722,73148498417721920294600872),(723,4169432583401338306577),(725,544971292731113504),(726,79169199677487),(730,131945757810735),(734,4612082370932885618717),(736,27717009470),(737,37481017459623294560436276),(738,1139543209292456105),(739,1139547611231748280),(744,4722776354420362043421),(746,316947410068982056475947171862),(747,136352328237113),(756,1080983771161509969),(773,8892384600201830457510),(779,1085497266461343889),(780,1585335794418778144),(781,1121528812326486185),(783,1085494517749383337),(784,73148646198859336564539471),(786,66526628003872),(788,1585329197415661585),(789,28992077886),(790,508955141706596384),(791,4612208498113751253054),(793,76170370127792283905810464),(794,8486470661088258408595),(796,4888645085047202526140889806864416),(797,4464634533977860276256),(798,563016481592803357),(799,36574175403855696391241760),(800,213856219643910),(801,1585335794216992797),(802,75264635318065312367788238),(803,128655746220065),(804,213308745809960),(805,4206091864026900660242),(806,222652312666118),(807,224851335921670),(808,224853617901608),(809,3449143),(810,279805883901577742343670726688),(811,7708226831593123118503808989888592),(812,3547439),(813,4722776353871411855422),(814,1269911),(818,8486322008206566809616),(819,1711436585662898236),(821,3547421),(822,1966209),(823,9664340047),(825,2482463),(826,3514655),(827,3547423),(828,33853797224871843798065196),(829,12765628834750780792858),(830,220455571390504),(831,216059672625224),(832,3187015),(834,4722780857471038914577),(835,74962256293718160435437736),(836,139101174472872),(837,299615947176828843780154654738),(838,1135044011537080521),(839,309521584070549424160954171448),(840,3186995),(843,3350835),(844,4169432585602442068000),(846,3547447),(847,4575067277897738027036),(850,5050916748228279671985533182509088),(851,2072690),(852,1117027414004408500),(853,2892097),(854,3547457),(855,218258695880776),(856,3099395317538511470598),(857,3285329),(858,222656742391880),(859,10551929453568162258970),(860,8855473083357954695207),(861,224306009833544),(862,562999987106463776),(863,179775788908616),(864,13577312604387052888111),(865,1089998115766198441),(866,32039412254177976394006534),(867,202865264681030),(868,1925244),(869,4612194984014454964272),(870,3481935),(871,3514703),(874,10671505553),(875,3187027),(877,1121528812594897041),(878,3383639),(879,3121495),(880,28186771518),(882,3514711),(883,3383643),(884,544986138285834302),(885,38689869393186286123597850),(886,3514715),(887,2596413379569055351506290824839247),(892,13023977845517972111420),(893,96718529974004235079254033),(897,1135041812513841332),(898,3449191),(899,3481959),(900,1121528814205796521),(901,1121528813870399654),(906,13651153631026661179442),(907,3416427),(909,3481963),(910,193521630511121),(912,1085494518957547718),(913,33853944816845430664527933),(914,1010267275345448851108805279782),(915,576494839311622166),(917,38688024556625685391859734),(918,3088753),(919,576511335744389152),(920,76171514199765411257778348),(923,4612231017210124419128),(924,4464621029225755246624),(925,3449203),(930,36272091640008665385730100),(931,1585329197147611168),(932,4722645736836559159318),(934,4722911482202137542711),(935,27918336062),(936,38689574245281106435366974),(939,28723642430),(940,1585329197416046624),(942,28455206974),(943,36573880323514957748928556),(945,4722911482202070597687),(946,508957341333971006),(947,3383667),(949,4722645723640808816662),(950,1504258905759932423),(951,316947410474810426097557692478),(952,136904768463029),(953,1504253408134668358),(955,8486322025807343861928),(956,576509136184262688),(958,4612194984016132833342),(960,4665484090702750609235246634418192),(965,869298093987979409),(967,38689869460746876463071270),(968,4722888963654916128830),(970,50583440990270),(973,138553096110173),(976,544997684566949905),(977,4362526768),(978,4464634545523806371902),(979,544983938792669216),(983,4722659250934311682080),(984,2064513),(989,14631010397),(993,252231819058216991),(997,396355254343696401),(998,1044962120432017583),(1001,562998336093945885),(1002,2031705),(1005,14362591255),(1006,13872514559911175839800),(1008,129204831092790),(1022,8486466158589753491595),(1025,31133086873890826404233238),(1026,871585959134110393705056698400),(1027,4722911475605067776056),(1029,13577366650333239451665),(1036,1288055334098952214),(1037,76171514204273961841918163),(1040,4169432583403485921312),(1042,27381145676),(1047,38689020838453646253965344),(1048,1121528812863496361),(1053,1040450275608486038),(1054,38689426653311919024750614),(1059,9187564032779745763501),(1061,8597218666330316988586),(1062,14832836817),(1063,3383655),(1064,3383583),(1065,9187523502581048852648),(1066,136355548889177),(1067,12323470003356264169551),(1068,3449209),(1070,968375087236817043),(1071,972895731307700371),(1072,972895730905047175),(1073,1585315452715278367),(1074,19193585695),(1075,9335151509361906786461),(1076,12987084338676909056032),(1078,8855486620552029077654),(1079,1841989291568349190),(1080,9187564043223428407462),(1082,9335169526508725649581),(1083,9187564045425672847533),(1084,36271648864101102483046444),(1086,1932114615060856912),(1087,1049465171377447046),(1088,576494839311622170),(1090,1121529913448865973),(1091,508955141706661920),(1092,299615645461891783584133873686),(1093,1040455772025577647),(1094,15827824379233628250182),(1095,41875570507365394249641955350841368724),(1096,12214345791),(1097,11677474879),(1098,9335169526511208628397),(1099,11437526296992653131814),(1100,9335174030109359808685),(1101,132506722082992),(1102,8892366588004559020166),(1103,9334975834338937225364),(1104,1139543212648366288),(1105,1121528814205984944),(1106,1044962122311065775),(1107,9335174030110903435433),(1108,76473745654651475627057297),(1109,6973580914923319853086),(1110,3514721),(1111,34155954829757058545614870),(1112,86322065752154),(1113,4722659250934043246624),(1114,1572993),(1115,4206091864026900660247),(1116,87421711769734),(1117,9298028309044847181980),(1118,4206132396423546994706),(1119,1040449725382910154),(1120,8486326528306452881555),(1121,3449175),(1122,316939249376847164780711198742),(1123,38690090632502035968614432),(1124,1139543209829384365),(1125,4722929482856214806560),(1126,224306345467980),(1127,316944992623171196288982704190),(1128,1139516820342284448),(1129,1040432131183337622),(1130,2892119),(1131,3416445),(1132,1020135437826175646525613916192),(1133,106114953126063),(1134,213310893555784),(1135,10552501467347700416543),(1136,38689869388680487002963990),(1137,113810124980358),(1138,864778549428076608),(1139,1085473625686343855),(1140,986406526632845459),(1141,562993938047434781),(1142,3383631),(1143,6530723898583773806624),(1144,27918860446),(1145,1116971876250738704),(1146,284758551601751309691831050266),(1147,1139547611231748312),(1148,73148055443609788862619680),(1150,1139543209829310624),(1151,56829405732447546522087118276326309910),(1152,12987624790975440347168),(1153,126454441230369),(1154,111225787599529898595065903),(1155,206716307144759),(1157,12885418031),(1159,28724166703),(1160,1540279456911376439),(1161,3481969),(1162,869293695404581009),(1163,3383659),(1164,136351858475181),(1165,4722776354420362051613),(1167,9298244509318241452204),(1168,76171219020309195453202601),(1169,7084382987553988771984),(1170,1121502422705234089),(1171,9187568539678109270162),(1172,2332742054721546701964535277076506),(1173,118208171532426),(1174,111225898279992691517685777),(1175,9150454358654328406176),(1176,222659493994568),(1177,32340684347767820887670790),(1178,9298248963432396005392),(1179,13892837392),(1180,5234737168),(1181,623987672086748287868327952414),(1182,9298275992726473170974),(1183,38690238395621754188062737),(1184,1630414672786972770),(1185,2031745),(1186,9298244486775031799964),(1187,12214345785),(1188,132505379938511),(1189,1504264403250888721),(1190,13208332681418425950255),(1191,9187573055923462529205),(1192,8523413693231168676015),(1193,188022327394359),(1194,16644579511),(1195,11744690206),(1199,8486470663288824971398),(1200,13577366650333239574576),(1201,8486326530506415587462),(1203,995413729243398294),(1204,118211594494102),(1206,968389382498336903),(1207,136352328261805),(1208,121510196502728),(1209,9298280542513307254996),(1210,7969961801734012715155),(1214,9187577558973267247304),(1217,106115020226720),(1219,4169450606598893985824),(1224,7626978365443625745080110658600992),(1229,562999986703908926),(1230,27506161805062804009533446),(1234,9298244509318241820880),(1236,87971601793159),(1238,13356005721448725102666),(1239,1121528813870252208),(1240,38688873246482259215908886),(1241,12766200827087828934687),(1244,1657386792527921231),(1246,1040449725517127830),(1248,38689020838453646253621274),(1249,38688873214956512337248288),(1250,1085494518957400233),(1251,828762948831068275),(1256,1139516820946149533),(1259,8486488679886492393677),(1260,8486475169637500305608),(1261,4722722307926835839007),(1262,114363102478471),(1264,8486466158589753508040),(1266,109413756493959),(1269,8486331036855090659496),(1270,38689020824942297481789462),(1271,824256049930616982),(1272,27808540869951695685419030),(1276,1040455771153162409),(1277,1121523315976364201),(1279,1040455772629557383),(1280,1121530463808970968),(1281,113648177709826065356980280),(1292,1139547610493198520),(1294,1040450275608510671),(1295,1121528814205984976),(1297,87971601760395),(1299,1121530462130938039),(1300,70730683825120790760251596),(1301,8634058125577939419334),(1302,9298244509318241714380),(1303,1842040971433844776),(1304,9187573055923462799573),(1305,8117288055794293702795),(1307,100615985488010),(1308,869295895300268189),(1310,127000640020519),(1311,1094475876803010707),(1318,34759974995184208725999622),(1320,136902151184556),(1323,188022327492663),(1324,1666466560019808338),(1325,105563720646689),(1326,284758853980834210783664201807),(1328,1085473625753395357),(1329,13577366650333239771215),(1331,75264524642109967228846280),(1333,136903694131257),(1336,66498742345067554189582476),(1339,7383693401798483610300883088785451),(1340,139103053611165),(1343,118761684885575),(1345,8929206035155875692742),(1346,1085494518957662409),(1348,1121523315976626377),(1349,132506990485703),(1350,132506990485680),(1353,596757829619378413292138127536),(1354,1085473625417687185),(1356,118207567044679),(1357,1630361895557636173),(1358,198465338834984),(1362,9335137988668561154249),(1364,828762947488833683),(1365,1085495067505197165),(1366,103367400792108542938767439),(1367,1089990971021205705),(1370,1040450275608092807),(1373,8560329705972183711912),(1374,1089971726278901906),(1375,1089998115698892935),(1376,1121523315238314134),(1377,9187564032779745624237),(1378,136903762043084),(1380,1585335794150318160),(1382,76171514204273961841959128),(1383,9298280542513911234761),(1384,1139547610493149365),(1387,1918668573440794230794),(1389,127008761233513),(1390,1612416766616059942),(1391,1121529912375042229),(1392,1135041812513849533),(1393,1121523315305275561),(1395,623997044361407791259610415304),(1398,37783101309060160976257103),(1400,14564376781),(1402,544757697290793402271590924428),(1403,1914087023150121030),(1404,9187573052624927908041),(1405,1080992019110232241),(1408,8486479672687237652682),(1411,9335174029561080512725),(1412,921139219441970303187357958226),(1413,34155253821948813988233265),(1415,9187568539678377894089),(1418,13208413748962376736809),(1419,1288077325875019807),(1422,1139516820946133137),(1426,1094493471136735379),(1427,9298244509318241714379),(1428,9187564043225576104141),(1429,1058460275534569670),(1430,76171514199766512648708300),(1432,1085495067505270953),(1435,869298093987979421),(1440,1044962121035997319),(1441,1089990971155439762),(1443,1040449725315375251),(1444,9150666051479267909830),(1445,3039575),(1447,12215263399),(1448,1067467474789310662),(1450,13023977838920633810992),(1452,12618090910408166268950),(1453,12618090910408166268998),(1454,824246703410593939),(1458,9335174027361385939125),(1459,8892375600151817486536),(1460,1121528813870399686),(1461,1121523865061171369),(1462,9187582063123053093072),(1464,37782916756028488824389661),(1465,1135041812513890484),(1470,116008611299462),(1474,96718677800160054565314592),(1477,127558852591715),(1478,1053939081573400742),(1480,9298280541963685331113),(1481,106115557032093),(1482,1049465169229701254),(1484,869295894964723857),(1485,8634116654778761445545),(1487,544755278406032920444406988938),(1488,10552519480646698270751),(1490,16242204891),(1491,12617969311018801094687),(1499,14020088508102268911676),(1501,8523413684433464967302),(1502,968391031765778567),(1503,96217938935942),(1505,13577366650333306880080),(1506,1040455773166624934),(1507,75264635363109004216041640),(1508,69823804979453883109982342),(1509,13892837522),(1510,183626025787466),(1511,120407194820742),(1513,1062978720112394410),(1515,1044962121573064870),(1518,8929260060206710309010),(1526,12215107647),(1527,96217938935946),(1531,8523413693231168536710),(1532,1094503917571063974),(1533,101716571013289),(1535,824250002012627091),(1536,1121502421899878560),(1538,131955220938833),(1539,132503232192687),(1540,11745353874),(1541,869298093920878737),(1542,1925234),(1544,70729761154583105039228960),(1545,136349911556124),(1546,12886327359),(1547,1277985),(1549,10469744731),(1552,15704883371),(1556,1139543212648366256),(1557,69520060742900351029821599),(1558,128655277023401),(1560,132503232192657),(1561,9335174027362191507637),(1564,132505379938449),(1568,131957033476281),(1569,1135026963468754974),(1570,10604478497),(1574,16643727447),(1580,16644751449),(1585,1139516820946280621),(1590,12322888959833724805151),(1593,100067303374911),(1596,8929048386624566739079),(1598,1121523863517569184),(1599,13208386729564038815782),(1600,12349530247),(1602,1139516820946329776),(1605,927827294809628700),(1606,1067481766359851174),(1608,8892389086209204600913),(1617,9298194954321929101383),(1619,309519165923766788373264859153),(1622,8855148803289835233310),(1625,824246703410618515),(1628,1094475325906346131),(1630,105563585773601),(1634,6789226072426199376019),(1637,129203220201502),(1640,1121530463808970936),(1641,6789226074074862731402),(1642,13892968594),(1643,828762948898177171),(1645,869295894427861149),(1647,869293696008708268),(1651,13355924648408021327914),(1655,968375087236792467),(1656,1058442681200779430),(1657,1040432681274720431),(1662,9298280542513306992820),(1664,8523364137141049614495),(1665,136901614297260),(1666,224308761436232),(1667,9187536996336896696491),(1669,1040455773099507878),(1671,963229180482502800010052812884),(1672,4612172455569883889693),(1673,1121529912375124149),(1675,1121502422235340957),(1680,1085495067438227601),(1683,9335174032310597722319),(1686,1040432681274704047),(1692,7261399777570449922909246547361830),(1696,1135043460169924701),(1698,32039633637626512138633243),(1699,1035907085978181711),(1702,108202661326189092844003375),(1703,1121528813870096557),(1707,1121528812259319953),(1708,981863889644429391),(1709,70126220951324129169359015),(1714,1135026962529230864),(1715,995410430440046736),(1718,1121528813870317752),(1719,63140926257732844179407098236942032968),(1720,4612104892779514535976),(1721,119857371897991),(1723,13872496536164938293303),(1724,9298244509318241558704),(1727,9335174030110903369933),(1729,108203104088588605979025455),(1739,136353266999374),(1743,1139547609419407541),(1744,869298093786652817),(1746,10470162465),(1747,1139516820207952017),(1756,1121502421430018193),(1761,10604380193),(1766,1085473625686122641),(1771,74055192922060975312060616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33bc41186430f31 0x4cc42886f10012 0xc4c09e804b0a9a 0x1fc00b87c1044e) (w 0xadc14680c11902 0x1b7c30a41c392aa 0x21220eec63111fe 0x1e6c0ee87bf032a)) (q (w 0xc7c2b785ff0c06 0x151c0e1843d08ee 0x594028807b0b12 0x148c51380c108b6) (w 0x97c3b8826d051a 0x34b4025800f05ce 0xc4c09e88e7058a 0xadc00b87c1044e))) (q (q (w 0x62c03f81bb12aa 0xb5c037817280f7 0xeb4640807b152a 0x5c3e088e7001e) (w 0x62c4aa82b700fe 0xf8c18d818680df 0x7942c48a8d0732 0xa3412f8173007a)) (q (w 0x320409c813700be 0x1bc0b0815f128a 0x1f0411388e70626 0xadc00783ad002e) (w 0x3e4aa807f0096 0x1cba00bc8df0f55 0x135201ec77900ee 0x3c5f6406f88c6)))) (q (q (q (w 0x78c0914077862e 0x1fe15687f280f7 0x27ba09bc1bf0eed 0x2fb449d4165834e) (w 0x5241e4854a830f 0x62e1e081e08293 0x1fd20cac4991029 0x20220e1c793059e)) (q (w 0xcb42214195832a 0x78e1c7837c83bb 0xe3c01883af0d89 0x121c38a80890026) (w 0x1b9c3b38445090a 0x118424c83f50dba 0x79619184f08113 0x234a0f8c1570ef1))) (q (q (w 0x13642718599047a 0xaec642425f8b1e 0x21345b34283844a 0xf1c3fb428d885e) (w 0x88c30d42b79002 0xb5e2ae8708859f 0x134426a83c51a09 0xdf615687bc8637)) (q (w 0x158c1c3cb6d0c45 0x161430e89a48733 0x7642f685ae8757 0x13842168b250492) (w 0x2c94124840d016e 0x14641468acc83b3 0xf961fa876287bf 0xeca216c025062d))))) (q (q (q (q (w 0x15245e1444386ea 0x127623288d8891f 0x129600782df125d 0x20a441c85791065) (w 0x186225fc81d1082 0x5427644e388b6 0x7f600281fc802b 0x1de4645849b0655)) (q (w 0x163c567432b8e5e 0xe3c1ca85348a83 0x228c1d189ae871f 0x8ee11d87ec8747) (w 0xeda2a2c4610ef1 0x1c146a6454d8d9e 0xedc11986e10a66 0x1ac2299c32d0b02))) (q (q (w 0xfc4673802f0662 0xedc1c7835107f6 0x110c3a884db0cf6 0x1d7438d86cd06ea) (w 0x93a1f8c7570dda 0xfee38588a3034e 0x7c22afc4990dd1 0x42c4d441f18792)) (q (w 0x3c03383488217 0x167e00787e28adf 0x1eda104c2090021 0x186e3da87b30af2) (w 0x187614a81ab1165 0x1dea31bc2090c55 0xb4c38e864380ae 0x1f0448788ad0fde)))) (q (q (q (w 0x2d02334c00f00d2 0x1c9c3d5467b8a32 0x3ec00788b50fb6 0x1b942224683875a) (w 0x27fc3008ba48d43 0xd1c14783ee8d63 0xa3e0c880030102 0xc7c515805707d1)) (q (w 0x2d0428f834508ee 0x2fe433d86b1051e 0x1a0a1a2c3450322 0x168c2fa43478692) (w 0xd144ff81910516 0x1a8c42880168517 0x19c145829506e6 0xeb407d87c10b3e))) (q (q (w 0x1ac4147856f00d2 0x19c3dc40178cf6 0x3ec00b88290902 0x1f9c00788b5075a) (w 0x5e33d86b1051e 0x64400b834d068d 0x3c33d86b1051e 0x6460028c78802f)) (q (w 0xa2e033856f0d05 0x35cc05e81210c65 0x2d0c27085f90822 0x2cac1cf856f0f82) (w 0x19c034816706fe 0x2b1423a83eb12e2 0x25b45de805713ba 0xa2c43080eb0686)))))) (q (q (q (q (q (w 0x5e00b800f000a 0x5c1ec8ac510c1 0x15bc1698778817b 0x3ec00b83c1017a) (w 0x5e00788b5075a 0xa4432c817503e9 0x22d41d680fb0c56 0x19a407581ab001e)) (q (w 0x3ec30e801703d6 0x7ac00788b5075a 0x1a43e08057002e 0x208200bc56f0b3e) (w 0x2e5401d40578416 0x75c0e287310006 0x239c1138b910eee 0x242c21d87a6817b))) (q (q (w 0x12da090c20b05ea 0x6ae126872f0bba 0xa9415585df0341 0x1e1c10d87fe8343) (w 0xd842d08a848517 0xc8457c8a2d0642 0x2b145188a0111ee 0x2f12147c5190746)) (q (w 0x2cc42fb42a5969e 0x11cc0ce43438a4a 0x3844de419d863a 0x19c0308009081a) (w 0x63455f8bf6868b 0x32e40728bbe868f 0xd3603b818d09ca 0x13941a685a911a5)))) (q (q (q (w 0xd3426f87f0869b 0x25421a6cc150ac2 0x34021b0c0fb075a 0x634685837f885a) (w 0x1dc2b0834d182a 0xd1a1a6c0fb075a 0xd1e07d83ad06fe 0xeb428089e517ed)) (q (w 0xd1c60a439f81f6 0xfa61a6858f00ee 0x8043f98d0703fd 0x1ab43a583010fba) (w 0xfd412f87410ece 0x189c0e187e7029e 0x139402f8a37052a 0xcec30380770b1e))) (q (q (w 0x30540c6837f00be 0xd343f1807707d2 0x13941a343018ac2 0xd3465c8c08869b) (w 0x137c1b043e9831a 0xcbc066844886c3 0x12142438377020a 0x20c39f86e50dda)) (q (w 0xfd451b800904be 0xd843f88347157e 0xdfc3f383e900be 0x305408c812b01f6) (w 0x12642b0830100ee 0x56c22584d28107 0x3ec31384990792 0x1943bd84f70fce))))) (q (q (q (q (w 0x3ec1d6807700b2 0x1f8c44880830fd6 0x3022041c07700be 0x20c60a40cd96ba) (w 0x2bc2dc84248107 0x293407e899d08d2 0xf243b683270982 0x3f6007827a815f)) (q (w 0x33c4f841058106 0x1fc41fa815108c6 0x1264041800f0f9e 0xa8407b43018bfe) (w 0x46400787f30f9e 0x7ec42b40f78c0e 0x8043f786990a06 0x184c162830d11ce))) (q (q (w 0x1bc44768105004a 0xf2426986f311ae 0x20c03b81610ef6 0x4f4313849901f6) (w 0x193407f803e864f 0x1544020835f0652 0x84c10c860902d6 0x1fbc281892d130e)) (q (w 0x16ec2dc8cd10be6 0x19ac48983270b62 0xf2426986fd0dee 0x189c09e81610ef6) (w 0x1fc403b802501f6 0xfe041849901ee 0x140c0a9845b0b4d 0x1dc43f7877b0bea)))) (q (q (q (w 0x804113822504da 0xfc189830f1176 0x464082808301ee 0x17fc3038077004a) (w 0xfe18087e70fd6 0x9d45ac8b4b0e29 0x21f2020c3f504f2 0x1a3c3a587550112)) (q (w 0x31642d980410bca 0x1f9c24c86270fe6 0x106041800f0f9e 0xdb4044c25d02e5) (w 0x4143f880411a2e 0x181c03b808302be 0x345c0c280888083 0x17fc020408982be))) (q (q (w 0xfc29687930fd6 0x57c0658c088083 0x1dc01f80410f26 0x31ca01fc1050106) (w 0x28c4af4041801e 0x1b9c05783b481ef 0x134c37886f311da 0x126431381530d0a)) (q (w 0x32a057c0fb0792 0x2bc3c980ff82be 0x1643bd81fd0fe2 0xeb403b804101c2) (w 0x139c082808301f6 0x33c4f64041807e 0x1dec1e4862705a6 0x1264082807700b2))))))) (q (q (q (q (q (q (w 0x1043f3832d0f9e 0x3ec01f8083001e 0x75c6a7884a807f 0x1e2c33786ee8083) (w 0x1fbc28c80410fd6 0x3ec313850315da 0x8743f3803f0fda 0x3c15e82bb02e6)) (q (w 0xb4c24c8083020a 0x3042057c077004a 0xeb405c813d02c2 0x2e2c4d6415381f6) (w 0xc8c37887eb122e 0xf1c4f684cd0dde 0xb4c05781530fde 0x1f9c0b980cf0932))) (q (q (w 0x189c15e80250576 0xdd400787cf00ee 0x20c07d803f0fda 0xb1437c80ac815f) (w 0xc2c5cc830d0ef6 0x11fc130821d0f26 0x20c08280770c4e 0xfc3f68549015e)) (q (w 0xc4c0af82e682a7 0x1dc0b98221124a 0x84e3b8830c83fb 0x1dec39988ad0159) (w 0x84c100822512c2 0xfc3f680fb078e 0x54c0fe8d170f26 0x181c03b8105015e)))) (q (q (q (w 0x7f468b830b0106 0x181c03b847f02a6 0x84e05781050106 0x1fbc1138d7911cd) (w 0xfc08286070426 0x2f2109c0af0106 0x261a05ec00f0a32 0x329c3bd4219827a)) (q (w 0xc3c1008225058a 0x345c18582190626 0x1fbc2a4815303fa 0x2bc1098503017a) (w 0x181c03b80fb08fe 0xfc3f681050106 0x1e4c3ea8b70815f 0xc3409e815f058a))) (q (q (w 0x20c05ec0770626 0xfc3f68549015e 0x1e4c18580ac82a7 0x258439988ad1472) (w 0x8940b9877b0796 0x54c1008221043a 0x414041807708fe 0x2b607d803f0fda)) (q (w 0x54e15085030a25 0x2f43bd85470b0e 0x2b43f782271732 0x3c3e7810500ee) (w 0x2b605787f30106 0xc2c3bd88ad0419 0x4f40af81610eaa 0x5cc28189830bce))))) (q (q (q (q (w 0x181c1138c2d123e 0xc2c60840bd852a 0x260c59b878b027a 0x30b41608267075a) (w 0xfc03b847f01f6 0x2bc041800f020a 0x1e843bd41fd815a 0x15240fe8201044a)) (q (w 0x246462c80bd0fde 0x2bc3f980ad004a 0x3ec313847f0fda 0x414041800f00ee) (w 0x18c4465403f807e 0x2d542694083807e 0x2be0678802815b 0x1aea05ec269023d))) (q (q (w 0x1cbc3bc8495078a 0x1d5c4568869104a 0x81415488b2820b 0x1dac045848a823f) (w 0x22e3ab86ed0202 0x7f61968461088d 0x1dda106c4651221 0x5b40d641d783ae)) (q (w 0x4d60698134835b 0xf6a109c4410769 0x246a10cc1e10a32 0x21bc412415582aa) (w 0x97651788c68443 0x24c435a84670e5d 0x83c1e983cf02d6 0x17043518b850df6)))) (q (q (q (w 0x14641dd84fa82d7 0x1ac5fb420f935e 0x27e42a18bfa84c3 0x34b41238c0684eb) (w 0x353c172424799e6 0x18ac32c81f684f3 0xb9630087f083ef 0x2fa173c4830765)) (q (w 0xcd409943018b02 0xc9e11481c68617 0xca624a849711b9 0xcbe19683c91361) (w 0x1ec44a1804b0cd9 0x163c3024335916a 0xd7e38684f2868f 0x13921bbc00f125d))) (q (q (w 0x3c28c852f110a 0xf3e007858286ff 0xfa6025800f10e9 0x1f3a212cd5b09f9) (w 0x6b40bc443b801e 0x112e19a862a8893 0x58e0f0816302e5 0x1fd2232c3351101)) (q (w 0x1fba01fc7e9007e 0x1fd43f687e50d96 0x121e19a8756890b 0x1c9a0efc33503bd) (w 0xe9401b448b866a 0xde13482670252 0x33c209ac1010269 0x2b742fb4267843e)))))) (q (q (q (q (q (w 0x130623787bc896f 0x1fc226fc5cb0fe1 0x163c2e944f38b5e 0x13962c784e489ef) (w 0x1fc2289c5a90fe1 0xcd417f451f8b36 0x104e2c7841285ff 0x134226ac33509a9)) (q (w 0xcd42f244d1866a 0x154619a85e68a87 0x178a2b7c3350bc1 0x100c3f84581866a) (w 0x101e20387f08807 0x15ea206c40d0fe1 0xcd4307457b866a 0x166e19a86148b07))) (q (q (w 0x134a2d0c3350c21 0xcd426644d3866a 0x168e2e487f0899b 0xbea124c2490fe1) (w 0xcd42be42fb866a 0x169e19a872a8afb 0x26c22d4c58f0d51 0x163c4b945af866a)) (q (w 0x172619a872e8b77 0x1d222e5c3351385 0xcd446245d3866a 0x177e19a89c08bbb) (w 0x1fc22f0c58f1505 0xcd44ed45e39462 0x170619a85c08bcb 0x1d3a2f3c3350dc1)))) (q (q (q (w 0xcd43ae45f9866a 0x180619a87508bff 0x1daa302ca3f0fe1 0x163c5664609866a) (w 0x107e19a841e8c1f 0x1a32308c58f157d 0x163c55746138b1e 0x187656f87f08c2b)) (q (w 0x2c3a313c3350edd 0x2a43f8462b8b1e 0x18c62c78abc8153 0x2b9a319c3350ef1) (w 0x163c570464d8b1e 0x19ae2c78bdc8cd3 0x1e42336c3350f1d 0xcd4496467b866a))) (q (q (w 0x1a162c789348d07 0xdb22a5c3350a95 0x171c3f8436d8b1e 0x18862c786208b8f) (w 0x2dca32dc3350cb5 0xcd43d7468d8b1e 0x12e619a84b88d1f 0x35ba2aac3350aa9)) (q (w 0xcd42644699866a 0x130e19a84c28993 0x13122eac3350ba9 0xcd424044c5866a) (w 0x1aa619a8a028903 0x16922e8c3350ba1 0x163c29845a58b1e 0x1ac619a88048a63))))) (q (q (q (q (w 0xe32362c335100d 0xcd4021438d866a 0x1b0e2c786c28087 0x159a0fcc58f03f1) (w 0xcd41f94567866a 0xbde2c782f687e7 0x11e21fcc58f07f1 0x163c1f744798b1e)) (q (w 0x15ae2c7856a87df 0x26a365c335105d 0x163c267409b866a 0xce01987f0899f) (w 0x1fc2119c3350465 0x163c40d45118a22 0x6662c781988dbf 0x42370c33510d1))) (q (q (w 0xcd43754011866a 0x1ba619a88b28dcf 0x8ba179c33505e5 0x163c207422f866a) (w 0x1bae47b87f0881f 0x1c0a377cd130fe1 0x163c47c46f98b1e 0xcd447046fb866a)) (q (w 0x1c0619a89008dff 0x532381c3351079 0x22143f8414d866a 0x14ee19a853a8e13) (w 0x233a29cc3350a71 0xcd415a470d866a 0x1c5619a8780856b 0x1fc2037c33500dd)))) (q (q (q (w 0xafc3f84719929e 0xac62c782b0857f 0x249a38dc58f19f9 0x163c5a147278b1e) (w 0xf619a803c8e57 0x1fc2208c4110fe1 0x163c25f40b7816e 0x1cbe19a893e897f)) (q (w 0x932195c3350655 0xcd43a6424d866a 0xc6e19a831a8e67 0x61a1f2c33507c9) (w 0x7643f84187866a 0x1d0619a88ee83b3 0x18da08fc335023d 0x163c1ef4637866a))) (q (q (w 0xd861b087f087bf 0xd321a2c3450fe1 0xcd42bf434d8b1e 0xfc619a83f08aff) (w 0x522056c3350159 0xcd42994149866a 0x48619a81208a67 0x4120d5c3350355)) (q (w 0x163c0c84105866a 0x82619a82088323 0x7c2147c28f0fe1 0x6743f841f1866a) (w 0x163e65c87f0833b 0x552045c3350115 0xcd412e4155866a 0x5ae19a816a84bb)))))))) (q (q (q (q (q (q (q (w 0x1512123c2470fe1 0xcd40fb4545866a 0xc0619a830083ef 0x1fc2197c335065d) (w 0x274473416382c6 0x1f8a04ec04b044e 0x5b449042e985d2 0x1d262e0875a866b)) (q (w 0x134a3a6c29b0499 0x16cc483474f8782 0x17fc26d85568ea3 0x76c29f8c208aaf) (w 0x14fe20789d883b7 0x1fa2059c0b3024d 0x104229cc7e50a72 0x1e72208c71909c2))) (q (q (w 0x1faa38cc79f0cda 0x4923abc7ed0cda 0x31fa04ac095022e 0x6c40d641178a0a) (w 0x6b60b7850e824b 0x2d6c372839f090d 0x17ec27285010646 0x7a43f386a708b6)) (q (w 0x5cc141877a8363 0xdd41d88c630796 0x158413d87ed0fde 0x1b940d8848701f6) (w 0x1404290832316b6 0x116c2fd84e509fa 0x1a9c0f487e707ea 0x49609285268363)))) (q (q (q (w 0x2ab2141c5fb06d6 0x164c07d873f0dca 0xfd43f5823b0cf6 0x143e35385fb0b62) (w 0x1fb43f58d830f9d 0x179c3aec7050e7f 0x5bc4e3827b0ec7 0xdac14185270f82)) (q (w 0x6c428785f30a06 0x1f9c22d81e90bf6 0x17ec3b141b18d4e 0x7da287c7c10d4e) (w 0x142406a823f1266 0x1fac3e7857902fa 0x1f0428787ed0fde 0x2d6c00985e70e76))) (q (q (w 0x17ec24386e5088a 0x116c35381e907ea 0x2e9c4ab41f78fce 0xfd43f587cf0c4e) (w 0x7a424386e503ee 0x7de35387e708b6 0x4f43c2821b05fd 0x32430d8bff00b2)) (q (w 0x17ec149823d0bfa 0x142635380c10c62 0x2034176806b0c35 0x17ec28484db0c4e) (w 0xa4c11e85990bfa 0x1a9c1fa84450182 0x4f4460834885db 0xac417687c10afe))))) (q (q (q (q (w 0xa4c318823d097e 0x111406081f7001e 0x19d4372873b0d5a 0x17f424385e70896) (w 0x7a43f383f508b6 0x6c462084fd052a 0x7de2fd86a709ca 0xec4371857315ed)) (q (w 0x29741ba81dd065a 0x1fb43f787eb0476 0x310427e81f701f6 0x13943f383f50362) (w 0x116c0f485fb0d4e 0x9601280768363 0x1dea0fbc3d11615 0xaec0b9871d1b4e))) (q (q (w 0x121c456845b057a 0x172211ec7e3004a 0x1e2431181570926 0x5cc6d382dd0ad2) (w 0xc8440082bd0576 0x11cc23a845b047a 0x8f60d880250bda 0x1fba149c56910cd)) (q (w 0x188c64687c10afe 0x172410082c50926 0x564158c6e9049a 0xa542fd845b047a) (w 0x8f60d880250bda 0xa542fd845b0561 0xbd41a480250bda 0x5ca158c1b1047a)))) (q (q (q (w 0xaf415d8c1b0526 0x116c3f183210b92 0x942f6847308ea 0xa4e0f481b10562) (w 0xd246e182d114a1 0x8f611e8293027a 0xc3c1898afb1431 0xa4e23a813d0712)) (q (w 0x271a158c7bb0b91 0x2f1a168c6a7035a 0x520b7c16f0b9e 0x18b41e887a30aea) (w 0x1fac11d87e30f9e 0xe4c2f387050fde 0x12542b085c90c66 0x10f422d81e90b92))) (q (q (w 0xb442b081b10526 0x562fd86a7047a 0xac425a8b1d0ef5 0x17f424388ad0fde) (w 0x24940b942ed88b6 0x9ec1418c631432 0xb440b7801505da 0x6c423a823d0526)) (q (w 0xdd41e385ca802b 0x5be07d87ed0fde 0x8f63f7862d0fc9 0x5be2fd81e902de) (w 0x5bc09e8689061d 0x1fdc15b830082df 0x17ec0f4864702b2 0x5bc2b0823d0ac2)))))) (q (q (q (q (q (w 0x310419180210522 0x13f42808bc50a42 0x139422d81b1002a 0x179a00ac5fb0d4e) (w 0x4c2010cb591186 0xca4320816f8206 0x3643d385c906a2 0x121c33a802101a6)) (q (w 0x1260248a7081a7 0xe220d8c7bb0a95 0x188a141c13d11fa 0xb8c1b583670756) (w 0x5c42d4856510ce 0xe1c1e086328527 0x12c174828308b6 0x185429f42d18aca))) (q (q (w 0x1fa438687ea85db 0xeb417687e70fda 0x87c12742ed8782 0x1f021b3c16d1146) (w 0x1c1410f85030e7e 0xbb42f385890b0a 0x1394168802706ce 0x9cc31185fb0b9a)) (q (w 0x1594353804b05d2 0x29e2168c5fd05c6 0x152a176c2d11132 0xa0c17683c10926) (w 0xb46168804b05d2 0xa4e16885fb0525 0x139453c8a8b0e41 0xc02176c5650bf6)))) (q (q (q (w 0x1fb43f286390782 0xba413987e30bae 0xf921b5c7e9143a 0xb8c17686230b62) (w 0x11842cb43878aca 0x1fec14e86390782 0xba42fe8283070e 0xbb431185b107d2)) (q (w 0xdaa1c3c56505c6 0xe1c3f384530646 0xfa42fd82830bfa 0x13dc21585b10526) (w 0xbb431182d102e2 0xb443f9856505c6 0x1fcc2d587e28527 0xa4c44a82ed8402))) (q (q (w 0x1a9c168828307d2 0xb4613988c88527 0x16241e082e90361 0xa0c2fe856505da) (w 0x106a0d8c2d10526 0x19443a1871304ee 0x9de14b82990cfa 0x1d042c483c102a9)) (q (w 0x179c382873b04ee 0x1e4c3f487eb0476 0x6c42ec83670fc6 0x15c435385fb09ca) (w 0x15940e482730c0e 0xba414982830bfa 0x81469c415585a2 0xa0e10088a28363))))) (q (q (q (q (w 0xa4e2b183d90b11 0x64a176c1450f55 0x1e4a0c9c00f062a 0x843f4413f827e) (w 0x9ec60583028043 0x8218ac00f027a 0x1f3c067831508c6 0x12a43f3800f05be)) (q (w 0x32c36a40218712 0x12b4495896686cf 0x12a425580ff0826 0x2f421b436b8042) (w 0x27441b58109006a 0xb7c010813d01fe 0x32f2010c38905da 0x8460b40bd82b2))) (q (q (w 0x1d6423486988043 0x1bc43ad84d309a2 0xa34450814a86d7 0xfd419b414b909a) (w 0x69412b82d4866f 0xdcc21a805703a6 0x1bf435683c70d82 0x6963a386f71226)) (q (w 0x152428184a70b41 0x235c37b891314c6 0x16cc26e43878de6 0x1fd43c987e50ef6) (w 0xf0403743938fe6 0xec6169823c8757 0x87c6b680bb1401 0xfd452b40bb8446)))) (q (q (q (w 0xf4614e82fa8447 0xf96533852b0a81 0x3ec18183c909a9 0x1d245db43e98ef6) (w 0xf4435582b48827 0x10ae35582fe8837 0xfcc21ac0eb0321 0x7de0fb854a894f)) (q (w 0x9c2075c0eb07dd 0x9c62268861013e 0x296c1d680fb0915 0x1eac138800f0182) (w 0x1fbc2bf87e284e3 0x230c62c844487df 0x3bc00b87e70bce 0xfac06083ad01f6))) (q (q (w 0x1f8a077c271013e 0xcf42a541c38386 0x3bc00c80ec84e3 0x240308019813e) (w 0x3b600c80e5013e 0x2df2077c06701e1 0x64030801901ce 0x3b400c809f01de)) (q (w 0x303427084f28033 0x1ae40f681f2813f 0x9a401b888e81cf 0xc4c6168172806f) (w 0x57c15780ed9306 0x2e402082c081df 0x1a3c21082588083 0x3c629b8413049a))))))) (q (q (q (q (q (q (w 0x7b650e80191075 0x29420f9cb29158a 0x276113809d10ee 0x76212cc1470dd1) (w 0x213445f41d9981a 0x19dc099433d83da 0x2ae06180aa8827 0x1622061c1070da9)) (q (w 0x86c12c44219872 0x24f448387a884b3 0x1eb43a58021001e 0x13043ca85c10b92) (w 0x1b52222c4930f7a 0x10a44b340ff81fe 0x5b409b4429895e 0x11362d18476826f))) (q (q (w 0x1af42e482891089 0x118c2e086f109aa 0x1ab44a382fe8513 0x18a2254c6190dfa) (w 0x7da0adc15b0856 0x85c16a849b05f2 0x12542e141f78422 0x41c03842f9892e)) (q (w 0x112a002c007000a 0xbc06841078022 0x47c328442b88ca 0x15ba082c2eb020a) (w 0x47e28584ed06a6 0x12c61481530fe5 0xb94353803e82a7 0x33c5ac81e885d7)))) (q (q (q (w 0x12c3ea87cf0fce 0x5cc0a98448892b 0x239c5cc82d90ef6 0xb441138495004a) (w 0x54e17581bb0f9e 0x2e644c185c502e5 0xfa2224c22702c2 0x12c3ea815311aa)) (q (w 0x3c3e782d10892 0x180c19a41538376 0x1040b942d1807e 0xc444c1831305a2) (w 0x1060a9800f044e 0x1fac43b84e507c9 0x1f9c16980cf065e 0xb941c98227004a))) (q (q (w 0x3c3e7813d0ef6 0xfc0af80fb075a 0x6ec020816102a6 0x239c0cc81d685a3) (w 0xb941c9822705a2 0x3ec1d6800f0f9e 0x5840a9803f02be 0x2e320ebc1bb0082)) (q (w 0x140c30187ed037a 0x166c3f585470b0e 0x239c13682c519a2 0x89c0eb8a5102e6) (w 0xe4c37988d7109e 0x128c26986f105ca 0x1dec1e487f50f26 0xeb400787cf027a))))) (q (q (q (q (w 0x54c01f815f01f6 0x6f60dd804102c2 0xe4c0de82bd1289 0x1040b0815f05ca) (w 0xeb43e78153007e 0x9ec0dd800f01f6 0xb6466f4041801e 0x54e631830f0626)) (q (w 0x19a418e84011bad 0x17cc23a81248377 0x3ec1d681bb0bea 0x5442694125804a) (w 0x1e4c1e383870946 0x1fbc07d81250112 0x940078bed0082 0xb1407e85fd0fea))) (q (q (w 0x22630184e50fda 0x16843b08859120d 0x152404487f30b66 0x1fbc16286030fda) (w 0x1fd400787cf0082 0x47437b40898bfa 0x1e4c25187590c06 0x5840af8201180a)) (q (w 0x224187830d027a 0x1043f780fb075a 0x1fd4012800f17da 0x15643f640898bfa) (w 0xeb40b08c050bf6 0x274460d87590de2 0x1fbc09e80fb0fd2 0x22401f81530082)))) (q (q (q (w 0x3c5f6827b004a 0x301423180ae8113 0x3c46d827a815f 0x58405787ea81fb) (w 0xeb46008185027a 0x1f9c03b804101f6 0x2be00787cf04f6 0xf2c08ec5fd0df5)) (q (w 0x3684468877b027a 0x3ec057817305ba 0x1fbc13d80770fce 0x139400787cf0082) (w 0x2be04480fd0bf6 0x3c0b682c118c5 0x22245cd87ea824b 0x5cc62c82a1019e))) (q (q (w 0x3f405787f3024a 0x1043f7827b0fce 0x17ec00780890f9e 0x4f4602811c815f) (w 0x3ec1d689830f16 0x3c3e787e70082 0x22403b80af05b2 0x17f418a86fa823b)) (q (w 0x1dec1e580af05b2 0x1f9c3e7811d044a 0x1fbc07d800f04f6 0x298a057c0410112) (w 0x1fb4272811d95b6 0x1fac19189130c06 0x135445785af0dee 0x4f40b08c0505a6)))))) (q (q (q (q (q (w 0x1043f780fb075a 0x1dc057803f0fea 0x1f3c04487e7019e 0x128c08d4125801e) (w 0x3ec1e580af0fea 0x1fb208dc0410fde 0x28e43c9811b0c06 0x80411280fd0ef6)) (q (w 0x4941878313058a 0x1dc057803f04f6 0xc8c08e4077801e 0x1fac36e8913041a) (w 0x1f74444874b0ea6 0x1fbc07d87f318b2 0x33c05787f50082 0x3c3e780890fce))) (q (q (w 0x13943f68077052a 0x1e4c1698d108237 0x5cc18882db058a 0xaec09282bd01fa) (w 0x1fbc3f685490236 0x22405787f50082 0x2bc01f860300ee 0x104172803e8083)) (q (w 0x1dc02086a680ef 0x1041c488ae8083 0xba43e780290fce 0xa41698041062e) (w 0x10417487cf062e 0x10fc0ba892880ef 0x2431087e917fe 0x19402f86a7179e)))) (q (q (q (w 0x3342fd80f90fda 0xcb427387e31126 0xba43e780290fce 0x22607d8041062e) (w 0x1bfc3f4407780ee 0x53c35385fd0112 0x161c1e085eb10ce 0x87c2b28a8d0b12)) (q (w 0x1f8c44980770fde 0x1f3c18b80290fce 0xd3203bc04105d2 0x1f3c18b86a70bf6) (w 0x1043f1889305d2 0x5d41fa89288113 0x1a9c08989c70fd2 0x2aa407c87ed19a6))) (q (q (w 0xcb403b80cd0bf6 0x3ec0b980890fd6 0xa43f387e31126 0x10417487cf062e) (w 0x1fa447a86a680ef 0x3e408987ed0fd6 0x3ec06685fb0112 0xa43f387e31126)) (q (w 0x10417487cf062e 0xacc662845b19a6 0x224c03b81711b3e 0xba43e783170fc6) (w 0x1945e740298082 0x1f3c18b80cd00ef 0x1043f1889305d2 0x2844698038815f))))) (q (q (q (q (w 0x19402f865d0012 0x1f3c3f18893019a 0x1fcc020831705d2 0x2bc01f8029019b) (w 0x224c02c83168053 0x1dea07ec0410fc6 0xcb409e80fd0f96 0x70207ec0fb0fd6)) (q (w 0x1fc28285510e5a 0x1043f180fb0fe6 0xa607e80288237 0x10b429882451811) (w 0x3ec1d680e90222 0x224c17487cf062e 0xa2088c0410fc6 0xbac08887e705a6))) (q (q (w 0xb94044803e8053 0x180c01f41118052 0x4441a68089007f 0xba43e78029062e) (w 0xa602087e31126 0x33cc6808513073d 0x1f3c0c1834d185a 0x1f8c449831705d2)) (q (w 0xcea044c0290082 0xc5c044805f04ea 0x1f8c44980290306 0x17e02082e90f9e) (w 0xa415c81f905d5 0x1f8c44982e90f9e 0x22243f741118082 0x1d403f87e718b2)))) (q (q (q (w 0xa4419d80c101d2 0x1f3c0148183062e 0x1043f1889305d2 0x4963f5811d8fe6) (w 0xfd43f480fd015d 0x49401287e718b2 0x1fcc39c80fa815f 0x1d45f740fd827a)) (q (w 0xba43e78029062e 0x53e02087e31126 0x53c3f780fd0199 0x49414a80af0b1e) (w 0xc5c02f87eb0222 0xba43e780290306 0x17e02087e31126 0x19401d858f0011))) (q (q (w 0x1f3c0148183035e 0x1f8c449831705d2 0x1b344a540af8082 0x13fc12f83230e7a) (w 0x1dec08d87eb04c2 0x19402c80af146e 0x6bc0d98c590076 0xc5c07d82b9004a)) (q (w 0x1f8c44980290306 0x10417487cf0fde 0x1b0c1b08088804b 0x1f3c01483171a02) (w 0x1043f1889305d2 0x1fac088811c8113 0x17c01280898112 0x2242e2803e804b))))))))) (q (q (q (q (q (q (q (q (w 0x940538075038a 0x1f8c44982e90f9e 0x96014816d0082 0xa601284630079) (w 0x112a01fc025090d 0xf9c2dd4041804a 0xf24037405f935e 0x226012863280eb)) (q (w 0xf140b780d10651 0x121c31985c90cea 0xd4c18040a7804a 0x2be01284cb0652) (w 0x2d22066ccd7138d 0x7ac4b140fb8682 0x44601285c081fb 0x1d3208dc0250ba5))) (q (q (w 0x180c272411d804a 0x53e0128608824b 0x54e1ba8a7719cd 0x134430c825505f1) (w 0xd4442c86f10a86 0x17742a9867110a2 0x9406d86b7098e 0x5c601281f482db)) (q (w 0xbf20c1c02505fd 0x9409941af804a 0x4c601281308267 0xa020d9c02504fd) (w 0x9417d41bb804a 0x706012827c837b 0x17220e2c0250915 0x944cd41d7804a)))) (q (q (q (w 0x836012873683eb 0x2642112c0250d79 0x942f24245804a 0x986012876484bf) (w 0x17e2136c0250bcd 0x942ff4275804a 0x9f6012860084f7 0x189a13fc0250d49)) (q (w 0x945c24281804a 0xb06012877c857b 0x19ea168c0250cd9 0x942a542d9804a) (w 0xb7601287a485b7 0x196a174c0250c49 0x9425842eb804a 0xbee012868e85f3))) (q (q (w 0x120217ec0250b79 0x942e842ff804a 0xc5601284f4861b 0x1b1218bc0250c5d) (w 0x943e9432f804a 0xcee012838c866b 0x18b21a6c0250ca9 0x9431f4361804a)) (q (w 0xa7e012829e870f 0x1b9a097c025025d 0x943744389804a 0xe4e012859c871b) (w 0x1c0a177c02505dd 0x940a6439f804a 0xf2e012853a829b 0x1c521f4c02511d5))))) (q (q (q (q (w 0x9401e442d804a 0xcae012832a807b 0x1cca126c0250499 0x945d0443f804a) (w 0x6e601281b88893 0x15fa225c0250c6d 0x941f84481804a 0x526012814887e3)) (q (w 0x6aa243c0250a65 0x942af41ab804a 0x77e01281de8917 0x22a0f8c02503e1) (w 0x94232408b804a 0x1216012848488cb 0xc020b5c02502d5 0x942a24301804a))) (q (q (w 0xc2e012830a892b 0x127209ac0250269 0x9412e449b804a 0x1276012871884bb) (w 0x106a1d8c0250761 0x941e8441b804a 0xac601282b087a3 0x155a11ec0250479)) (q (w 0x943ab44ab804a 0x12be0128538895b 0xfba069c02501a5 0x9407843ef804a) (w 0x104e012841281e3 0x9620b7c02502dd 0x942224259804a 0x9c60128270888b)))) (q (q (q (w 0x12a2144c0250511 0x940ad44a9804a 0x7de01281f682b7 0x10aa083c025020d) (w 0x124c0eb4025804a 0xdfe025837e8857 0x10da00dc01b1719 0x1cac4de4437800e)) (q (w 0x1843d544b183da 0x3c3f18147097f 0x1f0422584be828f 0x1dec0a3800f0fc6) (w 0xb6a0a3c06300a6 0xacc22744bf8782 0x80417d444f86d2 0x132e0298392898f))) (q (q (w 0x136e03080531b85 0x199226ec75d04d9 0x14c2658cad01ce 0x140c26e40e780c2) (w 0x80407389490b16 0x2f240208659045e 0xc200860309ca 0xb9403187c1028e)) (q (w 0x30409987aa8007 0x80407383a708aa 0x10433a8659045e 0xc248833d007e) (w 0x18c3e08147070a 0x1f3a001c4db00c2 0xfc3d58675162e 0xc3f384db00c2)))))) (q (q (q (q (q (w 0x51c3e74003828e 0xc07c814f018e 0x43c08987ab027e 0xd8442240038006) (w 0x43e54c83b481cf 0x9ea089c18d10e1 0x1a8209fcc7f0e0e 0x10fc08d803f0b22)) (q (w 0xfa0a3c2a1019e 0x2ec02f433d8dca 0x8a4305405f8a32 0xaac3244385831a) (w 0xaf417d838d059a 0x5c2155c1110d46 0x5143e143a78402 0x136e33a88648997))) (q (q (w 0x40c24b85910bbd 0x1a4432083190486 0x108c058865f0cc2 0x3cc1ae800d010a) (w 0x3612a814501ea 0x34331885110c9 0x1a6c48385510376 0x31c26584db0eaa)) (q (w 0x12642ea400d88de 0x2c622e899c810b 0xa0409a825f08be 0x3ce01f8675065a) (w 0x3d6196854d007d 0x22209ac2950719 0xd6c43c424388b6 0x6bc0c1874704ae)))) (q (q (q (w 0x280212ac6a30de2 0x1cc212bc3a3158a 0x35b20ccc5190332 0x95a12fc3a3158a) (w 0x187a12fc25f04d6 0x125c1104235846a 0xdc435f4221818a 0x23b41da83b30672)) (q (w 0x31411084d30de2 0x11a433b816f0266 0x26e2062c3c708da 0x85c1088515072e) (w 0x15ec0e982548423 0x1a8c10881af0afa 0x120c387813110a2 0x1b84269867f0932))) (q (q (w 0x1bf439a83b30886 0x11b423480c50da2 0x1f343e040c5878e 0x74e17382f8835f) (w 0x80411481070f81 0x88624c82ee8423 0x344053846711b9 0x29e01f867502de)) (q (w 0x30341578a61123d 0xbe611b83ce84ab 0xc3a19cc13d1b4a 0x9546e68377006e) (w 0xcba01bc2af181a 0x3fc3c688f308de 0x4f419c80370a06 0xbb400787cf02ae))))) (q (q (q (q (w 0x1e6c19d40338066 0x1b5460240379826 0x359212ac0cb099a 0x1e32187c0cb0daa) (w 0xc3c12a846f01fe 0x55c09e8033006e 0x44437882ed02a2 0x15b2019c6a705ca)) (q (w 0x17ec1d4804d1b9a 0x9ac51981290c46 0xb7c252891904d2 0x3c09e802113a2) (w 0x1a14237843e8043 0x16cc21f40378f1a 0x8407f80368253 0xbb40ab800f0f9e))) (q (q (w 0x860a887930066 0x84622805b1b49 0x4f40658bca8067 0x1114455822a806f) (w 0x2d1c2068099041a 0x1ee418a8903137a 0xbd419785031a42 0xa840a284c11b86)) (q (w 0x84019803708fa 0x1ee204cc00f0f9e 0xcbc18a85031a42 0x370c04c857681ff) (w 0x2660108033006e 0x240c0dd817517ad 0xcbc07f869d0a06 0x370c04c80c10082)))) (q (q (q (w 0x11f415081450982 0x1f3c0108033006e 0x11ec5284021801e 0x36e466d40339b86) (w 0xce6e18c450066 0x5443c98d171229 0xde09e80210462 0x266157817f02e5)) (q (w 0x8401980370605 0x4a43fa4021827a 0xcfc19040338fe6 0x115c3958458806f) (w 0x516100822e81ff 0x2f20a8c0210691 0x116c0f641578042 0x8be4b483208457))) (q (q (w 0x27a02cc0590f81 0x956201809f8b46 0x1f0202ec05d0f81 0xd9c1b142698452) (w 0x4f4010815102ae 0x5460ae83668043 0x1fdc15b810f06c1 0x43e01f86cf0042)) (q (w 0x83a0abc20b020d 0xfdc197420f844e 0x2dac0cb42a18112 0x7e007801f172a) (w 0x114c14a8323096d 0x6606080190376 0x10da15bcd4503e9 0xbd60af8b930212))))))) (q (q (q (q (q (q (w 0xbe01780310795 0xc3e6b6826b1401 0x222a18ac21f0f81 0x34c44643398646) (w 0x2143fa40d3897a 0x35c408e40858fd2 0xcdc34083288677 0x2243728b5b06a2)) (q (w 0x26ba194c03f03ae 0x4da19bc3c10402 0x1f0209bc00f043a 0xf04044421d859e) (w 0x4c401880f4867f 0x1dcc1e281dd021a 0x36433b88c30d9a 0x9b413d81d70112))) (q (q (w 0x3d6196839f0082 0x43614a82010719 0x1a1a0eec3f50fd1 0x1464193427b899e) (w 0xd461e38c6c864f 0x35621aec2250fe9 0x36c0e243678502 0x204a1bbc7e70f9e)) (q (w 0x5c21cbc759056a 0xe143bd43a98b6a 0x1fb418083c10792 0xce62fd84e50672) (w 0xce43fa849905d1 0x712174c7e90fe6 0x1b843f9837b014e 0xce601f88ad0f9e)))) (q (q (q (w 0x1fcc3e7837b014d 0x29e01f88ad0dc2 0xc2a174c2e90671 0xba43f4430b88b6) (w 0xbaa174c12b0692 0xdd412889330026 0x15943f68173095e 0x16242ad861f0a8e)) (q (w 0x119c35d4013875a 0x126411281ab145e 0x8141e080130fea 0xdec00881d30402) (w 0x1f8c08087f30dc2 0x1b3c33a84651032 0xba43e0803f115a 0x1fa409583490082))) (q (q (w 0x30320d5c6a70027 0x1a2c13e41d38026 0x1fcc3f682b50976 0x1fd437084990c32) (w 0x74c232827d8202 0x6ac01f88ad0026 0x4e3f4812b0692 0x160416684710cf1)) (q (w 0x1fc126838d041a 0x1fcc2d981110e96 0x4c3f241ab857a 0x1b9462c8b5a83a7) (w 0x2f1419187e7007e 0x252174c18d1116 0xe6c029804700f2 0x11e1ee8a291526))))) (q (q (q (q (w 0x1e63f38c5901a5 0x1e4c3bd82e1008e 0x1f8c3f981410896 0xba43e089c50256) (w 0x11e2fd84e503a6 0xa9422d833f1525 0x1f94272837703da 0x4e00980470bf6)) (q (w 0xd5c1ca84670e45 0x20c11282210cce 0x235c3f987f50b66 0x4c2b8812b11e2) (w 0x8ac3f340478a5a 0x4c0238346812b 0x175c10687f48027 0x4c35340478fe6))) (q (q (w 0x82437e86188283 0x33543e085770ef6 0x1f8c0f680b708b6 0x4c0a081d30fea) (w 0xec12480088413 0x60c060820111a6 0xee0c686ad0826 0x1bf4106cc590c31)) (q (w 0x1a412382950076 0xf7424d403b8fea 0x1f04088844b0ef6 0x1fcc10487e70076) (w 0x4c0a081d30fc6 0x116c17e800c8077 0x1fcc3fa87cf0bae 0x74c0a081ed0fc6)))) (q (q (q (w 0x68c325400d8076 0xb340c184e91aee 0x16fc356869d10b2 0x1bf437a841b0202) (w 0x83424c816d0c76 0x175c3f987e718b2 0x4c3f187f50f9e 0x36006803b0282)) (q (w 0x1fa2009c0b719a9 0x363f18143001a 0xb6c36782e708c9 0x1f943f783c7007e) (w 0x316201dc00d0fd2 0xe1a05bc45b03da 0x1fcc3f780b700fe 0x1f9a006c03b001a))) (q (q (w 0xee22d846103da 0x175c1c34141870e 0x68e05b816d8fe6 0x363f181430019) (w 0x7b20e9ca7f017d 0x3040e240fb81f6 0x68e0d187ee8413 0x8861e184a109a5)) (q (w 0xa8c32888250635 0x1b3c185422b8442 0x10401f80890cee 0x365c1568386854b) (w 0x482156c813101e 0x180c0064121878e 0xad41cb884285d3 0x10435681aa856b)))))) (q (q (q (q (q (w 0x15c427387f30fea 0x114423c41ab8bfa 0x6ae0d5800c85d7 0x1fba152c3c90549) (w 0x1fba090c7e50242 0x44437887e50e02 0x4ac1a481ab05fb 0x1aec233831a8617)) (q (w 0x1f8a18dc22106f6 0x55c3f7430b8616 0x6ac13d87c10673 0x6ac0d182e909ca) (w 0x33400441a38616 0xd240d140cd831a 0x3417287e30256 0x68e06b8132801b))) (q (q (w 0x1b3c3f282130389 0x26cc3f241ab807e 0x190438f42138fd2 0xe40a9808b0016) (w 0x8ec370837502de 0x1f943f987ed0f9e 0x19d408886f10fd2 0x6443e0427b807e)) (q (w 0xba621a80388323 0x17ec478871704f5 0x15c4303800d0256 0x1bb4109427b8bfa) (w 0x72c34f4213807e 0xf4408a8b150236 0x1fac11d80a70b56 0x1f943f987ed0bae)))) (q (q (q (w 0x44435182730fd2 0x23c438b826d0e0a 0x84c08c800d0256 0x16dc1298594814f) (w 0x17f4053411b85aa 0x84e303827b0bf6 0x1a43e0844b0c85 0x1e4a129c7f30072)) (q (w 0x46a0a6c7e9029a 0xf440e8814d0232 0x94c3e785ab162a 0x8ec3f582130c0e) (w 0x1c143f980410d5a 0x342fd826d0e76 0x1e43f9411b8bfa 0x119c2db81f680f3))) (q (q (w 0x5b42d583d10d52 0x17a20a6c7cf0bae 0x1f9c24a846101a6 0x5b624b86ba81a7) (w 0x1f020adc21b02b5 0x1fcc06982e90242 0x1f3a069c11b001a 0x34c2fd8607014e)) (q (w 0x3ac03c87e8814f 0x29c006811b07e6 0x1fbc0a687e880f3 0x4443a586a30fe6) (w 0x3408d860700f2 0x119c34c40798bfa 0x1264041822506f6 0x1fd43f487e50b66))))) (q (q (q (q (w 0x4443ad86f10fe6 0x119c2358698814f 0x1d6c24c8083044a 0x16cc02280d38222) (w 0x1e43f9852d0fea 0x6842c040458ae2 0x1d2c3ad846708d6 0x16cc08882dd0e52)) (q (w 0x1fbc3fa87eb0a0a 0x11400680eb8fe6 0x5ac1eb404580f2 0xaac17782db0a9e) (w 0x1a4435989310636 0x46e34986950d2e 0x119c3af838f05b5 0x11c2c082cd1ae2))) (q (q (w 0x9cc14e83d1162a 0x1654048811b0482 0x1cec38b82bd023e 0x1ab4456874b0e0a) (w 0x44413688f10ae2 0x1042d9803f05b2 0x1fd43f5823b01d6 0x3409587f30fda)) (q (w 0x1163f1804500f2 0x134c26883570d31 0xf1c1738758808f 0x246430803880f3) (w 0x1fd2075c17b112d 0x4b208dc0450d4e 0x86c1a6411f818e 0x1a43e0412187aa)))) (q (q (q (w 0x4b60228c0c80d3 0x246048845b0449 0x9f20a6c4990371 0x1fa430381110de2) (w 0x5ac04887e482d7 0x3423287e90fe6 0x246022812d0236 0x444378820d0fd1)) (q (w 0x6ca048c11b0122 0x1922096c29f117a 0x35c068808d01d6 0x2360818101025a) (w 0x234068c0c7029d 0x175c15e83d1059a 0x1fcc3f587e90f9e 0x444351826d0ca6))) (q (q (w 0x114048811b001a 0x363f1804505ca 0x1f943f5806d0fd1 0x1f8c0a1800c808b) (w 0xf9c12185ba801b 0x73a036c5190782 0x33440a5868d04de 0xa5416281c30bee)) (q (w 0x8042ae838d05f6 0x1b40f089af143e 0x3428c812b0bf6 0x5cc562830e80db) (w 0x78450f82350aba 0x1f040648818811b 0x26bc04682290fce 0x49a046c03f0cea)))))))) (q (q (q (q (q (q (q (w 0x9e407c807b00fa 0x9ac21c814f025e 0x11546b68a010182 0xfc33a84730dbe) (w 0x3430983df1872 0x16c40ee859280f7 0x90c136873b1402 0x1ec3f383db09b2)) (q (w 0x1b42fd808d0782 0xc82036c00d0a32 0x112203dcac5033e 0x59c53881710ce6) (w 0x5cc6a7821f0f82 0xe9410081a71866 0xe8c6bf85630742 0x4ac544807b063e))) (q (q (w 0x3438581750a32 0x35b405d892280f7 0xf6c10c852b135e 0x1ec1a3408d8a32) (w 0x3403684e5011a 0x8a4568824e80f7 0x7844d7823502e6 0x11cc0cf40918a32)) (q (w 0x14640488c3907b6 0x139403d83470123 0x1fb2036c00d00da 0x1dec3f487e50e5e) (w 0x1b460686a70fea 0x137c09a85f280f7 0x26bc11a820102e6 0x34036851903c2)))) (q (q (q (w 0x70c13f40c980f6 0x3e423240d78f36 0x79c3fa80d7024e 0x434451891f1af2) (w 0x10bc21985f30d4e 0x32461c85a30bc6 0x14640368c0d00f6 0xc043bf406d801a)) (q (w 0x15f410d828b0f06 0x178419181110e52 0x6ac044407b8a06 0x17d42e6807a8193) (w 0x4843bd407b801a 0x3243f3807b052a 0x1dfa03dc7ef0a06 0x1b3c1458783017e))) (q (q (w 0xc8c01f838d04b2 0x1f9a05fc2950bc2 0x17c42e680bf0192 0x17ec3f7807b0bee) (w 0x90c006806d180a 0x3014138806d180a 0xf1c3f2407b80da 0x32603680bf8fde)) (q (w 0x17ec0c684e51a15 0x560c6801481af 0xbac028808108a9 0x17ec0c684e50a02) (w 0x1fbc06281a480a3 0x181c27385d9061a 0x5b2040c7e9087a 0xaa415180ad0ca2))))) (q (q (q (q (w 0x82c0e4846d08d2 0x203c0b980570706 0x367c57180811012 0x1ab41b987ee80af) (w 0xc8c3f283b50da2 0x17c414a85cd0bc2 0x1f0402b85030bee 0x82c008405180a2)) (q (w 0x116c43186fd0fde 0x5602880150f82 0x22422083b50fc9 0xfc33a88190d9e) (w 0x35c3e040518fce 0x47a00ac01500a2 0xb6c33a86cf05ce 0x1463f487cf007e))) (q (q (w 0x14202bc1bf02e5 0x3403d80c9002a 0x60a00ac7e500da 0xacc02b4051842e) (w 0x8043f68d2d03fe 0x140c290857d091e 0x2fc1384057831a 0x56036801500f7)) (q (w 0x20633f83530769 0x1b400a86a700f5 0x14614c8050802b 0x1c7c3208331076d) (w 0x1c5c370816f02a6 0x22c37886750d9e 0x44401f837511e2 0x1fac3f2823b0fda)))) (q (q (q (w 0x181c2fd806d8256 0x2c4ce40ad8ae2 0x1024207834b082a 0x3ca005c9d908ae) (w 0x30400587e701b2 0x4c42a08101038a 0x89433a83c508b6 0x1f9424c803f0106)) (q (w 0x2172005c7eb0fea 0x2b400540c58566 0x30c42c440ad801a 0x107c3bd861d0a8e) (w 0xf041e183c508b6 0x20c11281490eb6 0x1fd43f284990222 0x5405686a70bb2))) (q (q (w 0x1b22056c7e9001a 0x1902064c0bf0106 0x2bc198808b02de 0xc0416d83750cea) (w 0x2fc3f6803f0112 0x5406487eb0fca 0xd443f340ad815a 0x2b605687e8815f)) (q (w 0x1fa2064c1db0b11 0x35e2fd800b8016 0x1fbc3e7807901a1 0x44437887e90fca) (w 0x35c03cc03f0d9e 0x30340568015001a 0x1b4303800a81a3 0x1e42b8800d0fd2)))))) (q (q (q (q (q (w 0x2e06880ad002a 0x1fd411283ff03e9 0x111a036c43d0d4e 0x1f9c19680db119a) (w 0x432786d900da 0x22c370816f0346 0xdd437886750dca 0x1f3c3f68111007e)) (q (w 0x2c3f487eb0fca 0x6056801501a2 0x2e1ef84750c1d 0x95c56286f908a9) (w 0x80400840158746 0xed4368801500db 0x5cc14381e10782 0x1c2c2fe844f0e36))) (q (q (w 0xc8c45287c113f6 0x1e628c84e509f6 0xf94045c0910119 0x343f284e500f2) (w 0x203cc2e50c06 0xc8c36340ad8c06 0x15e452888b00ae 0x82c48280110e69)) (q (w 0x17f43fa80570f82 0x3405687ed09ca 0x1e405f87ef0fca 0xb4c04440578002) (w 0x402b82e480f3 0x17ec272808a80af 0x22c09283e48117 0x3462fe8000815b)))) (q (q (q (w 0xc1a06bc2eb0a01 0x2ac39240d9886a 0x8ec017863102ea 0x30410286030fda) (w 0x1f0423284c90022 0xfb4152877b01b2 0x1c1402085710bb2 0x3d2017c7eb04da)) (q (w 0x1fac01787e705a6 0x11cc4ec402f801a 0x11d42a040d98802 0x15c017800081b7) (w 0x20940558132805f 0x180c3f6823b1536 0xfb421a8009005a 0x19d405f808905b6))) (q (q (w 0x1b3c38b80af007e 0xce401f88f10f82 0xb609587eb0fde 0xb2055c2b903f1) (w 0x1f9402b8001005e 0x242016c00105ca 0x52017c5fb09ca 0xbc108825f0412)) (q (w 0x2b43f282a50ef6 0x72c17d4057801a 0xde40bd81cd15ae 0x9442558535027e) (w 0x162c0b985470a06 0x8a416784210db6 0xd7a048cc3903d6 0x41c2648205004a))))) (q (q (q (q (w 0x2443e0817d0466 0x180c3bd87ed0476 0x1fac3f287cf054a 0x9b438285710bb2) (w 0x3441bb80db01b2 0x4ac02b88f10e2e 0x960168001001a 0x27644be83eb14b1)) (q (w 0x24601687ce80af 0x1fb4160835b0a29 0x127c040870f0c06 0x2fc11080510eb2) (w 0x17643fa823d0fde 0x44437886a309ce 0x94068803f0d9e 0x1f94048800d0002))) (q (q (w 0xd3c06c864c8103 0x116c02887590676 0x1a8c3fa823d0fde 0x1f943e781110de2) (w 0x94068808106ee 0x1460168001001a 0x51a000c2e50001 0x2063f387f3189a)) (q (w 0x24626a86190bd1 0x115422b8401006d 0x2b606381c4806f 0x1d12057c00f0f9e) (w 0x83c29740c784b6 0x346025800f09ca 0x2be057812b05d9 0x5c43418a3d1295)))) (q (q (q (w 0x3ae3f784d70ef6 0xf7430b8b511455 0x3d61e6841e81e7 0x1f54269801f1921) (w 0x89c30c849908b6 0x40617f87e6803f 0x10aa081c33d0089 0x2bc3d5410788b6)) (q (w 0x1fd208dc05b021b 0xd7208fc7e9029a 0x2f3a05bc7e9016e 0x14bc4eb412180ce) (w 0x124c3c987ef173e 0x75c19a84b50782 0xb4c3f3803300de 0x19c00488e90126))) (q (q (w 0x1dec3fa81210276 0x1ac01f88ad001e 0xb9430184e50006 0x24e08d810d0bfa) (w 0x7d2069c5b301a5 0x25d4004412187ea 0x10434e80670032 0x7d2092c26d0e0a)) (q (w 0x1f9c4f083f506de 0x34c3f98541024a 0x5f403087ef08b6 0x1fac1e083d50c32) (w 0x1fa43bd82710fea 0x14b43e0803f115a 0x93c29e8a1e81a7 0xf041ea836d0fde))))))) (q (q (q (w 0x3c3bd8271016e 0x12d403780948257 0x2563c1882907aa 0x17ec035812b01a5) (w 0x34e08d8093021a 0xf04095c7d50111 0x1fcc08b87ef073a 0x12c1c941178fd6)) (q (w 0x25342758323022e 0x3c11d873f0fd6 0x1f0413687050cb2 0x64c5e241178082) (w 0xca416f87e700ce 0x139c3f483ad0562 0x116c0f682d2825b 0x1fb42728117025a))) (q (w 0x2c9c1df411780d6 0x1fac4a685030646 0x2da096c23b0e7e 0xf543f7812d0a5e) (w 0x1dec08b82710782 0x1ac3e080d309ca 0x46c1368705001e 0x69c10d0126))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7600923312173315522591),(1,14698537099),(2,7600882812768327278739),(5,76171514199764863985311859),(6,16644571167),(7,1581239),(8,15975173128199684227103),(9,8523364149785433333874),(10,5111783787106089062127956420378739),(11,136903090692231),(12,59489240974911546821687636308655530022),(13,1053939081573400711),(14,14497276039),(15,58490920457152118092065494958875566112),(16,1761313),(18,72845381555094130847383583),(19,1139547611097399374),(20,9298086840444423692320),(21,118211527385238),(22,7600923350106466680863),(23,76473745654668520271782003),(25,1135043453257449527),(27,8523382169133892862102),(28,126456119214201),(29,127007485534297),(30,9298086840444423700512),(31,428),(32,432),(33,1032479775976032704315389599826),(34,103371644061222677013782550),(35,7708187196958503680857185354154016),(36,544757697918018742220393545885),(37,139104932995265),(40,7600923312723071336479),(43,61481845719324408449308839558192717922),(44,10671497262),(46,13892722734),(47,5111783787106089066645849631752307),(52,13892640814),(54,15975677540703798558751),(55,193519885615136),(57,9298244509318174482601),(58,1585314902892085265),(59,120408268595355),(60,14361952288),(61,1135039062124118048),(63,16643530809),(64,136353804083255),(65,68725584298016),(66,76170369934100116868956182),(67,626472924402976964624937893966),(68,5906235424),(69,626472924403044522468578951283),(70,616566985868164851538708660368),(71,34457559077345613054541851),(72,106394327545140724812677152),(73,8080606255521259249696),(74,871582331729462251861163327520),(76,9187564022332505981085),(77,136354878382214),(78,9187564045425672986799),(79,9187514493733734596722),(82,118761685672083),(83,623996741244355986448028876832),(84,132505044328562),(85,1121496924274630771),(86,3691249695),(87,1581087),(88,225331988959514929963320098822),(89,66497856869814173953056908),(90,8707921675160735064239),(91,9298276032865426333728),(92,1085495066498539680),(93,9187564043225642967215),(94,12886179873),(95,16107814993),(97,100615985537169),(98,1121514516997644435),(99,36272091640008665385730109),(100,132505111232683),(101,968361891486474387),(102,69822255308818908292628595),(104,75264524655623514420158579),(105,7637821329212485066784),(107,69823804979456082200281203),(108,75264118759691102709203144),(109,9298280541962410467443),(115,9298239945235810082848),(117,911224825362892115296238821423),(118,8633945517992921366688),(119,72846414577299400697307293),(120,309521281802300121991927529504),(121,72846414689906435355443345),(122,63140865398124028405534711678618968136),(123,69521167655619618109808774),(125,9150666051479267893455),(126,8486326530504804843567),(127,8043748798918967836787),(128,14362042399),(129,8486484171882576404502),(130,27505977274559026069602336),(131,14832836640),(133,986376289995956359),(134,1581214),(135,72543482204676532011409472),(136,413),(137,9187564043223428407471),(138,109412029908202684592807978),(141,13893116049),(142,35738154885152),(143,138555109883936),(144,563013181447528522),(146,41376602901656680012495394424941371430),(148,563016481593032759),(149,16643653664),(150,487326225001291244468896443625658120593455),(152,157232310509594),(155,1058472369222705325),(160,69823103579789032274984992),(162,126456052457519),(168,118208171581585),(170,139104395567159),(171,508942495175147551),(173,508957339790278673),(177,75264524642104469267742834),(178,100617193595030),(184,166029477404710),(188,139104396050625),(191,1121528811319795872),(192,8892375584756506886304),(194,1121523315976298665),(195,76170370235879774339989534),(197,1121528813869965393),(200,824241204241522734),(202,1135026966689980494),(204,76171514199764861501964403),(206,9187514494833447780466),(214,9335174029561080242357),(215,1044962120432017454),(216,487304290122605574295806762269036482232358),(221,1396146674501730326),(222,1441187618913452064),(224,1396146674501828646),(225,138551351279677),(226,2147737622),(227,1085495067438088337),(233,827009236169475100496634708047),(234,7084346957107501006992),(235,6174736416),(236,968387731620257906),(239,62129386946608),(240,1121528813870252205),(241,32039633637626512138633226),(242,1612398074985766950),(244,2072666),(246,127008090284239),(247,11142297321521979711530),(248,5906227217),(249,1121528813870309583),(250,68725584314442),(254,12618117938602933084182),(262,12987624838255245746208),(270,1121528812326428718),(273,1540294300586926135),(274,68725584363552),(277,871547569503648999651615768608),(279,968390482211733654),(280,1121502421430042769),(285,128658296430691),(286,131955220480032),(290,931027632500442595834974445600),(291,8892371076209278574706),(292,100617327632498),(294,35738154893344),(295,75264524642109965081100456),(298,9187514494833447551090),(300,508942495779119121),(302,123617277286585553232658464),(303,9187564043225575891120),(304,62128581705807),(305,986407080079843475),(307,1085496714558021798),(308,132503030603822),(310,420),(312,138553095487520),(314,416),(315,4126125166683064173642484422395012804478689324),(319,616566985867709920896671514656),(320,4243215057748501389391),(321,1121528814205984817),(324,76171182054740908302852128),(326,1085495068377948360),(327,9187564043225575850098),(329,1139543210769096880),(336,8892123343588780605472),(339,9187564045424129376432),(342,9150666037725439205408),(343,1085473624679514269),(344,119857237131296),(346,106394622792125093753053216),(347,2535563671250949122188586854711323),(351,41875732783973988881666786822137716850),(352,563012083009781840),(360,517972787932479526),(361,1753177),(362,4575067278447493840924),(363,9187564045424129581225),(364,63779392733266),(365,6174670880),(368,139100905865373),(370,1794162),(374,1294369),(376,10671448110),(377,130872972157190267312922656),(378,7121253952754461941899),(379,69521019978094682364231795),(380,76171477306255821751156881),(381,35738154827808),(382,136355549659168),(384,481935193277063238),(385,1179681),(386,103915929821352),(394,132503030833198),(395,563013732679901276),(396,220457719136328),(397,15054128499943426088992),(402,297137346941367964621597106216),(403,9187564043225038971025),(404,34760380859587575962779680),(405,8043708243432174190624),(407,66527433523256),(409,1504264404861640783),(410,68725382578205),(411,1121528813869211697),(417,1121528812863619241),(418,1040449725315407986),(419,138554170359923),(420,12886196257),(428,116010826260627),(432,62128313196576),(433,12886081569),(434,824246153520488582),(435,539785382701146982605474373711),(436,1121523862846480534),(437,1020100375583138360922542243872),(438,9298280536463375671411),(445,1585333594590093344),(446,1116979573369020446),(447,75264524655623513480536238),(452,517964540790104090),(453,616564870211051010642616639692),(454,35737886392352),(455,1630361895557537869),(460,626472924402994984522079641788),(463,463919145969901590),(465,1121528813870227632),(467,166038134448166),(468,1360219033223684134),(469,193528072953888),(472,131955758317600),(474,183623811194950),(478,66499000721098271890817174),(493,8560329705974331482318),(496,1121528812863414441),(498,623997044324473768516387455091),(499,117112015798416),(500,68724845707293),(502,8486488680436113793171),(503,1080969467443666976),(504,4243233078744349106255),(505,1117024664419754118),(508,119861196939379),(509,75264524664630714949877934),(510,916177787583101432530488442964),(513,118211795902578),(515,117112149532786),(520,75264524655616365983866994),(521,238046415151126),(524,571993284664942018605995933830),(530,8560329705972183736494),(532,9298154428528460398742),(534,69521130482871455388450832),(536,9187564043225508806832),(538,968374536943755379),(541,1581110),(545,1504261105521393743),(548,1288149350664634399),(549,292759816450072593),(550,9187582049927437025394),(551,9187523502031762809013),(572,950360137830416499),(576,508942495779250208),(578,1135039063197859888),(579,3948067150369521066031),(580,1558296054712582170),(581,563016479982411856),(582,12987070839973459787793),(590,70730646652354481600380956),(595,74962256289208513494114419),(596,55010736888360003801841696),(597,517973337956999210),(598,1053968764359983142),(600,69823509831548701609443443),(601,1121515067424448672),(604,11806208971939372072977),(607,14026506272),(608,136350045773854),(609,11806208971389213605905),(610,34760565381070958293868591),(611,97311141625888),(614,193520221225040),(616,193520221224992),(617,193520221159456),(621,28790153247),(625,1585386374235381792),(626,15705333875),(631,7084337941660902310038),(636,103916131229846),(643,1657386792527913033),(648,972895727683526770),(653,69519986919880963575038067),(655,16443531378),(660,972895730904850567),(663,623997044324487282064853745838),(672,9298280541962477576307),(682,56628540211247),(691,292764765259038737),(693,569518312461471699435135221875),(705,1711436585663037532),(719,1499200),(721,136905641074802),(722,69520023853918002194219123),(723,2398328957551801262102),(725,544971292731113504),(726,79169199677487),(733,9298280537014675341427),(739,1139547610493157490),(747,136352328237113),(770,828762947421626482),(775,76171514199764863985320051),(776,1040432129907941491),(777,1135044009322422387),(779,1085497266461343889),(780,1585335794418778144),(788,1585329197415661585),(789,9187460451637516640371),(792,824250001341431923),(794,8486470661088258408595),(798,563016481592803357),(802,75264635318065312367788238),(811,7708226831593123118503808989888592),(812,3547439),(821,8486326528305781686387),(823,9664340047),(826,3514655),(827,3547423),(844,7707625169460437423097580949741640),(846,3547447),(851,2072690),(854,3547457),(855,218258695880776),(856,106394770402113085169074208),(858,222656742391880),(868,1925244),(869,3394610785512663367712),(871,3514703),(875,3187027),(877,1121528812594897041),(879,76171514199764863649734771),(882,3514711),(885,1139547610493419634),(886,3514715),(887,1121515067424546930),(898,3449191),(900,1121523863517569138),(901,1121528813870399654),(907,3416427),(915,9187460449436949430387),(925,3449203),(927,108207494967663784778072111),(935,193528072994848),(936,1693422187489157175),(940,1585329197416046624),(955,8486322025807343861928),(973,138553096110173),(977,4362526768),(989,14631010397),(1002,2031705),(1005,14362591255),(1008,129204831092790),(1022,8486466158589753491595),(1029,13577366650333239451665),(1048,1121528812863496361),(1059,9187564032779745763501),(1065,9187523502581048852648),(1066,136355548889177),(1071,972895731307700371),(1078,8855486620552029077654),(1083,9187564045425672847533),(1087,1049465171377447046),(1091,508955141706661920),(1101,132506722082992),(1102,8892366588004559020166),(1103,9334975834338937225364),(1105,1121528814205984944),(1106,1044962122311065775),(1107,9335174030110903435433),(1108,76473745654651475627057297),(1110,3514721),(1112,86322065752154),(1115,4206091864026900660247),(1116,87421711769734),(1120,8486326528306452881555),(1121,3449175),(1134,213310893555784),(1137,113810124980358),(1138,864778549428076608),(1140,986406526632845459),(1144,27918860446),(1159,28724166703),(1162,869293695404581009),(1179,13892837392),(1180,5234737168),(1184,1630414672786972770),(1188,132505379938511),(1190,13208332681418425950255),(1193,188022327394359),(1199,8486470663288824971398),(1207,136352328261805),(1217,106115020226720),(1239,1121528813870252208),(1246,1040449725517127830),(1251,828762948831068275),(1259,8486488679886492393677),(1264,8486466158589753508040),(1269,8486331036855090659496),(1277,1121523315976364201),(1280,1121530463808970968),(1295,1121528814205984976),(1297,87971601760395),(1320,136902151184556),(1329,13577366650333239771215),(1333,136903694131257),(1340,139103053611165),(1357,1630361895557636173),(1358,198465338834984),(1362,9335137988668561154249),(1365,1085495067505197165),(1370,1040450275608092807),(1373,8560329705972183711912),(1376,1121523315238314134),(1377,9187564032779745624237),(1378,136903762043084),(1380,1585335794150318160),(1384,1139547610493149365),(1400,14564376781),(1402,544757697290793402271590924428),(1408,8486479672687237652682),(1411,9335174029561080512725),(1412,921139219441970303187357958226),(1429,1058460275534569670),(1430,76171514199766512648708300),(1458,9335174027361385939125),(1460,1121528813870399686),(1478,1053939081573400742),(1480,9298280541963685331113),(1501,8523413684433464967302),(1510,183626025787466),(1513,1062978720112394410),(1538,131955220938833),(1540,11745353874),(1542,1925234),(1547,1277985),(1557,69520060742900351029821599),(1560,132503232192657),(1569,1135026963468754974),(1580,16644751449),(1598,1121523863517569184),(1599,13208386729564038815782),(1617,9298194954321929101383),(1625,824246703410618515),(1637,129203220201502),(1640,1121530463808970936),(1642,13892968594),(1664,8523364137141049614495),(1665,136901614297260),(1671,963229180482502800010052812884),(1675,1121502422235340957),(1683,9335174032310597722319),(1692,7261399777570449922909246547361830),(1696,1135043460169924701),(1699,1035907085978181711),(1703,1121528813870096557),(1707,1121528812259319953),(1715,995410430440046736),(1718,1121528813870317752),(1720,4612104892779514535976),(1756,1121502421430018193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398858 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x45e3f4820d0fe9 0x1a9a097c0d31819 0x138c092413381a6 0x5f403087e90fea) (w 0x1862092c03f115a 0x4d63f487f505a6 0x1f0408f87eb024a 0x47e01f88ad00d6)) (q (w 0x24c0868133016e 0x1fd424687ee824b 0x25209fc7e90ef6 0x1f9c01f88ad0512) (w 0x5fc28c8180812b 0x1ac1a2809506fe 0x4bc099811f024a 0x46c049810d01a6))) (q (q (w 0x72049c00f0f9e 0x42c02a803d08b6 0x34e62c8360812b 0x4dc1138a510625) (w 0x38407b813a8217 0x2207bc3f90012 0x1ea065c79b0196 0x24c301807b8bf6)) (q (w 0x14b408580a6823f 0x6ea085c5fb0ae2 0x5f41b5845b14d6 0x1fac1e28499044a) (w 0x4443f282710fea 0x30405380410d3a 0x1f0407b87e91446 0x17ec2b8852d0216)))) (q (q (q (w 0x35405840f7821a 0xf1411281f501ba 0x1f9413887f5008a 0x1161fa803f0dca) (w 0x17ec07b87e70fd2 0x2c60498603023e 0x39a03bc0770275 0x6546a084610122)) (q (w 0x14b40534091856a 0x180c04985fb0ae2 0x31f40b940a7823e 0x2e60bf85190172) (w 0x29e058811f014e 0x2c22058c09305f9 0x17c41f585030582 0xff206ac5d90c8a))) (q (q (w 0x3542d882d903a6 0x237418c86d70e86 0x107454d8057069e 0x8f405f875908b6) (w 0x22b436787ef0476 0x1c5c136873b007e 0x2c43f2843d04ea 0x15e04980a70fda)) (q (w 0x1b3c3f583330fdd 0x15c3f387e5007e 0x3ac3e040578126 0x23a40048c09009e) (w 0x2c422187e88163 0x196401f86cf156a 0x1f9408887290082 0x8f405f845b0762))))) (q (q (q (q (w 0x24c3f680af0f56 0x3b202bc057014e 0x23a460440b1844e 0x2a6c68788dc81ab) (w 0x22416d841d0bb6 0x9d438b826d0e76 0x14d411b8aaa81bb 0xf041e483af0ef6)) (q (w 0x1cfc4a6850301ba 0x3c23f80d50f82 0x9d438b826d0e0a 0x22b41bd823b0fd6) (w 0xc4a06ac43d007e 0x37600782271856 0x4ac1e081450b19 0x3743e0873f0a06))) (q (q (w 0x45429a81b50a8e 0x3c06a87e906ea 0x1c5c13687050fda 0x1fac3f2810d04ea) (w 0x1fa206ac7f30476 0xa043e080c100ee 0x1f9c62c84c503fa 0x1f943f587f301aa)) (q (w 0x43401f86e50fda 0x260c182831080ef 0x1dea06ac22701ba 0x13c22d80dd83e2) (w 0x23a406c80090b76 0xfc204ac7e5012a 0x36c04a87e90932 0x131439f87e70a06)))) (q (q (q (w 0x3c3f287eb0fea 0x3543e0804b0e0a 0x1dc0bf826d021a 0x18f43fa40778fda) (w 0xc440aa8793058a 0x25611380b101de 0x19ba058c0b90101 0xc8c4c18301046e)) (q (w 0xfe428e8bbb02e6 0x2c42fe81790fd2 0x1fd2058c00f02aa 0x1fcc04a80b10ea2) (w 0x43427287ed0fca 0x4443a580770172 0x15e02b80a70126 0x15c17240778d4e))) (q (q (w 0x29e0a886b0812b 0xfc45687590f36 0x20a442a82248163 0x1f9c3f280b1108a) (w 0xfc3d588ad0122 0x740654091815e 0xb6c22d84b305ea 0x345c0a88c050112)) (q (w 0x1e6c05f82da803b 0x301411889148163 0x345c00e87e700de 0x43401f88ad0162) (w 0x1dc04980950122 0x1de3ea82b0803b 0x22b405382f90d61 0x45a048c10d007e)))))) (q (q (q (q (q (w 0x244053c03f115a 0x345c04c40918d4e 0x67442381728133 0x116c1e086ef02c6) (w 0x1e6c0bf81d705b6 0x22b409a40998132 0x254048803f0132 0x24c00e86a7021a)) (q (w 0xca00ec43b00ae 0x1ac3e040338faa 0x1eec314877a80af 0xfc45685fd0fde) (w 0x74086815f02c2 0x1e4c1ea83e880d7 0x1ac3f787f50ef6 0x74086815f02c2))) (q (q (w 0x24618e85ba80d7 0x24e3de84c10251 0x17d418482bb054d 0x61c02383c10b62) (w 0x116c23486031886 0x22b43df852d0ae2 0x2bc088875b007e 0x8946654047801e)) (q (w 0x1efc0498047015e 0x2bc00e806b0bf6 0x180c3cd4047981a 0x24e01f88ad09a2) (w 0x2562fd80331819 0x140c22b817d03c9 0x7c2f880e10f82 0x1fa403085b10012)))) (q (q (q (w 0x128c30186990a52 0x1fac1f4846d08d2 0x15c43fa879305a6 0x1d6c01f88ad0a5a) (w 0x116c13687050222 0x11c0af806b0126 0x7e04a85fb003a 0xf422d813908ad)) (q (w 0xd2c00e815f02c2 0x36c023860307f2 0x7c2fd806b012a 0xf401487e6807b) (w 0x11c0af8161003e 0x7e60685fb003a 0x1e6c29e84bf143d 0x2741b686031576))) (q (q (w 0x30342fd80950a32 0x3c023815f003e 0x1da00fc06b003a 0x57c035804b0bfa) (w 0x15a01ec01d021a 0x1e4c1f483c1025a 0x9b4382800f0fea 0x74086815f00d6)) (q (w 0xcd2023c01f007a 0x24e3fa87930faa 0xf400e810d02be 0x2b0c12582548133) (w 0xb4c0b98511045a 0x116c41886ef001e 0x1e6c0eb82db0782 0x1ac023809905ca))))) (q (q (q (q (w 0xf400e810d02be 0x1f943ea81f0808f 0x1ac025809d8ef6 0x11c00e810d02c2) (w 0x1f941e483e88097 0x2be3fa877b0f26 0x4340b0815f0096 0xb6a023c01d008e)) (q (w 0x1c243cd81730316 0x264068851905ca 0x11c035803d00e6 0x74086815f003e) (w 0x57c0b0803d015e 0xe2200ec01d021a 0x121c3f6401f81f2 0x11e0c787c0807b))) (q (q (w 0x1c2025c0650f81 0x7ac11c406583d6 0x1c60c687c080d7 0x1f0204cc1fb0f81) (w 0x7ac28d406380c6 0x2c60f5866a815f 0x1f02065cc090f81 0x22943e040d199aa)) (q (w 0x36668087c081ab 0x27aa00dc01b0f81 0x7ac12740e183d6 0x3ae0f585a481cf) (w 0xbda05ac0b50f81 0x7ac46040ed83d6 0x3de0f5841881df 0x1f02085c1eb0a5d)))) (q (q (q (w 0x6143e0411589de 0x47e0f581d4822f 0x1f02092c1eb0c69 0x7ac1fd41298eee) (w 0x4b60f584248257 0x1f02097c2470f81 0x2ec3e0413384ce 0x4d65c687c08177)) (q (w 0x1f02002c1eb0009 0x44c3e0405f80be 0x4de19387c08227 0x1f0209cc4a70f81) (w 0x3343e040ab8156 0x4e00987c0819b 0x1f9a0a1c4350f81 0xcb44a941458042))) (q (q (w 0x46c18141478fca 0x7c09d4149803a 0x40c3fa80c10932 0x180c0a48c0d0fd2) (w 0x740a2813d0bf6 0x51c3f5401f821a 0x43402b803f0dca 0x1a9a081c01d028a)) (q (w 0x51e00e80210102 0x46c3f2803d0fd5 0x740a2801f0206 0xc0a00fc01d0606) (w 0xf600e810d00b2 0x1fa2040c0210101 0x230c60686030446 0x40e00e814504da))))))) (q (q (q (q (q (q (w 0x20617280810039 0x2fc08dc05b0605 0x8dc181414b803a 0x1cc15781731306) (w 0x7c086813d0296 0x40c0a387f50916 0x2043f4801d028a 0x1ce00e8c170fe6)) (q (w 0xed410383910649 0x298c5e68ac90cae 0x1fbc3f280bf090a 0x2e42ec87ed0fea) (w 0x1ca4378813d003e 0xfc36781110eb6 0xf4081814500e6 0xf62fe8149003a))) (q (q (w 0x345c1818db91229 0x20600e8073021a 0x1f943dd82d304c1 0x7c05c80210fde) (w 0xf400e8073027a 0x3c3e781490102 0x3c00687aa801f 0x7e00787e2803b)) (q (w 0x24e2010c0570039 0xeb4007800d0ace 0xf600f829d0042 0x1dec197815118b1) (w 0xc6c12e82150a1a 0x44412686f10386 0x1fac3fa87e50b56 0x17ec00e829d001e)))) (q (q (q (w 0x7a01ec03d003e 0x1fcc01e807382b2 0x2b145838320807b 0x15543f540818c56) (w 0x86c02c877a8173 0x2e2081c29b071a 0x3c3f187ef0416 0x43602e877a8173)) (q (w 0xa6c00787e304b2 0x3c3f187ab00a2 0x1f8c3f781030fde 0x303403980b9001e) (w 0x2b605687aa8173 0x101427885030b75 0x115c22a80090646 0x10434e85290032))) (q (q (w 0xada00cc26d0e0a 0x1f9c1fa838908ba 0xd5c22d80610032 0x1fa41388499044a) (w 0x1fd402b860302fa 0x17ec1d6852d0fd6 0x6660680ad007a 0xf641c080b50b11)) (q (w 0x104c37e403d8aba 0xb4c0678084815b 0x4843f440858fce 0x46c17640b58fea) (w 0x1eaa00cc019019f 0x2e400787e3004a 0x70c08e40258032 0xf243f3877b02a2))))) (q (q (q (q (w 0x1f943f48271008a 0x9400f8603001e 0x303403985fb0032 0x1f8c02887aa8033) (w 0x3c1a48025801e 0x1462fd8084808b 0x1dec24c829b02b5 0x1f8c3f787f50fd2)) (q (w 0x17430185fb001e 0x2e4039807a8173 0xa6c24040b98c06 0x46e00787e30fde) (w 0x1ee03d80cf819e 0x1c440b881770a29 0x77c1b8845f0d6a 0x82c24c8ac9099a))) (q (q (w 0x1fa43f280bf016a 0x5143f187ef0fea 0x104378865900f6 0x3c05c80cf0222) (w 0x2542ec801909ce 0x14203dc6030bf6 0x25403d81f30c06 0x4dc1b180518032)) (q (w 0x25403d8019001e 0x49c03e81228173 0x280402f89af0872 0x2c56283210176) (w 0x116c254400b81b6 0xc7c1d185bb0402 0x70c16285190016 0x2e007849904fe)))) (q (q (q (w 0x26ba022c0b90089 0x8941e0845b0176 0x17e3f487f504e2 0x70c005804b1171) (w 0x1f8c3fa849904fe 0x1fa40228085001e 0x1ec30185fb04e6 0x2e05c8019012a)) (q (w 0x1161a4805906c5 0x214a005c00f0016 0x8941e0845b0686 0x12e28c87fb0106) (w 0x9fc16482cd0209 0x12c3f487e50932 0x9cc00780510d92 0x1ec30180950032))) (q (q (w 0x2e60680730016 0x663fa880b0219 0x4fa025c4db007d 0x12c3d5405180ba) (w 0x1fbc00787e30206 0x12e039811b00e6 0x16ac10087d50541 0x175c3f9804b003e)) (q (w 0x1cc03dc00f04e6 0x21611f82d480fb 0x5d40cb81c10336 0x8040e881350036) (w 0x2c139824d071a 0x3c3f181550c0e 0x1a9c020869d0096 0x46400787e30536)))))) (q (q (q (q (q (w 0x97c4a987e6812b 0x80437281730646 0x1e8c01f811709f6 0x25428c86a709ca) (w 0x1f8c03e81550016 0x145a04ac04b001e 0x31fc0cd8355153a 0x6c0ba8197095a)) (q (w 0xb2c1638201026a 0x5542b8824d071a 0x3c3f187ed0bb2 0x1a9c13687050fd6) (w 0x9cc025807d0016 0x1e4c00787e30536 0x173c500401b812a 0xac408b845b02e6))) (q (q (w 0x6c35385fd09ca 0x12c0aa800b012a 0x814042401b80fa 0x9341c681c103a2) (w 0x7ba042c0410d3a 0x6c204ac1b70406 0x9341c68085058e 0x12c2b8823b04ee)) (q (w 0x1c140be85d90c0e 0x196404a826d0e76 0x1f8c3f5807d0082 0x1a9c00587ed001e) (w 0x6a45628430810b 0x39c0968563114e 0x2e628c84fd0256 0x2ee04483370719)))) (q (q (q (w 0x1bac2e3845b052a 0x21428c80b909ca 0x9cc00787e30036 0x1cc03e804b0016) (w 0x1622019c0330037 0x12ac2a3860d0e9e 0x8045c88129036a 0x1bc435181bd071a)) (q (w 0x1fac3fa829b0222 0x9cc00787ed0fc6 0x12c019800b0036 0xe3416481b0810b) (w 0x1c1408886a3037a 0xa6469c40b984da 0x5f404a80b9052e 0x1f8c11d87eb0fea))) (q (q (w 0x12c2b8800f0fda 0x9b438280410cb2 0x1764042800b0036 0x2b0a019c0730066) (w 0x3240944085862a 0x8043d140b9843a 0x1fa404183c10172 0xcc139807b05ca)) (q (w 0x6c3fa800f0fc6 0x81445b407b8096 0xe340e081bb0592 0x1a7408886a3037a) (w 0x5f404a829b0082 0x1f8c3f587f500f6 0x1964019800f0fda 0xce005801b0082))))) (q (q (q (q (w 0x1ee4a489d71659 0xf6a019c0730065 0xe8c01b84910772 0x1b7c30788b1135e) (w 0x116c0e182010182 0x2ec126838d0376 0x146427d801f001e 0x5d400d80410d3a)) (q (w 0x12c00584e50e16 0xde23f807d0066 0xbec3bd83d31ae1 0x804134808903ae) (w 0xa646b6819908b6 0x1fd402f8037052a 0x1c2c023801f0036 0x1f4025800b09ca))) (q (q (w 0x35c201bc0730066 0x151c2c1845f0986 0x228c2d887e70ef6 0x804500828f057e) (w 0x2ec126838d08b6 0xcc0258273001e 0x1d6c351801f00fa 0x6c3fa800b0222)) (q (w 0xdc00f829b008f 0x334201bc01f02b2 0x139402382950a3e 0x6c02580370216) (w 0x2c03e82730066 0x6e3e7800b80e6 0xce00d806907e5 0x1ef43d6837d0281)))) (q (q (q (w 0xcc007800d0f72 0x17ec028400d80ae 0xce30181110de2 0x59c1718a790091) (w 0x20418f805d0892 0x5cc2fe800f0c56 0x3400d81ad0156 0x10433b81e90202)) (q (w 0x643f740378f56 0x1ca400787ed0fc6 0x41c1de40198222 0x62023c40b04c6) (w 0x6602b80370066 0x20c112850701e9 0x1fd43f485490932 0x1ca43f687ef0fd6))) (q (q (w 0xb9401bc1110eb6 0x6435385d90066 0x11e44de4019801a 0x86c2d380c10fb6) (w 0xa543f787ab0ef6 0x5c02e8063019a 0x6400d80710b3e 0x31a019c057001a)) (q (w 0xc5c1ab83cd08ba 0x1264041822501e2 0x1fb43f787f50fd2 0x4c3f3859f0bb2) (w 0xcc3538c0d05ca 0x3600c801b001a 0x36006800f0089 0x4e00780570691)))))))) (q (q (q (q (q (q (q (w 0x663d587db0389 0xce1b782d30d95 0x36c562885f0641 0x134c3ed80ac808b) (w 0xca024c7ab0782 0x1fd430187e90932 0x15044f040338bf6 0xfd402480331602)) (q (w 0x18c00480450fce 0x5c3f487f50932 0x74301803d0bf6 0xe62019c01b001a) (w 0xac41c582e114f2 0x2ac01980890782 0x3c0438aa508b6 0x6c00e85fd075a))) (q (q (w 0x11400c403d801a 0x21406281728033 0x6418f83d900f6 0xf41a380ab01a2) (w 0x6c006801d0066 0x101c04f401980ae 0x21410e81728067 0x104412480331292)) (q (w 0x18c0048c0d05ca 0x3400c801d002e 0x21da00cc0570036 0x1c2c0b984e5062a) (w 0x3401081130156 0xce00d801900e2 0x340c0d783bb03c1 0xcc09780210a32)))) (q (q (q (w 0x4c006801b0032 0x37c12480fc801b 0x3c03f83ee8027 0x6a00cc00d003e) (w 0x8600e80670136 0x180c3eb82250fc1 0x2c3ef80210076 0x13427c80b28067)) (q (w 0x10a40b4896f0586 0x25240c4813b1656 0x12c423c83590146 0x26f4213806100b6) (w 0x3c1a081ed01d2 0x180c00e80210bf6 0x6430185fb014e 0xbca00ccc0d0066))) (q (q (w 0xce06f805b0b5a 0x3400f80410012 0x6c00e80210c22 0xca43f4403d8006) (w 0x139c1d680fb0fce 0xec01e801909ca 0x1ab400f82450042 0x1d2c04483c10082)) (q (w 0x1fcc010803b0222 0x2da01dc2e50033 0xec00c80210d4e 0x8606180bc8033) (w 0x19c05e8cb311c5 0x6401dc7cf027a 0x66005800f003a 0x1f8c3f781570f55))))) (q (q (q (q (w 0x3c1a4800d001e 0x17643538036803b 0x29407e40378032 0x2d201ec01701c6) (w 0xf43f389e106de 0x1dec2a080530012 0x89422583c108b6 0x1f8c3f487f50106)) (q (w 0x180c00d8017001e 0x6400e85fb001a 0x158c5b28172807b 0xac41c588a905c2) (w 0x1dec6ab85fd154a 0x75c22583c10926 0x3401e87e30112 0x74007808708b6))) (q (q (w 0x2782024c3ad0032 0x11c29185471282 0x80407c81c70c2e 0x71400881310182) (w 0x24225877b07ba 0x5c3f687e30476 0x104001801d0036 0x19d400788f10e2e)) (q (w 0x3401e8019007e 0x105c2dc80428023 0xe3c1eb86d30d5e 0x20c112849906ae) (w 0x8ec3fa87e90896 0x1c5c00683ad0fda 0x742b8800f11e2 0x12401e8011003e)))) (q (q (q (w 0x353c69386228023 0xf60b9856503c2 0x112c3bd806d038d 0x3400787e30082) (w 0x64023c5190087 0x3034008c01d0022 0x100c14284548093 0x168c43f85f504aa)) (q (w 0x5cc61886db01e6 0x894292877b08b6 0x104400b80430896 0x1fa43fa800f0fc6) (w 0x7400686a705ca 0x12400880190036 0x1eac00c801d008e 0x16c09f401185da))) (q (q (w 0x7600886030bf6 0x6b44e381750751 0x3400c80410cb2 0x1fd440589368087) (w 0x1ca400e87ed0086 0xa5401f8111115a 0x1f3c3f187ef07de 0x34008800b001e)) (q (w 0x22021cc0d003b 0x6400b80370006 0x1814021801b003a 0x7c3f78481052a) (w 0x7400d800d0022 0x1f9c2318328803b 0xeb400788e4806f 0x3a44de40438022)))))) (q (q (q (q (q (w 0x120414a8727006e 0x139c008800d075a 0x17f435387ef0032 0x10c00e801b03d2) (w 0xc027813e803b 0x22b400b80090022 0x6c00e8019007e 0x37c1798040803b)) (q (w 0x6c006801f0416 0x76008801d0fde 0xde22f845d03c5 0xb5c2c4811f17a5) (w 0x1141c0855d07b2 0x7cc07480af00b6 0x17ec00b800d001e 0x10e00c8011181a))) (q (q (w 0x8940418031006d 0x1fa405a84990712 0x180c29683ad0fea 0x303402187e70bf6) (w 0x1aa018c01d0036 0xa4c0b4889f02ca 0x16c07780970142 0x2bc07e80ed045e)) (q (w 0x3400780e908e6 0x641d68027002e 0xe2a01bc0110d4e 0xdc04483c115e2) (w 0xeb4013845b0062 0x7400c801b0bfa 0x2b44146803c806f 0x139401b851913f6)))) (q (q (q (w 0x9c35385fd154a 0x6400d801d075a 0x5c00440278062 0xc400c83470006) (w 0x10400f80330036 0x9c008801b001a 0x5c0ec88e28007 0x241d587fc8063)) (q (w 0xc05480310fce 0x7400d80170022 0x4c00c803f115a 0x6c00b8011001a) (w 0x3342009c0030032 0x12e414a8d6d089a 0xb4c26886fd0d5a 0x1fa424c805b0ef6))) (q (q (w 0xb94013800d0fea 0x7cc00880030152 0x7c00c801d0026 0xc005803a8007) (w 0x1ea2001c00f0022 0x92000c7d10002 0x3c000400d8006 0x7a000c0030016)) (q (w 0x40078003005a 0xab2000c7ab001a 0x1fbc22d8323110e 0x1c423c845508b2) (w 0x36001813901d2 0x34c00f80030559 0x400f801b001a 0x2441a5400d8fde))))) (q (q (q (q (w 0xc044845b08ae 0x17ec055886d01d2 0x40748143001a 0x221c3f240118036) (w 0x115422c845b0646 0xc008807108f2 0x4600d800101d2 0xc00880591809)) (q (w 0xc05f40118002 0x12b2008c01100f2 0x22422d84570646 0xfb4065401381d2) (w 0x1646028012802f 0x444af847902ea 0x407481430006 0x17bc22a40138036))) (q (q (w 0x1c406c80d501ae 0x6c00080e90026 0x3600884e5001a 0x1ba008c0030fc9) (w 0x1bc40088013878e 0x3600687e70222 0x18c403880170ad5 0x5e001814301d2)) (q (w 0x43a006c00d0fdd 0x3c00d800101d2 0x82c17940198006 0x3a400680410032) (w 0x1f9200cc0010036 0x1f9c48788ad0026 0xc006800f0032 0x30c09f400d8fde)))) (q (q (q (w 0x1d6417286a70f36 0x1bc4000800d0fca 0x1fbc00d80030222 0xc1f68016801b) (w 0x6607281908027 0x3fc2b580230c61 0x7600180e9024a 0x8e00783490019)) (q (w 0x1f3c007802106c5 0x3401180218016 0x13940998172801b 0x35408980710156) (w 0x8e00685190036 0x600783490001 0xe2012c0030139 0x6c01287f300aa))) (q (q (w 0xd9c6a340278002 0x17f41b28092805b 0x9c000801b0c22 0xd9403b4031804a) (w 0xc400d80010c22 0x2c2012c025004e 0xbc4004402781d2 0x30c18140319966)) (q (w 0x94000800b0f9e 0x2c60b80248017 0x6c00c80308017 0x37400840258002) (w 0x8c00987e708c6 0x940ae800b0036 0x17bc44d40138002 0x227401583e308ae))))))) (q (q (q (q (q (w 0x11e40b98099010a 0x257c0628359080a 0x8c00180e9002e 0x3400d80190156) (w 0x4012815d0016 0x1bc01680108057 0x1f9c012815d08c6 0x8c00981110de2)) (q (w 0xac00580010042 0xf9c6b38af48027 0xd40b981e11a9e 0x1464560818906d2) (w 0x2405786310212 0x14006815101d2 0x118c21640258006 0x24027801100ea))) (q (q (w 0x3043f381110de2 0x940018005015e 0xf9c23b85ba8023 0x14f42fd8a1f0c26) (w 0x24027808d09ca 0x3c01280110a32 0x14005800d0042 0x4c00080030036)) (q (w 0x184407280b08013 0x4c00d80050012 0x452002c0010006 0x3a400b895f0146) (w 0x2600c8003001e 0xc23180590655 0x17f402c80288023 0x243f380030022)))) (q (q (q (w 0x4002801b0042 0x3aa004c00b0046 0xf842fa80e104ca 0x116c0eb4011801a) (w 0x7c12682950022 0x17ec301879b0386 0x4940134013801e 0xc00480010036)) (q (w 0x1e5c19a8814802f 0xe7c11588368033 0x8e14a82910182 0x20dc41f8ca305a1) (w 0x1e74196849c804b 0x8c0ba8025066a 0xa54008845b0032 0xbec12682050406))) (q (q (w 0x5c3f385fd0386 0xc08886f1001e 0x2400d8013003e 0xac2008c00b000a) (w 0x14008801d05a6 0x84000801b0012 0xe9c00a40118002 0x5d422780e90cb2)) (q (w 0x1c2c5b483e50082 0xc30185fd09ca 0x4400585190012 0x192009c00d0002) (w 0x3c0b480f7000e 0x131c00a40078006 0x7c003802f0386 0xc00780e906d2))))) (q (q (w 0x6c00686110a32 0x2c00280090022 0x14f414140078002 0x70c1a383e505f6) (w 0xc007801f0116 0x6c0098007001a 0x8400580050022 0x1e17280058002)) (q (w 0x11a423183c3011d 0x7d4376848908da 0xdd424c82250106 0x1fa43f687f5007e) (w 0x8460680030fca 0x400286a7000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h29 h55 h59 h61 h71 h76 h93 h95 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3924 u29 29) u76 76) u93 93)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u48 := (R (R (R Z4056 u29 29) u93 93) u112 112)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have good : Claims4 f s2398858 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4075,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1182,Z2091,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z405,(R Z1366 u59 59),Z2283,Z3495⟩,⟨Z631,Z1632,(R (R Z2646 u119 119) u123 123),Z3784⟩,⟨(R Z941 u17 17),Z1881,Z2898,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,(R u34 Z2134 34),Z3221⟩,⟨(R u65 Z449 65),(R u12 Z1404 12),(R u48 Z2343 48),Z3613⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3813⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2946,Z3957⟩⟩,⟨⟨⟨Z261,Z4162,Z261,Z261⟩,(R (R Z1256 u17 17) u29 29),Z2179,Z3317⟩,⟨Z512,(R Z1444 u76 76),(R u63 Z2396 63),Z3654⟩,⟨(R u48 Z781 48),Z1789,(R u125 Z2743 125),Z3841⟩,⟨Z1059,Z2011,(R Z2989 u50 50),(R (R Z4018 u29 29) u93 93)⟩⟩,⟨⟨(R u71 Z341 71),(R u82 Z1319 82),(R u48 Z2229 48),Z3417⟩,⟨Z551,Z1545,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩,⟨Z811,(R u98 Z1826 98),Z2788,Z3876⟩,⟨(R u82 Z1115 82),Z2056,(R Z3092 u59 59),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4104,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1190,Z2102,Z3195⟩,⟨(R u1 Z420 1),Z1381,(R Z2300 u61 61),Z3539⟩,⟨Z646,Z1649,Z2654,Z3791⟩,⟨Z952,(R Z1901 u97 97),(R (R Z2909 u119 119) u128 128),Z3914⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4129,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1218,(R u98 Z2148 98),(R u63 Z3246 63)⟩,⟨Z459,(R u12 Z1411 12),Z2365,Z3617⟩,⟨Z723,Z1753,(R Z2697 u114 114),Z3826⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),(R u125 Z2956 125),Z3964⟩⟩,⟨⟨⟨Z293,Z4166,Z293,Z293⟩,Z1277,(R Z2196 u59 59),Z3323⟩,⟨(R u12 Z519 12),Z1513,(R u63 Z2402 63),Z3682⟩,⟨(R u48 Z786 48),(R Z1794 u97 97),Z2755,Z3854⟩,⟨Z1076,(R u48 Z2020 48),Z2994,Z4030⟩⟩,⟨⟨(R u71 Z345 71),(R u82 Z1328 82),(R u48 (R u12 Z2236 12) 48),Z3446⟩,⟨Z557,(R u63 Z1560 63),Z2597,Z3735⟩,⟨(R (R Z829 u76 76) u112 112),(R u98 Z1837 98),Z2799,Z3882⟩,⟨Z1126,(R Z2063 u112 112),Z3111,(R (R Z4055 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4111,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1197,(R Z2112 u97 97),(R Z3199 u61 61)⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R Z2324 u111 111),Z3553⟩,⟨Z657,(R (R Z1656 u95 95) u128 128),Z2665,Z3799⟩,⟨Z963,(R u34 Z1910 34),Z2922,Z3940⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1225,(R u98 Z2157 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z484 u2 2),Z1421,(R Z2377 u112 112),Z3632⟩,⟨(R Z748 u7 7),Z1765,Z2710,Z3830⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z2965,Z3970⟩⟩,⟨⟨(R u71 Z329 71),Z1288,Z2211,Z3328⟩,⟨Z524,Z1519,(R u48 Z2458 48),Z3688⟩,⟨(R u48 (R u12 Z790 12) 48),(R u34 Z1800 34),Z2767,Z3861⟩,⟨(R u18 Z1087 18),(R u48 Z2028 48),(R Z3013 u114 114),Z4035⟩⟩,⟨⟨(R u71 Z349 71),Z1337,(R u12 Z2243 12),Z3463⟩,⟨(R Z562 u76 76),(R u63 Z1572 63),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u82 Z910 82),Z1854,Z2859,Z3886⟩,⟨(R (R Z1152 u7 7) u55 55),Z2070,(R (R Z3118 u123 123) u128 128),(R (R Z4062 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1201,(R u34 Z2122 34),(R u125 Z3209 125)⟩,⟨(R u65 Z441 65),Z1399,(R u48 Z2332 48),Z3575⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2678,Z3805⟩,⟨(R Z969 u81 81),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4158,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1229,(R u98 Z2163 98),(R u63 Z3271 63)⟩,⟨(R (R Z506 u66 66) u76 76),Z1429,(R u63 (R u48 Z2388 48) 63),Z3639⟩,⟨(R u71 Z755 71),(R Z1770 u33 33),(R (R Z2724 u55 55) u61 61),Z3835⟩,⟨Z1039,Z1985,Z2971,Z3977⟩⟩,⟨⟨(R u71 Z334 71),(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3339⟩,⟨Z530,Z1539,Z2488,Z3703⟩,⟨(R u48 (R u12 Z796 12) 48),(R u34 Z1811 34),(R Z2779 u50 50),Z3868⟩,⟨(R u82 Z1108 82),Z2040,Z3071,Z4044⟩⟩,⟨⟨(R u71 Z387 71),Z1347,(R (R Z2272 u76 76) u112 112),Z3488⟩,⟨Z618,Z1620,Z2636,Z3762⟩,⟨Z924,Z1868,(R Z2881 u55 55),Z3901⟩,⟨(R u71 Z1158 71),Z2080,(R u127 (R u125 Z3151 125) 127),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1184,Z2093,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z406,Z1369,Z2285,Z3496⟩,⟨Z633,Z1643,Z2647,Z3786⟩,⟨Z948,Z1882,Z2904,Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R u34 Z2137 34),(R Z3229 u128 128)⟩,⟨(R u65 Z450 65),(R u12 Z1406 12),(R u48 Z2345 48),Z3614⟩,⟨Z720,Z1746,Z2690,Z3816⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2947,Z3958⟩⟩,⟨⟨⟨Z277,Z4163,Z277,Z277⟩,(R (R Z1260 u17 17) u29 29),(R Z2191 u59 59),Z3318⟩,⟨(R u12 Z513 12),(R Z1446 u76 76),(R u63 Z2398 63),Z3661⟩,⟨(R u12 Z783 12),Z1790,(R u125 Z2744 125),Z3847⟩,⟨Z1065,(R u48 Z2013 48),(R Z2990 u50 50),Z4019⟩⟩,⟨⟨(R u71 Z342 71),(R u82 Z1322 82),(R u48 (R u12 Z2230 12) 48),Z3432⟩,⟨Z554,Z1546,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3721⟩,⟨Z817,(R u98 Z1827 98),Z2793,Z3878⟩,⟨(R u82 Z1119 82),(R Z2059 u112 112),(R Z3093 u59 59),(R (R Z4050 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4108,Z88,Z88⟩,Z1191,Z2103,Z3196⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3540⟩,⟨Z648,(R Z1653 u95 95),Z2655,Z3792⟩,⟨Z960,(R Z1903 u97 97),(R (R Z2910 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4130,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1222,(R u98 Z2151 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u12 Z460 12),Z1412,Z2374,Z3618⟩,⟨Z724,Z1754,(R Z2699 u114 114),Z3827⟩,⟨(R u82 Z999 82),Z1955,(R u125 Z2957 125),(R (R Z3965 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4167,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1282 u81 81) u93 93),Z2198,Z3324⟩,⟨(R u12 Z520 12),Z1514,(R u48 Z2446 48),Z3683⟩,⟨(R u48 Z787 48),(R Z1795 u97 97),Z2756,Z3858⟩,⟨(R u18 Z1077 18),Z2021,Z2995,Z4032⟩⟩,⟨⟨(R u71 Z346 71),(R u82 Z1329 82),(R u48 Z2240 48),Z3458⟩,⟨Z558,(R u63 Z1562 63),Z2604,Z3738⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R Z2801 u114 114),Z3883⟩,⟨Z1129,Z2064,Z3112,(R (R Z4059 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1198,(R Z2115 u97 97),(R Z3200 u61 61)⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),Z2329,Z3559⟩,⟨Z659,(R (R Z1657 u95 95) u128 128),(R Z2670 u50 50),Z3800⟩,⟨(R Z964 u81 81),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),(R (R Z3945 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1226,(R u98 Z2158 98),(R u63 Z3268 63)⟩,⟨Z491,Z1424,(R Z2378 u112 112),Z3633⟩,⟨(R Z749 u7 7),Z1766,Z2719,Z3831⟩,⟨(R u82 Z1011 82),(R (R Z1982 u7 7) u55 55),Z2966,Z3971⟩⟩,⟨⟨(R u71 Z330 71),(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3333⟩,⟨Z525,Z1520,(R u48 Z2459 48),Z3691⟩,⟨(R u48 Z792 48),(R u34 Z1801 34),Z2768,Z3862⟩,⟨(R u18 Z1094 18),(R u48 Z2029 48),(R Z3015 u114 114),Z4038⟩⟩,⟨⟨(R u71 Z352 71),Z1341,Z2252,Z3464⟩,⟨(R u12 Z588 12),(R u63 Z1573 63),(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,Z2871,Z3896⟩,⟨(R (R Z1153 u7 7) u55 55),Z2074,(R (R Z3119 u123 123) u128 128),(R (R Z4063 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,(R u34 Z2125 34),(R u125 Z3210 125)⟩,⟨(R u65 Z443 65),(R u12 Z1400 12),(R u48 Z2333 48),Z3578⟩,⟨Z694,(R u98 Z1735 98),Z2679,Z3806⟩,⟨Z970,(R u98 Z1936 98),(R u125 Z2943 125),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4159,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1231,Z2166,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R (R Z507 u66 66) u76 76),Z1433,(R u63 (R u48 Z2390 48) 63),Z3641⟩,⟨(R (R Z773 u95 95) u111 111),Z1777,(R (R Z2726 u55 55) u61 61),Z3837⟩,⟨(R (R Z1044 u17 17) u29 29),(R u71 Z1991 71),Z2972,Z3978⟩⟩,⟨⟨(R u71 Z335 71),(R u18 Z1306 18),Z2223,Z3341⟩,⟨Z531,Z1540,Z2499,Z3708⟩,⟨(R u48 Z797 48),(R u34 Z1813 34),Z2781,Z3873⟩,⟨(R u82 Z1109 82),Z2043,Z3085,Z4045⟩⟩,⟨⟨(R u71 Z388 71),Z1353,(R (R Z2274 u76 76) u112 112),Z3489⟩,⟨Z622,Z1629,(R (R Z2641 u119 119) u123 123),Z3763⟩,⟨Z926,Z1872,(R Z2883 u55 55),(R (R Z3902 u29 29) u93 93)⟩,⟨(R u71 Z1161 71),Z2083,(R u127 (R u125 Z3152 125) 127),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,Z2094,(R u125 (R Z3175 u93 93) 125)⟩,⟨(R u1 Z414 1),Z1370,(R Z2297 u61 61),Z3500⟩,⟨(R Z639 u29 29),Z1644,Z2652,Z3787⟩,⟨Z950,Z1893,(R (R Z2906 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4127,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1216,Z2140,(R u63 Z3235 63)⟩,⟨(R u65 Z452 65),Z1407,Z2362,Z3615⟩,⟨Z721,Z1751,Z2691,Z3817⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),Z2948,Z3959⟩⟩,⟨⟨⟨Z281,Z4164,Z281,Z281⟩,Z1264,(R Z2193 u59 59),Z3319⟩,⟨(R u12 Z517 12),Z1500,(R u63 Z2399 63),Z3670⟩,⟨(R u48 (R u12 Z784 12) 48),Z1791,(R Z2749 u119 119),Z3848⟩,⟨(R (R Z1074 u81 81) u93 93),(R u48 Z2016 48),(R Z2991 u50 50),Z4028⟩⟩,⟨⟨(R u71 Z343 71),(R u82 Z1323 82),(R u12 Z2233 12),Z3439⟩,⟨Z555,(R Z1548 u93 93),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3722⟩,⟨(R (R Z825 u76 76) u112 112),(R u98 Z1828 98),Z2794,Z3880⟩,⟨(R u82 Z1120 82),(R Z2061 u112 112),(R Z3094 u59 59),(R (R Z4053 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4109,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1192,Z2106,Z3197⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),(R u125 Z2308 125),Z3542⟩,⟨Z651,(R (R Z1654 u95 95) u128 128),Z2656,Z3793⟩,⟨Z961,Z1905,(R Z2911 u128 128),Z3916⟩⟩,⟨⟨⟨Z194,Z4131,Z194,Z194⟩,Z1223,(R u98 Z2152 98),(R u63 Z3265 63)⟩,⟨(R u12 Z471 12),(R u12 Z1413 12),Z2375,Z3619⟩,⟨(R Z746 u7 7),Z1763,Z2700,Z3828⟩,⟨(R u82 Z1000 82),Z1958,Z2958,Z3966⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1286 u81 81) u93 93),Z2200,Z3325⟩,⟨(R u12 Z521 12),Z1515,(R u48 Z2456 48),Z3684⟩,⟨(R u12 Z788 12),(R Z1796 u97 97),Z2757,Z3859⟩,⟨(R u18 Z1081 18),(R u48 Z2025 48),Z3003,Z4033⟩⟩,⟨⟨(R u71 Z347 71),(R u82 Z1332 82),(R u48 (R u12 Z2241 12) 48),Z3460⟩,⟨(R Z559 u76 76),(R u63 Z1563 63),(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R u82 Z906 82),Z1850,(R Z2802 u114 114),Z3884⟩,⟨Z1130,Z2065,Z3113,(R (R Z4060 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,Z2117,(R Z3201 u61 61)⟩,⟨(R u65 Z437 65),Z1394,(R u48 Z2330 48),Z3560⟩,⟨(R Z669 u93 93),(R Z1658 u128 128),(R Z2671 u50 50),Z3801⟩,⟨(R Z966 u81 81),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4155,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1227,(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨Z492,Z1425,(R Z2379 u112 112),Z3635⟩,⟨(R Z750 u7 7),(R Z1768 u33 33),(R (R Z2721 u55 55) u61 61),Z3832⟩,⟨Z1023,(R (R Z1983 u7 7) u55 55),Z2968,Z3975⟩⟩,⟨⟨(R u71 Z331 71),(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3335⟩,⟨Z528,(R Z1525 u29 29),(R u48 Z2460 48),Z3692⟩,⟨(R u48 Z793 48),(R u34 Z1802 34),(R Z2776 u50 50),Z3863⟩,⟨(R u82 Z1103 82),(R u48 Z2031 48),(R Z3016 u114 114),Z4039⟩⟩,⟨⟨Z353,Z1342,Z2257,Z3465⟩,⟨(R u12 Z590 12),Z1606,Z2624,Z3760⟩,⟨Z917,Z1866,Z2878,Z3897⟩,⟨(R (R Z1154 u7 7) u55 55),Z2076,(R (R Z3120 u123 123) u128 128),(R (R Z4064 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1210,(R u34 Z2128 34),(R u125 Z3211 125)⟩,⟨(R u65 Z446 65),Z1401,Z2339,Z3579⟩,⟨Z695,(R u98 Z1736 98),Z2680,Z3809⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R u125 Z2944 125),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4160,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1235,Z2170,(R u63 Z3273 63)⟩,⟨(R (R Z509 u66 66) u76 76),Z1438,(R u63 (R u48 Z2392 48) 63),Z3642⟩,⟨Z777,Z1778,(R u125 Z2731 125),Z3839⟩,⟨Z1052,(R u71 Z1997 71),Z2977,Z3979⟩⟩,⟨⟨(R u71 Z336 71),(R u18 Z1308 18),(R u48 Z2224 48),Z3399⟩,⟨Z532,Z1541,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3716⟩,⟨Z805,(R u34 Z1815 34),Z2782,Z3874⟩,⟨(R u82 Z1113 82),Z2047,Z3087,Z4046⟩⟩,⟨⟨Z394,(R Z1363 u59 59),(R (R Z2275 u76 76) u112 112),Z3491⟩,⟨Z625,Z1630,(R (R Z2642 u119 119) u123 123),Z3764⟩,⟨Z935,(R Z1875 u33 33),(R Z2884 u55 55),Z3903⟩,⟨(R u71 Z1167 71),(R Z2086 u33 33),(R u127 (R u125 Z3153 125) 127),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1189,Z2100,Z3177⟩,⟨(R u1 Z417 1),Z1375,(R Z2299 u61 61),Z3517⟩,⟨Z645,Z1646,Z2653,Z3789⟩,⟨Z951,(R Z1900 u97 97),(R (R Z2907 u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4128,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1217,(R u98 Z2145 98),(R u63 Z3236 63)⟩,⟨Z455,(R u12 Z1410 12),Z2364,Z3616⟩,⟨Z722,Z1752,(R Z2696 u114 114),Z3823⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R u125 Z2955 125),Z3960⟩⟩,⟨⟨⟨Z288,Z4165,Z288,Z288⟩,Z1265,(R Z2195 u59 59),Z3321⟩,⟨(R u12 Z518 12),Z1512,(R u63 Z2401 63),Z3680⟩,⟨Z785,Z1792,Z2753,Z3849⟩,⟨(R (R Z1075 u81 81) u93 93),(R u48 Z2019 48),Z2992,Z4029⟩⟩,⟨⟨(R u71 Z344 71),(R u82 Z1325 82),(R u48 Z2235 48),Z3445⟩,⟨Z556,(R Z1551 u93 93),Z2594,Z3733⟩,⟨(R (R Z828 u76 76) u112 112),(R u98 Z1836 98),Z2795,Z3881⟩,⟨(R u82 Z1121 82),(R Z2062 u112 112),(R Z3096 u59 59),(R (R Z4054 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4110,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,(R Z2111 u97 97),(R Z3198 u61 61)⟩,⟨(R u1 Z424 1),(R Z1391 u123 123),(R u125 Z2319 125),Z3543⟩,⟨Z653,(R (R Z1655 u95 95) u128 128),Z2664,Z3794⟩,⟨Z962,(R u34 Z1906 34),Z2912,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4132,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,(R u98 Z2154 98),(R u63 Z3266 63)⟩,⟨(R u12 Z472 12),(R u12 Z1414 12),(R Z2376 u112 112),Z3620⟩,⟨Z747,Z1764,Z2706,Z3829⟩,⟨(R u82 Z1007 82),Z1959,(R Z2962 u123 123),Z3969⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1287 u81 81) u93 93),Z2205,Z3327⟩,⟨(R u12 Z522 12),Z1516,(R u48 Z2457 48),Z3686⟩,⟨(R u12 Z789 12),Z1799,Z2761,Z3860⟩,⟨(R u18 Z1083 18),(R u48 Z2026 48),Z3004,(R (R Z4034 u29 29) u93 93)⟩⟩,⟨⟨(R u71 Z348 71),(R u82 Z1334 82),(R u48 (R u12 Z2242 12) 48),Z3462⟩,⟨(R Z560 u76 76),(R u63 Z1571 63),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u82 Z907 82),Z1852,(R Z2804 u114 114),Z3885⟩,⟨(R Z1151 u55 55),Z2067,Z3117,(R (R Z4061 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,(R u34 Z2119 34),(R u125 Z3208 125)⟩,⟨(R u65 Z440 65),Z1395,(R u48 Z2331 48),Z3561⟩,⟨(R Z670 u93 93),(R u34 Z1719 34),(R Z2673 u50 50),Z3803⟩,⟨(R Z967 u81 81),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1228,(R u98 Z2161 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z504,Z1427,(R u63 (R u48 Z2385 48) 63),Z3637⟩,⟨(R u71 Z752 71),(R Z1769 u33 33),(R (R Z2722 u55 55) u61 61),Z3833⟩,⟨Z1027,(R (R Z1984 u7 7) u55 55),Z2969,Z3976⟩⟩,⟨⟨(R u71 Z333 71),(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3337⟩,⟨Z529,Z1538,(R u48 Z2461 48),Z3697⟩,⟨(R u48 (R u12 Z795 12) 48),(R u34 Z1810 34),(R Z2778 u50 50),Z3866⟩,⟨(R u82 Z1107 82),Z2034,(R Z3017 u114 114),Z4040⟩⟩,⟨⟨(R Z378 u7 7),Z1343,(R (R Z2271 u76 76) u112 112),Z3467⟩,⟨(R u12 Z591 12),Z1607,Z2630,Z3761⟩,⟨Z922,Z1867,(R Z2880 u55 55),Z3900⟩,⟨(R (R Z1155 u7 7) u55 55),Z2077,(R (R Z3122 u123 123) u128 128),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1212,(R u34 Z2131 34),(R u125 Z3212 125)⟩,⟨(R u65 Z447 65),Z1403,(R u48 Z2341 48),Z3602⟩,⟨Z718,(R u98 Z1739 98),Z2681,Z3810⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R u125 Z2945 125),Z3956⟩⟩,⟨⟨⟨Z249,Z4161,Z249,Z249⟩,Z1239,Z2174,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R (R Z511 u66 66) u76 76),(R Z1441 u76 76),(R u63 Z2394 63),Z3644⟩,⟨(R u12 Z778 12),Z1780,(R u125 Z2735 125),Z3840⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),Z2978,Z3980⟩⟩,⟨⟨(R u71 Z340 71),(R u82 Z1316 82),(R u48 Z2228 48),Z3412⟩,⟨Z550,Z1542,Z2525,Z3718⟩,⟨Z806,Z1824,Z2783,Z3875⟩,⟨(R u82 Z1114 82),Z2053,Z3091,Z4048⟩⟩,⟨⟨Z399,(R Z1364 u59 59),Z2276,Z3493⟩,⟨Z627,Z1631,(R (R Z2645 u119 119) u123 123),Z3774⟩,⟨Z936,Z1880,Z2897,Z3906⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2088 u33 33),(R u127 (R u125 Z3161 125) 127),Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
