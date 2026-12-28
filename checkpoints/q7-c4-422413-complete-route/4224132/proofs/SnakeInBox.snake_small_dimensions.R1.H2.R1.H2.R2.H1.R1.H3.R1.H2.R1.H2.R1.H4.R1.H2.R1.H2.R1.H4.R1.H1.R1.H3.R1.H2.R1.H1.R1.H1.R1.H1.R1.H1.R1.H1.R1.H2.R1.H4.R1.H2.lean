import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2569663 : Store4 := (node (node (node (node (node (lf 90119) (lf 133053390676114) (lf 999920078253867162) (lf 3211577)) (node (lf 114910844559501) (lf 68723570860061) (lf 1908841) (lf 3342697)) (node (lf 1269787) (lf 14027432139) (lf 64329148555347) (lf 133051108442136)) (node (lf 127005338427527) (lf 16443482325) (lf 139104127525053) (lf 126456320278586))) (node (node (lf 11208351879) (lf 1396146124410372118) (lf 139103053766869) (lf 3342663)) (node (lf 14161191059) (lf 811075) (lf 16175145161) (lf 3178869)) (node (lf 837755303000948874) (lf 1712209) (lf 68727597867123) (lf 12214255646)) (node (lf 12550791339) (lf 999917878962176198) (lf 3162371) (lf 16107044942))) (node (node (lf 5033517067) (lf 1515673) (lf 778271) (lf 3359063)) (node (lf 47830836387863) (lf 127007083520135) (lf 130857051963562) (lf 3408255)) (node (lf 990895282651873420) (lf 131955422724240) (lf 2039929) (lf 14362001443)) (node (lf 1360113478899384334) (lf 8120901657) (lf 3473695) (lf 15435874405))) (node (node (lf 1171471) (lf 11585104750433446281258) (lf 16309346531) (lf 3490145)) (node (lf 819738705199775878) (lf 15638012041) (lf 1958063) (lf 133050571571216)) (node (lf 352291) (lf 133605092909203) (lf 8255332443) (lf 138550143057966)) (node (lf 16174686383) (lf 51133398212635) (lf 3408175) (lf 16174686383)))) (node (node (node (lf 1204363) (lf 7852204085) (lf 1810525) (lf 3391803)) (node (lf 936845489248256140) (lf 139100906021021) (lf 66528037642313) (lf 3342701)) (node (lf 50031738724379) (lf 15906513101) (lf 13651140117479000129586) (lf 95667980976156)) (node (lf 1368201) (lf 1761367) (lf 139104060407996) (lf 138550948364346))) (node (node (lf 13356032135) (lf 100617260679318) (lf 139103053766813) (lf 3293515)) (node (lf 12013756563) (lf 1745097) (lf 16040960203) (lf 3252619)) (node (lf 1286173) (lf 62127843434569) (lf 68727597867093) (lf 14362001438)) (node (lf 3288703019) (lf 999917878962077846) (lf 3293443) (lf 119861129461846))) (node (node (lf 13624254603) (lf 1531963) (lf 6376054863) (lf 3539287)) (node (lf 30238650327047) (lf 126458200121478) (lf 68726792233005) (lf 3539327)) (node (lf 2080595983) (lf 50033618214931) (lf 13872528070710125199416) (lf 16912449571)) (node (lf 1071953480082866318) (lf 119311441666201) (lf 3178789) (lf 131956831289446))) (node (node (lf 25840603750411) (lf 103916399648939) (lf 893029) (lf 3228003)) (node (lf 84122774184073) (lf 50033081278475) (lf 13577380161132188991568) (lf 10200793112)) (node (lf 1315106070263595042) (lf 1089990970819895442) (lf 68727732084829) (lf 117659958689846)) (node (lf 16174686353) (lf 104576584825608357357961242) (lf 3522863) (lf 16174686353)))) (node (node (node (lf 1543626759) (lf 1499191) (lf 6241869853) (lf 3547567)) (node (lf 3422740499) (lf 12617973936) (lf 136905372803303) (lf 3441009)) (node (lf 50031738707987) (lf 15906480269) (lf 134706483716275) (lf 117658213859356)) (node (lf 1908913) (lf 12617996332616565440534) (lf 1958111) (lf 15435874371))) (node (node (lf 10268844169) (lf 1405154423445291032) (lf 995415378645057692) (lf 3440975)) (node (lf 1220629) (lf 47834058006599) (lf 15906463915) (lf 3506553)) (node (lf 103914386186381) (lf 7583965261) (lf 139104933028083) (lf 16107044894)) (node (lf 7315267629) (lf 66526426882133) (lf 3482023) (lf 133055269191766))) (node (node (lf 11476885643) (lf 33539064422427) (lf 14967062742) (lf 3490139)) (node (lf 84023517438318590189256710) (lf 99135754527527676485877768) (lf 16175177933) (lf 95667175669776)) (node (lf 253981) (lf 102157552558725185994768402) (lf 136905574121688) (lf 11677581358)) (node (lf 26941189365777) (lf 1117012018962530504) (lf 3326245) (lf 136355548954736))) (node (node (lf 43433863536647) (lf 103366643826858) (lf 1612345848116297798) (lf 3359079)) (node (lf 119307280507017) (lf 14698504331) (lf 132507057660081) (lf 102264782405656)) (node (lf 56628540137479) (lf 7852433491) (lf 114852675792889672658419804) (lf 133053121708086)) (node (lf 32439284424723) (lf 122610379350219) (lf 3277107) (lf 32439284424723)))) (node (node (node (lf 4764917767) (lf 30239992635415) (lf 8389369933) (lf 3260741)) (node (lf 5570453523) (lf 12617973936) (lf 16712016103) (lf 3539313)) (node (lf 102814874558603) (lf 12322848423588720623686) (lf 134156727894194) (lf 136349911810076)) (node (lf 1400875) (lf 122610110881943) (lf 1056893) (lf 16912449603))) (node (node (lf 2885804043) (lf 16711622839) (lf 1826911) (lf 3162451)) (node (lf 116558702747794) (lf 56630151012359) (lf 130857723248842) (lf 3391869)) (node (lf 121508719730829) (lf 132505178546321) (lf 138555110105330) (lf 11677319203)) (node (lf 26941189349415) (lf 66526426882121) (lf 3391763) (lf 131956025983066))) (node (node (lf 1155085) (lf 67623924949035) (lf 12987084340327049003088) (lf 3375457)) (node (lf 118207768879239) (lf 13490512009) (lf 1974511) (lf 117657408552976)) (node (lf 237585) (lf 133605092925651) (lf 136904768684216) (lf 126455514972206)) (node (lf 1450159) (lf 51133398278219) (lf 3326247) (lf 1450159))) (node (node (lf 1187857) (lf 1548349) (lf 1071984270166999238) (lf 3539303)) (node (lf 972878684850667668) (lf 6241755211) (lf 1085498367919390896) (lf 119856968712216)) (node (lf 15503581351) (lf 16443416787) (lf 114852675792886373586534460) (lf 12482887738)) (node (lf 133603213631667) (lf 122610245066907) (lf 3424567) (lf 133603213631667))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825639475) (lf 999920078253801626) (lf 3277113)) (node (lf 792713258540826760) (lf 11658900734476825231388) (lf 66528037642343) (lf 3178861)) (node (lf 32437673631771) (lf 14832738507) (lf 64329148424243) (lf 136349643374616)) (node (lf 127005875298439) (lf 14832803989) (lf 139104597410012) (lf 131953878499386))) (node (node (lf 13355835527) (lf 101167352135846) (lf 121510733455517) (lf 3424585)) (node (lf 10403111059) (lf 696397) (lf 16712016073) (lf 3277173)) (node (lf 981886983818403986) (lf 5436465229) (lf 66528306159701) (lf 12482723870)) (node (lf 11745452171) (lf 8191327264458147414166) (lf 3187075) (lf 16241279054))) (node (node (lf 9597722763) (lf 2039993) (lf 6376087639) (lf 3424599)) (node (lf 47832447000599) (lf 127008023044231) (lf 1941613) (lf 3441023)) (node (lf 8117414155484147122316) (lf 1728595) (lf 66528306077785) (lf 14630469667)) (node (lf 1360112928808026126) (lf 136903762043093) (lf 3490079) (lf 16107044965))) (node (node (lf 25840603766799) (lf 11585104750433446281242) (lf 16242229475) (lf 3514795)) (node (lf 963870385950048390) (lf 8560262142083443769480) (lf 16040911023) (lf 136349106503696)) (node (lf 417827) (lf 133605361344659) (lf 8255332411) (lf 102266795671606)) (node (lf 1450129) (lf 67626072694859) (lf 3440943) (lf 1450129)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 6241869909) (lf 3522875)) (node (lf 936845489248256136) (lf 16980091037) (lf 13282160193960349040712) (lf 3285391)) (node (lf 32437673615379) (lf 14027432077) (lf 13651140117478999998514) (lf 100066027552796)) (node (lf 1908903) (lf 12617996333166656897094) (lf 1139544861982818492) (lf 639043))) (node (node (lf 84122371432583) (lf 1515577) (lf 139103053717661) (lf 3342667)) (node (lf 14161240211) (lf 1745101) (lf 16040960171) (lf 3375481)) (node (lf 4093878299) (lf 7583965263) (lf 68727597867061) (lf 14630469662)) (node (lf 4094009387) (lf 999917328870719638) (lf 3326211) (lf 14362124374))) (node (node (lf 10403045515) (lf 33539064487979) (lf 6376054815) (lf 3359067)) (node (lf 47830836371463) (lf 1646665) (lf 13429734148748914294828) (lf 83572547584016)) (node (lf 2080563215) (lf 63227757748243) (lf 13872528070710125068344) (lf 100067235512366)) (node (lf 1071953480082833550) (lf 136903762043033) (lf 3195173) (lf 136354877866086))) (node (node (lf 43433863536651) (lf 103916399648923) (lf 958565) (lf 3260771)) (node (lf 101715094462613) (lf 12175256454401242972170) (lf 13577380161132188991536) (lf 10200834072)) (node (lf 1368103) (lf 1744981) (lf 68727732019293) (lf 119858981978166)) (node (lf 1466419) (lf 104576584825608357357895706) (lf 3309873) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 31339772796967) (lf 68725718605853) (lf 3178821)) (node (lf 5570224147) (lf 1540280) (lf 132506789404873) (lf 3457393)) (node (lf 50031738707979) (lf 8707854109071898132620) (lf 134706483585203) (lf 119857237147676)) (node (lf 1908921) (lf 122610110882003) (lf 1949918) (lf 16107044931))) (node (node (lf 110511187435657) (lf 1405189058262892568) (lf 1135028616763703452) (lf 3457359)) (node (lf 86321931657363) (lf 56630151028807) (lf 16040878283) (lf 3187075)) (node (lf 103914386137229) (lf 7583965257) (lf 136905641320661) (lf 16241279006)) (node (lf 7315365933) (lf 5973401673) (lf 3514795) (lf 136353804124246))) (node (node (lf 13624369291) (lf 67624059232299) (lf 6241853521) (lf 3244381)) (node (lf 100615582834835) (lf 14027399367) (lf 16980484301) (lf 100065222246416)) (node (lf 253977) (lf 102158438002440724053245970) (lf 136905574121656) (lf 117659421818926)) (node (lf 62125695688749) (lf 977398781112287384) (lf 3211559) (lf 138554572243056))) (node (node (lf 43433863667727) (lf 103366643826842) (lf 1612345848116297766) (lf 3424615)) (node (lf 119309428007063) (lf 119860459298954) (lf 1085498367919587536) (lf 10201096216)) (node (lf 10846928735012479320070) (lf 7852499029) (lf 114852675792889672658419772) (lf 136351656640566)) (node (lf 63225878470707) (lf 121510733439179) (lf 3424565) (lf 63225878470707)))) (node (node (node (lf 10134560903) (lf 1396146674501828646) (lf 6241755165) (lf 3293509)) (node (lf 82814444134824463330082835) (lf 581699) (lf 15638257865) (lf 3359091)) (node (lf 120407060603019) (lf 12322848423588720623630) (lf 134156727763122) (lf 138548935098396)) (node (lf 32438747504683) (lf 122609976631495) (lf 8658034801) (lf 14362001486))) (node (node (lf 5033287691) (lf 12416639129) (lf 778331) (lf 3277139)) (node (lf 1237015) (lf 98531217821732469624815622) (lf 130857723248810) (lf 3416479)) (node (lf 846763051944411276) (lf 131955422757064) (lf 136355885498580) (lf 12214255651)) (node (lf 25841409253391) (lf 66526426882073) (lf 3293463) (lf 133055537627226))) (node (node (lf 86321394720907) (lf 67623924949019) (lf 1859683) (lf 3408225)) (node (lf 118209782161559) (lf 14564335817) (lf 16175194343) (lf 119856431841296)) (node (lf 204817) (lf 133605361361107) (lf 8389615731) (lf 131953073193006)) (node (lf 11879702673) (lf 67626206978131) (lf 3326251) (lf 11879702673))) (node (node (lf 3288473615) (lf 68723570860085) (lf 1071984270166999206) (lf 3178857)) (node (lf 7969822186296669536392) (lf 7315497035) (lf 1085498367650955440) (lf 10201374744)) (node (lf 12282290311) (lf 14295916693) (lf 139104664527069) (lf 117660227125306)) (node (lf 133602945163411) (lf 122610245001371) (lf 3473719) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 4094074931) (lf 990912328639266970) (lf 3309881)) (node (lf 936828446616682632) (lf 12685107357) (lf 62129454243913) (lf 3244397)) (node (lf 50029859676187) (lf 15906480331) (lf 63228563054643) (lf 138548666662936)) (node (lf 1450151) (lf 16443416725) (lf 139104597409980) (lf 133053390143546))) (node (node (lf 11208417415) (lf 101167352135830) (lf 139103053766861) (lf 3162443)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 1117024664621465800) (lf 3309941)) (node (lf 981886983818403978) (lf 62127843434573) (lf 66528306159669) (lf 548894)) (node (lf 12550758539) (lf 999917878962176150) (lf 3227907) (lf 16643981390))) (node (node (lf 10403029131) (lf 16711622809) (lf 6376087631) (lf 3473751)) (node (lf 30238650327059) (lf 117661167575174) (lf 68727060930637) (lf 3473791)) (node (lf 990895282651824268) (lf 50033618231379) (lf 66528306077753) (lf 15435874339)) (node (lf 792729753094504590) (lf 119311441764505) (lf 3522847) (lf 16241279077))) (node (node (lf 43432789811215) (lf 11585104750433446215706) (lf 827491) (lf 3539297)) (node (lf 1253401) (lf 1663051) (lf 1974385) (lf 138548129792016)) (node (lf 811043) (lf 981902380739747986) (lf 8255135803) (lf 12214362166)) (node (lf 1974449) (lf 50033349713947) (lf 3457327) (lf 1974449)))) (node (node (node (lf 1105927) (lf 7852171285) (lf 6241869901) (lf 3277117)) (node (lf 936845489248239752) (lf 138551150198940) (lf 13282196222757368004680) (lf 3375473)) (node (lf 32437673615371) (lf 15906611405) (lf 13651140116928103333938) (lf 102265050841116)) (node (lf 1515697) (lf 12617996333166656897046) (lf 1056891) (lf 14362001475))) (node (node (lf 10268778631) (lf 66524279136309) (lf 139103053652125) (lf 3359055)) (node (lf 14161436819) (lf 14228750536) (lf 15906660555) (lf 3424633)) (node (lf 86322065875085) (lf 5436465169) (lf 112434676543674628493180980) (lf 827422)) (node (lf 7315234859) (lf 1777753) (lf 3350935) (lf 126458199326806))) (node (node (lf 11476787339) (lf 33539064487963) (lf 6375989279) (lf 3391835)) (node (lf 47832447049751) (lf 5973286983) (lf 13429788191944442740780) (lf 85771570872336)) (node (lf 17044242358287) (lf 63228026183699) (lf 13872528070709319761976) (lf 102266258800686)) (node (lf 1071952929991475342) (lf 136903762026649) (lf 3260709) (lf 138553901154406))) (node (node (lf 25840603750407) (lf 103916399583387) (lf 1892455) (lf 3309923)) (node (lf 119307280507029) (lf 14698520779) (lf 13577380161132188794928) (lf 95667712540696)) (node (lf 30239724199943) (lf 5973385299) (lf 68727329366109) (lf 12214640694)) (node (lf 32439284441139) (lf 104576584825607806998102042) (lf 3326257) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 31339772796951) (lf 8389369941) (lf 3195205)) (node (lf 3422773267) (lf 1540272) (lf 16175145191) (lf 3482023)) (node (lf 102814874558611) (lf 44535523139655) (lf 133605898215603) (lf 126454307012636)) (node (lf 1908873) (lf 119311441748119) (lf 8658067577) (lf 16241279043))) (node (node (lf 13490135177) (lf 1515703) (lf 1135028616763637916) (lf 3490127)) (node (lf 117108525703317) (lf 56630687948871) (lf 16040878251) (lf 3219847)) (node (lf 121506572181645) (lf 7583965201) (lf 139104664576213) (lf 16643981342)) (node (lf 90673421238059478307651596) (lf 8120901719) (lf 3547567) (lf 138552827412566))) (node (node (lf 13624500363) (lf 67624059232283) (lf 761945) (lf 3342685)) (node (lf 118207768879251) (lf 14564270279) (lf 139104396091597) (lf 102264245534736)) (node (lf 253969) (lf 102158438020455122562727954) (lf 136905573990584) (lf 119858445107246)) (node (lf 62125695688721) (lf 1117012018828214424) (lf 3260711) (lf 138554706460786))) (node (node (lf 95667176464522) (lf 103366643761306) (lf 1612345848116068390) (lf 3457383)) (node (lf 828746454143238280) (lf 1679437) (lf 1085498367919587504) (lf 10201186328)) (node (lf 12282355879) (lf 14564368595) (lf 114852675792889672658288700) (lf 138550679928886)) (node (lf 92487031319405306755432466) (lf 121510733439131) (lf 3359031) (lf 92487031319405306755432466)))) (node (node (node (lf 13355786375) (lf 1396146674501828630) (lf 8389369885) (lf 3342661)) (node (lf 10134659219) (lf 614467) (lf 136905372803273) (lf 3391859)) (node (lf 120409073885339) (lf 12322848423588720590862) (lf 133605831098546) (lf 286750)) (node (lf 32438747488267) (lf 122609976631447) (lf 1056889) (lf 14630469710))) (node (node (lf 2885902347) (lf 16711622839) (lf 778327) (lf 3293523)) (node (lf 30238247673875) (lf 127008023060679) (lf 130857723052202) (lf 3359103)) (node (lf 990878240020267148) (lf 114912656949392) (lf 138554908754132) (lf 12482723875)) (node (lf 1360113478899417126) (lf 8120901717) (lf 3359007) (lf 136354072559706))) (node (node (lf 112710479093899) (lf 67623924883483) (lf 13060754226330580041762) (lf 3440993)) (node (lf 118209782145171) (lf 15638077641) (lf 16175194287) (lf 126453501706256)) (node (lf 1297053187236364304) (lf 133605361377491) (lf 8389615707) (lf 133052584837166)) (node (lf 16174686383) (lf 51133398278171) (lf 3375405) (lf 16174686383))) (node (node (lf 97316511015053) (lf 33539064438813) (lf 1071984270166769830) (lf 3211625)) (node (lf 972878684850667656) (lf 6241787981) (lf 1085497268139327664) (lf 126454038577176)) (node (lf 15503646887) (lf 14832836821) (lf 139104664527037) (lf 119859250413626)) (node (lf 133603213598867) (lf 120410684874907) (lf 3506487) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 999919527894007962) (lf 3359035)) (node (lf 7674638247921714299016) (lf 16980091067) (lf 66527500755017) (lf 3309933)) (node (lf 32437539397651) (lf 14832771277) (lf 13651140117479000129618) (lf 10469228572)) (node (lf 1515687) (lf 9003002018649834406036) (lf 139104597278908) (lf 136351925076026))) (node (node (lf 13355901063) (lf 101167352037526) (lf 121510733389981) (lf 3244363)) (node (lf 14161207443) (lf 1679561) (lf 16040960227) (lf 3342709)) (node (lf 981886983751221386) (lf 5436465225) (lf 68727329415221) (lf 639006)) (node (lf 102266259726474) (lf 972895731106496662) (lf 3285391) (lf 16912449614))) (node (node (lf 11476770955) (lf 16711622809) (lf 6376087583) (lf 3490135)) (node (lf 47832446984211) (lf 126457260597382) (lf 68727060930605) (lf 3506559)) (node (lf 2080595991) (lf 63228026216531) (lf 13872528070710125199448) (lf 16107044899)) (node (lf 1071953480082866342) (lf 136903762043081) (lf 3178785) (lf 16912449637))) (node (node (lf 43433863553039) (lf 11585104749883086422042) (lf 860261) (lf 3162467)) (node (lf 3825410071) (lf 50033081294923) (lf 62129722695729) (lf 85772107743256)) (node (lf 827437) (lf 1089988771796639890) (lf 2072701) (lf 12214452278)) (node (lf 16174686353) (lf 104576584825608357357961290) (lf 3506479) (lf 16174686353)))) (node (node (node (lf 1006706695) (lf 93091568025198314593337364) (lf 8389369947) (lf 3350935)) (node (lf 1812127763) (lf 12617973936) (lf 13282196226605860028488) (lf 3408241)) (node (lf 50031738740763) (lf 14832738445) (lf 134706483716307) (lf 10469621788)) (node (lf 1450121) (lf 12617996333166656798742) (lf 210015311839326) (lf 14630469699))) (node (node (lf 110511187370119) (lf 66524279136281) (lf 1135028616763703500) (lf 3408207)) (node (lf 7748434236364146507923) (lf 1630279) (lf 15906660523) (lf 3449251)) (node (lf 103914386186389) (lf 62127843434513) (lf 112434676557187076642734132) (lf 15435874334)) (node (lf 4094042157) (lf 5973401685) (lf 3449251) (lf 131955757547606))) (node (node (lf 13624270987) (lf 67624059232307) (lf 14967070935) (lf 3440987)) (node (lf 47832446984199) (lf 7047028807) (lf 16980517101) (lf 9663922192)) (node (lf 10551960965571011592206) (lf 102158438020456222141603906) (lf 136904835801273) (lf 11677491246)) (node (lf 1450033) (lf 136903761928345) (lf 3309861) (lf 133057014022256))) (node (node (lf 43432789794823) (lf 102816351084699) (lf 57731273482311) (lf 3342691)) (node (lf 101715094462601) (lf 13758980235) (lf 13577380161131920359472) (lf 100065759117336)) (node (lf 56628540203047) (lf 6241820755) (lf 68727329235005) (lf 131953610063926)) (node (lf 63225878454323) (lf 122610379350227) (lf 3162419) (lf 63225878454323)))) (node (node (node (lf 2617434119) (lf 31339772698647) (lf 6241820701) (lf 3227973)) (node (lf 5570256915) (lf 1507504) (lf 136904835915977) (lf 3506545)) (node (lf 120407060603027) (lf 44535523139599) (lf 134156727894226) (lf 133051376877596)) (node (lf 1044936280432230536) (lf 122610110881991) (lf 8658067569) (lf 16643981379))) (node (node (lf 1812062219) (lf 12416639129) (lf 1135028616360984732) (lf 3539279)) (node (lf 116558434312338) (lf 47834057990151) (lf 15235375275) (lf 3375485)) (node (lf 121508719730837) (lf 132505178579089) (lf 139104933028053) (lf 16912449566)) (node (lf 1433647) (lf 5973401625) (lf 3383707) (lf 126458467762266))) (node (node (lf 7453250302387237781643) (lf 32439015923739) (lf 761937) (lf 3318163)) (node (lf 100615582834823) (lf 15638012103) (lf 138554573168844) (lf 9664315408)) (node (lf 237593) (lf 120410953392339) (lf 1121530463204868280) (lf 11677769774)) (node (lf 1369121227842879504) (lf 1794139) (lf 3309863) (lf 138555109113976))) (node (node (lf 95667176464518) (lf 102816283967642) (lf 1612345298024710182) (lf 3506535)) (node (lf 972861642219094152) (lf 5436448843) (lf 8892402629997261095088) (lf 117657945423896)) (node (lf 11745419399) (lf 14832804051) (lf 114852675792889672121417788) (lf 12482797626)) (node (lf 102816619585683) (lf 122610245066955) (lf 3408183) (lf 102816619585683)))) (node (node (node (lf 10134610055) (lf 1396146674501730326) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 12013707411) (lf 680003) (lf 16712081641) (lf 3424627)) (node (lf 120409073868939) (lf 12322848423038629232654) (lf 2007157) (lf 11677319198)) (node (lf 10994520700901422022666) (lf 118211661586583) (lf 1056881) (lf 15435874382))) (node (node (lf 5033385995) (lf 136901614297241) (lf 778319) (lf 3342675)) (node (lf 30238650343447) (lf 118210990497927) (lf 129757540335786) (lf 3383707)) (node (lf 990895282651873428) (lf 131955422757008) (lf 138555110105300) (lf 639011)) (node (lf 1360113478899417102) (lf 8120901705) (lf 3440927) (lf 138553095848026))) (node (node (lf 112710479126669) (lf 11584825526706189451290) (lf 13060808269526108487714) (lf 3473761)) (node (lf 118209782145159) (lf 15638143177) (lf 1958119) (lf 131951059927056)) (node (lf 319523) (lf 120410953375891) (lf 8389615675) (lf 136351119769646)) (node (lf 11879702673) (lf 67626206978123) (lf 3359023) (lf 11879702673))) (node (node (lf 114910844559503) (lf 68723570860077) (lf 1071983720075411622) (lf 3309929)) (node (lf 972878684850651272) (lf 7315628109) (lf 1990771) (lf 131951596797976)) (node (lf 15503515783) (lf 16443449557) (lf 139104664395965) (lf 12483076154)) (node (lf 102266796662930) (lf 999920078253867210) (lf 3522871) (lf 102266796662930))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc623ecc4690999 0x1f7619587db887e 0x1f7e14d82a108e1 0x1f860af816508e5) (w 0x19c23f1c2db0559 0x1abc2f147e58d7e 0x1fa635786ac8fcf 0x1fae35686af0d21)) (q (w 0xab23f6c46108f1 0x1afc2ef47ef8792 0x1ab4357865c8bbf 0x1fce24185468fe3) (w 0x1fd63db810f0f01 0x1fde2db86bd0b1d 0x1af23fcc6bf0d55 0x163c32c87fb8d7e))) (q (q (w 0x1ffe3f286aa8ffb 0x200624187f308e2 0x1b3a303c6bf0c0d 0x19d2401c731066a) (w 0x61c11248058b62 0x1fee3fd86aa900f 0xc043f148098b1e 0x203635f868c9017)) (q (w 0x203e06981fb0449 0x1a122e2c5b50b89 0xa9426686170d52 0x20460d081cc8d0b) (w 0x1a32409c50f0971 0x1b1c2c748158bbe 0x179434a85c0902f 0x2066157838a8b83)))) (q (q (q (w 0x1ea240dc0d90751 0x2a40ec43b087a 0x1acc2f7481f83fa 0xb4c16d83a88bdf) (w 0x208e40686709043 0x7260e4804f0979 0x502412c4cf09e5 0xf2c2ac48278516)) (q (w 0x20ae298851a9053 0x20b614582850f11 0x1cda2dbc5b70d6d 0x198c330482f8516) (w 0x20ce34a86329063 0xa5a41ac2570441 0x198c31a483783ca 0x17e241cc5e70c6b))) (q (q (w 0x46c005483b8b5e 0x192a41fc117107b 0x15743c448418d7e 0x1aec30448438efa) (w 0x211641f877c8c13 0x211408a81190015 0x211e1468292908b 0x174415285ad0c39)) (q (w 0x212e361858e9093 0xe823f7c3c50fdd 0x16c42f2484d86ba 0x214621e8752909f) (w 0x48e09280090245 0x10fc393844b0f35 0x17d635f85f4824b 0x17f2429c1eb04c5))))) (q (q (q (q (w 0x1abc32148558b66 0x19022dfc5bf10af 0x216e35588598d7e 0x217627785b50d31) (w 0x21562e188550441 0x179442fc6950d89 0x21860e085e58b1e 0xab2431c5b50bd1)) (q (w 0x216432c4865884a 0x21a635d86b890cf 0x172a2d9c5b30b85 0x21ae0b486010d6a) (w 0x17c2436c55b0ae9 0x169e2e681f50b4e 0x17422f8c6130549 0x15522d6c1690b5a))) (q (q (w 0x62c2ac45d18a62 0x9cc028827090df 0x6860d084bc90e3 0x2a439c857071d) (w 0x118425d48758152 0x21e635f862c90ef 0x11d2326c6bb0c99 0x1eb22d7c5af0ce6)) (q (w 0x1cd243dc7af0922 0x16743b9487d8b3a 0x2206402864490ff 0x15622fcc7e70bf1) (w 0x4dc05c47e78322 0x18c2441c09d0706 0x113438f48858d5e 0x7e4391444d8ea2)))) (q (q (q (w 0x1cdc2ad855f0e66 0x22262418474910f 0x1f2a445c4270279 0x40c38a488d8b3a) (w 0x1b1a447c7810e5e 0x16743e848918cc6 0x7dc11248938b3e 0xb7c27d41f781a6)) (q (w 0x16c4349489585b6 0x1d4c1da875e8b63 0x226618484d6912f 0xab234fc6af0d3d) (w 0x16dc34d489b86ae 0x1a6e355854c8b6f 0x16822fcc5f90385 0xc2e4889d8d66))) (q (q (w 0x12042a4489f82d2 0x228e291854a9143 0x1cd2452c3c10a95 0x1aec34e48a78a42) (w 0x229e45387368d3b 0x16862d185a10005 0xe8a2d1c51f0ae5 0x8bc37448a9855e)) (q (w 0x16d62da860a9157 0x1106220843f0e4d 0x2292305c4c30aed 0x5bc23b48a5845e) (w 0x181e30386b6915b 0x14c26048af84c6 0x22bc43648b180a2 0x13402784c0915f)))))) (q (q (q (q (q (w 0x22d626784ba9167 0x160a406c80d0c59 0x133c2c148b78a3e 0x219621088649173) (w 0x3541d148bb87fe 0x120417148bd8fde 0x18e435985c8917f 0xfd413a48c182d2)) (q (w 0x230e28f858687eb 0x98a462c53b0b05 0x78c04148c783e6 0x76e0ed80869193) (w 0x18e2465c16f0435 0x233630986398d66 0x1a32467c6b30c49 0xd7420348d190b2))) (q (q (w 0x2356357867291a7 0x235e01280290755 0x18b246cc37d0559 0x64427c47f98ff2) (w 0x130c25e48db89e6 0x237e1bb82ac91bb 0x23862a881930aa9 0x8a22f4c85d0bd1)) (q (w 0x1a44277485d900e 0xc44e861291c7 0x7c444f489d854a 0x239e0b688e583da) (w 0xa4a2bfc57f0a7d 0x8a2474c295031a 0x12042a9422983f2 0x2126424816891d7)))) (q (q (q (w 0x23b63a984430ea9 0x10ce21982ab0869 0x100a21ac6630d2d 0x206a477c42505da) (w 0xe0428b481b8fde 0x23ce1ad840111e3 0x23d625183c70aa1 0x5a247bc5870ec1)) (q (w 0x137c43b45a78b4e 0x101c181840090ef 0x23ee0fc851c91f3 0x1fee2c787fb0a95) (w 0x193436048fd8a42 0x24062c783e711ff 0x240e21d8599081e 0x241617382e91139))) (q (q (w 0x145c240851f0a8d 0x79427a490788f2 0xd241a2889c9213 0x24360b984769217) (w 0x243e156835705e5 0x24462ae840f07d5 0x1982489c4d30971 0x15f426b4435886a)) (q (w 0x7fc0c2827509f6 0x145c28e817d0b22 0xb5c169836508f6 0x164425d82c50552) (w 0x62c23f491588c2 0x164448cc479122f 0x4f4384491b88c2 0x1afc3258911020a))))) (q (q (q (q (w 0x103c2ae85710d6e 0xe043af87610b3a 0x147c2998535070a 0xaf438f8517055a) (w 0x1d5448d89150736 0xbbc02480530986 0x130425d82e505e2 0x2423085910872)) (q (w 0x1b4401886ec8c97 0x245638f815502a6 0x246e37681530e3d 0x54407f80b50e11) (w 0x214278833a923b 0x90448e44f18106 0x247e0aa86d0923b 0x1c7c22883c51239))) (q (q (w 0x1d8248ac91b122a 0x8ac10e4921899e 0x19dc23884810aa6 0xe3c32386630bfa) (w 0x248e490875a8bfb 0x1c22492c59b0b2a 0x24a6211892782a2 0x2454495c4050e3e)) (q (w 0x167c2cc8922922b 0x14cc1e188e0925b 0x24c619584e8925f 0x1d84267875b0906) (w 0x1a34363858f0aba 0x16f42e186bf0cc6 0xc427845bd8986 0x5540a986d10dda)))) (q (q (q (w 0x17f2278c2ab0e3e 0x33438f45c38186 0x114441f87088bfb 0x248a499c71f02a2) (w 0x163c238855d0906 0x13c2491c6c70cee 0x13c648a804b008a 0x5f448ac49508f5)) (q (w 0x24de0f18296926b 0x1d5249cc3d708a1 0x11c2495c9391256 0xa4a49dc66d08be) (w 0x1b042c7493d8516 0x24fe35c86bb0d83 0x7fc13a82790ae6 0x54c37649418872))) (q (q (w 0xe9c38f80db1287 0x24942ae89411272 0x14cc29a875f0ec2 0x1474163851f06fe) (w 0x12b43aa864b0a2e 0x13c4178805500a6 0x191a278c4c30012 0x22461c7858f1122)) (q (w 0x250c1e280d5074d 0x13c4005871f058e 0x25160a8871e9283 0x24cc49549478e12) (w 0x207c0d3492b9282 0x164428e84c11267 0x252e16383a69293 0x13c44a484611255))))))) (q (q (q (q (q (q (w 0x225c06688729257 0x1d4c15a858f0d86 0x1d2c21c87591282 0x1d442af800b03f6) (w 0x14cc3af89250e3e 0x1d8428e881f0e9a 0x24ac25685170a6a 0xb1448c487389e2)) (q (w 0x12b41798873089e 0x164415584f11256 0x21ce144870889e3 0x24ae20784110ec2) (w 0x24da47bc40f11ee 0x25060ad86d10472 0xad44a085c30e95 0xeb41e686ed0ea2))) (q (q (w 0x1d4c22d81eb11c2 0x14cc49785170a36 0x89a2e1c7590872 0x250606b817b0476) (w 0x23da4a4c1530dda 0xa1414948f78812 0xf14015891c929b 0x54c0aa86ed0da2)) (q (w 0x24fc2b8491d8e3e 0x1d842ae840f129f 0x13c24a8c51f0a6a 0x1874152491d923a) (w 0xc64307832312a7 0x121c0b989050bb2 0xe2c23884770692 0x1a5432186730c66)))) (q (q (q (w 0x1b0c362845b0d5e 0x1d3c4a8858f0a2e 0xad41b587570e72 0x255607c86ec8bb3) (w 0x8ac05d817b044d 0x1aac321854b071e 0x1af436186bf0d5e 0x14d43b0855f0b1e)) (q (w 0x252438f417b8a3e 0x47449349498e96 0x2566120893c92af 0x54c2af86ed0ec2) (w 0x10144ab874d0242 0x198c363858f1252 0x1c7c066838f0c8e 0x10e444b894908a2))) (q (q (w 0x1d4c15a8007000a 0x13c42e1891d0ea2 0xaac17941218eb2 0x23ec0bd874c8b87) (w 0x5ee28b85330ebe 0x15e420e82850e11 0x9e432086bf0d6e 0x7fc0668275071e)) (q (w 0xad444b817b0e96 0xfec3a987510e3e 0x14d43b085c3089e 0x145c28e851f0a66) (w 0x1d6409084ad0962 0x1c00284390986 0x5fc48a412189e2 0x145c29a817b89ae))))) (q (q (q (q (w 0x15e6155846107f7 0x13c42bc892d0241 0x217c33a41218b22 0x1d6c24184710b1e) (w 0x170e1e2891a89e3 0xeb447046c78742 0x145c253859290bf 0x24560908533094f)) (q (w 0x2476274882308e1 0x191a494c4830656 0xe3c49186478cc6 0x11143a5871f019a) (w 0x1bc0a74923856a 0x43c2ec85bd0196 0x133c3b0855d0e3e 0x145c22d89290eb6))) (q (q (w 0x130c15a844512a2 0x248c10881f90e9a 0x254428b851b08b6 0x2242065c4c3088a) (w 0x69440f45bd819a 0x1d4c44b80ca8bb3 0x240d348918ebe 0x16d4364492383fe)) (q (w 0x99e2c782671293 0x22424adc241052d 0x1d4416386c7122a 0x1b1e3ac81210eaa) (w 0x15da163c2c70741 0x157c14082630c0e 0x2a4005811f0e9a 0x20fc384810103d6)))) (q (q (q (w 0x10841c087610a36 0x1b1c20383ff0812 0x1d42303c1210986 0x32e299875f0196) (w 0x1d543ac84ad0a2e 0x12b428b8533112e 0x21d420046c78ea6 0xe0416386c705e2)) (q (w 0x48428b851d06fe 0x13a2303c607095a 0x1d6c24187f30fd6 0x18442ff46c78eb2) (w 0x163c10e86c90bff 0xe8401383a48c23 0x1d622e1c5c30fd7 0x170c3a984a70196))) (q (q (w 0x32e3aa81210c0e 0x170c44b853311c1 0x170e1d681210c0e 0x32a303c22b0a91) (w 0xe0425340cb8b86 0x32e065812107fe 0x129e3ad832b0d8d 0x48406584a90b25)) (q (w 0xe3c34a86448197 0x13a421a84588b87 0x1b1e0c98296886b 0x7fa137c26f034d) (w 0x11842ec84d7126a 0x8843a5483f89be 0x125423d816b02fa 0x17dc31787dd0eb6)))))) (q (q (q (q (q (w 0x103c2b886b90d76 0x2ec2ae84df0986 0x1d4441f84c105ca 0xe841d282af014a) (w 0x137c2bc81210556 0x14740f5837f0a3e 0x118428b85350ec2 0xb1423c462f8196)) (q (w 0x22462ff8220907f 0x18bc26b8495107d 0x137c2bc82ab0eaa 0x32c23085170a6a) (w 0xffc02988748c5f 0x14741c0862f11e6 0x118426f85790a2e 0x1d6a065c1210196))) (q (q (w 0x16643b041218b3e 0x32e49680ca8af3 0x116424083ad0ab1 0x90c3a8832b09d2) (w 0xb1e3f582c68c5f 0x1ec0e780890da1 0x217c22c407b80c2 0x163c35e86bf0cb2)) (q (w 0x253a044c75b0b2e 0x1d842cb85170a3e 0x217e1218552907f 0xeb421a88758902) (w 0x163a479c75b11c2 0x1a4c34a89158d8a 0x120c496c4e90d27 0x1d4419588f30ebe)))) (q (q (q (w 0x1d6c2cb883f0a22 0x103c21d855d0eb2 0x134c26884c30ec2 0x156241fc0cb055a) (w 0x120c3af88f38486 0x116427483ad0902 0x196c34787510656 0x147c2b886b90d76)) (q (w 0x10ec207883f0a36 0x1d643ad85970986 0x134c3b0855d09a2 0x1fca41fc0cb055a) (w 0x170c33a48099012 0x21bc05d8477075a 0x8f4111822502d6 0x1304028826e8b87))) (q (q (w 0x474384426f8a3a 0x157c0a8874d126b 0x2354238495d8b7a 0x157c2c784810d86) (w 0x7e411f874d0aa6 0xeb41e9895d0e96 0x1d6c2cb851111c2 0x116c3ac87530e3e)) (q (w 0x2586240891c92bf 0xedc37682470ab2 0x170c3a5895d075a 0x116c494875f12be) (w 0x1c7c15a832b04de 0x164422787530ea2 0x1d541ff84050872 0xc3418284c3107e))))) (q (q (q (q (w 0x134c3b0875b0b2e 0x32c15684d10eb2 0x20fe195843484df 0xa40be85d91245) (w 0x14fc24c847908f6 0x137c28b851d0982 0xc14269826f08c2 0x18ba065c0cb055a)) (q (w 0x1ae435d865b0d1e 0x2242cf851f0ae2 0x1d6c26187510656 0x134c3b0855d081e) (w 0xde447040898876 0x32c04482ad06ea 0x1d44195892c8113 0x1d842ae859f0876))) (q (q (w 0x1d7c24184c309a6 0x9be3ac875b0112 0xad427488d10715 0x2552317c59f0656) (w 0x18bc3a8468f81ce 0xd643a9889711a3 0x1d7c241826f055a 0xd0c261875b0112)) (q (w 0x22621d87590196 0x404095813f0e11 0x193c2bb83e904f2 0x190c35f86af0d6e) (w 0x1d4415a838b0c82 0xddc3a988e1112e 0xd641bd837506f2 0xab42cc855d081e)))) (q (q (q (w 0x22426784d10ec2 0x1d6406583430986 0x157448140898876 0x225c24188d08257) (w 0x1ec18e426f8ebe 0x1abc346863109da 0xe2c32086430d7e 0x258203dc32b087a)) (q (w 0x91c336855908be 0x1bb4152861b0cae 0xeb41d983b7075e 0x1d4419582b500f6) (w 0x13fc3ab87390e9e 0x1d6406583430986 0x1d842cc82f50eb6 0xc2418884d109a6))) (q (q (w 0xd743a9835b055a 0x9bc06580890eaa 0xab421e84d10eb6 0x1d541ae835b0ea6) (w 0x32c1a184c30112 0x1acc30940898eb2 0x11c2137c2a50cce 0x7a44ad464f8906)) (q (w 0x54c36886ed11a3 0x61c2ac490382aa 0x20fa491c49908f6 0xe6c23c87510902) (w 0x12640be847a907f 0xab41ba88e0925b 0x1b424aac4d30a62 0x196c22c8335011a)))))))) (q (q (q (q (q (q (q (w 0x103c2b886b90d76 0xa9235cc43b0aba 0xecc1d786178c2e 0x1184491495d8d52) (w 0x258e26f859292c3 0x61435c49658112 0xc24188847b0312 0x147c1bc82ad0932)) (q (w 0x22426f84610986 0x1ae606589550ec2 0x135a41fc439107d 0x2b441f83650556) (w 0x118426186b90a32 0x25943ad808909be 0x25543b0840f07ae 0xeb449146b98196))) (q (q (w 0x137c23086b9107f 0x126423c46b98112 0xd0c261807b055e 0x32c04484df08c2) (w 0x1d441848311107e 0xd741ad8753055a 0x118406586b90eaa 0x1ae63ad808909be)) (q (w 0xcac3fec7fd08b1 0x11ec01482c4907f 0x1204274496788f2 0x1a343a889670656) (w 0x225c1c586410d7e 0x10ec4b2839b0ea6 0x1d6c06583430986 0x137c35c8919055e)))) (q (q (q (w 0x1d421cdc08908c2 0xab4184831100f6 0xd741ad8753112e 0xd0c261839b0eaa) (w 0x2464157875b0196 0x22423084df0d72 0xe6e24a896680f7 0xab41ac84df08c2)) (q (w 0x224065807b09a2 0x1d7c4aa857880f7 0x1ee065807b124a 0x10ec207855d0ff9) (w 0x55c38440898656 0x1d842988583085a 0x1d44156807b0112 0xf2c37683ad0eb6))) (q (q (w 0x14c42c14089858e 0x2c06a891a8197 0x66417284bc8af3 0x24960ab86ec8d73) (w 0x109c38482c70796 0x2243aa82ed07fe 0x1f9c14b4089855a 0x54c37682450fcf)) (q (w 0x1afc32c8459075a 0x103c2ae858f0d7a 0x32c216892692ab 0x1d5419589550ec2) (w 0x10e4227871f0ea2 0x1d6c156807b0112 0x241406383908113 0x117c23b81711216))))) (q (q (q (q (w 0xa9430d86570cda 0x1f741d983af05d2 0x190c339863308b2 0x1afc35786950cb2) (w 0x10f435e86c30d8a 0x163c321c32b056a 0x1d5c39c874f0ea2 0x1d643ad82ad05ea)) (q (w 0x103c3a9843d0e96 0x255c38f49558aba 0xffc213894692cb 0x25544b4c75505da) (w 0x167c04484ff055a 0xf8c1c549558eb6 0x1afc31686410fba 0xcac2c784590cb2))) (q (q (w 0x23b43a88643056a 0x102443283ad0eaa 0x1d8429880cb11c2 0x1ce43a7874b12aa) (w 0xab417a84ff0eae 0x1d6c2cf80890ea6 0x11da1f1c75900f6 0x175c22f890d0026)) (q (w 0xa9430d86570cda 0x116418e83b3075e 0x1a5432c86730c66 0x1b0c36286bf0d5e) (w 0x1d5c39c874f0d7a 0x4e19582b5087a 0x16a424286571275 0xd2400880031216)))) (q (q (q (w 0xc741c5838f05d2 0x19dc31686410fba 0x198432c86630d7e 0xcac15a843d08b2) (w 0x1d44009858e8baf 0x1d6c2cf82f509fe 0x1d4c21e82110eb2 0xab44b4855d081e)) (q (w 0xf8c3ad859f0112 0x1d542eb875087c7 0x23842048865075a 0x190e3b085310196) (w 0x1d5c39c874f07c6 0xab417a875909fe 0x1d6c2cf80890ea6 0x43c1f543e380f6))) (q (q (w 0x167c0448938921b 0xbaa49cc3e30eb6 0x1f7418e86250076 0x1a5430986330d66) (w 0xecc1d786c5054a 0x184e19585bd0b1e 0x18961c7886708b1 0x1a34277815503ad)) (q (w 0x247433884c70d7e 0x17ac2ac848108e2 0x1bb430d8657048e 0xecc1db83af054a) (w 0x1d5c3a78625075a 0x10121d9c7590eb6 0xecc204841d126a 0x334309855f0e9a)))))) (q (q (q (q (q (w 0x1d542cf87570e9e 0x1d6415a875b0656 0x170e0fc85c28767 0x257c0b582390445) (w 0x1024339840508ee 0x163c36180130d5e 0x1d2c2e1874d0abe 0x1c7c22d82b50766)) (q (w 0x1d5417684b90ea2 0xab417a84ff1272 0x1d6c2cf80890ea6 0x164421c875900f6) (w 0x2243a9864307c6 0x1d5c39c874f0b3e 0xbd43ac807b09fe 0xa92009c75b055a))) (q (q (w 0x195c15980898c36 0x5a422d85cf08e2 0x147c294852b0a2e 0x198c35886770fe6) (w 0x10d422c84c70cc2 0xace19584830b36 0x103c3aa82ed07fd 0xb1c1d682b30812)) (q (w 0x1ce43a78751089a 0xab417a87590eae 0xece009875f0eb6 0xf8e2ae84470b1d) (w 0x170e28f845b0a2d 0x1aac33987f308e2 0x1af436186bf0d5e 0x145a309c4830b36)))) (q (q (q (w 0xacc3a846438a7e 0x1d3c44b86b1881e 0x1d7c17a87570e72 0xab43a984430eb2) (w 0x1b0e1d980130eb6 0x1d4442888970565 0x1d5417683ff0812 0x1ce43a783b30d86)) (q (w 0xab417a87590eae 0xece009875f0eb6 0x18c422c83df0fb9 0x19cc35f86af0cb2) (w 0x1b0e195843b0ce2 0x1abc433c1b111c5 0x129c34186ad099a 0x199c28f86b30a8e))) (q (q (w 0x1d3c22d845f0a2e 0x166c27f87570e72 0x1d6c19587590906 0x11c4361858e899b) (w 0x1d64241859b0c26 0x22da309c75b0876 0x1aac22c87f30812 0x1162341c59b0cb2)) (q (w 0x1ab449586af0cba 0x147c288854704e2 0xa1c2c246ad8876 0x1d340d284bf0d5a) (w 0x1afc35e858f0aca 0x35400582ef0d06 0x184c15783ab01b2 0xcac1d683d5099a))))) (q (q (q (q (w 0x1ec21d8751058e 0x120c2cd82ad05ea 0x1d643ad80130ebe 0x22ea356c3b30ec2) (w 0x133430948b785da 0x225c266c751056a 0x1d543af82f50eb2 0x1ab43b088b70ea6)) (q (w 0xecc3b088b70eaa 0x75a1d9c013055a 0x13a42778155098e 0x75e35e86bf0d1a) (w 0x186c32b85eb0b1e 0xacc1df83bd054a 0x1ce43a7840f0aba 0x1d7c241859b0eae))) (q (q (w 0x1a122f5c32b0e3e 0xefc1de86858362 0x1a3434184e909de 0x120c2cd87570e9e) (w 0x1fc42a346838ec2 0x1614204851f08b2 0x120c14386ad8b12 0x163c2b2874d0ec2)) (q (w 0xcac34186bf0d7a 0x22de3ad859b0eb2 0x2c17781a50979 0xabc1d380d901aa) (w 0x195c336845f08e2 0xef437682a50c36 0x22dc1d683c1077e 0x1d3c2c785650e9a)))) (q (q (q (w 0x166c27f87570e72 0x1afc35e86710906 0xbd43ad832b0d06 0x1d443aa85eb0eb2) (w 0x1d6c3af82f5089e 0x17ae2c884390eb2 0x1d5c39c874f0d61 0x10e43af82f50eb2)) (q (w 0xbd43ac8897099a 0x17ac3a9875f0eb6 0x1ec15680130766 0x1a0c2b68458899b) (w 0x200433886bf0cb2 0xad419584711252 0x12e43a8889708b6 0x1d4c266875505da))) (q (q (w 0xecc21c85910bd6 0x4c3af859b0906 0xbd43ac807b0eb6 0x13642c94013855a) (w 0xe9406a86ec8767 0x13ca266c3ad0782 0x240c00945eb893e 0x13642f540138e3e)) (q (w 0x414439874c8bd7 0xd144824105821e 0xe2c24380170692 0x190423884770632) (w 0x198c35f86770c5a 0x116431286610cb2 0x247a30dc2b50b3a 0x23341524641866e))))))) (q (q (q (q (q (q (w 0x1906320871e8cc3 0x1f72358c3c3058d 0x196417386bf0c5a 0x1d8420784590bae) (w 0xcac1d6837d0196 0x1d6c09088e1056a 0x1ce43a784d90ea2 0x1d6403d84ff0eae)) (q (w 0x7a436841218a66 0x198c328487382aa 0x23b409085928ca3 0x4c358875307ae) (w 0x23841be83fe8243 0x108406546638966 0x22de4a4858e8d63 0x4843aa86630b25))) (q (q (w 0x48600985330a2e 0x482331c92f0025 0x198e33183d708a2 0x1d84065837d11c1) (w 0x250a466c5330b32 0x33410e48e3879a 0x157c3a681f90e96 0x1b142fd81eb0b1e)) (q (w 0x8ac23886750d2a 0x238c2a885550902 0x1d4c3a8871f056a 0x1d54358844f0ec2) (w 0x48421c88cd0cc6 0x14cc28b851b08b6 0x486009875900f6 0x175a331c8090eb5)))) (q (q (q (w 0x1d6a33ac40f098a 0x254433a86b18766 0xb1c3a988970ea2 0x13fc3ab87390e9e) (w 0x1d841bf87590242 0x1d6233ac0130a6a 0x198c3ac44f189e2 0x1b1626c88da8cc7)) (q (w 0x1fe63ee87f90fe5 0xe3c11580bb0d1d 0x1a5435586450a96 0xc6431686330d7e) (w 0x1d6c26c88db0642 0x1d4c44b82b50ff2 0xffc1728751058e 0x1d7c03d86750eaa))) (q (q (w 0xdfc28f87590242 0x18ce0098381070a 0xdfc31982c710a1 0x131421a46338026) (w 0x1d5420782b30ceb 0x1d6c1ff832b0906 0x1ce43a784d90966 0x1d7c3a885930eae)) (q (w 0xeb428b87590242 0x4c1be85830ec2 0x184a347c07b0c66 0x145c22d875f112e) (w 0x1d443a982b509b2 0xcac22c46958eb2 0x1d541ff8409112e 0x19c435f86590d2a))))) (q (q (q (q (w 0x1d4c24182b508e2 0x12cc3a882c70eb6 0x4843af875909b2 0x1a3c319851708b6) (w 0x19c621085828c67 0x18ce22686330b25 0x12ec25c805505e5 0x1a5645b82628d1f)) (q (w 0x21463ac864f0eb5 0x120c159832b0ce9 0x24a42b688008567 0x19ca33ac2b50566) (w 0x20063ee8673910a 0x1d52442c75b10a2 0x1d842c186130842 0x1ce43a7875b0cea))) (q (q (w 0x145c22d859d0eae 0x1d82210c759056a 0x184e204840f0b06 0x1d5c39c874f0c36) (w 0x2336481871e916f 0x1d7c3a888970842 0x167431987530872 0x1ec00981210ebe)) (q (w 0x116c17284b88843 0x19d615a86750ff2 0x1d4433a88cd0eb5 0x1d643ab87390e9e) (w 0x1d8444b85910872 0x1d4c210851f0a6a 0x4c3af859d0c66 0xa92210c12100f6)))) (q (q (q (w 0x183c274861d098a 0xb3435f85ed0d1a 0x13c415986bd03ae 0x1d3c2ae840f07c6) (w 0x1d6424187570e72 0x249a0ebc75b0656 0x75c3b085830856 0x1d7c481859d06d6)) (q (w 0x75c38f42b38e3e 0xacc29a87611206 0x1d443aa868f08b6 0x1644210844f0e3e) (w 0x1d7c2ce86330872 0x4c155836b0242 0x23fc1f4401380f6 0xad43ee41218b1e))) (q (q (w 0xace13481a683af 0x259c44b84810a8d 0x29400542cd8ebe 0x113c1d287eb07c7) (w 0x18b435f86ab059a 0xb943a882f30fba 0x15448c82af0eb6 0x164c227839a8843)) (q (w 0x14cc210805505e6 0x145c28f82ab06fe 0x118425c88770a3a 0xe6e00984df00f6) (w 0x11e44b383971245 0xacc2c486430932 0xc0c43b851d00aa 0x118425c839b055a)))))) (q (q (q (q (q (w 0x164c00984df00f6 0x1d82159c01309be 0x16742cc875f0a62 0x4c23085170566) (w 0xace42d838a8027 0xe5e11280250445 0x15521cdc2650e99 0x27c05c44218472)) (q (w 0x187622788d28bdb 0x1fca2bfc3810afd 0x119c245462d8b36 0x14b6235852c8917) (w 0xbaa15dc29b0575 0x5840cf42eb853a 0x1236233848c833f 0x14ba247c467091d))) (q (q (w 0x58c0fa452f88d6 0x5ce0af817283eb 0xd52265c4690995 0xa7c1a74355853e) (w 0xd4614f8350869f 0x11721a9c29f06a5 0x59422f445d82ca 0x18ce2ce88a488bf)) (q (w 0x1b0a33ac43b1221 0xa7448246bd8b3e 0x1b0e14f890a8d7f 0x24a2312c43d0c49) (w 0x167c21a47f38b3e 0x1ab62ce86ac886b 0xa30dc3b50c35 0x16ac00145a98b52)))) (q (q (q (w 0xe2d280028b57 0x5a204dc5b90135 0x172c0b445a58b92 0x17262e681688b73) (w 0x6d20b4c5cf02d1 0x17cc10741b58bba 0x172e30a82a4841f 0xb42152c6190549)) (q (w 0x1b242c742d18c46 0x26e35d809a8b1f 0xb42107c6af041d 0x1acc33342d18d5e) (w 0x16e635a85b88b9b 0x19a22e5c6b50b95 0x1aa400145cf8d52 0x177635486168007))) (q (q (w 0x17522f9c68b0cd5 0x1a2c2e445d58d16 0xa9634582a48b93 0x18a22ddc6570b75) (w 0x195c31e46158cae 0x16a632b85a88c2f 0x176a044c6570111 0x183c2d545db8c1e)) (q (w 0x1176150845c8b57 0x117222fc2a108bd 0x119422f445d88ca 0x16f622585bc88bf) (w 0x186a307c4490c5d 0x220423846198892 0xace159862c8c37 0x2122311c30d09f1))))) (q (q (q (q (w 0x29c42e4629890e 0x152c42d838c8c5f 0x195e1bb88f08c7b 0x199e28c83790a39) (w 0xd92334c2af1231 0x2b41b2466b814e 0x1aa62d5866e8d17 0xa4a357c3431031)) (q (w 0xd0c28d46b38482 0x1aee14385888d6b 0x18f2364c2c30015 0x203418c463d8186) (w 0x130c25c47f989d2 0x21761bc85869033 0xa42440c9190eb1 0xdc1f648a58456))) (q (q (w 0x8bc31e48d38636 0x19fe044867e8c7b 0x122a471c4cf0d1d 0x2a476c5b90cfa) (w 0x23c61d287eb0146 0x220615782b51101 0x100405180530015 0x23fe1d287eb07fe)) (q (w 0x364005490586ae 0xa2c09f48bd917a 0x1314424490b8e12 0x73c2774849898e) (w 0x15341158545052e 0x1aac2a3868d0d56 0x24a613681a69223 0xa4a317c0ad0c5d)))) (q (q (q (w 0x1204279492f846e 0x14d403d8612926b 0xcac3ae87fd055a 0x137c16647fd8eb6) (w 0x1d7442587e908c2 0x1bb4145892e9273 0xbbc364492f82a6 0x137c1b084b91232)) (q (w 0x24e403d801308c2 0x1ff43ae875f0cc6 0x184a331c7510eaa 0x205c418845909a6) (w 0x198c28f875b0656 0x198e3aa87510ffa 0x143c49581a70975 0x184e20486130b12))) (q (q (w 0x22da3fec2e51201 0x143c3ac88db0642 0x1ec3af845b08c2 0x1ff245bc4d90026) (w 0x1a3c25c82ef0c26 0x4c26c8343116e 0x1d743aa875100f6 0x1622309c7610ea6)) (q (w 0x102426a87fd8516 0x22e226ac4110e12 0x136428788db060e 0x12e418088da9203) (w 0xd64156890111b7 0x1d7403d801309b2 0x184e3b086630c26 0x198e204892b0b11))))))))) (q (q (q (q (q (q (q (q (w 0x1d6423084df1101 0x4c1a1838b056a 0x69436489189273 0x1ec43b846109be) (w 0x1ab2364c01306c2 0x1b243ac8483050e 0x196442c89390ea6 0x1d7c3ad832b08b2)) (q (w 0x236c34746ad80f6 0x22e246dc4d900f6 0x236c287890111be 0x1ec00986630d5a) (w 0x1d4430985650e9a 0x184e3ae87610eaa 0x24435f88d30b55 0x254c336845d0a1a))) (q (q (w 0xadc206840b0112 0xe3422c82b50562 0x193431a88310716 0x1b0440b88570d3e) (w 0x1d5c3ad832b1096 0x15843a887390e9e 0x1c22048c753068e 0x10442c486ad8516)) (q (w 0x1162469c4cf0812 0x20c41c583e7062a 0x1b0440b88570c9a 0x244469893b9096) (w 0x15843a88753068e 0x250e00a82ba8123 0x2526195831b0fba 0x1d3413c81a904c9)))) (q (q (q (w 0x149447b858702d2 0x158439c87570a3e 0xf6428348f78812 0x25241f0845d11ee) (w 0x172c044861f0cda 0x13a427684830912 0x102c206874f0eae 0x1a7c2c785b50656)) (q (w 0x1a3440b86351096 0x1ff21f0c5610fee 0xe243af83e10986 0xf8620887090812) (w 0x1d441f088d30eb5 0x122c2a340918122 0x234e439871e87c3 0xc8426784d909f2))) (q (q (w 0x1d8440b883108b2 0x2442b0883f0eb6 0x1d5430987610ea2 0x542d586208123) (w 0xc6c4a4834d006e 0x15841f383eb0fba 0x640a746138656 0x1afc38f806f063a)) (q (w 0x1174283834d07ca 0x184c17380890cda 0x1d5c27485430906 0xed41df87390e9e) (w 0x1a7c2c785c5077a 0x18d4360864d1096 0x15843fb868d102e 0x10b4156406f8656))))) (q (q (q (q (w 0xa2c2c4834d8856 0x1c7c1f2c1510e12 0x188603784c30c27 0x18843ad84cf0c25) (w 0x73c4ad46218ea2 0xcac24184ef11ef 0x1d5422a86209293 0xb941f346218ebe)) (q (w 0x118426f83430972 0x1ec30949518026 0x184e3b086210eba 0x242310c19501f9) (w 0x158440b40918c26 0xc6430f89428c27 0xefc22985cb0636 0x1d74290894e9287))) (q (q (w 0x11724a7c4c300f6 0x81c28485490906 0x2243368169040a 0x15c443684c7098a) (w 0x1fa443483bf077a 0x212c360883f0d3e 0x8b410e42058a42 0x1afc0b4808f012a)) (q (w 0x11cc26382b902e6 0x120c22f84e909e2 0x2243ac85d30cda 0xb9c4a883e90b96) (w 0x19342d883bf077a 0x20fc09585ff11aa 0x163c42586c1122a 0x4c1a1894f0656)))) (q (q (q (w 0x15743ad82050eba 0x1d5c3a78739081e 0x103c102412b8ebe 0x253c1eb8090929f) (w 0x1d5c3a787390ebe 0xa2c29d858492a3 0xf5c4aac8c50862 0xaa4153876109fe)) (q (w 0x1d3c39c894f0986 0x20fc03789510eae 0xa2c14a406f8ebe 0x231426184ed039e) (w 0xaa448a85b109fe 0x1c24204832b12a2 0x253c3b0806f0822 0x1d5c3a787390ebe))) (q (q (w 0xe84053836880df 0xaa44aa43698752 0x1d8404884cf054e 0xa642408606929f) (w 0x9e438f887309ea 0x14842b8886d0986 0x212c3f484ff129e 0x13643af86c110d2)) (q (w 0x21b40d984ca8c0f 0x181c3ad44cb8ae2 0x136c24984788c0f 0xf5c303494f857a) (w 0x7a414a460780de 0x1b44384828b12a3 0x14224aac15b02ae 0x103c490495f88ba)))))) (q (q (q (q (q (w 0x24415488c49243 0x102427f83d7099e 0x1d6c303840f0ec2 0xaf423c406f80de) (w 0x25a623084df0c0f 0x13a424084830eb2 0x25ae19589150b62 0x24be0a8892f0e11)) (q (w 0x25b6261896b00f5 0xa54173810507d5 0x13bc0e7871f0d06 0x1d8423087590906) (w 0x16c4360864d0fee 0x4163ad832b122a 0x137c341c9490eb1 0x24415381050d1e))) (q (q (w 0x1bb41eb89150b62 0x225c3ad896d0782 0x4163af806f0eba 0x5a4295822d0a91) (w 0x120c15c847302e6 0x1ce43ab875909e2 0x1d6c42587e911aa 0x118426f868e9293)) (q (w 0x174c336845f1292 0x131c26285cb0112 0x4ac153896b0986 0xefc1eb874f0eae) (w 0x1bc3ae8897077a 0x416082875b0ebe 0x253a095c2a70d1d 0x90414c45d388c2)))) (q (q (q (w 0x253e38f88731293 0x253a1a9c09706a5 0x1b04434857704f2 0x1bb426787610986) (w 0xb4c279494f8782 0x1904156496b85ae 0x190600986c506b2 0x25b627c82dd09e9)) (q (w 0x1d7426c864111a6 0x1bc44b8105129e 0x174c03d41058ebe 0x19d41a983e68c83) (w 0x1fb626f87ec86a7 0x41441f494f8902 0x25c60f484fa92df 0x117c18a84710902))) (q (q (w 0x1b4431d866d06a6 0xc8c19682a50112 0x15c422c85290642 0x235432688691062) (w 0xb2c42586c1102e 0x190403d87610eb2 0x1d3c3ab84d9099e 0xc5626183890eba)) (q (w 0x11641a9c3210d89 0x41418a88171062 0x25bc3ad806f0ebe 0x19062308642862b) (w 0x16841f58037063d 0xe3c23b80170d7e 0x2242f8866d08be 0x18d441884590646))))) (q (q (q (q (w 0x205c42b88d50c9a 0xd141a4884b0d82 0x1d6400bc2b51276 0x1ec15482cb0c82) (w 0x1ce43a78757099e 0x25bc3ad806f0eba 0xc543a9893b0686 0x4418f4037820a)) (q (w 0x1d621a4c2b7071e 0xb2c347801708c2 0x1d5c26c8013054e 0x1d741eb87390e9e) (w 0x1d4c01b893b0686 0x1d6c082806f062a 0x118425c401792de 0x5a082c4df006f))) (q (q (w 0x25a403d431588aa 0x1d6426184e90902 0xb9433487dc88ab 0x19a626f84610972) (w 0x1d6c195875908aa 0x1534104852c88ab 0x1154241862d1277 0x24416582a50d46)) (q (w 0x24543f486350b62 0x1d5c3ad884b102e 0x10341eb875f0e9e 0x1d7400b840f0816) (w 0x145a22ac31500de 0x151a4b4c53506b2 0xa2c14c493b9276 0x115449087fc92df)))) (q (q (q (w 0x1d8420887090812 0x1f72208c017081e 0x1d6222ac38b07b2 0x120415a875d0fda) (w 0xac415286a31276 0x1fa431a8455055e 0x1d5c425881710ae 0x102c207840d0e9e)) (q (w 0x136c23088e288ab 0x1d741eb875909aa 0x10443a984550eb6 0x1d843af806f062a) (w 0xe6a26ac017081e 0x133c2c4866304f2 0xc7c19386c30072 0xf641ee83490632))) (q (q (w 0x16d442b86350716 0xad42c7884b102e 0x1d4c22a875b09aa 0x1d7c39c87570822) (w 0x103c3b0840d0812 0x5e18a806f002e 0x5ca037c17d044d 0x11d42a6800f042e)) (q (w 0xc9c24382d1063a 0x1d3c3ab85d5054a 0xa4a007c7e911aa 0x15cc0b9c22b04f2) (w 0x18ec1aa852111fa 0x133c3b08419001e 0x18d436088690986 0xe3c049836f102e))))))) (q (q (q (q (q (q (w 0xad442588570716 0xbf417c8318842f 0x13d40f3833c85a3 0xaa415584d909e6) (w 0x147c2a38481118a 0x16aa0f3c75f0b06 0xc7418c803b0022 0xe2c0498353062b)) (q (w 0x1d4c15a8897071e 0x121c4a9874f0e72 0x79c3b085210a8e 0x3c31d835509fe) (w 0xdbc049821705a2 0x1fa431a838b071e 0xad4425881710ae 0x5c3af874f0eae))) (q (q (w 0x3e44b87530812 0x124c32086af0fd9 0x24c1aa42178552 0x1ea1a4c38b071e) (w 0x85e3ac875d042e 0x19f410b852107c1 0x133c3b084150b96 0x1d3c3ab83270646)) (q (w 0x139444b87530ebe 0x212c3f48857001e 0x56446886d0842f 0xc521a9c9550dda) (w 0xac41c5838f0696 0x107c32986550bba 0x52e0a5871e8697 0x24c1aa83150c7d)))) (q (q (q (w 0x241a18ac38b071e 0x212c3f4834308c2 0x1fb21cdc2af0eba 0xabc1ecc07b0926) (w 0x1ce43a7875d062a 0x18d442588570eb2 0x234c14c4411902e 0x23f42b9822b04f2)) (q (w 0x1d8420a84110a42 0x5c3af8217099e 0x21a400788970ea6 0xc5210bc4c30d82) (w 0xf82208c3270562 0xda1f0c84b0fd2 0xe340a5831b05ca 0x18e41a484570736))) (q (q (w 0x1d6426d87570be2 0x205c31a84110eba 0x1d3c39c884b10ae 0x52c1cd838c8823) (w 0xbf417c82d10636 0x215c3ac84db0822 0xbf640b86351096 0xe6e2e5867d07c1)) (q (w 0xac41c7814b0639 0x1064290839b064e 0xbf427f81e70ec2 0x5c3af874f0eae) (w 0x139444b87530812 0x212c3f48857001e 0xbf610b88170c6a 0x13d41f0c18508f9))))) (q (q (q (q (w 0xe2c2a382af0902 0x85c17e836f06e6 0x1d7c42588570fd2 0x1d6426d88970ea6) (w 0x25ac3f6400f801e 0x14d417682ad092a 0x136c2678583006e 0xbf63308348842f)) (q (w 0x18ec00982cb0549 0x1d5c1c583490686 0x4a1a4c75d0e9e 0x2a208c2ad06b6) (w 0x234c27a44558582 0x6bc2b944d589b6 0x5a426385d589da 0x19b422e85090406))) (q (q (w 0x23f42a384890112 0x212c3f4869f0a42 0x24542d886c110d2 0x13a42b685468c77) (w 0xd2415787ec8cab 0x1d3c3ab863b0eba 0x1d6442588570e72 0x195424084830eb6)) (q (w 0x212c3f48419082a 0x1d6c19589150b62 0x56449b86d08cc3 0x13b40e7896e8cfb) (w 0xd2c361c2ff0d5f 0x1d5c115867d0e12 0x1d8419587390e9e 0x1d5c4a2834a91a3)))) (q (q (q (w 0x11f21a5c7390e9e 0x140c10e874b02fa 0xc6c157814b071a 0xd2c26f82f905a2) (w 0x23443fd854d0902 0x1fa442b858f0bfe 0x24542d886351096 0x1bb20a5c32b102e)) (q (w 0x2ec073822b01fa 0xb8416f838d0a9a 0x241c23c83430902 0xc5423082af1272) (w 0x1d3c26f814b0eba 0x212c3f488570e72 0x1d6c19588170c6a 0x1d4c44b800f0cc2))) (q (q (w 0x107a0a5c0170ebe 0x1d62170c5dd0ca6 0x140418a414b8296 0xad431684f10716) (w 0x1ce43a7814b08da 0x225c3a980170ebe 0x212c3f488570656 0x3c3ad88170c6a)) (q (w 0x1fec115893c8297 0x52c20b83730e12 0x225c00786610ec2 0x3e00b875f0ea6) (w 0x1424283809906a1 0xd742e980128133 0xbb43f788f08297 0x113c1ff840105e2)))))) (q (q (q (q (q (w 0x134417684b88697 0xb0c46b847c883f 0x100417881170016 0x241223cc44f07fe) (w 0x133c45c88c506fe 0x134444d44f1889e 0x11e626d84d508f2 0xffc201835f1079)) (q (w 0x120423c44d5889e 0x14841cd85470596 0x212c3f4874f0eae 0xeaa23cc46d09ca) (w 0x52c3ae450181b2 0x3c204875f08f2 0x105420c80170eaa 0xa5a0a5c41d0e12))) (q (q (w 0xec175447983d2 0x11bc2e9c31d0632 0x189c31c84570132 0x151c24385dd0be2) (w 0x1a7c3a787570a42 0x205c31a884b0fd2 0x1bb2237c4150832 0xc640a982af0a02)) (q (w 0x45c38f800b08ae 0xffc20082e500a6 0x1c24227840906ba 0x11bc1cd4487883a) (w 0x1d3c3ab83270656 0xe6e29084150832 0x1d7c0a5846f0eb1 0x18d4243875d0712)))) (q (q (q (w 0x5c3aa800f102e 0x1d6c316863a8297 0x1d74290839b0296 0x1d5c20c8415090e) (w 0x1d543af87390e9e 0x1fa40078389002e 0x52e40b86351096 0x10240f3c4cf03cd)) (q (w 0x52c3b0884b0fd2 0x1b0c170439b89fe 0x8ac244867d0e12 0x1d3c3ab87fb0a8e) (w 0x24542d8884b0fd2 0x251435642e18ec2 0x1024170851f0b0e 0x1aba170c32b0ec2))) (q (q (w 0x2314384822b0986 0xb841b584171146 0x13fc1cd875b0656 0x212c3f484090ebe) (w 0x52c3b089150b62 0x136441242e1802e 0x24ec20bc4810737 0x1d3c3ab80890d4a)) (q (w 0x105c2a3446f8ec2 0xc8c3ad846f06e6 0x1d7c19083270656 0x36448d43738ec2) (w 0x11be1d584178af2 0xdcc18c8487855e 0xffc20082e500a6 0x52c170875d06ba))))) (q (q (q (q (w 0x212c40b87e90c6a 0x1d54007844f0812 0xaf440d414b802e 0xbb417882ad0016) (w 0xd7c00542e1889e 0xbb4227834b1036 0x36426a437385e2 0x174c15783a906e6)) (q (w 0x17743138453089e 0xefc1de874f0eae 0x10241d683c10dda 0x107438484190eaa) (w 0xaea20ec8170c6a 0x189c17585d30002 0x172c2ee89430c3e 0x622983bd077e))) (q (q (w 0x1c24157881b09a9 0x417a841b05a2 0x1d5c1a5835f05c2 0xf0437683890e9e) (w 0x113c1d68759120a 0x205c31a84090eaa 0x5c007875f0296 0x13bc17f86848003)) (q (w 0x100215dc48309d2 0x12ec1bc82f11252 0x22e446285890972 0xaec3ad84d9099e) (w 0x10243af874f0eae 0x423684630ec2 0x13fc20e89150b62 0x5c3aa800f089e)))) (q (q (q (w 0x52c22983bd077e 0xd7447f40018ebe 0x43ae441b889e 0x3c0a583ad0836) (w 0x600b87550812 0x8ac13c81e90531 0x23f4290886d001f 0x52c0f387608297)) (q (w 0x20c422c832d0da2 0x1b0440b87e910d2 0x20fc3ad875f1096 0x251a0f3c4ff0002) (w 0x10763b082998852 0x116419686d10296 0x1b0440b88691062 0x5c3aa875f03ce))) (q (q (w 0x52e000883f0eb6 0x6cc10382cb11d9 0x15d42a3854b059a 0x1d7c39c87570ae2) (w 0xbb420841e78eb2 0x1fb41ec8493006e 0x13404286d0859b 0x1164005832d008e)) (q (w 0x197416c82d30582 0xdc260885700f6 0xd0c1b183f30716 0xd22229c2af08c2) (w 0xb340f382af0a52 0x1d4c3aa875f08c2 0x1d6c3ac84db0eba 0x215c0a5883f002e)))))))) (q (q (q (q (q (q (w 0x1b04434884b0fd2 0x205c41884590646 0x3c2ba41e78002 0x3e36088690ff6) (w 0xad4007852905f9 0x1d7c3a7875703ce 0x20fc3ad8753002e 0xc9c42588570296)) (q (w 0x116419686d10646 0x3e00088171062 0x52e33e893d0e11 0x8ac3fd851f1171) (w 0x20fc3ad87610296 0x10a41a987088297 0x1d6c00787610296 0x5c3aa875f107e))) (q (q (w 0x46c21b400f8002 0x113c1d9414b8c3a 0x441f875b03cf 0x3e00b8755001e) (w 0xbf632082a90025 0xaf43f682df0741 0x7cc45743238026 0x47c384874d0502)) (q (w 0x1d2c20381010236 0x1fac00580db05e2 0x113c1d684cd074a 0xd2629083c10dda) (w 0x117426585b70131 0x17c433686870c72 0xce448f40998112 0x124c01a82e30e3e)))) (q (q (q (w 0x26417a82ad057a 0x1d3c3ab834906ae 0xef41da83bf075a 0x13941e086ed0eaa) (w 0xd63ae846d0a42 0x243c00582bf06e5 0x1bb41a4835f07e6 0x12e417882ed0782)) (q (w 0x14842b884c309b2 0xd423186c110d2 0x52a01ac7550eba 0x4c17882a70552) (w 0x1fac005809986ba 0xd41ae841b099a 0x113c1d680010ace 0x3c00b8755112e))) (q (q (w 0xf844b640358ebe 0x13c443282bd0926 0x16220a5c4cf09b2 0xe8a1a4c4011252) (w 0xd24432896b117a 0xfcc4624349889e 0xbb4178834906ae 0x52c23184b90976)) (q (w 0x225c1d684d9099e 0x1d7c00783c10dda 0xd43b080170eaa 0xb4c16b839a8297) (w 0xd7420d83a110ca 0xeb401a87610296 0x5c3aa8897089e 0xaf44324035801e))))) (q (q (q (q (w 0x52e22783a10696 0x13a415684810c0d 0x137c25c84c309a6 0x130c14c88c48693) (w 0x116c283854309d2 0xd7c1ab82e10692 0x1bb41d6814b0686 0x225c3ae875f0782)) (q (w 0x1d5c10287610d06 0x5c3aa87390e9e 0x1d7c00783c10dda 0x24542d8884b0d3e) (w 0xd43ad832b0002 0x16c0a040018eba 0x1c2408d861c8297 0x1c7c3ee815105ca))) (q (q (w 0xe941d08417055e 0x205c31a800106ba 0x113c1d680350eb6 0x3c00b8755112e) (w 0x3e4b284008003 0x5e08f82f10805 0x1d8401ac2870d65 0x8162b1874d0ab6)) (q (w 0x1d7214cc5ed01f5 0x54c3768001040a 0xd437642058e3e 0x3a01ac71f02a6) (w 0x21642fe838d0686 0x69422a42e18cb2 0x118401b84c100f6 0x1154208434989be)))) (q (q (q (w 0x1d341a482ed05e2 0x1d8417e855f06c6 0x85e26f82cd042e 0xdc03d82a709ad) (w 0x216c2a3434989be 0x11640668569071a 0x60c3a582e10e3e 0xb043f6847f0902)) (q (w 0xbb417884110016 0xd8c3a6834907ee 0x1d8417e855f0686 0x118444b87530ebe) (w 0x85c3ad832b09be 0x11fa10bc001040a 0x7ec00581830582 0x242a0c1c4df08c2))) (q (q (w 0x1474054809f02a2 0x14420242e188c2 0x60c002864b05e2 0x4c28e82e103fe) (w 0x253a0c1c71f08c2 0x16c41c584e9055e 0xb8632c865f10b2 0x11c0a888270e11)) (q (w 0xfdc1fc84c1034e 0x11844b1871f0306 0x81410b803509be 0xdc1ec8348806b) (w 0x1d4c17e83f308a6 0x60e20484df112e 0x85e23f82d708f5 0x15ec01b83f10b25)))))) (q (q (q (q (w 0xb5e23084df0a2e 0x12043ad832b0869 0xdc3f682cd0986 0x60c16b83f308a6) (w 0x1d4c26f80350812 0xe6a01ac205112e 0xc84195875b0942 0x1d6c24189108307)) (q (w 0x3341c788cd10b2 0x1c7c0c1892f0e96 0x1d342af87610026 0x3c166c759056a) (w 0x1d4c44b8205006a 0x14fa16bc75f0002 0x146c00982a9125e 0x81401a82cd03f2))) (q (q (w 0x1d7c0008753112e 0x24d423842fd8e3e 0xaa4321845b095a 0x133c2c443498026) (w 0xc841a482870697 0xb940eb83190eb6 0x20cc4028957080a 0x1d2c066838f0c8a)) (q (w 0xb5c2c8871f05fa 0x225c000875f059a 0xd43ac82b5040a 0xdc431642cd8ea6) (w 0x21643f483150716 0x116432c865d10f2 0x9ca16bc2b50656 0x146c21b857f023a)))) (q (q (q (w 0x4c0fc82a70552 0xbf63b0855f0e9a 0x10241a4c2d70d61 0xf5c27f80350eb2) (w 0x1ce43af8753112e 0xd4e16682050e9e 0x11c4240887309f5 0xc84321880508b6)) (q (w 0xe3c31282a90c8a 0xbf43a580cd0026 0xbf620488970ea6 0x1c7c17e8429124d) (w 0xb5c3ad83530b22 0x1ce43a782cd0812 0xf5c44b80010ebe 0x1d6415a820509fe))) (w 0x166c753006a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74959820859572488577343534),(1,14647012050793696149510),(7,67103500542408131064741934),(9,1094490171595145262),(11,999920078253678731),(26,5030609576200348724887126933102638),(27,1094505567174320330),(55,127005942538390),(61,1094505015002120238),(68,14942313105852063088706),(72,614084153322198939836036661294),(76,623995230197820534378716028974),(77,126033542186047456325828627),(101,1139547611231781084),(130,133606502359242),(144,38690127656611067336474650),(145,119859250954395),(146,1753183),(149,1071986468854644937),(165,8117414155484147097739),(180,1819509228529090594),(185,499769),(189,76171108353380844201148551),(193,9334957820485082669102),(207,1342104577746755594),(208,1071986467243778223),(218,124523344187269095199424524),(228,8781713125366574694539),(235,12322934004626561294410),(237,7674633744322086928520),(243,16175030487),(250,11289920815357093109778),(251,842274297670213779),(258,74962329823935394470289454),(263,127243722429311588778786836),(267,1071983720075436198),(276,1094477526070509718),(307,38690127656592922642825242),(311,13097638698481107927106),(332,534854176828931903333271257224),(338,14794739153262386675778),(345,2454458798286921186300601679102022),(349,4103511361706986564569685700215325154739814466),(355,8486502191785355919560),(358,5030579864128101027289653209325614),(360,12322848430735546228806),(363,11693362448919271199038892560811713239319258349602),(368,480519082078290642479656648335246725103696),(373,1486237360156401674),(394,31243321877580584061201579937868077580969868541986),(401,73450766937268105046769710),(420,1360986254240138290618998571481374201686802300478505205794),(421,139104395952316),(422,139103053611165),(423,12470512453668972429395),(424,12470404365078758055954),(426,12470512453668838203410),(436,73148203422957272563351750),(459,101167352135815),(461,139104396050640),(473,1974494),(497,98416425255046),(498,9335115460771932651551),(506,8154447284909110681770),(509,4929214864783433979889494328443015),(520,8966104020304845455406),(525,1094495670428696791),(526,995415925850079278),(527,1085498367248392397),(528,136905573990583),(537,138553297944732),(538,34156139369259239916372048),(544,95),(550,11677720622),(558,23757373539),(559,23757471843),(567,67103316034428399380414510),(572,16174743697),(579,67103316034415202824413230),(581,1621357445551800392),(582,1621361843598311496),(583,1621361844068098120),(595,39881505258598139833486266248712544302),(614,549710364953929346488751300654),(632,76473708765689470978318551),(662,13724936101522781667380),(663,13724936103172250435636),(703,136355885326525),(711,237503102533726),(720,14351864145614343323654),(721,114856992344515369245704252),(722,1747451634491162658),(723,282280554242613596177798807570),(724,14942159955973048975366),(725,15089733908562725388294),(726,1842027226665943074),(727,1896072624640409638),(728,3481969),(729,3514655),(730,3547451),(732,1769969632628015138),(733,3318039),(734,38690127629586719383674911),(735,2810143),(736,2482463),(737,133604756594787),(738,3547423),(740,1805998429646979106),(742,3187043),(743,3252579),(744,1139547611231617208),(745,827043686091145484349154623558),(746,63145794043468081268095189159235944493),(747,11693284394948285278327231313685731600610206695458),(748,1094477525802115206),(749,3350827),(750,14647165200672710262850),(751,3383599),(754,166584602542174),(756,11179303431549678649392),(757,136905372827856),(759,3186995),(760,14315123807345938333762),(761,3285347),(762,3383607),(764,1400645325454360590),(767,3547447),(772,3416379),(773,114856697196610189892747324),(775,279807093713012223592475803727),(776,38690127656591273710993430),(777,1927611016977039451),(778,3318091),(779,3318099),(780,164713781428663571529655473856521785851938),(781,1544791853705740358),(782,1094495120404332698),(784,1049457472782409878),(785,8892402621749313249456),(786,38689020824942297481789462),(788,20106703344301110340738612848971055138),(790,13872496542763753201752),(791,14161469587),(793,1693419988129865753),(794,3514703),(798,2596448045819238029366478682644505),(801,9298276039463033012434),(803,3514711),(805,601708682786809135113253732398),(806,3416411),(807,13208413754460270772294),(808,3514715),(810,62481180045575623294736281733985665104),(811,133605831188693),(817,76473265796096880280297518),(819,133605831123122),(820,12323519545705306660943),(821,981902380739747991),(824,1139544861982810325),(825,2941263),(826,1558314196654440474),(831,13318999627365622546498),(837,981902380739748019),(839,1071986468854644940),(841,202868486258782),(842,38690127656593473002684442),(845,15200693644016407478328),(846,3416435),(847,3449203),(852,13097485548602093813766),(857,1540249),(858,134156727500883),(860,130857722011691),(861,139104060407995),(862,108505630718411892557733958),(863,2028466290842674116885172300431366),(864,228707009511518),(866,16175169744),(867,1908912),(868,73450766905734659774464046),(1004,1639378441399271468),(1005,1504246261309063238),(1006,1504264403250921542),(1007,196819561537603),(1008,196819561537571),(1009,119311240405196),(1010,3383655),(1011,16711876792),(1012,3449209),(1013,999917878962176135),(1014,133606233923782),(1015,119311441690777),(1016,3088737),(1017,36574175493948582075686982),(1018,8486484160886587252763),(1019,227057742069854),(1020,2596428236361126785952045410631750),(1021,38690127778221451616387128),(1022,139104060407965),(1023,3088743),(1024,1616854393935183942),(1025,131951059673118),(1026,3481959),(1027,100617260687510),(1028,316949526759190142087810760792),(1029,119311240405195),(1030,3023183),(1031,1094475876802961555),(1032,1071959527396786318),(1033,9039999101684854448330),(1034,3023151),(1035,235304079278174),(1036,130857051963501),(1037,8191322754810400415879),(1038,14631485535),(1039,1094477525801844870),(1040,999917328803635350),(1041,3023207),(1044,1121523864993988761),(1045,1139547611231568050),(1046,103914385932346),(1047,103914385932318),(1048,3514721),(1049,3481935),(1050,93693927983656080322551830),(1051,1974456),(1052,2744623),(1053,3449143),(1055,38690127742180559835299919),(1056,3383643),(1057,1135026965348048954),(1058,707150362641645626),(1059,138550948855964),(1060,2535581007852255610590876081225762),(1061,230906032767070),(1062,8966117539351138853062),(1063,3481903),(1064,886437612163795121346842247214),(1065,11585361489697134043162),(1066,1292563332980850710),(1067,3449175),(1068,3383639),(1070,1139531666299707580),(1071,16712106216),(1072,38690127656586875127513102),(1073,3547439),(1074,139103053766856),(1075,126941933934985621245919277),(1076,3416445),(1077,1409681662438375458),(1078,114852675792886374056296508),(1079,136903694680231),(1080,103366643826827),(1082,16712106089),(1083,133606502359210),(1084,3383631),(1085,9187528005075795230806),(1086,16644055070),(1087,136351656714294),(1088,71939424979065921832804398),(1089,121508719681685),(1090,4868347809887209883372199875231790),(1091,1135007723424800798),(1092,13208413754460270542886),(1093,8080597228530393317516),(1094,136354877939814),(1095,1035930179346415643),(1096,1950088878576943126),(1097,16644964481),(1098,1085498366644265136),(1099,1117010367009726510),(1100,138554573168849),(1102,2028448957264014187361744988487686),(1103,247607957051759257103510880262),(1104,13873000952519625441336),(1106,12617908281),(1107,1135043453391888414),(1108,8191327264458147020871),(1109,684613667639451678),(1110,13208332681418425950255),(1112,130857051578507),(1113,130857051480203),(1114,1139543212849643690),(1115,2765623199126042396966142522043352359016980526),(1116,139104597450972),(1117,9335052420824927125704),(1119,7969930299079226622057),(1120,1526775252750008354),(1121,139102986403957),(1122,9335169527061367455956),(1123,94905178363249321801343002),(1124,79724123619464),(1125,11437445227251558137903),(1126,16174661678),(1127,3187019),(1130,3449191),(1132,121510599164104),(1133,73451135890165626343637038),(1134,130855441088621),(1135,121510196510920),(1136,16712106200),(1138,2028404386284037923462672724082694),(1139,16616688732438838669019731254072066058),(1140,188),(1141,136905573728361),(1143,1139532766213939354),(1145,16712007896),(1146,136905573982409),(1147,1253425),(1148,999919527894032538),(1149,1094498968359362743),(1150,316950433490470860304155344952),(1152,76473524293742385946058957),(1153,132502828466207),(1156,132507124990184),(1158,856691382891383663475881893919),(1161,1139541562776723658),(1162,233105056022622),(1163,1071984819922813126),(1164,130857387704518),(1166,316946806196426614562297086022),(1169,1121527164602958040),(1170,95667712540701),(1173,6973711528656282279982),(1174,1121527164602958007),(1176,13577380161132188991567),(1177,8965923859825129767046),(1179,1507473),(1181,7627107077052457967525339046019156),(1182,16980050077),(1183,209465556025438),(1184,12282175623),(1186,11677319197),(1187,11678220334),(1188,12617908377),(1189,69521204589670402100478086),(1190,12550865053),(1192,16174776465),(1193,15052993570294320398402),(1196,16979828889),(1197,1441945),(1198,14647165203422227562562),(1199,111838699158660318954831922),(1200,1121529913851830488),(1201,1892574),(1203,8781695141208057888968),(1204,1139544311555875029),(1205,1085498367919333575),(1206,1085498367919333552),(1208,1085498367650955409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569663,get4 s2569663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac241865505ad 0x1d3c3b088cd0eb6 0x13fc1eb875f0e72 0x1aac32285b1040a) (w 0xb341a1838b10b2 0xd43ac82b5112e 0x60c18c42fd8ea6 0x100c47782e50822)) (q (w 0x204c45c4353856a 0x174a1b9c4d9099e 0x117c168866d0c2a 0x1d6c428832b05ae) (w 0x1d3c1a983fd06e6 0x20cc27f83d70e72 0xd0c1c58645100a 0x13a2168c759056a))) (q (q (w 0xcac241845b1032 0x1d641b9875b10a2 0xbf4168859107ee 0x16c440282050ebe) (w 0xb341a1838b0c8a 0xd43ac82b5112e 0xfbc1a442d18ea6 0x1d6416682d10812)) (q (w 0xf5c10284ff006a 0x1d4c3af87390e9e 0x18643ac4035912e 0x1a3c4b1845b040b) (w 0x136426786630306 0x1d5439c874f0eae 0x1fc449d42cd854e 0x15841ed834508b2)))) (q (q (q (w 0x24ac22c42d18aba 0x147c261865d0b16 0xe2c159860f10ae 0x117c2e686a105a2) (w 0xad424186bd08e2 0x1d6c19589630eb2 0x15943a68013059a 0x15743b085610eba)) (q (w 0x22dc46d42b38eaa 0x225c3a9875f059a 0x15843ae85650e9a 0xd43aa855d0ec2) (w 0xf7c22c42cd8002 0x215c419865d0632 0x1d62168c38b0c8a 0xcac1688963056a))) (q (q (w 0xacc1a182cd0eb6 0x225c3a980010ebe 0x812159c0350eaa 0x1a3c331845b08c2) (w 0x1d5439c874f0eae 0x176432542058b22 0x85c0fe817f0016 0x4c2c884610a3a)) (q (w 0x120c2e1891c859b 0xb343ac84a7056a 0x81426184cf0eb6 0x60e00982a70306) (w 0x22e4287812b11b5 0x1184440412b899e 0xcac16882b50eb2 0x60c1a1812b0eb6))))) (q (q (q (q (w 0x1d4c3af82b30b22 0x1d742b2874d112e 0x1d542ae87610ac2 0x145a095c001006a) (w 0x60e23086690af6 0x1d642eb82e703ad 0x116432c88790306 0x1d5c1d9875b0656)) (q (w 0x225c3a987390e9e 0x15743b085610eba 0x102400080350eaa 0xc0c34741838256) (w 0xb82102c461006e 0x1d6426f82050986 0xcac22c82d1056a 0x60c1a183b30eb6))) (q (q (w 0x15843ae88970ea6 0x102400080350eaa 0xd601a84510256 0x251a007c44f001d) (w 0x129c28f85870512 0x258c3af88c50986 0x1d34278800f06ae 0x156c3b0844f0ac6)) (q (w 0x4ae00080350eba 0x134c15682bf0751 0x2c1d6855b0ec2 0x113c2b1874d002e) (w 0x2c06c88c50eba 0x1bb4007835f06ae 0x1d3400b812b0782 0x1d742ad85630ec2)))) (q (q (q (w 0xd422780010ebe 0x4c16a846e801f 0x106c20083ff00a6 0xd4227800f06ba) (w 0x5e4b583a0801f 0x1a9c3ec82a31275 0x6c410485ad0d12 0x1fa4277862d0a9a)) (q (w 0x10d432f865d0b62 0x1072095c48308b2 0xb7c1cd41838abe 0x156c20e42a385b6) (w 0xace000800f0eba 0x9de15f881f04ed 0xe8416d82df09e5 0x187425b84ad04ee))) (q (q (w 0xaa43218437023a 0x4c26c8099054e 0x5a13bc35d089e 0x5e26c84cf0546) (w 0xd74227827710ca 0xb94243888484ef 0x10dc22d811d0c3a 0x26415382a90c86)) (q (w 0x113c3af80130646 0xf24492409986ba 0x1d5c09542a38742 0x1d6c3ac832b0e72) (w 0x47c178861c859b 0xaf416684cd0016 0x10a438482a3057e 0x9dc04c856710ca)))))) (q (q (q (q (q (w 0x1d3415984ff06ba 0x113c00784090306 0x3e01a80010ebe 0x1a4435287e91275) (w 0x103420582bb0112 0x9ba04cc4830256 0x1fcc3fc845f05ce 0x1aea0c1c32b0906)) (q (w 0x219a137c1830986 0x9de42887d911aa 0xa8e15e849b0fd9 0x46402d82890281) (w 0x25140aa87090da2 0x15743b085650e9a 0x35406c800b0e3e 0x3f2159c3c10dda))) (q (q (w 0xbe01782bb8482 0x1b4441681190295 0x2c4a281550e12 0x15742b2874d005e) (w 0x1d7438f83a706c2 0x9ba0a5c7550ac2 0x1bb4159814b055e 0x2641d683bd0782)) (q (w 0x24416582a30eb2 0x1d5c466875b0656 0x1d343af87390e9e 0x1d742ae87610aca) (w 0x400787550ac2 0x24041564091806a 0x133c00988db06b2 0x52e28785848133)))) (q (q (q (w 0x5c218868f0512 0x133c04c82a70552 0x10b44a3409989b2 0x1d840098359055a) (w 0x46413a426f8eba 0x206c00582b3834a 0xf041d086ed06c2 0x1d64144812b075a)) (q (w 0xa9c15482a30862 0x1d7c39c875704de 0x1d8404c875b0812 0x117c13b426f8eba) (w 0x60c044866d0d0e 0x120c1df83bd05ea 0xd643ac82cd055a 0x1d3c3ab80130d92))) (q (q (w 0x15943a6855d0ebe 0x1d6c19585610eba 0x60e14482b28027 0x60c00583610999) (w 0xa8c15f8431059a 0xabc00982a70552 0x2643ad832b04de 0x1d842b2874d0ebe)) (q (w 0x1d542b0875d0aba 0x102401a8001001e 0x1ec1f240138122 0x15743b085610eba) (w 0x1c7c000800f0eaa 0x36406a800a80f7 0x45405980ae8133 0xe9c15f800b103e))))) (q (q (q (q (w 0xeb41e086ed0132 0x240c3ad832b0256 0x10243af87390eae 0x1d7415187590e3e) (w 0xa2415980350ac2 0xa9c218855d0ec2 0x1d34048807b0552 0x400787550aca)) (q (w 0x2be0a5868e8133 0x4ac1e0802f0dd9 0x2bc267875b0656 0xd841ce83930016) (w 0x1d6414482b30132 0xa9c15482a30862 0x1024009859100f6 0x1d343ae87610122))) (q (q (w 0x1d542b285610aba 0x1d5c0008035001e 0xd9a000c75f0e72 0x214a007c4030156) (w 0x4e200851b0202 0xbe179800906c9 0xd629585291091 0xa4c07e888301fd)) (q (w 0x24626284e880f7 0x26615482bd06d1 0x4ae20083430a15 0x88a0a5c5630fed) (w 0x664130418383f2 0x109c21182ac84df 0x12e418684d684ef 0xb3633f848c8567)))) (q (q (q (w 0xb461e383c30559 0x130416bc051034d 0x10541d7845885c3 0xf3c1e682ac85cf) (w 0xc8e122893685fb 0x5540a986d10dda 0xa5a000c71f0002 0xc1c3f14345848a)) (q (w 0x3c1ff434986fa 0xd4e1228292801f 0x16241afc4d30559 0xdce122855886d3) (w 0x244a08bc1170801 0x9b425f439385da 0xbb447784d30b12 0x118a136c3930b22))) (q (q (w 0x2194065439d89be 0xe8e18382ac8743 0x14621d3c1f904e5 0xab21d4c5170d16) (w 0x14dc47043af89a2 0xf661bc82ac8787 0x21b21edc2770805 0x8e414943df8a42)) (q (w 0xf96299851687c3 0x24221fcc35b0a2d 0xc0c46f43fd892a 0x103604486a48817) (w 0x152208bc363022d 0xd1c1c644118416 0x60008750882f 0x1d7c24f84cf1211))))))) (q (q (q (q (q (q (w 0x1d842cf875b0b3a 0x167c3ad84d90b32 0x108e2da8264883b 0x13ca000c41d0001) (w 0x14f220ec2ad061a 0x246221ac55306fe 0x29c005445388c2 0x11842604455804a)) (q (w 0x121e244884888df 0x16aa246c55f0ec5 0x2432249c10b021a 0xdd428b44a18aca) (w 0x12de23084a786fe 0x132e20180ab07fd 0x24ea266c3750cd5 0x54c390440d881a))) (q (q (w 0x13960f1895a89ab 0x13c62a687ff08e9 0x18b2280c1950119 0x135c01b45078fd2) (w 0xc6417d84e88a6f 0x1a3433b8635064a 0x56438342fb8fca 0x14f60f985088633)) (q (w 0xcf22a1c5e90381 0xdf420043018602 0xddc1d1433d855a 0x14721d1c4070806) (w 0x6ac44f454b83fe 0xcf647c833c8357 0x1b522b4c1a70981 0xb9446e457983aa)))) (q (q (q (w 0x16de34e850a8b17 0x86a2e1c8630379 0x119444f45cb83e6 0x13642b444658542) (w 0x84011847e8baf 0xe9415e833c8bd3 0x1204275433d8756 0x66c0ce889e8bdb)) (q (w 0x7b413d82608bfb 0xebe44a83ae8c0f 0xc0c25f826903fd 0x183e26985830b0a) (w 0x16141f98269097d 0x16041fa43f38b06 0x13042c8840287eb 0x12a41fb85928b07))) (q (q (w 0x161c13585828953 0xfbc2c3426b87ea 0x9ac25582690b26 0xea40ff83f30952) (w 0x145c056860f05a2 0x238425385310a32 0xc14260426b8a62 0x1cc36743058976)) (q (w 0x18c36b43ef80ce 0x2031c3ef0e4e 0xad418e43f3889a 0x6442a7829687eb) (w 0x12a6066838c889b 0x22c1c0730e51 0x54c395460f9196 0x54c39b46158df2))))) (q (q (q (q (w 0x217a30fc7050c33 0x644148444d889a 0x113622688e08c5b 0x24c231cc32b0635) (w 0x135c25d463b8b3e 0x16bc3184641860a 0x13840d181cc8b5f 0x192e0ef86e0839b)) (q (w 0x194e28c86670a7d 0x195619683350f41 0x11f232ec4cf09e9 0x1384408447d89be) (w 0x198628f86b48cbf 0xa5a331c3b70c49 0x1fac07046698486 0x940e5466b874a))) (q (q (w 0x88c1f18591003e 0x2194218467d844e 0x19fe1c0834d060e 0x100a341c18b0aa5) (w 0xd02342c2f10236 0x13aa19fc33f054e 0x144423143418906 0x1a2e14382908a23)) (q (w 0x1a8639985610e55 0x16162c2867f0b11 0x124624884db09e9 0x25b233fc4d909f1) (w 0xce415646a589b2 0x1abe207872a8d5b 0x1ac616f82d50fd9 0x245435ac8330fb9)))) (q (q (q (w 0x1cac1728565088a 0x166c2698393006e 0x1c8c25b87350c86 0x137c182851d0bb2) (w 0x126423d403788c2 0x1c1c13c81428d77 0x7fc00485d68287 0x125423d817d02f2)) (q (w 0x137c26085370bb2 0x22ac2a4453788c2 0x1fdc01b86ab01f6 0xf5c222856505e6) (w 0x145c28f8727055e 0xde39a859b08c2 0x1cac19ec44f0679 0x6541628731006e))) (q (q (w 0x85c24084950326 0x137c0d3817908f6 0x1c84391805508c2 0x7ec054809f014a) (w 0x89a01bc007015a 0xa40ff84958326 0xb041618967004e 0x118402a80370016)) (q (w 0x64c316403789be 0x207c16182c112ce 0x118426f803704d2 0x1c1b2403780aa) (w 0xd840054365858a 0xbb41b245d78586 0xd8c005462d855a 0x18b415382c10d1e)))))) (q (q (q (q (q (w 0xdc28e86670bae 0x118426f84b100aa 0x12c6178800a806f 0xbe017862d86c6) (w 0x15f40c381850521 0x85c01785170c86 0x12ec15482bd0582 0x118426f8037060a)) (q (w 0x29419e82c48d1f 0x2a19ec0070152 0x145c29a833d02f6 0x199c25d82f106b6) (w 0xdc182868f055a 0x50a19ec46109be 0x1adc2b885730826 0xe142ca855d0fee))) (q (q (w 0x25a428b87370a3e 0x12402982c506b2 0x1cac1798445000a 0x1a3c1568657067a) (w 0xdc25d83050986 0x1cd4393846109be 0x199c4b48536806f 0x11ea024c4610556)) (q (w 0x14640ff817d092a 0x134c321839f0a7e 0x6941628049055a 0x130408280050012) (w 0x50e23084df006e 0x175c024835f0c85 0xdc08284610586 0xd9426986428093)))) (q (q (q (w 0x69a161c461055a 0x5ec08242f38396 0x5ee23082ab09be 0x13a419483250819) (w 0x191442c85b10d56 0x3ec37483bb0716 0x166c0c9834306f6 0x133c29a87310a2e)) (q (w 0xdac25b817b0ace 0x120400e80270586 0x1243948967058a 0x1c9439584450286) (w 0x118426f84ff0e5a 0x130c39a8727055e 0xfea013c037020a 0x17720a1c2ab06b6))) (q (q (w 0xe2c31383b10772 0x1a3443c88590ba6 0x21c367832f09d2 0x190c2cd81910686) (w 0xc4418484d30e62 0x50c15682f5083e 0xb1424085e9003a 0x1c94394812512ce)) (q (w 0x1cd439382af0e5a 0x137c01b81050986 0x7601383d708c2 0x7430e80510091) (w 0x137c01b84c1004e 0x73c043401d88c2 0x9e0e181bd00c6 0x1b3c1f7832d0639))))) (q (q (q (q (w 0x157c48a4049810e 0x18d40c28048810f 0x11c38f80270bce 0x1c9c15788b30346) (w 0xb4c01b84c10332 0x5ac15e812505b2 0x118426f801d042e 0x2a42bd84048287)) (q (w 0xd8c28b851d0c86 0x1ba41dd863c82f7 0xd0c22a80a101f6 0x1c842b481fd0a3a) (w 0x166c0c3817d02f2 0x137c08284cf0e62 0xea429f851f08c2 0x4940a1800b02f6))) (q (q (w 0xb0416c82170e52 0x7415482d5057a 0x137c39a8037020a 0xb54491401d88c2) (w 0x7423084df006f 0x50e24c8966824b 0x118426f85d7024a 0x5e44994125803a)) (q (w 0x137c24c847b0052 0xab4182801d08c2 0x147400e853309be 0x137c092803708c2) (w 0x50a014c01d08c2 0x175c056800b0582 0x137c01485170a32 0x9aa014c01d08c2)))) (q (q (q (w 0x2b623084df125a 0x118426f892d0039 0xc1401b82ac824b 0x137c29981ff0bb2) (w 0xa4004800508c2 0x742268125003a 0x12441c8026806f 0x226438f81850312)) (q (w 0x1c9c0cc81a3008e 0xaf4017402782d6 0x137c2608305055a 0x199c28e8029000a) (w 0x9a017c461006e 0x41445982af0882 0xbc24c847b00aa 0x118400e80ad0052))) (q (q (w 0x2254491402789be 0x61401384d1055a 0x154082849908f6 0xa401b8667005e) (w 0x7623084df003a 0x1fb2013c5ef0b49 0x137c230801d122e 0x1c8c2af8736803b)) (q (w 0x16642ce87d68053 0xde11c8558805f 0x1261da83b70e05 0x1ba2056c3c10ded) (w 0x2b43d941258782 0x1a3427440498092 0x50e2708592815b 0x8020bdc04d038d)))))))) (q (q (q (q (q (q (q (w 0x7f61138223014a 0x80611681ed0c21 0x72a0e4c1a30391 0x74399417b82f6) (w 0x154c1bf83ae8583 0x62c0e542c38ab2 0x15ac27641cb8322 0x1964346891508b2)) (q (w 0xc962cf88791066 0xbac4278041037d 0x103c2b588cf122a 0xa7417384590be2) (w 0x67c2ed862a8653 0x15742af804105d6 0x196443187f7037e 0x131426383290cca))) (q (q (w 0x167c27784ed08ce 0x176c0b3819e8653 0xbac313862b0bba 0xb9c22c80410832) (w 0x20c40df855d0abe 0x1a3434b88630fee 0xa7415883290d32 0x10fc192831b063a)) (q (w 0xb32020c32b0b3e 0x59e233829b0562 0x1c820cfc2451299 0xe5426642cd82aa) (w 0xca6227884c864b 0xff20d0c4e10341 0x14d4338432f89b6 0xd6622384a0867b)))) (q (q (q (w 0xf7a1afc55f0c0d 0x112c25443638b2a 0xdae221841686cb 0xb9a1bdc4d90cb9) (w 0x59423242e7887a 0x72627081c8870b 0x20220b3c2b502cd 0x165447e43a98b36)) (q (w 0xec62cf883e875f 0x121a1dcc4691091 0x11a401a43bb88ce 0xf7e2338628806b) (w 0x1d603a800500ed 0x18e203bc59905cd 0x109413642e7887e 0xebe2ad83ae84db))) (q (q (w 0x8121d8c43f0761 0x137c229420589be 0xcb4033831c87df 0x1c6a196c43d056a) (w 0x102420043fb82a2 0x103615a847487fb 0x105e3d382b50f99 0x89a20fc2b50e4d)) (q (w 0x1804118443d8d06 0x120c3eb42318b72 0x1540d344458f9a 0x1cd202ac4bb0972) (w 0x111e24084830aa6 0x112e3d885210f69 0x892229c2b50ef1 0xd24200445581b6))))) (q (q (q (q (w 0x11a6290877288cb 0x121e12181d90521 0x56424ac9370d9d 0x12f41ce84be8943) (w 0x9c60fc8270873b 0x7e40c180250449 0xeac16a88d8804b 0xb541ea44a9874a)) (q (w 0xb7416d855885ab 0x145e27084c0899b 0x89229bc1d50d9d 0xd0c1fe456b81ba) (w 0x15c60c2829687fb 0x16542ad893f06c5 0xfa433085748af7 0x1fdc32886b70b73))) (q (q (w 0x11042ebc55d102e 0x176e220857a8bb3 0x1ba22eec435006d 0x1c1c0ab84a10482) (w 0xad418a44a1850a 0x8760f9821c862b 0x17a611d8175044d 0x17be3cf816f0ecd)) (q (w 0x17c60f2849f06f5 0x154a300c1030e25 0xcdc15646078a62 0x180608786008c53) (w 0x1bda31cc1e506f5 0x1c1a05fc0cd017e 0x1da231ec109021e 0x2fe05f86ef0182)))) (q (q (q (w 0x19761e0859d08b1 0x170e0b785c30b1d 0x6aa043c597010d 0xe60e081bd0072) (w 0x212c41d88a50435 0x8820d5c27904a6 0x19c6047866183e2 0x5a2347c31109ad)) (q (w 0x23ca34bc46b0412 0x10a42c346998932 0x1b0e0ef82948d7b 0x12fc13684e105ad) (w 0x7e428d426d8972 0x1b4605283a48d93 0x242384c4410fed 0x10544a940918662))) (q (q (w 0x6b43ec471b8832 0xcc627784eb0662 0x1e6a38fc22d0b59 0x1e6a2c1c1bf0b06) (w 0x1e6a39cc2e505ce 0x112c29e474b80e6 0x14f63da855f0f62 0xd423a6c1550e51)) (q (w 0x1c7c4a947519182 0x1d6631d879a8eaf 0x1aea3adc10d0b41 0x138423086bb82f2) (w 0x108e211858e8ebf 0x1ea440e810f0d29 0x19342dc47618e52 0x13742c945b990d2)))))) (q (q (q (q (q (w 0x1f8e0ec895a8ecf 0x1fae39481530dee 0x22823f8c0c90b41 0x25b443247f38a3e) (w 0x93412a86108ff3 0x9561bd87ae849b 0x4aa297c3710a5d 0x1b0434a869d0202)) (q (w 0x99a095c5630ec2 0x158c46347ff8226 0x204629885869013 0xb0a409c19306f5) (w 0x1ebc43d849109b6 0x130c2d144918f5a 0x123a226c877089a 0xb3e2398477059e))) (q (q (w 0x17fc0f886710d29 0xc34156448f8b1e 0x142226dc4f9112a 0x19bc0b4845d0a4e) (w 0x5b404785ab0b52 0x7cc2af85cb043a 0x168e064889e8a4f 0x1184329481d818a)) (q (w 0x70c0f5816f0f5a 0x207e3da855f04c2 0x7b412b85a3029d 0x324116889e8b47) (w 0x123c2d182210436 0x17fc40b85b302de 0x168e0cd819d0b1e 0x130c18d84570aed)))) (q (q (q (w 0x137c237887705ca 0x207c0cc85a30f5a 0x1eac3c6879b00e6 0x1ecc3a987690e82) (w 0x16d443188170c6a 0x157c3fb86b70b1e 0x168e3da85990882 0x1fac3a988f7037d)) (q (w 0x207640e814e903f 0x1bdc40f819d04a2 0x9ec3cd807302a6 0x1eac3c685a304fe) (w 0x1fac3a987690e82 0x163c43188170b66 0x1ed42cc84410abe 0x7c413345a38ef6))) (q (q (w 0x534110481f8216 0x5b41c248258386 0x984086827f104a 0x218c1af881f04ce) (w 0x157c2c785b50bfe 0x4ac2c884ba904f 0x15ec2b984090986 0x4ae2af87f70d6e)) (q (w 0x88406280c90709 0x7cc2c785ff02de 0x11742d6866e870b 0x1eac095827b070a) (w 0x66422d855f0e82 0x7cc413819b033a 0x1ec4225853d0e52 0x1ecc425869f0b46))))) (q (q (q (q (w 0x157c3f587530ed2 0x166422087290ef6 0x74c248412b8f6a 0x5b412285a10b4a) (w 0x70c37b81cf02de 0x4343a58153037e 0xe163a087ab0f1a 0x1cc0e18219029d)) (q (w 0x1d4c1c282670f36 0x205c2d9881f0fd6 0x163c2da835f10c6 0x1ed43b485990abe) (w 0x42c3ad42198ef6 0x53c06488e4870b 0x1d043d5878d04ae 0x139c167444b8882))) (q (q (w 0x82422f857308e6 0x16a433d85a50cda 0x88410d80c90b42 0x1eac3c681c10896) (w 0x66c0ce85410e82 0x17fc43188170b66 0x23543fb86b70b1e 0x11040b7848f1096)) (q (w 0x1eb43a5855f0b32 0x66427f8769089a 0x11042af87f70d6e 0x1e3440e42cf8b32) (w 0x9443a587410f56 0x16cc167844b84f6 0x16642af8769102e 0x8640cd819d0f6a)))) (q (q (q (w 0x1fac3a9877b0882 0x5b41c285a48433 0x9841af882504fe 0x16d42ff886304ce) (w 0x702167c55f0b1e 0x157c2c7886311ee 0x19bc34b895e86bf 0x5b429384930b52)) (q (w 0x54c37b835f02de 0x17fc404810b0e96 0x212c34f858f0b6a 0xb3c0cd819d0abe) (w 0x1d04394859903e6 0x66c225878d0f56 0x205c2d982cf033a 0x4ac10c87b103e6))) (q (q (w 0x1eac3c684410b32 0x1fac3a987690e82 0x1ca43bd87b50abe 0x86606287f08257) (w 0x239a167c45f08e5 0x11621afc19b033a 0x116c13543bf877e 0x14c42a9848108e6)) (q (w 0x1da442588d502de 0xab429a83f88897 0x9aa1fcc16b042e 0x12463d6844d88c2) (w 0x1174284852f0a19 0x16b42e684e78d4e 0x11343d845278b4a 0x14f6035879a8a5f))))))) (q (q (q (q (q (q (w 0x1fcc23d455391ca 0x15ee26f84610a32 0xd442d4819d0ffd 0x142428685230126) (w 0x168e30b86c10d3a 0x1ca20a6c14d0e51 0xa3c14587110206 0x73c0a6821f0456)) (q (w 0x173613281bd0386 0x120c12a467b82de 0x70423a81cf0902 0xdea12ac0110032) (w 0x543d781c1039e 0x11cc23b84810906 0x87c38f866f08be 0x6740cd88e504aa))) (q (q (w 0x1d043d5878d0cf6 0x95444f467b82de 0x8840ce819b045a 0x1eac3c682610436) (w 0x19ea12ac16f0e82 0x17fc46a825503e6 0x212c247860910c6 0x9560b786c10b1e)) (q (w 0x85c3d4817f0c59 0xc1417282ad07da 0x17340cc825708de 0x7ac28e86670686) (w 0x118426f88170ca2 0x17fc360860910c6 0x167412a87ad0b1e 0x95e10c872882ff)))) (q (q (q (w 0x66c1f6c22d0b4a 0x98410d8221033a 0x1d043d5878d02fe 0x163c2ff86c10c12) (w 0x84c2bd417f8b3a 0x84e0b587ad03d6 0x12042bdc4eb0f5d 0x21dc23d88b50986)) (q (w 0x6640dc84df08c2 0x5ac10982610b9b 0x182412a87ad02fe 0x1a3442587e90d82) (w 0x8820bfc59d0fee 0x1eac3c685cb07da 0x14221f6c1f30e82 0x19b40b4845d0a4a))) (q (q (w 0x16a408587288c5b 0x66c1f6816d0c5a 0x7cc4048261033a 0x1a742ff817f0f62) (w 0x954360858f0c12 0x1dec3a087ab0f1a 0x4ac3f587530ed2 0x5fe3d9859d0882)) (q (w 0x13e44b6833d0c51 0x1ebc36c84cf09b2 0x7460e781d303a2 0x70c0de80110aa6) (w 0x5bc3a087ab0f1a 0x120c31c87ae84ab 0x64354433d8902 0xfb6239847508be))))) (q (q (q (q (w 0xef42f986a30a59 0x11cc2a4854d08be 0x1fa446a84f98b3a 0x5bc12a821e8a5b) (w 0x201435584f884ab 0x178c12a85fb0bea 0x1ec43d985670a5a 0x1ca212ac1ed02de)) (q (w 0x74447285f380da 0x1e340e181bd0a7a 0x1e6a314c7410f56 0x53c39446398572) (w 0x18e42d4853d0cf7 0x11cc23a845f0cda 0x178c2f388d50b66 0x11043a0878d0c52))) (q (q (w 0x85412d81f102de 0x1ec419e825904aa 0x4ac2b185650f52 0x1ecc3bd87eb0ea6) (w 0x124c39442558ed2 0x97c0e180150c53 0x1ca2351c7410f1a 0x1e341f686a7818a)) (q (w 0x1d4c3b4816f0e82 0x26c2d446a98fd6 0x67412e86a90c72 0x19bc30b834f0d46) (w 0x117c1de820d0cda 0x11d42a4854d09f2 0x201430486ab08e6 0x17ec2fb85f5109e)))) (q (q (q (w 0x159c3a0878d0436 0x1da40b785650b3a 0x158c19e87eb0ea6 0x95409587b30ef6) (w 0x53412f409b82fe 0x19e42ff85b50442 0x1c7c337845f08e6 0x1eac0e181bd03a2)) (q (w 0x8360b787b10e82 0x19b408685bb01a1 0x19c400c845f07da 0x97c110847308ea) (w 0x178c304883b11aa 0x1d043c6820d0bc2 0x88200cc22f02de 0x11cc33c85ff04ae))) (q (q (w 0x1c7c2d2866f08be 0x8b400c819d0336 0x5bc19e82550136 0x1da43a087ab0f1a) (w 0x1ecc09587eb0ea6 0x5fc2b185650f52 0x4447240198ef6 0x1eac3c6821f0a7a)) (q (w 0x22c36c409b8e82 0x1fb40ea82d905a6 0x1aac2a484810916 0x16b4340809b0bea) (w 0x6f403081cf03a2 0x1d4c3a087ab0386 0x1da40f687ad0b3a 0xb6415d409b8596)))))) (q (q (q (q (q (w 0x120437b80bb0fda 0x20ec2a48633043e 0x1da404d85e30fd2 0xe4c15686b10b3a) (w 0x26e3d6846109be 0x7442a985f30ea5 0x1eac3c681c3037a 0x1d4c3b4877b0e82)) (q (w 0x53a106c12b0fd6 0x8342f385b30e96 0x199c28f809b042a 0x7ac12d82590a32) (w 0x4ac3f587530ed2 0x1eb439484610882 0x15943d485630f62 0x1d2c3a9409b8ef6))) (q (q (w 0x86411685a4841b 0x17142ff814f0436 0x1ebc3cd82e70c6e 0x97423788b505ca) (w 0x70c0e88199033a 0x1d043d5878d0382 0x137c2b287a90882 0x8562b187b108c2)) (q (w 0x50426180590369 0xa2c21481d10b12 0x40c1c287110b4a 0x1eac3c6825f0202) (w 0x32406285fd0e82 0x20ec10d8221045a 0x17842f185df0c12 0x1eac3c6809b042a)))) (q (q (q (w 0x4ac3a987690e82 0x1eb4394820d0f66 0x1ea42b187b10032 0x1fac0bf877b0aca) (w 0x137c230839307f2 0x1ea43d880190f5a 0x1dec0bf85650ac6 0x90c22540198256)) (q (w 0x100c2c0829080b3 0x1ce41ce84c10b22 0x6640e081cf0ec2 0x884080814d0456) (w 0x7cc40485cb04c2 0x17fc02c87b108c6 0x163c31a860910c6 0x11b40b788170d82))) (q (q (w 0x17c43d7859f0ed2 0x4ac220849100b3 0x643bd87eb0ea6 0x8241b887508137) (w 0x130422d85090a1a 0x5343b083d70e72 0x1eac2e5848f0442 0x205c31a86950e82)) (q (w 0x6642c785ff0d3a 0x1b0430482610336 0xcc2062c1f30b3e 0x25c2d4868710ea) (w 0x116c284850d0a3e 0x167c2b387410f1a 0x17b2081c5f10f5e 0x40c25d847b0986))))) (q (q (q (q (w 0x3140b5816d0372 0x98426f8199033a 0x1a54304869d0d1a 0x1ec40f986c10fee) (w 0x1dec02c87ad0136 0x1fac3a984410ed2 0x642f887af0b3e 0x1a42d440598256)) (q (w 0x1a343ac409b80da 0x11cc1d087e50986 0x1744303848105be 0x116c3d6816f0486) (w 0x1ea43d8826b089a 0x1ebc02c85650ac6 0x1da43bd80190be2 0x6609587eb0ea6))) (q (q (w 0x14b40de81af0e3d 0x117c33781ed0496 0x16646a816f08e6 0x3160d7819b0379) (w 0x1d043d5833d00b1 0x1ca202cc4ff0ace 0x1eac3c681690136 0x1643d941038e82)) (q (w 0x13fc19e82ce80b3 0x99c0a681c282ff 0x1c7c337817e836b 0x235406280590436) (w 0x163c42588630bfe 0x1d043d587b30b3a 0x181a02cc16f0882 0x11cc24081bd8486)))) (q (q (q (w 0x212c46a826b08b6 0x1642f887af0b3e 0x64220812b0ef6 0x1fac3a9876902de) (w 0x163c43181b480b3 0x6d40ce8256836b 0x746110822d0b4a 0x218c2ff80c50b96)) (q (w 0x1e343d9859d0b1e 0x9560f987410f56 0xe430180bd0465 0x5bc0e080110b92) (w 0x73c0d54039840e 0x172c11081b50072 0x163c43185ff018a 0x15042f887af0b3e))) (q (q (w 0x1643d881f304aa 0x1d043d5878d02de 0x1fac3a987690ef6 0xe600c84410256) (w 0x7c412581030385 0x163c43180c503da 0x110400c87b30b3a 0x1dec3b487eb0ea6)) (q (w 0x1640e8821a80b3 0x1d043d5878d018a 0x643f587530ed2 0x16742c785ff10c6) (w 0x1663bd84410f66 0x219415685350b0d 0x43c3d48393017b 0x137c23082170e52))))))))) (q (q (q (q (q (q (q (q (w 0x17343d6827904ce 0x212c3f487ad0426 0x40e0b587f70d1a 0x3442d6820b0c65) (w 0x16a422e810d0cde 0x6bc31685bb0b46 0x1e340a6808f037e 0x1b0434e87410f56)) (q (w 0x212c3f4858f10c6 0x23e2ce81f304ce 0xd42068c1af0b05 0x143408481070a46) (w 0x183422e82830a12 0x1c7c2e486170cde 0x93410080d10c5a 0x159c3a087ab011e))) (q (q (w 0x163c43186c10d3a 0x1ec42ce81f304ce 0x19bc29285ac811f 0x168c049845d0a16) (w 0x19ec360869d0c5a 0x9440dd862d0b52 0x7cc047819d0336 0x1640b681030f62)) (q (w 0x205c36085b30d3a 0x1eac3c687b30b3a 0x1d4c3b4877b0e82 0x64220812b0fd6) (w 0x7cc29740598072 0x1134095408f8ed2 0x34601c87ad00b2 0x149a081c66f09cd)))) (q (q (q (w 0x1eac062821b040e 0x218c360869d0e82 0x41e2cf858f0bfe 0x1ca405f8245051d) (w 0x4360a681bf039e 0x40c3a0878d0c51 0x99c086824d040e 0x150413c85670ed2)) (q (w 0x23c2c788630d3a 0x872081c7ad0d82 0x19bc2d582070126 0x82c284850b08ba) (w 0x40c0ce819b0a4e 0x3443d8810702da 0x163c34e85ff011e 0x1d043d5878d0d82))) (q (q (w 0x11042b387690ef6 0xe42a087ad0032 0x1ebc2cf87eb0ea6 0xe609580590be2) (w 0x10a4346834b0af5 0x9f406287110bbe 0x16613c81af0366 0x2014355841109f1)) (q (w 0x23e10d85fb0bea 0x14f435380110b51 0x218c2ff81c30442 0x5a4337817f0cf2) (w 0x164047822d0e3e 0x1eac3c6816f067a 0x1ec42b387690e82 0x1660f1828e8023))))) (q (q (q (q (w 0x20ec36c821b0456 0x9e410a85e302aa 0x85c05e408f849e 0x1ca4106808f02d6) (w 0x1eb426f84610726 0x1fac3a987690022 0x93c2c682790256 0x15943d4801904a6)) (q (w 0x1dec01c85630f62 0x181c16f88648023 0x1ecc12188110ba2 0x158c3d487b10022) (w 0x6413c80390aca 0x19fa008c12b0ef6 0x2fc3944019899e 0x23e1be84da8073))) (q (q (w 0x157c207810f0b71 0x24e2af810f10a6 0x204a05ec3370d59 0x5ec33e40c583ba) (w 0x40e0c8860681a3 0x1562083c16b08e9 0x43611f8497079e 0x42095c2c309e9)) (q (w 0x1eea0a6c937046a 0x5ac32f417b8ab6 0x17040e1417f80c2 0xa6c14f83908357) (w 0x5ee2ae817a8367 0x4aa0dac2b51159 0x128c2ac412b893e 0x4ae0f2812a83a3)))) (q (q (q (w 0x195436b832b0dbd 0x1efc2b087d483e3 0x182c484417b82f6 0x2fc06186e88403) (w 0x1a4c277420b8712 0x84e0b78860841b 0x12f210ac5610b1d 0x1cda10bc59105e2)) (q (w 0x7ac34a421b8d5e 0x92e2af87be843b 0x151a0bec17d03f9 0x6fa126c46b08ce) (w 0x6640e1424f84a2 0x94e018808284a3 0x9563e9855f0f05 0x92a12bc49f0ab1))) (q (q (w 0x8ec037424b8aca 0x8ee2f281c280df 0x97e43883970015 0x88208ac1150015) (w 0x61c23d427d8bf2 0x1a52141c5910326 0xc407a42bb83e6 0xb2e0cc85c28587)) (q (w 0x95a167c327077d 0x216418a4257848e 0x5bc20642d390f2 0x133c16e858485b3) (w 0x1622178c37b0032 0x144434143158852 0x9be13c826e864f 0x18ea198c86b0465)))))) (q (q (q (q (q (w 0x51c1f443379032 0x1b3219ec34706d6 0x1cc21a5c15102aa 0x55436a434f8a6e) (w 0x167c2cc87d286a3 0xe261fd873686d7 0xa6606d829908a9 0xc661a583190d9d)) (q (w 0xd2e3bc80730e45 0x1b5a1cbc5790f05 0xaea1d0c7a103aa 0x158c39942bb8ac6) (w 0xfb62728318877f 0x13b43e443f9927a 0x66425e847d0986 0xc740df82e5055e))) (q (q (w 0x218c2d8832d0636 0x205c2c789150c6a 0x210a1fdc0670b22 0x544391424b8496) (w 0xed40b3440d8e1a 0x13b42778041098a 0x1b9436f831d00ee 0xfec31a88310b62)) (q (w 0x59e1b58817122a 0x104637281550e6d 0x1c8a0b3c55f02cd 0x10440b386d502aa) (w 0x6440c281f100c6 0xa5c0e7801109ca 0x461fc88370002 0x13b43b782130f91)))) (q (q (q (w 0x66423e84bd0986 0xc740df82e5055e 0x18d443185b10636 0x164440b858f122a) (w 0x6440c281f100c6 0x44227824b09ca 0xdac0008297039e 0x1b5a008c3f9106e)) (q (w 0x1c9c27283f982aa 0x159439540118022 0x157c3ea444b8e46 0x156c3c2444d8ac6) (w 0x1c9a233c44d0f12 0x55436d43f987f2 0x46120801088d7 0x904236c94d0631))) (q (q (w 0x89a008c01109ca 0x8dc22880db0ae2 0x221c1fd44758022 0xdac39386cf0e52) (w 0x59c37243fb83e2 0x55436a86d70db2 0x88c03181f107f6 0x73c0f28191030a)) (q (w 0x139411b828b052e 0x139423a8319089e 0x8dc14980110002 0xaa414c41678022) (w 0xc1427d87ef0602 0xa4413486410982 0x62c0c484630d16 0x89c03781f9030a))))) (q (q (q (q (w 0x13942c880db08aa 0x20da037c237129a 0x1a3c02b4269846e 0x2c08f81a5042e) (w 0x1144258828704d2 0x250411b81f700de 0x139403a81670526 0x3ea008c011046e)) (q (w 0x15943c2406f81c6 0x158c3dd40fb8ac2 0x1bc208fc0fb0efa 0x1c020b3c6f90aca) (w 0x1d8a0fbc6f90ac2 0x1b9a10bc76b0aca 0x1c1a134c15302a2 0xa4613486e902ae))) (q (q (w 0x1e1a14cc4cf065d 0x19a2182c6f10782 0x60c2ee432f83c6 0x60e11a81850322) (w 0x56e0aa815b0dd1 0x56c36781530d95 0x8d422ac93707f7 0x20da23ac1b70022)) (q (w 0x19c36d448b846a 0x7540e0448f8f3a 0x123e3dc86db091e 0x2da248c40f0761) (w 0x2de09d81410706 0xf4a00ec01d0e5d 0x181c2e884a70946 0x129e23a89628707)))) (q (q (q (w 0x12ee26c84cf00a9 0x15a262c4750765 0x37c00544db8606 0xa1414740dd81ba) (w 0x13e63fb869a89cf 0x14363bc85650f39 0xb561d282d50755 0x2a1d2c48309f1)) (q (w 0x23ec3178235004a 0x7e41398051096a 0x89a012c28704e2 0x11e2139c68b030a) (w 0x15b405643ab846a 0x120c1d483b10fee 0x1cd400e80ad8656 0x157c1d58731065e))) (q (q (w 0x760a987370e46 0x1ccc1d7822b02f9 0x1cd4056872f003a 0x1b3c1d58731065e) (w 0x1cdc2af80e502b6 0x760a987270e46 0x1cd40ad832f0d9d 0x54c072801d0782)) (q (w 0x39449e8290803b 0xa4200ec235003a 0x8d400e80e5129a 0x39649b86ca803b) (w 0x56e00e81550d95 0x1b9436c80410dad 0x20a4020c1550dbe 0x18c1a281cf0322))))))) (q (q (q (q (q (q (w 0xeae0c8834482fb 0xecc0be83ad006e 0x39201bc15b08ea 0x7401b832300f2) (w 0xcd40ea84ee806f 0xecc37f40e58906 0x157c3fb868d01ca 0x1c1438186cb0dfa)) (q (w 0x56e00e84750de2 0x61411380db0081 0x56c14b8063039e 0x10626284a7006e) (w 0xbbc18984ab00ad 0x4bc16482e3055a 0x36c1f180b50266 0x89c111807b01fe))) (q (q (w 0x25040c88185031e 0xa4c14b833f00ea 0x11d402083ad0b26 0x6dc25384c502b6) (w 0xde49b8319006e 0xfd2020c4830419 0xcd439380631066 0x7943948731010e)) (q (w 0xcbc1a288290d9e 0x39424a407b8756 0x1fdc34683b30e62 0x1ba423a807b0e6a) (w 0x1c8c39b855f003a 0x8d401b84a70e5e 0x1ba201bc235127a 0x1ee01b801d04d2)))) (q (q (q (w 0x1ec11b89370631 0x8d44a68037806e 0x8dc236407b84d2 0x24dc01b807b010f) (w 0x1ba203dc07b046e 0x1ec01b801d010e 0x8dc2508058810f 0xdc03d86e9010e)) (q (w 0x10e4008401d803a 0xde0af86968023 0x82a03dc4df08dd 0x11241fa40878422) (w 0x2462cb809082b7 0x3420bec59b0681 0x167416740d18b22 0x3962cd80e483ab))) (q (q (w 0x2392105c16306bd 0x110c19e420d82c6 0x24e21d80928423 0x75211bc44905a5) (w 0x134c13641d5887e 0x8462b0821084d3 0x9ca049c5990125 0x3943dc426d846a)) (q (w 0x3963db86db0f7a 0x1e02139c41f0e5d 0x158c36a42c988a6 0x158c37842cf8dc2) (w 0x159436d42d38e02 0x6cc3c643238daa 0xcf61da877a8367 0x141a1a0c14307e5))))) (q (q (q (q (w 0xd4274435f876a 0x120c3ef87e10a92 0x1e042b287b68757 0xfd600e800087c7) (w 0x1e1a1dfc3bf0e45 0x50c1fa433d867a 0x107e0ec829687eb 0x10e631e86010e55)) (q (w 0x56a0fdc1fb0ad5 0x201c114443b8656 0xccc01a422983f2 0x1f841d4817d09de) (w 0x1fdc34684830fbe 0x1e820bec84b11aa 0x10a4200443f80e6 0x1e0c2b287b88887))) (q (q (w 0x114e2c087f88893 0xb2620b855f0591 0x2ae05480ab0a39 0x1cc20bc55f0f4d) (w 0xb1a236c0290696 0x195c217446f86fa 0x19d417b83de892b 0x1934295852908b2)) (q (w 0x1b043fd84f90cb2 0x101a1efc40f0fee 0x21c01c439f873e 0x190c20582b28073) (w 0x66c10640878cae 0x165c3e8440b833a 0x43c1f444a18b2a 0x8742eb44a78882)))) (q (q (q (w 0xaa4217421d8882 0x79433444ab854e 0x11040b7823a896b 0x118418684948477) (w 0xe044704205840a 0x188a262c42f092b 0xc343624507860e 0x1b1c27a4511860e)) (q (w 0x1c052894a89eb 0x7a428084fc800f 0x13f6187830d060e 0x146c003c00703fd) (w 0x10bc1bb83810a03 0x814255848b0a22 0x108400345118492 0x1e1bb83810a36))) (q (q (w 0x146614081090439 0x1afc15c81711111 0x1c8405681d5077a 0x1cb439787270e3a) (w 0xfa41f381110e62 0xfd41638343094e 0x1b0432684ab0812 0x212c46a88171062)) (q (w 0x92c28884a1040a 0x421f3c4410492 0x1bfc291c29503be 0x5540a982790dbe) (w 0x16d436087310126 0x23a2292c4410b1e 0x1284204821d04f2 0x16aa293c2490496)))))) (q (q (q (q (q (w 0x116c4a9864f0572 0x120c04383bd0122 0x1c9438e80ad03aa 0x444396872f0e4e) (w 0x20c42048113021e 0x23543fb868d102e 0x21e22084a11096 0x44639381530de9)) (q (w 0x164429280870a4d 0x128410284ab07ce 0x21e124824b0a22 0xb1c1a184a70e69) (w 0x1b8c29187028573 0x24c0aa815304f2 0x193404382b90e6a 0x10242c786c10b6a))) (q (q (w 0x12ac25082490496 0x21e2208511040a 0xee42ba82070a91 0x18ec0ea83bd006a) (w 0x20c434686ab015a 0x1b0440b87f710d2 0x1e3c124824b0812 0x1edc241879d0e86)) (q (w 0x14443dc84a1040a 0x21e22080870f7a 0x1f9a15cc6090125 0x54c37c43b98486) (w 0x21e1dc808687cf 0x54c37284e50e09 0x21c250c73702aa 0x129e018808c810f)))) (q (q (q (w 0x73c0f4817d0f41 0x1b5c1ef822b051e 0x8740aa827904fe 0x1104087873f0f16) (w 0x5f63d287270f3e 0x9fc17483171039 0x43c049835904f6 0x1f0c3a387930ede)) (q (w 0x18240be83b10e62 0x11642d986c10c9a 0x24e22088171062 0x24c3ce83b10f71) (w 0x92c01783f50d8a 0x24e22083ad0492 0xfea0bec32f07f5 0xf2c0be421d89fa))) (q (q (w 0xc1c18682050126 0x1024043837d085e 0x1bfc0a987308127 0x1f8c00842e98762) (w 0x24c25583d5062f 0x892049c08706fa 0xc9e11c8227064e 0x874088c2e90221)) (q (w 0x102421780930796 0xdf41d682490496 0x1b143e94093810e 0x92412584090762) (w 0x24c1a487a7075a 0x21c1be842f061a 0x24e15f881a810f 0x17a210ec30709e5))))) (q (q (q (q (w 0x35407b40db81b6 0x133c35242498166 0x1c9c1958730857f 0xd662ce87a485d3) (w 0x123a1eac59d0f79 0xab2072c0e5102a 0x133c26c80af002e 0x2be14588e8802f)) (q (w 0xfea1efc3ed0521 0x13ce3f183ed8d86 0xf9a043c0af010d 0x21c1ef45118022) (w 0x1b740b786d2810f 0x148e033823a87bf 0x452292c6d10cd5 0x45613883a700a2))) (q (q (w 0x1aea138c5990f4d 0x90427343a789c6 0xdf4245850089c7 0x12ac10283770702) (w 0x13840f08507085e 0x1f8c18280ac8a03 0x14043c182050f02 0x1e1c2ca824b0ef2)) (q (w 0xc1622080870f12 0x44280c1530de1 0xdf416387230a4f 0x74c3ab452d86ee) (w 0xec402083ab077a 0xc3436287830656 0x14b421782f5060e 0x1a3435588d503aa)))) (q (q (q (w 0x205c3fb884b1062 0x8143c0801d0ec6 0x165418280010956 0x1ddc3c4824b0f0e) (w 0x102439e87790efe 0x682020c441010e 0x11ba0d0c30d0606 0xa1447441d386ee)) (q (w 0xc160a9870483ab 0x2532183c55d0c3d 0x75402043ab8482 0x37411440418866) (w 0x1b220d2c4bd034a 0x2382114c3770702 0x73c16543778a1e 0x1d9c28384bd0002))) (q (q (w 0x1104181830d09b2 0xa4c12280b68597 0xfa42ba810104f2 0x23841a183610a3e) (w 0xeb43268869058e 0xb2c3c183b10d82 0x92c3c087630b32 0x21c20487790f12)) (q (w 0x74c217830f0866 0x110402084ab040a 0xeb41838110816f 0x67c1d981118772) (w 0x1042198409016e 0x10bc1688494816f 0x10bc168800683a7 0x1e10284ab0082)))))))) (q (q (q (q (q (q (w 0x78436a85230001 0xb1e220850709fa 0xec4165c3ad0771 0x12f40cc82c70f06) (w 0x1664003830d0606 0x1e2412587810ec6 0x10404384090ef2 0x1e05b8591040a)) (q (w 0xb1e26281e50a0d 0xb1c1a481e5011d 0x1c0cf81110b22 0x1042198409016e) (w 0xc9c0d180dc800f 0xc3418184b9097a 0x7400084e103a6 0x23e22087890b32))) (q (q (w 0x23c0fc828504bd 0x814003823903f6 0x1e21980870082 0x54c07284e50df1) (w 0x50c1d9875502de 0xa1427940418f6e 0x1cac10280410a22 0x1dac043877d0866)) (q (w 0x67c30a4041800e 0x1c3be84330082 0x166400e4041810e 0x8a421781a10eaa) (w 0x1c3df877d0082 0x1032003c441010e 0x3ac09d4041810e 0x23404188210096)))) (q (q (q (w 0x16c2a181cf051e 0x1b5401982490016 0x1bc41e4809302aa 0x120c391834b02a6) (w 0xcac151878102de 0x50c00b80010f06 0x1e1c2ce87630ef2 0x21c1a6842b085a)) (q (w 0x110400380410516 0x1b543618526802f 0xa2c00b872302aa 0x5e04380070082) (w 0x1bc2020c8f50699 0x1c3447083cb02ae 0x5c29880410a62 0x48200bc007010e))) (q (q (w 0xa1c47440418882 0x5e0038017011f 0x692049c18d0205 0x8a4218830d0606) (w 0x1e0a05bc591002e 0x1e1c1d983f50b36 0x36c28040e58882 0x39439184750002)) (q (w 0x36e2208087002e 0x9b2012c0250b25 0x9405b811501be 0x5c00380db050e) (w 0x17441928224804b 0x14c40fc86c9047a 0x7640e480dc816f 0x167c00e8001087a))))) (q (q (q (q (w 0x10843c182d1061a 0x14c405b82390be2 0x21c0038017004a 0x11041c540018882) (w 0x5e220814e800f 0x116200ec44107d5 0x11041c740258882 0x2de2208390810f)) (q (w 0xc6a06dc4410719 0x110418e40dd8882 0x396220831e81bf 0x1842081c441075d) (w 0x11043fd41118882 0x486220858e822b 0x1b020a7c4411095 0x110440b419f8882))) (q (q (w 0x68e22089148343 0x99a0d2c4410ba5 0x110430941c98882 0x52e220814a83a7) (w 0xbea0fcc4410c1d 0x11041d441fb8882 0x8962208694840b 0x852114c4410cb9)) (q (w 0x110410942158882 0x8f622084228427 0xe92124c4410575 0x1104056425f8882) (w 0x99e22084f8815b 0xfd20d9c4410365 0x127c479426d8882 0x17c424f8243086a)))) (q (q (q (w 0xaee44886788547 0x1c82163c647010d 0x1a01cc0bf0072 0x5bc13e40bf8c36) (w 0xc0e2df80b685f7 0xf62183c0730f45 0xc6e2ac8555093a 0x227218ec07301bd)) (q (w 0x9204bc36f012e 0x16741da81a11062 0xc9609888c8863f 0x6842d98307002d) (w 0x167c08087330176 0x20c0778296860f 0x1f3a041c6e10c96 0x1d7412981e9060e))) (q (q (w 0x46408d811f0106 0x1b84380805b0096 0xc1e24887a28107 0xc94193c1e31291) (w 0x20c005801f0036 0x1c5c37087010146 0x6b60d6820c8107 0x99400e85770076)) (q (w 0x2104434801704c6 0x196432d85c50b6a 0x43c20780250cca 0xf441ba84010f76) (w 0x3fc1d682fd05b6 0x3643b8808b0642 0x1f1400680d70036 0x362cc80bb0f2a)))))) (q (q (q (q (q (w 0x15dc01d80150359 0x5c1318265003a 0x17142da884110d2 0x189433286590cb6) (w 0x1eec087840f004a 0xeb43b884010f62 0x34c05380d50642 0xc4005808b01fe)) (q (w 0x1f542338599001a 0x9e4099828b0272 0x1f14273828f0f0a 0x17c02d80bb0f2a) (w 0x1c5c39981e30482 0x340f18252801b 0x4f41a480fe801b 0x13c44c839c802b))) (q (q (w 0x2d400580bd009a 0x7c0468015013a 0x5c2d981a08037 0x10043dd810f009b) (w 0x10c09c800b014e 0x1f5401885990036 0xa3c3c2828b089a 0x7c03080bb09ce)) (q (w 0x20c00681e30482 0x54438086e10e2e 0x36399815302aa 0xe8c3e783070f75) (w 0x202c05e87d508ce 0x23414583ad05b6 0x138c018828f01fa 0xb0c12080b503c6)))) (q (q (q (w 0x4cc02c401b8482 0x90400d82c30482 0x5540a886e10e2e 0xb0a00dc00d0e66) (w 0x4bc02c40438482 0x1b8438b82410086 0x6c006815502a2 0x54c399400d8e66)) (q (w 0xab2006c00d0e02 0xffc201835704d2 0x37200dc865089e 0xd1c0204043901a) (w 0xc0c00b40598ac2 0x20e0f9822080bf 0x146204ec4cf0b09 0x191c05b40d38826))) (q (q (w 0x3762db819e81af 0x1b0a0d6c073002d 0x55c37b420d850a 0xa5c14287110482) (w 0x5360a681e3052a 0x5360a6874d0db1 0x22c096801f01ed 0xf4a07bc02b011a)) (q (w 0xbf42e8412d8022 0x9a6117811484a7 0x682161c22b08f1 0x482163c2b5058e) (w 0x7cc0e443039122 0x8e40c182968393 0x2dc1b683548307 0x10c2764307810e))))) (q (q (q (q (w 0x640c8839a8087 0x10c03983408033 0x22ec17287790656 0x130c0e7811f0b1a) (w 0xefc42e84cf0f06 0x342b1811f0852 0x10e08f84290b12 0x47a192c42906d1)) (q (w 0x3dc1694315862a 0xefc0aa82cf02a6 0xdfc200833b108a 0x47c21480fb06f2) (w 0xc542c384cf0556 0x47c21483250086 0x20b2021c00d0ac6 0x158c02180f78ace))) (q (q (w 0x158c07b4043801a 0x47c2148589001a 0x10c154853a81ef 0xb4c0a983be8087) (w 0x15f4021835301f7 0x1af408f404381ee 0x158c2b3882d0086 0x126c1714043801a)) (q (w 0x9040a981f681ef 0x47c14382930d42 0x1cc072411f82f6 0x1cbc0a986fc82f7) (w 0x1c142ad870083ef 0xb3e177839c8553 0xb4e11a801108a9 0x7640ba823501a1)))) (w 0x5d6280872281a3 0x8d63c0855f0f99 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619799),(1,14647012050793696149510),(3,1540279456911474758),(6,16242163826),(7,73148203431966121018425546),(8,14966702233),(9,52177148344207201612295091972993417275),(10,517514552801962505459857457288),(11,1288046537603203086),(12,16980517072),(13,9335070435223772152008),(14,12765696388745191309338),(18,1585337443753328720),(19,1382660064674152482),(20,138550948356126),(23,16913465473),(26,309521584144435491191459954722),(27,1819518574713471015),(28,117659959230487),(32,4722915972607826870298),(33,9335142494465130995835),(36,136353804386393),(38,4722915939068359655438),(42,1071986468854382766),(44,4722884447410435317786),(47,26297162157915291007500302),(49,9664061455),(55,4381530368342877960578152063369350),(58,11678122127),(59,1585335794150318160),(61,133606166577322),(65,11437499272096353927190),(67,1540279456911376406),(68,14942313105852063088706),(71,2072763),(72,1657393389933232205),(73,139104933011633),(75,16617236416925606785221221818539524102),(76,73148535482366097423524041),(77,122406174417886809864421391),(78,1139543210903273660),(85,133605830647955),(86,316950433490470859205247696975),(87,2072733),(91,1540278906820018198),(94,132505379938449),(95,31435871780660690543067206),(98,139104395665583),(101,1139547611231781084),(104,14966775983),(105,73446966471088621746610205),(107,1932092074401251350),(109,1540279456911474710),(110,4722915985803577016370),(111,1504246261309030414),(114,1504245711217672206),(123,8523368653936024666248),(125,133053390454907),(129,563016481593032760),(130,133606502359242),(131,1612380482799722566),(134,1121523314298642585),(136,4722915952814201389078),(138,4722915988552423243832),(139,8966117539901095518355),(143,16242131067),(144,28992077946),(145,119859250954395),(146,83571004612638),(149,136905372844216),(150,8228225255655572308142),(161,1818799),(165,227057742012475),(166,1753174),(167,28186771578),(173,12322888959833724805134),(179,981886983549706264),(180,1819509228529090594),(185,499769),(186,12483493946),(189,12322780866295170981919),(190,2039960),(191,102816081567759),(193,138555176738999),(207,27918336122),(208,28723642490),(209,28455207034),(210,100957481194278136622710854),(213,1292558934397468686),(214,10551893420373029634070),(217,188030850195478),(218,108202661326189092844003375),(222,139104933011688),(228,38690127751168515153149978),(229,130857521504398),(230,96218408665227),(232,136903694819512),(233,235304079220827),(234,1532061),(235,12322934004626561294410),(237,7674633744322086928520),(243,16175030487),(248,16107307089),(250,11289920815357093109778),(251,15436284006),(252,11437765008663691845682),(253,108505815185859775874834502),(254,1089973376754573478),(256,7707912408426216447242573961723964),(258,4501550553319300980824),(261,247607957310063223079140941863),(262,102816082534545),(263,127243722429311588778786836),(264,856757874586225719177231654943),(265,38690127697123120131727374),(266,237503102476379),(267,981886985562972214),(268,117570471175457090184601610),(269,138553095594014),(270,8892402629997261201613),(274,4722915955013493080090),(276,1585333595462565913),(280,30225248662413102389936152),(282,1135033562417815654),(283,562165413741641321675455296180960576946210),(285,38690127697123120064577550),(286,4722915955013493014554),(292,4722884429816101527578),(293,138553096355963),(294,1693423836756484184),(295,91276150149420264703877134),(296,1360181098864492558),(297,9335174031208602861721),(298,1135039059975954544),(299,136905372663961),(303,38690127778219802952925240),(307,4722915988551617937464),(308,38690127778221451213463577),(309,1139547611231699126),(310,14899667072),(311,11585406552635603378226),(312,16912490574),(313,126449676247070),(315,121510733349021),(318,16624574905800796888285198),(321,127008761438393),(328,1278104),(332,16980517095),(337,16712089841),(338,14794739153262386675778),(340,1135040157205880856),(345,9298240007917235052746),(348,126039482375444899532595231),(349,1616822506151526422),(351,139104395796656),(352,15503081502),(353,16174424121),(355,38690127697141264691093526),(356,9298194943326745714759),(357,2039897),(358,12214255633),(359,1090000865954447499),(360,136903762043084),(361,14966775982),(362,74961592138866218084008086),(363,102266259726491),(364,108202698242195238399959087),(368,8781668103664690380955),(371,1504264403250921486),(372,16106790942),(373,1486237360156401674),(376,139104395690160),(377,71937949248593409650835594),(381,31131869222130632009891854),(382,136903761952921),(384,114912589840528),(385,4722915952264109932566),(386,138548666662943),(387,846853145309220564801958363154),(395,1826969),(396,1278096),(397,9187564034978970435768),(398,12322785372643577421855),(399,549505681167409232),(401,981886983012835344),(403,12617719953),(404,1094495120471548102),(406,12322888959833657434129),(407,2039953),(408,36271464193987386167017496),(411,111229957072649543863828559),(414,1117010367815032890),(415,16107839632),(416,1818670),(418,16711549081),(420,14832836817),(421,102258474082319),(422,139103053611165),(423,1080943078694838302),(424,102264245534751),(425,16711647385),(428,16644055118),(431,15532703509397612847191),(433,14020088512500852293692),(434,12617969311018801094687),(437,16913399937),(441,136904768684185),(443,1121529913113510099),(445,139104396050608),(449,76473745663672971284643992),(450,117570471193471488694116358),(452,16912711804),(457,1139541562776838349),(459,8855274904080005603375),(462,133056746307754),(463,67103463630901187894788247),(464,1080943080641011759),(467,136904701657263),(469,12550643865),(472,549501283120906319),(473,1974494),(477,2535600816102142132265419658395682),(479,133053390217246),(481,139104932790485),(490,136354072633434),(493,8191340768109532520602),(495,8486322008206566809616),(496,16711647415),(497,1035947773545898086),(498,1121529913046376658),(499,119856968712223),(502,12617900184),(503,16309346502),(505,1425454),(508,1179726),(509,1245328),(510,999919524135018579),(517,247607957310063223079140941830),(518,12483526714),(520,16912613500),(523,138546720129083),(525,1094495670428696791),(526,72846562326917117336223944),(527,1507503),(540,119857236893723),(541,12322934004626561294350),(543,1080925486374445071),(545,9335052420824926757018),(546,9298276032309361516649),(547,9002839832431151603742),(548,1080983769819603056),(549,119859250683934),(553,76473450493247045351481520),(558,23757373539),(559,23757471843),(562,8191340776356541243546),(563,138554706968699),(564,9150404784419448447030),(565,119856431841311),(566,1135009368933523471),(572,16174743697),(574,127558852591782),(579,16711647407),(581,1974455),(582,837769594638655542),(583,91282754799923772919242790),(585,123615100291544634567647238),(592,2064508),(595,936845489785151628),(596,8191349782456284315798),(600,120410147537030),(602,2040049),(603,133606166700245),(605,1139543212044009646),(613,999920078253801619),(614,136903225057464),(618,12214255641),(621,66800715464475091397607563),(626,1253521),(627,102816686669981),(632,316949223900487379383126261798),(634,132507124990128),(646,119859250683982),(651,124258371362986),(658,67103352950441142543343768),(673,316946806048744545341571121166),(677,8966135548799832473746),(692,8781668103664690380938),(703,136355885326525),(709,130853293105227),(720,14351864145614343323654),(722,1747451634491162658),(723,282280554242613596177798807570),(724,14942159955973048975366),(725,15089733908562725388294),(727,1508763056686546982),(729,3514655),(730,3547451),(734,38690127629586719383674911),(738,3547423),(741,11437499272096421175334),(743,3252579),(744,1139547611231617208),(746,63145794043468081268095189159235944493),(748,601692661014597148005957599258),(749,563016481593065532),(757,136905372827856),(759,1035927975088218151),(760,16980582641),(767,3547447),(771,1139547611231748280),(778,14630977626),(780,16912449561),(782,1094495120404332698),(783,16912679036),(784,1049457472782409878),(786,38689020824942297481789462),(790,67133518580785546534585805729180254242),(793,1693419988129865753),(794,3514703),(797,1657386792527921231),(803,3514711),(805,1089968428347703312),(807,13208413754460270772294),(808,3514715),(809,1135043461848514738),(815,102816082608270),(816,11437247068317056942099),(817,38689020820434848892264470),(820,2039984),(821,67103352950441142543122578),(825,2941263),(834,999920078253432971),(844,16711999704),(847,3449203),(856,133606166700233),(857,1540249),(858,1914091969341636678),(860,130857722011691),(865,12617900177),(867,1908912),(900,27717009530),(909,15053106169082238533698),(911,123617129618052973334986786),(943,136905507004591),(947,16175055023),(1004,1639378441399271468),(1005,1504246261309063238),(1006,1504264403250921542),(1009,1433753),(1010,3383655),(1014,133606233923782),(1015,119311441690777),(1018,8486484160886587252763),(1022,139104060407965),(1024,1616854393935183942),(1025,131951059673118),(1031,1094475876802961555),(1041,3023207),(1045,1139547611231568050),(1047,103914385932318),(1048,3514721),(1049,3481935),(1050,93693927983656080322551830),(1051,1974456),(1053,3449143),(1059,138550948855964),(1066,1292563332980850710),(1067,3449175),(1068,3383639),(1073,3547439),(1074,139103053766856),(1076,3416445),(1079,136903694680231),(1084,3383631),(1086,16644055070),(1087,136351656714294),(1092,13208413754460270542886),(1093,8080597228530393317516),(1094,136354877939814),(1095,1035930179346415643),(1097,16644964481),(1107,1135043453391888414),(1108,8191327264458147020871),(1110,13208332681418425950255),(1112,130857051578507),(1116,139104597450972),(1119,7969930299079226622057),(1121,139102986403957),(1124,79724123619464),(1130,3449191),(1136,16712106200),(1140,188),(1141,136905573728361),(1143,1139532766213939354),(1156,132507124990184),(1164,130857387704518),(1179,1507473),(1184,12282175623),(1190,12550865053),(1192,16174776465),(1196,16979828889),(1197,1441945),(1198,14647165203422227562562),(1200,1121529913851830488),(1201,1892574),(1208,1085498367650955409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569663 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7f60c2809303f9 0x1c0a068c0d105a5 0x17c413842d382a6 0x30c043427186b2) (w 0xa1c0c14315876e 0x1674371418387c2 0x127c26e84fa864b 0x4ae121812a8677)) (q (w 0x2b204bc29f012d 0x157406940ad8b3e 0x97e2cd825e81a7 0x224c068c0d104d9) (w 0x9cc444426d8916 0x1ca439a87310e5e 0x9b411c81fc853f 0xdac1368239052e))) (q (q (w 0xb1a0c1c26d0306 0x1f4c3d787c90abe 0x60c06841fd8f06 0x16bc0ad40d18916) (w 0xb243844183856a 0x1be211cc7e508e2 0x1f8c0fb426d881e 0x48c022814486ab)) (q (w 0x7541484045824e 0x1e7408787788247 0x4ac01741278e4e 0xa420a2c59106d6) (w 0x10fc3984357815e 0xafc145809c86b3 0x80204ec1e50032 0x1c2413c81930d6e)))) (q (q (q (w 0x86c2ae8295052e 0x21f4148809d0e6e 0x4ac0f2844f0e56 0x54c136409d8b22) (w 0x274227861f0aee 0x130c0a287090d6e 0x113c142824b09ea 0xa4413c859103ca)) (q (w 0xdea04ec1e5052a 0xc5c0f2809d0d8e 0x2bc18b8290813b 0xec41e087348257) (w 0x86c1fd855d065e 0x1cac39886e90e6e 0xc5c04e844f0e4e 0xae4378409d8256))) (q (q (w 0xa54091819f04f2 0xc5c1fd815303c6 0x157404e812b028a 0xc5c22783e7060a) (w 0x1cd204ec09d0256 0x54c377412b85a6 0x116022813e828b 0x2222003c2b5000d)) (q (w 0x3ea0c9c0df0ce6 0xc5c007420185fa 0xaac176842507a6 0x119c08f8201054e) (w 0x118c176801a801f 0x113c4b182d1078e 0x3e233811f001e 0xe7200dc04308cd))))) (q (q (q (q (w 0x50c17684d3034e 0x134c1ce88ef00a2 0x10e08f82ed08ce 0xb14002802305e5) (w 0x15640c3818d08fa 0x113c1c984630932 0x134c1ce80430b22 0x119c08f82a705da)) (q (w 0xf0c1564043801e 0x128c021800f08ce 0x163406186628087 0x3c1b980fa830f) (w 0x12343ba400f8086 0x3ee03280288087 0x136424e833912e1 0xdf41a4841c831b))) (q (q (w 0xc3410e420189b2 0x154413b8533086e 0x1364125800f0402 0xb2405f4201893e) (w 0x23419140bf846a 0xab40ca830f02b2 0x90c1be83490c0e 0x1c4c0acc8e10126)) (q (w 0x3c4328531069a 0x564386421d8aca 0x14c4432834d043a 0xb7c2e84159801e) (w 0x3c0ac82430c0e 0x1c142af86f082b3 0x9b60608028843b 0xa9e3e3855f0efd)))) (q (q (q (w 0x116c23084710469 0x5341e383288557 0x3c15787ed0592 0x105c3bc42c58496) (w 0x61c19581fc85a7 0x1ac410e814d0186 0x7441d683cf078e 0xecc204800f0b1a)) (q (w 0x56416984a3058a 0x61c0688042830f 0x9dc423418782b2 0x61e0ac81870496) (w 0x74610e81530051 0xca40a641fd848a 0xbce12582af0592 0x5660ac81fd030d))) (q (q (w 0xa40aa832f0da9 0x94e1238252830f 0xc160b381530895 0xd3438681510895) (w 0x14c44708305079e 0x1bc2182c00f030e 0x1094391815304a6 0x61e0078187060a)) (q (w 0x24e00780930cd1 0x109c1c4425383a2 0x1274100430585fa 0x257431342018126) (w 0x196431a81a5004a 0xaac11c867703f6 0x954159832b08b6 0x91c2ac84810402)))))) (q (q (q (q (q (w 0x16344b082350592 0x2740a685910812 0x157c3cc82a70aca 0x92c16983f1030e) (w 0x94c007809302b2 0x24c1258253060a 0x121a049c1870abe 0x1f8c0964159851a)) (q (w 0x4b61e583cd079e 0x92c049868502b1 0x12040ec819682b3 0x189c2e7845f017e) (w 0x1c3228833034a 0x92c1eb82d30592 0x13fc0168177046a 0xffc1a1824705ea))) (q (q (w 0x1d7c125809305da 0x77419d4177801e 0xc84169832b04aa 0x5340ac800b02ee) (w 0x24c12582ed0996 0x5de26885ea82b3 0x1914419846d02b5 0x8d416980070656)) (q (w 0x140d3818780f6 0xfcc12582ed029a 0x2c028818683bb 0x3c0bb825503ba) (w 0xd0c20184cb029a 0x92c04982ed07fe 0x23ac05f417787e6 0xd0c25f845b0a1e)))) (q (q (q (w 0xc2416b800f020a 0xffc201815902ee 0xeb40498247025a 0xbf417683cb029a) (w 0x95205fc1d10496 0x157c37241058656 0x12cc2c9412d8daa 0x5de0b7834082b3)) (q (w 0x3ec096818d0209 0xb4c17287db01ca 0xb2424b82c481f7 0x92c05f841b029a) (w 0x152a082c00f0126 0x566007815901a2 0x5640e8823f101d 0x5dc23b4187801e))) (q (q (w 0x116c07d863111aa 0x2ac23082f3046a 0x2a428d8533055a 0x5640c3804305da) (w 0x24c12580bf0802 0x9b405b40ab801e 0x53407d863110ae 0xd0c04980bf0836)) (q (w 0x2ac1ad82ad020a 0x87412582ed001e 0x8d4240810682b3 0x8fc0868559044e) (w 0x3340144107817e 0x2dc05d81070086 0x3ec318885711aa 0xd6c156810502b2))))) (q (q (q (q (w 0x106c0a680ab0686 0xbb40078093017e 0x7f42ac40ab8496 0x21a05bc4a3017e) (w 0x87432380c1076e 0x7fc238823f0cee 0x27c11a82f30902 0x118428d85550aa2)) (q (w 0xf94299838708b6 0xfdc01480b7055a 0x106c0a682ed0156 0x3c049824b017e) (w 0x11fc0c0800a813f 0x137c23088b105c2 0x2ae20184cb05e6 0x5342c889610591))) (q (q (w 0x24c12580bf0836 0x2fc15780ab001e 0x27c00780930496 0x22c41d385688157) (w 0x100c00784df08c2 0x2de049809f0496 0x306123831b09ad 0xa423680cd00bd)) (q (w 0x41627081a681f7 0x18403281db0259 0x17c05d80fc80cb 0xc44016802900ca) (w 0x15a406082470612 0x106c0a681050972 0x2ac0e8800f017e 0xffc1a184030202)))) (q (q (q (w 0xb4c1258093013e 0x143c05f855480bf 0x92c049809f07fe 0x74402f8247001e) (w 0x2fc1bb800e80bf 0x92c049809f07fe 0xb64411863a80cb 0x25042ac80430902)) (q (w 0x2fc20d814d048e 0x74400780930496 0x130c05b823505a6 0x12fc26c83f304aa) (w 0x17c03284c10a2e 0x92c265800b013e 0x1ba02fc093013e 0x155c0c581950446))) (q (q (w 0x196123850f0a2a 0x3ec28982230085 0x145c1f988e110de 0x14412380b900ca) (w 0xd6c02f80050d0a 0xffc26581010686 0x2fc20d814d0806 0x27c00780930496)) (q (w 0xcda02fc0ab03a2 0x21e446a868d0556 0xcac03080df0c62 0x156412a84810396) (w 0x2fc007824704ae 0x442c880ab013e 0x17e02f82d303a2 0x30c0b782bb08e5))))))) (q (q (q (q (q (q (w 0x10140b383e3042e 0x1960f581ff0152 0x20ac0e383f301a2 0xdd422d84ad095e) (w 0x12640c583d30706 0x120416f854f0322 0xbf404e814d0b22 0x24c47080cb09a6)) (q (w 0x6f4007805f0a62 0xd02037c00f00be 0x1264240814d00ca 0xab41ba882b08b6) (w 0x12b4037860705be 0xbf416882430706 0x14c406584d311c2 0x34402f8093001e))) (q (q (w 0x1e1c2b287bc801f 0x136427b405f801e 0x187400040658986 0x674035823a80df) (w 0x24e063866080d7 0x27e227809d023d 0x2a6112820b0479 0x2ae2ae840f063d)) (q (w 0xec205bc64701b5 0x18b205cc415077a 0x175438f40bf8112 0xec405c871b0776) (w 0x1adc346822d0656 0x1c2435585470912 0x7fc2bf851a8173 0x31e0c782968183)))) (q (q (q (w 0x87a006c0110019 0xa5c13c822b0152 0x2a609085ff052a 0x1ccc0a9800d0e01) (w 0xad41da8086801b 0x1c04325895a8197 0x1ccc006815302aa 0x36e0878016801b)) (q (w 0x372009c35d0025 0x7cc2ed824907ba 0x3207dc55f0a42 0x17c437f410584d6) (w 0x41e2ce859f0e06 0xa2c086c1e30529 0x45c1bf866a82b3 0xcbc29f853906ba))) (q (q (w 0x45e227815901a2 0x45c086832f0afd 0x109c05284a8821b 0xd74009851b0182) (w 0xff2009c279089e 0x9242ed850b0202 0x4c006852103e6 0x4840a785b50d3e)) (q (w 0x1bc410e832f0e06 0x4344748279050a 0x1c142cc80d10dde 0xa441fd844f02b2) (w 0x166408387048027 0x2ec454831c814b 0x1341a18635075a 0xcac02081a10762))))) (q (q (q (q (w 0x1bd437480a500e6 0x1ba400986f9021e 0x894205823c8083 0x254405482790192) (w 0x1bcc02086ff03d2 0x34437780a50df6 0x1ba400986f9021e 0x2a615c800c8083)) (q (w 0x9e414582490e0a 0x67c374810f07da 0xa4400986f90aca 0x1bb406880a50dde) (w 0x103c0ac8704814b 0x1be42b280a50082 0x1b8a009c2910026 0x1e1a020c73502aa))) (q (q (w 0x147400640a58b3a 0x3061a1845b0a0a 0x36a064c343016d 0x78c18c410780e6) (w 0x90c14982970516 0xba086c4b506d6 0x45e08688930532 0x224c0acc1e505e1)) (q (w 0x12ea0b3c10d005e 0x224c0db8167050e 0x1c620b3c10d005e 0x720bbc10d0b3a) (w 0xf5408482650d72 0x2942c6840908a6 0x16d40f28279011e 0x11cc33b86510cf2)))) (q (q (q (w 0x133c26c89090902 0x34443f816f1126 0x45c446816708b6 0x434017828b02ee) (w 0x19c12884bc803b 0x2f419282710602 0x218c00e88b90a6a 0xafc24084730cf2)) (q (w 0x13640f280191212 0x5bc449802f099e 0x344086887f111a 0x45c0b3846308b6) (w 0x434449802f02b2 0x19a406288928033 0x76400c83f3052e 0xbc00cc01907e6))) (q (q (w 0x6600c836b096a 0x9f200ec1df0689 0xbe0b0816302be 0x7240f981bb0605) (w 0x49439a40678032 0x4261ae800c814b 0x32086c51b0019 0x14c4006411788c2)) (q (w 0x56600c854c824b 0xd9a0b1c0190a8d 0x64276416789fe 0x60600c84e882ef) (w 0x13aa0c3c0190aed 0x642b9418b8032 0x9600c8024831b 0x13ba0cac0190ae9)))))) (q (q (q (q (q (w 0x13fc23141a78032 0x44600c8110836f 0x16f20ddc0190c49 0x6438441bd8032) (w 0x45600c81148393 0x53a090c0190241 0x640cf414f8032 0x68600c81a0833f)) (q (w 0x74a0d1c0190345 0x13fc04c41cb8032 0x52e00c814a8133 0x320e8c3ef0019) (w 0x640fd41d3896e 0x776329800c83b7 0x79600c85d90019 0x85203dc07b0019))) (q (q (w 0x6412641fb8032 0x80600c821283fb 0x922109c01909e1 0x6413342158032) (w 0x89627f83be8447 0x8ea000c0010019 0x6406942278032 0x642a140d3801a)) (q (w 0x8ee27f82a28473 0xb1a02cc01900b1 0x64026423d8032 0x8fe27f82ce809b) (w 0xaa208fc4ff023d 0x6406e424789fe 0x1be037800c81bb 0x32124c01904d1)))) (q (q (q (w 0x13fc00d400d813a 0x1ae00c806a8037 0x3ea04ec0190171 0x200c0bb40198032) (w 0x215400b40b98e62 0x9360a8872081f7 0x27c4b142518e16 0x54c3f786ee84a7)) (q (w 0xdd409f80a102ce 0x110c14484290e42 0x156c08e877511de 0x286128801b023e) (w 0x94208ec22b0205 0x4fe39081450756 0x5160a983530ddd 0x1b4c09c81e3094d))) (q (q (w 0x54c0aa81450dde 0x5161a4872104a2 0x9e414583630ee9 0x9fc13d823082cf) (w 0x1cec3b681030bb6 0x532118c773075a 0xd343b583c90422 0x1bbc11887750852)) (q (w 0x684323865102a6 0x9441d68409028a 0x4fc3b187210142 0x54c35986ee828b) (w 0x1adc3b9825102ce 0x230c08a41678392 0xeb414582930456 0x131c0f780be8423))))) (q (q (q (q (w 0x1dbc1dd82050912 0xa4c13c818d106e 0x8ac3b2873b0eda 0x40c20c841502c6) (w 0x59c108877508d2 0x1aac3b98251075a 0x53c34f81c90d6e 0x4fc3b187210142)) (q (w 0x135437740a1828a 0x9344ac870a817f 0xb34369413f817e 0x22e0f1808a82cf) (w 0x7be1288133051d 0x1dac147813108c9 0x1dcc15680ab06ea 0x1fbc17e82db029a))) (q (q (w 0x4fc3ba81ef01fe 0x204128830b0642 0x22e04588c90103 0xb7405081d10949) (w 0x8c00f819701fa 0x176c0f240218042 0x100c3b5840f021e 0x1dcc010800b009e)) (q (w 0x4dc097876303fe 0xa3c273834504f2 0x2d405980bd0e42 0x22c03f813f0eea) (w 0x7c005402184a2 0x5407a804b0146 0x22c12880810042 0x8e0f1808c8043)))) (q (q (q (w 0x1dd405080a9033d 0x1dac1a28721027e 0x4e43b180430802 0x1f414784e704f2) (w 0x2c05380a30046 0x3fc0108251027e 0x10e04580f5003e 0x38c09e814500dd)) (q (w 0x2402d804f0096 0x3fc07a801f0086 0x23200fc08b04a2 0x78c00f802103de) (w 0xc5c0b380310482 0x860f5810c803f 0x61a00fc01f017d 0xed412f40438992))) (q (q (w 0x16e033804c809f 0xde22e80370a11 0xcac11b8371000d 0x147c010400790b2) (w 0xb601680f48043 0x85402c856f01b9 0x1660f983470ab6 0x852033c4df08f5)) (q (w 0x17fc090406f821e 0x1fe06b81a080fb 0x2061a780db072d 0x22e0b784830471) (w 0x1cbc051c1550db9 0x8840f983508153 0x20ec051801f02de 0x20a051c11f029e)))))))) (q (q (q (q (q (q (q (w 0x1cbc390872302de 0x47c0a7883b0146 0x7fc29f810c8147 0x34400080450516) (w 0x12c02e88c88157 0x28c28b83f2817b 0x8fa05fc0d1036e 0x1c8a06bc051061a)) (q (w 0x36e0318215009a 0x36c1f981790399 0x2fc06b804504f2 0x34405580a1023e) (w 0x46c029804b0202 0xf2c05e811900a2 0x92022c7ef078a 0xeb40f881a11062))) (q (q (w 0xa2c125813d0812 0x17409d82851116 0x11400a80230fde 0x3cc07887ef00ba) (w 0x2ec1cc839501da 0x34400280e101c6 0x49c31a80de802b 0x8e03180db0342)) (q (w 0x1407080ef018d 0x90407f404581a2 0x34400280e1008a 0x2640514045802a) (w 0x28600284b08133 0xb8a051c1350d09 0x50413b833f073e 0xc9c07480a10146)))) (q (q (q (w 0xa3c0ec80110322 0x136c0a040a181d6 0x26415640a380ba 0x6fc0cc82750146) (w 0x34408f812110c6 0x17bc0e040998176 0x48431a886301be 0x5bc0c940a38342)) (q (w 0xf8c224805f0a1a 0xabc15e80a3042e 0x7c413a82ad05c6 0x504023805d067e) (w 0x18c05080990002 0x7641f980750022 0xa3c0e783270322 0x3a4075801501c6))) (q (q (w 0x140708045016a 0x1a14125400181a2 0x5bc040848e808f 0x1a1400f80a90402) (w 0x68409085b310c6 0xfcc03180bb01a2 0x3da02ec011050a 0x17619f805d057a)) (q (w 0x77448c82af0045 0x137c02b8313095e 0x1d41f9869905de 0x3440f8801f067e) (w 0x218c083848e8047 0xd3c1cb83a10b66 0x8040b781a10242 0x1a1400f80230152))))) (q (q (q (q (w 0x18c023805d055a 0x2ec06883f30022 0x1f8c142828b04f2 0x2d4074801501c6) (w 0xa140ff800501c2 0x4099813701a2 0x1140758937008a 0x6068800501c2)) (q (w 0x1cac39b821b03c9 0x18c12580db009a 0x63c00f81c507e6 0x90407f80310312) (w 0x9e414581ff025e 0x46c025810101a2 0x1cba011c11900a2 0x1122018c04d0402))) (q (q (w 0xc402f83e30116 0x18d406f87268063 0x47c15781a1009a 0x7c018807b08fa) (w 0xfcc03181f101a2 0x7640c2828f039e 0x904193828f0322 0x46402880230202)) (q (w 0x5400080530236 0x2ec068800501c2 0x5612088368003 0x34400280e10002) (w 0x1e3406681b28003 0x54c3f186f2800b 0xc60a986f28047 0x1c941d980230022)))) (q (q (q (w 0x18d40bd87248047 0x23540a740458cee 0xa8414d88ac808f 0x137c3c8878b008a) (w 0x1c92022c29d0536 0x164a008c0110062 0x463a78011008a 0x68a018c0050e49)) (q (w 0x1e2c14e829b0d6a 0x1f72022c0230f26 0x2004327404b8c6a 0xa6c022800f0f2e) (w 0x1e4c3c882a1053a 0x392022c78b0046 0x2354419847702fe 0xa7414d814f0346))) (q (q (w 0x1e2c3c880110542 0x50c0084051808a 0x12a028c051013e 0x8c3c9829d0536) (w 0x215c018404b8f16 0x197c03080e50c62 0x1143c58011053a 0x19dc23b816b00a2)) (q (w 0x1e4414d82a10096 0x1435a86448023 0x1e4c14e829b0e4a 0x1e2c00882530046) (w 0x1d92002c04b0342 0x1142002c00501a2 0x1c7c344400d801a 0x18cc39040118fb2)))))) (q (q (q (q (q (w 0x1aac1ab80d1114e 0x8e39a86e90392 0x1b3a018c04708e5 0x5543984045865a) (w 0x1f8c1f940478dbe 0x14613c82608097 0x14e0e3826f051d 0x15e39883590099)) (q (w 0x16a2001c0050005 0x142d5405d800a 0x1d600282a480bf 0x168203dc0050111) (w 0x1401a4081800a 0x2260028492806b 0x26a045c0050e35 0x1410c4099800a))) (q (q (w 0x28600283848137 0x272051c0050415 0x14003409d800a 0x4540108110800b) (w 0x60048000800f 0x2609681550051 0x4440d08503016d 0x8611780c30492)) (q (w 0xf6130803d04c5 0x1961908065030d 0xa2c37880190941 0x341f6820d04f2) (w 0xfec22786150522 0x5f409580d1003e 0x1bc3784019862e 0x5da037c279050a)))) (q (q (q (w 0xcac17381990b16 0x25440e786ff037e 0xfcc039806f052a 0x218c31a868d0032) (w 0x16440fd81cb0392 0xfec30a8291013e 0x113c00680d1003e 0x8c18b81530dea)) (q (w 0x3404f831702fa 0xd5c30c400d889e 0x34400f822f0206 0x8e0ea80288033) (w 0x7e416a81d303ed 0x1c0f585250176 0x7c0068109021a 0xba2037c1210bfe))) (q (q (w 0x1bc10d822912a2 0x72412486590a3e 0xfec1f683570046 0x29400c822f0522) (w 0x34400f81530256 0x2b416081f6813f 0x1cc409580a50e4e 0x1ba054c1530e6e)) (q (w 0x1be068800d0ece 0x1bc10d80650451 0x196435b851f0902 0x72412482230152) (w 0xa2c417802903c6 0x6404f8279050a 0xa4409580a5045e 0x34400f815307f6))))) (q (q (q (q (w 0x172c07382208033 0x5cc088406583e6 0x62037c1f3042a 0x34009401982fa) (w 0xfec09186f10032 0xd2c02640138032 0x6000800a8033 0x26c026400b81b2)) (q (w 0x24dc12080128137 0x1694050809a813f 0x7040ce819b02da 0x26e0908863037e) (w 0xb606c82410059 0xc6400980d50001 0x9040634001813e 0x90407a40a18026))) (q (q (w 0x4c01680010142 0x28600683b2805b 0xdcc122800b0c41 0x4c01680b30796) (w 0x2005c09f0632 0x3f2000c01301b2 0x60098001018e 0x8b4295827b041d)) (q (w 0x1b3c36a809b0146 0x6fc0b081c1029e 0x19a04dc12110c6 0xb042b6850908b6) (w 0x1cbc05c80250146 0x26c0aa83350e46 0x18c10081bf0382 0x218c34f81fd008e)))) (q (q (q (w 0x53c32c868d0d56 0x6440c281c90242 0x241d68041039e 0x34400f82970ace) (w 0xb4058800b0002 0xfcc04f8319129a 0x90405080130fc6 0x256418c40018026)) (q (w 0x4c04f80010822 0x69c15788be8003 0x23403081cf01be 0x10e410a4009810a) (w 0x115c0d781868017 0x1ec0c0818b02d2 0x4e2948091006a 0xccc18f856d0301))) (q (q (w 0x1aac11681630026 0x72411188690d1a 0xbaa009c3b5033e 0x1d2001c0030c4e) (w 0xcc4301827f0086 0x8240ca40258466 0xfca012c025040e 0xb2c024402d803a)) (q (w 0x7ac0604035801a 0x1060b781b50442 0x158c30c808f02e9 0x7c09580210ab6) (w 0x3401a814d01a2 0x68406480068043 0x1c0578022800f 0xd4383812b045e))))))) (q (q (q (q (q (q (w 0x53400f80c30042 0x55c0a9800d01a2 0x1c0c08e84788043 0x841ab870507f6) (w 0x2740814023806a 0x91c29080230dfe 0x1c0c37586fb006a 0xd5c38280d10dde)) (q (w 0xa0c23c40238042 0x151404e404387f6 0x10c37f8013000e 0x87411e86fd022e) (w 0xe4011829103aa 0x1c0c37586fb006a 0x344377800d0dee 0x1bd401083570e0a))) (q (q (w 0x20a003c17d0042 0xc5c003400d819a 0x4e2418012800f 0x8622f805f0cdd) (w 0x38a011c0070285 0x3fc07c802b014e 0xd600383b28057 0xfca01cc00712c5)) (q (w 0xfc00140438046 0xe0ad80e505ee 0x18fc3188857060d 0x52408580890006) (w 0x40a682b5028e 0x1e1c2af87d68007 0x1a44002835e808f 0x1b2a002c3b50d1a)))) (q (q (q (w 0xa2c36140618fc6 0x6e4028828e80cf 0xbe404b4051839e 0xec415882b706ca) (w 0xfc0d08647037a 0x1743378036807f 0x98408580890336 0x1a7c0f98215007a)) (q (w 0x158c09085b5029e 0x93a01bc16d02be 0x14401b805b0292 0x8ac09085b510c6) (w 0x340f980cd0222 0x5342b1814f1076 0xde068801f0002 0x9f201ec10f08d5))) (q (q (w 0x3340a4825b04ba 0x6aa028c001029a 0x5e07d801704b2 0x884115816b00a5) (w 0x16d40a7883b0222 0x10a43fe40538242 0xdc0b7800c80b7 0x344000814d003e)) (q (w 0xde066806e801b 0x8202ec243083d 0x764029402182ca 0x33427080d1003e) (w 0x7c0f98001029a 0x1f4006406f81a2 0xb9a037c06f07e6 0x1f2c3cf83b5007e))))) (q (q (q (q (w 0x1d63e087450f92 0xcc26681350011 0x100c1ed83ad0056 0xb9c172803f080e) (w 0x1e7c36e82450656 0x1f043e481f7111e 0x1a340aa801f029a 0x40d086350392)) (q (w 0x524080803901a2 0x20d41134009800e 0x2403a402b82de 0x68431a801f029a) (w 0x52401c80d10002 0x3340a4802f0056 0x20ec1f9801f029a 0x3440008023029e))) (q (q (w 0x11cc24182328013 0x7b404c80210c0a 0x17bc110821f0126 0x34402b879f0e7e) (w 0x6b40a788d51076 0x1a403681a10b66 0x24017c0cd009a 0x54c037802307e6)) (q (w 0x7c000814d0072 0x77c01e400981a2 0xfcc270803700a6 0x53406681f3001a) (w 0x53c41d8009003e 0x1852006c0d10002 0x43c3fa802b0096 0x7c0a680cd0292)))) (q (q (q (w 0x40a7883b0012 0x532004c03901a2 0xfca009c0010026 0x340048023005e) (w 0x7c000814d0072 0xd52004c15301a2 0x19c38c400d8072 0x60a011c00f008e)) (q (w 0x1d24001832b02e2 0x158c000814d05a6 0xe0a4855f0aca 0x107c14582410521) (w 0x1114001402b8d86 0x34030802b04aa 0x3c01c80d1003e 0x54c0aa80090abe))) (q (q (w 0x3614583268007 0xf7c0fb888f046a 0xc1f9805105f6 0x534066803902aa) (w 0x524068801f0002 0xe004825d04b6 0x6940ac871f0c55 0xbfc41986ab0362)) (q (w 0x191442c81a70376 0x21c002832b0c76 0x8d41da82c905a6 0x9543a48445054e) (w 0x54c03080230056 0x534066815502a2 0x3c068801f0002 0x18c00b40238072)))))) (q (q (q (q (q (w 0x534066803907be 0xc068801f0002 0x15942af802307e6 0xbe0aa80090ac6) (w 0x7dc11a800d0e29 0x3438740338072 0x5c039846d0dea 0x54c017803302de)) (q (w 0x40a680cd02a2 0xfcc00180d1003e 0x158c2b2855f0046 0xe00383b30012) (w 0x904024823d0de9 0x33420f805d06aa 0x34400f8001029a 0x7d40d480268013))) (q (q (w 0x52404a82270402 0x88410f82030032 0x1e0439e877f02de 0x1d8c000814d019a) (w 0x344001814f1076 0x4c3c4400d8072 0xfcc00e87870056 0x1cf43bf8783001a)) (q (w 0x3443b180390f02 0xc0aa86d502ea 0x20ec161821e801b 0x241f9816f029e) (w 0x54c06686d5001a 0x1e04000814d02aa 0xc06887630072 0xcf41a5802c8013)))) (q (q (q (w 0x1b543bc823d0876 0x5340aa8175019a 0x1e0c0d086350002 0x3443b180390f02) (w 0x8ec3c3400d8006 0x9e4261818d0a42 0x87c115828f00aa 0x7240a786b71076)) (q (w 0x12ec0f4816f0f12 0x1f8c06686d507e6 0x40a6815502ea 0x240db800d09b2) (w 0x3443b180390f02 0x80c2d340098006 0x88410f81a9012a 0x17fc0e181c1035a))) (q (q (w 0x32c32488630b8a 0xfcc0b787790696 0x5d43f180cd0036 0x1dfc000814d081a) (w 0x1d8c01c87810e7a 0x24007878701a2 0xa5a001c0070006 0x1e25d81e1018a)) (q (w 0x229c31980150dd1 0x260a586ab0e6a 0x7840f4804507e5 0x9cc18a86e9068a) (w 0x191c00481e7029a 0x1c9c39781a10c6a 0x1c0018723044a 0x7843344007836e))))) (q (q (q (q (w 0x33c020807e8013 0x6d403580930042 0x4842ff816f056a 0x802006c14f11aa) (w 0x34a00ac34f00c6 0x1c1c140872b0016 0x2600483f28017 0x53200bc41f07e5)) (q (w 0x5bc14f40198002 0x53c46a80430037 0xc3978001044a 0x84c0ed8010803b) (w 0xa44025816f05b2 0x69c26181b100b6 0x9cc17480050c76 0x1cb438e85670e4e))) (q (q (w 0x1cc42418019076a 0x741eb872f0e6a 0xa400940058006 0x46396871d0e6e) (w 0x2354115801b002d 0x14225814f009e 0x1cbc00087310022 0xd400c80030e6a)) (q (w 0x1612180168003 0x172c00a822b126d 0x1cbc0b7800f0e46 0x111c01840118006) (w 0x494082845b0486 0x344002816f0022 0x3c09085ff0e5e 0x1600187310002)))) (q (q (q (w 0x121402f808b0049 0xb6403885cb0126 0x1ba4122801702de 0x75c18a80770076) (w 0x1c9c13982e90876 0x1504397872d0e3a 0x17fc0e486b70cb2 0x53c46a88570242)) (q (w 0x1cc400c81a10c6a 0x3439340118e6e 0x140088043001b 0x64001872f0e46) (w 0x1c002c001001e 0x1cbc3918019001a 0x140048003001e 0xcb41fc40078002))) (q (q (w 0x2042e3815d00f2 0x1941108113019e 0x18d438e81f300b2 0x240b780930342) (w 0x3c09085ff0e5e 0x1c00581290e56 0x142f887370e46 0x3400180190002)) (q (w 0x400780050012 0xc39787230032 0xc06887210072 0x1394148800183aa) (w 0xc00083188007 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h48 h55 h59 h79 h84 h95 h96 h97 h103 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569663 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1286 u81 81) u90 90),(R Z2325 u125 125),Z3582⟩,⟨Z395,Z1510,Z2647,Z3800⟩,⟨Z618,(R u98 Z1932 98),Z2920,Z3937⟩,⟨Z962,(R u98 Z2160 98),Z3223,Z4059⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1367 u31 31) u59 59),Z2361,Z3651⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1669 1) 34),(R u84 Z2692 84),Z3842⟩,⟨(R Z665 u79 79),Z2011,Z2966,(R Z3964 u79 79)⟩,⟨(R u117 Z1064 117),(R Z2217 u123 123),Z3317,(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u84 Z1437 84) 96),(R u63 (R u48 Z2392 48) 63),Z3716⟩,⟨Z519,Z1782,(R (R u117 Z2752 117) u125 125),Z3882⟩,⟨(R Z721 u80 80),(R (R Z2062 u103 103) u112 112),Z3071,Z3995⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2242 48),Z3464,Z4141⟩⟩,⟨⟨Z300,(R Z1469 u31 31),(R u117 Z2525 117),Z3762⟩,⟨(R Z559 u79 79),(R u98 Z1841 98),(R u127 (R u117 Z2847 117) 127),Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),Z2106,(R u63 Z3136 63),Z4033⟩,⟨(R u96 Z1217 96),Z2285,Z3538,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2329,Z3591⟩,⟨(R Z403 u80 80),Z1536,Z2664,Z3817⟩,⟨Z628,(R u98 Z1943 98),(R Z2934 u59 59),Z3943⟩,⟨(R u84 (R u82 Z999 82) 84),Z2170,(R (R Z3227 u125 125) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),Z2365,Z3668⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R u117 Z2729 117),Z3854⟩,⟨Z671,Z2017,Z2977,(R Z3970 u79 79)⟩,⟨(R u18 Z1077 18),(R Z2221 u123 123),Z3325,Z4114⟩⟩,⟨⟨(R u65 Z227 65),Z1447,(R u63 Z2399 63),Z3724⟩,⟨Z529,(R (R Z1798 u97 97) u103 103),Z2773,Z3886⟩,⟨(R u16 Z726 16),Z2077,(R Z3093 u59 59),Z4015⟩,⟨(R Z1179 u95 95),Z2258,Z3488,Z4154⟩⟩,⟨⟨Z314,Z1478,(R u34 (R u18 Z2560 18) 34),Z3769⟩,⟨Z593,Z1867,(R Z2880 u55 55),(R Z3919 u79 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R Z2115 u97 97),Z3183,Z4039⟩,⟨(R u96 Z1228 96),Z2299,Z3543,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1341,(R u48 Z2333 48),Z3620⟩,⟨(R u1 Z420 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2678,Z3828⟩,⟨Z637,(R u98 Z1950 98),Z2947,Z3950⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2196 u59 59),(R u127 Z3260 127),Z4091⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1415 u20 20) u32 32),(R Z2377 u112 112),Z3683⟩,⟨Z459,Z1751,(R u117 Z2736 117),Z3863⟩,⟨Z705,(R u48 Z2025 48),Z2992,(R Z3977 u79 79)⟩,⟨(R u18 Z1089 18),Z2226,Z3335,Z4121⟩⟩,⟨⟨(R u65 Z237 65),Z1455,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3739⟩,⟨Z534,Z1824,(R u117 Z2782 117),Z3900⟩,⟨(R u48 (R u16 Z781 16) 48),Z2086,(R (R Z3118 u123 123) u128 128),(R Z4022 u103 103)⟩,⟨Z1185,(R Z2270 u112 112),Z3496,Z4163⟩⟩,⟨⟨Z319,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨Z600,(R u117 Z1898 117),Z2901,Z3924⟩,⟨Z937,(R u34 Z2125 34),Z3198,Z4047⟩,⟨Z1247,Z2304,Z3559,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1355,(R u48 Z2343 48),Z3637⟩,⟨(R u1 Z426 1),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u84 Z2682 84),Z3832⟩,⟨Z652,(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨Z1023,Z2203,(R u63 (R u48 Z3267 48) 63),Z4101⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1427 96),Z2382,Z3697⟩,⟨(R (R Z510 u66 66) u90 90),Z1765,(R (R u117 Z2747 117) u125 125),Z3874⟩,⟨Z717,Z2056,(R (R Z3013 u90 90) u114 114),Z3981⟩,⟨Z1130,Z2231,Z3403,Z4129⟩⟩,⟨⟨Z247,Z1465,(R u48 Z2456 48),Z3758⟩,⟨Z547,(R u98 Z1829 98),(R u127 (R u117 Z2834 117) 127),Z3907⟩,⟨(R u48 (R u16 Z792 16) 48),Z2093,(R (R Z3122 u123 123) u128 128),Z4028⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2281,Z3506,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨Z353,Z1500,(R Z2641 u123 123),Z3792⟩,⟨(R Z614 u80 80),(R u34 Z1910 34),(R Z2909 u128 128),Z3930⟩,⟨(R u84 Z950 84),(R u98 Z2151 98),Z3203,(R Z4053 u103 103)⟩,⟨Z1274,Z2315,Z3575,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1290 18),(R Z2326 u125 125),Z3585⟩,⟨(R Z400 u80 80),(R Z1526 u32 32),Z2652,Z3810⟩,⟨Z621,(R u98 Z1936 98),Z2922,Z3938⟩,⟨Z963,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1389 u95 95) u123 123),Z2362,Z3654⟩,⟨(R u65 Z443 65),(R u34 Z1723 34),(R u84 Z2693 84),Z3847⟩,⟨(R Z667 u79 79),(R u48 Z2013 48),Z2968,(R Z3965 u79 79)⟩,⟨(R u117 Z1065 117),Z2218,Z3318,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u84 Z1438 84) 96),(R u63 Z2394 63),Z3719⟩,⟨Z522,Z1792,Z2753,Z3883⟩,⟨Z722,Z2064,Z3085,Z3997⟩,⟨(R (R Z1155 u31 31) u55 55),Z2252,Z3465,Z4145⟩⟩,⟨⟨Z308,(R Z1470 u31 31),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨(R Z564 u79 79),Z1850,(R u127 Z2850 127),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),Z2109,(R u63 Z3137 63),Z4034⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2293,Z3539,(R u96 (R u84 Z1225 84) 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),(R u48 Z2330 48),Z3596⟩,⟨(R Z404 u80 80),(R u96 Z1542 96),(R Z2670 u20 20),Z3823⟩,⟨Z630,(R u98 Z1944 98),(R Z2935 u59 59),Z3944⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2191 u59 59),(R Z3228 u125 125),(R Z4079 u103 103)⟩⟩,⟨⟨Z172,Z1394,Z2374,Z3670⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R u117 Z2730 117),Z3858⟩,⟨(R u16 Z674 16),(R u48 Z2019 48),Z2978,(R Z3971 u79 79)⟩,⟨(R u18 Z1081 18),(R Z2222 u123 123),Z3327,Z4116⟩⟩,⟨⟨(R u65 Z231 65),Z1452,(R u63 Z2401 63),Z3733⟩,⟨Z530,Z1799,(R Z2776 u53 53),Z3895⟩,⟨(R u16 Z729 16),Z2080,(R Z3094 u59 59),Z4017⟩,⟨(R Z1180 u95 95),Z2259,Z3489,Z4156⟩⟩,⟨⟨Z316,Z1479,(R u34 (R u18 Z2561 18) 34),Z3771⟩,⟨Z594,(R Z1877 u53 53),(R Z2881 u55 55),Z3920⟩,⟨Z917,Z2117,Z3185,Z4040⟩,⟨Z1235,Z2300,Z3550,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1343,Z2339,Z3632⟩,⟨(R u1 Z421 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2679,Z3829⟩,⟨Z638,Z1955,Z2948,Z3951⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2197,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4095⟩⟩,⟨⟨Z185,(R (R Z1420 u20 20) u32 32),(R Z2378 u112 112),Z3684⟩,⟨Z486,Z1752,(R u117 Z2738 117),Z3866⟩,⟨Z714,(R u48 Z2028 48),Z2994,(R Z3978 u79 79)⟩,⟨(R u18 Z1094 18),(R u48 Z2228 48),Z3337,Z4122⟩⟩,⟨⟨(R u65 Z238 65),Z1456,(R u48 Z2446 48),Z3745⟩,⟨Z541,(R u98 Z1826 98),(R u117 Z2787 117),Z3901⟩,⟨(R u48 (R u16 Z784 16) 48),Z2088,(R (R Z3119 u123 123) u128 128),Z4023⟩,⟨Z1186,(R Z2271 u112 112),Z3500,Z4164⟩⟩,⟨⟨Z320,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z601,(R (R Z1900 u97 97) u103 103),(R Z2906 u128 128),Z3926⟩,⟨(R Z938 u20 20),(R u34 Z2134 34),Z3199,Z4048⟩,⟨Z1248,Z2307,Z3566,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1363 u31 31) u59 59),(R u48 Z2344 48),Z3639⟩,⟨Z429,(R u34 (R u1 Z1663 1) 34),(R u84 Z2683 84),Z3833⟩,⟨Z653,(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125),Z3960⟩,⟨Z1025,Z2207,(R u63 Z3269 63),(R Z4103 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),(R u84 Z1428 84),(R u63 (R u48 Z2385 48) 63),Z3703⟩,⟨Z512,Z1770,(R (R u117 Z2748 117) u125 125),Z3875⟩,⟨(R Z718 u80 80),(R (R Z2058 u103 103) u112 112),(R (R Z3015 u90 90) u114 114),Z3983⟩,⟨Z1141,Z2233,Z3428,Z4130⟩⟩,⟨⟨Z275,Z1466,Z2488,Z3759⟩,⟨Z548,(R u98 Z1836 98),(R u127 Z2837 127),Z3908⟩,⟨(R u48 (R u16 Z795 16) 48),Z2096,(R u63 Z3125 63),Z4030⟩,⟨(R u84 Z1214 84),Z2282,Z3525,(R u84 Z1214 84)⟩⟩,⟨⟨(R u16 Z361 16),Z1507,(R Z2642 u123 123),Z3793⟩,⟨Z615,(R u34 Z1911 34),(R Z2910 u128 128),Z3932⟩,⟨(R u84 Z951 84),(R u98 Z2152 98),Z3220,Z4054⟩,⟨Z1277,Z2317,Z3577,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1293 18),(R Z2327 u125 125),Z3586⟩,⟨(R Z401 u80 80),(R u96 Z1529 96),Z2653,Z3813⟩,⟨Z622,(R u98 Z1937 98),Z2932,Z3939⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2163 98),(R (R Z3225 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u95 95) u123 123),Z2363,Z3661⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R Z2694 u114 114),Z3848⟩,⟨(R Z668 u79 79),Z2014,Z2969,(R Z3967 u79 79)⟩,⟨(R u117 Z1069 117),(R Z2219 u123 123),Z3321,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1439 96),(R u63 Z2396 63),Z3721⟩,⟨Z524,(R (R Z1794 u97 97) u103 103),Z2767,Z3884⟩,⟨(R Z723 u80 80),Z2065,Z3086,Z4005⟩,⟨(R Z1176 u95 95),Z2253,Z3467,Z4147⟩⟩,⟨⟨Z309,(R Z1471 u31 31),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨Z565,Z1852,Z2859,Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2112 u97 97),(R u63 Z3140 63),Z4036⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2294,Z3540,(R u96 (R u84 Z1226 84) 96)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1308 18),(R u48 Z2331 48),Z3602⟩,⟨(R Z405 u80 80),(R (R Z1551 u86 86) u90 90),(R Z2671 u20 20),Z3826⟩,⟨Z632,(R u98 Z1948 98),(R Z2938 u59 59),Z3945⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2193 u59 59),(R u63 Z3232 63),Z4081⟩⟩,⟨⟨(R u84 Z175 84),Z1398,Z2375,Z3680⟩,⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u117 Z2732 117),Z3860⟩,⟨Z702,(R u48 Z2020 48),Z2990,(R Z3973 u79 79)⟩,⟨(R u18 Z1083 18),Z2223,Z3328,Z4118⟩⟩,⟨⟨(R u65 Z232 65),Z1453,(R u63 Z2402 63),Z3735⟩,⟨Z531,(R u34 Z1801 34),(R Z2778 u53 53),Z3896⟩,⟨Z735,Z2083,(R Z3096 u59 59),Z4018⟩,⟨(R Z1181 u95 95),Z2265,Z3493,Z4157⟩⟩,⟨⟨Z317,Z1481,Z2594,Z3773⟩,⟨Z595,(R u117 Z1886 117),(R Z2883 u55 55),Z3922⟩,⟨Z934,(R u34 Z2119 34),Z3194,Z4042⟩,⟨Z1236,Z2302,Z3551,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1344,(R u48 Z2341 48),Z3633⟩,⟨(R u1 Z423 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u84 Z2680 84),Z3830⟩,⟨Z650,Z1959,Z2958,Z3955⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2200,(R u63 Z3265 63),Z4097⟩⟩,⟨⟨(R u84 Z187 84),(R u96 (R u84 Z1425 84) 96),(R Z2379 u112 112),Z3686⟩,⟨Z498,Z1763,(R u117 Z2739 117),Z3868⟩,⟨Z715,(R u48 Z2031 48),Z2997,(R Z3979 u79 79)⟩,⟨Z1100,(R u48 Z2229 48),Z3339,Z4123⟩⟩,⟨⟨(R u65 Z239 65),Z1457,(R u48 (R u16 Z2448 16) 48),Z3749⟩,⟨Z542,(R u98 Z1827 98),Z2793,Z3902⟩,⟨(R u48 (R u16 Z786 16) 48),Z2089,(R (R Z3120 u123 123) u128 128),Z4024⟩,⟨Z1192,(R Z2275 u112 112),Z3503,Z4166⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R Z612 u80 80),Z1905,(R Z2907 u128 128),(R Z3928 u103 103)⟩,⟨(R u84 Z948 84),(R u98 Z2145 98),Z3200,Z4049⟩,⟨Z1260,Z2309,Z3572,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1364 u31 31) u59 59),(R u48 Z2345 48),Z3641⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1666 1) 34),Z2690,Z3835⟩,⟨Z654,(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z1037,Z2209,(R u63 (R u48 Z3270 48) 63),(R Z4104 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),(R u84 Z1429 84),(R u63 (R u48 Z2388 48) 63),Z3704⟩,⟨Z515,Z1780,(R (R u117 Z2750 117) u125 125),Z3880⟩,⟨(R Z719 u80 80),(R (R Z2059 u103 103) u112 112),(R (R Z3016 u90 90) u114 114),Z3985⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2235 48),Z3460,Z4131⟩⟩,⟨⟨Z282,Z1467,(R Z2511 u53 53),Z3760⟩,⟨Z554,(R u98 Z1837 98),(R u127 Z2841 127),Z3912⟩,⟨(R (R u16 Z798 16) u32 32),Z2102,(R u63 Z3127 63),Z4031⟩,⟨(R u84 Z1215 84),Z2283,Z3527,(R u84 Z1215 84)⟩⟩,⟨⟨Z382,Z1508,(R Z2645 u123 123),Z3794⟩,⟨(R Z616 u80 80),(R u34 Z1916 34),(R Z2911 u128 128),Z3934⟩,⟨(R u84 Z952 84),(R u98 Z2154 98),Z3221,Z4055⟩,⟨Z1280,Z2320,Z3578,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),(R Z2328 u125 125),Z3589⟩,⟨Z402,(R u96 Z1530 96),Z2655,Z3816⟩,⟨Z624,(R u98 Z1942 98),(R Z2933 u59 59),(R Z3940 u79 79)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2166,(R (R Z3226 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1392 u95 95) u123 123),Z2364,Z3665⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R u117 Z2727 117),Z3849⟩,⟨(R Z670 u79 79),(R u48 Z2016 48),Z2972,(R (R Z3969 u79 79) u103 103)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2220 u123 123),Z3324,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),(R u84 Z1440 84),(R u63 Z2398 63),Z3722⟩,⟨Z528,(R (R Z1795 u97 97) u103 103),Z2768,Z3885⟩,⟨(R u16 Z725 16),Z2076,(R Z3092 u59 59),Z4009⟩,⟨(R Z1177 u95 95),Z2257,Z3469,Z4151⟩⟩,⟨⟨Z310,(R Z1473 u31 31),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨(R u16 Z571 16),Z1854,Z2872,Z3918⟩,⟨(R u18 Z896 18),(R Z2114 u97 97),Z3177,(R Z4038 u103 103)⟩,⟨(R u84 Z1227 84),Z2297,Z3542,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1311,(R u48 Z2332 48),Z3613⟩,⟨(R u1 Z417 1),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z2673 u20 20),Z3827⟩,⟨Z634,(R u98 Z1949 98),Z2946,(R Z3949 u103 103)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2195 u59 59),(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),Z4083⟩⟩,⟨⟨Z176,Z1404,(R Z2376 u112 112),Z3682⟩,⟨Z455,Z1746,(R u117 Z2733 117),Z3861⟩,⟨Z703,Z2021,Z2991,(R Z3975 u79 79)⟩,⟨(R u18 Z1087 18),(R u48 Z2224 48),Z3333,Z4120⟩⟩,⟨⟨(R u65 Z233 65),Z1454,(R u127 Z2420 127),Z3737⟩,⟨Z532,(R u34 Z1802 34),(R u117 Z2781 117),(R Z3897 u79 79)⟩,⟨(R Z750 u31 31),Z2085,Z3117,Z4020⟩,⟨Z1182,Z2269,Z3495,Z4162⟩⟩,⟨⟨Z318,Z1490,Z2597,Z3774⟩,⟨Z599,(R u117 Z1888 117),(R Z2884 u55 55),Z3923⟩,⟨Z935,(R u34 Z2122 34),Z3196,Z4046⟩,⟨Z1242,Z2303,Z3553,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1349,(R u48 Z2342 48),Z3635⟩,⟨(R u1 Z424 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2681,Z3831⟩,⟨Z651,Z1962,(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨(R u84 Z1021 84),Z2201,(R u63 Z3266 63),Z4099⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1426 96),(R Z2381 u112 112),Z3688⟩,⟨(R (R Z509 u66 66) u90 90),Z1764,(R u117 Z2745 117),Z3873⟩,⟨Z716,Z2053,Z3003,(R Z3980 u79 79)⟩,⟨Z1129,(R u48 Z2230 48),Z3341,Z4127⟩⟩,⟨⟨Z244,Z1464,(R u48 (R u16 Z2450 16) 48),Z3756⟩,⟨Z546,(R u98 Z1828 98),(R (R Z2805 u86 86) u114 114),(R Z3906 u103 103)⟩,⟨(R u48 (R u16 Z790 16) 48),Z2091,(R Z3121 u123 123),Z4026⟩,⟨(R (R Z1203 u20 20) u32 32),Z2276,Z3505,Z4167⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R Z613 u80 80),(R u34 Z1906 34),Z2908,Z3929⟩,⟨(R u84 Z949 84),(R u98 Z2148 98),Z3201,Z4051⟩,⟨Z1273,Z2313,Z3574,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1366 u31 31) u59 59),Z2354,Z3644⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),(R u84 Z2691 84),Z3837⟩,⟨Z664,(R Z1984 u55 55),Z2965,(R Z3963 u79 79)⟩,⟨(R Z1048 u53 53),Z2211,(R u63 (R u48 Z3272 48) 63),(R Z4108 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),Z1430,(R u63 (R u48 Z2390 48) 63),Z3706⟩,⟨Z518,Z1781,(R (R u117 Z2751 117) u125 125),Z3881⟩,⟨(R Z720 u80 80),(R (R Z2061 u103 103) u112 112),(R (R Z3017 u90 90) u114 114),(R Z3993 u103 103)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2240 48),Z3463,Z4132⟩⟩,⟨⟨Z288,(R Z1468 u31 31),(R Z2513 u53 53),Z3761⟩,⟨Z558,(R u98 Z1839 98),(R u127 (R u117 Z2843 117) 127),Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),Z2103,(R u63 Z3128 63),Z4032⟩,⟨(R u96 Z1216 96),Z2284,Z3536,(R u96 Z1216 96)⟩⟩,⟨⟨Z389,Z1509,(R Z2646 u123 123),Z3799⟩,⟨(R Z617 u80 80),(R u34 Z1922 34),Z2912,Z3936⟩,⟨(R u84 Z953 84),(R u98 Z2157 98),Z3222,Z4057⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2323 u125 125),Z3579,(R (R Z1282 u81 81) u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
